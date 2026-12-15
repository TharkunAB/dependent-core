{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Typed usage preservation for call-by-need allocation and head dereference.
module DHCore.Dep.Linear.TypedNeed (
    LetBodySpine (..),
    stepNeedLetBody,
    stepNeedDeref,
    stepNeedBeta,
    LiveNeedStep (..),
    NeedAppSpine (..),
    NeedBodyUse (..),
    letBodySpineErases,
    matchNeedBodyType,
    needBodySpineNotUnused,
    NeedBodyStep (..),
    preserveManyNeedSpineDeref,
    SpentOneBody (..),
    SpentOneLet (..),
    preserveNeedAppHeadDeref,
    preserveNeedAppLeft,
    preserveNeedRetainedAppLeft,
    preserveNeedTApp,
    preserveNeedCoApp,
    preserveNeedCoAppR,
    preserveNeedSizeOrdApp,
    ErasedBetaForm (..),
    erasedUseType,
    preserveNeedTAppBeta,
    instantiateUsage (..),
    preserveNeedMultAppBeta,
    preserveNeedMultArrowBeta,
    MultAppTree (..),
    MultLitArms (..),
    MultOrdArms (..),
    MultRetainedArms (..),
    MultSlots (..),
    CheckedMultAppTree (..),
    checkLTNat,
    checkScopedMult,
    multTreeUsage,
    multSlotsUsage,
    multLitArmsUsage,
    multOrdArmsUsage,
    multRetainedArmsUsage,
    multLevelLt,
    floatedLetGrade (..),
    weakenGrade,
    liftAppIndex,
    liftAppBudget,
    liftAppLowerShift,
    liftLetProduct,
    liftLetGrades,
    liftLetBudget,
    liftLetScrutBudget,
    finishLiftIntAdd,
    liftLitCaseIndex,
    liftMatchCaseIndex,
    liftOrdCaseIndex,
    prependFloatBudget,
    soloArmGradeKind,
    scaleOneBudget,
    checkMultAppTree,
    recoverMultAppTree,
    recoverCheckedMultAppTree,
    preserveCheckedNeedMultBeta,
    CheckedMultBeta (..),
    checkNeedMultBeta,
    preserveNeedMultTreeBeta,
    preserveNeedCoAppBeta,
    preserveNeedCoAppRBeta,
    preserveNeedSizeOrdAppBeta,
    preserveNeedBeta,
    preserveNeedFix,
    preserveNeedIntAddLeft,
    preserveNeedIntAddRight,
    preserveNeedIntAddValues,
    preserveNeedLiftIntAddLeft,
    preserveNeedLiftIntAddRight,
    NeedSlotStep (..),
    preserveNeedConField,
    NeedSlotFloat (..),
    preserveNeedLiftConField,
    preserveNeedCaseScrut,
    preserveNeedCaseNullary,
    preserveNeedCaseField,
    preserveNeedCaseFields,
    preserveNeedCaseSlots,
    preserveNeedCaseSlotsH,
    preserveNeedCaseRNullary,
    preserveNeedCaseRFields,
    preserveNeedCaseRGadt,
    preserveNeedCaseRScrut,
    preserveNeedCaseMatchScrut,
    preserveNeedCaseMatchM,
    preserveNeedCaseMatchU,
    LitBranchForm (..),
    preserveNeedCaseLit,
    preserveNeedCaseLitScrut,
    LitArmForms (..),
    preserveNeedLiftCaseLit,
    preserveNeedLiftCaseMatch,
    preserveNeedLiftCase,
    preserveNeedLiftCaseR,
    preserveNeedCaseSoloScrut,
    preserveNeedCaseSoloValue,
    preserveNeedHeadDeref,
    preserveNeedLetBody,
    preserveNeedLiftApp,
    LiveLet (..),
    preserveNeedLiftTApp,
    preserveNeedLiftCoApp,
    preserveNeedLiftCoAppR,
    preserveNeedLiftSizeOrdApp,
    preserveNeedLift,
    preserveNeedLiftInnerMany,
    preserveNeedLiftInnerOne,
    preserveNeedSpineDeref,
    preserveNeedSpineForce,
    preserveSpentNeedBodyBeta,
    preserveNeedSpentLetBody,
    replaceNeedHead (..),
    spentOneBodyNotDemanded,
    spentOneLetNotAppHeadDemanded,
    spentOneLetNotHeadDemanded,
    spentOneLetNotSpineDemanded,
) where

import DHCore.Arith (LE (LESucc, LEZero), LTNat, invLESucc, leRefl, leToLtSucc, ltSuccR, thickGt, thickLt)
import DHCore.Dep.AppendixC.Determinacy (CoEndsEq (CoEndsEq), coUnique, rcoUnique, subMultUnique, tyUnique)
import DHCore.Dep.AppendixC.Scoping (ScopedU (SUNode, SUNom, SUVar), ScopedUs (SUsCons, SUsNil), kindTyScopedU, lookupEntryLtLen, tyTypeScopedU)
import DHCore.Dep.Check.EndpointKinds (FoundEntry (FoundEntry))
import DHCore.Dep.Context (AllParts (AllParts), ArrParts (ArrParts), CoArrParts (CoArrParts), Insert (InsS, InsZ), PiParts (PiParts), RCoArrParts (RCoArrParts), SizeArrParts (SizeArrParts), allParts, arrParts, coArrParts, coEnds, conPartsKArgs, entryAt, fieldMultsPis, fieldsMultsVal, kindOfD, lookupEntryUnique, lookupWk, piParts, rcoArrParts, rcoEnds, sizeArrParts, slotMultsPis, subMultEnds, typeOfD)
import DHCore.Dep.Eq (eqKind, eqTy)
import DHCore.Dep.Erase (eraseTy (..))
import DHCore.Dep.EraseThm.CallByNeed (LiftField (..), NeedCtx (NCApp, NCCase, NCCaseLit, NCCaseR, NCCoApp, NCHole, NCIntAddLeft, NCIntAddRight, NCLet, NCLetRhs, NCUnbox), NeedCtxReady (NCRApp, NCRHole), NeedStep (NAppL, NBeta, NCase, NCaseLit, NCaseLitScrut, NCaseR, NCaseRScrut, NCaseScrut, NCoAppCong, NCoBeta, NConField, NDeref, NFix, NForce, NIntAddLeft, NIntAddRight, NIntAddValues, NLetBody, NLiftApp, NLiftCase, NLiftCaseLit, NLiftCaseR, NLiftCoApp, NLiftConField, NLiftIntAddLeft, NLiftIntAddRight, NLiftLet, NLiftUnbox, NUnbox, NUnboxCong), ctxDepth (..), fillNeedCtx (..), plusSuccR, plusZeroR, thickSame)
import DHCore.Dep.EraseThm.Runtime (RTerm (RApp, RLit, RVar))
import DHCore.Dep.EraseThm.Step (AtIrrel (AtIrrelType), RValue, eraseLookup, eraseShift, eraseShiftEs, eraseSubst, eraseTerm (..), eraseTerms (..), irrelSubst, rApplyOrd (..))
import DHCore.Dep.Fresh (FreshDecision (..), FreshTy, LetIndexOk (LetIndexFresh, LetIndexMany), TypeUnusedE (TUApp, TUCase, TUCaseLit, TUCaseMatch, TUCoApp, TUCoAppR, TULam, TULet, TUSizeOrdApp, TUTApp, TUVar), fTyTPrim, freshDecisionTy, freshShiftTy, freshShiftedCo, freshShiftedE, freshShiftedEs, freshShiftedRCo, freshShiftedSizeOrd, freshShiftedTy, freshToTypeUnusedE, freshToTypeUnusedEs, letIndexShift, letIndexSubst)
import DHCore.Dep.Lemmas (shiftShiftTy, shiftSubstTy, substShiftEs, substShiftRArgs, substShiftTy, substShiftTys, substSubstTy)
import DHCore.Dep.Linear.Bridge (subLevel (..))
import DHCore.Dep.Linear.LambdaBeta (lambdaTypedUsage, weakenLambda)
import DHCore.Dep.Linear.LambdaStep (lambdaTypeMatches)
import DHCore.Dep.Linear.Mult (
    BotFree (..),
    Mult (MMany, MMul, MOne, MVar),
    SubMult (SMRefl),
    SubUsage (SUBot, SUMult, SUZero),
    Usage (UBot, UMult, UZero),
    botFreeScale,
    checkSubUsage,
    mMul (..),
    subMultMulL,
    subMultMulLub,
    subMultMulR,
    subMultSubst,
    subMultToMMul,
    subUsageMany,
    subUsageScaleBF,
    subUsageSubst,
    subUsageTrans,
    subUsageZeroMany,
    substMult (..),
    substUsage (..),
    uAdd (..),
    uAddAssoc,
    uAddZeroL,
    uAddZeroR,
    uScale (..),
 )
import DHCore.Dep.Linear.Preserve (addCtxRearrange3, removeAtAddCtx, removeAtScaleCtx, sameLenR, scaleUOneCtx, scaleZeroCtx, subCtxRemoveAt, subCtxScaleAddDistRev, uScaleZeroEq, usageAtAddCtx, usageAtScaleCtx)
import DHCore.Dep.Linear.Tier (LambdaUsage (..), checkLambdaUsage)
import DHCore.Dep.Linear.TypedUsage (MultOfTy (..), ParsedMult (ParsedMult), TypedAltsRUsageOk (..), TypedAltsUsageOk (..), TypedLitAltsUsageOk (..), TypedSlotsUsageOk (..), TypedUsageOk (..), letIndexToTermVarOk, parseMultAt, typedAltsRUsageBF, typedAltsRUsageLen, typedAltsUsageBF, typedAltsUsageLen, typedLitAltsUsageLen, typedSlotsUsageBF, typedSlotsUsageLen, typedUsageBF, typedUsageLen)
import DHCore.Dep.Linear.Usage (
    BotFreeCtx (BFCCons, BFCNil),
    LetTermVarOk,
    SameLen (SameLenCons, SameLenNil),
    SubCtx (SCCons, SCNil),
    UsageCtx,
    addCtx (..),
    addCtxAssoc,
    addCtxBF,
    addCtxComm,
    addCtxLen,
    addCtxZeroL,
    addCtxZeroR,
    removeAt (..),
    removeAtBF,
    sameLenSym,
    sameLenTrans,
    scaleCtx (..),
    scaleCtxBF,
    scaleCtxLen,
    scaleUCtxMultEq,
    singleCtx (..),
    subCtxAdd,
    subCtxAddManyAbsorb,
    subCtxFixAbsorbBF,
    subCtxRefl,
    subCtxScaleBF,
    subCtxScaleUMulAssocBF,
    subCtxSupL,
    subCtxSupLub,
    subCtxSupR,
    subCtxTrans,
    supCtx (..),
    supCtxLen,
    usageAt (..),
    usageAtBF,
    zeroCtx (..),
    zeroCtxBF,
    zeroCtxLen,
 )
import DHCore.Dep.LocalContext (WfCtx (ExtendCtx), WfEntry (NomEntry, RepEntry, RetEntry, SizeOrdEntry, TermEntry, TypeEntry))
import DHCore.Dep.Logical.WkInst (shiftTyInstCo, shiftTyInstRCo, shiftTyInstTm, shiftTyLower)
import DHCore.Dep.Meta (applyFunction, kindedCanon, substAltTy, substGAltRTy, substGAltRTyEnv, substGAltTyH, substGAltTyHEnv, typedCanon)
import DHCore.Dep.Params (shiftParamsDTy, shiftTyArgs, substParamsDUTy, substShiftArgs, substTyArgs, substUnreflect)
import DHCore.Dep.Prim (PrimLit (LInt), PrimTy (PInt), Signed, litType (..))
import DHCore.Dep.Prim.IntAdd (IntWidth, addMachineInt (..))
import DHCore.Dep.PrimCase (branchAt (..), findLit (..), validKeys (..))
import DHCore.Dep.Retained (FunView (OrdinaryFun, RetainedFun), lowerFresh, mkRetFun (..), mkRetFunH (..), retFunction, retFunctionH, substRetFun)
import DHCore.Dep.Sig (AlgEq (AlgEq), Con (MkCon), Eqn (MkEqn), FieldsOf (..), GadtRetSlots (..), HasExOrEq (..), Is (Is), Is2 (Is2), Lookup (LHere, LThere), LookupAlg (LookupAlg), MultProd (..), NonVanillaRetSlots (..), Sig, Slot (SEq, SEqR, SEx, SField, SPrimField, SSizeOrd), fieldsOfDisjointNonVanilla, fieldsOfMultsUnique, fieldsOfUnique, galtRTy (..), galtTyH (..), galtTyHead (..), lookupAlgUnique, lookupUnique, lookupVal, revAppendEs (..), revAppendRArgs (..), revEs (..), revRArgs (..), slotOrder (..), substFieldPis (..), substSlotPis (..))
import DHCore.Dep.Step (applyOrd (..), applySlots (..))
import DHCore.Dep.StepLemmas (applyOrdSlotOrder, shiftApplyTyArgs, shiftCohEvidence, shiftFieldMultsOk, shiftReflect, shiftRevTys, shiftSlotMultsOk, shiftWitnessInst, substApplyTyArgs, substCohRepl, substFieldMultsOk, substReflect, substRevTys, substSlotMultsOk)
import DHCore.Dep.StrictFields (ErasedSlot (EraseCo, EraseTy, EraseTyArr, EraseTyK), FieldStep (FieldHere, FieldPastErased, FieldPastLazy, FieldPastPrim), FieldsReady (ReadyEnd, ReadyErased, ReadyLazy, ReadyPrim), LazySlot (LazyTm), disjointFields)
import DHCore.Dep.Subst (Hit, HitM (HitCoer, HitRep, HitSizeOrd, HitTerm, HitType), LookupSub (LSHit, LSMiss), SubstAt, SubstAtM (SS, SZ), Thick (ThS0, ThSS, ThZ), apartSubst, coSubst, hitOf, lookupSubst, rcoSubst, thickOf, tySubst, under)
import DHCore.Dep.Subst qualified as DepSubst
import DHCore.Dep.Syntax (Arg (ArgCo, ArgTy), Co (CoRefl, CoTrans, CoVar), Expr (..), KTyClass (..), KType, KVal, Kind (KCoFun, KFun, KTy), LevityVal (..), MatchFlag (Matchable, Unmatchable), RArg (RANom, RARep, RASizeOrd), RCo (RCoVar), Repl, RetVis (Required), SizeOrdEv, SlotTag (TagPrim, TagTm), SortTyCon (..), TermMode (ModeP), Ty (..), TypeHeadLifted, altTy (..), coerRepl (..), cohEvidence (..), instCo (..), instRCo (..), instTm (..), instTy (..), isLiftedTypeHead (..), lowerTy (..), primRepTy (..), reflect (..), reflects (..), repRepl (..), replE (..), revAppendTys (..), revTys (..), shiftArgs (..), shiftCo (..), shiftE (..), shiftEs (..), shiftRArg (..), shiftRArgs (..), shiftRCo (..), shiftRepl (..), shiftSizeOrd (..), shiftTy (..), shiftTys (..), sizeOrdPred (..), sizeOrdRepl (..), substArgs (..), substE (..), substEs (..), substKind (..), substParamsD (..), substParamsKindD (..), substRArgs (..), substTy (..), substTys (..), tConApp (..), termRepl (..), tyArgs (..), typeRepl (..), unitBody (..), unmatchableTy (..), unreflect (..))
import DHCore.Dep.Typing (AltsOk, AltsOkM (..), AltsROk, AltsROkM (..), Apart, CoHas (CTrans), Entry (..), FieldMultsOk (..), HasKind (KArr, KLevVal, KMatchability, KMultMany, KMultMul, KMultOne, KMultiplicity, KRepBoxed, KTm, KVarT), HasType, HasTypeM (..), KArgs, LitBranches, LitBranchesM (..), LookupEntry (EHere, EThere), RCoHas, RuntimeType (..), SizeOrdHas, SlotMultsOk (SlotMultsEq, SlotMultsEqR, SlotMultsEx, SlotMultsField, SlotMultsNil, SlotMultsPrim, SlotMultsSizeOrd), SlotsOk, SlotsOkM (SlotsEq, SlotsEqR, SlotsEx, SlotsField, SlotsNil, SlotsPrim, SlotsSizeOrd), SoloArmMult (SoloMany, SoloOne), SomeRuntimeType (..), SubMultHas, WfKindValHead (..), icrLifted, kArrLifted, lenCtx (..), liftedResult, primitiveResult, relCtx (..), shiftEntry (..), substEntry (..))
import DHCore.Dep.Weaken (algConsVal, coWk, kindWk, rcoWk, runtimeWk, shiftAltTy, shiftGAltRTy, shiftGAltTyH, sizeOrdWk, tyWk)
import DHCore.Type (thick (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Sigma.Dependent (Sigma (Pair))
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void)
import GHC.List (List)
import GHC.Tuple (Tuple2, Tuple3, Tuple5)

-- | The same annotation and binder depth determine the same grade.
multOfTyUnique :: MultOfTy depth mp p -> MultOfTy depth mp q -> p :~: q
multOfTyUnique MOOne MOOne = Refl
multOfTyUnique MOMany MOMany = Refl
multOfTyUnique MOVar MOVar = Refl
multOfTyUnique (MOMul p q) (MOMul p' q') = case multOfTyUnique p p' of
    Refl -> case multOfTyUnique q q' of
        Refl -> Refl

{- | Allocate an ordinary beta argument as an unevaluated let binding.
The new let needs its own index premise. The type and usage vector agree
with the application, including any uses charged to its argument.
-}
preserveNeedBeta ::
    HasKind sig g dom KType ->
    HasType sig g (EApp (ELam mode mp dom body) arg) a ->
    TypedUsageOk sig g (EApp (ELam mode mp dom body) arg) a delta ->
    LetIndexOk mp body ->
    Tuple3
        (HasType sig g (ELet mp dom arg body) a)
        (TypedUsageOk sig g (ELet mp dom arg body) a delta)
        (NeedStep (eraseTerm (EApp (ELam mode mp dom body) arg)) (eraseTerm (ELet mp dom arg body)))
preserveNeedBeta ka (TyApp (TyLam kmp _ _ body fresh _) arg) (TUOApp pm grade (TUOLam _ binderGrade _ usage use) argUsage) index =
    case multOfTyUnique grade binderGrade of
        Refl -> (TyLet kmp ka arg body fresh index, TUOLet pm grade argUsage usage use (letIndexToTermVarOk grade index), NBeta)
preserveNeedBeta _ (TyAppR f _) _ _ = case f of {}
preserveNeedBeta _ _ (TUOAppR _ _ f _) _ = case f of {}

-- | Allocate a fixed point at Many without increasing its outer usage bound.
preserveNeedFix ::
    foreach (a :: Ty) ->
    HasType sig g (EFix a body) a ->
    TypedUsageOk sig g (EFix a body) a bound ->
    LiveNeedStep sig g (EFix a body) (ELet TMultMany a (EFix a body) body) a bound
preserveNeedFix a (TyFix kind typing) (TUOFix use) =
    case (typedUsageLen use, typedUsageBF use) of
        (SameLenCons _ headUse len, BFCCons _ _ tailBF) ->
            case sameLenR len of
                Is outer -> case scaleUCtxMultEq MMany (scaleCtx MMany outer) of
                    Refl -> case liftAppLowerShift a of
                        Refl ->
                            LiveNeedStep
                                (TyLet KMultMany kind (TyFix kind typing) typing (freshShiftedTy Zero a) LetIndexMany)
                                (TUOLet (Is MMany) MOMany (TUOFix use) use (subUsageMany headUse) (letIndexToTermVarOk MOMany LetIndexMany))
                                (subCtxFixAbsorbBF (UMult MMany) (BFMult MMany) tailBF)
                                NFix

{- | A spent One let in the ordinary lambda fragment. The retained RHS has
value and typing evidence. Only the body contributes usage.
-}
type SpentOneLet :: Sig -> List Entry -> Ty -> Expr -> Expr -> Ty -> UsageCtx -> Type
data SpentOneLet sig g dom value body a delta where
    SpentOneLet ::
        RValue (eraseTerm value) ->
        HasType sig g (ELet TMultOne dom value body) (lowerTy r) ->
        LambdaUsage True (ETerm dom : g) body r (UZero : delta) ->
        SpentOneLet sig g dom value body (lowerTy r) delta

-- | A typed spent One let whose body may contain other spent cells.
type SpentOneBody :: Sig -> List Entry -> Ty -> Expr -> Expr -> Ty -> UsageCtx -> Type
data SpentOneBody sig g dom value body a delta where
    SpentOneBody ::
        RValue (eraseTerm value) ->
        HasType sig g (ELet TMultOne dom value body) (lowerTy r) ->
        NeedBodyUse sig (ETerm dom : g) body r (UZero : delta) ->
        SpentOneBody sig g dom value body (lowerTy r) delta

{- | Allocate an ordinary beta argument inside a spent One let.
The inner let needs its own index premise. The outer RHS stays spent.
-}
preserveSpentNeedBodyBeta ::
    forall a delta.
    foreach
        (sig :: Sig)
        (g :: List Entry)
        (dom :: Ty)
        (value :: Expr)
        (mode :: TermMode)
        (mp :: Ty)
        (argTy :: Ty)
        (body :: Expr)
        (arg :: Expr) ->
    HasKind sig (ETerm dom : g) argTy KType ->
    SpentOneLet sig g dom value (EApp (ELam mode mp argTy body) arg) a delta ->
    LetIndexOk mp body ->
    Maybe
        ( Tuple2
            (SpentOneBody sig g dom value (ELet mp argTy arg body) a delta)
            ( NeedStep
                (eraseTerm (ELet TMultOne dom value (EApp (ELam mode mp argTy body) arg)))
                (eraseTerm (ELet TMultOne dom value (ELet mp argTy arg body)))
            )
        )
preserveSpentNeedBodyBeta
    sig
    g
    dom
    _
    mode
    mp
    argTy
    body
    arg
    kargTy
    (SpentOneLet evaluated (TyLet KMultOne kdom typedValue typedBody fresh (LetIndexFresh (TUApp (TULam mpFresh argTyFresh bodyFresh) argFresh))) bodyUses)
    index =
        case lambdaTypeMatches sig (ETerm dom : g) (EApp (ELam mode mp argTy body) arg) bodyUses typedBody of
            Just Refl ->
                case preserveNeedBeta kargTy typedBody (lambdaTypedUsage (ETerm dom : g) (EApp (ELam mode mp argTy body) arg) bodyUses) index of
                    (typed, used, step) ->
                        Just
                            ( SpentOneBody
                                evaluated
                                (TyLet KMultOne kdom typedValue typed fresh (LetIndexFresh (TULet mpFresh argTyFresh argFresh bodyFresh)))
                                (NeedBodyLive used)
                            , NLetBody step
                            )
            Nothing -> Nothing

-- | The usage of a One let RHS is charged once.
scaleOneBudget :: SameLen g d -> scaleCtx MOne d :~: d
scaleOneBudget len = case sameLenR len of
    Is d -> case scaleUCtxMultEq MOne d of
        Refl -> scaleUOneCtx d

{- | Dereference the identity body of an open One let in the ordinary
lambda fragment. The live usage and the spent usage have the same budget.
-}
preserveNeedHeadDeref ::
    forall a delta.
    foreach (sig :: Sig) (g :: List Entry) (dom :: Ty) (value :: Expr) ->
    HasType sig g (ELet TMultOne dom value (EVar Zero)) a ->
    LambdaUsage True g value dom delta ->
    RValue (eraseTerm value) ->
    Tuple3
        (TypedUsageOk sig g (ELet TMultOne dom value (EVar Zero)) a delta)
        (SpentOneLet sig g dom value (shiftE Zero value) a delta)
        (NeedStep (eraseTerm (ELet TMultOne dom value (EVar Zero))) (eraseTerm (ELet TMultOne dom value (shiftE Zero value))))
preserveNeedHeadDeref sig g dom value typed usage evaluated =
    case addCtxZeroL (typedUsageLen (lambdaTypedUsage g value usage)) of
        Refl -> preserveNeedSpineDeref sig g dom value (EVar Zero) NCHole NeedSpineHole NCRHole typed usage (LUVar EHere) evaluated

{- | The body of a spent let cannot demand its binder at the head hole.
An occurrence at index zero requires One in that slot.
-}
spentOneLetNotHeadDemanded ::
    foreach (body :: Expr) ->
    SpentOneLet sig g dom value body a delta ->
    eraseTerm body :~: RVar Zero ->
    Void
spentOneLetNotHeadDemanded body (SpentOneLet _ _ used) same = case used of
    LUVar _ -> case body of
        EVar (Succ _) -> case same of {}
    LULam _ _ _ _ -> case same of {}
    LUApp _ _ _ _ -> case same of {}

{- | Dereference the function of one ordinary application in a One let.
The original application consumes the slot once. The result keeps the operand
and accounts for the copied function in the body of the spent let.
-}
preserveNeedAppHeadDeref ::
    forall a r dv db.
    foreach (sig :: Sig) (g :: List Entry) (arrow :: Ty) (value :: Expr) (operand :: Expr) ->
    HasType sig g (ELet TMultOne arrow value (EApp (EVar Zero) operand)) a ->
    LambdaUsage True g value arrow dv ->
    LambdaUsage True (ETerm arrow : g) (EApp (EVar Zero) operand) r (UMult MOne : db) ->
    RValue (eraseTerm value) ->
    Tuple3
        (TypedUsageOk sig g (ELet TMultOne arrow value (EApp (EVar Zero) operand)) a (addCtx db dv))
        (SpentOneLet sig g arrow value (EApp (shiftE Zero value) operand) a (addCtx db dv))
        ( NeedStep
            (eraseTerm (ELet TMultOne arrow value (EApp (EVar Zero) operand)))
            (eraseTerm (ELet TMultOne arrow value (EApp (shiftE Zero value) operand)))
        )
preserveNeedAppHeadDeref sig g arrow value operand typed valueUses bodyUses evaluated =
    preserveNeedSpineDeref
        sig
        g
        arrow
        value
        (EApp (EVar Zero) operand)
        (NCApp NCHole (eraseTerm operand))
        (NeedSpineApp NeedSpineHole)
        (NCRApp NCRHole)
        typed
        valueUses
        bodyUses
        evaluated

-- | A spent body cannot demand its binder through one application frame.
spentOneLetNotAppHeadDemanded ::
    SpentOneLet sig g arrow value body a delta ->
    eraseTerm body :~: RApp (RVar Zero) arg ->
    Void
spentOneLetNotAppHeadDemanded (SpentOneLet _ _ used) same = case used of
    LUVar _ -> case same of {}
    LULam _ _ _ _ -> case same of {}
    LUApp _ _ function _ -> case function of
        LUVar _ -> case same of {}
        LULam _ _ _ _ -> case same of {}
        LUApp _ _ _ _ -> case same of {}

-- | Align ordinary typed application frames with the existing demand context.
type NeedAppSpine :: Expr -> NeedCtx -> Type
data NeedAppSpine body q where
    NeedSpineHole :: NeedAppSpine (EVar Zero) NCHole
    NeedSpineApp :: NeedAppSpine f q -> NeedAppSpine (EApp f operand) (NCApp q (eraseTerm operand))

-- | Replace a head under ordinary applications. Each operand stays in place.
replaceNeedHead :: Expr -> Expr -> Expr
replaceNeedHead (EApp f a) value = EApp (replaceNeedHead f value) a
replaceNeedHead _ value = value

-- | Ordinary application frames leave the focus at depth zero.
needSpineDepth :: NeedAppSpine body q -> ctxDepth q :~: Zero
needSpineDepth NeedSpineHole = Refl
needSpineDepth (NeedSpineApp inner) = needSpineDepth inner

-- | A spine has no binders and its two plugs erase at the same context.
needSpineErases ::
    foreach (body :: Expr) (value :: Expr) ->
    NeedAppSpine body q ->
    Tuple3
        (ctxDepth q :~: Zero)
        (eraseTerm body :~: fillNeedCtx q (RVar Zero))
        (eraseTerm (replaceNeedHead body value) :~: fillNeedCtx q (eraseTerm value))
needSpineErases (EVar Zero) _ NeedSpineHole = (Refl, Refl, Refl)
needSpineErases (EApp f _) value (NeedSpineApp inner) = case needSpineErases f value inner of
    (Refl, Refl, Refl) -> (Refl, Refl, Refl)

-- | A sum of bottom-free grades can be zero only if its left summand is zero.
zeroAppHead :: BotFree f -> BotFree a -> uAdd f a :~: UZero -> f :~: UZero
zeroAppHead BFZero _ _ = Refl
zeroAppHead (BFMult _) BFZero same = case same of {}
zeroAppHead (BFMult _) (BFMult _) same = case same of {}

-- | A runtime step with a live typed target within the source usage budget.
type LiveNeedStep :: Sig -> List Entry -> Expr -> Expr -> Ty -> UsageCtx -> Type
data LiveNeedStep sig g e e' a bound where
    LiveNeedStep ::
        HasType sig g e' a ->
        TypedUsageOk sig g e' a delta ->
        SubCtx delta bound ->
        NeedStep (eraseTerm e) (eraseTerm e') ->
        LiveNeedStep sig g e e' a bound

-- | Apply a checked function step without changing the ordinary argument.
preserveNeedAppLeft ::
    foreach (p :: Mult) ->
    MultOfTy (lenCtx g) mp p ->
    HasType sig g arg a ->
    TypedUsageOk sig g arg a da ->
    LiveNeedStep sig g f f' (TArr mode flag mp h1 h2 a b) df ->
    LiveNeedStep sig g (EApp f arg) (EApp f' arg) b (addCtx df (scaleCtx p da))
preserveNeedAppLeft p grade typedArg argUse (LiveNeedStep typedFn fnUse bound step) =
    case sameLenR (typedUsageLen argUse) of
        Is da ->
            LiveNeedStep
                (TyApp typedFn typedArg)
                (TUOApp (Is p) grade fnUse argUse)
                (subCtxAdd bound (subCtxRefl (scaleCtx p da)))
                (NAppL step)

-- | The retained result uses the same syntactic argument after the step.
preserveNeedRetainedAppLeft ::
    foreach (p :: Mult) ->
    MultOfTy (lenCtx g) mp p ->
    HasType sig g arg a ->
    TypedUsageOk sig g arg a da ->
    LiveNeedStep sig g f f' (TPi mode vis mp a b) df ->
    LiveNeedStep sig g (EApp f arg) (EApp f' arg) (instTm b arg) (addCtx df (scaleCtx p da))
preserveNeedRetainedAppLeft p grade typedArg argUse (LiveNeedStep typedFn fnUse bound step) =
    case sameLenR (typedUsageLen argUse) of
        Is da ->
            LiveNeedStep
                (TyAppR typedFn typedArg)
                (TUOAppR (Is p) grade fnUse argUse)
                (subCtxAdd bound (subCtxRefl (scaleCtx p da)))
                (NAppL step)

-- | Step a type application without changing its type argument.
preserveNeedTApp ::
    HasKind sig g t k ->
    LiveNeedStep sig g f f' (TAll mode flag k b) d ->
    LiveNeedStep sig g (ETApp f t) (ETApp f' t) (instTy b t) d
preserveNeedTApp kind (LiveNeedStep typing use bound edge) =
    LiveNeedStep (TyTApp typing kind) (TUOTApp use) bound (NUnboxCong edge)

-- | Step a nominal application without changing its evidence.
preserveNeedCoApp ::
    CoHas sig g co l r ->
    LiveNeedStep sig g f f' (TCoArr k1 k2 l r b) d ->
    LiveNeedStep sig g (ECoApp f co) (ECoApp f' co) (instCo b co) d
preserveNeedCoApp evidence (LiveNeedStep typing use bound edge) =
    LiveNeedStep (TyCoApp typing evidence) (TUOCoApp use) bound (NCoAppCong edge)

-- | Step a representational application without changing its evidence.
preserveNeedCoAppR ::
    RCoHas sig g co l r ->
    LiveNeedStep sig g f f' (TCoArrR l r b) d ->
    LiveNeedStep sig g (ECoAppR f co) (ECoAppR f' co) (instRCo b co) d
preserveNeedCoAppR evidence (LiveNeedStep typing use bound edge) =
    LiveNeedStep (TyCoAppR typing evidence) (TUOCoAppR use) bound (NCoAppCong edge)

-- | Step a size-order application without changing its evidence.
preserveNeedSizeOrdApp ::
    SizeOrdHas sig g ev p ->
    LiveNeedStep sig g f f' (TSizeArr p r) d ->
    LiveNeedStep sig g (ESizeOrdApp f ev) (ESizeOrdApp f' ev) r d
preserveNeedSizeOrdApp evidence (LiveNeedStep typing use bound edge) =
    LiveNeedStep (TySizeOrdApp typing evidence) (TUOSizeOrdApp use) bound (NCoAppCong edge)

-- | Step the left operand and keep the original right operand charge.
preserveNeedIntAddLeft ::
    HasType sig g b (TPrim PInt) ->
    TypedUsageOk sig g b (TPrim PInt) db ->
    LiveNeedStep sig g a a' (TPrim PInt) da ->
    LiveNeedStep sig g (EIntAdd w a b) (EIntAdd w a' b) (TPrim PInt) (addCtx (scaleCtx MMany da) (scaleCtx MMany db))
preserveNeedIntAddLeft other otherUse (LiveNeedStep typing use bound edge) =
    case sameLenR (scaleCtxLen MMany (typedUsageLen otherUse)) of
        Is right ->
            LiveNeedStep
                (TyIntAdd typing other)
                (TUOIntAdd use otherUse)
                (subCtxAdd (subCtxScaleBF MMany MMany (typedUsageBF use) SMRefl bound) (subCtxRefl right))
                (NIntAddLeft edge)

-- | A literal left operand permits a step on the right operand.
preserveNeedIntAddRight ::
    foreach (g :: List Entry) ->
    LiveNeedStep sig g b b' (TPrim PInt) db ->
    LiveNeedStep
        sig
        g
        (EIntAdd w (ELit (LInt a)) b)
        (EIntAdd w (ELit (LInt a)) b')
        (TPrim PInt)
        (addCtx (scaleCtx MMany (zeroCtx g)) (scaleCtx MMany db))
preserveNeedIntAddRight g (LiveNeedStep typing use bound edge) =
    LiveNeedStep
        (TyIntAdd TyLit typing)
        (TUOIntAdd (TUOLit (Is g)) use)
        (subCtxAdd (subCtxRefl (scaleCtx MMany (zeroCtx g))) (subCtxScaleBF MMany MMany (typedUsageBF use) SMRefl bound))
        (NIntAddRight edge)

-- | Add two Int# literals at the encoded width with zero usage.
preserveNeedIntAddValues ::
    foreach (g :: List Entry) (w :: IntWidth) (a :: Signed) (b :: Signed) ->
    LiveNeedStep
        sig
        g
        (EIntAdd w (ELit (LInt a)) (ELit (LInt b)))
        (ELit (LInt (addMachineInt w a b)))
        (TPrim PInt)
        (addCtx (scaleCtx MMany (zeroCtx g)) (scaleCtx MMany (zeroCtx g)))
preserveNeedIntAddValues g _ _ _ =
    case scaleZeroCtx MMany g of
        Refl -> case addCtxZeroL (zeroCtxLen g) of
            Refl -> LiveNeedStep TyLit (TUOLit (Is g)) (subCtxRefl (zeroCtx g)) NIntAddValues

-- | A typed step in the first primitive slot that has not reached a literal.
type NeedSlotStep :: Sig -> List Entry -> List Slot -> List Ty -> List RArg -> List Expr -> List Expr -> List Arg -> UsageCtx -> Type
data NeedSlotStep sig g slots xs kos es fs env bound where
    NeedPrimHere ::
        LiveNeedStep sig g e e' (TPrim p) de ->
        SlotsOk sig g slots xs kos es env ->
        TypedSlotsUsageOk sig g slots xs kos es env dr ->
        NeedSlotStep sig g (SPrimField p : slots) xs kos (e : es) (e' : es) env (addCtx (scaleCtx MMany de) dr)
    NeedPastPrim ::
        forall {sig} {g} {xs} {kos} {env} {slots} {es} {fs} {dr} (l :: PrimLit).
        Is g ->
        NeedSlotStep sig g slots xs kos es fs env dr ->
        NeedSlotStep sig g (SPrimField (litType l) : slots) xs kos (ELit l : es) (ELit l : fs) env (addCtx (scaleCtx MMany (zeroCtx g)) dr)
    NeedPastField ::
        Is m ->
        MultOfTy (lenCtx g) (substParamsD Zero env mp) m ->
        HasKind sig (relCtx g) (substParamsD Zero env f) KType ->
        HasType sig g e (substParamsD Zero env f) ->
        TypedUsageOk sig g e (substParamsD Zero env f) de ->
        NeedSlotStep sig g slots xs kos es fs (ArgTy (reflect e) : env) dr ->
        NeedSlotStep sig g (SField mp f : slots) xs kos (e : es) (e : fs) env (addCtx (scaleCtx m de) dr)
    NeedPastEx ::
        HasKind sig g x (substParamsKindD Zero env k) ->
        NeedSlotStep sig g slots xs kos es fs (ArgTy x : env) dr ->
        NeedSlotStep sig g (SEx k : slots) (x : xs) kos es fs env dr
    NeedPastEq ::
        CoHas sig g co (substParamsD Zero env l) (substParamsD Zero env r) ->
        NeedSlotStep sig g slots xs kos es fs (ArgCo co : env) dr ->
        NeedSlotStep sig g (SEq k1 k2 (MkEqn l r) : slots) xs (RANom co : kos) es fs env dr
    NeedPastEqR ::
        RCoHas sig g co (substParamsD Zero env l) (substParamsD Zero env r) ->
        NeedSlotStep sig g slots xs kos es fs env dr ->
        NeedSlotStep sig g (SEqR (MkEqn l r) : slots) xs (RARep co : kos) es fs env dr
    NeedPastSizeOrd ::
        SizeOrdHas sig g ev (sizeOrdPred rel s (substParamsD Zero env l) (substParamsD Zero env r)) ->
        NeedSlotStep sig g slots xs kos es fs env dr ->
        NeedSlotStep sig g (SSizeOrd rel s l r : slots) xs (RASizeOrd ev : kos) es fs env dr

-- | Target typing, usage bound, and erased edge for a step in the slot list.
type NeedSlotTarget :: Sig -> List Entry -> List Slot -> List Ty -> List RArg -> List Expr -> List Expr -> List Arg -> UsageCtx -> Type
data NeedSlotTarget sig g slots xs kos es fs env bound where
    NeedSlotTarget ::
        SlotsOk sig g slots xs kos fs env ->
        TypedSlotsUsageOk sig g slots xs kos fs env d ->
        SubCtx d bound ->
        FieldStep RLit NeedStep (slotOrder slots) (eraseTerms es) (eraseTerms fs) ->
        NeedSlotTarget sig g slots xs kos es fs env bound

-- | Preserve the slot environment and the budget around a live primitive step.
needSlotTarget ::
    foreach (slots :: List Slot) ->
    NeedSlotStep sig g slots xs kos es fs env d ->
    NeedSlotTarget sig g slots xs kos es fs env d
needSlotTarget [] step = case step of {}
needSlotTarget (SPrimField _ : _) (NeedPrimHere (LiveNeedStep typing use bound edge) types uses) =
    case sameLenR (typedSlotsUsageLen uses) of
        Is rest ->
            NeedSlotTarget
                (SlotsPrim typing types)
                (TSUPrim use uses)
                (subCtxAdd (subCtxScaleBF MMany MMany (typedUsageBF use) SMRefl bound) (subCtxRefl rest))
                (FieldHere edge)
needSlotTarget (SPrimField _ : slots) (NeedPastPrim (Is g) step) =
    case needSlotTarget slots step of
        NeedSlotTarget types uses bound edge ->
            NeedSlotTarget
                (SlotsPrim TyLit types)
                (TSUPrim (TUOLit (Is g)) uses)
                (subCtxAdd (subCtxRefl (scaleCtx MMany (zeroCtx g))) bound)
                (FieldPastPrim edge)
needSlotTarget (SField _ _ : slots) (NeedPastField (Is m) grade kf typing use step) =
    case needSlotTarget slots step of
        NeedSlotTarget types uses bound edge -> case sameLenR (scaleCtxLen m (typedUsageLen use)) of
            Is prefix ->
                NeedSlotTarget
                    (SlotsField kf typing types)
                    (TSUField (Is m) grade use uses)
                    (subCtxAdd (subCtxRefl prefix) bound)
                    (FieldPastLazy LazyTm edge)
needSlotTarget (SEx k : slots) (NeedPastEx typing step) =
    case needSlotTarget slots step of
        NeedSlotTarget types uses bound edge ->
            case k of
                KTy KClassSort h -> case isLiftedTypeHead h of
                    True -> NeedSlotTarget (SlotsEx typing types) (TSUEx uses) bound (FieldPastErased EraseTy edge)
                    False -> NeedSlotTarget (SlotsEx typing types) (TSUEx uses) bound (FieldPastErased EraseTyArr edge)
                KTy (KClassVal _) _ -> NeedSlotTarget (SlotsEx typing types) (TSUEx uses) bound (FieldPastErased EraseTyK edge)
                KFun _ _ _ -> NeedSlotTarget (SlotsEx typing types) (TSUEx uses) bound (FieldPastErased EraseTyArr edge)
                KCoFun _ _ _ -> NeedSlotTarget (SlotsEx typing types) (TSUEx uses) bound (FieldPastErased EraseTyArr edge)
needSlotTarget (SEq _ _ _ : slots) (NeedPastEq typing step) =
    case needSlotTarget slots step of
        NeedSlotTarget types uses bound edge ->
            NeedSlotTarget (SlotsEq typing types) (TSUEq uses) bound (FieldPastErased EraseCo edge)
needSlotTarget (SEqR _ : slots) (NeedPastEqR typing step) =
    case needSlotTarget slots step of
        NeedSlotTarget types uses bound edge ->
            NeedSlotTarget (SlotsEqR typing types) (TSUEqR uses) bound (FieldPastErased EraseCo edge)
needSlotTarget (SSizeOrd _ _ _ _ : slots) (NeedPastSizeOrd typing step) =
    case needSlotTarget slots step of
        NeedSlotTarget types uses bound edge ->
            NeedSlotTarget (SlotsSizeOrd typing types) (TSUSizeOrd uses) bound (FieldPastErased EraseCo edge)

-- | Step one strict slot without changing the constructor type or other slots.
preserveNeedConField ::
    foreach (slots :: List Slot) ->
    LookupAlg sig d ks cs ->
    Lookup cs i (MkCon slots) ->
    KArgs sig g ts ks [] ->
    NeedSlotStep sig g slots xs kos es fs (tyArgs (revTys ts)) bound ->
    LiveNeedStep
        sig
        g
        (ECon d i ts (slotOrder slots) xs kos es)
        (ECon d i ts (slotOrder slots) xs kos fs)
        (tConApp d ts)
        bound
preserveNeedConField slots declaration ctor args fields =
    case needSlotTarget slots fields of
        NeedSlotTarget types uses bound edge ->
            LiveNeedStep (TyCon declaration ctor args types) (TUOCon declaration ctor uses) bound (NConField edge)

-- | Step the scrutinee of an ordinary constructor case.
preserveNeedCaseScrut ::
    foreach (m :: Mult) ->
    HasKind sig g q (KVal TMultiplicity) ->
    MultOfTy (lenCtx g) q m ->
    LookupAlg sig d ks cs ->
    KArgs sig g ts ks [] ->
    RuntimeType sig g hrT r ->
    AltsOk sig g q alts cs ts hrT r ->
    TypedAltsUsageOk sig g q alts cs ts hrU r da ->
    LiveNeedStep sig g scrut scrut' (tConApp d ts) ds ->
    LiveNeedStep sig g (ECase q scrut r alts) (ECase q scrut' r alts) r (addCtx (scaleCtx m ds) da)
preserveNeedCaseScrut m kq grade l ka kr arms armUse (LiveNeedStep typing use bound edge) =
    case sameLenR (typedAltsUsageLen armUse) of
        Is da ->
            LiveNeedStep
                (TyCase kq typing l ka kr arms)
                (TUOCase (Is m) grade l use armUse)
                (subCtxAdd (subCtxScaleBF m m (typedUsageBF use) SMRefl bound) (subCtxRefl da))
                (NCaseScrut edge)

-- | A selected ordinary arm with both slot derivations and its join bound.
data TypedOrdinaryArm sig g q ts slots arm hrT hrU r bound where
    TypedOrdinaryArm ::
        SlotMultsOk q slots (tyArgs (revTys ts)) pis ->
        HasType sig g arm (galtTyH slots pis (tyArgs (revTys ts)) hrT r) ->
        SlotMultsOk q slots (tyArgs (revTys ts)) qs ->
        TypedUsageOk sig g arm (galtTyH slots qs (tyArgs (revTys ts)) hrU r) d ->
        SubCtx d bound ->
        TypedOrdinaryArm sig g q ts slots arm hrT hrU r bound

-- | Follow the shared constructor and arm position through the derivations.
lookupTypedOrdinaryArm ::
    Lookup cs i (MkCon slots) ->
    Lookup alts i arm ->
    AltsOk sig g q alts cs ts hrT r ->
    TypedAltsUsageOk sig g q alts cs ts hrU r bound ->
    TypedOrdinaryArm sig g q ts slots arm hrT hrU r bound
lookupTypedOrdinaryArm con _ _ (TAUEmpty _ _) = case con of {}
lookupTypedOrdinaryArm (LThere con) _ _ (TAUOne _ _) = case con of {}
lookupTypedOrdinaryArm LHere LHere (AltsCons typeSlots typing AltsNil) (TAUOne useSlots use) =
    case sameLenR (typedUsageLen use) of
        Is usage -> TypedOrdinaryArm typeSlots typing useSlots use (subCtxRefl usage)
lookupTypedOrdinaryArm LHere LHere (AltsCons typeSlots typing _) (TAUCons useSlots use rest) =
    TypedOrdinaryArm typeSlots typing useSlots use (subCtxSupL (sameLenTrans (sameLenSym (typedUsageLen use)) (typedAltsUsageLen rest)))
lookupTypedOrdinaryArm (LThere con) (LThere arm) (AltsCons _ _ tailTypes) (TAUCons _ headUse tailUse) =
    case lookupTypedOrdinaryArm con arm tailTypes tailUse of
        TypedOrdinaryArm typeSlots typing useSlots use bound ->
            TypedOrdinaryArm typeSlots typing useSlots use (subCtxTrans bound (subCtxSupR (sameLenTrans (sameLenSym (typedUsageLen headUse)) (typedAltsUsageLen tailUse))))

-- | Select a nullary constructor's arm without a field application.
preserveNeedCaseNullary ::
    foreach (g :: List Entry) (m :: Mult) (alts :: List Expr) ->
    MultOfTy (lenCtx g) q m ->
    LookupAlg sig d ks cs ->
    KArgs sig g ts ks [] ->
    Lookup cs i (MkCon []) ->
    Lookup alts i arm ->
    AltsOk sig g q alts cs ts hrT r ->
    TypedAltsUsageOk sig g q alts cs ts hrU r bound ->
    LiveNeedStep sig g (ECase q (ECon d i ts [] [] [] []) r alts) arm r (addCtx (scaleCtx m (zeroCtx g)) bound)
preserveNeedCaseNullary g m alts _ _ _ con arm armTypes armUse =
    case scaleZeroCtx m g of
        Refl -> case addCtxZeroL (typedAltsUsageLen armUse) of
            Refl -> case lookupTypedOrdinaryArm con arm armTypes armUse of
                TypedOrdinaryArm SlotMultsNil typing SlotMultsNil use bound -> LiveNeedStep typing use bound (NCase ReadyEnd (eraseLookup alts arm))

-- | The actual slot product is bounded by the ordered usage product.
type FieldGrade :: Nat -> Ty -> Mult -> Type
data FieldGrade depth annotation m where
    FieldGrade :: foreach (p :: Mult) -> MultOfTy depth annotation p -> SubMult p m -> FieldGrade depth annotation m

-- | Reflect the original arm annotation and its usage bound.
fieldGrade ::
    foreach (m :: Mult) (p :: Mult) ->
    MultOfTy depth q m ->
    MultOfTy depth fieldPi p ->
    MultProd q fieldPi annotation ->
    FieldGrade depth annotation (mMul m p)
fieldGrade m p _ field MPOneL = FieldGrade p field (subMultMulR m p)
fieldGrade m p grade _ MPOneR = FieldGrade m grade (subMultMulL m p)
fieldGrade m p grade _ MPManyL = FieldGrade m grade (subMultMulL m p)
fieldGrade m p _ field MPManyR = FieldGrade p field (subMultMulR m p)
fieldGrade m p grade field MPMul = FieldGrade (MMul m p) (MOMul grade field) (subMultToMMul m p)

-- | Select one lifted field and apply the arm under the original case bound.
preserveNeedCaseField ::
    foreach (m :: Mult) (r :: Ty) (alts :: List Expr) ->
    MultOfTy (lenCtx g) q m ->
    LookupAlg sig d ks cs ->
    KArgs sig g ts ks [] ->
    Lookup cs i (MkCon [SField fpi f]) ->
    Lookup alts i arm ->
    SlotsOk sig g [SField fpi f] [] [] [field] (tyArgs (revTys ts)) ->
    TypedSlotsUsageOk sig g [SField fpi f] [] [] [field] (tyArgs (revTys ts)) ds ->
    AltsOk sig g q alts cs ts hrT r ->
    TypedAltsUsageOk sig g q alts cs ts hrU r da ->
    LiveNeedStep sig g (ECase q (ECon d i ts [TagTm] [] [] [field]) r alts) (EApp arm field) r (addCtx (scaleCtx m ds) da)
preserveNeedCaseField m r alts grade _ _ con arm (SlotsField _ fieldTyping SlotsNil) (TSUField (Is p) fieldMult fieldUse (TSUNil _)) armTypes armUse =
    case freshDecisionTy Zero (shiftTy Zero r) of
        Mentioned refute -> case refute (freshShiftedTy Zero r) of {}
        ProvenFresh _ -> case liftAppLowerShift r of
            Refl -> case lookupTypedOrdinaryArm con arm armTypes armUse of
                TypedOrdinaryArm (SlotMultsField _ SlotMultsNil) typing (SlotMultsField productGrade SlotMultsNil) use armBound ->
                    case fieldGrade m p grade fieldMult productGrade of
                        FieldGrade mp armMult subGrade ->
                            let lenF = typedUsageLen fieldUse
                                lenScaled = scaleCtxLen p lenF
                                lenA = typedAltsUsageLen armUse
                                payloadBF = typedUsageBF fieldUse
                             in case (addCtxZeroR lenScaled, sameLenR lenF) of
                                    (Refl, Is df) ->
                                        case addCtxComm (sameLenTrans (sameLenSym (scaleCtxLen m lenScaled)) lenA) of
                                            Refl ->
                                                LiveNeedStep
                                                    (TyApp typing fieldTyping)
                                                    (TUOApp (Is mp) armMult use fieldUse)
                                                    ( subCtxAdd
                                                        armBound
                                                        ( subCtxTrans
                                                            (subCtxScaleBF mp (mMul m p) payloadBF subGrade (subCtxRefl df))
                                                            (subCtxScaleUMulAssocBF m p payloadBF)
                                                        )
                                                    )
                                                    (NCase (ReadyLazy LazyTm ReadyEnd) (eraseLookup alts arm))

-- | The selected retained arm and its actual charge under the branch join.
type TypedRetainedArm :: Sig -> List Entry -> Ty -> List Ty -> List Slot -> Expr -> Ty -> Nat -> Nat -> Ty -> UsageCtx -> Type
data TypedRetainedArm sig g q ts slots arm idx d tag r bound where
    TypedRetainedArm ::
        FieldsOf slots mpis fs ->
        FieldMultsOk q mpis (tyArgs (revTys ts)) typePis ->
        HasType sig g arm (altTy typePis fs (tyArgs (revTys ts)) idx d tag ts r []) ->
        FieldMultsOk q mpis (tyArgs (revTys ts)) usePis ->
        TypedUsageOk sig g arm (altTy usePis fs (tyArgs (revTys ts)) idx d tag ts r []) da ->
        SubCtx da bound ->
        TypedRetainedArm sig g q ts slots arm idx d tag r bound
    TypedRetainedArmGadt ::
        NonVanillaRetSlots slots ->
        SlotMultsOk q slots (tyArgs (revTys ts)) typePis ->
        HasType sig g arm (galtRTy slots typePis (tyArgs (revTys ts)) idx d tag ts (slotOrder slots) r [] [] []) ->
        SlotMultsOk q slots (tyArgs (revTys ts)) usePis ->
        TypedUsageOk sig g arm (galtRTy slots usePis (tyArgs (revTys ts)) idx d tag ts (slotOrder slots) r [] [] []) da ->
        SubCtx da bound ->
        TypedRetainedArm sig g q ts slots arm idx d tag r bound

-- | Widen the outer join bound of a selected retained arm.
widenRetainedArm ::
    SubCtx bound1 bound2 ->
    TypedRetainedArm sig g q ts slots arm idx d tag r bound1 ->
    TypedRetainedArm sig g q ts slots arm idx d tag r bound2
widenRetainedArm sub (TypedRetainedArm fields fm typing useFm use bound) =
    TypedRetainedArm fields fm typing useFm use (subCtxTrans bound sub)
widenRetainedArm sub (TypedRetainedArmGadt grs sm typing useSm use bound) =
    TypedRetainedArmGadt grs sm typing useSm use (subCtxTrans bound sub)

-- | Find both derivations for the same retained arm and its absolute tag.
lookupTypedRetainedArm ::
    foreach (start :: Nat) (i :: Nat) ->
    Lookup cs i (MkCon slots) ->
    Lookup alts i arm ->
    AltsROk sig g q alts cs ts idx d start r ->
    TypedAltsRUsageOk sig g q alts cs ts idx d start r bound ->
    TypedRetainedArm sig g q ts slots arm idx d (plus i start) r bound
lookupTypedRetainedArm _ _ con _ _ (TARUEmpty _ _) = case con of {}
lookupTypedRetainedArm _ _ (LThere con) _ _ (TARUOne _ _ _) = case con of {}
lookupTypedRetainedArm _ _ (LThere con) _ _ (TARUOneGadt _ _ _) = case con of {}
lookupTypedRetainedArm _ Zero LHere LHere (AltsRCons fields fm typing AltsRNil) (TARUOne useFields useFm use) =
    case (fieldsOfMultsUnique fields useFields, fieldsOfUnique fields useFields) of
        (Refl, Refl) -> case sameLenR (typedUsageLen use) of
            Is usage -> TypedRetainedArm fields fm typing useFm use (subCtxRefl usage)
lookupTypedRetainedArm _ Zero LHere LHere (AltsRCons fields fm typing _) (TARUCons useFields useFm use rest) =
    case (fieldsOfMultsUnique fields useFields, fieldsOfUnique fields useFields) of
        (Refl, Refl) -> TypedRetainedArm fields fm typing useFm use (subCtxSupL (sameLenTrans (sameLenSym (typedUsageLen use)) (typedAltsRUsageLen rest)))
lookupTypedRetainedArm _ Zero LHere LHere (AltsRConsGadt grs sm typing AltsRNil) (TARUOneGadt _ useSm use) =
    case sameLenR (typedUsageLen use) of
        Is usage -> TypedRetainedArmGadt grs sm typing useSm use (subCtxRefl usage)
lookupTypedRetainedArm _ Zero LHere LHere (AltsRConsGadt grs sm typing _) (TARUConsGadt _ useSm use rest) =
    TypedRetainedArmGadt grs sm typing useSm use (subCtxSupL (sameLenTrans (sameLenSym (typedUsageLen use)) (typedAltsRUsageLen rest)))
lookupTypedRetainedArm _ Zero LHere LHere (AltsRCons fo _ _ _) (TARUOneGadt grs _ _) =
    case fieldsOfDisjointNonVanilla fo grs of {}
lookupTypedRetainedArm _ Zero LHere LHere (AltsRCons fo _ _ _) (TARUConsGadt grs _ _ _) =
    case fieldsOfDisjointNonVanilla fo grs of {}
lookupTypedRetainedArm _ Zero LHere LHere (AltsRConsGadt grs _ _ _) (TARUOne fo _ _) =
    case fieldsOfDisjointNonVanilla fo grs of {}
lookupTypedRetainedArm _ Zero LHere LHere (AltsRConsGadt grs _ _ _) (TARUCons fo _ _ _) =
    case fieldsOfDisjointNonVanilla fo grs of {}
lookupTypedRetainedArm start (Succ i) (LThere con) (LThere arm) (AltsRCons _ _ _ tailTypes) (TARUCons _ _ headUse tailUse) =
    case plusSuccR i start of
        Refl ->
            widenRetainedArm
                (subCtxSupR (sameLenTrans (sameLenSym (typedUsageLen headUse)) (typedAltsRUsageLen tailUse)))
                (lookupTypedRetainedArm (Succ start) i con arm tailTypes tailUse)
lookupTypedRetainedArm start (Succ i) (LThere con) (LThere arm) (AltsRConsGadt _ _ _ tailTypes) (TARUConsGadt _ _ headUse tailUse) =
    case plusSuccR i start of
        Refl ->
            widenRetainedArm
                (subCtxSupR (sameLenTrans (sameLenSym (typedUsageLen headUse)) (typedAltsRUsageLen tailUse)))
                (lookupTypedRetainedArm (Succ start) i con arm tailTypes tailUse)
lookupTypedRetainedArm _ (Succ _) (LThere _) (LThere _) (AltsRCons fo _ _ _) (TARUConsGadt grs _ _ _) =
    case fieldsOfDisjointNonVanilla fo grs of {}
lookupTypedRetainedArm _ (Succ _) (LThere _) (LThere _) (AltsRConsGadt grs _ _ _) (TARUCons fo _ _ _) =
    case fieldsOfDisjointNonVanilla fo grs of {}

-- | The result of applying a lifted field telescope to its selected arm.
type TypedAppliedArm :: Sig -> List Entry -> Expr -> Ty -> UsageCtx -> Type
data TypedAppliedArm sig g applied a bound where
    TypedAppliedArm ::
        HasType sig g applied a ->
        TypedUsageOk sig g applied a ds ->
        SubCtx ds bound ->
        TypedAppliedArm sig g applied a bound

{- | Apply the lifted fields in order. The remaining fields keep their
constructor charges. The arm prefix uses its original application grades.
-}
applyTypedRetainedFields ::
    foreach (sig :: Sig) (m :: Mult) (q :: Ty) (slots :: List Slot) (mpis :: List Ty) (fs :: List Ty) (typePis :: List Ty) (usePis :: List Ty) ->
    FieldsOf slots mpis fs ->
    foreach (arm :: Expr) (env :: List Arg) (idx :: Ty) (d :: Nat) (j :: Nat) (ts :: List Ty) (r :: Ty) (acc :: List Ty) (es :: List Expr) ->
    MultOfTy (lenCtx g) q m ->
    SlotsOk sig g slots [] [] es env ->
    TypedSlotsUsageOk sig g slots [] [] es env ds ->
    FieldMultsOk q mpis env typePis ->
    HasType sig g arm (altTy typePis fs env idx d j ts r acc) ->
    FieldMultsOk q mpis env usePis ->
    TypedUsageOk sig g arm (altTy usePis fs env idx d j ts r acc) da ->
    TypedAppliedArm sig g (applyOrd (slotOrder slots) arm [] [] es) (TCoArr (KVal (tConApp d ts)) (KVal (tConApp d ts)) idx (TPro d j ts (revAppendTys acc (reflects es))) (shiftTy Zero r)) (addCtx (scaleCtx m ds) da)
applyTypedRetainedFields _ m _ [] [] [] [] [] FieldsOfNil _ _ _ _ _ _ _ _ [] _ SlotsNil (TSUNil (Is g)) FieldMultsNil typing FieldMultsNil use =
    case scaleZeroCtx m g of
        Refl -> case addCtxZeroL (typedUsageLen use) of
            Refl -> case sameLenR (typedUsageLen use) of
                Is budget -> TypedAppliedArm typing use (subCtxRefl budget)
applyTypedRetainedFields sig m q (SField _ _ : slots) (_ : mpis) (_ : fs) (_ : typePis) (_ : usePis) (FieldsOfCons fields) arm env idx d j ts r acc (e : es) grade (SlotsField _ typing restTypes) (TSUField (Is p) fieldMult use restUses) (FieldMultsCons _ typeRest) armType (FieldMultsCons productGrade useRest) armUse =
    case typedCanon sig e typing of
        canon -> case ( substAltTy @d @j Zero (RANom (CoRefl unitBody)) e canon typePis fs (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero idx) (shiftTys Zero ts) (shiftTy Zero r) (TVar Zero : shiftTys Zero acc)
                      , substAltTy @d @j Zero (RANom (CoRefl unitBody)) e canon usePis fs (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero idx) (shiftTys Zero ts) (shiftTy Zero r) (TVar Zero : shiftTys Zero acc)
                      , substShiftArgs Zero (termRepl e) env
                      , substShiftTy Zero (termRepl e) q
                      , substShiftTy Zero (termRepl e) idx
                      , substShiftTys Zero (termRepl e) ts
                      , substShiftTy Zero (termRepl e) r
                      , substShiftTys Zero (termRepl e) acc
                      ) of
            (Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl) ->
                case fieldGrade m p grade fieldMult productGrade of
                    FieldGrade mp armMult subGrade ->
                        case applyTypedRetainedFields
                            sig
                            m
                            q
                            slots
                            mpis
                            fs
                            (substFieldPis Zero (termRepl e) typePis)
                            (substFieldPis Zero (termRepl e) usePis)
                            fields
                            (EApp arm e)
                            (ArgTy (reflect e) : env)
                            idx
                            d
                            j
                            ts
                            r
                            (reflect e : acc)
                            es
                            grade
                            restTypes
                            restUses
                            (substFieldMultsOk Zero (RANom (CoRefl unitBody)) e canon (shiftTy Zero q) mpis (ArgTy (TVar Zero) : shiftArgs Zero env) typeRest)
                            (TyAppR armType typing)
                            (substFieldMultsOk Zero (RANom (CoRefl unitBody)) e canon (shiftTy Zero q) mpis (ArgTy (TVar Zero) : shiftArgs Zero env) useRest)
                            (TUOAppR (Is mp) armMult armUse use) of
                            TypedAppliedArm targetType targetUse subRest ->
                                TypedAppliedArm targetType targetUse (subCtxTrans subRest (fieldApplicationBound m p mp subGrade use restUses armUse))
applyTypedRetainedFields _ _ _ [] [] [] [] [] FieldsOfNil _ _ _ _ _ _ _ _ (_ : _) _ ok _ _ _ _ _ = case ok of {}
applyTypedRetainedFields _ _ _ (SField _ _ : _) (_ : _) (_ : _) [] _ (FieldsOfCons _) _ _ _ _ _ _ _ _ _ _ _ _ fm _ _ _ = case fm of {}
applyTypedRetainedFields _ _ _ (SField _ _ : _) (_ : _) (_ : _) (_ : _) [] (FieldsOfCons _) _ _ _ _ _ _ _ _ _ _ _ _ _ _ fm _ = case fm of {}
applyTypedRetainedFields _ _ _ (SField _ _ : _) (_ : _) (_ : _) (_ : _) (_ : _) (FieldsOfCons _) _ _ _ _ _ _ _ _ [] _ ok _ _ _ _ _ = case ok of {}

-- | Restore the surrounding case charge after applying the head field.
fieldApplicationBound ::
    foreach (m :: Mult) (p :: Mult) (mp :: Mult) ->
    SubMult mp (mMul m p) ->
    TypedUsageOk sig g e a de ->
    TypedSlotsUsageOk sig g slots xs kos es env ds ->
    TypedUsageOk sig g arm f da ->
    SubCtx (addCtx (scaleCtx m ds) (addCtx da (scaleCtx mp de))) (addCtx (scaleCtx m (addCtx (scaleCtx p de) ds)) da)
fieldApplicationBound m p mp prod field rest arm =
    let lenF = typedUsageLen field
        lenR = typedSlotsUsageLen rest
        lenA = typedUsageLen arm
        lenP = scaleCtxLen p lenF
        lenMR = scaleCtxLen m lenR
        lenMF = scaleCtxLen m lenP
        bfF = typedUsageBF field
        bfR = typedSlotsUsageBF rest
     in case (sameLenR lenF, sameLenR lenR, sameLenR lenA) of
            (Is df, Is dr, Is da) ->
                let headBound =
                        subCtxTrans
                            (subCtxScaleBF mp (mMul m p) bfF prod (subCtxRefl df))
                            (subCtxScaleUMulAssocBF m p bfF)
                    moveHead = subCtxAdd (subCtxRefl (scaleCtx m dr)) (subCtxAdd (subCtxRefl da) headBound)
                 in case addCtxRearrange3 (sameLenTrans (sameLenSym lenMR) lenA) (sameLenTrans (sameLenSym lenA) lenMF) of
                        Refl ->
                            subCtxTrans
                                moveHead
                                (subCtxAdd (subCtxScaleAddDistRev m (sameLenTrans (sameLenSym lenP) lenR) (scaleCtxBF p bfF) bfR) (subCtxRefl da))

-- | A constructor with only lifted fields needs no field evaluation.
liftedCaseReady :: FieldsOf slots mpis fs -> SlotsOk sig g slots [] [] es env -> FieldsReady ELit (slotOrder slots) es
liftedCaseReady FieldsOfNil SlotsNil = ReadyEnd
liftedCaseReady (FieldsOfCons fields) (SlotsField _ _ tailFields) = ReadyLazy LazyTm (liftedCaseReady fields tailFields)

-- | Remove a lazy field from a ready telescope.
caseReadyAfterLazy :: FieldsReady ELit (TagTm : ord) (e : es) -> FieldsReady ELit ord es
caseReadyAfterLazy (ReadyLazy LazyTm tailReady) = tailReady
caseReadyAfterLazy (ReadyErased impossible _) = case impossible of {}

-- | Remove an erased slot from a ready telescope.
caseReadyAfterErased :: ErasedSlot tag -> FieldsReady ELit (tag : ord) es -> FieldsReady ELit ord es
caseReadyAfterErased _ (ReadyErased _ tailReady) = tailReady
caseReadyAfterErased slot (ReadyLazy lazy _) = disjointFields slot lazy
caseReadyAfterErased slot (ReadyPrim _) = case slot of {}

-- | A type argument does not consume any term field from the ready tail.
caseReadyAfterEx :: foreach (k :: Kind) (slots :: List Slot) -> FieldsReady ELit (slotOrder (SEx k : slots)) es -> FieldsReady ELit (slotOrder slots) es
caseReadyAfterEx k _ ready = case k of
    KTy KClassSort h -> case isLiftedTypeHead h of
        True -> caseReadyAfterErased EraseTy ready
        False -> caseReadyAfterErased EraseTyArr ready
    KTy (KClassVal _) _ -> caseReadyAfterErased EraseTyK ready
    KFun _ _ _ -> caseReadyAfterErased EraseTyArr ready
    KCoFun _ _ _ -> caseReadyAfterErased EraseTyArr ready

-- | A ready primitive field has a literal at this exact position.
type ReadyPrimitive :: Expr -> List SlotTag -> List Expr -> Type
data ReadyPrimitive e ord es where
    ReadyPrimitive :: FieldsReady ELit ord es -> ReadyPrimitive (ELit lit) ord es

-- | Invert readiness at the first primitive slot.
caseReadyAfterPrim :: FieldsReady ELit (TagPrim : ord) (e : es) -> ReadyPrimitive e ord es
caseReadyAfterPrim (ReadyPrim tailReady) = ReadyPrimitive tailReady
caseReadyAfterPrim (ReadyErased impossible _) = case impossible of {}
caseReadyAfterPrim (ReadyLazy impossible _) = case impossible of {}

-- | The field applications erase in order. Type and equality arguments keep their erased tags.
eraseCaseArm ::
    foreach (slots :: List Slot) (arm :: Expr) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    SlotsOk sig g slots xs kos es env ->
    FieldsReady ELit (slotOrder slots) es ->
    Tuple2
        (eraseTerm (applyOrd (slotOrder slots) arm xs kos es) :~: rApplyOrd (slotOrder slots) (eraseTerm arm) (eraseTerms es))
        (FieldsReady RLit (slotOrder slots) (eraseTerms es))
eraseCaseArm [] _ [] [] [] SlotsNil ReadyEnd = (Refl, ReadyEnd)
eraseCaseArm (SField _ _ : slots) arm xs kos (e : es) (SlotsField _ _ rest) ready =
    case eraseCaseArm slots (EApp arm e) xs kos es rest (caseReadyAfterLazy ready) of
        (Refl, ready) -> (Refl, ReadyLazy LazyTm ready)
eraseCaseArm (SEx k : slots) arm (x : xs) kos es (SlotsEx _ rest) ready =
    case eraseCaseArm slots (ETApp arm x) xs kos es rest (caseReadyAfterEx k slots ready) of
        (Refl, tailReady) -> case k of
            KTy KClassSort h -> case isLiftedTypeHead h of
                True -> (Refl, ReadyErased EraseTy tailReady)
                False -> (Refl, ReadyErased EraseTyArr tailReady)
            KTy (KClassVal _) _ -> (Refl, ReadyErased EraseTyK tailReady)
            KFun _ _ _ -> (Refl, ReadyErased EraseTyArr tailReady)
            KCoFun _ _ _ -> (Refl, ReadyErased EraseTyArr tailReady)
eraseCaseArm (SEq _ _ _ : slots) arm xs (RANom co : kos) es (SlotsEq _ rest) ready =
    case eraseCaseArm slots (ECoApp arm co) xs kos es rest (caseReadyAfterErased EraseCo ready) of
        (Refl, ready) -> (Refl, ReadyErased EraseCo ready)
eraseCaseArm (SEqR _ : slots) arm xs (RARep co : kos) es (SlotsEqR _ rest) ready =
    case eraseCaseArm slots (ECoAppR arm co) xs kos es rest (caseReadyAfterErased EraseCo ready) of
        (Refl, ready) -> (Refl, ReadyErased EraseCo ready)
eraseCaseArm (SPrimField _ : slots) arm xs kos (e : es) (SlotsPrim _ rest) ready =
    case caseReadyAfterPrim ready of
        ReadyPrimitive tailReady -> case e of
            ELit lit -> case eraseCaseArm slots (EApp arm (ELam ModeP TMultMany TMatchability (ELit lit))) xs kos es rest tailReady of
                (Refl, erasedReady) -> (Refl, ReadyPrim erasedReady)
eraseCaseArm (SSizeOrd _ _ _ _ : slots) arm xs (RASizeOrd ev : kos) es (SlotsSizeOrd _ rest) ready =
    case eraseCaseArm slots (ESizeOrdApp arm ev) xs kos es rest (caseReadyAfterErased EraseCo ready) of
        (Refl, erasedReady) -> (Refl, ReadyErased EraseCo erasedReady)
eraseCaseArm [] _ (_ : _) _ _ ok _ = case ok of {}
eraseCaseArm [] _ [] (_ : _) _ ok _ = case ok of {}
eraseCaseArm [] _ [] [] (_ : _) ok _ = case ok of {}
eraseCaseArm (SField _ _ : _) _ _ _ [] ok _ = case ok of {}
eraseCaseArm (SEx _ : _) _ [] _ _ ok _ = case ok of {}
eraseCaseArm (SEq _ _ _ : _) _ _ [] _ ok _ = case ok of {}
eraseCaseArm (SEqR _ : _) _ _ [] _ ok _ = case ok of {}
eraseCaseArm (SPrimField _ : _) _ _ _ [] ok _ = case ok of {}
eraseCaseArm (SSizeOrd _ _ _ _ : _) _ _ [] _ ok _ = case ok of {}

-- | A constructor with an existential or coercion slot cannot have empty @xs@ and @kos@.
hasExOrEqImpossibleNil :: HasExOrEq slots -> SlotsOk sig g slots [] [] es env -> Void
hasExOrEqImpossibleNil HExHere ok = case ok of {}
hasExOrEqImpossibleNil HEqHere ok = case ok of {}
hasExOrEqImpossibleNil HEqRHere ok = case ok of {}
hasExOrEqImpossibleNil (HFieldThere h) (SlotsField _ _ rest) = hasExOrEqImpossibleNil h rest

-- | A retained GADT constructor has only erased and lazy slots, so it is always ready.
gadtRetSlotsReady ::
    foreach (slots :: List Slot) ->
    GadtRetSlots slots ->
    SlotsOk sig g slots xs kos es env ->
    FieldsReady ELit (slotOrder slots) es
gadtRetSlotsReady [] GRSNil SlotsNil = ReadyEnd
gadtRetSlotsReady (SEx k : slots) (GRSEx grs) (SlotsEx _ rest) = case k of
    KTy KClassSort h -> case isLiftedTypeHead h of
        True -> ReadyErased EraseTy (gadtRetSlotsReady slots grs rest)
        False -> ReadyErased EraseTyArr (gadtRetSlotsReady slots grs rest)
    KTy (KClassVal _) _ -> ReadyErased EraseTyK (gadtRetSlotsReady slots grs rest)
    KFun _ _ _ -> ReadyErased EraseTyArr (gadtRetSlotsReady slots grs rest)
    KCoFun _ _ _ -> ReadyErased EraseTyArr (gadtRetSlotsReady slots grs rest)
gadtRetSlotsReady (SEq _ _ _ : slots) (GRSEq grs) (SlotsEq _ rest) = ReadyErased EraseCo (gadtRetSlotsReady slots grs rest)
gadtRetSlotsReady (SEqR _ : slots) (GRSEqR grs) (SlotsEqR _ rest) = ReadyErased EraseCo (gadtRetSlotsReady slots grs rest)
gadtRetSlotsReady (SField _ _ : slots) (GRSField grs) (SlotsField _ _ rest) = ReadyLazy LazyTm (gadtRetSlotsReady slots grs rest)

{- | Apply a retained GADT arm to existential types, coercion arguments, and
lifted fields in telescope order.
-}
applyTypedRetainedGadtSlots ::
    foreach (sig :: Sig) (m :: Mult) (q :: Ty) (slots :: List Slot) (typePis :: List Ty) (usePis :: List Ty) ->
    GadtRetSlots slots ->
    foreach (arm :: Expr) (env :: List Arg) (idx :: Ty) (d :: Nat) (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (r :: Ty) (accXs :: List Ty) (accKos :: List RArg) (accEs :: List Expr) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    MultOfTy (lenCtx g) q m ->
    SlotsOk sig g slots xs kos es env ->
    TypedSlotsUsageOk sig g slots xs kos es env ds ->
    SlotMultsOk q slots env typePis ->
    HasType sig g arm (galtRTy slots typePis env idx d j ts ord r accXs accKos accEs) ->
    SlotMultsOk q slots env usePis ->
    TypedUsageOk sig g arm (galtRTy slots usePis env idx d j ts ord r accXs accKos accEs) da ->
    TypedAppliedArm sig g (applySlots slots arm xs kos es) (TCoArr (KVal (tConApp d ts)) (KVal (tConApp d ts)) idx (reflect (ECon d j ts ord (revAppendTys accXs xs) (revAppendRArgs accKos kos) (revAppendEs accEs es))) (shiftTy Zero r)) (addCtx (scaleCtx m ds) da)
applyTypedRetainedGadtSlots _ m _ [] [] [] GRSNil _ _ _ _ _ _ _ _ _ _ _ [] [] [] _ SlotsNil (TSUNil (Is g)) SlotMultsNil typing SlotMultsNil use =
    case scaleZeroCtx m g of
        Refl -> case addCtxZeroL (typedUsageLen use) of
            Refl -> case sameLenR (typedUsageLen use) of
                Is budget -> TypedAppliedArm typing use (subCtxRefl budget)
applyTypedRetainedGadtSlots sig m q (SEx _ : slots) typePis usePis (GRSEx grs) arm env idx d j ts ord r accXs accKos accEs (x : xs) kos es grade (SlotsEx kx restTypes) (TSUEx restUses) (SlotMultsEx typeRest) armType (SlotMultsEx useRest) armUse =
    case kindedCanon x kx of
        Refl ->
            case ( substGAltRTyEnv @d @j Zero (RANom (CoRefl unitBody)) (unreflect x) Refl slots typePis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero idx) (shiftTys Zero ts) ord (shiftTy Zero r) (TVar Zero : shiftTys Zero accXs) (shiftRArgs Zero accKos) (shiftEs Zero accEs)
                 , substGAltRTyEnv @d @j Zero (RANom (CoRefl unitBody)) (unreflect x) Refl slots usePis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero idx) (shiftTys Zero ts) ord (shiftTy Zero r) (TVar Zero : shiftTys Zero accXs) (shiftRArgs Zero accKos) (shiftEs Zero accEs)
                 , substShiftArgs Zero (typeRepl x) env
                 , substShiftTy Zero (typeRepl x) q
                 , substShiftTy Zero (typeRepl x) idx
                 , substShiftTys Zero (typeRepl x) ts
                 , substShiftTy Zero (typeRepl x) r
                 , substShiftTys Zero (typeRepl x) accXs
                 , substShiftRArgs Zero (typeRepl x) accKos
                 , substShiftEs Zero (typeRepl x) accEs
                 ) of
                (Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl) ->
                    applyTypedRetainedGadtSlots
                        sig
                        m
                        q
                        slots
                        (substSlotPis Zero (typeRepl x) slots typePis)
                        (substSlotPis Zero (typeRepl x) slots usePis)
                        grs
                        (ETApp arm x)
                        (ArgTy x : env)
                        idx
                        d
                        j
                        ts
                        ord
                        r
                        (x : accXs)
                        accKos
                        accEs
                        xs
                        kos
                        es
                        grade
                        restTypes
                        restUses
                        (substSlotMultsOk Zero (RANom (CoRefl unitBody)) (unreflect x) Refl (shiftTy Zero q) slots (ArgTy (TVar Zero) : shiftArgs Zero env) typeRest)
                        (TyTApp armType kx)
                        (substSlotMultsOk Zero (RANom (CoRefl unitBody)) (unreflect x) Refl (shiftTy Zero q) slots (ArgTy (TVar Zero) : shiftArgs Zero env) useRest)
                        (TUOTApp armUse)
applyTypedRetainedGadtSlots sig m q (SEq _ _ (MkEqn _ _) : slots) typePis usePis (GRSEq grs) arm env idx d j ts ord r accXs accKos accEs xs (RANom co : kos) es grade (SlotsEq dc restTypes) (TSUEq restUses) (SlotMultsEq typeRest) armType (SlotMultsEq useRest) armUse =
    case ( substGAltRTyEnv @d @j Zero (RANom co) (ETy unitBody) Refl slots typePis (ArgCo (CoVar Zero) : shiftArgs Zero env) (shiftTy Zero idx) (shiftTys Zero ts) ord (shiftTy Zero r) (shiftTys Zero accXs) (RANom (CoVar Zero) : shiftRArgs Zero accKos) (shiftEs Zero accEs)
         , substGAltRTyEnv @d @j Zero (RANom co) (ETy unitBody) Refl slots usePis (ArgCo (CoVar Zero) : shiftArgs Zero env) (shiftTy Zero idx) (shiftTys Zero ts) ord (shiftTy Zero r) (shiftTys Zero accXs) (RANom (CoVar Zero) : shiftRArgs Zero accKos) (shiftEs Zero accEs)
         , substShiftArgs Zero (coerRepl co) env
         , substShiftTy Zero (coerRepl co) q
         , substShiftTy Zero (coerRepl co) idx
         , substShiftTys Zero (coerRepl co) ts
         , substShiftTy Zero (coerRepl co) r
         , substShiftTys Zero (coerRepl co) accXs
         , substShiftRArgs Zero (coerRepl co) accKos
         , substShiftEs Zero (coerRepl co) accEs
         ) of
        (Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl) ->
            applyTypedRetainedGadtSlots
                sig
                m
                q
                slots
                (substSlotPis Zero (coerRepl co) slots typePis)
                (substSlotPis Zero (coerRepl co) slots usePis)
                grs
                (ECoApp arm co)
                (ArgCo co : env)
                idx
                d
                j
                ts
                ord
                r
                accXs
                (RANom co : accKos)
                accEs
                xs
                kos
                es
                grade
                restTypes
                restUses
                (substSlotMultsOk Zero (RANom co) (ETy unitBody) Refl (shiftTy Zero q) slots (ArgCo (CoVar Zero) : shiftArgs Zero env) typeRest)
                (TyCoApp armType dc)
                (substSlotMultsOk Zero (RANom co) (ETy unitBody) Refl (shiftTy Zero q) slots (ArgCo (CoVar Zero) : shiftArgs Zero env) useRest)
                (TUOCoApp armUse)
applyTypedRetainedGadtSlots sig m q (SEqR (MkEqn _ _) : slots) typePis usePis (GRSEqR grs) arm env idx d j ts ord r accXs accKos accEs xs (RARep co : kos) es grade (SlotsEqR dc restTypes) (TSUEqR restUses) (SlotMultsEqR typeRest) armType (SlotMultsEqR useRest) armUse =
    case ( substGAltRTyEnv @d @j Zero (RARep co) (ETy unitBody) Refl slots typePis (shiftArgs Zero env) (shiftTy Zero idx) (shiftTys Zero ts) ord (shiftTy Zero r) (shiftTys Zero accXs) (RARep (RCoVar Zero) : shiftRArgs Zero accKos) (shiftEs Zero accEs)
         , substGAltRTyEnv @d @j Zero (RARep co) (ETy unitBody) Refl slots usePis (shiftArgs Zero env) (shiftTy Zero idx) (shiftTys Zero ts) ord (shiftTy Zero r) (shiftTys Zero accXs) (RARep (RCoVar Zero) : shiftRArgs Zero accKos) (shiftEs Zero accEs)
         , substShiftArgs Zero (repRepl co) env
         , substShiftTy Zero (repRepl co) q
         , substShiftTy Zero (repRepl co) idx
         , substShiftTys Zero (repRepl co) ts
         , substShiftTy Zero (repRepl co) r
         , substShiftTys Zero (repRepl co) accXs
         , substShiftRArgs Zero (repRepl co) accKos
         , substShiftEs Zero (repRepl co) accEs
         ) of
        (Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl) ->
            applyTypedRetainedGadtSlots
                sig
                m
                q
                slots
                (substSlotPis Zero (repRepl co) slots typePis)
                (substSlotPis Zero (repRepl co) slots usePis)
                grs
                (ECoAppR arm co)
                env
                idx
                d
                j
                ts
                ord
                r
                accXs
                (RARep co : accKos)
                accEs
                xs
                kos
                es
                grade
                restTypes
                restUses
                (substSlotMultsOk Zero (RARep co) (ETy unitBody) Refl (shiftTy Zero q) slots (shiftArgs Zero env) typeRest)
                (TyCoAppR armType dc)
                (substSlotMultsOk Zero (RARep co) (ETy unitBody) Refl (shiftTy Zero q) slots (shiftArgs Zero env) useRest)
                (TUOCoAppR armUse)
applyTypedRetainedGadtSlots sig m q (SField _ _ : slots) (_ : typePis) (_ : usePis) (GRSField grs) arm env idx d j ts ord r accXs accKos accEs xs kos (e : es) grade (SlotsField _ typing restTypes) (TSUField (Is p) fieldMult use restUses) (SlotMultsField _ typeRest) armType (SlotMultsField productGrade useRest) armUse =
    let canon = typedCanon sig e typing
     in case ( substGAltRTyEnv @d @j Zero (RANom (CoRefl unitBody)) e canon slots typePis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero idx) (shiftTys Zero ts) ord (shiftTy Zero r) (shiftTys Zero accXs) (shiftRArgs Zero accKos) (EVar Zero : shiftEs Zero accEs)
             , substGAltRTyEnv @d @j Zero (RANom (CoRefl unitBody)) e canon slots usePis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero idx) (shiftTys Zero ts) ord (shiftTy Zero r) (shiftTys Zero accXs) (shiftRArgs Zero accKos) (EVar Zero : shiftEs Zero accEs)
             , substShiftArgs Zero (termRepl e) env
             , substShiftTy Zero (termRepl e) q
             , substShiftTy Zero (termRepl e) idx
             , substShiftTys Zero (termRepl e) ts
             , substShiftTy Zero (termRepl e) r
             , substShiftTys Zero (termRepl e) accXs
             , substShiftRArgs Zero (termRepl e) accKos
             , substShiftEs Zero (termRepl e) accEs
             ) of
            (Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl) ->
                case fieldGrade m p grade fieldMult productGrade of
                    FieldGrade mp armMult subGrade ->
                        case applyTypedRetainedGadtSlots
                            sig
                            m
                            q
                            slots
                            (substSlotPis Zero (termRepl e) slots typePis)
                            (substSlotPis Zero (termRepl e) slots usePis)
                            grs
                            (EApp arm e)
                            (ArgTy (reflect e) : env)
                            idx
                            d
                            j
                            ts
                            ord
                            r
                            accXs
                            accKos
                            (e : accEs)
                            xs
                            kos
                            es
                            grade
                            restTypes
                            restUses
                            (substSlotMultsOk Zero (RANom (CoRefl unitBody)) e canon (shiftTy Zero q) slots (ArgTy (TVar Zero) : shiftArgs Zero env) typeRest)
                            (TyAppR armType typing)
                            (substSlotMultsOk Zero (RANom (CoRefl unitBody)) e canon (shiftTy Zero q) slots (ArgTy (TVar Zero) : shiftArgs Zero env) useRest)
                            (TUOAppR (Is mp) armMult armUse use) of
                            TypedAppliedArm targetType targetUse subRest ->
                                TypedAppliedArm targetType targetUse (subCtxTrans subRest (fieldApplicationBound m p mp subGrade use restUses armUse))
applyTypedRetainedGadtSlots _ _ _ [] [] [] GRSNil _ _ _ _ _ _ _ _ _ _ _ (_ : _) _ _ _ ok _ _ _ _ _ = case ok of {}
applyTypedRetainedGadtSlots _ _ _ [] [] [] GRSNil _ _ _ _ _ _ _ _ _ _ _ [] (_ : _) _ _ ok _ _ _ _ _ = case ok of {}
applyTypedRetainedGadtSlots _ _ _ [] [] [] GRSNil _ _ _ _ _ _ _ _ _ _ _ [] [] (_ : _) _ ok _ _ _ _ _ = case ok of {}
applyTypedRetainedGadtSlots _ _ _ (SEx _ : _) _ _ (GRSEx _) _ _ _ _ _ _ _ _ _ _ _ [] _ _ _ ok _ _ _ _ _ = case ok of {}
applyTypedRetainedGadtSlots _ _ _ (SEq _ _ _ : _) _ _ (GRSEq _) _ _ _ _ _ _ _ _ _ _ _ _ [] _ _ ok _ _ _ _ _ = case ok of {}
applyTypedRetainedGadtSlots _ _ _ (SEqR _ : _) _ _ (GRSEqR _) _ _ _ _ _ _ _ _ _ _ _ _ [] _ _ ok _ _ _ _ _ = case ok of {}
applyTypedRetainedGadtSlots _ _ _ (SField _ _ : _) [] _ (GRSField _) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sm _ _ _ = case sm of {}
applyTypedRetainedGadtSlots _ _ _ (SField _ _ : _) (_ : _) [] (GRSField _) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sm _ = case sm of {}
applyTypedRetainedGadtSlots _ _ _ (SField _ _ : _) (_ : _) (_ : _) (GRSField _) _ _ _ _ _ _ _ _ _ _ _ _ _ [] _ ok _ _ _ _ _ = case ok of {}

-- | Select a GADT retained arm, apply its telescope arguments, then apply its refinement.
preserveNeedCaseRGadt ::
    foreach (sig :: Sig) (m :: Mult) (q :: Ty) (d :: Nat) (i :: Nat) (ts :: List Ty) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (idx :: Ty) (co :: Co) (r :: Ty) (alts :: List Expr) ->
    MultOfTy (lenCtx g) q m ->
    LookupAlg sig d ks cs ->
    KArgs sig g ts ks [] ->
    Lookup cs i (MkCon slots) ->
    Lookup alts i arm ->
    NonVanillaRetSlots slots ->
    SlotsOk sig g slots xs kos es (tyArgs (revTys ts)) ->
    TypedSlotsUsageOk sig g slots xs kos es (tyArgs (revTys ts)) ds ->
    CoHas sig g co idx (reflect (ECon d i ts (slotOrder slots) xs kos es)) ->
    AltsROk sig g q alts cs ts idx d Zero r ->
    TypedAltsRUsageOk sig g q alts cs ts idx d Zero r da ->
    LiveNeedStep sig g (ECaseR q idx (ECon d i ts (slotOrder slots) xs kos es) co r alts) (ECoApp (applyOrd (slotOrder slots) arm xs kos es) co) r (addCtx (scaleCtx m ds) da)
preserveNeedCaseRGadt sig m q d i ts slots xs kos es idx co r alts grade _ _ con arm nv fieldTypes fieldUses link armTypes armUses =
    case plusZeroR i of
        Refl -> case substShiftTy Zero (coerRepl co) r of
            Refl -> case lookupTypedRetainedArm Zero i con arm armTypes armUses of
                TypedRetainedArm fo _ _ _ _ _ -> case fieldsOfDisjointNonVanilla fo nv of {}
                TypedRetainedArmGadt (NonVanillaRetSlots grs _) typeMults typing useMults use armBound ->
                    case lookupVal alts arm of
                        Is selected ->
                            let env = tyArgs (revTys ts)
                             in case (slotMultsPis q slots env typeMults, slotMultsPis q slots env useMults, sameLenR (typedSlotsUsageLen fieldUses)) of
                                    (Is typePis, Is usePis, Is fieldBudget) ->
                                        case applyTypedRetainedGadtSlots sig m q slots typePis usePis grs selected env idx d i ts (slotOrder slots) r [] [] [] xs kos es grade fieldTypes fieldUses typeMults typing useMults use of
                                            TypedAppliedArm targetType targetUse targetBound ->
                                                case (applyOrdSlotOrder slots selected xs kos es, eraseCaseArm slots selected xs kos es fieldTypes (gadtRetSlotsReady slots grs fieldTypes)) of
                                                    (Refl, (Refl, ready)) ->
                                                        LiveNeedStep
                                                            (TyCoApp targetType link)
                                                            (TUOCoApp targetUse)
                                                            (subCtxTrans targetBound (subCtxAdd (subCtxRefl (scaleCtx m fieldBudget)) armBound))
                                                            (NCaseR ready (eraseLookup alts arm))

-- | Select the retained arm, apply the lifted fields, then apply its refinement.
preserveNeedCaseRFields ::
    foreach (sig :: Sig) (m :: Mult) (q :: Ty) (d :: Nat) (i :: Nat) (ts :: List Ty) (slots :: List Slot) (es :: List Expr) (idx :: Ty) (co :: Co) (r :: Ty) (alts :: List Expr) ->
    MultOfTy (lenCtx g) q m ->
    LookupAlg sig d ks cs ->
    KArgs sig g ts ks [] ->
    Lookup cs i (MkCon slots) ->
    Lookup alts i arm ->
    SlotsOk sig g slots [] [] es (tyArgs (revTys ts)) ->
    TypedSlotsUsageOk sig g slots [] [] es (tyArgs (revTys ts)) ds ->
    CoHas sig g co idx (TPro d i ts (reflects es)) ->
    AltsROk sig g q alts cs ts idx d Zero r ->
    TypedAltsRUsageOk sig g q alts cs ts idx d Zero r da ->
    LiveNeedStep sig g (ECaseR q idx (ECon d i ts (slotOrder slots) [] [] es) co r alts) (ECoApp (applyOrd (slotOrder slots) arm [] [] es) co) r (addCtx (scaleCtx m ds) da)
preserveNeedCaseRFields sig m q d i ts slots es idx co r alts grade _ _ con arm fieldTypes fieldUses link armTypes armUses =
    case plusZeroR i of
        Refl -> case substShiftTy Zero (coerRepl co) r of
            Refl -> case lookupTypedRetainedArm Zero i con arm armTypes armUses of
                TypedRetainedArmGadt (NonVanillaRetSlots _ h) _ _ _ _ _ -> case hasExOrEqImpossibleNil h fieldTypes of {}
                TypedRetainedArm fields typeMults typing useMults use armBound ->
                    case (lookupVal alts arm, fieldsMultsVal slots fields) of
                        (Is selected, Is2 mpis fs) ->
                            let env = tyArgs (revTys ts)
                             in case (fieldMultsPis q mpis env typeMults, fieldMultsPis q mpis env useMults, sameLenR (typedSlotsUsageLen fieldUses)) of
                                    (Is typePis, Is usePis, Is fieldBudget) ->
                                        case applyTypedRetainedFields sig m q slots mpis fs typePis usePis fields selected env idx d i ts r [] es grade fieldTypes fieldUses typeMults typing useMults use of
                                            TypedAppliedArm targetType targetUse targetBound ->
                                                case eraseCaseArm slots selected [] [] es fieldTypes (liftedCaseReady fields fieldTypes) of
                                                    (Refl, ready) ->
                                                        LiveNeedStep
                                                            (TyCoApp targetType link)
                                                            (TUOCoApp targetUse)
                                                            (subCtxTrans targetBound (subCtxAdd (subCtxRefl (scaleCtx m fieldBudget)) armBound))
                                                            (NCaseR ready (eraseLookup alts arm))

-- | Select a nullary retained arm and apply the original index proof.
preserveNeedCaseRNullary ::
    foreach (g :: List Entry) (m :: Mult) (i :: Nat) (co :: Co) (r :: Ty) (alts :: List Expr) ->
    MultOfTy (lenCtx g) q m ->
    LookupAlg sig d ks cs ->
    KArgs sig g ts ks [] ->
    Lookup cs i (MkCon []) ->
    Lookup alts i arm ->
    CoHas sig g co idx (TPro d i ts []) ->
    AltsROk sig g q alts cs ts idx d Zero r ->
    TypedAltsRUsageOk sig g q alts cs ts idx d Zero r bound ->
    LiveNeedStep sig g (ECaseR q idx (ECon d i ts [] [] [] []) co r alts) (ECoApp arm co) r (addCtx (scaleCtx m (zeroCtx g)) bound)
preserveNeedCaseRNullary g m i co r alts _ _ _ con arm link armTypes armUse =
    case scaleZeroCtx m g of
        Refl -> case addCtxZeroL (typedAltsRUsageLen armUse) of
            Refl -> case plusZeroR i of
                Refl -> case substShiftTy Zero (coerRepl co) r of
                    Refl -> case lookupTypedRetainedArm Zero i con arm armTypes armUse of
                        TypedRetainedArm FieldsOfNil FieldMultsNil typing FieldMultsNil use bound -> LiveNeedStep (TyCoApp typing link) (TUOCoApp use) bound (NCaseR ReadyEnd (eraseLookup alts arm))
                        TypedRetainedArmGadt (NonVanillaRetSlots _ h) _ _ _ _ _ -> case h of {}

-- | Charge a field application using the function's normalized endpoint.
applyFieldUsage ::
    foreach (t :: Ty) (e :: Expr) (mp :: Mult) ->
    FunView t tm annotation a b ->
    MultOfTy (lenCtx g) annotation mp ->
    TypedUsageOk sig g arm t da ->
    TypedUsageOk sig g e a de ->
    TypedUsageOk sig g (EApp arm e) (instTm b e) (addCtx da (scaleCtx mp de))
applyFieldUsage (TArr _ _ _ _ _ _ b) e mp OrdinaryFun grade arm field =
    case substShiftTy Zero (termRepl e) b of
        Refl -> TUOApp (Is mp) grade arm field
applyFieldUsage (TPi _ _ _ _ _) _ mp RetainedFun grade arm field = TUOAppR (Is mp) grade arm field

{- | Apply an ordinary arm to lifted fields. The next field can depend on
the value of the current field. The arm prefix keeps its application grades.
-}
applyTypedOrdinarySlots ::
    foreach (sig :: Sig) (m :: Mult) (q :: Ty) (slots :: List Slot) (typePis :: List Ty) (usePis :: List Ty) ->
    foreach (arm :: Expr) (env :: List Arg) (hrT :: Ty) (hrU :: Ty) (r :: Ty) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    MultOfTy (lenCtx g) q m ->
    SlotsOk sig g slots xs kos es env ->
    TypedSlotsUsageOk sig g slots xs kos es env ds ->
    SlotMultsOk q slots env typePis ->
    HasType sig g arm (galtTyH slots typePis env hrT r) ->
    SlotMultsOk q slots env usePis ->
    TypedUsageOk sig g arm (galtTyH slots usePis env hrU r) da ->
    FieldsReady ELit (slotOrder slots) es ->
    TypedAppliedArm sig g (applySlots slots arm xs kos es) r (addCtx (scaleCtx m ds) da)
applyTypedOrdinarySlots _ m _ [] [] [] _ _ _ _ _ [] [] [] _ SlotsNil (TSUNil (Is g)) SlotMultsNil typing SlotMultsNil use ReadyEnd =
    case scaleZeroCtx m g of
        Refl -> case addCtxZeroL (typedUsageLen use) of
            Refl -> case sameLenR (typedUsageLen use) of
                Is budget -> TypedAppliedArm typing use (subCtxRefl budget)
applyTypedOrdinarySlots sig m q (SField _ fieldTy : slots) (typePi : typePis) (usePi : usePis) arm env hrT hrU r xs kos (e : es) grade (SlotsField _ typing restTypes) (TSUField (Is p) fieldMult use restUses) (SlotMultsField _ typeRest) armType (SlotMultsField productGrade useRest) armUse ready =
    let canon = typedCanon sig e typing
     in case ( substGAltTyHEnv Zero (RANom (CoRefl unitBody)) e canon slots typePis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero hrT) (shiftTy Zero r)
             , substGAltTyHEnv Zero (RANom (CoRefl unitBody)) e canon slots usePis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero hrU) (shiftTy Zero r)
             , substShiftArgs Zero (termRepl e) env
             , substShiftTy Zero (termRepl e) q
             , substShiftTy Zero (termRepl e) hrT
             , substShiftTy Zero (termRepl e) hrU
             , substShiftTy Zero (termRepl e) r
             ) of
            (Refl, Refl, Refl, Refl, Refl, Refl, Refl) ->
                case fieldGrade m p grade fieldMult productGrade of
                    FieldGrade mp armMult subGrade ->
                        case applyTypedOrdinarySlots
                            sig
                            m
                            q
                            slots
                            (substSlotPis Zero (termRepl e) slots typePis)
                            (substSlotPis Zero (termRepl e) slots usePis)
                            (EApp arm e)
                            (ArgTy (reflect e) : env)
                            hrT
                            hrU
                            r
                            xs
                            kos
                            es
                            grade
                            restTypes
                            restUses
                            (substSlotMultsOk Zero (RANom (CoRefl unitBody)) e canon (shiftTy Zero q) slots (ArgTy (TVar Zero) : shiftArgs Zero env) typeRest)
                            (applyFunction (mkRetFunH ModeP Required typePi (galtTyHead slots hrT) (substParamsD Zero env fieldTy) (galtTyH slots typePis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero hrT) (shiftTy Zero r))) e (retFunctionH ModeP Required typePi (galtTyHead slots hrT) (substParamsD Zero env fieldTy) (galtTyH slots typePis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero hrT) (shiftTy Zero r))) armType typing)
                            (substSlotMultsOk Zero (RANom (CoRefl unitBody)) e canon (shiftTy Zero q) slots (ArgTy (TVar Zero) : shiftArgs Zero env) useRest)
                            (applyFieldUsage (mkRetFunH ModeP Required usePi (galtTyHead slots hrU) (substParamsD Zero env fieldTy) (galtTyH slots usePis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero hrU) (shiftTy Zero r))) e mp (retFunctionH ModeP Required usePi (galtTyHead slots hrU) (substParamsD Zero env fieldTy) (galtTyH slots usePis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero hrU) (shiftTy Zero r))) armMult armUse use)
                            (caseReadyAfterLazy ready) of
                            TypedAppliedArm targetType targetUse subRest ->
                                TypedAppliedArm targetType targetUse (subCtxTrans subRest (fieldApplicationBound m p mp subGrade use restUses armUse))
applyTypedOrdinarySlots sig m q (SEx k : slots) typePis usePis arm env hrT hrU r (x : xs) kos es grade (SlotsEx kx restTypes) (TSUEx restUses) (SlotMultsEx typeRest) armType (SlotMultsEx useRest) armUse ready =
    case kindedCanon x kx of
        Refl -> case ( substGAltTyHEnv Zero (RANom (CoRefl unitBody)) (unreflect x) Refl slots typePis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero hrT) (shiftTy Zero r)
                     , substGAltTyHEnv Zero (RANom (CoRefl unitBody)) (unreflect x) Refl slots usePis (ArgTy (TVar Zero) : shiftArgs Zero env) (shiftTy Zero hrU) (shiftTy Zero r)
                     , substShiftArgs Zero (typeRepl x) env
                     , substShiftTy Zero (typeRepl x) q
                     , substShiftTy Zero (typeRepl x) hrT
                     , substShiftTy Zero (typeRepl x) hrU
                     , substShiftTy Zero (typeRepl x) r
                     ) of
            (Refl, Refl, Refl, Refl, Refl, Refl, Refl) ->
                applyTypedOrdinarySlots
                    sig
                    m
                    q
                    slots
                    (substSlotPis Zero (typeRepl x) slots typePis)
                    (substSlotPis Zero (typeRepl x) slots usePis)
                    (ETApp arm x)
                    (ArgTy x : env)
                    hrT
                    hrU
                    r
                    xs
                    kos
                    es
                    grade
                    restTypes
                    restUses
                    (substSlotMultsOk Zero (RANom (CoRefl unitBody)) (unreflect x) Refl (shiftTy Zero q) slots (ArgTy (TVar Zero) : shiftArgs Zero env) typeRest)
                    (TyTApp armType kx)
                    (substSlotMultsOk Zero (RANom (CoRefl unitBody)) (unreflect x) Refl (shiftTy Zero q) slots (ArgTy (TVar Zero) : shiftArgs Zero env) useRest)
                    (TUOTApp armUse)
                    (caseReadyAfterEx k slots ready)
applyTypedOrdinarySlots sig m q (SEq _ _ (MkEqn _ _) : slots) typePis usePis arm env hrT hrU r xs (RANom co : kos) es grade (SlotsEq dc restTypes) (TSUEq restUses) (SlotMultsEq typeRest) armType (SlotMultsEq useRest) armUse ready =
    case ( substGAltTyHEnv Zero (RANom co) (ETy unitBody) Refl slots typePis (ArgCo (CoVar Zero) : shiftArgs Zero env) (shiftTy Zero hrT) (shiftTy Zero r)
         , substGAltTyHEnv Zero (RANom co) (ETy unitBody) Refl slots usePis (ArgCo (CoVar Zero) : shiftArgs Zero env) (shiftTy Zero hrU) (shiftTy Zero r)
         , substShiftArgs Zero (coerRepl co) env
         , substShiftTy Zero (coerRepl co) q
         , substShiftTy Zero (coerRepl co) hrT
         , substShiftTy Zero (coerRepl co) hrU
         , substShiftTy Zero (coerRepl co) r
         ) of
        (Refl, Refl, Refl, Refl, Refl, Refl, Refl) ->
            applyTypedOrdinarySlots
                sig
                m
                q
                slots
                (substSlotPis Zero (coerRepl co) slots typePis)
                (substSlotPis Zero (coerRepl co) slots usePis)
                (ECoApp arm co)
                (ArgCo co : env)
                hrT
                hrU
                r
                xs
                kos
                es
                grade
                restTypes
                restUses
                (substSlotMultsOk Zero (RANom co) (ETy unitBody) Refl (shiftTy Zero q) slots (ArgCo (CoVar Zero) : shiftArgs Zero env) typeRest)
                (TyCoApp armType dc)
                (substSlotMultsOk Zero (RANom co) (ETy unitBody) Refl (shiftTy Zero q) slots (ArgCo (CoVar Zero) : shiftArgs Zero env) useRest)
                (TUOCoApp armUse)
                (caseReadyAfterErased EraseCo ready)
applyTypedOrdinarySlots sig m q (SEqR (MkEqn _ _) : slots) typePis usePis arm env hrT hrU r xs (RARep co : kos) es grade (SlotsEqR dc restTypes) (TSUEqR restUses) (SlotMultsEqR typeRest) armType (SlotMultsEqR useRest) armUse ready =
    case ( substGAltTyHEnv Zero (RARep co) (ETy unitBody) Refl slots typePis (shiftArgs Zero env) (shiftTy Zero hrT) (shiftTy Zero r)
         , substGAltTyHEnv Zero (RARep co) (ETy unitBody) Refl slots usePis (shiftArgs Zero env) (shiftTy Zero hrU) (shiftTy Zero r)
         , substShiftArgs Zero (repRepl co) env
         , substShiftTy Zero (repRepl co) q
         , substShiftTy Zero (repRepl co) hrT
         , substShiftTy Zero (repRepl co) hrU
         , substShiftTy Zero (repRepl co) r
         ) of
        (Refl, Refl, Refl, Refl, Refl, Refl, Refl) ->
            applyTypedOrdinarySlots
                sig
                m
                q
                slots
                (substSlotPis Zero (repRepl co) slots typePis)
                (substSlotPis Zero (repRepl co) slots usePis)
                (ECoAppR arm co)
                env
                hrT
                hrU
                r
                xs
                kos
                es
                grade
                restTypes
                restUses
                (substSlotMultsOk Zero (RARep co) (ETy unitBody) Refl (shiftTy Zero q) slots (shiftArgs Zero env) typeRest)
                (TyCoAppR armType dc)
                (substSlotMultsOk Zero (RARep co) (ETy unitBody) Refl (shiftTy Zero q) slots (shiftArgs Zero env) useRest)
                (TUOCoAppR armUse)
                (caseReadyAfterErased EraseCo ready)
applyTypedOrdinarySlots sig m q (SPrimField primitive : slots) typePis usePis arm env hrT hrU r xs kos (e : es) grade (SlotsPrim typing restTypes) (TSUPrim use restUses) (SlotMultsPrim typeRest) armType (SlotMultsPrim useRest) armUse ready =
    case caseReadyAfterPrim ready of
        ReadyPrimitive tailReady -> case e of
            ELit lit -> case (typing, use) of
                (TyLit, TUOLit (Is g)) ->
                    case scaleZeroCtx MMany g of
                        Refl -> case (addCtxZeroL (typedSlotsUsageLen restUses), addCtxZeroR (typedUsageLen armUse)) of
                            (Refl, Refl) ->
                                applyTypedOrdinarySlots
                                    sig
                                    m
                                    q
                                    slots
                                    typePis
                                    usePis
                                    (EApp arm (ELam ModeP TMultMany TMatchability (ELit lit)))
                                    env
                                    hrT
                                    hrU
                                    r
                                    xs
                                    kos
                                    es
                                    grade
                                    restTypes
                                    restUses
                                    typeRest
                                    (TyApp armType (TyLam KMultMany icrLifted KMatchability TyLit (fTyTPrim primitive) (primitiveResult primitive)))
                                    useRest
                                    (TUOApp (Is MMany) MOMany armUse (TUOLam (Is MMany) MOMany (Is (TTypeHead SortType (primRepTy primitive))) (TUOLit (Is (ETerm TMatchability : g))) subUsageZeroMany))
                                    tailReady
applyTypedOrdinarySlots sig m q (SSizeOrd _ _ _ _ : slots) typePis usePis arm env hrT hrU r xs (RASizeOrd ev : kos) es grade (SlotsSizeOrd evidence restTypes) (TSUSizeOrd restUses) (SlotMultsSizeOrd typeRest) armType (SlotMultsSizeOrd useRest) armUse ready =
    applyTypedOrdinarySlots
        sig
        m
        q
        slots
        typePis
        usePis
        (ESizeOrdApp arm ev)
        env
        hrT
        hrU
        r
        xs
        kos
        es
        grade
        restTypes
        restUses
        typeRest
        (TySizeOrdApp armType evidence)
        useRest
        (TUOSizeOrdApp armUse)
        (caseReadyAfterErased EraseCo ready)
applyTypedOrdinarySlots _ _ _ [] [] [] _ _ _ _ _ (_ : _) _ _ _ ok _ _ _ _ _ _ = case ok of {}
applyTypedOrdinarySlots _ _ _ [] [] [] _ _ _ _ _ [] (_ : _) _ _ ok _ _ _ _ _ _ = case ok of {}
applyTypedOrdinarySlots _ _ _ [] [] [] _ _ _ _ _ [] [] (_ : _) _ ok _ _ _ _ _ _ = case ok of {}
applyTypedOrdinarySlots _ _ _ (SField _ _ : _) [] _ _ _ _ _ _ _ _ _ _ _ _ fm _ _ _ _ = case fm of {}
applyTypedOrdinarySlots _ _ _ (SField _ _ : _) (_ : _) [] _ _ _ _ _ _ _ _ _ _ _ _ _ fm _ _ = case fm of {}
applyTypedOrdinarySlots _ _ _ (SField _ _ : _) (_ : _) (_ : _) _ _ _ _ _ _ _ [] _ ok _ _ _ _ _ _ = case ok of {}
applyTypedOrdinarySlots _ _ _ (SEx _ : _) _ _ _ _ _ _ _ [] _ _ _ ok _ _ _ _ _ _ = case ok of {}
applyTypedOrdinarySlots _ _ _ (SEq _ _ _ : _) _ _ _ _ _ _ _ _ [] _ _ ok _ _ _ _ _ _ = case ok of {}
applyTypedOrdinarySlots _ _ _ (SEqR _ : _) _ _ _ _ _ _ _ _ [] _ _ ok _ _ _ _ _ _ = case ok of {}
applyTypedOrdinarySlots _ _ _ (SPrimField _ : _) _ _ _ _ _ _ _ _ _ [] _ ok _ _ _ _ _ _ = case ok of {}
applyTypedOrdinarySlots _ _ _ (SSizeOrd _ _ _ _ : _) _ _ _ _ _ _ _ _ [] _ _ ok _ _ _ _ _ _ = case ok of {}

-- | Select the ordinary arm and apply its lifted fields in telescope order.
preserveNeedCaseFields ::
    foreach (sig :: Sig) (m :: Mult) (q :: Ty) (ts :: List Ty) (slots :: List Slot) (es :: List Expr) (hr :: Ty) (r :: Ty) (alts :: List Expr) ->
    MultOfTy (lenCtx g) q m ->
    LookupAlg sig d ks cs ->
    KArgs sig g ts ks [] ->
    Lookup cs i (MkCon slots) ->
    Lookup alts i arm ->
    FieldsOf slots mpis fs ->
    SlotsOk sig g slots [] [] es (tyArgs (revTys ts)) ->
    TypedSlotsUsageOk sig g slots [] [] es (tyArgs (revTys ts)) ds ->
    AltsOk sig g q alts cs ts hr r ->
    TypedAltsUsageOk sig g q alts cs ts hr r da ->
    LiveNeedStep sig g (ECase q (ECon d i ts (slotOrder slots) [] [] es) r alts) (applyOrd (slotOrder slots) arm [] [] es) r (addCtx (scaleCtx m ds) da)
preserveNeedCaseFields sig m q ts slots es hr r alts grade decl args con arm fields fieldTypes =
    preserveNeedCaseSlots sig m q ts slots [] [] es hr r alts grade decl args con arm (liftedCaseReady fields fieldTypes) fieldTypes

-- | Select the ordinary arm and apply its arguments in telescope order.
preserveNeedCaseSlots ::
    foreach (sig :: Sig) (m :: Mult) (q :: Ty) (ts :: List Ty) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (hr :: Ty) (r :: Ty) (alts :: List Expr) ->
    MultOfTy (lenCtx g) q m ->
    LookupAlg sig d ks cs ->
    KArgs sig g ts ks [] ->
    Lookup cs i (MkCon slots) ->
    Lookup alts i arm ->
    FieldsReady ELit (slotOrder slots) es ->
    SlotsOk sig g slots xs kos es (tyArgs (revTys ts)) ->
    TypedSlotsUsageOk sig g slots xs kos es (tyArgs (revTys ts)) ds ->
    AltsOk sig g q alts cs ts hr r ->
    TypedAltsUsageOk sig g q alts cs ts hr r da ->
    LiveNeedStep sig g (ECase q (ECon d i ts (slotOrder slots) xs kos es) r alts) (applyOrd (slotOrder slots) arm xs kos es) r (addCtx (scaleCtx m ds) da)
preserveNeedCaseSlots sig m q ts slots xs kos es hr r alts =
    preserveNeedCaseSlotsH sig m q ts slots xs kos es hr hr r alts

-- | Select the ordinary arm and apply its arguments with independent result heads.
preserveNeedCaseSlotsH ::
    foreach (sig :: Sig) (m :: Mult) (q :: Ty) (ts :: List Ty) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (hrT :: Ty) (hrU :: Ty) (r :: Ty) (alts :: List Expr) ->
    MultOfTy (lenCtx g) q m ->
    LookupAlg sig d ks cs ->
    KArgs sig g ts ks [] ->
    Lookup cs i (MkCon slots) ->
    Lookup alts i arm ->
    FieldsReady ELit (slotOrder slots) es ->
    SlotsOk sig g slots xs kos es (tyArgs (revTys ts)) ->
    TypedSlotsUsageOk sig g slots xs kos es (tyArgs (revTys ts)) ds ->
    AltsOk sig g q alts cs ts hrT r ->
    TypedAltsUsageOk sig g q alts cs ts hrU r da ->
    LiveNeedStep sig g (ECase q (ECon d i ts (slotOrder slots) xs kos es) r alts) (applyOrd (slotOrder slots) arm xs kos es) r (addCtx (scaleCtx m ds) da)
preserveNeedCaseSlotsH sig m q ts slots xs kos es hrT hrU r alts grade _ _ con arm ready fieldTypes fieldUses armTypes armUses =
    case lookupTypedOrdinaryArm con arm armTypes armUses of
        TypedOrdinaryArm typeMults typing useMults use armBound ->
            case lookupVal alts arm of
                Is selected ->
                    let env = tyArgs (revTys ts)
                     in case (slotMultsPis q slots env typeMults, slotMultsPis q slots env useMults, sameLenR (typedSlotsUsageLen fieldUses)) of
                            (Is typePis, Is usePis, Is fieldBudget) ->
                                case applyTypedOrdinarySlots sig m q slots typePis usePis selected env hrT hrU r xs kos es grade fieldTypes fieldUses typeMults typing useMults use ready of
                                    TypedAppliedArm targetType targetUse targetBound ->
                                        case (applyOrdSlotOrder slots selected xs kos es, eraseCaseArm slots selected xs kos es fieldTypes ready) of
                                            (Refl, (Refl, runtimeReady)) ->
                                                LiveNeedStep
                                                    targetType
                                                    targetUse
                                                    (subCtxTrans targetBound (subCtxAdd (subCtxRefl (scaleCtx m fieldBudget)) armBound))
                                                    (NCase runtimeReady (eraseLookup alts arm))

-- | Keep the retained index and use a checked link to the new scrutinee.
preserveNeedCaseRScrut ::
    foreach (m :: Mult) ->
    HasKind sig g q (KVal TMultiplicity) ->
    MultOfTy (lenCtx g) q m ->
    LookupAlg sig d ks cs ->
    KArgs sig g ts ks [] ->
    HasKind sig g idx (KVal (tConApp d ts)) ->
    CoHas sig g co idx (reflect scrut) ->
    CoHas sig g link (reflect scrut) (reflect scrut') ->
    HasKind sig g r KType ->
    AltsROk sig g q alts cs ts idx d Zero r ->
    TypedAltsRUsageOk sig g q alts cs ts idx d Zero r da ->
    LiveNeedStep sig g scrut scrut' (tConApp d ts) ds ->
    LiveNeedStep sig g (ECaseR q idx scrut co r alts) (ECaseR q idx scrut' (CoTrans co link) r alts) r (addCtx (scaleCtx m ds) da)
preserveNeedCaseRScrut m kq grade l ka ki old link kr arms armUse (LiveNeedStep typing use bound edge) =
    case sameLenR (typedAltsRUsageLen armUse) of
        Is da ->
            LiveNeedStep
                (TyCaseR kq typing ki (CTrans old link) l ka kr arms)
                (TUOCaseR (Is m) grade l use armUse)
                (subCtxAdd (subCtxScaleBF m m (typedUsageBF use) SMRefl bound) (subCtxRefl da))
                (NCaseRScrut edge)

-- | Step the matchability test without changing either branch.
preserveNeedCaseMatchScrut ::
    foreach (m :: Mult) ->
    RuntimeType sig g hr r ->
    HasType sig g yes r ->
    HasType sig g no r ->
    TypedUsageOk sig g yes r dy ->
    TypedUsageOk sig g no r dn ->
    LiveNeedStep sig g scrut scrut' TMatchability ds ->
    LiveNeedStep sig g (ECaseMatch scrut r yes no) (ECaseMatch scrut' r yes no) r (addCtx (scaleCtx m ds) (supCtx dy dn))
preserveNeedCaseMatchScrut m kr yes no yesUse noUse (LiveNeedStep typing use bound edge) =
    case sameLenR (supCtxLen (typedUsageLen yesUse) (typedUsageLen noUse)) of
        Is da ->
            LiveNeedStep
                (TyCaseMatch typing kr yes no)
                (TUOCaseMatch (Is m) use yesUse noUse)
                (subCtxAdd (subCtxScaleBF m m (typedUsageBF use) SMRefl bound) (subCtxRefl da))
                (NCaseScrut edge)

-- | A Matchable scrutinee selects the first arm within the joined budget.
preserveNeedCaseMatchM ::
    foreach (g :: List Entry) (m :: Mult) ->
    HasType sig g yes r ->
    TypedUsageOk sig g yes r dy ->
    TypedUsageOk sig g no r dn ->
    LiveNeedStep sig g (ECaseMatch (EMatch Matchable) r yes no) yes r (addCtx (scaleCtx m (zeroCtx g)) (supCtx dy dn))
preserveNeedCaseMatchM g m typing yes no =
    let lenY = typedUsageLen yes
        lenN = typedUsageLen no
     in case scaleZeroCtx m g of
            Refl -> case addCtxZeroL (supCtxLen lenY lenN) of
                Refl -> LiveNeedStep typing yes (subCtxSupL (sameLenTrans (sameLenSym lenY) lenN)) (NCase ReadyEnd LHere)

-- | An Unmatchable scrutinee selects the second arm within the joined budget.
preserveNeedCaseMatchU ::
    foreach (g :: List Entry) (m :: Mult) ->
    HasType sig g no r ->
    TypedUsageOk sig g yes r dy ->
    TypedUsageOk sig g no r dn ->
    LiveNeedStep sig g (ECaseMatch (EMatch Unmatchable) r yes no) no r (addCtx (scaleCtx m (zeroCtx g)) (supCtx dy dn))
preserveNeedCaseMatchU g m typing yes no =
    let lenY = typedUsageLen yes
        lenN = typedUsageLen no
     in case scaleZeroCtx m g of
            Refl -> case addCtxZeroL (supCtxLen lenY lenN) of
                Refl -> LiveNeedStep typing no (subCtxSupR (sameLenTrans (sameLenSym lenY) lenN)) (NCase ReadyEnd (LThere LHere))

-- | The binder-free expression forms used by the literal substitution proof.
type LitBranchForm :: Expr -> Type
data LitBranchForm arm where
    LitBranchVar :: foreach (x :: Nat) -> LitBranchForm (EVar x)
    LitBranchValue :: LitBranchForm (ELit b)
    LitBranchAdd :: LitBranchForm a -> LitBranchForm b -> LitBranchForm (EIntAdd w a b)

-- | The kernel substitution for the observed primitive binder.
literalSubst ::
    foreach (l :: PrimLit) ->
    SubstAt sig Zero (ETerm (TPrim (litType l)) : g) g (RANom (CoRefl unitBody)) (ELit l) (ETerm (TPrim (litType l)))
literalSubst l = SZ (Is (ETerm (TPrim (litType l)))) (HitTerm (Is (ELit l)) TyLit)

-- | Substitute the literal and retain exactly the charges of the outer variables.
openLiteralUse ::
    foreach (g :: List Entry) (l :: PrimLit) ->
    LitBranchForm arm ->
    TypedUsageOk sig (ETerm (TPrim (litType l)) : g) arm a (d0 : d) ->
    TypedUsageOk sig g (substE Zero (termRepl (ELit l)) arm) (substTy Zero (termRepl (ELit l)) a) d
openLiteralUse g _ (LitBranchVar Zero) (TUOVar _ _ EHere) = TUOLit (Is g)
openLiteralUse _ _ (LitBranchVar Zero) (TUOVarR _ _ bad) = case bad of {}
openLiteralUse _ _ (LitBranchVar Zero) (TUOVarTR _ _ bad) = case bad of {}
openLiteralUse g l (LitBranchVar (Succ x)) (TUOVar _ _ old) =
    case lookupSubst (ETerm (TPrim (litType l)) : g) (literalSubst l) old of
        LSMiss ThZ new -> TUOVar (Is g) (Is x) new
openLiteralUse g l (LitBranchVar (Succ x)) (TUOVarR _ _ old) =
    case lookupSubst (ETerm (TPrim (litType l)) : g) (literalSubst l) old of
        LSMiss ThZ new -> TUOVarR (Is g) (Is x) new
openLiteralUse g l (LitBranchVar (Succ x)) (TUOVarTR _ _ old) =
    case lookupSubst (ETerm (TPrim (litType l)) : g) (literalSubst l) old of
        LSMiss ThZ new -> TUOVarTR (Is g) (Is x) new
openLiteralUse g _ LitBranchValue (TUOLit _) = TUOLit (Is g)
openLiteralUse g l (LitBranchAdd a b) (TUOIntAdd ua ub) =
    case typedUsageLen ua of
        SameLenCons _ _ _ -> case typedUsageLen ub of
            SameLenCons _ _ _ -> TUOIntAdd (openLiteralUse g l a ua) (openLiteralUse g l b ub)

-- | An erased application removes an entry of one of these four forms.
type ErasedHead :: Entry -> Type
data ErasedHead entry where
    ErasedType :: ErasedHead (EType k)
    ErasedCo :: ErasedHead (ECoer l r)
    ErasedCoR :: ErasedHead (ECoerR l r)
    ErasedOrder :: ErasedHead (ESizeOrd p)

-- | A checked substitution removes one zero from the all-zero usage.
dropZeroUsage ::
    SubstAt sig c g g' k0 e0 h ->
    removeAt c (zeroCtx g) :~: zeroCtx g'
dropZeroUsage (SZ _ _) = Refl
dropZeroUsage (SS _ _ inner) = case dropZeroUsage inner of Refl -> Refl

-- | The surviving variable's single use moves to its new index.
dropSingleUsage ::
    SubstAt sig c g g' k0 e0 h ->
    Thick c x y ->
    removeAt c (singleCtx g x) :~: singleCtx g' y
dropSingleUsage (SZ _ _) ThZ = Refl
dropSingleUsage (SS _ _ inner) ThS0 = case dropZeroUsage inner of Refl -> Refl
dropSingleUsage (SS _ _ inner) (ThSS w) = case dropSingleUsage inner w of Refl -> Refl

-- | A term lookup survives the removal of an erased entry.
type OpenTermLookup :: Nat -> Repl -> List Entry -> List Entry -> Nat -> Entry -> Type
data OpenTermLookup c replacement g g' x en where
    OpenTermLookup ::
        forall {c} {replacement} {g} {g'} {x} {en}.
        foreach (y :: Nat) ->
        LookupEntry g' y (substEntry c replacement en) ->
        substE c replacement (EVar x) :~: EVar y ->
        removeAt c (singleCtx g x) :~: singleCtx g' y ->
        OpenTermLookup c replacement g g' x en

-- | Use the checked context substitution to move an ordinary term lookup.
openTermLookup ::
    foreach (c :: Nat) (g :: List Entry) (g' :: List Entry) (x :: Nat) ->
    ErasedHead h ->
    SubstAt sig c g g' k0 e0 h ->
    (ErasedHead (substEntry c (cohEvidence k0 e0) en) -> Void) ->
    LookupEntry g x en ->
    OpenTermLookup c (cohEvidence k0 e0) g g' x en
openTermLookup c g g' x headEntry sub cannotBeErased at = case lookupSubst g sub at of
    LSHit Refl -> case cannotBeErased headEntry of {}
    LSMiss (w :: Thick cut ix surviving) new ->
        case Pair (thick c x) (thickOf w) :: (some (found :: Maybe Nat) | found :~: Just surviving) of
            Pair Nothing impossible -> case impossible of {}
            Pair (Just y) Refl -> case thickOf w of
                Refl -> OpenTermLookup y new Refl (dropSingleUsage sub w)

-- | Open the binder-free portion of the erased-application fragment at a cut.
openErasedBaseUseAt ::
    foreach (c :: Nat) (g :: List Entry) (g' :: List Entry) ->
    ErasedHead h ->
    SubstAt sig c g g' k0 e0 h ->
    LitBranchForm body ->
    TypedUsageOk sig g body a d ->
    TypedUsageOk sig g' (substE c (cohEvidence k0 e0) body) (substTy c (cohEvidence k0 e0) a) (removeAt c d)
openErasedBaseUseAt c g g' hd sub form use = case form of
    LitBranchVar x -> case use of
        TUOVar _ _ at -> case openTermLookup c g g' x hd sub (\bad -> case bad of {}) at of
            OpenTermLookup y new Refl Refl -> TUOVar (Is g') (Is y) new
        TUOVarR _ _ at -> case openTermLookup c g g' x hd sub (\bad -> case bad of {}) at of
            OpenTermLookup y new Refl Refl -> TUOVarR (Is g') (Is y) new
        TUOVarTR _ _ at -> case openTermLookup c g g' x hd sub (\bad -> case bad of {}) at of
            OpenTermLookup y new Refl Refl -> TUOVarTR (Is g') (Is y) new
    LitBranchValue -> case use of
        TUOLit _ -> case dropZeroUsage sub of
            Refl -> TUOLit (Is g')
    LitBranchAdd f x -> case use of
        TUOIntAdd uf ux -> case (sameLenR (typedUsageLen uf), sameLenR (typedUsageLen ux)) of
            (Is df, Is dx) -> case removeAtAddCtx c (sameLenTrans (sameLenSym (scaleCtxLen MMany (typedUsageLen uf))) (scaleCtxLen MMany (typedUsageLen ux))) of
                Refl -> case (removeAtScaleCtx c MMany df, removeAtScaleCtx c MMany dx) of
                    (Refl, Refl) -> TUOIntAdd (openErasedBaseUseAt c g g' hd sub f uf) (openErasedBaseUseAt c g g' hd sub x ux)

-- | A body formed from binder-free terms and erased applications.
type ErasedBetaForm :: Expr -> Type
data ErasedBetaForm body where
    ErasedBetaBase :: LitBranchForm body -> ErasedBetaForm body
    ErasedBetaTApp :: ErasedBetaForm f -> ErasedBetaForm (ETApp f t)
    ErasedBetaCoApp :: ErasedBetaForm f -> ErasedBetaForm (ECoApp f co)
    ErasedBetaCoAppR :: ErasedBetaForm f -> ErasedBetaForm (ECoAppR f co)
    ErasedBetaOrderApp :: ErasedBetaForm f -> ErasedBetaForm (ESizeOrdApp f ev)

-- | Recover a type from the binder-free part of the proof.
erasedBaseUseType ::
    foreach (g :: List Entry) (body :: Expr) ->
    LitBranchForm body ->
    TypedUsageOk sig g body a d ->
    Is a
erasedBaseUseType g body form use = case form of
    LitBranchVar _ -> case use of
        TUOVar _ _ at -> case entryAt g at of Is (ETerm a) -> Is a
        TUOVarR _ _ at -> case entryAt g at of Is (ERet a) -> Is a
        TUOVarTR _ _ at -> case entryAt g at of Is (ETypeR a) -> Is a
    LitBranchValue -> case body of
        ELit l -> case use of TUOLit _ -> Is (TPrim (litType l))
    LitBranchAdd _ _ -> case use of TUOIntAdd _ _ -> Is (TPrim PInt)

-- | Recover the precise source type from the admitted usage derivation.
erasedUseType ::
    foreach (g :: List Entry) (body :: Expr) ->
    ErasedBetaForm body ->
    TypedUsageOk sig g body a d ->
    Is a
erasedUseType g body form use = case form of
    ErasedBetaBase base -> erasedBaseUseType g body base use
    ErasedBetaTApp child -> case body of
        ETApp f t -> case use of
            TUOTApp inner -> case erasedUseType g f child inner of Is (TAll _ _ _ b) -> Is (instTy b t)
    ErasedBetaCoApp child -> case body of
        ECoApp f co -> case use of
            TUOCoApp inner -> case erasedUseType g f child inner of Is (TCoArr _ _ _ _ b) -> Is (instCo b co)
    ErasedBetaCoAppR child -> case body of
        ECoAppR f co -> case use of
            TUOCoAppR inner -> case erasedUseType g f child inner of Is (TCoArrR _ _ b) -> Is (instRCo b co)
    ErasedBetaOrderApp child -> case body of
        ESizeOrdApp f _ -> case use of
            TUOSizeOrdApp inner -> case erasedUseType g f child inner of Is (TSizeArr _ r) -> Is r

-- | Carry an erased substitution through a supported body at its actual cut.
openErasedUseAt ::
    foreach (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (body :: Expr) ->
    ErasedHead h ->
    SubstAt sig c g g' k0 e0 h ->
    unreflect (reflect e0) :~: e0 ->
    ErasedBetaForm body ->
    TypedUsageOk sig g body a d ->
    TypedUsageOk sig g' (substE c (cohEvidence k0 e0) body) (substTy c (cohEvidence k0 e0) a) (removeAt c d)
openErasedUseAt c g g' _ _ _ hd sub _ (ErasedBetaBase form) use = openErasedBaseUseAt c g g' hd sub form use
openErasedUseAt c g g' k0 e0 (ETApp f t) hd sub canon (ErasedBetaTApp form) (TUOTApp use) =
    case erasedUseType g f form use of
        Is (TAll _ _ _ b) -> case substSubstTy Zero c LEZero (cohEvidence k0 e0) (typeRepl t) b of
            Refl -> case substCohRepl c k0 e0 (CoRefl unitBody) (unreflect t) of
                Refl -> case substUnreflect c k0 e0 t canon of
                    Refl -> TUOTApp (openErasedUseAt c g g' k0 e0 f hd sub canon form use)
openErasedUseAt c g g' k0 e0 (ECoApp f co) hd sub canon (ErasedBetaCoApp form) (TUOCoApp use) =
    case erasedUseType g f form use of
        Is (TCoArr _ _ _ _ b) -> case substSubstTy Zero c LEZero (cohEvidence k0 e0) (coerRepl co) b of
            Refl -> TUOCoApp (openErasedUseAt c g g' k0 e0 f hd sub canon form use)
openErasedUseAt c g g' k0 e0 (ECoAppR f co) hd sub canon (ErasedBetaCoAppR form) (TUOCoAppR use) =
    case erasedUseType g f form use of
        Is (TCoArrR _ _ b) -> case substSubstTy Zero c LEZero (cohEvidence k0 e0) (repRepl co) b of
            Refl -> TUOCoAppR (openErasedUseAt c g g' k0 e0 f hd sub canon form use)
openErasedUseAt c g g' k0 e0 (ESizeOrdApp f _) hd sub canon (ErasedBetaOrderApp form) (TUOSizeOrdApp use) =
    TUOSizeOrdApp (openErasedUseAt c g g' k0 e0 f hd sub canon form use)

-- | In an erased beta the removed entry is the head of the context.
openErasedUse ::
    foreach (g :: List Entry) (h :: Entry) (k0 :: RArg) (e0 :: Expr) (body :: Expr) ->
    ErasedHead h ->
    SubstAt sig Zero (h : g) g k0 e0 h ->
    unreflect (reflect e0) :~: e0 ->
    ErasedBetaForm body ->
    TypedUsageOk sig (h : g) body a (d0 : d) ->
    TypedUsageOk sig g (substE Zero (cohEvidence k0 e0) body) (substTy Zero (cohEvidence k0 e0) a) d
openErasedUse g h k0 e0 body = openErasedUseAt Zero (h : g) g k0 e0 body

-- | Unbox a type lambda by substituting the original type argument.
preserveNeedTAppBeta ::
    foreach (sig :: Sig) (g :: List Entry) (k :: Kind) (t :: Ty) (body :: Expr) ->
    HasKind sig g t k ->
    HasType sig (EType k : g) body b ->
    TypedUsageOk sig (EType k : g) body b (UZero : d) ->
    ErasedBetaForm body ->
    LiveNeedStep sig g (ETApp (ETLam mode k body) t) (substE Zero (typeRepl t) body) (instTy b t) d
preserveNeedTAppBeta sig g k t body kind typing use form =
    let sub = SZ (Is (EType k)) (HitType (Is t) kind)
        targetUse = openErasedUse g (EType k) (RANom (CoRefl unitBody)) (unreflect t) body ErasedType sub (case kindedCanon t kind of Refl -> Refl) form use
     in case eraseSubst Zero (typeRepl t) body of
            Refl -> case irrelSubst Zero (eraseTerm (replE (typeRepl t))) body (AtIrrelType EHere) typing of
                Refl -> case sameLenR (typedUsageLen targetUse) of
                    Is bound ->
                        LiveNeedStep
                            (tySubst sig Zero (EType k : g) g (RANom (CoRefl unitBody)) (unreflect t) body sub typing)
                            targetUse
                            (subCtxRefl bound)
                            NUnbox

-- | Substitute a multiplicity level throughout a usage bound.
instantiateUsage :: Nat -> Mult -> UsageCtx -> UsageCtx
instantiateUsage _ _ [] = []
instantiateUsage level m (u : d) = substUsage level m u : instantiateUsage level m d

-- | Usage substitution commutes with the pointwise addition operation.
instantiateUsageAdd ::
    foreach (level :: Nat) (m :: Mult) (d :: UsageCtx) (e :: UsageCtx) ->
    instantiateUsage level m (addCtx d e) :~: addCtx (instantiateUsage level m d) (instantiateUsage level m e)
instantiateUsageAdd _ _ [] _ = Refl
instantiateUsageAdd _ _ (_ : _) [] = Refl
instantiateUsageAdd level m (u : d) (v : e) =
    case instantiateUsageAdd level m d e of
        Refl -> case u of
            UBot -> case v of UBot -> Refl; UZero -> Refl; UMult _ -> Refl
            UZero -> case v of UBot -> Refl; UZero -> Refl; UMult _ -> Refl
            UMult _ -> case v of UBot -> Refl; UZero -> Refl; UMult _ -> Refl

-- | Multiplicity substitution leaves a zero vector unchanged.
instantiateUsageZero ::
    forall a.
    foreach (level :: Nat) (m :: Mult) (g :: List a) ->
    instantiateUsage level m (zeroCtx g) :~: zeroCtx g
instantiateUsageZero _ _ [] = Refl
instantiateUsageZero level m (_ : g) = case instantiateUsageZero level m g of Refl -> Refl

-- | Multiplicity substitution leaves a single use unchanged.
instantiateUsageOne ::
    forall a.
    foreach (level :: Nat) (m :: Mult) (g :: List a) (x :: Nat) ->
    instantiateUsage level m (singleCtx g x) :~: singleCtx g x
instantiateUsageOne _ _ [] _ = Refl
instantiateUsageOne level m (_ : g) Zero = case instantiateUsageZero level m g of Refl -> Refl
instantiateUsageOne level m (_ : g) (Succ x) = case instantiateUsageOne level m g x of Refl -> Refl

-- | Scaling by Many removes every multiplicity variable from a usage vector.
instantiateUsageMany ::
    foreach (level :: Nat) (m :: Mult) (d :: UsageCtx) ->
    instantiateUsage level m (scaleCtx MMany d) :~: scaleCtx MMany d
instantiateUsageMany _ _ [] = Refl
instantiateUsageMany level m (u : d) = case instantiateUsageMany level m d of
    Refl -> case u of UBot -> Refl; UZero -> Refl; UMult _ -> Refl

-- | The usage of a supported base expression has no multiplicity variables.
instantiateErasedBaseUse ::
    foreach (level :: Nat) (m :: Mult) (g :: List Entry) ->
    LitBranchForm e ->
    TypedUsageOk sig g e a d ->
    instantiateUsage level m d :~: d
instantiateErasedBaseUse level m g form use = case form of
    LitBranchVar x -> case use of
        TUOVar _ _ _ -> instantiateUsageOne level m g x
        TUOVarR _ _ _ -> instantiateUsageOne level m g x
        TUOVarTR _ _ _ -> instantiateUsageOne level m g x
    LitBranchValue -> case use of
        TUOLit _ -> instantiateUsageZero level m g
    LitBranchAdd f x -> case use of
        TUOIntAdd uf ux ->
            case (sameLenR (typedUsageLen uf), sameLenR (typedUsageLen ux)) of
                (Is df, Is dx) -> case (instantiateUsageAdd level m (scaleCtx MMany df) (scaleCtx MMany dx), instantiateUsageMany level m df, instantiateUsageMany level m dx) of
                    (Refl, Refl, Refl) -> Refl

-- | Erased applications keep the usage of their function.
instantiateErasedUse ::
    foreach (level :: Nat) (m :: Mult) (g :: List Entry) ->
    ErasedBetaForm e ->
    TypedUsageOk sig g e a d ->
    instantiateUsage level m d :~: d
instantiateErasedUse level m g form use = case form of
    ErasedBetaBase body -> instantiateErasedBaseUse level m g body use
    ErasedBetaTApp f -> case use of TUOTApp uf -> instantiateErasedUse level m g f uf
    ErasedBetaCoApp f -> case use of TUOCoApp uf -> instantiateErasedUse level m g f uf
    ErasedBetaCoAppR f -> case use of TUOCoAppR uf -> instantiateErasedUse level m g f uf
    ErasedBetaOrderApp f -> case use of TUOSizeOrdApp uf -> instantiateErasedUse level m g f uf

-- | Scaling a nonzero entry uses the multiplicity product.
scaleMultUsage :: foreach (p :: Mult) (q :: Mult) -> uScale p (UMult q) :~: UMult (mMul p q)
scaleMultUsage MOne _ = Refl
scaleMultUsage MMany _ = Refl
scaleMultUsage (MVar _) _ = Refl
scaleMultUsage (MMul _ _) _ = Refl

-- | A product of substituted grades is bounded by the substituted original product.
instantiateUsageScale ::
    foreach (level :: Nat) (m :: Mult) (p :: Mult) ->
    BotFreeCtx d ->
    SubCtx (scaleCtx (substMult level m p) (instantiateUsage level m d)) (instantiateUsage level m (scaleCtx p d))
instantiateUsageScale _ _ _ BFCNil = SCNil
instantiateUsageScale level m p (BFCCons _ BFZero d) =
    case (uScaleZeroEq p, uScaleZeroEq (substMult level m p)) of
        (Refl, Refl) -> SCCons UZero UZero SUZero (instantiateUsageScale level m p d)
instantiateUsageScale level m p (BFCCons _ (BFMult q) d) =
    case (scaleMultUsage p q, scaleMultUsage (substMult level m p) (substMult level m q)) of
        (Refl, Refl) ->
            SCCons
                (UMult (mMul (substMult level m p) (substMult level m q)))
                (UMult (substMult level m (mMul p q)))
                (SUMult (subMultMulLub (substMult level m p) (substMult level m q) (subMultSubst level m (subMultMulL p q)) (subMultSubst level m (subMultMulR p q))))
                (instantiateUsageScale level m p d)

-- | A level matches itself in multiplicity substitution.
instantiateBoundLevel :: foreach (level :: Nat) (m :: Mult) -> substMult level m (MVar level) :~: m
instantiateBoundLevel level _ = case thickSame level of Refl -> Refl

{- | A bound multiplicity can change the charge of an ordinary application.
Instantiate its outer budget at the bound level before comparing usages.
-}
preserveNeedMultAppBeta ::
    foreach (sig :: Sig) (g :: List Entry) (t :: Ty) (m :: Mult) (f :: Expr) (x :: Expr) ->
    HasKind sig g t (KVal TMultiplicity) ->
    MultOfTy (lenCtx g) t m ->
    HasType sig (EType (KVal TMultiplicity) : g) f (TArr tm mf (TVar Zero) h1 h2 a r) ->
    HasType sig (EType (KVal TMultiplicity) : g) x a ->
    TypedUsageOk sig (EType (KVal TMultiplicity) : g) f (TArr tm mf (TVar Zero) h1 h2 a r) (UZero : df) ->
    TypedUsageOk sig (EType (KVal TMultiplicity) : g) x a (UZero : dx) ->
    ErasedBetaForm f ->
    ErasedBetaForm x ->
    LiveNeedStep
        sig
        g
        (ETApp (ETLam mode (KVal TMultiplicity) (EApp f x)) t)
        (substE Zero (typeRepl t) (EApp f x))
        (instTy r t)
        (instantiateUsage (lenCtx g) m (addCtx df (scaleCtx (MVar (lenCtx g)) dx)))
preserveNeedMultAppBeta sig g t m f x kind mult tf tx uf ux ff fx =
    preserveNeedMultArrowBeta sig g t m (TVar Zero) (MVar (lenCtx g)) f x kind mult (KVarT EHere (WKHeadVal (liftedResult KMultiplicity))) MOVar tf tx uf ux ff fx

-- | A valid de Bruijn index denotes a level strictly below the context depth.
multLevelLt ::
    foreach (depth :: Nat) (x :: Nat) ->
    LTNat x depth ->
    LTNat (subLevel depth x) depth
multLevelLt Zero _ bad = case bad of {}
multLevelLt (Succ depth) Zero _ = leToLtSucc (leRefl depth)
multLevelLt (Succ depth) (Succ x) (LESucc valid) = ltSuccR (multLevelLt depth x valid)

{- | Removing a de Bruijn index corresponds to removing its level.
The old index is scoped at depth d+1, and its survivor is at depth d.
-}
thickAtMultLevel ::
    foreach (d :: Nat) (c :: Nat) (x :: Nat) ->
    LE c d ->
    LTNat x (Succ d) ->
    Thick c x y ->
    thick (subLevel (Succ d) c) (subLevel (Succ d) x) :~: Just (subLevel d y)
thickAtMultLevel _ Zero Zero _ _ bad = case bad of {}
thickAtMultLevel d Zero (Succ x) _ (LESucc scoped) ThZ =
    thickLt d (subLevel d x) (multLevelLt d x scoped)
thickAtMultLevel Zero (Succ _) _ bad _ _ = case bad of {}
thickAtMultLevel (Succ d) (Succ c) Zero (LESucc cut) _ ThS0 =
    thickGt (subLevel (Succ d) c) d (invLESucc (multLevelLt (Succ d) c (leToLtSucc cut)))
thickAtMultLevel (Succ d) (Succ c) (Succ x) (LESucc cut) (LESucc scoped) (ThSS w) =
    thickAtMultLevel d c x cut scoped w

-- | A substitution removes one entry and its cut lies within the source context.
type MultGradeCut :: Nat -> List Entry -> List Entry -> Type
data MultGradeCut c g g' where
    MultGradeCut ::
        lenCtx g :~: Succ (lenCtx g') ->
        LE c (lenCtx g') ->
        MultGradeCut c g g'

-- | Obtain the depth relation from the checked substitution.
multGradeCut :: SubstAt sig c g g' k0 e0 h -> MultGradeCut c g g'
multGradeCut (SZ _ _) = MultGradeCut Refl LEZero
multGradeCut (SS _ _ sub) = case multGradeCut sub of
    MultGradeCut Refl cut -> MultGradeCut Refl (LESucc cut)

-- | In a grade, a lookup either names the removed variable or survives it.
instantiateLookupGrade ::
    foreach (c :: Nat) (g :: List Entry) (g' :: List Entry) (m :: Mult) (x :: Nat) ->
    SubstAt sig c g g' k0 e0 h ->
    MultOfTy (lenCtx g') (reflect e0) m ->
    LookupEntry g x en ->
    MultOfTy
        (lenCtx g')
        (substTy c (cohEvidence k0 e0) (TVar x))
        (substMult (subLevel (lenCtx g) c) m (MVar (subLevel (lenCtx g) x)))
instantiateLookupGrade c g g' m x sub arg at = case multGradeCut sub of
    MultGradeCut Refl cut -> case lookupSubst g sub at of
        LSHit _ -> case (thickSame c, instantiateBoundLevel (subLevel (lenCtx g) c) m) of
            (Refl, Refl) -> arg
        LSMiss w _ -> case (thickOf w, thickAtMultLevel (lenCtx g') c x cut (lookupEntryLtLen at) w) of
            (Refl, Refl) -> MOVar

-- | Recover a lookup from the bound already checked for this variable.
boundedGradeEntry ::
    foreach (g :: List Entry) (x :: Nat) ->
    LTNat x (lenCtx g) ->
    FoundEntry g x
boundedGradeEntry [] _ impossible = case impossible of {}
boundedGradeEntry (entry : _) Zero _ = FoundEntry (shiftEntry Zero entry) EHere
boundedGradeEntry (_ : g) (Succ x) (LESucc bound) =
    case boundedGradeEntry g x bound of
        FoundEntry entry at -> FoundEntry (shiftEntry Zero entry) (EThere at)

-- | Open a parsed grade using only the scope of its erased type.
openScopedGrade ::
    foreach (c :: Nat) (g :: List Entry) (g' :: List Entry) (m :: Mult) (p :: Ty) ->
    SubstAt sig c g g' k0 e0 h ->
    MultOfTy (lenCtx g') (reflect e0) m ->
    ScopedU (lenCtx g) (eraseTy p) ->
    MultOfTy (lenCtx g) p grade ->
    MultOfTy
        (lenCtx g')
        (substTy c (cohEvidence k0 e0) p)
        (substMult (subLevel (lenCtx g) c) m grade)
openScopedGrade _ _ _ _ TMultOne _ _ _ MOOne = MOOne
openScopedGrade _ _ _ _ TMultMany _ _ _ MOMany = MOMany
openScopedGrade c g g' m (TVar x) sub arg (SUVar bound) MOVar =
    case boundedGradeEntry g x bound of
        FoundEntry _ at -> instantiateLookupGrade c g g' m x sub arg at
openScopedGrade c g g' m (TMultMul p q) sub arg (SUNode (SUsCons (SUNom sp) (SUsCons (SUNom sq) SUsNil))) (MOMul gp gq) =
    MOMul (openScopedGrade c g g' m p sub arg sp gp) (openScopedGrade c g g' m q sub arg sq gq)

-- | Carry a checked multiplicity parse through an arbitrary scoped cut.
instantiateGradeAt ::
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (m :: Mult) (p :: Ty) ->
    SubstAt sig c g g' k0 e0 h ->
    MultOfTy (lenCtx g') (reflect e0) m ->
    HasKind sig g p (KVal TMultiplicity) ->
    MultOfTy (lenCtx g) p grade ->
    MultOfTy
        (lenCtx g')
        (substTy c (cohEvidence k0 e0) p)
        (substMult (subLevel (lenCtx g) c) m grade)
instantiateGradeAt sig c g g' m p sub arg kind =
    openScopedGrade c g g' m p sub arg (kindTyScopedU sig g p kind)

{- | Instantiate the usage bound of an ordinary application with a checked
arrow grade. The operands keep their usage vectors in the erased-beta fragment.
-}
preserveNeedMultArrowBeta ::
    foreach (sig :: Sig) (g :: List Entry) (t :: Ty) (m :: Mult) (p :: Ty) (grade :: Mult) (f :: Expr) (x :: Expr) ->
    HasKind sig g t (KVal TMultiplicity) ->
    MultOfTy (lenCtx g) t m ->
    HasKind sig (EType (KVal TMultiplicity) : g) p (KVal TMultiplicity) ->
    MultOfTy (Succ (lenCtx g)) p grade ->
    HasType sig (EType (KVal TMultiplicity) : g) f (TArr tm mf p h1 h2 a r) ->
    HasType sig (EType (KVal TMultiplicity) : g) x a ->
    TypedUsageOk sig (EType (KVal TMultiplicity) : g) f (TArr tm mf p h1 h2 a r) (UZero : df) ->
    TypedUsageOk sig (EType (KVal TMultiplicity) : g) x a (UZero : dx) ->
    ErasedBetaForm f ->
    ErasedBetaForm x ->
    LiveNeedStep
        sig
        g
        (ETApp (ETLam mode (KVal TMultiplicity) (EApp f x)) t)
        (substE Zero (typeRepl t) (EApp f x))
        (instTy r t)
        (instantiateUsage (lenCtx g) m (addCtx df (scaleCtx grade dx)))
preserveNeedMultArrowBeta sig g t m p grade f x kind mult arrowKind arrowMult tf tx uf ux ff fx =
    case uScaleZeroEq grade of
        Refl ->
            preserveNeedMultTreeBeta
                sig
                g
                t
                m
                (EApp f x)
                kind
                mult
                (TyApp tf tx)
                (MultAppNode p grade (kindTyScopedU sig (EType (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) : g) p arrowKind) arrowMult (MultAppLeaf ff uf) (MultAppLeaf fx ux))

-- | Removing a slot commutes with substituting the grades in the other slots.
instantiateDropUsage ::
    foreach (c :: Nat) (level :: Nat) (m :: Mult) (d :: UsageCtx) ->
    instantiateUsage level m (removeAt c d) :~: removeAt c (instantiateUsage level m d)
instantiateDropUsage _ _ _ [] = Refl
instantiateDropUsage Zero _ _ (_ : _) = Refl
instantiateDropUsage (Succ c) level m (_ : d) = case instantiateDropUsage c level m d of Refl -> Refl

-- | Decide whether a de Bruijn index lies below the context depth.
checkLTNat :: foreach (x :: Nat) (n :: Nat) -> Maybe (LTNat x n)
checkLTNat Zero (Succ _) = Just (LESucc LEZero)
checkLTNat (Succ x) (Succ n) = case checkLTNat x n of
    Just lt -> Just (LESucc lt)
    Nothing -> Nothing
checkLTNat _ Zero = Nothing

-- | Decide whether every variable in a parsed multiplicity lies within @n@.
checkScopedMult ::
    foreach (n :: Nat) (mp :: Ty) ->
    MultOfTy n mp grade ->
    Maybe (ScopedU n (eraseTy mp))
checkScopedMult _ TMultOne MOOne = Just (SUNode SUsNil)
checkScopedMult _ TMultMany MOMany = Just (SUNode SUsNil)
checkScopedMult n (TVar x) MOVar = case checkLTNat x n of
    Just lt -> Just (SUVar lt)
    Nothing -> Nothing
checkScopedMult n (TMultMul p q) (MOMul gp gq) =
    case (checkScopedMult n p gp, checkScopedMult n q gq) of
        (Just sp, Just sq) -> Just (SUNode (SUsCons (SUNom sp) (SUsCons (SUNom sq) SUsNil)))
        _ -> Nothing

-- | A tree of scoped graded usage derivations closed under multiplicity beta and weakening.
type MultAppTree :: Sig -> List Entry -> Expr -> Ty -> UsageCtx -> Type
data MultAppTree sig g e a d where
    MultAppLeaf ::
        ErasedBetaForm e ->
        TypedUsageOk sig g e a d ->
        MultAppTree sig g e a d
    MultAppMatch ::
        Is g ->
        MultAppTree sig g (EMatch m) TMatchability (zeroCtx g)
    MultAppMultOne ::
        Is g ->
        MultAppTree sig g EMultOne TMultiplicity (zeroCtx g)
    MultAppMultMany ::
        Is g ->
        MultAppTree sig g EMultMany TMultiplicity (zeroCtx g)
    MultAppMultMul ::
        MultAppTree sig g p TMultiplicity dp ->
        MultAppTree sig g q TMultiplicity dq ->
        MultAppTree sig g (EMultMul p q) TMultiplicity (addCtx dp dq)
    MultAppIntAdd ::
        MultAppTree sig g a (TPrim PInt) da ->
        MultAppTree sig g b (TPrim PInt) db ->
        MultAppTree sig g (EIntAdd w a b) (TPrim PInt) (addCtx (scaleCtx MMany da) (scaleCtx MMany db))
    MultAppNode ::
        forall {sig} {g} {b} {f} {x} {tm} {mf} {h1} {h2} {a} {df} {dx}.
        foreach (p :: Ty) (grade :: Mult) ->
        ScopedU (lenCtx g) (eraseTy p) ->
        MultOfTy (lenCtx g) p grade ->
        MultAppTree sig g f (TArr tm mf p h1 h2 a b) df ->
        MultAppTree sig g x a dx ->
        MultAppTree sig g (EApp f x) b (addCtx df (scaleCtx grade dx))
    MultAppRetained ::
        forall {sig} {g} {f} {x} {tm} {vis} {a} {df} {dx}.
        foreach (p :: Ty) (grade :: Mult) (b :: Ty) ->
        ScopedU (lenCtx g) (eraseTy p) ->
        MultOfTy (lenCtx g) p grade ->
        MultAppTree sig g f (TPi tm vis p a b) df ->
        MultAppTree sig g x a dx ->
        MultAppTree sig g (EApp f x) (instTm b x) (addCtx df (scaleCtx grade dx))
    MultAppType ::
        forall {sig} {g} {d} {f} {mode} {mf} {k} {u}.
        foreach (b :: Ty) ->
        MultAppTree sig g f (TAll mode mf k b) d ->
        MultAppTree sig g (ETApp f u) (instTy b u) d
    MultAppCo ::
        forall {sig} {g} {d} {f} {k1} {k2} {l} {r} {co}.
        foreach (b :: Ty) ->
        MultAppTree sig g f (TCoArr k1 k2 l r b) d ->
        MultAppTree sig g (ECoApp f co) (instCo b co) d
    MultAppRep ::
        forall {sig} {g} {d} {f} {l} {r} {co}.
        foreach (b :: Ty) ->
        MultAppTree sig g f (TCoArrR l r b) d ->
        MultAppTree sig g (ECoAppR f co) (instRCo b co) d
    MultAppOrder ::
        MultAppTree sig g f (TSizeArr q b) d ->
        MultAppTree sig g (ESizeOrdApp f ev) b d
    MultAppLam ::
        forall {sig} {g} {d} {body} {u} {mode}.
        foreach (p :: Ty) (grade :: Mult) (h2 :: Ty) (dom :: Ty) (r :: Ty) ->
        HasKind sig g p (KVal TMultiplicity) ->
        MultOfTy (lenCtx g) p grade ->
        MultAppTree sig (ETerm dom : g) body r (u : d) ->
        SubUsage u (UMult grade) ->
        MultAppTree sig g (ELam mode p dom body) (TArr mode (TTm (EMatch Unmatchable)) p TypeHeadLifted h2 dom (lowerTy r)) d
    MultAppLamR ::
        forall {sig} {g} {d} {body} {u} {mode} {vis}.
        foreach (p :: Ty) (grade :: Mult) (dom :: Ty) (r :: Ty) ->
        HasKind sig g p (KVal TMultiplicity) ->
        MultOfTy (lenCtx g) p grade ->
        MultAppTree sig (ERet dom : g) body r (u : d) ->
        SubUsage u (UMult grade) ->
        MultAppTree sig g (ELamR mode vis p dom body) (mkRetFun mode vis p dom r) d
    MultAppTLam ::
        MultAppTree sig (EType k : g) body a (u : d) ->
        SubUsage u UZero ->
        MultAppTree sig g (ETLam mode k body) (TAll mode (TTm (EMatch Unmatchable)) k a) d
    MultAppCoLam ::
        Is k1 ->
        Is k2 ->
        MultAppTree sig (ECoer l r : g) body a (u : d) ->
        SubUsage u UZero ->
        MultAppTree sig g (ECoLam l r body) (TCoArr k1 k2 l r a) d
    MultAppRepLam ::
        MultAppTree sig (ECoerR l r : g) body a (u : d) ->
        SubUsage u UZero ->
        MultAppTree sig g (ECoLamR l r body) (TCoArrR l r a) d
    MultAppOrderLam ::
        forall {sig} {g} {d} {p} {body} {u}.
        foreach (r :: Ty) ->
        MultAppTree sig (ESizeOrd p : g) body (shiftTy Zero r) (u : d) ->
        SubUsage u UZero ->
        MultAppTree sig g (ESizeOrdLam p body) (TSizeArr p r) d
    MultAppCon ::
        LookupAlg sig d ks cs ->
        Lookup cs i (MkCon slots) ->
        MultSlots sig g slots xs kos es (tyArgs (revTys ts)) delta ->
        MultAppTree sig g (ECon d i ts (slotOrder slots) xs kos es) (tConApp d ts) delta
    MultAppSolo ::
        MultAppTree sig g field a d ->
        MultAppTree sig g (ESolo field) (TSolo a) d
    MultAppCaseSolo ::
        forall {sig} {g} {r} {producer} {arm} {h2} {a} {dp} {da}.
        foreach (q :: Ty) (grade :: Mult) ->
        SoloArmMult q ->
        MultOfTy (lenCtx g) q grade ->
        MultAppTree sig g producer (TSolo a) dp ->
        MultAppTree sig g arm (TArr ModeP (TTm (EMatch Unmatchable)) q TypeHeadLifted h2 a r) da ->
        MultAppTree sig g (ECaseSolo producer arm) r (addCtx da (scaleCtx grade dp))
    MultAppMatchCase ::
        forall {sig} {g} {r} {scrut} {matched} {unmatched} {ds} {dm} {du}.
        foreach (grade :: Mult) ->
        MultAppTree sig g scrut TMatchability ds ->
        MultAppTree sig g matched r dm ->
        MultAppTree sig g unmatched r du ->
        MultAppTree sig g (ECaseMatch scrut r matched unmatched) r (addCtx (scaleCtx grade ds) (supCtx dm du))
    MultAppLitCase ::
        forall {sig} {g} {r} {scrut} {ks} {arms} {def} {ds} {da}.
        foreach (p :: PrimTy) (grade :: Mult) ->
        MultAppTree sig g scrut (TPrim p) ds ->
        MultLitArms sig g p grade ks arms def r da ->
        MultAppTree sig g (ECaseLit scrut r ks arms def) r (addCtx (scaleCtx grade ds) da)
    MultAppOrdCase ::
        forall {sig} {g} {r} {scrut} {alts} {ks} {ds} {da}.
        foreach (q :: Ty) (grade :: Mult) (d :: Nat) (cs :: List Con) (ts :: List Ty) (hr :: Ty) ->
        HasKind sig g q (KVal TMultiplicity) ->
        MultOfTy (lenCtx g) q grade ->
        LookupAlg sig d ks cs ->
        MultAppTree sig g scrut (tConApp d ts) ds ->
        MultOrdArms sig g q alts cs ts hr r da ->
        MultAppTree sig g (ECase q scrut r alts) r (addCtx (scaleCtx grade ds) da)
    MultAppRetainedCase ::
        forall {sig} {g} {r} {scrut} {alts} {ks} {ds} {da} {idx} {co}.
        foreach (q :: Ty) (grade :: Mult) (d :: Nat) (cs :: List Con) (ts :: List Ty) ->
        HasKind sig g q (KVal TMultiplicity) ->
        MultOfTy (lenCtx g) q grade ->
        LookupAlg sig d ks cs ->
        MultAppTree sig g scrut (tConApp d ts) ds ->
        MultRetainedArms sig g q alts cs ts idx d Zero r da ->
        MultAppTree sig g (ECaseR q idx scrut co r alts) r (addCtx (scaleCtx grade ds) da)
    MultAppLet ::
        forall {sig} {g} {rhs} {body} {dr} {db} {u}.
        foreach (p :: Ty) (grade :: Mult) (dom :: Ty) (r :: Ty) ->
        HasKind sig g p (KVal TMultiplicity) ->
        MultOfTy (lenCtx g) p grade ->
        MultAppTree sig g rhs dom dr ->
        MultAppTree sig (ETerm dom : g) body r (u : db) ->
        SubUsage u (UMult grade) ->
        LetIndexOk p body ->
        MultAppTree sig g (ELet p dom rhs body) (lowerTy r) (addCtx db (scaleCtx grade dr))
    MultAppFix ::
        forall {sig} {g} {body} {d0} {de}.
        foreach (a :: Ty) ->
        MultAppTree sig (ETerm a : g) body (shiftTy Zero a) (d0 : de) ->
        MultAppTree sig g (EFix a body) a (scaleCtx MMany de)
    MultAppAbsurd ::
        CoHas sig g co t1 t2 ->
        Apart t1 t2 ->
        BotFreeCtx d ->
        SameLen g d ->
        MultAppTree sig g (EAbsurd r co) r d
    MultAppCast ::
        CoHas sig g co a b ->
        MultAppTree sig g body a d ->
        MultAppTree sig g (ECast body co) b d
    MultAppCastR ::
        RCoHas sig g rco a b ->
        MultAppTree sig g body a d ->
        MultAppTree sig g (ECastR body rco) b d
    MultAppSubMult ::
        SubMultHas sig g co a b ->
        MultAppTree sig g body a d ->
        MultAppTree sig g (ESubMult body co) b d

-- | Scoped constructor slots aligned with 'TypedSlotsUsageOk'.
type MultSlots :: Sig -> List Entry -> List Slot -> List Ty -> List RArg -> List Expr -> List Arg -> UsageCtx -> Type
data MultSlots sig g slots xs kos es env delta where
    MultSlotsNil ::
        Is g ->
        MultSlots sig g [] [] [] [] env (zeroCtx g)
    MultSlotsEx ::
        MultSlots sig g slots xs kos es (ArgTy x : env) delta ->
        MultSlots sig g (SEx k : slots) (x : xs) kos es env delta
    MultSlotsEq ::
        MultSlots sig g slots xs kos es (ArgCo ko : env) delta ->
        MultSlots sig g (SEq k1 k2 (MkEqn l rt) : slots) xs (RANom ko : kos) es env delta
    MultSlotsEqR ::
        MultSlots sig g slots xs kos es env delta ->
        MultSlots sig g (SEqR (MkEqn l rt) : slots) xs (RARep ko : kos) es env delta
    MultSlotsSizeOrd ::
        MultSlots sig g slots xs kos es env delta ->
        MultSlots sig g (SSizeOrd rel s l rt : slots) xs (RASizeOrd ev : kos) es env delta
    MultSlotsPrim ::
        MultAppTree sig g e (TPrim p) de ->
        MultSlots sig g slots xs kos es env dr ->
        MultSlots sig g (SPrimField p : slots) xs kos (e : es) env (addCtx (scaleCtx MMany de) dr)
    MultSlotsField ::
        forall {sig} {g} {xs} {kos} {env} {slots} {es} {mp} {f} {e} {de} {dr}.
        foreach (grade :: Mult) ->
        ScopedU (lenCtx g) (eraseTy (substParamsD Zero env mp)) ->
        MultOfTy (lenCtx g) (substParamsD Zero env mp) grade ->
        MultAppTree sig g e (substParamsD Zero env f) de ->
        MultSlots sig g slots xs kos es (ArgTy (reflect e) : env) dr ->
        MultSlots sig g (SField mp f : slots) xs kos (e : es) env (addCtx (scaleCtx grade de) dr)

-- | The literal arms and default under their actual primitive binder.
type MultLitArms :: Sig -> List Entry -> PrimTy -> Mult -> List PrimLit -> List Expr -> Expr -> Ty -> UsageCtx -> Type
data MultLitArms sig g p q ks arms def r d where
    MultLitDefault ::
        MultAppTree sig (ETerm (TPrim p) : g) def (shiftTy Zero r) (u : d) ->
        SubUsage u (UMult q) ->
        MultLitArms sig g p q [] [] def r d
    MultLitArm ::
        MultAppTree sig (ETerm (TPrim p) : g) arm (shiftTy Zero r) (u : da) ->
        SubUsage u (UMult q) ->
        MultLitArms sig g p q ks arms def r dr ->
        MultLitArms sig g p q (l : ks) (arm : arms) def r (supCtx da dr)

-- | Ordinary alternatives at one shared list of constructor parameters.
type MultOrdArms :: Sig -> List Entry -> Ty -> List Expr -> List Con -> List Ty -> Ty -> Ty -> UsageCtx -> Type
data MultOrdArms sig g q alts cs ts hr r d where
    MultOrdEmpty ::
        BotFreeCtx d ->
        SameLen g d ->
        MultOrdArms sig g q [] [] ts hr r d
    MultOrdOne ::
        SlotMultsOk q slots (tyArgs (revTys ts)) pis ->
        MultAppTree sig g alt (galtTyH slots pis (tyArgs (revTys ts)) hr r) da ->
        MultOrdArms sig g q [alt] [MkCon slots] ts hr r da
    MultOrdCons ::
        SlotMultsOk q slots (tyArgs (revTys ts)) pis ->
        MultAppTree sig g alt (galtTyH slots pis (tyArgs (revTys ts)) hr r) da ->
        MultOrdArms sig g q (a2 : alts) (c2 : cs) ts hr r dr ->
        MultOrdArms sig g q (alt : a2 : alts) (MkCon slots : c2 : cs) ts hr r (supCtx da dr)

-- | Retained alternatives at the original index, in constructor order.
type MultRetainedArms :: Sig -> List Entry -> Ty -> List Expr -> List Con -> List Ty -> Ty -> Nat -> Nat -> Ty -> UsageCtx -> Type
data MultRetainedArms sig g q alts cs ts idx d j r da where
    MultRetainedEmpty ::
        BotFreeCtx da ->
        SameLen g da ->
        MultRetainedArms sig g q [] [] ts idx d j r da
    MultRetainedOne ::
        FieldsOf slots mpis fs ->
        FieldMultsOk q mpis (tyArgs (revTys ts)) pis ->
        MultAppTree sig g alt (altTy pis fs (tyArgs (revTys ts)) idx d j ts r []) da ->
        MultRetainedArms sig g q [alt] [MkCon slots] ts idx d j r da
    MultRetainedCons ::
        FieldsOf slots mpis fs ->
        FieldMultsOk q mpis (tyArgs (revTys ts)) pis ->
        MultAppTree sig g alt (altTy pis fs (tyArgs (revTys ts)) idx d j ts r []) da ->
        MultRetainedArms sig g q (a2 : alts) (c2 : cs) ts idx d (Succ j) r dr ->
        MultRetainedArms sig g q (alt : a2 : alts) (MkCon slots : c2 : cs) ts idx d j r (supCtx da dr)
    MultRetainedOneGadt ::
        NonVanillaRetSlots slots ->
        SlotMultsOk q slots (tyArgs (revTys ts)) pis ->
        MultAppTree sig g alt (galtRTy slots pis (tyArgs (revTys ts)) idx d j ts (slotOrder slots) r [] [] []) da ->
        MultRetainedArms sig g q [alt] [MkCon slots] ts idx d j r da
    MultRetainedConsGadt ::
        NonVanillaRetSlots slots ->
        SlotMultsOk q slots (tyArgs (revTys ts)) pis ->
        MultAppTree sig g alt (galtRTy slots pis (tyArgs (revTys ts)) idx d j ts (slotOrder slots) r [] [] []) da ->
        MultRetainedArms sig g q (a2 : alts) (c2 : cs) ts idx d (Succ j) r dr ->
        MultRetainedArms sig g q (alt : a2 : alts) (MkCon slots : c2 : cs) ts idx d j r (supCtx da dr)

-- | Project a scoped tree directly to its underlying 'TypedUsageOk' derivation.
multTreeUsage :: MultAppTree sig g e a d -> TypedUsageOk sig g e a d
multTreeUsage (MultAppLeaf _ u) = u
multTreeUsage (MultAppMatch g) = TUOMatch g
multTreeUsage (MultAppMultOne g) = TUOMultOne g
multTreeUsage (MultAppMultMany g) = TUOMultMany g
multTreeUsage (MultAppMultMul p q) = TUOMultMul (multTreeUsage p) (multTreeUsage q)
multTreeUsage (MultAppIntAdd a b) = TUOIntAdd (multTreeUsage a) (multTreeUsage b)
multTreeUsage (MultAppNode _ grade _ parsed f x) = TUOApp (Is grade) parsed (multTreeUsage f) (multTreeUsage x)
multTreeUsage (MultAppRetained _ grade _ _ parsed f x) = TUOAppR (Is grade) parsed (multTreeUsage f) (multTreeUsage x)
multTreeUsage (MultAppType _ f) = TUOTApp (multTreeUsage f)
multTreeUsage (MultAppCo _ f) = TUOCoApp (multTreeUsage f)
multTreeUsage (MultAppRep _ f) = TUOCoAppR (multTreeUsage f)
multTreeUsage (MultAppOrder f) = TUOSizeOrdApp (multTreeUsage f)
multTreeUsage (MultAppLam _ grade h2 _ _ _ parsed body sub) = TUOLam (Is grade) parsed (Is h2) (multTreeUsage body) sub
multTreeUsage (MultAppLamR _ grade _ _ _ parsed body sub) = TUOLamR (Is grade) parsed (multTreeUsage body) sub
multTreeUsage (MultAppTLam body sub) = TUOTLam (multTreeUsage body) sub
multTreeUsage (MultAppCoLam ik1 ik2 body sub) = TUOCoLam ik1 ik2 (multTreeUsage body) sub
multTreeUsage (MultAppRepLam body sub) = TUOCoLamR (multTreeUsage body) sub
multTreeUsage (MultAppOrderLam _ body sub) = TUOSizeOrdLam (multTreeUsage body) sub
multTreeUsage (MultAppCon decl ctor slots) = TUOCon decl ctor (multSlotsUsage slots)
multTreeUsage (MultAppSolo field) = TUOSolo (multTreeUsage field)
multTreeUsage (MultAppCaseSolo _ grade _ parsed prod arm) = TUOCaseSolo (Is grade) parsed (multTreeUsage prod) (multTreeUsage arm)
multTreeUsage (MultAppMatchCase grade scrut yes no) = TUOCaseMatch (Is grade) (multTreeUsage scrut) (multTreeUsage yes) (multTreeUsage no)
multTreeUsage (MultAppLitCase _ grade scrut arms) = TUOCaseLit (Is grade) (multTreeUsage scrut) (multLitArmsUsage arms)
multTreeUsage (MultAppOrdCase _ grade _ _ _ _ _ parsed decl scrut arms) = TUOCase (Is grade) parsed decl (multTreeUsage scrut) (multOrdArmsUsage arms)
multTreeUsage (MultAppRetainedCase _ grade _ _ _ _ parsed decl scrut arms) = TUOCaseR (Is grade) parsed decl (multTreeUsage scrut) (multRetainedArmsUsage arms)
multTreeUsage (MultAppLet _ grade _ _ _ parsed rhs body sub index) =
    TUOLet (Is grade) parsed (multTreeUsage rhs) (multTreeUsage body) sub (letIndexToTermVarOk parsed index)
multTreeUsage (MultAppFix _ body) = TUOFix (multTreeUsage body)
multTreeUsage (MultAppAbsurd co apart bf len) = TUOAbsurd co apart bf len
multTreeUsage (MultAppCast co body) = TUOCast co (multTreeUsage body)
multTreeUsage (MultAppCastR rco body) = TUOCastR rco (multTreeUsage body)
multTreeUsage (MultAppSubMult sm body) = TUOSubMult sm (multTreeUsage body)

-- | Project scoped constructor slots to 'TypedSlotsUsageOk'.
multSlotsUsage :: MultSlots sig g slots xs kos es env d -> TypedSlotsUsageOk sig g slots xs kos es env d
multSlotsUsage (MultSlotsNil g) = TSUNil g
multSlotsUsage (MultSlotsEx rest) = TSUEx (multSlotsUsage rest)
multSlotsUsage (MultSlotsEq rest) = TSUEq (multSlotsUsage rest)
multSlotsUsage (MultSlotsEqR rest) = TSUEqR (multSlotsUsage rest)
multSlotsUsage (MultSlotsSizeOrd rest) = TSUSizeOrd (multSlotsUsage rest)
multSlotsUsage (MultSlotsPrim e rest) = TSUPrim (multTreeUsage e) (multSlotsUsage rest)
multSlotsUsage (MultSlotsField grade _ parsed e rest) = TSUField (Is grade) parsed (multTreeUsage e) (multSlotsUsage rest)

-- | Project scoped literal arms to 'TypedLitAltsUsageOk'.
multLitArmsUsage :: MultLitArms sig g p q ks arms def r d -> TypedLitAltsUsageOk sig g p q ks arms def r d
multLitArmsUsage (MultLitDefault def sub) = TLUNil (multTreeUsage def) sub
multLitArmsUsage (MultLitArm arm sub rest) = TLUCons (multTreeUsage arm) sub (multLitArmsUsage rest)

-- | Project scoped ordinary arms to 'TypedAltsUsageOk'.
multOrdArmsUsage :: MultOrdArms sig g q alts cs ts hr r d -> TypedAltsUsageOk sig g q alts cs ts hr r d
multOrdArmsUsage (MultOrdEmpty bf len) = TAUEmpty bf len
multOrdArmsUsage (MultOrdOne sm arm) = TAUOne sm (multTreeUsage arm)
multOrdArmsUsage (MultOrdCons sm arm rest) = TAUCons sm (multTreeUsage arm) (multOrdArmsUsage rest)

-- | Project scoped retained arms to 'TypedAltsRUsageOk'.
multRetainedArmsUsage :: MultRetainedArms sig g q alts cs ts idx d j r da -> TypedAltsRUsageOk sig g q alts cs ts idx d j r da
multRetainedArmsUsage (MultRetainedEmpty bf len) = TARUEmpty bf len
multRetainedArmsUsage (MultRetainedOne fo fm arm) = TARUOne fo fm (multTreeUsage arm)
multRetainedArmsUsage (MultRetainedCons fo fm arm rest) = TARUCons fo fm (multTreeUsage arm) (multRetainedArmsUsage rest)
multRetainedArmsUsage (MultRetainedOneGadt grs sm arm) = TARUOneGadt grs sm (multTreeUsage arm)
multRetainedArmsUsage (MultRetainedConsGadt grs sm arm rest) = TARUConsGadt grs sm (multTreeUsage arm) (multRetainedArmsUsage rest)

{- | Recover a scoped application tree from the kernel and usage derivations.
This fragment covers literal branches, matchability and multiplicity constants,
integer addition, ordinary and retained functions, erased type and coercion
binders, all four erased application forms, constructors across all six slot
kinds, Solo values and cases, matchability and literal cases, ordinary let,
fixed points, nominal and representational casts, directed submultiplicity,
and absurd branches. Use 'checkMultAppTree' when checking directly from
'HasType' with nested cases or size-order lambdas.
-}
recoverMultAppTree ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) ->
    WfCtx sig g ->
    HasType sig g e a ->
    TypedUsageOk sig g e b d ->
    Maybe (Tuple2 (a :~: b) (MultAppTree sig g e b d))
recoverMultAppTree sig g e wf typing use = case e of
    EVar x -> case (typing, use) of
        (TyVar expected, TUOVar _ _ actual) -> case lookupEntryUnique expected actual of
            Refl -> Just (Refl, MultAppLeaf (ErasedBetaBase (LitBranchVar x)) use)
        (TyVarR expected, TUOVarR _ _ actual) -> case lookupEntryUnique expected actual of
            Refl -> Just (Refl, MultAppLeaf (ErasedBetaBase (LitBranchVar x)) use)
        (TyVarTR expected, TUOVarTR _ _ actual) -> case lookupEntryUnique expected actual of
            Refl -> Just (Refl, MultAppLeaf (ErasedBetaBase (LitBranchVar x)) use)
        _ -> Nothing
    EMatch _ -> case (typing, use) of
        (TyMatch, TUOMatch isG) -> Just (Refl, MultAppMatch isG)
    EMultOne -> case (typing, use) of
        (TyMultOne, TUOMultOne isG) -> Just (Refl, MultAppMultOne isG)
    EMultMany -> case (typing, use) of
        (TyMultMany, TUOMultMany isG) -> Just (Refl, MultAppMultMany isG)
    EMultMul p q -> case (typing, use) of
        (TyMultMul pTy qTy, TUOMultMul pUse qUse) ->
            case (recoverMultAppTree sig g p wf pTy pUse, recoverMultAppTree sig g q wf qTy qUse) of
                (Just (Refl, pTree), Just (Refl, qTree)) -> Just (Refl, MultAppMultMul pTree qTree)
                _ -> Nothing
    ELit _ -> case (typing, use) of
        (TyLit, TUOLit _) -> Just (Refl, MultAppLeaf (ErasedBetaBase LitBranchValue) use)
    EIntAdd _ f x -> case (typing, use) of
        (TyIntAdd fTy xTy, TUOIntAdd fUse xUse) ->
            case (literalBranchForm f, literalBranchForm x) of
                (Just lf, Just lx) -> Just (Refl, MultAppLeaf (ErasedBetaBase (LitBranchAdd lf lx)) use)
                _ -> case (recoverMultAppTree sig g f wf fTy fUse, recoverMultAppTree sig g x wf xTy xUse) of
                    (Just (Refl, fTree), Just (Refl, xTree)) -> Just (Refl, MultAppIntAdd fTree xTree)
                    _ -> Nothing
    ETApp f _ -> case (typing, use) of
        (TyTApp fnTy _, TUOTApp fnUse) -> case recoverMultAppTree sig g f wf fnTy fnUse of
            Just (Refl, fn) -> case typeOfD sig g f fnTy of
                Is (TAll _ _ _ b) -> Just (Refl, MultAppType b fn)
            Nothing -> Nothing
    ECoApp f _ -> case (typing, use) of
        (TyCoApp fnTy _, TUOCoApp fnUse) -> case recoverMultAppTree sig g f wf fnTy fnUse of
            Just (Refl, fn) -> case typeOfD sig g f fnTy of
                Is (TCoArr _ _ _ _ b) -> Just (Refl, MultAppCo b fn)
            Nothing -> Nothing
    ECoAppR f _ -> case (typing, use) of
        (TyCoAppR fnTy _, TUOCoAppR fnUse) -> case recoverMultAppTree sig g f wf fnTy fnUse of
            Just (Refl, fn) -> case typeOfD sig g f fnTy of
                Is (TCoArrR _ _ b) -> Just (Refl, MultAppRep b fn)
            Nothing -> Nothing
    ESizeOrdApp f _ -> case (typing, use) of
        (TySizeOrdApp fnTy _, TUOSizeOrdApp fnUse) -> case recoverMultAppTree sig g f wf fnTy fnUse of
            Just (Refl, fn) -> Just (Refl, MultAppOrder fn)
            Nothing -> Nothing
    EApp f x -> case (typing, use) of
        (TyApp fnTy argTy, TUOApp (Is grade) parsed fnUse argUse) ->
            case (recoverMultAppTree sig g f wf fnTy fnUse, recoverMultAppTree sig g x wf argTy argUse) of
                (Just (Refl, fn), Just (Refl, arg)) ->
                    case typeOfD sig g f fnTy of
                        Is (TArr _ _ p _ _ _ _) -> case tyTypeScopedU sig g f wf fnTy of
                            SUNode (SUsCons _ (SUsCons _ (SUsCons (SUNom scope) _))) ->
                                Just (Refl, MultAppNode p grade scope parsed fn arg)
                _ -> Nothing
        (TyAppR fnTy argTy, TUOAppR (Is grade) parsed fnUse argUse) ->
            case (recoverMultAppTree sig g f wf fnTy fnUse, recoverMultAppTree sig g x wf argTy argUse) of
                (Just (Refl, fn), Just (Refl, arg)) ->
                    case typeOfD sig g f fnTy of
                        Is (TPi _ _ p _ b) -> case tyTypeScopedU sig g f wf fnTy of
                            SUNode (SUsCons _ (SUsCons _ (SUsCons (SUNom scope) _))) ->
                                Just (Refl, MultAppRetained p grade b scope parsed fn arg)
                _ -> Nothing
        _ -> Nothing
    ELam _ p dom body -> case (typing, use) of
        (TyLam kp _ ka bodyTy _ (RuntimeType _ kb), TUOLam (Is grade) parsed (Is h2) bodyUse headBound) ->
            case kindOfD sig g dom ka of
                Is (KTy KClassSort h1) -> case eqTy h1 (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) of
                    Just Refl -> case recoverMultAppTree sig (ETerm dom : g) body (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult ka))) wf) bodyTy bodyUse of
                        Just (Refl, tree) -> case typeOfD sig (ETerm dom : g) body bodyTy of
                            Is r -> case kindOfD sig g (lowerTy r) kb of
                                Is (KTy KClassSort h2') -> case eqTy h2' h2 of
                                    Just Refl -> Just (Refl, MultAppLam p grade h2 dom r kp parsed tree headBound)
                                    Nothing -> Nothing
                        Nothing -> Nothing
                    Nothing -> Nothing
    ELamR _ _ p dom body -> case (typing, use) of
        (TyLamR kp ka _ bodyTy, TUOLamR (Is grade) parsed bodyUse headBound) ->
            case recoverMultAppTree sig (ERet dom : g) body (ExtendCtx (RetEntry (SomeRuntimeType (liftedResult ka))) wf) bodyTy bodyUse of
                Just (Refl, tree) -> case typeOfD sig (ERet dom : g) body bodyTy of
                    Is r -> Just (Refl, MultAppLamR p grade dom r kp parsed tree headBound)
                Nothing -> Nothing
    ETLam _ k body -> case (typing, use) of
        (TyTLam wk _ bodyTy, TUOTLam bodyUse headBound) ->
            case recoverMultAppTree sig (EType k : g) body (ExtendCtx (TypeEntry wk) wf) bodyTy bodyUse of
                Just (Refl, tree) -> Just (Refl, MultAppTLam tree headBound)
                Nothing -> Nothing
    ECoLam l r body -> case (typing, use) of
        (TyCoLam _ _ kl kr _ bodyTy, TUOCoLam (Is k1') (Is k2') bodyUse headBound) ->
            case (kindOfD sig g l kl, kindOfD sig g r kr) of
                (Is k1, Is k2) -> case (eqKind k1 k1', eqKind k2 k2') of
                    (Just Refl, Just Refl) ->
                        case recoverMultAppTree sig (ECoer l r : g) body (ExtendCtx (NomEntry kl kr) wf) bodyTy bodyUse of
                            Just (Refl, tree) -> Just (Refl, MultAppCoLam (Is k1) (Is k2) tree headBound)
                            Nothing -> Nothing
                    _ -> Nothing
    ECoLamR l r body -> case (typing, use) of
        (TyCoLamR kl kr _ bodyTy, TUOCoLamR bodyUse headBound) ->
            case recoverMultAppTree sig (ECoerR l r : g) body (ExtendCtx (RepEntry (liftedResult kl) (liftedResult kr)) wf) bodyTy bodyUse of
                Just (Refl, tree) -> Just (Refl, MultAppRepLam tree headBound)
                Nothing -> Nothing
    ECaseMatch scrut _ matched unmatched -> case (typing, use) of
        (TyCaseMatch scrutTy _ yesTy noTy, TUOCaseMatch (Is grade) scrutUse yesUse noUse) ->
            case ( recoverMultAppTree sig g scrut wf scrutTy scrutUse
                 , recoverMultAppTree sig g matched wf yesTy yesUse
                 , recoverMultAppTree sig g unmatched wf noTy noUse
                 ) of
                (Just (Refl, scrutTree), Just (Refl, yesTree), Just (Refl, noTree)) ->
                    Just (Refl, MultAppMatchCase grade scrutTree yesTree noTree)
                _ -> Nothing
    ECaseLit scrut _ _ arms def -> case (typing, use) of
        (TyCaseLit scrutTy _ _ armsTy defTy, TUOCaseLit (Is grade) scrutUse armsUse) ->
            case recoverMultAppTree sig g scrut wf scrutTy scrutUse of
                Just (Refl, scrutTree) -> case typeOfD sig g scrut scrutTy of
                    Is (TPrim p) ->
                        case recoverMultLitArms sig g p arms def (ExtendCtx (TermEntry (SomeRuntimeType (primitiveResult p))) wf) armsTy defTy armsUse of
                            Just armsTree -> Just (Refl, MultAppLitCase p grade scrutTree armsTree)
                            Nothing -> Nothing
                Nothing -> Nothing
    ELet p dom rhs body -> case (typing, use) of
        (TyLet kp ka rhsTy bodyTy _ index, TUOLet (Is grade) parsed rhsUse bodyUse headBound _) ->
            case ( recoverMultAppTree sig g rhs wf rhsTy rhsUse
                 , recoverMultAppTree sig (ETerm dom : g) body (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult ka))) wf) bodyTy bodyUse
                 ) of
                (Just (Refl, rhsTree), Just (Refl, bodyTree)) -> case typeOfD sig (ETerm dom : g) body bodyTy of
                    Is r -> Just (Refl, MultAppLet p grade dom r kp parsed rhsTree bodyTree headBound index)
                _ -> Nothing
    ECon _ _ ts _ xs kos es -> case (typing, use) of
        (TyCon decl1 ctor1 _ slotsTy, TUOCon decl2 ctor2 slotsUse) ->
            case lookupAlgUnique decl1 decl2 of
                AlgEq Refl Refl -> case lookupUnique ctor1 ctor2 of
                    Refl -> case algConsVal sig decl1 of
                        Is cs -> case lookupVal cs ctor1 of
                            Is (MkCon slots) ->
                                case recoverMultSlots sig g slots xs kos es (tyArgs (revTys ts)) wf slotsTy slotsUse of
                                    Just slotsTree -> Just (Refl, MultAppCon decl1 ctor1 slotsTree)
                                    Nothing -> Nothing
    ESolo field -> case (typing, use) of
        (TySolo _ fieldTy, TUOSolo fieldUse) ->
            case recoverMultAppTree sig g field wf fieldTy fieldUse of
                Just (Refl, fieldTree) -> Just (Refl, MultAppSolo fieldTree)
                Nothing -> Nothing
    ECaseSolo producer arm -> case (typing, use) of
        (TyCaseSolo solo prodTy armTy _, TUOCaseSolo (Is grade) parsed prodUse armUse) ->
            case (recoverMultAppTree sig g producer wf prodTy prodUse, recoverMultAppTree sig g arm wf armTy armUse) of
                (Just (Refl, prodTree), Just (Refl, armTree)) -> case solo of
                    SoloOne -> Just (Refl, MultAppCaseSolo TMultOne grade SoloOne parsed prodTree armTree)
                    SoloMany -> Just (Refl, MultAppCaseSolo TMultMany grade SoloMany parsed prodTree armTree)
                _ -> Nothing
    EFix a body -> case (typing, use) of
        (TyFix ka bodyTy, TUOFix bodyUse) ->
            case recoverMultAppTree sig (ETerm a : g) body (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult ka))) wf) bodyTy bodyUse of
                Just (Refl, bodyTree) -> Just (Refl, MultAppFix a bodyTree)
                Nothing -> Nothing
    EAbsurd _ _ -> case (typing, use) of
        (TyAbsurd _ _ _, TUOAbsurd co apart bf len) -> Just (Refl, MultAppAbsurd co apart bf len)
    ECast body _ -> case use of
        TUOCast co child -> case typing of
            TyCast bodyTy sourceCo _ -> recoverMultCast sig g body wf bodyTy sourceCo co child
    ECastR body _ -> case use of
        TUOCastR rco child -> case typing of
            TyCastR bodyTy sourceRCo _ -> recoverMultCastR sig g body wf bodyTy sourceRCo rco child
    ESubMult e0 _ -> case (typing, use) of
        (TySubMult innerTy sourceCo, TUOSubMult usageCo innerUse) ->
            case subMultUnique sourceCo usageCo of
                CoEndsEq Refl Refl -> case recoverMultAppTree sig g e0 wf innerTy innerUse of
                    Just (_, tree) -> Just (Refl, MultAppSubMult usageCo tree)
                    Nothing -> Nothing
    _ -> Nothing

-- | Align nominal cast endpoints by coercion determinacy before recursing on the cast body.
recoverMultCast ::
    foreach (sig :: Sig) (g :: List Entry) (body :: Expr) ->
    WfCtx sig g ->
    HasType sig g body a ->
    CoHas sig g co a b ->
    CoHas sig g co c d ->
    TypedUsageOk sig g body c u ->
    Maybe (Tuple2 (b :~: d) (MultAppTree sig g (ECast body co) d u))
recoverMultCast sig g body wf bodyTy sourceCo usageCo child =
    case coUnique sourceCo usageCo of
        CoEndsEq Refl Refl -> case recoverMultAppTree sig g body wf bodyTy child of
            Just (_, tree) -> Just (Refl, MultAppCast usageCo tree)
            Nothing -> Nothing

-- | Align representational cast endpoints by coercion determinacy before recursing on the cast body.
recoverMultCastR ::
    foreach (sig :: Sig) (g :: List Entry) (body :: Expr) ->
    WfCtx sig g ->
    HasType sig g body a ->
    RCoHas sig g rco a b ->
    RCoHas sig g rco c d ->
    TypedUsageOk sig g body c u ->
    Maybe (Tuple2 (b :~: d) (MultAppTree sig g (ECastR body rco) d u))
recoverMultCastR sig g body wf bodyTy sourceRCo usageRCo child =
    case rcoUnique sourceRCo usageRCo of
        CoEndsEq Refl Refl -> case recoverMultAppTree sig g body wf bodyTy child of
            Just (_, tree) -> Just (Refl, MultAppCastR usageRCo tree)
            Nothing -> Nothing

-- | Recover constructor slots across all six slot kinds from typing and usage.
recoverMultSlots ::
    foreach (sig :: Sig) (g :: List Entry) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (env :: List Arg) ->
    WfCtx sig g ->
    SlotsOk sig g slots xs kos es env ->
    TypedSlotsUsageOk sig g slots xs kos es env d ->
    Maybe (MultSlots sig g slots xs kos es env d)
recoverMultSlots _ _ [] [] [] [] _ _ SlotsNil (TSUNil isG) = Just (MultSlotsNil isG)
recoverMultSlots sig g (SEx _ : slots) (x : xs) kos es env wf (SlotsEx _ restTy) (TSUEx restUse) =
    case recoverMultSlots sig g slots xs kos es (ArgTy x : env) wf restTy restUse of
        Just rest -> Just (MultSlotsEx rest)
        Nothing -> Nothing
recoverMultSlots sig g (SEq _ _ _ : slots) xs (RANom co : kos) es env wf (SlotsEq _ restTy) (TSUEq restUse) =
    case recoverMultSlots sig g slots xs kos es (ArgCo co : env) wf restTy restUse of
        Just rest -> Just (MultSlotsEq rest)
        Nothing -> Nothing
recoverMultSlots sig g (SEqR _ : slots) xs (RARep _ : kos) es env wf (SlotsEqR _ restTy) (TSUEqR restUse) =
    case recoverMultSlots sig g slots xs kos es env wf restTy restUse of
        Just rest -> Just (MultSlotsEqR rest)
        Nothing -> Nothing
recoverMultSlots sig g (SSizeOrd _ _ _ _ : slots) xs (RASizeOrd _ : kos) es env wf (SlotsSizeOrd _ restTy) (TSUSizeOrd restUse) =
    case recoverMultSlots sig g slots xs kos es env wf restTy restUse of
        Just rest -> Just (MultSlotsSizeOrd rest)
        Nothing -> Nothing
recoverMultSlots sig g (SPrimField _ : slots) xs kos (e : es) env wf (SlotsPrim eTy restTy) (TSUPrim eUse restUse) =
    case (recoverMultAppTree sig g e wf eTy eUse, recoverMultSlots sig g slots xs kos es env wf restTy restUse) of
        (Just (Refl, eTree), Just rest) -> Just (MultSlotsPrim eTree rest)
        _ -> Nothing
recoverMultSlots sig g (SField mp _ : slots) xs kos (e : es) env wf (SlotsField _ eTy restTy) (TSUField (Is grade) parsed eUse restUse) =
    case ( checkScopedMult (lenCtx g) (substParamsD Zero env mp) parsed
         , recoverMultAppTree sig g e wf eTy eUse
         , recoverMultSlots sig g slots xs kos es (ArgTy (reflect e) : env) wf restTy restUse
         ) of
        (Just scope, Just (Refl, eTree), Just rest) -> Just (MultSlotsField grade scope parsed eTree rest)
        _ -> Nothing
recoverMultSlots _ _ [] (_ : _) _ _ _ _ ok _ = case ok of {}
recoverMultSlots _ _ [] [] (_ : _) _ _ _ ok _ = case ok of {}
recoverMultSlots _ _ [] [] [] (_ : _) _ _ ok _ = case ok of {}
recoverMultSlots _ _ (SEx _ : _) [] _ _ _ _ ok _ = case ok of {}
recoverMultSlots _ _ (SEq _ _ _ : _) _ [] _ _ _ ok _ = case ok of {}
recoverMultSlots _ _ (SEqR _ : _) _ [] _ _ _ ok _ = case ok of {}
recoverMultSlots _ _ (SSizeOrd _ _ _ _ : _) _ [] _ _ _ ok _ = case ok of {}
recoverMultSlots _ _ (SPrimField _ : _) _ _ [] _ _ ok _ = case ok of {}
recoverMultSlots _ _ (SField _ _ : _) _ _ [] _ _ ok _ = case ok of {}

-- | Recover every literal branch from its typed and graded premises.
recoverMultLitArms ::
    foreach (sig :: Sig) (g :: List Entry) (p :: PrimTy) (arms :: List Expr) (def :: Expr) ->
    WfCtx sig (ETerm (TPrim p) : g) ->
    LitBranches sig (ETerm (TPrim p) : g) ks arms (shiftTy Zero r) ->
    HasType sig (ETerm (TPrim p) : g) def (shiftTy Zero r) ->
    TypedLitAltsUsageOk sig g p q ks arms def r d ->
    Maybe (MultLitArms sig g p q ks arms def r d)
recoverMultLitArms sig g p [] def wf LBNil defTy (TLUNil defUse headBound) =
    case recoverMultAppTree sig (ETerm (TPrim p) : g) def wf defTy defUse of
        Just (_, tree) -> Just (MultLitDefault tree headBound)
        Nothing -> Nothing
recoverMultLitArms sig g p (arm : arms) def wf (LBCons armTy armsTy) defTy (TLUCons armUse headBound armsUse) =
    case ( recoverMultAppTree sig (ETerm (TPrim p) : g) arm wf armTy armUse
         , recoverMultLitArms sig g p arms def wf armsTy defTy armsUse
         ) of
        (Just (_, tree), Just rest) -> Just (MultLitArm tree headBound rest)
        _ -> Nothing

-- | Recognize the binder-free leaves used by the erased substitution proof.
literalBranchForm :: foreach (e :: Expr) -> Maybe (LitBranchForm e)
literalBranchForm (EVar x) = Just (LitBranchVar x)
literalBranchForm (ELit _) = Just LitBranchValue
literalBranchForm (EIntAdd _ f x) = case (literalBranchForm f, literalBranchForm x) of
    (Just lf, Just lx) -> Just (LitBranchAdd lf lx)
    _ -> Nothing
literalBranchForm _ = Nothing

{- | Recover a tree when typing and usage already have the same result type.
A size-order lambda needs this equality because its usage premise contains
only the shifted result type. Use the source typing result for the witness.
-}
recoverCheckedMultAppTree ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) ->
    WfCtx sig g ->
    HasType sig g e a ->
    TypedUsageOk sig g e a d ->
    Maybe (MultAppTree sig g e a d)
recoverCheckedMultAppTree sig g e wf typing use = case e of
    ESizeOrdLam p body -> case (typing, use) of
        (TySizeOrdLam predForm kp (Is r) _ bodyTy, TUOSizeOrdLam bodyUse headBound) ->
            case recoverCheckedMultAppTree sig (ESizeOrd p : g) body (ExtendCtx (SizeOrdEntry predForm kp) wf) bodyTy bodyUse of
                Just tree -> Just (MultAppOrderLam r tree headBound)
                Nothing -> Nothing
    _ -> case recoverMultAppTree sig g e wf typing use of
        Just (Refl, tree) -> Just tree
        Nothing -> Nothing

-- | The opened usage stays within the substituted source usage at the actual cut.
type InstantiatedAppUse :: Sig -> Nat -> List Entry -> List Entry -> RArg -> Expr -> Mult -> Expr -> Ty -> UsageCtx -> Type
data InstantiatedAppUse sig c g g' k0 e0 m e a d where
    InstantiatedAppUse ::
        TypedUsageOk sig g e a d ->
        TypedUsageOk sig g' (substE c (cohEvidence k0 e0) e) (substTy c (cohEvidence k0 e0) a) du ->
        SubCtx du (instantiateUsage (subLevel (lenCtx g) c) m (removeAt c d)) ->
        InstantiatedAppUse sig c g g' k0 e0 m e a d

-- | The replacement of the erased multiplicity entry keeps its expression form.
multSubstCanon ::
    SubstAt sig c g g' k0 e0 (EType (KVal TMultiplicity)) ->
    unreflect (reflect e0) :~: e0
multSubstCanon sub = case hitOf sub of
    HitType (Is t) kind -> case kindedCanon t kind of Refl -> Refl

-- | Carry exact leaf usages and ordered application bounds through substitution.
openMultAppTree ::
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (m :: Mult) (e :: Expr) ->
    SubstAt sig c g g' k0 e0 (EType (KVal TMultiplicity)) ->
    MultOfTy (lenCtx g') (reflect e0) m ->
    MultAppTree sig g e a d ->
    InstantiatedAppUse sig c g g' k0 e0 m e a d
openMultAppTree sig c g g' k0 e0 m e sub mult tree = case tree of
    MultAppLeaf form use ->
        case sameLenR (typedUsageLen use) of
            Is d -> case (instantiateDropUsage c (subLevel (lenCtx g) c) m d, instantiateErasedUse (subLevel (lenCtx g) c) m g form use) of
                (Refl, Refl) ->
                    InstantiatedAppUse
                        use
                        (openErasedUseAt c g g' k0 e0 e ErasedType sub (multSubstCanon sub) form use)
                        (subCtxRefl (removeAt c d))
    MultAppMatch isG ->
        case (dropZeroUsage sub, instantiateUsageZero (subLevel (lenCtx g) c) m g') of
            (Refl, Refl) -> InstantiatedAppUse (TUOMatch isG) (TUOMatch (Is g')) (subCtxRefl (zeroCtx g'))
    MultAppMultOne isG ->
        case (dropZeroUsage sub, instantiateUsageZero (subLevel (lenCtx g) c) m g') of
            (Refl, Refl) -> InstantiatedAppUse (TUOMultOne isG) (TUOMultOne (Is g')) (subCtxRefl (zeroCtx g'))
    MultAppMultMany isG ->
        case (dropZeroUsage sub, instantiateUsageZero (subLevel (lenCtx g) c) m g') of
            (Refl, Refl) -> InstantiatedAppUse (TUOMultMany isG) (TUOMultMany (Is g')) (subCtxRefl (zeroCtx g'))
    MultAppMultMul tp tq -> case e of
        EMultMul p q ->
            case (openMultAppTree sig c g g' k0 e0 m p sub mult tp, openMultAppTree sig c g g' k0 e0 m q sub mult tq) of
                (InstantiatedAppUse oldP newP boundP, InstantiatedAppUse oldQ newQ boundQ) ->
                    InstantiatedAppUse
                        (TUOMultMul oldP oldQ)
                        (TUOMultMul newP newQ)
                        (instantiateSumBudget c (subLevel (lenCtx g) c) m (typedUsageLen oldP) (typedUsageLen oldQ) boundP boundQ)
    MultAppIntAdd ta tb -> case e of
        EIntAdd _ a b ->
            case (openMultAppTree sig c g g' k0 e0 m a sub mult ta, openMultAppTree sig c g g' k0 e0 m b sub mult tb) of
                (InstantiatedAppUse oldA newA boundA, InstantiatedAppUse oldB newB boundB) ->
                    InstantiatedAppUse
                        (TUOIntAdd oldA oldB)
                        (TUOIntAdd newA newB)
                        (instantiateIntAddBudget c (subLevel (lenCtx g) c) m (typedUsageLen oldA) (typedUsageLen oldB) (typedUsageBF oldA) (typedUsageBF newA) (typedUsageBF oldB) (typedUsageBF newB) boundA boundB)
    MultAppNode p grade scope mp tf tx -> case e of
        EApp f x -> case (openMultAppTree sig c g g' k0 e0 m f sub mult tf, openMultAppTree sig c g g' k0 e0 m x sub mult tx) of
            (InstantiatedAppUse oldF newF boundF, InstantiatedAppUse oldX newX boundX) ->
                let level = subLevel (lenCtx g) c
                 in InstantiatedAppUse
                        (TUOApp (Is grade) mp oldF oldX)
                        (TUOApp (Is (substMult level m grade)) (openScopedGrade c g g' m p sub mult scope mp) newF newX)
                        (instantiateAppBudget c level m grade (typedUsageLen oldF) (typedUsageLen oldX) (typedUsageBF oldX) (typedUsageBF newX) boundF boundX)
    MultAppRetained p grade b scope mp tf tx -> case e of
        EApp f x -> case (substSubstTy Zero c LEZero (cohEvidence k0 e0) (termRepl x) b, substReflect c k0 e0 x) of
            (Refl, Refl) ->
                case (openMultAppTree sig c g g' k0 e0 m f sub mult tf, openMultAppTree sig c g g' k0 e0 m x sub mult tx) of
                    (InstantiatedAppUse oldF newF boundF, InstantiatedAppUse oldX newX boundX) ->
                        let level = subLevel (lenCtx g) c
                         in InstantiatedAppUse
                                (TUOAppR (Is grade) mp oldF oldX)
                                (TUOAppR (Is (substMult level m grade)) (openScopedGrade c g g' m p sub mult scope mp) newF newX)
                                (instantiateAppBudget c level m grade (typedUsageLen oldF) (typedUsageLen oldX) (typedUsageBF oldX) (typedUsageBF newX) boundF boundX)
    MultAppType b child -> case e of
        ETApp f t -> case openMultAppTree sig c g g' k0 e0 m f sub mult child of
            InstantiatedAppUse old new bound ->
                case substSubstTy Zero c LEZero (cohEvidence k0 e0) (typeRepl t) b of
                    Refl -> case substCohRepl c k0 e0 (CoRefl unitBody) (unreflect t) of
                        Refl -> case substUnreflect c k0 e0 t (multSubstCanon sub) of
                            Refl -> InstantiatedAppUse (TUOTApp old) (TUOTApp new) bound
    MultAppCo b child -> case e of
        ECoApp f co -> case openMultAppTree sig c g g' k0 e0 m f sub mult child of
            InstantiatedAppUse old new bound ->
                case substSubstTy Zero c LEZero (cohEvidence k0 e0) (coerRepl co) b of
                    Refl -> InstantiatedAppUse (TUOCoApp old) (TUOCoApp new) bound
    MultAppRep b child -> case e of
        ECoAppR f co -> case openMultAppTree sig c g g' k0 e0 m f sub mult child of
            InstantiatedAppUse old new bound ->
                case substSubstTy Zero c LEZero (cohEvidence k0 e0) (repRepl co) b of
                    Refl -> InstantiatedAppUse (TUOCoAppR old) (TUOCoAppR new) bound
    MultAppOrder child -> case e of
        ESizeOrdApp f _ -> case openMultAppTree sig c g g' k0 e0 m f sub mult child of
            InstantiatedAppUse old new bound -> InstantiatedAppUse (TUOSizeOrdApp old) (TUOSizeOrdApp new) bound
    MultAppLam p grade h2 dom r kp mp child headBound -> case e of
        ELam _ _ _ body ->
            case (shiftCohEvidence Zero k0 e0, substSubstTy Zero c LEZero (cohEvidence k0 e0) (coerRepl (CoRefl unitBody)) r) of
                (Refl, Refl) ->
                    case openMultAppTreeUnder sig c g g' k0 e0 m (ETerm dom) body sub mult child of
                        InstantiatedAppUse old new (SCCons _ middle headUse rest) ->
                            let level = subLevel (lenCtx g) c
                             in InstantiatedAppUse
                                    (TUOLam (Is grade) mp (Is h2) old headBound)
                                    ( TUOLam
                                        (Is (substMult level m grade))
                                        (instantiateGradeAt sig c g g' m p sub mult kp mp)
                                        (Is (substTy c (cohEvidence k0 e0) h2))
                                        new
                                        (subUsageTrans middle headUse (subUsageSubst level m headBound))
                                    )
                                    rest
    MultAppLamR p grade dom r kp mp child headBound -> case e of
        ELamR tm vis _ _ body ->
            case (shiftCohEvidence Zero k0 e0, substRetFun c (cohEvidence k0 e0) tm vis p dom r) of
                (Refl, Refl) ->
                    case openMultAppTreeUnder sig c g g' k0 e0 m (ERet dom) body sub mult child of
                        InstantiatedAppUse old new (SCCons _ middle headUse rest) ->
                            let level = subLevel (lenCtx g) c
                             in InstantiatedAppUse
                                    (TUOLamR (Is grade) mp old headBound)
                                    ( TUOLamR
                                        (Is (substMult level m grade))
                                        (instantiateGradeAt sig c g g' m p sub mult kp mp)
                                        new
                                        (subUsageTrans middle headUse (subUsageSubst level m headBound))
                                    )
                                    rest
    MultAppTLam child headBound -> case e of
        ETLam _ k body -> case shiftCohEvidence Zero k0 e0 of
            Refl -> case openMultAppTreeUnder sig c g g' k0 e0 m (EType k) body sub mult child of
                InstantiatedAppUse old new (SCCons _ middle headUse rest) ->
                    InstantiatedAppUse
                        (TUOTLam old headBound)
                        (TUOTLam new (subUsageTrans middle headUse (subUsageSubst (subLevel (lenCtx g) c) m headBound)))
                        rest
    MultAppCoLam (Is k1) (Is k2) child headBound -> case e of
        ECoLam l r body -> case shiftCohEvidence Zero k0 e0 of
            Refl -> case openMultAppTreeUnder sig c g g' k0 e0 m (ECoer l r) body sub mult child of
                InstantiatedAppUse old new (SCCons _ middle headUse rest) ->
                    InstantiatedAppUse
                        (TUOCoLam (Is k1) (Is k2) old headBound)
                        (TUOCoLam (Is (substKind c (cohEvidence k0 e0) k1)) (Is (substKind c (cohEvidence k0 e0) k2)) new (subUsageTrans middle headUse (subUsageSubst (subLevel (lenCtx g) c) m headBound)))
                        rest
    MultAppRepLam child headBound -> case e of
        ECoLamR l r body -> case shiftCohEvidence Zero k0 e0 of
            Refl -> case openMultAppTreeUnder sig c g g' k0 e0 m (ECoerR l r) body sub mult child of
                InstantiatedAppUse old new (SCCons _ middle headUse rest) ->
                    InstantiatedAppUse
                        (TUOCoLamR old headBound)
                        (TUOCoLamR new (subUsageTrans middle headUse (subUsageSubst (subLevel (lenCtx g) c) m headBound)))
                        rest
    MultAppOrderLam r child headBound -> case e of
        ESizeOrdLam p body ->
            case (shiftCohEvidence Zero k0 e0, shiftSubstTy Zero c LEZero (cohEvidence k0 e0) r) of
                (Refl, Refl) ->
                    case openMultAppTreeUnder sig c g g' k0 e0 m (ESizeOrd p) body sub mult child of
                        InstantiatedAppUse old new (SCCons _ middle headUse rest) ->
                            InstantiatedAppUse
                                (TUOSizeOrdLam old headBound)
                                (TUOSizeOrdLam new (subUsageTrans middle headUse (subUsageSubst (subLevel (lenCtx g) c) m headBound)))
                                rest
    MultAppCon decl ctor slotsTree -> case e of
        ECon d _ ts _ xs kos es ->
            case algConsVal sig decl of
                Is cs -> case lookupVal cs ctor of
                    Is (MkCon slots) ->
                        case ( substApplyTyArgs c (cohEvidence k0 e0) (TCon d) ts
                             , substRevTys c (cohEvidence k0 e0) ts
                             , substTyArgs c (cohEvidence k0 e0) (revTys ts)
                             ) of
                            (Refl, Refl, Refl) ->
                                case openMultSlots sig c g g' k0 e0 m slots xs kos es (tyArgs (revTys ts)) sub mult slotsTree of
                                    InstantiatedMultSlots oldSlots newSlots bound ->
                                        InstantiatedAppUse (TUOCon decl ctor oldSlots) (TUOCon decl ctor newSlots) bound
    MultAppSolo fieldTree -> case e of
        ESolo field -> case openMultAppTree sig c g g' k0 e0 m field sub mult fieldTree of
            InstantiatedAppUse old new bound -> InstantiatedAppUse (TUOSolo old) (TUOSolo new) bound
    MultAppCaseSolo _ _ solo parsed prodTree armTree -> case e of
        ECaseSolo producer arm ->
            case (openMultAppTree sig c g g' k0 e0 m producer sub mult prodTree, openMultAppTree sig c g g' k0 e0 m arm sub mult armTree) of
                (InstantiatedAppUse oldP newP boundP, InstantiatedAppUse oldA newA boundA) ->
                    let level = subLevel (lenCtx g) c
                     in case solo of
                            SoloOne -> case parsed of
                                MOOne ->
                                    InstantiatedAppUse
                                        (TUOCaseSolo (Is MOne) MOOne oldP oldA)
                                        (TUOCaseSolo (Is MOne) MOOne newP newA)
                                        (instantiateAppBudget c level m MOne (typedUsageLen oldA) (typedUsageLen oldP) (typedUsageBF oldP) (typedUsageBF newP) boundA boundP)
                            SoloMany -> case parsed of
                                MOMany ->
                                    InstantiatedAppUse
                                        (TUOCaseSolo (Is MMany) MOMany oldP oldA)
                                        (TUOCaseSolo (Is MMany) MOMany newP newA)
                                        (instantiateAppBudget c level m MMany (typedUsageLen oldA) (typedUsageLen oldP) (typedUsageBF oldP) (typedUsageBF newP) boundA boundP)
    MultAppMatchCase grade scrutTree yesTree noTree -> case e of
        ECaseMatch scrut _ matched unmatched ->
            case ( openMultAppTree sig c g g' k0 e0 m scrut sub mult scrutTree
                 , openMultAppTree sig c g g' k0 e0 m matched sub mult yesTree
                 , openMultAppTree sig c g g' k0 e0 m unmatched sub mult noTree
                 ) of
                (InstantiatedAppUse oldS newS boundS, InstantiatedAppUse oldM newM boundM, InstantiatedAppUse oldU newU boundU) ->
                    let level = subLevel (lenCtx g) c
                     in InstantiatedAppUse
                            (TUOCaseMatch (Is grade) oldS oldM oldU)
                            (TUOCaseMatch (Is (substMult level m grade)) newS newM newU)
                            (instantiateMatchBudget c level m grade (typedUsageLen oldS) (typedUsageLen oldM) (typedUsageLen oldU) (typedUsageBF oldS) (typedUsageBF newS) boundS boundM boundU)
    MultAppLitCase p grade scrutTree armsTree -> case e of
        ECaseLit scrut r _ arms def ->
            case ( openMultAppTree sig c g g' k0 e0 m scrut sub mult scrutTree
                 , openMultLitArms sig c g g' k0 e0 m p r arms def sub mult armsTree
                 ) of
                (InstantiatedAppUse oldS newS boundS, InstantiatedLitArms oldArms newArms boundArms) ->
                    let level = subLevel (lenCtx g) c
                     in InstantiatedAppUse
                            (TUOCaseLit (Is grade) oldS oldArms)
                            (TUOCaseLit (Is (substMult level m grade)) newS newArms)
                            (instantiateCaseBudget c level m grade (typedUsageLen oldS) (typedLitAltsUsageLen oldArms) (typedUsageBF oldS) (typedUsageBF newS) boundS boundArms)
    MultAppOrdCase q grade d cs ts hr kp parsed decl scrutTree armsTree -> case e of
        ECase _ scrut r arms -> case substApplyTyArgs c (cohEvidence k0 e0) (TCon d) ts of
            Refl ->
                case ( openMultAppTree sig c g g' k0 e0 m scrut sub mult scrutTree
                     , openMultOrdArms sig c g g' k0 e0 m q cs ts hr r arms sub mult armsTree
                     ) of
                    (InstantiatedAppUse oldS newS boundS, InstantiatedOrdArms oldArms newArms boundArms) ->
                        let level = subLevel (lenCtx g) c
                            newGrade = instantiateGradeAt sig c g g' m q sub mult kp parsed
                         in InstantiatedAppUse
                                (TUOCase (Is grade) parsed decl oldS oldArms)
                                (TUOCase (Is (substMult level m grade)) newGrade decl newS newArms)
                                (instantiateCaseBudget c level m grade (typedUsageLen oldS) (typedAltsUsageLen oldArms) (typedUsageBF oldS) (typedUsageBF newS) boundS boundArms)
    MultAppRetainedCase q grade d cs ts kp parsed decl scrutTree armsTree -> case e of
        ECaseR _ idx scrut _ r arms -> case substApplyTyArgs c (cohEvidence k0 e0) (TCon d) ts of
            Refl ->
                case ( openMultAppTree sig c g g' k0 e0 m scrut sub mult scrutTree
                     , openMultRetainedArms @_ @Zero sig c g g' k0 e0 m q cs ts idx r arms sub mult armsTree
                     ) of
                    (InstantiatedAppUse oldS newS boundS, InstantiatedRetainedArms oldArms newArms boundArms) ->
                        let level = subLevel (lenCtx g) c
                            newGrade = instantiateGradeAt sig c g g' m q sub mult kp parsed
                         in InstantiatedAppUse
                                (TUOCaseR (Is grade) parsed decl oldS oldArms)
                                (TUOCaseR (Is (substMult level m grade)) newGrade decl newS newArms)
                                (instantiateCaseBudget c level m grade (typedUsageLen oldS) (typedAltsRUsageLen oldArms) (typedUsageBF oldS) (typedUsageBF newS) boundS boundArms)
    MultAppLet p grade dom r kp mp rhsTree bodyTree headBound index -> case e of
        ELet _ _ rhs body ->
            case (shiftCohEvidence Zero k0 e0, substSubstTy Zero c LEZero (cohEvidence k0 e0) (coerRepl (CoRefl unitBody)) r) of
                (Refl, Refl) ->
                    case (openMultAppTree sig c g g' k0 e0 m rhs sub mult rhsTree, openMultAppTreeUnder sig c g g' k0 e0 m (ETerm dom) body sub mult bodyTree) of
                        (InstantiatedAppUse oldRhs newRhs rhsBound, InstantiatedAppUse oldBody newBody (SCCons _ middle headUse bodyBound)) ->
                            case typedUsageLen oldBody of
                                SameLenCons _ _ lenBody ->
                                    let level = subLevel (lenCtx g) c
                                        newGrade = substMult level m grade
                                        newMult = instantiateGradeAt sig c g g' m p sub mult kp mp
                                        newIndex = letIndexSubst c (cohEvidence k0 e0) p body index
                                        newHead = subUsageTrans middle headUse (subUsageSubst level m headBound)
                                     in InstantiatedAppUse
                                            (TUOLet (Is grade) mp oldRhs oldBody headBound (letIndexToTermVarOk mp index))
                                            (TUOLet (Is newGrade) newMult newRhs newBody newHead (letIndexToTermVarOk newMult newIndex))
                                            (instantiateAppBudget c level m grade lenBody (typedUsageLen oldRhs) (typedUsageBF oldRhs) (typedUsageBF newRhs) bodyBound rhsBound)
    MultAppFix a child -> case e of
        EFix _ body ->
            case (shiftCohEvidence Zero k0 e0, shiftSubstTy Zero c LEZero (cohEvidence k0 e0) a) of
                (Refl, Refl) ->
                    case openMultAppTreeUnder sig c g g' k0 e0 m (ETerm a) body sub mult child of
                        InstantiatedAppUse oldBody newBody (SCCons _ _ _ bodyBound) ->
                            case (typedUsageLen oldBody, typedUsageBF oldBody, typedUsageBF newBody) of
                                (SameLenCons _ _ lenE, BFCCons _ _ freeE, BFCCons _ _ freeE') ->
                                    case sameLenR lenE of
                                        Is de ->
                                            let level = subLevel (lenCtx g) c
                                             in case removeAtScaleCtx c MMany de of
                                                    Refl ->
                                                        InstantiatedAppUse
                                                            (TUOFix oldBody)
                                                            (TUOFix newBody)
                                                            (subCtxTrans (subCtxScaleBF MMany MMany freeE' SMRefl bodyBound) (instantiateUsageScale level m MMany (removeAtBF c freeE)))
    MultAppAbsurd co apart bf len -> case e of
        EAbsurd _ witness ->
            let newCo = coSubst sig c g g' k0 e0 witness sub co
                newApart = apartSubst @c @(cohEvidence k0 e0) apart
             in case instantiateCheckedUsage (subLevel (lenCtx g) c) m (removeAtBF c bf) (removeMultUsageLen g' sub len) of
                    (newBF, newLen) -> case sameLenR newLen of
                        Is d -> InstantiatedAppUse (TUOAbsurd co apart bf len) (TUOAbsurd newCo newApart newBF newLen) (subCtxRefl d)
    MultAppCast co child -> case e of
        ECast body witness -> case openMultAppTree sig c g g' k0 e0 m body sub mult child of
            InstantiatedAppUse old new bound ->
                InstantiatedAppUse
                    (TUOCast co old)
                    (TUOCast (coSubst sig c g g' k0 e0 witness sub co) new)
                    bound
    MultAppCastR rco child -> case e of
        ECastR body witness -> case openMultAppTree sig c g g' k0 e0 m body sub mult child of
            InstantiatedAppUse old new bound ->
                InstantiatedAppUse
                    (TUOCastR rco old)
                    (TUOCastR (rcoSubst sig c g g' k0 e0 witness sub rco) new)
                    bound
    MultAppSubMult sm child -> case e of
        ESubMult body co -> case openMultAppTree sig c g g' k0 e0 m body sub mult child of
            InstantiatedAppUse old new bound ->
                InstantiatedAppUse
                    (TUOSubMult sm old)
                    (TUOSubMult (DepSubst.subMultSubst sig c g g' k0 e0 co sub sm) new)
                    bound

-- | Instantiate a direct pointwise sum of two budgets.
instantiateSumBudget ::
    foreach (c :: Nat) (level :: Nat) (m :: Mult) ->
    SameLen g dp ->
    SameLen g dq ->
    SubCtx dp' (instantiateUsage level m (removeAt c dp)) ->
    SubCtx dq' (instantiateUsage level m (removeAt c dq)) ->
    SubCtx (addCtx dp' dq') (instantiateUsage level m (removeAt c (addCtx dp dq)))
instantiateSumBudget c level m lenP lenQ boundP boundQ =
    case (sameLenR lenP, sameLenR lenQ) of
        (Is dp, Is dq) -> case removeAtAddCtx c (sameLenTrans (sameLenSym lenP) lenQ) of
            Refl -> case instantiateUsageAdd level m (removeAt c dp) (removeAt c dq) of
                Refl -> subCtxAdd boundP boundQ

-- | Instantiate the Many-scaled sum of two machine-integer operands.
instantiateIntAddBudget ::
    foreach (c :: Nat) (level :: Nat) (m :: Mult) ->
    SameLen g da ->
    SameLen g db ->
    BotFreeCtx da ->
    BotFreeCtx da' ->
    BotFreeCtx db ->
    BotFreeCtx db' ->
    SubCtx da' (instantiateUsage level m (removeAt c da)) ->
    SubCtx db' (instantiateUsage level m (removeAt c db)) ->
    SubCtx
        (addCtx (scaleCtx MMany da') (scaleCtx MMany db'))
        (instantiateUsage level m (removeAt c (addCtx (scaleCtx MMany da) (scaleCtx MMany db))))
instantiateIntAddBudget c level m lenA lenB freeA freeA' freeB freeB' boundA boundB =
    case (sameLenR lenA, sameLenR lenB) of
        (Is da, Is db) ->
            let lenMA = scaleCtxLen MMany lenA
                lenMB = scaleCtxLen MMany lenB
             in case (removeAtAddCtx c (sameLenTrans (sameLenSym lenMA) lenMB), removeAtScaleCtx c MMany da, removeAtScaleCtx c MMany db) of
                    (Refl, Refl, Refl) ->
                        case instantiateUsageAdd level m (scaleCtx MMany (removeAt c da)) (scaleCtx MMany (removeAt c db)) of
                            Refl ->
                                subCtxAdd
                                    (subCtxTrans (subCtxScaleBF MMany MMany freeA' SMRefl boundA) (instantiateUsageScale level m MMany (removeAtBF c freeA)))
                                    (subCtxTrans (subCtxScaleBF MMany MMany freeB' SMRefl boundB) (instantiateUsageScale level m MMany (removeAtBF c freeB)))

-- | Opened constructor slots across all six slot kinds with their substituted budget.
type InstantiatedMultSlots :: Sig -> Nat -> List Entry -> List Entry -> RArg -> Expr -> Mult -> List Slot -> List Ty -> List RArg -> List Expr -> List Arg -> UsageCtx -> Type
data InstantiatedMultSlots sig c g g' k0 e0 m slots xs kos es env d where
    InstantiatedMultSlots ::
        TypedSlotsUsageOk sig g slots xs kos es env d ->
        TypedSlotsUsageOk sig g' slots (substTys c (cohEvidence k0 e0) xs) (substRArgs c (cohEvidence k0 e0) kos) (substEs c (cohEvidence k0 e0) es) (substArgs c (cohEvidence k0 e0) env) d' ->
        SubCtx d' (instantiateUsage (subLevel (lenCtx g) c) m (removeAt c d)) ->
        InstantiatedMultSlots sig c g g' k0 e0 m slots xs kos es env d

-- | Open constructor slot trees at a multiplicity cut while keeping field grades in scope.
openMultSlots ::
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (m :: Mult) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (env :: List Arg) ->
    SubstAt sig c g g' k0 e0 (EType (KVal TMultiplicity)) ->
    MultOfTy (lenCtx g') (reflect e0) m ->
    MultSlots sig g slots xs kos es env d ->
    InstantiatedMultSlots sig c g g' k0 e0 m slots xs kos es env d
openMultSlots sig c g g' k0 e0 m slots xs kos es env sub mult tree = case tree of
    MultSlotsNil isG ->
        case (dropZeroUsage sub, instantiateUsageZero (subLevel (lenCtx g) c) m g') of
            (Refl, Refl) -> InstantiatedMultSlots (TSUNil isG) (TSUNil (Is g')) (subCtxRefl (zeroCtx g'))
    MultSlotsEx rest -> case slots of
        SEx _ : more -> case xs of
            x : moreXs -> case openMultSlots sig c g g' k0 e0 m more moreXs kos es (ArgTy x : env) sub mult rest of
                InstantiatedMultSlots oldR newR bound -> InstantiatedMultSlots (TSUEx oldR) (TSUEx newR) bound
    MultSlotsEq rest -> case slots of
        SEq _ _ _ : more -> case kos of
            RANom co : moreKos -> case openMultSlots sig c g g' k0 e0 m more xs moreKos es (ArgCo co : env) sub mult rest of
                InstantiatedMultSlots oldR newR bound -> InstantiatedMultSlots (TSUEq oldR) (TSUEq newR) bound
    MultSlotsEqR rest -> case slots of
        SEqR _ : more -> case kos of
            RARep _ : moreKos -> case openMultSlots sig c g g' k0 e0 m more xs moreKos es env sub mult rest of
                InstantiatedMultSlots oldR newR bound -> InstantiatedMultSlots (TSUEqR oldR) (TSUEqR newR) bound
    MultSlotsSizeOrd rest -> case slots of
        SSizeOrd _ _ _ _ : more -> case kos of
            RASizeOrd _ : moreKos -> case openMultSlots sig c g g' k0 e0 m more xs moreKos es env sub mult rest of
                InstantiatedMultSlots oldR newR bound -> InstantiatedMultSlots (TSUSizeOrd oldR) (TSUSizeOrd newR) bound
    MultSlotsPrim eTree rest -> case slots of
        SPrimField _ : more -> case es of
            e : moreEs ->
                case (openMultAppTree sig c g g' k0 e0 m e sub mult eTree, openMultSlots sig c g g' k0 e0 m more xs kos moreEs env sub mult rest) of
                    (InstantiatedAppUse oldE newE boundE, InstantiatedMultSlots oldR newR boundR) ->
                        InstantiatedMultSlots
                            (TSUPrim oldE oldR)
                            (TSUPrim newE newR)
                            (instantiateCaseBudget c (subLevel (lenCtx g) c) m MMany (typedUsageLen oldE) (typedSlotsUsageLen oldR) (typedUsageBF oldE) (typedUsageBF newE) boundE boundR)
    MultSlotsField grade scope parsed eTree rest -> case slots of
        SField mp f : more -> case es of
            e : moreEs ->
                let canon = multSubstCanon sub
                    level = subLevel (lenCtx g) c
                 in case ( substParamsDUTy Zero c k0 e0 canon env mp
                         , substParamsDUTy Zero c k0 e0 canon env f
                         , substReflect c k0 e0 e
                         ) of
                        (Refl, Refl, Refl) ->
                            case (openMultAppTree sig c g g' k0 e0 m e sub mult eTree, openMultSlots sig c g g' k0 e0 m more xs kos moreEs (ArgTy (reflect e) : env) sub mult rest) of
                                (InstantiatedAppUse oldE newE boundE, InstantiatedMultSlots oldR newR boundR) ->
                                    let newGrade = openScopedGrade c g g' m (substParamsD Zero env mp) sub mult scope parsed
                                     in InstantiatedMultSlots
                                            (TSUField (Is grade) parsed oldE oldR)
                                            (TSUField (Is (substMult level m grade)) newGrade newE newR)
                                            (instantiateCaseBudget c level m grade (typedUsageLen oldE) (typedSlotsUsageLen oldR) (typedUsageBF oldE) (typedUsageBF newE) boundE boundR)

-- | Instantiate the ordered budget of an ordinary or retained application.
instantiateAppBudget ::
    foreach (c :: Nat) (level :: Nat) (m :: Mult) (grade :: Mult) ->
    SameLen g df ->
    SameLen g dx ->
    BotFreeCtx dx ->
    BotFreeCtx dux ->
    SubCtx duf (instantiateUsage level m (removeAt c df)) ->
    SubCtx dux (instantiateUsage level m (removeAt c dx)) ->
    SubCtx (addCtx duf (scaleCtx (substMult level m grade) dux)) (instantiateUsage level m (removeAt c (addCtx df (scaleCtx grade dx))))
instantiateAppBudget c level m grade lenF lenX freeX freeNew boundF boundX =
    case (sameLenR lenF, sameLenR lenX) of
        (Is df, Is dx) ->
            case (removeAtAddCtx c (sameLenTrans (sameLenSym lenF) (scaleCtxLen grade lenX)), removeAtScaleCtx c grade dx) of
                (Refl, Refl) -> case instantiateUsageAdd level m (removeAt c df) (scaleCtx grade (removeAt c dx)) of
                    Refl ->
                        let newGrade = substMult level m grade
                            scaleBound = subCtxScaleBF newGrade newGrade freeNew SMRefl boundX
                            substBound = instantiateUsageScale level m grade (removeAtBF c freeX)
                         in subCtxAdd boundF (subCtxTrans scaleBound substBound)

-- | Apply multiplicity substitution to a pointwise usage bound.
instantiateSubCtx ::
    foreach (level :: Nat) (m :: Mult) ->
    SubCtx d e ->
    SubCtx (instantiateUsage level m d) (instantiateUsage level m e)
instantiateSubCtx _ _ SCNil = SCNil
instantiateSubCtx level m (SCCons u v step rest) =
    SCCons (substUsage level m u) (substUsage level m v) (subUsageSubst level m step) (instantiateSubCtx level m rest)

-- | Bound each opened arm by the substituted source join.
instantiateJoinBound ::
    foreach (c :: Nat) (level :: Nat) (m :: Mult) ->
    SameLen dm du ->
    SubCtx dm' (instantiateUsage level m (removeAt c dm)) ->
    SubCtx du' (instantiateUsage level m (removeAt c du)) ->
    SubCtx (supCtx dm' du') (instantiateUsage level m (removeAt c (supCtx dm du)))
instantiateJoinBound c level m armLen boundM boundU =
    let left = instantiateSubCtx level m (subCtxRemoveAt c (subCtxSupL armLen))
        right = instantiateSubCtx level m (subCtxRemoveAt c (subCtxSupR armLen))
     in subCtxSupLub (subCtxTrans boundM left) (subCtxTrans boundU right)

-- | Add the separately scaled scrutinee to the bound for the opened arms.
instantiateCaseBudget ::
    foreach (c :: Nat) (level :: Nat) (m :: Mult) (grade :: Mult) ->
    SameLen g ds ->
    SameLen g da ->
    BotFreeCtx ds ->
    BotFreeCtx ds' ->
    SubCtx ds' (instantiateUsage level m (removeAt c ds)) ->
    SubCtx da' (instantiateUsage level m (removeAt c da)) ->
    SubCtx
        (addCtx (scaleCtx (substMult level m grade) ds') da')
        (instantiateUsage level m (removeAt c (addCtx (scaleCtx grade ds) da)))
instantiateCaseBudget c level m grade lenS lenA freeS freeNew boundS boundA =
    let caseLen = sameLenTrans (sameLenSym (scaleCtxLen grade lenS)) lenA
     in case (sameLenR lenS, sameLenR lenA) of
            (Is ds, Is da) -> case (removeAtAddCtx c caseLen, removeAtScaleCtx c grade ds) of
                (Refl, Refl) -> case instantiateUsageAdd level m (scaleCtx grade (removeAt c ds)) (removeAt c da) of
                    Refl ->
                        let newGrade = substMult level m grade
                            scaleBound = subCtxScaleBF newGrade newGrade freeNew SMRefl boundS
                            oldScale = instantiateUsageScale level m grade (removeAtBF c freeS)
                         in subCtxAdd (subCtxTrans scaleBound oldScale) boundA

-- | Charge the scrutinee and join the two matchability branches.
instantiateMatchBudget ::
    foreach (c :: Nat) (level :: Nat) (m :: Mult) (grade :: Mult) ->
    SameLen g ds ->
    SameLen g dm ->
    SameLen g du ->
    BotFreeCtx ds ->
    BotFreeCtx ds' ->
    SubCtx ds' (instantiateUsage level m (removeAt c ds)) ->
    SubCtx dm' (instantiateUsage level m (removeAt c dm)) ->
    SubCtx du' (instantiateUsage level m (removeAt c du)) ->
    SubCtx
        (addCtx (scaleCtx (substMult level m grade) ds') (supCtx dm' du'))
        (instantiateUsage level m (removeAt c (addCtx (scaleCtx grade ds) (supCtx dm du))))
instantiateMatchBudget c level m grade lenS lenM lenU freeS freeNew boundS boundM boundU =
    instantiateCaseBudget
        c
        level
        m
        grade
        lenS
        (supCtxLen lenM lenU)
        freeS
        freeNew
        boundS
        (instantiateJoinBound c level m (sameLenTrans (sameLenSym lenM) lenU) boundM boundU)

-- | Open the literal arms at the same cut, under the observed value.
type InstantiatedLitArms :: Sig -> Nat -> List Entry -> List Entry -> RArg -> Expr -> Mult -> PrimTy -> Mult -> List PrimLit -> List Expr -> Expr -> Ty -> UsageCtx -> Type
data InstantiatedLitArms sig c g g' k0 e0 m p q ks arms def r d where
    InstantiatedLitArms ::
        TypedLitAltsUsageOk sig g p q ks arms def r d ->
        TypedLitAltsUsageOk
            sig
            g'
            p
            (substMult (subLevel (lenCtx g) c) m q)
            ks
            (substEs (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) arms)
            (substE (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) def)
            (substTy c (cohEvidence k0 e0) r)
            du ->
        SubCtx du (instantiateUsage (subLevel (lenCtx g) c) m (removeAt c d)) ->
        InstantiatedLitArms sig c g g' k0 e0 m p q ks arms def r d

-- | Transport each local head bound and combine the outer branch bounds.
openMultLitArms ::
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (m :: Mult) (p :: PrimTy) (r :: Ty) (arms :: List Expr) (def :: Expr) ->
    SubstAt sig c g g' k0 e0 (EType (KVal TMultiplicity)) ->
    MultOfTy (lenCtx g') (reflect e0) m ->
    MultLitArms sig g p q ks arms def r d ->
    InstantiatedLitArms sig c g g' k0 e0 m p q ks arms def r d
openMultLitArms sig c g g' k0 e0 m p r arms def sub mult tree =
    case (shiftCohEvidence Zero k0 e0, shiftSubstTy Zero c LEZero (cohEvidence k0 e0) r) of
        (Refl, Refl) -> case arms of
            [] -> case tree of
                MultLitDefault defTree headBound ->
                    case openMultAppTreeUnder sig c g g' k0 e0 m (ETerm (TPrim p)) def sub mult defTree of
                        InstantiatedAppUse old new (SCCons _ middle headUse rest) ->
                            InstantiatedLitArms
                                (TLUNil old headBound)
                                (TLUNil new (subUsageTrans middle headUse (subUsageSubst (subLevel (lenCtx g) c) m headBound)))
                                rest
            (arm : more) -> case tree of
                MultLitArm armTree headBound restTree ->
                    case ( openMultAppTreeUnder sig c g g' k0 e0 m (ETerm (TPrim p)) arm sub mult armTree
                         , openMultLitArms sig c g g' k0 e0 m p r more def sub mult restTree
                         ) of
                        (InstantiatedAppUse old new (SCCons _ middle headUse armBound), InstantiatedLitArms oldRest newRest restBound) ->
                            case typedUsageLen old of
                                SameLenCons _ _ armLen ->
                                    let level = subLevel (lenCtx g) c
                                        head' = subUsageTrans middle headUse (subUsageSubst level m headBound)
                                        armsLen = sameLenTrans (sameLenSym armLen) (typedLitAltsUsageLen oldRest)
                                     in InstantiatedLitArms
                                            (TLUCons old headBound oldRest)
                                            (TLUCons new head' newRest)
                                            (instantiateJoinBound c level m armsLen armBound restBound)

-- | Preserve the length relation after removing the substituted entry.
removeMultUsageLen ::
    foreach (g' :: List Entry) ->
    SubstAt sig c g g' k0 e0 h ->
    SameLen g d ->
    SameLen g' (removeAt c d)
removeMultUsageLen _ (SZ _ _) (SameLenCons _ _ rest) = rest
removeMultUsageLen g' (SS _ _ sub) (SameLenCons _ u rest) = case g' of
    entry : more -> SameLenCons entry u (removeMultUsageLen more sub rest)

-- | Preserve the length and bottom-free premises of a substituted usage vector.
instantiateCheckedUsage ::
    foreach (level :: Nat) (m :: Mult) ->
    BotFreeCtx d ->
    SameLen g d ->
    Tuple2 (BotFreeCtx (instantiateUsage level m d)) (SameLen g (instantiateUsage level m d))
instantiateCheckedUsage _ _ BFCNil SameLenNil = (BFCNil, SameLenNil)
instantiateCheckedUsage level m (BFCCons _ BFZero rest) (SameLenCons entry _ len) =
    case instantiateCheckedUsage level m rest len of
        (new, newLen) -> (BFCCons UZero BFZero new, SameLenCons entry UZero newLen)
instantiateCheckedUsage level m (BFCCons _ (BFMult q) rest) (SameLenCons entry _ len) =
    case instantiateCheckedUsage level m rest len of
        (new, newLen) ->
            let charge = substMult level m q
             in (BFCCons (UMult charge) (BFMult charge) new, SameLenCons entry (UMult charge) newLen)

-- | A single opened arm and its transported slot multiplicities.
type InstantiatedOrdArm :: Sig -> Nat -> List Entry -> List Entry -> RArg -> Expr -> Mult -> Ty -> List Slot -> List Ty -> List Ty -> Ty -> Ty -> Expr -> UsageCtx -> Type
data InstantiatedOrdArm sig c g g' k0 e0 m q slots pis ts hr r arm da where
    InstantiatedOrdArm ::
        TypedUsageOk sig g arm (galtTyH slots pis (tyArgs (revTys ts)) hr r) da ->
        SlotMultsOk (substTy c (cohEvidence k0 e0) q) slots (tyArgs (revTys (substTys c (cohEvidence k0 e0) ts))) (substSlotPis c (cohEvidence k0 e0) slots pis) ->
        TypedUsageOk sig g' (substE c (cohEvidence k0 e0) arm) (galtTyH slots (substSlotPis c (cohEvidence k0 e0) slots pis) (tyArgs (revTys (substTys c (cohEvidence k0 e0) ts))) (substTy c (cohEvidence k0 e0) hr) (substTy c (cohEvidence k0 e0) r)) da' ->
        SubCtx da' (instantiateUsage (subLevel (lenCtx g) c) m (removeAt c da)) ->
        InstantiatedOrdArm sig c g g' k0 e0 m q slots pis ts hr r arm da

-- | Transport an arm's whole function type without traversing its field binders again.
openMultOrdArm ::
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (m :: Mult) (q :: Ty) (slots :: List Slot) (ts :: List Ty) (hr :: Ty) (r :: Ty) (arm :: Expr) ->
    SubstAt sig c g g' k0 e0 (EType (KVal TMultiplicity)) ->
    MultOfTy (lenCtx g') (reflect e0) m ->
    SlotMultsOk q slots (tyArgs (revTys ts)) pis ->
    MultAppTree sig g arm (galtTyH slots pis (tyArgs (revTys ts)) hr r) da ->
    InstantiatedOrdArm sig c g g' k0 e0 m q slots pis ts hr r arm da
openMultOrdArm sig c g g' k0 e0 m q slots ts hr r arm sub mult grades tree =
    let canon = multSubstCanon sub
     in case slotMultsPis q slots (tyArgs (revTys ts)) grades of
            Is pis -> case substRevTys c (cohEvidence k0 e0) ts of
                Refl -> case substTyArgs c (cohEvidence k0 e0) (revTys ts) of
                    Refl -> case substGAltTyH c k0 e0 canon slots pis (revTys ts) hr r of
                        Refl -> case openMultAppTree sig c g g' k0 e0 m arm sub mult tree of
                            InstantiatedAppUse old new bound ->
                                InstantiatedOrdArm old (substSlotMultsOk c k0 e0 canon q slots (tyArgs (revTys ts)) grades) new bound

-- | Open the ordinary alternatives at their shared constructor arguments.
type InstantiatedOrdArms :: Sig -> Nat -> List Entry -> List Entry -> RArg -> Expr -> Mult -> Ty -> List Expr -> List Con -> List Ty -> Ty -> Ty -> UsageCtx -> Type
data InstantiatedOrdArms sig c g g' k0 e0 m q alts cs ts hr r da where
    InstantiatedOrdArms ::
        TypedAltsUsageOk sig g q alts cs ts hr r da ->
        TypedAltsUsageOk sig g' (substTy c (cohEvidence k0 e0) q) (substEs c (cohEvidence k0 e0) alts) cs (substTys c (cohEvidence k0 e0) ts) (substTy c (cohEvidence k0 e0) hr) (substTy c (cohEvidence k0 e0) r) da' ->
        SubCtx da' (instantiateUsage (subLevel (lenCtx g) c) m (removeAt c da)) ->
        InstantiatedOrdArms sig c g g' k0 e0 m q alts cs ts hr r da

-- | Join opened alternatives without changing the original arm order.
openMultOrdArms ::
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (m :: Mult) (q :: Ty) (cs :: List Con) (ts :: List Ty) (hr :: Ty) (r :: Ty) (arms :: List Expr) ->
    SubstAt sig c g g' k0 e0 (EType (KVal TMultiplicity)) ->
    MultOfTy (lenCtx g') (reflect e0) m ->
    MultOrdArms sig g q arms cs ts hr r da ->
    InstantiatedOrdArms sig c g g' k0 e0 m q arms cs ts hr r da
openMultOrdArms sig c g g' k0 e0 m q cs ts hr r arms sub mult tree = case tree of
    MultOrdEmpty bf len ->
        case instantiateCheckedUsage (subLevel (lenCtx g) c) m (removeAtBF c bf) (removeMultUsageLen g' sub len) of
            (newBF, newLen) -> case sameLenR newLen of
                Is d -> InstantiatedOrdArms (TAUEmpty bf len) (TAUEmpty newBF newLen) (subCtxRefl d)
    MultOrdOne grades armTree -> case cs of
        [MkCon slots] -> case arms of
            [arm] -> case openMultOrdArm sig c g g' k0 e0 m q slots ts hr r arm sub mult grades armTree of
                InstantiatedOrdArm old newGrades new bound -> InstantiatedOrdArms (TAUOne grades old) (TAUOne newGrades new) bound
    MultOrdCons grades armTree restTree -> case cs of
        MkCon slots : more -> case arms of
            arm : rest ->
                case ( openMultOrdArm sig c g g' k0 e0 m q slots ts hr r arm sub mult grades armTree
                     , openMultOrdArms sig c g g' k0 e0 m q more ts hr r rest sub mult restTree
                     ) of
                    (InstantiatedOrdArm old newGrades new armBound, InstantiatedOrdArms oldRest newRest restBound) ->
                        let armsLen = sameLenTrans (sameLenSym (typedUsageLen old)) (typedAltsUsageLen oldRest)
                         in InstantiatedOrdArms
                                (TAUCons grades old oldRest)
                                (TAUCons newGrades new newRest)
                                (instantiateJoinBound c (subLevel (lenCtx g) c) m armsLen armBound restBound)

-- | A retained arm opened at the actual constructor number and scrutinee index.
type InstantiatedRetainedArm :: Sig -> Nat -> List Entry -> List Entry -> RArg -> Expr -> Mult -> Ty -> List Ty -> List Ty -> List Ty -> List Ty -> Ty -> Nat -> Nat -> Ty -> Expr -> UsageCtx -> Type
data InstantiatedRetainedArm sig c g g' k0 e0 m q mpis fs pis ts idx d j r arm da where
    InstantiatedRetainedArm ::
        TypedUsageOk sig g arm (altTy pis fs (tyArgs (revTys ts)) idx d j ts r []) da ->
        FieldMultsOk (substTy c (cohEvidence k0 e0) q) mpis (tyArgs (revTys (substTys c (cohEvidence k0 e0) ts))) (substFieldPis c (cohEvidence k0 e0) pis) ->
        TypedUsageOk sig g' (substE c (cohEvidence k0 e0) arm) (altTy (substFieldPis c (cohEvidence k0 e0) pis) fs (tyArgs (revTys (substTys c (cohEvidence k0 e0) ts))) (substTy c (cohEvidence k0 e0) idx) d j (substTys c (cohEvidence k0 e0) ts) (substTy c (cohEvidence k0 e0) r) []) da' ->
        SubCtx da' (instantiateUsage (subLevel (lenCtx g) c) m (removeAt c da)) ->
        InstantiatedRetainedArm sig c g g' k0 e0 m q mpis fs pis ts idx d j r arm da

-- | Substitute the retained arm type and the original field grades together.
openMultRetainedArm ::
    forall d j {pis} {da}.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (m :: Mult) (q :: Ty) (mpis :: List Ty) (fs :: List Ty) (ts :: List Ty) (idx :: Ty) (r :: Ty) (arm :: Expr) ->
    SubstAt sig c g g' k0 e0 (EType (KVal TMultiplicity)) ->
    MultOfTy (lenCtx g') (reflect e0) m ->
    FieldMultsOk q mpis (tyArgs (revTys ts)) pis ->
    MultAppTree sig g arm (altTy pis fs (tyArgs (revTys ts)) idx d j ts r []) da ->
    InstantiatedRetainedArm sig c g g' k0 e0 m q mpis fs pis ts idx d j r arm da
openMultRetainedArm sig c g g' k0 e0 m q mpis fs ts idx r arm sub mult grades tree =
    let canon = multSubstCanon sub
     in case fieldMultsPis q mpis (tyArgs (revTys ts)) grades of
            Is pis -> case substRevTys c (cohEvidence k0 e0) ts of
                Refl -> case substTyArgs c (cohEvidence k0 e0) (revTys ts) of
                    Refl -> case substAltTy @d @j c k0 e0 canon pis fs (tyArgs (revTys ts)) idx ts r [] of
                        Refl -> case openMultAppTree sig c g g' k0 e0 m arm sub mult tree of
                            InstantiatedAppUse old new bound ->
                                InstantiatedRetainedArm old (substFieldMultsOk c k0 e0 canon q mpis (tyArgs (revTys ts)) grades) new bound

-- | One instantiated GADT retained arm with its substituted slot grades.
type InstantiatedRetainedArmGadt :: Sig -> Nat -> List Entry -> List Entry -> RArg -> Expr -> Mult -> Ty -> List Slot -> List Ty -> List Ty -> Ty -> Nat -> Nat -> Ty -> Expr -> UsageCtx -> Type
data InstantiatedRetainedArmGadt sig c g g' k0 e0 m q slots pis ts idx d j r arm da where
    InstantiatedRetainedArmGadt ::
        TypedUsageOk sig g arm (galtRTy slots pis (tyArgs (revTys ts)) idx d j ts (slotOrder slots) r [] [] []) da ->
        SlotMultsOk (substTy c (cohEvidence k0 e0) q) slots (tyArgs (revTys (substTys c (cohEvidence k0 e0) ts))) (substSlotPis c (cohEvidence k0 e0) slots pis) ->
        TypedUsageOk sig g' (substE c (cohEvidence k0 e0) arm) (galtRTy slots (substSlotPis c (cohEvidence k0 e0) slots pis) (tyArgs (revTys (substTys c (cohEvidence k0 e0) ts))) (substTy c (cohEvidence k0 e0) idx) d j (substTys c (cohEvidence k0 e0) ts) (slotOrder slots) (substTy c (cohEvidence k0 e0) r) [] [] []) da' ->
        SubCtx da' (instantiateUsage (subLevel (lenCtx g) c) m (removeAt c da)) ->
        InstantiatedRetainedArmGadt sig c g g' k0 e0 m q slots pis ts idx d j r arm da

-- | Substitute a GADT retained arm type and its original slot grades together.
openMultRetainedArmGadt ::
    forall d j {pis} {da}.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (m :: Mult) (q :: Ty) (slots :: List Slot) (ts :: List Ty) (idx :: Ty) (r :: Ty) (arm :: Expr) ->
    SubstAt sig c g g' k0 e0 (EType (KVal TMultiplicity)) ->
    MultOfTy (lenCtx g') (reflect e0) m ->
    SlotMultsOk q slots (tyArgs (revTys ts)) pis ->
    MultAppTree sig g arm (galtRTy slots pis (tyArgs (revTys ts)) idx d j ts (slotOrder slots) r [] [] []) da ->
    InstantiatedRetainedArmGadt sig c g g' k0 e0 m q slots pis ts idx d j r arm da
openMultRetainedArmGadt sig c g g' k0 e0 m q slots ts idx r arm sub mult grades tree =
    let canon = multSubstCanon sub
     in case slotMultsPis q slots (tyArgs (revTys ts)) grades of
            Is pis -> case substRevTys c (cohEvidence k0 e0) ts of
                Refl -> case substTyArgs c (cohEvidence k0 e0) (revTys ts) of
                    Refl -> case substGAltRTy @d @j c k0 e0 canon slots pis (revTys ts) idx ts (slotOrder slots) r [] [] [] of
                        Refl -> case openMultAppTree sig c g g' k0 e0 m arm sub mult tree of
                            InstantiatedAppUse old new bound ->
                                InstantiatedRetainedArmGadt old (substSlotMultsOk c k0 e0 canon q slots (tyArgs (revTys ts)) grades) new bound

-- | The opened retained alternatives and their bound in the original branch join.
type InstantiatedRetainedArms :: Sig -> Nat -> List Entry -> List Entry -> RArg -> Expr -> Mult -> Ty -> List Expr -> List Con -> List Ty -> Ty -> Nat -> Nat -> Ty -> UsageCtx -> Type
data InstantiatedRetainedArms sig c g g' k0 e0 m q alts cs ts idx d j r da where
    InstantiatedRetainedArms ::
        TypedAltsRUsageOk sig g q alts cs ts idx d j r da ->
        TypedAltsRUsageOk sig g' (substTy c (cohEvidence k0 e0) q) (substEs c (cohEvidence k0 e0) alts) cs (substTys c (cohEvidence k0 e0) ts) (substTy c (cohEvidence k0 e0) idx) d j (substTy c (cohEvidence k0 e0) r) da' ->
        SubCtx da' (instantiateUsage (subLevel (lenCtx g) c) m (removeAt c da)) ->
        InstantiatedRetainedArms sig c g g' k0 e0 m q alts cs ts idx d j r da

-- | Advance the constructor number with the tail and combine the directed bounds.
openMultRetainedArms ::
    forall d j {da}.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (m :: Mult) (q :: Ty) (cs :: List Con) (ts :: List Ty) (idx :: Ty) (r :: Ty) (arms :: List Expr) ->
    SubstAt sig c g g' k0 e0 (EType (KVal TMultiplicity)) ->
    MultOfTy (lenCtx g') (reflect e0) m ->
    MultRetainedArms sig g q arms cs ts idx d j r da ->
    InstantiatedRetainedArms sig c g g' k0 e0 m q arms cs ts idx d j r da
openMultRetainedArms sig c g g' k0 e0 m q cs ts idx r arms sub mult tree = case tree of
    MultRetainedEmpty bf len ->
        case instantiateCheckedUsage (subLevel (lenCtx g) c) m (removeAtBF c bf) (removeMultUsageLen g' sub len) of
            (newBF, newLen) -> case sameLenR newLen of
                Is d' -> InstantiatedRetainedArms (TARUEmpty bf len) (TARUEmpty newBF newLen) (subCtxRefl d')
    MultRetainedOne fields grades armTree -> case cs of
        [MkCon slots] -> case arms of
            [arm] -> case fieldsMultsVal slots fields of
                Is2 mpis fs -> case openMultRetainedArm @d @j sig c g g' k0 e0 m q mpis fs ts idx r arm sub mult grades armTree of
                    InstantiatedRetainedArm old newGrades new bound -> InstantiatedRetainedArms (TARUOne fields grades old) (TARUOne fields newGrades new) bound
    MultRetainedCons fields grades armTree restTree -> case cs of
        MkCon slots : more -> case arms of
            arm : rest -> case fieldsMultsVal slots fields of
                Is2 mpis fs ->
                    case ( openMultRetainedArm @d @j sig c g g' k0 e0 m q mpis fs ts idx r arm sub mult grades armTree
                         , openMultRetainedArms @d @(Succ j) sig c g g' k0 e0 m q more ts idx r rest sub mult restTree
                         ) of
                        (InstantiatedRetainedArm old newGrades new armBound, InstantiatedRetainedArms oldRest newRest restBound) ->
                            let armsLen = sameLenTrans (sameLenSym (typedUsageLen old)) (typedAltsRUsageLen oldRest)
                             in InstantiatedRetainedArms
                                    (TARUCons fields grades old oldRest)
                                    (TARUCons fields newGrades new newRest)
                                    (instantiateJoinBound c (subLevel (lenCtx g) c) m armsLen armBound restBound)
    MultRetainedOneGadt grs grades armTree -> case cs of
        [MkCon slots] -> case arms of
            [arm] -> case openMultRetainedArmGadt @d @j sig c g g' k0 e0 m q slots ts idx r arm sub mult grades armTree of
                InstantiatedRetainedArmGadt old newGrades new bound ->
                    InstantiatedRetainedArms (TARUOneGadt grs grades old) (TARUOneGadt grs newGrades new) bound
    MultRetainedConsGadt grs grades armTree restTree -> case cs of
        MkCon slots : more -> case arms of
            arm : rest ->
                case ( openMultRetainedArmGadt @d @j sig c g g' k0 e0 m q slots ts idx r arm sub mult grades armTree
                     , openMultRetainedArms @d @(Succ j) sig c g g' k0 e0 m q more ts idx r rest sub mult restTree
                     ) of
                    (InstantiatedRetainedArmGadt old newGrades new armBound, InstantiatedRetainedArms oldRest newRest restBound) ->
                        let armsLen = sameLenTrans (sameLenSym (typedUsageLen old)) (typedAltsRUsageLen oldRest)
                         in InstantiatedRetainedArms
                                (TARUConsGadt grs grades old oldRest)
                                (TARUConsGadt grs newGrades new newRest)
                                (instantiateJoinBound c (subLevel (lenCtx g) c) m armsLen armBound restBound)

-- | Carry the same context substitution under the next binder.
openMultAppTreeUnder ::
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (m :: Mult) (binder :: Entry) (body :: Expr) ->
    SubstAt sig c g g' k0 e0 (EType (KVal TMultiplicity)) ->
    MultOfTy (lenCtx g') (reflect e0) m ->
    MultAppTree sig (binder : g) body a d ->
    InstantiatedAppUse sig (Succ c) (binder : g) (substEntry c (cohEvidence k0 e0) binder : g') (shiftRArg Zero k0) (shiftE Zero e0) m body a d
openMultAppTreeUnder sig c g g' k0 e0 m binder body sub mult child =
    case shiftReflect Zero e0 of
        Refl ->
            openMultAppTree
                sig
                (Succ c)
                (binder : g)
                (substEntry c (cohEvidence k0 e0) binder : g')
                (shiftRArg Zero k0)
                (shiftE Zero e0)
                m
                body
                (under @binder sig c g' sub)
                (weakenGrade mult)
                child

-- | Open the checked application tree in the single erased beta step.
preserveNeedMultTreeBeta ::
    foreach (sig :: Sig) (g :: List Entry) (t :: Ty) (m :: Mult) (body :: Expr) ->
    HasKind sig g t (KVal TMultiplicity) ->
    MultOfTy (lenCtx g) t m ->
    HasType sig (EType (KVal TMultiplicity) : g) body a ->
    MultAppTree sig (EType (KVal TMultiplicity) : g) body a (UZero : d) ->
    LiveNeedStep
        sig
        g
        (ETApp (ETLam mode (KVal TMultiplicity) body) t)
        (substE Zero (typeRepl t) body)
        (instTy a t)
        (instantiateUsage (lenCtx g) m d)
preserveNeedMultTreeBeta sig g t m body kind mult typing tree =
    let sub = SZ (Is (EType (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity))) (HitType (Is t) kind)
     in case kindedCanon t kind of
            Refl -> case openMultAppTree sig Zero (EType (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) : g) g (RANom (CoRefl unitBody)) (unreflect t) m body sub mult tree of
                InstantiatedAppUse _ use bound -> case eraseSubst Zero (typeRepl t) body of
                    Refl -> case irrelSubst Zero (eraseTerm (replE (typeRepl t))) body (AtIrrelType EHere) typing of
                        Refl ->
                            LiveNeedStep
                                (tySubst sig Zero (EType (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) : g) g (RANom (CoRefl unitBody)) (unreflect t) body sub typing)
                                use
                                bound
                                NUnbox

{- | Contract a checked multiplicity redex when its body can be recovered.
Return the parsed grade with the step and its instantiated usage bound.
The two pre-instantiation body types must agree by recovery.
-}
preserveCheckedNeedMultBeta ::
    foreach (sig :: Sig) (g :: List Entry) (t :: Ty) (body :: Expr) ->
    WfCtx sig g ->
    HasType sig g (ETApp (ETLam mode (KVal TMultiplicity) body) t) a ->
    TypedUsageOk sig g (ETApp (ETLam mode (KVal TMultiplicity) body) t) a d ->
    Maybe
        ( some ( m ::
                    Mult
               ) |
            Tuple2
                (MultOfTy (lenCtx g) t m)
                (LiveNeedStep sig g (ETApp (ETLam mode (KVal TMultiplicity) body) t) (substE Zero (typeRepl t) body) a (instantiateUsage (lenCtx g) m d))
        )
preserveCheckedNeedMultBeta sig g t body wf (TyTApp (TyTLam wk _ bodyTy) kind) (TUOTApp (TUOTLam bodyUse headBound)) =
    case headBound of
        SUZero ->
            case ( parseMultAt (lenCtx g) t
                 , recoverMultAppTree sig (EType (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) : g) body (ExtendCtx (TypeEntry wk) wf) bodyTy bodyUse
                 ) of
                (Just (ParsedMult m mult), Just (Refl, tree)) -> Just (Pair m (mult, preserveNeedMultTreeBeta sig g t m body kind mult bodyTy tree))
                _ -> Nothing
        SUBot -> case typedUsageBF bodyUse of
            BFCCons _ impossible _ -> case impossible of {}

-- | The original checked redex and its step at the same source budget.
type CheckedMultBeta :: Sig -> List Entry -> TermMode -> Ty -> Expr -> Ty -> Type
data CheckedMultBeta sig g mode t body a where
    CheckedMultBeta ::
        forall {sig} {g} {mode} {t} {body} {a}.
        foreach (d :: UsageCtx) (m :: Mult) ->
        MultOfTy (lenCtx g) t m ->
        TypedUsageOk sig g (ETApp (ETLam mode (KVal TMultiplicity) body) t) a d ->
        LiveNeedStep sig g (ETApp (ETLam mode (KVal TMultiplicity) body) t) (substE Zero (typeRepl t) body) a (instantiateUsage (lenCtx g) m d) ->
        CheckedMultBeta sig g mode t body a

{- | Check the function of a typed multiplicity redex and open its recovered body.
Checking the lambda preserves its universal result type. Its body types
therefore agree before instantiation, including for a size-order lambda.
-}
checkNeedMultBeta ::
    foreach (sig :: Sig) (g :: List Entry) (mode :: TermMode) (t :: Ty) (body :: Expr) ->
    WfCtx sig g ->
    HasType sig g (ETApp (ETLam mode (KVal TMultiplicity) body) t) a ->
    Maybe (CheckedMultBeta sig g mode t body a)
checkNeedMultBeta sig g mode t body wf (TyTApp fnTy@(TyTLam _ _ bodyTy) kind) =
    case checkMultBetaBody sig g mode body wf fnTy of
        Just (CheckedMultBody d bodyUse tree) -> case parseMultAt (lenCtx g) t of
            Just (ParsedMult m mult) ->
                Just (CheckedMultBeta d m mult (TUOTApp (TUOTLam bodyUse SUZero)) (preserveNeedMultTreeBeta sig g t m body kind mult bodyTy tree))
            Nothing -> Nothing
        Nothing -> Nothing

-- | A recovered beta body with zero charge at the erased binder.
type CheckedMultBody :: Sig -> List Entry -> Expr -> Ty -> Type
data CheckedMultBody sig g body a where
    CheckedMultBody ::
        forall {sig} {g} {body} {a}.
        foreach (d :: UsageCtx) ->
        TypedUsageOk sig (EType (KVal TMultiplicity) : g) body a (UZero : d) ->
        MultAppTree sig (EType (KVal TMultiplicity) : g) body a (UZero : d) ->
        CheckedMultBody sig g body a

-- | First-order witness of an absurd branch for single-pass 'MultAppTree' checking.
type MultAbsurdBranch :: Sig -> List Entry -> Expr -> Ty -> Type
data MultAbsurdBranch sig g e a where
    MABAbsurd ::
        CoHas sig g co t1 t2 ->
        Apart t1 t2 ->
        MultAbsurdBranch sig g (EAbsurd r co) r
    MABLam ::
        HasKind sig g mp (KVal TMultiplicity) ->
        Is pm ->
        MultOfTy (lenCtx g) mp pm ->
        Is h2 ->
        MultAbsurdBranch sig (ETerm a : g) body b ->
        MultAbsurdBranch sig g (ELam tm mp a body) (TArr tm (TTm (EMatch Unmatchable)) mp TypeHeadLifted h2 a (lowerTy b))
    MABLamR ::
        HasKind sig g mp (KVal TMultiplicity) ->
        Is pm ->
        MultOfTy (lenCtx g) mp pm ->
        MultAbsurdBranch sig (ERet a : g) body b ->
        MultAbsurdBranch sig g (ELamR tm vis mp a body) (mkRetFun tm vis mp a b)
    MABTLam ::
        MultAbsurdBranch sig (EType k : g) body b ->
        MultAbsurdBranch sig g (ETLam tm k body) (TAll tm (TTm (EMatch Unmatchable)) k b)
    MABCoLam ::
        Is k1 ->
        Is k2 ->
        MultAbsurdBranch sig (ECoer t1 t2 : g) body b ->
        MultAbsurdBranch sig g (ECoLam t1 t2 body) (TCoArr k1 k2 t1 t2 b)
    MABCoLamR ::
        MultAbsurdBranch sig (ECoerR t1 t2 : g) body b ->
        MultAbsurdBranch sig g (ECoLamR t1 t2 body) (TCoArrR t1 t2 b)
    MABSizeOrdLam ::
        Is r ->
        MultAbsurdBranch sig (ESizeOrd p : g) body (shiftTy Zero r) ->
        MultAbsurdBranch sig g (ESizeOrdLam p body) (TSizeArr p r)
    MABCast ::
        CoHas sig g co t1 t2 ->
        MultAbsurdBranch sig g e t1 ->
        MultAbsurdBranch sig g (ECast e co) t2
    MABCastR ::
        RCoHas sig g rco t1 t2 ->
        MultAbsurdBranch sig g e t1 ->
        MultAbsurdBranch sig g (ECastR e rco) t2
    MABSubMult ::
        SubMultHas sig g sc t1 t2 ->
        MultAbsurdBranch sig g e t1 ->
        MultAbsurdBranch sig g (ESubMult e sc) t2

-- | Instantiate an absurd branch witness at any valid 'BotFreeCtx' usage.
instantiateAbsurdMultTree ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) (delta :: UsageCtx) ->
    MultAbsurdBranch sig g e a ->
    BotFreeCtx delta ->
    SameLen g delta ->
    MultAppTree sig g e a delta
instantiateAbsurdMultTree _ _ _ _ (MABAbsurd co apart) bf sl = MultAppAbsurd co apart bf sl
instantiateAbsurdMultTree sig g (ELam _ mp a body) delta (MABLam kmp (Is pm) eq (Is h2) ab) bf sl =
    case instantiateAbsurdMultTree sig (ETerm a : g) body (UMult pm : delta) ab (BFCCons (UMult pm) (BFMult pm) bf) (SameLenCons (ETerm a) (UMult pm) sl) of
        bodyTree -> case multTreeType sig (ETerm a : g) body bodyTree of
            Is b -> MultAppLam mp pm h2 a b kmp eq bodyTree (SUMult SMRefl)
instantiateAbsurdMultTree sig g (ELamR _ _ mp a body) delta (MABLamR kmp (Is pm) eq ab) bf sl =
    case instantiateAbsurdMultTree sig (ERet a : g) body (UMult pm : delta) ab (BFCCons (UMult pm) (BFMult pm) bf) (SameLenCons (ERet a) (UMult pm) sl) of
        bodyTree -> case multTreeType sig (ERet a : g) body bodyTree of
            Is b -> MultAppLamR mp pm a b kmp eq bodyTree (SUMult SMRefl)
instantiateAbsurdMultTree sig g (ETLam _ k body) delta (MABTLam ab) bf sl =
    MultAppTLam
        (instantiateAbsurdMultTree sig (EType k : g) body (UZero : delta) ab (BFCCons UZero BFZero bf) (SameLenCons (EType k) UZero sl))
        SUZero
instantiateAbsurdMultTree sig g (ECoLam t1 t2 body) delta (MABCoLam ik1 ik2 ab) bf sl =
    MultAppCoLam
        ik1
        ik2
        (instantiateAbsurdMultTree sig (ECoer t1 t2 : g) body (UZero : delta) ab (BFCCons UZero BFZero bf) (SameLenCons (ECoer t1 t2) UZero sl))
        SUZero
instantiateAbsurdMultTree sig g (ECoLamR t1 t2 body) delta (MABCoLamR ab) bf sl =
    MultAppRepLam
        (instantiateAbsurdMultTree sig (ECoerR t1 t2 : g) body (UZero : delta) ab (BFCCons UZero BFZero bf) (SameLenCons (ECoerR t1 t2) UZero sl))
        SUZero
instantiateAbsurdMultTree sig g (ESizeOrdLam p body) delta (MABSizeOrdLam (Is r) ab) bf sl =
    MultAppOrderLam
        r
        (instantiateAbsurdMultTree sig (ESizeOrd p : g) body (UZero : delta) ab (BFCCons UZero BFZero bf) (SameLenCons (ESizeOrd p) UZero sl))
        SUZero
instantiateAbsurdMultTree sig g (ECast e0 _) delta (MABCast c ab) bf sl =
    MultAppCast c (instantiateAbsurdMultTree sig g e0 delta ab bf sl)
instantiateAbsurdMultTree sig g (ECastR e0 _) delta (MABCastR r ab) bf sl =
    MultAppCastR r (instantiateAbsurdMultTree sig g e0 delta ab bf sl)
instantiateAbsurdMultTree sig g (ESubMult e0 _) delta (MABSubMult s ab) bf sl =
    MultAppSubMult s (instantiateAbsurdMultTree sig g e0 delta ab bf sl)

-- | Recover the runtime type of a 'MultAppTree' without consulting 'HasType'.
multTreeType ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) ->
    MultAppTree sig g e a d ->
    Is a
multTreeType _ g e (MultAppLeaf form use) = erasedUseType g e form use
multTreeType _ _ _ (MultAppMatch _) = Is TMatchability
multTreeType _ _ _ (MultAppMultOne _) = Is TMultiplicity
multTreeType _ _ _ (MultAppMultMany _) = Is TMultiplicity
multTreeType _ _ _ (MultAppMultMul _ _) = Is TMultiplicity
multTreeType _ _ _ (MultAppIntAdd _ _) = Is (TPrim PInt)
multTreeType sig g (EApp f _) (MultAppNode _ _ _ _ fn _) = case multTreeType sig g f fn of
    Is (TArr _ _ _ _ _ _ b) -> Is b
multTreeType _ _ (EApp _ x) (MultAppRetained _ _ b _ _ _ _) = Is (instTm b x)
multTreeType _ _ (ETApp _ u) (MultAppType b _) = Is (instTy b u)
multTreeType _ _ (ECoApp _ co) (MultAppCo b _) = Is (instCo b co)
multTreeType _ _ (ECoAppR _ co) (MultAppRep b _) = Is (instRCo b co)
multTreeType sig g (ESizeOrdApp f _) (MultAppOrder fn) = case multTreeType sig g f fn of
    Is (TSizeArr _ b) -> Is b
multTreeType _ _ (ELam tm _ _ _) (MultAppLam p _ h2 dom r _ _ _ _) = Is (TArr tm (TTm (EMatch Unmatchable)) p (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) h2 dom (lowerTy r))
multTreeType _ _ (ELamR tm vis _ _ _) (MultAppLamR p _ dom r _ _ _ _) = Is (mkRetFun tm vis p dom r)
multTreeType sig g (ETLam tm k body) (MultAppTLam b _) = case multTreeType sig (EType k : g) body b of
    Is r -> Is (TAll tm (TTm (EMatch Unmatchable)) k r)
multTreeType sig g (ECoLam l r body) (MultAppCoLam (Is k1) (Is k2) b _) = case multTreeType sig (ECoer l r : g) body b of
    Is a -> Is (TCoArr k1 k2 l r a)
multTreeType sig g (ECoLamR l r body) (MultAppRepLam b _) = case multTreeType sig (ECoerR l r : g) body b of
    Is a -> Is (TCoArrR l r a)
multTreeType _ _ (ESizeOrdLam p _) (MultAppOrderLam r _ _) = Is (TSizeArr p r)
multTreeType _ _ (ECon d _ ts _ _ _ _) (MultAppCon _ _ _) = Is (tConApp d ts)
multTreeType sig g (ESolo field) (MultAppSolo f) = case multTreeType sig g field f of
    Is a -> Is (TSolo a)
multTreeType sig g (ECaseSolo _ arm) (MultAppCaseSolo _ _ _ _ _ a) = case multTreeType sig g arm a of
    Is (TArr _ _ _ _ _ _ r) -> Is r
multTreeType _ _ (ECaseMatch _ r _ _) (MultAppMatchCase _ _ _ _) = Is r
multTreeType _ _ (ECaseLit _ r _ _ _) (MultAppLitCase _ _ _ _) = Is r
multTreeType _ _ (ECase _ _ r _) (MultAppOrdCase _ _ _ _ _ _ _ _ _ _ _) = Is r
multTreeType _ _ (ECaseR _ _ _ _ r _) (MultAppRetainedCase _ _ _ _ _ _ _ _ _ _) = Is r
multTreeType _ _ (ELet _ _ _ _) (MultAppLet _ _ _ r _ _ _ _ _ _) = Is (lowerTy r)
multTreeType _ _ (EFix _ _) (MultAppFix a _) = Is a
multTreeType _ _ (EAbsurd r _) (MultAppAbsurd _ _ _ _) = Is r
multTreeType sig g (ECast _ co) (MultAppCast c _) = case coEnds sig g co c of
    Is2 _ b -> Is b
multTreeType sig g (ECastR _ rco) (MultAppCastR r _) = case rcoEnds sig g rco r of
    Is2 _ b -> Is b
multTreeType sig g (ESubMult _ sc) (MultAppSubMult s _) = case subMultEnds sig g sc s of
    Is2 _ b -> Is b

-- | Witness that all ordinary case arms in a 'MultAppTree' check are absurd.
data AllAbsurdMultOrdArms sig g q alts cs ts hr r where
    AAMOEmpty :: AllAbsurdMultOrdArms sig g q [] [] ts hr r
    AAMOOne ::
        SlotMultsOk q slots (tyArgs (revTys ts)) pis ->
        MultAbsurdBranch sig g alt (galtTyH slots pis (tyArgs (revTys ts)) hr r) ->
        AllAbsurdMultOrdArms sig g q [alt] [MkCon slots] ts hr r
    AAMOCons ::
        SlotMultsOk q slots (tyArgs (revTys ts)) pis ->
        MultAbsurdBranch sig g alt (galtTyH slots pis (tyArgs (revTys ts)) hr r) ->
        AllAbsurdMultOrdArms sig g q (a2 : alts) (c2 : cs) ts hr r ->
        AllAbsurdMultOrdArms sig g q (alt : a2 : alts) (MkCon slots : c2 : cs) ts hr r

-- | Checked output of ordinary case arms as a 'MultOrdArms'.
data CheckedMultOrdArms sig g q alts cs ts hr r where
    CheckedMultOrdArms ::
        foreach (delta :: UsageCtx) ->
        MultOrdArms sig g q alts cs ts hr r delta ->
        CheckedMultOrdArms sig g q alts cs ts hr r

-- | Instantiate all-absurd ordinary arms at a target 'BotFreeCtx' usage.
instantiateAbsurdMultOrdArms ::
    foreach (sig :: Sig) (g :: List Entry) (alts :: List Expr) (delta :: UsageCtx) ->
    AllAbsurdMultOrdArms sig g q alts cs ts hr r ->
    BotFreeCtx delta ->
    SameLen g delta ->
    CheckedMultOrdArms sig g q alts cs ts hr r
instantiateAbsurdMultOrdArms _ _ [] delta AAMOEmpty bf sl = CheckedMultOrdArms delta (MultOrdEmpty bf sl)
instantiateAbsurdMultOrdArms sig g [alt] delta (AAMOOne sm ab) bf sl =
    CheckedMultOrdArms delta (MultOrdOne sm (instantiateAbsurdMultTree sig g alt delta ab bf sl))
instantiateAbsurdMultOrdArms sig g (alt : a2 : alts) delta (AAMOCons sm ab rest) bf sl =
    let uAlt = instantiateAbsurdMultTree sig g alt delta ab bf sl
     in case instantiateAbsurdMultOrdArms sig g (a2 : alts) delta rest bf sl of
            CheckedMultOrdArms dRest uRest -> CheckedMultOrdArms (supCtx delta dRest) (MultOrdCons sm uAlt uRest)

-- | Witness that all retained case arms in a 'MultAppTree' check are absurd.
data AllAbsurdMultRetainedArms sig g q alts cs ts idx d j r where
    AAMREmpty :: AllAbsurdMultRetainedArms sig g q [] [] ts idx d j r
    AAMROne ::
        FieldsOf slots mpis fs ->
        FieldMultsOk q mpis (tyArgs (revTys ts)) pis ->
        MultAbsurdBranch sig g alt (altTy pis fs (tyArgs (revTys ts)) idx d j ts r []) ->
        AllAbsurdMultRetainedArms sig g q [alt] [MkCon slots] ts idx d j r
    AAMRCons ::
        FieldsOf slots mpis fs ->
        FieldMultsOk q mpis (tyArgs (revTys ts)) pis ->
        MultAbsurdBranch sig g alt (altTy pis fs (tyArgs (revTys ts)) idx d j ts r []) ->
        AllAbsurdMultRetainedArms sig g q (a2 : alts) (c2 : cs) ts idx d (Succ j) r ->
        AllAbsurdMultRetainedArms sig g q (alt : a2 : alts) (MkCon slots : c2 : cs) ts idx d j r
    AAMROneGadt ::
        NonVanillaRetSlots slots ->
        SlotMultsOk q slots (tyArgs (revTys ts)) pis ->
        MultAbsurdBranch sig g alt (galtRTy slots pis (tyArgs (revTys ts)) idx d j ts (slotOrder slots) r [] [] []) ->
        AllAbsurdMultRetainedArms sig g q [alt] [MkCon slots] ts idx d j r
    AAMRConsGadt ::
        NonVanillaRetSlots slots ->
        SlotMultsOk q slots (tyArgs (revTys ts)) pis ->
        MultAbsurdBranch sig g alt (galtRTy slots pis (tyArgs (revTys ts)) idx d j ts (slotOrder slots) r [] [] []) ->
        AllAbsurdMultRetainedArms sig g q (a2 : alts) (c2 : cs) ts idx d (Succ j) r ->
        AllAbsurdMultRetainedArms sig g q (alt : a2 : alts) (MkCon slots : c2 : cs) ts idx d j r

-- | Checked output of retained case arms as a 'MultRetainedArms'.
data CheckedMultRetainedArms sig g q alts cs ts idx d j r where
    CheckedMultRetainedArms ::
        foreach (delta :: UsageCtx) ->
        MultRetainedArms sig g q alts cs ts idx d j r delta ->
        CheckedMultRetainedArms sig g q alts cs ts idx d j r

-- | Instantiate all-absurd retained arms at a target 'BotFreeCtx' usage.
instantiateAbsurdMultRetainedArms ::
    foreach (sig :: Sig) (g :: List Entry) (alts :: List Expr) (delta :: UsageCtx) ->
    AllAbsurdMultRetainedArms sig g q alts cs ts idx d j r ->
    BotFreeCtx delta ->
    SameLen g delta ->
    CheckedMultRetainedArms sig g q alts cs ts idx d j r
instantiateAbsurdMultRetainedArms _ _ [] delta AAMREmpty bf sl = CheckedMultRetainedArms delta (MultRetainedEmpty bf sl)
instantiateAbsurdMultRetainedArms sig g [alt] delta (AAMROne fo fm ab) bf sl =
    CheckedMultRetainedArms delta (MultRetainedOne fo fm (instantiateAbsurdMultTree sig g alt delta ab bf sl))
instantiateAbsurdMultRetainedArms sig g (alt : a2 : alts) delta (AAMRCons fo fm ab rest) bf sl =
    let uAlt = instantiateAbsurdMultTree sig g alt delta ab bf sl
     in case instantiateAbsurdMultRetainedArms sig g (a2 : alts) delta rest bf sl of
            CheckedMultRetainedArms dRest uRest -> CheckedMultRetainedArms (supCtx delta dRest) (MultRetainedCons fo fm uAlt uRest)
instantiateAbsurdMultRetainedArms sig g [alt] delta (AAMROneGadt grs sm ab) bf sl =
    CheckedMultRetainedArms delta (MultRetainedOneGadt grs sm (instantiateAbsurdMultTree sig g alt delta ab bf sl))
instantiateAbsurdMultRetainedArms sig g (alt : a2 : alts) delta (AAMRConsGadt grs sm ab rest) bf sl =
    let uAlt = instantiateAbsurdMultTree sig g alt delta ab bf sl
     in case instantiateAbsurdMultRetainedArms sig g (a2 : alts) delta rest bf sl of
            CheckedMultRetainedArms dRest uRest -> CheckedMultRetainedArms (supCtx delta dRest) (MultRetainedConsGadt grs sm uAlt uRest)

-- | Intermediate result of single-pass 'MultAppTree' checking.
data MultTreeRes sig g e a where
    MTRConcrete ::
        Is a ->
        foreach (delta :: UsageCtx) ->
        MultAppTree sig g e a delta ->
        MultTreeRes sig g e a
    MTRAbsurd ::
        Is a ->
        MultAbsurdBranch sig g e a ->
        MultTreeRes sig g e a

-- | Realized concrete 'MultAppTree' with its runtime type.
data ConcreteMultTree sig g e a where
    ConcreteMultTree ::
        Is a ->
        foreach (delta :: UsageCtx) ->
        MultAppTree sig g e a delta ->
        ConcreteMultTree sig g e a

-- | Realize a 'MultTreeRes', defaulting standalone absurd terms to 'zeroCtx'.
toConcreteMultTree ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) ->
    MultTreeRes sig g e a ->
    ConcreteMultTree sig g e a
toConcreteMultTree _ _ _ (MTRConcrete ia delta t) = ConcreteMultTree ia delta t
toConcreteMultTree sig g e (MTRAbsurd ia ab) =
    ConcreteMultTree ia (zeroCtx g) (instantiateAbsurdMultTree sig g e (zeroCtx g) ab (zeroCtxBF g) (zeroCtxLen g))

-- | Intermediate result of checking ordinary case arms into 'MultOrdArms'.
data MultOrdArmsRes sig g q alts cs ts hr r where
    MORConcrete ::
        foreach (delta :: UsageCtx) ->
        MultOrdArms sig g q alts cs ts hr r delta ->
        MultOrdArmsRes sig g q alts cs ts hr r
    MORAllAbsurd ::
        AllAbsurdMultOrdArms sig g q alts cs ts hr r ->
        MultOrdArmsRes sig g q alts cs ts hr r

-- | Realize 'MultOrdArmsRes' at 'zeroCtx' when every branch is absurd.
toConcreteMultOrdArms ::
    foreach (sig :: Sig) (g :: List Entry) (alts :: List Expr) ->
    MultOrdArmsRes sig g q alts cs ts hr r ->
    CheckedMultOrdArms sig g q alts cs ts hr r
toConcreteMultOrdArms _ _ _ (MORConcrete delta u) = CheckedMultOrdArms delta u
toConcreteMultOrdArms sig g alts (MORAllAbsurd aa) = instantiateAbsurdMultOrdArms sig g alts (zeroCtx g) aa (zeroCtxBF g) (zeroCtxLen g)

-- | Intermediate result of checking retained case arms into 'MultRetainedArms'.
data MultRetainedArmsRes sig g q alts cs ts idx d j r where
    MRRConcrete ::
        foreach (delta :: UsageCtx) ->
        MultRetainedArms sig g q alts cs ts idx d j r delta ->
        MultRetainedArmsRes sig g q alts cs ts idx d j r
    MRRAllAbsurd ::
        AllAbsurdMultRetainedArms sig g q alts cs ts idx d j r ->
        MultRetainedArmsRes sig g q alts cs ts idx d j r

-- | Realize 'MultRetainedArmsRes' at 'zeroCtx' when every branch is absurd.
toConcreteMultRetainedArms ::
    foreach (sig :: Sig) (g :: List Entry) (alts :: List Expr) ->
    MultRetainedArmsRes sig g q alts cs ts idx d j r ->
    CheckedMultRetainedArms sig g q alts cs ts idx d j r
toConcreteMultRetainedArms _ _ _ (MRRConcrete delta u) = CheckedMultRetainedArms delta u
toConcreteMultRetainedArms sig g alts (MRRAllAbsurd aa) = instantiateAbsurdMultRetainedArms sig g alts (zeroCtx g) aa (zeroCtxBF g) (zeroCtxLen g)

-- | Checked output of constructor slots as 'MultSlots'.
data CheckedMultSlots sig g slots xs kos es env where
    CheckedMultSlots ::
        foreach (delta :: UsageCtx) ->
        MultSlots sig g slots xs kos es env delta ->
        CheckedMultSlots sig g slots xs kos es env

-- | Checked output of literal arms as 'MultLitArms'.
data CheckedMultLitArms sig g p q ks arms def r where
    CheckedMultLitArms ::
        foreach (delta :: UsageCtx) ->
        MultLitArms sig g p q ks arms def r delta ->
        CheckedMultLitArms sig g p q ks arms def r

-- | Public verified output of 'checkMultAppTree'.
type CheckedMultAppTree :: Sig -> List Entry -> Expr -> Ty -> Type
data CheckedMultAppTree sig g e a where
    CheckedMultAppTree ::
        forall {sig} {g} {e} {a}.
        foreach (delta :: UsageCtx) ->
        MultAppTree sig g e a delta ->
        CheckedMultAppTree sig g e a

-- | Check constructor slots structurally along 'SlotsOk'.
checkMultSlots ::
    foreach (sig :: Sig) (g :: List Entry) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (env :: List Arg) ->
    SlotsOk sig g slots xs kos es env ->
    Maybe (CheckedMultSlots sig g slots xs kos es env)
checkMultSlots _ g [] [] [] [] _ SlotsNil = Just (CheckedMultSlots (zeroCtx g) (MultSlotsNil (Is g)))
checkMultSlots sig g (SEx _ : slots) (x : xs) kos es env (SlotsEx _ rest) =
    case checkMultSlots sig g slots xs kos es (ArgTy x : env) rest of
        Just (CheckedMultSlots d dr) -> Just (CheckedMultSlots d (MultSlotsEx dr))
        Nothing -> Nothing
checkMultSlots sig g (SEq _ _ _ : slots) xs (RANom ko : kos) es env (SlotsEq _ rest) =
    case checkMultSlots sig g slots xs kos es (ArgCo ko : env) rest of
        Just (CheckedMultSlots d dr) -> Just (CheckedMultSlots d (MultSlotsEq dr))
        Nothing -> Nothing
checkMultSlots sig g (SEqR _ : slots) xs (RARep _ : kos) es env (SlotsEqR _ rest) =
    case checkMultSlots sig g slots xs kos es env rest of
        Just (CheckedMultSlots d dr) -> Just (CheckedMultSlots d (MultSlotsEqR dr))
        Nothing -> Nothing
checkMultSlots sig g (SSizeOrd _ _ _ _ : slots) xs (RASizeOrd _ : kos) es env (SlotsSizeOrd _ rest) =
    case checkMultSlots sig g slots xs kos es env rest of
        Just (CheckedMultSlots d dr) -> Just (CheckedMultSlots d (MultSlotsSizeOrd dr))
        Nothing -> Nothing
checkMultSlots sig g (SPrimField _ : slots) xs kos (e : es) env (SlotsPrim de rest) =
    case checkMultAppTreeRes sig g e de of
        Just res -> case toConcreteMultTree sig g e res of
            ConcreteMultTree _ dE tE -> case checkMultSlots sig g slots xs kos es env rest of
                Just (CheckedMultSlots dR tR) -> Just (CheckedMultSlots (addCtx (scaleCtx MMany dE) dR) (MultSlotsPrim tE tR))
                Nothing -> Nothing
        Nothing -> Nothing
checkMultSlots sig g (SField mp _ : slots) xs kos (e : es) env (SlotsField _ de rest) =
    case parseMultAt (lenCtx g) (substParamsD Zero env mp) of
        Just (ParsedMult grade eq) -> case checkScopedMult (lenCtx g) (substParamsD Zero env mp) eq of
            Just scope -> case checkMultAppTreeRes sig g e de of
                Just res -> case toConcreteMultTree sig g e res of
                    ConcreteMultTree _ dE tE -> case checkMultSlots sig g slots xs kos es (ArgTy (reflect e) : env) rest of
                        Just (CheckedMultSlots dR tR) ->
                            Just (CheckedMultSlots (addCtx (scaleCtx grade dE) dR) (MultSlotsField grade scope eq tE tR))
                        Nothing -> Nothing
                Nothing -> Nothing
            Nothing -> Nothing
        Nothing -> Nothing
checkMultSlots _ _ [] (_ : _) _ _ _ ok = case ok of {}
checkMultSlots _ _ [] [] (_ : _) _ _ ok = case ok of {}
checkMultSlots _ _ [] [] [] (_ : _) _ ok = case ok of {}
checkMultSlots _ _ (SEx _ : _) [] _ _ _ ok = case ok of {}
checkMultSlots _ _ (SEq _ _ _ : _) _ [] _ _ ok = case ok of {}
checkMultSlots _ _ (SEqR _ : _) _ [] _ _ ok = case ok of {}
checkMultSlots _ _ (SSizeOrd _ _ _ _ : _) _ [] _ _ ok = case ok of {}
checkMultSlots _ _ (SPrimField _ : _) _ _ [] _ ok = case ok of {}
checkMultSlots _ _ (SField _ _ : _) _ _ [] _ ok = case ok of {}

-- | Check ordinary case arms structurally along 'AltsOk', aligning absurd branches.
checkMultOrdArms ::
    foreach (sig :: Sig) (g :: List Entry) (alts :: List Expr) ->
    AltsOk sig g q alts cs ts hr r ->
    Maybe (MultOrdArmsRes sig g q alts cs ts hr r)
checkMultOrdArms _ _ [] AltsNil = Just (MORAllAbsurd AAMOEmpty)
checkMultOrdArms sig g (alt : restAlts) (AltsCons sm dAlt restOk) = case restOk of
    AltsNil -> case restAlts of
        [] -> case checkMultAppTreeRes sig g alt dAlt of
            Just (MTRAbsurd _ ab) -> Just (MORAllAbsurd (AAMOOne sm ab))
            Just (MTRConcrete _ d t) -> Just (MORConcrete d (MultOrdOne sm t))
            Nothing -> Nothing
    AltsCons _ _ _ -> case restAlts of
        a2 : alts2 -> case checkMultAppTreeRes sig g alt dAlt of
            Nothing -> Nothing
            Just rAlt -> case checkMultOrdArms sig g (a2 : alts2) restOk of
                Nothing -> Nothing
                Just rRest -> case (rAlt, rRest) of
                    (MTRAbsurd _ ab, MORAllAbsurd aaRest) -> Just (MORAllAbsurd (AAMOCons sm ab aaRest))
                    (MTRAbsurd _ ab, MORConcrete dRest tRest) ->
                        let uRest = multOrdArmsUsage tRest
                            tAlt = instantiateAbsurdMultTree sig g alt dRest ab (typedAltsUsageBF uRest) (typedAltsUsageLen uRest)
                         in Just (MORConcrete (supCtx dRest dRest) (MultOrdCons sm tAlt tRest))
                    (MTRConcrete _ dAlt' tAlt, MORAllAbsurd aaRest) ->
                        let uAlt = multTreeUsage tAlt
                         in case instantiateAbsurdMultOrdArms sig g (a2 : alts2) dAlt' aaRest (typedUsageBF uAlt) (typedUsageLen uAlt) of
                                CheckedMultOrdArms dRest tRest -> Just (MORConcrete (supCtx dAlt' dRest) (MultOrdCons sm tAlt tRest))
                    (MTRConcrete _ dAlt' tAlt, MORConcrete dRest tRest) ->
                        Just (MORConcrete (supCtx dAlt' dRest) (MultOrdCons sm tAlt tRest))

-- | Combine one checked vanilla retained arm with a checked non-empty tail.
combineMultRetainedArmsVanilla ::
    foreach (sig :: Sig) (g :: List Entry) (alt :: Expr) (a2 :: Expr) (alts2 :: List Expr) ->
    FieldsOf slots mpis fs ->
    FieldMultsOk q mpis (tyArgs (revTys ts)) pis ->
    Maybe (MultTreeRes sig g alt (altTy pis fs (tyArgs (revTys ts)) idx d j ts r [])) ->
    Maybe (MultRetainedArmsRes sig g q (a2 : alts2) (c2 : cs2) ts idx d (Succ j) r) ->
    Maybe (MultRetainedArmsRes sig g q (alt : a2 : alts2) (MkCon slots : c2 : cs2) ts idx d j r)
combineMultRetainedArmsVanilla sig g alt a2 alts2 fo fm mAlt mRest = case (mAlt, mRest) of
    (Just rAlt, Just rRest) -> case (rAlt, rRest) of
        (MTRAbsurd _ ab, MRRAllAbsurd aaRest) -> Just (MRRAllAbsurd (AAMRCons fo fm ab aaRest))
        (MTRAbsurd _ ab, MRRConcrete dRest tRest) ->
            let uRest = multRetainedArmsUsage tRest
                tAlt = instantiateAbsurdMultTree sig g alt dRest ab (typedAltsRUsageBF uRest) (typedAltsRUsageLen uRest)
             in Just (MRRConcrete (supCtx dRest dRest) (MultRetainedCons fo fm tAlt tRest))
        (MTRConcrete _ dAlt' tAlt, MRRAllAbsurd aaRest) ->
            let uAlt = multTreeUsage tAlt
             in case instantiateAbsurdMultRetainedArms sig g (a2 : alts2) dAlt' aaRest (typedUsageBF uAlt) (typedUsageLen uAlt) of
                    CheckedMultRetainedArms dRest tRest -> Just (MRRConcrete (supCtx dAlt' dRest) (MultRetainedCons fo fm tAlt tRest))
        (MTRConcrete _ dAlt' tAlt, MRRConcrete dRest tRest) ->
            Just (MRRConcrete (supCtx dAlt' dRest) (MultRetainedCons fo fm tAlt tRest))
    _ -> Nothing

-- | Combine one checked GADT retained arm with a checked non-empty tail.
combineMultRetainedArmsGadt ::
    foreach (sig :: Sig) (g :: List Entry) (alt :: Expr) (a2 :: Expr) (alts2 :: List Expr) ->
    NonVanillaRetSlots slots ->
    SlotMultsOk q slots (tyArgs (revTys ts)) pis ->
    Maybe (MultTreeRes sig g alt (galtRTy slots pis (tyArgs (revTys ts)) idx d j ts (slotOrder slots) r [] [] [])) ->
    Maybe (MultRetainedArmsRes sig g q (a2 : alts2) (c2 : cs2) ts idx d (Succ j) r) ->
    Maybe (MultRetainedArmsRes sig g q (alt : a2 : alts2) (MkCon slots : c2 : cs2) ts idx d j r)
combineMultRetainedArmsGadt sig g alt a2 alts2 grs sm mAlt mRest = case (mAlt, mRest) of
    (Just rAlt, Just rRest) -> case (rAlt, rRest) of
        (MTRAbsurd _ ab, MRRAllAbsurd aaRest) -> Just (MRRAllAbsurd (AAMRConsGadt grs sm ab aaRest))
        (MTRAbsurd _ ab, MRRConcrete dRest tRest) ->
            let uRest = multRetainedArmsUsage tRest
                tAlt = instantiateAbsurdMultTree sig g alt dRest ab (typedAltsRUsageBF uRest) (typedAltsRUsageLen uRest)
             in Just (MRRConcrete (supCtx dRest dRest) (MultRetainedConsGadt grs sm tAlt tRest))
        (MTRConcrete _ dAlt' tAlt, MRRAllAbsurd aaRest) ->
            let uAlt = multTreeUsage tAlt
             in case instantiateAbsurdMultRetainedArms sig g (a2 : alts2) dAlt' aaRest (typedUsageBF uAlt) (typedUsageLen uAlt) of
                    CheckedMultRetainedArms dRest tRest -> Just (MRRConcrete (supCtx dAlt' dRest) (MultRetainedConsGadt grs sm tAlt tRest))
        (MTRConcrete _ dAlt' tAlt, MRRConcrete dRest tRest) ->
            Just (MRRConcrete (supCtx dAlt' dRest) (MultRetainedConsGadt grs sm tAlt tRest))
    _ -> Nothing

-- | Check retained case arms structurally along 'AltsROk', aligning absurd branches.
checkMultRetainedArms ::
    foreach (sig :: Sig) (g :: List Entry) (alts :: List Expr) ->
    AltsROk sig g q alts cs ts idx d j r ->
    Maybe (MultRetainedArmsRes sig g q alts cs ts idx d j r)
checkMultRetainedArms _ _ [] AltsRNil = Just (MRRAllAbsurd AAMREmpty)
checkMultRetainedArms sig g (alt : restAlts) (AltsRCons fo fm dAlt restOk) = case restOk of
    AltsRNil -> case restAlts of
        [] -> case checkMultAppTreeRes sig g alt dAlt of
            Just (MTRAbsurd _ ab) -> Just (MRRAllAbsurd (AAMROne fo fm ab))
            Just (MTRConcrete _ d t) -> Just (MRRConcrete d (MultRetainedOne fo fm t))
            Nothing -> Nothing
    AltsRCons _ _ _ _ -> case restAlts of
        a2 : alts2 -> combineMultRetainedArmsVanilla sig g alt a2 alts2 fo fm (checkMultAppTreeRes sig g alt dAlt) (checkMultRetainedArms sig g (a2 : alts2) restOk)
    AltsRConsGadt _ _ _ _ -> case restAlts of
        a2 : alts2 -> combineMultRetainedArmsVanilla sig g alt a2 alts2 fo fm (checkMultAppTreeRes sig g alt dAlt) (checkMultRetainedArms sig g (a2 : alts2) restOk)
checkMultRetainedArms sig g (alt : restAlts) (AltsRConsGadt grs sm dAlt restOk) = case restOk of
    AltsRNil -> case restAlts of
        [] -> case checkMultAppTreeRes sig g alt dAlt of
            Just (MTRAbsurd _ ab) -> Just (MRRAllAbsurd (AAMROneGadt grs sm ab))
            Just (MTRConcrete _ d t) -> Just (MRRConcrete d (MultRetainedOneGadt grs sm t))
            Nothing -> Nothing
    AltsRCons _ _ _ _ -> case restAlts of
        a2 : alts2 -> combineMultRetainedArmsGadt sig g alt a2 alts2 grs sm (checkMultAppTreeRes sig g alt dAlt) (checkMultRetainedArms sig g (a2 : alts2) restOk)
    AltsRConsGadt _ _ _ _ -> case restAlts of
        a2 : alts2 -> combineMultRetainedArmsGadt sig g alt a2 alts2 grs sm (checkMultAppTreeRes sig g alt dAlt) (checkMultRetainedArms sig g (a2 : alts2) restOk)

-- | Check literal case arms and default structurally along 'LitBranches'.
checkMultLitArms ::
    foreach (sig :: Sig) (g :: List Entry) (p :: PrimTy) (q :: Mult) (arms :: List Expr) (def :: Expr) ->
    LitBranches sig (ETerm (TPrim p) : g) ks arms (shiftTy Zero r) ->
    HasType sig (ETerm (TPrim p) : g) def (shiftTy Zero r) ->
    Maybe (CheckedMultLitArms sig g p q ks arms def r)
checkMultLitArms sig g p q [] def LBNil dDef =
    case checkMultAppTreeRes sig (ETerm (TPrim p) : g) def dDef of
        Just res -> case toConcreteMultTree sig (ETerm (TPrim p) : g) def res of
            ConcreteMultTree _ (d0 : dd) tDef -> case checkSubUsage d0 (UMult q) of
                Just sub -> Just (CheckedMultLitArms dd (MultLitDefault tDef sub))
                Nothing -> Nothing
            ConcreteMultTree _ [] tDef -> case typedUsageLen (multTreeUsage tDef) of {}
        Nothing -> Nothing
checkMultLitArms sig g p q (arm : arms) def (LBCons dArm rest) dDef =
    case checkMultAppTreeRes sig (ETerm (TPrim p) : g) arm dArm of
        Just res -> case toConcreteMultTree sig (ETerm (TPrim p) : g) arm res of
            ConcreteMultTree _ (d0 : da) tArm -> case checkSubUsage d0 (UMult q) of
                Just sub -> case checkMultLitArms sig g p q arms def rest dDef of
                    Just (CheckedMultLitArms dr tRest) -> Just (CheckedMultLitArms (supCtx da dr) (MultLitArm tArm sub tRest))
                    Nothing -> Nothing
                Nothing -> Nothing
            ConcreteMultTree _ [] tArm -> case typedUsageLen (multTreeUsage tArm) of {}
        Nothing -> Nothing

-- | Single-pass checker building a scoped 'MultAppTree' directly from 'HasType'.
checkMultAppTreeRes ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) ->
    HasType sig g e a ->
    Maybe (MultTreeRes sig g e a)
checkMultAppTreeRes sig g e d = case e of
    EVar x -> case d of
        TyVar l -> case entryAt g l of
            Is (ETerm a) -> Just (MTRConcrete (Is a) (singleCtx g x) (MultAppLeaf (ErasedBetaBase (LitBranchVar x)) (TUOVar (Is g) (Is x) l)))
        TyVarR l -> case entryAt g l of
            Is (ERet a) -> Just (MTRConcrete (Is a) (singleCtx g x) (MultAppLeaf (ErasedBetaBase (LitBranchVar x)) (TUOVarR (Is g) (Is x) l)))
        TyVarTR l -> case entryAt g l of
            Is (ETypeR a) -> Just (MTRConcrete (Is a) (singleCtx g x) (MultAppLeaf (ErasedBetaBase (LitBranchVar x)) (TUOVarTR (Is g) (Is x) l)))
    EMatch _ -> case d of
        TyMatch -> Just (MTRConcrete (Is TMatchability) (zeroCtx g) (MultAppMatch (Is g)))
    EMultOne -> case d of
        TyMultOne -> Just (MTRConcrete (Is TMultiplicity) (zeroCtx g) (MultAppMultOne (Is g)))
    EMultMany -> case d of
        TyMultMany -> Just (MTRConcrete (Is TMultiplicity) (zeroCtx g) (MultAppMultMany (Is g)))
    EMultMul p q -> case d of
        TyMultMul dP dQ -> case checkMultAppTreeRes sig g p dP of
            Just rp -> case toConcreteMultTree sig g p rp of
                ConcreteMultTree _ dp tP -> case checkMultAppTreeRes sig g q dQ of
                    Just rq -> case toConcreteMultTree sig g q rq of
                        ConcreteMultTree _ dq tQ -> Just (MTRConcrete (Is TMultiplicity) (addCtx dp dq) (MultAppMultMul tP tQ))
                    Nothing -> Nothing
            Nothing -> Nothing
    ELit l -> case d of
        TyLit -> Just (MTRConcrete (Is (TPrim (litType l))) (zeroCtx g) (MultAppLeaf (ErasedBetaBase LitBranchValue) (TUOLit (Is g))))
    EIntAdd _ a b -> case d of
        TyIntAdd dA dB -> case (checkMultAppTreeRes sig g a dA, checkMultAppTreeRes sig g b dB) of
            (Just ra, Just rb) -> case (toConcreteMultTree sig g a ra, toConcreteMultTree sig g b rb) of
                (ConcreteMultTree _ da tA, ConcreteMultTree _ db tB) ->
                    Just (MTRConcrete (Is (TPrim PInt)) (addCtx (scaleCtx MMany da) (scaleCtx MMany db)) (MultAppIntAdd tA tB))
            _ -> Nothing
    ELam tm mp a body -> case d of
        TyLam kmp _ ka db _ (RuntimeType _ kb) -> case kindOfD sig g a ka of
            Is (KTy KClassSort h1) -> case eqTy h1 (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) of
                Just Refl -> case parseMultAt (lenCtx g) mp of
                    Just (ParsedMult pm eq) -> case checkMultAppTreeRes sig (ETerm a : g) body db of
                        Just (MTRAbsurd (Is b) ab) -> case kindOfD sig g (lowerTy b) kb of
                            Is (KTy KClassSort h2) ->
                                Just (MTRAbsurd (Is (TArr tm (TTm (EMatch Unmatchable)) mp (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) h2 a (lowerTy b))) (MABLam kmp (Is pm) eq (Is h2) ab))
                        Just (MTRConcrete (Is b) (d0 : db') tB) -> case checkSubUsage d0 (UMult pm) of
                            Just sub -> case kindOfD sig g (lowerTy b) kb of
                                Is (KTy KClassSort h2) ->
                                    Just
                                        ( MTRConcrete
                                            (Is (TArr tm (TTm (EMatch Unmatchable)) mp (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) h2 a (lowerTy b)))
                                            db'
                                            (MultAppLam mp pm h2 a b kmp eq tB sub)
                                        )
                            Nothing -> Nothing
                        Just (MTRConcrete _ [] tB) -> case typedUsageLen (multTreeUsage tB) of {}
                        Nothing -> Nothing
                    Nothing -> Nothing
                Nothing -> Nothing
    ELamR tm vis mp a body -> case d of
        TyLamR kmp _ _ db -> case parseMultAt (lenCtx g) mp of
            Just (ParsedMult pm eq) -> case checkMultAppTreeRes sig (ERet a : g) body db of
                Just (MTRAbsurd (Is b) ab) ->
                    Just (MTRAbsurd (Is (mkRetFun tm vis mp a b)) (MABLamR kmp (Is pm) eq ab))
                Just (MTRConcrete (Is b) (d0 : db') tB) -> case checkSubUsage d0 (UMult pm) of
                    Just sub -> Just (MTRConcrete (Is (mkRetFun tm vis mp a b)) db' (MultAppLamR mp pm a b kmp eq tB sub))
                    Nothing -> Nothing
                Just (MTRConcrete _ [] tB) -> case typedUsageLen (multTreeUsage tB) of {}
                Nothing -> Nothing
            Nothing -> Nothing
    EApp f arg -> case d of
        TyApp dF dA -> case checkMultAppTreeRes sig g f dF of
            Just rf -> case toConcreteMultTree sig g f rf of
                ConcreteMultTree isF df tF -> case arrParts isF of
                    ArrParts _ mp _ b -> case parseMultAt (lenCtx g) mp of
                        Just (ParsedMult pm eq) -> case checkScopedMult (lenCtx g) mp eq of
                            Just scope -> case checkMultAppTreeRes sig g arg dA of
                                Just ra -> case toConcreteMultTree sig g arg ra of
                                    ConcreteMultTree _ da tA ->
                                        Just (MTRConcrete (Is b) (addCtx df (scaleCtx pm da)) (MultAppNode mp pm scope eq tF tA))
                                Nothing -> Nothing
                            Nothing -> Nothing
                        Nothing -> Nothing
            Nothing -> Nothing
        TyAppR dF dA -> case checkMultAppTreeRes sig g f dF of
            Just rf -> case toConcreteMultTree sig g f rf of
                ConcreteMultTree isF df tF -> case piParts isF of
                    PiParts _ mp _ b -> case parseMultAt (lenCtx g) mp of
                        Just (ParsedMult pm eq) -> case checkScopedMult (lenCtx g) mp eq of
                            Just scope -> case checkMultAppTreeRes sig g arg dA of
                                Just ra -> case toConcreteMultTree sig g arg ra of
                                    ConcreteMultTree _ da tA ->
                                        Just (MTRConcrete (Is (instTm b arg)) (addCtx df (scaleCtx pm da)) (MultAppRetained mp pm b scope eq tF tA))
                                Nothing -> Nothing
                            Nothing -> Nothing
                        Nothing -> Nothing
            Nothing -> Nothing
    ETLam tm k body -> case d of
        TyTLam _ _ db -> case checkMultAppTreeRes sig (EType k : g) body db of
            Just (MTRAbsurd (Is b) ab) -> Just (MTRAbsurd (Is (TAll tm (TTm (EMatch Unmatchable)) k b)) (MABTLam ab))
            Just (MTRConcrete (Is b) (d0 : db') tB) -> case checkSubUsage d0 UZero of
                Just sub -> Just (MTRConcrete (Is (TAll tm (TTm (EMatch Unmatchable)) k b)) db' (MultAppTLam tB sub))
                Nothing -> Nothing
            Just (MTRConcrete _ [] tB) -> case typedUsageLen (multTreeUsage tB) of {}
            Nothing -> Nothing
    ETApp e0 t -> case d of
        TyTApp dE _ -> case checkMultAppTreeRes sig g e0 dE of
            Just re -> case toConcreteMultTree sig g e0 re of
                ConcreteMultTree isE de tE -> case allParts isE of
                    AllParts _ _ b -> Just (MTRConcrete (Is (instTy b t)) de (MultAppType b tE))
            Nothing -> Nothing
    ECoLam t1 t2 body -> case d of
        TyCoLam _ _ kt1 kt2 _ db -> case kindOfD sig g t1 kt1 of
            Is k1 -> case kindOfD sig g t2 kt2 of
                Is k2 -> case checkMultAppTreeRes sig (ECoer t1 t2 : g) body db of
                    Just (MTRAbsurd (Is b) ab) -> Just (MTRAbsurd (Is (TCoArr k1 k2 t1 t2 b)) (MABCoLam (Is k1) (Is k2) ab))
                    Just (MTRConcrete (Is b) (d0 : db') tB) -> case checkSubUsage d0 UZero of
                        Just sub -> Just (MTRConcrete (Is (TCoArr k1 k2 t1 t2 b)) db' (MultAppCoLam (Is k1) (Is k2) tB sub))
                        Nothing -> Nothing
                    Just (MTRConcrete _ [] tB) -> case typedUsageLen (multTreeUsage tB) of {}
                    Nothing -> Nothing
    ECoLamR t1 t2 body -> case d of
        TyCoLamR _ _ _ db -> case checkMultAppTreeRes sig (ECoerR t1 t2 : g) body db of
            Just (MTRAbsurd (Is b) ab) -> Just (MTRAbsurd (Is (TCoArrR t1 t2 b)) (MABCoLamR ab))
            Just (MTRConcrete (Is b) (d0 : db') tB) -> case checkSubUsage d0 UZero of
                Just sub -> Just (MTRConcrete (Is (TCoArrR t1 t2 b)) db' (MultAppRepLam tB sub))
                Nothing -> Nothing
            Just (MTRConcrete _ [] tB) -> case typedUsageLen (multTreeUsage tB) of {}
            Nothing -> Nothing
    ECoApp f co -> case d of
        TyCoApp dF _ -> case checkMultAppTreeRes sig g f dF of
            Just rf -> case toConcreteMultTree sig g f rf of
                ConcreteMultTree isF df tF -> case coArrParts isF of
                    CoArrParts _ _ b -> Just (MTRConcrete (Is (instCo b co)) df (MultAppCo b tF))
            Nothing -> Nothing
    ECoAppR f co -> case d of
        TyCoAppR dF _ -> case checkMultAppTreeRes sig g f dF of
            Just rf -> case toConcreteMultTree sig g f rf of
                ConcreteMultTree isF df tF -> case rcoArrParts isF of
                    RCoArrParts _ _ b -> Just (MTRConcrete (Is (instRCo b co)) df (MultAppRep b tF))
            Nothing -> Nothing
    ESizeOrdLam p body -> case d of
        TySizeOrdLam _ _ (Is r) _ db -> case checkMultAppTreeRes sig (ESizeOrd p : g) body db of
            Just (MTRAbsurd _ ab) -> Just (MTRAbsurd (Is (TSizeArr p r)) (MABSizeOrdLam (Is r) ab))
            Just (MTRConcrete _ (d0 : db') tB) -> case checkSubUsage d0 UZero of
                Just sub -> Just (MTRConcrete (Is (TSizeArr p r)) db' (MultAppOrderLam r tB sub))
                Nothing -> Nothing
            Just (MTRConcrete _ [] tB) -> case typedUsageLen (multTreeUsage tB) of {}
            Nothing -> Nothing
    ESizeOrdApp f _ -> case d of
        TySizeOrdApp dF _ -> case checkMultAppTreeRes sig g f dF of
            Just rf -> case toConcreteMultTree sig g f rf of
                ConcreteMultTree isF df tF -> case sizeArrParts isF of
                    SizeArrParts _ r -> Just (MTRConcrete (Is r) df (MultAppOrder tF))
            Nothing -> Nothing
    ECast e0 co -> case d of
        TyCast dE c _ -> case coEnds sig g co c of
            Is2 _ t2 -> case checkMultAppTreeRes sig g e0 dE of
                Just (MTRAbsurd _ ab) -> Just (MTRAbsurd (Is t2) (MABCast c ab))
                Just (MTRConcrete _ de tE) -> Just (MTRConcrete (Is t2) de (MultAppCast c tE))
                Nothing -> Nothing
    ECastR e0 rco -> case d of
        TyCastR dE r _ -> case rcoEnds sig g rco r of
            Is2 _ t2 -> case checkMultAppTreeRes sig g e0 dE of
                Just (MTRAbsurd _ ab) -> Just (MTRAbsurd (Is t2) (MABCastR r ab))
                Just (MTRConcrete _ de tE) -> Just (MTRConcrete (Is t2) de (MultAppCastR r tE))
                Nothing -> Nothing
    ESubMult e0 sc -> case d of
        TySubMult dE dsc -> case subMultEnds sig g sc dsc of
            Is2 _ t2 -> case checkMultAppTreeRes sig g e0 dE of
                Just (MTRAbsurd _ ab) -> Just (MTRAbsurd (Is t2) (MABSubMult dsc ab))
                Just (MTRConcrete _ de tE) -> Just (MTRConcrete (Is t2) de (MultAppSubMult dsc tE))
                Nothing -> Nothing
    ECon dc _ ts _ xs kos es -> case d of
        TyCon ld li _ slotsOk -> case algConsVal sig ld of
            Is cs -> case lookupVal cs li of
                Is (MkCon slots) -> case checkMultSlots sig g slots xs kos es (tyArgs (revTys ts)) slotsOk of
                    Just (CheckedMultSlots delta tSlots) ->
                        Just (MTRConcrete (Is (tConApp dc ts)) delta (MultAppCon ld li tSlots))
                    Nothing -> Nothing
    ESolo field -> case d of
        TySolo _ dField -> case checkMultAppTreeRes sig g field dField of
            Just rf -> case toConcreteMultTree sig g field rf of
                ConcreteMultTree (Is a) delta tField -> Just (MTRConcrete (Is (TSolo a)) delta (MultAppSolo tField))
            Nothing -> Nothing
    ECaseSolo producer arm -> case d of
        TyCaseSolo mult dP dA _ -> case (checkMultAppTreeRes sig g producer dP, checkMultAppTreeRes sig g arm dA) of
            (Just rp, Just ra) -> case (toConcreteMultTree sig g producer rp, toConcreteMultTree sig g arm ra) of
                (ConcreteMultTree _ dp tP, ConcreteMultTree iArm da tA) -> case arrParts iArm of
                    ArrParts _ _ _ r -> case mult of
                        SoloOne -> Just (MTRConcrete (Is r) (addCtx da (scaleCtx MOne dp)) (MultAppCaseSolo TMultOne MOne SoloOne MOOne tP tA))
                        SoloMany -> Just (MTRConcrete (Is r) (addCtx da (scaleCtx MMany dp)) (MultAppCaseSolo TMultMany MMany SoloMany MOMany tP tA))
            _ -> Nothing
    ECaseMatch scrut r m u -> case d of
        TyCaseMatch dS _ dM dU -> case checkMultAppTreeRes sig g scrut dS of
            Just rs -> case toConcreteMultTree sig g scrut rs of
                ConcreteMultTree _ ds tS -> case (checkMultAppTreeRes sig g m dM, checkMultAppTreeRes sig g u dU) of
                    (Just (MTRAbsurd _ abM), Just (MTRAbsurd _ abU)) ->
                        let tM = instantiateAbsurdMultTree sig g m (zeroCtx g) abM (zeroCtxBF g) (zeroCtxLen g)
                            tU = instantiateAbsurdMultTree sig g u (zeroCtx g) abU (zeroCtxBF g) (zeroCtxLen g)
                         in Just (MTRConcrete (Is r) (addCtx (scaleCtx MOne ds) (supCtx (zeroCtx g) (zeroCtx g))) (MultAppMatchCase MOne tS tM tU))
                    (Just (MTRAbsurd _ abM), Just (MTRConcrete _ du tU)) ->
                        let uU = multTreeUsage tU
                            tM = instantiateAbsurdMultTree sig g m du abM (typedUsageBF uU) (typedUsageLen uU)
                         in Just (MTRConcrete (Is r) (addCtx (scaleCtx MOne ds) (supCtx du du)) (MultAppMatchCase MOne tS tM tU))
                    (Just (MTRConcrete _ dm tM), Just (MTRAbsurd _ abU)) ->
                        let uM = multTreeUsage tM
                            tU = instantiateAbsurdMultTree sig g u dm abU (typedUsageBF uM) (typedUsageLen uM)
                         in Just (MTRConcrete (Is r) (addCtx (scaleCtx MOne ds) (supCtx dm dm)) (MultAppMatchCase MOne tS tM tU))
                    (Just (MTRConcrete _ dm tM), Just (MTRConcrete _ du tU)) ->
                        Just (MTRConcrete (Is r) (addCtx (scaleCtx MOne ds) (supCtx dm du)) (MultAppMatchCase MOne tS tM tU))
                    _ -> Nothing
            Nothing -> Nothing
    ECaseLit scrut r _ arms def -> case d of
        TyCaseLit dS _ _ lbs dDef -> case checkMultAppTreeRes sig g scrut dS of
            Just rs -> case toConcreteMultTree sig g scrut rs of
                ConcreteMultTree (Is (TPrim p)) ds tS ->
                    case checkMultLitArms sig g p MOne arms def lbs dDef of
                        Just (CheckedMultLitArms da tA) ->
                            Just (MTRConcrete (Is r) (addCtx (scaleCtx MOne ds) da) (MultAppLitCase p MOne tS tA))
                        Nothing -> case checkMultLitArms sig g p MMany arms def lbs dDef of
                            Just (CheckedMultLitArms da tA) ->
                                Just (MTRConcrete (Is r) (addCtx (scaleCtx MMany ds) da) (MultAppLitCase p MMany tS tA))
                            Nothing -> Nothing
            Nothing -> Nothing
    ECase q scrut r alts -> case d of
        TyCase kp dS ld@(LookupAlg ld' _) args (RuntimeType _ kr) altsOk ->
            case kindOfD sig g r kr of
                Is (KTy KClassSort hr) -> case conPartsKArgs ld' (typeOfD sig g scrut dS) args of
                    Is2 dCon ts -> case algConsVal sig ld of
                        Is cs -> case parseMultAt (lenCtx g) q of
                            Just (ParsedMult qm eq) -> case checkMultAppTreeRes sig g scrut dS of
                                Just rs -> case toConcreteMultTree sig g scrut rs of
                                    ConcreteMultTree _ ds tS -> case checkMultOrdArms sig g alts altsOk of
                                        Just rA -> case toConcreteMultOrdArms sig g alts rA of
                                            CheckedMultOrdArms da tA ->
                                                Just (MTRConcrete (Is r) (addCtx (scaleCtx qm ds) da) (MultAppOrdCase q qm dCon cs ts hr kp eq ld tS tA))
                                        Nothing -> Nothing
                                Nothing -> Nothing
                            Nothing -> Nothing
    ECaseR q _ scrut _ r alts -> case d of
        TyCaseR kp dS _ _ ld@(LookupAlg ld' _) args _ altsROk ->
            case conPartsKArgs ld' (typeOfD sig g scrut dS) args of
                Is2 dCon ts -> case algConsVal sig ld of
                    Is cs -> case parseMultAt (lenCtx g) q of
                        Just (ParsedMult qm eq) -> case checkMultAppTreeRes sig g scrut dS of
                            Just rs -> case toConcreteMultTree sig g scrut rs of
                                ConcreteMultTree _ ds tS -> case checkMultRetainedArms sig g alts altsROk of
                                    Just rA -> case toConcreteMultRetainedArms sig g alts rA of
                                        CheckedMultRetainedArms da tA ->
                                            Just (MTRConcrete (Is r) (addCtx (scaleCtx qm ds) da) (MultAppRetainedCase q qm dCon cs ts kp eq ld tS tA))
                                    Nothing -> Nothing
                            Nothing -> Nothing
                        Nothing -> Nothing
    ELet mp a rhs body -> case d of
        TyLet kmp _ dE dB _ letIdxOk -> case parseMultAt (lenCtx g) mp of
            Just (ParsedMult pm eq) -> case checkMultAppTreeRes sig g rhs dE of
                Just re -> case toConcreteMultTree sig g rhs re of
                    ConcreteMultTree _ de tE -> case checkMultAppTreeRes sig (ETerm a : g) body dB of
                        Just rb -> case toConcreteMultTree sig (ETerm a : g) body rb of
                            ConcreteMultTree (Is r) (d0 : db) tB -> case checkSubUsage d0 (UMult pm) of
                                Just sub ->
                                    Just (MTRConcrete (Is (lowerTy r)) (addCtx db (scaleCtx pm de)) (MultAppLet mp pm a r kmp eq tE tB sub letIdxOk))
                                Nothing -> Nothing
                            ConcreteMultTree _ [] tB -> case typedUsageLen (multTreeUsage tB) of {}
                        Nothing -> Nothing
                Nothing -> Nothing
            Nothing -> Nothing
    EFix a body -> case d of
        TyFix _ dE -> case checkMultAppTreeRes sig (ETerm a : g) body dE of
            Just re -> case toConcreteMultTree sig (ETerm a : g) body re of
                ConcreteMultTree _ (_ : de) tE -> Just (MTRConcrete (Is a) (scaleCtx MMany de) (MultAppFix a tE))
                ConcreteMultTree _ [] tE -> case typedUsageLen (multTreeUsage tE) of {}
            Nothing -> Nothing
    EAbsurd r _ -> case d of
        TyAbsurd c ap _ -> Just (MTRAbsurd (Is r) (MABAbsurd c ap))
    _ -> Nothing

-- | Check a term directly from 'HasType' into a scoped 'MultAppTree'.
checkMultAppTree ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) ->
    HasType sig g e a ->
    Maybe (CheckedMultAppTree sig g e a)
checkMultAppTree sig g e d = case checkMultAppTreeRes sig g e d of
    Just res -> case toConcreteMultTree sig g e res of
        ConcreteMultTree _ delta tree -> Just (CheckedMultAppTree delta tree)
    Nothing -> Nothing

-- | Check the body once directly from 'HasType', handling arbitrary nesting.
checkMultBetaBody ::
    foreach (sig :: Sig) (g :: List Entry) (mode :: TermMode) (body :: Expr) ->
    WfCtx sig g ->
    HasType sig g (ETLam mode (KVal TMultiplicity) body) (TAll mode (TTm (EMatch Unmatchable)) (KVal TMultiplicity) a) ->
    Maybe (CheckedMultBody sig g body a)
checkMultBetaBody sig g _ body _ (TyTLam _ _ bodyTy) =
    case checkMultAppTreeRes sig (EType (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) : g) body bodyTy of
        Just (MTRAbsurd _ ab) ->
            let tree =
                    instantiateAbsurdMultTree
                        sig
                        (EType (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) : g)
                        body
                        (UZero : zeroCtx g)
                        ab
                        (BFCCons UZero BFZero (zeroCtxBF g))
                        (SameLenCons (EType (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity)) UZero (zeroCtxLen g))
             in Just (CheckedMultBody (zeroCtx g) (multTreeUsage tree) tree)
        Just (MTRConcrete _ (d0 : d) tree) ->
            let use = multTreeUsage tree
             in case checkSubUsage d0 UZero of
                    Just SUZero -> Just (CheckedMultBody d use tree)
                    Just SUBot -> case typedUsageBF use of
                        BFCCons _ impossible _ -> case impossible of {}
                    Nothing -> Nothing
        Just (MTRConcrete _ [] tree) -> case typedUsageLen (multTreeUsage tree) of {}
        Nothing -> Nothing

-- | Contract a nominal application with the original equality witness.
preserveNeedCoAppBeta ::
    foreach (sig :: Sig) (g :: List Entry) (l :: Ty) (r :: Ty) (co :: Co) (body :: Expr) ->
    CoHas sig g co l r ->
    HasType sig (ECoer l r : g) body b ->
    TypedUsageOk sig (ECoer l r : g) body b (UZero : d) ->
    ErasedBetaForm body ->
    LiveNeedStep sig g (ECoApp (ECoLam l r body) co) (substE Zero (coerRepl co) body) (instCo b co) d
preserveNeedCoAppBeta sig g l r co body evidence typing use form =
    let sub = SZ (Is (ECoer l r)) (HitCoer (Is co) evidence)
        targetUse = openErasedUse g (ECoer l r) (RANom co) (ETy unitBody) body ErasedCo sub Refl form use
     in case eraseSubst Zero (coerRepl co) body of
            Refl -> case sameLenR (typedUsageLen targetUse) of
                Is bound ->
                    LiveNeedStep
                        (tySubst sig Zero (ECoer l r : g) g (RANom co) (ETy unitBody) body sub typing)
                        targetUse
                        (subCtxRefl bound)
                        NCoBeta

-- | Contract a representational application with the original equality witness.
preserveNeedCoAppRBeta ::
    foreach (sig :: Sig) (g :: List Entry) (l :: Ty) (r :: Ty) (co :: RCo) (body :: Expr) ->
    RCoHas sig g co l r ->
    HasType sig (ECoerR l r : g) body b ->
    TypedUsageOk sig (ECoerR l r : g) body b (UZero : d) ->
    ErasedBetaForm body ->
    LiveNeedStep sig g (ECoAppR (ECoLamR l r body) co) (substE Zero (repRepl co) body) (instRCo b co) d
preserveNeedCoAppRBeta sig g l r co body evidence typing use form =
    let sub = SZ (Is (ECoerR l r)) (HitRep (Is co) evidence)
        targetUse = openErasedUse g (ECoerR l r) (RARep co) (ETy unitBody) body ErasedCoR sub Refl form use
     in case eraseSubst Zero (repRepl co) body of
            Refl -> case sameLenR (typedUsageLen targetUse) of
                Is bound ->
                    LiveNeedStep
                        (tySubst sig Zero (ECoerR l r : g) g (RARep co) (ETy unitBody) body sub typing)
                        targetUse
                        (subCtxRefl bound)
                        NCoBeta

-- | Contract a size-order application with the original order witness.
preserveNeedSizeOrdAppBeta ::
    foreach (sig :: Sig) (g :: List Entry) (p :: Ty) (r :: Ty) (ev :: SizeOrdEv) (body :: Expr) ->
    SizeOrdHas sig g ev p ->
    HasType sig (ESizeOrd p : g) body (shiftTy Zero r) ->
    TypedUsageOk sig (ESizeOrd p : g) body (shiftTy Zero r) (UZero : d) ->
    ErasedBetaForm body ->
    LiveNeedStep sig g (ESizeOrdApp (ESizeOrdLam p body) ev) (substE Zero (sizeOrdRepl ev) body) r d
preserveNeedSizeOrdAppBeta sig g p r ev body evidence typing use form =
    let sub = SZ (Is (ESizeOrd p)) (HitSizeOrd (Is ev) evidence)
        targetUse = openErasedUse g (ESizeOrd p) (RASizeOrd ev) (ETy unitBody) body ErasedOrder sub Refl form use
     in case substShiftTy Zero (sizeOrdRepl ev) r of
            Refl -> case eraseSubst Zero (sizeOrdRepl ev) body of
                Refl -> case sameLenR (typedUsageLen targetUse) of
                    Is bound ->
                        LiveNeedStep
                            (tySubst sig Zero (ESizeOrd p : g) g (RASizeOrd ev) (ETy unitBody) body sub typing)
                            targetUse
                            (subCtxRefl bound)
                            NCoBeta

-- | The chosen branch, its erased form, and its bound within the original join.
type PickedLitBranch :: Sig -> List Entry -> PrimTy -> Ty -> Expr -> RTerm -> UsageCtx -> Type
data PickedLitBranch sig g p r arm erased bound where
    PickedLitBranch ::
        forall sig g p r bound d0 d.
        foreach (arm :: Expr) ->
        HasType sig (ETerm (TPrim p) : g) arm (shiftTy Zero r) ->
        TypedUsageOk sig (ETerm (TPrim p) : g) arm (shiftTy Zero r) (d0 : d) ->
        SubCtx d bound ->
        PickedLitBranch sig g p r arm (eraseTerm arm) bound

-- | Carry a branch in the remaining alternatives through one skipped arm.
pickLitRight ::
    SameLen g da ->
    SameLen g dr ->
    PickedLitBranch sig g p r arm erased dr ->
    PickedLitBranch sig g p r arm erased (supCtx da dr)
pickLitRight before rest (PickedLitBranch arm typing usage bound) =
    PickedLitBranch arm typing usage (subCtxTrans bound (subCtxSupR (sameLenTrans (sameLenSym before) rest)))

-- | Select the same source and erased arm, including the default.
pickLitBranch ::
    foreach (i :: Maybe Nat) (arms :: List Expr) (def :: Expr) ->
    LitBranches sig (ETerm (TPrim p) : g) ks arms (shiftTy Zero r) ->
    HasType sig (ETerm (TPrim p) : g) def (shiftTy Zero r) ->
    TypedLitAltsUsageOk sig g p q ks arms def r bound ->
    PickedLitBranch sig g p r (branchAt i arms def) (branchAt i (eraseTerms arms) (eraseTerm def)) bound
pickLitBranch Nothing [] def LBNil typing (TLUNil usage _) =
    case typedUsageLen usage of
        SameLenCons _ _ len -> case sameLenR len of
            Is d -> PickedLitBranch def typing usage (subCtxRefl d)
pickLitBranch (Just _) [] def LBNil typing (TLUNil usage _) =
    case typedUsageLen usage of
        SameLenCons _ _ len -> case sameLenR len of
            Is d -> PickedLitBranch def typing usage (subCtxRefl d)
pickLitBranch Nothing (_ : arms) def (LBCons _ types) df (TLUCons usage _ uses) =
    case typedUsageLen usage of
        SameLenCons _ _ len -> pickLitRight len (typedLitAltsUsageLen uses) (pickLitBranch Nothing arms def types df uses)
pickLitBranch (Just Zero) (arm : _) _ (LBCons typing _) _ (TLUCons usage _ uses) =
    case typedUsageLen usage of
        SameLenCons _ _ len ->
            PickedLitBranch arm typing usage (subCtxSupL (sameLenTrans (sameLenSym len) (typedLitAltsUsageLen uses)))
pickLitBranch (Just (Succ i)) (_ : arms) def (LBCons _ types) df (TLUCons usage _ uses) =
    case typedUsageLen usage of
        SameLenCons _ _ len -> pickLitRight len (typedLitAltsUsageLen uses) (pickLitBranch (Just i) arms def types df uses)

-- | Select a supported literal branch and substitute the observed literal.
preserveNeedCaseLit ::
    foreach (sig :: Sig) (g :: List Entry) (q :: Mult) (l :: PrimLit) (r :: Ty) (ks :: List PrimLit) (arms :: List Expr) (def :: Expr) ->
    LitBranches sig (ETerm (TPrim (litType l)) : g) ks arms (shiftTy Zero r) ->
    HasType sig (ETerm (TPrim (litType l)) : g) def (shiftTy Zero r) ->
    TypedLitAltsUsageOk sig g (litType l) q ks arms def r bound ->
    LitBranchForm (branchAt (findLit l ks) arms def) ->
    LiveNeedStep
        sig
        g
        (ECaseLit (ELit l) r ks arms def)
        (substE Zero (termRepl (ELit l)) (branchAt (findLit l ks) arms def))
        r
        (addCtx (scaleCtx q (zeroCtx g)) bound)
preserveNeedCaseLit sig g q l r ks arms def types df uses form =
    case pickLitBranch (findLit l ks) arms def types df uses of
        PickedLitBranch arm typing usage bound ->
            case substShiftTy Zero (termRepl (ELit l)) r of
                Refl -> case eraseSubst Zero (termRepl (ELit l)) arm of
                    Refl -> case scaleZeroCtx q g of
                        Refl -> case addCtxZeroL (typedLitAltsUsageLen uses) of
                            Refl ->
                                LiveNeedStep
                                    (tySubst sig Zero (ETerm (TPrim (litType l)) : g) g (RANom (CoRefl unitBody)) (ELit l) arm (literalSubst l) typing)
                                    (openLiteralUse g l form usage)
                                    bound
                                    NCaseLit

-- | Step a literal scrutinee without changing the keys, arms, or default.
preserveNeedCaseLitScrut ::
    foreach (m :: Mult) ->
    RuntimeType sig g hr r ->
    validKeys p ks :~: True ->
    LitBranches sig (ETerm (TPrim p) : g) ks arms (shiftTy Zero r) ->
    HasType sig (ETerm (TPrim p) : g) def (shiftTy Zero r) ->
    TypedLitAltsUsageOk sig g p m ks arms def r da ->
    LiveNeedStep sig g scrut scrut' (TPrim p) ds ->
    LiveNeedStep sig g (ECaseLit scrut r ks arms def) (ECaseLit scrut' r ks arms def) r (addCtx (scaleCtx m ds) da)
preserveNeedCaseLitScrut m kr valid arms def armUse (LiveNeedStep typing use bound edge) =
    case sameLenR (typedLitAltsUsageLen armUse) of
        Is da ->
            LiveNeedStep
                (TyCaseLit typing kr valid arms def)
                (TUOCaseLit (Is m) use armUse)
                (subCtxAdd (subCtxScaleBF m m (typedUsageBF use) SMRefl bound) (subCtxRefl da))
                (NCaseLitScrut edge)

-- | The erased Solo producer is the function tested by application.
preserveNeedCaseSoloScrut ::
    foreach (m :: Mult) ->
    SoloArmMult q ->
    MultOfTy (lenCtx g) q m ->
    HasType sig g arm (TArr ModeP (TTm (EMatch Unmatchable)) q TypeHeadLifted h field r) ->
    RuntimeType sig g h r ->
    TypedUsageOk sig g arm (TArr ModeP (TTm (EMatch Unmatchable)) q TypeHeadLifted h field r) da ->
    LiveNeedStep sig g scrut scrut' (TSolo field) ds ->
    LiveNeedStep sig g (ECaseSolo scrut arm) (ECaseSolo scrut' arm) r (addCtx da (scaleCtx m ds))
preserveNeedCaseSoloScrut m solo grade arm kr armUse (LiveNeedStep typing use bound edge) =
    case sameLenR (typedUsageLen armUse) of
        Is da ->
            LiveNeedStep
                (TyCaseSolo solo typing arm kr)
                (TUOCaseSolo (Is m) grade use armUse)
                (subCtxAdd (subCtxRefl da) (subCtxScaleBF m m (typedUsageBF use) SMRefl bound))
                (NAppL edge)

-- | A Solo arm admits only an ordinary One or Many arrow.
soloArmGradeKind :: SoloArmMult q -> HasKind sig g q (KVal TMultiplicity)
soloArmGradeKind SoloOne = KMultOne
soloArmGradeKind SoloMany = KMultMany

{- | Open a Solo value by sharing its arm in a One let. Only the payload
moves under the new binder. The original arm can have any checked usage.
-}
preserveNeedCaseSoloValue ::
    foreach (sig :: Sig) (g :: List Entry) (q :: Ty) (m :: Mult) (a :: Ty) (r :: Ty) (field :: Expr) ->
    SoloArmMult q ->
    MultOfTy (lenCtx g) q m ->
    HasKind sig g a KType ->
    HasKind sig g r KType ->
    HasType sig g field a ->
    LambdaUsage True g field a df ->
    HasType sig g arm (TArr ModeP unmatchableTy q TypeHeadLifted TypeHeadLifted a r) ->
    TypedUsageOk sig g arm (TArr ModeP unmatchableTy q TypeHeadLifted TypeHeadLifted a r) da ->
    LiveNeedStep
        sig
        g
        (ECaseSolo (ESolo field) arm)
        (ELet TMultOne (TArr ModeP unmatchableTy q TypeHeadLifted TypeHeadLifted a r) arm (EApp (EVar Zero) (shiftE Zero field)))
        r
        (addCtx da (scaleCtx m df))
preserveNeedCaseSoloValue sig g q m a r field solo grade fieldKind resultKind fieldType fieldUse armType armUse =
    case Is (TArr ModeP unmatchableTy q (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) a r) of
        Is arrow ->
            let lenA = typedUsageLen armUse
                lenF = scaleCtxLen m (typedUsageLen (lambdaTypedUsage g field fieldUse))
                index = LetIndexFresh (TUApp TUVar (freshToTypeUnusedE (freshShiftedE Zero field)))
             in case uScaleZeroEq m of
                    Refl -> case addCtxZeroL lenF of
                        Refl -> case scaleOneBudget lenA of
                            Refl -> case addCtxComm (sameLenTrans (sameLenSym lenA) lenF) of
                                Refl -> case liftAppLowerShift r of
                                    Refl -> case eraseShift Zero field of
                                        Refl -> case sameLenR (addCtxLen lenA lenF) of
                                            Is budget ->
                                                LiveNeedStep
                                                    ( TyLet
                                                        KMultOne
                                                        (kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) (soloArmGradeKind solo) fieldKind resultKind)
                                                        armType
                                                        (TyApp (TyVar EHere) (tyWk @(ETerm arrow) sig Zero g field InsZ fieldType))
                                                        (freshShiftedTy Zero r)
                                                        index
                                                    )
                                                    ( TUOLet
                                                        (Is MOne)
                                                        MOOne
                                                        armUse
                                                        ( TUOApp
                                                            (Is m)
                                                            (weakenGrade grade)
                                                            (TUOVar (Is (ETerm arrow : g)) (Is Zero) EHere)
                                                            (lambdaTypedUsage (ETerm arrow : g) (shiftE Zero field) (weakenLambda Zero g (ETerm arrow : g) field InsZ fieldUse))
                                                        )
                                                        (SUMult SMRefl)
                                                        (letIndexToTermVarOk MOOne index)
                                                    )
                                                    (subCtxRefl budget)
                                                    NBeta

-- | A shifted argument preserves the binding's index premise.
liftAppIndex :: foreach (arg :: Expr) -> LetIndexOk mp f -> LetIndexOk mp (EApp f (shiftE Zero arg))
liftAppIndex _ LetIndexMany = LetIndexMany
liftAppIndex arg (LetIndexFresh fn) = LetIndexFresh (TUApp fn (freshToTypeUnusedE (freshShiftedE Zero arg)))

-- | Moving the application only exchanges its free charge with the RHS charge.
liftAppBudget ::
    foreach (q :: Mult) (p :: Mult) ->
    SameLen g df ->
    SameLen g dr ->
    SameLen g da ->
    SubCtx
        (addCtx (addCtx df (scaleCtx p da)) (scaleCtx q dr))
        (addCtx (addCtx df (scaleCtx q dr)) (scaleCtx p da))
liftAppBudget q p lenF lenR lenA =
    let fa = sameLenTrans (sameLenSym lenF) (scaleCtxLen p lenA)
        fr = sameLenTrans (sameLenSym lenF) (scaleCtxLen q lenR)
        ar = sameLenTrans (sameLenSym fa) fr
     in case addCtxAssoc fa ar of
            Refl -> case addCtxAssoc fr (sameLenSym ar) of
                Refl -> case addCtxComm ar of
                    Refl -> case sameLenR (addCtxLen lenF (addCtxLen (scaleCtxLen p lenA) (scaleCtxLen q lenR))) of
                        Is usage -> subCtxRefl usage

-- | A freshly shifted result can leave the added let binder.
liftAppLowerShift :: foreach (result :: Ty) -> lowerTy (shiftTy Zero result) :~: result
liftAppLowerShift result =
    substShiftTy Zero (coerRepl (CoRefl TMatchability)) result

{- | Float a live let out of an application. The function body and argument
must have ordinary lambda usage evidence. Only the original argument moves
under the binder. A retained result still instantiates its codomain at
that argument.
-}
preserveNeedLiftApp ::
    forall r d.
    foreach (sig :: Sig) (g :: List Entry) (mp :: Ty) (dom :: Ty) (rhs :: Expr) (f :: Expr) (arg :: Expr) ->
    HasType sig g (EApp (ELet mp dom rhs f) arg) r ->
    TypedUsageOk sig g (EApp (ELet mp dom rhs f) arg) r d ->
    Maybe (LiveNeedStep sig g (EApp (ELet mp dom rhs f) arg) (ELet mp dom rhs (EApp f (shiftE Zero arg))) r d)
preserveNeedLiftApp
    sig
    g
    mp
    dom
    rhs
    f
    arg
    (TyApp typedLet@(TyLet kmp kdom typedRhs typedFn arrowFresh index) typedArg)
    (TUOApp (Is p) grade (TUOLet (Is q) letGrade rhsUse fnUse binderUse _) argUse) =
        case (checkLambdaUsage True fnUse, checkLambdaUsage True argUse) of
            (Just ordinaryFn, Just ordinaryArg) ->
                case (typeOfD sig (ETerm dom : g) f typedFn, typeOfD sig g (ELet mp dom rhs f) typedLet) of
                    (Is innerArrow, Is (TArr _ _ _ _ _ _ result)) ->
                        case lambdaTypeMatches sig (ETerm dom : g) f ordinaryFn typedFn of
                            Just Refl -> case lowerFresh innerArrow arrowFresh of
                                Refl ->
                                    case ( eraseShift Zero arg
                                         , liftAppLowerShift result
                                         , typedUsageLen fnUse
                                         , uScaleZeroEq p
                                         ) of
                                        (Refl, Refl, SameLenCons _ headF lenF, Refl) -> case uAddZeroR headF of
                                            Refl ->
                                                let shiftedArg = tyWk @(ETerm dom) sig Zero g arg InsZ typedArg
                                                    shiftedUse = weakenLambda Zero g (ETerm dom : g) arg InsZ ordinaryArg
                                                    targetIndex = liftAppIndex arg index
                                                 in Just
                                                        ( LiveNeedStep
                                                            (TyLet kmp kdom typedRhs (TyApp typedFn shiftedArg) (freshShiftedTy Zero result) targetIndex)
                                                            ( TUOLet
                                                                (Is q)
                                                                letGrade
                                                                rhsUse
                                                                (TUOApp (Is p) (weakenGrade grade) fnUse (lambdaTypedUsage (ETerm dom : g) (shiftE Zero arg) shiftedUse))
                                                                binderUse
                                                                (letIndexToTermVarOk letGrade targetIndex)
                                                            )
                                                            (liftAppBudget q p lenF (typedUsageLen rhsUse) (typedUsageLen argUse))
                                                            NLiftApp
                                                        )
                            Nothing -> Nothing
            _ -> Nothing
preserveNeedLiftApp
    sig
    g
    mp
    dom
    rhs
    f
    arg
    (TyAppR typedLet@(TyLet kmp kdom typedRhs typedFn arrowFresh index) typedArg)
    (TUOAppR (Is p) grade (TUOLet (Is q) letGrade rhsUse fnUse binderUse _) argUse) =
        case (checkLambdaUsage True fnUse, checkLambdaUsage True argUse) of
            (Just ordinaryFn, Just ordinaryArg) ->
                case (typeOfD sig (ETerm dom : g) f typedFn, typeOfD sig g (ELet mp dom rhs f) typedLet) of
                    (Is innerArrow, Is (TPi _ _ _ _ body)) ->
                        case lambdaTypeMatches sig (ETerm dom : g) f ordinaryFn typedFn of
                            Just Refl -> case lowerFresh innerArrow arrowFresh of
                                Refl ->
                                    case ( eraseShift Zero arg
                                         , liftAppLowerShift (instTm body arg)
                                         , typedUsageLen fnUse
                                         , uScaleZeroEq p
                                         , shiftTyInstTm Zero body arg
                                         ) of
                                        (Refl, Refl, SameLenCons _ headF lenF, Refl, Refl) -> case uAddZeroR headF of
                                            Refl ->
                                                let shiftedArg = tyWk @(ETerm dom) sig Zero g arg InsZ typedArg
                                                    shiftedUse = weakenLambda Zero g (ETerm dom : g) arg InsZ ordinaryArg
                                                    targetIndex = liftAppIndex arg index
                                                 in Just
                                                        ( LiveNeedStep
                                                            (TyLet kmp kdom typedRhs (TyAppR typedFn shiftedArg) (freshShiftedTy Zero (instTm body arg)) targetIndex)
                                                            ( TUOLet
                                                                (Is q)
                                                                letGrade
                                                                rhsUse
                                                                (TUOAppR (Is p) (weakenGrade grade) fnUse (lambdaTypedUsage (ETerm dom : g) (shiftE Zero arg) shiftedUse))
                                                                binderUse
                                                                (letIndexToTermVarOk letGrade targetIndex)
                                                            )
                                                            (liftAppBudget q p lenF (typedUsageLen rhsUse) (typedUsageLen argUse))
                                                            NLiftApp
                                                        )
                            Nothing -> Nothing
            _ -> Nothing
preserveNeedLiftApp _ _ _ _ _ _ _ _ _ = Nothing

-- | Type and usage evidence for a live let whose body has the shifted outer type.
type LiveLet :: Sig -> List Entry -> Ty -> Ty -> Expr -> Expr -> Ty -> UsageCtx -> Type
data LiveLet sig g mp dom rhs f a budget where
    LiveLet ::
        HasKind sig g mp (KVal TMultiplicity) ->
        HasKind sig g dom KType ->
        HasType sig g rhs dom ->
        HasType sig (ETerm dom : g) f (shiftTy Zero a) ->
        Is q ->
        MultOfTy (lenCtx g) mp q ->
        TypedUsageOk sig g rhs dom dr ->
        TypedUsageOk sig (ETerm dom : g) f (shiftTy Zero a) (d0 : df) ->
        SubUsage d0 (UMult q) ->
        LetIndexOk mp f ->
        LiveLet sig g mp dom rhs f a (addCtx df (scaleCtx q dr))

-- | Rebuild the let with its original grade and the same outer budget.
finishLiftErased ::
    foreach (r :: Ty) ->
    LiveLet sig g mp dom rhs b r budget ->
    NeedStep (eraseTerm source) (eraseTerm (ELet mp dom rhs b)) ->
    LiveNeedStep sig g source (ELet mp dom rhs b) r budget
finishLiftErased r (LiveLet kmp kdom rhs body (Is q) grade rhsUse bodyUse binderUse index) edge =
    case liftAppLowerShift r of
        Refl -> case typedUsageLen bodyUse of
            SameLenCons _ _ tailLen -> case sameLenR (addCtxLen tailLen (scaleCtxLen q (typedUsageLen rhsUse))) of
                Is budget ->
                    LiveNeedStep
                        (TyLet kmp kdom rhs body (freshShiftedTy Zero r) index)
                        (TUOLet (Is q) grade rhsUse bodyUse binderUse (letIndexToTermVarOk grade index))
                        (subCtxRefl budget)
                        edge

-- | Float a live let past type application. The type argument weakens under the let.
preserveNeedLiftTApp ::
    foreach (sig :: Sig) (g :: List Entry) (dom :: Ty) (b :: Ty) (t :: Ty) ->
    HasKind sig g t k ->
    LiveLet sig g mp dom rhs f (TAll mode flag k b) budget ->
    LiveNeedStep sig g (ETApp (ELet mp dom rhs f) t) (ELet mp dom rhs (ETApp f (shiftTy Zero t))) (instTy b t) budget
preserveNeedLiftTApp sig g dom b t kind (LiveLet kmp kdom rhs body q grade rhsUse bodyUse binderUse index) =
    case shiftWitnessInst Zero t b of
        Refl ->
            let newIndex = case index of
                    LetIndexMany -> LetIndexMany
                    LetIndexFresh use -> LetIndexFresh (TUTApp use (freshShiftedTy Zero t))
             in finishLiftErased
                    (instTy b t)
                    (LiveLet kmp kdom rhs (TyTApp body (kindWk @(ETerm dom) sig Zero g t InsZ kind)) q grade rhsUse (TUOTApp bodyUse) binderUse newIndex)
                    NLiftUnbox

-- | Float a live let past application of exactly the supplied nominal evidence.
preserveNeedLiftCoApp ::
    foreach (sig :: Sig) (g :: List Entry) (dom :: Ty) (b :: Ty) (co :: Co) ->
    CoHas sig g co l r ->
    LiveLet sig g mp dom rhs f (TCoArr k1 k2 l r b) budget ->
    LiveNeedStep sig g (ECoApp (ELet mp dom rhs f) co) (ELet mp dom rhs (ECoApp f (shiftCo Zero co))) (instCo b co) budget
preserveNeedLiftCoApp sig g dom b co evidence (LiveLet kmp kdom rhs body q grade rhsUse bodyUse binderUse index) =
    case shiftTyInstCo Zero b co of
        Refl ->
            let newIndex = case index of
                    LetIndexMany -> LetIndexMany
                    LetIndexFresh use -> LetIndexFresh (TUCoApp use (freshShiftedCo Zero co))
             in finishLiftErased
                    (instCo b co)
                    (LiveLet kmp kdom rhs (TyCoApp body (coWk @(ETerm dom) sig Zero g co InsZ evidence)) q grade rhsUse (TUOCoApp bodyUse) binderUse newIndex)
                    NLiftCoApp

-- | Float a live let past application of exactly the supplied representational evidence.
preserveNeedLiftCoAppR ::
    foreach (sig :: Sig) (g :: List Entry) (dom :: Ty) (b :: Ty) (co :: RCo) ->
    RCoHas sig g co l r ->
    LiveLet sig g mp dom rhs f (TCoArrR l r b) budget ->
    LiveNeedStep sig g (ECoAppR (ELet mp dom rhs f) co) (ELet mp dom rhs (ECoAppR f (shiftRCo Zero co))) (instRCo b co) budget
preserveNeedLiftCoAppR sig g dom b co evidence (LiveLet kmp kdom rhs body q grade rhsUse bodyUse binderUse index) =
    case shiftTyInstRCo Zero b co of
        Refl ->
            let newIndex = case index of
                    LetIndexMany -> LetIndexMany
                    LetIndexFresh use -> LetIndexFresh (TUCoAppR use (freshShiftedRCo Zero co))
             in finishLiftErased
                    (instRCo b co)
                    (LiveLet kmp kdom rhs (TyCoAppR body (rcoWk @(ETerm dom) sig Zero g co InsZ evidence)) q grade rhsUse (TUOCoAppR bodyUse) binderUse newIndex)
                    NLiftCoApp

-- | Float a live let past size-order application with the same fixed result type.
preserveNeedLiftSizeOrdApp ::
    foreach (sig :: Sig) (g :: List Entry) (dom :: Ty) (r :: Ty) (ev :: SizeOrdEv) ->
    SizeOrdHas sig g ev p ->
    LiveLet sig g mp dom rhs f (TSizeArr p r) budget ->
    LiveNeedStep sig g (ESizeOrdApp (ELet mp dom rhs f) ev) (ELet mp dom rhs (ESizeOrdApp f (shiftSizeOrd Zero ev))) r budget
preserveNeedLiftSizeOrdApp sig g dom r ev evidence (LiveLet kmp kdom rhs body q grade rhsUse bodyUse binderUse index) =
    let newIndex = case index of
            LetIndexMany -> LetIndexMany
            LetIndexFresh use -> LetIndexFresh (TUSizeOrdApp use (freshShiftedSizeOrd Zero ev))
     in finishLiftErased
            r
            (LiveLet kmp kdom rhs (TySizeOrdApp body (sizeOrdWk @(ETerm dom) sig Zero g ev InsZ evidence)) q grade rhsUse (TUOSizeOrdApp bodyUse) binderUse newIndex)
            NLiftCoApp

-- | Weakening a binder-free branch adds no use of the let cell.
weakenLitBranchUse ::
    foreach (g :: List Entry) (dom :: Ty) ->
    LitBranchForm e ->
    TypedUsageOk sig g e a d ->
    TypedUsageOk sig (ETerm dom : g) (shiftE Zero e) (shiftTy Zero a) (UZero : d)
weakenLitBranchUse g dom (LitBranchVar x) (TUOVar _ _ at) =
    TUOVar (Is (ETerm dom : g)) (Is (Succ x)) (EThere at)
weakenLitBranchUse g dom (LitBranchVar x) (TUOVarR _ _ at) =
    TUOVarR (Is (ETerm dom : g)) (Is (Succ x)) (EThere at)
weakenLitBranchUse g dom (LitBranchVar x) (TUOVarTR _ _ at) =
    TUOVarTR (Is (ETerm dom : g)) (Is (Succ x)) (EThere at)
weakenLitBranchUse g dom LitBranchValue (TUOLit _) = TUOLit (Is (ETerm dom : g))
weakenLitBranchUse g dom (LitBranchAdd a b) (TUOIntAdd ua ub) =
    TUOIntAdd (weakenLitBranchUse g dom a ua) (weakenLitBranchUse g dom b ub)

-- | Addition charges each operand at Many, including uses of the floated cell.
finishLiftIntAdd ::
    HasKind sig g dom KType ->
    HasType sig g rhs dom ->
    HasType sig (ETerm dom : g) body (TPrim PInt) ->
    TypedUsageOk sig g rhs dom dr ->
    TypedUsageOk sig (ETerm dom : g) body (TPrim PInt) (d0 : db) ->
    SubCtx (addCtx db (scaleCtx MMany dr)) budget ->
    NeedStep (eraseTerm source) (eraseTerm (ELet TMultMany dom rhs body)) ->
    LiveNeedStep sig g source (ELet TMultMany dom rhs body) (TPrim PInt) budget
finishLiftIntAdd dom rhs body rhsUse use bound edge = case typedUsageLen use of
    SameLenCons _ headUse _ ->
        LiveNeedStep
            (TyLet KMultMany dom rhs body (freshShiftedTy Zero (TPrim PInt)) LetIndexMany)
            (TUOLet (Is MMany) MOMany rhsUse use (subUsageMany headUse) (letIndexToTermVarOk MOMany LetIndexMany))
            bound
            edge

-- | Float the live let in the left operand, shifting just the sibling operand.
preserveNeedLiftIntAddLeft ::
    foreach (sig :: Sig) (g :: List Entry) (dom :: Ty) (b :: Expr) ->
    HasType sig g b (TPrim PInt) ->
    TypedUsageOk sig g b (TPrim PInt) db ->
    LitBranchForm b ->
    LiveLet sig g mp dom rhs a (TPrim PInt) da ->
    LiveNeedStep
        sig
        g
        (EIntAdd w (ELet mp dom rhs a) b)
        (ELet TMultMany dom rhs (EIntAdd w a (shiftE Zero b)))
        (TPrim PInt)
        (addCtx (scaleCtx MMany da) (scaleCtx MMany db))
preserveNeedLiftIntAddLeft sig g dom b typing use form (LiveLet _ kdom rhs body (Is q) _ rhsUse bodyUse _ _) =
    case typedUsageLen bodyUse of
        SameLenCons _ _ tailLen ->
            let lenB = scaleCtxLen MMany (typedUsageLen use)
                lenV = scaleCtxLen MMany tailLen
                lenA = scaleCtxLen MMany (addCtxLen tailLen (scaleCtxLen q (typedUsageLen rhsUse)))
             in case addCtxComm (sameLenTrans (sameLenSym lenB) lenV) of
                    Refl -> case addCtxComm (sameLenTrans (sameLenSym lenB) lenA) of
                        Refl -> case eraseShift Zero b of
                            Refl -> case typedUsageBF bodyUse of
                                BFCCons _ _ tailBF ->
                                    finishLiftIntAdd
                                        kdom
                                        rhs
                                        (TyIntAdd body (tyWk @(ETerm dom) sig Zero g b InsZ typing))
                                        rhsUse
                                        (TUOIntAdd bodyUse (weakenLitBranchUse g dom form use))
                                        (liftLetBudget MMany q lenB tailLen (typedUsageLen rhsUse) tailBF (typedUsageBF rhsUse))
                                        NLiftIntAddLeft

-- | Float the right live let after the left integer operand is a literal.
preserveNeedLiftIntAddRight ::
    foreach (g :: List Entry) (dom :: Ty) (l :: Signed) ->
    LiveLet sig g mp dom rhs b (TPrim PInt) db ->
    LiveNeedStep
        sig
        g
        (EIntAdd w (ELit (LInt l)) (ELet mp dom rhs b))
        (ELet TMultMany dom rhs (EIntAdd w (ELit (LInt l)) b))
        (TPrim PInt)
        (addCtx (scaleCtx MMany (zeroCtx g)) (scaleCtx MMany db))
preserveNeedLiftIntAddRight g dom _ (LiveLet _ kdom rhs body (Is q) _ rhsUse bodyUse _ _) =
    case (typedUsageLen bodyUse, typedUsageBF bodyUse) of
        (SameLenCons _ _ tailLen, BFCCons _ _ tailBF) ->
            finishLiftIntAdd
                kdom
                rhs
                (TyIntAdd TyLit body)
                rhsUse
                (TUOIntAdd (TUOLit (Is (ETerm dom : g))) bodyUse)
                (liftLetBudget MMany q (scaleCtxLen MMany (zeroCtxLen g)) tailLen (typedUsageLen rhsUse) tailBF (typedUsageBF rhsUse))
                NLiftIntAddRight

-- | The supported literal arms have no inner binders.
type LitArmForms :: List Expr -> Type
data LitArmForms arms where
    LitArmsNil :: LitArmForms []
    LitArmsCons :: LitBranchForm arm -> LitArmForms arms -> LitArmForms (arm : arms)

-- | Keep the literal binder's charge and insert zero for the floated cell.
weakenLitArmUse ::
    foreach (p :: PrimTy) (g :: List Entry) (dom :: Ty) ->
    LitBranchForm e ->
    TypedUsageOk sig (ETerm (TPrim p) : g) e a (d0 : d) ->
    TypedUsageOk sig (ETerm (TPrim p) : ETerm dom : g) (shiftE (Succ Zero) e) (shiftTy (Succ Zero) a) (d0 : UZero : d)
weakenLitArmUse p g dom (LitBranchVar x) (TUOVar _ _ at) =
    case x of
        Zero -> TUOVar (Is (ETerm (TPrim p) : ETerm dom : g)) (Is Zero) (lookupWk (ETerm (TPrim p) : g) (InsS (InsZ @(ETerm dom))) at)
        Succ i -> TUOVar (Is (ETerm (TPrim p) : ETerm dom : g)) (Is (Succ (Succ i))) (lookupWk (ETerm (TPrim p) : g) (InsS (InsZ @(ETerm dom))) at)
weakenLitArmUse p g dom (LitBranchVar x) (TUOVarR _ _ at) =
    case x of
        Zero -> TUOVarR (Is (ETerm (TPrim p) : ETerm dom : g)) (Is Zero) (lookupWk (ETerm (TPrim p) : g) (InsS (InsZ @(ETerm dom))) at)
        Succ i -> TUOVarR (Is (ETerm (TPrim p) : ETerm dom : g)) (Is (Succ (Succ i))) (lookupWk (ETerm (TPrim p) : g) (InsS (InsZ @(ETerm dom))) at)
weakenLitArmUse p g dom (LitBranchVar x) (TUOVarTR _ _ at) =
    case x of
        Zero -> TUOVarTR (Is (ETerm (TPrim p) : ETerm dom : g)) (Is Zero) (lookupWk (ETerm (TPrim p) : g) (InsS (InsZ @(ETerm dom))) at)
        Succ i -> TUOVarTR (Is (ETerm (TPrim p) : ETerm dom : g)) (Is (Succ (Succ i))) (lookupWk (ETerm (TPrim p) : g) (InsS (InsZ @(ETerm dom))) at)
weakenLitArmUse p g dom LitBranchValue (TUOLit _) = TUOLit (Is (ETerm (TPrim p) : ETerm dom : g))
weakenLitArmUse p g dom (LitBranchAdd a b) (TUOIntAdd ua ub) =
    case (typedUsageLen ua, typedUsageLen ub) of
        (SameLenCons _ _ _, SameLenCons _ _ _) -> TUOIntAdd (weakenLitArmUse p g dom a ua) (weakenLitArmUse p g dom b ub)

-- | Weakening commutes with the literal alternatives' usage join.
weakenLitArms ::
    foreach (sig :: Sig) (g :: List Entry) (dom :: Ty) (p :: PrimTy) (r :: Ty) (arms :: List Expr) (def :: Expr) ->
    LitArmForms arms ->
    LitBranchForm def ->
    LitBranches sig (ETerm (TPrim p) : g) ks arms (shiftTy Zero r) ->
    HasType sig (ETerm (TPrim p) : g) def (shiftTy Zero r) ->
    TypedLitAltsUsageOk sig g p m ks arms def r da ->
    Tuple3
        (LitBranches sig (ETerm (TPrim p) : ETerm dom : g) ks (shiftEs (Succ Zero) arms) (shiftTy Zero (shiftTy Zero r)))
        (HasType sig (ETerm (TPrim p) : ETerm dom : g) (shiftE (Succ Zero) def) (shiftTy Zero (shiftTy Zero r)))
        (TypedLitAltsUsageOk sig (ETerm dom : g) p m ks (shiftEs (Succ Zero) arms) (shiftE (Succ Zero) def) (shiftTy Zero r) (UZero : da))
weakenLitArms sig g dom p r [] def LitArmsNil defForm LBNil defType (TLUNil defUse binder) =
    case shiftShiftTy @Zero @Zero LEZero r of
        Refl ->
            ( LBNil
            , tyWk @(ETerm dom) sig (Succ Zero) (ETerm (TPrim p) : g) def (InsS InsZ) defType
            , TLUNil (weakenLitArmUse p g dom defForm defUse) binder
            )
weakenLitArms sig g dom p r (arm : arms) def (LitArmsCons form forms) defForm (LBCons typing types) defType (TLUCons use binder uses) =
    case weakenLitArms sig g dom p r arms def forms defForm types defType uses of
        (types', defType', uses') -> case shiftShiftTy @Zero @Zero LEZero r of
            Refl ->
                ( LBCons (tyWk @(ETerm dom) sig (Succ Zero) (ETerm (TPrim p) : g) arm (InsS InsZ) typing) types'
                , defType'
                , TLUCons (weakenLitArmUse p g dom form use) binder uses'
                )

-- | The shifted alternatives and result satisfy the new let's index premise.
liftLitCaseIndex ::
    forall mq mp n q scrut ks.
    foreach (r :: Ty) (arms :: List Expr) (def :: Expr) ->
    LetIndexOk mp scrut ->
    MultOfTy n (floatedLetGrade mq mp) q ->
    LetIndexOk (floatedLetGrade mq mp) (ECaseLit scrut (shiftTy Zero r) ks (shiftEs (Succ Zero) arms) (shiftE (Succ Zero) def))
liftLitCaseIndex _ _ _ LetIndexMany _ = LetIndexMany
liftLitCaseIndex _ _ _ _ MOMany = LetIndexMany
liftLitCaseIndex r arms def (LetIndexFresh scrut) _ =
    LetIndexFresh
        (TUCaseLit scrut (freshShiftedTy Zero r) (freshToTypeUnusedEs (freshShiftedEs (Succ Zero) arms)) (freshToTypeUnusedE (freshShiftedE (Succ Zero) def)))

-- | Moving the scrutinee let preserves the order of the case's usage sum.
liftLetScrutBudget ::
    foreach (m :: Mult) (q :: Mult) ->
    SameLen g da ->
    SameLen g dv ->
    SameLen g dr ->
    BotFreeCtx dv ->
    BotFreeCtx dr ->
    SubCtx
        (addCtx (addCtx (scaleCtx m dv) da) (scaleCtx (mMul m q) dr))
        (addCtx (scaleCtx m (addCtx dv (scaleCtx q dr))) da)
liftLetScrutBudget m q lenA lenV lenR bfV bfR =
    case addCtxComm (sameLenTrans (sameLenSym lenA) (scaleCtxLen m lenV)) of
        Refl -> case addCtxComm (sameLenTrans (sameLenSym lenA) (scaleCtxLen m (addCtxLen lenV (scaleCtxLen q lenR)))) of
            Refl -> liftLetBudget m q lenA lenV lenR bfV bfR

-- | Float the live scrutinee let and shift each literal arm under its binder.
preserveNeedLiftCaseLit ::
    forall mq mp rhs scrut ks hr da ds.
    foreach (sig :: Sig) (g :: List Entry) (dom :: Ty) (p :: PrimTy) (r :: Ty) (arms :: List Expr) (def :: Expr) (m :: Mult) ->
    HasKind sig g mq (KVal TMultiplicity) ->
    MultOfTy (lenCtx g) mq m ->
    RuntimeType sig g hr r ->
    validKeys p ks :~: True ->
    LitArmForms arms ->
    LitBranchForm def ->
    LitBranches sig (ETerm (TPrim p) : g) ks arms (shiftTy Zero r) ->
    HasType sig (ETerm (TPrim p) : g) def (shiftTy Zero r) ->
    TypedLitAltsUsageOk sig g p m ks arms def r da ->
    LiveLet sig g mp dom rhs scrut (TPrim p) ds ->
    LiveNeedStep
        sig
        g
        (ECaseLit (ELet mp dom rhs scrut) r ks arms def)
        (ELet (floatedLetGrade mq mp) dom rhs (ECaseLit scrut (shiftTy Zero r) ks (shiftEs (Succ Zero) arms) (shiftE (Succ Zero) def)))
        r
        (addCtx (scaleCtx m ds) da)
preserveNeedLiftCaseLit sig g dom p r arms def m km gm kr keys forms defForm types defType uses (LiveLet kmp kdom rhs body (Is q) gq rhsUse bodyUse binderUse index) =
    case weakenLitArms sig g dom p r arms def forms defForm types defType uses of
        (arms', def', uses') -> case liftLetProduct km kmp gm gq of
            (gradeKind, grade, Refl) -> case (typedUsageLen bodyUse, typedUsageBF bodyUse) of
                (SameLenCons _ headUse len, BFCCons _ headBF bf) ->
                    case (uAddZeroR (uScale m headUse), liftAppLowerShift r, eraseShiftEs (Succ Zero) arms, eraseShift (Succ Zero) def) of
                        (Refl, Refl, Refl, Refl) ->
                            let newIndex = liftLitCaseIndex @mq @mp r arms def index grade
                             in LiveNeedStep
                                    (TyLet gradeKind kdom rhs (TyCaseLit body (runtimeWk sig Zero g r (InsZ @(ETerm dom)) kr) keys arms' def') (freshShiftedTy Zero r) newIndex)
                                    (TUOLet (Is (mMul m q)) grade rhsUse (TUOCaseLit (Is m) bodyUse uses') (subUsageScaleBF m m headUse (UMult q) headBF SMRefl binderUse) (letIndexToTermVarOk grade newIndex))
                                    (liftLetScrutBudget m q (typedLitAltsUsageLen uses) len (typedUsageLen rhsUse) bf (typedUsageBF rhsUse))
                                    NLiftCaseLit

-- | The moved matchability arms cannot mention the new let binder in types.
liftMatchCaseIndex ::
    forall mq mp n q scrut.
    foreach (r :: Ty) (yes :: Expr) (no :: Expr) ->
    LetIndexOk mp scrut ->
    MultOfTy n (floatedLetGrade mq mp) q ->
    LetIndexOk (floatedLetGrade mq mp) (ECaseMatch scrut (shiftTy Zero r) (shiftE Zero yes) (shiftE Zero no))
liftMatchCaseIndex _ _ _ LetIndexMany _ = LetIndexMany
liftMatchCaseIndex _ _ _ _ MOMany = LetIndexMany
liftMatchCaseIndex r yes no (LetIndexFresh scrut) _ =
    LetIndexFresh
        (TUCaseMatch scrut (freshShiftedTy Zero r) (freshToTypeUnusedE (freshShiftedE Zero yes)) (freshToTypeUnusedE (freshShiftedE Zero no)))

-- | Float the live let in a matchability scrutinee and keep the original arm join.
preserveNeedLiftCaseMatch ::
    forall mq mp rhs scrut hr dy dn ds.
    foreach (sig :: Sig) (g :: List Entry) (dom :: Ty) (r :: Ty) (yes :: Expr) (no :: Expr) (m :: Mult) ->
    HasKind sig g mq (KVal TMultiplicity) ->
    MultOfTy (lenCtx g) mq m ->
    RuntimeType sig g hr r ->
    HasType sig g yes r ->
    HasType sig g no r ->
    LitBranchForm yes ->
    LitBranchForm no ->
    TypedUsageOk sig g yes r dy ->
    TypedUsageOk sig g no r dn ->
    LiveLet sig g mp dom rhs scrut TMatchability ds ->
    LiveNeedStep
        sig
        g
        (ECaseMatch (ELet mp dom rhs scrut) r yes no)
        (ELet (floatedLetGrade mq mp) dom rhs (ECaseMatch scrut (shiftTy Zero r) (shiftE Zero yes) (shiftE Zero no)))
        r
        (addCtx (scaleCtx m ds) (supCtx dy dn))
preserveNeedLiftCaseMatch sig g dom r yes no m km gm kr yesType noType yesForm noForm yesUse noUse (LiveLet kmp kdom rhs body (Is q) gq rhsUse bodyUse binderUse index) =
    case liftLetProduct km kmp gm gq of
        (gradeKind, grade, Refl) -> case (typedUsageLen bodyUse, typedUsageBF bodyUse) of
            (SameLenCons _ headUse len, BFCCons _ headBF bf) ->
                case (uAddZeroR (uScale m headUse), liftAppLowerShift r, eraseShift Zero yes, eraseShift Zero no) of
                    (Refl, Refl, Refl, Refl) ->
                        let newIndex = liftMatchCaseIndex @mq @mp r yes no index grade
                         in LiveNeedStep
                                ( TyLet
                                    gradeKind
                                    kdom
                                    rhs
                                    (TyCaseMatch body (runtimeWk sig Zero g r (InsZ @(ETerm dom)) kr) (tyWk @(ETerm dom) sig Zero g yes InsZ yesType) (tyWk @(ETerm dom) sig Zero g no InsZ noType))
                                    (freshShiftedTy Zero r)
                                    newIndex
                                )
                                ( TUOLet
                                    (Is (mMul m q))
                                    grade
                                    rhsUse
                                    (TUOCaseMatch (Is m) bodyUse (weakenLitBranchUse g dom yesForm yesUse) (weakenLitBranchUse g dom noForm noUse))
                                    (subUsageScaleBF m m headUse (UMult q) headBF SMRefl binderUse)
                                    (letIndexToTermVarOk grade newIndex)
                                )
                                (liftLetScrutBudget m q (supCtxLen (typedUsageLen yesUse) (typedUsageLen noUse)) len (typedUsageLen rhsUse) bf (typedUsageBF rhsUse))
                                NLiftCase

-- | Weaken each ordinary alternative through its existing field telescope.
weakenOrdArms ::
    foreach (g :: List Entry) (dom :: Ty) (q :: Ty) (cs :: List Con) (ts :: List Ty) (hr :: Ty) (r :: Ty) ->
    LitArmForms alts ->
    TypedAltsUsageOk sig g q alts cs ts hr r da ->
    TypedAltsUsageOk sig (ETerm dom : g) (shiftTy Zero q) (shiftEs Zero alts) cs (shiftTys Zero ts) (shiftTy Zero hr) (shiftTy Zero r) (UZero : da)
weakenOrdArms _ dom _ _ _ _ _ LitArmsNil (TAUEmpty bf len) =
    TAUEmpty (BFCCons UZero BFZero bf) (SameLenCons (ETerm dom) UZero len)
weakenOrdArms g dom q (MkCon slots : _) ts hr r (LitArmsCons form _) (TAUOne mults use) =
    case slotMultsPis q slots (tyArgs (revTys ts)) mults of
        Is pis -> case (shiftRevTys Zero ts, shiftTyArgs Zero (revTys ts), shiftGAltTyH Zero slots pis (revTys ts) hr r) of
            (Refl, Refl, Refl) -> TAUOne (shiftSlotMultsOk Zero q slots (tyArgs (revTys ts)) mults) (weakenLitBranchUse g dom form use)
weakenOrdArms g dom q (MkCon slots : cs) ts hr r (LitArmsCons form forms) (TAUCons mults use uses) =
    case slotMultsPis q slots (tyArgs (revTys ts)) mults of
        Is pis -> case (shiftRevTys Zero ts, shiftTyArgs Zero (revTys ts), shiftGAltTyH Zero slots pis (revTys ts) hr r) of
            (Refl, Refl, Refl) ->
                TAUCons
                    (shiftSlotMultsOk Zero q slots (tyArgs (revTys ts)) mults)
                    (weakenLitBranchUse g dom form use)
                    (weakenOrdArms g dom q cs ts hr r forms uses)

-- | The moved case annotation and arms cannot mention the let binder.
liftOrdCaseIndex ::
    forall mp n m scrut.
    foreach (q :: Ty) (r :: Ty) (alts :: List Expr) ->
    LetIndexOk mp scrut ->
    MultOfTy n (floatedLetGrade q mp) m ->
    LetIndexOk (floatedLetGrade q mp) (ECase (shiftTy Zero q) scrut (shiftTy Zero r) (shiftEs Zero alts))
liftOrdCaseIndex _ _ _ LetIndexMany _ = LetIndexMany
liftOrdCaseIndex _ _ _ _ MOMany = LetIndexMany
liftOrdCaseIndex q r alts (LetIndexFresh scrut) _ =
    LetIndexFresh (TUCase (freshShiftedTy Zero q) scrut (freshShiftedTy Zero r) (freshToTypeUnusedEs (freshShiftedEs Zero alts)))

{- | Float the live let in an ordinary constructor scrutinee. The alternatives
use the binder-free fragment. Weakening their typing keeps the original
field telescopes and constructor arguments in scope.
-}
preserveNeedLiftCase ::
    forall ks cs hr da ds.
    foreach (sig :: Sig) (g :: List Entry) (dom :: Ty) (mp :: Ty) (rhs :: Expr) (scrut :: Expr) (q :: Ty) (m :: Mult) (d :: Nat) (ts :: List Ty) (r :: Ty) (alts :: List Expr) ->
    HasKind sig g q (KVal TMultiplicity) ->
    MultOfTy (lenCtx g) q m ->
    LookupAlg sig d ks cs ->
    KArgs sig g ts ks [] ->
    RuntimeType sig g hr r ->
    LitArmForms alts ->
    AltsOk sig g q alts cs ts hr r ->
    TypedAltsUsageOk sig g q alts cs ts hr r da ->
    LiveLet sig g mp dom rhs scrut (tConApp d ts) ds ->
    LiveNeedStep
        sig
        g
        (ECase q (ELet mp dom rhs scrut) r alts)
        (ELet (floatedLetGrade q mp) dom rhs (ECase (shiftTy Zero q) scrut (shiftTy Zero r) (shiftEs Zero alts)))
        r
        (addCtx (scaleCtx m ds) da)
preserveNeedLiftCase sig g dom mp rhs scrut q m d ts r alts kq gq alg args kr@(RuntimeType _ kr') forms types uses (LiveLet kmp kdom rhsType body (Is p) gp rhsUse bodyUse binderUse index) =
    case (liftAppLowerShift (tConApp d ts), liftAppLowerShift r, eraseShiftEs Zero alts, shiftApplyTyArgs Zero (TCon d) ts, kindOfD sig g r kr') of
        (Refl, Refl, Refl, Refl, Is (KTy KClassSort hr)) ->
            let letExpr = ELet mp dom rhs scrut
                letType = TyLet kmp kdom rhsType body (freshShiftedTy Zero (tConApp d ts)) index
             in case tyWk @(ETerm dom) sig Zero g (ECase q letExpr r alts) InsZ (TyCase kq letType alg args kr types) of
                    TyCase kind' knownScrut alg' args' result' types' ->
                        case tyUnique knownScrut (tyWk @(ETerm dom) sig Zero g letExpr InsZ letType) of
                            Refl -> case liftLetProduct kq kmp gq gp of
                                (gradeKind, grade, Refl) -> case (typedUsageLen bodyUse, typedUsageBF bodyUse) of
                                    (SameLenCons _ headUse len, BFCCons _ headBF bf) -> case uAddZeroR (uScale m headUse) of
                                        Refl -> case algConsVal sig alg of
                                            Is cs ->
                                                let newIndex = liftOrdCaseIndex q r alts index grade
                                                    arms' = weakenOrdArms g dom q cs ts hr r forms uses
                                                 in LiveNeedStep
                                                        (TyLet gradeKind kdom rhsType (TyCase kind' body alg' args' result' types') (freshShiftedTy Zero r) newIndex)
                                                        (TUOLet (Is (mMul m p)) grade rhsUse (TUOCase (Is m) (weakenGrade gq) alg bodyUse arms') (subUsageScaleBF m m headUse (UMult p) headBF SMRefl binderUse) (letIndexToTermVarOk grade newIndex))
                                                        (liftLetScrutBudget m p (typedAltsUsageLen uses) len (typedUsageLen rhsUse) bf (typedUsageBF rhsUse))
                                                        NLiftCase

-- | Weaken each retained alternative while preserving its shifted source index.
weakenRetainedArms ::
    forall d j sig alts da.
    foreach (g :: List Entry) (dom :: Ty) (q :: Ty) (cs :: List Con) (ts :: List Ty) (idx :: Ty) (r :: Ty) ->
    LitArmForms alts ->
    TypedAltsRUsageOk sig g q alts cs ts idx d j r da ->
    TypedAltsRUsageOk sig (ETerm dom : g) (shiftTy Zero q) (shiftEs Zero alts) cs (shiftTys Zero ts) (shiftTy Zero idx) d j (shiftTy Zero r) (UZero : da)
weakenRetainedArms _ dom _ _ _ _ _ LitArmsNil (TARUEmpty bf len) =
    TARUEmpty (BFCCons UZero BFZero bf) (SameLenCons (ETerm dom) UZero len)
weakenRetainedArms g dom q (MkCon slots : _) ts idx r (LitArmsCons form _) (TARUOne fields mults use) =
    case fieldsMultsVal slots fields of
        Is2 mps fs -> case fieldMultsPis q mps (tyArgs (revTys ts)) mults of
            Is pis -> case (shiftRevTys Zero ts, shiftTyArgs Zero (revTys ts), shiftAltTy @d @j Zero pis fs (tyArgs (revTys ts)) idx ts r []) of
                (Refl, Refl, Refl) -> TARUOne fields (shiftFieldMultsOk Zero q mps (tyArgs (revTys ts)) mults) (weakenLitBranchUse g dom form use)
weakenRetainedArms g dom q (MkCon slots : cs) ts idx r (LitArmsCons form forms) (TARUCons fields mults use uses) =
    case fieldsMultsVal slots fields of
        Is2 mps fs -> case fieldMultsPis q mps (tyArgs (revTys ts)) mults of
            Is pis -> case (shiftRevTys Zero ts, shiftTyArgs Zero (revTys ts), shiftAltTy @d @j Zero pis fs (tyArgs (revTys ts)) idx ts r []) of
                (Refl, Refl, Refl) ->
                    TARUCons
                        fields
                        (shiftFieldMultsOk Zero q mps (tyArgs (revTys ts)) mults)
                        (weakenLitBranchUse g dom form use)
                        (weakenRetainedArms @d @(Succ j) g dom q cs ts idx r forms uses)
weakenRetainedArms g dom q (MkCon slots : _) ts idx r (LitArmsCons form _) (TARUOneGadt grs mults use) =
    case slotMultsPis q slots (tyArgs (revTys ts)) mults of
        Is pis -> case (shiftRevTys Zero ts, shiftTyArgs Zero (revTys ts), shiftGAltRTy @d @j Zero slots pis (revTys ts) idx ts (slotOrder slots) r [] [] []) of
            (Refl, Refl, Refl) -> TARUOneGadt grs (shiftSlotMultsOk Zero q slots (tyArgs (revTys ts)) mults) (weakenLitBranchUse g dom form use)
weakenRetainedArms g dom q (MkCon slots : cs) ts idx r (LitArmsCons form forms) (TARUConsGadt grs mults use uses) =
    case slotMultsPis q slots (tyArgs (revTys ts)) mults of
        Is pis -> case (shiftRevTys Zero ts, shiftTyArgs Zero (revTys ts), shiftGAltRTy @d @j Zero slots pis (revTys ts) idx ts (slotOrder slots) r [] [] []) of
            (Refl, Refl, Refl) ->
                TARUConsGadt
                    grs
                    (shiftSlotMultsOk Zero q slots (tyArgs (revTys ts)) mults)
                    (weakenLitBranchUse g dom form use)
                    (weakenRetainedArms @d @(Succ j) g dom q cs ts idx r forms uses)

{- | Float a retained constructor case with a checked link from the shifted
original scrutinee to the let body. The shifted source coercion still
starts at the original index. The index premise applies to the actual
composed proof in the target let.
-}
preserveNeedLiftCaseR ::
    forall ks cs da ds link.
    foreach (sig :: Sig) (g :: List Entry) (dom :: Ty) (mp :: Ty) (rhs :: Expr) (scrut :: Expr) (q :: Ty) (m :: Mult) (d :: Nat) (ts :: List Ty) (idx :: Ty) (co :: Co) (r :: Ty) (alts :: List Expr) ->
    HasKind sig g q (KVal TMultiplicity) ->
    MultOfTy (lenCtx g) q m ->
    LookupAlg sig d ks cs ->
    KArgs sig g ts ks [] ->
    HasKind sig g r KType ->
    HasKind sig g idx (KVal (tConApp d ts)) ->
    CoHas sig g co idx (reflect (ELet mp dom rhs scrut)) ->
    CoHas sig (ETerm dom : g) link (reflect (shiftE Zero (ELet mp dom rhs scrut))) (reflect scrut) ->
    LetIndexOk (floatedLetGrade q mp) (ECaseR (shiftTy Zero q) (shiftTy Zero idx) scrut (CoTrans (shiftCo Zero co) link) (shiftTy Zero r) (shiftEs Zero alts)) ->
    LitArmForms alts ->
    AltsROk sig g q alts cs ts idx d Zero r ->
    TypedAltsRUsageOk sig g q alts cs ts idx d Zero r da ->
    LiveLet sig g mp dom rhs scrut (tConApp d ts) ds ->
    LiveNeedStep
        sig
        g
        (ECaseR q idx (ELet mp dom rhs scrut) co r alts)
        (ELet (floatedLetGrade q mp) dom rhs (ECaseR (shiftTy Zero q) (shiftTy Zero idx) scrut (CoTrans (shiftCo Zero co) link) (shiftTy Zero r) (shiftEs Zero alts)))
        r
        (addCtx (scaleCtx m ds) da)
preserveNeedLiftCaseR sig g dom mp rhs scrut q m d ts idx co r alts kq gq alg args kr ki evidence link newIndex forms types uses (LiveLet kmp kdom rhsType body (Is p) gp rhsUse bodyUse binderUse index) =
    case (liftAppLowerShift (tConApp d ts), liftAppLowerShift r, eraseShiftEs Zero alts, shiftApplyTyArgs Zero (TCon d) ts) of
        (Refl, Refl, Refl, Refl) ->
            let letExpr = ELet mp dom rhs scrut
                letType = TyLet kmp kdom rhsType body (freshShiftedTy Zero (tConApp d ts)) index
             in case tyWk @(ETerm dom) sig Zero g (ECaseR q idx letExpr co r alts) InsZ (TyCaseR kq letType ki evidence alg args kr types) of
                    TyCaseR kind' knownScrut indexKind shiftedEvidence alg' args' result' types' ->
                        case tyUnique knownScrut (tyWk @(ETerm dom) sig Zero g letExpr InsZ letType) of
                            Refl -> case liftLetProduct kq kmp gq gp of
                                (gradeKind, grade, Refl) -> case (typedUsageLen bodyUse, typedUsageBF bodyUse) of
                                    (SameLenCons _ headUse len, BFCCons _ headBF bf) -> case uAddZeroR (uScale m headUse) of
                                        Refl -> case algConsVal sig alg of
                                            Is cs ->
                                                let arms' = weakenRetainedArms @d @Zero g dom q cs ts idx r forms uses
                                                 in LiveNeedStep
                                                        (TyLet gradeKind kdom rhsType (TyCaseR kind' body indexKind (CTrans shiftedEvidence link) alg' args' result' types') (freshShiftedTy Zero r) newIndex)
                                                        (TUOLet (Is (mMul m p)) grade rhsUse (TUOCaseR (Is m) (weakenGrade gq) alg bodyUse arms') (subUsageScaleBF m m headUse (UMult p) headBF SMRefl binderUse) (letIndexToTermVarOk grade newIndex))
                                                        (liftLetScrutBudget m p (typedAltsRUsageLen uses) len (typedUsageLen rhsUse) bf (typedUsageBF rhsUse))
                                                        NLiftCaseR

-- | Locate a live let in the first strict field that still needs evaluation.
type NeedSlotFloat :: Sig -> List Entry -> Ty -> Ty -> Expr -> List Slot -> List Ty -> List RArg -> List Expr -> List Expr -> List Arg -> UsageCtx -> Type
data NeedSlotFloat sig g dom mp rhs slots xs kos es fs env bound where
    FloatPrimHere ::
        forall {sig} {g} {dom} {mp} {rhs} {xs} {kos} {env} {f} {p} {df} {slots} {da}.
        foreach (es :: List Expr) ->
        LiveLet sig g mp dom rhs f (TPrim p) df ->
        LitArmForms es ->
        TypedSlotsUsageOk sig g slots xs kos es env da ->
        NeedSlotFloat sig g dom mp rhs (SPrimField p : slots) xs kos (ELet mp dom rhs f : es) (f : shiftEs Zero es) env (addCtx (scaleCtx MMany df) da)
    FloatPastPrim ::
        forall {sig} {g} {dom} {mp} {rhs} {xs} {kos} {env} {slots} {es} {fs} {dr}.
        foreach (l :: PrimLit) ->
        NeedSlotFloat sig g dom mp rhs slots xs kos es fs env dr ->
        NeedSlotFloat sig g dom mp rhs (SPrimField (litType l) : slots) xs kos (ELit l : es) (ELit l : fs) env (addCtx (scaleCtx MMany (zeroCtx g)) dr)
    FloatPastField ::
        forall {sig} {g} {dom} {mp} {rhs} {xs} {kos} {env} {m} {fieldMp} {fieldTy} {de} {slots} {es} {fs} {dr}.
        foreach (e :: Expr) ->
        Is m ->
        MultOfTy (lenCtx g) (substParamsD Zero env fieldMp) m ->
        TypedUsageOk sig g e (substParamsD Zero env fieldTy) de ->
        LitBranchForm e ->
        NeedSlotFloat sig g dom mp rhs slots xs kos es fs (ArgTy (reflect e) : env) dr ->
        NeedSlotFloat sig g dom mp rhs (SField fieldMp fieldTy : slots) xs kos (e : es) (shiftE Zero e : fs) env (addCtx (scaleCtx m de) dr)
    FloatPastEx ::
        forall {sig} {g} {dom} {mp} {rhs} {kos} {es} {fs} {env} {dr} {slots} {xs} {k}.
        foreach (x :: Ty) ->
        NeedSlotFloat sig g dom mp rhs slots xs kos es fs (ArgTy x : env) dr ->
        NeedSlotFloat sig g dom mp rhs (SEx k : slots) (x : xs) kos es fs env dr
    FloatPastEq ::
        forall {sig} {g} {dom} {mp} {rhs} {xs} {es} {fs} {env} {dr} {slots} {kos} {k1} {k2} {l} {r}.
        foreach (co :: Co) ->
        NeedSlotFloat sig g dom mp rhs slots xs kos es fs (ArgCo co : env) dr ->
        NeedSlotFloat sig g dom mp rhs (SEq k1 k2 (MkEqn l r) : slots) xs (RANom co : kos) es fs env dr
    FloatPastEqR ::
        NeedSlotFloat sig g dom mp rhs slots xs kos es fs env dr ->
        NeedSlotFloat sig g dom mp rhs (SEqR (MkEqn l r) : slots) xs (RARep co : kos) es fs env dr
    FloatPastSizeOrd ::
        NeedSlotFloat sig g dom mp rhs slots xs kos es fs env dr ->
        NeedSlotFloat sig g dom mp rhs (SSizeOrd rel s l r : slots) xs (RASizeOrd ev : kos) es fs env dr

-- | Shift the sibling slot expressions and insert zero for the new let cell.
weakenSlotUsage ::
    foreach (g :: List Entry) (dom :: Ty) (slots :: List Slot) (env :: List Arg) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    LitArmForms es ->
    TypedSlotsUsageOk sig g slots xs kos es env d ->
    TypedSlotsUsageOk sig (ETerm dom : g) slots (shiftTys Zero xs) (shiftRArgs Zero kos) (shiftEs Zero es) (shiftArgs Zero env) (UZero : d)
weakenSlotUsage g dom [] _ _ _ _ _ (TSUNil _) = TSUNil (Is (ETerm dom : g))
weakenSlotUsage g dom (SEx _ : slots) env (x : xs) kos es forms (TSUEx uses) =
    TSUEx (weakenSlotUsage g dom slots (ArgTy x : env) xs kos es forms uses)
weakenSlotUsage g dom (SEq _ _ _ : slots) env xs (RANom co : kos) es forms (TSUEq uses) =
    TSUEq (weakenSlotUsage g dom slots (ArgCo co : env) xs kos es forms uses)
weakenSlotUsage g dom (SEqR _ : slots) env xs (RARep _ : kos) es forms (TSUEqR uses) =
    TSUEqR (weakenSlotUsage g dom slots env xs kos es forms uses)
weakenSlotUsage g dom (SSizeOrd _ _ _ _ : slots) env xs (RASizeOrd _ : kos) es forms (TSUSizeOrd uses) =
    TSUSizeOrd (weakenSlotUsage g dom slots env xs kos es forms uses)
weakenSlotUsage g dom (SPrimField _ : slots) env xs kos (_ : es) (LitArmsCons form forms) (TSUPrim use uses) =
    TSUPrim (weakenLitBranchUse g dom form use) (weakenSlotUsage g dom slots env xs kos es forms uses)
weakenSlotUsage g dom (SField fieldMp fieldTy : slots) env xs kos (e : es) (LitArmsCons form forms) (TSUField (Is m) grade use uses) =
    case (shiftParamsDTy Zero Zero env fieldMp, shiftParamsDTy Zero Zero env fieldTy, shiftReflect Zero e, uScaleZeroEq m) of
        (Refl, Refl, Refl, Refl) ->
            TSUField (Is m) (weakenGrade grade) (weakenLitBranchUse g dom form use) (weakenSlotUsage g dom slots (ArgTy (reflect e) : env) xs kos es forms uses)

-- | The field float extracts the live RHS and its scaled usage from the constructor.
type NeedSlotFloatResult :: Sig -> List Entry -> Ty -> Expr -> List Slot -> List Ty -> List RArg -> List Expr -> List Expr -> List Arg -> UsageCtx -> Type
data NeedSlotFloatResult sig g dom rhs slots xs kos es fs env bound where
    SlotFloatResult ::
        HasKind sig g dom KType ->
        HasType sig g rhs dom ->
        TypedUsageOk sig g rhs dom dr ->
        SlotsOk sig (ETerm dom : g) slots (shiftTys Zero xs) (shiftRArgs Zero kos) fs (shiftArgs Zero env) ->
        TypedSlotsUsageOk sig (ETerm dom : g) slots (shiftTys Zero xs) (shiftRArgs Zero kos) fs (shiftArgs Zero env) (d0 : df) ->
        SubCtx (addCtx df (scaleCtx MMany dr)) bound ->
        LiftField (slotOrder slots) (eraseTerms es) (eraseTerm rhs) (eraseTerms fs) ->
        NeedSlotFloatResult sig g dom rhs slots xs kos es fs env bound

-- | Adding a prefix field keeps the extracted RHS charge at the end of the sum.
prependFloatBudget ::
    SameLen g prefix ->
    SameLen g df ->
    SameLen g dr ->
    SubCtx (addCtx df (scaleCtx MMany dr)) bound ->
    SubCtx (addCtx (addCtx prefix df) (scaleCtx MMany dr)) (addCtx prefix bound)
prependFloatBudget prefix body rhs bound =
    case addCtxAssoc (sameLenTrans (sameLenSym prefix) body) (sameLenTrans (sameLenSym body) (scaleCtxLen MMany rhs)) of
        Refl -> case sameLenR prefix of
            Is pre -> subCtxAdd (subCtxRefl pre) bound

-- | Replace one strict slot after weakening the complete original constructor.
slotFloatTarget ::
    foreach (g :: List Entry) (dom :: Ty) (slots :: List Slot) (env :: List Arg) (xs :: List Ty) (kos :: List RArg) ->
    NeedSlotFloat sig g dom mp rhs slots xs kos es fs env bound ->
    SlotsOk sig (ETerm dom : g) slots (shiftTys Zero xs) (shiftRArgs Zero kos) (shiftEs Zero es) (shiftArgs Zero env) ->
    NeedSlotFloatResult sig g dom rhs slots xs kos es fs env bound
slotFloatTarget _ _ [] _ _ _ step _ = case step of {}
slotFloatTarget g dom (SPrimField _ : slots) env xs kos (FloatPrimHere es (LiveLet _ kdom rhs body (Is q) _ rhsUse bodyUse _ _) forms uses) (SlotsPrim _ weakened) =
    case (typedUsageLen bodyUse, typedUsageBF bodyUse, eraseShiftEs Zero es) of
        (SameLenCons _ _ tailLen, BFCCons _ _ tailBF, Refl) ->
            SlotFloatResult
                kdom
                rhs
                rhsUse
                (SlotsPrim body weakened)
                (TSUPrim bodyUse (weakenSlotUsage g dom slots env xs kos es forms uses))
                (liftLetScrutBudget MMany q (typedSlotsUsageLen uses) tailLen (typedUsageLen rhsUse) tailBF (typedUsageBF rhsUse))
                LFHere
slotFloatTarget g dom (SPrimField _ : slots) env xs kos (FloatPastPrim _ step) (SlotsPrim _ weakened) =
    case slotFloatTarget g dom slots env xs kos step weakened of
        SlotFloatResult kind rhs rhsUse types uses bound lf -> case typedSlotsUsageLen uses of
            SameLenCons _ _ tailLen ->
                SlotFloatResult
                    kind
                    rhs
                    rhsUse
                    (SlotsPrim TyLit types)
                    (TSUPrim (TUOLit (Is (ETerm dom : g))) uses)
                    (prependFloatBudget (scaleCtxLen MMany (zeroCtxLen g)) tailLen (typedUsageLen rhsUse) bound)
                    (LFAfterPrim lf)
slotFloatTarget g dom (SField fieldMp fieldTy : slots) env xs kos (FloatPastField e (Is m) grade use form step) (SlotsField kf typing weakened) =
    case (shiftParamsDTy Zero Zero env fieldMp, shiftParamsDTy Zero Zero env fieldTy, shiftReflect Zero e, eraseShift Zero e) of
        (Refl, Refl, Refl, Refl) ->
            case slotFloatTarget g dom slots (ArgTy (reflect e) : env) xs kos step weakened of
                SlotFloatResult kind rhs rhsUse types uses bound lf -> case typedSlotsUsageLen uses of
                    SameLenCons _ _ tailLen ->
                        SlotFloatResult
                            kind
                            rhs
                            rhsUse
                            (SlotsField kf typing types)
                            (TSUField (Is m) (weakenGrade grade) (weakenLitBranchUse g dom form use) uses)
                            (prependFloatBudget (scaleCtxLen m (typedUsageLen use)) tailLen (typedUsageLen rhsUse) bound)
                            (LFAfterLazy LazyTm lf)
slotFloatTarget g dom (SEx k : slots) env (_ : xs) kos (FloatPastEx x step) (SlotsEx typing weakened) =
    case slotFloatTarget g dom slots (ArgTy x : env) xs kos step weakened of
        SlotFloatResult kind rhs rhsUse types uses bound lf -> case k of
            KTy KClassSort h -> case isLiftedTypeHead h of
                True -> SlotFloatResult kind rhs rhsUse (SlotsEx typing types) (TSUEx uses) bound (LFAfterErased EraseTy lf)
                False -> SlotFloatResult kind rhs rhsUse (SlotsEx typing types) (TSUEx uses) bound (LFAfterErased EraseTyArr lf)
            KTy (KClassVal _) _ -> SlotFloatResult kind rhs rhsUse (SlotsEx typing types) (TSUEx uses) bound (LFAfterErased EraseTyK lf)
            KFun _ _ _ -> SlotFloatResult kind rhs rhsUse (SlotsEx typing types) (TSUEx uses) bound (LFAfterErased EraseTyArr lf)
            KCoFun _ _ _ -> SlotFloatResult kind rhs rhsUse (SlotsEx typing types) (TSUEx uses) bound (LFAfterErased EraseTyArr lf)
slotFloatTarget g dom (SEq _ _ _ : slots) env xs (_ : kos) (FloatPastEq co step) (SlotsEq typing weakened) =
    case slotFloatTarget g dom slots (ArgCo co : env) xs kos step weakened of
        SlotFloatResult kind rhs rhsUse types uses bound lf ->
            SlotFloatResult kind rhs rhsUse (SlotsEq typing types) (TSUEq uses) bound (LFAfterErased EraseCo lf)
slotFloatTarget g dom (SEqR _ : slots) env xs (_ : kos) (FloatPastEqR step) (SlotsEqR typing weakened) =
    case slotFloatTarget g dom slots env xs kos step weakened of
        SlotFloatResult kind rhs rhsUse types uses bound lf ->
            SlotFloatResult kind rhs rhsUse (SlotsEqR typing types) (TSUEqR uses) bound (LFAfterErased EraseCo lf)
slotFloatTarget g dom (SSizeOrd _ _ _ _ : slots) env xs (_ : kos) (FloatPastSizeOrd step) (SlotsSizeOrd typing weakened) =
    case slotFloatTarget g dom slots env xs kos step weakened of
        SlotFloatResult kind rhs rhsUse types uses bound lf ->
            SlotFloatResult kind rhs rhsUse (SlotsSizeOrd typing types) (TSUSizeOrd uses) bound (LFAfterErased EraseCo lf)

-- | Float the first demanded primitive let through an ordinary constructor.
preserveNeedLiftConField ::
    foreach (sig :: Sig) (g :: List Entry) (dom :: Ty) (d :: Nat) (i :: Nat) (slots :: List Slot) (ts :: List Ty) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    LookupAlg sig d ks cs ->
    Lookup cs i (MkCon slots) ->
    KArgs sig g ts ks [] ->
    SlotsOk sig g slots xs kos es (tyArgs (revTys ts)) ->
    NeedSlotFloat sig g dom mp rhs slots xs kos es fs (tyArgs (revTys ts)) bound ->
    LiveNeedStep
        sig
        g
        (ECon d i ts (slotOrder slots) xs kos es)
        (ELet TMultMany dom rhs (ECon d i (shiftTys Zero ts) (slotOrder slots) (shiftTys Zero xs) (shiftRArgs Zero kos) fs))
        (tConApp d ts)
        bound
preserveNeedLiftConField sig g dom d i slots ts xs kos es alg con args types step =
    let weakenedConstructor ::
            HasType sig (ETerm dom : g) (ECon d i (shiftTys Zero ts) (slotOrder slots) (shiftTys Zero xs) (shiftRArgs Zero kos) (shiftEs Zero es)) (shiftTy Zero (tConApp d ts))
        weakenedConstructor = tyWk @(ETerm dom) sig Zero g (ECon d i ts (slotOrder slots) xs kos es) InsZ (TyCon alg con args types)
     in case weakenedConstructor of
            TyCon alg' con' args' weakened -> case lookupAlgUnique alg alg' of
                AlgEq Refl Refl -> case lookupUnique con con' of
                    Refl -> case (shiftRevTys Zero ts, shiftTyArgs Zero (revTys ts), shiftApplyTyArgs Zero (TCon d) ts, liftAppLowerShift (tConApp d ts)) of
                        (Refl, Refl, Refl, Refl) -> case slotFloatTarget g dom slots (tyArgs (revTys ts)) xs kos step weakened of
                            SlotFloatResult kind rhs rhsUse types' uses bound lf -> case typedSlotsUsageLen uses of
                                SameLenCons _ headUse _ ->
                                    LiveNeedStep
                                        (TyLet KMultMany kind rhs (TyCon alg' con' args' types') (freshShiftedTy Zero (tConApp d ts)) LetIndexMany)
                                        (TUOLet (Is MMany) MOMany rhsUse (TUOCon alg' con' uses) (subUsageMany headUse) (letIndexToTermVarOk MOMany LetIndexMany))
                                        bound
                                        (NLiftConField lf)

{- | A body may use ordinary typing, a spent One cell, or a live let
whose body already contains spent cells.
-}
type NeedBodyUse :: Sig -> List Entry -> Expr -> Ty -> UsageCtx -> Type
data NeedBodyUse sig g e a d where
    NeedBodyLive :: TypedUsageOk sig g e a d -> NeedBodyUse sig g e a d
    NeedBodySpent ::
        SpentOneBody sig g dom rhs body a d ->
        NeedBodyUse sig g (ELet TMultOne dom rhs body) a d
    NeedBodyLet ::
        Is p ->
        MultOfTy (lenCtx g) mp p ->
        TypedUsageOk sig g rhs dom dr ->
        NeedBodyUse sig (ETerm dom : g) body r (u : db) ->
        SubUsage u (UMult p) ->
        LetTermVarOk p body ->
        NeedBodyUse sig g (ELet mp dom rhs body) (lowerTy r) (addCtx db (scaleCtx p dr))

-- | Lower both results after the inner typing and usage types agree.
lowerNeedBodyType :: Maybe (a :~: b) -> Maybe (lowerTy a :~: lowerTy b)
lowerNeedBodyType (Just Refl) = Just Refl
lowerNeedBodyType Nothing = Nothing

{- | Align the result type in mixed usage with the actual typing derivation.
The admitted terms are ordinary lambda terms under live or spent lets.
At a let, compare the body before lowering its type.
-}
matchNeedBodyType ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) ->
    NeedBodyUse sig g e a d ->
    HasType sig g e b ->
    Maybe (a :~: b)
matchNeedBodyType sig g (ELet _ dom _ body) (NeedBodyLive (TUOLet _ _ _ bodyUse _ _)) (TyLet _ _ _ typedBody _ _) =
    lowerNeedBodyType (matchNeedBodyType sig (ETerm dom : g) body (NeedBodyLive bodyUse) typedBody)
matchNeedBodyType sig g (ELet _ dom _ body) (NeedBodySpent (SpentOneBody _ _ bodyUse)) (TyLet _ _ _ typedBody _ _) =
    lowerNeedBodyType (matchNeedBodyType sig (ETerm dom : g) body bodyUse typedBody)
matchNeedBodyType sig g (ELet _ dom _ body) (NeedBodyLet _ _ _ bodyUse _ _) (TyLet _ _ _ typedBody _ _) =
    lowerNeedBodyType (matchNeedBodyType sig (ETerm dom : g) body bodyUse typedBody)
matchNeedBodyType sig g e (NeedBodyLive u) typing = case checkLambdaUsage True u of
    Just ordinary -> lambdaTypeMatches sig g e ordinary typing
    Nothing -> Nothing

{- | A selected variable under applications, primitive operands, case scrutinees, and lets.
A case keeps the tracked slot. A let body increases the tracked slot. A let RHS keeps the tracked slot
and requires a separate demand on the local cell in the let body.
-}
type LetBodySpine :: Nat -> Expr -> NeedCtx -> Type
data LetBodySpine x e q where
    LetSpineVar :: LetBodySpine x (EVar x) NCHole
    LetSpineApp :: LetBodySpine x f q -> LetBodySpine x (EApp f arg) (NCApp q (eraseTerm arg))
    LetSpineIntAddLeft :: LetBodySpine x a q -> LetBodySpine x (EIntAdd w a b) (NCIntAddLeft w q (eraseTerm b))
    LetSpineIntAddRight :: LetBodySpine x b q -> LetBodySpine x (EIntAdd w (ELit (LInt n)) b) (NCIntAddRight w n q)
    LetSpineTApp :: LetBodySpine x f q -> LetBodySpine x (ETApp f ty) (NCUnbox q)
    LetSpineCoApp :: LetBodySpine x f q -> LetBodySpine x (ECoApp f co) (NCCoApp q)
    LetSpineCoAppR :: LetBodySpine x f q -> LetBodySpine x (ECoAppR f co) (NCCoApp q)
    LetSpineSizeOrdApp :: LetBodySpine x f q -> LetBodySpine x (ESizeOrdApp f ev) (NCCoApp q)
    LetSpineCase :: LetBodySpine x scrut q -> LetBodySpine x (ECase m scrut r alts) (NCCase q (eraseTerms alts))
    LetSpineCaseR :: LetBodySpine x scrut q -> LetBodySpine x (ECaseR m i scrut co r alts) (NCCaseR q (eraseTerms alts))
    LetSpineCaseMatch :: LetBodySpine x scrut q -> LetBodySpine x (ECaseMatch scrut r yes no) (NCCase q [eraseTerm yes, eraseTerm no])
    LetSpineCaseLit :: LetBodySpine x scrut q -> LetBodySpine x (ECaseLit scrut r ks arms def) (NCCaseLit q ks (eraseTerms arms) (eraseTerm def))
    LetSpineCaseSolo :: LetBodySpine x scrut q -> LetBodySpine x (ECaseSolo scrut arm) (NCApp q (eraseTerm arm))
    LetSpineLet :: LetBodySpine (Succ x) body q -> LetBodySpine x (ELet mp dom rhs body) (NCLet (eraseTerm rhs) q)
    LetSpineRhs ::
        LetBodySpine x rhs qr ->
        LetBodySpine Zero body qb ->
        LetBodySpine x (ELet mp dom rhs body) (NCLetRhs qr qb)

-- | The erased hole selects the original slot, shifted by the context depth.
letBodySpineErases ::
    foreach (x :: Nat) (e :: Expr) (q :: NeedCtx) ->
    LetBodySpine x e q ->
    eraseTerm e :~: fillNeedCtx q (RVar (plus x (ctxDepth q)))
letBodySpineErases x (EVar _) NCHole LetSpineVar = case plusZeroR x of Refl -> Refl
letBodySpineErases x (EApp f _) (NCApp q _) (LetSpineApp inner) = case letBodySpineErases x f q inner of Refl -> Refl
letBodySpineErases x (EIntAdd _ left _) (NCIntAddLeft _ q _) (LetSpineIntAddLeft inner) = case letBodySpineErases x left q inner of Refl -> Refl
letBodySpineErases x (EIntAdd _ _ right) (NCIntAddRight _ _ q) (LetSpineIntAddRight inner) = case letBodySpineErases x right q inner of Refl -> Refl
letBodySpineErases x (ETApp f _) (NCUnbox q) (LetSpineTApp inner) = case letBodySpineErases x f q inner of Refl -> Refl
letBodySpineErases x (ECoApp f _) (NCCoApp q) (LetSpineCoApp inner) = case letBodySpineErases x f q inner of Refl -> Refl
letBodySpineErases x (ECoAppR f _) (NCCoApp q) (LetSpineCoAppR inner) = case letBodySpineErases x f q inner of Refl -> Refl
letBodySpineErases x (ESizeOrdApp f _) (NCCoApp q) (LetSpineSizeOrdApp inner) = case letBodySpineErases x f q inner of Refl -> Refl
letBodySpineErases x (ECase _ scrut _ _) (NCCase q _) (LetSpineCase inner) = case letBodySpineErases x scrut q inner of Refl -> Refl
letBodySpineErases x (ECaseR _ _ scrut _ _ _) (NCCaseR q _) (LetSpineCaseR inner) = case letBodySpineErases x scrut q inner of Refl -> Refl
letBodySpineErases x (ECaseMatch scrut _ _ _) (NCCase q _) (LetSpineCaseMatch inner) = case letBodySpineErases x scrut q inner of Refl -> Refl
letBodySpineErases x (ECaseLit scrut _ _ _ _) (NCCaseLit q _ _ _) (LetSpineCaseLit inner) = case letBodySpineErases x scrut q inner of Refl -> Refl
letBodySpineErases x (ECaseSolo scrut _) (NCApp q _) (LetSpineCaseSolo inner) = case letBodySpineErases x scrut q inner of Refl -> Refl
letBodySpineErases x (ELet _ _ _ body) (NCLet _ q) (LetSpineLet inner) =
    case plusSuccR x (ctxDepth q) of
        Refl -> case letBodySpineErases (Succ x) body q inner of Refl -> Refl
letBodySpineErases x (ELet _ _ rhs body) (NCLetRhs qr qb) (LetSpineRhs rhsSpine bodySpine) =
    case letBodySpineErases x rhs qr rhsSpine of
        Refl -> case letBodySpineErases Zero body qb bodySpine of Refl -> Refl

-- | A checked variable charges its own lexical slot once.
lookupUsageOne ::
    foreach (g :: List Entry) (x :: Nat) ->
    LookupEntry g x entry ->
    usageAt x (singleCtx g x) :~: UMult MOne
lookupUsageOne (_ : _) Zero EHere = Refl
lookupUsageOne (_ : g) (Succ x) (EThere at) = lookupUsageOne g x at

-- | Zero in a combined row implies zero in its unscaled left part.
addUsageLeftZero :: foreach (u :: Usage) (v :: Usage) -> uAdd u v :~: UZero -> u :~: UZero
addUsageLeftZero UZero _ _ = Refl
addUsageLeftZero UBot UBot same = case same of {}
addUsageLeftZero UBot UZero same = case same of {}
addUsageLeftZero UBot (UMult _) same = case same of {}
addUsageLeftZero (UMult _) UBot same = case same of {}
addUsageLeftZero (UMult _) UZero same = case same of {}
addUsageLeftZero (UMult _) (UMult _) same = case same of {}

-- | An arbitrary scaled sibling cannot cancel a use from the selected path.
spineUnscaledUsage ::
    foreach (x :: Nat) (p :: Mult) ->
    SameLen g df ->
    SameLen g da ->
    usageAt x (addCtx df (scaleCtx p da)) :~: UZero ->
    usageAt x df :~: UZero
spineUnscaledUsage x p fn arg zero =
    case (sameLenR fn, sameLenR (scaleCtxLen p arg)) of
        (Is lhs, Is rhs) ->
            case usageAtAddCtx x (sameLenTrans (sameLenSym fn) (scaleCtxLen p arg)) of
                Refl -> addUsageLeftZero (usageAt x lhs) (usageAt x rhs) zero

-- | Scaling preserves nonzero use in a bot-free row.
scaleUsageZero :: foreach (p :: Mult) -> BotFree u -> uScale p u :~: UZero -> u :~: UZero
scaleUsageZero _ BFZero _ = Refl
scaleUsageZero MOne (BFMult _) zero = case zero of {}
scaleUsageZero MMany (BFMult _) zero = case zero of {}
scaleUsageZero (MVar _) (BFMult _) zero = case zero of {}
scaleUsageZero (MMul _ _) (BFMult _) zero = case zero of {}

-- | Recover an unused slot from a scaled row on the left of a sum.
spineScaledLeftUsage ::
    foreach (x :: Nat) (p :: Mult) ->
    TypedUsageOk sig g e a de ->
    SameLen g db ->
    usageAt x (addCtx (scaleCtx p de) db) :~: UZero ->
    usageAt x de :~: UZero
spineScaledLeftUsage x p use lenB zero =
    let lenE = typedUsageLen use
     in case (sameLenR lenE, sameLenR lenB) of
            (Is de, Is db) ->
                case usageAtAddCtx x (sameLenTrans (sameLenSym (scaleCtxLen p lenE)) lenB) of
                    Refl -> case usageAtScaleCtx x p de of
                        Refl ->
                            scaleUsageZero
                                p
                                (usageAtBF x (typedUsageBF use))
                                (addUsageLeftZero (uScale p (usageAt x de)) (usageAt x db) zero)

-- | Recover an unused slot from a scaled row on the right of a sum.
spineScaledRightUsage ::
    foreach (x :: Nat) (p :: Mult) ->
    SameLen g db ->
    TypedUsageOk sig g e a de ->
    usageAt x (addCtx db (scaleCtx p de)) :~: UZero ->
    usageAt x de :~: UZero
spineScaledRightUsage x p lenB use zero =
    case addCtxComm (sameLenTrans (sameLenSym lenB) (scaleCtxLen p (typedUsageLen use))) of
        Refl -> spineScaledLeftUsage x p use lenB zero

-- | Invert usage along the selected variable's typed demand path.
typedLetSpineNotUnused ::
    foreach (x :: Nat) ->
    LetBodySpine x e q ->
    TypedUsageOk sig g e a d ->
    usageAt x d :~: UZero ->
    Void
typedLetSpineNotUnused x LetSpineVar (TUOVar (Is g) _ at) zero =
    case lookupUsageOne g x at of Refl -> case zero of {}
typedLetSpineNotUnused x LetSpineVar (TUOVarR (Is g) _ at) zero =
    case lookupUsageOne g x at of Refl -> case zero of {}
typedLetSpineNotUnused x LetSpineVar (TUOVarTR (Is g) _ at) zero =
    case lookupUsageOne g x at of Refl -> case zero of {}
typedLetSpineNotUnused x (LetSpineApp spine) (TUOApp (Is p) _ fn arg) zero =
    typedLetSpineNotUnused x spine fn (spineUnscaledUsage x p (typedUsageLen fn) (typedUsageLen arg) zero)
typedLetSpineNotUnused x (LetSpineApp spine) (TUOAppR (Is p) _ fn arg) zero =
    typedLetSpineNotUnused x spine fn (spineUnscaledUsage x p (typedUsageLen fn) (typedUsageLen arg) zero)
typedLetSpineNotUnused x (LetSpineIntAddLeft spine) (TUOIntAdd left right) zero =
    typedLetSpineNotUnused x spine left (spineScaledLeftUsage x MMany left (scaleCtxLen MMany (typedUsageLen right)) zero)
typedLetSpineNotUnused x (LetSpineIntAddRight spine) (TUOIntAdd left right) zero =
    typedLetSpineNotUnused x spine right (spineScaledRightUsage x MMany (scaleCtxLen MMany (typedUsageLen left)) right zero)
typedLetSpineNotUnused x (LetSpineTApp spine) (TUOTApp fn) zero =
    typedLetSpineNotUnused x spine fn zero
typedLetSpineNotUnused x (LetSpineCoApp spine) (TUOCoApp fn) zero =
    typedLetSpineNotUnused x spine fn zero
typedLetSpineNotUnused x (LetSpineCoAppR spine) (TUOCoAppR fn) zero =
    typedLetSpineNotUnused x spine fn zero
typedLetSpineNotUnused x (LetSpineSizeOrdApp spine) (TUOSizeOrdApp fn) zero =
    typedLetSpineNotUnused x spine fn zero
typedLetSpineNotUnused x (LetSpineCase spine) (TUOCase (Is p) _ _ scrut alts) zero =
    typedLetSpineNotUnused x spine scrut (spineScaledLeftUsage x p scrut (typedAltsUsageLen alts) zero)
typedLetSpineNotUnused x (LetSpineCaseR spine) (TUOCaseR (Is p) _ _ scrut alts) zero =
    typedLetSpineNotUnused x spine scrut (spineScaledLeftUsage x p scrut (typedAltsRUsageLen alts) zero)
typedLetSpineNotUnused x (LetSpineCaseMatch spine) (TUOCaseMatch (Is p) scrut yes no) zero =
    typedLetSpineNotUnused x spine scrut (spineScaledLeftUsage x p scrut (supCtxLen (typedUsageLen yes) (typedUsageLen no)) zero)
typedLetSpineNotUnused x (LetSpineCaseLit spine) (TUOCaseLit (Is p) scrut alts) zero =
    typedLetSpineNotUnused x spine scrut (spineScaledLeftUsage x p scrut (typedLitAltsUsageLen alts) zero)
typedLetSpineNotUnused x (LetSpineCaseSolo spine) (TUOCaseSolo (Is p) _ scrut arm) zero =
    typedLetSpineNotUnused x spine scrut (spineScaledRightUsage x p (typedUsageLen arm) scrut zero)
typedLetSpineNotUnused x (LetSpineLet spine) (TUOLet (Is p) _ rhs body _ _) zero =
    case typedUsageLen body of
        SameLenCons _ _ tailUsage ->
            typedLetSpineNotUnused (Succ x) spine body (spineUnscaledUsage x p tailUsage (typedUsageLen rhs) zero)
typedLetSpineNotUnused x (LetSpineRhs spine _) (TUOLet (Is p) _ rhs body _ _) zero =
    case typedUsageLen body of
        SameLenCons _ _ tailUsage ->
            typedLetSpineNotUnused x spine rhs (spineScaledRightUsage x p tailUsage rhs zero)

-- | Runtime body evidence keeps usage rows aligned with the lexical scope.
needBodyUseLen :: NeedBodyUse sig g e a d -> SameLen g d
needBodyUseLen (NeedBodyLive u) = typedUsageLen u
needBodyUseLen (NeedBodySpent (SpentOneBody _ _ body)) = case needBodyUseLen body of SameLenCons _ _ l -> l
needBodyUseLen (NeedBodyLet (Is p) _ rhs body _ _) =
    case needBodyUseLen body of SameLenCons _ _ l -> addCtxLen l (scaleCtxLen p (typedUsageLen rhs))

-- | Every row in mixed live and spent usage is bot-free.
needBodyUseBF :: NeedBodyUse sig g e a d -> BotFreeCtx d
needBodyUseBF (NeedBodyLive u) = typedUsageBF u
needBodyUseBF (NeedBodySpent (SpentOneBody _ _ body)) = case needBodyUseBF body of BFCCons _ _ bf -> bf
needBodyUseBF (NeedBodyLet (Is p) _ rhs body _ _) =
    case (needBodyUseLen body, needBodyUseBF body) of
        (SameLenCons _ _ lenB, BFCCons _ _ bfB) ->
            addCtxBF
                (sameLenTrans (sameLenSym lenB) (scaleCtxLen p (typedUsageLen rhs)))
                bfB
                (scaleCtxBF p (typedUsageBF rhs))

-- | The same restriction applies to nested runtime usage with live or spent lets.
needBodySpineNotUnused ::
    foreach (x :: Nat) ->
    LetBodySpine x e q ->
    NeedBodyUse sig g e a d ->
    usageAt x d :~: UZero ->
    Void
needBodySpineNotUnused x spine (NeedBodyLive u) zero = typedLetSpineNotUnused x spine u zero
needBodySpineNotUnused x (LetSpineLet spine) (NeedBodySpent (SpentOneBody _ _ u)) zero =
    needBodySpineNotUnused (Succ x) spine u zero
needBodySpineNotUnused x (LetSpineLet spine) (NeedBodyLet (Is p) _ rhs body _ _) zero =
    case needBodyUseLen body of
        SameLenCons _ _ tailUsage ->
            needBodySpineNotUnused (Succ x) spine body (spineUnscaledUsage x p tailUsage (typedUsageLen rhs) zero)
needBodySpineNotUnused _ (LetSpineRhs _ bodySpine) (NeedBodySpent (SpentOneBody _ _ u)) _ =
    -- The spent RHS has no charge. The body must demand its zero slot.
    needBodySpineNotUnused Zero bodySpine u Refl
needBodySpineNotUnused x (LetSpineRhs spine _) (NeedBodyLet (Is p) _ rhs body _ _) zero =
    case needBodyUseLen body of
        SameLenCons _ _ tailUsage ->
            typedLetSpineNotUnused x spine rhs (spineScaledRightUsage x p tailUsage rhs zero)

{- | The body of a spent One cell cannot demand it again through this ready
spine, even after beta allocates an inner let. A demanded RHS in this
witness needs a live cell. Other erased contexts need their own typed witness.
-}
spentOneBodyNotDemanded ::
    LetBodySpine Zero body q ->
    NeedCtxReady q ->
    SpentOneBody sig g dom rhs body a d ->
    Void
spentOneBodyNotDemanded spine _ (SpentOneBody _ _ u) = needBodySpineNotUnused Zero spine u Refl

-- | A step under a let body can preserve a mixture of live and spent cells.
type NeedBodyStep :: Sig -> List Entry -> Expr -> Expr -> Ty -> UsageCtx -> Type
data NeedBodyStep sig g e e' a bound where
    NeedBodyStep ::
        HasType sig g e' a ->
        NeedBodyUse sig g e' a d ->
        SubCtx d bound ->
        NeedStep (eraseTerm e) (eraseTerm e') ->
        NeedBodyStep sig g e e' a bound

{- | Lift a typed body step under a live let. Its original typing and usage
premises supply an unchanged RHS and a bound for the head of the old body
budget. The target body must satisfy the let's index constraint.
-}
preserveNeedLetBody ::
    forall sig g mp dom rhs body body' r u db dr.
    foreach (pm :: Mult) ->
    HasKind sig g mp (KVal TMultiplicity) ->
    HasKind sig g dom KType ->
    HasType sig g rhs dom ->
    FreshTy Zero r ->
    MultOfTy (lenCtx g) mp pm ->
    TypedUsageOk sig g rhs dom dr ->
    SubUsage u (UMult pm) ->
    LetIndexOk mp body' ->
    NeedBodyStep sig (ETerm dom : g) body body' r (u : db) ->
    NeedBodyStep sig g (ELet mp dom rhs body) (ELet mp dom rhs body') (lowerTy r) (addCtx db (scaleCtx pm dr))
preserveNeedLetBody
    pm
    kmp
    kdom
    typedRhs
    fresh
    grade
    rhsUse
    oldBound
    index
    (NeedBodyStep typedBody bodyUse (SCCons _ old headBound tailBound) step) =
        case sameLenR (typedUsageLen rhsUse) of
            Is dr ->
                NeedBodyStep
                    (TyLet kmp kdom typedRhs typedBody fresh index)
                    (NeedBodyLet (Is pm) grade rhsUse bodyUse (subUsageTrans old headBound oldBound) (letIndexToTermVarOk grade index))
                    (subCtxAdd tailBound (subCtxRefl (scaleCtx pm dr)))
                    (NLetBody step)

{- | Lift a checked body step under a spent One cell. Its saved RHS
stays uncharged. A bot-free use bounded by zero must itself be zero.
-}
preserveNeedSpentLetBody ::
    HasKind sig g dom KType ->
    HasType sig g rhs dom ->
    RValue (eraseTerm rhs) ->
    FreshTy Zero r ->
    LetIndexOk TMultOne body' ->
    NeedBodyStep sig (ETerm dom : g) body body' r (UZero : db) ->
    NeedBodyStep sig g (ELet TMultOne dom rhs body) (ELet TMultOne dom rhs body') (lowerTy r) db
preserveNeedSpentLetBody kdom typedRhs value fresh index (NeedBodyStep typedBody bodyUse (SCCons _ _ bound tailBound) step) =
    case bound of
        SUZero ->
            let target = TyLet KMultOne kdom typedRhs typedBody fresh index
             in NeedBodyStep target (NeedBodySpent (SpentOneBody value target bodyUse)) tailBound (NLetBody step)
        SUBot -> case needBodyUseBF bodyUse of
            BFCCons _ impossible _ -> case impossible of {}

{- | Open a checked let, run a child step at its actual body type and usage,
and rebuild the original live or spent frame around that step.
-}
stepNeedLetBody ::
    forall mp rhs body' a d.
    foreach (sig :: Sig) (g :: List Entry) (dom :: Ty) (body :: Expr) ->
    HasType sig g (ELet mp dom rhs body) a ->
    NeedBodyUse sig g (ELet mp dom rhs body) a d ->
    LetIndexOk mp body' ->
    (forall r db. HasType sig (ETerm dom : g) body r -> NeedBodyUse sig (ETerm dom : g) body r db -> Maybe (NeedBodyStep sig (ETerm dom : g) body body' r db)) ->
    Maybe (NeedBodyStep sig g (ELet mp dom rhs body) (ELet mp dom rhs body') a d)
stepNeedLetBody sig g dom body (TyLet kmp kdom typedRhs typedBody fresh _) used index child = case used of
    NeedBodyLive (TUOLet (Is p) grade rhsUse bodyUse bound _) ->
        case matchNeedBodyType sig (ETerm dom : g) body (NeedBodyLive bodyUse) typedBody of
            Just Refl -> case child typedBody (NeedBodyLive bodyUse) of
                Just step -> Just (preserveNeedLetBody p kmp kdom typedRhs fresh grade rhsUse bound index step)
                Nothing -> Nothing
            Nothing -> Nothing
    NeedBodyLet (Is p) grade rhsUse bodyUse bound _ ->
        case matchNeedBodyType sig (ETerm dom : g) body bodyUse typedBody of
            Just Refl -> case child typedBody bodyUse of
                Just step -> Just (preserveNeedLetBody p kmp kdom typedRhs fresh grade rhsUse bound index step)
                Nothing -> Nothing
            Nothing -> Nothing
    NeedBodySpent (SpentOneBody value _ bodyUse) ->
        case matchNeedBodyType sig (ETerm dom : g) body bodyUse typedBody of
            Just Refl -> case child typedBody bodyUse of
                Just step -> Just (preserveNeedSpentLetBody kdom typedRhs value fresh index step)
                Nothing -> Nothing
            Nothing -> Nothing

-- | Allocate an ordinary beta argument from the current typed body state.
stepNeedBeta ::
    HasKind sig g dom KType ->
    HasType sig g (EApp (ELam mode mp dom b) arg) a ->
    NeedBodyUse sig g (EApp (ELam mode mp dom b) arg) a d ->
    LetIndexOk mp b ->
    NeedBodyStep sig g (EApp (ELam mode mp dom b) arg) (ELet mp dom arg b) a d
stepNeedBeta kdom typing (NeedBodyLive used) index = case preserveNeedBeta kdom typing used index of
    (typing', usage', edge) -> case sameLenR (typedUsageLen usage') of
        Is usage -> NeedBodyStep typing' (NeedBodyLive usage') (subCtxRefl usage) edge

-- | Dereference a live let with literal One or Many grade.
stepNeedDeref ::
    forall a d mp.
    foreach (sig :: Sig) (g :: List Entry) (dom :: Ty) (value :: Expr) (body :: Expr) (q :: NeedCtx) ->
    NeedAppSpine body q ->
    NeedCtxReady q ->
    RValue (eraseTerm value) ->
    HasType sig g (ELet mp dom value body) a ->
    NeedBodyUse sig g (ELet mp dom value body) a d ->
    Maybe (NeedBodyStep sig g (ELet mp dom value body) (ELet mp dom value (replaceNeedHead body (shiftE Zero value))) a d)
stepNeedDeref sig g dom value body q spine ready evaluated typing (NeedBodyLive (TUOLet _ MOOne valueUse bodyUse _ _)) =
    case (checkLambdaUsage True valueUse, checkLambdaUsage True bodyUse, typedUsageLen bodyUse, scaleOneBudget (typedUsageLen valueUse)) of
        (Just ordinaryValue, Just ordinaryBody, SameLenCons _ (UMult MOne) _, Refl) ->
            case preserveNeedSpineDeref sig g dom value body q spine ready typing ordinaryValue ordinaryBody evaluated of
                (original, SpentOneLet saved target used, edge) ->
                    case sameLenR (typedUsageLen original) of
                        Is usage ->
                            Just
                                ( NeedBodyStep
                                    target
                                    (NeedBodySpent (SpentOneBody saved target (NeedBodyLive (lambdaTypedUsage (ETerm dom : g) (replaceNeedHead body (shiftE Zero value)) used))))
                                    (subCtxRefl usage)
                                    edge
                                )
        _ -> Nothing
stepNeedDeref sig g dom value body q spine ready evaluated typing (NeedBodyLive (TUOLet _ MOMany valueUse bodyUse _ _)) =
    case (checkLambdaUsage True valueUse, checkLambdaUsage True bodyUse) of
        (Just ordinaryValue, Just ordinaryBody) ->
            case preserveManyNeedSpineDeref sig g dom value body q spine ready typing ordinaryValue ordinaryBody evaluated of
                (_, (target, used, bound), edge) -> Just (NeedBodyStep target (NeedBodyLive used) bound edge)
        _ -> Nothing
stepNeedDeref _ _ _ _ _ _ _ _ _ _ _ = Nothing

{- | Force the actual RHS of a live let at a ready ordinary demand spine.
The supplied RHS step checks its target against the budget of the existing
RHS usage derivation. The body and its demand remain unchanged.
-}
preserveNeedSpineForce ::
    forall a delta.
    foreach (sig :: Sig) (g :: List Entry) (mp :: Ty) (dom :: Ty) (rhs :: Expr) (rhs' :: Expr) (body :: Expr) (q :: NeedCtx) ->
    NeedAppSpine body q ->
    NeedCtxReady q ->
    HasType sig g (ELet mp dom rhs body) a ->
    TypedUsageOk sig g (ELet mp dom rhs body) a delta ->
    (forall d. TypedUsageOk sig g rhs dom d -> LiveNeedStep sig g rhs rhs' dom d) ->
    LiveNeedStep sig g (ELet mp dom rhs body) (ELet mp dom rhs' body) a delta
preserveNeedSpineForce
    _
    _
    _
    _
    _
    _
    body
    q
    spine
    ready
    (TyLet kmp kdom _ typedBody fresh index)
    (TUOLet (Is p) grade rhsUse bodyUse binderUse checkedIndex)
    rhsStep =
        case (needSpineErases body (EVar Zero) spine, typedUsageLen bodyUse, rhsStep rhsUse) of
            ((Refl, Refl, _), SameLenCons _ _ lenB, LiveNeedStep targetTyping targetUse sub step) ->
                case sameLenR lenB of
                    Is db ->
                        LiveNeedStep
                            (TyLet kmp kdom targetTyping typedBody fresh index)
                            (TUOLet (Is p) grade targetUse bodyUse binderUse checkedIndex)
                            (subCtxAdd (subCtxRefl db) (subCtxScaleBF p p (typedUsageBF targetUse) SMRefl sub))
                            (NForce (Is q) ready step)

{- Note [Grades of floated lets]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The floated binder uses the product of the original grades. MultOfTy
represents a multiplication node with MMul. Simplify a literal One or
Many before building the product witness, as mMul does. Both right
literal tests come first so the two literal-inner entry points keep
their result types when the outer grade is abstract.

Inserting a binder at zero shifts each free grade variable and increases
the context length by one. Its level and the usage budget stay fixed.
The old inner index proof supplies freshness for the floated body. A
syntactically Many result uses LetIndexMany.
-}

-- | Compute the syntax that corresponds to the ordered usage product.
floatedLetGrade :: Ty -> Ty -> Ty
floatedLetGrade p TMultOne = p
floatedLetGrade _ TMultMany = TMultMany
floatedLetGrade TMultOne q = q
floatedLetGrade TMultMany _ = TMultMany
floatedLetGrade p q = TMultMul p q

-- | Weaken a grade past a fresh entry at zero and preserve every level.
weakenGrade :: MultOfTy n mp p -> MultOfTy (Succ n) (shiftTy Zero mp) p
weakenGrade MOOne = MOOne
weakenGrade MOMany = MOMany
weakenGrade MOVar = MOVar
weakenGrade (MOMul p q) = MOMul (weakenGrade p) (weakenGrade q)

-- | Derive the kinding and reflection witnesses for the simplified product.
liftLetProduct ::
    HasKind sig g mp (KVal TMultiplicity) ->
    HasKind sig g mq (KVal TMultiplicity) ->
    MultOfTy (lenCtx g) mp p ->
    MultOfTy (lenCtx g) mq q ->
    Tuple3
        (HasKind sig g (floatedLetGrade mp mq) (KVal TMultiplicity))
        (MultOfTy (lenCtx g) (floatedLetGrade mp mq) (mMul p q))
        (uScale p (UMult q) :~: UMult (mMul p q))
liftLetProduct _ _ MOOne MOOne = (KMultOne, MOOne, Refl)
liftLetProduct _ _ MOOne MOMany = (KMultMany, MOMany, Refl)
liftLetProduct _ kq MOOne q@MOVar = (kq, q, Refl)
liftLetProduct _ kq MOOne q@MOMul{} = (kq, q, Refl)
liftLetProduct _ _ MOMany MOOne = (KMultMany, MOMany, Refl)
liftLetProduct _ _ MOMany MOMany = (KMultMany, MOMany, Refl)
liftLetProduct _ _ MOMany MOVar = (KMultMany, MOMany, Refl)
liftLetProduct _ _ MOMany MOMul{} = (KMultMany, MOMany, Refl)
liftLetProduct kp _ p@MOVar MOOne = (kp, p, Refl)
liftLetProduct _ _ MOVar MOMany = (KMultMany, MOMany, Refl)
liftLetProduct kp kq p@MOVar q@MOVar = (KMultMul kp kq, MOMul p q, Refl)
liftLetProduct kp kq p@MOVar q@MOMul{} = (KMultMul kp kq, MOMul p q, Refl)
liftLetProduct kp _ p@MOMul{} MOOne = (kp, p, Refl)
liftLetProduct _ _ MOMul{} MOMany = (KMultMany, MOMany, Refl)
liftLetProduct kp kq p@MOMul{} q@MOVar = (KMultMul kp kq, MOMul p q, Refl)
liftLetProduct kp kq p@MOMul{} q@MOMul{} = (KMultMul kp kq, MOMul p q, Refl)

-- | Transport the inner index witness to the floated binder.
liftLetIndex ::
    forall mq rhs n m.
    foreach (mp :: Ty) (dom :: Ty) (body :: Expr) ->
    LetIndexOk mq rhs ->
    MultOfTy n (floatedLetGrade mp mq) m ->
    LetIndexOk (floatedLetGrade mp mq) (ELet (shiftTy Zero mp) (shiftTy Zero dom) rhs (shiftE (Succ Zero) body))
liftLetIndex _ _ _ LetIndexMany _ = LetIndexMany
liftLetIndex _ _ _ _ MOMany = LetIndexMany
liftLetIndex mp dom body (LetIndexFresh rhsIndex) _ =
    LetIndexFresh
        (TULet (freshShiftedTy Zero mp) (freshShiftedTy Zero dom) rhsIndex (freshToTypeUnusedE (freshShiftedE (Succ Zero) body)))

-- | Establish the new grades and the index premise at the floated binder.
liftLetGrades ::
    forall sig g mq p q rhs.
    foreach (mp :: Ty) (dom :: Ty) (body :: Expr) ->
    HasKind sig g mp (KVal TMultiplicity) ->
    HasKind sig g mq (KVal TMultiplicity) ->
    MultOfTy (lenCtx g) mp p ->
    MultOfTy (lenCtx g) mq q ->
    LetIndexOk mq rhs ->
    Tuple5
        (HasKind sig g (floatedLetGrade mp mq) (KVal TMultiplicity))
        (MultOfTy (lenCtx g) (floatedLetGrade mp mq) (mMul p q))
        (MultOfTy (Succ (lenCtx g)) (shiftTy Zero mp) p)
        (LetIndexOk (floatedLetGrade mp mq) (ELet (shiftTy Zero mp) (shiftTy Zero dom) rhs (shiftE (Succ Zero) body)))
        (uScale p (UMult q) :~: UMult (mMul p q))
liftLetGrades mp dom body kmp kmq p q index =
    case liftLetProduct kmp kmq p q of
        (kind, grade, productUsage) ->
            (kind, grade, weakenGrade p, liftLetIndex mp dom body index grade, productUsage)

-- | Moving the inner RHS redistributes its original scaled charge.
liftLetBudget ::
    foreach (p :: Mult) (q :: Mult) ->
    SameLen g db ->
    SameLen g dv ->
    SameLen g dx ->
    BotFreeCtx dv ->
    BotFreeCtx dx ->
    SubCtx
        (addCtx (addCtx db (scaleCtx p dv)) (scaleCtx (mMul p q) dx))
        (addCtx db (scaleCtx p (addCtx dv (scaleCtx q dx))))
liftLetBudget p q lenB lenV lenX bfV bfX =
    case (sameLenR lenB, sameLenR lenV) of
        (Is db, Is dv) ->
            let scaledV = scaleCtxLen p lenV
                scaledX = scaleCtxLen (mMul p q) lenX
                dist = subCtxScaleAddDistRev p (sameLenTrans (sameLenSym lenV) (scaleCtxLen q lenX)) bfV (scaleCtxBF q bfX)
             in case addCtxAssoc (sameLenTrans (sameLenSym lenB) scaledV) (sameLenTrans (sameLenSym scaledV) scaledX) of
                    Refl ->
                        subCtxAdd
                            (subCtxRefl db)
                            (subCtxTrans (subCtxAdd (subCtxRefl (scaleCtx p dv)) (subCtxScaleUMulAssocBF p q bfX)) dist)

-- | Float an inner One let. Its binder inherits the outer grade.
preserveNeedLiftInnerOne ::
    forall a delta.
    foreach (sig :: Sig) (g :: List Entry) (mp :: Ty) (dom :: Ty) (argTy :: Ty) (arg :: Expr) (value :: Expr) (body :: Expr) ->
    HasType sig g (ELet mp dom (ELet TMultOne argTy arg value) body) a ->
    TypedUsageOk sig g (ELet mp dom (ELet TMultOne argTy arg value) body) a delta ->
    Maybe
        ( LiveNeedStep
            sig
            g
            (ELet mp dom (ELet TMultOne argTy arg value) body)
            (ELet mp argTy arg (ELet (shiftTy Zero mp) (shiftTy Zero dom) value (shiftE (Succ Zero) body)))
            a
            delta
        )
preserveNeedLiftInnerOne sig g mp dom argTy arg value body =
    preserveNeedLift sig g mp TMultOne dom argTy arg value body

-- | Float an inner Many let. Its binder stays Many.
preserveNeedLiftInnerMany ::
    forall a delta.
    foreach (sig :: Sig) (g :: List Entry) (mp :: Ty) (dom :: Ty) (argTy :: Ty) (arg :: Expr) (value :: Expr) (body :: Expr) ->
    HasType sig g (ELet mp dom (ELet TMultMany argTy arg value) body) a ->
    TypedUsageOk sig g (ELet mp dom (ELet TMultMany argTy arg value) body) a delta ->
    Maybe
        ( LiveNeedStep
            sig
            g
            (ELet mp dom (ELet TMultMany argTy arg value) body)
            (ELet TMultMany argTy arg (ELet (shiftTy Zero mp) (shiftTy Zero dom) value (shiftE (Succ Zero) body)))
            a
            delta
        )
preserveNeedLiftInnerMany sig g mp dom argTy arg value body =
    preserveNeedLift sig g mp TMultMany dom argTy arg value body

{- | Float a live nested let with reflected grades and ordinary usage for
both bodies. Weakening inserts a zero usage at depth one.
-}
preserveNeedLift ::
    forall a delta.
    foreach (sig :: Sig) (g :: List Entry) (mp :: Ty) (mq :: Ty) (dom :: Ty) (argTy :: Ty) (arg :: Expr) (value :: Expr) (body :: Expr) ->
    HasType sig g (ELet mp dom (ELet mq argTy arg value) body) a ->
    TypedUsageOk sig g (ELet mp dom (ELet mq argTy arg value) body) a delta ->
    Maybe
        ( LiveNeedStep
            sig
            g
            (ELet mp dom (ELet mq argTy arg value) body)
            (ELet (floatedLetGrade mp mq) argTy arg (ELet (shiftTy Zero mp) (shiftTy Zero dom) value (shiftE (Succ Zero) body)))
            a
            delta
        )
preserveNeedLift
    sig
    g
    mp
    _
    dom
    argTy
    _
    value
    body
    (TyLet kmp kdom (TyLet kmq karg typedArg typedValue innerFresh innerIndex) typedBody outerFresh outerIndex)
    (TUOLet (Is p) grade (TUOLet (Is q) innerGrade argUse valueUse innerBound _) bodyUse outerBound _) =
        case (liftLetGrades @sig @g mp dom body kmp kmq grade innerGrade innerIndex, checkLambdaUsage True bodyUse, checkLambdaUsage True valueUse) of
            ((floatedKind, floatedGrade, shiftedGrade, floatedIndex, productGrade), Just ordinaryBody, Just ordinaryValue) ->
                case (typeOfD sig (ETerm argTy : g) value typedValue, typeOfD sig (ETerm dom : g) body typedBody) of
                    (Is innerType, Is resultType) ->
                        case ( lambdaTypeMatches sig (ETerm dom : g) body ordinaryBody typedBody
                             , lambdaTypeMatches sig (ETerm argTy : g) value ordinaryValue typedValue
                             , lowerFresh innerType innerFresh
                             , shiftTyLower Zero resultType
                             , substShiftTy Zero (coerRepl (CoRefl TMatchability)) (lowerTy resultType)
                             , eraseShift (Succ Zero) body
                             , productGrade
                             ) of
                            (Just Refl, Just Refl, Refl, Refl, Refl, Refl, Refl) ->
                                let shifted = tyWk @(ETerm argTy) sig (Succ Zero) (ETerm dom : g) body (InsS InsZ) typedBody
                                    shiftedUse = weakenLambda (Succ Zero) (ETerm dom : g) (ETerm (shiftTy Zero dom) : ETerm argTy : g) body (InsS InsZ) ordinaryBody
                                    shiftedIndex = letIndexShift Zero mp body outerIndex
                                 in case (typedUsageLen bodyUse, typedUsageLen valueUse, typedUsageBF valueUse) of
                                        (SameLenCons _ _ lenB, SameLenCons _ headV lenV, BFCCons _ bfHead bfV) ->
                                            case uAddZeroL (uScale p headV) of
                                                Refl ->
                                                    Just
                                                        ( LiveNeedStep
                                                            ( TyLet
                                                                floatedKind
                                                                karg
                                                                typedArg
                                                                ( TyLet
                                                                    (kindWk @(ETerm argTy) sig Zero g mp InsZ kmp)
                                                                    (kindWk @(ETerm argTy) sig Zero g dom InsZ kdom)
                                                                    typedValue
                                                                    shifted
                                                                    (freshShiftTy (Succ Zero) outerFresh)
                                                                    shiftedIndex
                                                                )
                                                                (freshShiftedTy Zero (lowerTy resultType))
                                                                floatedIndex
                                                            )
                                                            ( TUOLet
                                                                (Is (mMul p q))
                                                                floatedGrade
                                                                argUse
                                                                (TUOLet (Is p) shiftedGrade valueUse (lambdaTypedUsage (ETerm (shiftTy Zero dom) : ETerm argTy : g) (shiftE (Succ Zero) body) shiftedUse) outerBound (letIndexToTermVarOk shiftedGrade shiftedIndex))
                                                                (subUsageScaleBF p p headV (UMult q) bfHead SMRefl innerBound)
                                                                (letIndexToTermVarOk floatedGrade floatedIndex)
                                                            )
                                                            (liftLetBudget p q lenB lenV (typedUsageLen argUse) bfV (typedUsageBF argUse))
                                                            NLiftLet
                                                        )
                            _ -> Nothing
            _ -> Nothing

-- | A demanded variable at the head of an ordinary spine has nonzero usage.
needSpineUsesHead ::
    foreach (g :: List Entry) (arrow :: Ty) (body :: Expr) ->
    NeedAppSpine source q ->
    LambdaUsage True (ETerm arrow : g) body r (u : db) ->
    eraseTerm body :~: fillNeedCtx q (RVar Zero) ->
    u :~: UZero ->
    Void
needSpineUsesHead _ _ (EVar _) NeedSpineHole (LUVar _) same zero = case same of
    Refl -> case zero of {}
needSpineUsesHead _ _ (ELam _ _ _ _) NeedSpineHole _ same _ = case same of {}
needSpineUsesHead _ _ (EApp _ _) NeedSpineHole _ same _ = case same of {}
needSpineUsesHead _ _ (EVar _) (NeedSpineApp _) _ same _ = case same of {}
needSpineUsesHead _ _ (ELam _ _ _ _) (NeedSpineApp _) _ same _ = case same of {}
needSpineUsesHead g arrow (EApp f operand) (NeedSpineApp inner) (LUApp p _ fn arg) same zero =
    let usedF = lambdaTypedUsage (ETerm arrow : g) f fn
        usedA = lambdaTypedUsage (ETerm arrow : g) operand arg
     in case same of
            Refl -> case (typedUsageLen usedF, typedUsageBF usedF, typedUsageLen usedA, typedUsageBF usedA) of
                (SameLenCons _ _ _, BFCCons _ bfF _, SameLenCons _ _ _, BFCCons _ bfA _) ->
                    needSpineUsesHead g arrow f inner fn Refl (zeroAppHead bfF (botFreeScale p bfA) zero)

-- | Move the RHS charge from the copied function to the end of the spine budget.
moveSpineCharge ::
    SameLen f d ->
    SameLen d a ->
    addCtx (addCtx f d) a :~: addCtx (addCtx f a) d
moveSpineCharge fd da = case addCtxAssoc fd da of
    Refl -> case addCtxAssoc (sameLenTrans fd da) (sameLenSym da) of
        Refl -> case addCtxComm da of Refl -> Refl

-- | Replacing a demanded head removes one binder use and charges its value once.
type SpineReplacement :: Sig -> List Entry -> Expr -> Ty -> Usage -> UsageCtx -> Type
data SpineReplacement sig g body r old d where
    SpineReplacement ::
        foreach (new :: Usage) ->
        HasType sig g body r ->
        LambdaUsage True g body r (new : d) ->
        old :~: uAdd (UMult MOne) new ->
        SpineReplacement sig g body r old d

-- | An application spine over the head variable uniquely determines its type.
spineLambdaTypeMatches ::
    NeedAppSpine body q ->
    LambdaUsage True (ETerm arrow : g) body r1 d ->
    HasType sig (ETerm arrow : g) body r2 ->
    r1 :~: r2
spineLambdaTypeMatches NeedSpineHole (LUVar EHere) (TyVar EHere) = Refl
spineLambdaTypeMatches NeedSpineHole (LUVar EHere) (TyVarR l) = case lookupEntryUnique EHere l of {}
spineLambdaTypeMatches NeedSpineHole (LUVar EHere) (TyVarTR l) = case lookupEntryUnique EHere l of {}
spineLambdaTypeMatches (NeedSpineApp inner) (LUApp _ _ usesF _) (TyApp typedF _) =
    case spineLambdaTypeMatches inner usesF typedF of Refl -> Refl
spineLambdaTypeMatches (NeedSpineApp inner) (LUApp _ _ usesF _) (TyAppR typedF _) =
    case spineLambdaTypeMatches inner usesF typedF of {}

-- | Rebuild the application without changing any operand or its usage.
replaceTypedSpineHead ::
    forall r u db dv q.
    foreach (sig :: Sig) (g :: List Entry) (arrow :: Ty) (body :: Expr) (value :: Expr) ->
    NeedAppSpine body q ->
    HasType sig (ETerm arrow : g) body r ->
    LambdaUsage True (ETerm arrow : g) body r (u : db) ->
    HasType sig (ETerm arrow : g) value (shiftTy Zero arrow) ->
    LambdaUsage True (ETerm arrow : g) value (shiftTy Zero arrow) (UZero : dv) ->
    SameLen g dv ->
    SpineReplacement sig (ETerm arrow : g) (replaceNeedHead body value) r u (addCtx db dv)
replaceTypedSpineHead _ _ _ (EVar Zero) _ NeedSpineHole _ (LUVar EHere) valueType valueUses lenV =
    case addCtxZeroL lenV of Refl -> SpineReplacement UZero valueType valueUses Refl
replaceTypedSpineHead sig g arrow (EApp f operand) value (NeedSpineApp inner) (TyApp typedF typedA) (LUApp p grade usesF usesA) valueType valueUses lenV =
    case spineLambdaTypeMatches inner usesF typedF of
        Refl ->
            let usedF = lambdaTypedUsage (ETerm arrow : g) f usesF
                usedA = lambdaTypedUsage (ETerm arrow : g) operand usesA
             in case (typedUsageLen usedF, typedUsageLen usedA) of
                    (SameLenCons _ _ lenF, SameLenCons _ headA lenA) ->
                        case replaceTypedSpineHead sig g arrow f value inner typedF usesF valueType valueUses lenV of
                            SpineReplacement new newType newUses Refl ->
                                case (uAddAssoc (UMult MOne) new (uScale p headA), moveSpineCharge (sameLenTrans (sameLenSym lenF) lenV) (sameLenTrans (sameLenSym lenV) (scaleCtxLen p lenA))) of
                                    (Refl, Refl) -> SpineReplacement (uAdd new (uScale p headA)) (TyApp newType typedA) (LUApp p grade newUses usesA) Refl
replaceTypedSpineHead _ _ _ (EApp _ _) _ (NeedSpineApp inner) (TyAppR typedF _) (LUApp _ _ usesF _) _ _ _ =
    case spineLambdaTypeMatches inner usesF typedF of {}

-- | An index-fresh spine stays index-fresh after copying a shifted value.
replaceSpineHeadIndex ::
    foreach (body :: Expr) (value :: Expr) ->
    NeedAppSpine body q ->
    TypeUnusedE Zero body ->
    TypeUnusedE Zero value ->
    TypeUnusedE Zero (replaceNeedHead body value)
replaceSpineHeadIndex (EVar Zero) _ NeedSpineHole _ valueIndex = valueIndex
replaceSpineHeadIndex (EApp f _) value (NeedSpineApp inner) (TUApp indexF indexA) valueIndex =
    TUApp (replaceSpineHeadIndex f value inner indexF valueIndex) indexA

-- | The One budget leaves zero after paying for the replaced occurrence.
oneSpineLeavesZero :: BotFree u -> UMult MOne :~: uAdd (UMult MOne) u -> u :~: UZero
oneSpineLeavesZero BFZero _ = Refl
oneSpineLeavesZero (BFMult _) same = case same of {}

-- | Dereference the function through an ordinary application spine.
preserveNeedSpineDeref ::
    forall a r dv db.
    foreach (sig :: Sig) (g :: List Entry) (arrow :: Ty) (value :: Expr) (body :: Expr) (q :: NeedCtx) ->
    NeedAppSpine body q ->
    NeedCtxReady q ->
    HasType sig g (ELet TMultOne arrow value body) a ->
    LambdaUsage True g value arrow dv ->
    LambdaUsage True (ETerm arrow : g) body r (UMult MOne : db) ->
    RValue (eraseTerm value) ->
    Tuple3
        (TypedUsageOk sig g (ELet TMultOne arrow value body) a (addCtx db dv))
        (SpentOneLet sig g arrow value (replaceNeedHead body (shiftE Zero value)) a (addCtx db dv))
        (NeedStep (eraseTerm (ELet TMultOne arrow value body)) (eraseTerm (ELet TMultOne arrow value (replaceNeedHead body (shiftE Zero value)))))
preserveNeedSpineDeref sig g arrow value body q spine ready (TyLet kmp kdom typedValue typedBody fresh (sourceIndex@(LetIndexFresh bodyIndex))) valueUses bodyUses evaluated =
    case spineLambdaTypeMatches spine bodyUses typedBody of
        Refl ->
            let usedValue :: TypedUsageOk sig g value arrow dv
                usedValue = lambdaTypedUsage g value valueUses
                lenV = typedUsageLen usedValue
                typedCopy :: HasType sig (ETerm arrow : g) (shiftE Zero value) (shiftTy Zero arrow)
                typedCopy = tyWk sig Zero g value InsZ typedValue
                usedCopy = weakenLambda Zero g (ETerm arrow : g) value InsZ valueUses
                copyIndex = freshToTypeUnusedE (freshShiftedE Zero value)
             in case (scaleOneBudget lenV, needSpineErases body (shiftE Zero value) spine, eraseShift Zero value) of
                    (Refl, (Refl, Refl, Refl), Refl) ->
                        case replaceTypedSpineHead sig g arrow body (shiftE Zero value) spine typedBody bodyUses typedCopy usedCopy lenV of
                            SpineReplacement _ typedBody' usesBody' binderUse ->
                                case typedUsageBF (lambdaTypedUsage (ETerm arrow : g) (replaceNeedHead body (shiftE Zero value)) usesBody') of
                                    BFCCons _ remaining _ -> case oneSpineLeavesZero remaining binderUse of
                                        Refl ->
                                            let live = TUOLet (Is MOne) MOOne usedValue (lambdaTypedUsage (ETerm arrow : g) body bodyUses) (SUMult SMRefl) (letIndexToTermVarOk MOOne sourceIndex)
                                                bodyIndex' = replaceSpineHeadIndex body (shiftE Zero value) spine bodyIndex copyIndex
                                                target = TyLet kmp kdom typedValue typedBody' fresh (LetIndexFresh bodyIndex')
                                             in (live, SpentOneLet evaluated target usesBody', NDeref (Is q) evaluated ready)

-- | The extra copy fits under the Many charge already allotted to the value.
manySpineBudget ::
    SameLen g db ->
    SameLen g dv ->
    SubCtx (addCtx (addCtx db dv) (scaleCtx MMany dv)) (addCtx db (scaleCtx MMany dv))
manySpineBudget lenB lenV =
    case (sameLenR lenB, sameLenR lenV) of
        (Is db, Is dv) ->
            let bv = sameLenTrans (sameLenSym lenB) lenV
                vs = sameLenTrans (sameLenSym lenV) (scaleCtxLen MMany lenV)
             in case moveSpineCharge bv vs of
                    Refl -> case addCtxAssoc (sameLenTrans bv vs) (sameLenSym vs) of
                        Refl -> subCtxAdd (subCtxRefl db) (subCtxAddManyAbsorb MMany dv SMRefl)

{- | Copy the evaluated head of a Many let. Keep the let live and bound the
target's free usage by the source budget.
-}
preserveManyNeedSpineDeref ::
    forall a r u dv db.
    foreach (sig :: Sig) (g :: List Entry) (arrow :: Ty) (value :: Expr) (body :: Expr) (q :: NeedCtx) ->
    NeedAppSpine body q ->
    NeedCtxReady q ->
    HasType sig g (ELet TMultMany arrow value body) a ->
    LambdaUsage True g value arrow dv ->
    LambdaUsage True (ETerm arrow : g) body r (u : db) ->
    RValue (eraseTerm value) ->
    Tuple3
        (TypedUsageOk sig g (ELet TMultMany arrow value body) a (addCtx db (scaleCtx MMany dv)))
        ( Tuple3
            (HasType sig g (ELet TMultMany arrow value (replaceNeedHead body (shiftE Zero value))) a)
            (TypedUsageOk sig g (ELet TMultMany arrow value (replaceNeedHead body (shiftE Zero value))) a (addCtx (addCtx db dv) (scaleCtx MMany dv)))
            (SubCtx (addCtx (addCtx db dv) (scaleCtx MMany dv)) (addCtx db (scaleCtx MMany dv)))
        )
        (NeedStep (eraseTerm (ELet TMultMany arrow value body)) (eraseTerm (ELet TMultMany arrow value (replaceNeedHead body (shiftE Zero value)))))
preserveManyNeedSpineDeref sig g arrow value body q spine ready (TyLet KMultMany kdom typedValue typedBody fresh sourceIndex) valueUses bodyUses evaluated =
    case spineLambdaTypeMatches spine bodyUses typedBody of
        Refl ->
            let usedValue :: TypedUsageOk sig g value arrow dv
                usedValue = lambdaTypedUsage g value valueUses
                lenV = typedUsageLen usedValue
                usedBody :: TypedUsageOk sig (ETerm arrow : g) body r (u : db)
                usedBody = lambdaTypedUsage (ETerm arrow : g) body bodyUses
                typedCopy :: HasType sig (ETerm arrow : g) (shiftE Zero value) (shiftTy Zero arrow)
                typedCopy = tyWk sig Zero g value InsZ typedValue
                usedCopy = weakenLambda Zero g (ETerm arrow : g) value InsZ valueUses
             in case (typedUsageLen usedBody, needSpineErases body (shiftE Zero value) spine, eraseShift Zero value) of
                    (SameLenCons _ old lenB, (Refl, Refl, Refl), Refl) ->
                        case replaceTypedSpineHead sig g arrow body (shiftE Zero value) spine typedBody bodyUses typedCopy usedCopy lenV of
                            SpineReplacement new typedBody' usesBody' _ ->
                                ( TUOLet (Is MMany) MOMany usedValue usedBody (subUsageMany old) (letIndexToTermVarOk MOMany sourceIndex)
                                ,
                                    ( TyLet KMultMany kdom typedValue typedBody' fresh LetIndexMany
                                    , TUOLet (Is MMany) MOMany usedValue (lambdaTypedUsage (ETerm arrow : g) (replaceNeedHead body (shiftE Zero value)) usesBody') (subUsageMany new) (letIndexToTermVarOk MOMany LetIndexMany)
                                    , manySpineBudget lenB lenV
                                    )
                                , NDeref (Is q) evaluated ready
                                )

-- | At a ready application spine the zero-use spent binder cannot be demanded.
spentOneLetNotSpineDemanded ::
    foreach (g :: List Entry) (arrow :: Ty) (body :: Expr) ->
    NeedAppSpine source q ->
    NeedCtxReady q ->
    SpentOneLet sig g arrow value body a delta ->
    eraseTerm body :~: fillNeedCtx q (RVar (ctxDepth q)) ->
    Void
spentOneLetNotSpineDemanded g arrow body spine _ (SpentOneLet _ _ used) same =
    case needSpineDepth spine of Refl -> needSpineUsesHead g arrow body spine used same Refl

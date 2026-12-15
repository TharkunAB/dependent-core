{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Runtime and derivation-forcing tests for Slice 9f graded linearity
("DHCore.Dep.Linear").
-}
module DepLinear (linearTests) where

import DHCore.Arith (Neq (NeqLt), ltZeroSucc)
import DHCore.Dep.AppendixC.Scoping (kindTyScopedU)
import DHCore.Dep.Check (CheckRoles (NoRoles), Checked (..), Stepped (..), checkClosed, stepOf, stepOfIn, synth)
import DHCore.Dep.Eq (eqE, eqTy)
import DHCore.Dep.EraseThm.CallByNeed (Answer (..), LiftField (..), NeedCanStep (..), NeedCtx (..), NeedCtxReady (..), NeedSoundResult (..), NeedStep (..), fillNeedCtx, flatten (..), needProgress, needSound, needStepTarget)
import DHCore.Dep.EraseThm.Runtime (RTerm (..))
import DHCore.Dep.EraseThm.Runtime qualified as Runtime
import DHCore.Dep.EraseThm.Step (Absurd, RStep (RSBeta, RSIntAddLeft, RSIntAddValues), RValue (..), eraseTerm (..))
import DHCore.Dep.Fresh (FreshTy (..), LetIndexOk (..), TypeUnusedE (TUApp, TUCase, TUCaseMatch, TULet, TUTApp, TUVar), freshShiftedE, freshShiftedEs, freshShiftedTy, freshToTypeUnusedE, freshToTypeUnusedEs, letIndexDec)
import DHCore.Dep.Linear
import DHCore.Dep.Linear.Bridge (
    CheckedClosedLinear (..),
    checkLinearClosed,
    multToTy,
    tyToMult,
    tyToMultMultToTy,
 )
import DHCore.Dep.Linear.LambdaBeta (LambdaBetaResult (..), LambdaChain (..), checkLambdaChain, lambdaTypedUsage, preserveLambdaBeta)
import DHCore.Dep.Linear.LambdaStep (LambdaChainResult (..), LambdaStepResult (..), preserveLambdaChainStep, preserveLambdaChainSteps, preserveLambdaStep, preserveLambdaSteps)
import DHCore.Dep.Linear.Tier (LambdaMultiplicity (..), LambdaUsage (..), OneLambda, checkLambdaUsage)
import DHCore.Dep.Linear.TypedNeed (CheckedMultAppTree (..), CheckedMultBeta (CheckedMultBeta), ErasedBetaForm (..), LetBodySpine (..), LitArmForms (..), LitBranchForm (..), LiveLet (..), LiveNeedStep (..), MultAppTree (..), MultLitArms (..), MultOrdArms (..), MultRetainedArms (..), MultSlots (..), NeedAppSpine (..), NeedBodyStep (..), NeedBodyUse (..), NeedSlotFloat (..), NeedSlotStep (..), SpentOneBody (..), SpentOneLet (..), checkMultAppTree, checkNeedMultBeta, letBodySpineErases, matchNeedBodyType, multTreeUsage, preserveCheckedNeedMultBeta, preserveManyNeedSpineDeref, preserveNeedAppHeadDeref, preserveNeedAppLeft, preserveNeedBeta, preserveNeedCaseField, preserveNeedCaseFields, preserveNeedCaseLit, preserveNeedCaseLitScrut, preserveNeedCaseMatchM, preserveNeedCaseMatchScrut, preserveNeedCaseMatchU, preserveNeedCaseNullary, preserveNeedCaseRFields, preserveNeedCaseRNullary, preserveNeedCaseRScrut, preserveNeedCaseScrut, preserveNeedCaseSlots, preserveNeedCaseSoloScrut, preserveNeedCaseSoloValue, preserveNeedCoApp, preserveNeedCoAppBeta, preserveNeedCoAppR, preserveNeedCoAppRBeta, preserveNeedConField, preserveNeedFix, preserveNeedHeadDeref, preserveNeedIntAddLeft, preserveNeedIntAddRight, preserveNeedIntAddValues, preserveNeedLift, preserveNeedLiftApp, preserveNeedLiftCase, preserveNeedLiftCaseLit, preserveNeedLiftCaseMatch, preserveNeedLiftCaseR, preserveNeedLiftCoApp, preserveNeedLiftCoAppR, preserveNeedLiftConField, preserveNeedLiftInnerMany, preserveNeedLiftInnerOne, preserveNeedLiftIntAddLeft, preserveNeedLiftIntAddRight, preserveNeedLiftSizeOrdApp, preserveNeedLiftTApp, preserveNeedMultArrowBeta, preserveNeedMultTreeBeta, preserveNeedRetainedAppLeft, preserveNeedSizeOrdApp, preserveNeedSizeOrdAppBeta, preserveNeedSpentLetBody, preserveNeedSpineDeref, preserveNeedSpineForce, preserveNeedTApp, preserveNeedTAppBeta, preserveSpentNeedBodyBeta, recoverCheckedMultAppTree, recoverMultAppTree, replaceNeedHead (..), spentOneBodyNotDemanded, stepNeedBeta, stepNeedDeref, stepNeedLetBody)
import DHCore.Dep.Linear.TypedNeedAuto (
    ClosedProgressStep (..),
    NeedAutoResult (..),
    answerNoRStep,
    closedDeepFocusAbsurd,
    evalClosedMultAppTree,
    stepClosedFromProgress,
 )
import DHCore.Dep.Linear.TypedNeedPreserve (
    NeedDeepFocus (..),
    NeedEvalState (..),
    NeedEvalStep (..),
    NeedEvalUse (..),
    TypedNeedStep (..),
    TypedNeedTrace (..),
    bodyToEvalStep,
    evalTypedNeedStep,
    preserveManyNeedDeepDeref,
    preserveNeedDeepDeref,
    preserveNeedDeepDerefEval,
    preserveNeedEvalCaseMatch,
    preserveNeedEvalLetBodySpent,
    spentOneEvalNotDemanded,
    typedNeedPreserve,
    typedNeedPreserveStar,
 )
import DHCore.Dep.Linear.TypedNeedRecover (
    RecoveredMultTree (..),
    matchNeedEvalType,
    preserveNeedLiftSpentApp,
    preserveNeedLiftSpentCaseMatch,
    preserveNeedLiftSpentIntAddLeft,
    recoverFullMultAppTree,
    recoverMultTreeBudget,
 )
import DHCore.Dep.Linear.TypedNeedRetained (
    preserveNeedCase,
    preserveNeedCaseMatch,
    preserveNeedCaseR,
    preserveNeedRetainedBetaPacked,
 )
import DHCore.Dep.Linear.TypedNeedSubst (
    checkUnshiftUsageCtxId,
    preserveNeedCaseLitTree,
    preserveNeedCoAppBetaTree,
    preserveNeedCoAppRBetaTree,
    preserveNeedSizeOrdAppBetaTree,
    preserveNeedTAppBetaTree,
    unshiftUsageCtx,
 )
import DHCore.Dep.Linear.TypedNeedWeaken (
    NeedShallowFocus (..),
    NeedSlotFloatTree (..),
    checkShiftUsageCtxId,
    mkLiveLet,
    preserveManyNeedFocusDeref,
    preserveNeedBodyForce,
    preserveNeedCaseSoloValueTree,
    preserveNeedFocusDeref,
    preserveNeedLiftAppTree,
    preserveNeedLiftCaseLitTree,
    preserveNeedLiftCaseMatchTree,
    preserveNeedLiftCaseRTree,
    preserveNeedLiftCaseTree,
    preserveNeedLiftConFieldTree,
    preserveNeedLiftIntAddLeftTree,
    preserveNeedLiftRetainedAppTree,
    preserveNeedLiftTree,
    shiftUsageCtx,
    weakenMultAppTreeOne,
    weakenMultAppTreeZero,
 )
import DHCore.Dep.LocalContext (WfCtx (..), WfEntry (..))
import DHCore.Dep.Meta (kindedCanon)
import DHCore.Dep.Prim (Binary (..), PrimLit (..), PrimTy (..), Signed (..), eqPrimLit)
import DHCore.Dep.Prim.IntAdd (IntWidth (..))
import DHCore.Dep.PrimCase (validKeys (..))
import DHCore.Dep.Rel (toIrrel)
import DHCore.Dep.Retained (lowerFresh)
import DHCore.Dep.Sig (AlgDecl (AlgInd), Con (..), Decl (..), Eqn (MkEqn), FieldsOf (FieldsOfCons, FieldsOfNil), GadtRetSlots (..), HasExOrEq (..), Is (..), Lookup (..), LookupAlg (LookupAlg), MultProd (MPManyL, MPOneL, MPOneR), NonVanillaRetSlots (..), Sig, Slot (..), slotOrder (..))
import DHCore.Dep.Step (PrimFieldReduction (FieldReduces), Star (..), Step (..))
import DHCore.Dep.StrictFields (ErasedSlot (EraseCo, EraseTy), FieldStep (FieldHere, FieldPastErased, FieldPastLazy, FieldPastPrim), FieldsReady (..), LazySlot (LazyTm))
import DHCore.Dep.Syntax (Arg (ArgTy), Co (..), Expr (..), KTyClass (..), KType, KVal, Kind (..), LevityVal (..), MatchFlag (..), RArg (RANom, RARep, RASizeOrd), RCo (..), RetVis (..), ScalarRep (..), SizeOrdEv (SOrdUpLt, SOrdVar), SizeOrdRel (SizeLt), SizeSort (SortSize), SlotTag (..), SortTyCon (..), SubMultCo (..), TermMode (..), Ty (..), TypeHeadLifted, instTy (..), lowerTy (..), primRepTy (..), shiftE (..), shiftTy (..), unmatchableTy (..))
import DHCore.Dep.Typing (AltsOk, AltsOkM (..), AltsROk, AltsROkM (..), Apart (ApartArrMatch), CoHas (CRefl, CStep, CTrans, CVar), Entry (..), FieldMultsOk (FieldMultsCons, FieldMultsNil), HasKind (..), HasType, HasTypeM (..), IsSizeOrdPred (ISOPLt), KArgs (KArgsCons, KArgsNil), KFields (KFieldsCons, KFieldsNil), LitBranches, LitBranchesM (..), LookupEntry (..), RCoHas (RCRefl, RCSym, RCVar), RuntimeType (..), SizeOrdHas (SO_UpLt, SO_Var), SlotMultsOk (SlotMultsEq, SlotMultsEqR, SlotMultsEx, SlotMultsField, SlotMultsNil, SlotMultsPrim, SlotMultsSizeOrd), SlotsOk, SlotsOkM (SlotsEq, SlotsEqR, SlotsEx, SlotsField, SlotsNil, SlotsPrim, SlotsSizeOrd), SoloArmMult (SoloMany, SoloOne), SomeRuntimeType (..), TypeRetKind (TRKType), WfDecls (WfDeclsNil), WfKind (WfKTy, WfKTypeHead), WfKindValHead (..), WfResultKind (WRKBind), icrLifted, kArrLifted, liftedResult, primitiveResult, wfKTyLifted, wfKType)
import DHCore.Dep.Typing qualified as Kernel (SubMultHas (SMOne))
import Data.Nat.Dependent (Nat (..))
import Data.Sigma.Dependent (Sigma (Pair))
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void)
import GHC.List (List)
import GHC.Tuple (Tuple2)

isJust :: Maybe a -> Bool
isJust (Just _) = True
isJust Nothing = False

isNothing :: Maybe a -> Bool
isNothing Nothing = True
isNothing (Just _) = False

-- | Linear swap expression @\p -> case p of MkLPair x y -> MkLPair y x@.
swapExpr :: Expr
swapExpr = ELam ModeP TMultOne pairTy (ECase TMultOne (EVar Zero) pairTy [ELam ModeP TMultOne natTy (ELam ModeP TMultOne natTy (mkPairE (EVar Zero) (EVar (Succ Zero))))])

-- | Unrestricted payload duplication from linear @Ur@.
urDupExpr :: Expr
urDupExpr = ELam ModeP TMultOne urTy (ECase TMultOne (EVar Zero) pairTy [ELam ModeP TMultMany natTy (mkPairE (EVar Zero) (EVar Zero))])

-- | Unrestricted payload drop from linear @Ur@.
urDropExpr :: Expr
urDropExpr = ELam ModeP TMultOne urTy (ECase TMultOne (EVar Zero) unitTy [ELam ModeP TMultMany natTy mkUnitE])

-- | Linear @LVec@ cons expression.
lvecConsExpr :: Expr
lvecConsExpr = ELam ModeP TMultOne natTy (ELam ModeP TMultOne lvecTy (mkLVConsE (TPro dNat Zero [] []) (EVar (Succ Zero)) (EVar Zero)))

-- | Multiplicity-polymorphic application @\f x -> f x@.
polyAppExpr :: Expr
polyAppExpr = ELam ModeP TMultOne (TArr ModeP (TTm (EMatch Unmatchable)) (TVar Zero) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) natTy natTy) (ELam ModeP (TVar Zero) natTy (EApp (EVar (Succ Zero)) (EVar Zero)))

-- | Linear @Region@ consumer @\r -> case r of MkRegion n -> n@.
regionUseExpr :: Expr
regionUseExpr = ELam ModeP TMultOne regionTy (ECase TMultOne (EVar Zero) natTy [ELam ModeP TMultOne natTy (EVar Zero)])

-- | Force call-by-name usage preservation on @(\x -> x) Z --> Z@.
testCbnUsageStep :: Bool
testCbnUsageStep =
    let srcOk :: UsageOk LinTestSig [] linAppIdExpr (LCon dNat) []
        srcOk = UApp (Is MOne) linIdOk (UCon (LThere (LThere LHere)) LHere (FUsNil (Is [])))
     in case usageStep [] linAppIdExpr SBeta srcOk of
            UsageStepResult _ (UCon _ LHere (FUsNil (Is []))) SCNil -> True

-- | The closed type of the function captured by the beta argument.
oneBetaArrow :: Ty
oneBetaArrow = TArr ModeP (TTm (EMatch Unmatchable)) TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability

-- | Introduce one binder and pass it to the outer function.
oneBetaBody :: Expr
oneBetaBody = ELam ModeP TMultOne TMatchability (EApp (EVar (Succ Zero)) (EVar Zero))

-- | The argument captures the outer function. Substitution crosses another lambda.
testOpenOneBeta :: Bool
testOpenOneBeta =
    let typedArg :: HasType [] [ETerm oneBetaArrow] oneBetaBody oneBetaArrow
        typedArg =
            TyLam
                KMultOne
                icrLifted
                KMatchability
                (TyApp (TyVar (EThere EHere)) (TyVar EHere))
                (FreshTyFlag Zero TMatchability Refl)
                (liftedResult KMatchability)
        bodyUsage :: OneLambda [ETerm oneBetaArrow, ETerm oneBetaArrow] oneBetaBody oneBetaArrow [UMult MOne, UZero]
        bodyUsage = LULam MOne LambdaOne (LUApp MOne LambdaOne (LUVar (EThere EHere)) (LUVar EHere)) (SUMult SMRefl)
        argUsage :: OneLambda [ETerm oneBetaArrow] oneBetaBody oneBetaArrow [UMult MOne]
        argUsage = LULam MOne LambdaOne (LUApp MOne LambdaOne (LUVar (EThere EHere)) (LUVar EHere)) (SUMult SMRefl)
     in case preserveLambdaBeta
            []
            [ETerm oneBetaArrow]
            oneBetaArrow
            oneBetaBody
            oneBetaBody
            MOne
            (FreshTyFlag Zero oneBetaArrow Refl)
            typedArg
            bodyUsage
            (SUMult SMRefl)
            argUsage of
            LambdaBetaResult
                _
                (TUOLam _ MOOne _ (TUOApp _ MOOne (TUOLam _ MOOne _ (TUOApp _ MOOne (TUOVar _ _ (EThere (EThere EHere))) (TUOVar _ _ EHere)) _) (TUOVar _ _ EHere)) _)
                (SCCons (UMult MOne) (UMult MOne) _ SCNil) -> True
            LambdaBetaResult _ _ _ -> False

-- | A beta redex in function position, applied to another free variable.
oneTraceSource :: Expr
oneTraceSource =
    EApp
        (EApp (ELam ModeP TMultOne oneBetaArrow oneBetaBody) (EVar (Succ Zero)))
        (EVar Zero)

-- | Use an actual left application step and beta step in an open context.
testOpenOneTrace :: Bool
testOpenOneTrace =
    let sourceTyping :: HasType [] [ETerm TMatchability, ETerm oneBetaArrow] oneTraceSource TMatchability
        sourceTyping =
            TyApp
                ( TyApp
                    ( TyLam
                        KMultOne
                        icrLifted
                        (kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultOne KMatchability KMatchability)
                        ( TyLam
                            KMultOne
                            icrLifted
                            KMatchability
                            (TyApp (TyVar (EThere EHere)) (TyVar EHere))
                            (FreshTyFlag Zero TMatchability Refl)
                            (liftedResult KMatchability)
                        )
                        (FreshTyFlag Zero oneBetaArrow Refl)
                        (liftedResult (kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultOne KMatchability KMatchability))
                    )
                    (TyVar (EThere EHere))
                )
                (TyVar EHere)
        sourceUsage :: OneLambda [ETerm TMatchability, ETerm oneBetaArrow] oneTraceSource TMatchability [UMult MOne, UMult MOne]
        sourceUsage =
            LUApp
                MOne
                LambdaOne
                ( LUApp
                    MOne
                    LambdaOne
                    (LULam MOne LambdaOne (LULam MOne LambdaOne (LUApp MOne LambdaOne (LUVar (EThere EHere)) (LUVar EHere)) (SUMult SMRefl)) (SUMult SMRefl))
                    (LUVar (EThere EHere))
                )
                (LUVar EHere)
     in case preserveLambdaSteps
            []
            [ETerm TMatchability, ETerm oneBetaArrow]
            oneTraceSource
            WfDeclsNil
            sourceTyping
            sourceUsage
            (StarStep (SAppL SBeta) (StarStep SBeta StarRefl)) of
            LambdaStepResult
                (TyApp (TyVar (EThere EHere)) (TyVar EHere))
                (LUApp MOne LambdaOne (LUVar (EThere EHere)) (LUVar EHere))
                (SCCons (UMult MOne) (UMult MOne) _ (SCCons (UMult MOne) (UMult MOne) _ SCNil)) -> True
            LambdaStepResult _ _ _ -> False

-- | Apply a Many lambda that uses the first capture and discards the second.
manyDropSource :: Expr
manyDropSource = EApp (ELam ModeP TMultMany TMatchability (EVar (Succ Zero))) (EVar (Succ Zero))

-- | The discarded argument has zero usage after beta and Many in the input bound.
testOpenManyDrop :: Bool
testOpenManyDrop =
    let sourceTyping :: HasType [] [ETerm TMatchability, ETerm TMatchability] manyDropSource TMatchability
        sourceTyping =
            TyApp
                (TyLam KMultMany icrLifted KMatchability (TyVar (EThere EHere)) (FreshTyFlag Zero TMatchability Refl) (liftedResult KMatchability))
                (TyVar (EThere EHere))
        sourceUsage :: LambdaUsage True [ETerm TMatchability, ETerm TMatchability] manyDropSource TMatchability [UMult MOne, UMult MMany]
        sourceUsage =
            LUApp
                MMany
                LambdaMany
                (LULam MMany LambdaMany (LUVar (EThere EHere)) (SUZeroMany SMRefl))
                (LUVar (EThere EHere))
     in case preserveLambdaStep [] [ETerm TMatchability, ETerm TMatchability] manyDropSource WfDeclsNil sourceTyping sourceUsage SBeta of
            LambdaStepResult
                (TyVar EHere)
                (LUVar EHere)
                (SCCons (UMult MOne) (UMult MOne) _ (SCCons UZero (UMult MMany) (SUZeroMany _) SCNil)) -> True
            LambdaStepResult _ _ _ -> False

-- | Allocate an open One argument and preserve its exact grade.
testOpenOneNeedAllocation :: Bool
testOpenOneNeedAllocation =
    let sourceTyping :: HasType [] [ETerm TMatchability] (EApp (ELam ModeP TMultOne TMatchability (EVar Zero)) (EVar Zero)) TMatchability
        sourceTyping =
            TyApp (TyLam KMultOne icrLifted KMatchability (TyVar EHere) (FreshTyFlag Zero TMatchability Refl) (liftedResult KMatchability)) (TyVar EHere)
        sourceUsage :: TypedUsageOk [] [ETerm TMatchability] (EApp (ELam ModeP TMultOne TMatchability (EVar Zero)) (EVar Zero)) TMatchability [UMult MOne]
        sourceUsage =
            TUOApp
                (Is MOne)
                MOOne
                (TUOLam (Is MOne) MOOne (Is (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TUOVar (Is [ETerm TMatchability, ETerm TMatchability]) (Is Zero) EHere) (SUMult SMRefl))
                (TUOVar (Is [ETerm TMatchability]) (Is Zero) EHere)
     in case letIndexDec TMultOne (EVar Zero) of
            Just index -> case preserveNeedBeta KMatchability sourceTyping sourceUsage index of
                (TyLet KMultOne _ (TyVar EHere) (TyVar EHere) _ _, TUOLet (Is MOne) MOOne _ _ _ _, step) ->
                    case needStepTarget (RApp (RLam (RVar Zero)) (RVar Zero)) step of
                        Is target -> target == RLet (RVar Zero) (RVar Zero)
                _ -> False
            Nothing -> False

{- | Allocate even when a Many lambda ignores its argument. Both free slots
keep their original grades, and the argument stays in the runtime heap.
-}
testOpenManyNeedAllocation :: Bool
testOpenManyNeedAllocation =
    let sourceTyping :: HasType [] [ETerm TMatchability, ETerm TMatchability] manyDropSource TMatchability
        sourceTyping =
            TyApp
                (TyLam KMultMany icrLifted KMatchability (TyVar (EThere EHere)) (FreshTyFlag Zero TMatchability Refl) (liftedResult KMatchability))
                (TyVar (EThere EHere))
        sourceUsage :: LambdaUsage True [ETerm TMatchability, ETerm TMatchability] manyDropSource TMatchability [UMult MOne, UMult MMany]
        sourceUsage =
            LUApp
                MMany
                LambdaMany
                (LULam MMany LambdaMany (LUVar (EThere EHere)) (SUZeroMany SMRefl))
                (LUVar (EThere EHere))
     in case preserveNeedBeta KMatchability sourceTyping (lambdaTypedUsage [ETerm TMatchability, ETerm TMatchability] manyDropSource sourceUsage) LetIndexMany of
            (TyLet KMultMany _ (TyVar (EThere EHere)) (TyVar (EThere EHere)) _ LetIndexMany, TUOLet (Is MMany) MOMany _ _ _ _, step) ->
                case needStepTarget (RApp (RLam (RVar (Succ Zero))) (RVar (Succ Zero))) step of
                    Is target -> target == RLet (RVar (Succ Zero)) (RVar (Succ Zero))
            _ -> False

-- | Allocate an ignored Many argument while returning the open function.
needAllocateOpenFunction ::
    foreach (arrow :: Ty) ->
    HasKind [] [ETerm arrow, ETerm TMatchability, ETerm TMatchability] arrow KType ->
    shiftTy Zero arrow :~: arrow ->
    lowerTy arrow :~: arrow ->
    LiveNeedStep
        []
        [ETerm arrow, ETerm TMatchability, ETerm TMatchability]
        (EApp (ELam ModeP TMultMany TMatchability (EVar (Succ Zero))) (EVar (Succ Zero)))
        (ELet TMultMany TMatchability (EVar (Succ Zero)) (EVar (Succ Zero)))
        arrow
        [UMult MOne, UMult MMany, UZero]
needAllocateOpenFunction arrow kArrow Refl Refl =
    case preserveNeedBeta
        KMatchability
        (TyApp (TyLam KMultMany icrLifted KMatchability (TyVar (EThere EHere)) (freshShiftedTy Zero arrow) (liftedResult kArrow)) (TyVar (EThere EHere)))
        ( TUOApp
            (Is MMany)
            MOMany
            ( TUOLam
                (Is MMany)
                MOMany
                (Is (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))
                (TUOVar (Is [ETerm TMatchability, ETerm arrow, ETerm TMatchability, ETerm TMatchability]) (Is (Succ Zero)) (EThere EHere))
                (SUZeroMany SMRefl)
            )
            (TUOVar (Is [ETerm arrow, ETerm TMatchability, ETerm TMatchability]) (Is (Succ Zero)) (EThere EHere))
        )
        LetIndexMany of
        (typed, used, step) -> LiveNeedStep typed used (subCtxRefl [UMult MOne, UMult MMany, UZero]) step

-- | Both application rules keep the original argument and float it once.
testOpenNeedAppLeft :: Bool
testOpenNeedAppLeft =
    checkLift @TMatchability
        [ETerm (TArr ModeP (TTm (EMatch Unmatchable)) TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability), ETerm TMatchability, ETerm TMatchability]
        ( preserveNeedAppLeft
            MOne
            MOOne
            (TyVar (EThere (EThere EHere)))
            (TUOVar (Is [ETerm (TArr ModeP (TTm (EMatch Unmatchable)) TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability), ETerm TMatchability, ETerm TMatchability]) (Is (Succ (Succ Zero))) (EThere (EThere EHere)))
            (needAllocateOpenFunction (TArr ModeP (TTm (EMatch Unmatchable)) TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability) (kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultOne KMatchability KMatchability) Refl Refl)
        )
        && checkLift @(TCoArr (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMatchability) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMatchability) (TVar (Succ (Succ Zero))) (TVar (Succ (Succ Zero))) TMatchability)
            [ETerm (TPi ModeP Required TMultOne TMatchability (TCoArr (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMatchability) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMatchability) (TVar Zero) (TVar Zero) TMatchability)), ETerm TMatchability, ETerm TMatchability]
            ( preserveNeedRetainedAppLeft
                MOne
                MOOne
                (TyVar (EThere (EThere EHere)))
                (TUOVar (Is [ETerm (TPi ModeP Required TMultOne TMatchability (TCoArr (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMatchability) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMatchability) (TVar Zero) (TVar Zero) TMatchability)), ETerm TMatchability, ETerm TMatchability]) (Is (Succ (Succ Zero))) (EThere (EThere EHere)))
                (needAllocateOpenFunction (TPi ModeP Required TMultOne TMatchability (TCoArr (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMatchability) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMatchability) (TVar Zero) (TVar Zero) TMatchability)) (KPi Refl KMultOne KMatchability (KCoArr (WRKBind (wfKTyLifted KMatchability)) (WRKBind (wfKTyLifted KMatchability)) (KVarR EHere (liftedResult KMatchability)) (KVarR EHere (liftedResult KMatchability)) KMatchability)) Refl Refl)
            )
  where
    checkLift ::
        forall result.
        foreach (g :: List Entry) ->
        LiveNeedStep
            []
            g
            (EApp (EApp (ELam ModeP TMultMany TMatchability (EVar (Succ Zero))) (EVar (Succ Zero))) (EVar (Succ (Succ Zero))))
            (EApp (ELet TMultMany TMatchability (EVar (Succ Zero)) (EVar (Succ Zero))) (EVar (Succ (Succ Zero))))
            result
            [UMult MOne, UMult MMany, UMult MOne] ->
        Bool
    checkLift g original@(LiveNeedStep typing usage oldBudget _) =
        check original
            && case preserveNeedLiftApp
                []
                g
                TMultMany
                TMatchability
                (EVar (Succ Zero))
                (EVar (Succ Zero))
                (EVar (Succ (Succ Zero)))
                typing
                usage of
                Just (LiveNeedStep _ _ nextBudget step) ->
                    case subCtxTrans nextBudget oldBudget of
                        SCCons (UMult MOne) _ _ (SCCons (UMult MMany) _ _ (SCCons (UMult MOne) _ _ SCNil)) ->
                            case needStepTarget (RApp (RLet (RVar (Succ Zero)) (RVar (Succ Zero))) (RVar (Succ (Succ Zero)))) step of
                                Is target -> target == RLet (RVar (Succ Zero)) (RApp (RVar (Succ Zero)) (RVar (Succ (Succ (Succ Zero)))))
                        _ -> False
                Nothing -> False

    check ::
        forall result g.
        LiveNeedStep
            []
            g
            (EApp (EApp (ELam ModeP TMultMany TMatchability (EVar (Succ Zero))) (EVar (Succ Zero))) (EVar (Succ (Succ Zero))))
            (EApp (ELet TMultMany TMatchability (EVar (Succ Zero)) (EVar (Succ Zero))) (EVar (Succ (Succ Zero))))
            result
            [UMult MOne, UMult MMany, UMult MOne] ->
        Bool
    check (LiveNeedStep _ _ bound step) =
        case bound of
            SCCons (UMult MOne) _ _ (SCCons (UMult MMany) _ _ (SCCons (UMult MOne) _ _ SCNil)) ->
                case needStepTarget (RApp (RApp (RLam (RVar (Succ Zero))) (RVar (Succ Zero))) (RVar (Succ (Succ Zero)))) step of
                    Is target -> target == RApp (RLet (RVar (Succ Zero)) (RVar (Succ Zero))) (RVar (Succ (Succ Zero)))
            _ -> False

-- | A Many application preserves the One let's index constraint.
testNeedLiftManyApplication :: Bool
testNeedLiftManyApplication =
    case letIndexDec TMultOne (EVar Zero) of
        Nothing -> False
        Just index ->
            case preserveNeedLiftApp
                []
                [ETerm (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability), ETerm TMatchability]
                TMultOne
                (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability)
                (EVar Zero)
                (EVar Zero)
                (EVar (Succ Zero))
                ( TyApp
                    ( TyLet
                        KMultOne
                        (kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultMany KMatchability KMatchability)
                        (TyVar EHere)
                        (TyVar EHere)
                        (FreshTyFlag Zero (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability) Refl)
                        index
                    )
                    (TyVar (EThere EHere))
                )
                ( TUOApp
                    (Is MMany)
                    MOMany
                    ( TUOLet
                        (Is MOne)
                        MOOne
                        (TUOVar (Is [ETerm (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability), ETerm TMatchability]) (Is Zero) EHere)
                        (TUOVar (Is [ETerm (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability), ETerm (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability), ETerm TMatchability]) (Is Zero) EHere)
                        (SUMult SMRefl)
                        (letIndexToTermVarOk MOOne index)
                    )
                    (TUOVar (Is [ETerm (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability), ETerm TMatchability]) (Is (Succ Zero)) (EThere EHere))
                ) of
                Just
                    ( LiveNeedStep
                            (TyLet KMultOne _ _ _ _ (LetIndexFresh _))
                            (TUOLet _ MOOne _ (TUOApp _ MOMany _ _) _ _)
                            (SCCons (UMult MOne) (UMult MOne) _ (SCCons (UMult MMany) (UMult MMany) _ SCNil))
                            step
                        ) ->
                        case needStepTarget (RApp (RLet (RVar Zero) (RVar Zero)) (RVar (Succ Zero))) step of
                            Is target -> target == RLet (RVar Zero) (RApp (RVar Zero) (RVar (Succ (Succ Zero))))
                _ -> False

-- | Float a One let out of an application with a symbolic argument charge.
testNeedLiftSymbolicApplication :: Bool
testNeedLiftSymbolicApplication =
    case checkTypedUsage
        []
        [ETerm (TArr ModeP (TTm (EMatch Unmatchable)) (TVar (Succ Zero)) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability), ETerm TMatchability, EType (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity)]
        (EApp (ELet TMultOne (TArr ModeP (TTm (EMatch Unmatchable)) (TVar (Succ (Succ Zero))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability) (EVar Zero) (EVar Zero)) (EVar (Succ Zero)))
        typing of
        Just (CheckedTypedUsage _ usage) ->
            case preserveNeedLiftApp
                []
                [ETerm (TArr ModeP (TTm (EMatch Unmatchable)) (TVar (Succ Zero)) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability), ETerm TMatchability, EType (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity)]
                TMultOne
                (TArr ModeP (TTm (EMatch Unmatchable)) (TVar (Succ (Succ Zero))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability)
                (EVar Zero)
                (EVar Zero)
                (EVar (Succ Zero))
                typing
                usage of
                Just
                    ( LiveNeedStep
                            (TyLet KMultOne _ _ _ _ (LetIndexFresh _))
                            (TUOLet _ MOOne _ (TUOApp (Is (MVar Zero)) MOVar _ _) _ _)
                            (SCCons (UMult MOne) (UMult MOne) _ (SCCons (UMult (MVar Zero)) (UMult (MVar Zero)) _ (SCCons UZero UZero _ SCNil)))
                            step
                        ) ->
                        case needStepTarget (RApp (RLet (RVar Zero) (RVar Zero)) (RVar (Succ Zero))) step of
                            Is (RLet (RVar Zero) (RApp (RVar Zero) (RVar (Succ (Succ Zero))))) -> True
                _ -> False
        Nothing -> False
  where
    typing ::
        HasType
            []
            [ETerm (TArr ModeP (TTm (EMatch Unmatchable)) (TVar (Succ Zero)) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability), ETerm TMatchability, EType (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity)]
            (EApp (ELet TMultOne (TArr ModeP (TTm (EMatch Unmatchable)) (TVar (Succ (Succ Zero))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability) (EVar Zero) (EVar Zero)) (EVar (Succ Zero)))
            TMatchability
    typing =
        TyApp
            ( TyLet
                KMultOne
                (kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) (KVarT (EThere (EThere EHere)) (WKHeadVal (liftedResult KMultiplicity))) KMatchability KMatchability)
                (TyVar EHere)
                (TyVar EHere)
                (freshShiftedTy Zero (TArr ModeP (TTm (EMatch Unmatchable)) (TVar (Succ (Succ Zero))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability))
                (LetIndexFresh TUVar)
            )
            (TyVar (EThere EHere))

-- | Apply One identity to the closure that captures a free function.
type OpenOneNeedDerefSource = EApp (ELam ModeP TMultOne oneBetaArrow (EVar Zero)) oneBetaBody

{- | The value carries one free function. Dereference gives its entire
budget to the copy and leaves the original RHS as a spent heap cell.
-}
testOpenOneNeedDeref :: Bool
testOpenOneNeedDeref =
    let typedValue :: HasType [] [ETerm oneBetaArrow] oneBetaBody oneBetaArrow
        typedValue =
            TyLam
                KMultOne
                icrLifted
                KMatchability
                (TyApp (TyVar (EThere EHere)) (TyVar EHere))
                (FreshTyFlag Zero TMatchability Refl)
                (liftedResult KMatchability)
        usedValue :: LambdaUsage True [ETerm oneBetaArrow] oneBetaBody oneBetaArrow [UMult MOne]
        usedValue = LULam MOne LambdaOne (LUApp MOne LambdaOne (LUVar (EThere EHere)) (LUVar EHere)) (SUMult SMRefl)
        typed :: HasType [] [ETerm oneBetaArrow] OpenOneNeedDerefSource oneBetaArrow
        typed = TyApp (TyLam KMultOne icrLifted (kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultOne KMatchability KMatchability) (TyVar EHere) (FreshTyFlag Zero oneBetaArrow Refl) (liftedResult (kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultOne KMatchability KMatchability))) typedValue
        used :: TypedUsageOk [] [ETerm oneBetaArrow] OpenOneNeedDerefSource oneBetaArrow [UMult MOne]
        used =
            TUOApp
                (Is MOne)
                MOOne
                (TUOLam (Is MOne) MOOne (Is (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TUOVar (Is [ETerm oneBetaArrow, ETerm oneBetaArrow]) (Is Zero) EHere) (SUMult SMRefl))
                (lambdaTypedUsage [ETerm oneBetaArrow] oneBetaBody usedValue)
     in case letIndexDec TMultOne (EVar Zero) of
            Just index -> case preserveNeedBeta (kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultOne KMatchability KMatchability) typed used index of
                (allocated, TUOLet _ MOOne rhsUsage _ _ _, NBeta) ->
                    case checkLambdaUsage True rhsUsage of
                        Just rhs -> case preserveNeedHeadDeref [] [ETerm oneBetaArrow] oneBetaArrow oneBetaBody allocated rhs RVLam of
                            (TUOLet _ MOOne _ _ _ _, SpentOneLet RVLam targetTyping@(TyLet KMultOne _ _ (TyLam KMultOne _ _ _ _ _) _ _) bodyUsage, step) ->
                                case lambdaTypedUsage [ETerm oneBetaArrow, ETerm oneBetaArrow] (shiftE Zero oneBetaBody) bodyUsage of
                                    TUOLam _ MOOne _ (TUOApp _ MOOne (TUOVar _ _ (EThere (EThere EHere))) (TUOVar _ _ EHere)) _ ->
                                        case needStepTarget (RLet (RLam (RApp (RVar (Succ Zero)) (RVar Zero))) (RVar Zero)) step of
                                            Is target ->
                                                target == RLet (RLam (RApp (RVar (Succ Zero)) (RVar Zero))) (RLam (RApp (RVar (Succ (Succ Zero))) (RVar Zero)))
                                                    && isNothing
                                                        (checkTypedUsage [] [ETerm oneBetaArrow] (ELet TMultOne oneBetaArrow oneBetaBody (shiftE Zero oneBetaBody)) targetTyping)
                                    _ -> False
                        Nothing -> False
                _ -> False
            Nothing -> False

-- | The operand in the let body refers to the other free variable.
openNeedOperand :: Expr
openNeedOperand = EVar (Succ (Succ Zero))

-- | Allocate a closure which uses a separate free function.
type OpenNeedAppSource = EApp (ELam ModeP TMultOne oneBetaArrow (EApp (EVar Zero) openNeedOperand)) oneBetaBody

-- | Both free slots keep One when the body dereferences its function.
testOpenOneNeedAppDeref :: Bool
testOpenOneNeedAppDeref =
    let typedValue :: HasType [] [ETerm oneBetaArrow, ETerm TMatchability] oneBetaBody oneBetaArrow
        typedValue = TyLam KMultOne icrLifted KMatchability (TyApp (TyVar (EThere EHere)) (TyVar EHere)) (FreshTyFlag Zero TMatchability Refl) (liftedResult KMatchability)
        usedValue :: LambdaUsage True [ETerm oneBetaArrow, ETerm TMatchability] oneBetaBody oneBetaArrow [UMult MOne, UZero]
        usedValue = LULam MOne LambdaOne (LUApp MOne LambdaOne (LUVar (EThere EHere)) (LUVar EHere)) (SUMult SMRefl)
        usedBody :: LambdaUsage True [ETerm oneBetaArrow, ETerm oneBetaArrow, ETerm TMatchability] (EApp (EVar Zero) openNeedOperand) TMatchability [UMult MOne, UZero, UMult MOne]
        usedBody = LUApp MOne LambdaOne (LUVar EHere) (LUVar (EThere (EThere EHere)))
        typed :: HasType [] [ETerm oneBetaArrow, ETerm TMatchability] OpenNeedAppSource TMatchability
        typed =
            TyApp
                (TyLam KMultOne icrLifted (kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultOne KMatchability KMatchability) (TyApp (TyVar EHere) (TyVar (EThere (EThere EHere)))) (FreshTyFlag Zero TMatchability Refl) (liftedResult KMatchability))
                typedValue
        used :: TypedUsageOk [] [ETerm oneBetaArrow, ETerm TMatchability] OpenNeedAppSource TMatchability [UMult MOne, UMult MOne]
        used =
            TUOApp
                (Is MOne)
                MOOne
                (TUOLam (Is MOne) MOOne (Is (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (lambdaTypedUsage [ETerm oneBetaArrow, ETerm oneBetaArrow, ETerm TMatchability] (EApp (EVar Zero) openNeedOperand) usedBody) (SUMult SMRefl))
                (lambdaTypedUsage [ETerm oneBetaArrow, ETerm TMatchability] oneBetaBody usedValue)
     in case letIndexDec TMultOne (EApp (EVar Zero) openNeedOperand) of
            Just index -> case preserveNeedBeta (kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultOne KMatchability KMatchability) typed used index of
                (allocated, TUOLet _ MOOne _ _ _ _, NBeta) ->
                    case preserveNeedAppHeadDeref [] [ETerm oneBetaArrow, ETerm TMatchability] oneBetaArrow oneBetaBody openNeedOperand allocated usedValue usedBody RVLam of
                        (TUOLet _ MOOne _ _ _ _, SpentOneLet RVLam targetTyping@(TyLet KMultOne _ _ (TyApp (TyLam KMultOne _ _ _ _ _) _) _ _) bodyUsage, step) ->
                            case lambdaTypedUsage [ETerm oneBetaArrow, ETerm oneBetaArrow, ETerm TMatchability] (EApp (shiftE Zero oneBetaBody) openNeedOperand) bodyUsage of
                                TUOApp _ MOOne (TUOLam _ MOOne _ (TUOApp _ MOOne (TUOVar _ _ (EThere (EThere EHere))) (TUOVar _ _ EHere)) _) (TUOVar _ _ (EThere (EThere EHere))) ->
                                    case needStepTarget (RLet (RLam (RApp (RVar (Succ Zero)) (RVar Zero))) (RApp (RVar Zero) (RVar (Succ (Succ Zero))))) step of
                                        Is target ->
                                            target == RLet (RLam (RApp (RVar (Succ Zero)) (RVar Zero))) (RApp (RLam (RApp (RVar (Succ (Succ Zero))) (RVar Zero))) (RVar (Succ (Succ Zero))))
                                                && isNothing
                                                    (checkTypedUsage [] [ETerm oneBetaArrow, ETerm TMatchability] (ELet TMultOne oneBetaArrow oneBetaBody (EApp (shiftE Zero oneBetaBody) openNeedOperand)) targetTyping)
                                _ -> False
                        _ -> False
            Nothing -> False

-- | The inner value returned after the captured function receives its argument.
needAnswerLambda :: Expr
needAnswerLambda =
    ELam
        ModeP
        TMultOne
        TMatchability
        (EApp (EApp (EVar (Succ (Succ Zero))) (EVar (Succ Zero))) (EVar Zero))

-- | The suspended value captures the free function k.
needAnswerValue :: Expr
needAnswerValue = ELam ModeP TMultOne TMatchability needAnswerLambda

-- | Allocate f and demand it as the function of f x.
needAnswerSource :: Expr
needAnswerSource = EApp (ELam ModeP TMultOne twoOneArrows (EApp (EVar Zero) openNeedOperand)) needAnswerValue

-- | The three actual lazy steps reach a nested answer with both free slots One.
testOpenNeedAnswer :: Bool
testOpenNeedAnswer =
    let valueUsage :: LambdaUsage True [ETerm twoOneArrows, ETerm TMatchability] needAnswerValue twoOneArrows [UMult MOne, UZero]
        valueUsage =
            LULam
                MOne
                LambdaOne
                ( LULam
                    MOne
                    LambdaOne
                    (LUApp MOne LambdaOne (LUApp MOne LambdaOne (LUVar (EThere (EThere EHere))) (LUVar (EThere EHere))) (LUVar EHere))
                    (SUMult SMRefl)
                )
                (SUMult SMRefl)
        bodyUsage :: LambdaUsage True [ETerm twoOneArrows, ETerm twoOneArrows, ETerm TMatchability] (EApp (EVar Zero) openNeedOperand) oneBetaArrow [UMult MOne, UZero, UMult MOne]
        bodyUsage = LUApp MOne LambdaOne (LUVar EHere) (LUVar (EThere (EThere EHere)))
        valueTyping :: HasType [] [ETerm twoOneArrows, ETerm TMatchability] needAnswerValue twoOneArrows
        valueTyping =
            TyLam
                KMultOne
                icrLifted
                KMatchability
                ( TyLam
                    KMultOne
                    icrLifted
                    KMatchability
                    (TyApp (TyApp (TyVar (EThere (EThere EHere))) (TyVar (EThere EHere))) (TyVar EHere))
                    (FreshTyFlag Zero TMatchability Refl)
                    (liftedResult KMatchability)
                )
                (FreshTyFlag Zero oneBetaArrow Refl)
                (liftedResult (kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultOne KMatchability KMatchability))
        sourceTyping :: HasType [] [ETerm twoOneArrows, ETerm TMatchability] needAnswerSource oneBetaArrow
        sourceTyping =
            TyApp
                ( TyLam
                    KMultOne
                    icrLifted
                    (kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultOne KMatchability (kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultOne KMatchability KMatchability))
                    (TyApp (TyVar EHere) (TyVar (EThere (EThere EHere))))
                    (FreshTyFlag Zero oneBetaArrow Refl)
                    (liftedResult (kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultOne KMatchability KMatchability))
                )
                valueTyping
        sourceUsage :: TypedUsageOk [] [ETerm twoOneArrows, ETerm TMatchability] needAnswerSource oneBetaArrow [UMult MOne, UMult MOne]
        sourceUsage =
            TUOApp
                (Is MOne)
                MOOne
                (TUOLam (Is MOne) MOOne (Is (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (lambdaTypedUsage [ETerm twoOneArrows, ETerm twoOneArrows, ETerm TMatchability] (EApp (EVar Zero) openNeedOperand) bodyUsage) (SUMult SMRefl))
                (lambdaTypedUsage [ETerm twoOneArrows, ETerm TMatchability] needAnswerValue valueUsage)
     in case (letIndexDec TMultOne (EApp (EVar Zero) openNeedOperand), letIndexDec TMultOne (shiftE (Succ Zero) needAnswerLambda)) of
            (Just outerIndex, Just innerIndex) ->
                case preserveNeedBeta (kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultOne KMatchability (kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultOne KMatchability KMatchability)) sourceTyping sourceUsage outerIndex of
                    (allocated, TUOLet _ MOOne _ _ _ _, step1) ->
                        case preserveNeedAppHeadDeref [] [ETerm twoOneArrows, ETerm TMatchability] twoOneArrows needAnswerValue openNeedOperand allocated valueUsage bodyUsage RVLam of
                            (_, spent, step2) ->
                                case preserveSpentNeedBodyBeta [] [ETerm twoOneArrows, ETerm TMatchability] twoOneArrows needAnswerValue ModeP TMultOne TMatchability (shiftE (Succ Zero) needAnswerLambda) openNeedOperand KMatchability spent innerIndex of
                                    Just (SpentOneBody RVLam typedTarget (NeedBodyLive finalUse), step3) ->
                                        case ( typedUsageLen finalUse
                                             , needSound
                                                (eraseTerm needAnswerSource)
                                                (eraseTerm (ELet TMultOne twoOneArrows needAnswerValue (ELet TMultOne TMatchability openNeedOperand (shiftE (Succ Zero) needAnswerLambda))))
                                                (StarStep step1 (StarStep step2 (StarStep step3 StarRefl)))
                                                (AnsLet (AnsLet (AnsVal RVLam)))
                                             ) of
                                            (SameLenCons _ spentSlot (SameLenCons _ captured (SameLenCons _ argument SameLenNil)), NeedSoundResult _ RVLam _) ->
                                                spentSlot == UZero
                                                    && captured == UMult MOne
                                                    && argument == UMult MOne
                                                    && isNothing (checkTypedUsage [] [ETerm twoOneArrows, ETerm TMatchability] (ELet TMultOne twoOneArrows needAnswerValue (ELet TMultOne TMatchability openNeedOperand (shiftE (Succ Zero) needAnswerLambda))) typedTarget)
                                    _ -> False
            _ -> False

-- | The saved outer closure captures the first free function.
spentParentValue :: Expr
spentParentValue = ELam ModeP TMultOne TMatchability (EApp (EVar (Succ Zero)) (EVar Zero))

-- | The inner value contains the first capture and applies a second one.
spentChildValue :: Expr
spentChildValue =
    ELam
        ModeP
        TMultOne
        TMatchability
        (EApp (EVar (Succ (Succ Zero))) (EApp (EVar (Succ (Succ (Succ Zero)))) (EVar Zero)))

-- | A further dereference under a spent parent leaves both captures at One.
testNestedSpentNeedBody :: Bool
testNestedSpentNeedBody =
    case (letIndexDec TMultOne (EVar Zero), letIndexDec TMultOne (ELet TMultOne oneBetaArrow spentChildValue (shiftE Zero spentChildValue))) of
        (Just childIndex, Just targetIndex) ->
            case preserveNeedHeadDeref
                []
                [ETerm oneBetaArrow, ETerm oneBetaArrow, ETerm oneBetaArrow]
                oneBetaArrow
                spentChildValue
                (TyLet KMultOne arrowKind childTyping (TyVar EHere) (FreshTyFlag Zero oneBetaArrow Refl) childIndex)
                childUse
                RVLam of
                (_, SpentOneLet evaluated typedDeref usedDeref, childStep) ->
                    let childBody =
                            NeedBodyLive
                                ( lambdaTypedUsage
                                    [ETerm oneBetaArrow, ETerm oneBetaArrow, ETerm oneBetaArrow, ETerm oneBetaArrow]
                                    (shiftE Zero spentChildValue)
                                    usedDeref
                                )
                        child ::
                            NeedBodyStep
                                []
                                [ETerm oneBetaArrow, ETerm oneBetaArrow, ETerm oneBetaArrow]
                                (ELet TMultOne oneBetaArrow spentChildValue (EVar Zero))
                                (ELet TMultOne oneBetaArrow spentChildValue (shiftE Zero spentChildValue))
                                oneBetaArrow
                                [UZero, UMult MOne, UMult MOne]
                        child =
                            NeedBodyStep
                                typedDeref
                                (NeedBodySpent (SpentOneBody evaluated typedDeref childBody))
                                (subCtxRefl [UZero, UMult MOne, UMult MOne])
                                childStep
                     in case preserveNeedSpentLetBody arrowKind parentTyping RVLam (FreshTyFlag Zero oneBetaArrow Refl) targetIndex child of
                            NeedBodyStep
                                typedTarget
                                used@(NeedBodySpent (SpentOneBody _ _ (NeedBodySpent (SpentOneBody _ _ (NeedBodyLive _)))))
                                (SCCons (UMult MOne) (UMult MOne) _ (SCCons (UMult MOne) (UMult MOne) _ SCNil))
                                step ->
                                    case needStepTarget (RLet (eraseTerm spentParentValue) (RLet (eraseTerm spentChildValue) (RVar Zero))) step of
                                        Is target ->
                                            target == RLet (eraseTerm spentParentValue) (RLet (eraseTerm spentChildValue) (eraseTerm (shiftE Zero spentChildValue)))
                                                && checkTarget
                                                    [ETerm oneBetaArrow, ETerm oneBetaArrow]
                                                    (ELet TMultOne oneBetaArrow spentParentValue (ELet TMultOne oneBetaArrow spentChildValue (shiftE Zero spentChildValue)))
                                                    typedTarget
                                                    used
                            _ -> False
        _ -> False
  where
    checkTarget ::
        foreach (g :: List Entry) (e :: Expr) ->
        HasType [] g e a ->
        NeedBodyUse [] g e a d ->
        Bool
    checkTarget g e typing used =
        isJust (matchNeedBodyType [] g e used typing)
            && isNothing (checkTypedUsage [] g e typing)
            && isNothing (matchNeedBodyType [] [] (EMatch Matchable) (NeedBodyLive (TUOMatch (Is []))) TyMatch)

    arrowKind :: HasKind sig g oneBetaArrow (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))
    arrowKind = kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultOne KMatchability KMatchability
    parentTyping :: HasType [] [ETerm oneBetaArrow, ETerm oneBetaArrow] spentParentValue oneBetaArrow
    parentTyping = TyLam KMultOne icrLifted KMatchability (TyApp (TyVar (EThere EHere)) (TyVar EHere)) (FreshTyFlag Zero TMatchability Refl) (liftedResult KMatchability)
    childTyping :: HasType [] [ETerm oneBetaArrow, ETerm oneBetaArrow, ETerm oneBetaArrow] spentChildValue oneBetaArrow
    childTyping =
        TyLam
            KMultOne
            icrLifted
            KMatchability
            (TyApp (TyVar (EThere (EThere EHere))) (TyApp (TyVar (EThere (EThere (EThere EHere)))) (TyVar EHere)))
            (FreshTyFlag Zero TMatchability Refl)
            (liftedResult KMatchability)
    childUse :: LambdaUsage True [ETerm oneBetaArrow, ETerm oneBetaArrow, ETerm oneBetaArrow] spentChildValue oneBetaArrow [UZero, UMult MOne, UMult MOne]
    childUse =
        LULam
            MOne
            LambdaOne
            ( LUApp
                MOne
                LambdaOne
                (LUVar (EThere (EThere EHere)))
                (LUApp MOne LambdaOne (LUVar (EThere (EThere (EThere EHere)))) (LUVar EHere))
            )
            (SUMult SMRefl)

-- | The RHS captures a free function and allocates its free argument x.
needForceRhs :: Expr
needForceRhs = EApp needAnswerValue (EVar (Succ Zero))

-- | The demand selects f, leaving the last free argument z in slot three.
needForceBody :: Expr
needForceBody = EApp (EVar Zero) (EVar (Succ (Succ (Succ Zero))))

type NeedForceEnv = [ETerm twoOneArrows, ETerm TMatchability, ETerm TMatchability]

-- | The same force preserves a live One or Many let and leaves z at One.
testOpenNeedForce :: Bool
testOpenNeedForce = testOpenNeedForceTrace False

-- | Floating the forced RHS keeps f at zero and moves z past the new binder.
testOpenNeedLiftLet :: Bool
testOpenNeedLiftLet = testOpenNeedForceTrace True

-- | Run both grade profiles, with the lift check enabled for the two-step trace.
testOpenNeedForceTrace :: Bool -> Bool
testOpenNeedForceTrace checkLift =
    force TMultOne MOne KMultOne MOOne (SUMult SMRefl)
        && force TMultMany MMany KMultMany MOMany (SUMult SMMany)
  where
    rhsTyping :: HasType [] NeedForceEnv needForceRhs oneBetaArrow
    rhsTyping =
        TyApp
            ( TyLam
                KMultOne
                icrLifted
                KMatchability
                ( TyLam
                    KMultOne
                    icrLifted
                    KMatchability
                    (TyApp (TyApp (TyVar (EThere (EThere EHere))) (TyVar (EThere EHere))) (TyVar EHere))
                    (FreshTyFlag Zero TMatchability Refl)
                    (liftedResult KMatchability)
                )
                (FreshTyFlag Zero oneBetaArrow Refl)
                (liftedResult (kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultOne KMatchability KMatchability))
            )
            (TyVar (EThere EHere))

    rhsUsage :: TypedUsageOk [] NeedForceEnv needForceRhs oneBetaArrow [UMult MOne, UMult MOne, UZero]
    rhsUsage =
        lambdaTypedUsage
            [ETerm twoOneArrows, ETerm TMatchability, ETerm TMatchability]
            needForceRhs
            ( LUApp
                MOne
                LambdaOne
                ( LULam
                    MOne
                    LambdaOne
                    ( LULam
                        MOne
                        LambdaOne
                        (LUApp MOne LambdaOne (LUApp MOne LambdaOne (LUVar (EThere (EThere EHere))) (LUVar (EThere EHere))) (LUVar EHere))
                        (SUMult SMRefl)
                    )
                    (SUMult SMRefl)
                )
                (LUVar (EThere EHere))
            )

    force ::
        foreach (mp :: Ty) (p :: Mult) ->
        HasKind [] NeedForceEnv mp (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) ->
        MultOfTy (Succ (Succ (Succ Zero))) mp p ->
        SubUsage (UMult MOne) (UMult p) ->
        Bool
    force mp p kmp grade headUse =
        case (letIndexDec mp needForceBody, letIndexDec TMultOne needAnswerLambda) of
            (Just letIndex, Just rhsIndex) ->
                let bodyUse :: TypedUsageOk [] (ETerm oneBetaArrow : NeedForceEnv) needForceBody TMatchability [UMult MOne, UZero, UZero, UMult MOne]
                    bodyUse =
                        lambdaTypedUsage
                            (ETerm oneBetaArrow : [ETerm twoOneArrows, ETerm TMatchability, ETerm TMatchability])
                            needForceBody
                            (LUApp MOne LambdaOne (LUVar EHere) (LUVar (EThere (EThere (EThere EHere)))))
                    rhsStep ::
                        TypedUsageOk [] NeedForceEnv needForceRhs oneBetaArrow d ->
                        LiveNeedStep [] NeedForceEnv needForceRhs (ELet TMultOne TMatchability (EVar (Succ Zero)) needAnswerLambda) oneBetaArrow d
                    rhsStep sourceUse =
                        case preserveNeedBeta KMatchability rhsTyping sourceUse rhsIndex of
                            (targetTyping, targetUse, step) -> case sameLenR (typedUsageLen targetUse) of
                                Is ds -> LiveNeedStep targetTyping targetUse (subCtxRefl ds) step
                 in case preserveNeedSpineForce
                        []
                        [ETerm twoOneArrows, ETerm TMatchability, ETerm TMatchability]
                        mp
                        oneBetaArrow
                        needForceRhs
                        (ELet TMultOne TMatchability (EVar (Succ Zero)) needAnswerLambda)
                        needForceBody
                        (NCApp NCHole (RVar (Succ (Succ (Succ Zero)))))
                        (NeedSpineApp NeedSpineHole)
                        (NCRApp NCRHole)
                        ( TyLet
                            kmp
                            (kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultOne KMatchability KMatchability)
                            rhsTyping
                            (TyApp (TyVar EHere) (TyVar (EThere (EThere (EThere EHere)))))
                            (FreshTyFlag Zero TMatchability Refl)
                            letIndex
                        )
                        (TUOLet (Is p) grade rhsUsage bodyUse headUse (letIndexToTermVarOk grade letIndex))
                        rhsStep of
                        LiveNeedStep forcedTyping forcedUsage originalBudget@(SCCons k originalK _ (SCCons x originalX _ (SCCons z originalZ _ SCNil))) step ->
                            case needStepTarget (RLet (eraseTerm needForceRhs) (eraseTerm needForceBody)) step of
                                Is target ->
                                    k == UMult p
                                        && originalK == UMult p
                                        && x == UMult p
                                        && originalX == UMult p
                                        && z == UMult MOne
                                        && originalZ == UMult MOne
                                        && target == RLet (RLet (RVar (Succ Zero)) (eraseTerm needAnswerLambda)) (RApp (RVar Zero) (RVar (Succ (Succ (Succ Zero)))))
                                        && ( not checkLift
                                                || case preserveNeedLiftInnerOne
                                                    []
                                                    [ETerm twoOneArrows, ETerm TMatchability, ETerm TMatchability]
                                                    mp
                                                    oneBetaArrow
                                                    TMatchability
                                                    (EVar (Succ Zero))
                                                    needAnswerLambda
                                                    needForceBody
                                                    forcedTyping
                                                    forcedUsage of
                                                    Nothing -> False
                                                    Just (LiveNeedStep _ _ liftedBudget stepLift) ->
                                                        case (subCtxTrans liftedBudget originalBudget, needStepTarget target stepLift) of
                                                            (SCCons newK oldK _ (SCCons newX oldX _ (SCCons newZ oldZ _ SCNil)), Is lifted) ->
                                                                newK == UMult p
                                                                    && oldK == UMult p
                                                                    && newX == UMult p
                                                                    && oldX == UMult p
                                                                    && newZ == UMult MOne
                                                                    && oldZ == UMult MOne
                                                                    && lifted == RLet (RVar (Succ Zero)) (RLet (eraseTerm needAnswerLambda) (RApp (RVar Zero) (RVar (Succ (Succ (Succ (Succ Zero)))))))
                                           )
            _ -> False

-- | The inner Many charge survives even when the outer let is One.
testOpenNeedLiftInnerMany :: Bool
testOpenNeedLiftInnerMany =
    lift TMultOne MOne KMultOne MOOne (SUMult SMRefl)
        && lift TMultMany MMany KMultMany MOMany (SUMult SMMany)
  where
    argUse :: TypedUsageOk [] NeedForceEnv (EVar (Succ Zero)) TMatchability [UZero, UMult MOne, UZero]
    argUse = TUOVar (Is [ETerm twoOneArrows, ETerm TMatchability, ETerm TMatchability]) (Is (Succ Zero)) (EThere EHere)

    valueUse :: TypedUsageOk [] (ETerm TMatchability : NeedForceEnv) needAnswerLambda oneBetaArrow [UMult MOne, UMult MOne, UZero, UZero]
    valueUse =
        lambdaTypedUsage
            [ETerm TMatchability, ETerm twoOneArrows, ETerm TMatchability, ETerm TMatchability]
            needAnswerLambda
            (LULam MOne LambdaOne (LUApp MOne LambdaOne (LUApp MOne LambdaOne (LUVar (EThere (EThere EHere))) (LUVar (EThere EHere))) (LUVar EHere)) (SUMult SMRefl))

    bodyUse :: TypedUsageOk [] (ETerm oneBetaArrow : NeedForceEnv) needForceBody TMatchability [UMult MOne, UZero, UZero, UMult MOne]
    bodyUse =
        lambdaTypedUsage
            [ETerm oneBetaArrow, ETerm twoOneArrows, ETerm TMatchability, ETerm TMatchability]
            needForceBody
            (LUApp MOne LambdaOne (LUVar EHere) (LUVar (EThere (EThere (EThere EHere)))))

    lift ::
        foreach (mp :: Ty) (p :: Mult) ->
        HasKind [] NeedForceEnv mp (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) ->
        MultOfTy (Succ (Succ (Succ Zero))) mp p ->
        SubUsage (UMult MOne) (UMult p) ->
        Bool
    lift mp p kmp grade headBound =
        case letIndexDec mp needForceBody of
            Nothing -> False
            Just index ->
                case preserveNeedLiftInnerMany
                    []
                    [ETerm twoOneArrows, ETerm TMatchability, ETerm TMatchability]
                    mp
                    oneBetaArrow
                    TMatchability
                    (EVar (Succ Zero))
                    needAnswerLambda
                    needForceBody
                    ( TyLet
                        kmp
                        (kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultOne KMatchability KMatchability)
                        ( TyLet
                            KMultMany
                            KMatchability
                            (TyVar (EThere EHere))
                            ( TyLam
                                KMultOne
                                icrLifted
                                KMatchability
                                (TyApp (TyApp (TyVar (EThere (EThere EHere))) (TyVar (EThere EHere))) (TyVar EHere))
                                (FreshTyFlag Zero TMatchability Refl)
                                (liftedResult KMatchability)
                            )
                            (FreshTyFlag Zero oneBetaArrow Refl)
                            LetIndexMany
                        )
                        (TyApp (TyVar EHere) (TyVar (EThere (EThere (EThere EHere)))))
                        (FreshTyFlag Zero TMatchability Refl)
                        index
                    )
                    ( TUOLet
                        (Is p)
                        grade
                        (TUOLet (Is MMany) MOMany argUse valueUse (SUMult SMMany) (letIndexToTermVarOk MOMany LetIndexMany))
                        bodyUse
                        headBound
                        (letIndexToTermVarOk grade index)
                    ) of
                    Just (LiveNeedStep (TyLet KMultMany _ _ _ _ LetIndexMany) (TUOLet _ MOMany _ _ _ _) (SCCons k originalK _ (SCCons x originalX _ (SCCons z originalZ _ SCNil))) step) ->
                        case needStepTarget (RLet (RLet (RVar (Succ Zero)) (eraseTerm needAnswerLambda)) (eraseTerm needForceBody)) step of
                            Is target ->
                                k == UMult p
                                    && originalK == UMult p
                                    && x == UMult MMany
                                    && originalX == UMult MMany
                                    && z == UMult MOne
                                    && originalZ == UMult MOne
                                    && target == RLet (RVar (Succ Zero)) (RLet (eraseTerm needAnswerLambda) (RApp (RVar Zero) (RVar (Succ (Succ (Succ (Succ Zero)))))))
                    _ -> False

-- | Float two distinct grade variables with one charged use of the open argument.
testOpenNeedLiftSymbolic :: Bool
testOpenNeedLiftSymbolic =
    case checkTypedUsage
        []
        [ETerm TMatchability, EType (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity), EType (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity)]
        ( ELet
            (TVar (Succ (Succ Zero)))
            TMatchability
            (ELet (TVar (Succ Zero)) TMatchability (EVar Zero) (EVar Zero))
            (EVar Zero)
        )
        typing of
        Just (CheckedTypedUsage _ usage) ->
            case preserveNeedLift
                []
                [ETerm TMatchability, EType (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity), EType (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity)]
                (TVar (Succ (Succ Zero)))
                (TVar (Succ Zero))
                TMatchability
                TMatchability
                (EVar Zero)
                (EVar Zero)
                (EVar Zero)
                typing
                usage of
                Just
                    ( LiveNeedStep
                            ( TyLet
                                    (KMultMul (KVarT (EThere (EThere EHere)) _) (KVarT (EThere EHere) _))
                                    _
                                    _
                                    (TyLet (KVarT (EThere (EThere (EThere EHere))) _) _ _ _ _ _)
                                    _
                                    (LetIndexFresh _)
                                )
                            (TUOLet (Is (MMul (MVar Zero) (MVar (Succ Zero)))) (MOMul MOVar MOVar) _ (TUOLet (Is (MVar Zero)) MOVar _ _ _ _) _ _)
                            (SCCons (UMult (MMul (MVar Zero) (MVar (Succ Zero)))) (UMult (MMul (MVar Zero) (MVar (Succ Zero)))) _ (SCCons UZero UZero _ (SCCons UZero UZero _ SCNil)))
                            step
                        ) ->
                        case needStepTarget (RLet (RLet (RVar Zero) (RVar Zero)) (RVar Zero)) step of
                            Is (RLet (RVar Zero) (RLet (RVar Zero) (RVar Zero))) -> True
                _ -> False
        Nothing -> False
  where
    typing ::
        HasType
            []
            [ETerm TMatchability, EType (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity), EType (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity)]
            ( ELet
                (TVar (Succ (Succ Zero)))
                TMatchability
                (ELet (TVar (Succ Zero)) TMatchability (EVar Zero) (EVar Zero))
                (EVar Zero)
            )
            TMatchability
    typing =
        TyLet
            (KVarT (EThere (EThere EHere)) (WKHeadVal (liftedResult KMultiplicity)))
            KMatchability
            (TyLet (KVarT (EThere EHere) (WKHeadVal (liftedResult KMultiplicity))) KMatchability (TyVar EHere) (TyVar EHere) (FreshTyFlag Zero TMatchability Refl) (LetIndexFresh TUVar))
            (TyVar EHere)
            (FreshTyFlag Zero TMatchability Refl)
            (LetIndexFresh TUVar)

-- | The extra result arrow keeps the open head k under the final lambda.
threeOneArrows :: Ty
threeOneArrows = TArr ModeP unmatchableTy TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability twoOneArrows

-- | The final lambda calls k with all three distinct One arguments.
needFullResult :: Expr
needFullResult =
    ELam
        ModeP
        TMultOne
        TMatchability
        (EApp (EApp (EApp (EVar (Succ (Succ (Succ Zero)))) (EVar (Succ (Succ Zero)))) (EVar (Succ Zero))) (EVar Zero))

-- | The value becomes the RHS of f after lifting x.
needFullFunction :: Expr
needFullFunction = ELam ModeP TMultOne TMatchability needFullResult

-- | The forced application allocates the free x.
needFullRhs :: Expr
needFullRhs = EApp (ELam ModeP TMultOne TMatchability needFullFunction) (EVar (Succ Zero))

-- | The original z is one position deeper after x floats past f.
needFullArgument :: Expr
needFullArgument = EVar (Succ (Succ (Succ (Succ Zero))))

type NeedFullEnv = [ETerm threeOneArrows, ETerm TMatchability, ETerm TMatchability]
type NeedFullBound = ETerm TMatchability : NeedFullEnv

-- | The copied f takes its original domain under the same live parent scope.
type NeedFullApplication = EApp (shiftE Zero needFullFunction) needFullArgument

type NeedFullBeforeDeref (mp :: Ty) = ELet mp twoOneArrows needFullFunction (EApp (EVar Zero) needFullArgument)

type NeedFullAfterBeta = ELet TMultOne TMatchability needFullArgument (shiftE (Succ Zero) needFullResult)

-- | Complete the forced and lifted example with an additional result lambda.
testOpenNeedFullAnswer :: Bool
testOpenNeedFullAnswer =
    run TMultOne MOne KMultOne MOOne (SUMult SMRefl) Refl
        && run TMultMany MMany KMultMany MOMany (SUMult SMMany) Refl
  where
    functionTyping :: HasType [] NeedFullBound needFullFunction twoOneArrows
    functionTyping =
        TyLam
            KMultOne
            icrLifted
            KMatchability
            ( TyLam
                KMultOne
                icrLifted
                KMatchability
                (TyApp (TyApp (TyApp (TyVar (EThere (EThere (EThere EHere)))) (TyVar (EThere (EThere EHere)))) (TyVar (EThere EHere))) (TyVar EHere))
                (FreshTyFlag Zero TMatchability Refl)
                (liftedResult KMatchability)
            )
            (FreshTyFlag Zero oneBetaArrow Refl)
            (liftedResult (kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultOne KMatchability KMatchability))

    functionUsage :: LambdaUsage True NeedFullBound needFullFunction twoOneArrows [UMult MOne, UMult MOne, UZero, UZero]
    functionUsage =
        LULam
            MOne
            LambdaOne
            ( LULam
                MOne
                LambdaOne
                (LUApp MOne LambdaOne (LUApp MOne LambdaOne (LUApp MOne LambdaOne (LUVar (EThere (EThere (EThere EHere)))) (LUVar (EThere (EThere EHere)))) (LUVar (EThere EHere))) (LUVar EHere))
                (SUMult SMRefl)
            )
            (SUMult SMRefl)

    argumentTyping :: HasType [] NeedFullEnv (EVar (Succ Zero)) TMatchability
    argumentTyping = TyVar (EThere EHere)

    argumentUse :: TypedUsageOk [] NeedFullEnv (EVar (Succ Zero)) TMatchability [UZero, UMult MOne, UZero]
    argumentUse = TUOVar (Is [ETerm threeOneArrows, ETerm TMatchability, ETerm TMatchability]) (Is (Succ Zero)) (EThere EHere)

    rhsTyping :: HasType [] NeedFullEnv needFullRhs twoOneArrows
    rhsTyping =
        TyApp (TyLam KMultOne icrLifted KMatchability functionTyping (FreshTyFlag Zero twoOneArrows Refl) (liftedResult (kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultOne KMatchability (kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultOne KMatchability KMatchability)))) argumentTyping

    rhsUse :: TypedUsageOk [] NeedFullEnv needFullRhs twoOneArrows [UMult MOne, UMult MOne, UZero]
    rhsUse =
        TUOApp
            (Is MOne)
            MOOne
            (TUOLam (Is MOne) MOOne (Is (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (lambdaTypedUsage (ETerm TMatchability : [ETerm threeOneArrows, ETerm TMatchability, ETerm TMatchability]) needFullFunction functionUsage) (SUMult SMRefl))
            argumentUse

    run ::
        foreach (mp :: Ty) (p :: Mult) ->
        HasKind [] NeedFullEnv mp (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) ->
        MultOfTy (Succ (Succ (Succ Zero))) mp p ->
        SubUsage (UMult MOne) (UMult p) ->
        shiftTy Zero mp :~: mp ->
        Bool
    run mp p kmp grade headBound Refl =
        case (letIndexDec mp needForceBody, letIndexDec TMultOne needFullFunction) of
            (Just initialIndex, Just rhsIndex) ->
                let bodyUse :: TypedUsageOk [] (ETerm twoOneArrows : NeedFullEnv) needForceBody oneBetaArrow [UMult MOne, UZero, UZero, UMult MOne]
                    bodyUse =
                        lambdaTypedUsage
                            [ETerm twoOneArrows, ETerm threeOneArrows, ETerm TMatchability, ETerm TMatchability]
                            needForceBody
                            (LUApp MOne LambdaOne (LUVar EHere) (LUVar (EThere (EThere (EThere EHere)))))
                    rhsStep ::
                        TypedUsageOk [] NeedFullEnv needFullRhs twoOneArrows d ->
                        LiveNeedStep [] NeedFullEnv needFullRhs (ELet TMultOne TMatchability (EVar (Succ Zero)) needFullFunction) twoOneArrows d
                    rhsStep original =
                        case preserveNeedBeta KMatchability rhsTyping original rhsIndex of
                            (target, used, edge) -> case sameLenR (typedUsageLen used) of
                                Is ds -> LiveNeedStep target used (subCtxRefl ds) edge
                 in case preserveNeedSpineForce
                        []
                        [ETerm threeOneArrows, ETerm TMatchability, ETerm TMatchability]
                        mp
                        twoOneArrows
                        needFullRhs
                        (ELet TMultOne TMatchability (EVar (Succ Zero)) needFullFunction)
                        needForceBody
                        (NCApp NCHole (RVar (Succ (Succ (Succ Zero)))))
                        (NeedSpineApp NeedSpineHole)
                        (NCRApp NCRHole)
                        ( TyLet
                            kmp
                            (kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultOne KMatchability (kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultOne KMatchability KMatchability))
                            rhsTyping
                            (TyApp (TyVar EHere) (TyVar (EThere (EThere (EThere EHere)))))
                            (FreshTyFlag Zero oneBetaArrow Refl)
                            initialIndex
                        )
                        (TUOLet (Is p) grade rhsUse bodyUse headBound (letIndexToTermVarOk grade initialIndex))
                        rhsStep of
                        LiveNeedStep forcedTyping forcedUse forceBound forceStep ->
                            case preserveNeedLiftInnerOne
                                []
                                [ETerm threeOneArrows, ETerm TMatchability, ETerm TMatchability]
                                mp
                                twoOneArrows
                                TMatchability
                                (EVar (Succ Zero))
                                needFullFunction
                                needForceBody
                                forcedTyping
                                forcedUse of
                                Nothing -> False
                                Just (LiveNeedStep liftedTyping liftedUse liftBound liftStep) ->
                                    case (subCtxTrans liftBound forceBound, letIndexDec mp (ELet mp twoOneArrows needFullFunction (EApp (shiftE Zero needFullFunction) needFullArgument)), letIndexDec mp (ELet mp twoOneArrows needFullFunction (ELet TMultOne TMatchability needFullArgument (shiftE (Succ Zero) needFullResult)))) of
                                        (prefix@(SCCons (UMult k) _ _ (SCCons (UMult x) _ _ (SCCons (UMult MOne) _ _ SCNil))), Just derefIndex, Just finalIndex) ->
                                            k == p && x == p && replay mp p forceStep liftStep prefix derefIndex finalIndex liftedTyping liftedUse
                                        _ -> False
            _ -> False

    replay ::
        forall forced dLift dStart.
        foreach (mp :: Ty) (p :: Mult) ->
        NeedStep (RLet (eraseTerm needFullRhs) (eraseTerm needForceBody)) forced ->
        NeedStep forced (RLet (RVar (Succ Zero)) (RLet (eraseTerm needFullFunction) (RApp (RVar Zero) (RVar (Succ (Succ (Succ (Succ Zero)))))))) ->
        SubCtx dLift dStart ->
        LetIndexOk mp (ELet mp twoOneArrows needFullFunction NeedFullApplication) ->
        LetIndexOk mp (ELet mp twoOneArrows needFullFunction NeedFullAfterBeta) ->
        HasType [] NeedFullEnv (ELet mp TMatchability (EVar (Succ Zero)) (NeedFullBeforeDeref mp)) oneBetaArrow ->
        TypedUsageOk [] NeedFullEnv (ELet mp TMatchability (EVar (Succ Zero)) (NeedFullBeforeDeref mp)) oneBetaArrow dLift ->
        Bool
    replay mp p forceStep liftStep prefixBudget derefIndex finalIndex liftedTyping liftedUse =
        case (letIndexDec TMultOne (shiftE (Succ Zero) needFullResult), letIndexDec mp (ELet TMultOne TMatchability needFullArgument (shiftE (Succ Zero) needFullResult))) of
            (Just betaIndex, Just childIndex) ->
                case stepNeedLetBody
                    []
                    [ETerm threeOneArrows, ETerm TMatchability, ETerm TMatchability]
                    TMatchability
                    (ELet mp twoOneArrows needFullFunction (EApp (EVar Zero) needFullArgument))
                    liftedTyping
                    (NeedBodyLive liftedUse)
                    derefIndex
                    ( stepNeedDeref
                        []
                        [ETerm TMatchability, ETerm threeOneArrows, ETerm TMatchability, ETerm TMatchability]
                        twoOneArrows
                        needFullFunction
                        (EApp (EVar Zero) needFullArgument)
                        (NCApp NCHole (RVar (Succ (Succ (Succ (Succ Zero))))))
                        (NeedSpineApp NeedSpineHole)
                        (NCRApp NCRHole)
                        RVLam
                    ) of
                    Just (NeedBodyStep derefTyping derefUse derefBudget@(SCCons (UMult k) _ _ (SCCons (UMult x) _ _ (SCCons (UMult MOne) _ _ SCNil))) derefStep) ->
                        case stepNeedLetBody
                            []
                            [ETerm threeOneArrows, ETerm TMatchability, ETerm TMatchability]
                            TMatchability
                            (ELet mp twoOneArrows needFullFunction (EApp (shiftE Zero needFullFunction) needFullArgument))
                            derefTyping
                            derefUse
                            finalIndex
                            ( \typing used ->
                                stepNeedLetBody
                                    []
                                    [ETerm TMatchability, ETerm threeOneArrows, ETerm TMatchability, ETerm TMatchability]
                                    twoOneArrows
                                    (EApp (shiftE Zero needFullFunction) needFullArgument)
                                    typing
                                    used
                                    childIndex
                                    (\typedBeta usedBeta -> Just (stepNeedBeta KMatchability typedBeta usedBeta betaIndex))
                            ) of
                            Just (NeedBodyStep _ finalUse finalBudget betaStep) ->
                                k == p
                                    && x == p
                                    && expectedFinal p finalUse
                                    && isNothing
                                        ( stepNeedLetBody
                                            []
                                            [ETerm threeOneArrows, ETerm TMatchability, ETerm TMatchability]
                                            TMatchability
                                            (ELet mp twoOneArrows needFullFunction (EApp (EVar Zero) needFullArgument))
                                            liftedTyping
                                            (NeedBodyLive liftedUse)
                                            derefIndex
                                            (\_ _ -> Nothing)
                                        )
                                    && completeNeedAnswer p prefixBudget derefBudget finalBudget forceStep liftStep derefStep betaStep
                            _ -> False
                    _ -> False
            _ -> False

    expectedFinal ::
        Mult ->
        NeedBodyUse [] NeedFullEnv (ELet mp TMatchability (EVar (Succ Zero)) (ELet mp twoOneArrows needFullFunction NeedFullAfterBeta)) oneBetaArrow d ->
        Bool
    expectedFinal MOne (NeedBodyLet _ MOOne _ (NeedBodySpent _) _ _) = True
    expectedFinal MMany (NeedBodyLet _ MOMany _ (NeedBodyLet _ MOMany _ (NeedBodyLive (TUOLet _ MOOne _ _ _ _)) _ _) _ _) = True
    expectedFinal _ _ = False

-- | The four erased edges agree on their endpoints and reach a lambda answer.
completeNeedAnswer ::
    Mult ->
    SubCtx dLift dStart ->
    SubCtx dDeref dLift ->
    SubCtx dFinal dDeref ->
    NeedStep (RLet (eraseTerm needFullRhs) (eraseTerm needForceBody)) forced ->
    NeedStep forced lifted ->
    NeedStep lifted dereferenced ->
    NeedStep dereferenced (RLet x (RLet f (RLet y (RLam b)))) ->
    Bool
completeNeedAnswer p liftBudget derefBudget finalBudget forceStep liftStep derefStep betaStep =
    case subCtxTrans finalBudget (subCtxTrans derefBudget liftBudget) of
        SCCons k oldK _ (SCCons x oldX _ (SCCons z oldZ _ SCNil)) ->
            case needStepTarget (RLet (eraseTerm needFullRhs) (eraseTerm needForceBody)) forceStep of
                Is forced -> case needStepTarget forced liftStep of
                    Is lifted -> case needStepTarget lifted derefStep of
                        Is dereferenced -> case needStepTarget dereferenced betaStep of
                            Is final ->
                                case needSound
                                    (RLet (eraseTerm needFullRhs) (eraseTerm needForceBody))
                                    final
                                    (StarStep forceStep (StarStep liftStep (StarStep derefStep (StarStep betaStep StarRefl))))
                                    (AnsLet (AnsLet (AnsLet (AnsVal RVLam)))) of
                                    NeedSoundResult _ RVLam _ ->
                                        k == UMult p
                                            && oldK == UMult p
                                            && x == UMult p
                                            && oldX == UMult p
                                            && z == UMult MOne
                                            && oldZ == UMult MOne
        _ -> False

-- | Actually demanding the old slot under the inner let charges it once.
testNestedNeedScope :: Bool
testNestedNeedScope =
    case letBodySpineErases
        Zero
        (ELet TMultOne TMatchability (EVar (Succ Zero)) (EApp (EVar (Succ Zero)) (EVar Zero)))
        (NCLet (RVar (Succ Zero)) (NCApp NCHole (RVar Zero)))
        (LetSpineLet (LetSpineApp LetSpineVar)) of
        Refl -> case letIndexDec TMultOne (EApp (EVar (Succ Zero)) (EVar Zero)) of
            Nothing -> False
            Just index ->
                case checkTypedUsage
                    []
                    [ETerm oneBetaArrow, ETerm TMatchability]
                    (ELet TMultOne TMatchability (EVar (Succ Zero)) (EApp (EVar (Succ Zero)) (EVar Zero)))
                    ( TyLet
                        KMultOne
                        KMatchability
                        (TyVar (EThere EHere))
                        (TyApp (TyVar (EThere EHere)) (TyVar EHere))
                        (FreshTyFlag Zero TMatchability Refl)
                        index
                    ) of
                    Just (CheckedTypedUsage [UMult MOne, UMult MOne] _) -> True
                    _ -> False

-- | The demanded value crosses two RHS frames at the same lexical depth.
testNestedNeedRhsScope :: Bool
testNestedNeedRhsScope =
    case letBodySpineErases
        Zero
        (ELet TMultMany TMatchability (EVar Zero) (ELet TMultOne TMatchability (EVar Zero) (EVar Zero)))
        (NCLetRhs NCHole (NCLetRhs NCHole NCHole))
        (LetSpineRhs LetSpineVar (LetSpineRhs LetSpineVar LetSpineVar)) of
        Refl -> case letIndexDec TMultOne (EVar Zero) of
            Nothing -> False
            Just index ->
                case checkTypedUsage
                    []
                    [ETerm TMatchability]
                    (ELet TMultMany TMatchability (EVar Zero) (ELet TMultOne TMatchability (EVar Zero) (EVar Zero)))
                    ( TyLet
                        KMultMany
                        KMatchability
                        (TyVar EHere)
                        (TyLet KMultOne KMatchability (TyVar EHere) (TyVar EHere) (FreshTyFlag Zero TMatchability Refl) index)
                        (FreshTyFlag Zero TMatchability Refl)
                        LetIndexMany
                    ) of
                    Just (CheckedTypedUsage [UMult MMany] _) -> True
                    _ -> False

-- | A second reference in the operand violates the live One let's usage.
testNeedAppDerefOveruse :: Bool
testNeedAppDerefOveruse =
    let value = ELam ModeP TMultOne TMatchability (EVar Zero)
        body = EApp (EVar Zero) (EApp (EVar Zero) (EMatch Matchable))
        oneLet = ELet TMultOne oneBetaArrow value body
        manyLet = ELet TMultMany oneBetaArrow value body
     in case (checkClosed [] oneLet, checkClosed [] manyLet) of
            (Just (Checked _ _ typedOne), Just (Checked _ _ typedMany)) ->
                isNothing (checkTypedUsageClosed [] oneLet typedOne) && isJust (checkTypedUsageClosed [] manyLet typedMany)
            _ -> False

-- | The second argument has grade Many; the first and third have grade One.
needSpineTail :: Ty
needSpineTail = TArr ModeP unmatchableTy TMultMany (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability oneBetaArrow

-- | The type of the evaluated closure in the three-frame test.
needSpineArrow :: Ty
needSpineArrow = TArr ModeP unmatchableTy TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability needSpineTail

-- | Each operand has its own slot after the two function slots.
needSpineBody :: Expr
needSpineBody = EApp (EApp (EApp (EVar Zero) (EVar (Succ (Succ Zero)))) (EVar (Succ (Succ (Succ Zero))))) (EVar (Succ (Succ (Succ (Succ Zero)))))

-- | The actual erased application spine in operand order.
needSpineCtx :: NeedCtx
needSpineCtx = NCApp (NCApp (NCApp NCHole (RVar (Succ (Succ Zero)))) (RVar (Succ (Succ (Succ Zero))))) (RVar (Succ (Succ (Succ (Succ Zero)))))

-- | Open context for the value and three distinct operands.
type NeedSpineEnv = [ETerm needSpineArrow, ETerm TMatchability, ETerm TMatchability, ETerm TMatchability]

-- | The thunk and three operands retain their separate One/Many/One charges.
testNeedSpineDeref :: Bool
testNeedSpineDeref =
    let valueTyping :: HasType [] NeedSpineEnv oneBetaBody needSpineArrow
        valueTyping = TyLam KMultOne icrLifted KMatchability (TyApp (TyVar (EThere EHere)) (TyVar EHere)) (FreshTyFlag Zero needSpineTail Refl) (liftedResult (kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultMany KMatchability (kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultOne KMatchability KMatchability)))
        bodyTyping :: HasType [] (ETerm needSpineArrow : NeedSpineEnv) needSpineBody TMatchability
        bodyTyping =
            TyApp
                (TyApp (TyApp (TyVar EHere) (TyVar (EThere (EThere EHere)))) (TyVar (EThere (EThere (EThere EHere)))))
                (TyVar (EThere (EThere (EThere (EThere EHere)))))
        valueUsage :: LambdaUsage True NeedSpineEnv oneBetaBody needSpineArrow [UMult MOne, UZero, UZero, UZero]
        valueUsage = LULam MOne LambdaOne (LUApp MOne LambdaOne (LUVar (EThere EHere)) (LUVar EHere)) (SUMult SMRefl)
        bodyUsage :: LambdaUsage True (ETerm needSpineArrow : NeedSpineEnv) needSpineBody TMatchability [UMult MOne, UZero, UMult MOne, UMult MMany, UMult MOne]
        bodyUsage =
            LUApp
                MOne
                LambdaOne
                (LUApp MMany LambdaMany (LUApp MOne LambdaOne (LUVar EHere) (LUVar (EThere (EThere EHere)))) (LUVar (EThere (EThere (EThere EHere)))))
                (LUVar (EThere (EThere (EThere (EThere EHere)))))
        kind = kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultOne KMatchability (kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultMany KMatchability (kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultOne KMatchability KMatchability))
     in case letIndexDec TMultOne needSpineBody of
            Nothing -> False
            Just index ->
                case preserveNeedSpineDeref
                    []
                    [ETerm needSpineArrow, ETerm TMatchability, ETerm TMatchability, ETerm TMatchability]
                    needSpineArrow
                    oneBetaBody
                    needSpineBody
                    (NCApp (NCApp (NCApp NCHole (RVar (Succ (Succ Zero)))) (RVar (Succ (Succ (Succ Zero))))) (RVar (Succ (Succ (Succ (Succ Zero))))))
                    (NeedSpineApp (NeedSpineApp (NeedSpineApp NeedSpineHole)))
                    (NCRApp (NCRApp (NCRApp NCRHole)))
                    (TyLet KMultOne kind valueTyping bodyTyping (FreshTyFlag Zero TMatchability Refl) index)
                    valueUsage
                    bodyUsage
                    RVLam of
                    (TUOLet _ MOOne _ _ _ _, SpentOneLet RVLam targetTyping _, step) ->
                        case needStepTarget (RLet (eraseTerm oneBetaBody) (eraseTerm needSpineBody)) step of
                            Is target ->
                                target == RLet (eraseTerm oneBetaBody) (fillNeedCtx needSpineCtx (eraseTerm (shiftE Zero oneBetaBody)))
                                    && isNothing
                                        ( checkTypedUsage
                                            []
                                            [ETerm needSpineArrow, ETerm TMatchability, ETerm TMatchability, ETerm TMatchability]
                                            (ELet TMultOne needSpineArrow oneBetaBody (replaceNeedHead needSpineBody (shiftE Zero oneBetaBody)))
                                            targetTyping
                                        )

-- | The second use remains in the lazy operand of the copied function.
manyNeedSpineBody :: Expr
manyNeedSpineBody = EApp (EVar Zero) (EApp (EVar Zero) openNeedOperand)

-- | A Many dereference keeps the RHS live and leaves its second use intact.
testManyNeedSpineDeref :: Bool
testManyNeedSpineDeref =
    let valueTyping :: HasType [] [ETerm oneBetaArrow, ETerm TMatchability] oneBetaBody oneBetaArrow
        valueTyping = TyLam KMultOne icrLifted KMatchability (TyApp (TyVar (EThere EHere)) (TyVar EHere)) (FreshTyFlag Zero TMatchability Refl) (liftedResult KMatchability)
        bodyTyping :: HasType [] [ETerm oneBetaArrow, ETerm oneBetaArrow, ETerm TMatchability] manyNeedSpineBody TMatchability
        bodyTyping = TyApp (TyVar EHere) (TyApp (TyVar EHere) (TyVar (EThere (EThere EHere))))
        valueUsage :: LambdaUsage True [ETerm oneBetaArrow, ETerm TMatchability] oneBetaBody oneBetaArrow [UMult MOne, UZero]
        valueUsage = LULam MOne LambdaOne (LUApp MOne LambdaOne (LUVar (EThere EHere)) (LUVar EHere)) (SUMult SMRefl)
        bodyUsage :: LambdaUsage True [ETerm oneBetaArrow, ETerm oneBetaArrow, ETerm TMatchability] manyNeedSpineBody TMatchability [UMult MMany, UZero, UMult MOne]
        bodyUsage = LUApp MOne LambdaOne (LUVar EHere) (LUApp MOne LambdaOne (LUVar EHere) (LUVar (EThere (EThere EHere))))
        kind = kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultOne KMatchability KMatchability
     in case preserveManyNeedSpineDeref
            []
            [ETerm oneBetaArrow, ETerm TMatchability]
            oneBetaArrow
            oneBetaBody
            manyNeedSpineBody
            (NCApp NCHole (RApp (RVar Zero) (RVar (Succ (Succ Zero)))))
            (NeedSpineApp NeedSpineHole)
            (NCRApp NCRHole)
            (TyLet KMultMany kind valueTyping bodyTyping (FreshTyFlag Zero TMatchability Refl) LetIndexMany)
            valueUsage
            bodyUsage
            RVLam of
            (TUOLet _ MOMany _ _ _ _, (targetTyping, TUOLet _ MOMany _ rest _ _, SCCons captured sourceCaptured _ (SCCons argument sourceArgument _ SCNil)), step) ->
                case (typedUsageLen rest, needStepTarget (RLet (eraseTerm oneBetaBody) (eraseTerm manyNeedSpineBody)) step) of
                    (SameLenCons _ remaining _, Is target) ->
                        remaining == UMult MOne
                            && captured == UMult MMany
                            && sourceCaptured == UMult MMany
                            && argument == UMult MOne
                            && sourceArgument == UMult MOne
                            && target == RLet (eraseTerm oneBetaBody) (RApp (eraseTerm (shiftE Zero oneBetaBody)) (RApp (RVar Zero) (RVar (Succ (Succ Zero)))))
                            && isJust
                                ( checkTypedUsage
                                    []
                                    [ETerm oneBetaArrow, ETerm TMatchability]
                                    (ELet TMultMany oneBetaArrow oneBetaBody (replaceNeedHead manyNeedSpineBody (shiftE Zero oneBetaBody)))
                                    targetTyping
                                )

-- | Reusing the demanded closure in the third operand violates One usage.
testNeedSpineDerefOveruse :: Bool
testNeedSpineDerefOveruse =
    let extraUse = EApp (EApp (EApp (EVar Zero) (EMatch Matchable)) (EMatch Unmatchable)) (EMatch Matchable)
        body = EApp (EApp (EApp (EVar Zero) (EMatch Matchable)) (EMatch Unmatchable)) extraUse
        oneLet = ELam ModeP TMultMany needSpineArrow (ELet TMultOne needSpineArrow oneBetaBody body)
        manyLet = ELam ModeP TMultMany needSpineArrow (ELet TMultMany needSpineArrow oneBetaBody body)
     in case (checkClosed [] oneLet, checkClosed [] manyLet) of
            (Just (Checked _ _ typedOne), Just (Checked _ _ typedMany)) ->
                isNothing (checkTypedUsageClosed [] oneLet typedOne) && isJust (checkTypedUsageClosed [] manyLet typedMany)
            _ -> False

{- | The ordinary One application can use the binder in a type argument.
The allocation rule requires a let premise that this body fails.
-}
testNeedAllocationIndexRefusal :: Bool
testNeedAllocationIndexRefusal =
    let polyTy = TAll ModeP unmatchableTy (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMatchability) oneBetaArrow
        body = EApp linLetTermVarBody (EVar Zero)
        arg = EMatch Matchable
        source = ELam ModeP TMultOne polyTy (EApp (ELam ModeP TMultOne TMatchability body) arg)
        target = ELam ModeP TMultOne polyTy (ELet TMultOne TMatchability arg body)
     in case checkClosed [] source of
            Just (Checked _ _ typed) ->
                isJust (checkTypedUsageClosed [] source typed)
                    && isNothing (letIndexDec TMultOne body)
                    && isNothing (checkClosed [] target)
            Nothing -> False

-- | The function capture uses each of its two arguments once.
twoOneArrows :: Ty
twoOneArrows = TArr ModeP (TTm (EMatch Unmatchable)) TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability oneBetaArrow

-- | First substitute the One function through a Many binder, then apply that binder.
manyCopySource :: Expr
manyCopySource =
    EApp
        ( EApp
            ( ELam
                ModeP
                TMultOne
                twoOneArrows
                ( ELam
                    ModeP
                    TMultMany
                    TMatchability
                    (EApp (EApp (EVar (Succ Zero)) (EVar Zero)) (EVar Zero))
                )
            )
            (EVar (Succ Zero))
        )
        (EVar Zero)

-- | A trace preserves the function capture and records the copied variable as Many.
testOpenManyCopy :: Bool
testOpenManyCopy =
    let sourceTyping :: HasType [] [ETerm TMatchability, ETerm twoOneArrows] manyCopySource TMatchability
        sourceTyping =
            TyApp
                ( TyApp
                    ( TyLam
                        KMultOne
                        icrLifted
                        (kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultOne KMatchability (kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultOne KMatchability KMatchability))
                        ( TyLam
                            KMultMany
                            icrLifted
                            KMatchability
                            (TyApp (TyApp (TyVar (EThere EHere)) (TyVar EHere)) (TyVar EHere))
                            (FreshTyFlag Zero TMatchability Refl)
                            (liftedResult KMatchability)
                        )
                        ( FreshTyFlag
                            Zero
                            (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability)
                            Refl
                        )
                        (liftedResult (kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultMany KMatchability KMatchability))
                    )
                    (TyVar (EThere EHere))
                )
                (TyVar EHere)
        sourceUsage :: LambdaUsage True [ETerm TMatchability, ETerm twoOneArrows] manyCopySource TMatchability [UMult MMany, UMult MOne]
        sourceUsage =
            LUApp
                MMany
                LambdaMany
                ( LUApp
                    MOne
                    LambdaOne
                    ( LULam
                        MOne
                        LambdaOne
                        ( LULam
                            MMany
                            LambdaMany
                            (LUApp MOne LambdaOne (LUApp MOne LambdaOne (LUVar (EThere EHere)) (LUVar EHere)) (LUVar EHere))
                            (SUMult SMRefl)
                        )
                        (SUMult SMRefl)
                    )
                    (LUVar (EThere EHere))
                )
                (LUVar EHere)
     in case preserveLambdaSteps
            []
            [ETerm TMatchability, ETerm twoOneArrows]
            manyCopySource
            WfDeclsNil
            sourceTyping
            sourceUsage
            (StarStep (SAppL SBeta) (StarStep SBeta StarRefl)) of
            LambdaStepResult
                (TyApp (TyApp (TyVar (EThere EHere)) (TyVar EHere)) (TyVar EHere))
                (LUApp MOne LambdaOne (LUApp MOne LambdaOne (LUVar (EThere EHere)) (LUVar EHere)) (LUVar EHere))
                (SCCons (UMult MMany) (UMult MMany) _ (SCCons (UMult MOne) (UMult MOne) _ SCNil)) -> True
            LambdaStepResult _ _ _ -> False

-- | An unused worker must not spend any usage on its own capture.
testOpenManyLet :: Bool
testOpenManyLet =
    let sourceTyping :: HasType [] [ETerm TMatchability, ETerm TMatchability] manyLetSource TMatchability
        sourceTyping =
            TyLet
                KMultMany
                KMatchability
                (TyVar (EThere EHere))
                (TyVar (EThere EHere))
                (FreshTyFlag Zero TMatchability Refl)
                LetIndexMany
        sourceUsage :: LambdaChain [ETerm TMatchability, ETerm TMatchability] manyLetSource TMatchability [UMult MOne, UMult MMany]
        sourceUsage = LambdaLet (LUVar (EThere EHere)) (LambdaEntry (LUVar (EThere EHere))) (SUZeroMany SMRefl)
     in case preserveLambdaChainStep [] [ETerm TMatchability, ETerm TMatchability] manyLetSource WfDeclsNil sourceTyping sourceUsage SLet of
            LambdaChainResult
                (TyVar EHere)
                (LambdaEntry (LUVar EHere))
                (SCCons (UMult MOne) (UMult MOne) _ (SCCons UZero (UMult MMany) (SUZeroMany _) SCNil)) -> True
            LambdaChainResult _ _ _ -> False

-- | The RHS and the entry use different variables from the outer context.
manyLetSource :: Expr
manyLetSource = ELet TMultMany TMatchability (EVar (Succ Zero)) (EVar (Succ Zero))

-- | The second worker captures the first. Its Many argument is unused.
manyLetChain :: Expr
manyLetChain =
    ELet
        TMultMany
        oneBetaArrow
        (ELam ModeP TMultOne TMatchability (EVar Zero))
        ( ELet
            TMultMany
            (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) oneBetaArrow oneBetaArrow)
            (ELam ModeP TMultMany oneBetaArrow (EVar (Succ Zero)))
            (EApp (EVar Zero) (EVar (Succ Zero)))
        )

-- | Verify both opaque lets, then the ordinary Many beta step in the entry.
testManyLetChain :: Bool
testManyLetChain = case checkClosed [] manyLetChain of
    Just (Checked wf _ typed) -> case checkTypedUsageClosed [] manyLetChain typed of
        Just usage -> case checkLambdaChain usage of
            Just batch -> case stepOf [] NoRoles manyLetChain of
                Just (Stepped first s1) -> case stepOf [] NoRoles first of
                    Just (Stepped second s2) -> case stepOf [] NoRoles second of
                        Just (Stepped _ s3) -> case (s1, s2, s3) of
                            (SLet, SLet, SBeta) ->
                                case preserveLambdaChainSteps [] [] manyLetChain wf typed batch (StarStep s1 (StarStep s2 (StarStep s3 StarRefl))) of
                                    LambdaChainResult (TyLam _ _ _ (TyVar EHere) _ _) (LambdaEntry (LULam MOne LambdaOne (LUVar EHere) _)) SCNil -> True
                                    LambdaChainResult _ _ _ -> False
                            _ -> False
                        Nothing -> False
                    Nothing -> False
                Nothing -> False
            Nothing -> False
        Nothing -> False
    Nothing -> False

-- | Force call-by-need single-use theorem: @NBeta@ then @NDeref@ lands in 'NULetSpent'.
testCallByNeedSingleUse :: Bool
testCallByNeedSingleUse = case singleUseLinearThunk of
    SingleUseTrace (NULetSpent _ (RVCon ReadyEnd) _ _ SUZero) _ -> True
    SingleUseTrace _ _ -> False

-- | Minimal single-datatype @Nat@ signature for retained 'foreach' selector tests.
natOnlySig :: LinSig
natOnlySig = (MkLinCon [] [] : MkLinCon (TagTm : []) (MkLinField MOne (LCon Zero) : []) : []) : []

-- | Closed existential @Nat@ package witness for 'testCloseFramesUsage' and 'testPlugErasureUsage'.
testPkgExpr :: Expr
testPkgExpr = EPack (TCon Zero) (TCon Zero) (ECon Zero Zero [] [] [] [] [])

-- | Force closing one suspended existential frame via 'closeFramesUsageOk'.
testCloseFramesUsage :: Bool
testCloseFramesUsage =
    let dp :: UsageOk natOnlySig [] testPkgExpr (LExists (LCon Zero)) []
        dp = UPack (UCon LHere LHere (FUsNil (Is [])))
        body :: NeedUsageOk (eraseLinSig natOnlySig) (eraseLEnv [LETerm (LCon Zero), LEIrrel]) (RVar Zero) (LCon (Succ Zero)) [UMult MOne, UZero]
        body = NUVar (Is (eraseLEnv [LETerm (LCon Zero), LEIrrel])) (Is Zero) LHere
        frames :: FramesUsageOk natOnlySig [LETerm (LCon Zero), LEIrrel] [] [testPkgExpr] [UMult MOne, UZero] []
        frames = FramesCons (Is MOne) dp (SUMult SMRefl) SUZero (FramesNil SameLenNil)
     in case closeFramesUsageOk natOnlySig (testPkgExpr : []) frames body (subCtxRefl (UMult MOne : UZero : [])) of
            NeedStepResult _ (NUCon _ LHere (RFUsNil (Is []))) SCNil -> True
            NeedStepResult _ _ _ -> False

-- | Force graded observer plugging erasure agreement via 'plugErasureUsageOk'.
testPlugErasureUsage :: Bool
testPlugErasureUsage =
    let dp :: UsageOk natOnlySig [] testPkgExpr (LExists (LCon Zero)) []
        dp = UPack (UCon LHere LHere (FUsNil (Is [])))
        de :: UsageOk natOnlySig [LETerm (LCon Zero), LEIrrel] (EVar Zero) (LCon Zero) [UMult MOne, UZero]
        de = UVar (Is [LETerm (LCon Zero), LEIrrel]) (Is Zero) LHere
        dframe :: UsageOk natOnlySig [LETerm (LCon Zero)] (ECon Zero (Succ Zero) [] [TagTm] [] [] [EVar Zero]) (LCon Zero) [UMult MOne]
        dframe = UCon LHere (LThere LHere) (FUsTm (Is MOne) (UVar (Is [LETerm (LCon Zero)]) (Is Zero) LHere) (FUsNil (Is [LETerm (LCon Zero)])))
     in case plugErasureUsageOk natOnlySig testPkgExpr (EVar Zero) (ECon Zero (Succ Zero) [] (TagTm : []) [] [] (EVar Zero : [])) MOne dp de (SUMult SMRefl) SUZero dframe of
            NeedStepResult _ (NUCon _ (LThere LHere) (RFUsTm (Is MOne) (NUCon _ LHere (RFUsNil (Is []))) (RFUsNil (Is [])))) SCNil -> True
            NeedStepResult _ _ _ -> False

-- | Force call-by-need reusable @MMany@ binding surviving 'NDeref' while staying 'NULetLive'.
testCallByNeedReusableMany :: Bool
testCallByNeedReusableMany =
    let natCon = LThere (LThere (LThere LHere))
        dIdVal :: NeedUsageOk (eraseLinSig LinTestSig) [] (RLam (RVar Zero)) (LArr MOne (LCon (Succ dNat)) (LCon (Succ dNat))) []
        dIdVal = NULam (NUVar (Is [LETerm (LCon (Succ dNat))]) (Is Zero) LHere) (SUMult SMRefl)
        dBody2 ::
            NeedUsageOk
                (eraseLinSig LinTestSig)
                [LETerm (LArr MOne (LCon (Succ dNat)) (LCon (Succ dNat)))]
                (RApp (RVar Zero) (RApp (RVar Zero) (RCon (Succ dNat) Zero [] [])))
                (LCon (Succ dNat))
                [UMult MMany]
        dBody2 =
            NUApp
                (Is MOne)
                (NUVar (Is [LETerm (LArr MOne (LCon (Succ dNat)) (LCon (Succ dNat)))]) (Is Zero) LHere)
                ( NUApp
                    (Is MOne)
                    (NUVar (Is [LETerm (LArr MOne (LCon (Succ dNat)) (LCon (Succ dNat)))]) (Is Zero) LHere)
                    (NUCon natCon LHere (RFUsNil (Is [LETerm (LArr MOne (LCon (Succ dNat)) (LCon (Succ dNat)))])))
                )
        dLet2 ::
            NeedUsageOk
                (eraseLinSig LinTestSig)
                []
                (RLet (RLam (RVar Zero)) (RApp (RVar Zero) (RApp (RVar Zero) (RCon (Succ dNat) Zero [] []))))
                (LCon (Succ dNat))
                []
        dLet2 = NULetLive (Is MMany) dIdVal dBody2 (SUMult SMRefl)
     in case needUsagePreserve
            (RLet (RLam (RVar Zero)) (RApp (RVar Zero) (RApp (RVar Zero) (RCon (Succ dNat) Zero [] []))))
            dLet2
            (NDeref (Is (NCApp NCHole (RApp (RVar Zero) (RCon (Succ dNat) Zero [] [])))) RVLam (NCRApp NCRHole)) of
            NeedStepResult _ (NULetLive (Is MMany) _ _ _) SCNil -> True
            NeedStepResult _ _ _ -> False

-- | One closed datatype with one nullary constructor.
type NeedCaseSig = [MkDecl [] [MkCon []]]

-- | The selected constructor of the test datatype.
type NeedCaseUnit = ECon Zero Zero [] [] [] [] []

-- | An ordinary case that selects the same constructor.
type NeedCaseRedex = ECase TMultOne NeedCaseUnit (TCon Zero) [NeedCaseUnit]

-- | The result of the constructor case has the original datatype.
needCaseUnitTyping :: HasType NeedCaseSig [] NeedCaseUnit (TCon Zero)
needCaseUnitTyping = TyCon (LookupAlg LHere AlgInd) LHere KArgsNil SlotsNil

-- | The source expression of the shared case step.
needCaseRedexTyping :: HasType NeedCaseSig [] NeedCaseRedex (TCon Zero)
needCaseRedexTyping =
    TyCase
        KMultOne
        needCaseUnitTyping
        (LookupAlg LHere AlgInd)
        KArgsNil
        (liftedResult (KCon LHere))
        (AltsCons SlotMultsNil needCaseUnitTyping AltsNil)

-- | Reuse the same nullary constructor step under either outer case.
needCaseUnitStep :: LiveNeedStep NeedCaseSig [] NeedCaseRedex NeedCaseUnit (TCon Zero) []
needCaseUnitStep = LiveNeedStep needCaseUnitTyping (TUOCon (LookupAlg LHere AlgInd) LHere (TSUNil (Is []))) SCNil (NCase ReadyEnd LHere)

-- | Preserve the arms of an ordinary constructor case.
testNeedCaseScrut :: Bool
testNeedCaseScrut =
    case preserveNeedCaseScrut
        MOne
        KMultOne
        MOOne
        (LookupAlg LHere AlgInd)
        KArgsNil
        (liftedResult (KCon LHere))
        (AltsCons SlotMultsNil needCaseUnitTyping AltsNil)
        (TAUOne SlotMultsNil (TUOCon (LookupAlg LHere AlgInd) LHere (TSUNil (Is []))))
        needCaseUnitStep of
        LiveNeedStep (TyCase _ (TyCon _ LHere _ _) _ _ _ (AltsCons _ (TyCon _ LHere _ _) AltsNil)) (TUOCase _ MOOne _ _ _) SCNil (NCaseScrut (NCase ReadyEnd LHere)) -> True

-- | The retained arm keeps the original index. Its scrutinee changes.
testNeedCaseRScrut :: Bool
testNeedCaseRScrut =
    let idx = KTm (toIrrel needCaseRedexTyping) (liftedResult (KCon LHere)) Refl
        oldLink = CRefl idx
        newLink = CStep (SCase ReadyEnd LHere) (toIrrel needCaseUnitTyping) (toIrrel needCaseRedexTyping)
        arm = TyCoLam (WRKBind (wfKTyLifted (KCon LHere))) (WRKBind (wfKTyLifted (KCon LHere))) idx (KPro (LookupAlg LHere AlgInd) KArgsNil LHere FieldsOfNil KFieldsNil) KMatchability TyMatch
        armUse = TUOCoLam (Is (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TCon Zero))) (Is (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TCon Zero))) (TUOMatch (Is [ECoer (TTm (ECase TMultOne (ECon Zero Zero [] [] [] [] []) (TCon Zero) [ECon Zero Zero [] [] [] [] []])) (TPro Zero Zero [] [])])) SUZero
     in case preserveNeedCaseRScrut
            MOne
            KMultOne
            MOOne
            (LookupAlg LHere AlgInd)
            KArgsNil
            idx
            oldLink
            newLink
            KMatchability
            (AltsRCons FieldsOfNil FieldMultsNil arm AltsRNil)
            (TARUOne FieldsOfNil FieldMultsNil armUse)
            needCaseUnitStep of
            LiveNeedStep
                (TyCaseR _ (TyCon _ LHere _ _) _ (CTrans (CRefl _) (CStep (SCase ReadyEnd LHere) _ _)) _ _ _ (AltsRCons _ _ (TyCoLam _ _ _ _ _ TyMatch) AltsRNil))
                (TUOCaseR _ MOOne _ _ _)
                SCNil
                (NCaseRScrut (NCase ReadyEnd LHere)) -> True
            _ -> False

-- | Both the scrutinee and the unchanged branches charge an open slot.
testNeedCaseMatchScrut :: Bool
testNeedCaseMatchScrut =
    let scrut =
            LiveNeedStep
                (TyVar EHere)
                (TUOVar (Is [ETerm TMatchability, ETerm TMatchability]) (Is Zero) EHere)
                (subCtxRefl [UMult MOne, UZero])
                (NCase ReadyEnd LHere) ::
                LiveNeedStep
                    []
                    [ETerm TMatchability, ETerm TMatchability]
                    (ECaseMatch (EMatch Matchable) TMatchability (EVar Zero) (EVar Zero))
                    (EVar Zero)
                    TMatchability
                    [UMult MOne, UZero]
        branch = TyVar (EThere EHere)
        branchUse = TUOVar (Is [ETerm TMatchability, ETerm TMatchability]) (Is (Succ Zero)) (EThere EHere)
     in case preserveNeedCaseMatchScrut MOne (liftedResult KMatchability) branch branch branchUse branchUse scrut of
            LiveNeedStep
                (TyCaseMatch (TyVar EHere) _ (TyVar (EThere EHere)) (TyVar (EThere EHere)))
                (TUOCaseMatch _ _ _ _)
                (SCCons (UMult MOne) (UMult MOne) _ (SCCons (UMult MOne) (UMult MOne) _ SCNil))
                (NCaseScrut (NCase ReadyEnd LHere)) -> True
            _ -> False

-- | Keep the literal key and both arms while stepping a typed scrutinee.
testNeedCaseLitScrut :: Bool
testNeedCaseLitScrut =
    case checkTypedUsage
        []
        []
        (ECaseMatch (EMatch Matchable) (TPrim PInt) (ELit (LInt (Nonnegative BZero))) (ELit (LInt (Nonnegative (B1 BZero)))))
        (TyCaseMatch TyMatch (primitiveResult PInt) TyLit TyLit) of
        Just (CheckedTypedUsage [] _) ->
            let scrut =
                    LiveNeedStep TyLit (TUOLit (Is [])) SCNil (NCase ReadyEnd LHere) ::
                        LiveNeedStep
                            []
                            []
                            (ECaseMatch (EMatch Matchable) (TPrim PInt) (ELit (LInt (Nonnegative BZero))) (ELit (LInt (Nonnegative (B1 BZero)))))
                            (ELit (LInt (Nonnegative BZero)))
                            (TPrim PInt)
                            []
                armUse = TUOVar (Is [ETerm (TPrim PInt)]) (Is Zero) EHere
             in case preserveNeedCaseLitScrut
                    MOne
                    (primitiveResult PInt)
                    (Refl :: validKeys PInt [LInt (Nonnegative BZero)] :~: True)
                    (LBCons (TyVar EHere) LBNil)
                    (TyVar EHere)
                    (TLUCons armUse (SUMult SMRefl) (TLUNil armUse (SUMult SMRefl)))
                    scrut of
                    LiveNeedStep
                        (TyCaseLit TyLit _ Refl (LBCons (TyVar EHere) LBNil) (TyVar EHere))
                        (TUOCaseLit _ _ _)
                        SCNil
                        (NCaseLitScrut (NCase ReadyEnd LHere)) -> True
                    _ -> False
        _ -> False

-- | Skip an erased type, a lazy field, and a ready primitive before floating.
testNeedLiftStrictField :: Bool
testNeedLiftStrictField =
    case Is [SEx (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))), SField TMultOne TMatchability, SPrimField PInt, SPrimField PInt, SPrimField PInt] of
        Is slots -> case Is [MkDecl [] [MkCon slots]] of
            Is sig -> case Is [ETerm (TPrim PInt), ETerm TMatchability, ETerm (TArr ModeP (TTm (EMatch Unmatchable)) TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepScalar SIntRep)) TMatchability (TPrim PInt)), ETerm TMatchability, EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))] of
                Is g ->
                    let rhs = EVar (Succ (Succ (Succ Zero)))
                        body = EApp (EVar (Succ (Succ (Succ Zero)))) (EVar Zero)
                        ready = ELit (LInt (Nonnegative (B1 BZero)))
                        focus = ELet TMultOne TMatchability rhs body
                        typedRhs = TyVar (EThere (EThere (EThere EHere)))
                        typedBody = TyApp (TyVar (EThere (EThere (EThere EHere)))) (TyVar EHere)
                        rhsUse = TUOVar (Is g) (Is (Succ (Succ (Succ Zero)))) (EThere (EThere (EThere EHere)))
                        bodyUse =
                            TUOApp
                                (Is MOne)
                                MOOne
                                (TUOVar (Is (ETerm TMatchability : g)) (Is (Succ (Succ (Succ Zero)))) (EThere (EThere (EThere EHere))))
                                (TUOVar (Is (ETerm TMatchability : g)) (Is Zero) EHere)
                        index = LetIndexFresh (TUApp TUVar TUVar)
                        binding = LiveLet KMultOne KMatchability typedRhs typedBody (Is MOne) MOOne rhsUse bodyUse (SUMult SMRefl) index
                        focusType = TyLet KMultOne KMatchability typedRhs typedBody (freshShiftedTy Zero (TPrim PInt)) index
                        alg = LookupAlg LHere AlgInd
                        witness = TVar (Succ (Succ (Succ (Succ Zero))))
                        types = SlotsEx (KVarT (EThere (EThere (EThere (EThere EHere)))) WKHeadSort) (SlotsField KMatchability (TyVar (EThere EHere)) (SlotsPrim TyLit (SlotsPrim focusType (SlotsPrim (TyVar EHere) SlotsNil))))
                        path =
                            FloatPastEx
                                witness
                                ( FloatPastField
                                    (EVar (Succ Zero))
                                    (Is MOne)
                                    MOOne
                                    (TUOVar (Is g) (Is (Succ Zero)) (EThere EHere))
                                    (LitBranchVar (Succ Zero))
                                    ( FloatPastPrim
                                        (LInt (Nonnegative (B1 BZero)))
                                        ( FloatPrimHere
                                            [EVar Zero]
                                            binding
                                            (LitArmsCons (LitBranchVar Zero) LitArmsNil)
                                            (TSUPrim (TUOVar (Is g) (Is Zero) EHere) (TSUNil (Is g)))
                                        )
                                    )
                                )
                     in case Is [EVar (Succ Zero), ready, focus, EVar Zero] of
                            Is es -> case checkTypedUsage sig g (ECon Zero Zero [] (slotOrder slots) [witness] [] es) (TyCon alg LHere KArgsNil types) of
                                Just (CheckedTypedUsage [UMult MMany, UMult MOne, UMult MMany, UMult MMany, UZero] (TUOCon _ _ (TSUEx (TSUField _ MOOne _ (TSUPrim (TUOLit _) (TSUPrim (TUOLet _ MOOne _ _ _ _) _)))))) ->
                                    case preserveNeedLiftConField sig g TMatchability Zero Zero slots [] [witness] [] es alg LHere KArgsNil types path of
                                        LiveNeedStep
                                            (TyLet KMultMany _ _ (TyCon _ LHere _ (SlotsEx (KVarT (EThere (EThere (EThere (EThere (EThere EHere))))) _) (SlotsField _ (TyVar (EThere (EThere EHere))) (SlotsPrim TyLit (SlotsPrim (TyApp (TyVar _) (TyVar EHere)) (SlotsPrim (TyVar (EThere EHere)) SlotsNil)))))) _ LetIndexMany)
                                            (TUOLet _ MOMany _ (TUOCon _ LHere _) _ _)
                                            (SCCons (UMult MMany) (UMult MMany) _ (SCCons (UMult MOne) (UMult MOne) _ (SCCons (UMult MMany) (UMult MMany) _ (SCCons (UMult MMany) (UMult MMany) _ (SCCons UZero UZero _ SCNil)))))
                                            (NLiftConField (LFAfterErased EraseTy (LFAfterLazy LazyTm (LFAfterPrim LFHere)))) -> True
                                        _ -> False
                                _ -> False

-- | The field-free arm sees the retained index in the context before its binding.
type RetainedLiftCtx =
    [ ETerm (TCoArr (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TCon Zero)) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TCon Zero)) (TTm (ELet TMultMany (TCon Zero) (EVar Zero) (EVar (Succ Zero)))) (TPro Zero Zero [] []) TMatchability)
    , ETerm (TCon Zero)
    , ETerm (TCon Zero)
    ]

-- | The shifted source let under the new cell.
type RetainedLiftShifted = ELet TMultMany (TCon Zero) (EVar (Succ (Succ Zero))) (EVar (Succ (Succ (Succ Zero))))

-- | The original let body reads the older constructor value.
type RetainedLiftBody = EVar (Succ (Succ Zero))

-- | SLet substitutes at the unused cell. The precise older variable survives.
retainedLiftLink ::
    CoHas NeedCaseSig (ETerm (TCon Zero) : RetainedLiftCtx) (CoStep RetainedLiftShifted RetainedLiftBody) (TTm RetainedLiftShifted) (TVar (Succ (Succ Zero)))
retainedLiftLink =
    CStep
        SLet
        (TyVar (EThere (EThere EHere)))
        ( TyLet
            KMultMany
            (KCon LHere)
            (TyVar (EThere (EThere EHere)))
            (TyVar (EThere (EThere (EThere EHere))))
            (freshShiftedTy Zero (TCon Zero))
            LetIndexMany
        )

-- | Use the checked SLet link and retain the original branch index.
testNeedLiftRetainedCase :: Bool
testNeedLiftRetainedCase =
    case Is [MkDecl [] [MkCon []]] of
        Is sig -> case Is [ETerm (TCoArr (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TCon Zero)) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TCon Zero)) (TTm (ELet TMultMany (TCon Zero) (EVar Zero) (EVar (Succ Zero)))) (TPro Zero Zero [] []) TMatchability), ETerm (TCon Zero), ETerm (TCon Zero)] of
            Is g ->
                let rhs = EVar (Succ Zero)
                    body = EVar (Succ (Succ Zero))
                    sourceLet = ELet TMultMany (TCon Zero) rhs body
                    typedRhs = TyVar (EThere EHere)
                    typedBody = TyVar (EThere (EThere EHere))
                    kind = KCon LHere
                    rhsUse = TUOVar (Is g) (Is (Succ Zero)) (EThere EHere)
                    bodyUse = TUOVar (Is (ETerm (TCon Zero) : g)) (Is (Succ (Succ Zero))) (EThere (EThere EHere))
                    binding = LiveLet KMultMany kind typedRhs typedBody (Is MMany) MOMany rhsUse bodyUse (SUZeroMany SMMany) LetIndexMany
                    typedLet = TyLet KMultMany kind typedRhs typedBody (freshShiftedTy Zero (TCon Zero)) LetIndexMany
                    idx = KTm typedLet (liftedResult (KCon LHere)) Refl
                    alg = LookupAlg LHere AlgInd
                    armTypes = AltsRCons FieldsOfNil FieldMultsNil (TyVar EHere) AltsRNil
                    armUses = TARUOne FieldsOfNil FieldMultsNil (TUOVar (Is g) (Is Zero) EHere)
                    sourceType = TyCaseR KMultOne typedLet idx (CRefl idx) alg KArgsNil KMatchability armTypes
                 in case checkTypedUsage sig g (ECaseR TMultOne (TTm sourceLet) sourceLet (CoRefl (TTm sourceLet)) TMatchability [EVar Zero]) sourceType of
                        Just (CheckedTypedUsage [UMult MOne, UMult MMany, UZero] (TUOCaseR (Is MOne) MOOne _ (TUOLet _ MOMany _ _ _ _) _)) ->
                            case preserveNeedLiftCaseR
                                sig
                                g
                                (TCon Zero)
                                TMultMany
                                rhs
                                body
                                TMultOne
                                MOne
                                Zero
                                []
                                (TTm sourceLet)
                                (CoRefl (TTm sourceLet))
                                TMatchability
                                [EVar Zero]
                                KMultOne
                                MOOne
                                alg
                                KArgsNil
                                KMatchability
                                idx
                                (CRefl idx)
                                retainedLiftLink
                                LetIndexMany
                                (LitArmsCons (LitBranchVar Zero) LitArmsNil)
                                armTypes
                                armUses
                                binding of
                                LiveNeedStep
                                    (TyLet KMultMany _ _ (TyCaseR KMultOne (TyVar (EThere (EThere EHere))) _ (CTrans (CRefl _) (CStep SLet (TyVar (EThere (EThere EHere))) _)) _ _ _ (AltsRCons FieldsOfNil FieldMultsNil (TyVar (EThere EHere)) AltsRNil)) _ LetIndexMany)
                                    (TUOLet _ MOMany _ (TUOCaseR (Is MOne) MOOne _ _ (TARUOne _ _ (TUOVar _ (Is (Succ Zero)) (EThere EHere)))) _ _)
                                    (SCCons (UMult MOne) (UMult MOne) _ (SCCons (UMult MMany) (UMult MMany) _ (SCCons UZero UZero _ SCNil)))
                                    NLiftCaseR -> True
                                _ -> False
                        _ -> False

-- | Float an ordinary case whose symbolic grade also appears in its field arm.
testNeedLiftOrdinaryCase :: Bool
testNeedLiftOrdinaryCase =
    case Is [MkDecl [KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity] [MkCon [], MkCon [SField TMultOne TMatchability]]] of
        Is sig -> case Is [ETerm (TArr ModeP (TTm (EMatch Unmatchable)) (TVar (Succ (Succ Zero))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability), ETerm TMatchability, ETerm (TApp (TCon Zero) (TVar Zero)), EType (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity)] of
            Is g -> case Is [EVar (Succ Zero), EVar Zero] of
                Is arms ->
                    let q = TVar (Succ (Succ (Succ Zero)))
                        rhs = EVar (Succ (Succ Zero))
                        kq = KVarT (EThere (EThere (EThere EHere))) (WKHeadVal (liftedResult KMultiplicity))
                        alg = LookupAlg LHere AlgInd
                        dom = TApp (TCon Zero) q
                        kdom = KApp (KCon LHere) kq TRKType
                        kargs = KArgsCons kq KArgsNil
                        typedRhs = TyVar (EThere (EThere EHere))
                        typedBody = TyVar EHere
                        index = LetIndexFresh TUVar
                        rhsUse = TUOVar (Is g) (Is (Succ (Succ Zero))) (EThere (EThere EHere))
                        bodyUse = TUOVar (Is (ETerm dom : g)) (Is Zero) EHere
                        binding = LiveLet KMultOne kdom typedRhs typedBody (Is MOne) MOOne rhsUse bodyUse (SUMult SMRefl) index
                        oneField = SlotMultsField MPOneR SlotMultsNil
                        types = AltsCons SlotMultsNil (TyVar (EThere EHere)) (AltsCons oneField (TyVar EHere) AltsNil)
                        uses =
                            TAUCons
                                SlotMultsNil
                                (TUOVar (Is g) (Is (Succ Zero)) (EThere EHere))
                                (TAUOne oneField (TUOVar (Is g) (Is Zero) EHere))
                        sourceTyping = TyCase kq (TyLet KMultOne kdom typedRhs typedBody (freshShiftedTy Zero dom) index) alg kargs (liftedResult KMatchability) types
                     in case checkTypedUsage sig g (ECase q (ELet TMultOne dom rhs (EVar Zero)) TMatchability arms) sourceTyping of
                            Just (CheckedTypedUsage [UMult MMany, UMult MMany, UMult (MVar Zero), UZero] (TUOCase (Is (MVar Zero)) MOVar _ (TUOLet _ MOOne _ _ _ _) _)) ->
                                case preserveNeedLiftCase
                                    sig
                                    g
                                    dom
                                    TMultOne
                                    rhs
                                    (EVar Zero)
                                    q
                                    (MVar Zero)
                                    Zero
                                    [q]
                                    TMatchability
                                    arms
                                    kq
                                    MOVar
                                    alg
                                    kargs
                                    (liftedResult KMatchability)
                                    (LitArmsCons (LitBranchVar (Succ Zero)) (LitArmsCons (LitBranchVar Zero) LitArmsNil))
                                    types
                                    uses
                                    binding of
                                    LiveNeedStep
                                        (TyLet (KVarT _ _) _ _ (TyCase (KVarT _ _) (TyVar EHere) _ (KArgsCons (KVarT _ _) KArgsNil) _ (AltsCons SlotMultsNil (TyVar _) (AltsCons (SlotMultsField MPOneR SlotMultsNil) (TyVar _) AltsNil))) _ (LetIndexFresh _))
                                        (TUOLet _ MOVar _ (TUOCase (Is (MVar Zero)) MOVar _ _ (TAUCons _ (TUOVar _ (Is (Succ (Succ Zero))) (EThere (EThere EHere))) (TAUOne _ (TUOVar _ (Is (Succ Zero)) (EThere EHere))))) _ _)
                                        (SCCons (UMult MMany) (UMult MMany) _ (SCCons (UMult MMany) (UMult MMany) _ (SCCons (UMult (MVar Zero)) (UMult (MVar Zero)) _ (SCCons UZero UZero _ SCNil))))
                                        NLiftCase -> True
                                    _ -> False
                            _ -> False

-- | The matchability case preserves a symbolic let grade and shifts its open arm.
testNeedLiftMatchCase :: Bool
testNeedLiftMatchCase =
    case Is [EType (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity), ETerm TMatchability, ETerm TMatchability, ETerm TMatchability] of
        Is g ->
            let grade = MVar (Succ (Succ (Succ Zero)))
                rhs = EVar (Succ Zero)
                yes = EVar (Succ (Succ Zero))
                no = EVar (Succ (Succ (Succ Zero)))
                index = LetIndexFresh TUVar
                typedRhs = TyVar (EThere EHere)
                typedBody = TyVar EHere
                rhsUse = TUOVar (Is g) (Is (Succ Zero)) (EThere EHere)
                bodyUse = TUOVar (Is (ETerm TMatchability : g)) (Is Zero) EHere
                yesType = TyVar (EThere (EThere EHere))
                noType = TyVar (EThere (EThere (EThere EHere)))
                binding = LiveLet (KVarT EHere (WKHeadVal (liftedResult KMultiplicity))) KMatchability typedRhs typedBody (Is grade) MOVar rhsUse bodyUse (SUMult SMOne) index
                sourceTyping = TyCaseMatch (TyLet (KVarT EHere (WKHeadVal (liftedResult KMultiplicity))) KMatchability typedRhs typedBody (freshShiftedTy Zero TMatchability) index) (liftedResult KMatchability) yesType noType
             in case checkTypedUsage [] g (ECaseMatch (ELet (TVar Zero) TMatchability rhs (EVar Zero)) TMatchability yes no) sourceTyping of
                    Just (CheckedTypedUsage [UZero, UMult (MVar (Succ (Succ (Succ Zero)))), UMult MMany, UMult MMany] (TUOCaseMatch (Is MOne) (TUOLet (Is (MVar (Succ (Succ (Succ Zero))))) MOVar _ _ _ _) _ _)) ->
                        case preserveNeedLiftCaseMatch
                            []
                            g
                            TMatchability
                            TMatchability
                            yes
                            no
                            MOne
                            KMultOne
                            MOOne
                            (liftedResult KMatchability)
                            yesType
                            noType
                            (LitBranchVar (Succ (Succ Zero)))
                            (LitBranchVar (Succ (Succ (Succ Zero))))
                            (TUOVar (Is g) (Is (Succ (Succ Zero))) (EThere (EThere EHere)))
                            (TUOVar (Is g) (Is (Succ (Succ (Succ Zero)))) (EThere (EThere (EThere EHere))))
                            binding of
                            LiveNeedStep
                                (TyLet (KVarT EHere _) _ _ (TyCaseMatch (TyVar EHere) _ (TyVar (EThere (EThere (EThere EHere)))) (TyVar (EThere (EThere (EThere (EThere EHere)))))) _ (LetIndexFresh _))
                                (TUOLet (Is (MVar (Succ (Succ (Succ Zero))))) MOVar _ (TUOCaseMatch (Is MOne) (TUOVar _ (Is Zero) EHere) (TUOVar _ (Is (Succ (Succ (Succ Zero)))) (EThere (EThere (EThere EHere)))) (TUOVar _ (Is (Succ (Succ (Succ (Succ Zero))))) (EThere (EThere (EThere (EThere EHere)))))) _ _)
                                (SCCons UZero UZero _ (SCCons (UMult (MVar (Succ (Succ (Succ Zero))))) (UMult (MVar (Succ (Succ (Succ Zero))))) _ (SCCons (UMult MMany) (UMult MMany) _ (SCCons (UMult MMany) (UMult MMany) _ SCNil))))
                                NLiftCase -> True
                            _ -> False
                    _ -> False

-- | Keep the literal binder at zero and move an actual outer reference past the new cell.
testNeedLiftLiteralCase :: Bool
testNeedLiftLiteralCase =
    case (Is [ETerm (TPrim PInt), ETerm TMatchability], Is (LInt (Nonnegative BZero)), Is [EIntAdd Int64Bits (EVar Zero) (EVar (Succ Zero))]) of
        (Is g, Is key, Is arms) ->
            let branchCtx = ETerm (TPrim PInt) : g
                body = ECaseMatch (EVar Zero) (TPrim PInt) (ELit key) (ELit key)
                scrut = ELet TMultOne TMatchability (EVar (Succ Zero)) body
                typedRhs = TyVar (EThere EHere)
                typedBody = TyCaseMatch (TyVar EHere) (primitiveResult PInt) TyLit TyLit
                rhsUse = TUOVar (Is g) (Is (Succ Zero)) (EThere EHere)
                bodyUse =
                    TUOCaseMatch
                        (Is MOne)
                        (TUOVar (Is (ETerm TMatchability : g)) (Is Zero) EHere)
                        (TUOLit (Is (ETerm TMatchability : g)))
                        (TUOLit (Is (ETerm TMatchability : g)))
                index = LetIndexFresh (TUCaseMatch TUVar (freshShiftedTy Zero (TPrim PInt)) (freshToTypeUnusedE (freshShiftedE Zero (ELit key))) (freshToTypeUnusedE (freshShiftedE Zero (ELit key))))
                binding = LiveLet KMultOne KMatchability typedRhs typedBody (Is MOne) MOOne rhsUse bodyUse (SUMult SMRefl) index
                literalBinder = TUOVar (Is branchCtx) (Is Zero) EHere
                outer = TUOVar (Is branchCtx) (Is (Succ Zero)) (EThere EHere)
                keyType :: HasType [] [ETerm (TPrim PInt), ETerm (TPrim PInt), ETerm TMatchability] (EIntAdd Int64Bits (EVar Zero) (EVar (Succ Zero))) (TPrim PInt)
                keyType = TyIntAdd (TyVar EHere) (TyVar (EThere EHere))
                sourceType = TyCaseLit (TyLet KMultOne KMatchability typedRhs typedBody (freshShiftedTy Zero (TPrim PInt)) index) (primitiveResult PInt) (Refl :: validKeys PInt [LInt (Nonnegative BZero)] :~: True) (LBCons keyType LBNil) (TyVar EHere)
                checkedArms ::
                    TypedLitAltsUsageOk [] [ETerm (TPrim PInt), ETerm TMatchability] PInt MMany [LInt (Nonnegative BZero)] [EIntAdd Int64Bits (EVar Zero) (EVar (Succ Zero))] (EVar Zero) (TPrim PInt) [UMult MMany, UZero]
                checkedArms = TLUCons (TUOIntAdd literalBinder outer) (SUMult SMRefl) (TLUNil literalBinder (SUMult SMOne))
             in case checkTypedUsage [] g (ECaseLit scrut (TPrim PInt) [key] arms (EVar Zero)) sourceType of
                    Just (CheckedTypedUsage [UMult MMany, UMult MMany] (TUOCaseLit (Is MMany) (TUOLet _ MOOne _ _ _ _) _)) ->
                        case preserveNeedLiftCaseLit
                            []
                            g
                            TMatchability
                            PInt
                            (TPrim PInt)
                            arms
                            (EVar Zero)
                            MMany
                            KMultMany
                            MOMany
                            (primitiveResult PInt)
                            (Refl :: validKeys PInt [LInt (Nonnegative BZero)] :~: True)
                            (LitArmsCons (LitBranchAdd (LitBranchVar Zero) (LitBranchVar (Succ Zero))) LitArmsNil :: LitArmForms [EIntAdd Int64Bits (EVar Zero) (EVar (Succ Zero))])
                            (LitBranchVar Zero)
                            (LBCons keyType LBNil)
                            (TyVar EHere)
                            checkedArms
                            binding of
                            LiveNeedStep
                                (TyLet KMultMany _ _ (TyCaseLit _ _ _ (LBCons (TyIntAdd (TyVar EHere) (TyVar (EThere (EThere EHere)))) LBNil) (TyVar EHere)) _ LetIndexMany)
                                (TUOLet _ MOMany _ (TUOCaseLit (Is MMany) _ (TLUCons (TUOIntAdd (TUOVar _ (Is Zero) EHere) (TUOVar _ (Is (Succ (Succ Zero))) (EThere (EThere EHere)))) _ (TLUNil (TUOVar _ (Is Zero) EHere) _))) _ _)
                                (SCCons (UMult MMany) (UMult MMany) _ (SCCons (UMult MMany) (UMult MMany) _ SCNil))
                                NLiftCaseLit -> True
                            _ -> False
                    _ -> False

-- | The moved One cell feeds an open function returning an unboxed integer.
testNeedLiftIntAdd :: Bool
testNeedLiftIntAdd =
    case Is (TArr ModeP (TTm (EMatch Unmatchable)) TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepScalar SIntRep)) TMatchability (TPrim PInt)) of
        Is arrow -> case Is [ETerm (TPrim PInt), ETerm TMatchability, ETerm arrow] of
            Is g ->
                let typedRhs = TyVar (EThere EHere)
                    typedBody = TyApp (TyVar (EThere (EThere (EThere EHere)))) (TyVar EHere)
                    rhsUse = TUOVar (Is g) (Is (Succ Zero)) (EThere EHere)
                    bodyUse =
                        TUOApp
                            (Is MOne)
                            MOOne
                            (TUOVar (Is (ETerm TMatchability : g)) (Is (Succ (Succ (Succ Zero)))) (EThere (EThere (EThere EHere))))
                            (TUOVar (Is (ETerm TMatchability : g)) (Is Zero) EHere)
                    index = LetIndexFresh (TUApp TUVar TUVar)
                    binding = LiveLet KMultOne KMatchability typedRhs typedBody (Is MOne) MOOne rhsUse bodyUse (SUMult SMRefl) index
                    body = EApp (EVar (Succ (Succ (Succ Zero)))) (EVar Zero)
                    sourceLet = ELet TMultOne TMatchability (EVar (Succ Zero)) body
                    sourceTyping = TyLet KMultOne KMatchability typedRhs typedBody (freshShiftedTy Zero (TPrim PInt)) index
                    checkLeft :: Bool
                    checkLeft = case checkTypedUsage [] g (EIntAdd Int64Bits sourceLet (EVar Zero)) (TyIntAdd sourceTyping (TyVar EHere)) of
                        Just (CheckedTypedUsage [UMult MMany, UMult MMany, UMult MMany] (TUOIntAdd (TUOLet _ MOOne _ _ _ _) (TUOVar _ _ EHere))) ->
                            case preserveNeedLiftIntAddLeft [] g TMatchability (EVar Zero) (TyVar EHere) (TUOVar (Is g) (Is Zero) EHere) (LitBranchVar Zero) binding of
                                LiveNeedStep
                                    (TyLet KMultMany _ _ (TyIntAdd (TyApp (TyVar _) (TyVar EHere)) (TyVar (EThere EHere))) _ LetIndexMany)
                                    (TUOLet _ MOMany _ (TUOIntAdd _ (TUOVar _ (Is (Succ Zero)) (EThere EHere))) _ _)
                                    (SCCons (UMult MMany) (UMult MMany) _ (SCCons (UMult MMany) (UMult MMany) _ (SCCons (UMult MMany) (UMult MMany) _ SCNil)))
                                    NLiftIntAddLeft -> True
                                _ -> False
                        _ -> False
                    checkRight :: Bool
                    checkRight = case checkTypedUsage [] g (EIntAdd Int64Bits (ELit (LInt (Nonnegative BZero))) sourceLet) (TyIntAdd TyLit sourceTyping) of
                        Just (CheckedTypedUsage [UZero, UMult MMany, UMult MMany] (TUOIntAdd (TUOLit _) (TUOLet _ MOOne _ _ _ _))) ->
                            case preserveNeedLiftIntAddRight g TMatchability (Nonnegative BZero) binding of
                                LiveNeedStep
                                    (TyLet KMultMany _ _ (TyIntAdd TyLit (TyApp (TyVar _) (TyVar EHere))) _ LetIndexMany)
                                    (TUOLet _ MOMany _ (TUOIntAdd (TUOLit _) _) _ _)
                                    (SCCons UZero UZero _ (SCCons (UMult MMany) (UMult MMany) _ (SCCons (UMult MMany) (UMult MMany) _ SCNil)))
                                    NLiftIntAddRight -> True
                                _ -> False
                        _ -> False
                 in checkLeft && checkRight

-- | A reducible left operand takes a step before the right let can move.
testNeedLiftIntAddOrder :: Bool
testNeedLiftIntAddOrder =
    case needProgress
        ( RIntAdd
            Int64Bits
            (RIntAdd Int64Bits (RLit (LInt (Nonnegative BZero))) (RLit (LInt (Nonnegative BZero))))
            (RLet (RLit (LInt (Nonnegative BZero))) (RVar Zero))
        )
        (RSIntAddLeft RSIntAddValues) of
        NeedCanStep (Is (RIntAdd Int64Bits (RLit (LInt (Nonnegative BZero))) (RLet (RLit (LInt (Nonnegative BZero))) (RVar Zero)))) (NIntAddLeft NIntAddValues) -> True
        _ -> False

-- | Allocate an outer function at One and consume the new cell once.
liftIdentityLet ::
    foreach (header :: Entry) (dom :: Ty) ->
    HasKind [] [header, ETerm dom] dom (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) ->
    LookupEntry [header, ETerm dom] (Succ Zero) (ETerm dom) ->
    LiveLet [] [header, ETerm dom] TMultOne dom (EVar (Succ Zero)) (EVar Zero) dom [UZero, UMult MOne]
liftIdentityLet header dom kind rhs =
    LiveLet
        KMultOne
        kind
        (TyVar rhs)
        (TyVar EHere)
        (Is MOne)
        MOOne
        (TUOVar (Is [header, ETerm dom]) (Is (Succ Zero)) rhs)
        (TUOVar (Is [ETerm dom, header, ETerm dom]) (Is Zero) EHere)
        (SUMult SMRefl)
        (LetIndexFresh TUVar)

-- | Type application shifts its outer type variable into the live let.
testNeedLiftErasedType :: Bool
testNeedLiftErasedType =
    case Is (TAll ModeP (TTm (EMatch Unmatchable)) (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TVar Zero)) of
        Is dom ->
            let kind = KAll (KTm TyMatch (liftedResult KMatchability) Refl) wfKType (KVarT EHere WKHeadSort)
                binding = liftIdentityLet (EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))) dom kind (EThere EHere)
                source = TyTApp (TyLet KMultOne kind (TyVar (EThere EHere)) (TyVar EHere) (freshShiftedTy Zero dom) (LetIndexFresh TUVar)) (KVarT EHere WKHeadSort)
             in case checkTypedUsage [] [EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))), ETerm dom] (ETApp (ELet TMultOne dom (EVar (Succ Zero)) (EVar Zero)) (TVar Zero)) source of
                    Just (CheckedTypedUsage [UZero, UMult MOne] (TUOTApp (TUOLet _ MOOne _ _ _ _))) ->
                        case preserveNeedLiftTApp [] [EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))), ETerm dom] dom (TVar Zero) (TVar Zero) (KVarT EHere WKHeadSort) binding of
                            LiveNeedStep
                                (TyLet _ _ _ (TyTApp (TyVar EHere) (KVarT (EThere EHere) _)) _ _)
                                (TUOLet _ MOOne _ (TUOTApp (TUOVar _ (Is Zero) EHere)) _ _)
                                (SCCons UZero UZero _ (SCCons (UMult MOne) (UMult MOne) _ SCNil))
                                edge@NLiftUnbox -> case needStepTarget (RUnbox (RLet (RVar (Succ Zero)) (RVar Zero))) edge of
                                    Is (RLet (RVar (Succ Zero)) (RUnbox (RVar Zero))) -> True
                            _ -> False
                    _ -> False

-- | Each erased proof variable keeps its identity when entering the let.
testNeedLiftErasedProofs :: Bool
testNeedLiftErasedProofs =
    case (Is (TCoArr (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMatchability TMatchability TMatchability), Is (TCoArrR TMatchability TMatchability TMatchability), Is (TSizeLt SortSize TSize0 (TSizeUp TSize0))) of
        (Is nominal, Is representational, Is pred) ->
            let n = ECoer TMatchability TMatchability
                r = ECoerR TMatchability TMatchability
                s = ESizeOrd pred
                size = TSizeArr pred TMatchability
                nominalLet = liftIdentityLet n nominal (KCoArr (WRKBind wfKType) (WRKBind wfKType) KMatchability KMatchability KMatchability) (EThere EHere)
                repLet = liftIdentityLet r representational (KCoArrR KMatchability KMatchability KMatchability) (EThere EHere)
                orderLet = liftIdentityLet s size (KSizeArr (KSizeLt KSize0 (KSizeUp KSize0)) KMatchability) (EThere EHere)
                validNominal = case preserveNeedLiftCoApp [] [n, ETerm nominal] nominal TMatchability (CoVar Zero) (CVar EHere) nominalLet of
                    LiveNeedStep
                        (TyLet _ _ _ (TyCoApp (TyVar EHere) (CVar (EThere EHere))) _ _)
                        (TUOLet _ MOOne _ (TUOCoApp (TUOVar _ (Is Zero) EHere)) _ _)
                        (SCCons UZero UZero _ (SCCons (UMult MOne) (UMult MOne) _ SCNil))
                        NLiftCoApp -> True
                    _ -> False
                validRep = case preserveNeedLiftCoAppR [] [r, ETerm representational] representational TMatchability (RCoVar Zero) (RCVar EHere) repLet of
                    LiveNeedStep
                        (TyLet _ _ _ (TyCoAppR (TyVar EHere) (RCVar (EThere EHere))) _ _)
                        (TUOLet _ MOOne _ (TUOCoAppR (TUOVar _ (Is Zero) EHere)) _ _)
                        (SCCons UZero UZero _ (SCCons (UMult MOne) (UMult MOne) _ SCNil))
                        NLiftCoApp -> True
                    _ -> False
                validOrder = case preserveNeedLiftSizeOrdApp [] [s, ETerm size] size TMatchability (SOrdVar Zero) (SO_Var EHere) orderLet of
                    LiveNeedStep
                        (TyLet _ _ _ (TySizeOrdApp (TyVar EHere) (SO_Var (EThere EHere))) _ _)
                        (TUOLet _ MOOne _ (TUOSizeOrdApp (TUOVar _ (Is Zero) EHere)) _ _)
                        (SCCons UZero UZero _ (SCCons (UMult MOne) (UMult MOne) _ SCNil))
                        NLiftCoApp -> True
                    _ -> False
             in validNominal && validRep && validOrder

-- | An observed type instantiates the retained application of an outer variable.
testNeedErasedTypeBeta :: Bool
testNeedErasedTypeBeta =
    case Is [ETerm (TAll ModeP unmatchableTy (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TVar Zero))] of
        Is g ->
            let typing = TyTApp (TyVar (EThere EHere)) (KVarT EHere WKHeadSort)
                use = TUOTApp (TUOVar (Is (EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) : g)) (Is (Succ Zero)) (EThere EHere))
             in case Is (ETApp (ETLam ModeP (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (ETApp (EVar (Succ Zero)) (TVar Zero))) TMatchability) of
                    Is source ->
                        case checkTypedUsage [] g source (TyTApp (TyTLam wfKType (KVarT EHere WKHeadSort) typing) KMatchability) of
                            Just (CheckedTypedUsage [UMult MOne] (TUOTApp (TUOTLam _ _))) ->
                                case stepOfIn [] NoRoles g source of
                                    Just (Stepped (ETApp (EVar Zero) TMatchability) STBeta) ->
                                        case preserveNeedTAppBeta
                                            []
                                            g
                                            (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))
                                            TMatchability
                                            (ETApp (EVar (Succ Zero)) (TVar Zero))
                                            KMatchability
                                            typing
                                            use
                                            (ErasedBetaTApp (ErasedBetaBase (LitBranchVar (Succ Zero)))) of
                                            LiveNeedStep (TyTApp (TyVar EHere) KMatchability) (TUOTApp (TUOVar _ (Is Zero) EHere)) (SCCons (UMult MOne) (UMult MOne) _ SCNil) edge@NUnbox ->
                                                case needStepTarget (RUnbox (RBox (RUnbox (RVar (Succ Zero))))) edge of
                                                    Is (RUnbox (RVar Zero)) -> True
                                            _ -> False
                                    _ -> False
                            _ -> False

-- | The checked redex opens the scoped application with its parsed grade.
testNeedMultAppBeta ::
    foreach (t :: Ty) (grade :: Mult) ->
    HasKind
        []
        [ EType (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity)
        , ETerm TMatchability
        , ETerm (TAll ModeP (TTm (EMatch Unmatchable)) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) (TArr ModeP (TTm (EMatch Unmatchable)) (TVar Zero) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability))
        ]
        t
        (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) ->
    Bool
testNeedMultAppBeta t grade kind =
    case Is [EType (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity), ETerm TMatchability, ETerm (TAll ModeP (TTm (EMatch Unmatchable)) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) (TArr ModeP (TTm (EMatch Unmatchable)) (TVar Zero) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability))] of
        Is g ->
            let f = ETApp (EVar (Succ (Succ (Succ Zero)))) (TVar Zero)
                x = EVar (Succ (Succ Zero))
                fTy = TyTApp (TyVar (EThere (EThere (EThere EHere)))) (KVarT EHere (WKHeadVal (liftedResult KMultiplicity)))
                xTy = TyVar (EThere (EThere EHere))
                multKind = wfKTyLifted KMultiplicity
                flagKind = KTm TyMatch (liftedResult KMatchability) Refl
                fnKind = KAll flagKind multKind (kArrLifted flagKind (KVarT EHere (WKHeadVal (liftedResult KMultiplicity))) KMatchability KMatchability)
                wf = ExtendCtx (TypeEntry multKind) (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult KMatchability))) (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult fnKind))) EmptyCtx))
                body = EApp f x
                sourceTy = TyTApp (TyTLam multKind KMatchability (TyApp fTy xTy)) kind
             in case Is (ETApp (ETLam ModeP (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) body) t) of
                    Is e -> case checkTypedUsage [] g e sourceTy of
                        Just (CheckedTypedUsage [UZero, UMult (MVar (Succ (Succ (Succ Zero)))), UMult MOne] use) ->
                            case stepOfIn [] NoRoles g e of
                                Just (Stepped target STBeta) ->
                                    case eqE target (EApp (ETApp (EVar (Succ (Succ Zero))) t) (EVar (Succ Zero))) of
                                        Just Refl ->
                                            case preserveCheckedNeedMultBeta [] g t body wf sourceTy use of
                                                Just
                                                    ( Pair
                                                            parsed
                                                            ( _
                                                                , LiveNeedStep
                                                                    (TyApp (TyTApp _ _) (TyVar (EThere EHere)))
                                                                    (TUOApp _ _ (TUOTApp (TUOVar _ _ (EThere (EThere EHere)))) (TUOVar _ _ (EThere EHere)))
                                                                    (SCCons UZero UZero _ (SCCons (UMult actual) (UMult bound) _ (SCCons (UMult MOne) (UMult MOne) _ SCNil)))
                                                                    edge@NUnbox
                                                                )
                                                        ) ->
                                                        case (eqMult grade parsed, eqMult grade actual, eqMult grade bound) of
                                                            (Just Refl, Just Refl, Just Refl) ->
                                                                case needStepTarget (RUnbox (RBox (RApp (RUnbox (RVar (Succ (Succ (Succ Zero))))) (RVar (Succ (Succ Zero)))))) edge of
                                                                    Is (RApp (RUnbox (RVar (Succ (Succ Zero)))) (RVar (Succ Zero))) -> True
                                                            _ -> False
                                                _ -> False
                                        Nothing -> False
                                _ -> False
                        _ -> False

-- | Open grades keep their level and products keep their operand order.
testNeedMultArrowBeta ::
    foreach (p :: Ty) (sourceGrade :: Mult) (newP :: Ty) (targetGrade :: Mult) ->
    HasKind
        []
        [ EType (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity)
        , EType (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity)
        , ETerm TMatchability
        , ETerm (TAll ModeP (TTm (EMatch Unmatchable)) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) (TArr ModeP (TTm (EMatch Unmatchable)) (TVar Zero) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability))
        ]
        p
        (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) ->
    MultOfTy (Succ (Succ (Succ (Succ Zero)))) p sourceGrade ->
    Bool
testNeedMultArrowBeta p sourceGrade newP targetGrade arrowKind arrowMult =
    case kindedCanon p arrowKind of
        Refl ->
            case Is [EType (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity), ETerm TMatchability, ETerm (TAll ModeP (TTm (EMatch Unmatchable)) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) (TArr ModeP (TTm (EMatch Unmatchable)) (TVar Zero) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability))] of
                Is g ->
                    let f = ETApp (EVar (Succ (Succ (Succ Zero)))) p
                        x = EVar (Succ (Succ Zero))
                        h = EType (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) : g
                        fTy = TyTApp (TyVar (EThere (EThere (EThere EHere)))) arrowKind
                        xTy = TyVar (EThere (EThere EHere))
                        xUse = TUOVar (Is h) (Is (Succ (Succ Zero))) (EThere (EThere EHere))
                        sourceTy = TyTApp (TyTLam (wfKTyLifted KMultiplicity) KMatchability (TyApp fTy xTy)) KMultOne
                     in case Is (ETApp (ETLam ModeP (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) (EApp f x)) TMultOne) of
                            Is e -> case checkTypedUsage [] g e sourceTy of
                                Just (CheckedTypedUsage [UZero, UMult charged, UMult MOne] (TUOTApp (TUOTLam (TUOApp _ _ _ _) _))) ->
                                    case (eqMult sourceGrade charged, stepOfIn [] NoRoles g e) of
                                        (Just Refl, Just (Stepped target STBeta)) ->
                                            case eqE target (EApp (ETApp (EVar (Succ (Succ Zero))) newP) (EVar (Succ Zero))) of
                                                Just Refl ->
                                                    case preserveNeedMultArrowBeta
                                                        []
                                                        g
                                                        TMultOne
                                                        MOne
                                                        p
                                                        sourceGrade
                                                        f
                                                        x
                                                        KMultOne
                                                        MOOne
                                                        arrowKind
                                                        arrowMult
                                                        fTy
                                                        xTy
                                                        (TUOTApp (TUOVar (Is h) (Is (Succ (Succ (Succ Zero)))) (EThere (EThere (EThere EHere)))))
                                                        xUse
                                                        (ErasedBetaTApp (ErasedBetaBase (LitBranchVar (Succ (Succ (Succ Zero))))))
                                                        (ErasedBetaBase (LitBranchVar (Succ (Succ Zero)))) of
                                                        LiveNeedStep
                                                            (TyApp (TyTApp (TyVar (EThere (EThere EHere))) _) (TyVar (EThere EHere)))
                                                            (TUOApp _ _ (TUOTApp (TUOVar _ _ (EThere (EThere EHere)))) (TUOVar _ _ (EThere EHere)))
                                                            (SCCons UZero UZero _ (SCCons (UMult actual) (UMult bound) _ (SCCons (UMult MOne) (UMult MOne) _ SCNil)))
                                                            edge@NUnbox ->
                                                                case (eqMult targetGrade actual, eqMult targetGrade bound) of
                                                                    (Just Refl, Just Refl) ->
                                                                        case needStepTarget (RUnbox (RBox (RApp (RUnbox (RVar (Succ (Succ (Succ Zero))))) (RVar (Succ (Succ Zero)))))) edge of
                                                                            Is (RApp (RUnbox (RVar (Succ (Succ Zero)))) (RVar (Succ Zero))) -> True
                                                                    _ -> False
                                                        _ -> False
                                                Nothing -> False
                                        _ -> False
                                _ -> False

-- | The newest outer multiplicity remains in scope after the unbox.
testNeedMultArrowOuter :: Bool
testNeedMultArrowOuter =
    testNeedMultArrowBeta
        (TVar (Succ Zero))
        (MVar (Succ (Succ Zero)))
        (TVar Zero)
        (MVar (Succ (Succ Zero)))
        (KVarT (EThere EHere) (WKHeadVal (liftedResult KMultiplicity)))
        MOVar

-- | The left grade is substituted, and the right grade retains its level.
testNeedMultArrowProduct :: Bool
testNeedMultArrowProduct =
    testNeedMultArrowBeta
        (TMultMul (TVar Zero) (TVar (Succ Zero)))
        (MMul (MVar (Succ (Succ (Succ Zero)))) (MVar (Succ (Succ Zero))))
        (TMultMul TMultOne (TVar Zero))
        (MMul MOne (MVar (Succ (Succ Zero))))
        (KMultMul (KVarT EHere (WKHeadVal (liftedResult KMultiplicity))) (KVarT (EThere EHere) (WKHeadVal (liftedResult KMultiplicity))))
        (MOMul MOVar MOVar)

-- | An enclosing application scales the full substituted usage of its argument.
testNeedMultTreeBeta :: Bool
testNeedMultTreeBeta =
    case Is [EType (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity), ETerm TMatchability, ETerm (TAll ModeP (TTm (EMatch Unmatchable)) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) (TArr ModeP (TTm (EMatch Unmatchable)) (TVar Zero) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability))] of
        Is g ->
            let h = EType (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) : g
                f = EVar (Succ (Succ (Succ Zero)))
                x = EVar (Succ (Succ Zero))
                p = TVar Zero
                qp = TMultMul (TVar (Succ Zero)) (TVar Zero)
                body = EApp (ETApp f p) (EApp (ETApp f qp) x)
                fTy = TyVar (EThere (EThere (EThere EHere)))
                xTy = TyVar (EThere (EThere EHere))
                pKind = KVarT EHere (WKHeadVal (liftedResult KMultiplicity))
                qpKind = KMultMul (KVarT (EThere EHere) (WKHeadVal (liftedResult KMultiplicity))) (KVarT EHere (WKHeadVal (liftedResult KMultiplicity)))
                bodyTy = TyApp (TyTApp fTy pKind) (TyApp (TyTApp fTy qpKind) xTy)
                sourceTy = TyTApp (TyTLam (wfKTyLifted KMultiplicity) KMatchability bodyTy) KMultOne
                fUse = TUOVar (Is h) (Is (Succ (Succ (Succ Zero)))) (EThere (EThere (EThere EHere)))
                xUse = TUOVar (Is h) (Is (Succ (Succ Zero))) (EThere (EThere EHere))
                fnForm = ErasedBetaTApp (ErasedBetaBase (LitBranchVar (Succ (Succ (Succ Zero)))))
                argForm = ErasedBetaBase (LitBranchVar (Succ (Succ Zero)))
                pGrade = MVar (Succ (Succ (Succ Zero)))
                qGrade = MVar (Succ (Succ Zero))
                inner = MultAppNode qp (MMul qGrade pGrade) (kindTyScopedU [] h qp qpKind) (MOMul MOVar MOVar) (MultAppLeaf fnForm (TUOTApp fUse)) (MultAppLeaf argForm xUse)
                tree :: MultAppTree [] (EType (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) : g) body TMatchability [UZero, UZero, UMult (MMul pGrade (MMul qGrade pGrade)), UMult MMany]
                tree = MultAppNode p pGrade (kindTyScopedU [] h p pKind) MOVar (MultAppLeaf fnForm (TUOTApp fUse)) inner
             in case Is (ETApp (ETLam ModeP (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) body) TMultOne) of
                    Is e -> case checkTypedUsage [] g e sourceTy of
                        Just (CheckedTypedUsage [UZero, UMult old, UMult MMany] (TUOTApp (TUOTLam (TUOApp _ _ _ (TUOApp _ _ _ _)) _))) ->
                            case (eqMult old (MMul pGrade (MMul qGrade pGrade)), stepOfIn [] NoRoles g e) of
                                (Just Refl, Just (Stepped target STBeta)) ->
                                    case eqE target (EApp (ETApp (EVar (Succ (Succ Zero))) TMultOne) (EApp (ETApp (EVar (Succ (Succ Zero))) (TMultMul (TVar Zero) TMultOne)) (EVar (Succ Zero)))) of
                                        Just Refl -> case preserveNeedMultTreeBeta [] g TMultOne MOne body KMultOne MOOne bodyTy tree of
                                            LiveNeedStep
                                                (TyApp (TyTApp (TyVar _) _) (TyApp (TyTApp (TyVar _) _) (TyVar _)))
                                                (TUOApp _ MOOne (TUOTApp _) (TUOApp _ (MOMul MOVar MOOne) (TUOTApp _) _))
                                                (SCCons UZero UZero _ (SCCons (UMult actual) (UMult bound) _ (SCCons (UMult MMany) (UMult MMany) _ SCNil)))
                                                edge@NUnbox ->
                                                    case (eqMult actual (MMul qGrade MOne), eqMult bound (MMul MOne (MMul qGrade MOne))) of
                                                        (Just Refl, Just Refl) ->
                                                            case needStepTarget (RUnbox (RBox (RApp (RUnbox (RVar (Succ (Succ (Succ Zero))))) (RApp (RUnbox (RVar (Succ (Succ (Succ Zero))))) (RVar (Succ (Succ Zero))))))) edge of
                                                                Is (RApp (RUnbox (RVar (Succ (Succ Zero)))) (RApp (RUnbox (RVar (Succ (Succ Zero)))) (RVar (Succ Zero)))) -> True
                                                        _ -> False
                                            _ -> False
                                        Nothing -> False
                                _ -> False
                        _ -> False

-- | A type application over an ordinary subtree keeps its exact argument.
testNeedMultTreeTypeWrapper :: Bool
testNeedMultTreeTypeWrapper =
    case Is (TArr ModeP (TTm (EMatch Unmatchable)) (TVar Zero) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability) of
        Is arrow ->
            case Is [ETerm TMatchability, ETerm (TAll ModeP (TTm (EMatch Unmatchable)) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) (TArr ModeP (TTm (EMatch Unmatchable)) (TVar Zero) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability (TAll ModeP (TTm (EMatch Unmatchable)) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) arrow)))] of
                Is g ->
                    let h = EType (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) : g
                        f = EVar (Succ (Succ Zero))
                        x = EVar (Succ Zero)
                        body = ETApp (EApp (ETApp f (TVar Zero)) x) (TVar Zero)
                        fTy = TyTApp (TyVar (EThere (EThere EHere))) (KVarT EHere (WKHeadVal (liftedResult KMultiplicity)))
                        xTy = TyVar (EThere EHere)
                        bodyTy = TyTApp (TyApp fTy xTy) (KVarT EHere (WKHeadVal (liftedResult KMultiplicity)))
                        resultKind = kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) (KVarT EHere (WKHeadVal (liftedResult KMultiplicity))) KMatchability KMatchability
                        sourceTy = TyTApp (TyTLam (wfKTyLifted KMultiplicity) resultKind bodyTy) KMultMany
                        fUse = TUOTApp (TUOVar (Is h) (Is (Succ (Succ Zero))) (EThere (EThere EHere)))
                        xUse = TUOVar (Is h) (Is (Succ Zero)) (EThere EHere)
                        tree =
                            MultAppType
                                arrow
                                ( MultAppNode
                                    (TVar Zero)
                                    (MVar (Succ (Succ Zero)))
                                    (kindTyScopedU [] h (TVar Zero) (KVarT EHere (WKHeadVal (liftedResult KMultiplicity))))
                                    MOVar
                                    (MultAppLeaf (ErasedBetaTApp (ErasedBetaBase (LitBranchVar (Succ (Succ Zero))))) fUse)
                                    (MultAppLeaf (ErasedBetaBase (LitBranchVar (Succ Zero))) xUse)
                                )
                     in case Is (ETApp (ETLam ModeP (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) body) TMultMany) of
                            Is e -> case checkTypedUsage [] g e sourceTy of
                                Just (CheckedTypedUsage [UMult (MVar (Succ (Succ Zero))), UMult MOne] (TUOTApp (TUOTLam (TUOTApp (TUOApp _ _ _ _)) _))) ->
                                    case stepOfIn [] NoRoles g e of
                                        Just (Stepped target STBeta) ->
                                            let call = EApp (ETApp (EVar (Succ Zero)) TMultMany) (EVar Zero)
                                             in case (eqE target (ETApp call TMultMany), eqE target (ETApp call TMultOne)) of
                                                    (Just Refl, Nothing) ->
                                                        case preserveNeedMultTreeBeta [] g TMultMany MMany body KMultMany MOMany bodyTy tree of
                                                            LiveNeedStep
                                                                (TyTApp (TyApp (TyTApp (TyVar (EThere EHere)) KMultMany) (TyVar EHere)) KMultMany)
                                                                (TUOTApp (TUOApp _ MOMany (TUOTApp _) _))
                                                                (SCCons (UMult MMany) (UMult MMany) _ (SCCons (UMult MOne) (UMult MOne) _ SCNil))
                                                                edge@NUnbox ->
                                                                    case needStepTarget (RUnbox (RBox (RUnbox (RApp (RUnbox (RVar (Succ (Succ Zero)))) (RVar (Succ Zero)))))) edge of
                                                                        Is (RUnbox (RApp (RUnbox (RVar (Succ Zero))) (RVar Zero))) -> True
                                                            _ -> False
                                                    _ -> False
                                        _ -> False
                                _ -> False

-- | Three erased proof applications keep their exact witnesses above a live call.
testNeedMultTreeProofWrappers :: Bool
testNeedMultTreeProofWrappers =
    case Is (TSizeLt SortSize TSize0 (TSizeUp TSize0)) of
        Is rel ->
            let repBody = TSizeArr rel TMatchability
                coBody = TCoArrR TMatchability TMatchability repBody
                codomain = TCoArr (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMatchability TMatchability coBody
             in case Is [ESizeOrd rel, ECoerR TMatchability TMatchability, ECoer TMatchability TMatchability, ETerm TMatchability, ETerm (TAll ModeP (TTm (EMatch Unmatchable)) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) (TArr ModeP (TTm (EMatch Unmatchable)) (TVar Zero) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability codomain))] of
                    Is g ->
                        let h = EType (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) : g
                            fi = Succ (Succ (Succ (Succ (Succ Zero))))
                            xi = Succ (Succ (Succ (Succ Zero)))
                            f = EVar fi
                            x = EVar xi
                            app = EApp (ETApp f (TVar Zero)) x
                            nominal = CoVar (Succ (Succ (Succ Zero)))
                            representational = RCoVar (Succ (Succ Zero))
                            order = SOrdVar (Succ Zero)
                            body = ESizeOrdApp (ECoAppR (ECoApp app nominal) representational) order
                            fTy = TyTApp (TyVar (EThere (EThere (EThere (EThere (EThere EHere)))))) (KVarT EHere (WKHeadVal (liftedResult KMultiplicity)))
                            xTy = TyVar (EThere (EThere (EThere (EThere EHere))))
                            bodyTy = TySizeOrdApp (TyCoAppR (TyCoApp (TyApp fTy xTy) (CVar (EThere (EThere (EThere EHere))))) (RCVar (EThere (EThere EHere)))) (SO_Var (EThere EHere))
                            sourceTy = TyTApp (TyTLam (wfKTyLifted KMultiplicity) KMatchability bodyTy) KMultMany
                            multKind = wfKTyLifted KMultiplicity
                            relKind = KSizeLt KSize0 (KSizeUp KSize0)
                            fnKind = KAll flagKind multKind (kArrLifted flagKind (KVarT EHere (WKHeadVal (liftedResult KMultiplicity))) KMatchability (KCoArr (WRKBind wfKType) (WRKBind wfKType) KMatchability KMatchability (KCoArrR KMatchability KMatchability (KSizeArr relKind KMatchability))))
                            flagKind = KTm TyMatch (liftedResult KMatchability) Refl
                            wf =
                                ExtendCtx
                                    (TypeEntry multKind)
                                    ( ExtendCtx
                                        (SizeOrdEntry ISOPLt relKind)
                                        ( ExtendCtx
                                            (RepEntry (liftedResult KMatchability) (liftedResult KMatchability))
                                            ( ExtendCtx
                                                (NomEntry KMatchability KMatchability)
                                                ( ExtendCtx
                                                    (TermEntry (SomeRuntimeType (liftedResult KMatchability)))
                                                    (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult fnKind))) EmptyCtx)
                                                )
                                            )
                                        )
                                    )
                         in case Is (ETApp (ETLam ModeP (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) body) TMultMany) of
                                Is e -> case checkTypedUsage [] g e sourceTy of
                                    Just (CheckedTypedUsage [UZero, UZero, UZero, UMult old, UMult MOne] (TUOTApp (TUOTLam checkedUse SUZero))) ->
                                        case (eqMult old (MVar fi), stepOfIn [] NoRoles g e, recoverMultAppTree [] h body wf bodyTy checkedUse) of
                                            (Just Refl, Just (Stepped target STBeta), Just (Refl, tree)) ->
                                                let call = EApp (ETApp (EVar xi) TMultMany) (EVar (Succ (Succ (Succ Zero))))
                                                    co = CoVar (Succ (Succ Zero))
                                                    rep = RCoVar (Succ Zero)
                                                    ev = SOrdVar Zero
                                                 in case ( eqE target (ESizeOrdApp (ECoAppR (ECoApp call co) rep) ev)
                                                         , eqE target (ESizeOrdApp (ECoAppR (ECoApp call (CoRefl TMatchability)) rep) ev)
                                                         , eqE target (ESizeOrdApp (ECoAppR (ECoApp call co) (RCoRefl TMatchability)) ev)
                                                         , eqE target (ESizeOrdApp (ECoAppR (ECoApp call co) rep) (SOrdUpLt TSize0))
                                                         ) of
                                                        (Just Refl, Nothing, Nothing, Nothing) ->
                                                            case preserveNeedMultTreeBeta [] g TMultMany MMany body KMultMany MOMany bodyTy tree of
                                                                LiveNeedStep
                                                                    (TySizeOrdApp (TyCoAppR (TyCoApp (TyApp (TyTApp _ KMultMany) _) (CVar (EThere (EThere EHere)))) (RCVar (EThere EHere))) (SO_Var EHere))
                                                                    (TUOSizeOrdApp (TUOCoAppR (TUOCoApp (TUOApp _ MOMany _ _))))
                                                                    (SCCons UZero UZero _ (SCCons UZero UZero _ (SCCons UZero UZero _ (SCCons (UMult MMany) (UMult MMany) _ (SCCons (UMult MOne) (UMult MOne) _ SCNil)))))
                                                                    edge@NUnbox ->
                                                                        case needStepTarget (RUnbox (RBox (Runtime.RCoApp (Runtime.RCoApp (Runtime.RCoApp (RApp (RUnbox (RVar fi)) (RVar xi))))))) edge of
                                                                            Is (Runtime.RCoApp (Runtime.RCoApp (Runtime.RCoApp (RApp (RUnbox (RVar (Succ (Succ (Succ (Succ Zero)))))) (RVar (Succ (Succ (Succ Zero)))))))) -> True
                                                                            _ -> False
                                                                _ -> False
                                                        _ -> False
                                            _ -> False
                                    _ -> False

-- | Removing an erased binder moves the local term level and keeps the older level.
testNeedMultLamBeta :: Bool
testNeedMultLamBeta =
    case Is [EType (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity), ETerm (TAll ModeP (TTm (EMatch Unmatchable)) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) (TArr ModeP (TTm (EMatch Unmatchable)) (TVar Zero) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMultiplicity TMultiplicity))] of
        Is g ->
            let p = TMultMul (TMultMul (TVar (Succ Zero)) (TVar (Succ (Succ Zero)))) (TVar Zero)
                grade = MMul (MMul (MVar (Succ (Succ Zero))) (MVar (Succ Zero))) (MVar (Succ (Succ (Succ Zero))))
                pKind = KMultMul (KMultMul (KVarT (EThere EHere) (WKHeadVal (liftedResult KMultiplicity))) (KVarT (EThere (EThere EHere)) (WKHeadVal (liftedResult KMultiplicity)))) (KVarO EHere (liftedResult KMultiplicity))
                body = EApp (ETApp (EVar (Succ (Succ (Succ Zero)))) p) (EVar Zero)
                lam = ELam ModeP TMultMany TMultiplicity body
                bodyTy = TyApp (TyTApp (TyVar (EThere (EThere (EThere EHere)))) pKind) (TyVar EHere)
                lamTy = TyLam KMultMany icrLifted KMultiplicity bodyTy (freshShiftedTy Zero TMultiplicity) (liftedResult KMultiplicity)
                h = EType (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) : g
                multKind = wfKTyLifted KMultiplicity
                flagKind = KTm TyMatch (liftedResult KMatchability) Refl
                fnKind = KAll flagKind multKind (kArrLifted flagKind (KVarT EHere (WKHeadVal (liftedResult KMultiplicity))) KMultiplicity KMultiplicity)
                wf = ExtendCtx (TypeEntry multKind) (ExtendCtx (TypeEntry multKind) (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult fnKind))) EmptyCtx))
                lamKind = kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultMany KMultiplicity KMultiplicity
                sourceTy = TyTApp (TyTLam (wfKTyLifted KMultiplicity) lamKind lamTy) KMultOne
             in case Is (ETApp (ETLam ModeP (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) lam) TMultOne) of
                    Is e -> case checkTypedUsage [] g e sourceTy of
                        Just (CheckedTypedUsage [UZero, UMult MOne] (TUOTApp (TUOTLam checkedUse@(TUOLam _ MOMany _ (TUOApp (Is old) _ _ _) _) SUZero))) ->
                            case (eqMult old grade, stepOfIn [] NoRoles g e, recoverMultAppTree [] h lam wf lamTy checkedUse) of
                                (Just Refl, Just (Stepped target STBeta), Just (Refl, tree)) ->
                                    case eqE target (ELam ModeP TMultMany TMultiplicity (EApp (ETApp (EVar (Succ (Succ Zero))) (TMultMul (TMultMul TMultOne (TVar (Succ Zero))) (TVar Zero))) (EVar Zero))) of
                                        Just Refl ->
                                            case preserveNeedMultTreeBeta [] g TMultOne MOne lam KMultOne MOOne lamTy tree of
                                                LiveNeedStep
                                                    (TyLam KMultMany _ KMultiplicity (TyApp (TyTApp (TyVar (EThere (EThere EHere))) (KMultMul (KMultMul KMultOne (KVarT (EThere EHere) _)) (KVarO EHere _))) (TyVar EHere)) fresh _)
                                                    (TUOLam _ MOMany _ (TUOApp (Is charged) (MOMul (MOMul MOOne MOVar) MOVar) (TUOTApp _) _) _)
                                                    (SCCons UZero UZero _ (SCCons (UMult MOne) (UMult MOne) _ SCNil))
                                                    edge@NUnbox ->
                                                        case ( lowerFresh TMultiplicity fresh
                                                             , eqMult charged (MMul (MMul MOne (MVar (Succ Zero))) (MVar (Succ (Succ Zero))))
                                                             , eqMult charged (MMul (MMul MOne (MVar (Succ Zero))) (MVar (Succ (Succ (Succ Zero)))))
                                                             , eqMult charged (MMul (MMul MOne (MVar Zero)) (MVar (Succ (Succ Zero))))
                                                             ) of
                                                            (Refl, Just Refl, Nothing, Nothing) ->
                                                                case needStepTarget (RUnbox (RBox (RLam (RApp (RUnbox (RVar (Succ (Succ (Succ Zero))))) (RVar Zero))))) edge of
                                                                    Is (RLam (RApp (RUnbox (RVar (Succ (Succ Zero)))) (RVar Zero))) -> True
                                                            _ -> False
                                                _ -> False
                                        Nothing -> False
                                _ -> False
                        _ -> False

-- | Opening p shifts the inner q level. Opening q then instantiates that level.
testNeedNestedMultBeta :: Bool
testNeedNestedMultBeta =
    case Is [ETerm TMatchability, ETerm (TAll ModeP (TTm (EMatch Unmatchable)) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) (TArr ModeP (TTm (EMatch Unmatchable)) (TVar Zero) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability))] of
        Is g ->
            let k = KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity
                h = EType k : g
                fi = Succ (Succ (Succ Zero))
                xi = Succ (Succ Zero)
                inner = EApp (ETApp (EVar fi) (TVar Zero)) (EVar xi)
                middle = EApp (ETApp (EVar xi) (TVar Zero)) (EVar (Succ Zero))
                final = EApp (ETApp (EVar (Succ Zero)) TMultMany) (EVar Zero)
                innerTy = TyApp (TyTApp (TyVar (EThere (EThere (EThere EHere)))) (KVarT EHere (WKHeadVal (liftedResult KMultiplicity)))) (TyVar (EThere (EThere EHere)))
                nested = ETLam ModeP k inner
                nestedTy = TyTLam (wfKTyLifted KMultiplicity) KMatchability innerTy
                outerTy = TyTLam (wfKTyLifted KMultiplicity) (KAll (KTm TyMatch (liftedResult KMatchability) Refl) (wfKTyLifted KMultiplicity) KMatchability) nestedTy
                multKind = wfKTyLifted KMultiplicity
                flagKind = KTm TyMatch (liftedResult KMatchability) Refl
                fnKind = KAll flagKind multKind (kArrLifted flagKind (KVarT EHere (WKHeadVal (liftedResult KMultiplicity))) KMatchability KMatchability)
                wf = ExtendCtx (TypeEntry multKind) (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult KMatchability))) (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult fnKind))) EmptyCtx))
                middleTree =
                    MultAppNode
                        (TVar Zero)
                        (MVar xi)
                        (kindTyScopedU [] h (TVar Zero) (KVarT EHere (WKHeadVal (liftedResult KMultiplicity))))
                        MOVar
                        (MultAppLeaf (ErasedBetaTApp (ErasedBetaBase (LitBranchVar xi))) (TUOTApp (TUOVar (Is h) (Is xi) (EThere (EThere EHere)))))
                        (MultAppLeaf (ErasedBetaBase (LitBranchVar (Succ Zero))) (TUOVar (Is h) (Is (Succ Zero)) (EThere EHere)))
             in case Is (ETApp (ETLam ModeP k nested) TMultOne) of
                    Is e -> case (checkTypedUsage [] g e (TyTApp outerTy KMultOne), stepOfIn [] NoRoles g e) of
                        (Just (CheckedTypedUsage [UMult (MVar (Succ (Succ (Succ Zero)))), UMult MOne] (TUOTApp (TUOTLam checkedUse SUZero))), Just (Stepped target STBeta)) ->
                            case (eqE target (ETLam ModeP k middle), recoverMultAppTree [] h nested wf nestedTy checkedUse) of
                                (Just Refl, Just (Refl, tree)) -> case preserveNeedMultTreeBeta [] g TMultOne MOne nested KMultOne MOOne nestedTy tree of
                                    LiveNeedStep
                                        (TyTLam _ KMatchability middleTy)
                                        (TUOTLam (TUOApp _ MOVar (TUOTApp _) _) SUZero)
                                        (SCCons (UMult (MVar (Succ (Succ Zero)))) (UMult (MVar (Succ (Succ Zero)))) _ (SCCons (UMult MOne) (UMult MOne) _ SCNil))
                                        first@NUnbox ->
                                            case needStepTarget (eraseTerm e) first of
                                                Is (RBox (RApp (RUnbox (RVar (Succ (Succ Zero)))) (RVar (Succ Zero)))) ->
                                                    case Is (ETApp target TMultMany) of
                                                        Is call -> case (checkTypedUsage [] g call (TyTApp (TyTLam (wfKTyLifted KMultiplicity) KMatchability middleTy) KMultMany), stepOfIn [] NoRoles g call) of
                                                            (Just (CheckedTypedUsage [UMult (MVar (Succ (Succ Zero))), UMult MOne] _), Just (Stepped result STBeta)) ->
                                                                case (eqE result final, eqE result (EApp (ETApp (EVar (Succ Zero)) TMultOne) (EVar Zero))) of
                                                                    (Just Refl, Nothing) ->
                                                                        case preserveNeedMultTreeBeta [] g TMultMany MMany middle KMultMany MOMany middleTy middleTree of
                                                                            LiveNeedStep
                                                                                (TyApp (TyTApp (TyVar (EThere EHere)) KMultMany) (TyVar EHere))
                                                                                (TUOApp _ MOMany (TUOTApp _) _)
                                                                                (SCCons (UMult MMany) (UMult MMany) _ (SCCons (UMult MOne) (UMult MOne) _ SCNil))
                                                                                second@NUnbox ->
                                                                                    case needStepTarget (eraseTerm call) second of
                                                                                        Is (RApp (RUnbox (RVar (Succ Zero))) (RVar Zero)) -> True
                                                                            _ -> False
                                                                    _ -> False
                                                            _ -> False
                                                _ -> False
                                    _ -> False
                                _ -> False
                        _ -> False

-- | The three erased proof binders keep their zero head usage through beta.
testNeedMultProofLamBeta :: Bool
testNeedMultProofLamBeta =
    case Is [ETerm TMatchability, ETerm (TAll ModeP (TTm (EMatch Unmatchable)) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) (TArr ModeP (TTm (EMatch Unmatchable)) (TVar Zero) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability))] of
        Is g ->
            let k = KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity
                relation = TSizeLt SortSize TSize0 (TSizeUp TSize0)
                h = ESizeOrd relation : ECoerR TMatchability TMatchability : ECoer TMatchability TMatchability : EType k : g
                fi = Succ (Succ (Succ (Succ (Succ Zero))))
                xi = Succ (Succ (Succ (Succ Zero)))
                qi = Succ (Succ (Succ Zero))
                inner = EApp (ETApp (EVar fi) (TVar qi)) (EVar xi)
                body = ECoLam TMatchability TMatchability (ECoLamR TMatchability TMatchability (ESizeOrdLam relation inner))
                multKind = KVarT (EThere (EThere (EThere EHere))) (WKHeadVal (liftedResult KMultiplicity))
                innerTy = TyApp (TyTApp (TyVar (EThere (EThere (EThere (EThere (EThere EHere)))))) multKind) (TyVar (EThere (EThere (EThere (EThere EHere)))))
                relKind = KSizeLt KSize0 (KSizeUp KSize0)
                sizeKind = KSizeArr relKind KMatchability
                repKind = KCoArrR KMatchability KMatchability sizeKind
                bodyKind = KCoArr (WRKBind wfKType) (WRKBind wfKType) KMatchability KMatchability repKind
                bodyTy = TyCoLam (WRKBind wfKType) (WRKBind wfKType) KMatchability KMatchability repKind (TyCoLamR KMatchability KMatchability sizeKind (TySizeOrdLam ISOPLt relKind (Is TMatchability) KMatchability innerTy))
                tree =
                    MultAppCoLam
                        (Is (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))))
                        (Is (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))))
                        ( MultAppRepLam
                            ( MultAppOrderLam
                                TMatchability
                                ( MultAppNode
                                    (TVar qi)
                                    (MVar (Succ (Succ Zero)))
                                    (kindTyScopedU [] h (TVar qi) multKind)
                                    MOVar
                                    (MultAppLeaf (ErasedBetaTApp (ErasedBetaBase (LitBranchVar fi))) (TUOTApp (TUOVar (Is h) (Is fi) (EThere (EThere (EThere (EThere (EThere EHere))))))))
                                    (MultAppLeaf (ErasedBetaBase (LitBranchVar xi)) (TUOVar (Is h) (Is xi) (EThere (EThere (EThere (EThere EHere))))))
                                )
                                SUZero
                            )
                            SUZero
                        )
                        SUZero
             in case Is (ETApp (ETLam ModeP k body) TMultMany) of
                    Is e -> case (checkTypedUsage [] g e (TyTApp (TyTLam (wfKTyLifted KMultiplicity) bodyKind bodyTy) KMultMany), stepOfIn [] NoRoles g e) of
                        (Just (CheckedTypedUsage [UMult (MVar (Succ (Succ Zero))), UMult MOne] _), Just (Stepped target STBeta)) ->
                            case eqE target (ECoLam TMatchability TMatchability (ECoLamR TMatchability TMatchability (ESizeOrdLam relation (EApp (ETApp (EVar xi) TMultMany) (EVar qi))))) of
                                Just Refl -> case preserveNeedMultTreeBeta [] g TMultMany MMany body KMultMany MOMany bodyTy tree of
                                    LiveNeedStep
                                        (TyCoLam _ _ _ _ _ (TyCoLamR _ _ _ (TySizeOrdLam ISOPLt _ _ _ (TyApp (TyTApp _ KMultMany) _))))
                                        (TUOCoLam _ _ (TUOCoLamR (TUOSizeOrdLam (TUOApp _ MOMany _ _) SUZero) SUZero) SUZero)
                                        (SCCons (UMult MMany) (UMult MMany) _ (SCCons (UMult MOne) (UMult MOne) _ SCNil))
                                        edge@NUnbox ->
                                            case needStepTarget (eraseTerm e) edge of
                                                Is (Runtime.RCoLam (Runtime.RCoLam (Runtime.RCoLam (RApp (RUnbox (RVar (Succ (Succ (Succ (Succ Zero)))))) (RVar (Succ (Succ (Succ Zero)))))))) -> True
                                                _ -> False
                                    _ -> False
                                Nothing -> False
                        _ -> False

-- | A retained application still returns the family at its original argument.
testNeedMultRetainedBeta :: Bool
testNeedMultRetainedBeta =
    case Is [MkDecl [KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMatchability] [MkCon []]] of
        Is sig -> case Is [ETerm TMatchability, ETerm TMatchability, ETerm (TAll ModeP (TTm (EMatch Unmatchable)) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) (TPi ModeP Required (TVar Zero) TMatchability (TApp (TCon Zero) (TVar Zero))))] of
            Is g ->
                let k = KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity
                    h = EType k : g
                    p = TVar Zero
                    innerP = TVar (Succ Zero)
                    fIndex = Succ (Succ (Succ (Succ Zero)))
                    arg = EVar (Succ Zero)
                    inner = EApp (ETApp (EVar fIndex) innerP) (EVar Zero)
                    lam = ELamR ModeP Required p TMatchability inner
                    body = EApp lam arg
                    hTy = TyTApp (TyVar (EThere (EThere (EThere (EThere EHere))))) (KVarT (EThere EHere) (WKHeadVal (liftedResult KMultiplicity)))
                    innerTy = TyAppR hTy (TyVarR EHere)
                    lamTy = TyLamR (KVarT EHere (WKHeadVal (liftedResult KMultiplicity))) KMatchability (KApp (KCon LHere) (KVarR EHere (liftedResult KMatchability)) TRKType) innerTy
                    bodyTy = TyAppR lamTy (TyVar (EThere EHere))
                    multKind = wfKTyLifted KMultiplicity
                    fnKind = KAll (KTm TyMatch (liftedResult KMatchability) Refl) multKind (KPi Refl (KVarT EHere (WKHeadVal (liftedResult KMultiplicity))) KMatchability (KApp (KCon LHere) (KVarR EHere (liftedResult KMatchability)) TRKType))
                    wf =
                        ExtendCtx
                            (TypeEntry multKind)
                            ( ExtendCtx
                                (TermEntry (SomeRuntimeType (liftedResult KMatchability)))
                                (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult KMatchability))) (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult fnKind))) EmptyCtx))
                            )
                    targetLam =
                        ELamR
                            ModeP
                            Required
                            TMultMany
                            TMatchability
                            (EApp (ETApp (EVar (Succ (Succ (Succ Zero)))) TMultMany) (EVar Zero))
                 in case Is (ETApp (ETLam ModeP k body) TMultMany) of
                        Is e -> case (checkTypedUsage sig h body bodyTy, stepOfIn sig NoRoles g e) of
                            (Just (CheckedTypedUsage [UZero, UMult (MVar (Succ (Succ (Succ Zero)))), UZero, UMult MOne] checkedUse), Just (Stepped target STBeta)) ->
                                case (eqE target (EApp targetLam (EVar Zero)), eqE target (EApp targetLam (EVar (Succ Zero))), recoverMultAppTree sig h body wf bodyTy checkedUse) of
                                    (Just Refl, Nothing, Just (Refl, tree)) ->
                                        case preserveNeedMultTreeBeta sig g TMultMany MMany body KMultMany MOMany bodyTy tree of
                                            LiveNeedStep
                                                (TyAppR (TyLamR KMultMany _ (KApp (KCon LHere) (KVarR EHere _) TRKType) (TyAppR (TyTApp _ KMultMany) (TyVarR EHere))) (TyVar EHere))
                                                (TUOAppR _ MOMany (TUOLamR _ MOMany (TUOAppR _ MOMany (TUOTApp _) (TUOVarR _ _ EHere)) _) (TUOVar _ _ EHere))
                                                (SCCons (UMult MMany) (UMult MMany) _ (SCCons UZero UZero _ (SCCons (UMult MOne) (UMult MOne) _ SCNil)))
                                                edge@NUnbox ->
                                                    case needStepTarget (eraseTerm e) edge of
                                                        Is (RApp (RLam (RApp (RUnbox (RVar (Succ (Succ (Succ Zero))))) (RVar Zero))) (RVar Zero)) -> True
                                                        _ -> False
                                            _ -> False
                                    _ -> False
                            _ -> False

-- | A let uses both the transported head bound and its checked freshness.
testNeedMultLetBeta :: Bool
testNeedMultLetBeta =
    case Is [ETerm TMatchability, ETerm (TAll ModeP (TTm (EMatch Unmatchable)) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) (TArr ModeP (TTm (EMatch Unmatchable)) (TVar Zero) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability))] of
        Is g ->
            let k = KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity
                h = EType k : g
                fi = Succ (Succ (Succ Zero))
                p = TVar Zero
                innerP = TVar (Succ Zero)
                arg = EVar (Succ Zero)
                inside = EApp (ETApp (EVar fi) innerP) (EVar Zero)
                body = ELet p TMatchability arg inside
                innerTy = TyApp (TyTApp (TyVar (EThere (EThere (EThere EHere)))) (KVarT (EThere EHere) (WKHeadVal (liftedResult KMultiplicity)))) (TyVar EHere)
                index = LetIndexFresh (TUApp (TUTApp TUVar (freshShiftedTy Zero p)) TUVar)
                typing = TyLet (KVarT EHere (WKHeadVal (liftedResult KMultiplicity))) KMatchability (TyVar (EThere EHere)) innerTy (freshShiftedTy Zero TMatchability) index
                multKind = wfKTyLifted KMultiplicity
                flagKind = KTm TyMatch (liftedResult KMatchability) Refl
                fnKind = KAll flagKind multKind (kArrLifted flagKind (KVarT EHere (WKHeadVal (liftedResult KMultiplicity))) KMatchability KMatchability)
                wf = ExtendCtx (TypeEntry multKind) (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult KMatchability))) (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult fnKind))) EmptyCtx))
                targetBody = EApp (ETApp (EVar (Succ (Succ Zero))) TMultOne) (EVar Zero)
             in case Is (ETApp (ETLam ModeP k body) TMultOne) of
                    Is e -> case (checkTypedUsage [] g e (TyTApp (TyTLam (wfKTyLifted KMultiplicity) KMatchability typing) KMultOne), stepOfIn [] NoRoles g e) of
                        (Just (CheckedTypedUsage [UMult (MVar (Succ (Succ Zero))), UMult MOne] (TUOTApp (TUOTLam checkedUse SUZero))), Just (Stepped target STBeta)) ->
                            case (eqE target (ELet TMultOne TMatchability (EVar Zero) targetBody), recoverMultAppTree [] h body wf typing checkedUse) of
                                (Just Refl, Just (Refl, tree)) -> case preserveNeedMultTreeBeta [] g TMultOne MOne body KMultOne MOOne typing tree of
                                    LiveNeedStep
                                        (TyLet KMultOne _ (TyVar EHere) (TyApp (TyTApp _ KMultOne) (TyVar EHere)) _ (LetIndexFresh _))
                                        (TUOLet _ MOOne (TUOVar _ _ EHere) (TUOApp _ MOOne (TUOTApp _) _) _ (LTVUnused _))
                                        (SCCons (UMult MOne) (UMult MOne) _ (SCCons (UMult MOne) (UMult MOne) _ SCNil))
                                        edge@NUnbox ->
                                            case needStepTarget (eraseTerm e) edge of
                                                Is (RLet (RVar Zero) (RApp (RUnbox (RVar (Succ (Succ Zero)))) (RVar Zero))) -> True
                                                _ -> False
                                    _ -> False
                                _ -> False
                        _ -> False

-- | A One let cannot expose its cell in a retained type argument.
testNeedMultLetIndex :: Bool
testNeedMultLetIndex =
    let k = KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity
        f = TAll ModeP (TTm (EMatch Unmatchable)) k TMatchability
        body = ETApp (EVar (Succ Zero)) (TVar Zero)
     in isNothing (checkClosed [] (ELam ModeP TMultOne f (ELet TMultOne TMultiplicity EMultOne body)))
            && isJust (checkClosed [] (ELam ModeP TMultOne f (ELet TMultMany TMultiplicity EMultOne body)))

-- | A directed coercion exposes the instantiated grade on application.
testNeedMultSubMultBeta :: Bool
testNeedMultSubMultBeta =
    case Is [ETerm TMatchability, ETerm (TArr ModeP (TTm (EMatch Unmatchable)) TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability)] of
        Is g ->
            let k = KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity
                h = EType k : g
                f = EVar (Succ (Succ Zero))
                x = EVar (Succ Zero)
                p = TVar Zero
                cast = SMCoOne ModeP (TTm (EMatch Unmatchable)) p TMatchability TMatchability
                fTy = TyVar (EThere (EThere EHere))
                sm = Kernel.SMOne (KTm TyMatch (liftedResult KMatchability) Refl) (KVarT EHere (WKHeadVal (liftedResult KMultiplicity))) (liftedResult KMatchability) (liftedResult KMatchability)
                body = EApp (ESubMult f cast) x
                typing = TyApp (TySubMult fTy sm) (TyVar (EThere EHere))
                flagKind = KTm TyMatch (liftedResult KMatchability) Refl
                fnKind = kArrLifted flagKind KMultOne KMatchability KMatchability
                wf = ExtendCtx (TypeEntry (wfKTyLifted KMultiplicity)) (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult KMatchability))) (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult fnKind))) EmptyCtx))
                reversed = ESubMult (ELam ModeP TMultMany TMatchability (EVar Zero)) (SMCoOne ModeP (TTm (EMatch Unmatchable)) TMultOne TMatchability TMatchability)
             in case Is (ETApp (ETLam ModeP k body) TMultMany) of
                    Is e -> case (checkTypedUsage [] g e (TyTApp (TyTLam (wfKTyLifted KMultiplicity) KMatchability typing) KMultMany), stepOfIn [] NoRoles g e) of
                        (Just (CheckedTypedUsage [UMult (MVar (Succ (Succ Zero))), UMult MOne] (TUOTApp (TUOTLam checkedUse SUZero))), Just (Stepped target STBeta)) ->
                            case (eqE target (EApp (ESubMult (EVar (Succ Zero)) (SMCoOne ModeP (TTm (EMatch Unmatchable)) TMultMany TMatchability TMatchability)) (EVar Zero)), recoverMultAppTree [] h body wf typing checkedUse) of
                                (Just Refl, Just (Refl, tree)) -> case preserveNeedMultTreeBeta [] g TMultMany MMany body KMultMany MOMany typing tree of
                                    LiveNeedStep
                                        (TyApp (TySubMult (TyVar (EThere EHere)) (Kernel.SMOne _ KMultMany _ _)) (TyVar EHere))
                                        (TUOApp (Is MMany) MOMany (TUOSubMult (Kernel.SMOne _ KMultMany _ _) _) _)
                                        (SCCons (UMult MMany) (UMult MMany) _ (SCCons (UMult MOne) (UMult MOne) _ SCNil))
                                        edge@NUnbox ->
                                            case needStepTarget (eraseTerm e) edge of
                                                Is (RApp (RVar (Succ Zero)) (RVar Zero)) -> isNothing (checkClosed [] reversed)
                                    _ -> False
                                _ -> False
                        _ -> False

-- | Nominal and representational casts preserve the substituted arrow and charge.
testNeedMultCastsBeta :: Bool
testNeedMultCastsBeta =
    case Is [ETerm TMatchability, ETerm (TAll ModeP (TTm (EMatch Unmatchable)) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) (TArr ModeP (TTm (EMatch Unmatchable)) (TVar Zero) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability))] of
        Is g ->
            let flag = TTm (EMatch Unmatchable)
                k = KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity
                p = TVar Zero
                fnType = TArr ModeP flag p (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability
                fn = ETApp (EVar (Succ (Succ Zero))) p
                arg = EVar (Succ Zero)
                nominal = CoRefl fnType
                rep = RCoSym (RCoRefl fnType)
                body = EApp (ECastR (ECast fn nominal) rep) arg
                multKind = wfKTyLifted KMultiplicity
                flagKind = KTm TyMatch (liftedResult KMatchability) Refl
                fnKind = kArrLifted flagKind (KVarT EHere (WKHeadVal (liftedResult KMultiplicity))) KMatchability KMatchability
                wf = ExtendCtx (TermEntry (SomeRuntimeType (liftedResult KMatchability))) (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult (KAll flagKind multKind fnKind)))) EmptyCtx)
                typedFn = TyTApp (TyVar (EThere (EThere EHere))) (KVarT EHere (WKHeadVal (liftedResult KMultiplicity)))
                typedCast = TyCast typedFn (CRefl fnKind) (liftedResult fnKind)
                typedCasts = TyCastR typedCast (RCSym (RCRefl fnKind)) (liftedResult fnKind)
                sourceTy = TyTApp (TyTLam multKind KMatchability (TyApp typedCasts (TyVar (EThere EHere)))) KMultMany
                newFn = ETApp (EVar (Succ Zero)) TMultMany
                newArg = EVar Zero
                newType = TArr ModeP flag TMultMany (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability
                oldType = TArr ModeP flag TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability
                newNom = ECast newFn (CoRefl newType)
                exact = EApp (ECastR newNom (RCoSym (RCoRefl newType))) newArg
                wrongRole = EApp (ECast newNom (CoRefl newType)) newArg
                wrongWitness = EApp (ECastR newNom (RCoRefl newType)) newArg
                wrongEndpoint = EApp (ECastR newNom (RCoSym (RCoRefl oldType))) newArg
             in case Is (ETApp (ETLam ModeP k body) TMultMany) of
                    Is source -> case (checkNeedMultBeta [] g ModeP TMultMany body wf sourceTy, stepOfIn [] NoRoles g source) of
                        (Just (CheckedMultBeta [UMult (MVar (Succ (Succ Zero))), UMult MOne] MMany MOMany (TUOTApp (TUOTLam (TUOApp _ MOVar (TUOCastR (RCSym (RCRefl _)) (TUOCast (CRefl _) _)) _) SUZero)) live), Just (Stepped target STBeta)) ->
                            case ( eqE target exact
                                 , eqE target wrongRole
                                 , eqE target wrongWitness
                                 , eqE target wrongEndpoint
                                 , eraseTerm wrongRole
                                 , eraseTerm wrongWitness
                                 ) of
                                (Just Refl, Nothing, Nothing, Nothing, RApp (RUnbox (RVar (Succ Zero))) (RVar Zero), RApp (RUnbox (RVar (Succ Zero))) (RVar Zero)) ->
                                    case live of
                                        LiveNeedStep
                                            (TyApp (TyCastR (TyCast (TyTApp _ KMultMany) (CRefl (KArr _ KMultMany _ _ _ _)) _) (RCSym (RCRefl (KArr _ KMultMany _ _ _ _))) _) (TyVar EHere))
                                            (TUOApp (Is MMany) MOMany (TUOCastR (RCSym (RCRefl _)) (TUOCast (CRefl _) _)) _)
                                            (SCCons (UMult MMany) (UMult MMany) _ (SCCons (UMult MOne) (UMult MOne) _ SCNil))
                                            edge@NUnbox -> case needStepTarget (eraseTerm source) edge of
                                                Is (RApp (RUnbox (RVar (Succ Zero))) (RVar Zero)) -> True
                                                _ -> False
                                        _ -> False
                                _ -> False
                        _ -> False

-- | An absurd branch inherits its sibling usage vector and substitutes it under multiplicity beta.
testNeedMultAbsurdBeta :: Bool
testNeedMultAbsurdBeta =
    case Is [ETerm TMatchability, ETerm TMatchability, ETerm (TAll ModeP (TTm (EMatch Unmatchable)) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) (TArr ModeP (TTm (EMatch Unmatchable)) (TVar Zero) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability))] of
        Is g ->
            let k = KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity
                p = TVar Zero
                left = TArr ModeP (TTm (EMatch Matchable)) p (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability
                right = TArr ModeP (TTm (EMatch Unmatchable)) p (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability
                scrut = EVar (Succ (Succ Zero))
                f = ETApp (EVar (Succ (Succ (Succ (Succ Zero))))) (TVar (Succ Zero))
                x = EVar (Succ (Succ (Succ Zero)))
                dead = EAbsurd TMatchability (CoVar Zero)
                body = ECoLam left right (ECaseMatch scrut TMatchability dead (EApp f x))
                multKind = wfKTyLifted KMultiplicity
                kindL = kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) (KVarT EHere (WKHeadVal (liftedResult KMultiplicity))) KMatchability KMatchability
                kindR = kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) (KVarT EHere (WKHeadVal (liftedResult KMultiplicity))) KMatchability KMatchability
                funKind = KAll (KTm TyMatch (liftedResult KMatchability) Refl) multKind kindR
                wf = ExtendCtx (TermEntry (SomeRuntimeType (liftedResult KMatchability))) (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult KMatchability))) (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult funKind))) EmptyCtx))
                unreachable = TyAbsurd (CVar EHere) (ApartArrMatch (NeqLt ltZeroSucc)) (liftedResult KMatchability)
                call = TyApp (TyTApp (TyVar (EThere (EThere (EThere (EThere EHere))))) (KVarT (EThere EHere) (WKHeadVal (liftedResult KMultiplicity)))) (TyVar (EThere (EThere (EThere EHere))))
                bodyTy = TyCoLam (WRKBind wfKType) (WRKBind wfKType) kindL kindR KMatchability (TyCaseMatch (TyVar (EThere (EThere EHere))) (liftedResult KMatchability) unreachable call)
                resultKind = KCoArr (WRKBind wfKType) (WRKBind wfKType) kindL kindR KMatchability
                sourceTy = TyTApp (TyTLam multKind resultKind bodyTy) KMultMany
                newL = TArr ModeP (TTm (EMatch Matchable)) TMultMany (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability
                newR = TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability
                newF = ETApp (EVar (Succ (Succ (Succ Zero)))) TMultMany
                newX = EVar (Succ (Succ Zero))
                newCase = ECaseMatch (EVar (Succ Zero)) TMatchability dead (EApp newF newX)
                exact = ECoLam newL newR newCase
                sameFlag = ECoLam newL newL newCase
             in case Is (ETApp (ETLam ModeP k body) TMultMany) of
                    Is source -> case (checkNeedMultBeta [] g ModeP TMultMany body wf sourceTy, stepOfIn [] NoRoles g source) of
                        ( Just (CheckedMultBeta [UMult MOne, UMult (MMul (MVar (Succ (Succ (Succ Zero)))) (MVar (Succ (Succ (Succ Zero))))), UMult MOne] MMany MOMany (TUOTApp (TUOTLam (TUOCoLam _ _ (TUOCaseMatch _ _ (TUOAbsurd (CVar EHere) _ _ _) _) SUZero) SUZero)) live)
                            , Just (Stepped target STBeta)
                            ) -> case (eqE target exact, synth [] NoRoles g sameFlag) of
                                (Just Refl, Nothing) -> case live of
                                    LiveNeedStep
                                        (TyCoLam _ _ _ _ _ (TyCaseMatch _ _ (TyAbsurd (CVar EHere) (ApartArrMatch _) _) (TyApp (TyTApp _ KMultMany) _)))
                                        (TUOCoLam _ _ (TUOCaseMatch _ _ (TUOAbsurd (CVar EHere) (ApartArrMatch _) (BFCCons UZero BFZero (BFCCons UZero BFZero (BFCCons (UMult MMany) (BFMult MMany) (BFCCons (UMult MOne) (BFMult MOne) BFCNil)))) _) _) SUZero)
                                        (SCCons (UMult MOne) (UMult MOne) _ (SCCons (UMult MMany) (UMult (MMul MMany MMany)) _ (SCCons (UMult MOne) (UMult MOne) _ SCNil)))
                                        edge@NUnbox -> case needStepTarget (eraseTerm source) edge of
                                            Is (RCoLam (RCase (RVar (Succ Zero)) [RAbsurd, RApp (RUnbox (RVar (Succ (Succ (Succ Zero))))) (RVar (Succ (Succ Zero)))])) -> True
                                            _ -> False
                                    _ -> False
                                _ -> False
                        _ -> False

-- | A constructor with existential, primitive, and multiplicity-polymorphic field slots opens at One and Many.
testNeedMultConSlotsBeta :: Bool
testNeedMultConSlotsBeta =
    case (Is [MkDecl [KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity] [MkCon [SEx (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))), SPrimField PInt, SField (TVar (Succ Zero)) TMatchability]]], Is [ETerm TMatchability]) of
        (Is sig, Is g) ->
            let k = KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity
                h = EType k : g
                decl :: LookupAlg [MkDecl [KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity] [MkCon [SEx (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))), SPrimField PInt, SField (TVar (Succ Zero)) TMatchability]]] Zero [KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity] [MkCon [SEx (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))), SPrimField PInt, SField (TVar (Succ Zero)) TMatchability]]
                decl = LookupAlg LHere AlgInd
                litZero = ELit (LInt (Nonnegative BZero))
                tags = [TagTy, TagPrim, TagTm]
             in case Is (ECon Zero Zero [TVar Zero] [TagTy, TagPrim, TagTm] [TMatchability] [] [ELit (LInt (Nonnegative BZero)), EVar (Succ Zero)]) of
                    Is body ->
                        let bodyTy = TyCon decl LHere (KArgsCons (KVarT EHere (WKHeadVal (liftedResult KMultiplicity))) KArgsNil) (SlotsEx KMatchability (SlotsPrim TyLit (SlotsField KMatchability (TyVar (EThere EHere)) SlotsNil)))
                            resKind = KApp (KCon LHere) (KVarT EHere (WKHeadVal (liftedResult KMultiplicity))) TRKType
                            wf = ExtendCtx (TermEntry (SomeRuntimeType (liftedResult KMatchability))) EmptyCtx
                            wfH = ExtendCtx (TypeEntry (wfKTyLifted KMultiplicity)) wf
                            oneTy = TyTApp (TyTLam (wfKTyLifted KMultiplicity) resKind bodyTy) KMultOne
                            manyTy = TyTApp (TyTLam (wfKTyLifted KMultiplicity) resKind bodyTy) KMultMany
                            expectedOne = ECon Zero Zero [TMultOne] tags [TMatchability] [] [litZero, EVar Zero]
                            expectedMany = ECon Zero Zero [TMultMany] tags [TMatchability] [] [litZero, EVar Zero]
                            recoveredOk = case checkTypedUsage sig h body bodyTy of
                                Just (CheckedTypedUsage [UZero, UMult (MVar (Succ Zero))] use) ->
                                    case recoverMultAppTree sig h body wfH bodyTy use of
                                        Just (Refl, MultAppCon _ _ (MultSlotsEx (MultSlotsPrim _ (MultSlotsField _ _ _ _ (MultSlotsNil _))))) -> True
                                        _ -> False
                                _ -> False
                            oneOk = case Is (ETApp (ETLam ModeP k body) TMultOne) of
                                Is src -> case (checkNeedMultBeta sig g ModeP TMultOne body wf oneTy, stepOfIn sig NoRoles g src) of
                                    (Just (CheckedMultBeta [UMult (MVar (Succ Zero))] MOne MOOne _ (LiveNeedStep (TyCon _ LHere (KArgsCons KMultOne KArgsNil) _) (TUOCon _ LHere (TSUEx (TSUPrim _ (TSUField (Is MOne) MOOne _ (TSUNil _))))) (SCCons (UMult MOne) (UMult MOne) _ SCNil) NUnbox)), Just (Stepped target STBeta)) ->
                                        isJust (eqE target expectedOne)
                                    _ -> False
                            manyOk = case Is (ETApp (ETLam ModeP k body) TMultMany) of
                                Is src -> case (checkNeedMultBeta sig g ModeP TMultMany body wf manyTy, stepOfIn sig NoRoles g src) of
                                    (Just (CheckedMultBeta [UMult (MVar (Succ Zero))] MMany MOMany _ (LiveNeedStep (TyCon _ LHere (KArgsCons KMultMany KArgsNil) _) (TUOCon _ LHere (TSUEx (TSUPrim _ (TSUField (Is MMany) MOMany _ (TSUNil _))))) (SCCons (UMult MMany) (UMult MMany) _ SCNil) NUnbox)), Just (Stepped target STBeta)) ->
                                        isJust (eqE target expectedMany)
                                    _ -> False
                         in recoveredOk && oneOk && manyOk

-- | Nested ordinary and retained cases inside lambdas open directly under multiplicity beta.
testNeedMultNestedCasesBeta :: Bool
testNeedMultNestedCasesBeta =
    let ordOk =
            case (Is [MkDecl [] [MkCon [], MkCon [SField TMultMany TMatchability]]], Is [ETerm (TCon Zero), ETerm (TAll ModeP (TTm (EMatch Unmatchable)) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) (TArr ModeP (TTm (EMatch Unmatchable)) (TVar Zero) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability))]) of
                (Is sig, Is g) ->
                    case Is (ELam ModeP (TVar Zero) TMatchability (ECase TMultOne (EVar (Succ (Succ Zero))) TMatchability [EApp (ETApp (EVar (Succ (Succ (Succ Zero)))) (TVar (Succ Zero))) (EVar Zero), ELam ModeP TMultMany TMatchability (EApp (ETApp (EVar (Succ (Succ (Succ (Succ Zero))))) (TVar (Succ (Succ Zero)))) (EVar (Succ Zero)))])) of
                        Is body ->
                            let k = KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity
                                decl :: LookupAlg [MkDecl [] [MkCon [], MkCon [SField TMultMany TMatchability]]] Zero [] [MkCon [], MkCon [SField TMultMany TMatchability]]
                                decl = LookupAlg LHere AlgInd
                                grades :: SlotMultsOk TMultOne [SField TMultMany TMatchability] [] [TMultMany]
                                grades = SlotMultsField MPOneL SlotMultsNil
                                flagKind = KTm TyMatch (liftedResult KMatchability) Refl
                                resKind = kArrLifted flagKind (KVarT EHere (WKHeadVal (liftedResult KMultiplicity))) KMatchability KMatchability
                                wf = ExtendCtx (TermEntry (SomeRuntimeType (liftedResult (KCon LHere)))) (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult (KAll flagKind (wfKTyLifted KMultiplicity) resKind)))) EmptyCtx)
                                sourceTy ::
                                    HasType
                                        [MkDecl [] [MkCon [], MkCon [SField TMultMany TMatchability]]]
                                        [ETerm (TCon Zero), ETerm (TAll ModeP (TTm (EMatch Unmatchable)) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) (TArr ModeP (TTm (EMatch Unmatchable)) (TVar Zero) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability))]
                                        (ETApp (ETLam ModeP (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) body) TMultOne)
                                        (TArr ModeP (TTm (EMatch Unmatchable)) TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability)
                                sourceTy =
                                    TyTApp
                                        ( TyTLam
                                            (wfKTyLifted KMultiplicity)
                                            resKind
                                            ( TyLam
                                                (KVarT EHere (WKHeadVal (liftedResult KMultiplicity)))
                                                icrLifted
                                                KMatchability
                                                ( TyCase
                                                    KMultOne
                                                    (TyVar (EThere (EThere EHere)))
                                                    decl
                                                    KArgsNil
                                                    (liftedResult KMatchability)
                                                    ( AltsCons
                                                        SlotMultsNil
                                                        (TyApp (TyTApp (TyVar (EThere (EThere (EThere EHere)))) (KVarT (EThere EHere) (WKHeadVal (liftedResult KMultiplicity)))) (TyVar EHere))
                                                        ( AltsCons
                                                            grades
                                                            (TyLam KMultMany icrLifted KMatchability (TyApp (TyTApp (TyVar (EThere (EThere (EThere (EThere EHere))))) (KVarT (EThere (EThere EHere)) (WKHeadVal (liftedResult KMultiplicity)))) (TyVar (EThere EHere))) (freshShiftedTy Zero TMatchability) (liftedResult KMatchability))
                                                            AltsNil
                                                        )
                                                    )
                                                )
                                                (freshShiftedTy Zero TMatchability)
                                                (liftedResult KMatchability)
                                            )
                                        )
                                        KMultOne
                                newArm0 = EApp (ETApp (EVar (Succ (Succ Zero))) TMultOne) (EVar Zero)
                                newArm1 = ELam ModeP TMultMany TMatchability (EApp (ETApp (EVar (Succ (Succ (Succ Zero)))) TMultOne) (EVar (Succ Zero)))
                                exact = ELam ModeP TMultOne TMatchability (ECase TMultOne (EVar (Succ Zero)) TMatchability [newArm0, newArm1])
                             in case Is (ETApp (ETLam ModeP k body) TMultOne) of
                                    Is src -> case (checkNeedMultBeta sig g ModeP TMultOne body wf sourceTy, stepOfIn sig NoRoles g src) of
                                        (Just (CheckedMultBeta [UMult MOne, UMult MOne] MOne MOOne _ (LiveNeedStep (TyLam KMultOne _ _ (TyCase KMultOne _ _ _ _ _) _ _) (TUOLam _ MOOne _ (TUOCase (Is MOne) MOOne _ _ _) _) (SCCons (UMult MOne) (UMult MOne) _ (SCCons (UMult MOne) (UMult MOne) _ SCNil)) NUnbox)), Just (Stepped target STBeta)) ->
                                            isJust (eqE target exact)
                                        _ -> False
        retOk =
            case (Is [MkDecl [] [MkCon [], MkCon []]], Is [ETerm (TCon Zero), ETerm (TAll ModeP (TTm (EMatch Unmatchable)) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) (TArr ModeP (TTm (EMatch Unmatchable)) (TVar Zero) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability))]) of
                (Is sig, Is g) ->
                    case Is (ELam ModeP (TVar Zero) TMatchability (ECaseR TMultOne (TVar (Succ (Succ Zero))) (EVar (Succ (Succ Zero))) (CoRefl (TVar (Succ (Succ Zero)))) TMatchability [ECoLam (TVar (Succ (Succ Zero))) (TPro Zero Zero [] []) (EApp (ETApp (EVar (Succ (Succ (Succ (Succ Zero))))) (TVar (Succ (Succ Zero)))) (EVar (Succ Zero))), ECoLam (TVar (Succ (Succ Zero))) (TPro Zero (Succ Zero) [] []) (EApp (ETApp (EVar (Succ (Succ (Succ (Succ Zero))))) (TVar (Succ (Succ Zero)))) (EVar (Succ Zero)))])) of
                        Is body ->
                            let decl :: LookupAlg [MkDecl [] [MkCon [], MkCon []]] Zero [] [MkCon [], MkCon []]
                                decl = LookupAlg LHere AlgInd
                                idxK = KVarO (EThere (EThere EHere)) (liftedResult (KCon LHere))
                                armBodyTy = TyApp (TyTApp (TyVar (EThere (EThere (EThere (EThere EHere))))) (KVarT (EThere (EThere EHere)) (WKHeadVal (liftedResult KMultiplicity)))) (TyVar (EThere EHere))
                                arm0Ty = TyCoLam (WRKBind (wfKTyLifted (KCon LHere))) (WRKBind (wfKTyLifted (KCon LHere))) idxK (KPro decl KArgsNil LHere FieldsOfNil KFieldsNil) KMatchability armBodyTy
                                arm1Ty = TyCoLam (WRKBind (wfKTyLifted (KCon LHere))) (WRKBind (wfKTyLifted (KCon LHere))) idxK (KPro decl KArgsNil (LThere LHere) FieldsOfNil KFieldsNil) KMatchability armBodyTy
                                caseRTy = TyCaseR KMultOne (TyVar (EThere (EThere EHere))) idxK (CRefl idxK) decl KArgsNil KMatchability (AltsRCons FieldsOfNil FieldMultsNil arm0Ty (AltsRCons FieldsOfNil FieldMultsNil arm1Ty AltsRNil))
                                bodyTy = TyLam (KVarT EHere (WKHeadVal (liftedResult KMultiplicity))) icrLifted KMatchability caseRTy (freshShiftedTy Zero TMatchability) (liftedResult KMatchability)
                                flagKind = KTm TyMatch (liftedResult KMatchability) Refl
                                resKind = kArrLifted flagKind (KVarT EHere (WKHeadVal (liftedResult KMultiplicity))) KMatchability KMatchability
                                wf = ExtendCtx (TermEntry (SomeRuntimeType (liftedResult (KCon LHere)))) (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult (KAll flagKind (wfKTyLifted KMultiplicity) resKind)))) EmptyCtx)
                                sourceTy ::
                                    HasType
                                        [MkDecl [] [MkCon [], MkCon []]]
                                        [ETerm (TCon Zero), ETerm (TAll ModeP (TTm (EMatch Unmatchable)) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) (TArr ModeP (TTm (EMatch Unmatchable)) (TVar Zero) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability))]
                                        (ETApp (ETLam ModeP (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) body) TMultOne)
                                        (TArr ModeP (TTm (EMatch Unmatchable)) TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability)
                                sourceTy = TyTApp (TyTLam (wfKTyLifted KMultiplicity) resKind bodyTy) KMultOne
                             in case checkNeedMultBeta sig g ModeP TMultOne body wf sourceTy of
                                    Just (CheckedMultBeta [UMult MOne, UMult MOne] MOne MOOne _ (LiveNeedStep (TyLam KMultOne _ _ (TyCaseR KMultOne _ _ _ _ _ _ _) _ _) (TUOLam _ MOOne _ (TUOCaseR (Is MOne) MOOne _ _ _) _) (SCCons (UMult MOne) (UMult MOne) _ (SCCons (UMult MOne) (UMult MOne) _ SCNil)) NUnbox)) -> True
                                    _ -> False
     in ordOk && retOk

-- | Recursive EFix, ESolo/ECaseSolo, and non-leaf EIntAdd all open under multiplicity beta.
testNeedMultFixSoloAddBeta :: Bool
testNeedMultFixSoloAddBeta =
    let flagKind = KTm TyMatch (liftedResult KMatchability) Refl
        multKind = wfKTyLifted KMultiplicity
        fixAndSoloOk =
            case Is [ETerm TMatchability, ETerm (TAll ModeP (TTm (EMatch Unmatchable)) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) (TArr ModeP (TTm (EMatch Unmatchable)) (TVar Zero) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability))] of
                Is g ->
                    let fnKind = KAll flagKind multKind (kArrLifted flagKind (KVarT EHere (WKHeadVal (liftedResult KMultiplicity))) KMatchability KMatchability)
                        wf = ExtendCtx (TermEntry (SomeRuntimeType (liftedResult KMatchability))) (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult fnKind))) EmptyCtx)
                        fixOk = case Is (EFix TMatchability (EApp (ETApp (EVar (Succ (Succ (Succ Zero)))) (TVar (Succ Zero))) (EVar (Succ (Succ Zero))))) of
                            Is fixBody ->
                                let fixBodyTy = TyFix KMatchability (TyApp (TyTApp (TyVar (EThere (EThere (EThere EHere)))) (KVarT (EThere EHere) (WKHeadVal (liftedResult KMultiplicity)))) (TyVar (EThere (EThere EHere))))
                                    fixSourceTy = TyTApp (TyTLam multKind KMatchability fixBodyTy) KMultOne
                                 in case checkNeedMultBeta [] g ModeP TMultOne fixBody wf fixSourceTy of
                                        Just (CheckedMultBeta [UMult MMany, UMult MMany] MOne MOOne _ (LiveNeedStep (TyFix _ _) (TUOFix _) (SCCons (UMult MMany) (UMult MMany) _ (SCCons (UMult MMany) (UMult MMany) _ SCNil)) NUnbox)) -> True
                                        _ -> False
                        soloOk = case Is (ECaseSolo (ESolo (EApp (ETApp (EVar (Succ (Succ Zero))) (TVar Zero)) (EVar (Succ Zero)))) (ELam ModeP TMultOne TMatchability (EVar Zero))) of
                            Is soloBody ->
                                let soloProdTy = TySolo KMatchability (TyApp (TyTApp (TyVar (EThere (EThere EHere))) (KVarT EHere (WKHeadVal (liftedResult KMultiplicity)))) (TyVar (EThere EHere)))
                                    soloArmTy = TyLam KMultOne icrLifted KMatchability (TyVar EHere) (freshShiftedTy Zero TMatchability) (liftedResult KMatchability)
                                    soloBodyTy = TyCaseSolo SoloOne soloProdTy soloArmTy (liftedResult KMatchability)
                                    soloSourceTy = TyTApp (TyTLam multKind KMatchability soloBodyTy) KMultOne
                                 in case checkNeedMultBeta [] g ModeP TMultOne soloBody wf soloSourceTy of
                                        Just (CheckedMultBeta [UMult (MVar (Succ (Succ Zero))), UMult MOne] MOne MOOne _ (LiveNeedStep (TyCaseSolo SoloOne (TySolo _ _) _ _) (TUOCaseSolo (Is MOne) MOOne (TUOSolo _) _) (SCCons (UMult MOne) (UMult MOne) _ (SCCons (UMult MOne) (UMult MOne) _ SCNil)) NUnbox)) -> True
                                        _ -> False
                     in fixOk && soloOk
        addOk =
            case Is [ETerm TMatchability, ETerm (TAll ModeP (TTm (EMatch Unmatchable)) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) (TArr ModeP (TTm (EMatch Unmatchable)) (TVar Zero) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepScalar SIntRep)) TMatchability (TPrim PInt)))] of
                Is g ->
                    case Is (ECaseLit (EIntAdd Int64Bits (EApp (ETApp (EVar (Succ (Succ Zero))) (TVar Zero)) (EVar (Succ Zero))) (ELit (LInt (Nonnegative BZero)))) TMatchability [] [] (EMatch Matchable)) of
                        Is addBody ->
                            let fnKind = KAll flagKind multKind (KArr flagKind (KVarT EHere (WKHeadVal (liftedResult KMultiplicity))) (KRepBoxed KLevVal) KRepScalar KMatchability KPrim)
                                wf = ExtendCtx (TermEntry (SomeRuntimeType (liftedResult KMatchability))) (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult fnKind))) EmptyCtx)
                                addScrutTy = TyIntAdd (TyApp (TyTApp (TyVar (EThere (EThere EHere))) (KVarT EHere (WKHeadVal (liftedResult KMultiplicity)))) (TyVar (EThere EHere))) TyLit
                                addBodyTy = TyCaseLit addScrutTy (liftedResult KMatchability) Refl LBNil TyMatch
                                addSourceTy = TyTApp (TyTLam multKind KMatchability addBodyTy) KMultOne
                             in case checkNeedMultBeta [] g ModeP TMultOne addBody wf addSourceTy of
                                    Just (CheckedMultBeta [UMult MMany, UMult MMany] MOne MOOne _ (LiveNeedStep (TyCaseLit (TyIntAdd (TyApp (TyTApp _ KMultOne) _) TyLit) _ Refl LBNil TyMatch) (TUOCaseLit (Is MMany) (TUOIntAdd (TUOApp (Is MOne) MOOne _ _) (TUOLit _)) _) (SCCons (UMult MMany) (UMult MMany) _ (SCCons (UMult MMany) (UMult MMany) _ SCNil)) NUnbox)) -> True
                                    _ -> False
     in fixAndSoloOk && addOk

type RecoveryScheme = TAll ModeP (TTm (EMatch Unmatchable)) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) (TArr ModeP (TTm (EMatch Unmatchable)) (TVar Zero) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability)
type RecoveryOuter = [EType (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity), ETerm TMatchability, ETerm RecoveryScheme]
type RecoveryScope = EType (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) : RecoveryOuter
type RecoveryFunction = EVar (Succ (Succ (Succ Zero)))
type RecoveryArgument = EVar (Succ (Succ Zero))
type RecoveryCall = EApp (ETApp RecoveryFunction (TVar Zero)) (EApp (ETApp RecoveryFunction (TMultMul (TVar (Succ Zero)) (TVar Zero))) RecoveryArgument)

-- | Both multiplicities and the stored polymorphic function are in scope.
recoveryContext :: WfCtx [] RecoveryScope
recoveryContext =
    ExtendCtx
        (TypeEntry (wfKTyLifted KMultiplicity))
        ( ExtendCtx
            (TypeEntry (wfKTyLifted KMultiplicity))
            ( ExtendCtx
                (TermEntry (SomeRuntimeType (liftedResult KMatchability)))
                ( ExtendCtx
                    (TermEntry (SomeRuntimeType (liftedResult (KAll (KTm TyMatch (liftedResult KMatchability) Refl) (wfKTyLifted KMultiplicity) (kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) (KVarT EHere (WKHeadVal (liftedResult KMultiplicity))) KMatchability KMatchability)))))
                    EmptyCtx
                )
            )
        )

-- | Type both calls against the same stored function.
recoveryTyping :: HasType [] RecoveryScope RecoveryCall TMatchability
recoveryTyping =
    TyApp
        (TyTApp (TyVar (EThere (EThere (EThere EHere)))) (KVarT EHere (WKHeadVal (liftedResult KMultiplicity))))
        (TyApp (TyTApp (TyVar (EThere (EThere (EThere EHere)))) (KMultMul (KVarT (EThere EHere) (WKHeadVal (liftedResult KMultiplicity))) (KVarT EHere (WKHeadVal (liftedResult KMultiplicity))))) (TyVar (EThere (EThere EHere))))

-- | Recover an application tree from the kernel's own graded derivation.
testNeedRecoverMultTree :: Bool
testNeedRecoverMultTree =
    case Is [EType (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity), ETerm TMatchability, ETerm (TAll ModeP (TTm (EMatch Unmatchable)) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) (TArr ModeP (TTm (EMatch Unmatchable)) (TVar Zero) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability))] of
        Is g ->
            case Is (EApp (ETApp (EVar (Succ (Succ (Succ Zero)))) (TVar Zero)) (EApp (ETApp (EVar (Succ (Succ (Succ Zero)))) (TMultMul (TVar (Succ Zero)) (TVar Zero))) (EVar (Succ (Succ Zero))))) of
                Is body ->
                    let h = EType (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) : g
                        targetF = EVar (Succ (Succ Zero))
                        targetX = EVar (Succ Zero)
                        targetCall = EApp (ETApp targetF TMultOne) (EApp (ETApp targetF (TMultMul (TVar Zero) TMultOne)) targetX)
                        wrongCall = EApp (ETApp targetF TMultOne) (EApp (ETApp targetF (TMultMul TMultOne (TVar Zero))) targetX)
                     in case Is (ETApp (ETLam ModeP (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) body) TMultOne) of
                            Is e -> case (checkTypedUsage [] h body recoveryTyping, stepOfIn [] NoRoles g e) of
                                (Just (CheckedTypedUsage (UZero : _) use), Just (Stepped target STBeta)) ->
                                    case (recoverMultAppTree [] h body recoveryContext recoveryTyping use, eqE target targetCall, eqE target wrongCall) of
                                        (Just (Refl, tree), Just Refl, Nothing) ->
                                            case preserveNeedMultTreeBeta [] g TMultOne MOne body KMultOne MOOne recoveryTyping tree of
                                                LiveNeedStep
                                                    (TyApp _ (TyApp _ (TyVar (EThere EHere))))
                                                    (TUOApp _ MOOne (TUOTApp _) (TUOApp (Is charged) (MOMul MOVar MOOne) (TUOTApp _) _))
                                                    (SCCons UZero UZero _ (SCCons _ _ _ (SCCons (UMult MMany) (UMult MMany) _ SCNil)))
                                                    edge@NUnbox ->
                                                        case eqMult charged (MMul (MVar (Succ (Succ Zero))) MOne) of
                                                            Just Refl -> case needStepTarget (RUnbox (RBox (RApp (RUnbox (RVar (Succ (Succ (Succ Zero))))) (RApp (RUnbox (RVar (Succ (Succ (Succ Zero))))) (RVar (Succ (Succ Zero))))))) edge of
                                                                Is (RApp (RUnbox (RVar (Succ (Succ Zero)))) (RApp (RUnbox (RVar (Succ (Succ Zero)))) (RVar (Succ Zero)))) -> True
                                                            Nothing -> False
                                                _ -> False
                                        _ -> False
                                _ -> False

-- | A runtime-relevant type entry keeps the same term lookup and usage.
testNeedRecoverRelevantVar :: Bool
testNeedRecoverRelevantVar =
    case Is [ETypeR TMatchability] of
        Is g -> case checkTypedUsage [] g (EVar Zero) (TyVarTR EHere) of
            Just (CheckedTypedUsage [UMult MOne] use) ->
                case recoverMultAppTree [] g (EVar Zero) (ExtendCtx (RelevantEntry (SomeRuntimeType (liftedResult KMatchability))) EmptyCtx) (TyVarTR EHere) use of
                    Just (Refl, MultAppLeaf (ErasedBetaBase (LitBranchVar Zero)) (TUOVarTR _ _ EHere)) -> True
                    _ -> False
            _ -> False

-- | A nested literal/add leaf preserves the two Many operand charges.
testNeedRecoverPrimitive :: Bool
testNeedRecoverPrimitive =
    case Is [ETerm (TPrim PInt), ETerm (TPrim PInt)] of
        Is g ->
            let wf = ExtendCtx (TermEntry (SomeRuntimeType (primitiveResult PInt))) (ExtendCtx (TermEntry (SomeRuntimeType (primitiveResult PInt))) EmptyCtx)
                typing = TyIntAdd TyLit (TyIntAdd (TyVar EHere) (TyVar (EThere EHere)))
             in case Is (EIntAdd Int64Bits (ELit (LInt (Nonnegative BZero))) (EIntAdd Int64Bits (EVar Zero) (EVar (Succ Zero)))) of
                    Is e -> case checkTypedUsage [] g e typing of
                        Just (CheckedTypedUsage [UMult MMany, UMult MMany] use) ->
                            case recoverMultAppTree [] g e wf typing use of
                                Just (Refl, MultAppLeaf (ErasedBetaBase (LitBranchAdd LitBranchValue (LitBranchAdd (LitBranchVar Zero) (LitBranchVar (Succ Zero))))) (TUOIntAdd (TUOLit _) (TUOIntAdd (TUOVar _ _ EHere) (TUOVar _ _ (EThere EHere))))) -> True
                                _ -> False
                        _ -> False

-- | A checked size-order lambda opens with its original proof and result type.
testNeedRecoverOrderLam :: Bool
testNeedRecoverOrderLam =
    case Is [ETerm (TSizeArr (TSizeLt SortSize TSize0 (TSizeUp TSize0)) TMatchability)] of
        Is g ->
            let k = KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity
                h = EType k : g
                rel = TSizeLt SortSize TSize0 (TSizeUp TSize0)
                relKind = KSizeLt KSize0 (KSizeUp KSize0)
                wf = ExtendCtx (TypeEntry (wfKTyLifted KMultiplicity)) (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult (KSizeArr relKind KMatchability)))) EmptyCtx)
                typing = TySizeOrdLam ISOPLt relKind (Is TMatchability) KMatchability (TySizeOrdApp (TyVar (EThere (EThere EHere))) (SO_Var EHere))
                outerWf = ExtendCtx (TermEntry (SomeRuntimeType (liftedResult (KSizeArr relKind KMatchability)))) EmptyCtx
                sourceTy = TyTApp (TyTLam (wfKTyLifted KMultiplicity) (KSizeArr relKind KMatchability) typing) KMultOne
                body = ESizeOrdLam rel (ESizeOrdApp (EVar (Succ (Succ Zero))) (SOrdVar Zero))
             in case Is (ETApp (ETLam ModeP k body) TMultOne) of
                    Is e -> case (checkTypedUsage [] h body typing, stepOfIn [] NoRoles g e, checkTypedUsage [] g e sourceTy) of
                        (Just (CheckedTypedUsage [UZero, UMult MOne] use), Just (Stepped target STBeta), Just (CheckedTypedUsage [UMult MOne] redexUse)) ->
                            case ( recoverMultAppTree [] h body wf typing use
                                 , recoverCheckedMultAppTree [] h body wf typing use
                                 , preserveCheckedNeedMultBeta [] g TMultOne body outerWf sourceTy redexUse
                                 , checkNeedMultBeta [] g ModeP TMultOne body outerWf sourceTy
                                 , eqE target (ESizeOrdLam rel (ESizeOrdApp (EVar (Succ Zero)) (SOrdVar Zero)))
                                 , eqE target (ESizeOrdLam rel (ESizeOrdApp (EVar (Succ Zero)) (SOrdUpLt TSize0)))
                                 ) of
                                (Nothing, Just _, Nothing, Just (CheckedMultBeta [UMult MOne] MOne MOOne (TUOTApp (TUOTLam (TUOSizeOrdLam _ SUZero) SUZero)) live), Just Refl, Nothing) ->
                                    case live of
                                        LiveNeedStep
                                            (TySizeOrdLam ISOPLt _ _ _ (TySizeOrdApp (TyVar (EThere EHere)) (SO_Var EHere)))
                                            (TUOSizeOrdLam (TUOSizeOrdApp (TUOVar _ _ (EThere EHere))) SUZero)
                                            (SCCons (UMult MOne) (UMult MOne) _ SCNil)
                                            edge@NUnbox -> case needStepTarget (eraseTerm e) edge of
                                                Is (Runtime.RCoLam (Runtime.RCoApp (RVar (Succ Zero)))) -> True
                                        _ -> False
                                _ -> False
                        _ -> False

type MatchBetaScope = [ETerm TMatchability, ETerm TMatchability, ETerm RecoveryScheme, ETerm RecoveryScheme]

-- | Both arms call a polymorphic function stored in a separate context entry.
matchBetaFunction :: WfEntry [] g (ETerm RecoveryScheme)
matchBetaFunction =
    TermEntry (SomeRuntimeType (liftedResult (KAll (KTm TyMatch (liftedResult KMatchability) Refl) (wfKTyLifted KMultiplicity) (kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) (KVarT EHere (WKHeadVal (liftedResult KMultiplicity))) KMatchability KMatchability))))

-- | The opened join lies below the substituted original join at One.
testNeedMultMatchBeta :: Bool
testNeedMultMatchBeta =
    case Is [ETerm TMatchability, ETerm TMatchability, ETerm (TAll ModeP (TTm (EMatch Unmatchable)) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) (TArr ModeP (TTm (EMatch Unmatchable)) (TVar Zero) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability)), ETerm (TAll ModeP (TTm (EMatch Unmatchable)) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) (TArr ModeP (TTm (EMatch Unmatchable)) (TVar Zero) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability))] of
        Is g ->
            let wf :: WfCtx [] MatchBetaScope
                wf = ExtendCtx (TermEntry (SomeRuntimeType (liftedResult KMatchability))) (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult KMatchability))) (ExtendCtx matchBetaFunction (ExtendCtx matchBetaFunction EmptyCtx)))
                k = KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity
                p = TVar Zero
                oldP = MVar (Succ (Succ (Succ (Succ Zero))))
                oldX = EVar (Succ (Succ Zero))
                yesArm = EApp (ETApp (EVar (Succ (Succ (Succ Zero)))) p) oldX
                noArm = EApp (ETApp (EVar (Succ (Succ (Succ (Succ Zero))))) p) oldX
                body = ECaseMatch (EVar (Succ Zero)) TMatchability yesArm noArm
                xTy = TyVar (EThere (EThere EHere))
                yesTy = TyApp (TyTApp (TyVar (EThere (EThere (EThere EHere)))) (KVarT EHere (WKHeadVal (liftedResult KMultiplicity)))) xTy
                noTy = TyApp (TyTApp (TyVar (EThere (EThere (EThere (EThere EHere))))) (KVarT EHere (WKHeadVal (liftedResult KMultiplicity)))) xTy
                typing = TyTApp (TyTLam (wfKTyLifted KMultiplicity) KMatchability (TyCaseMatch (TyVar (EThere EHere)) (liftedResult KMatchability) yesTy noTy)) KMultOne
                targetX = EVar (Succ Zero)
                newYes = EApp (ETApp (EVar (Succ (Succ Zero))) TMultOne) targetX
                newNo = EApp (ETApp (EVar (Succ (Succ (Succ Zero)))) TMultOne) targetX
             in case Is (ETApp (ETLam ModeP k body) TMultOne) of
                    Is source -> case (stepOfIn [] NoRoles g source, checkNeedMultBeta [] g ModeP TMultOne body wf typing) of
                        (Just (Stepped target STBeta), Just (CheckedMultBeta [UMult MOne, UMult old, UMult MMany, UMult MMany] MOne MOOne (TUOTApp (TUOTLam (TUOCaseMatch (Is MOne) _ _ _) SUZero)) live)) ->
                            case ( eqE target (ECaseMatch (EVar Zero) TMatchability newYes newNo)
                                 , eqE target (ECaseMatch (EVar Zero) TMatchability newNo newYes)
                                 , eqMult old (MMul oldP oldP)
                                 ) of
                                (Just Refl, Nothing, Just Refl) -> case live of
                                    LiveNeedStep
                                        (TyCaseMatch (TyVar EHere) _ (TyApp (TyTApp _ KMultOne) _) (TyApp (TyTApp _ KMultOne) _))
                                        (TUOCaseMatch (Is MOne) (TUOVar _ _ EHere) (TUOApp _ MOOne _ _) (TUOApp _ MOOne _ _))
                                        (SCCons (UMult MOne) (UMult MOne) _ (SCCons (UMult actual) (UMult bound) _ (SCCons (UMult MMany) (UMult MMany) _ (SCCons (UMult MMany) (UMult MMany) _ SCNil))))
                                        edge@NUnbox -> case (eqMult actual MOne, eqMult bound (MMul MOne MOne), eqMult actual bound) of
                                            (Just Refl, Just Refl, Nothing) -> case needStepTarget (eraseTerm source) edge of
                                                Is (RCase (RVar Zero) [RApp (RUnbox (RVar (Succ (Succ Zero)))) (RVar (Succ Zero)), RApp (RUnbox (RVar (Succ (Succ (Succ Zero))))) (RVar (Succ Zero))]) -> True
                                                _ -> False
                                            _ -> False
                                    _ -> False
                                _ -> False
                        _ -> False

-- | A primitive scrutinee and one graded operand shared by the branches.
type LitBetaScope = [ETerm (TPrim PInt), ETerm TMatchability, ETerm RecoveryScheme, ETerm RecoveryScheme]

-- | Preserve the observed value, keyed arm, default and directed outer join.
testNeedMultLitBeta :: Bool
testNeedMultLitBeta =
    case Is [ETerm (TPrim PInt), ETerm TMatchability, ETerm (TAll ModeP (TTm (EMatch Unmatchable)) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) (TArr ModeP (TTm (EMatch Unmatchable)) (TVar Zero) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability)), ETerm (TAll ModeP (TTm (EMatch Unmatchable)) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) (TArr ModeP (TTm (EMatch Unmatchable)) (TVar Zero) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability))] of
        Is g ->
            let wf :: WfCtx [] LitBetaScope
                wf = ExtendCtx (TermEntry (SomeRuntimeType (primitiveResult PInt))) (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult KMatchability))) (ExtendCtx matchBetaFunction (ExtendCtx matchBetaFunction EmptyCtx)))
                k = KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity
                oldP = MVar (Succ (Succ (Succ (Succ Zero))))
                key = LInt (Nonnegative BZero)
                inside = EApp (ETApp (EVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (TVar (Succ (Succ Zero)))) (EVar (Succ (Succ (Succ (Succ Zero)))))
                arm = ECaseLit (EVar Zero) TMatchability [] [] inside
                def = EApp (ETApp (EVar (Succ (Succ (Succ (Succ (Succ Zero)))))) (TVar (Succ Zero))) (EVar (Succ (Succ (Succ Zero))))
                body = ECaseLit (EVar (Succ Zero)) TMatchability [key] [arm] def
                insideTy = TyApp (TyTApp (TyVar (EThere (EThere (EThere (EThere (EThere EHere)))))) (KVarT (EThere (EThere EHere)) (WKHeadVal (liftedResult KMultiplicity)))) (TyVar (EThere (EThere (EThere (EThere EHere)))))
                armTy = TyCaseLit (TyVar EHere) (liftedResult KMatchability) Refl LBNil insideTy
                defTy = TyApp (TyTApp (TyVar (EThere (EThere (EThere (EThere (EThere EHere)))))) (KVarT (EThere EHere) (WKHeadVal (liftedResult KMultiplicity)))) (TyVar (EThere (EThere (EThere EHere))))
                bodyTy = TyCaseLit (TyVar (EThere EHere)) (liftedResult KMatchability) Refl (LBCons armTy LBNil) defTy
                typing = TyTApp (TyTLam (wfKTyLifted KMultiplicity) KMatchability bodyTy) KMultOne
                newInside = EApp (ETApp (EVar (Succ (Succ (Succ (Succ Zero))))) TMultOne) (EVar (Succ (Succ (Succ Zero))))
                newArm = ECaseLit (EVar Zero) TMatchability [] [] newInside
                newDef = EApp (ETApp (EVar (Succ (Succ (Succ (Succ Zero))))) TMultOne) (EVar (Succ (Succ Zero)))
             in case Is (ETApp (ETLam ModeP k body) TMultOne) of
                    Is source -> case (stepOfIn [] NoRoles g source, checkNeedMultBeta [] g ModeP TMultOne body wf typing) of
                        (Just (Stepped target STBeta), Just (CheckedMultBeta [UMult MMany, UMult old, UMult MMany, UMult MMany] MOne MOOne (TUOTApp (TUOTLam (TUOCaseLit (Is MMany) _ _) SUZero)) live)) ->
                            case ( eqE target (ECaseLit (EVar Zero) TMatchability [key] [newArm] newDef)
                                 , eqE target (ECaseLit (EVar Zero) TMatchability [LInt (Nonnegative (B1 BZero))] [newArm] newDef)
                                 , eqMult old (MMul oldP oldP)
                                 ) of
                                (Just Refl, Nothing, Just Refl) -> case live of
                                    LiveNeedStep
                                        (TyCaseLit (TyVar EHere) _ Refl (LBCons (TyCaseLit (TyVar EHere) _ Refl LBNil _) LBNil) _)
                                        (TUOCaseLit (Is MMany) (TUOVar _ _ EHere) (TLUCons (TUOCaseLit (Is MMany) (TUOVar _ _ EHere) (TLUNil _ _)) _ (TLUNil _ _)))
                                        (SCCons (UMult MMany) (UMult MMany) _ (SCCons (UMult actual) (UMult bound) _ (SCCons (UMult MMany) (UMult MMany) _ (SCCons (UMult MMany) (UMult MMany) _ SCNil))))
                                        edge@NUnbox -> case (eqMult actual MOne, eqMult bound (MMul MOne MOne), eqMult actual bound) of
                                            (Just Refl, Just Refl, Nothing) -> case needStepTarget (eraseTerm source) edge of
                                                Is (Runtime.RCaseLit (RVar Zero) [LInt (Nonnegative BZero)] [Runtime.RCaseLit (RVar Zero) [] [] (RApp (RUnbox (RVar (Succ (Succ (Succ (Succ Zero)))))) (RVar (Succ (Succ (Succ Zero)))))] (RApp (RUnbox (RVar (Succ (Succ (Succ (Succ Zero)))))) (RVar (Succ (Succ Zero))))) -> True
                                                _ -> False
                                            _ -> False
                                    _ -> False
                                _ -> False
                        _ -> False

-- | A case with a nullary arm and a field graded by its datatype argument.
testNeedMultOrdBeta :: Bool
testNeedMultOrdBeta =
    case Is [MkDecl [KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity] [MkCon [], MkCon [SField (TVar Zero) TMatchability]]] of
        Is sig ->
            case Is [ETerm TMatchability, ETerm (TAll ModeP (TTm (EMatch Unmatchable)) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) (TArr ModeP (TTm (EMatch Unmatchable)) (TVar Zero) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability)), ETerm (TAll ModeP (TTm (EMatch Unmatchable)) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) (TApp (TCon Zero) (TVar Zero)))] of
                Is g ->
                    let k = KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity
                        p = TVar Zero
                        decl :: LookupAlg [MkDecl [KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity] [MkCon [], MkCon [SField (TVar Zero) TMatchability]]] Zero [KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity] [MkCon [], MkCon [SField (TVar Zero) TMatchability]]
                        decl = LookupAlg LHere AlgInd
                        grades :: SlotMultsOk TMultOne [SField (TVar Zero) TMatchability] [ArgTy (TVar Zero)] [TVar Zero]
                        grades = SlotMultsField MPOneL SlotMultsNil
                        fIndex = Succ (Succ (Succ Zero))
                        scrut = ETApp (EVar fIndex) p
                        fieldP = TVar (Succ Zero)
                        fieldBody = EApp (ETApp (EVar fIndex) fieldP) (EVar Zero)
                        arm = ELam ModeP p TMatchability fieldBody
                        body = ECase TMultOne scrut TMatchability [EVar (Succ Zero), arm]
                        fieldTy = TyApp (TyTApp (TyVar (EThere (EThere (EThere EHere)))) (KVarT (EThere EHere) (WKHeadVal (liftedResult KMultiplicity)))) (TyVar EHere)
                        armTy = TyLam (KVarT EHere (WKHeadVal (liftedResult KMultiplicity))) icrLifted KMatchability fieldTy (freshShiftedTy Zero TMatchability) (liftedResult KMatchability)
                        scrutTy = TyTApp (TyVar (EThere (EThere (EThere EHere)))) (KVarT EHere (WKHeadVal (liftedResult KMultiplicity)))
                        typing = TyCase KMultOne scrutTy decl (KArgsCons (KVarT EHere (WKHeadVal (liftedResult KMultiplicity))) KArgsNil) (liftedResult KMatchability) (AltsCons SlotMultsNil (TyVar (EThere EHere)) (AltsCons grades armTy AltsNil))
                        sourceTy = TyTApp (TyTLam (wfKTyLifted KMultiplicity) KMatchability typing) KMultOne
                        multKind = wfKTyLifted KMultiplicity
                        flagKind = KTm TyMatch (liftedResult KMatchability) Refl
                        fnKind = KAll flagKind multKind (kArrLifted flagKind (KVarT EHere (WKHeadVal (liftedResult KMultiplicity))) KMatchability KMatchability)
                        scrutKind = KAll flagKind multKind (KApp (KCon LHere) (KVarT EHere (WKHeadVal (liftedResult KMultiplicity))) TRKType)
                        wf = ExtendCtx (TermEntry (SomeRuntimeType (liftedResult KMatchability))) (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult fnKind))) (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult scrutKind))) EmptyCtx))
                        newArm = ELam ModeP TMultOne TMatchability (EApp (ETApp (EVar (Succ (Succ Zero))) TMultOne) (EVar Zero))
                        newScrut = ETApp (EVar (Succ (Succ Zero))) TMultOne
                     in case Is (ETApp (ETLam ModeP k body) TMultOne) of
                            Is source -> case (checkTypedUsage sig g source sourceTy, checkNeedMultBeta sig g ModeP TMultOne body wf sourceTy, stepOfIn sig NoRoles g source) of
                                ( Just (CheckedTypedUsage [UMult MMany, UMult MMany, UMult MOne] (TUOTApp (TUOTLam (TUOCase (Is MOne) MOOne _ _ _) SUZero)))
                                    , Just (CheckedMultBeta [UMult MMany, UMult MMany, UMult MOne] MOne MOOne (TUOTApp (TUOTLam (TUOCase (Is MOne) MOOne _ _ _) SUZero)) live)
                                    , Just (Stepped target STBeta)
                                    ) ->
                                        case ( eqE target (ECase TMultOne newScrut TMatchability [EVar Zero, newArm])
                                             , eqE target (ECase TMultOne (ETApp (EVar (Succ (Succ Zero))) TMultMany) TMatchability [EVar Zero, newArm])
                                             ) of
                                            (Just Refl, Nothing) -> case live of
                                                LiveNeedStep
                                                    (TyCase KMultOne (TyTApp _ KMultOne) _ (KArgsCons KMultOne KArgsNil) _ (AltsCons SlotMultsNil _ (AltsCons (SlotMultsField MPOneL SlotMultsNil) (TyLam KMultOne _ _ _ _ _) AltsNil)))
                                                    (TUOCase (Is MOne) MOOne _ _ (TAUCons SlotMultsNil _ (TAUOne (SlotMultsField MPOneL SlotMultsNil) (TUOLam _ MOOne _ _ _))))
                                                    (SCCons (UMult MMany) (UMult MMany) _ (SCCons (UMult MMany) (UMult MMany) _ (SCCons (UMult MOne) (UMult MOne) _ SCNil)))
                                                    edge@NUnbox -> case needStepTarget (eraseTerm source) edge of
                                                        Is (RCase (RUnbox (RVar (Succ (Succ Zero)))) [RVar Zero, RLam (RApp (RUnbox (RVar (Succ (Succ Zero)))) (RVar Zero))]) -> True
                                                        _ -> False
                                                _ -> False
                                            _ -> False
                                _ -> False

-- | The all-absurd empty alternatives keep the checker's zero vector.
testNeedMultEmptyCaseBeta :: Bool
testNeedMultEmptyCaseBeta =
    case (Is [MkDecl [] []], Is [ETerm (TCon Zero)]) of
        (Is sig, Is g) ->
            let wf = ExtendCtx (TermEntry (SomeRuntimeType (liftedResult (KCon LHere)))) EmptyCtx
                decl :: LookupAlg [MkDecl [] []] Zero [] []
                decl = LookupAlg LHere AlgInd
                body = ECase TMultOne (EVar (Succ Zero)) TMatchability []
                typing = TyTApp (TyTLam (wfKTyLifted KMultiplicity) KMatchability (TyCase KMultOne (TyVar (EThere EHere)) decl KArgsNil (liftedResult KMatchability) AltsNil)) KMultOne
             in case Is (ETApp (ETLam ModeP (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) body) TMultOne) of
                    Is source ->
                        case (checkTypedUsage sig g source typing, checkNeedMultBeta sig g ModeP TMultOne body wf typing, stepOfIn sig NoRoles g source) of
                            ( Just (CheckedTypedUsage [UMult MOne] (TUOTApp (TUOTLam (TUOCase (Is MOne) MOOne _ _ (TAUEmpty _ _)) SUZero)))
                                , Just (CheckedMultBeta [UMult MOne] MOne MOOne (TUOTApp (TUOTLam (TUOCase (Is MOne) MOOne _ _ (TAUEmpty _ _)) SUZero)) live)
                                , Just (Stepped target STBeta)
                                ) -> case eqE target (ECase TMultOne (EVar Zero) TMatchability []) of
                                    Just Refl -> case live of
                                        LiveNeedStep
                                            (TyCase KMultOne (TyVar EHere) _ KArgsNil _ AltsNil)
                                            (TUOCase (Is MOne) MOOne _ (TUOVar _ _ EHere) (TAUEmpty (BFCCons UZero BFZero BFCNil) _))
                                            (SCCons (UMult MOne) (UMult MOne) _ SCNil)
                                            edge@NUnbox -> case needStepTarget (eraseTerm source) edge of
                                                Is (RCase (RVar Zero) []) -> True
                                        _ -> False
                                    Nothing -> False
                            _ -> False

-- | A retained case opens its original index and coercion at the same grade.
testNeedMultRetainedCaseBeta :: Bool
testNeedMultRetainedCaseBeta =
    case Is [MkDecl [] [MkCon [], MkCon []]] of
        Is sig -> case Is [ETerm TMatchability, ETerm TMatchability, ETerm (TAll ModeP (TTm (EMatch Unmatchable)) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) (TCon Zero))] of
            Is g ->
                let decl :: LookupAlg [MkDecl [] [MkCon [], MkCon []]] Zero [] [MkCon [], MkCon []]
                    decl = LookupAlg LHere AlgInd
                    k = KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity
                    p = TVar Zero
                    v = Succ (Succ (Succ Zero))
                    scrut = ETApp (EVar v) p
                    idx = TTm scrut
                    arm0 = ECoLam idx (TPro Zero Zero [] []) (EVar (Succ (Succ Zero)))
                    arm1 = ECoLam idx (TPro Zero (Succ Zero) [] []) (EVar (Succ (Succ (Succ Zero))))
                    body = ECaseR p idx scrut (CoRefl idx) TMatchability [arm0, arm1]
                    typingS = TyTApp (TyVar (EThere (EThere (EThere EHere)))) (KVarT EHere (WKHeadVal (liftedResult KMultiplicity)))
                    typingI = KTm (TyTApp (TyVar (EThere (EThere (EThere EHere)))) (KVarTR EHere (liftedResult KMultiplicity))) (liftedResult (KCon LHere)) Refl
                    typing0 = TyCoLam (WRKBind (wfKTyLifted (KCon LHere))) (WRKBind (wfKTyLifted (KCon LHere))) typingI (KPro decl KArgsNil LHere FieldsOfNil KFieldsNil) KMatchability (TyVar (EThere (EThere EHere)))
                    typing1 = TyCoLam (WRKBind (wfKTyLifted (KCon LHere))) (WRKBind (wfKTyLifted (KCon LHere))) typingI (KPro decl KArgsNil (LThere LHere) FieldsOfNil KFieldsNil) KMatchability (TyVar (EThere (EThere (EThere EHere))))
                    typing = TyCaseR (KVarT EHere (WKHeadVal (liftedResult KMultiplicity))) typingS typingI (CRefl typingI) decl KArgsNil KMatchability (AltsRCons FieldsOfNil FieldMultsNil typing0 (AltsRCons FieldsOfNil FieldMultsNil typing1 AltsRNil))
                    polyKind = KAll (KTm TyMatch (liftedResult KMatchability) Refl) (wfKTyLifted KMultiplicity) (KCon LHere)
                    wf = ExtendCtx (TermEntry (SomeRuntimeType (liftedResult KMatchability))) (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult KMatchability))) (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult polyKind))) EmptyCtx))
                    sourceTy = TyTApp (TyTLam (wfKTyLifted KMultiplicity) KMatchability typing) KMultOne
                    newS = ETApp (EVar (Succ (Succ Zero))) TMultOne
                    newI = TTm newS
                    newA = ECoLam newI (TPro Zero Zero [] []) (EVar (Succ Zero))
                    newB = ECoLam newI (TPro Zero (Succ Zero) [] []) (EVar (Succ (Succ Zero)))
                    otherI = TTm (ETApp (EVar (Succ (Succ Zero))) TMultMany)
                 in case Is (ETApp (ETLam ModeP k body) TMultOne) of
                        Is source -> case (checkTypedUsage sig g source sourceTy, checkNeedMultBeta sig g ModeP TMultOne body wf sourceTy, stepOfIn sig NoRoles g source) of
                            ( Just (CheckedTypedUsage [UMult MMany, UMult MMany, UMult (MVar (Succ (Succ (Succ Zero))))] (TUOTApp (TUOTLam (TUOCaseR (Is (MVar (Succ (Succ (Succ Zero))))) MOVar _ _ _) SUZero)))
                                , Just (CheckedMultBeta [UMult MMany, UMult MMany, UMult (MVar (Succ (Succ (Succ Zero))))] MOne MOOne (TUOTApp (TUOTLam (TUOCaseR (Is (MVar (Succ (Succ (Succ Zero))))) MOVar _ _ _) SUZero)) live)
                                , Just (Stepped target STBeta)
                                ) ->
                                    case ( eqE target (ECaseR TMultOne newI newS (CoRefl newI) TMatchability [newA, newB])
                                         , eqE target (ECaseR TMultOne otherI newS (CoRefl newI) TMatchability [newA, newB])
                                         , eqE target (ECaseR TMultOne newI newS (CoRefl otherI) TMatchability [newA, newB])
                                         , eqE target (ECaseR TMultOne newI newS (CoRefl newI) TMatchability [newB, newA])
                                         ) of
                                        (Just Refl, Nothing, Nothing, Nothing) -> case live of
                                            LiveNeedStep
                                                (TyCaseR KMultOne (TyTApp _ KMultOne) _ (CRefl _) _ KArgsNil _ (AltsRCons FieldsOfNil FieldMultsNil (TyCoLam _ _ _ _ _ (TyVar (EThere EHere))) (AltsRCons FieldsOfNil FieldMultsNil (TyCoLam _ _ _ _ _ (TyVar (EThere (EThere EHere)))) AltsRNil)))
                                                (TUOCaseR (Is MOne) MOOne _ _ (TARUCons FieldsOfNil FieldMultsNil (TUOCoLam _ _ (TUOVar _ _ (EThere EHere)) SUZero) (TARUOne FieldsOfNil FieldMultsNil (TUOCoLam _ _ (TUOVar _ _ (EThere (EThere EHere))) SUZero))))
                                                (SCCons (UMult MMany) (UMult MMany) _ (SCCons (UMult MMany) (UMult MMany) _ (SCCons (UMult MOne) (UMult MOne) _ SCNil)))
                                                edge@NUnbox -> case needStepTarget (eraseTerm source) edge of
                                                    Is (RCaseR (RUnbox (RVar (Succ (Succ Zero)))) [RCoLam (RVar (Succ Zero)), RCoLam (RVar (Succ (Succ Zero)))]) -> True
                                                    _ -> False
                                            _ -> False
                                        _ -> False
                            _ -> False

-- | The retained checker keeps zero usage for the empty alternative list.
testNeedMultEmptyRetainedCaseBeta :: Bool
testNeedMultEmptyRetainedCaseBeta =
    case (Is [MkDecl [] []], Is [ETerm (TCon Zero)]) of
        (Is sig, Is g) ->
            let wf = ExtendCtx (TermEntry (SomeRuntimeType (liftedResult (KCon LHere)))) EmptyCtx
                decl :: LookupAlg [MkDecl [] []] Zero [] []
                decl = LookupAlg LHere AlgInd
                body = ECaseR TMultOne (TVar (Succ Zero)) (EVar (Succ Zero)) (CoRefl (TVar (Succ Zero))) TMatchability []
                idx = KVarO (EThere EHere) (liftedResult (KCon LHere))
                typing = TyTApp (TyTLam (wfKTyLifted KMultiplicity) KMatchability (TyCaseR KMultOne (TyVar (EThere EHere)) idx (CRefl idx) decl KArgsNil KMatchability AltsRNil)) KMultOne
             in case Is (ETApp (ETLam ModeP (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) body) TMultOne) of
                    Is source ->
                        case (checkTypedUsage sig g source typing, checkNeedMultBeta sig g ModeP TMultOne body wf typing, stepOfIn sig NoRoles g source) of
                            ( Just (CheckedTypedUsage [UMult MOne] (TUOTApp (TUOTLam (TUOCaseR (Is MOne) MOOne _ _ (TARUEmpty _ _)) SUZero)))
                                , Just (CheckedMultBeta [UMult MOne] MOne MOOne (TUOTApp (TUOTLam (TUOCaseR (Is MOne) MOOne _ _ (TARUEmpty _ _)) SUZero)) live)
                                , Just (Stepped target STBeta)
                                ) -> case eqE target (ECaseR TMultOne (TVar Zero) (EVar Zero) (CoRefl (TVar Zero)) TMatchability []) of
                                    Just Refl -> case live of
                                        LiveNeedStep
                                            (TyCaseR KMultOne (TyVar EHere) (KVarO EHere _) (CRefl (KVarO EHere _)) _ KArgsNil _ AltsRNil)
                                            (TUOCaseR (Is MOne) MOOne _ (TUOVar _ _ EHere) (TARUEmpty (BFCCons UZero BFZero BFCNil) _))
                                            (SCCons (UMult MOne) (UMult MOne) _ SCNil)
                                            edge@NUnbox -> case needStepTarget (eraseTerm source) edge of
                                                Is (RCaseR (RVar Zero) []) -> True
                                        _ -> False
                                    Nothing -> False
                            _ -> False

-- | An instantiated arrow can agree while the original arrow types differ.
testNeedMultInstCollision :: Bool
testNeedMultInstCollision =
    let symbolic = TArr ModeP (TTm (EMatch Unmatchable)) (TVar Zero) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability
        fixed = TArr ModeP (TTm (EMatch Unmatchable)) TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability
     in case (eqTy symbolic fixed, eqTy (instTy symbolic TMultOne) (instTy fixed TMultOne)) of
            (Nothing, Just Refl) -> True
            _ -> False

-- | A nominal beta substitutes the exact composed proof through an outer call.
testNeedErasedNominalBeta :: Bool
testNeedErasedNominalBeta =
    case Is [ETerm (TCoArr (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMatchability TMatchability TMatchability)] of
        Is g ->
            let typing = TyCoApp (TyVar (EThere EHere)) (CVar EHere)
                ev = CTrans (CRefl KMatchability) (CRefl KMatchability)
                use = TUOCoApp (TUOVar (Is (ECoer TMatchability TMatchability : g)) (Is (Succ Zero)) (EThere EHere))
             in case Is (ECoApp (ECoLam TMatchability TMatchability (ECoApp (EVar (Succ Zero)) (CoVar Zero))) (CoTrans (CoRefl TMatchability) (CoRefl TMatchability))) of
                    Is source ->
                        case checkTypedUsage [] g source (TyCoApp (TyCoLam (WRKBind wfKType) (WRKBind wfKType) KMatchability KMatchability KMatchability typing) ev) of
                            Just (CheckedTypedUsage [UMult MOne] (TUOCoApp (TUOCoLam _ _ _ _))) ->
                                case stepOfIn [] NoRoles g source of
                                    Just (Stepped (ECoApp (EVar Zero) (CoTrans (CoRefl TMatchability) (CoRefl TMatchability))) SCoBeta) ->
                                        case preserveNeedCoAppBeta
                                            []
                                            g
                                            TMatchability
                                            TMatchability
                                            (CoTrans (CoRefl TMatchability) (CoRefl TMatchability))
                                            (ECoApp (EVar (Succ Zero)) (CoVar Zero))
                                            ev
                                            typing
                                            use
                                            (ErasedBetaCoApp (ErasedBetaBase (LitBranchVar (Succ Zero)))) of
                                            LiveNeedStep (TyCoApp (TyVar EHere) (CTrans (CRefl KMatchability) (CRefl KMatchability))) (TUOCoApp (TUOVar _ (Is Zero) EHere)) (SCCons (UMult MOne) (UMult MOne) _ SCNil) NCoBeta -> True
                                            _ -> False
                                    _ -> False
                            _ -> False

-- | Representational beta substitutes the original symmetric proof.
testNeedErasedRepBeta :: Bool
testNeedErasedRepBeta =
    case Is [ETerm (TCoArrR TMultiplicity TMultiplicity TMatchability)] of
        Is g ->
            let typing = TyCoAppR (TyVar (EThere EHere)) (RCVar EHere)
                ev = RCSym (RCRefl KMultiplicity)
                use = TUOCoAppR (TUOVar (Is (ECoerR TMultiplicity TMultiplicity : g)) (Is (Succ Zero)) (EThere EHere))
             in case Is (ECoAppR (ECoLamR TMultiplicity TMultiplicity (ECoAppR (EVar (Succ Zero)) (RCoVar Zero))) (RCoSym (RCoRefl TMultiplicity))) of
                    Is source ->
                        case checkTypedUsage [] g source (TyCoAppR (TyCoLamR KMultiplicity KMultiplicity KMatchability typing) ev) of
                            Just (CheckedTypedUsage [UMult MOne] (TUOCoAppR (TUOCoLamR _ _))) ->
                                case stepOfIn [] NoRoles g source of
                                    Just (Stepped (ECoAppR (EVar Zero) (RCoSym (RCoRefl TMultiplicity))) SCoBetaR) ->
                                        case preserveNeedCoAppRBeta
                                            []
                                            g
                                            TMultiplicity
                                            TMultiplicity
                                            (RCoSym (RCoRefl TMultiplicity))
                                            (ECoAppR (EVar (Succ Zero)) (RCoVar Zero))
                                            ev
                                            typing
                                            use
                                            (ErasedBetaCoAppR (ErasedBetaBase (LitBranchVar (Succ Zero)))) of
                                            LiveNeedStep (TyCoAppR (TyVar EHere) (RCSym (RCRefl KMultiplicity))) (TUOCoAppR (TUOVar _ (Is Zero) EHere)) (SCCons (UMult MOne) (UMult MOne) _ SCNil) NCoBeta -> True
                                            _ -> False
                                    _ -> False
                            _ -> False

-- | Size-order beta substitutes the exact strict ordering proof.
testNeedErasedOrderBeta :: Bool
testNeedErasedOrderBeta =
    case Is (TSizeLt SortSize TSize0 (TSizeUp TSize0)) of
        Is rel ->
            case Is [ETerm (TSizeArr rel TMatchability)] of
                Is g ->
                    let typing = TySizeOrdApp (TyVar (EThere EHere)) (SO_Var EHere)
                        ev = SO_UpLt KSize0
                        use = TUOSizeOrdApp (TUOVar (Is (ESizeOrd rel : g)) (Is (Succ Zero)) (EThere EHere))
                     in case Is (ESizeOrdApp (ESizeOrdLam rel (ESizeOrdApp (EVar (Succ Zero)) (SOrdVar Zero))) (SOrdUpLt TSize0)) of
                            Is source ->
                                case checkTypedUsage [] g source (TySizeOrdApp (TySizeOrdLam ISOPLt (KSizeLt KSize0 (KSizeUp KSize0)) (Is TMatchability) KMatchability typing) ev) of
                                    Just (CheckedTypedUsage [UMult MOne] (TUOSizeOrdApp (TUOSizeOrdLam _ _))) ->
                                        case stepOfIn [] NoRoles g source of
                                            Just (Stepped (ESizeOrdApp (EVar Zero) (SOrdUpLt TSize0)) SSizeOrdBeta) ->
                                                case preserveNeedSizeOrdAppBeta
                                                    []
                                                    g
                                                    rel
                                                    TMatchability
                                                    (SOrdUpLt TSize0)
                                                    (ESizeOrdApp (EVar (Succ Zero)) (SOrdVar Zero))
                                                    ev
                                                    typing
                                                    use
                                                    (ErasedBetaOrderApp (ErasedBetaBase (LitBranchVar (Succ Zero)))) of
                                                    LiveNeedStep (TySizeOrdApp (TyVar EHere) (SO_UpLt KSize0)) (TUOSizeOrdApp (TUOVar _ (Is Zero) EHere)) (SCCons (UMult MOne) (UMult MOne) _ SCNil) NCoBeta -> True
                                                    _ -> False
                                            _ -> False
                                    _ -> False

-- | A shared child step crosses four erased applications without consuming their arguments.
testNeedErasedFrames :: Bool
testNeedErasedFrames =
    case Is (TSizeArr (TSizeLt SortSize TSize0 (TSizeUp TSize0)) (TCoArrR TMultiplicity TMultiplicity (TCoArr (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMatchability TMatchability (TAll ModeP unmatchableTy (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TVar Zero))))) of
        Is arrow ->
            let arrowKind =
                    KSizeArr
                        (KSizeLt KSize0 (KSizeUp KSize0))
                        (KCoArrR KMultiplicity KMultiplicity (KCoArr (WRKBind wfKType) (WRKBind wfKType) KMatchability KMatchability (KAll (KTm TyMatch (liftedResult KMatchability) Refl) wfKType (KVarT EHere WKHeadSort))))
                typing = TyFix arrowKind (TyVar (EThere EHere))
                size = SO_UpLt KSize0
                rep = RCSym (RCRefl KMultiplicity)
                nominal = CTrans (CRefl KMatchability) (CRefl KMatchability)
             in case checkTypedUsage
                    []
                    [ETerm arrow]
                    ( ETApp
                        (ECoApp (ECoAppR (ESizeOrdApp (EFix arrow (EVar (Succ Zero))) (SOrdUpLt TSize0)) (RCoSym (RCoRefl TMultiplicity))) (CoTrans (CoRefl TMatchability) (CoRefl TMatchability)))
                        TMatchability
                    )
                    (TyTApp (TyCoApp (TyCoAppR (TySizeOrdApp typing size) rep) nominal) KMatchability) of
                    Just (CheckedTypedUsage [UMult MMany] (TUOTApp (TUOCoApp (TUOCoAppR (TUOSizeOrdApp used@(TUOFix _)))))) ->
                        case preserveNeedTApp
                            KMatchability
                            (preserveNeedCoApp nominal (preserveNeedCoAppR rep (preserveNeedSizeOrdApp size (preserveNeedFix arrow typing used)))) of
                            LiveNeedStep
                                (TyTApp (TyCoApp (TyCoAppR (TySizeOrdApp (TyLet KMultMany _ (TyFix _ _) _ _ LetIndexMany) (SO_UpLt KSize0)) (RCSym (RCRefl KMultiplicity))) (CTrans (CRefl KMatchability) (CRefl KMatchability))) KMatchability)
                                (TUOTApp (TUOCoApp (TUOCoAppR (TUOSizeOrdApp (TUOLet (Is MMany) MOMany _ _ _ _)))))
                                (SCCons (UMult MMany) (UMult MMany) _ SCNil)
                                edge@(NUnboxCong (NCoAppCong (NCoAppCong (NCoAppCong NFix)))) ->
                                    case needStepTarget (RUnbox (Runtime.RCoApp (Runtime.RCoApp (Runtime.RCoApp (RFix (RVar (Succ Zero))))))) edge of
                                        Is (RUnbox (Runtime.RCoApp (Runtime.RCoApp (Runtime.RCoApp (RLet (RFix (RVar (Succ Zero))) (RVar (Succ Zero))))))) -> True
                            _ -> False
                    _ -> False

-- | The demanded variable provides all four source-level erased arrows.
type ErasedFrameArrow =
    TSizeArr
        (TSizeLt SortSize TSize0 (TSizeUp TSize0))
        (TCoArrR TMultiplicity TMultiplicity (TCoArr (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMatchability TMatchability (TAll ModeP unmatchableTy (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TVar Zero))))

-- | The nested demand applies the same erased arguments as the live frame test.
type ErasedFrameDemand =
    ETApp
        (ECoApp (ECoAppR (ESizeOrdApp (EVar Zero) (SOrdUpLt TSize0)) (RCoSym (RCoRefl TMultiplicity))) (CoTrans (CoRefl TMatchability) (CoRefl TMatchability)))
        TMatchability

-- | A spent cell cannot supply a second demand through the four applications.
refuteSpentErasedFrames :: SpentOneBody [] [] ErasedFrameArrow rhs ErasedFrameDemand TMatchability delta -> Void
refuteSpentErasedFrames =
    spentOneBodyNotDemanded
        (LetSpineTApp (LetSpineCoApp (LetSpineCoAppR (LetSpineSizeOrdApp LetSpineVar))))
        (NCRUnbox (NCRCoApp (NCRCoApp (NCRCoApp NCRHole))))

-- | The checked path selects the same slot and depth under the erased applications.
testNeedErasedFrameDemand :: Bool
testNeedErasedFrameDemand =
    let size = SO_UpLt KSize0
        rep = RCSym (RCRefl KMultiplicity)
        nominal = CTrans (CRefl KMatchability) (CRefl KMatchability)
     in case Is
            ( ETApp
                (ECoApp (ECoAppR (ESizeOrdApp (EVar Zero) (SOrdUpLt TSize0)) (RCoSym (RCoRefl TMultiplicity))) (CoTrans (CoRefl TMatchability) (CoRefl TMatchability)))
                TMatchability
            ) of
            Is source ->
                case checkTypedUsage
                    []
                    [ETerm (TSizeArr (TSizeLt SortSize TSize0 (TSizeUp TSize0)) (TCoArrR TMultiplicity TMultiplicity (TCoArr (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMatchability TMatchability (TAll ModeP unmatchableTy (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TVar Zero)))))]
                    source
                    (TyTApp (TyCoApp (TyCoAppR (TySizeOrdApp (TyVar EHere) size) rep) nominal) KMatchability) of
                    Just (CheckedTypedUsage [UMult MOne] (TUOTApp (TUOCoApp (TUOCoAppR (TUOSizeOrdApp (TUOVar _ (Is Zero) EHere)))))) ->
                        case letBodySpineErases
                            Zero
                            source
                            (NCUnbox (NCCoApp (NCCoApp (NCCoApp NCHole))))
                            (LetSpineTApp (LetSpineCoApp (LetSpineCoAppR (LetSpineSizeOrdApp LetSpineVar)))) of
                            Refl -> True
                    _ -> False

-- | Unfolding shares the recursive value and retains the outer capture at Many.
testNeedFix :: Bool
testNeedFix =
    case Is (EFix TMatchability (ECaseMatch (EVar Zero) TMatchability (ECaseMatch (EVar Zero) TMatchability (EVar (Succ Zero)) (EVar (Succ Zero))) (EVar (Succ Zero)))) of
        Is source ->
            let outer = TyVar (EThere EHere)
                repeated = TyCaseMatch (TyVar EHere) (liftedResult KMatchability) outer outer
                typing = TyFix KMatchability (TyCaseMatch (TyVar EHere) (liftedResult KMatchability) repeated outer)
             in case checkTypedUsage [] [ETerm TMatchability] source typing of
                    Just (CheckedTypedUsage [UMult MMany] used@(TUOFix bodyUse)) -> case typedUsageLen bodyUse of
                        SameLenCons _ (UMult MMany) (SameLenCons _ (UMult MOne) SameLenNil) ->
                            case stepOfIn [] NoRoles [ETerm TMatchability] source of
                                Just (Stepped (ECaseMatch (EFix TMatchability _) TMatchability (ECaseMatch (EFix TMatchability _) TMatchability (EVar Zero) (EVar Zero)) (EVar Zero)) SFix) ->
                                    case preserveNeedFix TMatchability typing used of
                                        LiveNeedStep
                                            (TyLet KMultMany KMatchability (TyFix _ _) (TyCaseMatch (TyVar EHere) _ (TyCaseMatch (TyVar EHere) _ _ _) (TyVar (EThere EHere))) _ LetIndexMany)
                                            (TUOLet (Is MMany) MOMany (TUOFix _) _ _ _)
                                            (SCCons (UMult MMany) (UMult MMany) _ SCNil)
                                            edge@NFix ->
                                                case needStepTarget (RFix (RCase (RVar Zero) [RCase (RVar Zero) [RVar (Succ Zero), RVar (Succ Zero)], RVar (Succ Zero)])) edge of
                                                    Is (RLet (RFix (RCase (RVar Zero) [RCase (RVar Zero) [RVar (Succ Zero), RVar (Succ Zero)], RVar (Succ Zero)])) (RCase (RVar Zero) [RCase (RVar Zero) [RVar (Succ Zero), RVar (Succ Zero)], RVar (Succ Zero)])) -> True
                                                    _ -> False
                                        _ -> False
                                _ -> False
                        _ -> False
                    _ -> False

-- | A Solo value shares the arm once at either accepted payload grade.
testNeedCaseSoloShared ::
    foreach (q :: Ty) (m :: Mult) ->
    shiftTy Zero (shiftTy Zero q) :~: q ->
    SoloArmMult q ->
    MultOfTy (Succ (Succ Zero)) q m ->
    Bool
testNeedCaseSoloShared q m Refl solo grade =
    case Is [ETerm TMatchability, ETerm (TArr ModeP unmatchableTy q (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability)] of
        Is g ->
            let armType = TyVar (EThere EHere)
                srcType = TyCaseSolo solo (TySolo KMatchability (TyVar EHere)) armType (liftedResult KMatchability)
             in case checkTypedUsage [] g (ECaseSolo (ESolo (EVar Zero)) (EVar (Succ Zero))) srcType of
                    Just (CheckedTypedUsage [UMult sourceGrade, UMult MOne] (TUOCaseSolo _ _ (TUOSolo (TUOVar _ (Is Zero) EHere)) (TUOVar _ (Is (Succ Zero)) (EThere EHere)))) ->
                        case stepOfIn [] NoRoles g (ECaseSolo (ESolo (EVar Zero)) (EVar (Succ Zero))) of
                            Just (Stepped (EApp (EVar (Succ Zero)) (EVar Zero)) SCaseSolo) ->
                                case preserveNeedCaseSoloValue
                                    []
                                    g
                                    q
                                    m
                                    TMatchability
                                    TMatchability
                                    (EVar Zero)
                                    solo
                                    grade
                                    KMatchability
                                    KMatchability
                                    (TyVar EHere)
                                    (LUVar EHere)
                                    armType
                                    (TUOVar (Is g) (Is (Succ Zero)) (EThere EHere)) of
                                    LiveNeedStep
                                        (TyLet KMultOne _ (TyVar (EThere EHere)) (TyApp (TyVar EHere) (TyVar (EThere EHere))) _ (LetIndexFresh _))
                                        (TUOLet (Is MOne) MOOne (TUOVar _ (Is (Succ Zero)) (EThere EHere)) (TUOApp _ _ (TUOVar _ (Is Zero) EHere) (TUOVar _ (Is (Succ Zero)) (EThere EHere))) _ _)
                                        (SCCons (UMult used) (UMult bound) _ (SCCons (UMult MOne) (UMult MOne) _ SCNil))
                                        edge@NBeta ->
                                            case needStepTarget (RApp (RLam (RApp (RVar Zero) (RVar (Succ Zero)))) (RVar (Succ Zero))) edge of
                                                Is (RLet (RVar (Succ Zero)) (RApp (RVar Zero) (RVar (Succ Zero)))) ->
                                                    isJust (eqMult m sourceGrade) && isJust (eqMult m used) && isJust (eqMult m bound)
                                    _ -> False
                            _ -> False
                    _ -> False

-- | The second key keeps the outer operand, while the default returns the observation.
testNeedCaseLitSelection :: Bool
testNeedCaseLitSelection =
    case Is [LInt (Nonnegative BZero), LInt (Nonnegative (B1 BZero))] of
        Is keys ->
            case Is [ELit (LInt (Nonnegative BZero)), EIntAdd Int64Bits (EVar Zero) (EVar (Succ Zero))] of
                Is arms ->
                    let ctxt = Is [ETerm (TPrim PInt), ETerm (TPrim PInt)]
                        bodyTypes = LBCons TyLit (LBCons (TyIntAdd (TyVar EHere) (TyVar (EThere EHere))) LBNil)
                        defaultType = TyVar EHere
                        observation = TUOVar ctxt (Is Zero) EHere
                        outside = TUOVar ctxt (Is (Succ Zero)) (EThere EHere)
                        bodyUses =
                            TLUCons
                                (TUOLit ctxt)
                                subUsageZeroMany
                                (TLUCons (TUOIntAdd observation outside) (SUMult SMRefl) (TLUNil observation (SUMult SMOne)))
                     in case checkTypedUsage
                            []
                            [ETerm (TPrim PInt)]
                            (ECaseLit (ELit (LInt (Nonnegative (B1 BZero)))) (TPrim PInt) keys arms (EVar Zero))
                            (TyCaseLit TyLit (primitiveResult PInt) Refl bodyTypes defaultType) of
                            Just (CheckedTypedUsage [UMult MMany] (TUOCaseLit (Is MMany) (TUOLit _) _)) ->
                                case preserveNeedCaseLit
                                    []
                                    [ETerm (TPrim PInt)]
                                    MMany
                                    (LInt (Nonnegative (B1 BZero)))
                                    (TPrim PInt)
                                    keys
                                    arms
                                    (EVar Zero)
                                    bodyTypes
                                    defaultType
                                    bodyUses
                                    (LitBranchAdd (LitBranchVar Zero) (LitBranchVar (Succ Zero))) of
                                    LiveNeedStep (TyIntAdd TyLit (TyVar EHere)) (TUOIntAdd (TUOLit _) (TUOVar _ (Is Zero) EHere)) (SCCons (UMult MMany) (UMult MMany) _ SCNil) NCaseLit ->
                                        case preserveNeedCaseLit
                                            []
                                            [ETerm (TPrim PInt)]
                                            MMany
                                            (LInt (Nonnegative (B2 BZero)))
                                            (TPrim PInt)
                                            keys
                                            arms
                                            (EVar Zero)
                                            bodyTypes
                                            defaultType
                                            bodyUses
                                            (LitBranchVar Zero) of
                                            LiveNeedStep TyLit (TUOLit _) (SCCons UZero (UMult MMany) _ SCNil) NCaseLit ->
                                                testNeedCaseLitTargets keys arms
                                            _ -> False
                                    _ -> False
                            _ -> False

-- | The evaluator chooses the later key and the observed value in the default.
testNeedCaseLitTargets :: foreach (keys :: List PrimLit) (arms :: List Expr) -> Bool
testNeedCaseLitTargets keys arms =
    case ( stepOfIn [] NoRoles [ETerm (TPrim PInt)] (ECaseLit (ELit (LInt (Nonnegative (B1 BZero)))) (TPrim PInt) keys arms (EVar Zero))
         , stepOfIn [] NoRoles [ETerm (TPrim PInt)] (ECaseLit (ELit (LInt (Nonnegative (B2 BZero)))) (TPrim PInt) keys arms (EVar Zero))
         ) of
        (Just (Stepped (EIntAdd Int64Bits (ELit (LInt (Nonnegative (B1 BZero)))) (EVar Zero)) SLitCase), Just (Stepped (ELit (LInt (Nonnegative (B2 BZero)))) SLitCase)) -> True
        _ -> False

-- | A strict Solo case steps the producer in the erased function position.
testNeedCaseSoloScrut :: Bool
testNeedCaseSoloScrut =
    let scrut =
            LiveNeedStep (TySolo KMatchability TyMatch) (TUOSolo (TUOMatch (Is []))) SCNil (NCase ReadyEnd LHere) ::
                LiveNeedStep
                    []
                    []
                    (ECaseMatch (EMatch Matchable) (TSolo TMatchability) (ESolo (EMatch Unmatchable)) (ESolo (EMatch Matchable)))
                    (ESolo (EMatch Unmatchable))
                    (TSolo TMatchability)
                    []
        armUse = TUOLam (Is MOne) MOOne (Is (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TUOVar (Is [ETerm TMatchability]) (Is Zero) EHere) (SUMult SMRefl)
     in case preserveNeedCaseSoloScrut
            MOne
            SoloOne
            MOOne
            (TyLam KMultOne icrLifted KMatchability (TyVar EHere) (FreshTyFlag Zero TMatchability Refl) (liftedResult KMatchability))
            (liftedResult KMatchability)
            armUse
            scrut of
            LiveNeedStep (TyCaseSolo SoloOne (TySolo _ TyMatch) (TyLam _ _ _ (TyVar EHere) _ _) _) (TUOCaseSolo _ MOOne _ _) SCNil (NAppL (NCase ReadyEnd LHere)) -> True
            _ -> False

-- | The demanded variable is outside the nested let.
type NeedNestedMatch =
    ELet
        TMultMany
        TMatchability
        (EMatch Matchable)
        (ECaseMatch (EVar (Succ Zero)) TMatchability (EMatch Matchable) (EMatch Unmatchable))

-- | Only the let changes the hole depth.
type NeedNestedMatchCtx =
    NCLet (RCon Zero Zero [] []) (NCCase NCHole [RCon Zero Zero [] [], RCon Zero (Succ Zero) [] []])

-- | The matchability case keeps the let body's tracked slot.
needNestedMatchSpine :: LetBodySpine Zero NeedNestedMatch NeedNestedMatchCtx
needNestedMatchSpine = LetSpineLet (LetSpineCaseMatch LetSpineVar)

-- | A spent cell cannot supply this nested typed demand.
refuteSpentNestedMatch :: SpentOneBody [] [] TMatchability (EMatch Matchable) NeedNestedMatch TMatchability delta -> Void
refuteSpentNestedMatch = spentOneBodyNotDemanded needNestedMatchSpine (NCRLet (NCRCase NCRHole))

-- | The selected variable keeps its One charge under a let and a case.
testNeedNestedMatchSpine :: Bool
testNeedNestedMatchSpine =
    case letBodySpineErases
        Zero
        (ELet TMultMany TMatchability (EMatch Matchable) (ECaseMatch (EVar (Succ Zero)) TMatchability (EMatch Matchable) (EMatch Unmatchable)))
        (NCLet (RCon Zero Zero [] []) (NCCase NCHole [RCon Zero Zero [] [], RCon Zero (Succ Zero) [] []]))
        needNestedMatchSpine of
        Refl -> case checkTypedUsage
            []
            [ETerm TMatchability]
            (ELet TMultMany TMatchability (EMatch Matchable) (ECaseMatch (EVar (Succ Zero)) TMatchability (EMatch Matchable) (EMatch Unmatchable)))
            ( TyLet
                KMultMany
                KMatchability
                TyMatch
                (TyCaseMatch (TyVar (EThere EHere)) (liftedResult KMatchability) TyMatch TyMatch)
                (FreshTyFlag Zero TMatchability Refl)
                LetIndexMany
            ) of
            Just
                ( CheckedTypedUsage
                        [UMult MOne]
                        (TUOLet _ MOMany _ (TUOCaseMatch (Is MOne) (TUOVar _ (Is (Succ Zero)) (EThere EHere)) _ _) _ _)
                    ) -> True
            _ -> False

-- | The translated saturated worker call charges both raw Int# slots at Many.
testIntAddUsage :: Bool
testIntAddUsage =
    case checkTypedUsage
        []
        [ETerm (TPrim PInt), ETerm (TPrim PInt)]
        (EIntAdd Int64Bits (EVar (Succ Zero)) (EVar Zero))
        (TyIntAdd (TyVar (EThere EHere)) (TyVar EHere)) of
        Just (CheckedTypedUsage [UMult MMany, UMult MMany] (TUOIntAdd (TUOVar _ _ (EThere EHere)) (TUOVar _ _ EHere))) -> True
        _ -> False

-- | A linear input cannot feed either Many operand of the primitive.
testIntAddRejectOne :: Bool
testIntAddRejectOne =
    isNothing
        ( checkTypedUsage
            []
            []
            ( ELam
                ModeP
                TMultOne
                TMatchability
                ( EIntAdd
                    Int64Bits
                    (ECaseMatch (EVar Zero) (TPrim PInt) (ELit (LInt (Nonnegative BZero))) (ELit (LInt (Nonnegative BZero))))
                    (ELit (LInt (Nonnegative BZero)))
                )
            )
            (TyLam KMultOne icrLifted KMatchability (TyIntAdd (TyCaseMatch (TyVar EHere) (primitiveResult PInt) TyLit TyLit) TyLit) (FreshTyFlag Zero (TPrim PInt) Refl) (primitiveResult PInt))
        )
        && isNothing
            ( checkTypedUsage
                []
                []
                ( ELam
                    ModeP
                    TMultOne
                    TMatchability
                    ( EIntAdd
                        Int64Bits
                        (ELit (LInt (Nonnegative BZero)))
                        (ECaseMatch (EVar Zero) (TPrim PInt) (ELit (LInt (Nonnegative BZero))) (ELit (LInt (Nonnegative BZero))))
                    )
                )
                (TyLam KMultOne icrLifted KMatchability (TyIntAdd TyLit (TyCaseMatch (TyVar EHere) (primitiveResult PInt) TyLit TyLit)) (FreshTyFlag Zero (TPrim PInt) Refl) (primitiveResult PInt))
            )

-- | The same live operand step keeps its charge in either valid position.
testIntAddOperandSteps :: Bool
testIntAddOperandSteps =
    let scrut =
            LiveNeedStep
                (TyVar (EThere EHere))
                (TUOVar (Is [ETerm (TPrim PInt), ETerm (TPrim PInt)]) (Is (Succ Zero)) (EThere EHere))
                (subCtxRefl [UZero, UMult MOne])
                (NCase ReadyEnd LHere) ::
                LiveNeedStep
                    []
                    [ETerm (TPrim PInt), ETerm (TPrim PInt)]
                    (ECaseMatch (EMatch Matchable) (TPrim PInt) (EVar (Succ Zero)) (EVar (Succ Zero)))
                    (EVar (Succ Zero))
                    (TPrim PInt)
                    [UZero, UMult MOne]
     in case ( preserveNeedIntAddLeft
                (TyVar EHere)
                (TUOVar (Is [ETerm (TPrim PInt), ETerm (TPrim PInt)]) (Is Zero) EHere)
                scrut
             , preserveNeedIntAddRight [ETerm (TPrim PInt), ETerm (TPrim PInt)] scrut
             ) of
            ( LiveNeedStep
                    (TyIntAdd (TyVar (EThere EHere)) (TyVar EHere))
                    (TUOIntAdd _ _)
                    (SCCons (UMult MMany) (UMult MMany) _ (SCCons (UMult MMany) (UMult MMany) _ SCNil))
                    (NIntAddLeft (NCase ReadyEnd LHere))
                , LiveNeedStep
                    (TyIntAdd TyLit (TyVar (EThere EHere)))
                    (TUOIntAdd _ _)
                    (SCCons UZero UZero _ (SCCons (UMult MMany) (UMult MMany) _ SCNil))
                    (NIntAddRight (NCase ReadyEnd LHere))
                ) -> True
            _ -> False

-- | The same inputs wrap at 32 bits and stay positive at 64 bits.
testIntAddValueWrap :: Bool
testIntAddValueWrap =
    let ones5 n = B1 (B1 (B1 (B1 (B1 n))))
        ones15 n = ones5 (ones5 (ones5 n))
        n30 = ones15 (ones15 BZero)
        n31 = B1 n30
     in check Int32Bits (Nonnegative n31) (Negative n31)
            && check Int64Bits (Nonnegative n31) (Nonnegative (B2 n30))
  where
    check :: foreach (w :: IntWidth) (a :: Signed) (expected :: Signed) -> Bool
    check w a expected =
        case preserveNeedIntAddValues [ETerm TMatchability] w a (Nonnegative (B1 BZero)) of
            LiveNeedStep TyLit (TUOLit _) (SCCons UZero UZero _ SCNil) edge ->
                case needStepTarget (RIntAdd w (RLit (LInt a)) (RLit (LInt (Nonnegative (B1 BZero))))) edge of
                    Is (RLit actual) -> isJust (eqPrimLit actual (LInt expected))

-- | A lifted variable demands one branch that returns an Int#.
type DemandIntOperand =
    ECaseMatch (EVar Zero) (TPrim PInt) (ELit (LInt (Nonnegative BZero))) (ELit (LInt (Nonnegative (B1 BZero))))

-- | The erased Int# observation keeps the tracked slot at depth zero.
type DemandIntOperandCtx =
    NCCase NCHole [RLit (LInt (Nonnegative BZero)), RLit (LInt (Nonnegative (B1 BZero)))]

-- | Forcing the left operand requires a live cell at this slot.
refuteSpentIntAddLeft ::
    SpentOneBody [] [] TMatchability (EMatch Matchable) (EIntAdd Int64Bits DemandIntOperand (ELit (LInt (Nonnegative BZero)))) (TPrim PInt) delta -> Void
refuteSpentIntAddLeft =
    spentOneBodyNotDemanded
        (LetSpineIntAddLeft (LetSpineCaseMatch LetSpineVar))
        (NCRIntAddLeft (NCRCase NCRHole) :: NeedCtxReady (NCIntAddLeft Int64Bits DemandIntOperandCtx (RLit (LInt (Nonnegative BZero)))))

-- | A literal left operand exposes the right operand's typed demand.
refuteSpentIntAddRight ::
    SpentOneBody [] [] TMatchability (EMatch Matchable) (EIntAdd Int64Bits (ELit (LInt (Nonnegative BZero))) DemandIntOperand) (TPrim PInt) delta -> Void
refuteSpentIntAddRight =
    spentOneBodyNotDemanded
        (LetSpineIntAddRight (LetSpineCaseMatch LetSpineVar))
        (NCRIntAddRight (NCRCase NCRHole) :: NeedCtxReady (NCIntAddRight Int64Bits (Nonnegative BZero) DemandIntOperandCtx))

-- | Each operand path charges the original lifted variable at Many.
testIntAddDemandSpines :: Bool
testIntAddDemandSpines =
    let operandTyping = TyCaseMatch (TyVar EHere) (primitiveResult PInt) TyLit TyLit
     in case ( checkTypedUsage
                []
                [ETerm TMatchability]
                ( EIntAdd
                    Int64Bits
                    (ECaseMatch (EVar Zero) (TPrim PInt) (ELit (LInt (Nonnegative BZero))) (ELit (LInt (Nonnegative (B1 BZero)))))
                    (ELit (LInt (Nonnegative BZero)))
                )
                (TyIntAdd operandTyping TyLit)
             , checkTypedUsage
                []
                [ETerm TMatchability]
                ( EIntAdd
                    Int64Bits
                    (ELit (LInt (Nonnegative BZero)))
                    (ECaseMatch (EVar Zero) (TPrim PInt) (ELit (LInt (Nonnegative BZero))) (ELit (LInt (Nonnegative (B1 BZero)))))
                )
                (TyIntAdd TyLit operandTyping)
             ) of
            ( Just (CheckedTypedUsage [UMult MMany] (TUOIntAdd (TUOCaseMatch _ (TUOVar _ (Is Zero) EHere) _ _) (TUOLit _)))
                , Just (CheckedTypedUsage [UMult MMany] (TUOIntAdd (TUOLit _) (TUOCaseMatch _ (TUOVar _ (Is Zero) EHere) _ _)))
                ) -> True
            _ -> False

-- | The two flags select different variables under the same joined budget.
testNeedCaseMatchSelection :: Bool
testNeedCaseMatchSelection =
    let yes = TUOVar (Is [ETerm TMatchability, ETerm TMatchability]) (Is Zero) EHere
        no = TUOVar (Is [ETerm TMatchability, ETerm TMatchability]) (Is (Succ Zero)) (EThere EHere)
     in case ( preserveNeedCaseMatchM [ETerm TMatchability, ETerm TMatchability] MOne (TyVar EHere) yes no
             , preserveNeedCaseMatchU [ETerm TMatchability, ETerm TMatchability] MOne (TyVar (EThere EHere)) yes no
             ) of
            ( LiveNeedStep
                    (TyVar EHere)
                    (TUOVar _ (Is Zero) EHere)
                    (SCCons (UMult MOne) (UMult MMany) _ (SCCons UZero (UMult MMany) _ SCNil))
                    (NCase ReadyEnd LHere)
                , LiveNeedStep
                    (TyVar (EThere EHere))
                    (TUOVar _ (Is (Succ Zero)) (EThere EHere))
                    (SCCons UZero (UMult MMany) _ (SCCons (UMult MOne) (UMult MMany) _ SCNil))
                    (NCase ReadyEnd (LThere LHere))
                ) -> True
            _ -> False

-- | Select constructor one after skipping a field-bearing constructor.
testNeedCaseNullary :: Bool
testNeedCaseNullary =
    let declaration = LookupAlg LHere AlgInd :: LookupAlg [MkDecl [] [MkCon [SField TMultOne TMatchability], MkCon []]] Zero [] [MkCon [SField TMultOne TMatchability], MkCon []]
        fields = SlotMultsField MPOneL SlotMultsNil
        fieldArm = TyLam KMultOne icrLifted KMatchability (TyVar EHere) (FreshTyFlag Zero TMatchability Refl) (liftedResult KMatchability)
        fieldUse = TUOLam (Is MOne) MOOne (Is (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TUOVar (Is [ETerm TMatchability, ETerm TMatchability]) (Is Zero) EHere) (SUMult SMRefl)
        nullaryArm = TyVar EHere
        nullaryUse = TUOVar (Is [ETerm TMatchability]) (Is Zero) EHere
        armTypes = AltsCons fields fieldArm (AltsCons SlotMultsNil nullaryArm AltsNil)
        armUses = TAUCons fields fieldUse (TAUOne SlotMultsNil nullaryUse)
     in case preserveNeedCaseNullary
            [ETerm TMatchability]
            MOne
            [ELam ModeP TMultOne TMatchability (EVar Zero), EVar Zero]
            MOOne
            declaration
            KArgsNil
            (LThere LHere)
            (LThere LHere)
            armTypes
            armUses of
            LiveNeedStep
                (TyVar EHere)
                (TUOVar _ (Is Zero) EHere)
                (SCCons (UMult MOne) (UMult MMany) _ SCNil)
                (NCase ReadyEnd (LThere LHere)) -> True
            _ -> False

-- | The second retained arm receives the original proof at its exact tag.
testNeedCaseRNullary :: Bool
testNeedCaseRNullary =
    let declaration = LookupAlg LHere AlgInd :: LookupAlg [MkDecl [] [MkCon [], MkCon []]] Zero [] [MkCon [], MkCon []]
        other = KPro declaration KArgsNil LHere FieldsOfNil KFieldsNil
        selected = KPro declaration KArgsNil (LThere LHere) FieldsOfNil KFieldsNil
        sourceLink = CRefl selected
        otherType = TyCoLam (WRKBind (wfKTyLifted (KCon LHere))) (WRKBind (wfKTyLifted (KCon LHere))) selected other KMatchability TyMatch
        selectedType = TyCoLam (WRKBind (wfKTyLifted (KCon LHere))) (WRKBind (wfKTyLifted (KCon LHere))) selected selected KMatchability (TyVar (EThere EHere))
        otherUse =
            TUOCoLam
                (Is (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TCon Zero)))
                (Is (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TCon Zero)))
                (TUOMatch (Is [ECoer (TPro Zero (Succ Zero) [] []) (TPro Zero Zero [] []), ETerm TMatchability]))
                SUZero
        selectedUse =
            TUOCoLam
                (Is (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TCon Zero)))
                (Is (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TCon Zero)))
                (TUOVar (Is [ECoer (TPro Zero (Succ Zero) [] []) (TPro Zero (Succ Zero) [] []), ETerm TMatchability]) (Is (Succ Zero)) (EThere EHere))
                SUZero
        armTypes = AltsRCons FieldsOfNil FieldMultsNil otherType (AltsRCons FieldsOfNil FieldMultsNil selectedType AltsRNil)
        armUses = TARUCons FieldsOfNil FieldMultsNil otherUse (TARUOne FieldsOfNil FieldMultsNil selectedUse)
     in case preserveNeedCaseRNullary
            [ETerm TMatchability]
            MOne
            (Succ Zero)
            (CoRefl (TPro Zero (Succ Zero) [] []))
            TMatchability
            [ ECoLam (TPro Zero (Succ Zero) [] []) (TPro Zero Zero [] []) (EMatch Unmatchable)
            , ECoLam (TPro Zero (Succ Zero) [] []) (TPro Zero (Succ Zero) [] []) (EVar (Succ Zero))
            ]
            MOOne
            declaration
            KArgsNil
            (LThere LHere)
            (LThere LHere)
            sourceLink
            armTypes
            armUses of
            LiveNeedStep
                (TyCoApp (TyCoLam _ _ _ _ _ (TyVar (EThere EHere))) (CRefl _))
                (TUOCoApp (TUOCoLam _ _ (TUOVar _ (Is (Succ Zero)) (EThere EHere)) SUZero))
                (SCCons (UMult MOne) (UMult MMany) _ SCNil)
                (NCaseR ReadyEnd (LThere LHere)) -> True
            _ -> False

-- | Select two distinct lifted fields and preserve their refinement and charges.
testNeedCaseRFields :: Bool
testNeedCaseRFields =
    let declaration = LookupAlg LHere AlgInd :: LookupAlg [MkDecl [] [MkCon [], MkCon [SField TMultOne TMatchability, SField TMultMany TMatchability]]] Zero [] [MkCon [], MkCon [SField TMultOne TMatchability, SField TMultMany TMatchability]]
        fields = FieldsOfCons (FieldsOfCons FieldsOfNil)
        grades = FieldMultsCons MPOneL (FieldMultsCons MPOneL FieldMultsNil)
        conFields = SlotsField KMatchability (TyVar EHere) (SlotsField KMatchability (TyVar (EThere EHere)) SlotsNil)
        uses =
            TSUField
                (Is MOne)
                MOOne
                (TUOVar (Is [ETerm TMatchability, ETerm TMatchability]) (Is Zero) EHere)
                (TSUField (Is MMany) MOMany (TUOVar (Is [ETerm TMatchability, ETerm TMatchability]) (Is (Succ Zero)) (EThere EHere)) (TSUNil (Is [ETerm TMatchability, ETerm TMatchability])))
        sourceKind = KPro declaration KArgsNil (LThere LHere) fields (KFieldsCons KMatchability (KVarO EHere (liftedResult KMatchability)) (KFieldsCons KMatchability (KVarO (EThere EHere) (liftedResult KMatchability)) KFieldsNil))
        sourceLink = CRefl sourceKind
        otherKind = KPro declaration KArgsNil LHere FieldsOfNil KFieldsNil
        skipped = TyCoLam (WRKBind (wfKTyLifted (KCon LHere))) (WRKBind (wfKTyLifted (KCon LHere))) sourceKind otherKind KMatchability TyMatch
        armIndex =
            KPro
                declaration
                KArgsNil
                (LThere LHere)
                fields
                (KFieldsCons KMatchability (KVarO (EThere (EThere EHere)) (liftedResult KMatchability)) (KFieldsCons KMatchability (KVarO (EThere (EThere (EThere EHere))) (liftedResult KMatchability)) KFieldsNil))
        matchIndex =
            KPro
                declaration
                KArgsNil
                (LThere LHere)
                fields
                (KFieldsCons KMatchability (KVarR (EThere EHere) (liftedResult KMatchability)) (KFieldsCons KMatchability (KVarR EHere (liftedResult KMatchability)) KFieldsNil))
        retFirst = TyVarR (EThere (EThere EHere))
        retSecond = TyVarR (EThere EHere)
        armKind = KCoArr (WRKBind (wfKTyLifted (KCon LHere))) (WRKBind (wfKTyLifted (KCon LHere))) armIndex matchIndex KMatchability
        chosen =
            TyLamR
                KMultOne
                KMatchability
                (KPi Refl KMultMany KMatchability armKind)
                ( TyLamR
                    KMultMany
                    KMatchability
                    armKind
                    (TyCoLam (WRKBind (wfKTyLifted (KCon LHere))) (WRKBind (wfKTyLifted (KCon LHere))) armIndex matchIndex KMatchability (TyCaseMatch retSecond (liftedResult KMatchability) retFirst retFirst))
                )
        firstUse =
            TUOCoLam
                (Is (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TCon Zero)))
                (Is (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TCon Zero)))
                (TUOMatch (Is [ECoer (TPro Zero (Succ Zero) [] [TVar Zero, TVar (Succ Zero)]) (TPro Zero Zero [] []), ETerm TMatchability, ETerm TMatchability]))
                SUZero
        bodyG =
            Is
                [ ECoer (TPro Zero (Succ Zero) [] [TVar (Succ (Succ Zero)), TVar (Succ (Succ (Succ Zero)))]) (TPro Zero (Succ Zero) [] [TVar (Succ Zero), TVar Zero])
                , ERet TMatchability
                , ERet TMatchability
                , ETerm TMatchability
                , ETerm TMatchability
                ]
        useFirst = TUOVarR bodyG (Is (Succ (Succ Zero))) (EThere (EThere EHere))
        useSecond = TUOVarR bodyG (Is (Succ Zero)) (EThere EHere)
        secondUse =
            TUOLamR
                (Is MOne)
                MOOne
                ( TUOLamR
                    (Is MMany)
                    MOMany
                    (TUOCoLam (Is (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TCon Zero))) (Is (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TCon Zero))) (TUOCaseMatch (Is MOne) useSecond useFirst useFirst) SUZero)
                    (SUMult SMOne)
                )
                (SUMult SMRefl)
        armUses = TARUCons FieldsOfNil FieldMultsNil firstUse (TARUOne fields grades secondUse)
        types = AltsRCons FieldsOfNil FieldMultsNil skipped (AltsRCons fields grades chosen AltsRNil)
        typing =
            TyCaseR
                KMultOne
                (TyCon declaration (LThere LHere) KArgsNil conFields)
                sourceKind
                sourceLink
                declaration
                KArgsNil
                KMatchability
                types
     in case ( checkTypedUsage
                [MkDecl [] [MkCon [], MkCon [SField TMultOne TMatchability, SField TMultMany TMatchability]]]
                [ETerm TMatchability, ETerm TMatchability]
                ( ECaseR
                    TMultOne
                    (TPro Zero (Succ Zero) [] [TVar Zero, TVar (Succ Zero)])
                    (ECon Zero (Succ Zero) [] [TagTm, TagTm] [] [] [EVar Zero, EVar (Succ Zero)])
                    (CoRefl (TPro Zero (Succ Zero) [] [TVar Zero, TVar (Succ Zero)]))
                    TMatchability
                    [ ECoLam (TPro Zero (Succ Zero) [] [TVar Zero, TVar (Succ Zero)]) (TPro Zero Zero [] []) (EMatch Unmatchable)
                    , ELamR
                        ModeP
                        Required
                        TMultOne
                        TMatchability
                        ( ELamR
                            ModeP
                            Required
                            TMultMany
                            TMatchability
                            ( ECoLam
                                (TPro Zero (Succ Zero) [] [TVar (Succ (Succ Zero)), TVar (Succ (Succ (Succ Zero)))])
                                (TPro Zero (Succ Zero) [] [TVar (Succ Zero), TVar Zero])
                                (ECaseMatch (EVar (Succ Zero)) TMatchability (EVar (Succ (Succ Zero))) (EVar (Succ (Succ Zero))))
                            )
                        )
                    ]
                )
                typing
             , stepOfIn
                [MkDecl [] [MkCon [], MkCon [SField TMultOne TMatchability, SField TMultMany TMatchability]]]
                NoRoles
                [ETerm TMatchability, ETerm TMatchability]
                ( ECaseR
                    TMultOne
                    (TPro Zero (Succ Zero) [] [TVar Zero, TVar (Succ Zero)])
                    (ECon Zero (Succ Zero) [] [TagTm, TagTm] [] [] [EVar Zero, EVar (Succ Zero)])
                    (CoRefl (TPro Zero (Succ Zero) [] [TVar Zero, TVar (Succ Zero)]))
                    TMatchability
                    [ ECoLam (TPro Zero (Succ Zero) [] [TVar Zero, TVar (Succ Zero)]) (TPro Zero Zero [] []) (EMatch Unmatchable)
                    , ELamR
                        ModeP
                        Required
                        TMultOne
                        TMatchability
                        ( ELamR
                            ModeP
                            Required
                            TMultMany
                            TMatchability
                            ( ECoLam
                                (TPro Zero (Succ Zero) [] [TVar (Succ (Succ Zero)), TVar (Succ (Succ (Succ Zero)))])
                                (TPro Zero (Succ Zero) [] [TVar (Succ Zero), TVar Zero])
                                (ECaseMatch (EVar (Succ Zero)) TMatchability (EVar (Succ (Succ Zero))) (EVar (Succ (Succ Zero))))
                            )
                        )
                    ]
                )
             ) of
            (Just (CheckedTypedUsage [UMult MOne, UMult MMany] (TUOCaseR (Is MOne) MOOne _ _ _)), Just (Stepped _ (SCaseR (ReadyLazy LazyTm (ReadyLazy LazyTm ReadyEnd)) (LThere LHere)))) ->
                case preserveNeedCaseRFields
                    [MkDecl [] [MkCon [], MkCon [SField TMultOne TMatchability, SField TMultMany TMatchability]]]
                    MOne
                    TMultOne
                    Zero
                    (Succ Zero)
                    []
                    [SField TMultOne TMatchability, SField TMultMany TMatchability]
                    [EVar Zero, EVar (Succ Zero)]
                    (TPro Zero (Succ Zero) [] [TVar Zero, TVar (Succ Zero)])
                    (CoRefl (TPro Zero (Succ Zero) [] [TVar Zero, TVar (Succ Zero)]))
                    TMatchability
                    [ ECoLam (TPro Zero (Succ Zero) [] [TVar Zero, TVar (Succ Zero)]) (TPro Zero Zero [] []) (EMatch Unmatchable)
                    , ELamR
                        ModeP
                        Required
                        TMultOne
                        TMatchability
                        ( ELamR
                            ModeP
                            Required
                            TMultMany
                            TMatchability
                            ( ECoLam
                                (TPro Zero (Succ Zero) [] [TVar (Succ (Succ Zero)), TVar (Succ (Succ (Succ Zero)))])
                                (TPro Zero (Succ Zero) [] [TVar (Succ Zero), TVar Zero])
                                (ECaseMatch (EVar (Succ Zero)) TMatchability (EVar (Succ (Succ Zero))) (EVar (Succ (Succ Zero))))
                            )
                        )
                    ]
                    MOOne
                    declaration
                    KArgsNil
                    (LThere LHere)
                    (LThere LHere)
                    conFields
                    uses
                    sourceLink
                    types
                    armUses of
                    LiveNeedStep
                        (TyCoApp (TyAppR (TyAppR _ (TyVar EHere)) (TyVar (EThere EHere))) (CRefl _))
                        (TUOCoApp (TUOAppR _ MOMany (TUOAppR _ MOOne _ (TUOVar _ (Is Zero) EHere)) (TUOVar _ (Is (Succ Zero)) (EThere EHere))))
                        (SCCons (UMult MOne) (UMult MOne) _ (SCCons (UMult MMany) (UMult MMany) _ SCNil))
                        (NCaseR (ReadyLazy LazyTm (ReadyLazy LazyTm ReadyEnd)) (LThere LHere)) -> True
                    _ -> False
            _ -> False

-- | One field supplies the argument. A distinct free slot supplies the arm.
testNeedCaseFieldOne :: Bool
testNeedCaseFieldOne =
    let declaration = LookupAlg LHere AlgInd :: LookupAlg [MkDecl [] [MkCon [], MkCon [SField TMultOne TMatchability]]] Zero [] [MkCon [], MkCon [SField TMultOne TMatchability]]
        slots = SlotMultsField MPOneL SlotMultsNil
        fieldUse = TUOVar (Is [ETerm TMatchability, ETerm TMatchability]) (Is Zero) EHere
        capture = TUOVar (Is [ETerm TMatchability, ETerm TMatchability, ETerm TMatchability]) (Is (Succ (Succ Zero))) (EThere (EThere EHere))
        captured = TyVar (EThere (EThere EHere))
        second = ELam ModeP TMultOne TMatchability (ECaseMatch (EVar Zero) TMatchability (EVar (Succ (Succ Zero))) (EVar (Succ (Succ Zero))))
        secondType = TyLam KMultOne icrLifted KMatchability (TyCaseMatch (TyVar EHere) (liftedResult KMatchability) captured captured) (FreshTyFlag Zero TMatchability Refl) (liftedResult KMatchability)
        secondUse =
            TUOLam
                (Is MOne)
                MOOne
                (Is (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))
                ( TUOCaseMatch
                    (Is MOne)
                    (TUOVar (Is [ETerm TMatchability, ETerm TMatchability, ETerm TMatchability]) (Is Zero) EHere)
                    capture
                    capture
                )
                (SUMult SMRefl)
        armTypes = AltsCons SlotMultsNil TyMatch (AltsCons slots secondType AltsNil)
        armUses = TAUCons SlotMultsNil (TUOMatch (Is [ETerm TMatchability, ETerm TMatchability])) (TAUOne slots secondUse)
     in case stepOfIn
            [MkDecl [] [MkCon [], MkCon [SField TMultOne TMatchability]]]
            NoRoles
            [ETerm TMatchability, ETerm TMatchability]
            (ECase TMultOne (ECon Zero (Succ Zero) [] [TagTm] [] [] [EVar Zero]) TMatchability [EMatch Unmatchable, second]) of
            Just (Stepped (EApp (ELam ModeP TMultOne TMatchability (ECaseMatch (EVar Zero) TMatchability (EVar (Succ (Succ Zero))) (EVar (Succ (Succ Zero))))) (EVar Zero)) (SCase (ReadyLazy LazyTm ReadyEnd) (LThere LHere))) ->
                case preserveNeedCaseField
                    MOne
                    TMatchability
                    [EMatch Unmatchable, ELam ModeP TMultOne TMatchability (ECaseMatch (EVar Zero) TMatchability (EVar (Succ (Succ Zero))) (EVar (Succ (Succ Zero))))]
                    MOOne
                    declaration
                    KArgsNil
                    (LThere LHere)
                    (LThere LHere)
                    (SlotsField KMatchability (TyVar EHere) SlotsNil)
                    (TSUField (Is MOne) MOOne fieldUse (TSUNil (Is [ETerm TMatchability, ETerm TMatchability])))
                    armTypes
                    armUses of
                    LiveNeedStep
                        (TyApp (TyLam _ _ _ _ _ _) (TyVar EHere))
                        (TUOApp _ MOOne (TUOLam _ MOOne _ _ _) (TUOVar _ (Is Zero) EHere))
                        (SCCons (UMult MOne) (UMult MOne) _ (SCCons (UMult MOne) (UMult MMany) _ SCNil))
                        (NCase (ReadyLazy LazyTm ReadyEnd) (LThere LHere)) -> True
                    _ -> False
            _ -> False

-- | A Many field keeps its type parameter and its charge under a One case.
testNeedCaseFieldMany :: Bool
testNeedCaseFieldMany =
    let declaration = LookupAlg LHere AlgInd :: LookupAlg [MkDecl [(KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))] [MkCon [], MkCon [SField TMultMany (TVar Zero)]]] Zero [(KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))] [MkCon [], MkCon [SField TMultMany (TVar Zero)]]
        slots = SlotMultsField MPOneL SlotMultsNil
        args = KArgsCons KMatchability KArgsNil
        conSlots = SlotsField KMatchability (TyVar EHere) SlotsNil
        fieldUse = TUOVar (Is [ETerm TMatchability, ETerm TMatchability]) (Is Zero) EHere
        capture = TUOVar (Is [ETerm TMatchability, ETerm TMatchability, ETerm TMatchability]) (Is (Succ (Succ Zero))) (EThere (EThere EHere))
        secondUse =
            TUOLam
                (Is MMany)
                MOMany
                (Is (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))
                (TUOCaseMatch (Is MOne) (TUOVar (Is [ETerm TMatchability, ETerm TMatchability, ETerm TMatchability]) (Is Zero) EHere) capture capture)
                (SUMult SMOne)
        armUse = TAUCons SlotMultsNil (TUOMatch (Is [ETerm TMatchability, ETerm TMatchability])) (TAUOne slots secondUse)
        captured = TyVar (EThere (EThere EHere))
        secondType = TyLam KMultMany icrLifted KMatchability (TyCaseMatch (TyVar EHere) (liftedResult KMatchability) captured captured) (FreshTyFlag Zero TMatchability Refl) (liftedResult KMatchability)
        armTypes = AltsCons SlotMultsNil TyMatch (AltsCons slots secondType AltsNil)
     in case checkTypedUsage
            [MkDecl [(KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))] [MkCon [], MkCon [SField TMultMany (TVar Zero)]]]
            [ETerm TMatchability, ETerm TMatchability]
            ( ECase
                TMultOne
                (ECon Zero (Succ Zero) [TMatchability] [TagTm] [] [] [EVar Zero])
                TMatchability
                [EMatch Unmatchable, ELam ModeP TMultMany TMatchability (ECaseMatch (EVar Zero) TMatchability (EVar (Succ (Succ Zero))) (EVar (Succ (Succ Zero))))]
            )
            (TyCase KMultOne (TyCon declaration (LThere LHere) args conSlots) declaration args (liftedResult KMatchability) armTypes) of
            Just (CheckedTypedUsage [UMult MMany, UMult MMany] (TUOCase (Is MOne) MOOne _ (TUOCon _ (LThere LHere) (TSUField (Is MMany) MOMany _ (TSUNil _))) _)) ->
                case preserveNeedCaseField
                    MOne
                    TMatchability
                    [EMatch Unmatchable, ELam ModeP TMultMany TMatchability (ECaseMatch (EVar Zero) TMatchability (EVar (Succ (Succ Zero))) (EVar (Succ (Succ Zero))))]
                    MOOne
                    declaration
                    args
                    (LThere LHere)
                    (LThere LHere)
                    conSlots
                    (TSUField (Is MMany) MOMany fieldUse (TSUNil (Is [ETerm TMatchability, ETerm TMatchability])))
                    armTypes
                    armUse of
                    LiveNeedStep
                        (TyApp (TyLam _ _ _ _ _ _) (TyVar EHere))
                        (TUOApp _ MOMany (TUOLam _ MOMany _ _ _) (TUOVar _ (Is Zero) EHere))
                        (SCCons (UMult MMany) (UMult MMany) _ (SCCons (UMult MOne) (UMult MMany) _ SCNil))
                        (NCase (ReadyLazy LazyTm ReadyEnd) (LThere LHere)) -> True
                    _ -> False
            _ -> False

-- | Two lifted fields, with the type of the second indexed by the first.
type DependentFieldSlots = [SField TMultOne TMatchability, SField TMultMany (TApp (TCon (Succ Zero)) (TVar Zero))]

-- | The second declaration provides the lifted indexed field type.
type DependentFieldSig = [MkDecl [] [MkCon [], MkCon DependentFieldSlots], MkDecl [KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMatchability] [MkCon []]]

-- | The second field is indexed by slot 1. Slot 2 has the same classifier.
type DependentFieldCtx = [ETerm (TApp (TCon (Succ Zero)) (TVar Zero)), ETerm TMatchability, ETerm TMatchability]

-- | The first application is retained. The second uses an ordinary arrow.
testNeedCaseDependentFields :: Bool
testNeedCaseDependentFields =
    let declaration = LookupAlg LHere AlgInd :: LookupAlg DependentFieldSig Zero [] [MkCon [], MkCon DependentFieldSlots]
        fields = FieldsOfCons (FieldsOfCons FieldsOfNil)
        grades = SlotMultsField MPOneL (SlotMultsField MPOneL SlotMultsNil)
        conFields :: SlotsOk DependentFieldSig DependentFieldCtx DependentFieldSlots [] [] [EVar (Succ Zero), EVar Zero] []
        conFields = SlotsField KMatchability (TyVar (EThere EHere)) (SlotsField (KApp (KCon (LThere LHere)) (KVarO (EThere EHere) (liftedResult KMatchability)) TRKType) (TyVar EHere) SlotsNil)
        ctxt :: Is DependentFieldCtx
        ctxt = Is [ETerm (TApp (TCon (Succ Zero)) (TVar Zero)), ETerm TMatchability, ETerm TMatchability]
        uses =
            TSUField
                (Is MOne)
                MOOne
                (TUOVar ctxt (Is (Succ Zero)) (EThere EHere))
                (TSUField (Is MMany) MOMany (TUOVar ctxt (Is Zero) EHere) (TSUNil ctxt))
        indexedKind = KApp (KCon (LThere LHere)) (KVarR EHere (liftedResult KMatchability)) TRKType
        chosen =
            TyLamR
                KMultOne
                KMatchability
                (kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultMany indexedKind KMatchability)
                (TyLam KMultMany icrLifted indexedKind (TyVarR (EThere EHere)) (FreshTyFlag Zero TMatchability Refl) (liftedResult KMatchability))
        bodyG =
            Is
                [ ETerm (TApp (TCon (Succ Zero)) (TVar Zero))
                , ERet TMatchability
                , ETerm (TApp (TCon (Succ Zero)) (TVar Zero))
                , ETerm TMatchability
                , ETerm TMatchability
                ]
        chosenUse = TUOLamR (Is MOne) MOOne (TUOLam (Is MMany) MOMany (Is (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TUOVarR bodyG (Is (Succ Zero)) (EThere EHere)) subUsageZeroMany) (SUMult SMRefl)
        armTypes = AltsCons SlotMultsNil TyMatch (AltsCons grades chosen AltsNil)
        armUses = TAUCons SlotMultsNil (TUOMatch ctxt) (TAUOne grades chosenUse)
     in case checkTypedUsage
            [ MkDecl [] [MkCon [], MkCon [SField TMultOne TMatchability, SField TMultMany (TApp (TCon (Succ Zero)) (TVar Zero))]]
            , MkDecl [KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMatchability] [MkCon []]
            ]
            [ETerm (TApp (TCon (Succ Zero)) (TVar Zero)), ETerm TMatchability, ETerm TMatchability]
            ( ECase
                TMultOne
                (ECon Zero (Succ Zero) [] [TagTm, TagTm] [] [] [EVar (Succ Zero), EVar Zero])
                TMatchability
                [ EMatch Unmatchable
                , ELamR
                    ModeP
                    Required
                    TMultOne
                    TMatchability
                    (ELam ModeP TMultMany (TApp (TCon (Succ Zero)) (TVar Zero)) (EVar (Succ Zero)))
                ]
            )
            (TyCase KMultOne (TyCon declaration (LThere LHere) KArgsNil conFields) declaration KArgsNil (liftedResult KMatchability) armTypes) of
            Just (CheckedTypedUsage [UMult MMany, UMult MOne, UZero] (TUOCase (Is MOne) MOOne _ _ _)) ->
                case preserveNeedCaseFields
                    [ MkDecl [] [MkCon [], MkCon [SField TMultOne TMatchability, SField TMultMany (TApp (TCon (Succ Zero)) (TVar Zero))]]
                    , MkDecl [KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMatchability] [MkCon []]
                    ]
                    MOne
                    TMultOne
                    []
                    [SField TMultOne TMatchability, SField TMultMany (TApp (TCon (Succ Zero)) (TVar Zero))]
                    [EVar (Succ Zero), EVar Zero]
                    (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))
                    TMatchability
                    [ EMatch Unmatchable
                    , ELamR
                        ModeP
                        Required
                        TMultOne
                        TMatchability
                        (ELam ModeP TMultMany (TApp (TCon (Succ Zero)) (TVar Zero)) (EVar (Succ Zero)))
                    ]
                    MOOne
                    declaration
                    KArgsNil
                    (LThere LHere)
                    (LThere LHere)
                    fields
                    conFields
                    uses
                    armTypes
                    armUses of
                    LiveNeedStep
                        (TyApp (TyAppR _ (TyVar (EThere EHere))) (TyVar EHere))
                        (TUOApp _ MOMany (TUOAppR _ MOOne _ (TUOVar _ (Is (Succ Zero)) (EThere EHere))) (TUOVar _ (Is Zero) EHere))
                        (SCCons (UMult MMany) (UMult MMany) _ (SCCons (UMult MOne) (UMult MOne) _ (SCCons UZero UZero _ SCNil)))
                        (NCase (ReadyLazy LazyTm (ReadyLazy LazyTm ReadyEnd)) (LThere LHere)) -> True
                    _ -> False
            _ -> False

-- | An ordinary branch instantiates its field using the existential type.
testNeedCaseExistentialField :: Bool
testNeedCaseExistentialField =
    let declaration = LookupAlg LHere AlgInd :: LookupAlg [MkDecl [] [MkCon [], MkCon [SEx (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))), SField TMultMany (TVar Zero)]]] Zero [] [MkCon [], MkCon [SEx (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))), SField TMultMany (TVar Zero)]]
        slots = SlotMultsEx (SlotMultsField MPOneL SlotMultsNil)
        conFields :: SlotsOk [MkDecl [] [MkCon [], MkCon [SEx KType, SField TMultMany (TVar Zero)]]] [ETerm TMatchability] [SEx KType, SField TMultMany (TVar Zero)] [TMatchability] [] [EVar Zero] []
        conFields = SlotsEx KMatchability (SlotsField KMatchability (TyVar EHere) SlotsNil)
        conUses = TSUEx (TSUField (Is MMany) MOMany (TUOVar (Is [ETerm TMatchability]) (Is Zero) EHere) (TSUNil (Is [ETerm TMatchability])))
        chosen =
            TyTLam
                wfKType
                (kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultMany (KVarT EHere WKHeadSort) KMatchability)
                (TyLam KMultMany icrLifted (KVarT EHere WKHeadSort) TyMatch (FreshTyFlag Zero TMatchability Refl) (liftedResult KMatchability))
        chosenUse =
            TUOTLam
                ( TUOLam
                    (Is MMany)
                    MOMany
                    (Is (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))
                    (TUOMatch (Is [ETerm (TVar Zero), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))), ETerm TMatchability]))
                    subUsageZeroMany
                )
                SUZero
        armTypes = AltsCons SlotMultsNil TyMatch (AltsCons slots chosen AltsNil)
        armUses = TAUCons SlotMultsNil (TUOMatch (Is [ETerm TMatchability])) (TAUOne slots chosenUse)
     in case checkTypedUsage
            [MkDecl [] [MkCon [], MkCon [SEx (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))), SField TMultMany (TVar Zero)]]]
            [ETerm TMatchability]
            ( ECase
                TMultOne
                (ECon Zero (Succ Zero) [] [TagTy, TagTm] [TMatchability] [] [EVar Zero])
                TMatchability
                [EMatch Unmatchable, ETLam ModeP (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (ELam ModeP TMultMany (TVar Zero) (EMatch Matchable))]
            )
            (TyCase KMultOne (TyCon declaration (LThere LHere) KArgsNil conFields) declaration KArgsNil (liftedResult KMatchability) armTypes) of
            Just (CheckedTypedUsage [UMult MMany] (TUOCase (Is MOne) MOOne _ _ _)) ->
                case preserveNeedCaseSlots
                    [MkDecl [] [MkCon [], MkCon [SEx (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))), SField TMultMany (TVar Zero)]]]
                    MOne
                    TMultOne
                    []
                    [SEx (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))), SField TMultMany (TVar Zero)]
                    [TMatchability]
                    []
                    [EVar Zero]
                    (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))
                    TMatchability
                    [EMatch Unmatchable, ETLam ModeP (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (ELam ModeP TMultMany (TVar Zero) (EMatch Matchable))]
                    MOOne
                    declaration
                    KArgsNil
                    (LThere LHere)
                    (LThere LHere)
                    (ReadyErased EraseTy (ReadyLazy LazyTm ReadyEnd))
                    conFields
                    conUses
                    armTypes
                    armUses of
                    LiveNeedStep
                        (TyApp (TyTApp _ KMatchability) (TyVar EHere))
                        (TUOApp _ MOMany (TUOTApp _) (TUOVar _ (Is Zero) EHere))
                        (SCCons (UMult MMany) (UMult MMany) _ SCNil)
                        (NCase (ReadyErased EraseTy (ReadyLazy LazyTm ReadyEnd)) (LThere LHere)) -> True
                    _ -> False
            _ -> False

-- | The field type uses the preceding nominal coercion.
type EqualityFieldSlots = [SEq (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (MkEqn TMatchability TMatchability), SEqR (MkEqn TMultiplicity TMultiplicity), SField TMultMany (TApp (TCon (Succ Zero)) (TTm (ECast (EMatch Matchable) (CoVar Zero))))]

-- | The second constructor stores both equations and a lifted field.
type EqualityFieldSig = [MkDecl [] [MkCon [], MkCon EqualityFieldSlots], MkDecl [KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMatchability] [MkCon []]]

-- | The source field is indexed by the exact nominal witness.
type EqualityFieldCtx = [ETerm (TApp (TCon (Succ Zero)) (TTm (ECast (EMatch Matchable) (CoTrans (CoRefl TMatchability) (CoRefl TMatchability)))))]

-- | The selected arm applies the two actual witnesses in slot order.
testNeedCaseEqualityFields :: Bool
testNeedCaseEqualityFields =
    let declaration = LookupAlg LHere AlgInd :: LookupAlg EqualityFieldSig Zero [] [MkCon [], MkCon EqualityFieldSlots]
        slots = SlotMultsEq (SlotMultsEqR (SlotMultsField MPOneL SlotMultsNil))
        conFields :: SlotsOk EqualityFieldSig EqualityFieldCtx EqualityFieldSlots [] [RANom (CoTrans (CoRefl TMatchability) (CoRefl TMatchability)), RARep (RCoSym (RCoRefl TMultiplicity))] [EVar Zero] []
        conFields =
            SlotsEq
                (CTrans (CRefl KMatchability) (CRefl KMatchability))
                (SlotsEqR (RCSym (RCRefl KMultiplicity)) (SlotsField (KApp (KCon (LThere LHere)) (KTm (TyCast TyMatch (CTrans (CRefl KMatchability) (CRefl KMatchability)) (liftedResult KMatchability)) (liftedResult KMatchability) Refl) TRKType) (TyVar EHere) SlotsNil))
        ctxt :: Is EqualityFieldCtx
        ctxt = Is [ETerm (TApp (TCon (Succ Zero)) (TTm (ECast (EMatch Matchable) (CoTrans (CoRefl TMatchability) (CoRefl TMatchability)))))]
        conUses = TSUEq (TSUEqR (TSUField (Is MMany) MOMany (TUOVar ctxt (Is Zero) EHere) (TSUNil ctxt)))
        indexedKind = KApp (KCon (LThere LHere)) (KTm (TyCast TyMatch (CVar (EThere EHere)) (liftedResult KMatchability)) (liftedResult KMatchability) Refl) TRKType
        fieldKind = kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultMany indexedKind KMatchability
        chosen =
            TyCoLam
                (WRKBind wfKType)
                (WRKBind wfKType)
                KMatchability
                KMatchability
                (KCoArrR KMultiplicity KMultiplicity fieldKind)
                (TyCoLamR KMultiplicity KMultiplicity fieldKind (TyLam KMultMany icrLifted indexedKind TyMatch (FreshTyFlag Zero TMatchability Refl) (liftedResult KMatchability)))
        chosenUse =
            TUOCoLam
                (Is (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))))
                (Is (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))))
                ( TUOCoLamR
                    ( TUOLam
                        (Is MMany)
                        MOMany
                        (Is (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))
                        (TUOMatch (Is [ETerm (TApp (TCon (Succ Zero)) (TTm (ECast (EMatch Matchable) (CoVar (Succ Zero))))), ECoerR TMultiplicity TMultiplicity, ECoer TMatchability TMatchability, ETerm (TApp (TCon (Succ Zero)) (TTm (ECast (EMatch Matchable) (CoTrans (CoRefl TMatchability) (CoRefl TMatchability)))))]))
                        subUsageZeroMany
                    )
                    SUZero
                )
                SUZero
        armTypes = AltsCons SlotMultsNil TyMatch (AltsCons slots chosen AltsNil)
        armUses = TAUCons SlotMultsNil (TUOMatch ctxt) (TAUOne slots chosenUse)
     in case checkTypedUsage
            [ MkDecl [] [MkCon [], MkCon [SEq (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (MkEqn TMatchability TMatchability), SEqR (MkEqn TMultiplicity TMultiplicity), SField TMultMany (TApp (TCon (Succ Zero)) (TTm (ECast (EMatch Matchable) (CoVar Zero))))]]
            , MkDecl [KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMatchability] [MkCon []]
            ]
            [ETerm (TApp (TCon (Succ Zero)) (TTm (ECast (EMatch Matchable) (CoTrans (CoRefl TMatchability) (CoRefl TMatchability)))))]
            ( ECase
                TMultOne
                (ECon Zero (Succ Zero) [] [TagCo, TagCo, TagTm] [] [RANom (CoTrans (CoRefl TMatchability) (CoRefl TMatchability)), RARep (RCoSym (RCoRefl TMultiplicity))] [EVar Zero])
                TMatchability
                [EMatch Unmatchable, ECoLam TMatchability TMatchability (ECoLamR TMultiplicity TMultiplicity (ELam ModeP TMultMany (TApp (TCon (Succ Zero)) (TTm (ECast (EMatch Matchable) (CoVar (Succ Zero))))) (EMatch Matchable)))]
            )
            (TyCase KMultOne (TyCon declaration (LThere LHere) KArgsNil conFields) declaration KArgsNil (liftedResult KMatchability) armTypes) of
            Just (CheckedTypedUsage [UMult MMany] (TUOCase (Is MOne) MOOne _ _ _)) ->
                case preserveNeedCaseSlots
                    [ MkDecl [] [MkCon [], MkCon [SEq (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (MkEqn TMatchability TMatchability), SEqR (MkEqn TMultiplicity TMultiplicity), SField TMultMany (TApp (TCon (Succ Zero)) (TTm (ECast (EMatch Matchable) (CoVar Zero))))]]
                    , MkDecl [KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMatchability] [MkCon []]
                    ]
                    MOne
                    TMultOne
                    []
                    [SEq (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (MkEqn TMatchability TMatchability), SEqR (MkEqn TMultiplicity TMultiplicity), SField TMultMany (TApp (TCon (Succ Zero)) (TTm (ECast (EMatch Matchable) (CoVar Zero))))]
                    []
                    [RANom (CoTrans (CoRefl TMatchability) (CoRefl TMatchability)), RARep (RCoSym (RCoRefl TMultiplicity))]
                    [EVar Zero]
                    (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))
                    TMatchability
                    [EMatch Unmatchable, ECoLam TMatchability TMatchability (ECoLamR TMultiplicity TMultiplicity (ELam ModeP TMultMany (TApp (TCon (Succ Zero)) (TTm (ECast (EMatch Matchable) (CoVar (Succ Zero))))) (EMatch Matchable)))]
                    MOOne
                    declaration
                    KArgsNil
                    (LThere LHere)
                    (LThere LHere)
                    (ReadyErased EraseCo (ReadyErased EraseCo (ReadyLazy LazyTm ReadyEnd)))
                    conFields
                    conUses
                    armTypes
                    armUses of
                    LiveNeedStep
                        (TyApp (TyCoAppR (TyCoApp _ (CTrans (CRefl _) (CRefl _))) (RCSym (RCRefl _))) (TyVar EHere))
                        (TUOApp _ MOMany (TUOCoAppR (TUOCoApp _)) (TUOVar _ (Is Zero) EHere))
                        (SCCons (UMult MMany) (UMult MMany) _ SCNil)
                        (NCase (ReadyErased EraseCo (ReadyErased EraseCo (ReadyLazy LazyTm ReadyEnd))) (LThere LHere)) -> True
                    _ -> False
            _ -> False

-- | A lazy lifted field can precede a strict primitive field.
testNeedCasePrimitiveField :: Bool
testNeedCasePrimitiveField =
    let declaration = LookupAlg LHere AlgInd :: LookupAlg [MkDecl [] [MkCon [], MkCon [SField TMultOne TMatchability, SPrimField PInt]]] Zero [] [MkCon [], MkCon [SField TMultOne TMatchability, SPrimField PInt]]
        slotGrades = SlotMultsField MPOneL (SlotMultsPrim SlotMultsNil)
        conFields :: SlotsOk [MkDecl [] [MkCon [], MkCon [SField TMultOne TMatchability, SPrimField PInt]]] [ETerm TMatchability] [SField TMultOne TMatchability, SPrimField PInt] [] [] [EVar Zero, ELit (LInt (Nonnegative (B1 BZero)))] []
        conFields = SlotsField KMatchability (TyVar EHere) (SlotsPrim TyLit SlotsNil)
        ctxt = Is [ETerm TMatchability]
        conUses = TSUField (Is MOne) MOOne (TUOVar ctxt (Is Zero) EHere) (TSUPrim (TUOLit ctxt) (TSUNil ctxt))
        thunkKind = KArr (KTm TyMatch (liftedResult KMatchability) Refl) KMultMany (KRepBoxed KLevVal) KRepScalar KMatchability KPrim
        chosen =
            TyLam
                KMultOne
                icrLifted
                KMatchability
                (TyLam KMultMany icrLifted thunkKind (TyVar (EThere EHere)) (FreshTyFlag Zero TMatchability Refl) (liftedResult KMatchability))
                (FreshTyFlag Zero (TArr ModeP unmatchableTy TMultMany (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TArr ModeP unmatchableTy TMultMany (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepScalar SIntRep)) TMatchability (TPrim PInt)) TMatchability) Refl)
                (liftedResult (kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultMany thunkKind KMatchability))
        bodyG = Is [ETerm (TArr ModeP unmatchableTy TMultMany (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepScalar SIntRep)) TMatchability (TPrim PInt)), ETerm TMatchability, ETerm TMatchability]
        chosenUse = TUOLam (Is MOne) MOOne (Is (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TUOLam (Is MMany) MOMany (Is (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TUOVar bodyG (Is (Succ Zero)) (EThere EHere)) subUsageZeroMany) (SUMult SMRefl)
        armTypes = AltsCons SlotMultsNil TyMatch (AltsCons slotGrades chosen AltsNil)
        armUses = TAUCons SlotMultsNil (TUOMatch ctxt) (TAUOne slotGrades chosenUse)
     in case checkTypedUsage
            [MkDecl [] [MkCon [], MkCon [SField TMultOne TMatchability, SPrimField PInt]]]
            [ETerm TMatchability]
            ( ECase
                TMultOne
                (ECon Zero (Succ Zero) [] [TagTm, TagPrim] [] [] [EVar Zero, ELit (LInt (Nonnegative (B1 BZero)))])
                TMatchability
                [EMatch Unmatchable, ELam ModeP TMultOne TMatchability (ELam ModeP TMultMany (TArr ModeP unmatchableTy TMultMany (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepScalar SIntRep)) TMatchability (TPrim PInt)) (EVar (Succ Zero)))]
            )
            (TyCase KMultOne (TyCon declaration (LThere LHere) KArgsNil conFields) declaration KArgsNil (liftedResult KMatchability) armTypes) of
            Just (CheckedTypedUsage [UMult MOne] (TUOCase (Is MOne) MOOne _ _ _)) ->
                case preserveNeedCaseSlots
                    [MkDecl [] [MkCon [], MkCon [SField TMultOne TMatchability, SPrimField PInt]]]
                    MOne
                    TMultOne
                    []
                    [SField TMultOne TMatchability, SPrimField PInt]
                    []
                    []
                    [EVar Zero, ELit (LInt (Nonnegative (B1 BZero)))]
                    (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))
                    TMatchability
                    [EMatch Unmatchable, ELam ModeP TMultOne TMatchability (ELam ModeP TMultMany (TArr ModeP unmatchableTy TMultMany (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepScalar SIntRep)) TMatchability (TPrim PInt)) (EVar (Succ Zero)))]
                    MOOne
                    declaration
                    KArgsNil
                    (LThere LHere)
                    (LThere LHere)
                    (ReadyLazy LazyTm (ReadyPrim ReadyEnd))
                    conFields
                    conUses
                    armTypes
                    armUses of
                    LiveNeedStep
                        (TyApp (TyApp _ (TyVar EHere)) (TyLam _ _ _ TyLit _ _))
                        (TUOApp _ MOMany (TUOApp _ MOOne _ (TUOVar _ (Is Zero) EHere)) (TUOLam _ MOMany _ (TUOLit _) _))
                        (SCCons (UMult MOne) (UMult MOne) _ SCNil)
                        (NCase (ReadyLazy LazyTm (ReadyPrim ReadyEnd)) (LThere LHere)) -> True
                    _ -> False
            _ -> False

-- | An unreduced strict payload steps before the case can select an arm.
testNeedCasePrimitiveDemand :: Bool
testNeedCasePrimitiveDemand =
    case stepOfIn
        [MkDecl [] [MkCon [], MkCon [SField TMultOne TMatchability, SPrimField PInt]]]
        NoRoles
        [ETerm TMatchability]
        ( ECase
            TMultOne
            ( ECon
                Zero
                (Succ Zero)
                []
                [TagTm, TagPrim]
                []
                []
                [EVar Zero, EIntAdd Int64Bits (ELit (LInt (Nonnegative BZero))) (ELit (LInt (Nonnegative (B1 BZero))))]
            )
            TMatchability
            [EMatch Unmatchable, ELam ModeP TMultOne TMatchability (ELam ModeP TMultMany (TArr ModeP unmatchableTy TMultMany (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepScalar SIntRep)) TMatchability (TPrim PInt)) (EVar (Succ Zero)))]
        ) of
        Just (Stepped _ (SCaseScrut (SConField (FieldPastLazy LazyTm (FieldHere (FieldReduces SIntAddValues)))))) -> True
        _ -> False

-- | The lifted tail depends on the matchability variable at slot one.
type LivePrimCtx = [ETerm (TApp (TCon (Succ Zero)) (TVar Zero)), ETerm TMatchability, ETerm (TPrim PInt)]

-- | A primitive step leaves the later dependent field at its original index.
testNeedConField :: Bool
testNeedConField =
    case Is [SEx (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))), SPrimField PInt, SField TMultOne TMatchability, SPrimField PInt, SField TMultMany (TApp (TCon (Succ Zero)) (TVar Zero))] of
        Is slots ->
            case Is [MkDecl [] [MkCon [], MkCon slots], MkDecl [KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMatchability] [MkCon []]] of
                Is sig ->
                    let ctxt :: Is LivePrimCtx
                        ctxt = Is [ETerm (TApp (TCon (Succ Zero)) (TVar Zero)), ETerm TMatchability, ETerm (TPrim PInt)]
                        declaration = LookupAlg LHere AlgInd
                        selection = LThere LHere
                        lazyTerm = TyVar (EThere EHere)
                        depTerm = TyVar EHere
                        intVar = TyVar (EThere (EThere EHere))
                        primType = TyCaseMatch TyMatch (primitiveResult PInt) intVar intVar
                        sourceType = TyCon declaration selection KArgsNil (SlotsEx KMultiplicity (SlotsPrim TyLit (SlotsField KMatchability lazyTerm (SlotsPrim primType (SlotsField (KApp (KCon (LThere LHere)) (KVarO (EThere EHere) (liftedResult KMatchability)) TRKType) depTerm SlotsNil)))))
                        tailType = SlotsField (KApp (KCon (LThere LHere)) (KVarO (EThere EHere) (liftedResult KMatchability)) TRKType) depTerm SlotsNil
                        tailUse = TSUField (Is MMany) MOMany (TUOVar ctxt (Is Zero) EHere) (TSUNil ctxt)
                        lazyUse = TUOVar ctxt (Is (Succ Zero)) (EThere EHere)
                        primStep ::
                            LiveNeedStep
                                sig
                                LivePrimCtx
                                (ECaseMatch (EMatch Matchable) (TPrim PInt) (EVar (Succ (Succ Zero))) (EVar (Succ (Succ Zero))))
                                (EVar (Succ (Succ Zero)))
                                (TPrim PInt)
                                [UZero, UZero, UMult MOne]
                        primStep =
                            LiveNeedStep
                                intVar
                                (TUOVar ctxt (Is (Succ (Succ Zero))) (EThere (EThere EHere)))
                                (subCtxRefl [UZero, UZero, UMult MOne])
                                (NCase ReadyEnd LHere)
                        fields =
                            NeedPastEx
                                KMultiplicity
                                (NeedPastPrim @(LInt (Nonnegative BZero)) ctxt (NeedPastField (Is MOne) MOOne KMatchability lazyTerm lazyUse (NeedPrimHere primStep tailType tailUse)))
                     in case Is
                            ( ECon
                                Zero
                                (Succ Zero)
                                []
                                [TagTy, TagPrim, TagTm, TagPrim, TagTm]
                                [TMultiplicity]
                                []
                                [ ELit (LInt (Nonnegative BZero))
                                , EVar (Succ Zero)
                                , ECaseMatch (EMatch Matchable) (TPrim PInt) (EVar (Succ (Succ Zero))) (EVar (Succ (Succ Zero)))
                                , EVar Zero
                                ]
                            ) of
                            Is source -> case ctxt of
                                Is g -> case checkTypedUsage sig g source sourceType of
                                    Just (CheckedTypedUsage [UMult MMany, UMult MOne, UMult MMany] (TUOCon _ (LThere LHere) _)) ->
                                        case stepOfIn sig NoRoles g source of
                                            Just
                                                ( Stepped
                                                        (ECon Zero (Succ Zero) [] [TagTy, TagPrim, TagTm, TagPrim, TagTm] [TMultiplicity] [] [ELit (LInt (Nonnegative BZero)), EVar (Succ Zero), EVar (Succ (Succ Zero)), EVar Zero])
                                                        (SConField (FieldPastErased EraseTy (FieldPastPrim (FieldPastLazy LazyTm (FieldHere (FieldReduces SCaseMatchM))))))
                                                    ) ->
                                                    case preserveNeedConField slots declaration selection KArgsNil fields of
                                                        LiveNeedStep
                                                            (TyCon _ (LThere LHere) _ (SlotsEx _ (SlotsPrim TyLit (SlotsField _ (TyVar (EThere EHere)) (SlotsPrim (TyVar (EThere (EThere EHere))) (SlotsField _ (TyVar EHere) SlotsNil))))))
                                                            (TUOCon _ _ (TSUEx (TSUPrim _ (TSUField (Is MOne) MOOne _ (TSUPrim _ (TSUField (Is MMany) MOMany _ (TSUNil _)))))))
                                                            (SCCons (UMult MMany) (UMult MMany) _ (SCCons (UMult MOne) (UMult MOne) _ (SCCons (UMult MMany) (UMult MMany) _ SCNil)))
                                                            (NConField (FieldPastErased EraseTy (FieldPastPrim (FieldPastLazy LazyTm (FieldHere (NCase ReadyEnd LHere)))))) -> True
                                                        _ -> False
                                            _ -> False
                                    _ -> False

-- | An earlier unready primitive steps before the next pending primitive.
testNeedConFieldOrder :: Bool
testNeedConFieldOrder =
    case stepOfIn
        [MkDecl [] [MkCon [SPrimField PInt, SPrimField PInt]]]
        NoRoles
        []
        ( ECon
            Zero
            Zero
            []
            [TagPrim, TagPrim]
            []
            []
            [ ECaseMatch (EMatch Unmatchable) (TPrim PInt) (ELit (LInt (Nonnegative BZero))) (ELit (LInt (Nonnegative (B1 BZero))))
            , EIntAdd Int64Bits (ELit (LInt (Nonnegative BZero))) (ELit (LInt (Nonnegative (B1 BZero))))
            ]
        ) of
        Just
            ( Stepped
                    (ECon Zero Zero [] [TagPrim, TagPrim] [] [] [ELit (LInt (Nonnegative (B1 BZero))), EIntAdd Int64Bits _ _])
                    (SConField (FieldHere (FieldReduces SCaseMatchU)))
                ) -> True
        _ -> False

-- | A strict-size slot supplies an erased premise before the lifted field.
testNeedCaseSizeOrder :: Bool
testNeedCaseSizeOrder =
    let declaration = LookupAlg LHere AlgInd :: LookupAlg [MkDecl [] [MkCon [], MkCon [SSizeOrd SizeLt SortSize TSize0 (TSizeUp TSize0), SField TMultOne TMatchability]]] Zero [] [MkCon [], MkCon [SSizeOrd SizeLt SortSize TSize0 (TSizeUp TSize0), SField TMultOne TMatchability]]
        grades = SlotMultsSizeOrd (SlotMultsField MPOneL SlotMultsNil)
        conFields :: SlotsOk [MkDecl [] [MkCon [], MkCon [SSizeOrd SizeLt SortSize TSize0 (TSizeUp TSize0), SField TMultOne TMatchability]]] [ETerm TMatchability] [SSizeOrd SizeLt SortSize TSize0 (TSizeUp TSize0), SField TMultOne TMatchability] [] [RASizeOrd (SOrdUpLt TSize0)] [EVar Zero] []
        conFields = SlotsSizeOrd (SO_UpLt KSize0) (SlotsField KMatchability (TyVar EHere) SlotsNil)
        ctxt = Is [ETerm TMatchability]
        conUses = TSUSizeOrd (TSUField (Is MOne) MOOne (TUOVar ctxt (Is Zero) EHere) (TSUNil ctxt))
        chosen =
            TySizeOrdLam
                ISOPLt
                (KSizeLt KSize0 (KSizeUp KSize0))
                (Is (TArr ModeP unmatchableTy TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability))
                (kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultOne KMatchability KMatchability)
                (TyLam KMultOne icrLifted KMatchability (TyVar EHere) (FreshTyFlag Zero TMatchability Refl) (liftedResult KMatchability))
        bodyG = Is [ETerm TMatchability, ESizeOrd (TSizeLt SortSize TSize0 (TSizeUp TSize0)), ETerm TMatchability]
        chosenUse = TUOSizeOrdLam (TUOLam (Is MOne) MOOne (Is (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TUOVar bodyG (Is Zero) EHere) (SUMult SMRefl)) SUZero
        armTypes = AltsCons SlotMultsNil TyMatch (AltsCons grades chosen AltsNil)
        armUses = TAUCons SlotMultsNil (TUOMatch ctxt) (TAUOne grades chosenUse)
     in case checkTypedUsage
            [MkDecl [] [MkCon [], MkCon [SSizeOrd SizeLt SortSize TSize0 (TSizeUp TSize0), SField TMultOne TMatchability]]]
            [ETerm TMatchability]
            ( ECase
                TMultOne
                (ECon Zero (Succ Zero) [] [TagCo, TagTm] [] [RASizeOrd (SOrdUpLt TSize0)] [EVar Zero])
                TMatchability
                [EMatch Unmatchable, ESizeOrdLam (TSizeLt SortSize TSize0 (TSizeUp TSize0)) (ELam ModeP TMultOne TMatchability (EVar Zero))]
            )
            (TyCase KMultOne (TyCon declaration (LThere LHere) KArgsNil conFields) declaration KArgsNil (liftedResult KMatchability) armTypes) of
            Just (CheckedTypedUsage [UMult MOne] (TUOCase (Is MOne) MOOne _ _ _)) ->
                case preserveNeedCaseSlots
                    [MkDecl [] [MkCon [], MkCon [SSizeOrd SizeLt SortSize TSize0 (TSizeUp TSize0), SField TMultOne TMatchability]]]
                    MOne
                    TMultOne
                    []
                    [SSizeOrd SizeLt SortSize TSize0 (TSizeUp TSize0), SField TMultOne TMatchability]
                    []
                    [RASizeOrd (SOrdUpLt TSize0)]
                    [EVar Zero]
                    (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))
                    TMatchability
                    [EMatch Unmatchable, ESizeOrdLam (TSizeLt SortSize TSize0 (TSizeUp TSize0)) (ELam ModeP TMultOne TMatchability (EVar Zero))]
                    MOOne
                    declaration
                    KArgsNil
                    (LThere LHere)
                    (LThere LHere)
                    (ReadyErased EraseCo (ReadyLazy LazyTm ReadyEnd))
                    conFields
                    conUses
                    armTypes
                    armUses of
                    LiveNeedStep
                        (TyApp (TySizeOrdApp _ (SO_UpLt KSize0)) (TyVar EHere))
                        (TUOApp _ MOOne (TUOSizeOrdApp (TUOSizeOrdLam _ SUZero)) (TUOVar _ (Is Zero) EHere))
                        (SCCons (UMult MOne) (UMult MOne) _ SCNil)
                        (NCase (ReadyErased EraseCo (ReadyLazy LazyTm ReadyEnd)) (LThere LHere)) -> True
                    _ -> False
            _ -> False

-- | The term checker and usage checker accept the same size-order case.
testNeedCaseSizeOrderChecked :: Bool
testNeedCaseSizeOrderChecked =
    case checkClosed
        [MkDecl [] [MkCon [], MkCon [SSizeOrd SizeLt SortSize TSize0 (TSizeUp TSize0), SField TMultOne TMatchability]]]
        ( ELam
            ModeP
            TMultOne
            TMatchability
            ( ECase
                TMultOne
                (ECon Zero (Succ Zero) [] [TagCo, TagTm] [] [RASizeOrd (SOrdUpLt TSize0)] [EVar Zero])
                TMatchability
                [EMatch Unmatchable, ESizeOrdLam (TSizeLt SortSize TSize0 (TSizeUp TSize0)) (ELam ModeP TMultOne TMatchability (EVar Zero))]
            )
        ) of
        Just (Checked _ _ typing) ->
            case checkTypedUsageClosed
                [MkDecl [] [MkCon [], MkCon [SSizeOrd SizeLt SortSize TSize0 (TSizeUp TSize0), SField TMultOne TMatchability]]]
                ( ELam
                    ModeP
                    TMultOne
                    TMatchability
                    ( ECase
                        TMultOne
                        (ECon Zero (Succ Zero) [] [TagCo, TagTm] [] [RASizeOrd (SOrdUpLt TSize0)] [EVar Zero])
                        TMatchability
                        [EMatch Unmatchable, ESizeOrdLam (TSizeLt SortSize TSize0 (TSizeUp TSize0)) (ELam ModeP TMultOne TMatchability (EVar Zero))]
                    )
                )
                typing of
                Just (TUOLam _ MOOne _ (TUOCase (Is MOne) MOOne _ _ _) _) -> True
                _ -> False
        Nothing -> False

-- | Phase 1 kernel signature with Bool (0), Nat (1), LPair (2), Ur (3), Tag (4), LTrans (5).
phase1Sig :: Sig
phase1Sig =
    [ MkDecl [] [MkCon [], MkCon []]
    , MkDecl [] [MkCon [], MkCon [SField TMultOne (TCon (Succ Zero))]]
    , MkDecl [] [MkCon [SField TMultOne (TCon (Succ Zero)), SField TMultOne (TCon (Succ Zero))]]
    , MkDecl [] [MkCon [SField TMultMany (TCon (Succ Zero))]]
    , MkDecl [KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TCon (Succ Zero))] [MkCon []]
    , MkNewDecl [] (TArr ModeP unmatchableTy TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TCon (Succ Zero)) (TCon (Succ Zero)))
    ]

-- | Phase 1 bridge, ESubMult, CoSelMult/CoSelMultR, and LetIndexOk checks.
testPhase1KernelAndBridge :: Bool
testPhase1KernelAndBridge =
    let natT = TCon (Succ Zero)
        pairT = TCon (Succ (Succ Zero))
        urT = TCon (Succ (Succ (Succ Zero)))
        tagT i = TApp (TCon (Succ (Succ (Succ (Succ Zero))))) i
        ltransT = TCon (Succ (Succ (Succ (Succ (Succ Zero)))))
        zE = ECon (Succ Zero) Zero [] [] [] [] []
        mkPair a b = ECon (Succ (Succ Zero)) Zero [] [TagTm, TagTm] [] [] [a, b]
        -- 1. tyToMult . multToTy == Just
        rtOk = case tyToMultMultToTy (MMul MOne (MVar Zero)) of
            Refl -> tyToMult (multToTy MMany) == Just MMany
        -- 2. checkLinearClosed accepts linear swap, Ur dup, linear ESubMult weakening, and LTrans newtype
        swapE = ELam ModeP TMultOne pairT (ECase TMultOne (EVar Zero) pairT [ELam ModeP TMultOne natT (ELam ModeP TMultOne natT (mkPair (EVar Zero) (EVar (Succ Zero))))])
        urDupE = ELam ModeP TMultOne urT (ECase TMultOne (EVar Zero) pairT [ELam ModeP TMultMany natT (mkPair (EVar Zero) (EVar Zero))])
        badDupE = ELam ModeP TMultOne natT (mkPair (EVar Zero) (EVar Zero))
        badDropE = ELam ModeP TMultOne natT zE
        linIdE = ELam ModeP TMultOne natT (EVar Zero)
        weakenE = ESubMult linIdE (SMCoOne ModeP unmatchableTy TMultMany natT natT)
        ltransWrapE = ECastR linIdE (RCoSym (RCoNew (Succ (Succ (Succ (Succ (Succ Zero))))) []))
        hasJust :: Maybe a -> Bool
        hasJust (Just _) = True
        hasJust Nothing = False
        hasNothing :: Maybe a -> Bool
        hasNothing Nothing = True
        hasNothing (Just _) = False
        swapT = TArr ModeP unmatchableTy TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) pairT pairT
        urDupT = TArr ModeP unmatchableTy TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) urT pairT
        weakenT = TArr ModeP unmatchableTy TMultMany (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) natT natT
        badDupT = TArr ModeP unmatchableTy TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) natT pairT
        badDropT = TArr ModeP unmatchableTy TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) natT natT
        fuel = Succ (Succ (Succ (Succ Zero)))
        bridgePosOk =
            hasJust (checkClosed phase1Sig swapE)
                && hasJust (checkLinearClosed fuel phase1Sig swapE swapT)
                && hasJust (checkClosed phase1Sig urDupE)
                && hasJust (checkLinearClosed fuel phase1Sig urDupE urDupT)
                && hasJust (checkClosed phase1Sig weakenE)
                && eraseTerm weakenE == eraseTerm linIdE
                && hasJust (checkLinearClosed fuel phase1Sig weakenE weakenT)
                && hasJust (checkClosed phase1Sig ltransWrapE)
                && hasJust (checkLinearClosed fuel phase1Sig ltransWrapE ltransT)
        bridgeNegOk =
            hasJust (checkClosed phase1Sig badDupE)
                && hasNothing (checkLinearClosed fuel phase1Sig badDupE badDupT)
                && hasJust (checkClosed phase1Sig badDropE)
                && hasNothing (checkLinearClosed fuel phase1Sig badDropE badDropT)
        -- 3. CORE.md 3.1/3.2 LetIndexOk in TyLet: MOne let-bound TermVarTy rejected; MMany accepted; unused MOne accepted
        letIdxTagE = EApp (ELam ModeP TMultMany (tagT (TVar Zero)) zE) (ECon (Succ (Succ (Succ (Succ Zero)))) Zero [TVar Zero] [] [] [] [])
        letIdxBad = ELet TMultOne natT zE letIdxTagE
        letIdxMany = ELet TMultMany natT zE letIdxTagE
        letIdxUnused = ELet TMultOne natT zE (EVar Zero)
        letIdxOk =
            hasNothing (checkClosed phase1Sig letIdxBad)
                && hasJust (checkClosed phase1Sig letIdxMany)
                && hasJust (checkClosed phase1Sig letIdxUnused)
        -- 4. CoSelMult and CoSelMultR accept valid arrow equalities and reject non-arrow equalities
        arr1 = TArr ModeP unmatchableTy TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) natT natT
        selNomOk =
            hasJust
                ( checkClosed
                    phase1Sig
                    ( ECoLam
                        arr1
                        arr1
                        (ELam ModeP TMultMany (TCoArr (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) TMultOne TMultOne natT) (ECast (EVar Zero) (CoCoArr (CoSelMult (CoVar (Succ Zero))) (CoRefl TMultOne) (CoRefl natT))))
                    )
                )
        selRepOk =
            hasJust
                ( checkClosed
                    phase1Sig
                    ( ECoLamR
                        arr1
                        arr1
                        (ELam ModeP TMultMany (TCoArr (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) TMultOne TMultOne natT) (ECast (EVar Zero) (CoCoArr (CoSelMultR (RCoVar (Succ Zero))) (CoRefl TMultOne) (CoRefl natT))))
                    )
                )
        selBadRejected =
            hasNothing
                ( checkClosed
                    phase1Sig
                    ( ECoLam
                        natT
                        natT
                        (ELam ModeP TMultMany (TCoArr (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) TMultOne TMultOne natT) (ECast (EVar Zero) (CoCoArr (CoSelMult (CoVar (Succ Zero))) (CoRefl TMultOne) (CoRefl natT))))
                    )
                )
     in rtOk && bridgePosOk && bridgeNegOk && letIdxOk && selNomOk && selRepOk && selBadRejected

-- | Phase 2b polymorphic TypedUsageOk checks over HasType (polymorphic LPair, ESubMult, and rejecting dup/drop).
testTypedUsage :: Bool
testTypedUsage =
    let natT = TCon (Succ Zero)
        urT = TCon (Succ (Succ (Succ Zero)))
        dPoly = Succ (Succ (Succ (Succ (Succ (Succ Zero)))))
        -- Append polymorphic PolyPair :: Type -> Type -> Type with two %1 fields (slot 2 shifts past slot 1)
        polyPairDecl = MkDecl [(KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))), (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))] [MkCon [SField TMultOne (TVar (Succ Zero)), SField TMultOne (TVar (Succ Zero))]]
        sig = phase1Sig ++ [polyPairDecl]
        polyPairUrT = TApp (TApp (TCon dPoly) urT) urT
        mkUrE x = ECon (Succ (Succ (Succ Zero))) Zero [] [TagTm] [] [] [x]
        mkPolyPairUr a b = ECon dPoly Zero [urT, urT] [TagTm, TagTm] [] [] [a, b]
        dupPolyUrE =
            ELam
                ModeP
                TMultOne
                urT
                ( ECase
                    TMultOne
                    (EVar Zero)
                    polyPairUrT
                    [ELam ModeP TMultMany natT (mkPolyPairUr (mkUrE (EVar Zero)) (mkUrE (EVar Zero)))]
                )
        badDupPolyE = ELam ModeP TMultOne urT (mkPolyPairUr (EVar Zero) (EVar Zero))
        zE = ECon (Succ Zero) Zero [] [] [] [] []
        badDropE = ELam ModeP TMultOne natT zE
        weakenE = ESubMult (ELam ModeP TMultOne natT (EVar Zero)) (SMCoOne ModeP unmatchableTy TMultMany natT natT)
        acceptsLinear :: foreach (e :: Expr) -> Bool
        acceptsLinear e = case checkClosed sig e of
            Just (Checked _ _ d) -> case checkTypedUsageClosed sig e d of
                Just u -> u `seq` True
                Nothing -> False
            Nothing -> False
        rejectsLinearPreservingType :: foreach (e :: Expr) -> Bool
        rejectsLinearPreservingType e = case checkClosed sig e of
            Just (Checked _ _ d) -> case checkTypedUsageClosed sig e d of
                Just _ -> False
                Nothing -> True
            Nothing -> False
     in acceptsLinear dupPolyUrE
            && acceptsLinear weakenE
            && rejectsLinearPreservingType badDupPolyE
            && rejectsLinearPreservingType badDropE
  where
    (++) :: List a -> List a -> List a
    [] ++ ys = ys
    (x : xs) ++ ys = x : (xs ++ ys)

-- | Level-aware weakening preserves outer multiplicity levels and shifts escaping ones.
testWeakenMultTreeLevels :: Bool
testWeakenMultTreeLevels =
    let conOk :: Bool
        conOk =
            case (Is [MkDecl [KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity] [MkCon [SField (TVar Zero) TMatchability]]], Is [EType (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity), ETerm TMatchability]) of
                (Is sig, Is g) ->
                    case Is (ECon Zero Zero [TVar Zero] [TagTm] [] [] [EVar (Succ Zero)]) of
                        Is e ->
                            let decl :: LookupAlg [MkDecl [KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity] [MkCon [SField (TVar Zero) TMatchability]]] Zero [KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity] [MkCon [SField (TVar Zero) TMatchability]]
                                decl = LookupAlg LHere AlgInd
                                typing = TyCon decl LHere (KArgsCons (KVarT EHere (WKHeadVal (liftedResult KMultiplicity))) KArgsNil) (SlotsField KMatchability (TyVar (EThere EHere)) SlotsNil)
                             in case checkMultAppTree sig g e typing of
                                    Just (CheckedMultAppTree [UZero, UMult (MVar (Succ Zero))] tree) ->
                                        let wk0Ok = case weakenMultAppTreeZero sig (ETerm TMatchability) g e tree of
                                                Just (MultAppCon _ _ (MultSlotsField _ _ _ _ (MultSlotsNil _))) -> True
                                                _ -> False
                                            wk1ShiftReject = isNothing (weakenMultAppTreeOne sig (ETerm TMatchability) (EType (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity)) [ETerm TMatchability] e tree)
                                         in wk0Ok && wk1ShiftReject
                                    _ -> False
        wk1OuterOk :: Bool
        wk1OuterOk =
            case (Is [MkDecl [KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity] [MkCon [SField (TVar Zero) TMatchability]]], Is [ETerm TMatchability, EType (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity), ETerm TMatchability]) of
                (Is sig, Is g) ->
                    case Is (ECon Zero Zero [TVar (Succ Zero)] [TagTm] [] [] [EVar Zero]) of
                        Is e ->
                            let decl :: LookupAlg [MkDecl [KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity] [MkCon [SField (TVar Zero) TMatchability]]] Zero [KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity] [MkCon [SField (TVar Zero) TMatchability]]
                                decl = LookupAlg LHere AlgInd
                                typing = TyCon decl LHere (KArgsCons (KVarT (EThere EHere) (WKHeadVal (liftedResult KMultiplicity))) KArgsNil) (SlotsField KMatchability (TyVar EHere) SlotsNil)
                             in case checkMultAppTree sig g e typing of
                                    Just (CheckedMultAppTree [UMult (MVar (Succ Zero)), UZero, UZero] tree) ->
                                        case weakenMultAppTreeOne sig (ETerm TMatchability) (ETerm TMatchability) [EType (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity), ETerm TMatchability] e tree of
                                            Just (MultAppCon _ _ (MultSlotsField _ _ _ _ (MultSlotsNil _))) -> True
                                            _ -> False
                                    _ -> False
        shiftControlOk :: Bool
        shiftControlOk =
            let belowCut = [UMult (MVar Zero)]
                aboveCut = [UMult (MVar (Succ Zero))]
                mixed = [UMult (MVar Zero), UMult (MVar (Succ Zero))]
             in isJust (checkShiftUsageCtxId (Succ Zero) belowCut)
                    && isNothing (checkShiftUsageCtxId (Succ Zero) aboveCut)
                    && case shiftUsageCtx (Succ Zero) mixed of
                        [UMult (MVar Zero), UMult (MVar (Succ (Succ Zero)))] -> True
                        _ -> False
     in conOk && wk1OuterOk && shiftControlOk

-- | Application and let lifts work on constructor arguments and case bodies outside LambdaUsage.
testNeedLiftAppAndLetTrees :: Bool
testNeedLiftAppAndLetTrees =
    let ordAppOk :: Bool
        ordAppOk =
            case (Is [MkDecl [] [MkCon [SField TMultOne TMatchability]]], Is [ETerm (TArr ModeP (TTm (EMatch Unmatchable)) TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TCon Zero) TMatchability), ETerm TMatchability], Is (ECon Zero Zero [] [TagTm] [] [] [EVar (Succ Zero)])) of
                (Is sig, Is g, Is arg) ->
                    let decl :: LookupAlg [MkDecl [] [MkCon [SField TMultOne TMatchability]]] Zero [] [MkCon [SField TMultOne TMatchability]]
                        decl = LookupAlg LHere AlgInd
                        argTy = TyCon decl LHere KArgsNil (SlotsField KMatchability (TyVar (EThere EHere)) SlotsNil)
                        live =
                            mkLiveLet
                                (TArr ModeP (TTm (EMatch Unmatchable)) TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TCon Zero) TMatchability)
                                KMultOne
                                (kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultOne (KCon LHere) KMatchability)
                                (TyVar EHere)
                                (TyVar EHere)
                                (freshShiftedTy Zero (TArr ModeP (TTm (EMatch Unmatchable)) TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TCon Zero) TMatchability))
                                (LetIndexFresh TUVar)
                                (Is MOne)
                                MOOne
                                (TUOVar (Is g) (Is Zero) EHere)
                                (TUOVar (Is (ETerm (TArr ModeP (TTm (EMatch Unmatchable)) TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TCon Zero) TMatchability) : g)) (Is Zero) EHere)
                                (SUMult SMRefl)
                     in case checkMultAppTree sig g arg argTy of
                            Just (CheckedMultAppTree [UZero, UMult MOne] argTree) ->
                                case preserveNeedLiftAppTree sig g (TArr ModeP (TTm (EMatch Unmatchable)) TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TCon Zero) TMatchability) arg TMatchability MOne MOOne argTy argTree live of
                                    Just
                                        ( LiveNeedStep
                                                (TyLet KMultOne _ _ (TyApp _ (TyCon _ LHere KArgsNil _)) _ _)
                                                (TUOLet (Is MOne) MOOne _ (TUOApp (Is MOne) MOOne _ (TUOCon _ LHere _)) _ _)
                                                (SCCons (UMult MOne) (UMult MOne) _ (SCCons (UMult MOne) (UMult MOne) _ SCNil))
                                                NLiftApp
                                            ) -> True
                                    _ -> False
                            _ -> False
        retAppOk :: Bool
        retAppOk =
            case (Is [MkDecl [] [MkCon [SField TMultOne TMatchability]]], Is [ETerm (TPi ModeP Required TMultOne (TCon Zero) (TCoArr (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TCon Zero)) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TCon Zero)) (TVar Zero) (TVar Zero) TMatchability)), ETerm TMatchability], Is (ECon Zero Zero [] [TagTm] [] [] [EVar (Succ Zero)])) of
                (Is sig, Is g, Is arg) ->
                    let decl :: LookupAlg [MkDecl [] [MkCon [SField TMultOne TMatchability]]] Zero [] [MkCon [SField TMultOne TMatchability]]
                        decl = LookupAlg LHere AlgInd
                        argTy = TyCon decl LHere KArgsNil (SlotsField KMatchability (TyVar (EThere EHere)) SlotsNil)
                        live =
                            LiveLet
                                KMultOne
                                (KPi Refl KMultOne (KCon LHere) (KCoArr (WRKBind (wfKTyLifted (KCon LHere))) (WRKBind (wfKTyLifted (KCon LHere))) (KVarR EHere (liftedResult (KCon LHere))) (KVarR EHere (liftedResult (KCon LHere))) KMatchability))
                                (TyVar EHere)
                                (TyVar EHere)
                                (Is MOne)
                                MOOne
                                (TUOVar (Is g) (Is Zero) EHere)
                                (TUOVar (Is (ETerm (TPi ModeP Required TMultOne (TCon Zero) (TCoArr (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TCon Zero)) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TCon Zero)) (TVar Zero) (TVar Zero) TMatchability)) : g)) (Is Zero) EHere)
                                (SUMult SMRefl)
                                (LetIndexFresh TUVar)
                     in case checkMultAppTree sig g arg argTy of
                            Just (CheckedMultAppTree [UZero, UMult MOne] argTree) ->
                                case preserveNeedLiftRetainedAppTree sig g (TPi ModeP Required TMultOne (TCon Zero) (TCoArr (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TCon Zero)) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TCon Zero)) (TVar Zero) (TVar Zero) TMatchability)) arg (TCoArr (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TCon Zero)) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TCon Zero)) (TVar Zero) (TVar Zero) TMatchability) MOne MOOne argTy argTree live of
                                    Just
                                        ( LiveNeedStep
                                                (TyLet KMultOne _ _ (TyAppR _ (TyCon _ LHere KArgsNil _)) _ _)
                                                (TUOLet (Is MOne) MOOne _ (TUOAppR (Is MOne) MOOne _ (TUOCon _ LHere _)) _ _)
                                                (SCCons (UMult MOne) (UMult MOne) _ (SCCons (UMult MOne) (UMult MOne) _ SCNil))
                                                NLiftApp
                                            ) -> True
                                    _ -> False
                            _ -> False
        letOk :: Bool
        letOk =
            case (Is [ETerm TMatchability, ETerm TMatchability], Is (ECaseMatch (EVar Zero) TMatchability (EVar (Succ (Succ Zero))) (EVar (Succ (Succ Zero))))) of
                (Is g, Is outerBody) ->
                    let outerBodyTy = TyCaseMatch (TyVar EHere) (liftedResult KMatchability) (TyVar (EThere (EThere EHere))) (TyVar (EThere (EThere EHere)))
                        innerLive =
                            LiveLet
                                KMultOne
                                KMatchability
                                (TyVar EHere)
                                (TyVar EHere)
                                (Is MOne)
                                MOOne
                                (TUOVar (Is g) (Is Zero) EHere)
                                (TUOVar (Is (ETerm TMatchability : g)) (Is Zero) EHere)
                                (SUMult SMRefl)
                                (LetIndexFresh TUVar)
                        outerIdx =
                            LetIndexFresh
                                ( TUCaseMatch
                                    TUVar
                                    (freshShiftedTy Zero TMatchability)
                                    (freshToTypeUnusedE (freshShiftedE Zero (EVar (Succ Zero))))
                                    (freshToTypeUnusedE (freshShiftedE Zero (EVar (Succ Zero))))
                                )
                     in case checkMultAppTree [] (ETerm TMatchability : g) outerBody outerBodyTy of
                            Just (CheckedMultAppTree [UMult MOne, UZero, UMult MOne] outerBodyTree) ->
                                case preserveNeedLiftTree [] g TMultOne MOne TMatchability TMatchability outerBody TMatchability KMultOne MOOne KMatchability outerBodyTy (freshShiftedTy Zero TMatchability) outerIdx outerBodyTree (SUMult SMRefl) innerLive of
                                    Just
                                        ( LiveNeedStep
                                                (TyLet KMultOne _ _ (TyLet KMultOne _ _ (TyCaseMatch _ _ _ _) _ _) _ _)
                                                (TUOLet (Is MOne) MOOne _ (TUOLet (Is MOne) MOOne _ (TUOCaseMatch (Is MOne) _ _ _) _ _) _ _)
                                                (SCCons (UMult MOne) (UMult MOne) _ (SCCons (UMult MOne) (UMult MOne) _ SCNil))
                                                NLiftLet
                                            ) -> True
                                    _ -> False
                            _ -> False
     in ordAppOk && retAppOk && letOk

-- | Ordinary, retained, matchability, and literal case lifts work with ELam, ECoLam, and EApp arms.
testNeedLiftCaseAndCaseRTrees :: Bool
testNeedLiftCaseAndCaseRTrees =
    let ordCaseOk :: Bool
        ordCaseOk =
            case (Is [MkDecl [] [MkCon [], MkCon [SField TMultOne TMatchability]]], Is [ETerm (TCon Zero), ETerm (TArr ModeP (TTm (EMatch Unmatchable)) TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability), ETerm TMatchability]) of
                (Is sig, Is g) ->
                    case (Is (EApp (EVar (Succ Zero)) (EVar (Succ (Succ Zero)))), Is (ELam ModeP TMultOne TMatchability (EApp (EVar (Succ (Succ Zero))) (EVar Zero)))) of
                        (Is arm0, Is arm1) ->
                            let decl :: LookupAlg [MkDecl [] [MkCon [], MkCon [SField TMultOne TMatchability]]] Zero [] [MkCon [], MkCon [SField TMultOne TMatchability]]
                                decl = LookupAlg LHere AlgInd
                                grades :: SlotMultsOk TMultOne [SField TMultOne TMatchability] [] [TMultOne]
                                grades = SlotMultsField MPOneL SlotMultsNil
                                arm0Ty = TyApp (TyVar (EThere EHere)) (TyVar (EThere (EThere EHere)))
                                arm1Ty ::
                                    HasType
                                        [MkDecl [] [MkCon [], MkCon [SField TMultOne TMatchability]]]
                                        [ETerm (TCon Zero), ETerm (TArr ModeP (TTm (EMatch Unmatchable)) TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability), ETerm TMatchability]
                                        (ELam ModeP TMultOne TMatchability (EApp (EVar (Succ (Succ Zero))) (EVar Zero)))
                                        (TArr ModeP (TTm (EMatch Unmatchable)) TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability)
                                arm1Ty = TyLam KMultOne icrLifted KMatchability (TyApp (TyVar (EThere (EThere EHere))) (TyVar EHere)) (freshShiftedTy Zero TMatchability) (liftedResult KMatchability)
                                live =
                                    LiveLet
                                        KMultOne
                                        (KCon LHere)
                                        (TyVar EHere)
                                        (TyVar EHere)
                                        (Is MOne)
                                        MOOne
                                        (TUOVar (Is g) (Is Zero) EHere)
                                        (TUOVar (Is (ETerm (TCon Zero) : g)) (Is Zero) EHere)
                                        (SUMult SMRefl)
                                        (LetIndexFresh TUVar)
                             in case (checkMultAppTree sig g arm0 arm0Ty, checkMultAppTree sig g arm1 arm1Ty) of
                                    (Just (CheckedMultAppTree _ arm0Tree), Just (CheckedMultAppTree _ arm1Tree)) ->
                                        case preserveNeedLiftCaseTree sig g (TCon Zero) TMultOne (EVar Zero) (EVar Zero) TMultOne MOne Zero [] TMatchability [arm0, arm1] KMultOne MOOne decl KArgsNil (liftedResult KMatchability) (AltsCons SlotMultsNil arm0Ty (AltsCons grades arm1Ty AltsNil)) (MultOrdCons SlotMultsNil arm0Tree (MultOrdOne grades arm1Tree)) live of
                                            Just
                                                ( LiveNeedStep
                                                        (TyLet KMultOne _ _ (TyCase KMultOne _ _ KArgsNil _ (AltsCons _ _ (AltsCons _ (TyLam _ _ _ _ _ _) AltsNil))) _ _)
                                                        (TUOLet (Is MOne) MOOne _ (TUOCase (Is MOne) MOOne _ _ (TAUCons _ _ (TAUOne _ (TUOLam _ MOOne _ _ _)))) _ _)
                                                        (SCCons (UMult MOne) (UMult MOne) _ (SCCons (UMult MOne) (UMult MOne) _ (SCCons (UMult MMany) (UMult MMany) _ SCNil)))
                                                        NLiftCase
                                                    ) -> True
                                            _ -> False
                                    _ -> False
        retCaseOk :: Bool
        retCaseOk =
            case (Is [MkDecl [] [MkCon []]], Is [ETerm (TArr ModeP (TTm (EMatch Unmatchable)) TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability), ETerm (TCon Zero), ETerm (TCon Zero)]) of
                (Is sig, Is g) ->
                    case Is (ECoLam (TTm (ELet TMultMany (TCon Zero) (EVar (Succ Zero)) (EVar (Succ (Succ Zero))))) (TPro Zero Zero [] []) (EApp (EVar (Succ Zero)) (EMatch Matchable))) of
                        Is arm ->
                            let typedRhs = TyVar (EThere EHere)
                                typedBody = TyVar (EThere (EThere EHere))
                                kind = KCon LHere
                                rhsUse = TUOVar (Is g) (Is (Succ Zero)) (EThere EHere)
                                bodyUse = TUOVar (Is (ETerm (TCon Zero) : g)) (Is (Succ (Succ Zero))) (EThere (EThere EHere))
                                live = LiveLet KMultMany kind typedRhs typedBody (Is MMany) MOMany rhsUse bodyUse (SUZeroMany SMRefl) LetIndexMany
                                typedLet = TyLet KMultMany kind typedRhs typedBody (freshShiftedTy Zero (TCon Zero)) LetIndexMany
                                idx = KTm typedLet (liftedResult (KCon LHere)) Refl
                                decl :: LookupAlg [MkDecl [] [MkCon []]] Zero [] [MkCon []]
                                decl = LookupAlg LHere AlgInd
                                armTy ::
                                    HasType
                                        [MkDecl [] [MkCon []]]
                                        [ETerm (TArr ModeP (TTm (EMatch Unmatchable)) TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability), ETerm (TCon Zero), ETerm (TCon Zero)]
                                        (ECoLam (TTm (ELet TMultMany (TCon Zero) (EVar (Succ Zero)) (EVar (Succ (Succ Zero))))) (TPro Zero Zero [] []) (EApp (EVar (Succ Zero)) (EMatch Matchable)))
                                        (TCoArr (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TCon Zero)) (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TCon Zero)) (TTm (ELet TMultMany (TCon Zero) (EVar (Succ Zero)) (EVar (Succ (Succ Zero))))) (TPro Zero Zero [] []) TMatchability)
                                armTy = TyCoLam (WRKBind (wfKTyLifted (KCon LHere))) (WRKBind (wfKTyLifted (KCon LHere))) idx (KPro decl KArgsNil LHere FieldsOfNil KFieldsNil) KMatchability (TyApp (TyVar (EThere EHere)) TyMatch)
                                link ::
                                    CoHas
                                        [MkDecl [] [MkCon []]]
                                        (ETerm (TCon Zero) : [ETerm (TArr ModeP (TTm (EMatch Unmatchable)) TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability), ETerm (TCon Zero), ETerm (TCon Zero)])
                                        (CoStep (ELet TMultMany (TCon Zero) (EVar (Succ (Succ Zero))) (EVar (Succ (Succ (Succ Zero))))) (EVar (Succ (Succ Zero))))
                                        (TTm (ELet TMultMany (TCon Zero) (EVar (Succ (Succ Zero))) (EVar (Succ (Succ (Succ Zero))))))
                                        (TVar (Succ (Succ Zero)))
                                link =
                                    CStep
                                        SLet
                                        (TyVar (EThere (EThere EHere)))
                                        (TyLet KMultMany (KCon LHere) (TyVar (EThere (EThere EHere))) (TyVar (EThere (EThere (EThere EHere)))) (freshShiftedTy Zero (TCon Zero)) LetIndexMany)
                             in case checkMultAppTree sig g arm armTy of
                                    Just (CheckedMultAppTree _ armTree) ->
                                        case preserveNeedLiftCaseRTree sig g (TCon Zero) TMultMany (EVar (Succ Zero)) (EVar (Succ (Succ Zero))) TMultOne MOne Zero [] (TTm (ELet TMultMany (TCon Zero) (EVar (Succ Zero)) (EVar (Succ (Succ Zero))))) (CoRefl (TTm (ELet TMultMany (TCon Zero) (EVar (Succ Zero)) (EVar (Succ (Succ Zero)))))) TMatchability [arm] KMultOne MOOne decl KArgsNil KMatchability idx (CRefl idx) link LetIndexMany (AltsRCons FieldsOfNil FieldMultsNil armTy AltsRNil) (MultRetainedOne FieldsOfNil FieldMultsNil armTree) live of
                                            Just
                                                ( LiveNeedStep
                                                        (TyLet KMultMany _ _ (TyCaseR KMultOne _ _ (CTrans _ _) _ KArgsNil _ (AltsRCons _ _ (TyCoLam _ _ _ _ _ _) AltsRNil)) _ _)
                                                        (TUOLet (Is MMany) MOMany _ (TUOCaseR (Is MOne) MOOne _ _ (TARUOne _ _ (TUOCoLam _ _ _ SUZero))) _ _)
                                                        _
                                                        NLiftCaseR
                                                    ) -> True
                                            _ -> False
                                    _ -> False
        matchOk :: Bool
        matchOk =
            case (Is [ETerm TMatchability, ETerm (TArr ModeP (TTm (EMatch Unmatchable)) TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability), ETerm TMatchability], Is (EApp (EVar (Succ Zero)) (EVar (Succ (Succ Zero))))) of
                (Is g, Is appArm) ->
                    let appArmTy = TyApp (TyVar (EThere EHere)) (TyVar (EThere (EThere EHere)))
                        live =
                            LiveLet
                                KMultOne
                                KMatchability
                                (TyVar EHere)
                                (TyVar EHere)
                                (Is MOne)
                                MOOne
                                (TUOVar (Is g) (Is Zero) EHere)
                                (TUOVar (Is (ETerm TMatchability : g)) (Is Zero) EHere)
                                (SUMult SMRefl)
                                (LetIndexFresh TUVar)
                     in case checkMultAppTree [] g appArm appArmTy of
                            Just (CheckedMultAppTree _ appArmTree) ->
                                case preserveNeedLiftCaseMatchTree [] g TMatchability TMatchability appArm appArm MOne KMultOne MOOne (liftedResult KMatchability) appArmTy appArmTy appArmTree appArmTree live of
                                    Just (LiveNeedStep (TyLet KMultOne _ _ (TyCaseMatch _ _ (TyApp _ _) (TyApp _ _)) _ _) _ _ NLiftCase) -> True
                                    _ -> False
                            _ -> False
        litOk :: Bool
        litOk =
            case (Is [ETerm (TPrim PInt), ETerm (TArr ModeP (TTm (EMatch Unmatchable)) TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability), ETerm TMatchability], Is (EApp (EVar (Succ (Succ Zero))) (EVar (Succ (Succ (Succ Zero)))))) of
                (Is litCtx, Is litDef) ->
                    let litDefTy = TyApp (TyVar (EThere (EThere EHere))) (TyVar (EThere (EThere (EThere EHere))))
                        litLive =
                            LiveLet
                                KMultMany
                                KMatchability
                                TyMatch
                                (TyVar (EThere EHere))
                                (Is MMany)
                                MOMany
                                (TUOMatch (Is litCtx))
                                (TUOVar (Is (ETerm TMatchability : litCtx)) (Is (Succ Zero)) (EThere EHere))
                                (SUZeroMany SMRefl)
                                LetIndexMany
                     in case checkMultAppTree [] (ETerm (TPrim PInt) : litCtx) litDef litDefTy of
                            Just (CheckedMultAppTree (UZero : _) litDefTree) ->
                                case preserveNeedLiftCaseLitTree [] litCtx TMatchability PInt TMatchability [] litDef MMany KMultMany MOMany (liftedResult KMatchability) Refl LBNil litDefTy (MultLitDefault litDefTree (SUZeroMany SMRefl)) litLive of
                                    Just (LiveNeedStep (TyLet KMultMany _ _ (TyCaseLit _ _ Refl LBNil (TyApp _ _)) _ _) _ _ NLiftCaseLit) -> True
                                    _ -> False
                            _ -> False
     in ordCaseOk && retCaseOk && matchOk && litOk

-- | IntAdd, strict constructor field, and Solo lifts accept EApp and ECon sibling trees.
testNeedLiftIntAddConSoloTrees :: Bool
testNeedLiftIntAddConSoloTrees =
    let addOk :: Bool
        addOk =
            case (Is [ETerm (TPrim PInt), ETerm (TArr ModeP (TTm (EMatch Unmatchable)) TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepScalar SIntRep)) TMatchability (TPrim PInt)), ETerm TMatchability], Is (EApp (EVar (Succ Zero)) (EVar (Succ (Succ Zero))))) of
                (Is g, Is rhsApp) ->
                    let rhsAppTy = TyApp (TyVar (EThere EHere)) (TyVar (EThere (EThere EHere)))
                        live =
                            LiveLet
                                KMultMany
                                KMatchability
                                TyMatch
                                (TyVar (EThere EHere))
                                (Is MMany)
                                MOMany
                                (TUOMatch (Is g))
                                (TUOVar (Is (ETerm TMatchability : g)) (Is (Succ Zero)) (EThere EHere))
                                (SUZeroMany SMRefl)
                                LetIndexMany
                     in case checkMultAppTree [] g rhsApp rhsAppTy of
                            Just (CheckedMultAppTree _ rhsAppTree) ->
                                case preserveNeedLiftIntAddLeftTree [] g TMatchability rhsApp rhsAppTy rhsAppTree live of
                                    Just (LiveNeedStep (TyLet KMultMany _ _ (TyIntAdd _ (TyApp _ _)) _ LetIndexMany) _ _ NLiftIntAddLeft) -> True
                                    _ -> False
                            _ -> False
        conOk :: Bool
        conOk =
            case (Is [MkDecl [] [MkCon [SField TMultOne TMatchability, SPrimField PInt]]], Is [ETerm (TPrim PInt), ETerm (TArr ModeP (TTm (EMatch Unmatchable)) TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability), ETerm TMatchability], Is (EApp (EVar (Succ Zero)) (EVar (Succ (Succ Zero))))) of
                (Is sig, Is g, Is lazyApp) ->
                    let decl :: LookupAlg [MkDecl [] [MkCon [SField TMultOne TMatchability, SPrimField PInt]]] Zero [] [MkCon [SField TMultOne TMatchability, SPrimField PInt]]
                        decl = LookupAlg LHere AlgInd
                        lazyTy = TyApp (TyVar (EThere EHere)) (TyVar (EThere (EThere EHere)))
                        live =
                            LiveLet
                                KMultMany
                                KMatchability
                                (TyMatch :: HasType [MkDecl [] [MkCon [SField TMultOne TMatchability, SPrimField PInt]]] [ETerm (TPrim PInt), ETerm (TArr ModeP (TTm (EMatch Unmatchable)) TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability), ETerm TMatchability] (EMatch Matchable) TMatchability)
                                (TyVar (EThere EHere))
                                (Is MMany)
                                MOMany
                                (TUOMatch (Is g))
                                (TUOVar (Is (ETerm TMatchability : g)) (Is (Succ Zero)) (EThere EHere))
                                (SUZeroMany SMRefl)
                                LetIndexMany
                        slotsTy = SlotsField KMatchability lazyTy (SlotsPrim (TyLet KMultMany KMatchability (TyMatch :: HasType [MkDecl [] [MkCon [SField TMultOne TMatchability, SPrimField PInt]]] [ETerm (TPrim PInt), ETerm (TArr ModeP (TTm (EMatch Unmatchable)) TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability), ETerm TMatchability] (EMatch Matchable) TMatchability) (TyVar (EThere EHere)) (freshShiftedTy Zero (TPrim PInt)) LetIndexMany) SlotsNil)
                     in case checkMultAppTree sig g lazyApp lazyTy of
                            Just (CheckedMultAppTree _ lazyTree) ->
                                case preserveNeedLiftConFieldTree sig g TMatchability Zero Zero [SField TMultOne TMatchability, SPrimField PInt] [] [] [] [lazyApp, ELet TMultMany TMatchability (EMatch Matchable) (EVar (Succ Zero))] decl LHere KArgsNil slotsTy (FloatTreePastField lazyApp (Is MOne) MOOne lazyTree (FloatTreePrimHere [] live (MultSlotsNil (Is g)))) of
                                    Just (LiveNeedStep (TyLet KMultMany _ _ (TyCon _ LHere KArgsNil _) _ LetIndexMany) _ _ (NLiftConField (LFAfterLazy LazyTm LFHere))) -> True
                                    _ -> False
                            _ -> False
        soloOk :: Bool
        soloOk =
            case (Is [MkDecl [] [MkCon [SField TMultOne TMatchability]]], Is [ETerm TMatchability, ETerm (TArr ModeP (TTm (EMatch Unmatchable)) TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TCon Zero) TMatchability)], Is (ECon Zero Zero [] [TagTm] [] [] [EVar Zero])) of
                (Is sig, Is g, Is payload) ->
                    let decl :: LookupAlg [MkDecl [] [MkCon [SField TMultOne TMatchability]]] Zero [] [MkCon [SField TMultOne TMatchability]]
                        decl = LookupAlg LHere AlgInd
                        payloadTy = TyCon decl LHere KArgsNil (SlotsField KMatchability (TyVar EHere) SlotsNil)
                     in case checkMultAppTree sig g payload payloadTy of
                            Just (CheckedMultAppTree _ payloadTree) ->
                                case preserveNeedCaseSoloValueTree sig g TMultOne MOne (TCon Zero) TMatchability payload SoloOne MOOne (KCon LHere) (liftedResult KMatchability) payloadTy payloadTree (TyVar (EThere EHere)) (TUOVar (Is g) (Is (Succ Zero)) (EThere EHere)) of
                                    Just (LiveNeedStep (TyLet KMultOne _ _ (TyApp (TyVar EHere) (TyCon _ LHere KArgsNil _)) _ _) (TUOLet (Is MOne) MOOne _ (TUOApp (Is MOne) MOOne _ (TUOCon _ LHere _)) _ _) (SCCons (UMult MOne) (UMult MOne) _ (SCCons (UMult MOne) (UMult MOne) _ SCNil)) NBeta) -> True
                                    _ -> False
                            _ -> False
     in addOk && conOk && soloOk

-- | preserveNeedBodyForce forces a live let demanded in case scrutinees and nested let RHSs.
testNeedBodyForceSpines :: Bool
testNeedBodyForceSpines =
    case (Is [ETerm TMatchability], Is (EApp (ELam ModeP TMultOne TMatchability (EVar Zero)) (EVar Zero))) of
        (Is g, Is rhs) ->
            let rhsTy :: HasType [] [ETerm TMatchability] (EApp (ELam ModeP TMultOne TMatchability (EVar Zero)) (EVar Zero)) TMatchability
                rhsTy = TyApp (TyLam KMultOne icrLifted KMatchability (TyVar EHere) (freshShiftedTy Zero TMatchability) (liftedResult KMatchability)) (TyVar EHere)
                rhsStep ::
                    forall d.
                    TypedUsageOk [] [ETerm TMatchability] (EApp (ELam ModeP TMultOne TMatchability (EVar Zero)) (EVar Zero)) TMatchability d ->
                    LiveNeedStep [] [ETerm TMatchability] (EApp (ELam ModeP TMultOne TMatchability (EVar Zero)) (EVar Zero)) (ELet TMultOne TMatchability (EVar Zero) (EVar Zero)) TMatchability d
                rhsStep use =
                    case preserveNeedBeta KMatchability rhsTy use (LetIndexFresh TUVar) of
                        (t, u, edge) -> case typedUsageLen u of
                            SameLenCons _ u0 SameLenNil -> LiveNeedStep t u (subCtxRefl [u0]) edge
                rhsUse = TUOApp (Is MOne) MOOne (TUOLam (Is MOne) MOOne (Is (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TUOVar (Is (ETerm TMatchability : g)) (Is Zero) EHere) (SUMult SMRefl)) (TUOVar (Is g) (Is Zero) EHere)
                matchOk :: Bool
                matchOk =
                    case Is (ECaseMatch (EVar Zero) TMatchability (EMatch Matchable) (EMatch Unmatchable)) of
                        Is matchBody ->
                            let matchIdx = LetIndexFresh (TUCaseMatch TUVar (freshShiftedTy Zero TMatchability) (freshToTypeUnusedE (freshShiftedE Zero (EMatch Matchable))) (freshToTypeUnusedE (freshShiftedE Zero (EMatch Unmatchable))))
                                matchTy :: HasType [] [ETerm TMatchability] (ELet TMultOne TMatchability rhs matchBody) TMatchability
                                matchTy = TyLet KMultOne KMatchability rhsTy (TyCaseMatch (TyVar EHere) (liftedResult KMatchability) TyMatch TyMatch) (freshShiftedTy Zero TMatchability) matchIdx
                                matchUse = TUOLet (Is MOne) MOOne rhsUse (TUOCaseMatch (Is MOne) (TUOVar (Is (ETerm TMatchability : g)) (Is Zero) EHere) (TUOMatch (Is (ETerm TMatchability : g))) (TUOMatch (Is (ETerm TMatchability : g)))) (SUMult SMRefl) (letIndexToTermVarOk MOOne matchIdx)
                             in case preserveNeedBodyForce [] g TMultOne TMatchability rhs (ELet TMultOne TMatchability (EVar Zero) (EVar Zero)) matchBody (NCCase NCHole [eraseTerm (EMatch Matchable), eraseTerm (EMatch Unmatchable)]) (LetSpineCaseMatch LetSpineVar) (NCRCase NCRHole) matchTy matchUse rhsStep of
                                    LiveNeedStep (TyLet KMultOne _ (TyLet KMultOne _ _ _ _ _) _ _ _) _ _ (NForce _ (NCRCase NCRHole) NBeta) -> True
                nestedOk :: Bool
                nestedOk =
                    case Is (ELet TMultOne TMatchability (EVar Zero) (EVar Zero)) of
                        Is nestedBody ->
                            let nestedIdx = LetIndexFresh (TULet (freshShiftedTy Zero TMultOne) (freshShiftedTy Zero TMatchability) TUVar (freshToTypeUnusedE (freshShiftedE (Succ Zero) (EVar Zero))))
                                nestedTy = TyLet KMultOne KMatchability rhsTy (TyLet KMultOne KMatchability (TyVar EHere) (TyVar EHere) (freshShiftedTy Zero TMatchability) (LetIndexFresh TUVar)) (freshShiftedTy Zero TMatchability) nestedIdx
                                nestedUse = TUOLet (Is MOne) MOOne rhsUse (TUOLet (Is MOne) MOOne (TUOVar (Is (ETerm TMatchability : g)) (Is Zero) EHere) (TUOVar (Is (ETerm TMatchability : ETerm TMatchability : g)) (Is Zero) EHere) (SUMult SMRefl) (letIndexToTermVarOk MOOne (LetIndexFresh TUVar))) (SUMult SMRefl) (letIndexToTermVarOk MOOne nestedIdx)
                             in case preserveNeedBodyForce [] g TMultOne TMatchability rhs (ELet TMultOne TMatchability (EVar Zero) (EVar Zero)) nestedBody (NCLetRhs NCHole NCHole) (LetSpineRhs LetSpineVar LetSpineVar) (NCRLetRhs NCRHole NCRHole) nestedTy nestedUse rhsStep of
                                    LiveNeedStep (TyLet KMultOne _ (TyLet KMultOne _ _ _ _ _) (TyLet KMultOne _ _ _ _ _) _ _) _ _ (NForce _ (NCRLetRhs NCRHole NCRHole) NBeta) -> True
             in matchOk && nestedOk

-- | A spent One constructor cell cannot be demanded a second time by the case scrutinee.
refuteSpentCaseFocus ::
    SpentOneBody
        [MkDecl [] [MkCon [SField TMultOne TMatchability]]]
        [ETerm TMatchability]
        (TCon Zero)
        (ECon Zero Zero [] [TagTm] [] [] [EVar Zero])
        (ECase TMultOne (EVar Zero) TMatchability [ELam ModeP TMultOne TMatchability (EVar Zero)])
        TMatchability
        delta ->
    Void
refuteSpentCaseFocus = spentOneBodyNotDemanded (LetSpineCase LetSpineVar) (NCRCase NCRHole)

-- | One and Many shallow dereference support constructor values in case scrutinees.
testNeedFocusDerefOneAndMany :: Bool
testNeedFocusDerefOneAndMany =
    let oneOk :: Bool
        oneOk =
            case (Is [MkDecl [] [MkCon [SField TMultOne TMatchability]]], Is [ETerm TMatchability], Is (ECon Zero Zero [] [TagTm] [] [] [EVar Zero]), Is (ECase TMultOne (EVar Zero) TMatchability [ELam ModeP TMultOne TMatchability (EVar Zero)])) of
                (Is sig, Is g, Is val, Is body) ->
                    let decl :: LookupAlg [MkDecl [] [MkCon [SField TMultOne TMatchability]]] Zero [] [MkCon [SField TMultOne TMatchability]]
                        decl = LookupAlg LHere AlgInd
                        grades :: SlotMultsOk TMultOne [SField TMultOne TMatchability] [] [TMultOne]
                        grades = SlotMultsField MPOneL SlotMultsNil
                        valTy = TyCon decl LHere KArgsNil (SlotsField KMatchability (TyVar EHere) SlotsNil)
                        armTy ::
                            HasType
                                [MkDecl [] [MkCon [SField TMultOne TMatchability]]]
                                (ETerm (TCon Zero) : [ETerm TMatchability])
                                (ELam ModeP TMultOne TMatchability (EVar Zero))
                                (TArr ModeP (TTm (EMatch Unmatchable)) TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability)
                        armTy = TyLam KMultOne icrLifted KMatchability (TyVar EHere) (freshShiftedTy Zero TMatchability) (liftedResult KMatchability)
                        bodyTy = TyCase KMultOne (TyVar EHere) decl KArgsNil (liftedResult KMatchability) (AltsCons grades armTy AltsNil)
                        idx = LetIndexFresh (TUCase (freshShiftedTy Zero TMultOne) TUVar (freshShiftedTy Zero TMatchability) (freshToTypeUnusedEs (freshShiftedEs Zero [ELam ModeP TMultOne TMatchability (EVar Zero)])))
                        letTy = TyLet KMultOne (KCon LHere) valTy bodyTy (freshShiftedTy Zero TMatchability) idx
                        evaluated = RVCon (ReadyLazy LazyTm ReadyEnd)
                     in case (checkMultAppTree sig g val valTy, checkTypedUsage sig (ETerm (TCon Zero) : g) body bodyTy) of
                            (Just (CheckedMultAppTree _ valTree), Just (CheckedTypedUsage [UMult MOne, UZero] bodyUse)) ->
                                case preserveNeedFocusDeref sig g (TCon Zero) val body (NCCase NCHole [RLam (RVar Zero)]) (FocusCase FocusVar) (NCRCase NCRHole) letTy valTree bodyUse (SUMult SMRefl) evaluated of
                                    Just (NeedBodyStep (TyLet KMultOne _ _ (TyCase KMultOne (TyCon _ LHere KArgsNil _) _ _ _ _) _ _) (NeedBodySpent (SpentOneBody _ _ (NeedBodyLive _))) (SCCons (UMult MOne) (UMult MOne) _ SCNil) edge@(NDeref _ _ (NCRCase NCRHole))) ->
                                        case needStepTarget (eraseTerm (ELet TMultOne (TCon Zero) val body)) edge of
                                            Is (RLet (RCon (Succ Zero) Zero [TagTm] [RVar Zero]) (RCase (RCon (Succ Zero) Zero [TagTm] [RVar (Succ Zero)]) [RLam (RVar Zero)])) -> True
                                    _ -> False
                            _ -> False
        manyOk :: Bool
        manyOk =
            case (Is [MkDecl [] [MkCon [SField TMultOne TMatchability]]], Is [ETerm TMatchability], Is (ECon Zero Zero [] [TagTm] [] [] [EVar Zero]), Is (ECase TMultMany (EVar Zero) TMatchability [ELam ModeP TMultMany TMatchability (EVar Zero)])) of
                (Is sig, Is g, Is val, Is body) ->
                    let decl :: LookupAlg [MkDecl [] [MkCon [SField TMultOne TMatchability]]] Zero [] [MkCon [SField TMultOne TMatchability]]
                        decl = LookupAlg LHere AlgInd
                        valTy = TyCon decl LHere KArgsNil (SlotsField KMatchability (TyVar EHere) SlotsNil)
                        grades :: SlotMultsOk TMultMany [SField TMultOne TMatchability] [] [TMultMany]
                        grades = SlotMultsField MPManyL SlotMultsNil
                        armTy ::
                            HasType
                                [MkDecl [] [MkCon [SField TMultOne TMatchability]]]
                                (ETerm (TCon Zero) : [ETerm TMatchability])
                                (ELam ModeP TMultMany TMatchability (EVar Zero))
                                (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability)
                        armTy = TyLam KMultMany icrLifted KMatchability (TyVar EHere) (freshShiftedTy Zero TMatchability) (liftedResult KMatchability)
                        bodyTy = TyCase KMultMany (TyVar EHere) decl KArgsNil (liftedResult KMatchability) (AltsCons grades armTy AltsNil)
                        letTy = TyLet KMultMany (KCon LHere) valTy bodyTy (freshShiftedTy Zero TMatchability) LetIndexMany
                        evaluated = RVCon (ReadyLazy LazyTm ReadyEnd)
                     in case (checkMultAppTree sig g val valTy, checkTypedUsage sig (ETerm (TCon Zero) : g) body bodyTy) of
                            (Just (CheckedMultAppTree _ valTree), Just (CheckedTypedUsage [UMult MMany, UZero] bodyUse)) ->
                                case preserveManyNeedFocusDeref sig g (TCon Zero) val body (NCCase NCHole [RLam (RVar Zero)]) (FocusCase FocusVar) (NCRCase NCRHole) letTy valTree bodyUse evaluated of
                                    Just (LiveNeedStep (TyLet KMultMany _ _ (TyCase KMultMany (TyCon _ LHere KArgsNil _) _ _ _ _) _ LetIndexMany) (TUOLet (Is MMany) MOMany _ _ _ _) (SCCons (UMult MMany) (UMult MMany) _ SCNil) (NDeref _ _ (NCRCase NCRHole))) -> True
                                    _ -> False
                            _ -> False
     in oneOk && manyOk

-- | Level-downshifting leaves levels up to the cutoff fixed and decrements higher levels.
testUnshiftUsageControl :: Bool
testUnshiftUsageControl =
    let atOrBelow = [UMult (MVar Zero), UMult (MVar (Succ Zero))]
        aboveCut = [UMult (MVar (Succ (Succ Zero)))]
        mixed = [UMult (MVar Zero), UMult (MVar (Succ Zero)), UMult (MVar (Succ (Succ Zero)))]
     in isJust (checkUnshiftUsageCtxId (Succ Zero) atOrBelow)
            && isNothing (checkUnshiftUsageCtxId (Succ Zero) aboveCut)
            && case unshiftUsageCtx (Succ Zero) mixed of
                [UMult (MVar Zero), UMult (MVar (Succ Zero)), UMult (MVar (Succ Zero))] -> True
                _ -> False

-- | Generalized erased beta rules contract arbitrary MultAppTree bodies outside ErasedBetaForm.
testNeedErasedBetaTrees :: Bool
testNeedErasedBetaTrees =
    let tAppOk :: Bool
        tAppOk =
            case (Is [ETerm (TAll ModeP (TTm (EMatch Unmatchable)) (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TArr ModeP (TTm (EMatch Unmatchable)) TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TVar Zero) (TVar Zero)))], Is (ELam ModeP TMultOne (TVar Zero) (EApp (ETApp (EVar (Succ (Succ Zero))) (TVar (Succ Zero))) (EVar Zero)))) of
                (Is g, Is body) ->
                    let bodyTy =
                            TyLam
                                KMultOne
                                icrLifted
                                (KVarT EHere WKHeadSort)
                                (TyApp (TyTApp (TyVar (EThere (EThere EHere))) (KVarT (EThere EHere) WKHeadSort)) (TyVar EHere))
                                (freshShiftedTy Zero (TVar Zero))
                                (liftedResult (KVarT EHere WKHeadSort))
                     in case checkMultAppTree [] (EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) : g) body bodyTy of
                            Just (CheckedMultAppTree [UZero, UMult MOne] tree) ->
                                case preserveNeedTAppBetaTree @ModeP [] g (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMatchability body KMatchability bodyTy tree of
                                    Just (LiveNeedStep (TyLam KMultOne _ KMatchability (TyApp (TyTApp (TyVar (EThere EHere)) KMatchability) (TyVar EHere)) _ _) (TUOLam _ MOOne _ (TUOApp _ MOOne (TUOTApp (TUOVar _ _ (EThere EHere))) (TUOVar _ _ EHere)) _) (SCCons (UMult MOne) (UMult MOne) _ SCNil) NUnbox) -> True
                                    _ -> False
                            _ -> False
        coAppOk :: Bool
        coAppOk =
            case (Is [ETerm (TArr ModeP (TTm (EMatch Unmatchable)) TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability)], Is (ELam ModeP TMultOne TMatchability (ECast (EApp (EVar (Succ (Succ Zero))) (EVar Zero)) (CoVar (Succ Zero))))) of
                (Is g, Is body) ->
                    case TyLam
                        KMultOne
                        icrLifted
                        KMatchability
                        (TyCast (TyApp (TyVar (EThere (EThere EHere))) (TyVar EHere)) (CVar (EThere EHere)) (liftedResult KMatchability))
                        (freshShiftedTy Zero TMatchability)
                        (liftedResult KMatchability) of
                        bodyTy ->
                            case checkMultAppTree [] (ECoer TMatchability TMatchability : g) body bodyTy of
                                Just (CheckedMultAppTree [UZero, UMult MOne] tree) ->
                                    case preserveNeedCoAppBetaTree [] g TMatchability TMatchability (CoRefl TMatchability) body (CRefl KMatchability) bodyTy tree of
                                        Just (LiveNeedStep (TyLam KMultOne _ KMatchability (TyCast (TyApp (TyVar (EThere EHere)) (TyVar EHere)) (CRefl KMatchability) _) _ _) (TUOLam _ MOOne _ (TUOCast _ (TUOApp _ MOOne (TUOVar _ _ (EThere EHere)) (TUOVar _ _ EHere))) _) (SCCons (UMult MOne) (UMult MOne) _ SCNil) NCoBeta) -> True
                                        _ -> False
                                _ -> False
        coAppROk :: Bool
        coAppROk =
            case (Is [ETerm (TArr ModeP (TTm (EMatch Unmatchable)) TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability)], Is (ELam ModeP TMultOne TMatchability (ECastR (EApp (EVar (Succ (Succ Zero))) (EVar Zero)) (RCoVar (Succ Zero))))) of
                (Is g, Is body) ->
                    case TyLam
                        KMultOne
                        icrLifted
                        KMatchability
                        (TyCastR (TyApp (TyVar (EThere (EThere EHere))) (TyVar EHere)) (RCVar (EThere EHere)) (liftedResult KMatchability))
                        (freshShiftedTy Zero TMatchability)
                        (liftedResult KMatchability) of
                        bodyTy ->
                            case checkMultAppTree [] (ECoerR TMatchability TMatchability : g) body bodyTy of
                                Just (CheckedMultAppTree [UZero, UMult MOne] tree) ->
                                    case preserveNeedCoAppRBetaTree [] g TMatchability TMatchability (RCoRefl TMatchability) body (RCRefl KMatchability) bodyTy tree of
                                        Just (LiveNeedStep (TyLam KMultOne _ KMatchability (TyCastR (TyApp (TyVar (EThere EHere)) (TyVar EHere)) (RCRefl KMatchability) _) _ _) (TUOLam _ MOOne _ (TUOCastR _ (TUOApp _ MOOne (TUOVar _ _ (EThere EHere)) (TUOVar _ _ EHere))) _) (SCCons (UMult MOne) (UMult MOne) _ SCNil) NCoBeta) -> True
                                        _ -> False
                                _ -> False
        sizeOrdOk :: Bool
        sizeOrdOk =
            case (Is (TSizeLt SortSize TSize0 (TSizeUp TSize0)), Is (TArr ModeP (TTm (EMatch Unmatchable)) TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability), Is (ELam ModeP TMultOne TMatchability (EApp (ESizeOrdApp (EVar (Succ (Succ Zero))) (SOrdVar (Succ Zero))) (EVar Zero)))) of
                (Is p, Is r, Is body) ->
                    case Is [ETerm (TSizeArr p r)] of
                        Is g ->
                            let bodyTy =
                                    TyLam
                                        KMultOne
                                        icrLifted
                                        KMatchability
                                        (TyApp (TySizeOrdApp (TyVar (EThere (EThere EHere))) (SO_Var (EThere EHere))) (TyVar EHere))
                                        (freshShiftedTy Zero TMatchability)
                                        (liftedResult KMatchability)
                             in case checkMultAppTree [] (ESizeOrd p : g) body bodyTy of
                                    Just (CheckedMultAppTree [UZero, UMult MOne] tree) ->
                                        case preserveNeedSizeOrdAppBetaTree [] g p r (SOrdUpLt TSize0) body (SO_UpLt KSize0) bodyTy tree of
                                            Just (LiveNeedStep (TyLam KMultOne _ KMatchability (TyApp (TySizeOrdApp (TyVar (EThere EHere)) (SO_UpLt KSize0)) (TyVar EHere)) _ _) (TUOLam _ MOOne _ (TUOApp _ MOOne (TUOSizeOrdApp (TUOVar _ _ (EThere EHere))) (TUOVar _ _ EHere)) _) (SCCons (UMult MOne) (UMult MOne) _ SCNil) NCoBeta) -> True
                                            _ -> False
                                    _ -> False
     in tAppOk && coAppOk && coAppROk && sizeOrdOk

-- | Generalized literal case selects and substitutes arbitrary MultAppTree arms outside LitArmForms.
testNeedCaseLitTrees :: Bool
testNeedCaseLitTrees =
    let intFnTy = TArr ModeP (TTm (EMatch Unmatchable)) TMultOne (TTypeHead SortType (TRepScalar SIntRep)) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TPrim PInt) (TArr ModeP (TTm (EMatch Unmatchable)) TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepScalar SIntRep)) TMatchability (TPrim PInt))
     in case (Is [ETerm intFnTy, ETerm TMatchability], Is [LInt (Nonnegative BZero)], Is (EApp (EApp (EVar (Succ Zero)) (EVar Zero)) (EVar (Succ (Succ Zero)))), Is (EApp (ELam ModeP TMultOne TMatchability (EApp (EApp (EVar (Succ (Succ Zero))) (EVar (Succ Zero))) (EVar Zero))) (EVar (Succ (Succ Zero))))) of
            (Is g, Is keys, Is arm0, Is defArm) ->
                let arm0Ty :: HasType [] (ETerm (TPrim PInt) : [ETerm intFnTy, ETerm TMatchability]) (EApp (EApp (EVar (Succ Zero)) (EVar Zero)) (EVar (Succ (Succ Zero)))) (TPrim PInt)
                    arm0Ty = TyApp (TyApp (TyVar (EThere EHere)) (TyVar EHere)) (TyVar (EThere (EThere EHere)))
                    defTy :: HasType [] (ETerm (TPrim PInt) : [ETerm intFnTy, ETerm TMatchability]) (EApp (ELam ModeP TMultOne TMatchability (EApp (EApp (EVar (Succ (Succ Zero))) (EVar (Succ Zero))) (EVar Zero))) (EVar (Succ (Succ Zero)))) (TPrim PInt)
                    defTy =
                        TyApp
                            (TyLam KMultOne icrLifted KMatchability (TyApp (TyApp (TyVar (EThere (EThere EHere))) (TyVar (EThere EHere))) (TyVar EHere)) (freshShiftedTy Zero (TPrim PInt)) (primitiveResult PInt))
                            (TyVar (EThere (EThere EHere)))
                    branches = LBCons arm0Ty LBNil
                 in case (checkMultAppTree [] (ETerm (TPrim PInt) : g) arm0 arm0Ty, checkMultAppTree [] (ETerm (TPrim PInt) : g) defArm defTy) of
                        (Just (CheckedMultAppTree [UMult MOne, UMult MOne, UMult MOne] arm0Tree), Just (CheckedMultAppTree [UMult MOne, UMult MOne, UMult MOne] defTree)) ->
                            let armsTree = MultLitArm arm0Tree (SUMult SMOne) (MultLitDefault defTree (SUMult SMOne))
                                hitOk = case preserveNeedCaseLitTree [] g MMany (LInt (Nonnegative BZero)) (TPrim PInt) keys [arm0] defArm branches defTy armsTree of
                                    Just (LiveNeedStep (TyApp (TyApp (TyVar EHere) TyLit) (TyVar (EThere EHere))) (TUOApp _ MOOne (TUOApp _ MOOne (TUOVar _ _ EHere) (TUOLit _)) (TUOVar _ _ (EThere EHere))) (SCCons (UMult MOne) (UMult MOne) _ (SCCons (UMult MOne) (UMult MOne) _ SCNil)) NCaseLit) -> True
                                    _ -> False
                                defOk = case preserveNeedCaseLitTree [] g MMany (LInt (Nonnegative (B1 BZero))) (TPrim PInt) keys [arm0] defArm branches defTy armsTree of
                                    Just (LiveNeedStep (TyApp (TyLam KMultOne _ KMatchability (TyApp (TyApp (TyVar (EThere EHere)) TyLit) (TyVar EHere)) _ _) (TyVar (EThere EHere))) (TUOApp _ MOOne (TUOLam _ MOOne _ (TUOApp _ MOOne (TUOApp _ MOOne (TUOVar _ _ (EThere EHere)) (TUOLit _)) (TUOVar _ _ EHere)) _) (TUOVar _ _ (EThere EHere))) (SCCons (UMult MOne) (UMult MOne) _ (SCCons (UMult MOne) (UMult MOne) _ SCNil)) NCaseLit) -> True
                                    _ -> False
                             in hitOk && defOk
                        _ -> False

-- | Retained call-by-need beta allocates ELet across visibilities and refuses genuinely dependent codomains.
testNeedRetainedBeta :: Bool
testNeedRetainedBeta =
    let reqOk :: Bool
        reqOk =
            case (Is [ETerm (TArr ModeP (TTm (EMatch Unmatchable)) TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability), ETerm TMatchability], Is (EApp (EVar (Succ Zero)) (EVar Zero)), Is (EVar (Succ Zero))) of
                (Is g, Is body, Is arg) ->
                    case Is (EApp (ELamR ModeP Required TMultOne TMatchability body) arg) of
                        Is app ->
                            case TyApp (TyLamR KMultOne KMatchability KMatchability (TyApp (TyVar (EThere EHere)) (TyVarR EHere))) (TyVar (EThere EHere)) of
                                appTy ->
                                    case (checkMultAppTree [] g app appTy, letIndexDec TMultOne body) of
                                        (Just (CheckedMultAppTree [UMult MOne, UMult MOne] tree), Just idx) ->
                                            case preserveNeedRetainedBetaPacked [] g ModeP Required TMultOne TMatchability body arg appTy tree idx of
                                                Just (LiveNeedStep (TyLet KMultOne KMatchability (TyVar (EThere EHere)) (TyApp (TyVar (EThere EHere)) (TyVar EHere)) _ _) (TUOLet (Is MOne) MOOne _ _ _ _) (SCCons (UMult MOne) (UMult MOne) _ (SCCons (UMult MOne) (UMult MOne) _ SCNil)) NBeta, MultAppLet _ _ _ _ _ _ _ _ _ _) -> True
                                                _ -> False
                                        _ -> False
        specOk :: Bool
        specOk =
            case (Is [ETerm (TArr ModeP (TTm (EMatch Unmatchable)) TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability), ETerm TMatchability], Is (EApp (EVar (Succ Zero)) (EVar Zero)), Is (EVar (Succ Zero))) of
                (Is g, Is body, Is arg) ->
                    case Is (EApp (ELamR ModeP Specified TMultOne TMatchability body) arg) of
                        Is app ->
                            case TyAppR (TyLamR KMultOne KMatchability KMatchability (TyApp (TyVar (EThere EHere)) (TyVarR EHere))) (TyVar (EThere EHere)) of
                                appTy ->
                                    case (checkMultAppTree [] g app appTy, letIndexDec TMultOne body) of
                                        (Just (CheckedMultAppTree [UMult MOne, UMult MOne] tree), Just idx) ->
                                            case preserveNeedRetainedBetaPacked [] g ModeP Specified TMultOne TMatchability body arg appTy tree idx of
                                                Just (LiveNeedStep (TyLet KMultOne KMatchability (TyVar (EThere EHere)) (TyApp (TyVar (EThere EHere)) (TyVar EHere)) _ _) (TUOLet (Is MOne) MOOne _ _ _ _) (SCCons (UMult MOne) (UMult MOne) _ (SCCons (UMult MOne) (UMult MOne) _ SCNil)) NBeta, MultAppLet _ _ _ _ _ _ _ _ _ _) -> True
                                                _ -> False
                                        _ -> False
        depRefuseOk :: Bool
        depRefuseOk =
            case (Is [ETerm TMatchability], Is (ECoLam (TVar Zero) (TVar Zero) (EVar (Succ Zero))), Is (EVar Zero)) of
                (Is g, Is body, Is arg) ->
                    case Is (EApp (ELamR ModeP Required TMultMany TMatchability body) arg) of
                        Is app ->
                            let appTy = TyAppR (TyLamR KMultMany KMatchability (KCoArr (WRKBind (wfKTyLifted KMatchability)) (WRKBind (wfKTyLifted KMatchability)) (KVarR EHere (liftedResult KMatchability)) (KVarR EHere (liftedResult KMatchability)) KMatchability) (TyCoLam (WRKBind (wfKTyLifted KMatchability)) (WRKBind (wfKTyLifted KMatchability)) (KVarR EHere (liftedResult KMatchability)) (KVarR EHere (liftedResult KMatchability)) KMatchability (TyVarR (EThere EHere)))) (TyVar EHere)
                             in case checkMultAppTree [] g app appTy of
                                    Just (CheckedMultAppTree [UMult MMany] tree) ->
                                        isNothing (preserveNeedRetainedBetaPacked [] g ModeP Required TMultMany TMatchability body arg appTy tree LetIndexMany)
                                    _ -> False
     in reqOk && specOk && depRefuseOk

-- | Direct packed wrappers contract ordinary mixed-slot cases, retained cases, and matchability cases.
testNeedDirectCaseWrappers :: Bool
testNeedDirectCaseWrappers =
    let ordOk :: Bool
        ordOk =
            case (Is [MkDecl [] [MkCon [SEx (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))), SEq (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (MkEqn (TVar Zero) TMatchability), SField TMultOne (TVar (Succ Zero))]]], Is [ETerm TMatchability]) of
                (Is sig, Is g) ->
                    let decl :: LookupAlg [MkDecl [] [MkCon [SEx (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))), SEq (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (MkEqn (TVar Zero) TMatchability), SField TMultOne (TVar (Succ Zero))]]] Zero [] [MkCon [SEx (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))), SEq (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (MkEqn (TVar Zero) TMatchability), SField TMultOne (TVar (Succ Zero))]]
                        decl = LookupAlg LHere AlgInd
                        scrutTy = TyCon decl LHere KArgsNil (SlotsEx KMatchability (SlotsEq (CRefl KMatchability) (SlotsField KMatchability (TyVar EHere) SlotsNil)))
                        armTy =
                            TyTLam
                                wfKType
                                (KCoArr (WRKBind wfKType) (WRKBind wfKType) (KVarT EHere WKHeadSort) KMatchability (kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultOne (KVarT (EThere EHere) WKHeadSort) KMatchability))
                                ( TyCoLam
                                    (WRKBind wfKType)
                                    (WRKBind wfKType)
                                    (KVarT EHere WKHeadSort)
                                    KMatchability
                                    (kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultOne (KVarT (EThere EHere) WKHeadSort) KMatchability)
                                    ( TyLam
                                        KMultOne
                                        icrLifted
                                        (KVarT (EThere EHere) WKHeadSort)
                                        (TyCast (TyVar EHere) (CVar (EThere EHere)) (liftedResult KMatchability))
                                        (freshShiftedTy Zero TMatchability)
                                        (liftedResult KMatchability)
                                    )
                                )
                        grades = SlotMultsEx (SlotMultsEq (SlotMultsField MPOneL SlotMultsNil))
                        caseTy = TyCase KMultOne scrutTy decl KArgsNil (liftedResult KMatchability) (AltsCons grades armTy AltsNil)
                     in case (Is [TMatchability], Is [RANom (CoRefl TMatchability)], Is [EVar Zero], Is [ETLam ModeP (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (ECoLam (TVar Zero) TMatchability (ELam ModeP TMultOne (TVar (Succ Zero)) (ECast (EVar Zero) (CoVar (Succ Zero)))))]) of
                            (Is xs, Is kos, Is es, Is alts) ->
                                case checkMultAppTree sig g (ECase TMultOne (ECon Zero Zero [] [TagTy, TagCo, TagTm] xs kos es) TMatchability alts) caseTy of
                                    Just (CheckedMultAppTree [UMult MOne] tree) ->
                                        case preserveNeedCase sig g TMultOne Zero Zero [] [TagTy, TagCo, TagTm] xs kos es TMatchability alts caseTy tree (ReadyErased EraseTy (ReadyErased EraseCo (ReadyLazy LazyTm ReadyEnd))) LHere of
                                            LiveNeedStep (TyApp (TyCoApp (TyTApp _ KMatchability) (CRefl KMatchability)) (TyVar EHere)) _ (SCCons (UMult MOne) (UMult MOne) _ SCNil) (NCase _ LHere) -> True
                                            _ -> False
                                    _ -> False
        retOk :: Bool
        retOk =
            case (Is [MkDecl [] [MkCon [SField TMultOne TMatchability, SField TMultMany TMatchability]]], Is [ETerm TMatchability, ETerm TMatchability]) of
                (Is sig, Is g) ->
                    let decl :: LookupAlg [MkDecl [] [MkCon [SField TMultOne TMatchability, SField TMultMany TMatchability]]] Zero [] [MkCon [SField TMultOne TMatchability, SField TMultMany TMatchability]]
                        decl = LookupAlg LHere AlgInd
                        fields = FieldsOfCons (FieldsOfCons FieldsOfNil)
                        grades = FieldMultsCons MPOneL (FieldMultsCons MPOneL FieldMultsNil)
                        scrutTy = TyCon decl LHere KArgsNil (SlotsField KMatchability (TyVar EHere) (SlotsField KMatchability (TyVar (EThere EHere)) SlotsNil))
                        idxKind = KPro decl KArgsNil LHere fields (KFieldsCons KMatchability (KVarO EHere (liftedResult KMatchability)) (KFieldsCons KMatchability (KVarO (EThere EHere) (liftedResult KMatchability)) KFieldsNil))
                        armIdx = KPro decl KArgsNil LHere fields (KFieldsCons KMatchability (KVarO (EThere (EThere EHere)) (liftedResult KMatchability)) (KFieldsCons KMatchability (KVarO (EThere (EThere (EThere EHere))) (liftedResult KMatchability)) KFieldsNil))
                        matchIdx = KPro decl KArgsNil LHere fields (KFieldsCons KMatchability (KVarR (EThere EHere) (liftedResult KMatchability)) (KFieldsCons KMatchability (KVarR EHere (liftedResult KMatchability)) KFieldsNil))
                        armKind = KCoArr (WRKBind (wfKTyLifted (KCon LHere))) (WRKBind (wfKTyLifted (KCon LHere))) armIdx matchIdx KMatchability
                        armTy =
                            TyLamR
                                KMultOne
                                KMatchability
                                (KPi Refl KMultMany KMatchability armKind)
                                ( TyLamR
                                    KMultMany
                                    KMatchability
                                    armKind
                                    (TyCoLam (WRKBind (wfKTyLifted (KCon LHere))) (WRKBind (wfKTyLifted (KCon LHere))) armIdx matchIdx KMatchability (TyVarR (EThere (EThere EHere))))
                                )
                        caseTy = TyCaseR KMultOne scrutTy idxKind (CRefl idxKind) decl KArgsNil KMatchability (AltsRCons fields grades armTy AltsRNil)
                     in case (Is (TPro Zero Zero [] [TVar Zero, TVar (Succ Zero)]), Is [EVar Zero, EVar (Succ Zero)], Is [ELamR ModeP Required TMultOne TMatchability (ELamR ModeP Required TMultMany TMatchability (ECoLam (TPro Zero Zero [] [TVar (Succ (Succ Zero)), TVar (Succ (Succ (Succ Zero)))]) (TPro Zero Zero [] [TVar (Succ Zero), TVar Zero]) (EVar (Succ (Succ Zero)))))]) of
                            (Is idx, Is es, Is alts) ->
                                case checkMultAppTree sig g (ECaseR TMultOne idx (ECon Zero Zero [] [TagTm, TagTm] [] [] es) (CoRefl idx) TMatchability alts) caseTy of
                                    Just (CheckedMultAppTree [UMult MOne, UMult MMany] tree) ->
                                        case preserveNeedCaseR sig g TMultOne idx Zero Zero [] [TagTm, TagTm] [] [] es (CoRefl idx) TMatchability alts caseTy tree LHere of
                                            LiveNeedStep (TyCoApp (TyAppR (TyAppR _ (TyVar EHere)) (TyVar (EThere EHere))) (CRefl _)) _ (SCCons (UMult MOne) (UMult MOne) _ (SCCons (UMult MMany) (UMult MMany) _ SCNil)) (NCaseR _ LHere) -> True
                                            _ -> False
                                    _ -> False
        matchOk :: Bool
        matchOk =
            case (Is [ETerm TMatchability], Is (EVar Zero)) of
                (Is g, Is v) ->
                    let mTy = TyCaseMatch TyMatch (liftedResult KMatchability) (TyVar EHere) (TyVar EHere)
                        uTy = TyCaseMatch TyMatch (liftedResult KMatchability) (TyVar EHere) (TyVar EHere)
                        mUse = TUOCaseMatch (Is MOne) (TUOMatch (Is g)) (TUOVar (Is g) (Is Zero) EHere) (TUOVar (Is g) (Is Zero) EHere)
                        uUse = TUOCaseMatch (Is MOne) (TUOMatch (Is g)) (TUOVar (Is g) (Is Zero) EHere) (TUOVar (Is g) (Is Zero) EHere)
                     in case (preserveNeedCaseMatch [] g Matchable v v mTy mUse, preserveNeedCaseMatch [] g Unmatchable v v uTy uUse) of
                            (LiveNeedStep (TyVar EHere) (TUOVar _ _ EHere) _ (NCase _ LHere), LiveNeedStep (TyVar EHere) (TUOVar _ _ EHere) _ (NCase _ (LThere LHere))) -> True
                            _ -> False
        retGadtOk :: Bool
        retGadtOk =
            case (Is [MkDecl [] [MkCon [SEx (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))), SEq (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (MkEqn TMatchability TMatchability), SField TMultOne TMatchability]]], Is [ETerm TMatchability]) of
                (Is sig, Is g) ->
                    let decl = LookupAlg LHere AlgInd
                        grs = NonVanillaRetSlots (GRSEx (GRSEq (GRSField GRSNil))) HExHere
                        grades = SlotMultsEx (SlotMultsEq (SlotMultsField MPOneL SlotMultsNil))
                        scrutTy = TyCon decl LHere KArgsNil (SlotsEx KMatchability (SlotsEq (CRefl KMatchability) (SlotsField KMatchability (TyVar EHere) SlotsNil)))
                        idxKind = KTm (toIrrel scrutTy) (liftedResult (KCon LHere)) Refl
                        armCon = TyCon decl LHere KArgsNil (SlotsEx (KVarT (EThere (EThere EHere)) WKHeadSort) (SlotsEq (CVar (EThere EHere)) (SlotsField KMatchability (TyVarR EHere) SlotsNil)))
                        armIdx = KTm (TyCon decl LHere KArgsNil (SlotsEx KMatchability (SlotsEq (CRefl KMatchability) (SlotsField KMatchability (TyVar (EThere (EThere (EThere EHere)))) SlotsNil)))) (liftedResult (KCon LHere)) Refl
                        armMatch = KTm (toIrrel armCon) (liftedResult (KCon LHere)) Refl
                        armKind = KCoArr (WRKBind (wfKTyLifted (KCon LHere))) (WRKBind (wfKTyLifted (KCon LHere))) armIdx armMatch KMatchability
                        armTy =
                            TyTLam
                                wfKType
                                (KCoArr (WRKBind wfKType) (WRKBind wfKType) KMatchability KMatchability (KPi Refl KMultOne KMatchability armKind))
                                ( TyCoLam
                                    (WRKBind wfKType)
                                    (WRKBind wfKType)
                                    KMatchability
                                    KMatchability
                                    (KPi Refl KMultOne KMatchability armKind)
                                    ( TyLamR
                                        KMultOne
                                        KMatchability
                                        armKind
                                        (TyCoLam (WRKBind (wfKTyLifted (KCon LHere))) (WRKBind (wfKTyLifted (KCon LHere))) armIdx armMatch KMatchability (TyVarR (EThere EHere)))
                                    )
                                )
                        caseTy = TyCaseR KMultOne scrutTy idxKind (CRefl idxKind) decl KArgsNil KMatchability (AltsRConsGadt grs grades armTy AltsRNil)
                     in case ( Is (TTm (ECon Zero Zero [] [TagTy, TagCo, TagTm] [TMatchability] [RANom (CoRefl TMatchability)] [EVar Zero]))
                             , Is
                                [ ETLam
                                    ModeP
                                    (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))
                                    ( ECoLam
                                        TMatchability
                                        TMatchability
                                        ( ELamR
                                            ModeP
                                            Required
                                            TMultOne
                                            TMatchability
                                            ( ECoLam
                                                (TTm (ECon Zero Zero [] [TagTy, TagCo, TagTm] [TMatchability] [RANom (CoRefl TMatchability)] [EVar (Succ (Succ (Succ Zero)))]))
                                                (TTm (ECon Zero Zero [] [TagTy, TagCo, TagTm] [TVar (Succ (Succ Zero))] [RANom (CoVar (Succ Zero))] [EVar Zero]))
                                                (EVar (Succ Zero))
                                            )
                                        )
                                    )
                                ]
                             ) of
                            (Is idx, Is alts) ->
                                case checkMultAppTree sig g (ECaseR TMultOne idx (ECon Zero Zero [] [TagTy, TagCo, TagTm] [TMatchability] [RANom (CoRefl TMatchability)] [EVar Zero]) (CoRefl idx) TMatchability alts) caseTy of
                                    Just (CheckedMultAppTree [UMult MOne] tree) ->
                                        case preserveNeedCaseR sig g TMultOne idx Zero Zero [] [TagTy, TagCo, TagTm] [TMatchability] [RANom (CoRefl TMatchability)] [EVar Zero] (CoRefl idx) TMatchability alts caseTy tree LHere of
                                            LiveNeedStep (TyCoApp (TyAppR (TyCoApp (TyTApp _ KMatchability) (CRefl KMatchability)) (TyVar EHere)) (CRefl _)) _ (SCCons (UMult MOne) (UMult MOne) _ SCNil) (NCaseR _ LHere) -> True
                                            _ -> False
                                    _ -> False
     in ordOk && retOk && matchOk && retGadtOk

-- | Deep binder-crossing dereference steps One and Many lets across NCLet and NCLetRhs.
testNeedDeepDeref :: Bool
testNeedDeepDeref =
    case Is [ETerm oneBetaArrow, ETerm TMatchability] of
        Is g ->
            let kindOne = kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultOne KMatchability KMatchability
                valTy :: HasType [] [ETerm oneBetaArrow, ETerm TMatchability] oneBetaBody oneBetaArrow
                valTy = TyLam KMultOne icrLifted KMatchability (TyApp (TyVar (EThere EHere)) (TyVar EHere)) (FreshTyFlag Zero TMatchability Refl) (liftedResult KMatchability)
             in case checkMultAppTree [] g oneBetaBody valTy of
                    Just (CheckedMultAppTree [UMult MOne, UZero] valTree) ->
                        let oneLetOk =
                                case (Is (ELet TMultOne TMatchability (EVar (Succ (Succ Zero))) (EApp (EVar (Succ Zero)) (EVar Zero))), Is (NCLet (RVar (Succ (Succ Zero))) (NCApp NCHole (RVar Zero)))) of
                                    (Is body1, Is q1) ->
                                        case (letIndexDec TMultOne (EApp (EVar (Succ Zero)) (EVar Zero)), letIndexDec TMultOne body1) of
                                            (Just idxInner, Just idxOuter) ->
                                                let body1Ty =
                                                        TyLet
                                                            KMultOne
                                                            KMatchability
                                                            (TyVar (EThere (EThere EHere)))
                                                            (TyApp (TyVar (EThere EHere)) (TyVar EHere))
                                                            (FreshTyFlag Zero TMatchability Refl)
                                                            idxInner
                                                 in case checkTypedUsage [] (ETerm oneBetaArrow : g) body1 body1Ty of
                                                        Just (CheckedTypedUsage [UMult MOne, UZero, UMult MOne] body1Use) ->
                                                            case preserveNeedDeepDeref
                                                                []
                                                                g
                                                                oneBetaArrow
                                                                oneBetaBody
                                                                body1
                                                                q1
                                                                (DFocusLet (DFocusApp (DFocusVar (Succ Zero))))
                                                                (NCRLet (NCRApp NCRHole))
                                                                (TyLet KMultOne kindOne valTy body1Ty (FreshTyFlag Zero TMatchability Refl) idxOuter)
                                                                valTree
                                                                body1Use
                                                                (SUMult SMRefl)
                                                                RVLam of
                                                                Just (NeedBodyStep _ (NeedBodySpent (SpentOneBody RVLam _ (NeedBodyLive _))) (SCCons (UMult MOne) (UMult MOne) _ (SCCons (UMult MOne) (UMult MOne) _ SCNil)) (NDeref _ RVLam _)) -> True
                                                                _ -> False
                                                        _ -> False
                                            _ -> False
                            oneLetRhsOk =
                                case (Is (ELet TMultOne TMatchability (EApp (EVar Zero) (EVar (Succ (Succ Zero)))) (EVar Zero)), Is (NCLetRhs (NCApp NCHole (RVar (Succ (Succ Zero)))) NCHole)) of
                                    (Is body2, Is q2) ->
                                        case (letIndexDec TMultOne (EVar Zero), letIndexDec TMultOne body2) of
                                            (Just idxInner, Just idxOuter) ->
                                                let body2Ty =
                                                        TyLet
                                                            KMultOne
                                                            KMatchability
                                                            (TyApp (TyVar EHere) (TyVar (EThere (EThere EHere))))
                                                            (TyVar EHere)
                                                            (FreshTyFlag Zero TMatchability Refl)
                                                            idxInner
                                                 in case checkTypedUsage [] (ETerm oneBetaArrow : g) body2 body2Ty of
                                                        Just (CheckedTypedUsage [UMult MOne, UZero, UMult MOne] body2Use) ->
                                                            case preserveNeedDeepDeref
                                                                []
                                                                g
                                                                oneBetaArrow
                                                                oneBetaBody
                                                                body2
                                                                q2
                                                                (DFocusLetRhs (DFocusApp (DFocusVar Zero)) LetSpineVar)
                                                                (NCRLetRhs (NCRApp NCRHole) NCRHole)
                                                                (TyLet KMultOne kindOne valTy body2Ty (FreshTyFlag Zero TMatchability Refl) idxOuter)
                                                                valTree
                                                                body2Use
                                                                (SUMult SMRefl)
                                                                RVLam of
                                                                Just (NeedBodyStep _ (NeedBodySpent (SpentOneBody RVLam _ (NeedBodyLive _))) (SCCons (UMult MOne) (UMult MOne) _ (SCCons (UMult MOne) (UMult MOne) _ SCNil)) (NDeref _ RVLam _)) -> True
                                                                _ -> False
                                                        _ -> False
                                            _ -> False
                            manyLetOk =
                                case (Is (ELet TMultOne TMatchability (EApp (EVar Zero) (EVar (Succ (Succ Zero)))) (EApp (EVar (Succ Zero)) (EVar Zero))), Is (NCLet (RApp (RVar Zero) (RVar (Succ (Succ Zero)))) (NCApp NCHole (RVar Zero)))) of
                                    (Is body3, Is q3) ->
                                        case letIndexDec TMultOne (EApp (EVar (Succ Zero)) (EVar Zero)) of
                                            Just idxInner ->
                                                let body3Ty =
                                                        TyLet
                                                            KMultOne
                                                            KMatchability
                                                            (TyApp (TyVar EHere) (TyVar (EThere (EThere EHere))))
                                                            (TyApp (TyVar (EThere EHere)) (TyVar EHere))
                                                            (FreshTyFlag Zero TMatchability Refl)
                                                            idxInner
                                                 in case checkTypedUsage [] (ETerm oneBetaArrow : g) body3 body3Ty of
                                                        Just (CheckedTypedUsage [UMult MMany, UZero, UMult MOne] body3Use) ->
                                                            case preserveManyNeedDeepDeref
                                                                []
                                                                g
                                                                oneBetaArrow
                                                                oneBetaBody
                                                                body3
                                                                q3
                                                                (DFocusLet (DFocusApp (DFocusVar (Succ Zero))))
                                                                (NCRLet (NCRApp NCRHole))
                                                                (TyLet KMultMany kindOne valTy body3Ty (FreshTyFlag Zero TMatchability Refl) LetIndexMany)
                                                                valTree
                                                                body3Use
                                                                RVLam of
                                                                Just (LiveNeedStep _ (TUOLet _ MOMany _ _ _ _) (SCCons (UMult MMany) (UMult MMany) _ (SCCons (UMult MOne) (UMult MOne) _ SCNil)) (NDeref _ RVLam _)) -> True
                                                                _ -> False
                                                        _ -> False
                                            Nothing -> False
                         in oneLetOk && oneLetRhsOk && manyLetOk
                    _ -> False

-- | Spent One cells propagate through NeedEvalUse congruences and refute re-demand.
testNeedEvalCongruencesAndSpentRefutation :: Bool
testNeedEvalCongruencesAndSpentRefutation =
    let refuteSpentEvalFocus ::
            LetBodySpine Zero body q ->
            NeedCtxReady q ->
            NeedEvalUse sig (ETerm dom : g) body r (UZero : d) ->
            Void
        refuteSpentEvalFocus = spentOneEvalNotDemanded
     in case (Is [ETerm oneBetaArrow, ETerm TMatchability], Is (EApp (EVar Zero) (EVar (Succ (Succ Zero))))) of
            (Is g, Is body0) ->
                let kindOne = kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultOne KMatchability KMatchability
                    valTy :: HasType [] [ETerm oneBetaArrow, ETerm TMatchability] oneBetaBody oneBetaArrow
                    valTy = TyLam KMultOne icrLifted KMatchability (TyApp (TyVar (EThere EHere)) (TyVar EHere)) (FreshTyFlag Zero TMatchability Refl) (liftedResult KMatchability)
                 in case checkMultAppTree [] g oneBetaBody valTy of
                        Just (CheckedMultAppTree [UMult MOne, UZero] valTree) ->
                            case letIndexDec TMultOne body0 of
                                Just idx0 ->
                                    let body0Ty = TyApp (TyVar EHere) (TyVar (EThere (EThere EHere)))
                                     in case checkTypedUsage [] (ETerm oneBetaArrow : g) body0 body0Ty of
                                            Just (CheckedTypedUsage [UMult MOne, UZero, UMult MOne] body0Use) ->
                                                case preserveNeedDeepDeref
                                                    []
                                                    g
                                                    oneBetaArrow
                                                    oneBetaBody
                                                    body0
                                                    (NCApp NCHole (RVar (Succ (Succ Zero))))
                                                    (DFocusApp (DFocusVar Zero))
                                                    (NCRApp NCRHole)
                                                    (TyLet KMultOne kindOne valTy body0Ty (FreshTyFlag Zero TMatchability Refl) idx0)
                                                    valTree
                                                    body0Use
                                                    (SUMult SMRefl)
                                                    RVLam of
                                                    Just spentStep@(NeedBodyStep (TyLet _ _ _ body1Ty fresh1 _) (NeedBodySpent (SpentOneBody RVLam _ (NeedBodyLive body1Use))) _ _) ->
                                                        let evalStep0 = bodyToEvalStep spentStep
                                                            armUse = TUOVar (Is g) (Is (Succ Zero)) (EThere EHere)
                                                            caseMatchCongOk =
                                                                case preserveNeedEvalCaseMatch MOne (liftedResult KMatchability) (TyVar (EThere EHere)) (TyVar (EThere EHere)) armUse armUse evalStep0 of
                                                                    NeedEvalStep _ (NEUCaseMatch _ (NEUSpent RVLam _ _) _ _) (SCCons (UMult MOne) (UMult MOne) _ (SCCons (UMult MMany) (UMult MMany) _ SCNil)) (NCaseScrut (NDeref _ RVLam _)) -> True
                                                                    _ -> False
                                                            spentBodyStepOk =
                                                                case (matchNeedBodyType [] (ETerm oneBetaArrow : g) (EApp (shiftE Zero oneBetaBody) (EVar (Succ (Succ Zero)))) (NeedBodyLive body1Use) body1Ty, letIndexDec TMultOne (EApp (EVar (Succ (Succ Zero))) (EVar Zero)), letIndexDec TMultOne (ELet TMultOne TMatchability (EVar (Succ (Succ Zero))) (EApp (EVar (Succ (Succ Zero))) (EVar Zero)))) of
                                                                    (Just Refl, Just innerBetaIdx, Just outerSpentIdx) ->
                                                                        case preserveNeedEvalLetBodySpent kindOne valTy RVLam fresh1 outerSpentIdx (evalTypedNeedStep (TNSBeta KMatchability body1Ty body1Use innerBetaIdx)) of
                                                                            NeedEvalStep _ (NEUSpent RVLam _ (NEULive (TUOLet _ MOOne _ _ _ _))) (SCCons (UMult MOne) (UMult MOne) _ (SCCons (UMult MOne) (UMult MOne) _ SCNil)) (NLetBody NBeta) -> True
                                                                            _ -> False
                                                                    _ -> False
                                                         in seq refuteSpentEvalFocus (caseMatchCongOk && spentBodyStepOk)
                                                    _ -> False
                                            _ -> False
                                Nothing -> False
                        _ -> False

-- | Unified multi-step preservation chains NUnbox, retained NBeta, NDeref, and spent NLetBody to a sound Answer.
testTypedNeedPreserveStar :: Bool
testTypedNeedPreserveStar =
    case ( Is [ETerm twoOneArrows, ETerm TMatchability]
         , Is (ELam ModeP TMultOne TMatchability (ELam ModeP TMultOne TMatchability (EApp (EApp (EVar (Succ (Succ Zero))) (EVar (Succ Zero))) (EVar Zero))))
         ) of
        (Is g, Is twoArgFn) ->
            case Is (EApp (ELamR ModeP Required TMultOne twoOneArrows (EApp (EVar Zero) (EVar (Succ (Succ (Succ Zero)))))) (shiftE Zero twoArgFn)) of
                Is tLamBody ->
                    case Is (ETApp (ETLam ModeP (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) tLamBody) TMatchability) of
                        Is e0 ->
                            let kindTwo = kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultOne KMatchability (kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultOne KMatchability KMatchability)
                                twoArgTy :: HasType [] [ETerm twoOneArrows, ETerm TMatchability] (ELam ModeP TMultOne TMatchability (ELam ModeP TMultOne TMatchability (EApp (EApp (EVar (Succ (Succ Zero))) (EVar (Succ Zero))) (EVar Zero)))) twoOneArrows
                                twoArgTy =
                                    TyLam
                                        KMultOne
                                        icrLifted
                                        KMatchability
                                        ( TyLam
                                            KMultOne
                                            icrLifted
                                            KMatchability
                                            (TyApp (TyApp (TyVar (EThere (EThere EHere))) (TyVar (EThere EHere))) (TyVar EHere))
                                            (FreshTyFlag Zero TMatchability Refl)
                                            (liftedResult KMatchability)
                                        )
                                        (FreshTyFlag Zero oneBetaArrow Refl)
                                        (liftedResult (kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultOne KMatchability KMatchability))
                                tLamBodyTy :: HasType [] (EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) : [ETerm twoOneArrows, ETerm TMatchability]) (EApp (ELamR ModeP Required TMultOne twoOneArrows (EApp (EVar Zero) (EVar (Succ (Succ (Succ Zero)))))) (shiftE Zero (ELam ModeP TMultOne TMatchability (ELam ModeP TMultOne TMatchability (EApp (EApp (EVar (Succ (Succ Zero))) (EVar (Succ Zero))) (EVar Zero)))))) oneBetaArrow
                                tLamBodyTy =
                                    TyApp
                                        (TyLamR KMultOne kindTwo (kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultOne KMatchability KMatchability) (TyApp (TyVarR EHere) (TyVar (EThere (EThere (EThere EHere))))))
                                        ( TyLam
                                            KMultOne
                                            icrLifted
                                            KMatchability
                                            ( TyLam
                                                KMultOne
                                                icrLifted
                                                KMatchability
                                                (TyApp (TyApp (TyVar (EThere (EThere (EThere EHere)))) (TyVar (EThere EHere))) (TyVar EHere))
                                                (FreshTyFlag Zero TMatchability Refl)
                                                (liftedResult KMatchability)
                                            )
                                            (FreshTyFlag Zero oneBetaArrow Refl)
                                            (liftedResult (kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultOne KMatchability KMatchability))
                                        )
                             in case (checkMultAppTree [] (EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) : g) tLamBody tLamBodyTy, checkMultAppTree [] g twoArgFn twoArgTy) of
                                    (Just (CheckedMultAppTree [UZero, UMult MOne, UMult MOne] tLamTree), Just (CheckedMultAppTree [UMult MOne, UZero] valTree)) ->
                                        case preserveNeedTAppBetaTree @ModeP [] g (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMatchability tLamBody KMatchability tLamBodyTy tLamTree of
                                            Just unboxLive ->
                                                let retBodyTy :: HasType [] (ERet twoOneArrows : [ETerm twoOneArrows, ETerm TMatchability]) (EApp (EVar Zero) (EVar (Succ (Succ Zero)))) oneBetaArrow
                                                    retBodyTy = TyApp (TyVarR EHere) (TyVar (EThere (EThere EHere)))
                                                    retBodyUse :: TypedUsageOk [] (ERet twoOneArrows : [ETerm twoOneArrows, ETerm TMatchability]) (EApp (EVar Zero) (EVar (Succ (Succ Zero)))) oneBetaArrow [UMult MOne, UZero, UMult MOne]
                                                    retBodyUse = TUOApp (Is MOne) MOOne (TUOVarR (Is (ERet twoOneArrows : g)) (Is Zero) EHere) (TUOVar (Is (ERet twoOneArrows : g)) (Is (Succ (Succ Zero))) (EThere (EThere EHere)))
                                                    valUse = multTreeUsage valTree
                                                 in case letIndexDec TMultOne (EApp (EVar Zero) (EVar (Succ (Succ Zero)))) of
                                                        Just idx1 ->
                                                            let step0 = TNSUnboxTree unboxLive
                                                                step1 =
                                                                    TNSBetaR
                                                                        (Is MOne)
                                                                        (Is oneBetaArrow)
                                                                        (Is twoArgFn)
                                                                        KMultOne
                                                                        kindTwo
                                                                        retBodyTy
                                                                        twoArgTy
                                                                        MOOne
                                                                        retBodyUse
                                                                        (SUMult SMRefl)
                                                                        valUse
                                                                        (FreshTyFlag Zero oneBetaArrow Refl)
                                                                        idx1
                                                             in case typedNeedPreserve step1 of
                                                                    (NeedEvalState e2Ty@(TyLet _ _ _ e2BodyTy _ _) _ _, _) ->
                                                                        case checkTypedUsage [] (ETerm twoOneArrows : g) (EApp (EVar Zero) (EVar (Succ (Succ Zero)))) e2BodyTy of
                                                                            Just (CheckedTypedUsage [UMult MOne, UZero, UMult MOne] e2BodyUse) ->
                                                                                case preserveNeedDeepDeref
                                                                                    []
                                                                                    g
                                                                                    twoOneArrows
                                                                                    twoArgFn
                                                                                    (EApp (EVar Zero) (EVar (Succ (Succ Zero))))
                                                                                    (NCApp NCHole (RVar (Succ (Succ Zero))))
                                                                                    (DFocusApp (DFocusVar Zero))
                                                                                    (NCRApp NCRHole)
                                                                                    e2Ty
                                                                                    valTree
                                                                                    e2BodyUse
                                                                                    (SUMult SMRefl)
                                                                                    RVLam of
                                                                                    Just derefStep@(NeedBodyStep (TyLet _ _ _ e3BodyTy e3Fresh _) (NeedBodySpent (SpentOneBody RVLam _ (NeedBodyLive e3BodyUse))) derefSub _) ->
                                                                                        case (matchNeedBodyType [] (ETerm twoOneArrows : g) (EApp (shiftE Zero twoArgFn) (EVar (Succ (Succ Zero)))) (NeedBodyLive e3BodyUse) e3BodyTy, sameLenR (typedUsageLen e3BodyUse), letIndexDec TMultOne (ELam ModeP TMultOne TMatchability (EApp (EApp (EVar (Succ (Succ (Succ Zero)))) (EVar (Succ Zero))) (EVar Zero))), letIndexDec TMultOne (ELet TMultOne TMatchability (EVar (Succ (Succ Zero))) (ELam ModeP TMultOne TMatchability (EApp (EApp (EVar (Succ (Succ (Succ Zero)))) (EVar (Succ Zero))) (EVar Zero))))) of
                                                                                            (Just Refl, Is (_ : d3), Just innerIdx, Just outerIdx) ->
                                                                                                let step2 = TNSDerefOne derefStep
                                                                                                    step3 =
                                                                                                        TNSLetBodySpent
                                                                                                            kindTwo
                                                                                                            twoArgTy
                                                                                                            RVLam
                                                                                                            e3Fresh
                                                                                                            outerIdx
                                                                                                            (TNSBeta KMatchability e3BodyTy e3BodyUse innerIdx)
                                                                                                 in case typedNeedPreserve step3 of
                                                                                                        (finalSt@(NeedEvalState _ _ finalStepSub), _) ->
                                                                                                            let trace =
                                                                                                                    TNTCons
                                                                                                                        step0
                                                                                                                        ( TNTCons
                                                                                                                            step1
                                                                                                                            ( TNTCons
                                                                                                                                step2
                                                                                                                                (TNTCons step3 (TNTNil finalSt) (subCtxRefl d3))
                                                                                                                                derefSub
                                                                                                                            )
                                                                                                                            (subCtxRefl [UMult MOne, UMult MOne])
                                                                                                                        )
                                                                                                                        (subCtxRefl [UMult MOne, UMult MOne])
                                                                                                             in case typedNeedPreserveStar trace of
                                                                                                                    (NeedEvalState _ (NEUSpent RVLam _ (NEULive (TUOLet _ MOOne _ _ _ _))) (SCCons (UMult MOne) (UMult MOne) _ (SCCons (UMult MOne) (UMult MOne) _ SCNil)), edges) ->
                                                                                                                        case (finalStepSub, needSound (eraseTerm e0) (RLet (eraseTerm twoArgFn) (RLet (RVar (Succ (Succ Zero))) (RLam (RApp (RApp (RVar (Succ (Succ (Succ Zero)))) (RVar (Succ Zero))) (RVar Zero))))) edges (AnsLet (AnsLet (AnsVal RVLam)))) of
                                                                                                                            (_, NeedSoundResult _ RVLam _) -> True
                                                                                                                    _ -> False
                                                                                            _ -> False
                                                                                    _ -> False
                                                                            _ -> False
                                                        Nothing -> False
                                            Nothing -> False
                                    _ -> False

-- | Full 27-constructor MultAppTree recovery and spent One-let lifting under NeedEvalUse.
testRecoverFullMultAppTreeAndSpentLift :: Bool
testRecoverFullMultAppTreeAndSpentLift =
    let
        -- 1. Recover ordinary ECase and nested ESizeOrdLam via recoverFullMultAppTree.
        caseRecoverOk =
            case ( Is [MkDecl [] [MkCon [SField TMultOne TMatchability]]]
                 , Is (ECase TMultOne (ECon Zero Zero [] [TagTm] [] [] [EMatch Matchable]) TMatchability [ELam ModeP TMultOne TMatchability (EVar Zero)])
                 ) of
                (Is sig, Is eCase) ->
                    case checkClosed sig eCase of
                        Just (Checked _ _ caseTy) ->
                            case checkTypedUsage sig [] eCase caseTy of
                                Just (CheckedTypedUsage [] caseUse) ->
                                    case recoverFullMultAppTree sig [] eCase EmptyCtx caseTy caseUse of
                                        Just (MultAppOrdCase _ MOne Zero _ [] _ _ MOOne _ _ _) -> True
                                        _ -> False
                                _ -> False
                        Nothing -> False
        nestedOrderRecoverOk =
            case Is (ELam ModeP TMultOne TMatchability (ESizeOrdLam (TSizeLt SortSize TSize0 (TSizeUp TSize0)) (EVar (Succ Zero)))) of
                Is lamExpr ->
                    case checkClosed [] lamExpr of
                        Just (Checked _ _ lamTy) ->
                            case checkTypedUsage [] [] lamExpr lamTy of
                                Just (CheckedTypedUsage [] lamUse) ->
                                    case recoverFullMultAppTree [] [] lamExpr EmptyCtx lamTy lamUse of
                                        Just (MultAppLam _ _ _ _ _ _ _ bodyTree _) -> case bodyTree of
                                            MultAppOrderLam _ _ _ -> True
                                            _ -> False
                                        _ -> False
                                _ -> False
                        Nothing -> False
        absurdBudgetOk =
            case ( Is
                    [ ECoer
                        (TArr ModeP (TTm (EMatch Matchable)) TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability)
                        (TArr ModeP (TTm (EMatch Unmatchable)) TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability)
                    , ETerm TMatchability
                    ]
                 , Is (EAbsurd TMatchability (CoVar Zero))
                 ) of
                (Is gAbs, Is absExpr) ->
                    let kL = kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultOne KMatchability KMatchability
                        kR = kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultOne KMatchability KMatchability
                        wfAbs = ExtendCtx (NomEntry kL kR) (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult KMatchability))) EmptyCtx)
                        absTy :: HasType [] [ECoer (TArr ModeP (TTm (EMatch Matchable)) TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability) (TArr ModeP (TTm (EMatch Unmatchable)) TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability), ETerm TMatchability] (EAbsurd TMatchability (CoVar Zero)) TMatchability
                        absTy = TyAbsurd (CVar EHere) (ApartArrMatch (NeqLt ltZeroSucc)) (liftedResult KMatchability)
                        widenedUse =
                            TUOAbsurd
                                (CVar EHere)
                                (ApartArrMatch (NeqLt ltZeroSucc))
                                (BFCCons UZero BFZero (BFCCons (UMult MOne) (BFMult MOne) BFCNil))
                                ( SameLenCons
                                    ( ECoer
                                        (TArr ModeP (TTm (EMatch Matchable)) TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability)
                                        (TArr ModeP (TTm (EMatch Unmatchable)) TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability)
                                    )
                                    UZero
                                    (SameLenCons (ETerm TMatchability) (UMult MOne) SameLenNil)
                                )
                     in case recoverMultTreeBudget [] gAbs absExpr wfAbs absTy widenedUse of
                            Just (RecoveredMultTree (MultAppAbsurd _ _ _ _) (SCCons _ UZero _ (SCCons _ (UMult MOne) _ SCNil))) -> True
                            _ -> False
        -- 2. Spent One-let lifting out of EApp, ECaseMatch, and EIntAdd.
        spentLiftOk =
            let spentAppOk =
                    case (Is (ELam ModeP TMultOne TMatchability (EVar Zero)), Is (EVar Zero)) of
                        (Is valExpr, Is innerBody) ->
                            let kindOne = kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultOne KMatchability KMatchability
                                valTy :: HasType [] [] (ELam ModeP TMultOne TMatchability (EVar Zero)) oneBetaArrow
                                valTy = TyLam KMultOne icrLifted KMatchability (TyVar EHere) (FreshTyFlag Zero TMatchability Refl) (liftedResult KMatchability)
                                innerTy :: HasType [] [ETerm oneBetaArrow] (EVar Zero) oneBetaArrow
                                innerTy = TyVar EHere
                             in case (checkMultAppTree [] [] valExpr valTy, letIndexDec TMultOne innerBody) of
                                    (Just (CheckedMultAppTree [] valTree), Just idx0) ->
                                        let letTy = TyLet KMultOne kindOne valTy innerTy (FreshTyFlag Zero oneBetaArrow Refl) idx0
                                            innerUse = TUOVar (Is [ETerm oneBetaArrow]) (Is Zero) EHere
                                         in case preserveNeedDeepDerefEval [] [] oneBetaArrow valExpr innerBody NCHole (DFocusVar Zero) NCRHole letTy valTree (NEULive innerUse) (SUMult SMRefl) RVLam of
                                                Just (NeedEvalStep (TyLet KMultOne _ _ body1Ty fresh1 idx1) (NEUSpent rv _ body1Use) _ _) ->
                                                    case (matchNeedEvalType [] [ETerm oneBetaArrow] (shiftE Zero valExpr) (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult kindOne))) EmptyCtx) body1Ty body1Use, checkMultAppTree [] [] (EMatch Matchable) (TyMatch :: HasType [] [] (EMatch Matchable) TMatchability)) of
                                                        (Just Refl, Just (CheckedMultAppTree [] argTree)) ->
                                                            case preserveNeedLiftSpentApp [] [] oneBetaArrow (shiftE Zero valExpr) (EMatch Matchable) TMatchability MOne MOOne kindOne valTy rv body1Ty fresh1 idx1 Refl body1Use TyMatch argTree of
                                                                Just (NeedEvalStep _ (NEUSpent RVLam _ (NEUApp (Is MOne) MOOne _ _)) SCNil NLiftApp) -> True
                                                                _ -> False
                                                        _ -> False
                                                _ -> False
                                    _ -> False
                spentMatchOk =
                    case (Is (EMatch Matchable), Is (EVar Zero)) of
                        (Is valExpr, Is innerBody) ->
                            let valTy :: HasType [] [] (EMatch Matchable) TMatchability
                                valTy = TyMatch
                                innerTy :: HasType [] [ETerm TMatchability] (EVar Zero) TMatchability
                                innerTy = TyVar EHere
                             in case (checkMultAppTree [] [] valExpr valTy, letIndexDec TMultOne innerBody) of
                                    (Just (CheckedMultAppTree [] valTree), Just idx0) ->
                                        let letTy = TyLet KMultOne KMatchability valTy innerTy (FreshTyFlag Zero TMatchability Refl) idx0
                                            innerUse = TUOVar (Is [ETerm TMatchability]) (Is Zero) EHere
                                         in case preserveNeedDeepDerefEval [] [] TMatchability valExpr innerBody NCHole (DFocusVar Zero) NCRHole letTy valTree (NEULive innerUse) (SUMult SMRefl) (RVCon ReadyEnd) of
                                                Just (NeedEvalStep (TyLet KMultOne _ _ body1Ty fresh1 idx1) (NEUSpent rv _ body1Use) _ _) ->
                                                    case (matchNeedEvalType [] [ETerm TMatchability] (shiftE Zero valExpr) (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult KMatchability))) EmptyCtx) body1Ty body1Use, checkMultAppTree [] [] (EMatch Unmatchable) (TyMatch :: HasType [] [] (EMatch Unmatchable) TMatchability)) of
                                                        (Just Refl, Just (CheckedMultAppTree [] armTree)) ->
                                                            case preserveNeedLiftSpentCaseMatch [] [] TMatchability (shiftE Zero valExpr) TMatchability (EMatch Unmatchable) (EMatch Unmatchable) MOne (liftedResult KMatchability) TyMatch TyMatch armTree armTree KMatchability valTy rv body1Ty fresh1 idx1 Refl body1Use of
                                                                Just (NeedEvalStep _ (NEUSpent (RVCon ReadyEnd) _ (NEUCaseMatch (Is MOne) _ _ _)) SCNil NLiftCase) -> True
                                                                _ -> False
                                                        _ -> False
                                                _ -> False
                                    _ -> False
                spentAddOk =
                    case ( Is (ELit (LInt (Nonnegative (B1 BZero))))
                         , Is (EMatch Matchable)
                         , Is (ECaseMatch (EVar Zero) (TPrim PInt) (ELit (LInt (Nonnegative (B1 BZero)))) (ELit (LInt (Nonnegative (B1 BZero)))))
                         ) of
                        (Is lit1, Is valExpr, Is innerBody) ->
                            let valTy :: HasType [] [] (EMatch Matchable) TMatchability
                                valTy = TyMatch
                                litTy :: HasType [] [] (ELit (LInt (Nonnegative (B1 BZero)))) (TPrim PInt)
                                litTy = TyLit
                                innerTy :: HasType [] [ETerm TMatchability] (ECaseMatch (EVar Zero) (TPrim PInt) (ELit (LInt (Nonnegative (B1 BZero)))) (ELit (LInt (Nonnegative (B1 BZero))))) (TPrim PInt)
                                innerTy = TyCaseMatch (TyVar EHere) (primitiveResult PInt) TyLit TyLit
                             in case (checkMultAppTree [] [] valExpr valTy, letIndexDec TMultOne innerBody, checkMultAppTree [] [] lit1 litTy) of
                                    (Just (CheckedMultAppTree [] valTree), Just idx0, Just (CheckedMultAppTree [] litTree)) ->
                                        let letTy = TyLet KMultOne KMatchability valTy innerTy (FreshTyFlag Zero (TPrim PInt) Refl) idx0
                                            innerUse = TUOCaseMatch (Is MOne) (TUOVar (Is [ETerm TMatchability]) (Is Zero) EHere) (TUOLit (Is [ETerm TMatchability])) (TUOLit (Is [ETerm TMatchability]))
                                         in case preserveNeedDeepDerefEval [] [] TMatchability valExpr innerBody (NCCase NCHole [eraseTerm lit1, eraseTerm lit1]) (DFocusCaseMatch (DFocusVar Zero)) (NCRCase NCRHole) letTy valTree (NEULive innerUse) (SUMult SMRefl) (RVCon ReadyEnd) of
                                                Just (NeedEvalStep (TyLet KMultOne _ _ body1Ty fresh1 idx1) (NEUSpent rv _ body1Use) _ _) ->
                                                    case matchNeedEvalType [] [ETerm TMatchability] (ECaseMatch (shiftE Zero valExpr) (TPrim PInt) lit1 lit1) (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult KMatchability))) EmptyCtx) body1Ty body1Use of
                                                        Just Refl ->
                                                            case preserveNeedLiftSpentIntAddLeft [] [] TMatchability (ECaseMatch (shiftE Zero valExpr) (TPrim PInt) lit1 lit1) lit1 litTy litTree KMatchability valTy rv body1Ty fresh1 idx1 Refl body1Use of
                                                                Just (NeedEvalStep _ (NEUSpent (RVCon ReadyEnd) _ (NEUIntAddLeft _ _)) SCNil NLiftIntAddLeft) -> True
                                                                _ -> False
                                                        Nothing -> False
                                                _ -> False
                                    _ -> False
             in spentAppOk && spentMatchOk && spentAddOk
     in
        caseRecoverOk && nestedOrderRecoverOk && absurdBudgetOk && spentLiftOk

-- | Small helper building a fuel bound @Nat@ for automatic multi-step evaluation.
autoFuel :: Nat
autoFuel =
    let f5 = Succ (Succ (Succ (Succ (Succ Zero))))
        f10 = Succ (Succ (Succ (Succ (Succ f5))))
        f20 = Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ f10)))))))))
     in Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ f20)))))))))

-- | Fully automatic closed call-by-need evaluation: higher-order linear, retained, and polymorphic unbox.
testEvalClosedAutoHigherOrder :: Bool
testEvalClosedAutoHigherOrder =
    case Is
        ( EApp
            ( EApp
                ( ECoApp
                    ( ECoLam
                        TMatchability
                        TMatchability
                        ( ETApp
                            ( ETLam
                                ModeP
                                (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))
                                (ELamR ModeP Required TMultOne twoOneArrows (EApp (EVar Zero) (EMatch Matchable)))
                            )
                            TMatchability
                        )
                    )
                    (CoRefl TMatchability)
                )
                ( ELam
                    ModeP
                    TMultOne
                    TMatchability
                    (ELam ModeP TMultOne TMatchability (ECaseMatch (EVar (Succ Zero)) TMatchability (EVar Zero) (EVar Zero)))
                )
            )
            ( EApp
                (ETApp (ETLam ModeP (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TMultiplicity) (ELam ModeP (TVar Zero) TMatchability (EVar Zero))) TMultOne)
                (EMatch Unmatchable)
            )
        ) of
        Is progA ->
            case checkClosed [] progA of
                Just (Checked _ _ progATy) ->
                    case evalClosedMultAppTree [] progA autoFuel progATy of
                        Just (NARAnswer _ _ _ _ (AnsLet (AnsLet (AnsLet (AnsLet (AnsVal (RVCon ReadyEnd)))))) (NeedSoundResult _ (RVCon ReadyEnd) _)) -> True
                        _ -> False
                Nothing -> False

-- | Fully automatic closed call-by-need evaluation: strict SPrimField, NIntAddValues, NCase, NCaseLit, and ECaseSolo.
testEvalClosedAutoStrictCaseSolo :: Bool
testEvalClosedAutoStrictCaseSolo =
    case ( Is [MkDecl [] [MkCon [SPrimField PInt, SField TMultOne TMatchability]]]
         , Is
            ( ECase
                TMultOne
                ( ECon
                    Zero
                    Zero
                    []
                    [TagPrim, TagTm]
                    []
                    []
                    [ EIntAdd Int64Bits (ELit (LInt (Nonnegative (B1 BZero)))) (ELit (LInt (Nonnegative (B1 BZero))))
                    , EMatch Matchable
                    ]
                )
                TMatchability
                [ ELam
                    ModeP
                    TMultMany
                    (TArr ModeP unmatchableTy TMultMany (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepScalar SIntRep)) TMatchability (TPrim PInt))
                    ( ELam
                        ModeP
                        TMultOne
                        TMatchability
                        ( ECaseLit
                            (EApp (EVar (Succ Zero)) (EMatch Matchable))
                            TMatchability
                            [LInt (Nonnegative (B2 BZero))]
                            [ECaseSolo (ESolo (EVar (Succ Zero))) (ELam ModeP TMultOne TMatchability (EVar Zero))]
                            (EVar (Succ Zero))
                        )
                    )
                ]
            )
         ) of
        (Is boxSig, Is progB) ->
            case checkClosed boxSig progB of
                Just (Checked _ _ progBTy) ->
                    case evalClosedMultAppTree boxSig progB autoFuel progBTy of
                        Just (NARAnswer _ _ _ _ _ (NeedSoundResult _ (RVCon ReadyEnd) _)) -> True
                        _ -> False
                Nothing -> False

-- | Fully automatic closed call-by-need evaluation: EFix recursion with NFix, NForce, NLiftLet, and Many NDeref.
testEvalClosedAutoFixRecursion :: Bool
testEvalClosedAutoFixRecursion =
    case Is
        ( EApp
            ( EFix
                (TArr ModeP unmatchableTy TMultMany (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability)
                ( ELam
                    ModeP
                    TMultMany
                    TMatchability
                    (ECaseMatch (EVar Zero) TMatchability (EApp (EVar (Succ Zero)) (EMatch Unmatchable)) (EMatch Matchable))
                )
            )
            (EMatch Matchable)
        ) of
        Is progC ->
            case checkClosed [] progC of
                Just (Checked _ _ progCTy) ->
                    case evalClosedMultAppTree [] progC autoFuel progCTy of
                        Just (NARAnswer _ _ _ _ _ (NeedSoundResult _ (RVCon ReadyEnd) _)) -> True
                        _ -> False
                Nothing -> False

-- | Bridge erased needProgress directly with stepTypedNeed on closed redexes, refuting Answer and Demand.
testStepClosedFromProgressBridge :: Bool
testStepClosedFromProgressBridge =
    let refuteDemand :: NeedDeepFocus x e q -> HasType sig [] e a -> Void
        refuteDemand = closedDeepFocusAbsurd
        refuteAns :: foreach (e :: RTerm) -> Answer e -> RStep (flatten e) out -> Absurd
        refuteAns = answerNoRStep
        addOk =
            case Is (EIntAdd Int64Bits (ELit (LInt (Nonnegative (B1 BZero)))) (ELit (LInt (Nonnegative (B1 BZero))))) of
                Is addRedex ->
                    case stepClosedFromProgress [] addRedex (TyIntAdd TyLit TyLit) (NEULive (TUOIntAdd (TUOLit (Is [])) (TUOLit (Is [])))) RSIntAddValues of
                        CPStep (Is (ELit (LInt (Nonnegative (B2 BZero))))) (NeedCanStep _ _) step ->
                            case typedNeedPreserve step of
                                (NeedEvalState TyLit (NEULive (TUOLit _)) SCNil, NIntAddValues) -> True
                        _ -> False
        betaOk =
            case Is (EApp (ELam ModeP TMultOne TMatchability (EVar Zero)) (EMatch Matchable)) of
                Is betaRedex ->
                    let betaTy :: HasType [] [] (EApp (ELam ModeP TMultOne TMatchability (EVar Zero)) (EMatch Matchable)) TMatchability
                        betaTy = TyApp (TyLam KMultOne icrLifted KMatchability (TyVar EHere) (FreshTyFlag Zero TMatchability Refl) (liftedResult KMatchability)) TyMatch
                        betaUse = NEULive (TUOApp (Is MOne) MOOne (TUOLam (Is MOne) MOOne (Is (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TUOVar (Is [ETerm TMatchability]) (Is Zero) EHere) (SUMult SMRefl)) (TUOMatch (Is [])))
                     in case stepClosedFromProgress [] betaRedex betaTy betaUse RSBeta of
                            CPStep (Is (ELet TMultOne TMatchability (EMatch Matchable) (EVar Zero))) (NeedCanStep _ _) step ->
                                case typedNeedPreserve step of
                                    (NeedEvalState (TyLet KMultOne KMatchability TyMatch (TyVar EHere) _ _) (NEULive (TUOLet (Is MOne) MOOne _ _ _ _)) SCNil, NBeta) -> True
                                    _ -> False
                            _ -> False
     in seq refuteDemand (seq refuteAns (addOk && betaOk))

-- | All Slice 9f Phase 1, Phase 2a, and Phase 2b runtime and proof-forcing tests.
linearTests :: List (Tuple2 String Bool)
linearTests =
    [ ("linear semiring: 1 <= 1, 1 <= Many, Many <= Many", isJust (checkSubMult MOne MOne) && isJust (checkSubMult MOne MMany) && isJust (checkSubMult MMany MMany))
    , ("linear semiring: reject Many <= 1 (no symmetry)", isNothing (checkSubMult MMany MOne))
    , ("linear semiring: polymorphic m <= m and m <= m * n", isJust (checkSubMult (MVar Zero) (MVar Zero)) && isJust (checkSubMult (MVar Zero) (MMul (MVar Zero) (MVar (Succ Zero)))))
    , ("linear semiring: reject Many <= m and m <= 1", isNothing (checkSubMult MMany (MVar Zero)) && isNothing (checkSubMult (MVar Zero) MOne))
    , ("linear usage: UBot + UZero == UBot and UBot + UMany == UMany", uAdd UBot UZero == UBot && uAdd UBot uMany == uMany && uAdd uMany UBot == uMany)
    , ("linear usage: uScale Many UBot == UZero (lazy call-by-name safety)", uScale MMany UBot == UZero && uScale MOne UBot == UBot)
    , ("linear usage: reject UZero <= uOne and uOne <= UZero", isNothing (checkSubUsage UZero uOne) && isNothing (checkSubUsage uOne UZero))
    , ("linear usage: accept UZero <= uMany and UBot <= uOne", isJust (checkSubUsage UZero uMany) && isJust (checkSubUsage UBot uOne))
    , ("linear checker: accept linear id", isJust (checkUsageClosed linTestSig (ELam ModeP TMultOne natTy (EVar Zero)) (LArr MOne (LCon dNat) (LCon dNat))))
    , ("linear checker: accept linear pair swap", isJust (checkUsageClosed linTestSig swapExpr (LArr MOne (LCon dPair) (LCon dPair))))
    , ("linear checker: accept Ur dup and drop under linear Ur", isJust (checkUsageClosed linTestSig urDupExpr (LArr MOne (LCon dUr) (LCon dPair))) && isJust (checkUsageClosed linTestSig urDropExpr (LArr MOne (LCon dUr) (LCon dUnit))))
    , ("linear checker: accept linear LVec cons", isJust (checkUsageClosed linTestSig lvecConsExpr (LArr MOne (LCon dNat) (LArr MOne (LCon dLVec) (LCon dLVec)))))
    , ("linear checker: accept multiplicity-polymorphic app", isJust (checkUsageClosed linTestSig polyAppExpr (LArr MOne (LArr (MVar Zero) (LCon dNat) (LCon dNat)) (LArr (MVar Zero) (LCon dNat) (LCon dNat)))))
    , ("linear checker: accept dependent foreach (n %1 :: Nat) -> Tag n %1 -> LPair", isJust (checkUsageClosed linTestSig forEachLinearExpr (LArr MOne (LCon dNat) (LArr MOne (LCon dTag) (LCon dPair)))))
    , ("linear checker: accept Region linear handle consumer", isJust (checkUsageClosed linTestSig regionUseExpr (LArr MOne (LCon dRegion) (LCon dNat))))
    , ("linear checker: reject dup at MOne, accept at MMany", isNothing (checkUsageClosed linTestSig dupExpr (LArr MOne (LCon dNat) (LCon dPair))) && isJust (checkUsageClosed linTestSig dupExpr (LArr MMany (LCon dNat) (LCon dPair))))
    , ("linear checker: reject drop at MOne, accept at MMany", isNothing (checkUsageClosed linTestSig dropExpr (LArr MOne (LCon dNat) (LCon dUnit))) && isJust (checkUsageClosed linTestSig dropExpr (LArr MMany (LCon dNat) (LCon dUnit))))
    , ("linear checker: reject branch-asymmetric drop at MOne", isNothing (checkUsageClosed linTestSig branchDropExpr (LArr MOne (LCon dBool) (LArr MOne (LCon dNat) (LCon dNat)))))
    , ("linear checker: reject lazy Many EAbsurd drop at MOne", isNothing (checkUsageClosed linTestSig lazyManyAbsurdDropExpr (LArr MOne (LCon dNat) (LCon dUnit))))
    , ("linear CORE.md 3.2: reject MOne let-bound TermVarTy, accept MMany and unused", isNothing (checkLetTermVarOk MOne linLetTermVarBody) && isJust (checkLetTermVarOk MMany linLetTermVarBody) && isJust (checkLetTermVarOk MOne (EVar Zero)))
    , ("linear Phase 1: kernel Bridge, ESubMult, CoSelMult/CoSelMultR, and LetIndexOk controls", testPhase1KernelAndBridge)
    , ("linear Phase 2b: TypedUsageOk polymorphic LPair, ESubMult, and rejecting dup/drop", testTypedUsage)
    , ("linear preservation: CBN usageStep on linear beta", testCbnUsageStep)
    , ("linear preservation: typed One beta preserves a capture under two binders", testOpenOneBeta)
    , ("linear preservation: open One trace preserves both captures", testOpenOneTrace)
    , ("linear preservation: Many beta discards only its designated capture", testOpenManyDrop)
    , ("linear preservation: One beta under Many and Many beta copying an open argument", testOpenManyCopy)
    , ("linear preservation: Many let discards only its designated capture", testOpenManyLet)
    , ("linear preservation: two opaque Many lets and the resulting beta trace", testManyLetChain)
    , ("linear preservation: open One need-beta allocates the same graded argument", testOpenOneNeedAllocation)
    , ("linear preservation: open Many need-beta keeps an unused argument unevaluated", testOpenManyNeedAllocation)
    , ("linear preservation: need-beta refuses a One let whose body captures its index", testNeedAllocationIndexRefusal)
    , ("linear preservation: ordinary and retained application float the let and shift the open operand once", testOpenNeedAppLeft)
    , ("linear preservation: a floated One let keeps a fresh index under a Many application", testNeedLiftManyApplication)
    , ("linear preservation: application lift preserves the symbolic operand charge", testNeedLiftSymbolicApplication)
    , ("linear preservation: open One dereference spends the RHS without charging its capture twice", testOpenOneNeedDeref)
    , ("linear preservation: One function head dereference keeps both free usage slots", testOpenOneNeedAppDeref)
    , ("linear preservation: open lazy trace reaches a nested answer with a spent outer cell", testOpenNeedAnswer)
    , ("linear preservation: One function head dereference refuses reuse in the operand", testNeedAppDerefOveruse)
    , ("linear preservation: One dereference keeps three graded operands in order", testNeedSpineDeref)
    , ("linear preservation: Many dereference leaves a live operand use under the original free budget", testManyNeedSpineDeref)
    , ("linear preservation: live One and Many force the same typed RHS without moving the demand", testOpenNeedForce)
    , ("linear preservation: a forced One RHS floats with the original budget and shifted argument", testOpenNeedLiftLet)
    , ("linear preservation: force, lift, dereference and beta reach a lambda with live and spent cells", testOpenNeedFullAnswer)
    , ("linear preservation: stepping under a spent One parent keeps both captures at One", testNestedSpentNeedBody)
    , ("linear preservation: a nested ready spine charges the previous binder at depth one", testNestedNeedScope)
    , ("linear preservation: nested demanded RHSs keep the free slot and its scaled charge", testNestedNeedRhsScope)
    , ("linear preservation: an inner Many let floats at Many under either literal grade", testOpenNeedLiftInnerMany)
    , ("linear preservation: symbolic lets retain the ordered grade product and charge", testOpenNeedLiftSymbolic)
    , ("linear preservation: the ordinary case steps only its scrutinee", testNeedCaseScrut)
    , ("linear preservation: the retained case composes the checked scrutinee link", testNeedCaseRScrut)
    , ("linear preservation: matchability case scrutinee and arms keep distinct open charges", testNeedCaseMatchScrut)
    , ("linear preservation: literal case preserves its keys and arms after a scrutinee step", testNeedCaseLitScrut)
    , ("linear preservation: the Solo producer steps in function position", testNeedCaseSoloScrut)
    , ("linear preservation: the nested case keeps the demanded outer slot", testNeedNestedMatchSpine)
    , ("linear preservation: native IntAdd operands charge Many independently", testIntAddUsage)
    , ("linear preservation: either IntAdd operand rejects a One input", testIntAddRejectOne)
    , ("linear preservation: IntAdd operand steps keep their scaled charges", testIntAddOperandSteps)
    , ("linear preservation: IntAdd values keep zero use and wrap at the target width", testIntAddValueWrap)
    , ("linear preservation: float the first unmet primitive field", testNeedLiftStrictField)
    , ("linear preservation: retained case float composes the checked scrutinee link", testNeedLiftRetainedCase)
    , ("linear preservation: ordinary case float keeps the symbolic field arm", testNeedLiftOrdinaryCase)
    , ("linear preservation: matchability-case float keeps the symbolic cell and distinct arms", testNeedLiftMatchCase)
    , ("linear preservation: literal-case float keeps the literal binder and branch usage", testNeedLiftLiteralCase)
    , ("linear preservation: IntAdd floats each One cell at Many", testNeedLiftIntAdd)
    , ("linear preservation: IntAdd steps the left operand before floating the right", testNeedLiftIntAddOrder)
    , ("linear preservation: IntAdd demand paths keep the lifted slot", testIntAddDemandSpines)
    , ("linear preservation: both matchability flags select their branch and charge", testNeedCaseMatchSelection)
    , ("linear preservation: the second nullary constructor selects its arm within the join", testNeedCaseNullary)
    , ("linear preservation: the second retained arm keeps the original coercion application", testNeedCaseRNullary)
    , ("linear preservation: a two-field retained arm keeps both identities and its coercion", testNeedCaseRFields)
    , ("linear preservation: the selected One field and arm capture keep separate charges", testNeedCaseFieldOne)
    , ("linear preservation: a selected Many field keeps its instantiated type and charge", testNeedCaseFieldMany)
    , ("linear preservation: an ordinary arm keeps a later field at its exact index", testNeedCaseDependentFields)
    , ("linear preservation: an existential application instantiates the chosen lifted field", testNeedCaseExistentialField)
    , ("linear preservation: an ordinary arm applies its exact nominal and representational witnesses", testNeedCaseEqualityFields)
    , ("linear preservation: a ready primitive field has a zero-charge thunk", testNeedCasePrimitiveField)
    , ("linear preservation: an unready primitive field steps before arm selection", testNeedCasePrimitiveDemand)
    , ("linear preservation: one strict field steps with its dependent tail intact", testNeedConField)
    , ("linear preservation: evaluation cannot bypass an unready primitive field", testNeedConFieldOrder)
    , ("linear preservation: literal key and default substitute the observed value within the join", testNeedCaseLitSelection)
    , ("linear preservation: Solo shares the arm at One and has a One payload", testNeedCaseSoloShared TMultOne MOne Refl SoloOne MOOne)
    , ("linear preservation: Solo shares the arm at One and has a Many payload", testNeedCaseSoloShared TMultMany MMany Refl SoloMany MOMany)
    , ("linear preservation: NFix shares repeated recursion without increasing the capture budget", testNeedFix)
    , ("linear preservation: a live step crosses the four erased applications", testNeedErasedFrames)
    , ("linear preservation: four erased applications keep the checked demand path", testNeedErasedFrameDemand)
    , ("linear preservation: type application moves past the checked let", testNeedLiftErasedType)
    , ("linear preservation: three proof applications move past the checked let", testNeedLiftErasedProofs)
    , ("linear preservation: erased beta substitutes One for the application grade", testNeedMultAppBeta TMultOne MOne KMultOne)
    , ("linear preservation: erased beta substitutes Many for the application grade", testNeedMultAppBeta TMultMany MMany KMultMany)
    , ("linear preservation: erased beta keeps the outer multiplicity level", testNeedMultAppBeta (TVar Zero) (MVar (Succ (Succ Zero))) (KVarT EHere (WKHeadVal (liftedResult KMultiplicity))))
    , ("linear preservation: erased beta preserves a scoped outer arrow grade", testNeedMultArrowOuter)
    , ("linear preservation: erased beta preserves the order of symbolic grade products", testNeedMultArrowProduct)
    , ("linear preservation: erased beta scales the nested application budget", testNeedMultTreeBeta)
    , ("linear preservation: erased beta keeps a type argument above the application tree", testNeedMultTreeTypeWrapper)
    , ("linear preservation: erased beta keeps three proof witnesses above the application tree", testNeedMultTreeProofWrappers)
    , ("linear preservation: multiplicity beta preserves both sides of a term binder", testNeedMultLamBeta)
    , ("linear preservation: nested multiplicity betas keep and then instantiate q", testNeedNestedMultBeta)
    , ("linear preservation: multiplicity beta preserves the three erased proof binders", testNeedMultProofLamBeta)
    , ("linear preservation: retained multiplicity beta preserves its result index", testNeedMultRetainedBeta)
    , ("linear preservation: multiplicity beta transports the checked let index", testNeedMultLetBeta)
    , ("linear preservation: one let cannot be used in a type index", testNeedMultLetIndex)
    , ("linear preservation: directed submultiplicity exposes the new grade", testNeedMultSubMultBeta)
    , ("linear preservation: both cast roles preserve the substituted arrow and charge", testNeedMultCastsBeta)
    , ("linear preservation: an absurd arm receives the substituted sibling bound", testNeedMultAbsurdBeta)
    , ("linear preservation: constructor slots open existential, primitive, and graded fields", testNeedMultConSlotsBeta)
    , ("linear preservation: nested ordinary and retained cases open under multiplicity beta", testNeedMultNestedCasesBeta)
    , ("linear preservation: EFix, ESolo/ECaseSolo, and non-leaf EIntAdd open under multiplicity beta", testNeedMultFixSoloAddBeta)
    , ("linear preservation: checked usage recovers a nested application tree", testNeedRecoverMultTree)
    , ("linear preservation: recovery keeps a runtime-relevant type entry", testNeedRecoverRelevantVar)
    , ("linear preservation: recovery keeps the two Many integer operands", testNeedRecoverPrimitive)
    , ("linear preservation: checked result aligns the size-order lambda", testNeedRecoverOrderLam)
    , ("linear preservation: opened branches fit the substituted join", testNeedMultMatchBeta)
    , ("linear preservation: opened literal cases retain key and observed binder", testNeedMultLitBeta)
    , ("linear preservation: ordinary case opens the shared datatype grade", testNeedMultOrdBeta)
    , ("linear preservation: empty alternatives keep the checked zero bound", testNeedMultEmptyCaseBeta)
    , ("linear preservation: retained case opens the exact nominal index and arms", testNeedMultRetainedCaseBeta)
    , ("linear preservation: empty retained alternatives keep the checked zero bound", testNeedMultEmptyRetainedCaseBeta)
    , ("linear preservation: instantiated type agreement can hide distinct body types", testNeedMultInstCollision)
    , ("linear preservation: type beta substitutes into the outer application", testNeedErasedTypeBeta)
    , ("linear preservation: nominal beta substitutes its exact witness", testNeedErasedNominalBeta)
    , ("linear preservation: representational beta substitutes its exact witness", testNeedErasedRepBeta)
    , ("linear preservation: size-order beta substitutes its exact witness", testNeedErasedOrderBeta)
    , ("linear preservation: a size-order slot adds no runtime charge", testNeedCaseSizeOrder)
    , ("linear preservation: the size-order case passes the term and usage checkers", testNeedCaseSizeOrderChecked)
    , ("linear preservation: a later spine operand cannot reuse the One function", testNeedSpineDerefOveruse)
    , ("linear preservation: level-aware weakening preserves outer levels and shifts escaping levels", testWeakenMultTreeLevels)
    , ("linear preservation: generalized app and let lifts handle constructor args and case bodies", testNeedLiftAppAndLetTrees)
    , ("linear preservation: generalized case lifts handle ELam, ECoLam, and EApp arms", testNeedLiftCaseAndCaseRTrees)
    , ("linear preservation: generalized IntAdd, constructor field, and Solo lifts accept tree siblings", testNeedLiftIntAddConSoloTrees)
    , ("linear preservation: preserveNeedBodyForce forces lets under case and nested RHS spines", testNeedBodyForceSpines)
    , ("linear preservation: shallow One and Many dereference handle constructor values in case scrutinees", testNeedFocusDerefOneAndMany)
    , ("linear preservation: level-downshifting fixes levels up to cutoff and decrements higher levels", testUnshiftUsageControl)
    , ("linear preservation: generalized erased beta rules contract arbitrary MultAppTree bodies", testNeedErasedBetaTrees)
    , ("linear preservation: generalized literal case substitutes arbitrary MultAppTree arms", testNeedCaseLitTrees)
    , ("linear preservation: retained call-by-need beta allocates ELet across visibilities and guards dependent codomains", testNeedRetainedBeta)
    , ("linear preservation: direct packed case wrappers handle mixed-slot, retained, and matchability cases", testNeedDirectCaseWrappers)
    , ("linear preservation: deep binder-crossing dereference steps One and Many lets across NCLet and NCLetRhs", testNeedDeepDeref)
    , ("linear preservation: spent One cells propagate through NeedEvalUse congruences and refute re-demand", testNeedEvalCongruencesAndSpentRefutation)
    , ("linear preservation: unified multi-step typedNeedPreserveStar chains NUnbox, retained NBeta, NDeref, and spent NLetBody to a sound Answer", testTypedNeedPreserveStar)
    , ("linear preservation: full 27-constructor MultAppTree recovery and spent One-let administrative lifting under NeedEvalUse", testRecoverFullMultAppTreeAndSpentLift)
    , ("linear preservation: evalClosedMultAppTree automatically evaluates closed higher-order linear, retained, and polymorphic programs to sound Answers", testEvalClosedAutoHigherOrder)
    , ("linear preservation: evalClosedMultAppTree automatically evaluates closed strict-field ECon, ECase, ECaseLit, and ECaseSolo programs to sound Answers", testEvalClosedAutoStrictCaseSolo)
    , ("linear preservation: evalClosedMultAppTree automatically evaluates closed EFix recursion with NForce, NLiftLet, and Many NDeref to sound Answers", testEvalClosedAutoFixRecursion)
    , ("linear preservation: stepClosedFromProgress bridges erased needProgress with stepTypedNeed and refutes closed Answer/Demand", testStepClosedFromProgressBridge)
    , ("linear preservation: call-by-need NBeta + NDeref transitions to NULetSpent", testCallByNeedSingleUse)
    , ("linear preservation: call-by-need MMany NDeref stays NULetLive", testCallByNeedReusableMany)
    , ("linear scoped selector: closeFramesUsageOk preserves graded usage", testCloseFramesUsage)
    , ("linear scoped selector: plugErasureUsageOk agrees with plugErasure", testPlugErasureUsage)
    ]

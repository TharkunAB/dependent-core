{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Typed call-by-need traces and closed evaluation.
module DepLinear.Evaluation (
    testNeedDeepDeref,
    testNeedEvalCongruencesAndSpentRefutation,
    testTypedNeedPreserveStar,
    testRecoverFullMultAppTreeAndSpentLift,
    testEvalClosedAutoHigherOrder,
    testEvalClosedAutoStrictCaseSolo,
    testEvalClosedAutoFixRecursion,
    testStepClosedFromProgressBridge,
) where

import DHCore.Arith (Neq (NeqLt), ltZeroSucc)
import DHCore.Dep.Check (Checked (..), checkClosed)
import DHCore.Dep.EraseThm.CallByNeed (
    Answer (..),
    NeedCanStep (..),
    NeedCtx (..),
    NeedCtxReady (..),
    NeedSoundResult (..),
    NeedStep (..),
    flatten (..),
    needSound,
 )
import DHCore.Dep.EraseThm.Runtime (RTerm (..))
import DHCore.Dep.EraseThm.Step (
    Absurd,
    RStep (RSBeta, RSIntAddLeft, RSIntAddValues),
    RValue (..),
    eraseTerm (..),
 )
import DHCore.Dep.Fresh (FreshTy (..), LetIndexOk (..), letIndexDec)
import DHCore.Dep.Linear
import DHCore.Dep.Linear.TypedNeed (
    CheckedMultAppTree (..),
    LetBodySpine (..),
    LiveNeedStep (..),
    MultAppTree (..),
    NeedBodyStep (..),
    NeedBodyUse (..),
    SpentOneBody (..),
    checkMultAppTree,
    matchNeedBodyType,
    multTreeUsage,
 )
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
import DHCore.Dep.Linear.TypedNeedSubst (preserveNeedTAppBetaTree)
import DHCore.Dep.LocalContext (WfCtx (..), WfEntry (..))
import DHCore.Dep.Prim (Binary (..), PrimLit (..), PrimTy (..), Signed (..))
import DHCore.Dep.Prim.IntAdd (IntWidth (..))
import DHCore.Dep.Sig (Con (..), Decl (..), Is (..), Slot (..))
import DHCore.Dep.StrictFields (FieldsReady (..))
import DHCore.Dep.Syntax (
    Co (..),
    Expr (..),
    KTyClass (..),
    Kind (..),
    LevityVal (..),
    MatchFlag (..),
    RetVis (..),
    ScalarRep (..),
    SizeSort (SortSize),
    SlotTag (..),
    SortTyCon (..),
    TermMode (..),
    Ty (..),
    shiftE (..),
    unmatchableTy (..),
 )
import DHCore.Dep.Typing (
    Apart (ApartArrMatch),
    CoHas (CRefl, CStep, CTrans, CVar),
    Entry (..),
    HasKind (..),
    HasType,
    HasTypeM (..),
    LookupEntry (..),
    SomeRuntimeType (..),
    icrLifted,
    kArrLifted,
    liftedResult,
    primitiveResult,
 )
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void)
import DepLinear.Fixtures (oneBetaArrow (..), oneBetaBody (..), twoOneArrows (..))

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

{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Multiplicity substitution and recovery of typed application trees.
module DepLinear.Multiplicity (
    testNeedMultAppBeta,
    testNeedMultArrowOuter,
    testNeedMultArrowProduct,
    testNeedMultTreeBeta,
    testNeedMultTreeTypeWrapper,
    testNeedMultTreeProofWrappers,
    testNeedMultLamBeta,
    testNeedNestedMultBeta,
    testNeedMultProofLamBeta,
    testNeedMultRetainedBeta,
    testNeedMultLetBeta,
    testNeedMultLetIndex,
    testSubMultShape,
    testNeedMultSubMultBeta,
    testNeedMultCastsBeta,
    testNeedMultAbsurdBeta,
    testNeedMultConSlotsBeta,
    testNeedMultNestedCasesBeta,
    testNeedMultFixSoloAddBeta,
    testNeedRecoverMultTree,
    testNeedRecoverRelevantVar,
    testNeedRecoverPrimitive,
    testNeedRecoverOrderLam,
    testNeedMultMatchBeta,
    testNeedMultLitBeta,
    testNeedMultOrdBeta,
    testNeedMultEmptyCaseBeta,
    testNeedMultRetainedCaseBeta,
    testNeedMultEmptyRetainedCaseBeta,
    testNeedMultInstCollision,
) where

import DHCore.Arith (Neq (NeqLt), ltZeroSucc)
import DHCore.Dep.AppendixC.Determinacy (SameSubMultShape (SameSMOne), SubMultAgreement (SubMultAgreement), subMultShapeUnique)
import DHCore.Dep.AppendixC.Scoping (kindTyScopedU)
import DHCore.Dep.Check (CheckRoles (NoRoles), Stepped (..), checkClosed, stepOfIn, synth)
import DHCore.Dep.Eq (eqE, eqTy)
import DHCore.Dep.EraseThm.CallByNeed (NeedStep (..), needStepTarget)
import DHCore.Dep.EraseThm.Runtime (RTerm (..))
import DHCore.Dep.EraseThm.Runtime qualified as Runtime
import DHCore.Dep.EraseThm.Step (eraseTerm (..))
import DHCore.Dep.Fresh (
    LetIndexOk (..),
    TypeUnusedE (TUApp, TUCase, TUCaseMatch, TULet, TUTApp, TUVar),
    freshShiftedTy,
 )
import DHCore.Dep.Linear
import DHCore.Dep.Linear.TypedNeed (
    CheckedMultBeta (CheckedMultBeta),
    ErasedBetaForm (..),
    LitBranchForm (..),
    LiveNeedStep (..),
    MultAppTree (..),
    MultSlots (..),
    checkNeedMultBeta,
    preserveCheckedNeedMultBeta,
    preserveNeedMultArrowBeta,
    preserveNeedMultTreeBeta,
    recoverCheckedMultAppTree,
    recoverMultAppTree,
 )
import DHCore.Dep.LocalContext (WfCtx (..), WfEntry (..))
import DHCore.Dep.Meta (kindedCanon)
import DHCore.Dep.Prim (Binary (..), PrimLit (..), PrimTy (..), Signed (..))
import DHCore.Dep.Prim.IntAdd (IntWidth (..))
import DHCore.Dep.Retained (lowerFresh)
import DHCore.Dep.Sig (
    AlgDecl (AlgInd),
    Con (..),
    Decl (..),
    FieldsOf (FieldsOfCons, FieldsOfNil),
    Is (..),
    Lookup (..),
    LookupAlg (LookupAlg),
    MultProd (MPManyL, MPOneL, MPOneR),
    Slot (..),
 )
import DHCore.Dep.Step (CtxAgree (CtxAgreeNilL), Step (..))
import DHCore.Dep.Syntax (
    Arg (ArgTy),
    Co (..),
    Expr (..),
    KTyClass (..),
    Kind (..),
    LevityVal (..),
    MatchFlag (..),
    RCo (..),
    RetVis (..),
    ScalarRep (..),
    SizeOrdEv (SOrdUpLt, SOrdVar),
    SizeSort (SortSize),
    SlotTag (..),
    SortTyCon (..),
    SubMultCo (..),
    TermMode (..),
    Ty (..),
    TypeHeadLifted,
    instTy (..),
 )
import DHCore.Dep.Typing (
    AltsOkM (..),
    AltsROkM (..),
    Apart (ApartArrMatch),
    CoHas (CRefl, CStep, CTrans, CVar),
    Entry (..),
    FieldMultsOk (FieldMultsCons, FieldMultsNil),
    HasKind (..),
    HasType,
    HasTypeM (..),
    IsSizeOrdPred (ISOPLt),
    KArgs (KArgsCons, KArgsNil),
    KFields (KFieldsCons, KFieldsNil),
    LitBranchesM (..),
    LookupEntry (..),
    RCoHas (RCRefl, RCSym, RCVar),
    SizeOrdHas (SO_UpLt, SO_Var),
    SlotMultsOk (SlotMultsEq, SlotMultsEqR, SlotMultsEx, SlotMultsField, SlotMultsNil, SlotMultsPrim, SlotMultsSizeOrd),
    SlotsOkM (SlotsEq, SlotsEqR, SlotsEx, SlotsField, SlotsNil, SlotsPrim, SlotsSizeOrd),
    SoloArmMult (SoloMany, SoloOne),
    SomeRuntimeType (..),
    TypeRetKind (TRKType),
    WfKindValHead (..),
    WfResultKind (WRKBind),
    icrLifted,
    kArrLifted,
    liftedResult,
    primitiveResult,
    wfKTyLifted,
    wfKType,
 )
import DHCore.Dep.Typing qualified as Kernel (
    KRepTys (KRepTysNil),
    KUTupleTys (KUTupleTysNil),
    RoleExpr (REMatch),
    RoleSubMultCo (RSMOne),
    RoleTy (RTMatchability, RTMultMany, RTRepBoxed, RTRepTuple, RTTm, RTTypeHead, RTUTuple, RTLevVal),
    RoleTys (RTysNil),
    RuntimeType (RuntimeType),
    SubMultHas (SMOne),
 )
import Data.Nat.Dependent (Nat (..))
import Data.Sigma.Dependent (Sigma (Pair))
import Data.Type.Equality ((:~:) (Refl))
import DepLinear.Fixtures (isJust, isNothing)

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

type TupleHead = TTypeHead SortType (TRepTuple [])
type EmptyTuple = TUnboxedTuple [] []
type MixedArrow p = TArr ModeP (TTm (EMatch Unmatchable)) p TypeHeadLifted TupleHead TMatchability EmptyTuple
type MixedCast = SMCoOne ModeP (TTm (EMatch Unmatchable)) TMultMany TypeHeadLifted TupleHead TMatchability EmptyTuple

-- | The domain is lifted. The result is an unboxed tuple.
mixedCast :: Kernel.SubMultHas [] g MixedCast (MixedArrow TMultOne) (MixedArrow TMultMany)
mixedCast =
    Kernel.SMOne
        (KTm TyMatch (liftedResult KMatchability) Refl)
        KMultMany
        (liftedResult KMatchability)
        (Kernel.RuntimeType (KRepTuple Kernel.KRepTysNil) (KUTuple Kernel.KUTupleTysNil))

-- | Both classifier positions require nominal roles.
mixedRoles :: Kernel.RoleSubMultCo [] [] MixedCast
mixedRoles =
    Kernel.RSMOne
        (Kernel.RTTm Kernel.REMatch)
        Kernel.RTMultMany
        (Kernel.RTTypeHead (Kernel.RTRepBoxed Kernel.RTLevVal))
        (Kernel.RTTypeHead (Kernel.RTRepTuple Kernel.RTysNil))
        Kernel.RTMatchability
        (Kernel.RTUTuple Kernel.RTysNil Kernel.RTysNil)

-- | Recover the classifier and endpoint equalities across agreeing contexts.
testSubMultShape :: Bool
testSubMultShape = case mixedRoles of
    Kernel.RSMOne _ _ ha hb _ _ ->
        case subMultShapeUnique (CtxAgreeNilL :: CtxAgree [] [ETerm TMatchability]) SameSMOne mixedCast mixedCast of
            SubMultAgreement -> ha `seq` hb `seq` True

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
                cast = SMCoOne ModeP (TTm (EMatch Unmatchable)) p (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability
                fTy = TyVar (EThere (EThere EHere))
                sm = Kernel.SMOne (KTm TyMatch (liftedResult KMatchability) Refl) (KVarT EHere (WKHeadVal (liftedResult KMultiplicity))) (liftedResult KMatchability) (liftedResult KMatchability)
                body = EApp (ESubMult f cast) x
                typing = TyApp (TySubMult fTy sm) (TyVar (EThere EHere))
                flagKind = KTm TyMatch (liftedResult KMatchability) Refl
                fnKind = kArrLifted flagKind KMultOne KMatchability KMatchability
                wf = ExtendCtx (TypeEntry (wfKTyLifted KMultiplicity)) (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult KMatchability))) (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult fnKind))) EmptyCtx))
                reversed = ESubMult (ELam ModeP TMultMany TMatchability (EVar Zero)) (SMCoOne ModeP (TTm (EMatch Unmatchable)) TMultOne (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability)
             in case Is (ETApp (ETLam ModeP k body) TMultMany) of
                    Is e -> case (checkTypedUsage [] g e (TyTApp (TyTLam (wfKTyLifted KMultiplicity) KMatchability typing) KMultMany), stepOfIn [] NoRoles g e) of
                        (Just (CheckedTypedUsage [UMult (MVar (Succ (Succ Zero))), UMult MOne] (TUOTApp (TUOTLam checkedUse SUZero))), Just (Stepped target STBeta)) ->
                            case (eqE target (EApp (ESubMult (EVar (Succ Zero)) (SMCoOne ModeP (TTm (EMatch Unmatchable)) TMultMany (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) TMatchability TMatchability)) (EVar Zero)), recoverMultAppTree [] h body wf typing checkedUse) of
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

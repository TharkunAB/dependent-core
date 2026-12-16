{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Case selection with ordinary, retained, Solo, and erased fields.
module DepLinear.CaseSelection (
    testNeedCaseSoloShared,
    testNeedCaseLitSelection,
    testNeedCaseMatchSelection,
    testNeedCaseNullary,
    testNeedCaseRNullary,
    testNeedCaseRFields,
    testNeedCaseFieldOne,
    testNeedCaseFieldMany,
    testNeedCaseDependentFields,
    testNeedCaseExistentialField,
    testNeedCaseEqualityFields,
    testNeedCaseSizeOrder,
    testNeedCaseSizeOrderChecked,
) where

import DHCore.Dep.Check (CheckRoles (NoRoles), Checked (..), Stepped (..), checkClosed, stepOfIn)
import DHCore.Dep.EraseThm.CallByNeed (NeedStep (..), needStepTarget)
import DHCore.Dep.EraseThm.Runtime (RTerm (..))
import DHCore.Dep.Fresh (FreshTy (..), LetIndexOk (..))
import DHCore.Dep.Linear
import DHCore.Dep.Linear.Tier (LambdaUsage (..))
import DHCore.Dep.Linear.TypedNeed (
    LitBranchForm (..),
    LiveNeedStep (..),
    preserveNeedCaseField,
    preserveNeedCaseFields,
    preserveNeedCaseLit,
    preserveNeedCaseMatchM,
    preserveNeedCaseMatchU,
    preserveNeedCaseNullary,
    preserveNeedCaseRFields,
    preserveNeedCaseRNullary,
    preserveNeedCaseSlots,
    preserveNeedCaseSoloValue,
 )
import DHCore.Dep.Prim (Binary (..), PrimLit (..), PrimTy (..), Signed (..))
import DHCore.Dep.Prim.IntAdd (IntWidth (..))
import DHCore.Dep.Sig (
    AlgDecl (AlgInd),
    Con (..),
    Decl (..),
    Eqn (MkEqn),
    FieldsOf (FieldsOfCons, FieldsOfNil),
    Is (..),
    Lookup (..),
    LookupAlg (LookupAlg),
    MultProd (MPManyL, MPOneL, MPOneR),
    Slot (..),
 )
import DHCore.Dep.Step (Step (..))
import DHCore.Dep.StrictFields (ErasedSlot (EraseCo, EraseTy), FieldsReady (..), LazySlot (LazyTm))
import DHCore.Dep.Syntax (
    Co (..),
    Expr (..),
    KTyClass (..),
    KType,
    Kind (..),
    LevityVal (..),
    MatchFlag (..),
    RArg (RANom, RARep, RASizeOrd),
    RCo (..),
    RetVis (..),
    SizeOrdEv (SOrdUpLt, SOrdVar),
    SizeOrdRel (SizeLt),
    SizeSort (SortSize),
    SlotTag (..),
    SortTyCon (..),
    TermMode (..),
    Ty (..),
    shiftTy (..),
    unmatchableTy (..),
 )
import DHCore.Dep.Typing (
    AltsOkM (..),
    AltsROkM (..),
    CoHas (CRefl, CStep, CTrans, CVar),
    Entry (..),
    FieldMultsOk (FieldMultsCons, FieldMultsNil),
    HasKind (..),
    HasTypeM (..),
    IsSizeOrdPred (ISOPLt),
    KArgs (KArgsCons, KArgsNil),
    KFields (KFieldsCons, KFieldsNil),
    LitBranchesM (..),
    LookupEntry (..),
    RCoHas (RCRefl, RCSym, RCVar),
    SizeOrdHas (SO_UpLt, SO_Var),
    SlotMultsOk (SlotMultsEq, SlotMultsEqR, SlotMultsEx, SlotMultsField, SlotMultsNil, SlotMultsPrim, SlotMultsSizeOrd),
    SlotsOk,
    SlotsOkM (SlotsEq, SlotsEqR, SlotsEx, SlotsField, SlotsNil, SlotsPrim, SlotsSizeOrd),
    SoloArmMult (SoloMany, SoloOne),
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
import DHCore.Dep.Typing qualified as Kernel (SubMultHas (SMOne))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import DepLinear.Fixtures (isJust)
import GHC.List (List)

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

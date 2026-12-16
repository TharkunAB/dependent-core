{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Weakening and preservation for generalized typed expression trees.
module DepLinear.ExpressionTrees (
    testNeedLiftErasedType,
    testNeedLiftErasedProofs,
    testNeedErasedTypeBeta,
    testNeedErasedNominalBeta,
    testNeedErasedRepBeta,
    testNeedErasedOrderBeta,
    testNeedErasedFrames,
    testNeedErasedFrameDemand,
    testWeakenMultTreeLevels,
    testNeedLiftAppAndLetTrees,
    testNeedLiftCaseAndCaseRTrees,
    testNeedLiftIntAddConSoloTrees,
    testNeedBodyForceSpines,
    testNeedFocusDerefOneAndMany,
    testUnshiftUsageControl,
    testNeedErasedBetaTrees,
    testNeedCaseLitTrees,
    testNeedRetainedBeta,
    testNeedDirectCaseWrappers,
) where

import DHCore.Dep.Check (CheckRoles (NoRoles), Stepped (..), stepOfIn)
import DHCore.Dep.EraseThm.CallByNeed (
    LiftField (..),
    NeedCtx (..),
    NeedCtxReady (..),
    NeedStep (..),
    needStepTarget,
 )
import DHCore.Dep.EraseThm.Runtime (RTerm (..))
import DHCore.Dep.EraseThm.Runtime qualified as Runtime
import DHCore.Dep.EraseThm.Step (RValue (..), eraseTerm (..))
import DHCore.Dep.Fresh (
    LetIndexOk (..),
    TypeUnusedE (TUApp, TUCase, TUCaseMatch, TULet, TUTApp, TUVar),
    freshShiftedE,
    freshShiftedEs,
    freshShiftedTy,
    freshToTypeUnusedE,
    freshToTypeUnusedEs,
    letIndexDec,
 )
import DHCore.Dep.Linear
import DHCore.Dep.Linear.TypedNeed (
    CheckedMultAppTree (..),
    ErasedBetaForm (..),
    LetBodySpine (..),
    LitBranchForm (..),
    LiveLet (..),
    LiveNeedStep (..),
    MultAppTree (..),
    MultLitArms (..),
    MultOrdArms (..),
    MultRetainedArms (..),
    MultSlots (..),
    NeedBodyStep (..),
    NeedBodyUse (..),
    SpentOneBody (..),
    checkMultAppTree,
    letBodySpineErases,
    preserveNeedBeta,
    preserveNeedCoApp,
    preserveNeedCoAppBeta,
    preserveNeedCoAppR,
    preserveNeedCoAppRBeta,
    preserveNeedFix,
    preserveNeedLiftCoApp,
    preserveNeedLiftCoAppR,
    preserveNeedLiftSizeOrdApp,
    preserveNeedLiftTApp,
    preserveNeedSizeOrdApp,
    preserveNeedSizeOrdAppBeta,
    preserveNeedTApp,
    preserveNeedTAppBeta,
    spentOneBodyNotDemanded,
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
import DHCore.Dep.Prim (Binary (..), PrimLit (..), PrimTy (..), Signed (..))
import DHCore.Dep.Rel (toIrrel)
import DHCore.Dep.Sig (
    AlgDecl (AlgInd),
    Con (..),
    Decl (..),
    Eqn (MkEqn),
    FieldsOf (FieldsOfCons, FieldsOfNil),
    GadtRetSlots (..),
    HasExOrEq (..),
    Is (..),
    Lookup (..),
    LookupAlg (LookupAlg),
    MultProd (MPManyL, MPOneL, MPOneR),
    NonVanillaRetSlots (..),
    Slot (..),
 )
import DHCore.Dep.Step (Step (..))
import DHCore.Dep.StrictFields (ErasedSlot (EraseCo, EraseTy), FieldsReady (..), LazySlot (LazyTm))
import DHCore.Dep.Syntax (
    Co (..),
    Expr (..),
    KTyClass (..),
    Kind (..),
    LevityVal (..),
    MatchFlag (..),
    RArg (RANom, RARep, RASizeOrd),
    RCo (..),
    RetVis (..),
    ScalarRep (..),
    SizeOrdEv (SOrdUpLt, SOrdVar),
    SizeSort (SortSize),
    SlotTag (..),
    SortTyCon (..),
    TermMode (..),
    Ty (..),
    unmatchableTy (..),
 )
import DHCore.Dep.Typing (
    AltsOkM (..),
    AltsROkM (..),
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
import Data.Void (Void)
import DepLinear.Fixtures (isJust, isNothing)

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

{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Scrutinee demand, case lifting, and strict primitive fields.
module DepLinear.CaseDemand (
    testNeedCaseScrut,
    testNeedCaseRScrut,
    testNeedCaseMatchScrut,
    testNeedCaseLitScrut,
    testNeedLiftStrictField,
    testNeedLiftRetainedCase,
    testNeedLiftOrdinaryCase,
    testNeedLiftMatchCase,
    testNeedLiftLiteralCase,
    testNeedLiftIntAdd,
    testNeedLiftIntAddOrder,
    testNeedCaseSoloScrut,
    testNeedNestedMatchSpine,
    testIntAddUsage,
    testIntAddRejectOne,
    testIntAddOperandSteps,
    testIntAddValueWrap,
    testIntAddDemandSpines,
    testNeedCasePrimitiveField,
    testNeedCasePrimitiveDemand,
    testNeedConField,
    testNeedConFieldOrder,
) where

import DHCore.Dep.Check (CheckRoles (NoRoles), Stepped (..), stepOfIn)
import DHCore.Dep.EraseThm.CallByNeed (
    LiftField (..),
    NeedCanStep (..),
    NeedCtx (..),
    NeedCtxReady (..),
    NeedStep (..),
    needProgress,
    needStepTarget,
 )
import DHCore.Dep.EraseThm.Runtime (RTerm (..))
import DHCore.Dep.EraseThm.Step (RStep (RSBeta, RSIntAddLeft, RSIntAddValues))
import DHCore.Dep.Fresh (
    FreshTy (..),
    LetIndexOk (..),
    TypeUnusedE (TUApp, TUCase, TUCaseMatch, TULet, TUTApp, TUVar),
    freshShiftedE,
    freshShiftedTy,
    freshToTypeUnusedE,
 )
import DHCore.Dep.Linear
import DHCore.Dep.Linear.TypedNeed (
    LetBodySpine (..),
    LitArmForms (..),
    LitBranchForm (..),
    LiveLet (..),
    LiveNeedStep (..),
    NeedSlotFloat (..),
    NeedSlotStep (..),
    SpentOneBody (..),
    letBodySpineErases,
    preserveNeedCaseLitScrut,
    preserveNeedCaseMatchScrut,
    preserveNeedCaseRScrut,
    preserveNeedCaseScrut,
    preserveNeedCaseSlots,
    preserveNeedCaseSoloScrut,
    preserveNeedConField,
    preserveNeedIntAddLeft,
    preserveNeedIntAddRight,
    preserveNeedIntAddValues,
    preserveNeedLiftCase,
    preserveNeedLiftCaseLit,
    preserveNeedLiftCaseMatch,
    preserveNeedLiftCaseR,
    preserveNeedLiftConField,
    preserveNeedLiftIntAddLeft,
    preserveNeedLiftIntAddRight,
    spentOneBodyNotDemanded,
 )
import DHCore.Dep.Prim (Binary (..), PrimLit (..), PrimTy (..), Signed (..), eqPrimLit)
import DHCore.Dep.Prim.IntAdd (IntWidth (..))
import DHCore.Dep.PrimCase (validKeys (..))
import DHCore.Dep.Rel (toIrrel)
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
    slotOrder (..),
 )
import DHCore.Dep.Step (PrimFieldReduction (FieldReduces), Step (..))
import DHCore.Dep.StrictFields (
    ErasedSlot (EraseCo, EraseTy),
    FieldStep (FieldHere, FieldPastErased, FieldPastLazy, FieldPastPrim),
    FieldsReady (..),
    LazySlot (LazyTm),
 )
import DHCore.Dep.Syntax (
    Co (..),
    Expr (..),
    KTyClass (..),
    Kind (..),
    LevityVal (..),
    MatchFlag (..),
    ScalarRep (..),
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
    KArgs (KArgsCons, KArgsNil),
    KFields (KFieldsCons, KFieldsNil),
    LitBranchesM (..),
    LookupEntry (..),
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
 )
import DHCore.Dep.Typing qualified as Kernel (SubMultHas (SMOne))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void)
import DepLinear.Fixtures (isJust, isNothing)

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

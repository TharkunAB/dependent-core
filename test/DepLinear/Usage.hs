{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Usage checking, call-by-name preservation, and erased selectors.
module DepLinear.Usage (
    swapExpr,
    urDupExpr,
    urDropExpr,
    lvecConsExpr,
    polyAppExpr,
    regionUseExpr,
    testCbnUsageStep,
    testOpenOneBeta,
    testOpenOneTrace,
    testOpenManyDrop,
    testOpenManyCopy,
    testOpenManyLet,
    testManyLetChain,
    testCallByNeedSingleUse,
    testCloseFramesUsage,
    testPlugErasureUsage,
    testCallByNeedReusableMany,
    testPhase1KernelAndBridge,
    testTypedUsage,
) where

import DHCore.Dep.Check (CheckRoles (NoRoles), Checked (..), Stepped (..), checkClosed, stepOf)
import DHCore.Dep.EraseThm.CallByNeed (NeedCtx (..), NeedCtxReady (..), NeedStep (..))
import DHCore.Dep.EraseThm.Runtime (RTerm (..))
import DHCore.Dep.EraseThm.Step (RValue (..), eraseTerm (..))
import DHCore.Dep.Fresh (FreshTy (..), LetIndexOk (..))
import DHCore.Dep.Linear
import DHCore.Dep.Linear.Bridge (checkLinearClosed, multToTy, tyToMult, tyToMultMultToTy)
import DHCore.Dep.Linear.LambdaBeta (
    LambdaBetaResult (..),
    LambdaChain (..),
    checkLambdaChain,
    preserveLambdaBeta,
 )
import DHCore.Dep.Linear.LambdaStep (
    LambdaChainResult (..),
    LambdaStepResult (..),
    preserveLambdaChainStep,
    preserveLambdaChainSteps,
    preserveLambdaStep,
    preserveLambdaSteps,
 )
import DHCore.Dep.Linear.Tier (LambdaMultiplicity (..), LambdaUsage (..), OneLambda)
import DHCore.Dep.Sig (Con (..), Decl (..), Is (..), Lookup (..), Sig, Slot (..))
import DHCore.Dep.Step (Star (..), Step (..))
import DHCore.Dep.StrictFields (FieldsReady (..))
import DHCore.Dep.Syntax (
    Co (..),
    Expr (..),
    KTyClass (..),
    Kind (..),
    LevityVal (..),
    MatchFlag (..),
    RCo (..),
    SlotTag (..),
    SortTyCon (..),
    SubMultCo (..),
    TermMode (..),
    Ty (..),
    typeHeadLifted (..),
    unmatchableTy (..),
 )
import DHCore.Dep.Typing (
    Entry (..),
    HasKind (..),
    HasType,
    HasTypeM (..),
    LookupEntry (..),
    WfDecls (WfDeclsNil),
    icrLifted,
    kArrLifted,
    liftedResult,
 )
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import DepLinear.Fixtures (
    manyDropSource (..),
    oneBetaArrow (..),
    oneBetaBody (..),
    twoOneArrows (..),
 )
import GHC.List (List)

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
        weakenE = ESubMult linIdE (SMCoOne ModeP unmatchableTy TMultMany typeHeadLifted typeHeadLifted natT natT)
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
        weakenE = ESubMult (ELam ModeP TMultOne natT (EVar Zero)) (SMCoOne ModeP unmatchableTy TMultMany typeHeadLifted typeHeadLifted natT natT)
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

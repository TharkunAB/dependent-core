{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Wall -Werror -Werror=incomplete-patterns #-}

{- | Verification suite for the Core adjoint mode theories
("DHCore.Dep.Adjoint.Mode"), factored tier permissions
("DHCore.Dep.Linear.TierUsage"), refactored mode checker
("DHCore.Dep.Logical.ModeCheck", closing "DepModeOkFix"), and unified
single-pass adjoint mode + linearity checker ("DHCore.Dep.Adjoint.Check").
-}
module DepAdjointCore (
    adjointCoreTests,
    main,
) where

import Control.Monad (unless)
import DHCore.Dep.Adjoint.Check (
    AdjointLogicalOk (..),
    AdjointOk (..),
    LinearLogicalCertified (..),
    LinearLogicalNbECertified (..),
    adjointCanonicalData,
    adjointCanonicalPrim,
    adjointConsistent,
    adjointConsistentApp,
    adjointNoCoDeclInLogicalMode,
    adjointNoFixInLogicalMode,
    adjointNormalize,
    adjointNormalizeNeed,
    adjointNormalizeRuntime,
    adjointReifyClosed,
    certifyLinearLogical,
    certifyLinearLogicalNbE,
    checkAdjointLogicalOkClosed,
    checkAdjointOkClosed,
 )
import DHCore.Dep.Adjoint.Mode (
    CoreMode,
    CoreModeGe,
    CoreModeHasRule,
    EvalModeGe (..),
    MultGe (..),
    MultHasRule (..),
    TermModeGe (..),
    TermModeHasRule (..),
    TierGe (..),
    TierHasRule (..),
    coreModeNotOneGeMany,
    coreModeNotProgGeLogical,
    coreModeOneNoRule,
    coreModeTheory,
    coreRelTermRoundTrip,
    decTermModeGe,
    deltaLeToProdGe,
    deltaRoundTrip,
    evalModeTheory,
    evalNotIrrelGeRuntime,
    laxGeToTermMode,
    laxTermModeRoundTrip,
    lnlGeToSemSubMult,
    lnlSemMultRoundTrip,
    multModeTheory,
    multNotOneGeMany,
    multOneNoRule,
    notProgGeLogical,
    permTierRoundTrip,
    prodGeToDeltaLe,
    semMultLNLRoundTrip,
    semSubMultToLNLGe,
    termModeGeToLax,
    termModeLaxRoundTrip,
    termModeTheory,
    tierModeTheory,
    tierPermRoundTrip,
 )
import DHCore.Dep.Check (Checked (..), checkClosed, wfSig)
import DHCore.Dep.Hilbert.Substructural (TierLe (..))
import DHCore.Dep.Hilbert.SystemTCompile (CompiledSN (..))
import DHCore.Dep.Linear.Mult (Mult (..), SemMult (..), SemSubMult (..), SubMult (..), Usage (..))
import DHCore.Dep.Linear.TierUsage (
    binderUsageAllowed,
    permUsageAllowed,
    permUsageToInPermContr,
    permUsageToInPermWeak,
 )
import DHCore.Dep.Linear.TypedUsage (checkTypedUsageClosed)
import DHCore.Dep.Logical (
    CanonicalData (..),
    CanonicalPrim (..),
    Level (..),
    LogicalNF (..),
    LogicalWfSig,
    NeedNormalizes (..),
    NormalizesTo (..),
    RNormalizes (..),
    VoidSig,
    checkLogicalSig,
    mkLogicalWfSig,
    voidSig,
    wfVoidSig,
 )
import DHCore.Dep.Logical.ModeCheck (
    checkModeOkClosed,
    noCoDeclInLogicalMode,
    noFixInErasedTAppLogicalMode,
    noFixInLogicalMode,
    noPackKTypeInLogicalMode,
    noPrivateFieldKTypeInLogicalMode,
    noTExistsKTypeInTAppLogicalMode,
    noUnpackKTypeInLogicalMode,
 )
import DHCore.Dep.Logical.Universe (
    checkLogicalExistsKind0,
    checkLogicalExistsKind1,
    noExistsInLogicalKind0,
    noExistsTypeAtL0,
 )
import DHCore.Dep.Prim (Binary (..), PrimLit (..), PrimTy (..), Signed (..))
import DHCore.Dep.Prim.IntAdd (IntWidth (..))
import DHCore.Dep.Prim.RuntimeRep (LevityVal (..), SortTyCon (..))
import DHCore.Dep.Sig (Con (..), Decl (..), Found (..), Is (..), Lookup (..), Sig, Slot (..), lookupAt)
import DHCore.Dep.Syntax (ExistsFlag (..), Expr (..), KTyClass (..), KType, KVal, Kind (..), MatchFlag (..), RetVis (..), SlotTag (..), TermMode (..), Ty (..), kType, kVal, tArrLifted, tConApp (..))
import DHCore.Dep.SystemDE.Syntax qualified as SDE
import DHCore.Dep.Typing (EvalMode (..))
import DHCore.Dep.Typing qualified as CoreTyping
import Data.Logic.Adjoint.Mode.Dependent (
    InPerm (..),
    LNLGe (..),
    LNLMode (ModeU),
    LaxGe (..),
    LaxMode (..),
    ModeTheory (..),
    ProdGe (..),
    ProdHasRule (..),
    ProdMode (..),
    StructPerm (..),
    StructRule (..),
 )
import Data.Logic.Adjoint.Mode.Dependent qualified as Adj
import Data.Logic.Hilbert.Dependent (Tier (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void)
import DepModeOkFix (
    fixInCaseExpr,
    fixInCaseRExpr,
    modeOkFixInCaseRRejected,
    modeOkFixInCaseRejected,
    modeOkFixInErasedTAppRejected,
    modeOkNestedFixInErasedTAppRejected,
    modeOkPackKTypeRejected,
    modeOkProgVarAppRejected,
    modeOkTExistsKTypeInTAppRejected,
    packIdxExpr,
    packKTypeExpr,
    tappFixInLogicalExpr,
    tappNestedFixInLogicalExpr,
    universeExistsIdxAtL0Ok,
    universeExistsInLogicalKind0Rejected,
    universeExistsKTypeAtL0Rejected,
    universeExistsKTypeAtL1Ok,
 )
import GHC.List (List)
import GHC.Tuple (Tuple2, Unit)
import System.Exit (exitFailure)

n0, n1, n2 :: Nat
n0 = Zero
n1 = Succ Zero
n2 = Succ n1

uFlag :: Ty
uFlag = TTm (EMatch Unmatchable)

-- | Signature with Peano Nat (0) and linear Pair Nat Nat (1).
natPairSig :: Sig
natPairSig =
    [ MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon n0)]]
    , MkDecl [] [MkCon [SField TMultOne (TCon n0), SField TMultOne (TCon n0)]]
    ]

-- | Signature with Peano Nat (0) and coinductive CoBox Nat (1).
natCoSig :: Sig
natCoSig =
    [ MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon n0)]]
    , MkCoDecl [] [MkCon [SField TMultMany (TCon n0)]]
    ]

-- | Signature with Peano Nat (0) and Tag (n :: Nat) (1) for retained linear binders.
natTagSig :: Sig
natTagSig =
    [ MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon n0)]]
    , MkDecl [kVal (TCon n0)] [MkCon [SField TMultMany (TCon n0)]]
    ]

-- | Signature with Peano Nat (0) and ThunkBox (1) holding a suspended @%P@ arrow field.
natThunkBoxSig :: Sig
natThunkBoxSig =
    [ MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon n0)]]
    , MkDecl [] [MkCon [SField TMultMany (tArrLifted ModeP uFlag TMultMany (TCon n0) (TCon n0))]]
    ]

-- | Closed @%L@ + @%1@ identity: @\(x %1 :: Nat) -> x@.
linLogIdExpr :: Expr
linLogIdExpr = ELam ModeL TMultOne (TCon n0) (EVar n0)

-- | Closed @%L@ + @%1@ composition: @\(f %1 :: Nat %L %1 -> Nat) (g %1 :: Nat %L %1 -> Nat) (x %1 :: Nat) -> f (g x)@.
linLogCompExpr :: Expr
linLogCompExpr =
    let arrTy = tArrLifted ModeL uFlag TMultOne (TCon n0) (TCon n0)
     in ELam
            ModeL
            TMultOne
            arrTy
            ( ELam
                ModeL
                TMultOne
                arrTy
                (ELam ModeL TMultOne (TCon n0) (EApp (EVar n2) (EApp (EVar n1) (EVar n0))))
            )

-- | Closed @%L@ function attempting to duplicate a @%1@ variable: @\(x %1 :: Nat) -> MkPair x x@.
linLogDupExpr :: Expr
linLogDupExpr =
    ELam
        ModeL
        TMultOne
        (TCon n0)
        (ECon n1 n0 [] [TagTm, TagTm] [] [] [EVar n0, EVar n0])

-- | Closed @%L@ function holding a suspended @%P@ lambda value (right-adjoint thunk @G@).
suspendedProgInLogExpr :: Expr
suspendedProgInLogExpr =
    ELam ModeL TMultMany (TCon n0) (ELam ModeP TMultMany (TCon n0) (EFix (TCon n0) (EVar n0)))

-- | Closed @%L@ function holding a suspended retained @%P@ lambda value.
suspendedProgRetInLogExpr :: Expr
suspendedProgRetInLogExpr =
    ELam ModeL TMultMany (TCon n0) (ELamR ModeP Required TMultMany (TCon n0) (EFix (TCon n0) (EVar n0)))

-- | Closed @%L@ application passing a suspended @%P@ thunk to a @%L@ function and returning @Z@.
passSuspendedThunkToLogExpr :: Expr
passSuspendedThunkToLogExpr =
    EApp
        (ELam ModeL TMultMany (tArrLifted ModeP uFlag TMultMany (TCon n0) (TCon n0)) (ECon n0 n0 [] [] [] [] []))
        (ELam ModeP TMultMany (TCon n0) (EFix (TCon n0) (EVar n0)))

-- | Closed @%L@ case match on @MkThunkBox (\\(x :: Nat) %P -> fix y. y)@ returning @S Z@.
thunkBoxMatchExpr :: Expr
thunkBoxMatchExpr =
    let thunkTy = tArrLifted ModeP uFlag TMultMany (TCon n0) (TCon n0)
        thunk = ELam ModeP TMultMany (TCon n0) (EFix (TCon n0) (EVar n0))
        one = ECon n0 n1 [] [TagTm] [] [] [ECon n0 n0 [] [] [] [] []]
     in ECase
            TMultMany
            (ECon n1 n0 [] [TagTm] [] [] [thunk])
            (TCon n0)
            [ELamR ModeP Required TMultMany thunkTy one]

-- | Closed @%L@ case match on @MkThunkBox (\\(x :: Nat) %P -> fix y. y)@ projecting the suspended thunk.
thunkBoxProjectExpr :: Expr
thunkBoxProjectExpr =
    let thunkTy = tArrLifted ModeP uFlag TMultMany (TCon n0) (TCon n0)
        thunk = ELam ModeP TMultMany (TCon n0) (EFix (TCon n0) (EVar n0))
     in ECase
            TMultMany
            (ECon n1 n0 [] [TagTm] [] [] [thunk])
            thunkTy
            [ELamR ModeP Required TMultMany thunkTy (EVar n0)]

-- | Closed @%L@ application attempting to call a @%P@ lambda inside @ModeL@.
callProgInLogExpr :: Expr
callProgInLogExpr =
    EApp
        (ELam ModeP TMultMany (TCon n0) (EVar n0))
        (ECon n0 n0 [] [] [] [] [])

-- | Closed @%P@ application calling a @%L@ function on a @%L@ argument.
callLogInProgExpr :: Expr
callLogInProgExpr =
    EApp
        (ELam ModeL TMultOne (TCon n0) (EVar n0))
        (ECon n0 n0 [] [] [] [] [])

-- | Closed coinductive constructor application @MkCoBox Z@.
coBoxValExpr :: Expr
coBoxValExpr =
    ECon n1 n0 [] [TagTm] [] [] [ECon n0 n0 [] [] [] [] []]

-- | Closed retained linear @%L@ lambda @foreach (n %1 :: Nat) -> \(t %1 :: Tag n) -> n@ (drops linear @t@).
forEachLinLogDropExpr :: Expr
forEachLinLogDropExpr =
    ELamR
        ModeL
        Required
        TMultOne
        (TCon n0)
        (ELam ModeL TMultOne (TApp (TCon n1) (TVar n0)) (EVar n1))

-- | Closed retained linear @%L@ lambda @foreach (n %1 :: Nat) -> \(t %w :: Tag n) -> n@ (uses @n@ in type and once at runtime).
forEachLinLogOkExpr :: Expr
forEachLinLogOkExpr =
    ELamR
        ModeL
        Required
        TMultOne
        (TCon n0)
        (ELam ModeL TMultMany (TApp (TCon n1) (TVar n0)) (EVar n1))

-- | Closed Rank-1 polymorphic @%L@ + @%1@ identity: @/\(a :: Type) %L. \(x %1 :: a) %L -> x@.
linLogPolyIdExpr :: Expr
linLogPolyIdExpr = ETLam ModeL kType (ELam ModeL TMultOne (TVar n0) (EVar n0))

-- | Closed @%L@ machine integer addition @2 + 3@ (64-bit).
logIntAddExpr :: Expr
logIntAddExpr =
    EIntAdd
        Int64Bits
        (ELit (LInt (Nonnegative (B2 BZero))))
        (ELit (LInt (Nonnegative (B1 (B1 BZero)))))

-- | Closed impredicative Rank-2 @%L@ + @%1@ function (passes 'checkAdjointOkClosed', rejected by 'checkAdjointLogicalOkClosed').
rank2ImpredExpr :: Expr
rank2ImpredExpr =
    ELam
        ModeL
        TMultOne
        (TAll ModeL uFlag kType (tArrLifted ModeL uFlag TMultOne (TVar n0) (TVar n0)))
        (EApp (ETApp (EVar n0) (TCon n0)) (ECon n0 n0 [] [] [] [] []))

-- | Runtime and proof-forcing tests for Layer 2 and Layer 3 Core adjoint unification.
adjointCoreTests :: List (Tuple2 String Bool)
adjointCoreTests =
    [
        ( "Adjoint.Mode: termModeTheory, multModeTheory, evalModeTheory, tierModeTheory, and coreModeTheory laws"
        , let gLP = mtTrans termModeTheory TMGeRefl TMGeLP
              gMult = mtTrans multModeTheory (MGSub MOne MMany SMOne) MGRefl :: MultGe MMany MOne
              hrMult = mtMono multModeTheory (MGSub MMany MMany SMRefl) (MHRMany MMany SMRefl) :: MultHasRule SRWeak MMany
              gEval = mtTrans evalModeTheory (MkEvalModeGe CoreTyping.MToIrrel) (MkEvalModeGe CoreTyping.MRefl) :: EvalModeGe Runtime Irrel
              gTier = mtTrans tierModeTheory (MkTierGe TLRefl) (MkTierGe TLBCK_SK) :: TierGe TierSK TierBCK
              hrTier = mtMono tierModeTheory gTier (MkTierHasRule InPermWeak) :: TierHasRule SRWeak TierSK
              gCore = mtTrans coreModeTheory (MkProdGe TMGeLP MGRefl) (MkProdGe TMGeRefl (MGSub MOne MMany SMOne)) :: CoreModeGe (MkProdMode ModeL MMany) (MkProdMode ModeP MOne)
              hrCore = mtMono coreModeTheory (mtRefl coreModeTheory) (MkProdHasRule TMHasRuleAll (MHRMany MMany SMRefl)) :: CoreModeHasRule SRContr (MkProdMode ModeL MMany)
              _cm :: CoreMode
              _cm = MkProdMode ModeL MOne
              _r1 = notProgGeLogical :: TermModeGe ModeP ModeL -> Void
              _r2 = multNotOneGeMany :: MultGe MOne MMany -> Void
              _r3 = multOneNoRule :: MultHasRule SRWeak MOne -> Void
              _r4 = evalNotIrrelGeRuntime :: EvalModeGe Irrel Runtime -> Void
              _r5 = coreModeNotProgGeLogical :: CoreModeGe (MkProdMode ModeP MOne) (MkProdMode ModeL MMany) -> Void
              _r6 = coreModeNotOneGeMany :: CoreModeGe (MkProdMode ModeL MOne) (MkProdMode ModeL MMany) -> Void
              _r7 = coreModeOneNoRule :: CoreModeHasRule SRContr (MkProdMode ModeL MOne) -> Void
           in gLP
                `seq` gMult
                `seq` hrMult
                `seq` gEval
                `seq` hrTier
                `seq` gCore
                `seq` hrCore
                `seq` ( case (decTermModeGe ModeL ModeP, decTermModeGe ModeP ModeL) of
                            (Just TMGeLP, Nothing) -> True
                            _ -> False
                      )
        )
    ,
        ( "Adjoint.Mode: round-trip isomorphisms (TermMode<->Lax, SemMult<->LNL, Tier<->StructPerm, SystemDE.Delta)"
        , case ( termModeLaxRoundTrip ModeL
               , laxTermModeRoundTrip LaxX
               , semMultLNLRoundTrip SOne
               , lnlSemMultRoundTrip Adj.ModeL
               , tierPermRoundTrip TierBCK
               , permTierRoundTrip (MkStructPerm False True)
               , deltaRoundTrip (SDE.MkDelta SDE.RRel SDE.ModeL)
               , coreRelTermRoundTrip (MkProdMode Irrel ModeP)
               ) of
            (Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl) ->
                let l1 = termModeGeToLax TMGeLP
                    t1 = laxGeToTermMode LaxGeTX
                    s1 = semSubMultToLNLGe SMany SOne SSMOne
                    m1 = lnlGeToSemSubMult ModeU Adj.ModeL LNLGeUL
                    d1 = deltaLeToProdGe (SDE.MkDeltaLe SDE.RelLeRI SDE.ModeLeLP)
                    d2 = prodGeToDeltaLe (MkProdMode Runtime ModeL) (MkProdMode Irrel ModeP) d1
                 in l1 `seq` t1 `seq` s1 `seq` m1 `seq` d2 `seq` True
        )
    ,
        ( "Linear.TierUsage: permUsageAllowed and InPerm witnesses agree with all four tiers"
        , let wBCK = permUsageToInPermWeak (MkStructPerm True False) Refl
              cBCIW = permUsageToInPermContr (MkStructPerm False True) Refl
           in wBCK
                `seq` cBCIW
                `seq` ( not (binderUsageAllowed TierBCI UZero)
                            && binderUsageAllowed TierBCI (UMult MOne)
                            && not (binderUsageAllowed TierBCI (UMult MMany))
                            && binderUsageAllowed TierBCK UZero
                            && not (binderUsageAllowed TierBCK (UMult MMany))
                            && not (binderUsageAllowed TierBCIW UZero)
                            && binderUsageAllowed TierBCIW (UMult MMany)
                            && binderUsageAllowed TierSK UZero
                            && binderUsageAllowed TierSK (UMult MMany)
                            && permUsageAllowed (MkStructPerm True False) UZero
                      )
        )
    ,
        ( "ModeCheck: closes DepModeOkFix gap on both ECase and ECaseR at ModeL (accepts at ModeP)"
        , let _vCase = modeOkFixInCaseRejected
              _vCaseR = modeOkFixInCaseRRejected
              _vVar = modeOkProgVarAppRejected
              _vFix = noFixInLogicalMode
              _vCo = noCoDeclInLogicalMode
              okCase = case checkClosed natPairSig fixInCaseExpr of
                Just (Checked _ _ ht) ->
                    case (checkModeOkClosed natPairSig ModeL fixInCaseExpr ht, checkModeOkClosed natPairSig ModeP fixInCaseExpr ht) of
                        (Nothing, Just _) -> True
                        _ -> False
                Nothing -> False
              okCaseR = case checkClosed natPairSig fixInCaseRExpr of
                Just (Checked _ _ ht) ->
                    case (checkModeOkClosed natPairSig ModeL fixInCaseRExpr ht, checkModeOkClosed natPairSig ModeP fixInCaseRExpr ht) of
                        (Nothing, Just _) -> True
                        _ -> False
                Nothing -> False
           in okCase && okCaseR
        )
    ,
        ( "ModeCheck + Universe Layer 4: rejects EFix in erased TApp and strong TExists KType at ModeL/L0, admits small index TExists at L0/ModeL"
        , let _v1 = modeOkFixInErasedTAppRejected
              _v2 = modeOkNestedFixInErasedTAppRejected
              _v3 = modeOkPackKTypeRejected
              _v4 = modeOkTExistsKTypeInTAppRejected
              _v5 = universeExistsKTypeAtL0Rejected
              _v6 = universeExistsInLogicalKind0Rejected
              _v7 = noFixInErasedTAppLogicalMode
              _v8 = noPackKTypeInLogicalMode
              _v9 = noUnpackKTypeInLogicalMode
              _v10 = noPrivateFieldKTypeInLogicalMode
              _v11 = noTExistsKTypeInTAppLogicalMode
              _v12 = noExistsInLogicalKind0
              _v13 = noExistsTypeAtL0
              _okIdx = universeExistsIdxAtL0Ok
              _okL1 = universeExistsKTypeAtL1Ok
              okTAppFix = case checkClosed natPairSig tappFixInLogicalExpr of
                Just (Checked _ _ ht) ->
                    case (checkModeOkClosed natPairSig ModeL tappFixInLogicalExpr ht, checkModeOkClosed natPairSig ModeP tappFixInLogicalExpr ht) of
                        (Nothing, Nothing) -> True
                        _ -> False
                Nothing -> False
              okTAppNestedFix = case checkClosed natTagSig tappNestedFixInLogicalExpr of
                Just (Checked _ _ ht) ->
                    case (checkModeOkClosed natTagSig ModeL tappNestedFixInLogicalExpr ht, checkModeOkClosed natTagSig ModeP tappNestedFixInLogicalExpr ht) of
                        (Nothing, Nothing) -> True
                        _ -> False
                Nothing -> False
              okPackKType = case checkClosed natPairSig packKTypeExpr of
                Just (Checked _ _ ht) ->
                    case (checkModeOkClosed natPairSig ModeL packKTypeExpr ht, checkModeOkClosed natPairSig ModeP packKTypeExpr ht) of
                        (Nothing, Just _) -> True
                        _ -> False
                Nothing -> False
              okPackIdx = case checkClosed natPairSig packIdxExpr of
                Just (Checked _ _ ht) ->
                    case checkModeOkClosed natPairSig ModeL packIdxExpr ht of
                        Just _ -> True
                        Nothing -> False
                Nothing -> False
              okExStrat =
                let hkType :: CoreTyping.HasKind natPairSig [] (TExists ExplicitExists KType (TVar Zero)) KType
                    hkType = CoreTyping.KExists CoreTyping.wfKType (CoreTyping.KVarT CoreTyping.EHere CoreTyping.WKHeadSort)
                    hkIdx :: CoreTyping.HasKind natPairSig [] (TExists ExplicitExists (KVal (TCon Zero)) (TCon Zero)) KType
                    hkIdx = CoreTyping.KExists (CoreTyping.wfKTyLifted (CoreTyping.KCon LHere)) (CoreTyping.KCon LHere)
                 in case ( checkLogicalExistsKind0 natPairSig [] (TExists ExplicitExists (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TVar Zero)) hkType
                         , checkLogicalExistsKind1 natPairSig [] (TExists ExplicitExists (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TVar Zero)) hkType
                         , checkLogicalExistsKind0 natPairSig [] (TExists ExplicitExists (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TCon Zero)) (TCon Zero)) hkIdx
                         ) of
                        (Nothing, Just _, Just _) -> True
                        _ -> False
           in _okIdx `seq` _okL1 `seq` okTAppFix && okTAppNestedFix && okPackKType && okPackIdx && okExStrat
        )
    ,
        ( "Adjoint.Check: closed %L + %1 identity and composition certify both CompiledSN and InTier TierBCI"
        , case (wfSig natPairSig, checkLogicalSig natPairSig) of
            (Just ws, Just lsig) ->
                let lws = mkLogicalWfSig natPairSig ws lsig
                    certOne expr = case checkClosed natPairSig expr of
                        Just (Checked _ ty ht) -> case checkAdjointOkClosed natPairSig ModeL expr ht of
                            Just adj -> case certifyLinearLogical natPairSig expr ty lws adj of
                                Just (MkLinearLogicalCertified (MkCompiledSN _ _ _ _ hSys _ sn) oneLam inBci) ->
                                    hSys `seq` sn `seq` oneLam `seq` inBci `seq` True
                                Nothing -> False
                            Nothing -> False
                        Nothing -> False
                 in certOne linLogIdExpr && certOne linLogCompExpr
            _ -> False
        )
    ,
        ( "Adjoint.Check: %L duplication passes ModeCheck alone but fails unified checkAdjointOkClosed"
        , case checkClosed natPairSig linLogDupExpr of
            Just (Checked _ _ ht) ->
                case (checkModeOkClosed natPairSig ModeL linLogDupExpr ht, checkAdjointOkClosed natPairSig ModeL linLogDupExpr ht) of
                    (Just _, Nothing) -> True
                    _ -> False
            Nothing -> False
        )
    ,
        ( "Adjoint.Check: fixInCase passes TypedUsage alone and ModeP, but fails unified checkAdjointOkClosed at ModeL"
        , let _v1 = adjointNoFixInLogicalMode
              _v2 = adjointNoCoDeclInLogicalMode
           in case checkClosed natPairSig fixInCaseExpr of
                Just (Checked _ _ ht) ->
                    case ( checkTypedUsageClosed natPairSig fixInCaseExpr ht
                         , checkAdjointOkClosed natPairSig ModeL fixInCaseExpr ht
                         , checkAdjointOkClosed natPairSig ModeP fixInCaseExpr ht
                         ) of
                        (Just _, Nothing, Just _) -> True
                        _ -> False
                Nothing -> False
        )
    ,
        ( "Adjoint.Check: calling %P in %L rejected, calling %L in %P accepted, suspended %P thunk in %L accepted"
        , let okCallPL = case checkClosed natPairSig callProgInLogExpr of
                Just (Checked _ _ ht) -> case checkAdjointOkClosed natPairSig ModeL callProgInLogExpr ht of
                    Nothing -> True
                    Just _ -> False
                Nothing -> False
              okCallLP = case checkClosed natPairSig callLogInProgExpr of
                Just (Checked _ _ ht) -> case checkAdjointOkClosed natPairSig ModeP callLogInProgExpr ht of
                    Just (MkAdjointOk _ _ _) -> True
                    Nothing -> False
                Nothing -> False
              okThunk = case checkClosed natPairSig suspendedProgInLogExpr of
                Just (Checked _ _ ht) -> case checkAdjointOkClosed natPairSig ModeL suspendedProgInLogExpr ht of
                    Just (MkAdjointOk _ _ _) -> True
                    Nothing -> False
                Nothing -> False
           in okCallPL && okCallLP && okThunk
        )
    ,
        ( "Adjoint.Check: coinductive MkCoDecl rejected at ModeL and accepted at ModeP"
        , case checkClosed natCoSig coBoxValExpr of
            Just (Checked _ _ ht) ->
                case (checkAdjointOkClosed natCoSig ModeL coBoxValExpr ht, checkAdjointOkClosed natCoSig ModeP coBoxValExpr ht) of
                    (Nothing, Just _) -> True
                    _ -> False
            Nothing -> False
        )
    ,
        ( "Adjoint.Check: retained linear %L binder (foreach (n %1 :: Nat)) accepts linear n with type use and rejects dropped linear Tag"
        , let okDrop = case checkClosed natTagSig forEachLinLogDropExpr of
                Just (Checked _ _ ht) ->
                    case (checkModeOkClosed natTagSig ModeL forEachLinLogDropExpr ht, checkAdjointOkClosed natTagSig ModeL forEachLinLogDropExpr ht) of
                        (Just _, Nothing) -> True
                        _ -> False
                Nothing -> False
              okKeep = case checkClosed natTagSig forEachLinLogOkExpr of
                Just (Checked _ _ ht) ->
                    case checkAdjointOkClosed natTagSig ModeL forEachLinLogOkExpr ht of
                        Just (MkAdjointOk _ _ _) -> True
                        Nothing -> False
                Nothing -> False
           in okDrop && okKeep
        )
    ,
        ( "Adjoint.Check Layer 3: L0 linear %L certifies NbE+Need+TierBCI and L1 Rank-1 poly linear %L normalizes via AdjointLogicalOk"
        , case (wfSig natPairSig, checkLogicalSig natPairSig) of
            (Just ws, Just lsig) ->
                let lws = mkLogicalWfSig natPairSig ws lsig
                    certNbE lvl expr = case checkClosed natPairSig expr of
                        Just (Checked _ ty ht) -> case checkAdjointLogicalOkClosed natPairSig lvl expr ty ht of
                            Just ad -> case certifyLinearLogicalNbE natPairSig expr ty lws ad of
                                Just (MkLinearLogicalNbECertified (NormalizesTo v _ _) (NeedNormalizes rv _ _ _) oneLam inBci) ->
                                    case (adjointNormalize natPairSig expr ty lws ad, adjointNormalizeRuntime natPairSig expr ty lws ad, adjointReifyClosed natPairSig expr ty lws ad) of
                                        (NormalizesTo v2 _ _, RNormalizes rv2 _ _, NFValue v3 _ _ _) ->
                                            oneLam `seq` inBci `seq` (v == v2 && v == v3 && rv == rv2)
                                Nothing -> False
                            Nothing -> False
                        Nothing -> False
                    polyApp = EApp (ETApp linLogPolyIdExpr (TCon n0)) (ECon n0 n0 [] [] [] [] [])
                    okPolyId = case checkClosed natPairSig linLogPolyIdExpr of
                        Just (Checked _ ty ht) -> case checkAdjointLogicalOkClosed natPairSig L1 linLogPolyIdExpr ty ht of
                            Just ad -> case (adjointNormalize natPairSig linLogPolyIdExpr ty lws ad, adjointNormalizeNeed natPairSig linLogPolyIdExpr ty lws ad, adjointReifyClosed natPairSig linLogPolyIdExpr ty lws ad) of
                                (NormalizesTo v _ _, NeedNormalizes rv _ _ _, NFValue v2 _ _ _) -> rv `seq` (v == v2)
                            Nothing -> False
                        Nothing -> False
                    okPolyApp = case checkClosed natPairSig polyApp of
                        Just (Checked _ (TCon Zero) ht) -> case checkAdjointLogicalOkClosed natPairSig L1 polyApp (TCon Zero) ht of
                            Just ad -> case lookupAt natPairSig Zero of
                                Just (Found (MkDecl [] cs) ld) -> case adjointCanonicalData natPairSig Zero [] cs [] polyApp lws ld ad of
                                    CanonicalData j _ _ _ _ _ _ -> j == n0
                                _ -> False
                            Nothing -> False
                        _ -> False
                 in certNbE L0 linLogIdExpr && certNbE L0 linLogCompExpr && okPolyId && okPolyApp
            _ -> False
        )
    ,
        ( "Adjoint.Check Layer 3: machine EIntAdd 2 + 3 normalizes to 5 via adjointCanonicalPrim"
        , case (wfSig natPairSig, checkLogicalSig natPairSig) of
            (Just ws, Just lsig) ->
                let lws = mkLogicalWfSig natPairSig ws lsig
                 in case checkClosed natPairSig logIntAddExpr of
                        Just (Checked _ (TPrim PInt) ht) -> case checkAdjointLogicalOkClosed natPairSig L0 logIntAddExpr (TPrim PInt) ht of
                            Just ad -> case adjointCanonicalPrim natPairSig PInt logIntAddExpr lws ad of
                                CanonicalPrim l _ _ -> l == LInt (Nonnegative (B1 (B2 BZero)))
                            Nothing -> False
                        _ -> False
            _ -> False
        )
    ,
        ( "Adjoint.Check Layer 4: suspended %P thunks inside %L pass AdjointLogicalOk at L0/L1 and normalize cleanly"
        , case (wfSig natPairSig, checkLogicalSig natPairSig, wfSig natThunkBoxSig, checkLogicalSig natThunkBoxSig) of
            (Just ws, Just lsig, Just wsB, Just lsigB) ->
                let lws = mkLogicalWfSig natPairSig ws lsig
                    lwsB = mkLogicalWfSig natThunkBoxSig wsB lsigB
                    normBoth :: foreach (sig' :: Sig) -> LogicalWfSig sig' -> Expr -> Bool
                    normBoth sig' lws' expr = case checkClosed sig' expr of
                        Just (Checked _ ty ht) ->
                            case (checkAdjointLogicalOkClosed sig' L0 expr ty ht, checkAdjointLogicalOkClosed sig' L1 expr ty ht) of
                                (Just ad0, Just ad1) ->
                                    case (adjointNormalize sig' expr ty lws' ad0, adjointNormalizeRuntime sig' expr ty lws' ad0, adjointNormalizeNeed sig' expr ty lws' ad0, adjointReifyClosed sig' expr ty lws' ad0) of
                                        (NormalizesTo v0 _ _, RNormalizes rv0 _ _, NeedNormalizes nv0 _ _ _, NFValue nf0 _ _ _) ->
                                            case adjointNormalize sig' expr ty lws' ad1 of
                                                NormalizesTo v1 _ _ -> v0 == v1 && v0 == nf0 && rv0 == nv0
                                _ -> False
                        Nothing -> False
                    okPass = case checkClosed natPairSig passSuspendedThunkToLogExpr of
                        Just (Checked _ (TCon Zero) ht) -> case checkAdjointLogicalOkClosed natPairSig L0 passSuspendedThunkToLogExpr (TCon Zero) ht of
                            Just ad -> case lookupAt natPairSig Zero of
                                Just (Found (MkDecl [] cs) ld) -> case adjointCanonicalData natPairSig Zero [] cs [] passSuspendedThunkToLogExpr lws ld ad of
                                    CanonicalData j _ _ _ _ _ _ -> j == n0
                                _ -> False
                            Nothing -> False
                        _ -> False
                    okBoxMatch = case checkClosed natThunkBoxSig thunkBoxMatchExpr of
                        Just (Checked _ (TCon Zero) ht) -> case checkAdjointLogicalOkClosed natThunkBoxSig L0 thunkBoxMatchExpr (TCon Zero) ht of
                            Just ad -> case lookupAt natThunkBoxSig Zero of
                                Just (Found (MkDecl [] cs) ld) -> case adjointCanonicalData natThunkBoxSig Zero [] cs [] thunkBoxMatchExpr lwsB ld ad of
                                    CanonicalData j _ _ _ _ _ _ -> j == n1
                                _ -> False
                            Nothing -> False
                        _ -> False
                 in normBoth natPairSig lws suspendedProgInLogExpr
                        && normBoth natPairSig lws suspendedProgRetInLogExpr
                        && okPass
                        && okBoxMatch
                        && normBoth natThunkBoxSig lwsB thunkBoxProjectExpr
            _ -> False
        )
    ,
        ( "Adjoint.Check Layer 3/4: universe guard rejects Rank-2 impredicative term, calling %P in %L, EFix, duplication, and MkCoDecl; consistency wired"
        , let okRank2 = case checkClosed natPairSig rank2ImpredExpr of
                Just (Checked _ ty ht) ->
                    case (checkAdjointOkClosed natPairSig ModeL rank2ImpredExpr ht, checkAdjointLogicalOkClosed natPairSig L0 rank2ImpredExpr ty ht, checkAdjointLogicalOkClosed natPairSig L1 rank2ImpredExpr ty ht) of
                        (Just _, Nothing, Nothing) -> True
                        _ -> False
                Nothing -> False
              okCallProgRej = case checkClosed natPairSig callProgInLogExpr of
                Just (Checked _ ty ht) ->
                    case (checkAdjointLogicalOkClosed natPairSig L0 callProgInLogExpr ty ht, checkAdjointLogicalOkClosed natPairSig L1 callProgInLogExpr ty ht) of
                        (Nothing, Nothing) -> True
                        _ -> False
                Nothing -> False
              okFixRej = case checkClosed natPairSig fixInCaseExpr of
                Just (Checked _ ty ht) -> case checkAdjointLogicalOkClosed natPairSig L0 fixInCaseExpr ty ht of
                    Nothing -> True
                    Just _ -> False
                Nothing -> False
              okDupRej = case checkClosed natPairSig linLogDupExpr of
                Just (Checked _ ty ht) -> case checkAdjointLogicalOkClosed natPairSig L0 linLogDupExpr ty ht of
                    Nothing -> True
                    Just _ -> False
                Nothing -> False
              okCoRej = case checkClosed natCoSig coBoxValExpr of
                Just (Checked _ ty ht) -> case checkAdjointLogicalOkClosed natCoSig L0 coBoxValExpr ty ht of
                    Nothing -> True
                    Just _ -> False
                Nothing -> False
              okConsistent = case checkLogicalSig voidSig of
                Nothing -> False
                Just ls ->
                    let lws :: LogicalWfSig VoidSig
                        lws = mkLogicalWfSig voidSig wfVoidSig ls
                        _r0 :: forall e. Is e -> AdjointLogicalOk VoidSig [] [] L0 e (TCon Zero) [] -> Bool
                        _r0 (Is e) d = adjointConsistent voidSig Zero e lws LHere d
                        _rApp :: forall e. Is e -> AdjointLogicalOk VoidSig [] [] L1 e (tConApp Zero []) [] -> Bool
                        _rApp (Is e) d = adjointConsistentApp voidSig Zero [] [] e lws LHere d
                     in True
           in okRank2 && okCallProgRej && okFixRej && okDupRej && okCoRej && okConsistent
        )
    ]

-- | Standalone runner for the Layer 2 Core adjoint verification suite.
main :: IO Unit
main = do
    results <-
        mapM
            ( \(label, ok) -> do
                putStrLn ((if ok then "PASS " else "FAIL ") ++ label)
                pure ok
            )
            adjointCoreTests
    let passed = length (filter id results)
        total = length results
    putStrLn ("Adjoint core suite: " ++ show passed ++ "/" ++ show total ++ " passed.")
    unless (and results) exitFailure

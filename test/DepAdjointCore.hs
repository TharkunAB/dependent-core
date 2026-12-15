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
    AdjointOk (..),
    LinearLogicalCertified (..),
    adjointNoCoDeclInLogicalMode,
    adjointNoFixInLogicalMode,
    certifyLinearLogical,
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
import DHCore.Dep.Logical (checkLogicalSig, mkLogicalWfSig)
import DHCore.Dep.Logical.ModeCheck (
    checkModeOkClosed,
    noCoDeclInLogicalMode,
    noFixInLogicalMode,
 )
import DHCore.Dep.Sig (Con (..), Decl (..), Sig, Slot (..))
import DHCore.Dep.Syntax (Expr (..), Kind (..), MatchFlag (..), RetVis (..), SlotTag (..), TermMode (..), Ty (..))
import qualified DHCore.Dep.SystemDE.Syntax as SDE
import DHCore.Dep.Typing (EvalMode (..))
import qualified DHCore.Dep.Typing as CoreTyping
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
import qualified Data.Logic.Adjoint.Mode.Dependent as Adj
import Data.Logic.Hilbert.Dependent (Tier (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void)
import DepModeOkFix (
    fixInCaseExpr,
    fixInCaseRExpr,
    modeOkFixInCaseRRejected,
    modeOkFixInCaseRejected,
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
    , MkDecl [KTy (TCon n0)] [MkCon [SField TMultMany (TCon n0)]]
    ]

-- | Closed @%L@ + @%1@ identity: @\(x %1 :: Nat) -> x@.
linLogIdExpr :: Expr
linLogIdExpr = ELam ModeL TMultOne (TCon n0) (EVar n0)

-- | Closed @%L@ + @%1@ composition: @\(f %1 :: Nat %L %1 -> Nat) (g %1 :: Nat %L %1 -> Nat) (x %1 :: Nat) -> f (g x)@.
linLogCompExpr :: Expr
linLogCompExpr =
    let arrTy = TArr ModeL uFlag TMultOne (TCon n0) (TCon n0)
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

-- | Runtime and proof-forcing tests for Layer 2 Core adjoint mode unification.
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

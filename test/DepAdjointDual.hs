{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Wall -Werror -Werror=incomplete-patterns #-}

{- | Verification suite for Adjoint Logic Layer 4:
involutive dual mode theories and Ghost Doubling ("Data.Logic.Adjoint.Dual.Dependent"),
Hook-Howe strong existential stratification and erased type-argument mode checking
("DHCore.Dep.Logical.Universe", "DHCore.Dep.Logical.ModeCheck"), and suspended
@%P@ thunks inside @ModeL@ NbE ("DHCore.Dep.Logical.ModeFundamental").
-}
module DepAdjointDual (
    adjointDualTests,
    main,
) where

import Control.Monad (unless)
import DHCore.Dep.Check (Checked (..), checkClosed, wfSig)
import DHCore.Dep.Logical (
    CanonicalData (..),
    Level (..),
    LogicalNF (..),
    NeedNormalizes (..),
    NormalizesTo (..),
    RNormalizes (..),
    checkLogicalSig,
    mkLogicalWfSig,
 )
import DHCore.Dep.Logical.ModeCheck (
    noFixInErasedTAppLogicalMode,
    noPackKTypeInLogicalMode,
    noPrivateFieldKTypeInLogicalMode,
    noTExistsKTypeInTAppLogicalMode,
    noUnpackKTypeInLogicalMode,
 )
import DHCore.Dep.Logical.ModeFundamental (
    LogicalModeOk (..),
    StratSideOk (..),
    checkLogicalModeOkClosed,
    modeCanonicalData,
    modeNormalize,
    modeNormalizeNeed,
    modeNormalizeRuntime,
    modeReifyClosed,
 )
import DHCore.Dep.Logical.Universe (
    noExistsInLogicalKind0,
    noExistsTypeAtL0,
 )
import DHCore.Dep.Sig (Con (..), Decl (..), Found (..), Sig, Slot (..), lookupAt)
import DHCore.Dep.Syntax (Expr (..), MatchFlag (..), RetVis (..), SlotTag (..), TermMode (..), Ty (..))
import Data.Logic.Adjoint.Dual.Dependent (
    AllHypBelow (..),
    BothWeak (..),
    Compat (..),
    CtxCompat (..),
    DualCompGe (..),
    DualCopy (..),
    DualModeHom (..),
    DualModeTheory (..),
    GhostGe (..),
    GhostMode (..),
    HypMode (..),
    IntEnvGe (..),
    LKGe (..),
    LKHasRule (..),
    LKMode (..),
    LLGe (..),
    LLHasRule (..),
    LLMode (..),
    ModeEquiv (..),
    Polarity (..),
    Rigid (..),
    SameStructSig (..),
    TwoInSeq (..),
    TwoSidedRigid (..),
    ValueMode (..),
    WfSeq (..),
    compatSym,
    dualCompNoCrossNegPos,
    dualCompNoCrossPosNeg,
    dualCompletion,
    dualCopyInv (..),
    dualCopyInvId,
    ghostCompatL0C0,
    ghostCompatL0L0,
    ghostCompatLC0,
    ghostCompatLL,
    ghostDual (..),
    ghostErase (..),
    ghostEraseHom,
    ghostEraseIdem,
    ghostHypC0,
    ghostIncompatL0L,
    ghostIncompatLL0,
    ghostIncompatU0L,
    ghostIncompatU0L0,
    ghostKappa (..),
    ghostKappaAfterErase,
    ghostKappaHom,
    ghostL0TwoSidedRigid,
    ghostLTwoSidedRigid,
    ghostModeTheory,
    ghostOnlyHypC0,
    ghostOnlyValueU0,
    ghostValueU0,
    homPreservesWfSeq,
    hypModeNoCriticalPair,
    intEnvCtxGeToSeq,
    intEnvNoTwoPos,
    intEnvSeqToCtxGe,
    intuitionisticEnvelope,
    lemma92AtMostOneValue,
    lemma92ForcedShape,
    lkBothWeak,
    lkDual,
    lkDualModeTheory,
    lkNoValueMode,
    llDual (..),
    llDualModeTheory,
    llHypC,
    llLinearTwoSidedRigid,
    llValueU,
    prop926LevelsCollapse,
    prop926NoStrictGap,
    rigidNoCriticalPair,
    valueModeNoCriticalPair,
 )
import Data.Logic.Adjoint.Mode.Dependent (
    CtxGe (..),
    LNLGe (..),
    ModeAnn (..),
    ModeTheory (..),
    lnlModeTheory,
 )
import Data.Logic.Adjoint.Mode.Dependent qualified as Adj
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void)
import DepModeOkFix (
    modeOkFixInErasedTAppRejected,
    modeOkNestedFixInErasedTAppRejected,
    modeOkPackKTypeRejected,
    modeOkTExistsKTypeInTAppRejected,
    universeExistsIdxAtL0Ok,
    universeExistsInLogicalKind0Rejected,
    universeExistsKTypeAtL0Rejected,
    universeExistsKTypeAtL1Ok,
 )
import GHC.List (List)
import GHC.Tuple (Tuple2, Unit)
import System.Exit (exitFailure)

n0, n1 :: Nat
n0 = Zero
n1 = Succ Zero

uFlag :: Ty
uFlag = TTm (EMatch Unmatchable)

-- | Signature with Peano @Nat@ (0) and @ThunkBox@ (1) storing a suspended @%P@ arrow.
natThunkSig :: Sig
natThunkSig =
    [ MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon n0)]]
    , MkDecl [] [MkCon [SField TMultMany (TArr ModeP uFlag TMultMany (TCon n0) (TCon n0))]]
    ]

-- | Bare closed suspended @%P@ thunk @\(x :: Nat) %P -> fix y. y@.
bareSuspendedThunk :: Expr
bareSuspendedThunk = ELam ModeP TMultMany (TCon n0) (EFix (TCon n0) (EVar n0))

-- | Bare closed suspended retained @%P@ thunk @foreach (x :: Nat) %P -> fix y. y@.
bareSuspendedRetThunk :: Expr
bareSuspendedRetThunk = ELamR ModeP Required TMultMany (TCon n0) (EFix (TCon n0) (EVar n0))

-- | Closed @%L@ application passing a suspended @%P@ thunk and returning @Z@.
applyConstToThunk :: Expr
applyConstToThunk =
    EApp
        (ELam ModeL TMultMany (TArr ModeP uFlag TMultMany (TCon n0) (TCon n0)) (ECon n0 n0 [] [] [] [] []))
        bareSuspendedThunk

-- | Closed @%L@ case projecting a suspended @%P@ thunk from @MkThunkBox@.
projectBoxedThunk :: Expr
projectBoxedThunk =
    let thunkTy = TArr ModeP uFlag TMultMany (TCon n0) (TCon n0)
     in ECase
            TMultMany
            (ECon n1 n0 [] [TagTm] [] [] [bareSuspendedThunk])
            thunkTy
            [ELamR ModeP Required TMultMany thunkTy (EVar n0)]

-- | Compile-time witnesses for dual completion and the intuitionistic envelope.
testDualCompletionWitness :: Bool
testDualCompletionWitness =
    let dmtComp = dualCompletion lnlModeTheory
        dmtEnv = intuitionisticEnvelope lnlModeTheory
        eqPos = dualCopyInvId (MkDualCopy Pos Adj.ModeU) :: dualCopyInv (dualCopyInv (MkDualCopy Pos Adj.ModeU)) :~: MkDualCopy Pos Adj.ModeU
        eqNeg = dualCopyInvId (MkDualCopy Neg Adj.ModeL) :: dualCopyInv (dualCopyInv (MkDualCopy Neg Adj.ModeL)) :~: MkDualCopy Neg Adj.ModeL
        _noCross1 = dualCompNoCrossPosNeg :: DualCompGe LNLGe (MkDualCopy Pos Adj.ModeU) (MkDualCopy Neg Adj.ModeL) -> Void
        _noCross2 = dualCompNoCrossNegPos :: DualCompGe LNLGe (MkDualCopy Neg Adj.ModeL) (MkDualCopy Pos Adj.ModeU) -> Void
        _noTwoPos = intEnvNoTwoPos :: Compat (IntEnvGe LNLGe) dualCopyInv (MkDualCopy Pos Adj.ModeU) (MkDualCopy Pos Adj.ModeL) -> Void
        ctxGe :: CtxGe LNLGe Adj.ModeL [MkModeAnn Adj.ModeU Zero, MkModeAnn Adj.ModeL (Succ Zero)]
        ctxGe = CtxGeCons LNLGeUL (CtxGeCons LNLGeRefl CtxGeNil)
        wfSeq :: WfSeq (Compat (IntEnvGe LNLGe) dualCopyInv) (MkModeAnn (MkDualCopy Pos Adj.ModeL) Zero : [MkModeAnn (MkDualCopy Neg Adj.ModeU) Zero, MkModeAnn (MkDualCopy Neg Adj.ModeL) (Succ Zero)])
        wfSeq = intEnvCtxGeToSeq ctxGe
        ctxGeBack = intEnvSeqToCtxGe lnlModeTheory [MkModeAnn Adj.ModeU Zero, MkModeAnn Adj.ModeL (Succ Zero)] wfSeq
        _geComp = mtRefl (dmtBase dmtComp) :: DualCompGe LNLGe (MkDualCopy Pos Adj.ModeU) (MkDualCopy Pos Adj.ModeU)
        _geEnv = mtRefl (dmtBase dmtEnv) :: IntEnvGe LNLGe (MkDualCopy Pos Adj.ModeU) (MkDualCopy Pos Adj.ModeU)
     in case (eqPos, eqNeg, ctxGeBack) of
            (Refl, Refl, CtxGeCons _ (CtxGeCons _ CtxGeNil)) -> True

-- | Constant mode assignment used to instantiate Proposition 9.26.
constLLU :: Bool -> LLMode
constLLU _ = LLU

-- | Compile-time witnesses for Lemma 9.2, Proposition 9.4, and Proposition 9.26.
testLemma92AndProp926 :: Bool
testLemma92AndProp926 =
    let wfLL :: WfSeq (Compat LLGe llDual) [MkModeAnn LLU n0, MkModeAnn LLC n0, MkModeAnn LLC n1]
        wfLL =
            WfSeqCons
                (CtxCompatCons (MkCompat LLGeRefl) (CtxCompatCons (MkCompat LLGeRefl) CtxCompatNil))
                (WfSeqCons (CtxCompatCons (MkCompat LLGeUC) CtxCompatNil) (WfSeqCons CtxCompatNil WfSeqNil))
        allHyp :: AllHypBelow (HypMode LLGe llDual LLHasRule) LLGe LLC [MkModeAnn LLC n0, MkModeAnn LLC n1]
        allHyp = lemma92ForcedShape llDualModeTheory LLU llValueU wfLL
        _noTwoVal :: TwoInSeq [MkModeAnn LLU n0, MkModeAnn LLC n0, MkModeAnn LLC n1] LLU LLU -> Void
        _noTwoVal two = lemma92AtMostOneValue llDualModeTheory LLU LLU wfLL two llValueU llValueU
        _noCritLL = valueModeNoCriticalPair llValueU :: BothWeak LLHasRule llDual LLU -> Void
        _noCritHyp = hypModeNoCriticalPair llDualModeTheory LLC llHypC :: BothWeak LLHasRule llDual LLC -> Void
        _noCritLin = case llLinearTwoSidedRigid of MkTwoSidedRigid _ noDual -> rigidNoCriticalPair (MkRigid noDual) :: BothWeak LLHasRule llDual LLL -> Void
        lkBW :: BothWeak LKHasRule lkDual ModeK
        lkBW = lkBothWeak
        _lkNoVal :: ValueMode LKGe lkDual LKHasRule ModeK -> Void
        _lkNoVal = lkNoValueMode
        _lkDmt = lkDualModeTheory
        allCompatLL :: foreach (i :: Bool) (j :: Bool) -> Compat LLGe llDual (llDual (constLLU i)) (constLLU j)
        allCompatLL _ _ = MkCompat LLGeRefl
        collapse = prop926LevelsCollapse constLLU llDualModeTheory allCompatLL False True
        _noGap =
            prop926NoStrictGap llDualModeTheory LLC (\(g :: LLGe LLC LLU) -> case g of {}) ::
                Compat LLGe llDual LLU LLU -> Void
        _sym = compatSym llDualModeTheory LLC (MkCompat LLGeUC)
     in case (allHyp, lkBW, collapse) of
            (AllHypBelowCons _ _ (AllHypBelowCons _ _ AllHypBelowNil), MkBothWeak _ _, (MkModeEquiv _ _, MkSameStructSig _ _)) -> True

-- | Compile-time witnesses for Ghost Doubling @M_G@ and its mode homomorphisms.
testGhostDoubling :: Bool
testGhostDoubling =
    let eqU = dmtDualInv ghostModeTheory GMU0 :: ghostDual (ghostDual GMU0) :~: GMU0
        eqL = dmtDualInv ghostModeTheory GML :: ghostDual (ghostDual GML) :~: GML
        eqL0 = dmtDualInv ghostModeTheory GML0 :: ghostDual (ghostDual GML0) :~: GML0
        eqC = dmtDualInv ghostModeTheory GMC0 :: ghostDual (ghostDual GMC0) :~: GMC0
        eqIdemL = ghostEraseIdem GML :: ghostErase (ghostErase GML) :~: ghostErase GML
        eqKappaErase = ghostKappaAfterErase GML :: ghostKappa (ghostErase GML) :~: ghostKappa GML
        vU = ghostValueU0
        onlyV = ghostOnlyValueU0 GMU0 vU :: GMU0 :~: GMU0
        hC = ghostHypC0
        onlyH = ghostOnlyHypC0 GMC0 hC :: GMC0 :~: GMC0
        rL = ghostLTwoSidedRigid
        rL0 = ghostL0TwoSidedRigid
        wfLC :: WfSeq (Compat GhostGe ghostDual) [MkModeAnn GML Zero, MkModeAnn GMC0 (Succ Zero)]
        wfLC = WfSeqCons (CtxCompatCons ghostCompatLC0 CtxCompatNil) (WfSeqCons CtxCompatNil WfSeqNil)
        wfErased :: WfSeq (Compat GhostGe ghostDual) [MkModeAnn GML0 Zero, MkModeAnn GMC0 (Succ Zero)]
        wfErased = homPreservesWfSeq ghostEraseHom [MkModeAnn GML Zero, MkModeAnn GMC0 (Succ Zero)] wfLC
        wfProjected :: WfSeq (Compat LLGe llDual) [MkModeAnn LLL Zero, MkModeAnn LLC (Succ Zero)]
        wfProjected = homPreservesWfSeq ghostKappaHom [MkModeAnn GML Zero, MkModeAnn GMC0 (Succ Zero)] wfLC
        _c1 = ghostCompatL0C0
        _c2 = ghostCompatLL
        _c3 = ghostCompatL0L0
        _i1 = ghostIncompatLL0 :: Compat GhostGe ghostDual GML GML0 -> Void
        _i2 = ghostIncompatL0L :: Compat GhostGe ghostDual GML0 GML -> Void
        _i3 = ghostIncompatU0L :: Compat GhostGe ghostDual GMU0 GML -> Void
        _i4 = ghostIncompatU0L0 :: Compat GhostGe ghostDual GMU0 GML0 -> Void
        _homK = homGe ghostKappaHom GGU0L :: LLGe LLU LLL
        _homE = homGe ghostEraseHom GGU0L :: GhostGe GMU0 GML0
     in case (eqU, eqL, eqL0, eqC, eqIdemL, eqKappaErase, onlyV, onlyH) of
            (Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl) ->
                case (rL, rL0, wfErased, wfProjected) of
                    (MkTwoSidedRigid _ _, MkTwoSidedRigid _ _, WfSeqCons _ _, WfSeqCons _ _) -> True

-- | Compile-time witnesses for Commit 2 Hook-Howe and MSTApp soundness closures.
testCommit2SoundnessWitnesses :: Bool
testCommit2SoundnessWitnesses =
    let _noEx0 = noExistsTypeAtL0
        _noExKind0 = noExistsInLogicalKind0
        _noFixTApp = noFixInErasedTAppLogicalMode
        _noPack = noPackKTypeInLogicalMode
        _noUnpack = noUnpackKTypeInLogicalMode
        _noPriv = noPrivateFieldKTypeInLogicalMode
        _noTExTApp = noTExistsKTypeInTAppLogicalMode
        _w1 = modeOkFixInErasedTAppRejected
        _w2 = modeOkNestedFixInErasedTAppRejected
        _w3 = modeOkPackKTypeRejected
        _w4 = modeOkTExistsKTypeInTAppRejected
        _w5 = universeExistsKTypeAtL0Rejected
        _w6 = universeExistsInLogicalKind0Rejected
     in case (universeExistsIdxAtL0Ok, universeExistsKTypeAtL1Ok) of
            (_, _) -> True

-- | Runtime and proof-forcing checks for Commit 3 suspended @%P@ thunks via 'ModeFundamental'.
testSuspendedProgThunksInModeFundamental :: Bool
testSuspendedProgThunksInModeFundamental =
    case (wfSig natThunkSig, checkLogicalSig natThunkSig) of
        (Just ws, Just lsig) ->
            let lws = mkLogicalWfSig natThunkSig ws lsig
                okBare = case checkClosed natThunkSig bareSuspendedThunk of
                    Just (Checked _ ty ht) -> case checkLogicalModeOkClosed natThunkSig L0 bareSuspendedThunk ty ht of
                        Just lm@(MkLogicalModeOk _ _ (SSLamProg _ _ _)) ->
                            case (modeNormalize natThunkSig bareSuspendedThunk ty lws lm, modeNormalizeRuntime natThunkSig bareSuspendedThunk ty lws lm, modeNormalizeNeed natThunkSig bareSuspendedThunk ty lws lm, modeReifyClosed natThunkSig bareSuspendedThunk ty lws lm) of
                                (NormalizesTo v _ _, RNormalizes rv _ _, NeedNormalizes nv _ _ _, NFValue nf _ _ _) ->
                                    v == bareSuspendedThunk && v == nf && rv == nv
                        _ -> False
                    Nothing -> False
                okBareRet = case checkClosed natThunkSig bareSuspendedRetThunk of
                    Just (Checked _ ty ht) -> case checkLogicalModeOkClosed natThunkSig L0 bareSuspendedRetThunk ty ht of
                        Just lm@(MkLogicalModeOk _ _ (SSLamRProg _ _ _)) ->
                            case (modeNormalize natThunkSig bareSuspendedRetThunk ty lws lm, modeReifyClosed natThunkSig bareSuspendedRetThunk ty lws lm) of
                                (NormalizesTo v _ _, NFValue nf _ _ _) ->
                                    v == bareSuspendedRetThunk && v == nf
                        _ -> False
                    Nothing -> False
                okApply = case checkClosed natThunkSig applyConstToThunk of
                    Just (Checked _ (TCon Zero) ht) -> case checkLogicalModeOkClosed natThunkSig L0 applyConstToThunk (TCon Zero) ht of
                        Just lm -> case lookupAt natThunkSig Zero of
                            Just (Found (MkDecl [] cs) ld) ->
                                case modeCanonicalData natThunkSig Zero [] cs [] applyConstToThunk lws ld lm of
                                    CanonicalData j _ _ _ _ _ _ -> j == n0
                            _ -> False
                        Nothing -> False
                    _ -> False
                okProject = case checkClosed natThunkSig projectBoxedThunk of
                    Just (Checked _ ty ht) -> case checkLogicalModeOkClosed natThunkSig L0 projectBoxedThunk ty ht of
                        Just lm ->
                            case (modeNormalize natThunkSig projectBoxedThunk ty lws lm, modeReifyClosed natThunkSig projectBoxedThunk ty lws lm) of
                                (NormalizesTo v _ _, NFValue nf _ _ _) ->
                                    v == bareSuspendedThunk && v == nf
                        Nothing -> False
                    Nothing -> False
             in okBare && okBareRet && okApply && okProject
        _ -> False

-- | Verification tests for Layer 4 dual mode theories, §9 soundness gaps, and suspended @%P@ thunks.
adjointDualTests :: List (Tuple2 String Bool)
adjointDualTests =
    [ ("Adjoint.Dual: dualCompletion and intuitionisticEnvelope laws and sequent equivalence", testDualCompletionWitness)
    , ("Adjoint.Dual: Lemma 9.2 forced single-conclusion shape, Prop. 9.4 boundary, and Prop. 9.26 universe collapse", testLemma92AndProp926)
    , ("Adjoint.Dual: Ghost Doubling M_G uniqueness, two-sided rigidity, and kappa/erase homomorphisms", testGhostDoubling)
    , ("Adjoint.Dual: Hook-Howe strong existential L0 rejection and MSTApp erased-arg mode soundness witnesses", testCommit2SoundnessWitnesses)
    , ("Adjoint.Dual: ModeFundamental admits SSLamProg/SSLamRProg suspended %P thunks and normalizes canonically", testSuspendedProgThunksInModeFundamental)
    ]

-- | Standalone runner for the Layer 4 dual adjoint verification suite.
main :: IO Unit
main = do
    results <-
        mapM
            ( \(label, ok) -> do
                putStrLn ((if ok then "PASS " else "FAIL ") ++ label)
                pure ok
            )
            adjointDualTests
    let passed = length (filter id results)
        total = length results
    putStrLn ("Adjoint dual suite: " ++ show passed ++ "/" ++ show total ++ " passed.")
    unless (and results) exitFailure

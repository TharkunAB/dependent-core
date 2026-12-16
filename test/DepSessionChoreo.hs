{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ListTuplePuns #-}
{-# OPTIONS_GHC -Wall -Werror -Werror=incomplete-patterns #-}

{- | Verification suite for Dependent Linear/Adjoint Session Types
("Data.Session.Dependent") and Dependent Choreographic Programming with
Verified Static Endpoint Projection ("Data.Choreo.Dependent").
-}
module DepSessionChoreo (
    sessionChoreoTests,
    main,
) where

import Control.Monad (unless)
import Data.Choreo.Dependent (
    At (..),
    Choreo (..),
    DValTy (..),
    ExecResult (..),
    GlobalStep (..),
    LenExpr (..),
    LocalOp (..),
    MatchedStep (..),
    NeqLoc (..),
    NetProgress (..),
    NetState (..),
    NetStep (..),
    NetStepStar (..),
    NetTy (..),
    OffloadLoc (..),
    ProjAt (..),
    SimResult (..),
    SingLoc (..),
    StepLabel (..),
    WfChoreo (..),
    WfOp (..),
    choreoDeadlockFree,
    countCpuOps (..),
    countGpuOps (..),
    cpuInOffload,
    cpuProjNoGpuKernel,
    cpuProjZeroGpuOps,
    eppSound,
    eppSoundStar,
    gpuInOffload,
    gpuMapDoubleKernel,
    gpuMapNotKernel,
    gpuMapSuccKernel,
    gpuProjNoCpuStaging,
    gpuProjZeroCpuOps,
    gpuReduceAndKernel,
    gpuReduceSumKernel,
    hasCpuStaging (..),
    hasGpuKernel (..),
    localToSession (..),
    localTraceFor (..),
    noCpuOpOnGpu,
    noGpuOpOnCpu,
    noSelfComm,
    offloadBoolChoreo (..),
    offloadBoolCpuNoGpu,
    offloadBoolGpuNoCpu,
    offloadBoolTracesDual,
    offloadBranchChoreo (..),
    offloadBranchCpuNoGpu,
    offloadBranchGpuNoCpu,
    offloadBranchTracesDualF,
    offloadBranchTracesDualT,
    offloadMapChoreo (..),
    offloadMapCpuNoGpu,
    offloadMapCpuZeroGpuOps,
    offloadMapGpuNoCpu,
    offloadMapGpuZeroCpuOps,
    offloadMapTracesDual,
    otherLocInv,
    project (..),
    projectAt (..),
    projectPreservesWf,
    projectSessionsDual,
    projectTracesDual,
    stepChoreo,
    stepMatched,
    unAt,
    unHere,
    wfOffloadBool,
    wfOffloadBranch,
    wfOffloadMap,
 )
import Data.Logic.Adjoint.Dual.Dependent (
    Compat (..),
    DualModeHom (..),
    GhostGe (..),
    GhostMode (..),
    HypMode (..),
    LLGe (..),
    LLMode (..),
    TwoSidedRigid (..),
    ValueMode (..),
    WfSeq (..),
 )
import Data.Logic.Adjoint.Mode.Dependent (
    AffGe (..),
    AffHasRule (..),
    StructRule (..),
 )
import Data.Nat.Dependent (Nat (..), eqNat)
import Data.Session.Dependent (
    Config (..),
    Cont (..),
    DualPair (..),
    Proc (..),
    Progress (..),
    RunTrace (..),
    SessGe (..),
    SessHasRule (..),
    SessMode (..),
    Session (..),
    SingMode (..),
    StepResult (..),
    TraceAction (..),
    Val (..),
    ValTy (..),
    WfSession (..),
    WfSessionHead (..),
    WfStepResult (..),
    affToSessGe,
    affToSessRule,
    affineCancelExample,
    affineProto (..),
    dualActionInv,
    dualPairCompat,
    dualPairSym,
    dualPreservesWf,
    dualPreservesWfHead,
    dualProgress,
    dualSession (..),
    dualSessionCompat,
    dualSessionInv,
    dualSessionWfSeq,
    dualTrace (..),
    dualTraceInv,
    eqVal,
    evalContDual,
    ghostToSessHom,
    llToSessHom,
    noLinearUpToShared,
    noMismatchedModeShared,
    noMismatchedPayload,
    noMismatchedVecLen,
    noOfferOffer,
    noRecvEnd,
    noRecvRecv,
    noRecvValRecvVal,
    noSelectSelect,
    noSendEnd,
    noSendSend,
    noSendValSendVal,
    noShiftDownShiftDown,
    noShiftUpShiftUp,
    runSharedServicePair,
    runVecTransfer,
    sessAffineCanWeaken,
    sessAffineNoContr,
    sessDual (..),
    sessDualModeTheory,
    sessHypShared,
    sessLinearNoContr,
    sessLinearNoWeak,
    sessLinearTwoSidedRigid,
    sessNotAffGeShared,
    sessNotLinGeAff,
    sessNotLinGeShared,
    sessOnlyHypShared,
    sessOnlyValueShared,
    sessValueShared,
    sharedDoubleCont (..),
    sharedServiceProto (..),
    sharedVecCont (..),
    stepConfigLinear,
    stepPreservesDual,
    stepPreservesWf,
    vecTransferCont (..),
    vecTransferReceiver,
    vecTransferSender,
 )
import Data.Type.Equality ((:~:) (Refl))
import Data.Vec.Dependent (Vec (..), replicateVec)
import Data.Void (Void)
import System.Exit (exitFailure)

n0, n1, n2, n3, n4, n5, n8, n12, n14 :: Nat
n0 = Zero
n1 = Succ n0
n2 = Succ n1
n3 = Succ n2
n4 = Succ n3
n5 = Succ n4
n8 = Succ (Succ (Succ n5))
n12 = Succ (Succ (Succ (Succ n8)))
n14 = Succ (Succ n12)

vecToList :: Vec a n -> [a]
vecToList VNil = []
vecToList (VCons x xs) = x : vecToList xs

-- ---------------------------------------------------------------------------
-- Compile-time Refl static partitioning and trace-duality proofs
-- ---------------------------------------------------------------------------

ctMapCpuNoGpu :: hasGpuKernel (project CPU (offloadMapChoreo True)) :~: False
ctMapCpuNoGpu = Refl

ctMapGpuNoCpu :: hasCpuStaging (project GPU (offloadMapChoreo True)) :~: False
ctMapGpuNoCpu = Refl

ctMapCpuZeroGpuOps :: countGpuOps (project CPU (offloadMapChoreo True)) :~: Zero
ctMapCpuZeroGpuOps = Refl

ctMapGpuZeroCpuOps :: countCpuOps (project GPU (offloadMapChoreo True)) :~: Zero
ctMapGpuZeroCpuOps = Refl

ctMapGpuOneKernel :: countGpuOps (project GPU (offloadMapChoreo True)) :~: Succ Zero
ctMapGpuOneKernel = Refl

ctBranchCpuNoGpu :: hasGpuKernel (project CPU (offloadBranchChoreo True)) :~: False
ctBranchCpuNoGpu = Refl

ctBranchGpuNoCpu :: hasCpuStaging (project GPU (offloadBranchChoreo True)) :~: False
ctBranchGpuNoCpu = Refl

ctBoolCpuNoGpu :: hasGpuKernel (project CPU (offloadBoolChoreo False)) :~: False
ctBoolCpuNoGpu = Refl

ctBoolGpuNoCpu :: hasCpuStaging (project GPU (offloadBoolChoreo False)) :~: False
ctBoolGpuNoCpu = Refl

ctMapTracesDualAnyN ::
    foreach (n :: Nat) ->
    localTraceFor n True (project GPU (offloadMapChoreo True))
        :~: dualTrace sessDual (localTraceFor n True (project CPU (offloadMapChoreo True)))
ctMapTracesDualAnyN _ = Refl

ctBranchTracesDualT ::
    foreach (n :: Nat) ->
    localTraceFor n True (project GPU (offloadBranchChoreo True))
        :~: dualTrace sessDual (localTraceFor n True (project CPU (offloadBranchChoreo True)))
ctBranchTracesDualT _ = Refl

ctBranchTracesDualF ::
    foreach (n :: Nat) ->
    localTraceFor n False (project GPU (offloadBranchChoreo True))
        :~: dualTrace sessDual (localTraceFor n False (project CPU (offloadBranchChoreo True)))
ctBranchTracesDualF _ = Refl

-- ---------------------------------------------------------------------------
-- Test 1: Session mode theory and homomorphisms
-- ---------------------------------------------------------------------------

testSessionModeTheory :: Bool
testSessionModeTheory =
    let eqV = sessOnlyValueShared SMShared sessValueShared
        eqHyp = sessOnlyHypShared SMSharedHyp sessHypShared
        eqLL = homDual llToSessHom LLU
        eqGhost = homDual ghostToSessHom GMU0
        _rig = sessLinearTwoSidedRigid
        _affW = sessAffineCanWeaken
        _affNC = sessAffineNoContr :: SessHasRule SRContr SMAff -> Void
        _linNW = sessLinearNoWeak :: SessHasRule SRWeak SMLin -> Void
        _linNC = sessLinearNoContr :: SessHasRule SRContr SMLin -> Void
        _notLS = sessNotLinGeShared :: SessGe SMLin SMShared -> Void
        _notAS = sessNotAffGeShared :: SessGe SMAff SMShared -> Void
        _notLA = sessNotLinGeAff :: SessGe SMLin SMAff -> Void
        _llGe = homGe llToSessHom LLGeUL
        _ghGe = homGe ghostToSessHom GGU0L
        _affGe = affToSessGe AffGeUA
        _affRule = affToSessRule AffWeakA
     in case (eqV, eqHyp, eqLL, eqGhost, sessValueShared, sessHypShared, _rig) of
            (Refl, Refl, Refl, Refl, MkValueMode _ _ _ _, MkHypMode _, MkTwoSidedRigid _ _) -> True

-- ---------------------------------------------------------------------------
-- Test 2: Exact involutive duality, compatibility, and negative Void proofs
-- ---------------------------------------------------------------------------

checkSessionInvCompat :: foreach (s :: Session SessMode) -> Bool
checkSessionInvCompat s =
    case ( dualSessionInv sessDualModeTheory s
         , dualSessionCompat sessDualModeTheory s
         , dualSessionWfSeq sessDualModeTheory s
         ) of
        (Refl, MkCompat _, WfSeqCons _ _) -> True

checkContDual :: foreach (c :: Cont SessMode VTNat) (x :: Val VTNat) -> Bool
checkContDual c x =
    case evalContDual sessDualModeTheory c x of
        Refl -> True

checkDualPairCompat ::
    foreach (s1 :: Session SessMode) (s2 :: Session SessMode) ->
    DualPair SessMode sessDual s1 s2 ->
    Bool
checkDualPairCompat s1 s2 dp =
    case dualPairCompat sessDualModeTheory s1 s2 dp of
        MkCompat _ -> True

testSessionDualityAndNegatives :: Bool
testSessionDualityAndNegatives =
    let wfHead :: WfSessionHead SessGe (dualSession sessDual (ShiftUp SMShared SMLin (End SMLin)))
        wfHead = dualPreservesWfHead sessDualModeTheory (WfHeadShiftUp SGSharedLin)
        wfVec :: WfSession (Send SMLin VTNat (KPos vecTransferCont))
        wfVec = WfSendPos (\(ValNat _) -> WfRecvVal WfEnd)
        wfVecDual = dualPreservesWf wfVec
        wfSrv ::
            WfSession
                ( ShiftUp
                    SMShared
                    SMLin
                    ( Offer
                        SMLin
                        (Recv SMLin VTNat (KPos sharedDoubleCont))
                        (Recv SMLin VTNat (KPos sharedVecCont))
                    )
                )
        wfSrv =
            WfShiftUp
                SGSharedLin
                ( WfOffer
                    (WfRecvPos (\(ValNat _) -> WfSendVal WfEnd))
                    (WfRecvPos (\(ValNat _) -> WfSendVal WfEnd))
                )
        wfSrvDual = dualPreservesWf wfSrv
        dpSym = dualPairSym (DPForward :: DualPair SessMode sessDual (ShiftUp SMShared SMLin (End SMLin)) (dualSession sessDual (ShiftUp SMShared SMLin (End SMLin))))
        _noSS = noSendSend :: DualPair SessMode sessDual (Send SMLin VTNat (KPos vecTransferCont)) (Send SMLin VTNat (KPos vecTransferCont)) -> Void
        _noRR = noRecvRecv :: DualPair SessMode sessDual (Recv SMLin VTNat (KPos vecTransferCont)) (Recv SMLin VTNat (KPos vecTransferCont)) -> Void
        _noSV = noSendValSendVal :: DualPair SessMode sessDual (SendVal SMLin VTNat (End SMLin)) (SendVal SMLin VTNat (End SMLin)) -> Void
        _noRV = noRecvValRecvVal :: DualPair SessMode sessDual (RecvVal SMLin VTNat (End SMLin)) (RecvVal SMLin VTNat (End SMLin)) -> Void
        _noSE = noSendEnd :: DualPair SessMode sessDual (Send SMLin VTNat (KPos vecTransferCont)) (End SMLin) -> Void
        _noRE = noRecvEnd :: DualPair SessMode sessDual (Recv SMLin VTNat (KPos vecTransferCont)) (End SMLin) -> Void
        _noSel = noSelectSelect :: DualPair SessMode sessDual (Select SMLin (End SMLin) (End SMLin)) (Select SMLin (End SMLin) (End SMLin)) -> Void
        _noOff = noOfferOffer :: DualPair SessMode sessDual (Offer SMLin (End SMLin) (End SMLin)) (Offer SMLin (End SMLin) (End SMLin)) -> Void
        _noSU = noShiftUpShiftUp :: DualPair SessMode sessDual (ShiftUp SMShared SMLin (End SMLin)) (ShiftUp SMShared SMLin (End SMLin)) -> Void
        _noSD = noShiftDownShiftDown :: DualPair SessMode sessDual (ShiftDown SMSharedHyp SMLin (End SMLin)) (ShiftDown SMSharedHyp SMLin (End SMLin)) -> Void
        _noPay = noMismatchedPayload :: DualPair SessMode sessDual (Send SMLin VTNat (KPos sharedDoubleCont)) (Recv SMLin VTBool (KPos (\_ -> End SMLin))) -> Void
        _noLen = noMismatchedVecLen :: DualPair SessMode sessDual (SendVal SMLin (VTVecBool Zero) (End SMLin)) (RecvVal SMLin (VTVecBool (Succ n2)) (End SMLin)) -> Void
        _noMode = noMismatchedModeShared :: DualPair SessMode sessDual (End SMShared) (End SMShared) -> Void
        _noUp = noLinearUpToShared :: WfSessionHead SessGe (ShiftUp SMLin SMShared (End SMShared)) -> Void
        _srvVecCont = sharedVecCont (ValNat n2)
        _srvProto = sharedServiceProto SMShared
     in case ( dualActionInv sessDualModeTheory (ActShiftUp SMShared SMLin)
             , dualTraceInv sessDualModeTheory [ActSend SMLin VTNat, ActRecv SMLin (VTVecBool (Succ Zero)), ActEnd SMLin]
             , wfHead
             , wfVecDual
             , wfSrvDual
             ) of
            (Refl, Refl, WfHeadShiftDown _, WfRecvNeg _, WfShiftDown _ _) ->
                checkSessionInvCompat (Send SMLin VTNat (KPos vecTransferCont))
                    && checkSessionInvCompat _srvProto
                    && checkSessionInvCompat affineProto
                    && checkContDual (KPos vecTransferCont) (ValNat n3)
                    && checkDualPairCompat (dualSession sessDual (ShiftUp SMShared SMLin (End SMLin))) (ShiftUp SMShared SMLin (End SMLin)) dpSym

-- ---------------------------------------------------------------------------
-- Test 3: Session operational semantics, fidelity, progress, worked protocols
-- ---------------------------------------------------------------------------

testSessionOperationalAndProtocols :: Bool
testSessionOperationalAndProtocols =
    let cfg3 ::
            Config
                (Send SMLin VTNat (KPos vecTransferCont))
                (dualSession sessDual (Send SMLin VTNat (KPos vecTransferCont)))
                (Vec Bool (Succ (Succ (Succ Zero))))
                Nat
        cfg3 = MkConfig DPForward (vecTransferSender (Succ (Succ (Succ Zero)))) vecTransferReceiver
        wf1 :: WfSession (Send SMLin VTNat (KPos vecTransferCont))
        wf1 = WfSendPos (\(ValNat _) -> WfRecvVal WfEnd)
        wf2 = dualPreservesWf wf1
        progOk = case dualProgress cfg3 of
            ProgStep rel -> case stepPreservesDual rel of
                DPForward -> True
                DPBackward -> True
        linStepOk = case stepConfigLinear cfg3 of
            StepMoved (ActSend SMLin VTNat) (ActRecv SMLin VTNat) _ -> True
            _ -> False
        wfStepOk = case stepPreservesWf cfg3 wf1 wf2 of
            WfStepMoved _ _ _ -> True
            _ -> False
        vecRunOk = case (runVecTransfer n0, runVecTransfer n3, runVecTransfer n5) of
            ( MkRunTrace v0 r0 tr0a tr0b Refl
                , MkRunTrace v3 r3 tr3a tr3b Refl
                , MkRunTrace v5 r5 tr5a tr5b Refl
                ) ->
                    eqVal (ValVecBool v0) (ValVecBool VNil)
                        && eqNat r0 n0
                        && eqVal (ValVecBool v3) (ValVecBool (replicateVec n3 True))
                        && eqNat r3 n3
                        && eqVal (ValVecBool v5) (ValVecBool (replicateVec n5 True))
                        && eqNat r5 n5
                        && tr0a == [ActSend SMLin VTNat, ActRecv SMLin (VTVecBool n0), ActEnd SMLin]
                        && tr0b == dualTrace sessDual tr0a
                        && tr3a == [ActSend SMLin VTNat, ActRecv SMLin (VTVecBool n3), ActEnd SMLin]
                        && tr3b == dualTrace sessDual tr3a
                        && tr5b == dualTrace sessDual tr5a
        srvRunOk = case runSharedServicePair n4 n3 of
            (MkRunTrace s1 c1 t1a t1b Refl, MkRunTrace s2 c2 t2a t2b Refl) ->
                eqNat s1 n4
                    && eqNat c1 n8
                    && eqNat s2 n3
                    && eqVal (ValVecBool c2) (ValVecBool (replicateVec n3 True))
                    && t1a == [ActShiftUp SMShared SMLin, ActOfferL SMLin, ActRecv SMLin VTNat, ActSend SMLin VTNat, ActEnd SMLin]
                    && t1b == dualTrace sessDual t1a
                    && t2a == [ActShiftUp SMShared SMLin, ActOfferR SMLin, ActRecv SMLin VTNat, ActSend SMLin (VTVecBool n3), ActEnd SMLin]
                    && t2b == dualTrace sessDual t2a
        affOk = case affineCancelExample of
            PEnd SMAffS r -> eqNat r n0
     in progOk && linStepOk && wfStepOk && vecRunOk && srvRunOk && affOk

-- ---------------------------------------------------------------------------
-- Test 4: Located values, pure linear GPU kernels, and universal partitioning
-- ---------------------------------------------------------------------------

testChoreoLocatedKernelsAndPartitioning :: Bool
testChoreoLocatedKernelsAndPartitioning =
    let eqInvC = otherLocInv CPU
        eqInvG = otherLocInv GPU
        pCC = projectAt CPU CPU (MkAt n4)
        pGC = projectAt GPU CPU (MkAt n4)
        pGG = projectAt GPU GPU (MkAt True)
        pCG = projectAt CPU GPU (MkAt True)
        _noSelf = noSelfComm :: NeqLoc CPU CPU -> Void
        _noGpuCpu = noGpuOpOnCpu :: WfOp CPU Zero (DVecNat (LConst n2)) (DVecNat (LConst n2)) (GpuMapSucc (LConst n2)) -> Void
        _noCpuGpu = noCpuOpOnGpu :: WfOp GPU Zero DUnit (DVecNat (LConst n2)) (CpuBuildRangeVec (LConst n2)) -> Void
        wfMapCpu = projectPreservesWf CPU (offloadMapChoreo True) wfOffloadMap
        wfMapGpu = projectPreservesWf GPU (offloadMapChoreo True) wfOffloadMap
        eqUnivNoGpu = cpuProjNoGpuKernel (offloadMapChoreo True) wfOffloadMap
        eqUnivNoCpu = gpuProjNoCpuStaging (offloadMapChoreo True) wfOffloadMap
        eqUnivZeroGpu = cpuProjZeroGpuOps (offloadMapChoreo True) wfOffloadMap
        eqUnivZeroCpu = gpuProjZeroCpuOps (offloadMapChoreo True) wfOffloadMap
        vec123 = VCons n1 (VCons n2 (VCons n3 VNil))
        vec234 = VCons n2 (VCons n3 (VCons n4 VNil))
        vec246 = VCons n2 (VCons n4 (VCons (Succ n5) VNil))
        kSuccOk = eqVal (ValVecNat (gpuMapSuccKernel vec123)) (ValVecNat vec234)
        kDblOk = eqVal (ValVecNat (gpuMapDoubleKernel vec123)) (ValVecNat vec246)
        kSumOk = eqNat (gpuReduceSumKernel vec246) n12
        kNotOk = eqVal (ValVecBool (gpuMapNotKernel (VCons False (VCons True VNil)))) (ValVecBool (VCons True (VCons False VNil)))
        kAndOk = gpuReduceAndKernel (VCons True (VCons True VNil)) && not (gpuReduceAndKernel (VCons True (VCons False VNil)))
     in case (eqInvC, eqInvG, eqUnivNoGpu, eqUnivNoCpu, eqUnivZeroGpu, eqUnivZeroCpu) of
            (Refl, Refl, Refl, Refl, Refl, Refl) ->
                case (pCC, pGC, pGG, pCG, wfMapCpu, wfMapGpu) of
                    (Here _, Elsewhere, Here b, Elsewhere, _, _) ->
                        b
                            && eqNat (unHere pCC) n4
                            && kSuccOk
                            && kDblOk
                            && kSumOk
                            && kNotOk
                            && kAndOk

-- ---------------------------------------------------------------------------
-- Test 5: Kalas-style simulation (eppSound, eppSoundStar) and deadlock-freedom
-- ---------------------------------------------------------------------------

countNetSteps :: NetStepStar net1 e1 s1 net2 e2 s2 -> Nat
countNetSteps NSSRefl = Zero
countNetSteps (NSSStep _ _ _ _ _ rest) = Succ (countNetSteps rest)

testChoreoSimulationAndOffloadExec :: Bool
testChoreoSimulationAndOffloadExec =
    let initMap4 = MkNetState (MkAt (ValNat n4)) (MkAt ValUnit)
        stepOk = case stepChoreo [] (offloadMapChoreo True) wfOffloadMap initMap4 of
            GSStep _ _ Refl Refl _ _ _ -> True
            GSDone _ _ _ _ _ -> False
        simOk = case eppSound [] (offloadMapChoreo True) wfOffloadMap initMap4 of
            SimStep _ _ Refl Refl _ _ _ -> True
            SimDone _ _ _ _ _ -> False
        dfOk = case choreoDeadlockFree [] (offloadMapChoreo True) wfOffloadMap initMap4 of
            NetProgStep _ -> True
            NetProgDone _ -> False
        dfRetOk = case choreoDeadlockFree [] CRet (WfCRet :: WfChoreo [CPU, GPU] Zero Zero (MkNetTy DNat DUnit) (MkNetTy DNat DUnit) CRet) initMap4 of
            NetProgDone Refl -> True
            NetProgStep _ -> False
        -- Execute offloadMapChoreo at n = 4: CPU builds [1,2,3,4], GPU maps Succ -> [2,3,4,5], returns to CPU.
        mapExecOk = case eppSoundStar [] (offloadMapChoreo True) wfOffloadMap initMap4 of
            MkExecResult envEnd trC trG Refl (MkNetState vC vG) star Refl ->
                case (unAt vC, unAt vG) of
                    (ValVecNat vc, ValVecNat vg) ->
                        envEnd == [n4]
                            && vecToList vc == [n2, n3, n4, n5]
                            && vecToList vg == [n2, n3, n4, n5]
                            && eqNat (countNetSteps star) (Succ n5)
                            && trC == [ActSend SMLin VTNat, ActSend SMLin (VTVecNat n4), ActRecv SMLin (VTVecNat n4)]
                            && trG == dualTrace sessDual trC
        -- Execute offloadBranchChoreo at even n = 4 (True branch: map Succ [1,2,3,4] -> [2,3,4,5] -> sum 14).
        branchEvenOk = case eppSoundStar [] (offloadBranchChoreo True) wfOffloadBranch initMap4 of
            MkExecResult envEnd trC trG Refl (MkNetState vC vG) _ Refl ->
                envEnd == [n4]
                    && eqVal (unAt vC) (ValNat n14)
                    && eqVal (unAt vG) (ValNat n14)
                    && trC == [ActSend SMLin VTNat, ActSend SMLin (VTVecNat n4), ActSelectL SMLin, ActRecv SMLin VTNat]
                    && trG == dualTrace sessDual trC
        -- Execute offloadBranchChoreo at odd n = 3 (False branch: map Double [1,2,3] -> [2,4,6] -> sum 12).
        initBranch3 = MkNetState (MkAt (ValNat n3)) (MkAt ValUnit)
        branchOddOk = case eppSoundStar [] (offloadBranchChoreo True) wfOffloadBranch initBranch3 of
            MkExecResult envEnd trC trG Refl (MkNetState vC vG) _ Refl ->
                envEnd == [n3]
                    && eqVal (unAt vC) (ValNat n12)
                    && eqVal (unAt vG) (ValNat n12)
                    && trC == [ActSend SMLin VTNat, ActSend SMLin (VTVecNat n3), ActSelectR SMLin, ActRecv SMLin VTNat]
                    && trG == dualTrace sessDual trC
        -- Execute offloadBoolChoreo at n = 3: CPU builds [False,False,False], GPU maps Not -> [True,True,True].
        boolExecOk = case eppSoundStar [] (offloadBoolChoreo False) (wfOffloadBool @False) initBranch3 of
            MkExecResult envEnd trC trG Refl (MkNetState vC vG) _ Refl ->
                case (unAt vC, unAt vG) of
                    (ValVecBool vc, ValVecBool vg) ->
                        envEnd == [n3]
                            && vecToList vc == [True, True, True]
                            && vecToList vg == [True, True, True]
                            && trC == [ActSend SMLin VTNat, ActSend SMLin (VTVecBool n3), ActRecv SMLin (VTVecBool n3)]
                            && trG == dualTrace sessDual trC
     in stepOk && simOk && dfOk && dfRetOk && mapExecOk && branchEvenOk && branchOddOk && boolExecOk

-- | A dependent transfer keeps the transmitted length in the label, store and environment.
testMatchedDependentTransfers :: Bool
testMatchedDependentTransfers =
    let cpuToGpu ::
            MatchedStep [CPU, GPU] (Succ Zero) (Succ (Succ Zero)) (MkNetTy DNat DUnit) (MkNetTy DNat DNat) '[n3]
                (CBind (CCommDep CPU GPU) (CLocally CPU CpuReadNat))
        cpuToGpu =
            stepMatched
                [n3]
                (CBind (CCommDep CPU GPU) (CLocally CPU CpuReadNat))
                (WfCBind (WfCCommDep NeqCG cpuInOffload gpuInOffload) (WfCLocally CPUS cpuInOffload WfCpuReadNat))
                (MkNetState (MkAt (ValNat n4)) (MkAt ValUnit))
        gpuToCpu ::
            MatchedStep [CPU, GPU] (Succ Zero) (Succ (Succ Zero)) (MkNetTy DUnit DNat) (MkNetTy DNat DNat) '[n4]
                (CCommDep GPU CPU)
        gpuToCpu =
            stepMatched
                [n4]
                (CCommDep GPU CPU)
                (WfCCommDep NeqGC gpuInOffload cpuInOffload)
                (MkNetState (MkAt ValUnit) (MkAt (ValNat n3)))
        cpuOk = case cpuToGpu of
            MatchedMove env' rest lbl Refl Refl _ (MkNetState (MkAt cpu) (MkAt gpu)) (NSCommDepCG _ _) ->
                env' == [n4, n3]
                    && rest == CBind CRet (CLocally CPU CpuReadNat)
                    && lbl == LblCommDep CPU GPU n4
                    && eqVal cpu (ValNat n4)
                    && eqVal gpu (ValNat n4)
            _ -> False
        gpuOk = case gpuToCpu of
            MatchedMove env' rest lbl Refl Refl _ (MkNetState (MkAt cpu) (MkAt gpu)) (NSCommDepGC _ _) ->
                env' == [n3, n4]
                    && rest == CRet
                    && lbl == LblCommDep GPU CPU n3
                    && eqVal cpu (ValNat n3)
                    && eqVal gpu (ValNat n3)
            _ -> False
     in cpuOk && gpuOk

-- | A branch after a completed left operand selects the corresponding right residual.
testMatchedBranch :: Bool
testMatchedBranch =
    let takeBranch b =
            stepMatched
                []
                (CBind CRet (CCond CPU GPU (CLocally CPU (CpuConstBool True)) (CLocally CPU (CpuConstBool False))))
                ( WfCBind
                    WfCRet
                    ( WfCCond
                        NeqCG
                        cpuInOffload
                        gpuInOffload
                        (WfCLocally CPUS cpuInOffload WfCpuConstBool)
                        (WfCLocally CPUS cpuInOffload WfCpuConstBool)
                    )
                )
                (MkNetState (MkAt (ValBool b)) (MkAt ValUnit))
                :: MatchedStep [CPU, GPU] Zero Zero (MkNetTy DBool DUnit) (MkNetTy DBool DUnit) '[]
                    (CBind CRet (CCond CPU GPU (CLocally CPU (CpuConstBool True)) (CLocally CPU (CpuConstBool False))))
        observed b = case takeBranch b of
            MatchedMove env' rest lbl Refl Refl _ _ (NSBranchCG _ _) ->
                env' == [] && rest == CLocally CPU (CpuConstBool b) && lbl == LblBranch CPU GPU b
            _ -> False
     in observed True && observed False

-- | One static branch bit cannot describe successive different runtime choices.
testStaticTraceChoices :: Bool
testStaticTraceChoices =
    let wfChoice :: WfChoreo [CPU, GPU] Zero Zero (MkNetTy DBool DUnit) (MkNetTy DBool DUnit) (CCond CPU GPU CRet CRet)
        wfChoice = WfCCond NeqCG cpuInOffload gpuInOffload WfCRet WfCRet
        wfBool :: WfChoreo [CPU, GPU] Zero Zero (MkNetTy DBool DUnit) (MkNetTy DBool DUnit) (CLocally CPU (CpuConstBool b))
        wfBool = WfCLocally CPUS cpuInOffload WfCpuConstBool
        c =
            CBind
                (CLocally CPU (CpuConstBool True))
                ( CBind
                    (CCond CPU GPU CRet CRet)
                    (CBind (CLocally CPU (CpuConstBool False)) (CCond CPU GPU CRet CRet))
                )
        wf = WfCBind wfBool (WfCBind wfChoice (WfCBind wfBool wfChoice))
        cpuLeft = ActSelectL SMLin
        cpuRight = ActSelectR SMLin
     in case eppSoundStar [] c wf (MkNetState (MkAt (ValBool False)) (MkAt ValUnit)) of
            MkExecResult _ trC trG Refl _ _ Refl ->
                trC == [cpuLeft, cpuRight]
                    && trG == [ActOfferL SMLin, ActOfferR SMLin]
                    && localTraceFor Zero True (project CPU c) == [cpuLeft, cpuLeft]
                    && localTraceFor Zero False (project CPU c) == [cpuRight, cpuRight]


-- ---------------------------------------------------------------------------
-- Test 6: Compile-time static partitioning and Session-type duality bridge
-- ---------------------------------------------------------------------------

testStaticPartitioningAndSessionBridge :: Bool
testStaticPartitioningAndSessionBridge =
    let _sessCpu = localToSession n4 True (project CPU (offloadMapChoreo True))
     in case ( ctMapCpuNoGpu
             , ctMapGpuNoCpu
             , ctMapCpuZeroGpuOps
             , ctMapGpuZeroCpuOps
             , ctMapGpuOneKernel
             , ctBranchCpuNoGpu
             , ctBranchGpuNoCpu
             , ctBoolCpuNoGpu
             , ctBoolGpuNoCpu
             , ctMapTracesDualAnyN (Succ (Succ (Succ (Succ Zero))))
             , ctBranchTracesDualT (Succ (Succ (Succ (Succ Zero))))
             , ctBranchTracesDualF (Succ (Succ (Succ Zero)))
             , offloadMapCpuNoGpu
             , offloadMapGpuNoCpu
             , offloadMapCpuZeroGpuOps
             , offloadMapGpuZeroCpuOps
             , offloadMapTracesDual (Succ (Succ (Succ (Succ (Succ Zero)))))
             , offloadBranchCpuNoGpu
             , offloadBranchGpuNoCpu
             , offloadBranchTracesDualT (Succ (Succ (Succ (Succ Zero))))
             , offloadBranchTracesDualF (Succ (Succ (Succ Zero)))
             , offloadBoolCpuNoGpu
             , offloadBoolGpuNoCpu
             , offloadBoolTracesDual (Succ (Succ (Succ Zero)))
             , projectTracesDual (Succ (Succ (Succ (Succ Zero)))) True (offloadMapChoreo True) wfOffloadMap
             , projectTracesDual (Succ (Succ (Succ (Succ Zero)))) True (offloadBranchChoreo True) wfOffloadBranch
             , projectTracesDual (Succ (Succ (Succ Zero))) False (offloadBranchChoreo True) wfOffloadBranch
             ) of
            ( Refl
                , Refl
                , Refl
                , Refl
                , Refl
                , Refl
                , Refl
                , Refl
                , Refl
                , Refl
                , Refl
                , Refl
                , Refl
                , Refl
                , Refl
                , Refl
                , Refl
                , Refl
                , Refl
                , Refl
                , Refl
                , Refl
                , Refl
                , Refl
                , Refl
                , Refl
                , Refl
                ) ->
                    case ( projectSessionsDual (Succ (Succ (Succ (Succ Zero)))) True (offloadMapChoreo True) wfOffloadMap
                         , projectSessionsDual (Succ (Succ (Succ (Succ Zero)))) True (offloadBranchChoreo True) wfOffloadBranch
                         , projectSessionsDual (Succ (Succ (Succ Zero))) False (offloadBranchChoreo True) wfOffloadBranch
                         ) of
                        (DPForward, DPForward, DPForward) -> True
                        _ -> False

-- | Verification tests for dependent linear/adjoint session types and choreographic EPP.
sessionChoreoTests :: [(String, Bool)]
sessionChoreoTests =
    [ ("Session.Dependent: five-mode involutive DualModeTheory, uniqueness, rigidity, and LL/Ghost/Aff embeddings", testSessionModeTheory)
    , ("Session.Dependent: exact involutive duality, Compat/WfSeq, shift preservation, and negative Void proofs", testSessionDualityAndNegatives)
    , ("Session.Dependent: operational semantics, fidelity, progress, linear single-use step, vector transfer, shared service, affine cancel", testSessionOperationalAndProtocols)
    , ("Choreo.Dependent: located values At/ProjAt, pure %1 linear GPU kernels, and universal static partitioning theorems", testChoreoLocatedKernelsAndPartitioning)
    , ("Choreo.Dependent: projected progress and CPU/GPU offload runs", testChoreoSimulationAndOffloadExec)
    , ("Choreo.Dependent: matching dependent payload and environment in both directions", testMatchedDependentTransfers)
    , ("Choreo.Dependent: matching divergent branches under sequencing", testMatchedBranch)
    , ("Choreo.Dependent: alternating runtime choices differ from a static branch bit", testStaticTraceChoices)
    , ("Choreo.Dependent: compile-time Refl static partitioning (0 GPU ops on CPU, 0 CPU ops on GPU) and Session trace/DualPair bridge", testStaticPartitioningAndSessionBridge)
    ]

-- | Standalone runner for the session types and choreographic projection suite.
main :: IO ()
main = do
    results <-
        mapM
            ( \(label, ok) -> do
                putStrLn ((if ok then "PASS " else "FAIL ") ++ label)
                pure ok
            )
            sessionChoreoTests
    let passed = length (filter id results)
        total = length results
    putStrLn ("Session & Choreo suite: " ++ show passed ++ "/" ++ show total ++ " passed.")
    unless (and results) exitFailure

{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE LinearTypes #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# OPTIONS_GHC -Wall -Werror -Werror=incomplete-patterns #-}

{- | Dependent choreographic programming with verified static endpoint
projection (EPP), Kalas-style lockstep simulation, deadlock-freedom by
construction, and a session-type trace bridge to "Data.Session.Dependent".

This module provides:

  * Locations ('OffloadLoc': 'CPU' and 'GPU'), HasChor-style located values
    ('At', 'ProjAt', 'projectAt'), location membership ('InLocs'), and
    non-self communication proofs ('NeqLoc', 'noSelfComm').
  * Scoped dependent length expressions ('LenExpr', 'WfLen'), dependent
    payload types ('DValTy', 'WfDValTy') that evaluate into
    "Data.Session.Dependent".'ValTy', and pure linear (@%1 ->@) length-preserving
    GPU kernels ('gpuMapSuccKernel', 'gpuMapDoubleKernel', 'gpuMapNotKernel',
    'gpuReduceSumKernel', 'gpuReduceAndKernel').
  * Global choreographies ('Choreo', 'WfChoreo') with termination ('CRet'),
    local computation ('CLocally'), point-to-point communication ('CComm'),
    value-dependent length communication ('CCommDep'), choice broadcast
    ('CCond'), and sequencing ('CBind').
  * Static Endpoint Projection ('project', 'projectNet') that collapses
    non-local steps and branches at compile time, preserving typing
    ('projectPreservesWf') and guaranteeing zero GPU kernels on 'CPU'
    ('cpuProjNoGpuKernel') and zero CPU staging steps on 'GPU'
    ('gpuProjNoCpuStaging').
  * Kalas-style small-step and multi-step operational semantics
    ('LocalStep', 'NetStep', 'NetStepStar', 'stepChoreo'), lockstep EPP
    soundness ('eppSound', 'eppSoundStar'), and deadlock-freedom by
    construction ('choreoDeadlockFree').
  * Exact trace and session bridges to "Data.Session.Dependent"
    ('localTraceFor', 'projectTracesDual', 'localToSession',
    'projectSessionsDual') and concrete CPU/GPU offload choreographies
    ('offloadMapChoreo', 'offloadBranchChoreo', 'offloadBoolChoreo').

See Note [Dependent Choreographic Programming and Static Endpoint Projection]
and Note [Lockstep Simulation and Deadlock-Freedom by Construction].
-}
module Data.Choreo.Dependent (
    -- * Locations and located values
    OffloadLoc (..),
    eqOffloadLoc (..),
    otherLoc (..),
    otherLocInv,
    SingLoc (..),
    demoteLoc (..),
    NeqLoc (..),
    noSelfComm,
    InLocs (..),
    cpuInOffload,
    gpuInOffload,
    At (..),
    unAt,
    mapAt,
    ProjAt (..),
    unHere,
    projectAt (..),

    -- * Dependent length expressions, payload types, and pure linear kernels
    LenExpr (..),
    DValTy (..),
    NetTy (..),
    locTy (..),
    setLocTy (..),
    commIn (..),
    commOut (..),
    lookupNat (..),
    evalLenAt (..),
    evalDValTyAt (..),
    LtNat (..),
    WfLen (..),
    WfDValTy (..),
    LenEnv (..),
    buildRangeVec,
    gpuMapSuccKernel,
    gpuMapDoubleKernel,
    gpuMapNotKernel,
    gpuReduceSumKernel,
    gpuReduceAndKernel,
    LocalOp (..),
    isGpuOp (..),
    isCpuOp (..),
    WfOp (..),
    noGpuOpOnCpu,
    noCpuOpOnGpu,
    evalOp,

    -- * Global choreographies, local processes, and static endpoint projection
    Choreo (..),
    LocalProc (..),
    seqLocal (..),
    project (..),
    Net (..),
    projectNet (..),
    hasGpuKernel (..),
    hasCpuStaging (..),
    countGpuOps (..),
    countCpuOps (..),
    WfChoreo (..),
    WfLocal (..),
    seqWfLocal,
    projectPreservesWf,
    cpuLocalNoGpuKernel,
    gpuLocalNoCpuStaging,
    cpuProjNoGpuKernel,
    gpuProjNoCpuStaging,
    cpuProjZeroGpuOps,
    gpuProjZeroCpuOps,

    -- * Kalas-style operational semantics, EPP soundness, and deadlock-freedom
    NetState (..),
    StepLabel (..),
    LocalAct (..),
    LocalStep (..),
    localStepSeq,
    NetStep (..),
    NetStepStar (..),
    netStepStarAppend,
    netStepStarSeq,
    GlobalStep (..),
    stepChoreo,
    SimResult (..),
    eppSound,
    NetProgress (..),
    choreoDeadlockFree,
    ExecResult (..),
    eppSoundStar,

    -- * Session trace and session type bridge
    appendTrace (..),
    TraceState (..),
    runLocalTrace (..),
    localTraceFor (..),
    dualTraceAppend,
    projectTracesDual,
    localToSession (..),
    projectSessionsDual,

    -- * Concrete CPU-to-GPU offload choreographies
    offloadMapChoreo (..),
    wfOffloadMap,
    offloadMapCpuNoGpu,
    offloadMapGpuNoCpu,
    offloadMapCpuZeroGpuOps,
    offloadMapGpuZeroCpuOps,
    offloadMapTracesDual,
    offloadBranchChoreo (..),
    wfOffloadBranch,
    offloadBranchCpuNoGpu,
    offloadBranchGpuNoCpu,
    offloadBranchTracesDualT,
    offloadBranchTracesDualF,
    offloadBoolChoreo (..),
    wfOffloadBool,
    offloadBoolCpuNoGpu,
    offloadBoolGpuNoCpu,
    offloadBoolTracesDual,
) where

import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), plus)
import Data.Session.Dependent (
    DualPair (..),
    SessMode (..),
    Session (..),
    TraceAction (..),
    Val (..),
    ValTy (..),
    dualAction (..),
    dualSession (..),
    dualTrace (..),
    sessDual (..),
 )
import Data.Type.Equality ((:~:) (Refl))
import Data.Type.Equality.Dependent (Inspect (..), sym)
import Data.Vec.Dependent (Vec (..), replicateVec)
import Data.Void (Void)
import Prelude (Bool (..), Eq, Show)

{- Note [Dependent Choreographic Programming and Static Endpoint Projection]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Choreographic programming specifies a distributed protocol as a single global
program. Endpoint Projection (EPP) compiles that global program into one local
process per participating location so that the projected endpoints execute in
lockstep without communication mismatches or deadlocks.

Primary published sources:

  * Fabrizio Montesi (2023), Introduction to Choreographic Programming,
    Cambridge University Press (global choreographies, endpoint projection,
    operational semantics, and deadlock-freedom by construction).
  * Johannes Åman Pohjola, Alejandro Gómez-Londoño, James Shaker, and Michael
    Norrish (2022), "Kalas: A Verified, End-to-End Compiler for a
    Choreographic Language", ITP 2022, LIPIcs 237, pp. 27:1-27:18 (mechanized
    small-step choreographic semantics, projection soundness, and lockstep
    endpoint simulation).
  * Gan Shen, Shun Kashiwa, and Lindsey Kuper (2023), "HasChor: Functional
    Choreographic Programming for All (Functional Pearl)", ICFP 2023,
    PACMPL 7, pp. 541-565 (located values a @ l and library-level endpoint
    projection in Haskell).
  * Robert Krook and Samuel Hammersberg (2024), "Welcome to the
    Parti(tioning) (Functional Pearl): Using Rewrite Rules and Specialisation
    to Partition Haskell Programs", Haskell Symposium 2024, ACM (static
    location specialization collapsing non-local branches at compile time).
  * Alexandru Ionescu and Alejandro Russo (2026), "Towards Lightweight and
    Efficient Choreographic Cloud Services" (CloudChor), PEPM 2026, ACM
    (lightweight typed choreographies and endpoint specialization).

To achieve both static compile-time reduction of 'project' (matching
compile-time partitioning) and dependent type safety for length-indexed
buffers, we separate syntax from intrinsic typing:

  1. 'Choreo' and 'LocalProc' are first-order algebraic data types. Therefore
     'project', 'seqLocal', 'hasGpuKernel', 'hasCpuStaging', 'localTraceFor',
     and 'localToSession' all have checked equations and reduce at compile
     time by 'Refl' when the location parameter is fixed to 'CPU' or 'GPU'.
  2. 'WfChoreo' and 'WfLocal' index that syntax with the participating
     locations, the bound length-variable depth @d1 -> d2@, and the dependent
     endpoint register types. 'CCommDep' transmits a @Nat@ length and extends
     the shared length depth @d -> Succ d@ so subsequent buffer transfers
     (@DVecNat (LVar Zero)@, @DVecBool (LVar Zero)@) statically depend on the
     transmitted value.
-}

{- Note [Lockstep Simulation and Deadlock-Freedom by Construction]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Sequencing ('CBind') interacts with static projection because an action local
to 'CPU' projects to 'LRet' on 'GPU'. Using the smart constructor 'seqLocal'
(which collapses 'LRet' on both the left and the right) removes all empty
local steps from the projected endpoint AST at compile time.

To prove exact lockstep simulation without stuttering steps, 'LocalStep'
decomposes the head action of an arbitrarily nested 'LBind' and collapses
trailing 'LRet' through 'seqLocal' ('LSBind' and 'localStepSeq'). Consequently:

  * Every global step in 'stepChoreo' is simulated by one exact 'NetStep' on
    'projectNet c' landing on 'projectNet c'' ('eppSound').
  * Every well-typed choreography's projected network either equals
    @MkNet LRet LRet@ or takes a valid local or synchronized 'NetStep'
    ('choreoDeadlockFree').
  * End-to-end structural execution on 'WfChoreo' builds a full multi-step
    derivation 'NetStepStar' to @MkNet LRet LRet@ together with a proof that
    the runtime 'CPU' and 'GPU' traces are exact duals in
    "Data.Session.Dependent" ('eppSoundStar').
-}

-- ---------------------------------------------------------------------------
-- 1. Locations and located values
-- ---------------------------------------------------------------------------

-- | Participating endpoints for CPU-to-GPU heterogeneous offload choreographies.
data OffloadLoc
    = CPU
    | GPU
    deriving (Eq, Show)

-- | Decidable equality on 'OffloadLoc'.
eqOffloadLoc :: OffloadLoc -> OffloadLoc -> Bool
eqOffloadLoc CPU CPU = True
eqOffloadLoc GPU GPU = True
eqOffloadLoc CPU GPU = False
eqOffloadLoc GPU CPU = False

-- | Return the peer endpoint opposite to the given 'OffloadLoc'.
otherLoc :: OffloadLoc -> OffloadLoc
otherLoc CPU = GPU
otherLoc GPU = CPU

-- | Proof that 'otherLoc' is an involution.
otherLocInv :: foreach (loc :: OffloadLoc) -> otherLoc (otherLoc loc) :~: loc
otherLocInv CPU = Refl
otherLocInv GPU = Refl

-- | Runtime singleton witness for a concrete 'OffloadLoc'.
type SingLoc :: OffloadLoc -> Type
data SingLoc loc where
    CPUS :: SingLoc CPU
    GPUS :: SingLoc GPU

-- | Demote a 'SingLoc' witness to its value-level 'OffloadLoc'.
demoteLoc :: SingLoc loc -> OffloadLoc
demoteLoc CPUS = CPU
demoteLoc GPUS = GPU

-- | Proof witness that two endpoints are distinct (preventing self-communication).
type NeqLoc :: OffloadLoc -> OffloadLoc -> Type
data NeqLoc p q where
    NeqCG :: NeqLoc CPU GPU
    NeqGC :: NeqLoc GPU CPU

-- | Negative proof rejecting self-communication at any endpoint.
noSelfComm :: NeqLoc loc loc -> Void
noSelfComm neq = case neq of {}

-- | Membership proof that an endpoint belongs to a choreography's location list.
type InLocs :: OffloadLoc -> [OffloadLoc] -> Type
data InLocs loc locs where
    InHere :: InLocs loc (loc : locs)
    InThere :: InLocs loc locs -> InLocs loc (other : locs)

-- | Proof that 'CPU' participates in @[CPU, GPU]@.
cpuInOffload :: InLocs CPU [CPU, GPU]
cpuInOffload = InHere

-- | Proof that 'GPU' participates in @[CPU, GPU]@.
gpuInOffload :: InLocs GPU [CPU, GPU]
gpuInOffload = InThere InHere

-- | Value of type @a@ located at endpoint @loc@ (HasChor-style located wrapper).
type At :: OffloadLoc -> Type -> Type
data At loc a where
    MkAt :: a -> At loc a

-- | Extract the underlying value from a located wrapper at its owning location.
unAt :: At loc a -> a
unAt (MkAt x) = x

-- | Apply a pure function inside a located wrapper at a single endpoint.
mapAt :: (a -> b) -> At loc a -> At loc b
mapAt f (MkAt x) = MkAt (f x)

{- | Projected view of a located value: inhabited by 'Here' only when the
projecting endpoint matches the owner (@True@), and by 'Elsewhere' otherwise
(@False@).
-}
type ProjAt :: Bool -> Type -> Type
data ProjAt isHere a where
    Here :: a -> ProjAt True a
    Elsewhere :: ProjAt False a

-- | Extract the local payload from a verified local projection.
unHere :: ProjAt True a -> a
unHere (Here x) = x

-- | Statically project an @At owner a@ value onto endpoint @me@.
projectAt ::
    foreach (me :: OffloadLoc) (owner :: OffloadLoc) ->
    At owner a ->
    ProjAt (eqOffloadLoc me owner) a
projectAt CPU CPU (MkAt x) = Here x
projectAt GPU GPU (MkAt x) = Here x
projectAt CPU GPU _ = Elsewhere
projectAt GPU CPU _ = Elsewhere

-- ---------------------------------------------------------------------------
-- 2. Dependent length expressions, payload types, and pure linear kernels
-- ---------------------------------------------------------------------------

-- | First-order length expressions referencing bound communicated 'Nat' variables.
data LenExpr
    = LConst Nat
    | LVar Nat
    | LSucc LenExpr
    | LAdd LenExpr LenExpr
    deriving (Eq, Show)

-- | First-order dependent payload type expressions indexed by bound lengths.
data DValTy
    = DUnit
    | DBool
    | DNat
    | DVecBool LenExpr
    | DVecNat LenExpr
    | DPair DValTy DValTy
    deriving (Eq, Show)

-- | Pair of dependent register types held by 'CPU' and 'GPU'.
data NetTy = MkNetTy DValTy DValTy
    deriving (Eq, Show)

-- | Select the register type of an endpoint from a 'NetTy'.
locTy :: OffloadLoc -> NetTy -> DValTy
locTy CPU (MkNetTy c _) = c
locTy GPU (MkNetTy _ g) = g

-- | Update the register type of one endpoint in a 'NetTy'.
setLocTy :: OffloadLoc -> DValTy -> NetTy -> NetTy
setLocTy CPU t (MkNetTy _ g) = MkNetTy t g
setLocTy GPU t (MkNetTy c _) = MkNetTy c t

-- | Construct the pre-communication 'NetTy' where sender @p@ holds @ty@.
commIn :: OffloadLoc -> DValTy -> DValTy -> NetTy
commIn CPU ty other = MkNetTy ty other
commIn GPU ty other = MkNetTy other ty

-- | Construct the post-communication 'NetTy' where both endpoints hold @ty@.
commOut :: DValTy -> NetTy
commOut ty = MkNetTy ty ty

-- | Total de Bruijn lookup into a length environment, defaulting to 'Zero' out of bounds.
lookupNat :: Nat -> [Nat] -> Nat
lookupNat _ [] = Zero
lookupNat Zero (n : _) = n
lookupNat (Succ i) (_ : ns) = lookupNat i ns

-- | Evaluate a 'LenExpr' in a bound length environment.
evalLenAt :: [Nat] -> LenExpr -> Nat
evalLenAt _ (LConst n) = n
evalLenAt env (LVar i) = lookupNat i env
evalLenAt env (LSucc e) = Succ (evalLenAt env e)
evalLenAt env (LAdd e1 e2) = plus (evalLenAt env e1) (evalLenAt env e2)

-- | Evaluate a 'DValTy' into a concrete "Data.Session.Dependent".'ValTy'.
evalDValTyAt :: [Nat] -> DValTy -> ValTy
evalDValTyAt _ DUnit = VTUnit
evalDValTyAt _ DBool = VTBool
evalDValTyAt _ DNat = VTNat
evalDValTyAt env (DVecBool e) = VTVecBool (evalLenAt env e)
evalDValTyAt env (DVecNat e) = VTVecNat (evalLenAt env e)
evalDValTyAt env (DPair a b) = VTPair (evalDValTyAt env a) (evalDValTyAt env b)

-- | Proof witness that de Bruijn index @i@ is strictly less than depth @d@.
type LtNat :: Nat -> Nat -> Type
data LtNat i d where
    LtZero :: LtNat Zero (Succ d)
    LtSucc :: LtNat i d -> LtNat (Succ i) (Succ d)

-- | Scope well-formedness for a 'LenExpr' at length-variable depth @d@.
type WfLen :: Nat -> LenExpr -> Type
data WfLen d e where
    WfLConst :: WfLen d (LConst n)
    WfLVar :: LtNat i d -> WfLen d (LVar i)
    WfLSucc :: WfLen d e -> WfLen d (LSucc e)
    WfLAdd :: WfLen d e1 -> WfLen d e2 -> WfLen d (LAdd e1 e2)

-- | Scope well-formedness for a 'DValTy' at length-variable depth @d@.
type WfDValTy :: Nat -> DValTy -> Type
data WfDValTy d ty where
    WfDUnit :: WfDValTy d DUnit
    WfDBool :: WfDValTy d DBool
    WfDNat :: WfDValTy d DNat
    WfDVecBool :: WfLen d e -> WfDValTy d (DVecBool e)
    WfDVecNat :: WfLen d e -> WfDValTy d (DVecNat e)
    WfDPair :: WfDValTy d t1 -> WfDValTy d t2 -> WfDValTy d (DPair t1 t2)

-- | Proof witness that runtime length environment @env@ has exact length @d@.
type LenEnv :: Nat -> [Nat] -> Type
data LenEnv d env where
    LenNil :: LenEnv Zero '[]
    LenCons :: LenEnv d ns -> LenEnv (Succ d) (n : ns)

-- | Construct the length-@n@ ascending vector @[k, k+1, ..., k+n-1]@.
buildRangeVec :: foreach (n :: Nat) -> Nat -> Vec Nat n
buildRangeVec Zero _ = VNil
buildRangeVec (Succ n) k = VCons k (buildRangeVec n (Succ k))

-- | Total parity test on 'Nat' (returns 'True' on even numbers).
isEvenNat :: Nat -> Bool
isEvenNat Zero = True
isEvenNat (Succ Zero) = False
isEvenNat (Succ (Succ n)) = isEvenNat n

-- | Extract the length of a 'Vec' at runtime.
vecLength :: Vec a n -> Nat
vecLength VNil = Zero
vecLength (VCons _ xs) = Succ (vecLength xs)

-- | Pure linear (@%1 ->@) GPU map kernel adding @1@ to every element while preserving length @n@.
gpuMapSuccKernel :: Vec Nat n %1 -> Vec Nat n
gpuMapSuccKernel VNil = VNil
gpuMapSuccKernel (VCons x xs) = VCons (Succ x) (gpuMapSuccKernel xs)

-- | Pure linear (@%1 ->@) GPU map kernel doubling every element while preserving length @n@.
gpuMapDoubleKernel :: Vec Nat n %1 -> Vec Nat n
gpuMapDoubleKernel VNil = VNil
gpuMapDoubleKernel (VCons x xs) = VCons (doubleNat x) (gpuMapDoubleKernel xs)
  where
    doubleNat :: Nat %1 -> Nat
    doubleNat Zero = Zero
    doubleNat (Succ k) = Succ (Succ (doubleNat k))

-- | Pure linear (@%1 ->@) GPU map kernel negating every boolean while preserving length @n@.
gpuMapNotKernel :: Vec Bool n %1 -> Vec Bool n
gpuMapNotKernel VNil = VNil
gpuMapNotKernel (VCons b bs) = VCons (notBoolLin b) (gpuMapNotKernel bs)
  where
    notBoolLin :: Bool %1 -> Bool
    notBoolLin True = False
    notBoolLin False = True

-- | Pure linear (@%1 ->@) GPU sum reduction kernel consuming a length-@n@ vector.
gpuReduceSumKernel :: Vec Nat n %1 -> Nat
gpuReduceSumKernel VNil = Zero
gpuReduceSumKernel (VCons x xs) = plusLin x (gpuReduceSumKernel xs)
  where
    plusLin :: Nat %1 -> Nat %1 -> Nat
    plusLin Zero m = m
    plusLin (Succ k) m = Succ (plusLin k m)

-- | Pure linear (@%1 ->@) GPU logical-AND reduction kernel consuming a length-@n@ boolean vector.
gpuReduceAndKernel :: Vec Bool n %1 -> Bool
gpuReduceAndKernel VNil = True
gpuReduceAndKernel (VCons b bs) = andLin b (gpuReduceAndKernel bs)
  where
    andLin :: Bool %1 -> Bool %1 -> Bool
    andLin True x = x
    andLin False True = False
    andLin False False = False

-- | First-order local operations partitioned cleanly into CPU staging ops and GPU kernels.
data LocalOp
    = CpuStageLen Nat
    | CpuBuildRangeVec LenExpr
    | CpuBuildBoolVec LenExpr Bool
    | CpuCheckEvenLen LenExpr
    | CpuConstBool Bool
    | CpuReadVec LenExpr
    | CpuReadBoolVec LenExpr
    | CpuReadNat
    | GpuMapSucc LenExpr
    | GpuMapDouble LenExpr
    | GpuMapNot LenExpr
    | GpuReduceSum LenExpr
    | GpuReduceAnd LenExpr
    deriving (Eq, Show)

-- | Return 'True' if the operation is a GPU compute kernel.
isGpuOp :: LocalOp -> Bool
isGpuOp (CpuStageLen _) = False
isGpuOp (CpuBuildRangeVec _) = False
isGpuOp (CpuBuildBoolVec _ _) = False
isGpuOp (CpuCheckEvenLen _) = False
isGpuOp (CpuConstBool _) = False
isGpuOp (CpuReadVec _) = False
isGpuOp (CpuReadBoolVec _) = False
isGpuOp CpuReadNat = False
isGpuOp (GpuMapSucc _) = True
isGpuOp (GpuMapDouble _) = True
isGpuOp (GpuMapNot _) = True
isGpuOp (GpuReduceSum _) = True
isGpuOp (GpuReduceAnd _) = True

-- | Return 'True' if the operation is a CPU host staging step.
isCpuOp :: LocalOp -> Bool
isCpuOp (CpuStageLen _) = True
isCpuOp (CpuBuildRangeVec _) = True
isCpuOp (CpuBuildBoolVec _ _) = True
isCpuOp (CpuCheckEvenLen _) = True
isCpuOp (CpuConstBool _) = True
isCpuOp (CpuReadVec _) = True
isCpuOp (CpuReadBoolVec _) = True
isCpuOp CpuReadNat = True
isCpuOp (GpuMapSucc _) = False
isCpuOp (GpuMapDouble _) = False
isCpuOp (GpuMapNot _) = False
isCpuOp (GpuReduceSum _) = False
isCpuOp (GpuReduceAnd _) = False

-- | Location- and type-indexed well-formedness for local operations.
type WfOp :: OffloadLoc -> Nat -> DValTy -> DValTy -> LocalOp -> Type
data WfOp loc d t1 t2 op where
    WfCpuStageLen :: WfOp CPU d t DNat (CpuStageLen n)
    WfCpuBuildRangeVec :: WfLen d e -> WfOp CPU d t (DVecNat e) (CpuBuildRangeVec e)
    WfCpuBuildBoolVec :: WfLen d e -> WfOp CPU d t (DVecBool e) (CpuBuildBoolVec e b)
    WfCpuCheckEvenLen :: WfLen d e -> WfOp CPU d (DVecNat e) DBool (CpuCheckEvenLen e)
    WfCpuConstBool :: WfOp CPU d t DBool (CpuConstBool b)
    WfCpuReadVec :: WfLen d e -> WfOp CPU d (DVecNat e) (DVecNat e) (CpuReadVec e)
    WfCpuReadBoolVec :: WfLen d e -> WfOp CPU d (DVecBool e) (DVecBool e) (CpuReadBoolVec e)
    WfCpuReadNat :: WfOp CPU d DNat DNat CpuReadNat
    WfGpuMapSucc :: WfLen d e -> WfOp GPU d (DVecNat e) (DVecNat e) (GpuMapSucc e)
    WfGpuMapDouble :: WfLen d e -> WfOp GPU d (DVecNat e) (DVecNat e) (GpuMapDouble e)
    WfGpuMapNot :: WfLen d e -> WfOp GPU d (DVecBool e) (DVecBool e) (GpuMapNot e)
    WfGpuReduceSum :: WfLen d e -> WfOp GPU d (DVecNat e) DNat (GpuReduceSum e)
    WfGpuReduceAnd :: WfLen d e -> WfOp GPU d (DVecBool e) DBool (GpuReduceAnd e)

-- | Negative proof: a GPU kernel cannot type-check on 'CPU'.
noGpuOpOnCpu :: WfOp CPU d t1 t2 (GpuMapSucc e) -> Void
noGpuOpOnCpu wf = case wf of {}

-- | Negative proof: a CPU staging op cannot type-check on 'GPU'.
noCpuOpOnGpu :: WfOp GPU d t1 t2 (CpuBuildRangeVec e) -> Void
noCpuOpOnGpu wf = case wf of {}

-- | Total typed evaluator for well-formed local CPU and GPU operations.
evalOp ::
    forall {loc :: OffloadLoc} {d :: Nat} {t1 :: DValTy} {t2 :: DValTy} {op :: LocalOp}.
    foreach (env :: [Nat]) ->
    foreach (opVal :: LocalOp) ->
    opVal :~: op ->
    WfOp loc d t1 t2 op ->
    Val (evalDValTyAt env t1) ->
    Val (evalDValTyAt env t2)
evalOp _ (CpuStageLen n) Refl WfCpuStageLen _ = ValNat n
evalOp env (CpuBuildRangeVec e) Refl (WfCpuBuildRangeVec _) _ =
    ValVecNat (buildRangeVec (evalLenAt env e) (Succ Zero))
evalOp env (CpuBuildBoolVec e b) Refl (WfCpuBuildBoolVec _) _ =
    ValVecBool (replicateVec (evalLenAt env e) b)
evalOp _ (CpuCheckEvenLen _) Refl (WfCpuCheckEvenLen _) (ValVecNat v) =
    ValBool (isEvenNat (vecLength v))
evalOp _ (CpuConstBool b) Refl WfCpuConstBool _ = ValBool b
evalOp _ (CpuReadVec _) Refl (WfCpuReadVec _) v = v
evalOp _ (CpuReadBoolVec _) Refl (WfCpuReadBoolVec _) v = v
evalOp _ CpuReadNat Refl WfCpuReadNat v = v
evalOp _ (GpuMapSucc _) Refl (WfGpuMapSucc _) (ValVecNat v) =
    ValVecNat (gpuMapSuccKernel v)
evalOp _ (GpuMapDouble _) Refl (WfGpuMapDouble _) (ValVecNat v) =
    ValVecNat (gpuMapDoubleKernel v)
evalOp _ (GpuMapNot _) Refl (WfGpuMapNot _) (ValVecBool v) =
    ValVecBool (gpuMapNotKernel v)
evalOp _ (GpuReduceSum _) Refl (WfGpuReduceSum _) (ValVecNat v) =
    ValNat (gpuReduceSumKernel v)
evalOp _ (GpuReduceAnd _) Refl (WfGpuReduceAnd _) (ValVecBool v) =
    ValBool (gpuReduceAndKernel v)

-- ---------------------------------------------------------------------------
-- 3. Global choreographies, local processes, and static endpoint projection
-- ---------------------------------------------------------------------------

{- | Global choreography syntax with termination ('CRet'), local computation
('CLocally'), point-to-point communication ('CComm'), value-dependent length
communication ('CCommDep'), choice broadcast ('CCond'), and sequencing
('CBind').
-}
data Choreo
    = CRet
    | CLocally OffloadLoc LocalOp
    | CComm OffloadLoc OffloadLoc DValTy
    | CCommDep OffloadLoc OffloadLoc
    | CCond OffloadLoc OffloadLoc Choreo Choreo
    | CBind Choreo Choreo
    deriving (Eq, Show)

-- | Projected endpoint process syntax for one participating location.
data LocalProc
    = LRet
    | LLocally LocalOp
    | LSend OffloadLoc DValTy
    | LRecv OffloadLoc DValTy
    | LSendDep OffloadLoc
    | LRecvDep OffloadLoc
    | LSelect OffloadLoc LocalProc LocalProc
    | LOffer OffloadLoc LocalProc LocalProc
    | LBind LocalProc LocalProc
    deriving (Eq, Show)

-- | Smart sequencing combinator that statically collapses left and right 'LRet'.
seqLocal :: LocalProc -> LocalProc -> LocalProc
seqLocal LRet q = q
seqLocal p LRet = p
seqLocal p q = LBind p q

{- | Static Endpoint Projection (EPP): given a target location @loc@, project a
global 'Choreo' into a 'LocalProc', statically collapsing every non-local
computation into 'LRet' and eliminating trivial 'LBind' wrappers via 'seqLocal'.
-}
project :: foreach (loc :: OffloadLoc) -> Choreo -> LocalProc
project _ CRet = LRet
project CPU (CLocally CPU op) = LLocally op
project GPU (CLocally CPU _) = LRet
project CPU (CLocally GPU _) = LRet
project GPU (CLocally GPU op) = LLocally op
project CPU (CComm CPU GPU ty) = LSend GPU ty
project GPU (CComm CPU GPU ty) = LRecv CPU ty
project CPU (CComm GPU CPU ty) = LRecv GPU ty
project GPU (CComm GPU CPU ty) = LSend CPU ty
project _ (CComm _ _ _) = LRet
project CPU (CCommDep CPU GPU) = LSendDep GPU
project GPU (CCommDep CPU GPU) = LRecvDep CPU
project CPU (CCommDep GPU CPU) = LRecvDep GPU
project GPU (CCommDep GPU CPU) = LSendDep CPU
project _ (CCommDep _ _) = LRet
project CPU (CCond CPU GPU cT cF) = LSelect GPU (project CPU cT) (project CPU cF)
project GPU (CCond CPU GPU cT cF) = LOffer CPU (project GPU cT) (project GPU cF)
project CPU (CCond GPU CPU cT cF) = LOffer GPU (project CPU cT) (project CPU cF)
project GPU (CCond GPU CPU cT cF) = LSelect CPU (project GPU cT) (project GPU cF)
project _ (CCond _ _ _ _) = LRet
project loc (CBind c1 c2) = seqLocal (project loc c1) (project loc c2)

-- | Parallel composition of the projected 'CPU' and 'GPU' endpoint processes.
data Net = MkNet LocalProc LocalProc
    deriving (Eq, Show)

-- | Project a global choreography into its parallel two-endpoint 'Net'.
projectNet :: Choreo -> Net
projectNet c = MkNet (project CPU c) (project GPU c)

-- | Boolean disjunction helper with checked equations.
orBool :: Bool -> Bool -> Bool
orBool True _ = True
orBool False b = b

-- | Return 'True' if a projected 'LocalProc' contains any GPU compute kernel.
hasGpuKernel :: LocalProc -> Bool
hasGpuKernel LRet = False
hasGpuKernel (LLocally op) = isGpuOp op
hasGpuKernel (LSend _ _) = False
hasGpuKernel (LRecv _ _) = False
hasGpuKernel (LSendDep _) = False
hasGpuKernel (LRecvDep _) = False
hasGpuKernel (LSelect _ pT pF) = orBool (hasGpuKernel pT) (hasGpuKernel pF)
hasGpuKernel (LOffer _ pT pF) = orBool (hasGpuKernel pT) (hasGpuKernel pF)
hasGpuKernel (LBind p1 p2) = orBool (hasGpuKernel p1) (hasGpuKernel p2)

-- | Return 'True' if a projected 'LocalProc' contains any CPU host staging step.
hasCpuStaging :: LocalProc -> Bool
hasCpuStaging LRet = False
hasCpuStaging (LLocally op) = isCpuOp op
hasCpuStaging (LSend _ _) = False
hasCpuStaging (LRecv _ _) = False
hasCpuStaging (LSendDep _) = False
hasCpuStaging (LRecvDep _) = False
hasCpuStaging (LSelect _ pT pF) = orBool (hasCpuStaging pT) (hasCpuStaging pF)
hasCpuStaging (LOffer _ pT pF) = orBool (hasCpuStaging pT) (hasCpuStaging pF)
hasCpuStaging (LBind p1 p2) = orBool (hasCpuStaging p1) (hasCpuStaging p2)

-- | Convert a 'Bool' indicator to @1@ or @0@.
boolToNat :: Bool -> Nat
boolToNat True = Succ Zero
boolToNat False = Zero

-- | Count the number of GPU kernel operations in a projected 'LocalProc'.
countGpuOps :: LocalProc -> Nat
countGpuOps LRet = Zero
countGpuOps (LLocally op) = boolToNat (isGpuOp op)
countGpuOps (LSend _ _) = Zero
countGpuOps (LRecv _ _) = Zero
countGpuOps (LSendDep _) = Zero
countGpuOps (LRecvDep _) = Zero
countGpuOps (LSelect _ pT pF) = plus (countGpuOps pT) (countGpuOps pF)
countGpuOps (LOffer _ pT pF) = plus (countGpuOps pT) (countGpuOps pF)
countGpuOps (LBind p1 p2) = plus (countGpuOps p1) (countGpuOps p2)

-- | Count the number of CPU staging operations in a projected 'LocalProc'.
countCpuOps :: LocalProc -> Nat
countCpuOps LRet = Zero
countCpuOps (LLocally op) = boolToNat (isCpuOp op)
countCpuOps (LSend _ _) = Zero
countCpuOps (LRecv _ _) = Zero
countCpuOps (LSendDep _) = Zero
countCpuOps (LRecvDep _) = Zero
countCpuOps (LSelect _ pT pF) = plus (countCpuOps pT) (countCpuOps pF)
countCpuOps (LOffer _ pT pF) = plus (countCpuOps pT) (countCpuOps pF)
countCpuOps (LBind p1 p2) = plus (countCpuOps p1) (countCpuOps p2)

{- | Intrinsic typing judgment for global choreographies, tracking participating
locations @locs@, length depth transition @d1 -> d2@, and dependent endpoint
register types @st1 -> st2@.
-}
type WfChoreo :: [OffloadLoc] -> Nat -> Nat -> NetTy -> NetTy -> Choreo -> Type
data WfChoreo locs d1 d2 st1 st2 c where
    WfCRet :: WfChoreo locs d d st st CRet
    WfCLocally ::
        SingLoc p ->
        InLocs p locs ->
        WfOp p d (locTy p (MkNetTy c g)) t' op ->
        WfChoreo locs d d (MkNetTy c g) (setLocTy p t' (MkNetTy c g)) (CLocally p op)
    WfCComm ::
        NeqLoc p q ->
        InLocs p locs ->
        InLocs q locs ->
        WfDValTy d ty ->
        WfChoreo locs d d (commIn p ty other) (commOut ty) (CComm p q ty)
    WfCCommDep ::
        NeqLoc p q ->
        InLocs p locs ->
        InLocs q locs ->
        WfChoreo locs d (Succ d) (commIn p DNat other) (commOut DNat) (CCommDep p q)
    WfCCond ::
        NeqLoc p q ->
        InLocs p locs ->
        InLocs q locs ->
        WfChoreo locs d d' (commIn p DBool other) stOut cT ->
        WfChoreo locs d d' (commIn p DBool other) stOut cF ->
        WfChoreo locs d d' (commIn p DBool other) stOut (CCond p q cT cF)
    WfCBind ::
        WfChoreo locs d1 d2 st1 st2 c1 ->
        WfChoreo locs d2 d3 st2 st3 c2 ->
        WfChoreo locs d1 d3 st1 st3 (CBind c1 c2)

-- | Intrinsic typing judgment for a projected local process at endpoint @loc@.
type WfLocal :: OffloadLoc -> Nat -> Nat -> DValTy -> DValTy -> LocalProc -> Type
data WfLocal loc d1 d2 t1 t2 p where
    WfLRet :: WfLocal loc d d t t LRet
    WfLLocally :: WfOp loc d t1 t2 op -> WfLocal loc d d t1 t2 (LLocally op)
    WfLSend :: NeqLoc loc peer -> WfDValTy d ty -> WfLocal loc d d ty ty (LSend peer ty)
    WfLRecv :: NeqLoc peer loc -> WfDValTy d ty -> WfLocal loc d d other ty (LRecv peer ty)
    WfLSendDep :: NeqLoc loc peer -> WfLocal loc d (Succ d) DNat DNat (LSendDep peer)
    WfLRecvDep :: NeqLoc peer loc -> WfLocal loc d (Succ d) other DNat (LRecvDep peer)
    WfLSelect ::
        NeqLoc loc peer ->
        WfLocal loc d d' DBool tOut pT ->
        WfLocal loc d d' DBool tOut pF ->
        WfLocal loc d d' DBool tOut (LSelect peer pT pF)
    WfLOffer ::
        NeqLoc peer loc ->
        WfLocal loc d d' other tOut pT ->
        WfLocal loc d d' other tOut pF ->
        WfLocal loc d d' other tOut (LOffer peer pT pF)
    WfLBind ::
        WfLocal loc d1 d2 t1 t2 p1 ->
        WfLocal loc d2 d3 t2 t3 p2 ->
        WfLocal loc d1 d3 t1 t3 (LBind p1 p2)

-- | 'seqLocal' preserves 'WfLocal' typing.
seqWfLocal ::
    foreach (p1 :: LocalProc) (p2 :: LocalProc) ->
    WfLocal loc d1 d2 t1 t2 p1 ->
    WfLocal loc d2 d3 t2 t3 p2 ->
    WfLocal loc d1 d3 t1 t3 (seqLocal p1 p2)
seqWfLocal LRet _ WfLRet wf2 = wf2
seqWfLocal (LLocally _) LRet wf1 WfLRet = wf1
seqWfLocal (LLocally _) (LLocally _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LLocally _) (LSend _ _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LLocally _) (LRecv _ _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LLocally _) (LSendDep _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LLocally _) (LRecvDep _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LLocally _) (LSelect _ _ _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LLocally _) (LOffer _ _ _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LLocally _) (LBind _ _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LSend _ _) LRet wf1 WfLRet = wf1
seqWfLocal (LSend _ _) (LLocally _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LSend _ _) (LSend _ _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LSend _ _) (LRecv _ _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LSend _ _) (LSendDep _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LSend _ _) (LRecvDep _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LSend _ _) (LSelect _ _ _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LSend _ _) (LOffer _ _ _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LSend _ _) (LBind _ _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LRecv _ _) LRet wf1 WfLRet = wf1
seqWfLocal (LRecv _ _) (LLocally _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LRecv _ _) (LSend _ _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LRecv _ _) (LRecv _ _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LRecv _ _) (LSendDep _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LRecv _ _) (LRecvDep _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LRecv _ _) (LSelect _ _ _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LRecv _ _) (LOffer _ _ _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LRecv _ _) (LBind _ _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LSendDep _) LRet wf1 WfLRet = wf1
seqWfLocal (LSendDep _) (LLocally _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LSendDep _) (LSend _ _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LSendDep _) (LRecv _ _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LSendDep _) (LSendDep _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LSendDep _) (LRecvDep _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LSendDep _) (LSelect _ _ _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LSendDep _) (LOffer _ _ _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LSendDep _) (LBind _ _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LRecvDep _) LRet wf1 WfLRet = wf1
seqWfLocal (LRecvDep _) (LLocally _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LRecvDep _) (LSend _ _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LRecvDep _) (LRecv _ _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LRecvDep _) (LSendDep _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LRecvDep _) (LRecvDep _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LRecvDep _) (LSelect _ _ _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LRecvDep _) (LOffer _ _ _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LRecvDep _) (LBind _ _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LSelect _ _ _) LRet wf1 WfLRet = wf1
seqWfLocal (LSelect _ _ _) (LLocally _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LSelect _ _ _) (LSend _ _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LSelect _ _ _) (LRecv _ _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LSelect _ _ _) (LSendDep _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LSelect _ _ _) (LRecvDep _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LSelect _ _ _) (LSelect _ _ _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LSelect _ _ _) (LOffer _ _ _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LSelect _ _ _) (LBind _ _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LOffer _ _ _) LRet wf1 WfLRet = wf1
seqWfLocal (LOffer _ _ _) (LLocally _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LOffer _ _ _) (LSend _ _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LOffer _ _ _) (LRecv _ _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LOffer _ _ _) (LSendDep _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LOffer _ _ _) (LRecvDep _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LOffer _ _ _) (LSelect _ _ _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LOffer _ _ _) (LOffer _ _ _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LOffer _ _ _) (LBind _ _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LBind _ _) LRet wf1 WfLRet = wf1
seqWfLocal (LBind _ _) (LLocally _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LBind _ _) (LSend _ _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LBind _ _) (LRecv _ _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LBind _ _) (LSendDep _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LBind _ _) (LRecvDep _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LBind _ _) (LSelect _ _ _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LBind _ _) (LOffer _ _ _) wf1 wf2 = WfLBind wf1 wf2
seqWfLocal (LBind _ _) (LBind _ _) wf1 wf2 = WfLBind wf1 wf2

-- | Type preservation of Endpoint Projection: projecting a well-typed choreography yields a well-typed local process.
projectPreservesWf ::
    foreach (loc :: OffloadLoc) (c :: Choreo) ->
    WfChoreo locs d1 d2 st1 st2 c ->
    WfLocal loc d1 d2 (locTy loc st1) (locTy loc st2) (project loc c)
projectPreservesWf _ CRet WfCRet = WfLRet
projectPreservesWf CPU (CLocally _ _) (WfCLocally CPUS _ wfOp) = WfLLocally wfOp
projectPreservesWf GPU (CLocally _ _) (WfCLocally CPUS _ _) = WfLRet
projectPreservesWf CPU (CLocally _ _) (WfCLocally GPUS _ _) = WfLRet
projectPreservesWf GPU (CLocally _ _) (WfCLocally GPUS _ wfOp) = WfLLocally wfOp
projectPreservesWf CPU (CComm _ _ _) (WfCComm NeqCG _ _ wfTy) = WfLSend NeqCG wfTy
projectPreservesWf GPU (CComm _ _ _) (WfCComm NeqCG _ _ wfTy) = WfLRecv NeqCG wfTy
projectPreservesWf CPU (CComm _ _ _) (WfCComm NeqGC _ _ wfTy) = WfLRecv NeqGC wfTy
projectPreservesWf GPU (CComm _ _ _) (WfCComm NeqGC _ _ wfTy) = WfLSend NeqGC wfTy
projectPreservesWf CPU (CCommDep _ _) (WfCCommDep NeqCG _ _) = WfLSendDep NeqCG
projectPreservesWf GPU (CCommDep _ _) (WfCCommDep NeqCG _ _) = WfLRecvDep NeqCG
projectPreservesWf CPU (CCommDep _ _) (WfCCommDep NeqGC _ _) = WfLRecvDep NeqGC
projectPreservesWf GPU (CCommDep _ _) (WfCCommDep NeqGC _ _) = WfLSendDep NeqGC
projectPreservesWf CPU (CCond _ _ cT cF) (WfCCond NeqCG _ _ wfT wfF) =
    WfLSelect NeqCG (projectPreservesWf CPU cT wfT) (projectPreservesWf CPU cF wfF)
projectPreservesWf GPU (CCond _ _ cT cF) (WfCCond NeqCG _ _ wfT wfF) =
    WfLOffer NeqCG (projectPreservesWf GPU cT wfT) (projectPreservesWf GPU cF wfF)
projectPreservesWf CPU (CCond _ _ cT cF) (WfCCond NeqGC _ _ wfT wfF) =
    WfLOffer NeqGC (projectPreservesWf CPU cT wfT) (projectPreservesWf CPU cF wfF)
projectPreservesWf GPU (CCond _ _ cT cF) (WfCCond NeqGC _ _ wfT wfF) =
    WfLSelect NeqGC (projectPreservesWf GPU cT wfT) (projectPreservesWf GPU cF wfF)
projectPreservesWf loc (CBind c1 c2) (WfCBind wf1 wf2) =
    seqWfLocal (project loc c1) (project loc c2) (projectPreservesWf loc c1 wf1) (projectPreservesWf loc c2 wf2)

-- | Every well-typed 'CPU' local operation satisfies @isGpuOp op :~: False@.
wfCpuOpNotGpu :: WfOp CPU d t1 t2 op -> isGpuOp op :~: False
wfCpuOpNotGpu WfCpuStageLen = Refl
wfCpuOpNotGpu (WfCpuBuildRangeVec _) = Refl
wfCpuOpNotGpu (WfCpuBuildBoolVec _) = Refl
wfCpuOpNotGpu (WfCpuCheckEvenLen _) = Refl
wfCpuOpNotGpu WfCpuConstBool = Refl
wfCpuOpNotGpu (WfCpuReadVec _) = Refl
wfCpuOpNotGpu (WfCpuReadBoolVec _) = Refl
wfCpuOpNotGpu WfCpuReadNat = Refl

-- | Every well-typed 'GPU' local operation satisfies @isCpuOp op :~: False@.
wfGpuOpNotCpu :: WfOp GPU d t1 t2 op -> isCpuOp op :~: False
wfGpuOpNotCpu (WfGpuMapSucc _) = Refl
wfGpuOpNotCpu (WfGpuMapDouble _) = Refl
wfGpuOpNotCpu (WfGpuMapNot _) = Refl
wfGpuOpNotCpu (WfGpuReduceSum _) = Refl
wfGpuOpNotCpu (WfGpuReduceAnd _) = Refl

-- | Universal static partitioning: no well-typed 'CPU' local process contains a GPU kernel.
cpuLocalNoGpuKernel :: foreach (p :: LocalProc) -> WfLocal CPU d1 d2 t1 t2 p -> hasGpuKernel p :~: False
cpuLocalNoGpuKernel LRet WfLRet = Refl
cpuLocalNoGpuKernel (LLocally _) (WfLLocally wfOp) = wfCpuOpNotGpu wfOp
cpuLocalNoGpuKernel (LSend _ _) (WfLSend _ _) = Refl
cpuLocalNoGpuKernel (LRecv _ _) (WfLRecv _ _) = Refl
cpuLocalNoGpuKernel (LSendDep _) (WfLSendDep _) = Refl
cpuLocalNoGpuKernel (LRecvDep _) (WfLRecvDep _) = Refl
cpuLocalNoGpuKernel (LSelect _ pT pF) (WfLSelect _ wfT wfF) =
    case (cpuLocalNoGpuKernel pT wfT, cpuLocalNoGpuKernel pF wfF) of
        (Refl, Refl) -> Refl
cpuLocalNoGpuKernel (LOffer _ pT pF) (WfLOffer _ wfT wfF) =
    case (cpuLocalNoGpuKernel pT wfT, cpuLocalNoGpuKernel pF wfF) of
        (Refl, Refl) -> Refl
cpuLocalNoGpuKernel (LBind p1 p2) (WfLBind wf1 wf2) =
    case (cpuLocalNoGpuKernel p1 wf1, cpuLocalNoGpuKernel p2 wf2) of
        (Refl, Refl) -> Refl

-- | Universal static partitioning: no well-typed 'GPU' local process contains a CPU staging step.
gpuLocalNoCpuStaging :: foreach (p :: LocalProc) -> WfLocal GPU d1 d2 t1 t2 p -> hasCpuStaging p :~: False
gpuLocalNoCpuStaging LRet WfLRet = Refl
gpuLocalNoCpuStaging (LLocally _) (WfLLocally wfOp) = wfGpuOpNotCpu wfOp
gpuLocalNoCpuStaging (LSend _ _) (WfLSend _ _) = Refl
gpuLocalNoCpuStaging (LRecv _ _) (WfLRecv _ _) = Refl
gpuLocalNoCpuStaging (LSendDep _) (WfLSendDep _) = Refl
gpuLocalNoCpuStaging (LRecvDep _) (WfLRecvDep _) = Refl
gpuLocalNoCpuStaging (LSelect _ pT pF) (WfLSelect _ wfT wfF) =
    case (gpuLocalNoCpuStaging pT wfT, gpuLocalNoCpuStaging pF wfF) of
        (Refl, Refl) -> Refl
gpuLocalNoCpuStaging (LOffer _ pT pF) (WfLOffer _ wfT wfF) =
    case (gpuLocalNoCpuStaging pT wfT, gpuLocalNoCpuStaging pF wfF) of
        (Refl, Refl) -> Refl
gpuLocalNoCpuStaging (LBind p1 p2) (WfLBind wf1 wf2) =
    case (gpuLocalNoCpuStaging p1 wf1, gpuLocalNoCpuStaging p2 wf2) of
        (Refl, Refl) -> Refl

-- | Projecting any well-typed choreography to 'CPU' yields zero GPU kernel steps.
cpuProjNoGpuKernel :: foreach (c :: Choreo) -> WfChoreo locs d1 d2 st1 st2 c -> hasGpuKernel (project CPU c) :~: False
cpuProjNoGpuKernel c wf = cpuLocalNoGpuKernel (project CPU c) (projectPreservesWf CPU c wf)

-- | Projecting any well-typed choreography to 'GPU' yields zero CPU staging steps.
gpuProjNoCpuStaging :: foreach (c :: Choreo) -> WfChoreo locs d1 d2 st1 st2 c -> hasCpuStaging (project GPU c) :~: False
gpuProjNoCpuStaging c wf = gpuLocalNoCpuStaging (project GPU c) (projectPreservesWf GPU c wf)

-- | Universal GPU op count on well-typed 'CPU' local processes is 'Zero'.
cpuLocalZeroGpuOps :: foreach (p :: LocalProc) -> WfLocal CPU d1 d2 t1 t2 p -> countGpuOps p :~: Zero
cpuLocalZeroGpuOps LRet WfLRet = Refl
cpuLocalZeroGpuOps (LLocally _) (WfLLocally wfOp) = case wfCpuOpNotGpu wfOp of Refl -> Refl
cpuLocalZeroGpuOps (LSend _ _) (WfLSend _ _) = Refl
cpuLocalZeroGpuOps (LRecv _ _) (WfLRecv _ _) = Refl
cpuLocalZeroGpuOps (LSendDep _) (WfLSendDep _) = Refl
cpuLocalZeroGpuOps (LRecvDep _) (WfLRecvDep _) = Refl
cpuLocalZeroGpuOps (LSelect _ pT pF) (WfLSelect _ wfT wfF) =
    case (cpuLocalZeroGpuOps pT wfT, cpuLocalZeroGpuOps pF wfF) of
        (Refl, Refl) -> Refl
cpuLocalZeroGpuOps (LOffer _ pT pF) (WfLOffer _ wfT wfF) =
    case (cpuLocalZeroGpuOps pT wfT, cpuLocalZeroGpuOps pF wfF) of
        (Refl, Refl) -> Refl
cpuLocalZeroGpuOps (LBind p1 p2) (WfLBind wf1 wf2) =
    case (cpuLocalZeroGpuOps p1 wf1, cpuLocalZeroGpuOps p2 wf2) of
        (Refl, Refl) -> Refl

-- | Universal CPU op count on well-typed 'GPU' local processes is 'Zero'.
gpuLocalZeroCpuOps :: foreach (p :: LocalProc) -> WfLocal GPU d1 d2 t1 t2 p -> countCpuOps p :~: Zero
gpuLocalZeroCpuOps LRet WfLRet = Refl
gpuLocalZeroCpuOps (LLocally _) (WfLLocally wfOp) = case wfGpuOpNotCpu wfOp of Refl -> Refl
gpuLocalZeroCpuOps (LSend _ _) (WfLSend _ _) = Refl
gpuLocalZeroCpuOps (LRecv _ _) (WfLRecv _ _) = Refl
gpuLocalZeroCpuOps (LSendDep _) (WfLSendDep _) = Refl
gpuLocalZeroCpuOps (LRecvDep _) (WfLRecvDep _) = Refl
gpuLocalZeroCpuOps (LSelect _ pT pF) (WfLSelect _ wfT wfF) =
    case (gpuLocalZeroCpuOps pT wfT, gpuLocalZeroCpuOps pF wfF) of
        (Refl, Refl) -> Refl
gpuLocalZeroCpuOps (LOffer _ pT pF) (WfLOffer _ wfT wfF) =
    case (gpuLocalZeroCpuOps pT wfT, gpuLocalZeroCpuOps pF wfF) of
        (Refl, Refl) -> Refl
gpuLocalZeroCpuOps (LBind p1 p2) (WfLBind wf1 wf2) =
    case (gpuLocalZeroCpuOps p1 wf1, gpuLocalZeroCpuOps p2 wf2) of
        (Refl, Refl) -> Refl

-- | Projecting any well-typed choreography to 'CPU' has @countGpuOps == Zero@.
cpuProjZeroGpuOps :: foreach (c :: Choreo) -> WfChoreo locs d1 d2 st1 st2 c -> countGpuOps (project CPU c) :~: Zero
cpuProjZeroGpuOps c wf = cpuLocalZeroGpuOps (project CPU c) (projectPreservesWf CPU c wf)

-- | Projecting any well-typed choreography to 'GPU' has @countCpuOps == Zero@.
gpuProjZeroCpuOps :: foreach (c :: Choreo) -> WfChoreo locs d1 d2 st1 st2 c -> countCpuOps (project GPU c) :~: Zero
gpuProjZeroCpuOps c wf = gpuLocalZeroCpuOps (project GPU c) (projectPreservesWf GPU c wf)

-- ---------------------------------------------------------------------------
-- 4. Kalas-style operational semantics, EPP soundness, and deadlock-freedom
-- ---------------------------------------------------------------------------

-- | Runtime network store pairing located 'CPU' and 'GPU' typed values.
type NetState :: [Nat] -> NetTy -> Type
data NetState env st where
    MkNetState ::
        At CPU (Val (evalDValTyAt env c)) ->
        At GPU (Val (evalDValTyAt env g)) ->
        NetState env (MkNetTy c g)

-- | Observable transition label shared by global choreographies and projected networks.
data StepLabel
    = LblLocal OffloadLoc LocalOp
    | LblComm OffloadLoc OffloadLoc ValTy
    | LblCommDep OffloadLoc OffloadLoc Nat
    | LblBranch OffloadLoc OffloadLoc Bool
    deriving (Eq, Show)

-- | Single-endpoint local transition action.
data LocalAct
    = LActLocal LocalOp
    | LActSend OffloadLoc DValTy
    | LActRecv OffloadLoc DValTy
    | LActSendDep OffloadLoc
    | LActRecvDep OffloadLoc
    | LActSelect OffloadLoc Bool
    | LActOffer OffloadLoc Bool
    deriving (Eq, Show)

-- | Small-step labeled transition relation for a single projected 'LocalProc'.
type LocalStep :: LocalProc -> LocalAct -> LocalProc -> Type
data LocalStep p act p' where
    LSLocally :: LocalStep (LLocally op) (LActLocal op) LRet
    LSSend :: LocalStep (LSend peer ty) (LActSend peer ty) LRet
    LSRecv :: LocalStep (LRecv peer ty) (LActRecv peer ty) LRet
    LSSendDep :: LocalStep (LSendDep peer) (LActSendDep peer) LRet
    LSRecvDep :: LocalStep (LRecvDep peer) (LActRecvDep peer) LRet
    LSSelectT :: LocalStep (LSelect peer pT pF) (LActSelect peer True) pT
    LSSelectF :: LocalStep (LSelect peer pT pF) (LActSelect peer False) pF
    LSOfferT :: LocalStep (LOffer peer pT pF) (LActOffer peer True) pT
    LSOfferF :: LocalStep (LOffer peer pT pF) (LActOffer peer False) pF
    LSBind :: LocalStep p1 act p1' -> LocalStep (LBind p1 p2) act (seqLocal p1' p2)

-- | Right identity of 'seqLocal'.
seqLocalRetR :: foreach (p :: LocalProc) -> seqLocal p LRet :~: p
seqLocalRetR LRet = Refl
seqLocalRetR (LLocally _) = Refl
seqLocalRetR (LSend _ _) = Refl
seqLocalRetR (LRecv _ _) = Refl
seqLocalRetR (LSendDep _) = Refl
seqLocalRetR (LRecvDep _) = Refl
seqLocalRetR (LSelect _ _ _) = Refl
seqLocalRetR (LOffer _ _ _) = Refl
seqLocalRetR (LBind _ _) = Refl

-- | Recover the retained post-step process @p'@ from a 'LocalStep' derivation.
localStepInspect :: foreach (p :: LocalProc) -> LocalStep p act p' -> Inspect p'
localStepInspect (LLocally _) LSLocally = Reveal LRet Refl
localStepInspect (LSend _ _) LSSend = Reveal LRet Refl
localStepInspect (LRecv _ _) LSRecv = Reveal LRet Refl
localStepInspect (LSendDep _) LSSendDep = Reveal LRet Refl
localStepInspect (LRecvDep _) LSRecvDep = Reveal LRet Refl
localStepInspect (LSelect _ pT _) LSSelectT = Reveal pT Refl
localStepInspect (LSelect _ _ pF) LSSelectF = Reveal pF Refl
localStepInspect (LOffer _ pT _) LSOfferT = Reveal pT Refl
localStepInspect (LOffer _ _ pF) LSOfferF = Reveal pF Refl
localStepInspect (LBind p1 p2) (LSBind st1) =
    case localStepInspect p1 st1 of
        Reveal p1' Refl -> Reveal (seqLocal p1' p2) Refl

-- | Lift a 'LocalStep' when the right continuation is 'LRet'.
localStepRetR ::
    foreach (p1 :: LocalProc) ->
    LocalStep p1 act p1' ->
    LocalStep p1 act (seqLocal p1' LRet)
localStepRetR p1 st =
    case localStepInspect p1 st of
        Reveal p1' Refl -> case seqLocalRetR p1' of
            Refl -> st

-- | Sequencing on the right preserves every 'LocalStep' through 'seqLocal'.
localStepSeq ::
    foreach (p1 :: LocalProc) (p2 :: LocalProc) ->
    LocalStep p1 act p1' ->
    LocalStep (seqLocal p1 p2) act (seqLocal p1' p2)
localStepSeq LRet _ st = case st of {}
localStepSeq p1@(LLocally _) LRet st = localStepRetR p1 st
localStepSeq (LLocally _) (LLocally _) st = LSBind st
localStepSeq (LLocally _) (LSend _ _) st = LSBind st
localStepSeq (LLocally _) (LRecv _ _) st = LSBind st
localStepSeq (LLocally _) (LSendDep _) st = LSBind st
localStepSeq (LLocally _) (LRecvDep _) st = LSBind st
localStepSeq (LLocally _) (LSelect _ _ _) st = LSBind st
localStepSeq (LLocally _) (LOffer _ _ _) st = LSBind st
localStepSeq (LLocally _) (LBind _ _) st = LSBind st
localStepSeq p1@(LSend _ _) LRet st = localStepRetR p1 st
localStepSeq (LSend _ _) (LLocally _) st = LSBind st
localStepSeq (LSend _ _) (LSend _ _) st = LSBind st
localStepSeq (LSend _ _) (LRecv _ _) st = LSBind st
localStepSeq (LSend _ _) (LSendDep _) st = LSBind st
localStepSeq (LSend _ _) (LRecvDep _) st = LSBind st
localStepSeq (LSend _ _) (LSelect _ _ _) st = LSBind st
localStepSeq (LSend _ _) (LOffer _ _ _) st = LSBind st
localStepSeq (LSend _ _) (LBind _ _) st = LSBind st
localStepSeq p1@(LRecv _ _) LRet st = localStepRetR p1 st
localStepSeq (LRecv _ _) (LLocally _) st = LSBind st
localStepSeq (LRecv _ _) (LSend _ _) st = LSBind st
localStepSeq (LRecv _ _) (LRecv _ _) st = LSBind st
localStepSeq (LRecv _ _) (LSendDep _) st = LSBind st
localStepSeq (LRecv _ _) (LRecvDep _) st = LSBind st
localStepSeq (LRecv _ _) (LSelect _ _ _) st = LSBind st
localStepSeq (LRecv _ _) (LOffer _ _ _) st = LSBind st
localStepSeq (LRecv _ _) (LBind _ _) st = LSBind st
localStepSeq p1@(LSendDep _) LRet st = localStepRetR p1 st
localStepSeq (LSendDep _) (LLocally _) st = LSBind st
localStepSeq (LSendDep _) (LSend _ _) st = LSBind st
localStepSeq (LSendDep _) (LRecv _ _) st = LSBind st
localStepSeq (LSendDep _) (LSendDep _) st = LSBind st
localStepSeq (LSendDep _) (LRecvDep _) st = LSBind st
localStepSeq (LSendDep _) (LSelect _ _ _) st = LSBind st
localStepSeq (LSendDep _) (LOffer _ _ _) st = LSBind st
localStepSeq (LSendDep _) (LBind _ _) st = LSBind st
localStepSeq p1@(LRecvDep _) LRet st = localStepRetR p1 st
localStepSeq (LRecvDep _) (LLocally _) st = LSBind st
localStepSeq (LRecvDep _) (LSend _ _) st = LSBind st
localStepSeq (LRecvDep _) (LRecv _ _) st = LSBind st
localStepSeq (LRecvDep _) (LSendDep _) st = LSBind st
localStepSeq (LRecvDep _) (LRecvDep _) st = LSBind st
localStepSeq (LRecvDep _) (LSelect _ _ _) st = LSBind st
localStepSeq (LRecvDep _) (LOffer _ _ _) st = LSBind st
localStepSeq (LRecvDep _) (LBind _ _) st = LSBind st
localStepSeq p1@(LSelect _ _ _) LRet st = localStepRetR p1 st
localStepSeq (LSelect _ _ _) (LLocally _) st = LSBind st
localStepSeq (LSelect _ _ _) (LSend _ _) st = LSBind st
localStepSeq (LSelect _ _ _) (LRecv _ _) st = LSBind st
localStepSeq (LSelect _ _ _) (LSendDep _) st = LSBind st
localStepSeq (LSelect _ _ _) (LRecvDep _) st = LSBind st
localStepSeq (LSelect _ _ _) (LSelect _ _ _) st = LSBind st
localStepSeq (LSelect _ _ _) (LOffer _ _ _) st = LSBind st
localStepSeq (LSelect _ _ _) (LBind _ _) st = LSBind st
localStepSeq p1@(LOffer _ _ _) LRet st = localStepRetR p1 st
localStepSeq (LOffer _ _ _) (LLocally _) st = LSBind st
localStepSeq (LOffer _ _ _) (LSend _ _) st = LSBind st
localStepSeq (LOffer _ _ _) (LRecv _ _) st = LSBind st
localStepSeq (LOffer _ _ _) (LSendDep _) st = LSBind st
localStepSeq (LOffer _ _ _) (LRecvDep _) st = LSBind st
localStepSeq (LOffer _ _ _) (LSelect _ _ _) st = LSBind st
localStepSeq (LOffer _ _ _) (LOffer _ _ _) st = LSBind st
localStepSeq (LOffer _ _ _) (LBind _ _) st = LSBind st
localStepSeq p1@(LBind _ _) LRet st = localStepRetR p1 st
localStepSeq (LBind _ _) (LLocally _) st = LSBind st
localStepSeq (LBind _ _) (LSend _ _) st = LSBind st
localStepSeq (LBind _ _) (LRecv _ _) st = LSBind st
localStepSeq (LBind _ _) (LSendDep _) st = LSBind st
localStepSeq (LBind _ _) (LRecvDep _) st = LSBind st
localStepSeq (LBind _ _) (LSelect _ _ _) st = LSBind st
localStepSeq (LBind _ _) (LOffer _ _ _) st = LSBind st
localStepSeq (LBind _ _) (LBind _ _) st = LSBind st

-- | Small-step operational semantics for a parallel projected two-endpoint network.
type NetStep :: Net -> [Nat] -> NetTy -> StepLabel -> Net -> [Nat] -> NetTy -> Type
data NetStep net env st lbl net' env' st' where
    NSLocalCPU ::
        LocalStep pC (LActLocal op) pC' ->
        WfOp CPU d c1 c2 op ->
        NetStep (MkNet pC pG) env (MkNetTy c1 g) (LblLocal CPU op) (MkNet pC' pG) env (MkNetTy c2 g)
    NSLocalGPU ::
        LocalStep pG (LActLocal op) pG' ->
        WfOp GPU d g1 g2 op ->
        NetStep (MkNet pC pG) env (MkNetTy c g1) (LblLocal GPU op) (MkNet pC pG') env (MkNetTy c g2)
    NSCommCG ::
        LocalStep pC (LActSend GPU ty) pC' ->
        LocalStep pG (LActRecv CPU ty) pG' ->
        NetStep
            (MkNet pC pG)
            env
            (MkNetTy ty g)
            (LblComm CPU GPU (evalDValTyAt env ty))
            (MkNet pC' pG')
            env
            (MkNetTy ty ty)
    NSCommGC ::
        LocalStep pG (LActSend CPU ty) pG' ->
        LocalStep pC (LActRecv GPU ty) pC' ->
        NetStep
            (MkNet pC pG)
            env
            (MkNetTy c ty)
            (LblComm GPU CPU (evalDValTyAt env ty))
            (MkNet pC' pG')
            env
            (MkNetTy ty ty)
    NSCommDepCG ::
        LocalStep pC (LActSendDep GPU) pC' ->
        LocalStep pG (LActRecvDep CPU) pG' ->
        NetStep
            (MkNet pC pG)
            env
            (MkNetTy DNat g)
            (LblCommDep CPU GPU n)
            (MkNet pC' pG')
            (n : env)
            (MkNetTy DNat DNat)
    NSCommDepGC ::
        LocalStep pG (LActSendDep CPU) pG' ->
        LocalStep pC (LActRecvDep GPU) pC' ->
        NetStep
            (MkNet pC pG)
            env
            (MkNetTy c DNat)
            (LblCommDep GPU CPU n)
            (MkNet pC' pG')
            (n : env)
            (MkNetTy DNat DNat)
    NSBranchCG ::
        LocalStep pC (LActSelect GPU b) pC' ->
        LocalStep pG (LActOffer CPU b) pG' ->
        NetStep
            (MkNet pC pG)
            env
            (MkNetTy DBool g)
            (LblBranch CPU GPU b)
            (MkNet pC' pG')
            env
            (MkNetTy DBool g)
    NSBranchGC ::
        LocalStep pG (LActSelect CPU b) pG' ->
        LocalStep pC (LActOffer GPU b) pC' ->
        NetStep
            (MkNet pC pG)
            env
            (MkNetTy c DBool)
            (LblBranch GPU CPU b)
            (MkNet pC' pG')
            env
            (MkNetTy c DBool)

-- | Lift a single parallel 'NetStep' across a right-sequenced continuation network.
netStepSeq ::
    foreach (pC :: LocalProc) (pG :: LocalProc) (kC :: LocalProc) (kG :: LocalProc) ->
    NetStep (MkNet pC pG) env st lbl (MkNet pC' pG') env' st' ->
    NetStep (MkNet (seqLocal pC kC) (seqLocal pG kG)) env st lbl (MkNet (seqLocal pC' kC) (seqLocal pG' kG)) env' st'
netStepSeq pC _ kC _ (NSLocalCPU lsC wfOp) =
    NSLocalCPU (localStepSeq pC kC lsC) wfOp
netStepSeq _ pG _ kG (NSLocalGPU lsG wfOp) =
    NSLocalGPU (localStepSeq pG kG lsG) wfOp
netStepSeq pC pG kC kG (NSCommCG lsC lsG) =
    NSCommCG (localStepSeq pC kC lsC) (localStepSeq pG kG lsG)
netStepSeq pC pG kC kG (NSCommGC lsG lsC) =
    NSCommGC (localStepSeq pG kG lsG) (localStepSeq pC kC lsC)
netStepSeq pC pG kC kG (NSCommDepCG lsC lsG) =
    NSCommDepCG (localStepSeq pC kC lsC) (localStepSeq pG kG lsG)
netStepSeq pC pG kC kG (NSCommDepGC lsG lsC) =
    NSCommDepGC (localStepSeq pG kG lsG) (localStepSeq pC kC lsC)
netStepSeq pC pG kC kG (NSBranchCG lsC lsG) =
    NSBranchCG (localStepSeq pC kC lsC) (localStepSeq pG kG lsG)
netStepSeq pC pG kC kG (NSBranchGC lsG lsC) =
    NSBranchGC (localStepSeq pG kG lsG) (localStepSeq pC kC lsC)

-- | Reflexive-transitive closure of 'NetStep' recording a complete multi-step network run.
type NetStepStar :: Net -> [Nat] -> NetTy -> Net -> [Nat] -> NetTy -> Type
data NetStepStar net1 env1 st1 net2 env2 st2 where
    NSSRefl :: NetStepStar net env st net env st
    NSSStep ::
        forall net1 env1 st1 lbl pC2 pG2 env2 st2 net3 env3 st3.
        foreach (pC2v :: LocalProc) (pG2v :: LocalProc) ->
        pC2v :~: pC2 ->
        pG2v :~: pG2 ->
        NetStep net1 env1 st1 lbl (MkNet pC2 pG2) env2 st2 ->
        NetStepStar (MkNet pC2 pG2) env2 st2 net3 env3 st3 ->
        NetStepStar net1 env1 st1 net3 env3 st3

-- | Transitive composition of two multi-step network derivations.
netStepStarAppend ::
    NetStepStar net1 env1 st1 net2 env2 st2 ->
    NetStepStar net2 env2 st2 net3 env3 st3 ->
    NetStepStar net1 env1 st1 net3 env3 st3
netStepStarAppend NSSRefl tr2 = tr2
netStepStarAppend (NSSStep pC2 pG2 Refl Refl s rest) tr2 =
    NSSStep pC2 pG2 Refl Refl s (netStepStarAppend rest tr2)

-- | Lift a complete multi-step network derivation across right sequencing via 'seqLocal'.
netStepStarSeq ::
    foreach (pC :: LocalProc) (pG :: LocalProc) (kC :: LocalProc) (kG :: LocalProc) ->
    NetStepStar (MkNet pC pG) env1 st1 (MkNet LRet LRet) env2 st2 ->
    NetStepStar (MkNet (seqLocal pC kC) (seqLocal pG kG)) env1 st1 (MkNet kC kG) env2 st2
netStepStarSeq LRet LRet _ _ NSSRefl = NSSRefl
netStepStarSeq pC pG kC kG (NSSStep pC2 pG2 Refl Refl s rest) =
    NSSStep
        (seqLocal pC2 kC)
        (seqLocal pG2 kG)
        Refl
        Refl
        (netStepSeq pC pG kC kG s)
        (netStepStarSeq pC2 pG2 kC kG rest)

-- | Result of taking one global small step on a well-typed choreography.
type GlobalStep :: [OffloadLoc] -> Nat -> Nat -> NetTy -> NetTy -> [Nat] -> Choreo -> Type
data GlobalStep locs d1 d2 st1 st2 env c where
    GSDone ::
        project CPU c :~: LRet ->
        project GPU c :~: LRet ->
        d1 :~: d2 ->
        st1 :~: st2 ->
        NetState env st1 ->
        GlobalStep locs d1 d2 st1 st2 env c
    GSStep ::
        forall locs d1 d2 st1 st2 env c d' st' env' c'.
        foreach (env'v :: [Nat]) (c'v :: Choreo) ->
        env'v :~: env' ->
        c'v :~: c' ->
        StepLabel ->
        WfChoreo locs d' d2 st' st2 c' ->
        NetState env' st' ->
        GlobalStep locs d1 d2 st1 st2 env c

-- | Execute one global small step of a well-typed choreography.
stepChoreo ::
    foreach (env :: [Nat]) (c :: Choreo) ->
    WfChoreo locs d1 d2 st1 st2 c ->
    NetState env st1 ->
    GlobalStep locs d1 d2 st1 st2 env c
stepChoreo _ CRet WfCRet st = GSDone Refl Refl Refl Refl st
stepChoreo env (CLocally _ op) (WfCLocally CPUS _ wfOp) (MkNetState (MkAt vC) vG) =
    GSStep
        env
        CRet
        Refl
        Refl
        (LblLocal CPU op)
        WfCRet
        (MkNetState (MkAt (evalOp env op Refl wfOp vC)) vG)
stepChoreo env (CLocally _ op) (WfCLocally GPUS _ wfOp) (MkNetState vC (MkAt vG)) =
    GSStep
        env
        CRet
        Refl
        Refl
        (LblLocal GPU op)
        WfCRet
        (MkNetState vC (MkAt (evalOp env op Refl wfOp vG)))
stepChoreo env (CComm _ _ ty) (WfCComm NeqCG _ _ _) (MkNetState (MkAt vC) _) =
    GSStep
        env
        CRet
        Refl
        Refl
        (LblComm CPU GPU (evalDValTyAt env ty))
        WfCRet
        (MkNetState (MkAt vC) (MkAt vC))
stepChoreo env (CComm _ _ ty) (WfCComm NeqGC _ _ _) (MkNetState _ (MkAt vG)) =
    GSStep
        env
        CRet
        Refl
        Refl
        (LblComm GPU CPU (evalDValTyAt env ty))
        WfCRet
        (MkNetState (MkAt vG) (MkAt vG))
stepChoreo env (CCommDep _ _) (WfCCommDep NeqCG _ _) (MkNetState (MkAt (ValNat n)) _) =
    GSStep
        (n : env)
        CRet
        Refl
        Refl
        (LblCommDep CPU GPU n)
        WfCRet
        (MkNetState (MkAt (ValNat n)) (MkAt (ValNat n)))
stepChoreo env (CCommDep _ _) (WfCCommDep NeqGC _ _) (MkNetState _ (MkAt (ValNat n))) =
    GSStep
        (n : env)
        CRet
        Refl
        Refl
        (LblCommDep GPU CPU n)
        WfCRet
        (MkNetState (MkAt (ValNat n)) (MkAt (ValNat n)))
stepChoreo env (CCond _ _ cT cF) (WfCCond NeqCG _ _ wfT wfF) st@(MkNetState (MkAt (ValBool b)) _) =
    case b of
        True -> GSStep env cT Refl Refl (LblBranch CPU GPU True) wfT st
        False -> GSStep env cF Refl Refl (LblBranch CPU GPU False) wfF st
stepChoreo env (CCond _ _ cT cF) (WfCCond NeqGC _ _ wfT wfF) st@(MkNetState _ (MkAt (ValBool b))) =
    case b of
        True -> GSStep env cT Refl Refl (LblBranch GPU CPU True) wfT st
        False -> GSStep env cF Refl Refl (LblBranch GPU CPU False) wfF st
stepChoreo env (CBind c1 c2) (WfCBind wf1 wf2) st =
    case stepChoreo env c1 wf1 st of
        GSDone eqC1 eqG1 Refl Refl st1 ->
            case (eqC1, eqG1) of
                (Refl, Refl) -> case stepChoreo env c2 wf2 st1 of
                    GSDone eqC2 eqG2 Refl Refl st2 ->
                        case (eqC2, eqG2) of
                            (Refl, Refl) -> GSDone Refl Refl Refl Refl st2
                    GSStep env' c2' Refl Refl lbl wf2' st' ->
                        GSStep env' c2' Refl Refl lbl wf2' st'
        GSStep env' c1' Refl Refl lbl wf1' st' ->
            GSStep env' (CBind c1' c2) Refl Refl lbl (WfCBind wf1' wf2) st'

-- | Witness of one Kalas-style lockstep simulation step between a choreography and its projected network.
type SimResult :: [OffloadLoc] -> Nat -> Nat -> NetTy -> NetTy -> [Nat] -> Choreo -> Type
data SimResult locs d1 d2 st1 st2 env c where
    SimDone ::
        project CPU c :~: LRet ->
        project GPU c :~: LRet ->
        d1 :~: d2 ->
        st1 :~: st2 ->
        NetState env st1 ->
        SimResult locs d1 d2 st1 st2 env c
    SimStep ::
        forall locs d1 d2 st1 st2 env c d' st' env' c' lbl.
        foreach (env'v :: [Nat]) (c'v :: Choreo) ->
        env'v :~: env' ->
        c'v :~: c' ->
        WfChoreo locs d' d2 st' st2 c' ->
        NetState env' st' ->
        NetStep (projectNet c) env st1 lbl (projectNet c') env' st' ->
        SimResult locs d1 d2 st1 st2 env c

{- | Kalas-style Projection Soundness and Lockstep Simulation: every well-typed
choreography either has terminated with @projectNet c == MkNet LRet LRet@ or
takes a global step matched in exact lockstep by a valid 'NetStep' on
@projectNet c@ with zero protocol mismatch.
-}
eppSound ::
    foreach (env :: [Nat]) (c :: Choreo) ->
    WfChoreo locs d1 d2 st1 st2 c ->
    NetState env st1 ->
    SimResult locs d1 d2 st1 st2 env c
eppSound _ CRet WfCRet st = SimDone Refl Refl Refl Refl st
eppSound env (CLocally _ op) (WfCLocally CPUS _ wfOp) (MkNetState (MkAt vC) vG) =
    SimStep
        env
        CRet
        Refl
        Refl
        WfCRet
        (MkNetState (MkAt (evalOp env op Refl wfOp vC)) vG)
        (NSLocalCPU LSLocally wfOp)
eppSound env (CLocally _ op) (WfCLocally GPUS _ wfOp) (MkNetState vC (MkAt vG)) =
    SimStep
        env
        CRet
        Refl
        Refl
        WfCRet
        (MkNetState vC (MkAt (evalOp env op Refl wfOp vG)))
        (NSLocalGPU LSLocally wfOp)
eppSound env (CComm _ _ _) (WfCComm NeqCG _ _ _) (MkNetState (MkAt vC) _) =
    SimStep
        env
        CRet
        Refl
        Refl
        WfCRet
        (MkNetState (MkAt vC) (MkAt vC))
        (NSCommCG LSSend LSRecv)
eppSound env (CComm _ _ _) (WfCComm NeqGC _ _ _) (MkNetState _ (MkAt vG)) =
    SimStep
        env
        CRet
        Refl
        Refl
        WfCRet
        (MkNetState (MkAt vG) (MkAt vG))
        (NSCommGC LSSend LSRecv)
eppSound env (CCommDep _ _) (WfCCommDep NeqCG _ _) (MkNetState (MkAt (ValNat n)) _) =
    SimStep
        (n : env)
        CRet
        Refl
        Refl
        WfCRet
        (MkNetState (MkAt (ValNat n)) (MkAt (ValNat n)))
        (NSCommDepCG LSSendDep LSRecvDep)
eppSound env (CCommDep _ _) (WfCCommDep NeqGC _ _) (MkNetState _ (MkAt (ValNat n))) =
    SimStep
        (n : env)
        CRet
        Refl
        Refl
        WfCRet
        (MkNetState (MkAt (ValNat n)) (MkAt (ValNat n)))
        (NSCommDepGC LSSendDep LSRecvDep)
eppSound env (CCond _ _ cT cF) (WfCCond NeqCG _ _ wfT wfF) st@(MkNetState (MkAt (ValBool b)) _) =
    case b of
        True -> SimStep env cT Refl Refl wfT st (NSBranchCG LSSelectT LSOfferT)
        False -> SimStep env cF Refl Refl wfF st (NSBranchCG LSSelectF LSOfferF)
eppSound env (CCond _ _ cT cF) (WfCCond NeqGC _ _ wfT wfF) st@(MkNetState _ (MkAt (ValBool b))) =
    case b of
        True -> SimStep env cT Refl Refl wfT st (NSBranchGC LSSelectT LSOfferT)
        False -> SimStep env cF Refl Refl wfF st (NSBranchGC LSSelectF LSOfferF)
eppSound env (CBind c1 c2) (WfCBind wf1 wf2) st =
    case eppSound env c1 wf1 st of
        SimDone eqC1 eqG1 Refl Refl st1 ->
            case (eqC1, eqG1) of
                (Refl, Refl) -> case eppSound env c2 wf2 st1 of
                    SimDone eqC2 eqG2 Refl Refl st2 ->
                        case (eqC2, eqG2) of
                            (Refl, Refl) -> SimDone Refl Refl Refl Refl st2
                    SimStep env' c2' Refl Refl wf2' st' netStep2 ->
                        SimStep env' c2' Refl Refl wf2' st' netStep2
        SimStep env' c1' Refl Refl wf1' st' netStep1 ->
            SimStep
                env'
                (CBind c1' c2)
                Refl
                Refl
                (WfCBind wf1' wf2)
                st'
                (netStepSeq (project CPU c1) (project GPU c1) (project CPU c2) (project GPU c2) netStep1)

-- | Progress witness for a parallel projected network.
type NetProgress :: Net -> [Nat] -> NetTy -> Type
data NetProgress net env st where
    NetProgDone :: net :~: MkNet LRet LRet -> NetProgress net env st
    NetProgStep ::
        forall net env st lbl net' env' st'.
        NetStep net env st lbl net' env' st' ->
        NetProgress net env st

{- | Deadlock-Freedom by Construction: for every well-typed choreography and
typed runtime store, the projected network @projectNet c@ either has terminated
cleanly at @MkNet LRet LRet@ or can take a valid local or synchronized 'NetStep'.
-}
choreoDeadlockFree ::
    foreach (env :: [Nat]) (c :: Choreo) ->
    WfChoreo locs d1 d2 st1 st2 c ->
    NetState env st1 ->
    NetProgress (projectNet c) env st1
choreoDeadlockFree env c wf st =
    case eppSound env c wf st of
        SimDone eqC eqG _ _ _ ->
            case (eqC, eqG) of
                (Refl, Refl) -> NetProgDone Refl
        SimStep _ _ _ _ _ _ netStep -> NetProgStep netStep

-- | Append two session traces with checked equations.
appendTrace :: [TraceAction SessMode] -> [TraceAction SessMode] -> [TraceAction SessMode]
appendTrace [] ys = ys
appendTrace (x : xs) ys = x : appendTrace xs ys

-- | Proof that 'dualTrace' distributes over 'appendTrace'.
dualTraceAppend ::
    foreach (xs :: [TraceAction SessMode]) (ys :: [TraceAction SessMode]) ->
    dualTrace sessDual (appendTrace xs ys) :~: appendTrace (dualTrace sessDual xs) (dualTrace sessDual ys)
dualTraceAppend [] _ = Refl
dualTraceAppend (_ : xs) ys = case dualTraceAppend xs ys of Refl -> Refl

-- | Complete end-to-end lockstep execution result with network derivation and dual session traces.
type ExecResult :: [Nat] -> NetTy -> NetTy -> Choreo -> Type
data ExecResult env1 st1 st2 c where
    MkExecResult ::
        forall env1 st1 st2 c env2.
        foreach (env2v :: [Nat]) (trC :: [TraceAction SessMode]) (trG :: [TraceAction SessMode]) ->
        env2v :~: env2 ->
        NetState env2 st2 ->
        NetStepStar (projectNet c) env1 st1 (MkNet LRet LRet) env2 st2 ->
        trG :~: dualTrace sessDual trC ->
        ExecResult env1 st1 st2 c

{- | End-to-end multi-step simulation ('eppSoundStar'): execute any well-typed
choreography to completion, constructing a complete 'NetStepStar' derivation on
@projectNet c@ to @MkNet LRet LRet@ together with a proof that the emitted
'CPU' and 'GPU' traces are exact duals in "Data.Session.Dependent".
-}
eppSoundStar ::
    foreach (env :: [Nat]) (c :: Choreo) ->
    WfChoreo locs d1 d2 st1 st2 c ->
    NetState env st1 ->
    ExecResult env st1 st2 c
eppSoundStar env CRet WfCRet st =
    MkExecResult env [] [] Refl st NSSRefl Refl
eppSoundStar env (CLocally _ op) (WfCLocally CPUS _ wfOp) (MkNetState (MkAt vC) vG) =
    MkExecResult
        env
        []
        []
        Refl
        (MkNetState (MkAt (evalOp env op Refl wfOp vC)) vG)
        (NSSStep LRet LRet Refl Refl (NSLocalCPU LSLocally wfOp) NSSRefl)
        Refl
eppSoundStar env (CLocally _ op) (WfCLocally GPUS _ wfOp) (MkNetState vC (MkAt vG)) =
    MkExecResult
        env
        []
        []
        Refl
        (MkNetState vC (MkAt (evalOp env op Refl wfOp vG)))
        (NSSStep LRet LRet Refl Refl (NSLocalGPU LSLocally wfOp) NSSRefl)
        Refl
eppSoundStar env (CComm _ _ ty) (WfCComm NeqCG _ _ _) (MkNetState (MkAt vC) _) =
    MkExecResult
        env
        [ActSend SMLin (evalDValTyAt env ty)]
        [ActRecv SMLin (evalDValTyAt env ty)]
        Refl
        (MkNetState (MkAt vC) (MkAt vC))
        (NSSStep LRet LRet Refl Refl (NSCommCG LSSend LSRecv) NSSRefl)
        Refl
eppSoundStar env (CComm _ _ ty) (WfCComm NeqGC _ _ _) (MkNetState _ (MkAt vG)) =
    MkExecResult
        env
        [ActRecv SMLin (evalDValTyAt env ty)]
        [ActSend SMLin (evalDValTyAt env ty)]
        Refl
        (MkNetState (MkAt vG) (MkAt vG))
        (NSSStep LRet LRet Refl Refl (NSCommGC LSSend LSRecv) NSSRefl)
        Refl
eppSoundStar env (CCommDep _ _) (WfCCommDep NeqCG _ _) (MkNetState (MkAt (ValNat n)) _) =
    MkExecResult
        (n : env)
        [ActSend SMLin VTNat]
        [ActRecv SMLin VTNat]
        Refl
        (MkNetState (MkAt (ValNat n)) (MkAt (ValNat n)))
        (NSSStep LRet LRet Refl Refl (NSCommDepCG LSSendDep LSRecvDep) NSSRefl)
        Refl
eppSoundStar env (CCommDep _ _) (WfCCommDep NeqGC _ _) (MkNetState _ (MkAt (ValNat n))) =
    MkExecResult
        (n : env)
        [ActRecv SMLin VTNat]
        [ActSend SMLin VTNat]
        Refl
        (MkNetState (MkAt (ValNat n)) (MkAt (ValNat n)))
        (NSSStep LRet LRet Refl Refl (NSCommDepGC LSSendDep LSRecvDep) NSSRefl)
        Refl
eppSoundStar env (CCond _ _ cT cF) (WfCCond NeqCG _ _ wfT wfF) st@(MkNetState (MkAt (ValBool b)) _) =
    case b of
        True -> case eppSoundStar env cT wfT st of
            MkExecResult env2 trC trG Refl st2 starT Refl ->
                MkExecResult
                    env2
                    (ActSelectL SMLin : trC)
                    (ActOfferL SMLin : trG)
                    Refl
                    st2
                    (NSSStep (project CPU cT) (project GPU cT) Refl Refl (NSBranchCG LSSelectT LSOfferT) starT)
                    Refl
        False -> case eppSoundStar env cF wfF st of
            MkExecResult env2 trC trG Refl st2 starF Refl ->
                MkExecResult
                    env2
                    (ActSelectR SMLin : trC)
                    (ActOfferR SMLin : trG)
                    Refl
                    st2
                    (NSSStep (project CPU cF) (project GPU cF) Refl Refl (NSBranchCG LSSelectF LSOfferF) starF)
                    Refl
eppSoundStar env (CCond _ _ cT cF) (WfCCond NeqGC _ _ wfT wfF) st@(MkNetState _ (MkAt (ValBool b))) =
    case b of
        True -> case eppSoundStar env cT wfT st of
            MkExecResult env2 trC trG Refl st2 starT Refl ->
                MkExecResult
                    env2
                    (ActOfferL SMLin : trC)
                    (ActSelectL SMLin : trG)
                    Refl
                    st2
                    (NSSStep (project CPU cT) (project GPU cT) Refl Refl (NSBranchGC LSSelectT LSOfferT) starT)
                    Refl
        False -> case eppSoundStar env cF wfF st of
            MkExecResult env2 trC trG Refl st2 starF Refl ->
                MkExecResult
                    env2
                    (ActOfferR SMLin : trC)
                    (ActSelectR SMLin : trG)
                    Refl
                    st2
                    (NSSStep (project CPU cF) (project GPU cF) Refl Refl (NSBranchGC LSSelectF LSOfferF) starF)
                    Refl
eppSoundStar env (CBind c1 c2) (WfCBind wf1 wf2) st =
    case eppSoundStar env c1 wf1 st of
        MkExecResult env1 trC1 trG1 Refl st1 star1 Refl ->
            case eppSoundStar env1 c2 wf2 st1 of
                MkExecResult env2 trC2 trG2 Refl st2 star2 Refl ->
                    MkExecResult
                        env2
                        (appendTrace trC1 trC2)
                        (appendTrace trG1 trG2)
                        Refl
                        st2
                        ( netStepStarAppend
                            (netStepStarSeq (project CPU c1) (project GPU c1) (project CPU c2) (project GPU c2) star1)
                            star2
                        )
                        (sym (dualTraceAppend trC1 trC2))

-- ---------------------------------------------------------------------------
-- 5. Session trace and session type bridge
-- ---------------------------------------------------------------------------

-- | Accumulated length environment and linear session trace during static trace extraction.
data TraceState = MkTraceState [Nat] [TraceAction SessMode]
    deriving (Eq, Show)

-- | Extract the trace component from a 'TraceState'.
traceStateTrace :: TraceState -> [TraceAction SessMode]
traceStateTrace (MkTraceState _ tr) = tr

-- | Prepend one 'TraceAction' onto a 'TraceState'.
consTraceState :: TraceAction SessMode -> TraceState -> TraceState
consTraceState a (MkTraceState env tr) = MkTraceState env (a : tr)

-- | Append a prefix trace onto a 'TraceState'.
appendTraceState :: [TraceAction SessMode] -> TraceState -> TraceState
appendTraceState tr1 (MkTraceState env2 tr2) = MkTraceState env2 (appendTrace tr1 tr2)

-- | Branch trace helper for 'LSelect'.
branchSelectTrace :: Bool -> [Nat] -> Nat -> LocalProc -> LocalProc -> TraceState
branchSelectTrace True env n pT _ = consTraceState (ActSelectL SMLin) (runLocalTrace env n True pT)
branchSelectTrace False env n _ pF = consTraceState (ActSelectR SMLin) (runLocalTrace env n False pF)

-- | Branch trace helper for 'LOffer'.
branchOfferTrace :: Bool -> [Nat] -> Nat -> LocalProc -> LocalProc -> TraceState
branchOfferTrace True env n pT _ = consTraceState (ActOfferL SMLin) (runLocalTrace env n True pT)
branchOfferTrace False env n _ pF = consTraceState (ActOfferR SMLin) (runLocalTrace env n False pF)

-- | Sequencing helper for 'runLocalTrace'.
bindTraceCont :: Nat -> Bool -> LocalProc -> TraceState -> TraceState
bindTraceCont n b p2 (MkTraceState env1 tr1) = appendTraceState tr1 (runLocalTrace env1 n b p2)

-- | Static trace extractor compiling a projected 'LocalProc' into a 'TraceState'.
runLocalTrace :: [Nat] -> Nat -> Bool -> LocalProc -> TraceState
runLocalTrace env _ _ LRet = MkTraceState env []
runLocalTrace env _ _ (LLocally _) = MkTraceState env []
runLocalTrace env _ _ (LSend _ ty) = MkTraceState env [ActSend SMLin (evalDValTyAt env ty)]
runLocalTrace env _ _ (LRecv _ ty) = MkTraceState env [ActRecv SMLin (evalDValTyAt env ty)]
runLocalTrace env n _ (LSendDep _) = MkTraceState (n : env) [ActSend SMLin VTNat]
runLocalTrace env n _ (LRecvDep _) = MkTraceState (n : env) [ActRecv SMLin VTNat]
runLocalTrace env n b (LSelect _ pT pF) = branchSelectTrace b env n pT pF
runLocalTrace env n b (LOffer _ pT pF) = branchOfferTrace b env n pT pF
runLocalTrace env n b (LBind p1 p2) = bindTraceCont n b p2 (runLocalTrace env n b p1)

-- | Extract the static "Data.Session.Dependent" communication trace of a projected 'LocalProc'.
localTraceFor :: Nat -> Bool -> LocalProc -> [TraceAction SessMode]
localTraceFor n b p = traceStateTrace (runLocalTrace [] n b p)

-- | Right identity of 'appendTrace'.
appendTraceNil :: foreach (xs :: [TraceAction SessMode]) -> appendTrace xs '[] :~: xs
appendTraceNil [] = Refl
appendTraceNil (_ : xs) = case appendTraceNil xs of Refl -> Refl

-- | Helper proving @appendTraceState [] st :~: st@.
appendTraceStateNil :: foreach (st :: TraceState) -> appendTraceState '[] st :~: st
appendTraceStateNil (MkTraceState _ _) = Refl

-- | Helper proving @bindTraceCont n b LRet st :~: st@.
bindTraceContRet :: foreach (n :: Nat) (b :: Bool) (st :: TraceState) -> bindTraceCont n b LRet st :~: st
bindTraceContRet _ _ (MkTraceState _ tr) = case appendTraceNil tr of Refl -> Refl

-- | 'runLocalTrace' respects 'seqLocal' without changing the length environment or trace.
runLocalTraceSeq ::
    foreach (env :: [Nat]) (n :: Nat) (b :: Bool) (p1 :: LocalProc) (p2 :: LocalProc) ->
    runLocalTrace env n b (seqLocal p1 p2) :~: bindTraceCont n b p2 (runLocalTrace env n b p1)
runLocalTraceSeq env n b LRet p2 = sym (appendTraceStateNil (runLocalTrace env n b p2))
runLocalTraceSeq env n b (LLocally op) LRet = sym (bindTraceContRet n b (runLocalTrace env n b (LLocally op)))
runLocalTraceSeq _ _ _ (LLocally _) (LLocally _) = Refl
runLocalTraceSeq _ _ _ (LLocally _) (LSend _ _) = Refl
runLocalTraceSeq _ _ _ (LLocally _) (LRecv _ _) = Refl
runLocalTraceSeq _ _ _ (LLocally _) (LSendDep _) = Refl
runLocalTraceSeq _ _ _ (LLocally _) (LRecvDep _) = Refl
runLocalTraceSeq _ _ _ (LLocally _) (LSelect _ _ _) = Refl
runLocalTraceSeq _ _ _ (LLocally _) (LOffer _ _ _) = Refl
runLocalTraceSeq _ _ _ (LLocally _) (LBind _ _) = Refl
runLocalTraceSeq env n b (LSend peer ty) LRet = sym (bindTraceContRet n b (runLocalTrace env n b (LSend peer ty)))
runLocalTraceSeq _ _ _ (LSend _ _) (LLocally _) = Refl
runLocalTraceSeq _ _ _ (LSend _ _) (LSend _ _) = Refl
runLocalTraceSeq _ _ _ (LSend _ _) (LRecv _ _) = Refl
runLocalTraceSeq _ _ _ (LSend _ _) (LSendDep _) = Refl
runLocalTraceSeq _ _ _ (LSend _ _) (LRecvDep _) = Refl
runLocalTraceSeq _ _ _ (LSend _ _) (LSelect _ _ _) = Refl
runLocalTraceSeq _ _ _ (LSend _ _) (LOffer _ _ _) = Refl
runLocalTraceSeq _ _ _ (LSend _ _) (LBind _ _) = Refl
runLocalTraceSeq env n b (LRecv peer ty) LRet = sym (bindTraceContRet n b (runLocalTrace env n b (LRecv peer ty)))
runLocalTraceSeq _ _ _ (LRecv _ _) (LLocally _) = Refl
runLocalTraceSeq _ _ _ (LRecv _ _) (LSend _ _) = Refl
runLocalTraceSeq _ _ _ (LRecv _ _) (LRecv _ _) = Refl
runLocalTraceSeq _ _ _ (LRecv _ _) (LSendDep _) = Refl
runLocalTraceSeq _ _ _ (LRecv _ _) (LRecvDep _) = Refl
runLocalTraceSeq _ _ _ (LRecv _ _) (LSelect _ _ _) = Refl
runLocalTraceSeq _ _ _ (LRecv _ _) (LOffer _ _ _) = Refl
runLocalTraceSeq _ _ _ (LRecv _ _) (LBind _ _) = Refl
runLocalTraceSeq env n b (LSendDep peer) LRet = sym (bindTraceContRet n b (runLocalTrace env n b (LSendDep peer)))
runLocalTraceSeq _ _ _ (LSendDep _) (LLocally _) = Refl
runLocalTraceSeq _ _ _ (LSendDep _) (LSend _ _) = Refl
runLocalTraceSeq _ _ _ (LSendDep _) (LRecv _ _) = Refl
runLocalTraceSeq _ _ _ (LSendDep _) (LSendDep _) = Refl
runLocalTraceSeq _ _ _ (LSendDep _) (LRecvDep _) = Refl
runLocalTraceSeq _ _ _ (LSendDep _) (LSelect _ _ _) = Refl
runLocalTraceSeq _ _ _ (LSendDep _) (LOffer _ _ _) = Refl
runLocalTraceSeq _ _ _ (LSendDep _) (LBind _ _) = Refl
runLocalTraceSeq env n b (LRecvDep peer) LRet = sym (bindTraceContRet n b (runLocalTrace env n b (LRecvDep peer)))
runLocalTraceSeq _ _ _ (LRecvDep _) (LLocally _) = Refl
runLocalTraceSeq _ _ _ (LRecvDep _) (LSend _ _) = Refl
runLocalTraceSeq _ _ _ (LRecvDep _) (LRecv _ _) = Refl
runLocalTraceSeq _ _ _ (LRecvDep _) (LSendDep _) = Refl
runLocalTraceSeq _ _ _ (LRecvDep _) (LRecvDep _) = Refl
runLocalTraceSeq _ _ _ (LRecvDep _) (LSelect _ _ _) = Refl
runLocalTraceSeq _ _ _ (LRecvDep _) (LOffer _ _ _) = Refl
runLocalTraceSeq _ _ _ (LRecvDep _) (LBind _ _) = Refl
runLocalTraceSeq env n b (LSelect peer pT pF) LRet = sym (bindTraceContRet n b (runLocalTrace env n b (LSelect peer pT pF)))
runLocalTraceSeq _ _ _ (LSelect _ _ _) (LLocally _) = Refl
runLocalTraceSeq _ _ _ (LSelect _ _ _) (LSend _ _) = Refl
runLocalTraceSeq _ _ _ (LSelect _ _ _) (LRecv _ _) = Refl
runLocalTraceSeq _ _ _ (LSelect _ _ _) (LSendDep _) = Refl
runLocalTraceSeq _ _ _ (LSelect _ _ _) (LRecvDep _) = Refl
runLocalTraceSeq _ _ _ (LSelect _ _ _) (LSelect _ _ _) = Refl
runLocalTraceSeq _ _ _ (LSelect _ _ _) (LOffer _ _ _) = Refl
runLocalTraceSeq _ _ _ (LSelect _ _ _) (LBind _ _) = Refl
runLocalTraceSeq env n b (LOffer peer pT pF) LRet = sym (bindTraceContRet n b (runLocalTrace env n b (LOffer peer pT pF)))
runLocalTraceSeq _ _ _ (LOffer _ _ _) (LLocally _) = Refl
runLocalTraceSeq _ _ _ (LOffer _ _ _) (LSend _ _) = Refl
runLocalTraceSeq _ _ _ (LOffer _ _ _) (LRecv _ _) = Refl
runLocalTraceSeq _ _ _ (LOffer _ _ _) (LSendDep _) = Refl
runLocalTraceSeq _ _ _ (LOffer _ _ _) (LRecvDep _) = Refl
runLocalTraceSeq _ _ _ (LOffer _ _ _) (LSelect _ _ _) = Refl
runLocalTraceSeq _ _ _ (LOffer _ _ _) (LOffer _ _ _) = Refl
runLocalTraceSeq _ _ _ (LOffer _ _ _) (LBind _ _) = Refl
runLocalTraceSeq env n b (LBind pA pB) LRet = sym (bindTraceContRet n b (runLocalTrace env n b (LBind pA pB)))
runLocalTraceSeq _ _ _ (LBind _ _) (LLocally _) = Refl
runLocalTraceSeq _ _ _ (LBind _ _) (LSend _ _) = Refl
runLocalTraceSeq _ _ _ (LBind _ _) (LRecv _ _) = Refl
runLocalTraceSeq _ _ _ (LBind _ _) (LSendDep _) = Refl
runLocalTraceSeq _ _ _ (LBind _ _) (LRecvDep _) = Refl
runLocalTraceSeq _ _ _ (LBind _ _) (LSelect _ _ _) = Refl
runLocalTraceSeq _ _ _ (LBind _ _) (LOffer _ _ _) = Refl
runLocalTraceSeq _ _ _ (LBind _ _) (LBind _ _) = Refl

-- | Monomorphic action dualization at 'SessMode' with checked equations.
dualSessAction :: TraceAction SessMode -> TraceAction SessMode
dualSessAction (ActEnd m) = ActEnd (sessDual m)
dualSessAction (ActSend m ty) = ActRecv (sessDual m) ty
dualSessAction (ActRecv m ty) = ActSend (sessDual m) ty
dualSessAction (ActSelectL m) = ActOfferL (sessDual m)
dualSessAction (ActSelectR m) = ActOfferR (sessDual m)
dualSessAction (ActOfferL m) = ActSelectL (sessDual m)
dualSessAction (ActOfferR m) = ActSelectR (sessDual m)
dualSessAction (ActShiftUp m k) = ActShiftDown (sessDual m) (sessDual k)
dualSessAction (ActShiftDown m k) = ActShiftUp (sessDual m) (sessDual k)

-- | Monomorphic trace dualization at 'SessMode' with checked equations.
dualSessTrace :: [TraceAction SessMode] -> [TraceAction SessMode]
dualSessTrace [] = []
dualSessTrace (a : as) = dualSessAction a : dualSessTrace as

-- | Equivalence between 'dualSessAction' and @dualAction sessDual@.
dualSessActionEq :: foreach (a :: TraceAction SessMode) -> dualSessAction a :~: dualAction sessDual a
dualSessActionEq (ActEnd _) = Refl
dualSessActionEq (ActSend _ _) = Refl
dualSessActionEq (ActRecv _ _) = Refl
dualSessActionEq (ActSelectL _) = Refl
dualSessActionEq (ActSelectR _) = Refl
dualSessActionEq (ActOfferL _) = Refl
dualSessActionEq (ActOfferR _) = Refl
dualSessActionEq (ActShiftUp _ _) = Refl
dualSessActionEq (ActShiftDown _ _) = Refl

-- | Equivalence between 'dualSessTrace' and @dualTrace sessDual@.
dualSessTraceEq :: foreach (tr :: [TraceAction SessMode]) -> dualSessTrace tr :~: dualTrace sessDual tr
dualSessTraceEq [] = Refl
dualSessTraceEq (a : as) = case (dualSessActionEq a, dualSessTraceEq as) of (Refl, Refl) -> Refl

-- | Distributivity of 'dualSessTrace' over 'appendTrace'.
dualSessTraceAppend ::
    foreach (xs :: [TraceAction SessMode]) (ys :: [TraceAction SessMode]) ->
    dualSessTrace (appendTrace xs ys) :~: appendTrace (dualSessTrace xs) (dualSessTrace ys)
dualSessTraceAppend [] _ = Refl
dualSessTraceAppend (_ : xs) ys = case dualSessTraceAppend xs ys of Refl -> Refl

-- | Dualize the trace component of a 'TraceState' while preserving its length environment.
dualTraceState :: TraceState -> TraceState
dualTraceState (MkTraceState env tr) = MkTraceState env (dualSessTrace tr)

-- | Helper proving @dualTraceState (consTraceState a st) :~: consTraceState (dualSessAction a) (dualTraceState st)@.
dualConsTraceState ::
    foreach (a :: TraceAction SessMode) (st :: TraceState) ->
    consTraceState (dualSessAction a) (dualTraceState st) :~: dualTraceState (consTraceState a st)
dualConsTraceState _ (MkTraceState _ _) = Refl

-- | Helper proving @dualTraceState (appendTraceState tr1 st2) :~: appendTraceState (dualSessTrace tr1) (dualTraceState st2)@.
dualAppendTraceState ::
    foreach (tr1 :: [TraceAction SessMode]) (st2 :: TraceState) ->
    appendTraceState (dualSessTrace tr1) (dualTraceState st2) :~: dualTraceState (appendTraceState tr1 st2)
dualAppendTraceState tr1 (MkTraceState _ tr2) =
    case dualSessTraceAppend tr1 tr2 of
        Refl -> Refl

-- | Internal inductive invariant: 'runLocalTrace' on 'GPU' equals 'dualTraceState' of 'CPU'.
projectTraceStateDual ::
    foreach (env :: [Nat]) (n :: Nat) (b :: Bool) (c :: Choreo) ->
    WfChoreo locs d1 d2 st1 st2 c ->
    runLocalTrace env n b (project GPU c) :~: dualTraceState (runLocalTrace env n b (project CPU c))
projectTraceStateDual _ _ _ CRet WfCRet = Refl
projectTraceStateDual _ _ _ (CLocally _ _) (WfCLocally CPUS _ _) = Refl
projectTraceStateDual _ _ _ (CLocally _ _) (WfCLocally GPUS _ _) = Refl
projectTraceStateDual _ _ _ (CComm _ _ _) (WfCComm NeqCG _ _ _) = Refl
projectTraceStateDual _ _ _ (CComm _ _ _) (WfCComm NeqGC _ _ _) = Refl
projectTraceStateDual _ _ _ (CCommDep _ _) (WfCCommDep NeqCG _ _) = Refl
projectTraceStateDual _ _ _ (CCommDep _ _) (WfCCommDep NeqGC _ _) = Refl
projectTraceStateDual env n b (CCond _ _ cT cF) (WfCCond NeqCG _ _ wfT wfF) =
    case b of
        True -> case projectTraceStateDual env n True cT wfT of
            Refl -> dualConsTraceState (ActSelectL SMLin) (runLocalTrace env n True (project CPU cT))
        False -> case projectTraceStateDual env n False cF wfF of
            Refl -> dualConsTraceState (ActSelectR SMLin) (runLocalTrace env n False (project CPU cF))
projectTraceStateDual env n b (CCond _ _ cT cF) (WfCCond NeqGC _ _ wfT wfF) =
    case b of
        True -> case projectTraceStateDual env n True cT wfT of
            Refl -> dualConsTraceState (ActOfferL SMLin) (runLocalTrace env n True (project CPU cT))
        False -> case projectTraceStateDual env n False cF wfF of
            Refl -> dualConsTraceState (ActOfferR SMLin) (runLocalTrace env n False (project CPU cF))
projectTraceStateDual env n b (CBind c1 c2) (WfCBind wf1 wf2) =
    case runLocalTraceSeq env n b (project GPU c1) (project GPU c2) of
        Refl -> case runLocalTraceSeq env n b (project CPU c1) (project CPU c2) of
            Refl -> case projectTraceStateDual env n b c1 wf1 of
                Refl -> bindDualHelper (runLocalTrace env n b (project CPU c1))
  where
    bindDualHelper ::
        foreach (st1 :: TraceState) ->
        bindTraceCont n b (project GPU c2) (dualTraceState st1)
            :~: dualTraceState (bindTraceCont n b (project CPU c2) st1)
    bindDualHelper (MkTraceState env1 tr1) =
        case projectTraceStateDual env1 n b c2 wf2 of
            Refl -> dualAppendTraceState tr1 (runLocalTrace env1 n b (project CPU c2))

{- | Universal trace duality theorem: projecting any well-typed choreography to
'CPU' and 'GPU' produces exact dual "Data.Session.Dependent" traces.
-}
projectTracesDual ::
    foreach (n :: Nat) (b :: Bool) (c :: Choreo) ->
    WfChoreo locs d1 d2 st1 st2 c ->
    localTraceFor n b (project GPU c) :~: dualTrace sessDual (localTraceFor n b (project CPU c))
projectTracesDual n b c wf =
    case projectTraceStateDual [] n b c wf of
        Refl -> traceDualExtract (runLocalTrace [] n b (project CPU c))
  where
    traceDualExtract ::
        foreach (st :: TraceState) ->
        traceStateTrace (dualTraceState st) :~: dualTrace sessDual (traceStateTrace st)
    traceDualExtract (MkTraceState _ tr) = dualSessTraceEq tr

-- | Compile a linear communication trace into a "Data.Session.Dependent".'Session' at 'SMLin'.
traceToSession :: [TraceAction SessMode] -> Session SessMode
traceToSession [] = End SMLin
traceToSession (ActEnd m : _) = End m
traceToSession (ActSend m ty : rest) = SendVal m ty (traceToSession rest)
traceToSession (ActRecv m ty : rest) = RecvVal m ty (traceToSession rest)
traceToSession (ActSelectL m : rest) = Select m (traceToSession rest) (End m)
traceToSession (ActSelectR m : rest) = Select m (End m) (traceToSession rest)
traceToSession (ActOfferL m : rest) = Offer m (traceToSession rest) (End m)
traceToSession (ActOfferR m : rest) = Offer m (End m) (traceToSession rest)
traceToSession (ActShiftUp m k : rest) = ShiftUp m k (traceToSession rest)
traceToSession (ActShiftDown m k : rest) = ShiftDown m k (traceToSession rest)

-- | Compile a projected 'LocalProc' into its linear "Data.Session.Dependent".'Session'.
localToSession :: Nat -> Bool -> LocalProc -> Session SessMode
localToSession n b p = traceToSession (localTraceFor n b p)

-- | Proof that 'traceToSession' commutes with 'dualTrace' and 'dualSession'.
traceToSessionDual ::
    foreach (tr :: [TraceAction SessMode]) ->
    traceToSession (dualTrace sessDual tr) :~: dualSession sessDual (traceToSession tr)
traceToSessionDual [] = Refl
traceToSessionDual (ActEnd _ : _) = Refl
traceToSessionDual (ActSend _ _ : rest) = case traceToSessionDual rest of Refl -> Refl
traceToSessionDual (ActRecv _ _ : rest) = case traceToSessionDual rest of Refl -> Refl
traceToSessionDual (ActSelectL _ : rest) = case traceToSessionDual rest of Refl -> Refl
traceToSessionDual (ActSelectR _ : rest) = case traceToSessionDual rest of Refl -> Refl
traceToSessionDual (ActOfferL _ : rest) = case traceToSessionDual rest of Refl -> Refl
traceToSessionDual (ActOfferR _ : rest) = case traceToSessionDual rest of Refl -> Refl
traceToSessionDual (ActShiftUp _ _ : rest) = case traceToSessionDual rest of Refl -> Refl
traceToSessionDual (ActShiftDown _ _ : rest) = case traceToSessionDual rest of Refl -> Refl

{- | Universal session duality bridge: projecting any well-typed choreography to
'CPU' and 'GPU' yields a valid "Data.Session.Dependent".'DualPair' between the
compiled endpoint session types.
-}
projectSessionsDual ::
    foreach (n :: Nat) (b :: Bool) (c :: Choreo) ->
    WfChoreo locs d1 d2 st1 st2 c ->
    DualPair SessMode sessDual (localToSession n b (project CPU c)) (localToSession n b (project GPU c))
projectSessionsDual n b c wf =
    case projectTracesDual n b c wf of
        Refl ->
            case traceToSessionDual (localTraceFor n b (project CPU c)) of
                Refl -> DPForward

-- ---------------------------------------------------------------------------
-- 6. Concrete CPU-to-GPU offload choreographies
-- ---------------------------------------------------------------------------

{- | Concrete CPU-to-GPU map offload choreography:

  1. 'CPU' transfers runtime buffer length @n :: Nat@ to 'GPU' via 'CCommDep'.
  2. 'CPU' stages length-indexed buffer @Vec Nat n@ (@DVecNat (LVar Zero)@).
  3. 'CPU' transfers the length-indexed buffer to 'GPU'.
  4. 'GPU' executes the pure linear (@%1 ->@) length-preserving 'GpuMapSucc' kernel.
  5. 'GPU' transfers the mapped @Vec Nat n@ buffer back to 'CPU'.
  6. 'CPU' reads the returned @Vec Nat n@ buffer.
-}
offloadMapChoreo :: Bool -> Choreo
offloadMapChoreo _ =
    CBind
        (CCommDep CPU GPU)
        ( CBind
            (CLocally CPU (CpuBuildRangeVec (LVar Zero)))
            ( CBind
                (CComm CPU GPU (DVecNat (LVar Zero)))
                ( CBind
                    (CLocally GPU (GpuMapSucc (LVar Zero)))
                    ( CBind
                        (CComm GPU CPU (DVecNat (LVar Zero)))
                        (CLocally CPU (CpuReadVec (LVar Zero)))
                    )
                )
            )
        )

-- | Well-formedness proof for 'offloadMapChoreo'.
wfOffloadMap ::
    WfChoreo
        [CPU, GPU]
        Zero
        (Succ Zero)
        (MkNetTy DNat DUnit)
        (MkNetTy (DVecNat (LVar Zero)) (DVecNat (LVar Zero)))
        (offloadMapChoreo True)
wfOffloadMap =
    WfCBind
        (WfCCommDep NeqCG cpuInOffload gpuInOffload)
        ( WfCBind
            (WfCLocally CPUS cpuInOffload (WfCpuBuildRangeVec (WfLVar LtZero)))
            ( WfCBind
                (WfCComm NeqCG cpuInOffload gpuInOffload (WfDVecNat (WfLVar LtZero)))
                ( WfCBind
                    (WfCLocally GPUS gpuInOffload (WfGpuMapSucc (WfLVar LtZero)))
                    ( WfCBind
                        (WfCComm NeqGC gpuInOffload cpuInOffload (WfDVecNat (WfLVar LtZero)))
                        (WfCLocally CPUS cpuInOffload (WfCpuReadVec (WfLVar LtZero)))
                    )
                )
            )
        )

-- | Compile-time 'Refl' proof that @project CPU (offloadMapChoreo True)@ contains zero GPU kernels.
offloadMapCpuNoGpu :: hasGpuKernel (project CPU (offloadMapChoreo True)) :~: False
offloadMapCpuNoGpu = Refl

-- | Compile-time 'Refl' proof that @project GPU (offloadMapChoreo True)@ contains zero CPU staging steps.
offloadMapGpuNoCpu :: hasCpuStaging (project GPU (offloadMapChoreo True)) :~: False
offloadMapGpuNoCpu = Refl

-- | Compile-time 'Refl' proof that @project CPU (offloadMapChoreo True)@ has @countGpuOps == Zero@.
offloadMapCpuZeroGpuOps :: countGpuOps (project CPU (offloadMapChoreo True)) :~: Zero
offloadMapCpuZeroGpuOps = Refl

-- | Compile-time 'Refl' proof that @project GPU (offloadMapChoreo True)@ has @countCpuOps == Zero@.
offloadMapGpuZeroCpuOps :: countCpuOps (project GPU (offloadMapChoreo True)) :~: Zero
offloadMapGpuZeroCpuOps = Refl

-- | Compile-time 'Refl' proof that 'CPU' and 'GPU' projections emit exact dual traces for every @n :: Nat@.
offloadMapTracesDual ::
    foreach (n :: Nat) ->
    localTraceFor n True (project GPU (offloadMapChoreo True))
        :~: dualTrace sessDual (localTraceFor n True (project CPU (offloadMapChoreo True)))
offloadMapTracesDual _ = Refl

{- | Concrete branching CPU-to-GPU offload choreography with dynamic choice
broadcast ('CCond'): 'CPU' transfers @n@ and @Vec Nat n@ to 'GPU', inspects
whether @n@ is even, and broadcasts the kernel choice to 'GPU'. On the 'True'
branch 'GPU' runs 'GpuMapSucc' followed by 'GpuReduceSum'; on the 'False'
branch 'GPU' runs 'GpuMapDouble' followed by 'GpuReduceSum'. 'GPU' returns the
reduced @Nat@ to 'CPU'.
-}
offloadBranchChoreo :: Bool -> Choreo
offloadBranchChoreo _ =
    CBind
        (CCommDep CPU GPU)
        ( CBind
            (CLocally CPU (CpuBuildRangeVec (LVar Zero)))
            ( CBind
                (CComm CPU GPU (DVecNat (LVar Zero)))
                ( CBind
                    (CLocally CPU (CpuCheckEvenLen (LVar Zero)))
                    ( CCond
                        CPU
                        GPU
                        ( CBind
                            (CLocally GPU (GpuMapSucc (LVar Zero)))
                            ( CBind
                                (CLocally GPU (GpuReduceSum (LVar Zero)))
                                ( CBind
                                    (CComm GPU CPU DNat)
                                    (CLocally CPU CpuReadNat)
                                )
                            )
                        )
                        ( CBind
                            (CLocally GPU (GpuMapDouble (LVar Zero)))
                            ( CBind
                                (CLocally GPU (GpuReduceSum (LVar Zero)))
                                ( CBind
                                    (CComm GPU CPU DNat)
                                    (CLocally CPU CpuReadNat)
                                )
                            )
                        )
                    )
                )
            )
        )

-- | Well-formedness proof for 'offloadBranchChoreo'.
wfOffloadBranch ::
    WfChoreo
        [CPU, GPU]
        Zero
        (Succ Zero)
        (MkNetTy DNat DUnit)
        (MkNetTy DNat DNat)
        (offloadBranchChoreo True)
wfOffloadBranch =
    WfCBind
        (WfCCommDep NeqCG cpuInOffload gpuInOffload)
        ( WfCBind
            (WfCLocally CPUS cpuInOffload (WfCpuBuildRangeVec (WfLVar LtZero)))
            ( WfCBind
                (WfCComm NeqCG cpuInOffload gpuInOffload (WfDVecNat (WfLVar LtZero)))
                ( WfCBind
                    (WfCLocally CPUS cpuInOffload (WfCpuCheckEvenLen (WfLVar LtZero)))
                    ( WfCCond
                        NeqCG
                        cpuInOffload
                        gpuInOffload
                        ( WfCBind
                            (WfCLocally GPUS gpuInOffload (WfGpuMapSucc (WfLVar LtZero)))
                            ( WfCBind
                                (WfCLocally GPUS gpuInOffload (WfGpuReduceSum (WfLVar LtZero)))
                                ( WfCBind
                                    (WfCComm NeqGC gpuInOffload cpuInOffload WfDNat)
                                    (WfCLocally CPUS cpuInOffload WfCpuReadNat)
                                )
                            )
                        )
                        ( WfCBind
                            (WfCLocally GPUS gpuInOffload (WfGpuMapDouble (WfLVar LtZero)))
                            ( WfCBind
                                (WfCLocally GPUS gpuInOffload (WfGpuReduceSum (WfLVar LtZero)))
                                ( WfCBind
                                    (WfCComm NeqGC gpuInOffload cpuInOffload WfDNat)
                                    (WfCLocally CPUS cpuInOffload WfCpuReadNat)
                                )
                            )
                        )
                    )
                )
            )
        )

-- | Compile-time 'Refl' proof that @project CPU (offloadBranchChoreo True)@ contains zero GPU kernels.
offloadBranchCpuNoGpu :: hasGpuKernel (project CPU (offloadBranchChoreo True)) :~: False
offloadBranchCpuNoGpu = Refl

-- | Compile-time 'Refl' proof that @project GPU (offloadBranchChoreo True)@ contains zero CPU staging steps.
offloadBranchGpuNoCpu :: hasCpuStaging (project GPU (offloadBranchChoreo True)) :~: False
offloadBranchGpuNoCpu = Refl

-- | Compile-time 'Refl' proof of dual traces on the 'True' branch of 'offloadBranchChoreo' for every @n :: Nat@.
offloadBranchTracesDualT ::
    foreach (n :: Nat) ->
    localTraceFor n True (project GPU (offloadBranchChoreo True))
        :~: dualTrace sessDual (localTraceFor n True (project CPU (offloadBranchChoreo True)))
offloadBranchTracesDualT _ = Refl

-- | Compile-time 'Refl' proof of dual traces on the 'False' branch of 'offloadBranchChoreo' for every @n :: Nat@.
offloadBranchTracesDualF ::
    foreach (n :: Nat) ->
    localTraceFor n False (project GPU (offloadBranchChoreo True))
        :~: dualTrace sessDual (localTraceFor n False (project CPU (offloadBranchChoreo True)))
offloadBranchTracesDualF _ = Refl

{- | Concrete boolean-buffer CPU-to-GPU offload choreography: 'CPU' transfers
@n@ and @Vec Bool n@ to 'GPU', 'GPU' runs pure linear 'GpuMapNot' preserving
length @n@, and 'GPU' transfers the inverted @Vec Bool n@ back to 'CPU'.
-}
offloadBoolChoreo :: Bool -> Choreo
offloadBoolChoreo b =
    CBind
        (CCommDep CPU GPU)
        ( CBind
            (CLocally CPU (CpuBuildBoolVec (LVar Zero) b))
            ( CBind
                (CComm CPU GPU (DVecBool (LVar Zero)))
                ( CBind
                    (CLocally GPU (GpuMapNot (LVar Zero)))
                    ( CBind
                        (CComm GPU CPU (DVecBool (LVar Zero)))
                        (CLocally CPU (CpuReadBoolVec (LVar Zero)))
                    )
                )
            )
        )

-- | Well-formedness proof for 'offloadBoolChoreo'.
wfOffloadBool ::
    forall (b :: Bool).
    WfChoreo
        [CPU, GPU]
        Zero
        (Succ Zero)
        (MkNetTy DNat DUnit)
        (MkNetTy (DVecBool (LVar Zero)) (DVecBool (LVar Zero)))
        (offloadBoolChoreo b)
wfOffloadBool =
    WfCBind
        (WfCCommDep NeqCG cpuInOffload gpuInOffload)
        ( WfCBind
            (WfCLocally CPUS cpuInOffload (WfCpuBuildBoolVec (WfLVar LtZero)))
            ( WfCBind
                (WfCComm NeqCG cpuInOffload gpuInOffload (WfDVecBool (WfLVar LtZero)))
                ( WfCBind
                    (WfCLocally GPUS gpuInOffload (WfGpuMapNot (WfLVar LtZero)))
                    ( WfCBind
                        (WfCComm NeqGC gpuInOffload cpuInOffload (WfDVecBool (WfLVar LtZero)))
                        (WfCLocally CPUS cpuInOffload (WfCpuReadBoolVec (WfLVar LtZero)))
                    )
                )
            )
        )

-- | Compile-time 'Refl' proof that @project CPU (offloadBoolChoreo False)@ contains zero GPU kernels.
offloadBoolCpuNoGpu :: hasGpuKernel (project CPU (offloadBoolChoreo False)) :~: False
offloadBoolCpuNoGpu = Refl

-- | Compile-time 'Refl' proof that @project GPU (offloadBoolChoreo False)@ contains zero CPU staging steps.
offloadBoolGpuNoCpu :: hasCpuStaging (project GPU (offloadBoolChoreo False)) :~: False
offloadBoolGpuNoCpu = Refl

-- | Compile-time 'Refl' proof of dual traces for 'offloadBoolChoreo' for every @n :: Nat@.
offloadBoolTracesDual ::
    foreach (n :: Nat) ->
    localTraceFor n True (project GPU (offloadBoolChoreo False))
        :~: dualTrace sessDual (localTraceFor n True (project CPU (offloadBoolChoreo False)))
offloadBoolTracesDual _ = Refl

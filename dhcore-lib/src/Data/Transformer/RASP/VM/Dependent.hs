{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Orthogonal-key DeltaNet recurrent fast-weight RAM, hybrid looped
Transformer Programs ('DeltaLoopedTP'), and a certified analytical weight
compiler for a general-graph Geometry of Interaction / Lafont Interaction
Combinator virtual machine.

See Note [Orthogonal-key DeltaNet fast-weight RAM],
Note [Hybrid DeltaNet Looped Transformer Program], and
Note [GoI and Interaction-Net Execution in DeltaNet Looped Transformers].
-}
module Data.Transformer.RASP.VM.Dependent (
    -- * Canonical signed integers and ring laws
    SInt (..),
    zeroSInt (..),
    oneSInt (..),
    succSInt (..),
    predSInt (..),
    negSInt (..),
    addPosNat (..),
    addNegNat (..),
    addSInt (..),
    subSInt (..),
    mulPosSucc (..),
    mulNegNat (..),
    mulSInt (..),
    eqSInt (..),
    ifBoolSInt (..),
    succPredSInt,
    predSuccSInt,
    addSIntZeroL,
    addSIntZeroR,
    addSIntSuccR,
    addSIntPredR,
    addSIntComm,
    addSIntNegCancel,
    addSubCancel,
    subSIntSelf,
    mulSIntZeroL,
    mulSIntZeroR,
    mulSIntOneL,
    mulSIntOneR,

    -- * Bounded index arithmetic and Fin/SInt conversions
    finToNatVM (..),
    finToNatVMEq,
    finToSInt (..),
    natToFinClamped (..),
    sIntToFin (..),
    natToFinClampedRoundTrip,
    sIntToFinRoundTrip,
    finToNatClampedLE,
    eqFinSym,
    eqFinEqNat,
    finToNatLT,
    maxFinVM (..),
    neMaxFromLT,
    ltNatPlusL,
    ltNatRefl,
    ltNatFromLE,
    leFromLtNatTrue,
    lePlusL,
    lePlusR,
    lePlusMonoR,
    predFin (..),
    succFinStep (..),
    succFin (..),
    succFinWeaken,
    predFinSuccClamped,
    succFinClamped,

    -- * Orthogonal-key DeltaNet recurrent fast-weight RAM
    DeltaNetMem,
    oneHotKey (..),
    dotSInt (..),
    matVecSInt (..),
    vecSubSInt (..),
    scaleKeyRow (..),
    outerProdSInt (..),
    vecAddSInt (..),
    matAddSInt (..),
    vecScaleSInt (..),
    matScaleSInt (..),
    deltaUpdate (..),
    deltaGatedUpdate (..),
    deltaRead (..),
    deltaWrite (..),
    deltaGatedWrite (..),
    deltaInitZero (..),
    sseqAtOneHotKey,
    dotWithOneHot,
    dotOneHot,
    sseqAtMatVec,
    deltaReadWriteSame,
    deltaReadWriteOther,
    deltaGatedUpdateZero,
    deltaGatedUpdateOne,
    deltaWriteSelf,
    deltaReadInitZero,

    -- * Hybrid Looped Transformer + DeltaNet fast-weight architecture
    DeltaState (..),
    deltaStateRegs (..),
    deltaStateMem (..),
    DeltaBridge (..),
    applyBridgeInject (..),
    DeltaLoopedTP (..),
    DeltaLoopedDRASP (..),
    stepDeltaWithOut (..),
    stepDeltaLoopedTP (..),
    evalDeltaLoopedTP (..),
    stepDeltaLoopedDRASP (..),
    evalDeltaLoopedDRASP (..),
    compileDeltaLoopedToTP (..),
    decompileDeltaLoopedTP (..),
    compileDeltaLoopedStepSound,
    compileDeltaLoopedSound,
    decompileDeltaLoopedStepSound,
    decompileDeltaLoopedSound,
    compileDecompileDeltaLoopedId,
    evalDeltaLoopedAdd,
    evalDeltaLoopedFixedPoint,
    evalDeltaLoopedAfterHaltStable,

    -- * Reference general-graph GoI / Lafont Interaction Combinator VM
    PortRole (..),
    eqPortRole (..),
    GoIPort (..),
    GoIGraph,
    VMStatus (..),
    eqVMStatus (..),
    StackTag (..),
    eqStackTag (..),
    GoIVMState (..),
    vmStateStatus (..),
    vmStatePort (..),
    vmStateStack (..),
    listLenVM (..),
    stepGoIPop (..),
    stepGoIPush (..),
    stepGoIRole (..),
    stepGoIVM (..),
    runGoIVM (..),
    stepGoIVMHaltedFixed,
    runGoIVMAdd,

    -- * Analytical weight compiler into LoopedTProgram + DeltaNetMem
    N3,
    N4,
    N6,
    N8,
    N9,
    N10,
    N16,
    N34,
    VMRegLen,
    VMMemRows,
    VMPredAlph,
    VMAlph,
    s3VM (..),
    s8VM (..),
    sPredAlph (..),
    sVMAlph (..),
    bosTok (..),
    fin0VM (..),
    fin1VM (..),
    fin2VM (..),
    fin3VM (..),
    fin4VM (..),
    fin5VM (..),
    fin6VM (..),
    fin7VM (..),
    encodeRole (..),
    encodeStatus (..),
    encodeTag (..),
    embedGraph (..),
    embedStack (..),
    encodePortVec (..),
    encodeTagVec (..),
    sIntToTagFin (..),
    natToTagFin (..),
    sIntToTagFinRoundTrip,
    sIntToTagFinNeBos,
    mapRow2 (..),
    mapTable2 (..),
    tabulateTable2 (..),
    lookupTab2,
    ifBoolFin (..),
    roleTagFn (..),
    spCheckFn (..),
    statusActFn (..),
    goiActionSpec (..),
    nextAddrSpec (..),
    nextStatusFn (..),
    nextSpFn (..),
    actToWriteEnFn (..),
    roleToTagFn (..),
    GoIWeights (..),
    wRoleTag (..),
    wSpCheck (..),
    wStatusAct (..),
    compileGoIWeightsAt (..),
    compileGoIWeights (..),
    GoIWeightsSpec (..),
    compileGoIWeightsSpecAt,
    compileGoIWeightsSpec,
    GoIVMCtx,
    goiControllerLayers (..),
    buildGoIControllerTP (..),
    buildGoIControllerDRASP (..),
    goiInjectReadsWith (..),
    goiInjectReads (..),
    goiLatchRegs (..),
    goiProjBeta (..),
    goiProjKey (..),
    goiProjVal (..),
    goiDeltaBridge (..),
    compileGoIVMToDeltaLoopedTPAt (..),
    compileGoIVMToDeltaLoopedTP (..),
    compileGoIVMToDeltaLoopedDRASPAt (..),
    compileGoIVMToDeltaLoopedDRASP (..),
    decompileGoIVMControllerEq,
    compileGoIVMControllerEq,
    GoIControllerSpec (..),
    goiControllerSpecFromWeights,
    compileGoIControllerSpec,

    -- * Machine-checked VM simulation and halting stability theorems
    encodeVMRegs (..),
    loadGraphRows (..),
    loadGraphToDeltaMem (..),
    loadStackIntoMem (..),
    loadVMToDeltaMem (..),
    loadVMState (..),
    StackMatches (..),
    VMRel (..),
    vmRelStatusEq,
    vmRelPortEq,
    vmRelSpEq,
    loadVMStateRel,
    goiDeltaStepSimSound,
    goiDeltaRunSimSound,
    goiDeltaRunDraspSimSound,
    goiDeltaHaltFixedPoint,
    goiDeltaHaltStable,
    goiDeltaStepSimSoundCompiled,
    goiDeltaRunSimSoundCompiled,
    goiDeltaRunDraspSimSoundCompiled,
    goiDeltaHaltFixedPointCompiled,
    goiDeltaHaltStableCompiled,

    -- * Concrete verified BCI, DUP/ERA, and non-1D cyclic Interaction Combinator nets
    netI (..),
    netII (..),
    netB (..),
    netC (..),
    netBIII (..),
    netDupEra (..),
    netCycle (..),
    capI,
    capII,
    capB,
    capC,
    capBIII,
    capDupEra,
    capCycle,
) where

import Data.Fin.Dependent (Fin (..), finToNat (..), weakenFin (..))
import Data.Nat.Dependent (LE (..), LTNat, Nat (..), eqNat (..), plus (..))
import Data.Nat.Dependent.Properties (
    eqNatLTFalse,
    leRefl,
    leSuccR,
    leTrans,
    plusSucc,
    plusZero,
 )
import Data.Transformer.RASP.Dependent (
    CatAggKind (..),
    DRASPLayers (..),
    DRASPProg (..),
    DRASPStep (..),
    InitCtx,
    MaskMode (..),
    PosPred (..),
    SNat (..),
    SSeq,
    TLayers (..),
    TProgram (..),
    TStep (..),
    VarIx (..),
    VarTy (..),
    eqFin (..),
    eqFinRefl,
    indices (..),
    lookupTable1 (..),
    lookupTable2 (..),
    ltNat (..),
    maskSel (..),
    selectPos (..),
    sreplicate (..),
    sseqAt (..),
    sseqAtIndices,
    sseqAtReplicate,
    sseqExt,
    tpApplyMLP2 (..),
    tpAttendCatBOS (..),
 )
import Data.Transformer.RASP.Looped.Dependent (
    LoopedDRASP (..),
    LoopedTProgram (..),
    compileDecompileLoopedId,
    compileLoopedStepSound,
    compileLoopedToTP (..),
    decompileLoopedStepSound,
    decompileLoopedTP (..),
    sseqAtApplyMLP2,
    stepLoopedDRASP (..),
    stepLoopedTP (..),
 )
import Data.Type.Equality.Dependent (cong, cong2, sym, trans, (:~:) (Refl))
import Data.Vec.Dependent (Vec (..))
import GHC.List (List)
import Prelude (Bool (..))

{- Note [Orthogonal-key DeltaNet fast-weight RAM]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Standard linear attention accumulates key-value associations additively as
@S_t = S_{t-1} + v_t k_t^T@, so overwriting an existing address mixes old and
new values. The delta rule replaces blind accumulation with an error-correcting
rank-1 update:

  * Imanol Schlag, Kazuki Irie, and Jurgen Schmidhuber, "Linear Transformers
    Are Secretly Fast Weight Programmers", Proceedings of the 38th
    International Conference on Machine Learning (ICML 2021), arXiv:2102.11174
    (Section 3, delta rule fast-weight update
    @W_t = W_{t-1} + beta_t (v_t - W_{t-1} k_t) k_t^T@).

  * Songlin Yang, Bailin Wang, Yu Zhang, Yikang Shen, and Yoon Kim,
    "Parallelizing Linear Transformers with the Delta Rule over Sequence
    Length", 38th Conference on Neural Information Processing Systems
    (NeurIPS 2024), arXiv:2406.06484 (Section 2, DeltaNet state recurrence and
    hybrid attention architectures).

  * Songlin Yang, Jan Kautz, and Ali Hatamizadeh, "Gated Delta Networks:
    Improving Mamba2 with Delta Rule", 13th International Conference on
    Learning Representations (ICLR 2025), arXiv:2412.06464 (Sections 2.2 and
    3.1, gated delta rule
    @S_t = alpha_t S_{t-1} + beta_t (v_t - S_{t-1} k_t) k_t^T@).

This module formalizes 'DeltaNetMem dv dk = Vec (Vec SInt dk) dv' over exact
canonical signed integers 'SInt' (with @alpha_t = 1@ for lossless retention and
@beta_t in {0, 1}@ for write gating). For one-hot basis address keys @e_a =
oneHotKey sdk a@:

  * 'dotOneHot' proves basis orthogonality: @e_a . e_b = 1@ if @a = b@ and @0@
    otherwise.
  * 'deltaReadWriteSame' proves exact read-after-write at the same address:
    @deltaRead sdk (deltaWrite sdk s a v) a :~: v@.
  * 'deltaReadWriteOther' proves exact frame preservation at distinct
    addresses: @eqFin a b :~: False -> deltaRead sdk (deltaWrite sdk s a v) b
    :~: deltaRead sdk s b@.
  * 'deltaGatedUpdateZero' proves that @beta = 0@ leaves the entire matrix @S@
    unchanged, and 'deltaWriteSelf' proves that writing back @S e_a@ leaves @S@
    unchanged.

Every scalar operation is structurally recursive on Peano naturals with no
numeral literals, so GHC certifies 100% strict totality under both -O0 and -O2.
-}

{- Note [Hybrid DeltaNet Looped Transformer Program]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A 'DeltaLoopedTP' pairs a constant-weight discrete 'LoopedTProgram' controller
with a 'DeltaNetMem' fast-weight matrix state:

  * Angeliki Giannou, Shashank Rajput, Jy-Yong Sohn, Kangwook Lee, Jason D.
    Lee, and Dimitris Papailiopoulos, "Looped Transformers as Programmable
    Computers", Proceedings of the 40th International Conference on Machine
    Learning (ICML 2023), arXiv:2301.13196 (Sections 3, 4, and 5, constant-depth
    looped Transformer blocks operating over fixed register scratchpads with
    fixed-point termination).

  * Gail Weiss, Yoav Goldberg, and Eran Yahav (ICML 2021, arXiv:2106.06981),
    David Lindner et al. (NeurIPS 2023, arXiv:2301.05062), and Dan Friedman,
    Alexander Wettig, and Danqi Chen (NeurIPS 2023, arXiv:2306.01128) for the
    length-indexed DRASP and discrete 'TProgram' substrate.

Each loop tick has constant state size @O(nReg + dv * dk)@ independent of the
execution trace length @t@:

  1. The DeltaNet read bridge queries the fast-weight matrix @S@ via exact
     matrix-vector products @S e_a@ and loads the fetched words into the fixed
     register bus @SSeq nReg (Fin k)@.
  2. The constant-weight 'LoopedTProgram' executes attention and lookup-table
     MLP layers over the register bus to compute the next registers, write gate
     @beta@, and write payload.
  3. The DeltaNet write bridge applies the gated rank-1 update
     @S' = S + beta * (v - S e_w) e_w^T@.

Theorems 'compileDeltaLoopedSound', 'decompileDeltaLoopedSound', and
'compileDecompileDeltaLoopedId' lift the certified bidirectional DRASP/TProgram
bridge to hybrid machines. Theorem 'evalDeltaLoopedAfterHaltStable' proves
adaptive test-time compute stability: once a halted state is a fixed point, any
additional iterations preserve both registers and the full DeltaNet matrix.
-}

{- Note [GoI and Interaction-Net Execution in DeltaNet Looped Transformers]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
In "Data.Transformer.RASP.Looped.Dependent", 'tpLoopGoI' realized a 1D static
traced token machine using only nearest-neighbor positional attention
('PosPrev' and 'PosAntiDiag'). That 1D substrate cannot represent arbitrary
non-planar wiring graphs, non-local jumps, or a dynamic tag/copy stack.

This module lifts the 1D restriction by compiling a general-graph Geometry of
Interaction / Lafont Interaction Combinator token machine analytically into
'DeltaLoopedTP' weights:

  * Jean-Yves Girard, "Geometry of Interaction I: Interpretation of System F"
    (1989).
  * Yves Lafont, "Interaction Nets" (POPL 1990) and "Interaction Combinators"
    (Information and Computation 137(1), 1997): the three universal agents
    constructor (@CON@), duplicator (@DUP@), and eraser (@ERA@).
  * Ian Mackie, "The Geometry of Interaction Machine" (POPL 1995): single-token
    execution of interaction nets using a LIFO stack of binary port/copy tags.
  * Samson Abramsky, Esfandiar Haghverdi, and Philip J. Scott, "Geometry of
    Interaction and Linear Combinatory Algebras" (MSCS 2002).

Architecture and exact correspondence:
  1. Port-addressed DeltaNet graph and stack RAM: one unified
     @DeltaNetMem 3 (VMAlph m)@ matrix stores arbitrary-topology graph ports at
     columns @0 .. g-1@ (each column storing @[portRole, wire1, wire2]@) and
     the dynamic LIFO tag/copy stack at columns @g .. g+s-1@. Because graph and
     stack keys occupy disjoint one-hot basis columns, every stack push via
     'deltaWrite' provably preserves every graph cell and every lower stack
     frame by 'deltaReadWriteOther'.
  2. Analytical 6-layer 'LoopedTProgram' controller ('buildGoIControllerTP'):
     three causal 'PosPrev' positional attention heads align the fetched port
     role, stack pointer, and status registers with the top stack tag at bus
     slot 7, and three analytically compiled 2-ary 'TCatMLP2' lookup matrices
     ('wRoleTag', 'wSpCheck', 'wStatusAct') compute the exact ISA action code
     (halt/exit/stuck/push/pop1/pop2) with zero gradient descent. The
     program-independent 'goiDeltaBridge' latches the next registers and
     executes the gated rank-1 DeltaNet update.
  3. Machine-checked simulation: 'goiDeltaStepSimSound' and
     'goiDeltaRunSimSound' prove exact step-for-step simulation against the
     reference machine 'runGoIVM' for every graph size @g@, stack capacity @s@,
     well-formed graph, initial stack, and step budget @t :: Nat@. Concrete
     @CON@-only @BCI@ nets ('netI', 'netII', 'netB', 'netC', 'netBIII') match
     Lafont's 1-cell @I@, 5-cell @B@, 5-cell @C@, and 1-cell @App@ gadgets;
     'netDupEra' exercises @DUP@ multiplexing and @ERA@ absorption; 'netCycle'
     exercises a non-1D cyclic wiring graph.
  4. Compilation-cost discipline: the simulation proof abstracts opaque
     'GoIWeights' behind 'GoIWeightsSpec' and abstracts the controller behind
     'GoIControllerSpec', keeping -O2 memory well under 2 GiB.
-}

--------------------------------------------------------------------------------
-- 1. Canonical signed integers and ring laws
--------------------------------------------------------------------------------

{- | Canonical signed integers in normal form: @SP n@ stands for @+n@
(@SP Zero = 0@) and @SN n@ stands for @-(n + 1)@.
-}
data SInt
    = SP Nat
    | SN Nat

-- | Canonical integer zero (@0@).
zeroSInt :: SInt
zeroSInt = SP Zero

-- | Canonical integer one (@+1@).
oneSInt :: SInt
oneSInt = SP (Succ Zero)

-- | Add one to a canonical signed integer.
succSInt :: SInt -> SInt
succSInt (SP n) = SP (Succ n)
succSInt (SN Zero) = SP Zero
succSInt (SN (Succ n)) = SN n

-- | Subtract one from a canonical signed integer.
predSInt :: SInt -> SInt
predSInt (SP Zero) = SN Zero
predSInt (SP (Succ n)) = SP n
predSInt (SN n) = SN (Succ n)

-- | Exact additive inverse on canonical signed integers.
negSInt :: SInt -> SInt
negSInt (SP Zero) = SP Zero
negSInt (SP (Succ n)) = SN n
negSInt (SN n) = SP (Succ n)

-- | Add a non-negative Peano count to a signed integer.
addPosNat :: Nat -> SInt -> SInt
addPosNat Zero y = y
addPosNat (Succ a) y = succSInt (addPosNat a y)

-- | Subtract @a + 1@ from a signed integer.
addNegNat :: Nat -> SInt -> SInt
addNegNat Zero y = predSInt y
addNegNat (Succ a) y = predSInt (addNegNat a y)

-- | Exact addition on canonical signed integers.
addSInt :: SInt -> SInt -> SInt
addSInt (SP a) y = addPosNat a y
addSInt (SN a) y = addNegNat a y

-- | Exact subtraction @x - y = x + (-y)@ on canonical signed integers.
subSInt :: SInt -> SInt -> SInt
subSInt x y = addSInt x (negSInt y)

-- | Multiply @y@ by @Succ a@ by structural recursion on @a@.
mulPosSucc :: Nat -> SInt -> SInt
mulPosSucc Zero y = y
mulPosSucc (Succ a) y = addSInt y (mulPosSucc a y)

-- | Multiply @-(a + 1)@ by a signed integer.
mulNegNat :: Nat -> SInt -> SInt
mulNegNat Zero y = negSInt y
mulNegNat (Succ a) y = addSInt (negSInt y) (mulNegNat a y)

-- | Exact multiplication on canonical signed integers.
mulSInt :: SInt -> SInt -> SInt
mulSInt (SP Zero) _ = SP Zero
mulSInt (SP (Succ a)) y = mulPosSucc a y
mulSInt (SN a) y = mulNegNat a y

-- | Structural boolean equality on canonical signed integers.
eqSInt :: SInt -> SInt -> Bool
eqSInt (SP a) (SP b) = eqNat a b
eqSInt (SN a) (SN b) = eqNat a b
eqSInt (SP _) (SN _) = False
eqSInt (SN _) (SP _) = False

-- | Total conditional selection of a canonical signed integer.
ifBoolSInt :: Bool -> SInt -> SInt -> SInt
ifBoolSInt True a _ = a
ifBoolSInt False _ b = b

-- | 'succSInt' is a left inverse of 'predSInt'.
succPredSInt :: foreach (z :: SInt) -> succSInt (predSInt z) :~: z
succPredSInt (SP Zero) = Refl
succPredSInt (SP (Succ _)) = Refl
succPredSInt (SN _) = Refl

-- | 'predSInt' is a left inverse of 'succSInt'.
predSuccSInt :: foreach (z :: SInt) -> predSInt (succSInt z) :~: z
predSuccSInt (SP _) = Refl
predSuccSInt (SN Zero) = Refl
predSuccSInt (SN (Succ _)) = Refl

-- | Left additive identity of 'addSInt'.
addSIntZeroL :: foreach (y :: SInt) -> addSInt zeroSInt y :~: y
addSIntZeroL _ = Refl

-- | Helper: adding zero on the right of 'addPosNat'.
addPosNatZeroR :: foreach (a :: Nat) -> addPosNat a zeroSInt :~: SP a
addPosNatZeroR Zero = Refl
addPosNatZeroR (Succ a) =
    case addPosNatZeroR a of
        Refl -> Refl

-- | Helper: adding zero on the right of 'addNegNat'.
addNegNatZeroR :: foreach (a :: Nat) -> addNegNat a zeroSInt :~: SN a
addNegNatZeroR Zero = Refl
addNegNatZeroR (Succ a) =
    case addNegNatZeroR a of
        Refl -> Refl

-- | Right additive identity of 'addSInt'.
addSIntZeroR :: foreach (x :: SInt) -> addSInt x zeroSInt :~: x
addSIntZeroR (SP a) = addPosNatZeroR a
addSIntZeroR (SN a) = addNegNatZeroR a

-- | Helper: 'succSInt' commutes through 'addPosNat'.
addPosNatSuccR :: foreach (a :: Nat) -> foreach (y :: SInt) -> addPosNat a (succSInt y) :~: succSInt (addPosNat a y)
addPosNatSuccR Zero _ = Refl
addPosNatSuccR (Succ a) y = cong succSInt (addPosNatSuccR a y)

-- | Helper: 'succSInt' commutes through 'addNegNat'.
addNegNatSuccR :: foreach (a :: Nat) -> foreach (y :: SInt) -> addNegNat a (succSInt y) :~: succSInt (addNegNat a y)
addNegNatSuccR Zero y = trans (predSuccSInt y) (sym (succPredSInt y))
addNegNatSuccR (Succ a) y =
    trans
        (cong predSInt (addNegNatSuccR a y))
        (trans (predSuccSInt (addNegNat a y)) (sym (succPredSInt (addNegNat a y))))

-- | Adding @succSInt y@ equals taking 'succSInt' of the sum.
addSIntSuccR :: foreach (x :: SInt) -> foreach (y :: SInt) -> addSInt x (succSInt y) :~: succSInt (addSInt x y)
addSIntSuccR (SP a) y = addPosNatSuccR a y
addSIntSuccR (SN a) y = addNegNatSuccR a y

-- | Helper: 'predSInt' commutes through 'addPosNat'.
addPosNatPredR :: foreach (a :: Nat) -> foreach (y :: SInt) -> addPosNat a (predSInt y) :~: predSInt (addPosNat a y)
addPosNatPredR Zero _ = Refl
addPosNatPredR (Succ a) y =
    trans
        (cong succSInt (addPosNatPredR a y))
        (trans (succPredSInt (addPosNat a y)) (sym (predSuccSInt (addPosNat a y))))

-- | Helper: 'predSInt' commutes through 'addNegNat'.
addNegNatPredR :: foreach (a :: Nat) -> foreach (y :: SInt) -> addNegNat a (predSInt y) :~: predSInt (addNegNat a y)
addNegNatPredR Zero _ = Refl
addNegNatPredR (Succ a) y = cong predSInt (addNegNatPredR a y)

-- | Adding @predSInt y@ equals taking 'predSInt' of the sum.
addSIntPredR :: foreach (x :: SInt) -> foreach (y :: SInt) -> addSInt x (predSInt y) :~: predSInt (addSInt x y)
addSIntPredR (SP a) y = addPosNatPredR a y
addSIntPredR (SN a) y = addNegNatPredR a y

-- | Helper: commutativity on the 'SP' branch.
addPosNatComm :: foreach (a :: Nat) -> foreach (y :: SInt) -> addPosNat a y :~: addSInt y (SP a)
addPosNatComm Zero y = sym (addSIntZeroR y)
addPosNatComm (Succ a) y =
    trans
        (cong succSInt (addPosNatComm a y))
        (sym (addSIntSuccR y (SP a)))

-- | Helper: commutativity on the 'SN' branch.
addNegNatComm :: foreach (a :: Nat) -> foreach (y :: SInt) -> addNegNat a y :~: addSInt y (SN a)
addNegNatComm Zero y =
    trans
        (cong predSInt (sym (addSIntZeroR y)))
        (sym (addSIntPredR y zeroSInt))
addNegNatComm (Succ a) y =
    trans
        (cong predSInt (addNegNatComm a y))
        (sym (addSIntPredR y (SN a)))

-- | Commutativity of 'addSInt'.
addSIntComm :: foreach (x :: SInt) -> foreach (y :: SInt) -> addSInt x y :~: addSInt y x
addSIntComm (SP a) y = addPosNatComm a y
addSIntComm (SN a) y = addNegNatComm a y

-- | Helper: @addPosNat (Succ a) (addNegNat a y) :~: y@.
addPosNegCancel :: foreach (a :: Nat) -> foreach (y :: SInt) -> addPosNat (Succ a) (addNegNat a y) :~: y
addPosNegCancel Zero y = succPredSInt y
addPosNegCancel (Succ a) y =
    trans
        (cong succSInt (addPosNatPredR (Succ a) (addNegNat a y)))
        (trans (succPredSInt (addPosNat (Succ a) (addNegNat a y))) (addPosNegCancel a y))

-- | Helper: @addNegNat a (addPosNat (Succ a) y) :~: y@.
addNegPosCancel :: foreach (a :: Nat) -> foreach (y :: SInt) -> addNegNat a (addPosNat (Succ a) y) :~: y
addNegPosCancel Zero y = predSuccSInt y
addNegPosCancel (Succ a) y =
    trans
        (cong predSInt (addNegNatSuccR a (addPosNat (Succ a) y)))
        (trans (predSuccSInt (addNegNat a (addPosNat (Succ a) y))) (addNegPosCancel a y))

-- | Exact additive inverse cancellation: @x + (-x + y) = y@.
addSIntNegCancel :: foreach (x :: SInt) -> foreach (y :: SInt) -> addSInt x (addSInt (negSInt x) y) :~: y
addSIntNegCancel (SP Zero) _ = Refl
addSIntNegCancel (SP (Succ a)) y = addPosNegCancel a y
addSIntNegCancel (SN a) y = addNegPosCancel a y

-- | Core DeltaNet cancellation identity: @x + (y - x) = y@.
addSubCancel :: foreach (x :: SInt) -> foreach (y :: SInt) -> addSInt x (subSInt y x) :~: y
addSubCancel x y =
    trans
        (cong (addSInt x) (addSIntComm y (negSInt x)))
        (addSIntNegCancel x y)

-- | Subtracting a signed integer from itself yields zero.
subSIntSelf :: foreach (x :: SInt) -> subSInt x x :~: zeroSInt
subSIntSelf x =
    trans
        (cong (addSInt x) (sym (addSIntZeroR (negSInt x))))
        (addSIntNegCancel x zeroSInt)

-- | Left annihilation of 'mulSInt' by zero.
mulSIntZeroL :: foreach (y :: SInt) -> mulSInt zeroSInt y :~: zeroSInt
mulSIntZeroL _ = Refl

-- | Helper: right zero for 'mulPosSucc'.
mulPosSuccZeroR :: foreach (a :: Nat) -> mulPosSucc a zeroSInt :~: zeroSInt
mulPosSuccZeroR Zero = Refl
mulPosSuccZeroR (Succ a) = mulPosSuccZeroR a

-- | Helper: right zero for 'mulNegNat'.
mulNegNatZeroR :: foreach (a :: Nat) -> mulNegNat a zeroSInt :~: zeroSInt
mulNegNatZeroR Zero = Refl
mulNegNatZeroR (Succ a) = mulNegNatZeroR a

-- | Right annihilation of 'mulSInt' by zero.
mulSIntZeroR :: foreach (x :: SInt) -> mulSInt x zeroSInt :~: zeroSInt
mulSIntZeroR (SP Zero) = Refl
mulSIntZeroR (SP (Succ a)) = mulPosSuccZeroR a
mulSIntZeroR (SN a) = mulNegNatZeroR a

-- | Left multiplicative identity of 'mulSInt'.
mulSIntOneL :: foreach (y :: SInt) -> mulSInt oneSInt y :~: y
mulSIntOneL _ = Refl

-- | Helper: right one for 'mulPosSucc'.
mulPosSuccOneR :: foreach (a :: Nat) -> mulPosSucc a oneSInt :~: SP (Succ a)
mulPosSuccOneR Zero = Refl
mulPosSuccOneR (Succ a) =
    case mulPosSuccOneR a of
        Refl -> Refl

-- | Helper: right one for 'mulNegNat'.
mulNegNatOneR :: foreach (a :: Nat) -> mulNegNat a oneSInt :~: SN a
mulNegNatOneR Zero = Refl
mulNegNatOneR (Succ a) =
    case mulNegNatOneR a of
        Refl -> Refl

-- | Right multiplicative identity of 'mulSInt'.
mulSIntOneR :: foreach (x :: SInt) -> mulSInt x oneSInt :~: x
mulSIntOneR (SP Zero) = Refl
mulSIntOneR (SP (Succ a)) = mulPosSuccOneR a
mulSIntOneR (SN a) = mulNegNatOneR a

--------------------------------------------------------------------------------
-- 2. Bounded index arithmetic and Fin/SInt conversions
--------------------------------------------------------------------------------

-- | Local structural conversion from @Fin k@ to Peano 'Nat' (keeps same-module type reduction self-contained at -O0).
finToNatVM :: forall {k :: Nat}. Fin k -> Nat
finToNatVM FZ = Zero
finToNatVM (FS i) = Succ (finToNatVM i)

-- | 'finToNatVM' agrees identically with 'Data.Fin.Dependent.finToNat'.
finToNatVMEq :: forall {k :: Nat}. foreach (i :: Fin k) -> finToNatVM i :~: finToNat i
finToNatVMEq FZ = Refl
finToNatVMEq (FS j) = cong Succ (finToNatVMEq j)

-- | Embed a bounded index @Fin k@ as a non-negative canonical signed integer.
finToSInt :: forall {k :: Nat}. Fin k -> SInt
finToSInt i = SP (finToNatVM i)

-- | Clamp a Peano natural into @Fin (Succ m)@ (saturating at @FZ@ on overflow).
natToFinClamped :: forall {m :: Nat}. SNat m -> Nat -> Fin (Succ m)
natToFinClamped SZ Zero = FZ
natToFinClamped SZ (Succ _) = FZ
natToFinClamped (SS _) Zero = FZ
natToFinClamped (SS m') (Succ n') = FS (natToFinClamped m' n')

-- | Decode a canonical signed integer into @Fin (Succ m)@.
sIntToFin :: forall {m :: Nat}. SNat m -> SInt -> Fin (Succ m)
sIntToFin sm (SP n) = natToFinClamped sm n
sIntToFin _ (SN _) = FZ

-- | Exact round-trip of 'natToFinClamped' on 'finToNat'.
natToFinClampedRoundTrip ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (i :: Fin (Succ m)) ->
    natToFinClamped sm (finToNatVM i) :~: i
natToFinClampedRoundTrip SZ FZ = Refl
natToFinClampedRoundTrip (SS _) FZ = Refl
natToFinClampedRoundTrip SZ (FS z) = case z of {}
natToFinClampedRoundTrip (SS m') (FS j) = cong FS (natToFinClampedRoundTrip m' j)

-- | Exact round-trip of 'sIntToFin' on 'finToSInt'.
sIntToFinRoundTrip ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (i :: Fin (Succ m)) ->
    sIntToFin sm (finToSInt i) :~: i
sIntToFinRoundTrip sm i = natToFinClampedRoundTrip sm i

-- | For @n <= m@, converting via 'natToFinClamped' preserves the Peano value @n@.
finToNatClampedLE ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (n :: Nat) ->
    LE n m ->
    finToNatVM (natToFinClamped sm n) :~: n
finToNatClampedLE SZ Zero _ = Refl
finToNatClampedLE (SS _) Zero _ = Refl
finToNatClampedLE SZ (Succ _) le = case le of {}
finToNatClampedLE (SS m') (Succ n') (LESucc le') = cong Succ (finToNatClampedLE m' n' le')

-- | Symmetry of 'eqFin'.
eqFinSym ::
    forall {n :: Nat}.
    foreach (a :: Fin n) ->
    foreach (b :: Fin n) ->
    eqFin a b :~: eqFin b a
eqFinSym FZ FZ = Refl
eqFinSym FZ (FS _) = Refl
eqFinSym (FS _) FZ = Refl
eqFinSym (FS a') (FS b') = eqFinSym a' b'

-- | Boolean index equality 'eqFin' coincides with 'eqNat' on 'finToNat'.
eqFinEqNat ::
    forall {n :: Nat}.
    foreach (a :: Fin n) ->
    foreach (b :: Fin n) ->
    eqFin a b :~: eqNat (finToNatVM a) (finToNatVM b)
eqFinEqNat FZ FZ = Refl
eqFinEqNat FZ (FS _) = Refl
eqFinEqNat (FS _) FZ = Refl
eqFinEqNat (FS a') (FS b') = eqFinEqNat a' b'

-- | Every bounded index @i :: Fin n@ satisfies @Succ (finToNat i) <= n@.
finToNatLT ::
    forall {n :: Nat}.
    foreach (i :: Fin n) ->
    LTNat (finToNatVM i) n
finToNatLT FZ = LESucc LEZero
finToNatLT (FS j) = LESucc (finToNatLT j)

-- | Largest bounded index @m@ inside @Fin (Succ m)@.
maxFinVM :: forall {k :: Nat}. SNat k -> Fin (Succ k)
maxFinVM SZ = FZ
maxFinVM (SS m) = FS (maxFinVM m)

-- | Any index strictly below @k@ is unequal to @maxFinVM sk@.
neMaxFromLT ::
    forall {k :: Nat}.
    foreach (sk :: SNat k) ->
    foreach (x :: Fin (Succ k)) ->
    LTNat (finToNatVM x) k ->
    eqFin x (maxFinVM sk) :~: False
neMaxFromLT SZ FZ lt = case lt of {}
neMaxFromLT SZ (FS z) _ = case z of {}
neMaxFromLT (SS _) FZ _ = Refl
neMaxFromLT (SS k') (FS x') (LESucc lt') = neMaxFromLT k' x' lt'

-- | Cancel a common left addend under 'ltNat'.
ltNatPlusL ::
    foreach (g :: Nat) ->
    foreach (a :: Nat) ->
    foreach (b :: Nat) ->
    ltNat (plus g a) (plus g b) :~: ltNat a b
ltNatPlusL Zero _ _ = Refl
ltNatPlusL (Succ g') a b = ltNatPlusL g' a b

-- | Irreflexivity of 'ltNat'.
ltNatRefl :: foreach (n :: Nat) -> ltNat n n :~: False
ltNatRefl Zero = Refl
ltNatRefl (Succ n') = ltNatRefl n'

-- | Convert inductive @LTNat a b@ evidence to @ltNat a b :~: True@.
ltNatFromLE ::
    foreach (a :: Nat) ->
    foreach (b :: Nat) ->
    LTNat a b ->
    ltNat a b :~: True
ltNatFromLE Zero (Succ _) _ = Refl
ltNatFromLE (Succ a') (Succ b') (LESucc lt') = ltNatFromLE a' b' lt'

-- | Convert @ltNat a b :~: True@ back to inductive @LTNat a b@.
leFromLtNatTrue ::
    foreach (a :: Nat) ->
    foreach (b :: Nat) ->
    ltNat a b :~: True ->
    LTNat a b
leFromLtNatTrue _ Zero eq = case eq of {}
leFromLtNatTrue Zero (Succ _) _ = LESucc LEZero
leFromLtNatTrue (Succ a') (Succ b') eq = LESucc (leFromLtNatTrue a' b' eq)

-- | Left monotonicity of 'LE' under 'plus': @a <= plus a b@.
lePlusL :: foreach (a :: Nat) -> foreach (b :: Nat) -> LE a (plus a b)
lePlusL Zero _ = LEZero
lePlusL (Succ a') b = LESucc (lePlusL a' b)

-- | Right monotonicity of 'LE' under 'plus': @b <= plus a b@.
lePlusR :: foreach (a :: Nat) -> foreach (b :: Nat) -> LE b (plus a b)
lePlusR Zero b = leRefl b
lePlusR (Succ a') b = leSuccR (lePlusR a' b)

-- | Monotonicity of 'plus' in the right operand.
lePlusMonoR ::
    foreach (g :: Nat) ->
    foreach (a :: Nat) ->
    foreach (b :: Nat) ->
    LE a b ->
    LE (plus g a) (plus g b)
lePlusMonoR Zero _ _ le = le
lePlusMonoR (Succ g') a b le = LESucc (lePlusMonoR g' a b le)

-- | Clamped predecessor on @Fin (Succ m)@ (saturates at @FZ@).
predFin :: forall {m :: Nat}. Fin (Succ m) -> Fin (Succ m)
predFin FZ = FZ
predFin (FS j) = weakenFin j

-- | Helper: clamped successor of @FZ@ in @Fin (Succ m)@.
succFinStep :: forall {m :: Nat}. SNat m -> Fin (Succ m)
succFinStep SZ = FZ
succFinStep (SS _) = FS FZ

-- | Clamped successor on @Fin (Succ m)@ (saturates at @maxFin sm@).
succFin :: forall {m :: Nat}. SNat m -> Fin (Succ m) -> Fin (Succ m)
succFin sm FZ = succFinStep sm
succFin SZ (FS z) = case z of {}
succFin (SS m') (FS j) = FS (succFin m' j)

-- | 'succFin' advances every weakened index @weakenFin j@ to @FS j@.
succFinWeaken ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (j :: Fin m) ->
    succFin sm (weakenFin j) :~: FS j
succFinWeaken SZ j = case j of {}
succFinWeaken (SS _) FZ = Refl
succFinWeaken (SS m') (FS j') = cong FS (succFinWeaken m' j')

-- | Helper: @predFin (natToFinClamped sm (Succ n)) :~: natToFinClamped sm n@ when @Succ n <= m@.
predFinSuccClamped ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (n :: Nat) ->
    LE (Succ n) m ->
    predFin (natToFinClamped sm (Succ n)) :~: natToFinClamped sm n
predFinSuccClamped SZ _ le = case le of {}
predFinSuccClamped (SS m') Zero _ =
    case m' of
        SZ -> Refl
        SS _ -> Refl
predFinSuccClamped (SS m') (Succ n') (LESucc le') =
    case m' of
        SZ -> case le' of {}
        SS m'' -> cong FS (predFinSuccClamped (SS m'') n' le')

-- | Helper: @succFin sm (natToFinClamped sm n) :~: natToFinClamped sm (Succ n)@ when @Succ n <= m@.
succFinClamped ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (n :: Nat) ->
    LE (Succ n) m ->
    succFin sm (natToFinClamped sm n) :~: natToFinClamped sm (Succ n)
succFinClamped SZ _ le = case le of {}
succFinClamped (SS m') Zero _ =
    case m' of
        SZ -> Refl
        SS _ -> Refl
succFinClamped (SS m') (Succ n') (LESucc le') =
    cong FS (succFinClamped m' n' le')

--------------------------------------------------------------------------------
-- 3. Orthogonal-key DeltaNet recurrent fast-weight RAM
--------------------------------------------------------------------------------

{- | Recurrent DeltaNet fast-weight state matrix @S in Z^{dv x dk}@ stored in
row-major order (@dv@ rows of length @dk@).
-}
type DeltaNetMem (dv :: Nat) (dk :: Nat) = Vec (Vec SInt dk) dv

-- | One-hot orthogonal basis key vector @e_a in {0, 1}^{dk}@.
oneHotKey :: forall {dk :: Nat}. SNat dk -> Fin dk -> Vec SInt dk
oneHotKey SZ i = case i of {}
oneHotKey (SS m) FZ = VCons (SP (Succ Zero)) (sreplicate m (SP Zero))
oneHotKey (SS m) (FS j) = VCons (SP Zero) (oneHotKey m j)

-- | Exact inner product of two signed-integer vectors.
dotSInt :: forall {dk :: Nat}. Vec SInt dk -> Vec SInt dk -> SInt
dotSInt VNil VNil = SP Zero
dotSInt (VCons a as) (VCons b bs) = addSInt (mulSInt a b) (dotSInt as bs)

-- | Exact matrix-vector retrieval @S k@ (each row dotted with @k@).
matVecSInt :: forall {dv :: Nat} {dk :: Nat}. DeltaNetMem dv dk -> Vec SInt dk -> Vec SInt dv
matVecSInt VNil _ = VNil
matVecSInt (VCons row rows) k = VCons (dotSInt k row) (matVecSInt rows k)

-- | Pointwise difference @v - u@ of two value vectors.
vecSubSInt :: forall {dv :: Nat}. Vec SInt dv -> Vec SInt dv -> Vec SInt dv
vecSubSInt VNil VNil = VNil
vecSubSInt (VCons x xs) (VCons y ys) = VCons (subSInt x y) (vecSubSInt xs ys)

-- | Scale a key vector by one residual coordinate @d_r@ (@k_c * d_r@).
scaleKeyRow :: forall {dk :: Nat}. SInt -> Vec SInt dk -> Vec SInt dk
scaleKeyRow _ VNil = VNil
scaleKeyRow d (VCons kc ks) = VCons (mulSInt kc d) (scaleKeyRow d ks)

-- | Exact rank-1 outer product @d k^T@ in @Z^{dv x dk}@.
outerProdSInt :: forall {dv :: Nat} {dk :: Nat}. Vec SInt dv -> Vec SInt dk -> DeltaNetMem dv dk
outerProdSInt VNil _ = VNil
outerProdSInt (VCons d ds) k = VCons (scaleKeyRow d k) (outerProdSInt ds k)

-- | Pointwise addition of two signed-integer vectors.
vecAddSInt :: forall {n :: Nat}. Vec SInt n -> Vec SInt n -> Vec SInt n
vecAddSInt VNil VNil = VNil
vecAddSInt (VCons x xs) (VCons y ys) = VCons (addSInt x y) (vecAddSInt xs ys)

-- | Pointwise matrix addition @A + B@ on 'DeltaNetMem'.
matAddSInt :: forall {dv :: Nat} {dk :: Nat}. DeltaNetMem dv dk -> DeltaNetMem dv dk -> DeltaNetMem dv dk
matAddSInt VNil VNil = VNil
matAddSInt (VCons r1 rs1) (VCons r2 rs2) = VCons (vecAddSInt r1 r2) (matAddSInt rs1 rs2)

-- | Scale a vector by a scalar gate @beta@.
vecScaleSInt :: forall {n :: Nat}. SInt -> Vec SInt n -> Vec SInt n
vecScaleSInt _ VNil = VNil
vecScaleSInt beta (VCons x xs) = VCons (mulSInt beta x) (vecScaleSInt beta xs)

-- | Scale every entry of a 'DeltaNetMem' matrix by a scalar gate @beta@.
matScaleSInt :: forall {dv :: Nat} {dk :: Nat}. SInt -> DeltaNetMem dv dk -> DeltaNetMem dv dk
matScaleSInt _ VNil = VNil
matScaleSInt beta (VCons r rs) = VCons (vecScaleSInt beta r) (matScaleSInt beta rs)

-- | Exact DeltaNet rank-1 fast-weight update rule: @S' = S + (v - S k) k^T@.
deltaUpdate ::
    forall {dv :: Nat} {dk :: Nat}.
    DeltaNetMem dv dk ->
    Vec SInt dk ->
    Vec SInt dv ->
    DeltaNetMem dv dk
deltaUpdate s k v = matAddSInt s (outerProdSInt (vecSubSInt v (matVecSInt s k)) k)

-- | Gated DeltaNet fast-weight update (@alpha = 1@): @S' = S + beta * (v - S k) k^T@.
deltaGatedUpdate ::
    forall {dv :: Nat} {dk :: Nat}.
    SInt ->
    DeltaNetMem dv dk ->
    Vec SInt dk ->
    Vec SInt dv ->
    DeltaNetMem dv dk
deltaGatedUpdate beta s k v =
    matAddSInt s (matScaleSInt beta (outerProdSInt (vecSubSInt v (matVecSInt s k)) k))

-- | \$O(1)$ addressable read from 'DeltaNetMem' at address @a@ via linear retrieval @S e_a@.
deltaRead ::
    forall {dv :: Nat} {dk :: Nat}.
    SNat dk ->
    DeltaNetMem dv dk ->
    Fin dk ->
    Vec SInt dv
deltaRead sdk s a = matVecSInt s (oneHotKey sdk a)

-- | \$O(1)$ addressable write to 'DeltaNetMem' at address @a@ via rank-1 DeltaNet update.
deltaWrite ::
    forall {dv :: Nat} {dk :: Nat}.
    SNat dk ->
    DeltaNetMem dv dk ->
    Fin dk ->
    Vec SInt dv ->
    DeltaNetMem dv dk
deltaWrite sdk s a v = deltaUpdate s (oneHotKey sdk a) v

-- | Gated addressable write to 'DeltaNetMem' at address @a@ with write gate @beta@.
deltaGatedWrite ::
    forall {dv :: Nat} {dk :: Nat}.
    SInt ->
    SNat dk ->
    DeltaNetMem dv dk ->
    Fin dk ->
    Vec SInt dv ->
    DeltaNetMem dv dk
deltaGatedWrite beta sdk s a v = deltaGatedUpdate beta s (oneHotKey sdk a) v

-- | Zero-initialized 'DeltaNetMem' state matrix.
deltaInitZero :: forall {dv :: Nat} {dk :: Nat}. SNat dv -> SNat dk -> DeltaNetMem dv dk
deltaInitZero SZ _ = VNil
deltaInitZero (SS m) sdk = VCons (sreplicate sdk (SP Zero)) (deltaInitZero m sdk)

-- | Row @r@ of 'deltaInitZero' is the all-zero key-length vector.
sseqAtDeltaInitZero ::
    forall {dv :: Nat} {dk :: Nat}.
    foreach (sdv :: SNat dv) ->
    foreach (sdk :: SNat dk) ->
    foreach (r :: Fin dv) ->
    sseqAt (deltaInitZero sdv sdk) r :~: sreplicate sdk zeroSInt
sseqAtDeltaInitZero SZ _ r = case r of {}
sseqAtDeltaInitZero (SS _) _ FZ = Refl
sseqAtDeltaInitZero (SS m) sdk (FS r') = sseqAtDeltaInitZero m sdk r'

-- | Coordinate @j@ of @oneHotKey sdk a@ is @1@ when @j = a@ and @0@ otherwise.
sseqAtOneHotKey ::
    forall {dk :: Nat}.
    foreach (sdk :: SNat dk) ->
    foreach (a :: Fin dk) ->
    foreach (j :: Fin dk) ->
    sseqAt (oneHotKey sdk a) j :~: ifBoolSInt (eqFin j a) oneSInt zeroSInt
sseqAtOneHotKey SZ a _ = case a of {}
sseqAtOneHotKey (SS _) FZ FZ = Refl
sseqAtOneHotKey (SS m) FZ (FS j') = sseqAtReplicate m zeroSInt j'
sseqAtOneHotKey (SS _) (FS _) FZ = Refl
sseqAtOneHotKey (SS m) (FS a') (FS j') = sseqAtOneHotKey m a' j'

-- | Helper: inner product with an all-zero vector vanishes.
dotZeroLeft ::
    forall {dk :: Nat}.
    foreach (sdk :: SNat dk) ->
    foreach (u :: Vec SInt dk) ->
    dotSInt (sreplicate sdk zeroSInt) u :~: zeroSInt
dotZeroLeft SZ VNil = Refl
dotZeroLeft (SS m) (VCons _ us) = dotZeroLeft m us

-- | Dotting @oneHotKey sdk a@ with any vector @u@ extracts entry @u[a]@.
dotWithOneHot ::
    forall {dk :: Nat}.
    foreach (sdk :: SNat dk) ->
    foreach (a :: Fin dk) ->
    foreach (u :: Vec SInt dk) ->
    dotSInt (oneHotKey sdk a) u :~: sseqAt u a
dotWithOneHot SZ a VNil = case a of {}
dotWithOneHot (SS m) FZ (VCons x xs) =
    case dotZeroLeft m xs of
        Refl -> addSIntZeroR x
dotWithOneHot (SS m) (FS j) (VCons _ xs) = dotWithOneHot m j xs

-- | Exact basis orthogonality: @e_a . e_b = if eqFin a b then 1 else 0@.
dotOneHot ::
    forall {dk :: Nat}.
    foreach (sdk :: SNat dk) ->
    foreach (a :: Fin dk) ->
    foreach (b :: Fin dk) ->
    dotSInt (oneHotKey sdk a) (oneHotKey sdk b) :~: ifBoolSInt (eqFin a b) oneSInt zeroSInt
dotOneHot sdk a b =
    trans
        (dotWithOneHot sdk a (oneHotKey sdk b))
        (sseqAtOneHotKey sdk b a)

-- | Entry @r@ of @matVecSInt s k@ equals @dotSInt k (sseqAt s r)@.
sseqAtMatVec ::
    forall {dv :: Nat} {dk :: Nat}.
    foreach (s :: DeltaNetMem dv dk) ->
    foreach (k :: Vec SInt dk) ->
    foreach (r :: Fin dv) ->
    sseqAt (matVecSInt s k) r :~: dotSInt k (sseqAt s r)
sseqAtMatVec VNil _ r = case r of {}
sseqAtMatVec (VCons _ _) _ FZ = Refl
sseqAtMatVec (VCons _ rows) k (FS r') = sseqAtMatVec rows k r'

-- | Helper: entry @r@ of @vecSubSInt v u@ equals @subSInt (sseqAt v r) (sseqAt u r)@.
sseqAtVecSub ::
    forall {dv :: Nat}.
    foreach (v :: Vec SInt dv) ->
    foreach (u :: Vec SInt dv) ->
    foreach (r :: Fin dv) ->
    sseqAt (vecSubSInt v u) r :~: subSInt (sseqAt v r) (sseqAt u r)
sseqAtVecSub VNil VNil r = case r of {}
sseqAtVecSub (VCons _ _) (VCons _ _) FZ = Refl
sseqAtVecSub (VCons _ vs) (VCons _ us) (FS r') = sseqAtVecSub vs us r'

-- | Helper: entry @c@ of @scaleKeyRow d k@ equals @mulSInt (sseqAt k c) d@.
sseqAtScaleKeyRow ::
    forall {dk :: Nat}.
    foreach (d :: SInt) ->
    foreach (k :: Vec SInt dk) ->
    foreach (c :: Fin dk) ->
    sseqAt (scaleKeyRow d k) c :~: mulSInt (sseqAt k c) d
sseqAtScaleKeyRow _ VNil c = case c of {}
sseqAtScaleKeyRow _ (VCons _ _) FZ = Refl
sseqAtScaleKeyRow d (VCons _ ks) (FS c') = sseqAtScaleKeyRow d ks c'

-- | Helper: row @r@ of @outerProdSInt d k@ equals @scaleKeyRow (sseqAt d r) k@.
sseqAtOuterProd ::
    forall {dv :: Nat} {dk :: Nat}.
    foreach (d :: Vec SInt dv) ->
    foreach (k :: Vec SInt dk) ->
    foreach (r :: Fin dv) ->
    sseqAt (outerProdSInt d k) r :~: scaleKeyRow (sseqAt d r) k
sseqAtOuterProd VNil _ r = case r of {}
sseqAtOuterProd (VCons _ _) _ FZ = Refl
sseqAtOuterProd (VCons _ ds) k (FS r') = sseqAtOuterProd ds k r'

-- | Helper: entry @c@ of @vecAddSInt u w@ equals @addSInt (sseqAt u c) (sseqAt w c)@.
sseqAtVecAdd ::
    forall {n :: Nat}.
    foreach (u :: Vec SInt n) ->
    foreach (w :: Vec SInt n) ->
    foreach (c :: Fin n) ->
    sseqAt (vecAddSInt u w) c :~: addSInt (sseqAt u c) (sseqAt w c)
sseqAtVecAdd VNil VNil c = case c of {}
sseqAtVecAdd (VCons _ _) (VCons _ _) FZ = Refl
sseqAtVecAdd (VCons _ us) (VCons _ ws) (FS c') = sseqAtVecAdd us ws c'

-- | Helper: row @r@ of @matAddSInt a b@ equals @vecAddSInt (sseqAt a r) (sseqAt b r)@.
sseqAtMatAdd ::
    forall {dv :: Nat} {dk :: Nat}.
    foreach (a :: DeltaNetMem dv dk) ->
    foreach (b :: DeltaNetMem dv dk) ->
    foreach (r :: Fin dv) ->
    sseqAt (matAddSInt a b) r :~: vecAddSInt (sseqAt a r) (sseqAt b r)
sseqAtMatAdd VNil VNil r = case r of {}
sseqAtMatAdd (VCons _ _) (VCons _ _) FZ = Refl
sseqAtMatAdd (VCons _ as) (VCons _ bs) (FS r') = sseqAtMatAdd as bs r'

-- | Entry @(r, c)@ of @deltaUpdate s k v@ in closed form.
sseqAtDeltaUpdate ::
    forall {dv :: Nat} {dk :: Nat}.
    foreach (s :: DeltaNetMem dv dk) ->
    foreach (k :: Vec SInt dk) ->
    foreach (v :: Vec SInt dv) ->
    foreach (r :: Fin dv) ->
    foreach (c :: Fin dk) ->
    sseqAt (sseqAt (deltaUpdate s k v) r) c
        :~: addSInt
                (sseqAt (sseqAt s r) c)
                (mulSInt (sseqAt k c) (subSInt (sseqAt v r) (dotSInt k (sseqAt s r))))
sseqAtDeltaUpdate s k v r c =
    case sseqAtMatAdd s (outerProdSInt (vecSubSInt v (matVecSInt s k)) k) r of
        Refl ->
            case sseqAtVecAdd (sseqAt s r) (sseqAt (outerProdSInt (vecSubSInt v (matVecSInt s k)) k) r) c of
                Refl ->
                    case sseqAtOuterProd (vecSubSInt v (matVecSInt s k)) k r of
                        Refl ->
                            case sseqAtScaleKeyRow (sseqAt (vecSubSInt v (matVecSInt s k)) r) k c of
                                Refl ->
                                    case sseqAtVecSub v (matVecSInt s k) r of
                                        Refl ->
                                            case sseqAtMatVec s k r of
                                                Refl -> Refl

-- | RAM Axiom 1 (Read-After-Write Same Address): @deltaRead sdk (deltaWrite sdk s a v) a :~: v@.
deltaReadWriteSame ::
    forall {dv :: Nat} {dk :: Nat}.
    foreach (sdv :: SNat dv) ->
    foreach (sdk :: SNat dk) ->
    foreach (s :: DeltaNetMem dv dk) ->
    foreach (a :: Fin dk) ->
    foreach (v :: Vec SInt dv) ->
    deltaRead sdk (deltaWrite sdk s a v) a :~: v
deltaReadWriteSame sdv sdk s a v =
    sseqExt
        sdv
        (deltaRead sdk (deltaWrite sdk s a v) a)
        v
        ( \r ->
            trans
                (sseqAtMatVec (deltaWrite sdk s a v) (oneHotKey sdk a) r)
                ( trans
                    (dotWithOneHot sdk a (sseqAt (deltaWrite sdk s a v) r))
                    ( trans
                        (sseqAtDeltaUpdate s (oneHotKey sdk a) v r a)
                        ( case sseqAtOneHotKey sdk a a of
                            Refl ->
                                case eqFinRefl a of
                                    Refl ->
                                        case dotWithOneHot sdk a (sseqAt s r) of
                                            Refl -> addSubCancel (sseqAt (sseqAt s r) a) (sseqAt v r)
                        )
                    )
                )
        )

-- | RAM Axiom 2 (Read-After-Write Other Address): writing @a@ preserves column @b /= a@.
deltaReadWriteOther ::
    forall {dv :: Nat} {dk :: Nat}.
    foreach (sdv :: SNat dv) ->
    foreach (sdk :: SNat dk) ->
    foreach (s :: DeltaNetMem dv dk) ->
    foreach (a :: Fin dk) ->
    foreach (b :: Fin dk) ->
    eqFin a b :~: False ->
    foreach (v :: Vec SInt dv) ->
    deltaRead sdk (deltaWrite sdk s a v) b :~: deltaRead sdk s b
deltaReadWriteOther sdv sdk s a b neAB v =
    sseqExt
        sdv
        (deltaRead sdk (deltaWrite sdk s a v) b)
        (deltaRead sdk s b)
        ( \r ->
            trans
                (sseqAtMatVec (deltaWrite sdk s a v) (oneHotKey sdk b) r)
                ( trans
                    (dotWithOneHot sdk b (sseqAt (deltaWrite sdk s a v) r))
                    ( trans
                        (sseqAtDeltaUpdate s (oneHotKey sdk a) v r b)
                        ( case sseqAtOneHotKey sdk a b of
                            Refl ->
                                case eqFinSym b a of
                                    Refl ->
                                        case neAB of
                                            Refl ->
                                                trans
                                                    (addSIntZeroR (sseqAt (sseqAt s r) b))
                                                    ( sym
                                                        ( trans
                                                            (sseqAtMatVec s (oneHotKey sdk b) r)
                                                            (dotWithOneHot sdk b (sseqAt s r))
                                                        )
                                                    )
                        )
                    )
                )
        )

-- | Helper: adding a zero-scaled vector leaves the left vector unchanged.
vecAddScaleZero ::
    forall {n :: Nat}.
    foreach (u :: Vec SInt n) ->
    foreach (w :: Vec SInt n) ->
    vecAddSInt u (vecScaleSInt zeroSInt w) :~: u
vecAddScaleZero VNil VNil = Refl
vecAddScaleZero (VCons x xs) (VCons _ ws) =
    cong2 VCons (addSIntZeroR x) (vecAddScaleZero xs ws)

-- | Helper: adding a zero-scaled matrix leaves the left matrix unchanged.
matAddScaleZero ::
    forall {dv :: Nat} {dk :: Nat}.
    foreach (a :: DeltaNetMem dv dk) ->
    foreach (b :: DeltaNetMem dv dk) ->
    matAddSInt a (matScaleSInt zeroSInt b) :~: a
matAddScaleZero VNil VNil = Refl
matAddScaleZero (VCons r1 rs1) (VCons r2 rs2) =
    cong2 VCons (vecAddScaleZero r1 r2) (matAddScaleZero rs1 rs2)

-- | Gated DeltaNet update with gate @beta = 0@ preserves the fast-weight matrix identically.
deltaGatedUpdateZero ::
    forall {dv :: Nat} {dk :: Nat}.
    foreach (s :: DeltaNetMem dv dk) ->
    foreach (k :: Vec SInt dk) ->
    foreach (v :: Vec SInt dv) ->
    deltaGatedUpdate zeroSInt s k v :~: s
deltaGatedUpdateZero s k v =
    matAddScaleZero s (outerProdSInt (vecSubSInt v (matVecSInt s k)) k)

-- | Helper: scaling a vector by @oneSInt@ is the identity.
vecScaleOne :: forall {n :: Nat}. foreach (u :: Vec SInt n) -> vecScaleSInt oneSInt u :~: u
vecScaleOne VNil = Refl
vecScaleOne (VCons x xs) = cong (VCons x) (vecScaleOne xs)

-- | Helper: scaling a matrix by @oneSInt@ is the identity.
matScaleOne :: forall {dv :: Nat} {dk :: Nat}. foreach (a :: DeltaNetMem dv dk) -> matScaleSInt oneSInt a :~: a
matScaleOne VNil = Refl
matScaleOne (VCons r rs) = cong2 VCons (vecScaleOne r) (matScaleOne rs)

-- | Gated DeltaNet update with gate @beta = 1@ equals the exact rank-1 'deltaUpdate'.
deltaGatedUpdateOne ::
    forall {dv :: Nat} {dk :: Nat}.
    foreach (s :: DeltaNetMem dv dk) ->
    foreach (k :: Vec SInt dk) ->
    foreach (v :: Vec SInt dv) ->
    deltaGatedUpdate oneSInt s k v :~: deltaUpdate s k v
deltaGatedUpdateOne s k v =
    cong (matAddSInt s) (matScaleOne (outerProdSInt (vecSubSInt v (matVecSInt s k)) k))

-- | Writing the currently stored column @deltaRead sdk s a@ back to address @a@ is an exact matrix fixed point.
deltaWriteSelf ::
    forall {dv :: Nat} {dk :: Nat}.
    foreach (sdv :: SNat dv) ->
    foreach (sdk :: SNat dk) ->
    foreach (s :: DeltaNetMem dv dk) ->
    foreach (a :: Fin dk) ->
    deltaWrite sdk s a (deltaRead sdk s a) :~: s
deltaWriteSelf sdv sdk s a =
    sseqExt
        sdv
        (deltaWrite sdk s a (deltaRead sdk s a))
        s
        ( \r ->
            sseqExt
                sdk
                (sseqAt (deltaWrite sdk s a (deltaRead sdk s a)) r)
                (sseqAt s r)
                ( \c ->
                    trans
                        (sseqAtDeltaUpdate s (oneHotKey sdk a) (deltaRead sdk s a) r c)
                        ( case sseqAtMatVec s (oneHotKey sdk a) r of
                            Refl ->
                                case subSIntSelf (dotSInt (oneHotKey sdk a) (sseqAt s r)) of
                                    Refl ->
                                        case mulSIntZeroR (sseqAt (oneHotKey sdk a) c) of
                                            Refl -> addSIntZeroR (sseqAt (sseqAt s r) c)
                        )
                )
        )

-- | Reading any address from a zero-initialized 'DeltaNetMem' returns the zero vector.
deltaReadInitZero ::
    forall {dv :: Nat} {dk :: Nat}.
    foreach (sdv :: SNat dv) ->
    foreach (sdk :: SNat dk) ->
    foreach (a :: Fin dk) ->
    deltaRead sdk (deltaInitZero sdv sdk) a :~: sreplicate sdv zeroSInt
deltaReadInitZero sdv sdk a =
    sseqExt
        sdv
        (deltaRead sdk (deltaInitZero sdv sdk) a)
        (sreplicate sdv zeroSInt)
        ( \r ->
            trans
                (sseqAtMatVec (deltaInitZero sdv sdk) (oneHotKey sdk a) r)
                ( trans
                    (dotWithOneHot sdk a (sseqAt (deltaInitZero sdv sdk) r))
                    ( case sseqAtDeltaInitZero sdv sdk r of
                        Refl ->
                            trans
                                (sseqAtReplicate sdk zeroSInt a)
                                (sym (sseqAtReplicate sdv zeroSInt r))
                    )
                )
        )

--------------------------------------------------------------------------------
-- 4. Hybrid Looped Transformer + DeltaNet fast-weight architecture
--------------------------------------------------------------------------------

{- | Constant-size state of a hybrid Looped Transformer + DeltaNet machine:
a fixed-length categorical register bus paired with a recurrent fast-weight
memory matrix @S in Z^{dv x dk}@.
-}
data DeltaState (k :: Nat) (nReg :: Nat) (dv :: Nat) (dk :: Nat)
    = MkDeltaState (SSeq nReg (Fin k)) (DeltaNetMem dv dk)

-- | Extract the register bus from a 'DeltaState'.
deltaStateRegs ::
    forall {k :: Nat} {nReg :: Nat} {dv :: Nat} {dk :: Nat}.
    DeltaState k nReg dv dk ->
    SSeq nReg (Fin k)
deltaStateRegs (MkDeltaState regs _) = regs

-- | Extract the DeltaNet fast-weight matrix from a 'DeltaState'.
deltaStateMem ::
    forall {k :: Nat} {nReg :: Nat} {dv :: Nat} {dk :: Nat}.
    DeltaState k nReg dv dk ->
    DeltaNetMem dv dk
deltaStateMem (MkDeltaState _ mem) = mem

{- | Architecture-level read/write projection bridge connecting a fixed
register bus @SSeq nReg (Fin k)@ to a 'DeltaNetMem' fast-weight matrix.
-}
data DeltaBridge (k :: Nat) (nReg :: Nat) (dv :: Nat) (dk :: Nat)
    = MkDeltaBridge
        (SSeq nReg (Fin k) -> DeltaNetMem dv dk -> SSeq nReg (Fin k))
        (SSeq nReg (Fin k) -> SSeq nReg (Fin k) -> SSeq nReg (Fin k))
        (SSeq nReg (Fin k) -> SSeq nReg (Fin k) -> SInt)
        (SSeq nReg (Fin k) -> SSeq nReg (Fin k) -> Vec SInt dk)
        (SSeq nReg (Fin k) -> SSeq nReg (Fin k) -> Vec SInt dv)

-- | Hybrid constant-weight 'LoopedTProgram' paired with a 'DeltaBridge'.
data DeltaLoopedTP (k :: Nat) (nReg :: Nat) (ctx :: List VarTy) (dv :: Nat) (dk :: Nat)
    = MkDeltaLoopedTP (SNat nReg) (LoopedTProgram k ctx) (DeltaBridge k nReg dv dk)

-- | Decompiled 'LoopedDRASP' counterpart of 'DeltaLoopedTP'.
data DeltaLoopedDRASP (k :: Nat) (nReg :: Nat) (ctx :: List VarTy) (dv :: Nat) (dk :: Nat)
    = MkDeltaLoopedDRASP (SNat nReg) (LoopedDRASP k ctx) (DeltaBridge k nReg dv dk)

-- | Apply the read-injection projection of a 'DeltaBridge' to fetch fast-weight words onto the bus.
applyBridgeInject ::
    forall {k :: Nat} {nReg :: Nat} {dv :: Nat} {dk :: Nat}.
    DeltaBridge k nReg dv dk ->
    SSeq nReg (Fin k) ->
    DeltaNetMem dv dk ->
    SSeq nReg (Fin k)
applyBridgeInject (MkDeltaBridge injectReads _ _ _ _) regs mem = injectReads regs mem

-- | Commit a controller output bus to the persistent registers and DeltaNet fast-weight RAM.
stepDeltaWithOut ::
    forall {k :: Nat} {nReg :: Nat} {dv :: Nat} {dk :: Nat}.
    DeltaBridge k nReg dv dk ->
    SSeq nReg (Fin k) ->
    DeltaNetMem dv dk ->
    SSeq nReg (Fin k) ->
    DeltaState k nReg dv dk
stepDeltaWithOut (MkDeltaBridge _ latchRegs projBeta projKey projVal) inBus mem tpOut =
    MkDeltaState
        (latchRegs inBus tpOut)
        (deltaGatedUpdate (projBeta inBus tpOut) mem (projKey inBus tpOut) (projVal inBus tpOut))

-- | Execute one loop tick of a hybrid 'DeltaLoopedTP'.
stepDeltaLoopedTP ::
    forall {k :: Nat} {nReg :: Nat} {ctx :: List VarTy} {dv :: Nat} {dk :: Nat}.
    DeltaLoopedTP k nReg ctx dv dk ->
    DeltaState k nReg dv dk ->
    DeltaState k nReg dv dk
stepDeltaLoopedTP (MkDeltaLoopedTP sn lp br) (MkDeltaState regs mem) =
    stepDeltaWithOut
        br
        (applyBridgeInject br regs mem)
        mem
        (stepLoopedTP sn lp (applyBridgeInject br regs mem))

-- | Run a hybrid 'DeltaLoopedTP' for exactly @t@ loop ticks.
evalDeltaLoopedTP ::
    forall {k :: Nat} {nReg :: Nat} {ctx :: List VarTy} {dv :: Nat} {dk :: Nat}.
    Nat ->
    DeltaLoopedTP k nReg ctx dv dk ->
    DeltaState k nReg dv dk ->
    DeltaState k nReg dv dk
evalDeltaLoopedTP Zero _ st = st
evalDeltaLoopedTP (Succ t) dtp st = evalDeltaLoopedTP t dtp (stepDeltaLoopedTP dtp st)

-- | Execute one loop tick of a hybrid 'DeltaLoopedDRASP'.
stepDeltaLoopedDRASP ::
    forall {k :: Nat} {nReg :: Nat} {ctx :: List VarTy} {dv :: Nat} {dk :: Nat}.
    DeltaLoopedDRASP k nReg ctx dv dk ->
    DeltaState k nReg dv dk ->
    DeltaState k nReg dv dk
stepDeltaLoopedDRASP (MkDeltaLoopedDRASP sn lp br) (MkDeltaState regs mem) =
    stepDeltaWithOut
        br
        (applyBridgeInject br regs mem)
        mem
        (stepLoopedDRASP sn lp (applyBridgeInject br regs mem))

-- | Run a hybrid 'DeltaLoopedDRASP' for exactly @t@ loop ticks.
evalDeltaLoopedDRASP ::
    forall {k :: Nat} {nReg :: Nat} {ctx :: List VarTy} {dv :: Nat} {dk :: Nat}.
    Nat ->
    DeltaLoopedDRASP k nReg ctx dv dk ->
    DeltaState k nReg dv dk ->
    DeltaState k nReg dv dk
evalDeltaLoopedDRASP Zero _ st = st
evalDeltaLoopedDRASP (Succ t) ddr st = evalDeltaLoopedDRASP t ddr (stepDeltaLoopedDRASP ddr st)

-- | Forward Tracr compiler lifted to 'DeltaLoopedDRASP' -> 'DeltaLoopedTP'.
compileDeltaLoopedToTP ::
    forall {k :: Nat} {nReg :: Nat} {ctx :: List VarTy} {dv :: Nat} {dk :: Nat}.
    SNat k ->
    DeltaLoopedDRASP k nReg ctx dv dk ->
    DeltaLoopedTP k nReg ctx dv dk
compileDeltaLoopedToTP sk (MkDeltaLoopedDRASP sn lp br) =
    MkDeltaLoopedTP sn (compileLoopedToTP sk lp) br

-- | Lossless decompiler lifted to 'DeltaLoopedTP' -> 'DeltaLoopedDRASP'.
decompileDeltaLoopedTP ::
    forall {k :: Nat} {nReg :: Nat} {ctx :: List VarTy} {dv :: Nat} {dk :: Nat}.
    SNat k ->
    DeltaLoopedTP k nReg ctx dv dk ->
    DeltaLoopedDRASP k nReg ctx dv dk
decompileDeltaLoopedTP sk (MkDeltaLoopedTP sn lp br) =
    MkDeltaLoopedDRASP sn (decompileLoopedTP sk lp) br

-- | Single-step soundness of 'compileDeltaLoopedToTP'.
compileDeltaLoopedStepSound ::
    forall {k :: Nat} {nReg :: Nat} {ctx :: List VarTy} {dv :: Nat} {dk :: Nat}.
    foreach (sk :: SNat k) ->
    foreach (ddr :: DeltaLoopedDRASP k nReg ctx dv dk) ->
    foreach (st :: DeltaState k nReg dv dk) ->
    stepDeltaLoopedTP (compileDeltaLoopedToTP sk ddr) st :~: stepDeltaLoopedDRASP ddr st
compileDeltaLoopedStepSound sk (MkDeltaLoopedDRASP sn lp br) (MkDeltaState regs mem) =
    cong
        (stepDeltaWithOut br (applyBridgeInject br regs mem) mem)
        (compileLoopedStepSound sk sn lp (applyBridgeInject br regs mem))

-- | Multi-step soundness of 'compileDeltaLoopedToTP' for every tick budget @t :: Nat@.
compileDeltaLoopedSound ::
    forall {k :: Nat} {nReg :: Nat} {ctx :: List VarTy} {dv :: Nat} {dk :: Nat}.
    foreach (sk :: SNat k) ->
    foreach (t :: Nat) ->
    foreach (ddr :: DeltaLoopedDRASP k nReg ctx dv dk) ->
    foreach (st :: DeltaState k nReg dv dk) ->
    evalDeltaLoopedTP t (compileDeltaLoopedToTP sk ddr) st :~: evalDeltaLoopedDRASP t ddr st
compileDeltaLoopedSound _ Zero _ _ = Refl
compileDeltaLoopedSound sk (Succ t') ddr st =
    case compileDeltaLoopedStepSound sk ddr st of
        Refl -> compileDeltaLoopedSound sk t' ddr (stepDeltaLoopedDRASP ddr st)

-- | Single-step soundness of 'decompileDeltaLoopedTP'.
decompileDeltaLoopedStepSound ::
    forall {k :: Nat} {nReg :: Nat} {ctx :: List VarTy} {dv :: Nat} {dk :: Nat}.
    foreach (sk :: SNat k) ->
    foreach (dtp :: DeltaLoopedTP k nReg ctx dv dk) ->
    foreach (st :: DeltaState k nReg dv dk) ->
    stepDeltaLoopedDRASP (decompileDeltaLoopedTP sk dtp) st :~: stepDeltaLoopedTP dtp st
decompileDeltaLoopedStepSound sk (MkDeltaLoopedTP sn lp br) (MkDeltaState regs mem) =
    cong
        (stepDeltaWithOut br (applyBridgeInject br regs mem) mem)
        (decompileLoopedStepSound sk sn lp (applyBridgeInject br regs mem))

-- | Multi-step soundness of 'decompileDeltaLoopedTP' for every tick budget @t :: Nat@.
decompileDeltaLoopedSound ::
    forall {k :: Nat} {nReg :: Nat} {ctx :: List VarTy} {dv :: Nat} {dk :: Nat}.
    foreach (sk :: SNat k) ->
    foreach (t :: Nat) ->
    foreach (dtp :: DeltaLoopedTP k nReg ctx dv dk) ->
    foreach (st :: DeltaState k nReg dv dk) ->
    evalDeltaLoopedDRASP t (decompileDeltaLoopedTP sk dtp) st :~: evalDeltaLoopedTP t dtp st
decompileDeltaLoopedSound _ Zero _ _ = Refl
decompileDeltaLoopedSound sk (Succ t') dtp st =
    case decompileDeltaLoopedStepSound sk dtp st of
        Refl -> decompileDeltaLoopedSound sk t' dtp (stepDeltaLoopedTP dtp st)

-- | Exact syntactic round-trip of 'compileDeltaLoopedToTP' and 'decompileDeltaLoopedTP'.
compileDecompileDeltaLoopedId ::
    forall {k :: Nat} {nReg :: Nat} {ctx :: List VarTy} {dv :: Nat} {dk :: Nat}.
    foreach (sk :: SNat k) ->
    foreach (dtp :: DeltaLoopedTP k nReg ctx dv dk) ->
    compileDeltaLoopedToTP sk (decompileDeltaLoopedTP sk dtp) :~: dtp
compileDecompileDeltaLoopedId sk (MkDeltaLoopedTP sn lp br) =
    cong (\lp' -> MkDeltaLoopedTP sn lp' br) (compileDecompileLoopedId sk lp)

-- | Loop composition: @plus t extra@ ticks equals @t@ ticks followed by @extra@ ticks.
evalDeltaLoopedAdd ::
    forall {k :: Nat} {nReg :: Nat} {ctx :: List VarTy} {dv :: Nat} {dk :: Nat}.
    foreach (t :: Nat) ->
    foreach (extra :: Nat) ->
    foreach (dtp :: DeltaLoopedTP k nReg ctx dv dk) ->
    foreach (st :: DeltaState k nReg dv dk) ->
    evalDeltaLoopedTP (plus t extra) dtp st :~: evalDeltaLoopedTP extra dtp (evalDeltaLoopedTP t dtp st)
evalDeltaLoopedAdd Zero _ _ _ = Refl
evalDeltaLoopedAdd (Succ t') extra dtp st = evalDeltaLoopedAdd t' extra dtp (stepDeltaLoopedTP dtp st)

-- | A fixed point of 'stepDeltaLoopedTP' stays invariant for any number of extra ticks.
evalDeltaLoopedFixedPoint ::
    forall {k :: Nat} {nReg :: Nat} {ctx :: List VarTy} {dv :: Nat} {dk :: Nat}.
    foreach (extra :: Nat) ->
    foreach (dtp :: DeltaLoopedTP k nReg ctx dv dk) ->
    foreach (st :: DeltaState k nReg dv dk) ->
    stepDeltaLoopedTP dtp st :~: st ->
    evalDeltaLoopedTP extra dtp st :~: st
evalDeltaLoopedFixedPoint Zero _ _ _ = Refl
evalDeltaLoopedFixedPoint (Succ extra') dtp st fp =
    case fp of
        Refl -> evalDeltaLoopedFixedPoint extra' dtp st fp

-- | Adaptive test-time compute stability: extra ticks after halting preserve both registers and DeltaNet RAM.
evalDeltaLoopedAfterHaltStable ::
    forall {k :: Nat} {nReg :: Nat} {ctx :: List VarTy} {dv :: Nat} {dk :: Nat}.
    foreach (t :: Nat) ->
    foreach (extra :: Nat) ->
    foreach (dtp :: DeltaLoopedTP k nReg ctx dv dk) ->
    foreach (st :: DeltaState k nReg dv dk) ->
    stepDeltaLoopedTP dtp (evalDeltaLoopedTP t dtp st) :~: evalDeltaLoopedTP t dtp st ->
    evalDeltaLoopedTP (plus t extra) dtp st :~: evalDeltaLoopedTP t dtp st
evalDeltaLoopedAfterHaltStable t extra dtp st fp =
    trans
        (evalDeltaLoopedAdd t extra dtp st)
        (evalDeltaLoopedFixedPoint extra dtp (evalDeltaLoopedTP t dtp st) fp)

--------------------------------------------------------------------------------
-- 5. Reference general-graph GoI / Lafont Interaction Combinator VM
--------------------------------------------------------------------------------

{- | Port role of one node in a port-addressed Lafont Interaction Combinator
wiring graph ('CON', 'DUP', 'ERA', and free boundary 'RExit').
-}
data PortRole
    = RExit
    | REra
    | RConPrin
    | RConAux1
    | RConAux2
    | RDupPrin
    | RDupAux1
    | RDupAux2

-- | Structural boolean equality on 'PortRole'.
eqPortRole :: PortRole -> PortRole -> Bool
eqPortRole RExit RExit = True
eqPortRole REra REra = True
eqPortRole RConPrin RConPrin = True
eqPortRole RConAux1 RConAux1 = True
eqPortRole RConAux2 RConAux2 = True
eqPortRole RDupPrin RDupPrin = True
eqPortRole RDupAux1 RDupAux1 = True
eqPortRole RDupAux2 RDupAux2 = True
eqPortRole RExit REra = False
eqPortRole RExit RConPrin = False
eqPortRole RExit RConAux1 = False
eqPortRole RExit RConAux2 = False
eqPortRole RExit RDupPrin = False
eqPortRole RExit RDupAux1 = False
eqPortRole RExit RDupAux2 = False
eqPortRole REra RExit = False
eqPortRole REra RConPrin = False
eqPortRole REra RConAux1 = False
eqPortRole REra RConAux2 = False
eqPortRole REra RDupPrin = False
eqPortRole REra RDupAux1 = False
eqPortRole REra RDupAux2 = False
eqPortRole RConPrin RExit = False
eqPortRole RConPrin REra = False
eqPortRole RConPrin RConAux1 = False
eqPortRole RConPrin RConAux2 = False
eqPortRole RConPrin RDupPrin = False
eqPortRole RConPrin RDupAux1 = False
eqPortRole RConPrin RDupAux2 = False
eqPortRole RConAux1 RExit = False
eqPortRole RConAux1 REra = False
eqPortRole RConAux1 RConPrin = False
eqPortRole RConAux1 RConAux2 = False
eqPortRole RConAux1 RDupPrin = False
eqPortRole RConAux1 RDupAux1 = False
eqPortRole RConAux1 RDupAux2 = False
eqPortRole RConAux2 RExit = False
eqPortRole RConAux2 REra = False
eqPortRole RConAux2 RConPrin = False
eqPortRole RConAux2 RConAux1 = False
eqPortRole RConAux2 RDupPrin = False
eqPortRole RConAux2 RDupAux1 = False
eqPortRole RConAux2 RDupAux2 = False
eqPortRole RDupPrin RExit = False
eqPortRole RDupPrin REra = False
eqPortRole RDupPrin RConPrin = False
eqPortRole RDupPrin RConAux1 = False
eqPortRole RDupPrin RConAux2 = False
eqPortRole RDupPrin RDupAux1 = False
eqPortRole RDupPrin RDupAux2 = False
eqPortRole RDupAux1 RExit = False
eqPortRole RDupAux1 REra = False
eqPortRole RDupAux1 RConPrin = False
eqPortRole RDupAux1 RConAux1 = False
eqPortRole RDupAux1 RConAux2 = False
eqPortRole RDupAux1 RDupPrin = False
eqPortRole RDupAux1 RDupAux2 = False
eqPortRole RDupAux2 RExit = False
eqPortRole RDupAux2 REra = False
eqPortRole RDupAux2 RConPrin = False
eqPortRole RDupAux2 RConAux1 = False
eqPortRole RDupAux2 RConAux2 = False
eqPortRole RDupAux2 RDupPrin = False
eqPortRole RDupAux2 RDupAux1 = False

{- | One port entry in a port-addressed Interaction Combinator graph: its
'PortRole' together with outgoing wire endpoints @wire1@ and @wire2@.
-}
data GoIPort (g :: Nat)
    = MkGoIPort PortRole (Fin g) (Fin g)

-- | Arbitrary-topology Interaction Combinator graph with @g@ addressable ports.
type GoIGraph (g :: Nat) = Vec (GoIPort g) g

-- | Execution status of the GoI Interaction Combinator VM.
data VMStatus
    = VMRun
    | VMExit
    | VMStuck

-- | Structural boolean equality on 'VMStatus'.
eqVMStatus :: VMStatus -> VMStatus -> Bool
eqVMStatus VMRun VMRun = True
eqVMStatus VMExit VMExit = True
eqVMStatus VMStuck VMStuck = True
eqVMStatus VMRun VMExit = False
eqVMStatus VMRun VMStuck = False
eqVMStatus VMExit VMRun = False
eqVMStatus VMExit VMStuck = False
eqVMStatus VMStuck VMRun = False
eqVMStatus VMStuck VMExit = False

-- | Multiplicative (@CON@) and exponential (@DUP@) LIFO token stack tags.
data StackTag
    = TagConL
    | TagConR
    | TagDupL
    | TagDupR

-- | Structural boolean equality on 'StackTag'.
eqStackTag :: StackTag -> StackTag -> Bool
eqStackTag TagConL TagConL = True
eqStackTag TagConR TagConR = True
eqStackTag TagDupL TagDupL = True
eqStackTag TagDupR TagDupR = True
eqStackTag TagConL TagConR = False
eqStackTag TagConL TagDupL = False
eqStackTag TagConL TagDupR = False
eqStackTag TagConR TagConL = False
eqStackTag TagConR TagDupL = False
eqStackTag TagConR TagDupR = False
eqStackTag TagDupL TagConL = False
eqStackTag TagDupL TagConR = False
eqStackTag TagDupL TagDupR = False
eqStackTag TagDupR TagConL = False
eqStackTag TagDupR TagConR = False
eqStackTag TagDupR TagDupL = False

-- | Abstract configuration of the reference GoI Interaction Combinator VM.
data GoIVMState (g :: Nat)
    = MkGoIVMState VMStatus (Fin g) (List StackTag)

-- | Extract the 'VMStatus' of a 'GoIVMState'.
vmStateStatus :: forall {g :: Nat}. GoIVMState g -> VMStatus
vmStateStatus (MkGoIVMState st _ _) = st

-- | Extract the active port address of a 'GoIVMState'.
vmStatePort :: forall {g :: Nat}. GoIVMState g -> Fin g
vmStatePort (MkGoIVMState _ p _) = p

-- | Extract the LIFO tag stack of a 'GoIVMState'.
vmStateStack :: forall {g :: Nat}. GoIVMState g -> List StackTag
vmStateStack (MkGoIVMState _ _ stk) = stk

-- | Peano length of a list of stack tags.
listLenVM :: List StackTag -> Nat
listLenVM [] = Zero
listLenVM (_ : xs) = Succ (listLenVM xs)

-- | Helper for principal-port pop dispatch on a 'CON' (@True@) or 'DUP' (@False@) cell.
stepGoIPop ::
    forall {g :: Nat}.
    Bool ->
    Fin g ->
    Fin g ->
    Fin g ->
    List StackTag ->
    GoIVMState g
stepGoIPop _ p _ _ [] = MkGoIVMState VMStuck p []
stepGoIPop True _ w1 _ (TagConL : rest) = MkGoIVMState VMRun w1 rest
stepGoIPop True _ _ w2 (TagConR : rest) = MkGoIVMState VMRun w2 rest
stepGoIPop True p _ _ (TagDupL : rest) = MkGoIVMState VMStuck p (TagDupL : rest)
stepGoIPop True p _ _ (TagDupR : rest) = MkGoIVMState VMStuck p (TagDupR : rest)
stepGoIPop False _ w1 _ (TagDupL : rest) = MkGoIVMState VMRun w1 rest
stepGoIPop False _ _ w2 (TagDupR : rest) = MkGoIVMState VMRun w2 rest
stepGoIPop False p _ _ (TagConL : rest) = MkGoIVMState VMStuck p (TagConL : rest)
stepGoIPop False p _ _ (TagConR : rest) = MkGoIVMState VMStuck p (TagConR : rest)

-- | Helper for capacity-checked auxiliary-port push onto the LIFO tag stack.
stepGoIPush ::
    forall {g :: Nat}.
    Bool ->
    Fin g ->
    Fin g ->
    StackTag ->
    List StackTag ->
    GoIVMState g
stepGoIPush True _ w1 tag stk = MkGoIVMState VMRun w1 (tag : stk)
stepGoIPush False p _ _ stk = MkGoIVMState VMStuck p stk

-- | Dispatch one running token step on port @p@ with fetched 'GoIPort' entry.
stepGoIRole ::
    forall {g :: Nat}.
    Nat ->
    Fin g ->
    GoIPort g ->
    List StackTag ->
    GoIVMState g
stepGoIRole _ p (MkGoIPort RExit _ _) stk = MkGoIVMState VMExit p stk
stepGoIRole _ p (MkGoIPort REra _ _) stk = MkGoIVMState VMStuck p stk
stepGoIRole _ p (MkGoIPort RConPrin w1 w2) stk = stepGoIPop True p w1 w2 stk
stepGoIRole _ p (MkGoIPort RDupPrin w1 w2) stk = stepGoIPop False p w1 w2 stk
stepGoIRole cap p (MkGoIPort RConAux1 w1 _) stk = stepGoIPush (ltNat (listLenVM stk) cap) p w1 TagConL stk
stepGoIRole cap p (MkGoIPort RConAux2 w1 _) stk = stepGoIPush (ltNat (listLenVM stk) cap) p w1 TagConR stk
stepGoIRole cap p (MkGoIPort RDupAux1 w1 _) stk = stepGoIPush (ltNat (listLenVM stk) cap) p w1 TagDupL stk
stepGoIRole cap p (MkGoIPort RDupAux2 w1 _) stk = stepGoIPush (ltNat (listLenVM stk) cap) p w1 TagDupR stk

-- | Execute one step of the reference GoI Interaction Combinator VM with stack capacity @cap@.
stepGoIVM :: forall {g :: Nat}. Nat -> GoIGraph g -> GoIVMState g -> GoIVMState g
stepGoIVM _ _ (MkGoIVMState VMExit p stk) = MkGoIVMState VMExit p stk
stepGoIVM _ _ (MkGoIVMState VMStuck p stk) = MkGoIVMState VMStuck p stk
stepGoIVM cap graph (MkGoIVMState VMRun p stk) = stepGoIRole cap p (sseqAt graph p) stk

-- | Run the reference GoI Interaction Combinator VM for exactly @t@ steps.
runGoIVM :: forall {g :: Nat}. Nat -> Nat -> GoIGraph g -> GoIVMState g -> GoIVMState g
runGoIVM Zero _ _ st = st
runGoIVM (Succ t) cap graph st = runGoIVM t cap graph (stepGoIVM cap graph st)

-- | Any halted ('VMExit' or 'VMStuck') configuration is a fixed point of 'stepGoIVM'.
stepGoIVMHaltedFixed ::
    forall {g :: Nat}.
    foreach (cap :: Nat) ->
    foreach (graph :: GoIGraph g) ->
    foreach (st :: VMStatus) ->
    eqVMStatus st VMRun :~: False ->
    foreach (p :: Fin g) ->
    foreach (stk :: List StackTag) ->
    stepGoIVM cap graph (MkGoIVMState st p stk) :~: MkGoIVMState st p stk
stepGoIVMHaltedFixed _ _ VMRun eq _ _ = case eq of {}
stepGoIVMHaltedFixed _ _ VMExit _ _ _ = Refl
stepGoIVMHaltedFixed _ _ VMStuck _ _ _ = Refl

-- | Running @plus t extra@ steps of 'runGoIVM' equals running @t@ steps then @extra@ steps.
runGoIVMAdd ::
    forall {g :: Nat}.
    foreach (t :: Nat) ->
    foreach (extra :: Nat) ->
    foreach (cap :: Nat) ->
    foreach (graph :: GoIGraph g) ->
    foreach (st :: GoIVMState g) ->
    runGoIVM (plus t extra) cap graph st :~: runGoIVM extra cap graph (runGoIVM t cap graph st)
runGoIVMAdd Zero _ _ _ _ = Refl
runGoIVMAdd (Succ t') extra cap graph st = runGoIVMAdd t' extra cap graph (stepGoIVM cap graph st)

--------------------------------------------------------------------------------
-- 6. Analytical weight compiler into LoopedTProgram + DeltaNetMem
--------------------------------------------------------------------------------

-- | Peano constant 3 (rows per 'DeltaNetMem' column).
type N3 = Succ (Succ (Succ Zero))

-- | Peano constant 8 (fixed register-bus length).
type N8 = Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))

-- | Peano constant 9 (minimum alphabet size: control codes 0..7 plus BOS).
type N9 = Succ N8

-- | Fixed Transformer register-bus length (@8@).
type VMRegLen = N8

-- | Fixed DeltaNet value vector dimension (@3@: @[role/tag, wire1, wire2]@).
type VMMemRows = N3

-- | Predecessor of the VM alphabet size (@8 + m@).
type VMPredAlph (m :: Nat) =
    Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ m)))))))

-- | VM alphabet and DeltaNet RAM address dimension (@9 + m@).
type VMAlph (m :: Nat) = Succ (VMPredAlph m)

-- | Singleton for 'N3'.
s3VM :: SNat N3
s3VM = SS (SS (SS SZ))

-- | Singleton for 'N8'.
s8VM :: SNat N8
s8VM = SS (SS (SS (SS (SS (SS (SS (SS SZ)))))))

-- | Singleton for @VMPredAlph m = 8 + m@ (recursive on @sm@ so polymorphic proofs stay compact).
sPredAlph :: forall {m :: Nat}. SNat m -> SNat (VMPredAlph m)
sPredAlph SZ = SS (SS (SS (SS (SS (SS (SS (SS SZ)))))))
sPredAlph (SS m') = SS (sPredAlph m')

-- | Singleton for @VMAlph m = 9 + m@ (recursive on @sm@ so polymorphic types never unfold 9x9 tables).
sVMAlph :: forall {m :: Nat}. SNat m -> SNat (VMAlph m)
sVMAlph SZ = SS (SS (SS (SS (SS (SS (SS (SS (SS SZ))))))))
sVMAlph (SS m') = SS (sVMAlph m')

-- | Dedicated BOS sentinel token @maxFinVM (sPredAlph sm) = 8 + m@, strictly above @0..7@ and all RAM addresses.
bosTok :: forall {m :: Nat}. SNat m -> Fin (VMAlph m)
bosTok sm = maxFinVM (SS (SS (SS (SS (SS (SS (SS (SS sm))))))))

-- | Literal bounded code @0@ in @Fin (VMAlph m)@.
fin0VM :: forall {m :: Nat}. Fin (VMAlph m)
fin0VM = FZ

-- | Literal bounded code @1@ in @Fin (VMAlph m)@.
fin1VM :: forall {m :: Nat}. Fin (VMAlph m)
fin1VM = FS FZ

-- | Literal bounded code @2@ in @Fin (VMAlph m)@.
fin2VM :: forall {m :: Nat}. Fin (VMAlph m)
fin2VM = FS (FS FZ)

-- | Literal bounded code @3@ in @Fin (VMAlph m)@.
fin3VM :: forall {m :: Nat}. Fin (VMAlph m)
fin3VM = FS (FS (FS FZ))

-- | Literal bounded code @4@ in @Fin (VMAlph m)@.
fin4VM :: forall {m :: Nat}. Fin (VMAlph m)
fin4VM = FS (FS (FS (FS FZ)))

-- | Literal bounded code @5@ in @Fin (VMAlph m)@.
fin5VM :: forall {m :: Nat}. Fin (VMAlph m)
fin5VM = FS (FS (FS (FS (FS FZ))))

-- | Literal bounded code @6@ in @Fin (VMAlph m)@.
fin6VM :: forall {m :: Nat}. Fin (VMAlph m)
fin6VM = FS (FS (FS (FS (FS (FS FZ)))))

-- | Literal bounded code @7@ in @Fin (VMAlph m)@.
fin7VM :: forall {m :: Nat}. Fin (VMAlph m)
fin7VM = FS (FS (FS (FS (FS (FS (FS FZ))))))

-- | Encode a 'PortRole' as a categorical code in @0..7@.
encodeRole :: forall {m :: Nat}. SNat m -> PortRole -> Fin (VMAlph m)
encodeRole _ RExit = FZ
encodeRole _ REra = FS FZ
encodeRole _ RConPrin = FS (FS FZ)
encodeRole _ RConAux1 = FS (FS (FS FZ))
encodeRole _ RConAux2 = FS (FS (FS (FS FZ)))
encodeRole _ RDupPrin = FS (FS (FS (FS (FS FZ))))
encodeRole _ RDupAux1 = FS (FS (FS (FS (FS (FS FZ)))))
encodeRole _ RDupAux2 = FS (FS (FS (FS (FS (FS (FS FZ))))))

-- | Encode a 'VMStatus' as a categorical code in @0..2@.
encodeStatus :: forall {m :: Nat}. SNat m -> VMStatus -> Fin (VMAlph m)
encodeStatus _ VMRun = FZ
encodeStatus _ VMExit = FS FZ
encodeStatus _ VMStuck = FS (FS FZ)

-- | Encode a 'StackTag' as a non-zero categorical code in @1..4@.
encodeTag :: forall {m :: Nat}. SNat m -> StackTag -> Fin (VMAlph m)
encodeTag _ TagConL = FS FZ
encodeTag _ TagConR = FS (FS FZ)
encodeTag _ TagDupL = FS (FS (FS FZ))
encodeTag _ TagDupR = FS (FS (FS (FS FZ)))

-- | Embed a graph port index @p :: Fin g@ into the unified DeltaNet address space @Fin (VMAlph m)@.
embedGraph :: forall {m :: Nat} {g :: Nat}. SNat m -> Fin g -> Fin (VMAlph m)
embedGraph sm p = natToFinClamped (sPredAlph sm) (finToNatVM p)

-- | Embed a stack slot at offset @d@ above base @g@ into @Fin (VMAlph m)@.
embedStack :: forall {m :: Nat}. SNat m -> Nat -> Nat -> Fin (VMAlph m)
embedStack sm g d = natToFinClamped (sPredAlph sm) (plus g d)

-- | Encode a 'GoIPort' into a 3-element 'SInt' column vector for 'DeltaNetMem'.
encodePortVec :: forall {m :: Nat} {g :: Nat}. SNat m -> GoIPort g -> Vec SInt VMMemRows
encodePortVec sm (MkGoIPort pRole w1 w2) =
    VCons
        (finToSInt (encodeRole sm pRole))
        (VCons (finToSInt (embedGraph sm w1)) (VCons (finToSInt (embedGraph sm w2)) VNil))

-- | Encode a 'StackTag' into a 3-element 'SInt' column vector for 'DeltaNetMem'.
encodeTagVec :: forall {m :: Nat}. SNat m -> StackTag -> Vec SInt VMMemRows
encodeTagVec sm tag =
    VCons (finToSInt (encodeTag sm tag)) (VCons (SP Zero) (VCons (SP Zero) VNil))

-- | First-order structural row map for 2-ary lookup tables at fixed first argument @x@.
mapRow2 :: forall {n :: Nat} {k :: Nat}. (Fin k -> Fin k -> Fin k) -> Fin k -> Vec (Fin k) n -> Vec (Fin k) n
mapRow2 _ _ VNil = VNil
mapRow2 f x (VCons b bs) = VCons (f x b) (mapRow2 f x bs)

-- | First-order structural matrix builder for 2-ary lookup tables.
mapTable2 :: forall {m :: Nat} {k :: Nat}. SNat k -> (Fin k -> Fin k -> Fin k) -> Vec (Fin k) m -> Vec (Vec (Fin k) k) m
mapTable2 _ _ VNil = VNil
mapTable2 sk f (VCons a as) = VCons (mapRow2 f a (indices sk)) (mapTable2 sk f as)

-- | Analytically materialize a 2-ary 'TCatMLP2' lookup table from any total function @Fin k -> Fin k -> Fin k@.
tabulateTable2 :: forall {k :: Nat}. SNat k -> (Fin k -> Fin k -> Fin k) -> Vec (Vec (Fin k) k) k
tabulateTable2 SZ _ = VNil
tabulateTable2 (SS m) f = mapTable2 (SS m) f (indices (SS m))

-- | Helper: 'lookupTable1' over 'mapRow2'.
lookupMapRow2 ::
    forall {n :: Nat} {k :: Nat}.
    foreach (f :: Fin k -> Fin k -> Fin k) ->
    foreach (x :: Fin k) ->
    foreach (bs :: Vec (Fin k) n) ->
    foreach (j :: Fin n) ->
    lookupTable1 (mapRow2 f x bs) j :~: f x (sseqAt bs j)
lookupMapRow2 _ _ VNil j = case j of {}
lookupMapRow2 _ _ (VCons _ _) FZ = Refl
lookupMapRow2 f x (VCons _ bs) (FS j') = lookupMapRow2 f x bs j'

-- | Helper: 'lookupTable2' over 'mapTable2'.
lookupMapTable2 ::
    forall {m :: Nat} {k :: Nat}.
    foreach (sk :: SNat k) ->
    foreach (f :: Fin k -> Fin k -> Fin k) ->
    foreach (as :: Vec (Fin k) m) ->
    foreach (i :: Fin m) ->
    foreach (j :: Fin k) ->
    lookupTable2 (mapTable2 sk f as) i j :~: f (sseqAt as i) j
lookupMapTable2 _ _ VNil i _ = case i of {}
lookupMapTable2 sk f (VCons a _) FZ j =
    trans (lookupMapRow2 f a (indices sk) j) (cong (f a) (sseqAtIndices sk j))
lookupMapTable2 sk f (VCons _ as) (FS i') j = lookupMapTable2 sk f as i' j

-- | Soundness of 2-ary table tabulation @mapTable2 sk f (indices sk)@ for every alphabet size @k@.
lookupTab2 ::
    forall {k :: Nat}.
    foreach (sk :: SNat k) ->
    foreach (f :: Fin k -> Fin k -> Fin k) ->
    foreach (x :: Fin k) ->
    foreach (y :: Fin k) ->
    lookupTable2 (mapTable2 sk f (indices sk)) x y :~: f x y
lookupTab2 sk f x y =
    trans
        (lookupMapTable2 sk f (indices sk) x y)
        (cong (\a -> f a y) (sseqAtIndices sk x))

-- | Total conditional selection of a bounded token.
ifBoolFin :: forall {k :: Nat}. Bool -> Fin k -> Fin k -> Fin k
ifBoolFin True a _ = a
ifBoolFin False _ b = b

{- | Analytical decode helper: match @(portRole, topTag)@ into a 5-way mode @0..4@.
@0 = MExit, 1 = MStuck, 2 = MPop1, 3 = MPop2, 4 = MPush@.
-}
roleTagFn :: forall {m :: Nat}. Fin (VMAlph m) -> Fin (VMAlph m) -> Fin (VMAlph m)
roleTagFn FZ _ = FZ
roleTagFn (FS FZ) _ = FS FZ
roleTagFn (FS (FS FZ)) (FS FZ) = FS (FS FZ)
roleTagFn (FS (FS FZ)) (FS (FS FZ)) = FS (FS (FS FZ))
roleTagFn (FS (FS FZ)) _ = FS FZ
roleTagFn (FS (FS (FS FZ))) _ = FS (FS (FS (FS FZ)))
roleTagFn (FS (FS (FS (FS FZ)))) _ = FS (FS (FS (FS FZ)))
roleTagFn (FS (FS (FS (FS (FS FZ))))) (FS (FS (FS FZ))) = FS (FS FZ)
roleTagFn (FS (FS (FS (FS (FS FZ))))) (FS (FS (FS (FS FZ)))) = FS (FS (FS FZ))
roleTagFn (FS (FS (FS (FS (FS FZ))))) _ = FS FZ
roleTagFn (FS (FS (FS (FS (FS (FS FZ)))))) _ = FS (FS (FS (FS FZ)))
roleTagFn (FS (FS (FS (FS (FS (FS (FS FZ))))))) _ = FS (FS (FS (FS FZ)))
roleTagFn (FS (FS (FS (FS (FS (FS (FS (FS _)))))))) _ = FS FZ

{- | Analytical stack-bound checker: combine @(mode, sp)@ with @(stackBase, stackMax)@ into @rawAct@ in @1..5@.
@1 = ActExit, 2 = ActStuck, 3 = ActPush, 4 = ActPop1, 5 = ActPop2@.
-}
spCheckFn :: forall {m :: Nat}. Nat -> Nat -> Fin (VMAlph m) -> Fin (VMAlph m) -> Fin (VMAlph m)
spCheckFn _ _ FZ _ = FS FZ
spCheckFn _ _ (FS FZ) _ = FS (FS FZ)
spCheckFn stackBase _ (FS (FS FZ)) sp =
    ifBoolFin (ltNat stackBase (finToNatVM sp)) (FS (FS (FS (FS FZ)))) (FS (FS FZ))
spCheckFn stackBase _ (FS (FS (FS FZ))) sp =
    ifBoolFin (ltNat stackBase (finToNatVM sp)) (FS (FS (FS (FS (FS FZ))))) (FS (FS FZ))
spCheckFn _ stackMax (FS (FS (FS (FS FZ)))) sp =
    ifBoolFin (ltNat (finToNatVM sp) stackMax) (FS (FS (FS FZ))) (FS (FS FZ))
spCheckFn _ _ (FS (FS (FS (FS (FS _))))) _ = FS (FS FZ)

-- | Analytical halt gate: freeze already-halted states into @ActStay (0)@, else pass @rawAct@.
statusActFn :: forall {m :: Nat}. Fin (VMAlph m) -> Fin (VMAlph m) -> Fin (VMAlph m)
statusActFn FZ rawAct = rawAct
statusActFn (FS _) _ = FZ

-- | Exact ISA action computed by the 6-layer controller from @(st, sp, pRole, tag)@.
goiActionSpec ::
    forall {m :: Nat}.
    Nat ->
    Nat ->
    Fin (VMAlph m) ->
    Fin (VMAlph m) ->
    Fin (VMAlph m) ->
    Fin (VMAlph m) ->
    Fin (VMAlph m)
goiActionSpec stackBase stackMax st sp pRole tag =
    statusActFn st (spCheckFn stackBase stackMax (roleTagFn pRole tag) sp)

-- | Exact next graph port address selected by @(cur, w1, w2, act)@.
nextAddrSpec ::
    forall {m :: Nat}.
    Fin (VMAlph m) ->
    Fin (VMAlph m) ->
    Fin (VMAlph m) ->
    Fin (VMAlph m) ->
    Fin (VMAlph m)
nextAddrSpec cur _ _ FZ = cur
nextAddrSpec cur _ _ (FS FZ) = cur
nextAddrSpec cur _ _ (FS (FS FZ)) = cur
nextAddrSpec _ w1 _ (FS (FS (FS FZ))) = w1
nextAddrSpec _ w1 _ (FS (FS (FS (FS FZ)))) = w1
nextAddrSpec _ _ w2 (FS (FS (FS (FS (FS FZ))))) = w2
nextAddrSpec cur _ _ (FS (FS (FS (FS (FS (FS _)))))) = cur

-- | Analytical next-status transition @(status, act) -> status'@.
nextStatusFn :: forall {m :: Nat}. Fin (VMAlph m) -> Fin (VMAlph m) -> Fin (VMAlph m)
nextStatusFn st FZ = st
nextStatusFn _ (FS FZ) = FS FZ
nextStatusFn _ (FS (FS FZ)) = FS (FS FZ)
nextStatusFn _ (FS (FS (FS FZ))) = FZ
nextStatusFn _ (FS (FS (FS (FS FZ)))) = FZ
nextStatusFn _ (FS (FS (FS (FS (FS FZ))))) = FZ
nextStatusFn st (FS (FS (FS (FS (FS (FS _)))))) = st

-- | Analytical next-stack-pointer transition @(sp, act) -> sp'@.
nextSpFn :: forall {m :: Nat}. SNat m -> Fin (VMAlph m) -> Fin (VMAlph m) -> Fin (VMAlph m)
nextSpFn _ sp FZ = sp
nextSpFn _ sp (FS FZ) = sp
nextSpFn _ sp (FS (FS FZ)) = sp
nextSpFn sm sp (FS (FS (FS FZ))) = succFin (sPredAlph sm) sp
nextSpFn _ sp (FS (FS (FS (FS FZ)))) = predFin sp
nextSpFn _ sp (FS (FS (FS (FS (FS FZ))))) = predFin sp
nextSpFn _ sp (FS (FS (FS (FS (FS (FS _)))))) = sp

-- | Analytical DeltaNet write-gate projection @act -> beta in {0, 1}@ (@1@ iff @ActPush@).
actToWriteEnFn :: forall {m :: Nat}. Fin (VMAlph m) -> Fin (VMAlph m)
actToWriteEnFn (FS (FS (FS FZ))) = FS FZ
actToWriteEnFn _ = FZ

-- | Analytical push-tag encoder @portRole -> tag in {1..4}@.
roleToTagFn :: forall {m :: Nat}. Fin (VMAlph m) -> Fin (VMAlph m)
roleToTagFn (FS (FS (FS FZ))) = FS FZ
roleToTagFn (FS (FS (FS (FS FZ)))) = FS (FS FZ)
roleToTagFn (FS (FS (FS (FS (FS (FS FZ)))))) = FS (FS (FS FZ))
roleToTagFn (FS (FS (FS (FS (FS (FS (FS FZ))))))) = FS (FS (FS (FS FZ)))
roleToTagFn _ = FZ

-- | Concrete analytical weight bundle (3 compiled 2-ary MLP matrices) for the 6-layer GoI VM controller.
data GoIWeights (m :: Nat)
    = MkGoIWeights
        (Vec (Vec (Fin (VMAlph m)) (VMAlph m)) (VMAlph m))
        (Vec (Vec (Fin (VMAlph m)) (VMAlph m)) (VMAlph m))
        (Vec (Vec (Fin (VMAlph m)) (VMAlph m)) (VMAlph m))

-- | Project field 1 ('roleTagFn' lookup matrix).
wRoleTag :: forall {m :: Nat}. GoIWeights m -> Vec (Vec (Fin (VMAlph m)) (VMAlph m)) (VMAlph m)
wRoleTag (MkGoIWeights a _ _) = a

-- | Project field 2 ('spCheckFn' lookup matrix).
wSpCheck :: forall {m :: Nat}. GoIWeights m -> Vec (Vec (Fin (VMAlph m)) (VMAlph m)) (VMAlph m)
wSpCheck (MkGoIWeights _ a _) = a

-- | Project field 3 ('statusActFn' lookup matrix).
wStatusAct :: forall {m :: Nat}. GoIWeights m -> Vec (Vec (Fin (VMAlph m)) (VMAlph m)) (VMAlph m)
wStatusAct (MkGoIWeights _ _ a) = a

{- | Analytically compile the 3 controller lookup matrices at an explicit alphabet
singleton @sk :: SNat (VMAlph m)@ (keeps table construction opaque across
'compileGoIWeightsSpecAt' without unfolding entries at typecheck time).
-}
compileGoIWeightsAt :: forall {m :: Nat}. SNat (VMAlph m) -> Nat -> Nat -> GoIWeights m
compileGoIWeightsAt sk stackBase stackMax =
    MkGoIWeights
        (mapTable2 sk roleTagFn (indices sk))
        (mapTable2 sk (spCheckFn stackBase stackMax) (indices sk))
        (mapTable2 sk statusActFn (indices sk))

{- | Analytically compile all controller weights of the GoI Interaction
Combinator VM for alphabet parameter @sm@, graph size @stackBase = g@, and
stack upper bound @stackMax = g + s@ (zero gradient descent).
-}
compileGoIWeights :: forall {m :: Nat}. SNat m -> Nat -> Nat -> GoIWeights m
compileGoIWeights sm stackBase stackMax = compileGoIWeightsAt (sVMAlph sm) stackBase stackMax

-- | Abstract specification certificate for a 'GoIWeights' bundle (keeps -O2 proofs opaque and lean).
data GoIWeightsSpec (m :: Nat) (stackBase :: Nat) (stackMax :: Nat) (w :: GoIWeights m) where
    MkGoIWeightsSpec ::
        forall {m :: Nat} {stackBase :: Nat} {stackMax :: Nat} {w :: GoIWeights m}.
        (foreach (x :: Fin (VMAlph m)) -> foreach (y :: Fin (VMAlph m)) -> lookupTable2 (wRoleTag w) x y :~: roleTagFn x y) ->
        (foreach (x :: Fin (VMAlph m)) -> foreach (y :: Fin (VMAlph m)) -> lookupTable2 (wSpCheck w) x y :~: spCheckFn stackBase stackMax x y) ->
        (foreach (x :: Fin (VMAlph m)) -> foreach (y :: Fin (VMAlph m)) -> lookupTable2 (wStatusAct w) x y :~: statusActFn x y) ->
        GoIWeightsSpec m stackBase stackMax w

-- | Proof that 'compileGoIWeightsAt' satisfies 'GoIWeightsSpec' at rigid @sk@ (zero table expansion).
compileGoIWeightsSpecAt ::
    forall {m :: Nat}.
    foreach (sk :: SNat (VMAlph m)) ->
    foreach (stackBase :: Nat) ->
    foreach (stackMax :: Nat) ->
    GoIWeightsSpec m stackBase stackMax (compileGoIWeightsAt sk stackBase stackMax)
compileGoIWeightsSpecAt sk stackBase stackMax =
    MkGoIWeightsSpec
        (lookupTab2 sk roleTagFn)
        (lookupTab2 sk (spCheckFn stackBase stackMax))
        (lookupTab2 sk statusActFn)

-- | Proof that the analytical weight compiler 'compileGoIWeights' satisfies 'GoIWeightsSpec'.
compileGoIWeightsSpec ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (stackBase :: Nat) ->
    foreach (stackMax :: Nat) ->
    GoIWeightsSpec m stackBase stackMax (compileGoIWeights sm stackBase stackMax)
compileGoIWeightsSpec sm stackBase stackMax =
    compileGoIWeightsSpecAt (sVMAlph sm) stackBase stackMax

-- | Residual schema of the 6-layer analytical GoI Interaction Combinator controller.
type GoIVMCtx =
    VCat : VCat : VCat : VCat : VCat : VCat : InitCtx

-- | 6-layer analytical controller: 3 causal 'PosPrev' shifts + 3 compiled 2-ary 'TCatMLP2' decode tables.
goiControllerLayers :: forall {m :: Nat}. GoIWeights m -> TLayers (VMAlph m) GoIVMCtx
goiControllerLayers w =
    TLSnoc
        ( TLSnoc
            ( TLSnoc
                ( TLSnoc
                    ( TLSnoc
                        ( TLSnoc
                            TLNil
                            -- L1 (s1): shift bus right by 1 -> slot 7 holds pRole
                            (TPosCatAttnHead (VThere (VThere VHere)) (VThere (VThere VHere)) VHere PosPrev Causal CatNearestLeft)
                        )
                        -- L2 (s2): shift s1 right by 1 -> slot 7 holds sp
                        (TPosCatAttnHead (VThere (VThere (VThere VHere))) (VThere (VThere (VThere VHere))) VHere PosPrev Causal CatNearestLeft)
                    )
                    -- L3 (s3): shift s2 right by 1 -> slot 7 holds status
                    (TPosCatAttnHead (VThere (VThere (VThere (VThere VHere)))) (VThere (VThere (VThere (VThere VHere)))) VHere PosPrev Causal CatNearestLeft)
                )
                -- L4 (km): combine (s1 = pRole, tok = topTag) via compiled wRoleTag
                (TCatMLP2 (VThere (VThere VHere)) (VThere (VThere (VThere VHere))) (wRoleTag w))
            )
            -- L5 (rawAct): combine (km, s2 = sp) via compiled wSpCheck
            (TCatMLP2 VHere (VThere (VThere VHere)) (wSpCheck w))
        )
        -- L6 (actOut): combine (s3 = status, rawAct) via compiled wStatusAct -> slot 7 holds act
        (TCatMLP2 (VThere (VThere VHere)) VHere (wStatusAct w))

-- | Build the constant-weight 6-layer GoI Interaction Combinator 'LoopedTProgram' controller.
buildGoIControllerTP :: forall {m :: Nat}. GoIWeights m -> LoopedTProgram (VMAlph m) GoIVMCtx
buildGoIControllerTP w = MkLoopedTProgram (MkTProgram (goiControllerLayers w) VHere)

-- | Build the decompiled 6-layer 'LoopedDRASP' counterpart of 'buildGoIControllerTP'.
buildGoIControllerDRASP :: forall {m :: Nat}. GoIWeights m -> LoopedDRASP (VMAlph m) GoIVMCtx
buildGoIControllerDRASP w =
    MkLoopedDRASP
        ( MkDRASPProg
            ( RLSnoc
                ( RLSnoc
                    ( RLSnoc
                        ( RLSnoc
                            ( RLSnoc
                                ( RLSnoc
                                    RLNil
                                    (RSelectAggPos (VThere (VThere VHere)) (VThere (VThere VHere)) VHere PosPrev Causal CatNearestLeft)
                                )
                                (RSelectAggPos (VThere (VThere (VThere VHere))) (VThere (VThere (VThere VHere))) VHere PosPrev Causal CatNearestLeft)
                            )
                            (RSelectAggPos (VThere (VThere (VThere (VThere VHere)))) (VThere (VThere (VThere (VThere VHere)))) VHere PosPrev Causal CatNearestLeft)
                        )
                        (RZipCatTable (VThere (VThere VHere)) (VThere (VThere (VThere VHere))) (wRoleTag w))
                    )
                    (RZipCatTable VHere (VThere (VThere VHere)) (wSpCheck w))
                )
                (RZipCatTable (VThere (VThere VHere)) VHere (wStatusAct w))
            )
            VHere
        )

-- | Program-independent DeltaNet read/write projection bridge for the 8-register GoI VM bus.
goiDeltaBridge :: forall {m :: Nat}. SNat m -> DeltaBridge (VMAlph m) VMRegLen VMMemRows (VMAlph m)
goiDeltaBridge sm =
    MkDeltaBridge
        (goiInjectReads sm)
        (goiLatchRegs sm)
        goiProjBeta
        (goiProjKey sm)
        goiProjVal

{- | Certified analytical weight compiler at rigid alphabet singleton @sk@
(prevents 9x9 table unfolding across '*Compiled' theorem signatures).
-}
compileGoIVMToDeltaLoopedTPAt ::
    forall {m :: Nat}.
    SNat (VMAlph m) ->
    SNat m ->
    Nat ->
    Nat ->
    DeltaLoopedTP (VMAlph m) VMRegLen GoIVMCtx VMMemRows (VMAlph m)
compileGoIVMToDeltaLoopedTPAt sk sm stackBase stackMax =
    MkDeltaLoopedTP
        (SS (SS (SS (SS (SS (SS (SS (SS SZ))))))))
        (buildGoIControllerTP (compileGoIWeightsAt sk stackBase stackMax))
        (goiDeltaBridge sm)

{- | Certified analytical weight compiler for the general-graph GoI Interaction
Combinator VM into a hybrid 'DeltaLoopedTP' (zero gradient descent).
-}
compileGoIVMToDeltaLoopedTP ::
    forall {m :: Nat}.
    SNat m ->
    Nat ->
    Nat ->
    DeltaLoopedTP (VMAlph m) VMRegLen GoIVMCtx VMMemRows (VMAlph m)
compileGoIVMToDeltaLoopedTP sm stackBase stackMax =
    compileGoIVMToDeltaLoopedTPAt (sVMAlph sm) sm stackBase stackMax

-- | Analytical DRASP compiler at rigid alphabet singleton @sk@.
compileGoIVMToDeltaLoopedDRASPAt ::
    forall {m :: Nat}.
    SNat (VMAlph m) ->
    SNat m ->
    Nat ->
    Nat ->
    DeltaLoopedDRASP (VMAlph m) VMRegLen GoIVMCtx VMMemRows (VMAlph m)
compileGoIVMToDeltaLoopedDRASPAt sk sm stackBase stackMax =
    MkDeltaLoopedDRASP
        (SS (SS (SS (SS (SS (SS (SS (SS SZ))))))))
        (buildGoIControllerDRASP (compileGoIWeightsAt sk stackBase stackMax))
        (goiDeltaBridge sm)

-- | Analytical compiler targeting the decompiled 'DeltaLoopedDRASP' representation.
compileGoIVMToDeltaLoopedDRASP ::
    forall {m :: Nat}.
    SNat m ->
    Nat ->
    Nat ->
    DeltaLoopedDRASP (VMAlph m) VMRegLen GoIVMCtx VMMemRows (VMAlph m)
compileGoIVMToDeltaLoopedDRASP sm stackBase stackMax =
    compileGoIVMToDeltaLoopedDRASPAt (sVMAlph sm) sm stackBase stackMax

-- | Decompiling 'buildGoIControllerTP' yields 'buildGoIControllerDRASP' identically.
decompileGoIVMControllerEq ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (w :: GoIWeights m) ->
    decompileLoopedTP (sVMAlph sm) (buildGoIControllerTP w) :~: buildGoIControllerDRASP w
decompileGoIVMControllerEq _ _ = Refl

-- | Compiling 'buildGoIControllerDRASP' yields 'buildGoIControllerTP' identically.
compileGoIVMControllerEq ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (w :: GoIWeights m) ->
    compileLoopedToTP (sVMAlph sm) (buildGoIControllerDRASP w) :~: buildGoIControllerTP w
compileGoIVMControllerEq _ _ = Refl

--------------------------------------------------------------------------------
-- 7. Analytical controller verification and end-to-end VM simulation
--------------------------------------------------------------------------------

-- | Helper: @PosPrev Causal CatNearestLeft@ shifts a length-8 vector right by 1 (duplicating slot 0).
shiftRightVec8 ::
    forall {k :: Nat}.
    foreach (a0 :: Fin k) ->
    foreach (a1 :: Fin k) ->
    foreach (a2 :: Fin k) ->
    foreach (a3 :: Fin k) ->
    foreach (a4 :: Fin k) ->
    foreach (a5 :: Fin k) ->
    foreach (a6 :: Fin k) ->
    foreach (a7 :: Fin k) ->
    tpAttendCatBOS
        CatNearestLeft
        (SS (SS (SS (SS (SS (SS (SS (SS SZ))))))))
        ( maskSel
            Causal
            (SS (SS (SS (SS (SS (SS (SS (SS SZ))))))))
            ( selectPos
                (SS (SS (SS (SS (SS (SS (SS (SS SZ))))))))
                PosPrev
                (indices (SS (SS (SS (SS (SS (SS (SS (SS SZ)))))))))
                (indices (SS (SS (SS (SS (SS (SS (SS (SS SZ)))))))))
            )
        )
        (VCons a0 (VCons a1 (VCons a2 (VCons a3 (VCons a4 (VCons a5 (VCons a6 (VCons a7 VNil))))))))
        :~: VCons a0 (VCons a0 (VCons a1 (VCons a2 (VCons a3 (VCons a4 (VCons a5 (VCons a6 VNil)))))))
shiftRightVec8 _ _ _ _ _ _ _ _ = Refl

-- | Abstract-'SNat' wrapper for 'shiftRightVec8' (keeps outer @sn@ rigid to prevent stacked 8x8 expansion).
shiftRightAtSn ::
    forall {k :: Nat}.
    foreach (sn :: SNat N8) ->
    sn :~: SS (SS (SS (SS (SS (SS (SS (SS SZ))))))) ->
    foreach (a0 :: Fin k) ->
    foreach (a1 :: Fin k) ->
    foreach (a2 :: Fin k) ->
    foreach (a3 :: Fin k) ->
    foreach (a4 :: Fin k) ->
    foreach (a5 :: Fin k) ->
    foreach (a6 :: Fin k) ->
    foreach (a7 :: Fin k) ->
    tpAttendCatBOS
        CatNearestLeft
        sn
        (maskSel Causal sn (selectPos sn PosPrev (indices sn) (indices sn)))
        (VCons a0 (VCons a1 (VCons a2 (VCons a3 (VCons a4 (VCons a5 (VCons a6 (VCons a7 VNil))))))))
        :~: VCons a0 (VCons a0 (VCons a1 (VCons a2 (VCons a3 (VCons a4 (VCons a5 (VCons a6 VNil)))))))
shiftRightAtSn _ Refl = shiftRightVec8

{- | Abstract controller specification certificate: any constant-weight
'LoopedTProgram' satisfying this slot-7 action contract drives the exact GoI VM
inside 'DeltaLoopedTP' without unfolding controller weights across simulation proofs.
-}
data
    GoIControllerSpec
        (m :: Nat)
        (stackBase :: Nat)
        (stackMax :: Nat)
        (sn :: SNat VMRegLen)
        (lp :: LoopedTProgram (VMAlph m) GoIVMCtx)
    where
    MkGoIControllerSpec ::
        forall
            {m :: Nat}
            {stackBase :: Nat}
            {stackMax :: Nat}
            {sn :: SNat VMRegLen}
            {lp :: LoopedTProgram (VMAlph m) GoIVMCtx}.
        ( foreach (bos :: Fin (VMAlph m)) ->
          foreach (cur :: Fin (VMAlph m)) ->
          foreach (w1 :: Fin (VMAlph m)) ->
          foreach (w2 :: Fin (VMAlph m)) ->
          foreach (st :: Fin (VMAlph m)) ->
          foreach (sp :: Fin (VMAlph m)) ->
          foreach (pRole :: Fin (VMAlph m)) ->
          foreach (tag :: Fin (VMAlph m)) ->
          sseqAt
            ( stepLoopedTP
                sn
                lp
                (VCons bos (VCons cur (VCons w1 (VCons w2 (VCons st (VCons sp (VCons pRole (VCons tag VNil))))))))
            )
            (FS (FS (FS (FS (FS (FS (FS FZ)))))))
            :~: goiActionSpec stackBase stackMax st sp pRole tag
        ) ->
        GoIControllerSpec m stackBase stackMax sn lp

-- | Helper: 3-layer MLP2 readout at slot 7 with abstract bus vectors (zero nested-rewrite blowup).
goiMLP3At7 ::
    forall {m :: Nat}.
    foreach (stackBase :: Nat) ->
    foreach (stackMax :: Nat) ->
    foreach (w :: GoIWeights m) ->
    GoIWeightsSpec m stackBase stackMax w ->
    foreach (xIn :: SSeq N8 (Fin (VMAlph m))) ->
    foreach (s1 :: SSeq N8 (Fin (VMAlph m))) ->
    foreach (s2 :: SSeq N8 (Fin (VMAlph m))) ->
    foreach (s3 :: SSeq N8 (Fin (VMAlph m))) ->
    foreach (st :: Fin (VMAlph m)) ->
    foreach (sp :: Fin (VMAlph m)) ->
    foreach (pRole :: Fin (VMAlph m)) ->
    foreach (tag :: Fin (VMAlph m)) ->
    sseqAt xIn (FS (FS (FS (FS (FS (FS (FS FZ))))))) :~: tag ->
    sseqAt s1 (FS (FS (FS (FS (FS (FS (FS FZ))))))) :~: pRole ->
    sseqAt s2 (FS (FS (FS (FS (FS (FS (FS FZ))))))) :~: sp ->
    sseqAt s3 (FS (FS (FS (FS (FS (FS (FS FZ))))))) :~: st ->
    sseqAt
        ( tpApplyMLP2
            (wStatusAct w)
            s3
            (tpApplyMLP2 (wSpCheck w) (tpApplyMLP2 (wRoleTag w) s1 xIn) s2)
        )
        (FS (FS (FS (FS (FS (FS (FS FZ)))))))
        :~: goiActionSpec stackBase stackMax st sp pRole tag
goiMLP3At7 stackBase stackMax w (MkGoIWeightsSpec spRoleTag spSpCheck spStatusAct) xIn s1 s2 s3 st sp pRole tag eqTag eqRole eqSp eqSt =
    step3
        (tpApplyMLP2 (wSpCheck w) (tpApplyMLP2 (wRoleTag w) s1 xIn) s2)
        ( step2
            (tpApplyMLP2 (wRoleTag w) s1 xIn)
            ( trans
                (sseqAtApplyMLP2 (wRoleTag w) s1 xIn (FS (FS (FS (FS (FS (FS (FS FZ))))))))
                (case eqRole of Refl -> case eqTag of Refl -> spRoleTag pRole tag)
            )
        )
  where
    step2 ::
        foreach (km :: SSeq N8 (Fin (VMAlph m))) ->
        sseqAt km (FS (FS (FS (FS (FS (FS (FS FZ))))))) :~: roleTagFn pRole tag ->
        sseqAt (tpApplyMLP2 (wSpCheck w) km s2) (FS (FS (FS (FS (FS (FS (FS FZ)))))))
            :~: spCheckFn stackBase stackMax (roleTagFn pRole tag) sp
    step2 km eqKm =
        trans
            (sseqAtApplyMLP2 (wSpCheck w) km s2 (FS (FS (FS (FS (FS (FS (FS FZ))))))))
            (case eqKm of Refl -> case eqSp of Refl -> spSpCheck (roleTagFn pRole tag) sp)

    step3 ::
        foreach (raw :: SSeq N8 (Fin (VMAlph m))) ->
        sseqAt raw (FS (FS (FS (FS (FS (FS (FS FZ))))))) :~: spCheckFn stackBase stackMax (roleTagFn pRole tag) sp ->
        sseqAt (tpApplyMLP2 (wStatusAct w) s3 raw) (FS (FS (FS (FS (FS (FS (FS FZ)))))))
            :~: goiActionSpec stackBase stackMax st sp pRole tag
    step3 raw eqRaw =
        trans
            (sseqAtApplyMLP2 (wStatusAct w) s3 raw (FS (FS (FS (FS (FS (FS (FS FZ))))))))
            (case eqSt of Refl -> case eqRaw of Refl -> spStatusAct st (spCheckFn stackBase stackMax (roleTagFn pRole tag) sp))

-- | 6-layer controller soundness theorem: 'buildGoIControllerTP' computes 'goiActionSpec' at slot 7.
goiControllerStepSound ::
    forall {m :: Nat}.
    foreach (sn :: SNat N8) ->
    sn :~: SS (SS (SS (SS (SS (SS (SS (SS SZ))))))) ->
    foreach (stackBase :: Nat) ->
    foreach (stackMax :: Nat) ->
    foreach (w :: GoIWeights m) ->
    GoIWeightsSpec m stackBase stackMax w ->
    foreach (bos :: Fin (VMAlph m)) ->
    foreach (cur :: Fin (VMAlph m)) ->
    foreach (w1 :: Fin (VMAlph m)) ->
    foreach (w2 :: Fin (VMAlph m)) ->
    foreach (st :: Fin (VMAlph m)) ->
    foreach (sp :: Fin (VMAlph m)) ->
    foreach (pRole :: Fin (VMAlph m)) ->
    foreach (tag :: Fin (VMAlph m)) ->
    sseqAt
        ( stepLoopedTP
            sn
            (buildGoIControllerTP w)
            (VCons bos (VCons cur (VCons w1 (VCons w2 (VCons st (VCons sp (VCons pRole (VCons tag VNil))))))))
        )
        (FS (FS (FS (FS (FS (FS (FS FZ)))))))
        :~: goiActionSpec stackBase stackMax st sp pRole tag
goiControllerStepSound sn eqSn stackBase stackMax w spec bos cur w1 w2 st sp pRole tag =
    goiMLP3At7
        stackBase
        stackMax
        w
        spec
        (VCons bos (VCons cur (VCons w1 (VCons w2 (VCons st (VCons sp (VCons pRole (VCons tag VNil))))))))
        (tpAttendCatBOS CatNearestLeft sn (maskSel Causal sn (selectPos sn PosPrev (indices sn) (indices sn))) (VCons bos (VCons cur (VCons w1 (VCons w2 (VCons st (VCons sp (VCons pRole (VCons tag VNil)))))))))
        (tpAttendCatBOS CatNearestLeft sn (maskSel Causal sn (selectPos sn PosPrev (indices sn) (indices sn))) (tpAttendCatBOS CatNearestLeft sn (maskSel Causal sn (selectPos sn PosPrev (indices sn) (indices sn))) (VCons bos (VCons cur (VCons w1 (VCons w2 (VCons st (VCons sp (VCons pRole (VCons tag VNil))))))))))
        (tpAttendCatBOS CatNearestLeft sn (maskSel Causal sn (selectPos sn PosPrev (indices sn) (indices sn))) (tpAttendCatBOS CatNearestLeft sn (maskSel Causal sn (selectPos sn PosPrev (indices sn) (indices sn))) (tpAttendCatBOS CatNearestLeft sn (maskSel Causal sn (selectPos sn PosPrev (indices sn) (indices sn))) (VCons bos (VCons cur (VCons w1 (VCons w2 (VCons st (VCons sp (VCons pRole (VCons tag VNil)))))))))))
        st
        sp
        pRole
        tag
        Refl
        (cong (\v -> sseqAt v (FS (FS (FS (FS (FS (FS (FS FZ)))))))) eqS1)
        (cong (\v -> sseqAt v (FS (FS (FS (FS (FS (FS (FS FZ)))))))) eqS2)
        (cong (\v -> sseqAt v (FS (FS (FS (FS (FS (FS (FS FZ)))))))) eqS3)
  where
    eqS1 = shiftRightAtSn sn eqSn bos cur w1 w2 st sp pRole tag
    eqS2 =
        trans
            (cong (\u -> tpAttendCatBOS CatNearestLeft sn (maskSel Causal sn (selectPos sn PosPrev (indices sn) (indices sn))) u) eqS1)
            (shiftRightAtSn sn eqSn bos bos cur w1 w2 st sp pRole)
    eqS3 =
        trans
            (cong (\u -> tpAttendCatBOS CatNearestLeft sn (maskSel Causal sn (selectPos sn PosPrev (indices sn) (indices sn))) u) eqS2)
            (shiftRightAtSn sn eqSn bos bos bos cur w1 w2 st sp)

-- | Package 'goiControllerStepSound' into an opaque 'GoIControllerSpec' certificate for any verified weights @w@.
goiControllerSpecFromWeights ::
    forall {m :: Nat}.
    foreach (stackBase :: Nat) ->
    foreach (stackMax :: Nat) ->
    foreach (w :: GoIWeights m) ->
    GoIWeightsSpec m stackBase stackMax w ->
    GoIControllerSpec m stackBase stackMax (SS (SS (SS (SS (SS (SS (SS (SS SZ)))))))) (buildGoIControllerTP w)
goiControllerSpecFromWeights stackBase stackMax w spec =
    MkGoIControllerSpec (goiControllerStepSound (SS (SS (SS (SS (SS (SS (SS (SS SZ)))))))) Refl stackBase stackMax w spec)

-- | End-to-end controller certificate at rigid alphabet singleton @sk@ (zero table unfolding).
compileGoIControllerSpecAt ::
    forall {m :: Nat}.
    foreach (sk :: SNat (VMAlph m)) ->
    foreach (stackBase :: Nat) ->
    foreach (stackMax :: Nat) ->
    GoIControllerSpec
        m
        stackBase
        stackMax
        (SS (SS (SS (SS (SS (SS (SS (SS SZ))))))))
        (buildGoIControllerTP (compileGoIWeightsAt sk stackBase stackMax))
compileGoIControllerSpecAt sk stackBase stackMax =
    goiControllerSpecFromWeights stackBase stackMax (compileGoIWeightsAt sk stackBase stackMax) (compileGoIWeightsSpecAt sk stackBase stackMax)

-- | End-to-end controller certificate for the analytically compiled weights 'compileGoIWeights'.
compileGoIControllerSpec ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (stackBase :: Nat) ->
    foreach (stackMax :: Nat) ->
    GoIControllerSpec
        m
        stackBase
        stackMax
        (SS (SS (SS (SS (SS (SS (SS (SS SZ))))))))
        (buildGoIControllerTP (compileGoIWeights sm stackBase stackMax))
compileGoIControllerSpec sm stackBase stackMax =
    compileGoIControllerSpecAt (sVMAlph sm) stackBase stackMax

-- | Encode the persistent architectural CPU registers into the 8-slot bus.
encodeVMRegs ::
    forall {m :: Nat} {g :: Nat}.
    SNat m ->
    Nat ->
    VMStatus ->
    Fin g ->
    Nat ->
    SSeq VMRegLen (Fin (VMAlph m))
encodeVMRegs sm g st curPort depth =
    VCons
        (bosTok sm)
        ( VCons
            (embedGraph sm curPort)
            ( VCons
                FZ
                ( VCons
                    FZ
                    (VCons (encodeStatus sm st) (VCons (embedStack sm g depth) (VCons FZ (VCons FZ VNil))))
                )
            )
        )

-- | Write a graph's ports sequentially into a 'DeltaNetMem' starting at index @base@.
loadGraphRows ::
    forall {m :: Nat} {g :: Nat} {n :: Nat}.
    SNat m ->
    Nat ->
    Vec (GoIPort g) n ->
    DeltaNetMem VMMemRows (VMAlph m) ->
    DeltaNetMem VMMemRows (VMAlph m)
loadGraphRows _ _ VNil mem = mem
loadGraphRows sm idx (VCons port rest) mem =
    loadGraphRows sm (Succ idx) rest (deltaWrite (sVMAlph sm) mem (natToFinClamped (sPredAlph sm) idx) (encodePortVec sm port))

-- | Load an arbitrary-topology 'GoIGraph' into columns @0 .. g-1@ of a fresh 'DeltaNetMem'.
loadGraphToDeltaMem ::
    forall {m :: Nat} {g :: Nat}.
    SNat m ->
    GoIGraph g ->
    DeltaNetMem VMMemRows (VMAlph m)
loadGraphToDeltaMem sm graph = loadGraphRows sm Zero graph (deltaInitZero (SS (SS (SS SZ))) (sVMAlph sm))

-- | Push a LIFO 'List StackTag' (head = top of stack) into stack slots @g .. g+d-1@ of 'DeltaNetMem'.
loadStackIntoMem ::
    forall {m :: Nat}.
    SNat m ->
    Nat ->
    List StackTag ->
    DeltaNetMem VMMemRows (VMAlph m) ->
    DeltaNetMem VMMemRows (VMAlph m)
loadStackIntoMem _ _ [] mem = mem
loadStackIntoMem sm g (tag : rest) mem =
    deltaWrite
        (sVMAlph sm)
        (loadStackIntoMem sm g rest mem)
        (embedStack sm g (listLenVM rest))
        (encodeTagVec sm tag)

-- | Load both a 'GoIGraph' and an initial tag stack into one unified 'DeltaNetMem'.
loadVMToDeltaMem ::
    forall {m :: Nat} {g :: Nat}.
    SNat m ->
    Nat ->
    GoIGraph g ->
    List StackTag ->
    DeltaNetMem VMMemRows (VMAlph m)
loadVMToDeltaMem sm g graph stk = loadStackIntoMem sm g stk (loadGraphToDeltaMem sm graph)

-- | Construct the initial 'DeltaState' corresponding to a reference 'GoIVMState'.
loadVMState ::
    forall {m :: Nat} {g :: Nat}.
    SNat m ->
    Nat ->
    GoIGraph g ->
    GoIVMState g ->
    DeltaState (VMAlph m) VMRegLen VMMemRows (VMAlph m)
loadVMState sm g graph (MkGoIVMState st curPort stk) =
    MkDeltaState
        (encodeVMRegs sm g st curPort (listLenVM stk))
        (loadVMToDeltaMem sm g graph stk)

-- | Inductive invariant certifying that DeltaNet columns @g .. g+d-1@ hold the exact LIFO stack @stk@.
data
    StackMatches
        (m :: Nat)
        (sm :: SNat m)
        (g :: Nat)
        (s :: Nat)
        (mem :: DeltaNetMem VMMemRows (VMAlph m))
        (d :: Nat)
        (stk :: List StackTag)
    where
    SMNil ::
        forall {m :: Nat} {sm :: SNat m} {g :: Nat} {s :: Nat} {mem :: DeltaNetMem VMMemRows (VMAlph m)}.
        StackMatches m sm g s mem Zero []
    SMCons ::
        forall
            {m :: Nat}
            {sm :: SNat m}
            {g :: Nat}
            {s :: Nat}
            {mem :: DeltaNetMem VMMemRows (VMAlph m)}
            {d :: Nat}
            {tag :: StackTag}
            {rest :: List StackTag}.
        LE (Succ d) s ->
        sseqAt (deltaRead (sVMAlph sm) mem (embedStack sm g d)) FZ :~: finToSInt (encodeTag sm tag) ->
        StackMatches m sm g s mem d rest ->
        StackMatches m sm g s mem (Succ d) (tag : rest)

-- | Full simulation relation coupling a reference 'GoIVMState' to a concrete 'DeltaState'.
data
    VMRel
        (m :: Nat)
        (sm :: SNat m)
        (g :: Nat)
        (s :: Nat)
        (graph :: GoIGraph g)
        (vmSt :: GoIVMState g)
        (ds :: DeltaState (VMAlph m) VMRegLen VMMemRows (VMAlph m))
    where
    MkVMRel ::
        forall
            {m :: Nat}
            {sm :: SNat m}
            {g :: Nat}
            {s :: Nat}
            {graph :: GoIGraph g}
            {st :: VMStatus}
            {curPort :: Fin g}
            {stk :: List StackTag}
            {regs :: SSeq VMRegLen (Fin (VMAlph m))}
            {mem :: DeltaNetMem VMMemRows (VMAlph m)}.
        regs :~: encodeVMRegs sm g st curPort (listLenVM stk) ->
        (foreach (p :: Fin g) -> deltaRead (sVMAlph sm) mem (embedGraph sm p) :~: encodePortVec sm (sseqAt graph p)) ->
        LE (listLenVM stk) s ->
        StackMatches m sm g s mem (listLenVM stk) stk ->
        VMRel m sm g s graph (MkGoIVMState st curPort stk) (MkDeltaState regs mem)

-- | Readout lemma: 'VMRel' certifies the exact encoded status register in slot 4.
vmRelStatusEq ::
    forall
        {m :: Nat}
        {sm :: SNat m}
        {g :: Nat}
        {s :: Nat}
        {graph :: GoIGraph g}
        {vmSt :: GoIVMState g}
        {ds :: DeltaState (VMAlph m) VMRegLen VMMemRows (VMAlph m)}.
    VMRel m sm g s graph vmSt ds ->
    sseqAt (deltaStateRegs ds) (FS (FS (FS (FS FZ)))) :~: encodeStatus sm (vmStateStatus vmSt)
vmRelStatusEq (MkVMRel eqRegs _ _ _) =
    case eqRegs of
        Refl -> Refl

-- | Readout lemma: 'VMRel' certifies the exact encoded active port register in slot 1.
vmRelPortEq ::
    forall
        {m :: Nat}
        {sm :: SNat m}
        {g :: Nat}
        {s :: Nat}
        {graph :: GoIGraph g}
        {vmSt :: GoIVMState g}
        {ds :: DeltaState (VMAlph m) VMRegLen VMMemRows (VMAlph m)}.
    VMRel m sm g s graph vmSt ds ->
    sseqAt (deltaStateRegs ds) (FS FZ) :~: embedGraph sm (vmStatePort vmSt)
vmRelPortEq (MkVMRel eqRegs _ _ _) =
    case eqRegs of
        Refl -> Refl

-- | Readout lemma: 'VMRel' certifies the exact encoded stack pointer register in slot 5.
vmRelSpEq ::
    forall
        {m :: Nat}
        {sm :: SNat m}
        {g :: Nat}
        {s :: Nat}
        {graph :: GoIGraph g}
        {vmSt :: GoIVMState g}
        {ds :: DeltaState (VMAlph m) VMRegLen VMMemRows (VMAlph m)}.
    VMRel m sm g s graph vmSt ds ->
    sseqAt (deltaStateRegs ds) (FS (FS (FS (FS (FS FZ))))) :~: embedStack sm g (listLenVM (vmStateStack vmSt))
vmRelSpEq (MkVMRel eqRegs _ _ _) =
    case eqRegs of
        Refl -> Refl

-- | Helper: every stack address @g + d@ is distinct from every graph address @p :: Fin g@.
stackNeGraph ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (g :: Nat) ->
    foreach (s :: Nat) ->
    LE (Succ (plus g s)) (VMPredAlph m) ->
    foreach (d :: Nat) ->
    LE d s ->
    foreach (p :: Fin g) ->
    eqFin (embedStack sm g d) (embedGraph sm p) :~: False
stackNeGraph sm g s capOk d leD p =
    let ltP :: LTNat (finToNatVM p) g
        ltP = finToNatLT p
        ltPGd :: LTNat (finToNatVM p) (plus g d)
        ltPGd = leTrans ltP (lePlusL g d)
        leGdPred :: LE (plus g d) (VMPredAlph m)
        leGdPred = leTrans (leSuccR (lePlusMonoR g d s leD)) capOk
        lePPred :: LE (finToNatVM p) (VMPredAlph m)
        lePPred = leTrans (leSuccR (leRefl (finToNatVM p))) (leTrans ltPGd leGdPred)
     in trans
            (eqFinSym (embedStack sm g d) (embedGraph sm p))
            ( trans
                (eqFinEqNat (embedGraph sm p) (embedStack sm g d))
                ( case finToNatClampedLE (sPredAlph sm) (finToNatVM p) lePPred of
                    Refl ->
                        case finToNatClampedLE (sPredAlph sm) (plus g d) leGdPred of
                            Refl -> eqNatLTFalse (finToNatVM p) (plus g d) ltPGd
                )
            )

-- | Helper: writing stack column @g + w@ (with @d <= w <= s@) preserves all lower stack frames @0 .. d-1@.
stackMatchesPreserveWrite ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (g :: Nat) ->
    foreach (s :: Nat) ->
    LE (Succ (plus g s)) (VMPredAlph m) ->
    foreach (mem :: DeltaNetMem VMMemRows (VMAlph m)) ->
    foreach (w :: Nat) ->
    foreach (d :: Nat) ->
    foreach (stk :: List StackTag) ->
    LE d w ->
    LE w s ->
    foreach (v :: Vec SInt VMMemRows) ->
    StackMatches m sm g s mem d stk ->
    StackMatches m sm g s (deltaWrite (sVMAlph sm) mem (embedStack sm g w) v) d stk
stackMatchesPreserveWrite _ _ _ _ _ _ Zero [] _ _ _ SMNil = SMNil
stackMatchesPreserveWrite sm g s capOk mem w (Succ d') (_ : rest) leDW leWS v (SMCons leD' topEq restM) =
    let leJPred :: LE (plus g d') (VMPredAlph m)
        leJPred = leTrans (leSuccR (lePlusMonoR g d' s (leTrans (leSuccR (leRefl d')) leD'))) capOk
        leWPred :: LE (plus g w) (VMPredAlph m)
        leWPred = leTrans (leSuccR (lePlusMonoR g w s leWS)) capOk
        ltJW :: LTNat (plus g d') (plus g w)
        ltJW = case plusSucc g d' of Refl -> lePlusMonoR g (Succ d') w leDW
        neWJ :: eqFin (embedStack sm g w) (embedStack sm g d') :~: False
        neWJ =
            trans
                (eqFinSym (embedStack sm g w) (embedStack sm g d'))
                ( trans
                    (eqFinEqNat (embedStack sm g d') (embedStack sm g w))
                    ( case finToNatClampedLE (sPredAlph sm) (plus g d') leJPred of
                        Refl ->
                            case finToNatClampedLE (sPredAlph sm) (plus g w) leWPred of
                                Refl -> eqNatLTFalse (plus g d') (plus g w) ltJW
                    )
                )
     in SMCons
            leD'
            ( trans
                (cong (\vec -> sseqAt vec FZ) (deltaReadWriteOther s3VM (sVMAlph sm) mem (embedStack sm g w) (embedStack sm g d') neWJ v))
                topEq
            )
            (stackMatchesPreserveWrite sm g s capOk mem w d' rest (leTrans (leSuccR (leRefl d')) leDW) leWS v restM)

-- | Helper: reading column @idx + offset@ after 'loadGraphRows' returns the stored port vector.
loadGraphRowsRead ::
    forall {m :: Nat} {g :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (n :: Nat) ->
    foreach (idx :: Nat) ->
    foreach (ports :: Vec (GoIPort g) n) ->
    LE (plus idx n) (VMPredAlph m) ->
    foreach (mem :: DeltaNetMem VMMemRows (VMAlph m)) ->
    foreach (i :: Fin n) ->
    deltaRead
        (sVMAlph sm)
        (loadGraphRows sm idx ports mem)
        (natToFinClamped (sPredAlph sm) (plus idx (finToNatVM i)))
        :~: encodePortVec sm (sseqAt ports i)
loadGraphRowsRead _ Zero _ VNil _ _ i = case i of {}
loadGraphRowsRead sm (Succ n') idx (VCons port rest) leBound mem FZ =
    case plusZero idx of
        Refl ->
            trans
                ( loadGraphRowsPreserveLower
                    sm
                    n'
                    (Succ idx)
                    rest
                    (case plusSucc idx n' of Refl -> leBound)
                    (deltaWrite (sVMAlph sm) mem (natToFinClamped (sPredAlph sm) idx) (encodePortVec sm port))
                    idx
                    (leRefl (Succ idx))
                )
                (deltaReadWriteSame s3VM (sVMAlph sm) mem (natToFinClamped (sPredAlph sm) idx) (encodePortVec sm port))
loadGraphRowsRead sm (Succ n') idx (VCons port rest) leBound mem (FS j) =
    case plusSucc idx (finToNatVM j) of
        Refl ->
            loadGraphRowsRead
                sm
                n'
                (Succ idx)
                rest
                (case plusSucc idx n' of Refl -> leBound)
                (deltaWrite (sVMAlph sm) mem (natToFinClamped (sPredAlph sm) idx) (encodePortVec sm port))
                j

-- | Helper: 'loadGraphRows' starting at @idx@ preserves every column strictly below @idx@.
loadGraphRowsPreserveLower ::
    forall {m :: Nat} {g :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (n :: Nat) ->
    foreach (idx :: Nat) ->
    foreach (ports :: Vec (GoIPort g) n) ->
    LE (plus idx n) (VMPredAlph m) ->
    foreach (mem :: DeltaNetMem VMMemRows (VMAlph m)) ->
    foreach (target :: Nat) ->
    LTNat target idx ->
    deltaRead
        (sVMAlph sm)
        (loadGraphRows sm idx ports mem)
        (natToFinClamped (sPredAlph sm) target)
        :~: deltaRead (sVMAlph sm) mem (natToFinClamped (sPredAlph sm) target)
loadGraphRowsPreserveLower _ Zero _ VNil _ _ _ _ = Refl
loadGraphRowsPreserveLower sm (Succ n') idx (VCons port rest) leBound mem target ltTI =
    let leIdxPred :: LE idx (VMPredAlph m)
        leIdxPred = leTrans (lePlusL idx (Succ n')) leBound
        leTgtPred :: LE target (VMPredAlph m)
        leTgtPred = leTrans (leSuccR (leRefl target)) (leTrans ltTI leIdxPred)
        neIdxTgt :: eqFin (natToFinClamped (sPredAlph sm) idx) (natToFinClamped (sPredAlph sm) target) :~: False
        neIdxTgt =
            trans
                (eqFinSym (natToFinClamped (sPredAlph sm) idx) (natToFinClamped (sPredAlph sm) target))
                ( trans
                    (eqFinEqNat (natToFinClamped (sPredAlph sm) target) (natToFinClamped (sPredAlph sm) idx))
                    ( case finToNatClampedLE (sPredAlph sm) target leTgtPred of
                        Refl ->
                            case finToNatClampedLE (sPredAlph sm) idx leIdxPred of
                                Refl -> eqNatLTFalse target idx ltTI
                    )
                )
     in trans
            ( loadGraphRowsPreserveLower
                sm
                n'
                (Succ idx)
                rest
                (case plusSucc idx n' of Refl -> leBound)
                (deltaWrite (sVMAlph sm) mem (natToFinClamped (sPredAlph sm) idx) (encodePortVec sm port))
                target
                (leSuccR ltTI)
            )
            (deltaReadWriteOther s3VM (sVMAlph sm) mem (natToFinClamped (sPredAlph sm) idx) (natToFinClamped (sPredAlph sm) target) neIdxTgt (encodePortVec sm port))

-- | Helper: 'loadStackIntoMem' preserves every graph port @p :: Fin g@ and builds 'StackMatches'.
loadStackProof ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (g :: Nat) ->
    foreach (s :: Nat) ->
    LE (Succ (plus g s)) (VMPredAlph m) ->
    foreach (graph :: GoIGraph g) ->
    foreach (mem :: DeltaNetMem VMMemRows (VMAlph m)) ->
    (foreach (p :: Fin g) -> deltaRead (sVMAlph sm) mem (embedGraph sm p) :~: encodePortVec sm (sseqAt graph p)) ->
    foreach (stk :: List StackTag) ->
    LE (listLenVM stk) s ->
    foreach (st :: VMStatus) ->
    foreach (curPort :: Fin g) ->
    VMRel m sm g s graph (MkGoIVMState st curPort stk) (MkDeltaState (encodeVMRegs sm g st curPort (listLenVM stk)) (loadStackIntoMem sm g stk mem))
loadStackProof _ _ _ _ _ _ graphOk [] _ _ _ =
    MkVMRel Refl graphOk LEZero SMNil
loadStackProof sm g s capOk graph mem graphOk (tag : rest) leLen st curPort =
    case loadStackProof sm g s capOk graph mem graphOk rest (leTrans (leSuccR (leRefl (listLenVM rest))) leLen) st curPort of
        MkVMRel _ graphRest _ stkRest ->
            let memRest = loadStackIntoMem sm g rest mem
                d = listLenVM rest
                leDS :: LE d s
                leDS = leTrans (leSuccR (leRefl d)) leLen
                graphNext ::
                    foreach (p :: Fin g) ->
                    deltaRead (sVMAlph sm) (deltaWrite (sVMAlph sm) memRest (embedStack sm g d) (encodeTagVec sm tag)) (embedGraph sm p)
                        :~: encodePortVec sm (sseqAt graph p)
                graphNext p =
                    trans
                        (deltaReadWriteOther s3VM (sVMAlph sm) memRest (embedStack sm g d) (embedGraph sm p) (stackNeGraph sm g s capOk d leDS p) (encodeTagVec sm tag))
                        (graphRest p)
                topEq =
                    cong
                        (\vec -> sseqAt vec FZ)
                        (deltaReadWriteSame s3VM (sVMAlph sm) memRest (embedStack sm g d) (encodeTagVec sm tag))
                stkNext =
                    SMCons
                        leLen
                        topEq
                        (stackMatchesPreserveWrite sm g s capOk memRest d d rest (leRefl d) leDS (encodeTagVec sm tag) stkRest)
             in MkVMRel Refl graphNext leLen stkNext

-- | Initial loading soundness: 'loadVMState' always establishes 'VMRel' for any graph and bounded initial stack.
loadVMStateRel ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (g :: Nat) ->
    foreach (s :: Nat) ->
    LE (Succ (plus g s)) (VMPredAlph m) ->
    foreach (graph :: GoIGraph g) ->
    foreach (vmSt :: GoIVMState g) ->
    LE (listLenVM (vmStateStack vmSt)) s ->
    VMRel m sm g s graph vmSt (loadVMState sm g graph vmSt)
loadVMStateRel sm g s capOk graph (MkGoIVMState st curPort stk) leLen =
    let leGPred :: LE g (VMPredAlph m)
        leGPred = leTrans (leSuccR (lePlusL g s)) capOk
        graphLoaded ::
            foreach (p :: Fin g) ->
            deltaRead (sVMAlph sm) (loadGraphToDeltaMem sm graph) (embedGraph sm p) :~: encodePortVec sm (sseqAt graph p)
        graphLoaded p = loadGraphRowsRead sm g Zero graph leGPred (deltaInitZero (SS (SS (SS SZ))) (sVMAlph sm)) p
     in loadStackProof sm g s capOk graph (loadGraphToDeltaMem sm graph) graphLoaded stk leLen st curPort

-- | Helper: decode the fetched 'PortRole' from DeltaNet RAM via 'sIntToFinRoundTrip'.
decodeFetchedPort ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (g :: Nat) ->
    foreach (d :: Nat) ->
    foreach (st :: VMStatus) ->
    foreach (mem :: DeltaNetMem VMMemRows (VMAlph m)) ->
    foreach (p :: Fin g) ->
    foreach (pRole :: PortRole) ->
    foreach (w1 :: Fin g) ->
    foreach (w2 :: Fin g) ->
    deltaRead (sVMAlph sm) mem (embedGraph sm p)
        :~: VCons (finToSInt (encodeRole sm pRole)) (VCons (finToSInt (embedGraph sm w1)) (VCons (finToSInt (embedGraph sm w2)) VNil)) ->
    goiInjectReads sm (encodeVMRegs sm g st p d) mem
        :~: VCons
                (bosTok sm)
                ( VCons
                    (embedGraph sm p)
                    ( VCons
                        (embedGraph sm w1)
                        ( VCons
                            (embedGraph sm w2)
                            ( VCons
                                (encodeStatus sm st)
                                ( VCons
                                    (embedStack sm g d)
                                    ( VCons
                                        (encodeRole sm pRole)
                                        (VCons (sIntToTagFin sm (sseqAt (deltaRead (sVMAlph sm) mem (predFin (embedStack sm g d))) FZ)) VNil)
                                    )
                                )
                            )
                        )
                    )
                )
decodeFetchedPort sm _ _ _ _ _ pRole w1 w2 eqCell =
    case eqCell of
        Refl ->
            case sIntToFinRoundTrip (sPredAlph sm) (encodeRole sm pRole) of
                Refl ->
                    case sIntToFinRoundTrip (sPredAlph sm) (embedGraph sm w1) of
                        Refl ->
                            case sIntToFinRoundTrip (sPredAlph sm) (embedGraph sm w2) of
                                Refl -> Refl

-- | Helper: clamp a Peano natural into a tag code in @0..4@.
natToTagFin :: forall {m :: Nat}. SNat m -> Nat -> Fin (VMAlph m)
natToTagFin _ Zero = FZ
natToTagFin _ (Succ Zero) = FS FZ
natToTagFin _ (Succ (Succ Zero)) = FS (FS FZ)
natToTagFin _ (Succ (Succ (Succ Zero))) = FS (FS (FS FZ))
natToTagFin _ (Succ (Succ (Succ (Succ _)))) = FS (FS (FS (FS FZ)))

-- | Decode a DeltaNet stack-slot scalar into a bounded tag code in @0..4@ (always distinct from @bosTok sm@).
sIntToTagFin :: forall {m :: Nat}. SNat m -> SInt -> Fin (VMAlph m)
sIntToTagFin sm (SP n) = natToTagFin sm n
sIntToTagFin _ (SN _) = FZ

-- | 'sIntToTagFin' recovers every encoded 'StackTag' identically.
sIntToTagFinRoundTrip ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (tag :: StackTag) ->
    sIntToTagFin sm (finToSInt (encodeTag sm tag)) :~: encodeTag sm tag
sIntToTagFinRoundTrip _ TagConL = Refl
sIntToTagFinRoundTrip _ TagConR = Refl
sIntToTagFinRoundTrip _ TagDupL = Refl
sIntToTagFinRoundTrip _ TagDupR = Refl

-- | 'sIntToTagFin' always returns a value in @0..4@, strictly below @bosTok sm@.
sIntToTagFinNeBos ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (x :: SInt) ->
    eqFin (sIntToTagFin sm x) (bosTok sm) :~: False
sIntToTagFinNeBos _ (SP Zero) = Refl
sIntToTagFinNeBos _ (SP (Succ Zero)) = Refl
sIntToTagFinNeBos _ (SP (Succ (Succ Zero))) = Refl
sIntToTagFinNeBos _ (SP (Succ (Succ (Succ Zero)))) = Refl
sIntToTagFinNeBos _ (SP (Succ (Succ (Succ (Succ _))))) = Refl
sIntToTagFinNeBos _ (SN _) = Refl

-- | Helper assembling the 8-slot injected bus from fetched graph-cell and stack-top vectors (let-free for checked equations).
goiInjectReadsWith ::
    forall {m :: Nat}.
    SNat m ->
    Fin (VMAlph m) ->
    Fin (VMAlph m) ->
    Fin (VMAlph m) ->
    Vec SInt VMMemRows ->
    Vec SInt VMMemRows ->
    SSeq VMRegLen (Fin (VMAlph m))
goiInjectReadsWith sm curPort st sp cellVec stkVec =
    VCons
        (bosTok sm)
        ( VCons
            curPort
            ( VCons
                (sIntToFin (sPredAlph sm) (sseqAt cellVec (FS FZ)))
                ( VCons
                    (sIntToFin (sPredAlph sm) (sseqAt cellVec (FS (FS FZ))))
                    ( VCons
                        st
                        ( VCons
                            sp
                            ( VCons
                                (sIntToFin (sPredAlph sm) (sseqAt cellVec FZ))
                                (VCons (sIntToTagFin sm (sseqAt stkVec FZ)) VNil)
                            )
                        )
                    )
                )
            )
        )

-- | Helper: top-level DeltaNet read-injection projection for 'goiDeltaBridge'.
goiInjectReads ::
    forall {m :: Nat}.
    SNat m ->
    SSeq VMRegLen (Fin (VMAlph m)) ->
    DeltaNetMem VMMemRows (VMAlph m) ->
    SSeq VMRegLen (Fin (VMAlph m))
goiInjectReads sm regs mem =
    goiInjectReadsWith
        sm
        (sseqAt regs (FS FZ))
        (sseqAt regs (FS (FS (FS (FS FZ)))))
        (sseqAt regs (FS (FS (FS (FS (FS FZ))))))
        (deltaRead (sVMAlph sm) mem (sseqAt regs (FS FZ)))
        (deltaRead (sVMAlph sm) mem (predFin (sseqAt regs (FS (FS (FS (FS (FS FZ))))))))

-- | Helper: top-level register latch for 'goiDeltaBridge'.
goiLatchRegs ::
    forall {m :: Nat}.
    SNat m ->
    SSeq VMRegLen (Fin (VMAlph m)) ->
    SSeq VMRegLen (Fin (VMAlph m)) ->
    SSeq VMRegLen (Fin (VMAlph m))
goiLatchRegs sm inBus tpOut =
    VCons
        (bosTok sm)
        ( VCons
            ( nextAddrSpec
                (sseqAt inBus (FS FZ))
                (sseqAt inBus (FS (FS FZ)))
                (sseqAt inBus (FS (FS (FS FZ))))
                (sseqAt tpOut (FS (FS (FS (FS (FS (FS (FS FZ))))))))
            )
            ( VCons
                FZ
                ( VCons
                    FZ
                    ( VCons
                        ( nextStatusFn
                            (sseqAt inBus (FS (FS (FS (FS FZ)))))
                            (sseqAt tpOut (FS (FS (FS (FS (FS (FS (FS FZ))))))))
                        )
                        ( VCons
                            ( nextSpFn
                                sm
                                (sseqAt inBus (FS (FS (FS (FS (FS FZ))))))
                                (sseqAt tpOut (FS (FS (FS (FS (FS (FS (FS FZ))))))))
                            )
                            (VCons FZ (VCons FZ VNil))
                        )
                    )
                )
            )
        )

-- | Helper: top-level write-gate projection @beta in {0, 1}@ for 'goiDeltaBridge'.
goiProjBeta ::
    forall {m :: Nat}.
    SSeq VMRegLen (Fin (VMAlph m)) ->
    SSeq VMRegLen (Fin (VMAlph m)) ->
    SInt
goiProjBeta _ tpOut =
    finToSInt (actToWriteEnFn (sseqAt tpOut (FS (FS (FS (FS (FS (FS (FS FZ)))))))))

-- | Helper: top-level orthogonal write-key projection @e_{sp}@ for 'goiDeltaBridge'.
goiProjKey ::
    forall {m :: Nat}.
    SNat m ->
    SSeq VMRegLen (Fin (VMAlph m)) ->
    SSeq VMRegLen (Fin (VMAlph m)) ->
    Vec SInt (VMAlph m)
goiProjKey sm inBus _ = oneHotKey (sVMAlph sm) (sseqAt inBus (FS (FS (FS (FS (FS FZ))))))

-- | Helper: top-level write-value projection @[writeTag, 0, 0]@ for 'goiDeltaBridge'.
goiProjVal ::
    forall {m :: Nat}.
    SSeq VMRegLen (Fin (VMAlph m)) ->
    SSeq VMRegLen (Fin (VMAlph m)) ->
    Vec SInt VMMemRows
goiProjVal inBus _ =
    VCons
        (finToSInt (roleToTagFn (sseqAt inBus (FS (FS (FS (FS (FS (FS FZ)))))))))
        (VCons (SP Zero) (VCons (SP Zero) VNil))

-- | Helper: advancing @embedStack sm g d@ via 'succFin' yields @embedStack sm g (Succ d)@.
succEmbedStack ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (g :: Nat) ->
    foreach (s :: Nat) ->
    LE (Succ (plus g s)) (VMPredAlph m) ->
    foreach (d :: Nat) ->
    LE (Succ d) s ->
    succFin (sPredAlph sm) (embedStack sm g d) :~: embedStack sm g (Succ d)
succEmbedStack sm g s capOk d leSD =
    let leBound :: LE (Succ (plus g d)) (VMPredAlph m)
        leBound =
            case plusSucc g d of
                Refl -> leTrans (leSuccR (lePlusMonoR g (Succ d) s leSD)) capOk
     in case plusSucc g d of
            Refl -> succFinClamped (sPredAlph sm) (plus g d) leBound

-- | Helper: decrementing @embedStack sm g (Succ d)@ via 'predFin' yields @embedStack sm g d@.
predEmbedStack ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (g :: Nat) ->
    foreach (s :: Nat) ->
    LE (Succ (plus g s)) (VMPredAlph m) ->
    foreach (d :: Nat) ->
    LE (Succ d) s ->
    predFin (embedStack sm g (Succ d)) :~: embedStack sm g d
predEmbedStack sm g s capOk d leSD =
    let leBound :: LE (Succ (plus g d)) (VMPredAlph m)
        leBound =
            case plusSucc g d of
                Refl -> leTrans (leSuccR (lePlusMonoR g (Succ d) s leSD)) capOk
     in case plusSucc g d of
            Refl -> predFinSuccClamped (sPredAlph sm) (plus g d) leBound

-- | Helper: @finToNat (embedStack sm g d) :~: plus g d@ when @d <= s@.
finToNatEmbedStack ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (g :: Nat) ->
    foreach (s :: Nat) ->
    LE (Succ (plus g s)) (VMPredAlph m) ->
    foreach (d :: Nat) ->
    LE d s ->
    finToNatVM (embedStack sm g d) :~: plus g d
finToNatEmbedStack sm g s capOk d leD =
    finToNatClampedLE (sPredAlph sm) (plus g d) (leTrans (leSuccR (lePlusMonoR g d s leD)) capOk)

-- | Helper: @ltNat g (plus g (Succ d)) :~: True@.
ltNatPlusSucc :: foreach (g :: Nat) -> foreach (d :: Nat) -> ltNat g (plus g (Succ d)) :~: True
ltNatPlusSucc Zero _ = Refl
ltNatPlusSucc (Succ g') d = ltNatPlusSucc g' d

-- | Helper: @ltNat g (plus g Zero) :~: False@.
ltNatPlusZero :: foreach (g :: Nat) -> ltNat g (plus g Zero) :~: False
ltNatPlusZero g =
    case plusZero g of
        Refl -> ltNatRefl g

-- | Helper: push-step simulation shared across 'RConAux1', 'RConAux2', 'RDupAux1', 'RDupAux2'.
simPushStep ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (g :: Nat) ->
    foreach (s :: Nat) ->
    LE (Succ (plus g s)) (VMPredAlph m) ->
    foreach (sn :: SNat VMRegLen) ->
    foreach (lp :: LoopedTProgram (VMAlph m) GoIVMCtx) ->
    GoIControllerSpec m g (plus g s) sn lp ->
    foreach (graph :: GoIGraph g) ->
    foreach (p :: Fin g) ->
    foreach (pRole :: PortRole) ->
    foreach (w1 :: Fin g) ->
    foreach (w2 :: Fin g) ->
    foreach (tag :: StackTag) ->
    foreach (stk :: List StackTag) ->
    foreach (mem :: DeltaNetMem VMMemRows (VMAlph m)) ->
    roleTagFn (encodeRole sm pRole) (sIntToTagFin sm (sseqAt (deltaRead (sVMAlph sm) mem (predFin (embedStack sm g (listLenVM stk)))) FZ)) :~: FS (FS (FS (FS FZ))) ->
    roleToTagFn (encodeRole sm pRole) :~: (encodeTag sm tag) ->
    deltaRead (sVMAlph sm) mem (embedGraph sm p)
        :~: VCons (finToSInt (encodeRole sm pRole)) (VCons (finToSInt (embedGraph sm w1)) (VCons (finToSInt (embedGraph sm w2)) VNil)) ->
    (foreach (q :: Fin g) -> deltaRead (sVMAlph sm) mem (embedGraph sm q) :~: encodePortVec sm (sseqAt graph q)) ->
    LE (listLenVM stk) s ->
    StackMatches m sm g s mem (listLenVM stk) stk ->
    VMRel
        m
        sm
        g
        s
        graph
        (stepGoIPush (ltNat (listLenVM stk) s) p w1 tag stk)
        ( stepDeltaLoopedTP
            (MkDeltaLoopedTP sn lp (goiDeltaBridge sm))
            (MkDeltaState (encodeVMRegs sm g VMRun p (listLenVM stk)) mem)
        )
simPushStep sm g s capOk sn lp (MkGoIControllerSpec stepCtrl) graph p pRole w1 w2 tag stk mem eqRT eqTag eqCell graphOk leLen stkOk =
    go
        (ltNat (listLenVM stk) s)
        Refl
        (decodeFetchedPort sm g (listLenVM stk) VMRun mem p pRole w1 w2 eqCell)
        (trans (cong (\n -> ltNat n (plus g s)) (finToNatEmbedStack sm g s capOk (listLenVM stk) leLen)) (ltNatPlusL g (listLenVM stk) s))
  where
    go ::
        foreach (b :: Bool) ->
        ltNat (listLenVM stk) s :~: b ->
        goiInjectReads sm (encodeVMRegs sm g VMRun p (listLenVM stk)) mem
            :~: VCons
                    (bosTok sm)
                    ( VCons
                        (embedGraph sm p)
                        ( VCons
                            (embedGraph sm w1)
                            ( VCons
                                (embedGraph sm w2)
                                ( VCons
                                    FZ
                                    ( VCons
                                        (embedStack sm g (listLenVM stk))
                                        ( VCons
                                            (encodeRole sm pRole)
                                            (VCons (sIntToTagFin sm (sseqAt (deltaRead (sVMAlph sm) mem (predFin (embedStack sm g (listLenVM stk)))) FZ)) VNil)
                                        )
                                    )
                                )
                            )
                        )
                    ) ->
        ltNat (finToNatVM (embedStack sm g (listLenVM stk))) (plus g s) :~: ltNat (listLenVM stk) s ->
        VMRel
            m
            sm
            g
            s
            graph
            (stepGoIPush b p w1 tag stk)
            ( stepDeltaLoopedTP
                (MkDeltaLoopedTP sn lp (goiDeltaBridge sm))
                (MkDeltaState (encodeVMRegs sm g VMRun p (listLenVM stk)) mem)
            )
    go True eqB eqInj eqLt =
        let leSD :: LE (Succ (listLenVM stk)) s
            leSD = leFromLtNatTrue (listLenVM stk) s eqB
            eqAct ::
                goiActionSpec
                    g
                    (plus g s)
                    FZ
                    (embedStack sm g (listLenVM stk))
                    (encodeRole sm pRole)
                    (sIntToTagFin sm (sseqAt (deltaRead (sVMAlph sm) mem (predFin (embedStack sm g (listLenVM stk)))) FZ))
                    :~: FS (FS (FS FZ))
            eqAct =
                case eqRT of
                    Refl ->
                        case trans eqLt eqB of
                            Refl -> Refl
            eqSuccSp :: nextSpFn sm (embedStack sm g (listLenVM stk)) (FS (FS (FS FZ))) :~: embedStack sm g (Succ (listLenVM stk))
            eqSuccSp = succEmbedStack sm g s capOk (listLenVM stk) leSD
         in case eqInj of
                Refl ->
                    case trans
                        ( stepCtrl
                            (bosTok sm)
                            (embedGraph sm p)
                            (embedGraph sm w1)
                            (embedGraph sm w2)
                            FZ
                            (embedStack sm g (listLenVM stk))
                            (encodeRole sm pRole)
                            (sIntToTagFin sm (sseqAt (deltaRead (sVMAlph sm) mem (predFin (embedStack sm g (listLenVM stk)))) FZ))
                        )
                        eqAct of
                        Refl ->
                            case eqSuccSp of
                                Refl ->
                                    case eqTag of
                                        Refl ->
                                            case deltaGatedUpdateOne mem (oneHotKey (sVMAlph sm) (embedStack sm g (listLenVM stk))) (encodeTagVec sm tag) of
                                                Refl ->
                                                    MkVMRel
                                                        Refl
                                                        ( \q ->
                                                            trans
                                                                ( deltaReadWriteOther
                                                                    (SS (SS (SS SZ)))
                                                                    (sVMAlph sm)
                                                                    mem
                                                                    (embedStack sm g (listLenVM stk))
                                                                    (embedGraph sm q)
                                                                    (stackNeGraph sm g s capOk (listLenVM stk) leLen q)
                                                                    (encodeTagVec sm tag)
                                                                )
                                                                (graphOk q)
                                                        )
                                                        leSD
                                                        ( SMCons
                                                            leSD
                                                            ( cong
                                                                (\vec -> sseqAt vec FZ)
                                                                (deltaReadWriteSame (SS (SS (SS SZ))) (sVMAlph sm) mem (embedStack sm g (listLenVM stk)) (encodeTagVec sm tag))
                                                            )
                                                            ( stackMatchesPreserveWrite
                                                                sm
                                                                g
                                                                s
                                                                capOk
                                                                mem
                                                                (listLenVM stk)
                                                                (listLenVM stk)
                                                                stk
                                                                (leRefl (listLenVM stk))
                                                                leLen
                                                                (encodeTagVec sm tag)
                                                                stkOk
                                                            )
                                                        )
    go False eqB eqInj eqLt =
        let eqAct ::
                goiActionSpec
                    g
                    (plus g s)
                    FZ
                    (embedStack sm g (listLenVM stk))
                    (encodeRole sm pRole)
                    (sIntToTagFin sm (sseqAt (deltaRead (sVMAlph sm) mem (predFin (embedStack sm g (listLenVM stk)))) FZ))
                    :~: FS (FS FZ)
            eqAct =
                case eqRT of
                    Refl ->
                        case trans eqLt eqB of
                            Refl -> Refl
         in case eqInj of
                Refl ->
                    case trans
                        ( stepCtrl
                            (bosTok sm)
                            (embedGraph sm p)
                            (embedGraph sm w1)
                            (embedGraph sm w2)
                            FZ
                            (embedStack sm g (listLenVM stk))
                            (encodeRole sm pRole)
                            (sIntToTagFin sm (sseqAt (deltaRead (sVMAlph sm) mem (predFin (embedStack sm g (listLenVM stk)))) FZ))
                        )
                        eqAct of
                        Refl ->
                            case deltaGatedUpdateZero
                                mem
                                (oneHotKey (sVMAlph sm) (embedStack sm g (listLenVM stk)))
                                (VCons (finToSInt (roleToTagFn (encodeRole sm pRole))) (VCons (SP Zero) (VCons (SP Zero) VNil))) of
                                Refl -> MkVMRel Refl graphOk leLen stkOk

-- | Helper: no-write step simulation (used for halt, 'RExit', 'REra', and pop/mismatch).
simNoWriteStep ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (g :: Nat) ->
    foreach (s :: Nat) ->
    LE (Succ (plus g s)) (VMPredAlph m) ->
    foreach (sn :: SNat VMRegLen) ->
    foreach (lp :: LoopedTProgram (VMAlph m) GoIVMCtx) ->
    GoIControllerSpec m g (plus g s) sn lp ->
    foreach (graph :: GoIGraph g) ->
    foreach (st :: VMStatus) ->
    foreach (p :: Fin g) ->
    foreach (pRole :: PortRole) ->
    foreach (w1 :: Fin g) ->
    foreach (w2 :: Fin g) ->
    foreach (stk :: List StackTag) ->
    foreach (mem :: DeltaNetMem VMMemRows (VMAlph m)) ->
    foreach (st' :: VMStatus) ->
    foreach (p' :: Fin g) ->
    foreach (stk' :: List StackTag) ->
    foreach (act :: Fin (VMAlph m)) ->
    deltaRead (sVMAlph sm) mem (embedGraph sm p)
        :~: VCons (finToSInt (encodeRole sm pRole)) (VCons (finToSInt (embedGraph sm w1)) (VCons (finToSInt (embedGraph sm w2)) VNil)) ->
    (foreach (q :: Fin g) -> deltaRead (sVMAlph sm) mem (embedGraph sm q) :~: encodePortVec sm (sseqAt graph q)) ->
    LE (listLenVM stk) s ->
    LE (listLenVM stk') s ->
    StackMatches m sm g s mem (listLenVM stk') stk' ->
    goiActionSpec g (plus g s) (encodeStatus sm st) (embedStack sm g (listLenVM stk)) (encodeRole sm pRole) (sIntToTagFin sm (sseqAt (deltaRead (sVMAlph sm) mem (predFin (embedStack sm g (listLenVM stk)))) FZ)) :~: act ->
    nextAddrSpec (embedGraph sm p) (embedGraph sm w1) (embedGraph sm w2) act :~: embedGraph sm p' ->
    nextStatusFn (encodeStatus sm st) act :~: encodeStatus sm st' ->
    nextSpFn sm (embedStack sm g (listLenVM stk)) act :~: embedStack sm g (listLenVM stk') ->
    actToWriteEnFn act :~: FZ ->
    VMRel
        m
        sm
        g
        s
        graph
        (MkGoIVMState st' p' stk')
        ( stepDeltaLoopedTP
            (MkDeltaLoopedTP sn lp (goiDeltaBridge sm))
            (MkDeltaState (encodeVMRegs sm g st p (listLenVM stk)) mem)
        )
simNoWriteStep sm g _ _ _ _ (MkGoIControllerSpec stepCtrl) _ st p pRole w1 w2 stk mem _ _ _ _ eqCell graphOk _ leLen' stkOk' eqAct eqAddr eqSt eqSp eqWEn =
    case decodeFetchedPort sm g (listLenVM stk) st mem p pRole w1 w2 eqCell of
        Refl ->
            case trans
                ( stepCtrl
                    (bosTok sm)
                    (embedGraph sm p)
                    (embedGraph sm w1)
                    (embedGraph sm w2)
                    (encodeStatus sm st)
                    (embedStack sm g (listLenVM stk))
                    (encodeRole sm pRole)
                    (sIntToTagFin sm (sseqAt (deltaRead (sVMAlph sm) mem (predFin (embedStack sm g (listLenVM stk)))) FZ))
                )
                eqAct of
                Refl ->
                    case eqAddr of
                        Refl ->
                            case eqSt of
                                Refl ->
                                    case eqSp of
                                        Refl ->
                                            case eqWEn of
                                                Refl ->
                                                    case deltaGatedUpdateZero
                                                        mem
                                                        (oneHotKey (sVMAlph sm) (embedStack sm g (listLenVM stk)))
                                                        (VCons (finToSInt (roleToTagFn (encodeRole sm pRole))) (VCons (SP Zero) (VCons (SP Zero) VNil))) of
                                                        Refl -> MkVMRel Refl graphOk leLen' stkOk'

-- | Helper: @spCheckFn g maxSp m sp@ returns @ActStuck (2)@ on empty stack @sp = embedStack sm g Zero@ for @RConPrin@.
spCheckEmptyPopStuck ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (g :: Nat) ->
    foreach (s :: Nat) ->
    LE (Succ (plus g s)) (VMPredAlph m) ->
    foreach (topTag :: Fin (VMAlph m)) ->
    spCheckFn g (plus g s) (roleTagFn (FS (FS FZ)) topTag) (embedStack sm g Zero) :~: FS (FS FZ)
spCheckEmptyPopStuck sm g s capOk topTag =
    go topTag (trans (cong (ltNat g) (finToNatEmbedStack sm g s capOk Zero LEZero)) (ltNatPlusZero g))
  where
    go ::
        foreach (t :: Fin (VMAlph m)) ->
        ltNat g (finToNatVM (embedStack sm g Zero)) :~: False ->
        spCheckFn g (plus g s) (roleTagFn (FS (FS FZ)) t) (embedStack sm g Zero) :~: FS (FS FZ)
    go FZ _ = Refl
    go (FS FZ) eqLt = case eqLt of Refl -> Refl
    go (FS (FS FZ)) eqLt = case eqLt of Refl -> Refl
    go (FS (FS (FS _))) _ = Refl

-- | Helper: same for @RDupPrin (5)@ on empty stack.
spCheckEmptyDupPopStuck ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (g :: Nat) ->
    foreach (s :: Nat) ->
    LE (Succ (plus g s)) (VMPredAlph m) ->
    foreach (topTag :: Fin (VMAlph m)) ->
    spCheckFn g (plus g s) (roleTagFn (FS (FS (FS (FS (FS FZ))))) topTag) (embedStack sm g Zero) :~: FS (FS FZ)
spCheckEmptyDupPopStuck sm g s capOk topTag =
    go topTag (trans (cong (ltNat g) (finToNatEmbedStack sm g s capOk Zero LEZero)) (ltNatPlusZero g))
  where
    go ::
        foreach (t :: Fin (VMAlph m)) ->
        ltNat g (finToNatVM (embedStack sm g Zero)) :~: False ->
        spCheckFn g (plus g s) (roleTagFn (FS (FS (FS (FS (FS FZ))))) t) (embedStack sm g Zero) :~: FS (FS FZ)
    go FZ _ = Refl
    go (FS FZ) _ = Refl
    go (FS (FS FZ)) _ = Refl
    go (FS (FS (FS FZ))) eqLt = case eqLt of Refl -> Refl
    go (FS (FS (FS (FS FZ)))) eqLt = case eqLt of Refl -> Refl
    go (FS (FS (FS (FS (FS _))))) _ = Refl

-- | Core Theorem 1 (Single-Step Simulation): one tick of any certified 'DeltaLoopedTP' simulates 'stepGoIVM' identically.
goiDeltaStepSimSound ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (g :: Nat) ->
    foreach (s :: Nat) ->
    LE (Succ (plus g s)) (VMPredAlph m) ->
    foreach (sn :: SNat VMRegLen) ->
    foreach (lp :: LoopedTProgram (VMAlph m) GoIVMCtx) ->
    GoIControllerSpec m g (plus g s) sn lp ->
    foreach (graph :: GoIGraph g) ->
    foreach (vmSt :: GoIVMState g) ->
    foreach (ds :: DeltaState (VMAlph m) VMRegLen VMMemRows (VMAlph m)) ->
    VMRel m sm g s graph vmSt ds ->
    VMRel
        m
        sm
        g
        s
        graph
        (stepGoIVM s graph vmSt)
        (stepDeltaLoopedTP (MkDeltaLoopedTP sn lp (goiDeltaBridge sm)) ds)
goiDeltaStepSimSound sm g s capOk sn lp ctrlSpec graph (MkGoIVMState VMExit p stk) (MkDeltaState _ mem) (MkVMRel Refl graphOk leLen stkOk) =
    goExit (sseqAt graph p) Refl
  where
    goExit ::
        foreach (port :: GoIPort g) ->
        sseqAt graph p :~: port ->
        VMRel
            m
            sm
            g
            s
            graph
            (MkGoIVMState VMExit p stk)
            ( stepDeltaLoopedTP
                (MkDeltaLoopedTP sn lp (goiDeltaBridge sm))
                (MkDeltaState (encodeVMRegs sm g VMExit p (listLenVM stk)) mem)
            )
    goExit (MkGoIPort pRole w1 w2) eqP =
        simNoWriteStep sm g s capOk sn lp ctrlSpec graph VMExit p pRole w1 w2 stk mem VMExit p stk FZ (trans (graphOk p) (cong (encodePortVec sm) eqP)) graphOk leLen leLen stkOk Refl Refl Refl Refl Refl
goiDeltaStepSimSound sm g s capOk sn lp ctrlSpec graph (MkGoIVMState VMStuck p stk) (MkDeltaState _ mem) (MkVMRel Refl graphOk leLen stkOk) =
    goStuck (sseqAt graph p) Refl
  where
    goStuck ::
        foreach (port :: GoIPort g) ->
        sseqAt graph p :~: port ->
        VMRel
            m
            sm
            g
            s
            graph
            (MkGoIVMState VMStuck p stk)
            ( stepDeltaLoopedTP
                (MkDeltaLoopedTP sn lp (goiDeltaBridge sm))
                (MkDeltaState (encodeVMRegs sm g VMStuck p (listLenVM stk)) mem)
            )
    goStuck (MkGoIPort pRole w1 w2) eqP =
        simNoWriteStep sm g s capOk sn lp ctrlSpec graph VMStuck p pRole w1 w2 stk mem VMStuck p stk FZ (trans (graphOk p) (cong (encodePortVec sm) eqP)) graphOk leLen leLen stkOk Refl Refl Refl Refl Refl
goiDeltaStepSimSound sm g s capOk sn lp ctrlSpec graph (MkGoIVMState VMRun p stk) (MkDeltaState _ mem) (MkVMRel Refl graphOk leLen stkOk) =
    dispatchPort (sseqAt graph p) Refl
  where
    dispatchPort ::
        foreach (port :: GoIPort g) ->
        sseqAt graph p :~: port ->
        VMRel
            m
            sm
            g
            s
            graph
            (stepGoIRole s p port stk)
            ( stepDeltaLoopedTP
                (MkDeltaLoopedTP sn lp (goiDeltaBridge sm))
                (MkDeltaState (encodeVMRegs sm g VMRun p (listLenVM stk)) mem)
            )
    dispatchPort (MkGoIPort RExit w1 w2) eqP =
        simNoWriteStep sm g s capOk sn lp ctrlSpec graph VMRun p RExit w1 w2 stk mem VMExit p stk (FS FZ) (trans (graphOk p) (cong (encodePortVec sm) eqP)) graphOk leLen leLen stkOk Refl Refl Refl Refl Refl
    dispatchPort (MkGoIPort REra w1 w2) eqP =
        simNoWriteStep sm g s capOk sn lp ctrlSpec graph VMRun p REra w1 w2 stk mem VMStuck p stk (FS (FS FZ)) (trans (graphOk p) (cong (encodePortVec sm) eqP)) graphOk leLen leLen stkOk Refl Refl Refl Refl Refl
    dispatchPort (MkGoIPort RConAux1 w1 w2) eqP =
        simPushStep sm g s capOk sn lp ctrlSpec graph p RConAux1 w1 w2 TagConL stk mem Refl Refl (trans (graphOk p) (cong (encodePortVec sm) eqP)) graphOk leLen stkOk
    dispatchPort (MkGoIPort RConAux2 w1 w2) eqP =
        simPushStep sm g s capOk sn lp ctrlSpec graph p RConAux2 w1 w2 TagConR stk mem Refl Refl (trans (graphOk p) (cong (encodePortVec sm) eqP)) graphOk leLen stkOk
    dispatchPort (MkGoIPort RDupAux1 w1 w2) eqP =
        simPushStep sm g s capOk sn lp ctrlSpec graph p RDupAux1 w1 w2 TagDupL stk mem Refl Refl (trans (graphOk p) (cong (encodePortVec sm) eqP)) graphOk leLen stkOk
    dispatchPort (MkGoIPort RDupAux2 w1 w2) eqP =
        simPushStep sm g s capOk sn lp ctrlSpec graph p RDupAux2 w1 w2 TagDupR stk mem Refl Refl (trans (graphOk p) (cong (encodePortVec sm) eqP)) graphOk leLen stkOk
    dispatchPort (MkGoIPort RConPrin w1 w2) eqP =
        dispatchConPop stk stkOk w1 w2 (trans (graphOk p) (cong (encodePortVec sm) eqP))
    dispatchPort (MkGoIPort RDupPrin w1 w2) eqP =
        dispatchDupPop stk stkOk w1 w2 (trans (graphOk p) (cong (encodePortVec sm) eqP))

    dispatchConPop ::
        foreach (curStk :: List StackTag) ->
        StackMatches m sm g s mem (listLenVM curStk) curStk ->
        foreach (w1 :: Fin g) ->
        foreach (w2 :: Fin g) ->
        deltaRead (sVMAlph sm) mem (embedGraph sm p)
            :~: VCons (finToSInt (encodeRole sm RConPrin)) (VCons (finToSInt (embedGraph sm w1)) (VCons (finToSInt (embedGraph sm w2)) VNil)) ->
        VMRel
            m
            sm
            g
            s
            graph
            (stepGoIPop True p w1 w2 curStk)
            ( stepDeltaLoopedTP
                (MkDeltaLoopedTP sn lp (goiDeltaBridge sm))
                (MkDeltaState (encodeVMRegs sm g VMRun p (listLenVM curStk)) mem)
            )
    dispatchConPop [] SMNil w1 w2 eqCell =
        simNoWriteStep
            sm
            g
            s
            capOk
            sn
            lp
            ctrlSpec
            graph
            VMRun
            p
            RConPrin
            w1
            w2
            []
            mem
            VMStuck
            p
            []
            (FS (FS FZ))
            eqCell
            graphOk
            LEZero
            LEZero
            SMNil
            (spCheckEmptyPopStuck sm g s capOk (sIntToTagFin sm (sseqAt (deltaRead (sVMAlph sm) mem (predFin (embedStack sm g Zero))) FZ)))
            Refl
            Refl
            Refl
            Refl
    dispatchConPop (topTagVal : rest) (SMCons leSD topEq restM) w1 w2 eqCell =
        let eqPred = predEmbedStack sm g s capOk (listLenVM rest) leSD
            eqTagRead =
                trans
                    (cong (\a -> sIntToTagFin sm (sseqAt (deltaRead (sVMAlph sm) mem a) FZ)) eqPred)
                    (trans (cong (sIntToTagFin sm) topEq) (sIntToTagFinRoundTrip sm topTagVal))
            eqLt =
                trans
                    (cong (ltNat g) (finToNatEmbedStack sm g s capOk (Succ (listLenVM rest)) leSD))
                    (ltNatPlusSucc g (listLenVM rest))
            leD' = leTrans (leSuccR (leRefl (listLenVM rest))) leSD
         in case topTagVal of
                TagConL ->
                    simNoWriteStep
                        sm
                        g
                        s
                        capOk
                        sn
                        lp
                        ctrlSpec
                        graph
                        VMRun
                        p
                        RConPrin
                        w1
                        w2
                        (TagConL : rest)
                        mem
                        VMRun
                        w1
                        rest
                        (FS (FS (FS (FS FZ))))
                        eqCell
                        graphOk
                        leSD
                        leD'
                        restM
                        (case eqTagRead of Refl -> case eqLt of Refl -> Refl)
                        Refl
                        Refl
                        eqPred
                        Refl
                TagConR ->
                    simNoWriteStep
                        sm
                        g
                        s
                        capOk
                        sn
                        lp
                        ctrlSpec
                        graph
                        VMRun
                        p
                        RConPrin
                        w1
                        w2
                        (TagConR : rest)
                        mem
                        VMRun
                        w2
                        rest
                        (FS (FS (FS (FS (FS FZ)))))
                        eqCell
                        graphOk
                        leSD
                        leD'
                        restM
                        (case eqTagRead of Refl -> case eqLt of Refl -> Refl)
                        Refl
                        Refl
                        eqPred
                        Refl
                TagDupL ->
                    simNoWriteStep
                        sm
                        g
                        s
                        capOk
                        sn
                        lp
                        ctrlSpec
                        graph
                        VMRun
                        p
                        RConPrin
                        w1
                        w2
                        (TagDupL : rest)
                        mem
                        VMStuck
                        p
                        (TagDupL : rest)
                        (FS (FS FZ))
                        eqCell
                        graphOk
                        leSD
                        leSD
                        (SMCons leSD topEq restM)
                        (case eqTagRead of Refl -> Refl)
                        Refl
                        Refl
                        Refl
                        Refl
                TagDupR ->
                    simNoWriteStep
                        sm
                        g
                        s
                        capOk
                        sn
                        lp
                        ctrlSpec
                        graph
                        VMRun
                        p
                        RConPrin
                        w1
                        w2
                        (TagDupR : rest)
                        mem
                        VMStuck
                        p
                        (TagDupR : rest)
                        (FS (FS FZ))
                        eqCell
                        graphOk
                        leSD
                        leSD
                        (SMCons leSD topEq restM)
                        (case eqTagRead of Refl -> Refl)
                        Refl
                        Refl
                        Refl
                        Refl

    dispatchDupPop ::
        foreach (curStk :: List StackTag) ->
        StackMatches m sm g s mem (listLenVM curStk) curStk ->
        foreach (w1 :: Fin g) ->
        foreach (w2 :: Fin g) ->
        deltaRead (sVMAlph sm) mem (embedGraph sm p)
            :~: VCons (finToSInt (encodeRole sm RDupPrin)) (VCons (finToSInt (embedGraph sm w1)) (VCons (finToSInt (embedGraph sm w2)) VNil)) ->
        VMRel
            m
            sm
            g
            s
            graph
            (stepGoIPop False p w1 w2 curStk)
            ( stepDeltaLoopedTP
                (MkDeltaLoopedTP sn lp (goiDeltaBridge sm))
                (MkDeltaState (encodeVMRegs sm g VMRun p (listLenVM curStk)) mem)
            )
    dispatchDupPop [] SMNil w1 w2 eqCell =
        simNoWriteStep
            sm
            g
            s
            capOk
            sn
            lp
            ctrlSpec
            graph
            VMRun
            p
            RDupPrin
            w1
            w2
            []
            mem
            VMStuck
            p
            []
            (FS (FS FZ))
            eqCell
            graphOk
            LEZero
            LEZero
            SMNil
            (spCheckEmptyDupPopStuck sm g s capOk (sIntToTagFin sm (sseqAt (deltaRead (sVMAlph sm) mem (predFin (embedStack sm g Zero))) FZ)))
            Refl
            Refl
            Refl
            Refl
    dispatchDupPop (topTagVal : rest) (SMCons leSD topEq restM) w1 w2 eqCell =
        let eqPred = predEmbedStack sm g s capOk (listLenVM rest) leSD
            eqTagRead =
                trans
                    (cong (\a -> sIntToTagFin sm (sseqAt (deltaRead (sVMAlph sm) mem a) FZ)) eqPred)
                    (trans (cong (sIntToTagFin sm) topEq) (sIntToTagFinRoundTrip sm topTagVal))
            eqLt =
                trans
                    (cong (ltNat g) (finToNatEmbedStack sm g s capOk (Succ (listLenVM rest)) leSD))
                    (ltNatPlusSucc g (listLenVM rest))
            leD' = leTrans (leSuccR (leRefl (listLenVM rest))) leSD
         in case topTagVal of
                TagDupL ->
                    simNoWriteStep
                        sm
                        g
                        s
                        capOk
                        sn
                        lp
                        ctrlSpec
                        graph
                        VMRun
                        p
                        RDupPrin
                        w1
                        w2
                        (TagDupL : rest)
                        mem
                        VMRun
                        w1
                        rest
                        (FS (FS (FS (FS FZ))))
                        eqCell
                        graphOk
                        leSD
                        leD'
                        restM
                        (case eqTagRead of Refl -> case eqLt of Refl -> Refl)
                        Refl
                        Refl
                        eqPred
                        Refl
                TagDupR ->
                    simNoWriteStep
                        sm
                        g
                        s
                        capOk
                        sn
                        lp
                        ctrlSpec
                        graph
                        VMRun
                        p
                        RDupPrin
                        w1
                        w2
                        (TagDupR : rest)
                        mem
                        VMRun
                        w2
                        rest
                        (FS (FS (FS (FS (FS FZ)))))
                        eqCell
                        graphOk
                        leSD
                        leD'
                        restM
                        (case eqTagRead of Refl -> case eqLt of Refl -> Refl)
                        Refl
                        Refl
                        eqPred
                        Refl
                TagConL ->
                    simNoWriteStep
                        sm
                        g
                        s
                        capOk
                        sn
                        lp
                        ctrlSpec
                        graph
                        VMRun
                        p
                        RDupPrin
                        w1
                        w2
                        (TagConL : rest)
                        mem
                        VMStuck
                        p
                        (TagConL : rest)
                        (FS (FS FZ))
                        eqCell
                        graphOk
                        leSD
                        leSD
                        (SMCons leSD topEq restM)
                        (case eqTagRead of Refl -> Refl)
                        Refl
                        Refl
                        Refl
                        Refl
                TagConR ->
                    simNoWriteStep
                        sm
                        g
                        s
                        capOk
                        sn
                        lp
                        ctrlSpec
                        graph
                        VMRun
                        p
                        RDupPrin
                        w1
                        w2
                        (TagConR : rest)
                        mem
                        VMStuck
                        p
                        (TagConR : rest)
                        (FS (FS FZ))
                        eqCell
                        graphOk
                        leSD
                        leSD
                        (SMCons leSD topEq restM)
                        (case eqTagRead of Refl -> Refl)
                        Refl
                        Refl
                        Refl
                        Refl

{- | Core Theorem 2 (Multi-Step Simulation): for ALL graphs, initial states, and tick counts @t :: Nat@,
running @t@ ticks of any certified 'DeltaLoopedTP' simulates @runGoIVM t@ identically.
-}
goiDeltaRunSimSound ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (g :: Nat) ->
    foreach (s :: Nat) ->
    LE (Succ (plus g s)) (VMPredAlph m) ->
    foreach (sn :: SNat VMRegLen) ->
    foreach (lp :: LoopedTProgram (VMAlph m) GoIVMCtx) ->
    GoIControllerSpec m g (plus g s) sn lp ->
    foreach (t :: Nat) ->
    foreach (graph :: GoIGraph g) ->
    foreach (vmSt :: GoIVMState g) ->
    foreach (ds :: DeltaState (VMAlph m) VMRegLen VMMemRows (VMAlph m)) ->
    VMRel m sm g s graph vmSt ds ->
    VMRel
        m
        sm
        g
        s
        graph
        (runGoIVM t s graph vmSt)
        (evalDeltaLoopedTP t (MkDeltaLoopedTP sn lp (goiDeltaBridge sm)) ds)
goiDeltaRunSimSound _ _ _ _ _ _ _ Zero _ _ _ rel = rel
goiDeltaRunSimSound sm g s capOk sn lp ctrlSpec (Succ t') graph vmSt ds rel =
    goiDeltaRunSimSound
        sm
        g
        s
        capOk
        sn
        lp
        ctrlSpec
        t'
        graph
        (stepGoIVM s graph vmSt)
        (stepDeltaLoopedTP (MkDeltaLoopedTP sn lp (goiDeltaBridge sm)) ds)
        (goiDeltaStepSimSound sm g s capOk sn lp ctrlSpec graph vmSt ds rel)

-- | Multi-step simulation lifted to the decompiled 'DeltaLoopedDRASP' controller.
goiDeltaRunDraspSimSound ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (g :: Nat) ->
    foreach (s :: Nat) ->
    LE (Succ (plus g s)) (VMPredAlph m) ->
    foreach (w :: GoIWeights m) ->
    GoIWeightsSpec m g (plus g s) w ->
    foreach (t :: Nat) ->
    foreach (graph :: GoIGraph g) ->
    foreach (vmSt :: GoIVMState g) ->
    foreach (ds :: DeltaState (VMAlph m) VMRegLen VMMemRows (VMAlph m)) ->
    VMRel m sm g s graph vmSt ds ->
    VMRel
        m
        sm
        g
        s
        graph
        (runGoIVM t s graph vmSt)
        ( evalDeltaLoopedDRASP
            t
            (MkDeltaLoopedDRASP (SS (SS (SS (SS (SS (SS (SS (SS SZ)))))))) (buildGoIControllerDRASP w) (goiDeltaBridge sm))
            ds
        )
goiDeltaRunDraspSimSound sm g s capOk w spec t graph vmSt ds rel =
    case decompileGoIVMControllerEq sm w of
        Refl ->
            case decompileDeltaLoopedSound
                (sVMAlph sm)
                t
                (MkDeltaLoopedTP (SS (SS (SS (SS (SS (SS (SS (SS SZ)))))))) (buildGoIControllerTP w) (goiDeltaBridge sm))
                ds of
                Refl ->
                    goiDeltaRunSimSound
                        sm
                        g
                        s
                        capOk
                        (SS (SS (SS (SS (SS (SS (SS (SS SZ))))))))
                        (buildGoIControllerTP w)
                        (goiControllerSpecFromWeights g (plus g s) w spec)
                        t
                        graph
                        vmSt
                        ds
                        rel

{- | Exact fixed-point lemma: any halted ('VMExit' or 'VMStuck') 'DeltaState' matching 'VMRel'
is a propositional fixed point of 'stepDeltaLoopedTP' (preserving both registers and 'DeltaNetMem').
-}
goiDeltaHaltFixedPoint ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (g :: Nat) ->
    foreach (s :: Nat) ->
    LE (Succ (plus g s)) (VMPredAlph m) ->
    foreach (sn :: SNat VMRegLen) ->
    foreach (lp :: LoopedTProgram (VMAlph m) GoIVMCtx) ->
    GoIControllerSpec m g (plus g s) sn lp ->
    foreach (graph :: GoIGraph g) ->
    foreach (st :: VMStatus) ->
    eqVMStatus st VMRun :~: False ->
    foreach (p :: Fin g) ->
    foreach (stk :: List StackTag) ->
    foreach (ds :: DeltaState (VMAlph m) VMRegLen VMMemRows (VMAlph m)) ->
    VMRel m sm g s graph (MkGoIVMState st p stk) ds ->
    stepDeltaLoopedTP (MkDeltaLoopedTP sn lp (goiDeltaBridge sm)) ds :~: ds
goiDeltaHaltFixedPoint _ _ _ _ _ _ _ _ VMRun eq _ _ _ _ = case eq of {}
goiDeltaHaltFixedPoint sm g s capOk sn lp ctrlSpec graph VMExit _ p stk (MkDeltaState _ mem) (MkVMRel Refl graphOk leLen _) =
    haltedStepEq sm g s capOk sn lp ctrlSpec graph VMExit p stk mem graphOk leLen (\_ -> Refl)
goiDeltaHaltFixedPoint sm g s capOk sn lp ctrlSpec graph VMStuck _ p stk (MkDeltaState _ mem) (MkVMRel Refl graphOk leLen _) =
    haltedStepEq sm g s capOk sn lp ctrlSpec graph VMStuck p stk mem graphOk leLen (\_ -> Refl)

-- | Helper proving exact fixed-point equality on any halted 'VMStatus' (@statusActFn (encodeStatus st) _ ~ FZ@).
haltedStepEq ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (g :: Nat) ->
    foreach (s :: Nat) ->
    LE (Succ (plus g s)) (VMPredAlph m) ->
    foreach (sn :: SNat VMRegLen) ->
    foreach (lp :: LoopedTProgram (VMAlph m) GoIVMCtx) ->
    GoIControllerSpec m g (plus g s) sn lp ->
    foreach (graph :: GoIGraph g) ->
    foreach (st :: VMStatus) ->
    foreach (p :: Fin g) ->
    foreach (stk :: List StackTag) ->
    foreach (mem :: DeltaNetMem VMMemRows (VMAlph m)) ->
    (foreach (q :: Fin g) -> deltaRead (sVMAlph sm) mem (embedGraph sm q) :~: encodePortVec sm (sseqAt graph q)) ->
    LE (listLenVM stk) s ->
    (foreach (raw :: Fin (VMAlph m)) -> statusActFn (encodeStatus sm st) raw :~: FZ) ->
    stepDeltaLoopedTP
        (MkDeltaLoopedTP sn lp (goiDeltaBridge sm))
        (MkDeltaState (encodeVMRegs sm g st p (listLenVM stk)) mem)
        :~: MkDeltaState (encodeVMRegs sm g st p (listLenVM stk)) mem
haltedStepEq sm g s _ sn lp (MkGoIControllerSpec stepCtrl) graph st p stk mem graphOk _ stayEq =
    goPort (sseqAt graph p) Refl
  where
    goPort ::
        foreach (port :: GoIPort g) ->
        sseqAt graph p :~: port ->
        stepDeltaLoopedTP
            (MkDeltaLoopedTP sn lp (goiDeltaBridge sm))
            (MkDeltaState (encodeVMRegs sm g st p (listLenVM stk)) mem)
            :~: MkDeltaState (encodeVMRegs sm g st p (listLenVM stk)) mem
    goPort (MkGoIPort pRole w1 w2) eqP =
        case decodeFetchedPort sm g (listLenVM stk) st mem p pRole w1 w2 (trans (graphOk p) (cong (encodePortVec sm) eqP)) of
            Refl ->
                case trans
                    ( stepCtrl
                        (bosTok sm)
                        (embedGraph sm p)
                        (embedGraph sm w1)
                        (embedGraph sm w2)
                        (encodeStatus sm st)
                        (embedStack sm g (listLenVM stk))
                        (encodeRole sm pRole)
                        (sIntToTagFin sm (sseqAt (deltaRead (sVMAlph sm) mem (predFin (embedStack sm g (listLenVM stk)))) FZ))
                    )
                    ( stayEq
                        ( spCheckFn
                            g
                            (plus g s)
                            (roleTagFn (encodeRole sm pRole) (sIntToTagFin sm (sseqAt (deltaRead (sVMAlph sm) mem (predFin (embedStack sm g (listLenVM stk)))) FZ)))
                            (embedStack sm g (listLenVM stk))
                        )
                    ) of
                    Refl ->
                        cong
                            (MkDeltaState (encodeVMRegs sm g st p (listLenVM stk)))
                            ( deltaGatedUpdateZero
                                mem
                                (oneHotKey (sVMAlph sm) (embedStack sm g (listLenVM stk)))
                                (VCons (finToSInt (roleToTagFn (encodeRole sm pRole))) (VCons (SP Zero) (VCons (SP Zero) VNil)))
                            )

{- | Adaptive test-time compute stability for any certified GoI VM controller: once 'runGoIVM' halts at tick @t@,
running any @extra :: Nat@ additional ticks preserves BOTH registers and the full 'DeltaNetMem' matrix identically.
-}
goiDeltaHaltStable ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (g :: Nat) ->
    foreach (s :: Nat) ->
    LE (Succ (plus g s)) (VMPredAlph m) ->
    foreach (sn :: SNat VMRegLen) ->
    foreach (lp :: LoopedTProgram (VMAlph m) GoIVMCtx) ->
    GoIControllerSpec m g (plus g s) sn lp ->
    foreach (t :: Nat) ->
    foreach (extra :: Nat) ->
    foreach (graph :: GoIGraph g) ->
    foreach (vmSt :: GoIVMState g) ->
    foreach (ds :: DeltaState (VMAlph m) VMRegLen VMMemRows (VMAlph m)) ->
    VMRel m sm g s graph vmSt ds ->
    foreach (stH :: VMStatus) ->
    eqVMStatus stH VMRun :~: False ->
    foreach (pH :: Fin g) ->
    foreach (stkH :: List StackTag) ->
    runGoIVM t s graph vmSt :~: MkGoIVMState stH pH stkH ->
    evalDeltaLoopedTP (plus t extra) (MkDeltaLoopedTP sn lp (goiDeltaBridge sm)) ds
        :~: evalDeltaLoopedTP t (MkDeltaLoopedTP sn lp (goiDeltaBridge sm)) ds
goiDeltaHaltStable sm g s capOk sn lp ctrlSpec t extra graph vmSt ds rel stH neRun pH stkH eqHalt =
    evalDeltaLoopedAfterHaltStable
        t
        extra
        (MkDeltaLoopedTP sn lp (goiDeltaBridge sm))
        ds
        ( case eqHalt of
            Refl ->
                goiDeltaHaltFixedPoint
                    sm
                    g
                    s
                    capOk
                    sn
                    lp
                    ctrlSpec
                    graph
                    stH
                    neRun
                    pH
                    stkH
                    (evalDeltaLoopedTP t (MkDeltaLoopedTP sn lp (goiDeltaBridge sm)) ds)
                    (goiDeltaRunSimSound sm g s capOk sn lp ctrlSpec t graph vmSt ds rel)
        )

-- | Helper: single-step simulation at rigid @sk@ (zero 9x9 table unfolding).
goiDeltaStepSimSoundCompiledAt ::
    forall {m :: Nat}.
    foreach (sk :: SNat (VMAlph m)) ->
    foreach (sm :: SNat m) ->
    foreach (g :: Nat) ->
    foreach (s :: Nat) ->
    LE (Succ (plus g s)) (VMPredAlph m) ->
    foreach (graph :: GoIGraph g) ->
    foreach (vmSt :: GoIVMState g) ->
    foreach (ds :: DeltaState (VMAlph m) VMRegLen VMMemRows (VMAlph m)) ->
    VMRel m sm g s graph vmSt ds ->
    VMRel
        m
        sm
        g
        s
        graph
        (stepGoIVM s graph vmSt)
        (stepDeltaLoopedTP (compileGoIVMToDeltaLoopedTPAt sk sm g (plus g s)) ds)
goiDeltaStepSimSoundCompiledAt sk sm g s capOk =
    goiDeltaStepSimSound
        sm
        g
        s
        capOk
        (SS (SS (SS (SS (SS (SS (SS (SS SZ))))))))
        (buildGoIControllerTP (compileGoIWeightsAt sk g (plus g s)))
        (compileGoIControllerSpecAt sk g (plus g s))

-- | Concrete end-to-end single-step simulation theorem for 'compileGoIVMToDeltaLoopedTP'.
goiDeltaStepSimSoundCompiled ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (g :: Nat) ->
    foreach (s :: Nat) ->
    LE (Succ (plus g s)) (VMPredAlph m) ->
    foreach (graph :: GoIGraph g) ->
    foreach (vmSt :: GoIVMState g) ->
    foreach (ds :: DeltaState (VMAlph m) VMRegLen VMMemRows (VMAlph m)) ->
    VMRel m sm g s graph vmSt ds ->
    VMRel
        m
        sm
        g
        s
        graph
        (stepGoIVM s graph vmSt)
        (stepDeltaLoopedTP (compileGoIVMToDeltaLoopedTP sm g (plus g s)) ds)
goiDeltaStepSimSoundCompiled sm = goiDeltaStepSimSoundCompiledAt (sVMAlph sm) sm

-- | Helper: multi-step simulation at rigid @sk@ (zero 9x9 table unfolding).
goiDeltaRunSimSoundCompiledAt ::
    forall {m :: Nat}.
    foreach (sk :: SNat (VMAlph m)) ->
    foreach (sm :: SNat m) ->
    foreach (g :: Nat) ->
    foreach (s :: Nat) ->
    LE (Succ (plus g s)) (VMPredAlph m) ->
    foreach (t :: Nat) ->
    foreach (graph :: GoIGraph g) ->
    foreach (vmSt :: GoIVMState g) ->
    foreach (ds :: DeltaState (VMAlph m) VMRegLen VMMemRows (VMAlph m)) ->
    VMRel m sm g s graph vmSt ds ->
    VMRel
        m
        sm
        g
        s
        graph
        (runGoIVM t s graph vmSt)
        (evalDeltaLoopedTP t (compileGoIVMToDeltaLoopedTPAt sk sm g (plus g s)) ds)
goiDeltaRunSimSoundCompiledAt sk sm g s capOk =
    goiDeltaRunSimSound
        sm
        g
        s
        capOk
        (SS (SS (SS (SS (SS (SS (SS (SS SZ))))))))
        (buildGoIControllerTP (compileGoIWeightsAt sk g (plus g s)))
        (compileGoIControllerSpecAt sk g (plus g s))

-- | Concrete end-to-end multi-step simulation theorem for 'compileGoIVMToDeltaLoopedTP'.
goiDeltaRunSimSoundCompiled ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (g :: Nat) ->
    foreach (s :: Nat) ->
    LE (Succ (plus g s)) (VMPredAlph m) ->
    foreach (t :: Nat) ->
    foreach (graph :: GoIGraph g) ->
    foreach (vmSt :: GoIVMState g) ->
    foreach (ds :: DeltaState (VMAlph m) VMRegLen VMMemRows (VMAlph m)) ->
    VMRel m sm g s graph vmSt ds ->
    VMRel
        m
        sm
        g
        s
        graph
        (runGoIVM t s graph vmSt)
        (evalDeltaLoopedTP t (compileGoIVMToDeltaLoopedTP sm g (plus g s)) ds)
goiDeltaRunSimSoundCompiled sm = goiDeltaRunSimSoundCompiledAt (sVMAlph sm) sm

-- | Helper: decompiled DRASP simulation at rigid @sk@ (zero 9x9 table unfolding).
goiDeltaRunDraspSimSoundCompiledAt ::
    forall {m :: Nat}.
    foreach (sk :: SNat (VMAlph m)) ->
    foreach (sm :: SNat m) ->
    foreach (g :: Nat) ->
    foreach (s :: Nat) ->
    LE (Succ (plus g s)) (VMPredAlph m) ->
    foreach (t :: Nat) ->
    foreach (graph :: GoIGraph g) ->
    foreach (vmSt :: GoIVMState g) ->
    foreach (ds :: DeltaState (VMAlph m) VMRegLen VMMemRows (VMAlph m)) ->
    VMRel m sm g s graph vmSt ds ->
    VMRel
        m
        sm
        g
        s
        graph
        (runGoIVM t s graph vmSt)
        (evalDeltaLoopedDRASP t (compileGoIVMToDeltaLoopedDRASPAt sk sm g (plus g s)) ds)
goiDeltaRunDraspSimSoundCompiledAt sk sm g s capOk =
    goiDeltaRunDraspSimSound
        sm
        g
        s
        capOk
        (compileGoIWeightsAt sk g (plus g s))
        (compileGoIWeightsSpecAt sk g (plus g s))

-- | Concrete end-to-end multi-step simulation theorem for 'compileGoIVMToDeltaLoopedDRASP'.
goiDeltaRunDraspSimSoundCompiled ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (g :: Nat) ->
    foreach (s :: Nat) ->
    LE (Succ (plus g s)) (VMPredAlph m) ->
    foreach (t :: Nat) ->
    foreach (graph :: GoIGraph g) ->
    foreach (vmSt :: GoIVMState g) ->
    foreach (ds :: DeltaState (VMAlph m) VMRegLen VMMemRows (VMAlph m)) ->
    VMRel m sm g s graph vmSt ds ->
    VMRel
        m
        sm
        g
        s
        graph
        (runGoIVM t s graph vmSt)
        (evalDeltaLoopedDRASP t (compileGoIVMToDeltaLoopedDRASP sm g (plus g s)) ds)
goiDeltaRunDraspSimSoundCompiled sm = goiDeltaRunDraspSimSoundCompiledAt (sVMAlph sm) sm

-- | Helper: halting fixed-point at rigid @sk@ (zero 9x9 table unfolding).
goiDeltaHaltFixedPointCompiledAt ::
    forall {m :: Nat}.
    foreach (sk :: SNat (VMAlph m)) ->
    foreach (sm :: SNat m) ->
    foreach (g :: Nat) ->
    foreach (s :: Nat) ->
    LE (Succ (plus g s)) (VMPredAlph m) ->
    foreach (graph :: GoIGraph g) ->
    foreach (st :: VMStatus) ->
    eqVMStatus st VMRun :~: False ->
    foreach (p :: Fin g) ->
    foreach (stk :: List StackTag) ->
    foreach (ds :: DeltaState (VMAlph m) VMRegLen VMMemRows (VMAlph m)) ->
    VMRel m sm g s graph (MkGoIVMState st p stk) ds ->
    stepDeltaLoopedTP (compileGoIVMToDeltaLoopedTPAt sk sm g (plus g s)) ds :~: ds
goiDeltaHaltFixedPointCompiledAt sk sm g s capOk =
    goiDeltaHaltFixedPoint
        sm
        g
        s
        capOk
        (SS (SS (SS (SS (SS (SS (SS (SS SZ))))))))
        (buildGoIControllerTP (compileGoIWeightsAt sk g (plus g s)))
        (compileGoIControllerSpecAt sk g (plus g s))

-- | Concrete end-to-end halting fixed-point theorem for 'compileGoIVMToDeltaLoopedTP'.
goiDeltaHaltFixedPointCompiled ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (g :: Nat) ->
    foreach (s :: Nat) ->
    LE (Succ (plus g s)) (VMPredAlph m) ->
    foreach (graph :: GoIGraph g) ->
    foreach (st :: VMStatus) ->
    eqVMStatus st VMRun :~: False ->
    foreach (p :: Fin g) ->
    foreach (stk :: List StackTag) ->
    foreach (ds :: DeltaState (VMAlph m) VMRegLen VMMemRows (VMAlph m)) ->
    VMRel m sm g s graph (MkGoIVMState st p stk) ds ->
    stepDeltaLoopedTP (compileGoIVMToDeltaLoopedTP sm g (plus g s)) ds :~: ds
goiDeltaHaltFixedPointCompiled sm = goiDeltaHaltFixedPointCompiledAt (sVMAlph sm) sm

-- | Helper: halting stability at rigid @sk@ (zero 9x9 table unfolding).
goiDeltaHaltStableCompiledAt ::
    forall {m :: Nat}.
    foreach (sk :: SNat (VMAlph m)) ->
    foreach (sm :: SNat m) ->
    foreach (g :: Nat) ->
    foreach (s :: Nat) ->
    LE (Succ (plus g s)) (VMPredAlph m) ->
    foreach (t :: Nat) ->
    foreach (extra :: Nat) ->
    foreach (graph :: GoIGraph g) ->
    foreach (vmSt :: GoIVMState g) ->
    foreach (ds :: DeltaState (VMAlph m) VMRegLen VMMemRows (VMAlph m)) ->
    VMRel m sm g s graph vmSt ds ->
    foreach (stH :: VMStatus) ->
    eqVMStatus stH VMRun :~: False ->
    foreach (pH :: Fin g) ->
    foreach (stkH :: List StackTag) ->
    runGoIVM t s graph vmSt :~: MkGoIVMState stH pH stkH ->
    evalDeltaLoopedTP (plus t extra) (compileGoIVMToDeltaLoopedTPAt sk sm g (plus g s)) ds
        :~: evalDeltaLoopedTP t (compileGoIVMToDeltaLoopedTPAt sk sm g (plus g s)) ds
goiDeltaHaltStableCompiledAt sk sm g s capOk =
    goiDeltaHaltStable
        sm
        g
        s
        capOk
        (SS (SS (SS (SS (SS (SS (SS (SS SZ))))))))
        (buildGoIControllerTP (compileGoIWeightsAt sk g (plus g s)))
        (compileGoIControllerSpecAt sk g (plus g s))

-- | Concrete end-to-end halting stability theorem for 'compileGoIVMToDeltaLoopedTP'.
goiDeltaHaltStableCompiled ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (g :: Nat) ->
    foreach (s :: Nat) ->
    LE (Succ (plus g s)) (VMPredAlph m) ->
    foreach (t :: Nat) ->
    foreach (extra :: Nat) ->
    foreach (graph :: GoIGraph g) ->
    foreach (vmSt :: GoIVMState g) ->
    foreach (ds :: DeltaState (VMAlph m) VMRegLen VMMemRows (VMAlph m)) ->
    VMRel m sm g s graph vmSt ds ->
    foreach (stH :: VMStatus) ->
    eqVMStatus stH VMRun :~: False ->
    foreach (pH :: Fin g) ->
    foreach (stkH :: List StackTag) ->
    runGoIVM t s graph vmSt :~: MkGoIVMState stH pH stkH ->
    evalDeltaLoopedTP (plus t extra) (compileGoIVMToDeltaLoopedTP sm g (plus g s)) ds
        :~: evalDeltaLoopedTP t (compileGoIVMToDeltaLoopedTP sm g (plus g s)) ds
goiDeltaHaltStableCompiled sm = goiDeltaHaltStableCompiledAt (sVMAlph sm) sm

--------------------------------------------------------------------------------
-- 8. Concrete verified BCI, DUP/ERA, and non-1D cyclic Interaction Combinator nets
--------------------------------------------------------------------------------

-- | Helper: construct a bounded index @Fin (Succ n)@ by Peano steps.
type N4 = Succ N3

type N6 = Succ (Succ N4)
type N10 = Succ (Succ N8)
type N16 = Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ N8)))))))
type N34 =
    Succ
        ( Succ
            ( Succ
                ( Succ
                    ( Succ
                        ( Succ
                            ( Succ
                                ( Succ
                                    ( Succ
                                        ( Succ
                                            ( Succ
                                                ( Succ
                                                    ( Succ
                                                        ( Succ
                                                            ( Succ
                                                                ( Succ
                                                                    (Succ (Succ N16))
                                                                )
                                                            )
                                                        )
                                                    )
                                                )
                                            )
                                        )
                                    )
                                )
                            )
                        )
                    )
                )
            )
        )

{- | Concrete net 1: Identity combinator @I@ (1 @CON@ cell + 1 @Exit@ = 4 ports).
Port 0 = Exit; Cell c0 = (1=Prin, 2=Aux1, 3=Aux2), wires 0<->1 and 2<->3.
Entry at port 1 with @[TagConR]@ halts at port 0 in 3 steps with @[TagConL]@.
-}
netI :: GoIGraph N4
netI =
    VCons
        (MkGoIPort RExit FZ FZ)
        ( VCons
            (MkGoIPort RConPrin (FS (FS (FS FZ))) (FS (FS FZ)))
            ( VCons
                (MkGoIPort RConAux1 FZ FZ)
                (VCons (MkGoIPort RConAux2 FZ FZ) VNil)
            )
        )

{- | Concrete net 2: Application @I I@ (3 @CON@ cells + 1 @Exit@ = 10 ports).
Port 0 = Exit; App = (1,2,3); f=I = (4,5,6); a=I = (7,8,9).
Entry at port 3 (@App.Aux2@) with @[TagConR]@ halts at port 0 in 11 steps with @[TagConL]@.
-}
netII :: GoIGraph N10
netII =
    VCons
        (MkGoIPort RExit FZ FZ)
        ( VCons
            (MkGoIPort RConPrin (FS (FS (FS (FS (FS (FS (FS FZ))))))) FZ)
            ( VCons
                (MkGoIPort RConAux1 (FS (FS (FS (FS FZ)))) (FS (FS (FS (FS FZ)))))
                ( VCons
                    (MkGoIPort RConAux2 (FS (FS (FS (FS FZ)))) (FS (FS (FS (FS FZ)))))
                    ( VCons
                        (MkGoIPort RConPrin (FS (FS (FS (FS (FS (FS FZ)))))) (FS (FS (FS (FS (FS FZ))))))
                        ( VCons
                            (MkGoIPort RConAux1 (FS FZ) (FS FZ))
                            ( VCons
                                (MkGoIPort RConAux2 (FS FZ) (FS FZ))
                                ( VCons
                                    (MkGoIPort RConPrin (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))) (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))
                                    ( VCons
                                        (MkGoIPort RConAux1 (FS (FS FZ)) (FS (FS FZ)))
                                        (VCons (MkGoIPort RConAux2 (FS (FS FZ)) (FS (FS FZ))) VNil)
                                    )
                                )
                            )
                        )
                    )
                )
            )
        )

{- | Concrete net 3: Composition combinator @B@ (5 @CON@ cells matching Lafont @fiveCellWires True@ + @Exit@ = 16 ports).
Cells: c1=(1,2,3), c2=(4,5,6), c3=(7,8,9), c4=(10,11,12), c5=(13,14,15).
Wires: 0<->1, 3<->4, 6<->7, 2<->10, 5<->13, 8<->14, 15<->11, 12<->9.
-}
netB :: GoIGraph N16
netB =
    VCons
        (MkGoIPort RExit FZ FZ)
        ( VCons
            (MkGoIPort RConPrin (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))) (FS (FS (FS (FS FZ)))))
            ( VCons
                (MkGoIPort RConAux1 FZ FZ)
                ( VCons
                    (MkGoIPort RConAux2 FZ FZ)
                    ( VCons
                        (MkGoIPort RConPrin (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))) (FS (FS (FS (FS (FS (FS (FS FZ))))))))
                        ( VCons
                            (MkGoIPort RConAux1 (FS (FS (FS FZ))) (FS (FS (FS FZ))))
                            ( VCons
                                (MkGoIPort RConAux2 (FS (FS (FS FZ))) (FS (FS (FS FZ))))
                                ( VCons
                                    (MkGoIPort RConPrin (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))))) (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))))
                                    ( VCons
                                        (MkGoIPort RConAux1 (FS (FS (FS (FS (FS (FS FZ)))))) (FS (FS (FS (FS (FS (FS FZ)))))))
                                        ( VCons
                                            (MkGoIPort RConAux2 (FS (FS (FS (FS (FS (FS FZ)))))) (FS (FS (FS (FS (FS (FS FZ)))))))
                                            ( VCons
                                                (MkGoIPort RConPrin (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))))) (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))
                                                ( VCons
                                                    (MkGoIPort RConAux1 (FS (FS FZ)) (FS (FS FZ)))
                                                    ( VCons
                                                        (MkGoIPort RConAux2 (FS (FS FZ)) (FS (FS FZ)))
                                                        ( VCons
                                                            (MkGoIPort RConPrin (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))) (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))
                                                            ( VCons
                                                                (MkGoIPort RConAux1 (FS (FS (FS (FS (FS FZ))))) (FS (FS (FS (FS (FS FZ))))))
                                                                (VCons (MkGoIPort RConAux2 (FS (FS (FS (FS (FS FZ))))) (FS (FS (FS (FS (FS FZ)))))) VNil)
                                                            )
                                                        )
                                                    )
                                                )
                                            )
                                        )
                                    )
                                )
                            )
                        )
                    )
                )
            )
        )

{- | Concrete net 4: Exchange combinator @C@ (5 @CON@ cells matching Lafont @fiveCellWires False@ + @Exit@ = 16 ports).
Cells: c1=(1,2,3), c2=(4,5,6), c3=(7,8,9), c4=(10,11,12), c5=(13,14,15).
Wires: 0<->1, 3<->4, 6<->7, 2<->10, 8<->11, 12<->13, 5<->14, 15<->9.
-}
netC :: GoIGraph N16
netC =
    VCons
        (MkGoIPort RExit FZ FZ)
        ( VCons
            (MkGoIPort RConPrin (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))) (FS (FS (FS (FS FZ)))))
            ( VCons
                (MkGoIPort RConAux1 FZ FZ)
                ( VCons
                    (MkGoIPort RConAux2 FZ FZ)
                    ( VCons
                        (MkGoIPort RConPrin (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))))) (FS (FS (FS (FS (FS (FS (FS FZ))))))))
                        ( VCons
                            (MkGoIPort RConAux1 (FS (FS (FS FZ))) (FS (FS (FS FZ))))
                            ( VCons
                                (MkGoIPort RConAux2 (FS (FS (FS FZ))) (FS (FS (FS FZ))))
                                ( VCons
                                    (MkGoIPort RConPrin (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))) (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))))))
                                    ( VCons
                                        (MkGoIPort RConAux1 (FS (FS (FS (FS (FS (FS FZ)))))) (FS (FS (FS (FS (FS (FS FZ)))))))
                                        ( VCons
                                            (MkGoIPort RConAux2 (FS (FS (FS (FS (FS (FS FZ)))))) (FS (FS (FS (FS (FS (FS FZ)))))))
                                            ( VCons
                                                (MkGoIPort RConPrin (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))) (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))))
                                                ( VCons
                                                    (MkGoIPort RConAux1 (FS (FS FZ)) (FS (FS FZ)))
                                                    ( VCons
                                                        (MkGoIPort RConAux2 (FS (FS FZ)) (FS (FS FZ)))
                                                        ( VCons
                                                            (MkGoIPort RConPrin (FS (FS (FS (FS (FS FZ))))) (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))
                                                            ( VCons
                                                                (MkGoIPort RConAux1 (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))) (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))))
                                                                (VCons (MkGoIPort RConAux2 (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))) (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))) VNil)
                                                            )
                                                        )
                                                    )
                                                )
                                            )
                                        )
                                    )
                                )
                            )
                        )
                    )
                )
            )
        )

{- | Concrete net 5: Full combinator application @((B I) I) I@ (11 @CON@ cells + 1 @Exit@ = 34 ports).
Layout:
  0        = Exit
  1..3     = App3 (top: ((B I) I) I), Aux2<->0, Prin<->4 (App2.Aux2? App2 root=6), Aux1<->31 (I3.Prin)
  4..6     = App2 ((B I) I), Aux2<->1, Prin<->9 (App1.Aux2), Aux1<->28 (I2.Prin)
  7..9     = App1 (B I), Aux2<->4, Prin<->10 (B.c1.Prin), Aux1<->25 (I1.Prin)
  10..24   = B (5 CON cells: c1=10..12, c2=13..15, c3=16..18, c4=19..21, c5=22..24; out=7)
  25..27   = I1 (out=8)
  28..30   = I2 (out=5)
  31..33   = I3 (out=2)
Entry at port 3 (@App3.Aux2@) with @[TagConR]@ reduces @B I I I = I@ and halts at port 0 with @[TagConL]@.
-}
netBIII :: GoIGraph N34
netBIII =
    VCons
        (MkGoIPort RExit FZ FZ)
        ( VCons
            -- App3 (1,2,3): Prin<->6 (App2.Aux2), Aux1<->31 (I3.Prin), Aux2<->0 (Exit)
            (MkGoIPort RConPrin (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))))))))))))))))))))) FZ)
            ( VCons
                (MkGoIPort RConAux1 (FS (FS (FS (FS (FS (FS FZ)))))) (FS (FS (FS (FS (FS (FS FZ)))))))
                ( VCons
                    (MkGoIPort RConAux2 (FS (FS (FS (FS (FS (FS FZ)))))) (FS (FS (FS (FS (FS (FS FZ)))))))
                    ( VCons
                        -- App2 (4,5,6): Prin<->9 (App1.Aux2), Aux1<->28 (I2.Prin), Aux2<->1 (App3.Prin)
                        (MkGoIPort RConPrin (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))))))))))))))))))) (FS FZ))
                        ( VCons
                            (MkGoIPort RConAux1 (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))) (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))
                            ( VCons
                                (MkGoIPort RConAux2 (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))) (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))
                                ( VCons
                                    -- App1 (7,8,9): Prin<->10 (B.c1.Prin), Aux1<->25 (I1.Prin), Aux2<->4 (App2.Prin)
                                    (MkGoIPort RConPrin (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))))))))))))))) (FS (FS (FS (FS FZ)))))
                                    ( VCons
                                        (MkGoIPort RConAux1 (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))) (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))
                                        ( VCons
                                            (MkGoIPort RConAux2 (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))) (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))
                                            ( VCons
                                                -- B.c1 (10,11,12): Prin<->7, Aux1<->19, Aux2<->13
                                                (MkGoIPort RConPrin (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))))))))) (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))))
                                                ( VCons
                                                    (MkGoIPort RConAux1 (FS (FS (FS (FS (FS (FS (FS FZ))))))) (FS (FS (FS (FS (FS (FS (FS FZ))))))))
                                                    ( VCons
                                                        (MkGoIPort RConAux2 (FS (FS (FS (FS (FS (FS (FS FZ))))))) (FS (FS (FS (FS (FS (FS (FS FZ))))))))
                                                        ( VCons
                                                            -- B.c2 (13,14,15): Prin<->12, Aux1<->22, Aux2<->16
                                                            (MkGoIPort RConPrin (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))))))))))))) (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))))))))
                                                            ( VCons
                                                                (MkGoIPort RConAux1 (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))) (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))))
                                                                ( VCons
                                                                    (MkGoIPort RConAux2 (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))) (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))))
                                                                    ( VCons
                                                                        -- B.c3 (16,17,18): Prin<->15, Aux1<->23, Aux2<->21
                                                                        (MkGoIPort RConPrin (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))))))))))))) (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))))))))))))
                                                                        ( VCons
                                                                            (MkGoIPort RConAux1 (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))))) (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))))))
                                                                            ( VCons
                                                                                (MkGoIPort RConAux2 (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))))) (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))))))
                                                                                ( VCons
                                                                                    -- B.c4 (19,20,21): Prin<->11, Aux1<->24, Aux2<->18
                                                                                    (MkGoIPort RConPrin (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))))))))))))))) (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))))))))))
                                                                                    ( VCons
                                                                                        (MkGoIPort RConAux1 (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))) (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))
                                                                                        ( VCons
                                                                                            (MkGoIPort RConAux2 (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))) (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))
                                                                                            ( VCons
                                                                                                -- B.c5 (22,23,24): Prin<->14, Aux1<->17, Aux2<->20
                                                                                                (MkGoIPort RConPrin (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))))))) (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))))))))))))
                                                                                                ( VCons
                                                                                                    (MkGoIPort RConAux1 (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))))) (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))))))
                                                                                                    ( VCons
                                                                                                        (MkGoIPort RConAux2 (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))))) (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))))))
                                                                                                        ( VCons
                                                                                                            -- I1 (25,26,27): out=8 (App1.Aux1)
                                                                                                            (MkGoIPort RConPrin (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))))))))))))))))) (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))))))))))))))))))
                                                                                                            ( VCons
                                                                                                                (MkGoIPort RConAux1 (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))) (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))
                                                                                                                ( VCons
                                                                                                                    (MkGoIPort RConAux2 (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))) (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))
                                                                                                                    ( VCons
                                                                                                                        -- I2 (28,29,30): out=5 (App2.Aux1)
                                                                                                                        (MkGoIPort RConPrin (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))))))))))))))))))))) (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))))))))))))))))))))
                                                                                                                        ( VCons
                                                                                                                            (MkGoIPort RConAux1 (FS (FS (FS (FS (FS FZ))))) (FS (FS (FS (FS (FS FZ))))))
                                                                                                                            ( VCons
                                                                                                                                (MkGoIPort RConAux2 (FS (FS (FS (FS (FS FZ))))) (FS (FS (FS (FS (FS FZ))))))
                                                                                                                                ( VCons
                                                                                                                                    -- I3 (31,32,33): out=2 (App3.Aux1)
                                                                                                                                    (MkGoIPort RConPrin (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))))))))))))))))))))))) (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))))))))))))))))))))))))
                                                                                                                                    ( VCons
                                                                                                                                        (MkGoIPort RConAux1 (FS (FS FZ)) (FS (FS FZ)))
                                                                                                                                        (VCons (MkGoIPort RConAux2 (FS (FS FZ)) (FS (FS FZ))) VNil)
                                                                                                                                    )
                                                                                                                                )
                                                                                                                            )
                                                                                                                        )
                                                                                                                    )
                                                                                                                )
                                                                                                            )
                                                                                                        )
                                                                                                    )
                                                                                                )
                                                                                            )
                                                                                        )
                                                                                    )
                                                                                )
                                                                            )
                                                                        )
                                                                    )
                                                                )
                                                            )
                                                        )
                                                    )
                                                )
                                            )
                                        )
                                    )
                                )
                            )
                        )
                    )
                )
            )
        )

{- | Concrete net 6: @DUP@ + @CON(I)@ + @ERA@ + @Exit@ (8 ports).
Port 0 = Exit; DUP d=(1,2,3) wired 0<->1, 2<->4 (I), 3<->7 (ERA); CON I=(4,5,6); ERA=(7).
@[TagDupL, TagConR]@ routes through @I@ and exits with @[TagDupL, TagConL]@ in 5 steps;
@[TagDupR, TagConR]@ routes into @ERA@ and halts 'VMStuck' in 2 steps.
-}
netDupEra :: GoIGraph N8
netDupEra =
    VCons
        (MkGoIPort RExit FZ FZ)
        ( VCons
            (MkGoIPort RDupPrin (FS (FS (FS (FS FZ)))) (FS (FS (FS (FS (FS (FS (FS FZ))))))))
            ( VCons
                (MkGoIPort RDupAux1 FZ FZ)
                ( VCons
                    (MkGoIPort RDupAux2 FZ FZ)
                    ( VCons
                        (MkGoIPort RConPrin (FS (FS (FS (FS (FS (FS FZ)))))) (FS (FS (FS (FS (FS FZ))))))
                        ( VCons
                            (MkGoIPort RConAux1 (FS (FS FZ)) (FS (FS FZ)))
                            ( VCons
                                (MkGoIPort RConAux2 (FS (FS FZ)) (FS (FS FZ)))
                                (VCons (MkGoIPort REra (FS (FS (FS FZ))) (FS (FS (FS FZ)))) VNil)
                            )
                        )
                    )
                )
            )
        )

{- | Concrete net 7 (negative control): non-1D cyclic wiring graph (6 ports, non-adjacent jumps 1->4->2->1).
Cell cA=(1,2,3), cB=(4,5, unused): wires 1(Prin)->4(Aux1)->2(Prin)... actually:
Port 1 (RConPrin): pop ConL -> port 4 (RConAux1, non-adjacent jump!)
Port 4 (RConAux1): push ConL -> port 5 (RConPrin)
Port 5 (RConPrin): pop ConL -> port 2 (RConAux1, non-adjacent jump!)
Port 2 (RConAux1): push ConL -> port 1 (RConPrin) -> period-4 non-1D cycle at constant stack depth!
-}
netCycle :: GoIGraph N6
netCycle =
    VCons
        (MkGoIPort RExit FZ FZ)
        ( VCons
            (MkGoIPort RConPrin (FS (FS (FS (FS FZ)))) FZ)
            ( VCons
                (MkGoIPort RConAux1 (FS FZ) (FS FZ))
                ( VCons
                    (MkGoIPort RExit (FS (FS (FS FZ))) (FS (FS (FS FZ))))
                    ( VCons
                        (MkGoIPort RConAux1 (FS (FS (FS (FS (FS FZ))))) (FS (FS (FS (FS (FS FZ))))))
                        (VCons (MkGoIPort RConPrin (FS (FS FZ)) FZ) VNil)
                    )
                )
            )
        )

-- | Helper building @LE n n@ from an explicit singleton @SNat n@.
capLE :: forall {n :: Nat}. SNat n -> LE n n
capLE SZ = LEZero
capLE (SS m) = LESucc (capLE m)

-- | Capacity certificate for 'netI': @g = 4, s = 3, m = 0@ (@4 + 3 = 7 < 8@).
capI :: LE (Succ (plus N4 N3)) (VMPredAlph Zero)
capI = capLE (SS (SS (SS (SS (SS (SS (SS (SS SZ))))))))

-- | Capacity certificate for 'netII': @g = 10, s = 4, m = 7@ (@10 + 4 = 14 < 15@).
capII :: LE (Succ (plus N10 N4)) (VMPredAlph (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
capII =
    capLE
        (SS (SS (SS (SS (SS (SS (SS (SS (SS (SS (SS (SS (SS (SS (SS SZ)))))))))))))))

-- | Capacity certificate for 'netB': @g = 16, s = 6, m = 15@ (@16 + 6 = 22 < 23@).
capB :: LE (Succ (plus N16 N6)) (VMPredAlph (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))
capB =
    capLE
        (SS (SS (SS (SS (SS (SS (SS (SS (SS (SS (SS (SS (SS (SS (SS (SS (SS (SS (SS (SS (SS (SS (SS SZ)))))))))))))))))))))))

-- | Capacity certificate for 'netC': @g = 16, s = 6, m = 15@ (@16 + 6 = 22 < 23@).
capC :: LE (Succ (plus N16 N6)) (VMPredAlph (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))
capC =
    capLE
        (SS (SS (SS (SS (SS (SS (SS (SS (SS (SS (SS (SS (SS (SS (SS (SS (SS (SS (SS (SS (SS (SS (SS SZ)))))))))))))))))))))))

-- | Capacity certificate for 'netBIII': @g = 34, s = 8, m = 35@ (@34 + 8 = 42 < 43@).
capBIII :: LE (Succ (plus N34 N8)) (VMPredAlph (Succ N34))
capBIII =
    capLE
        ( SS
            ( SS
                ( SS
                    ( SS
                        ( SS
                            ( SS
                                ( SS
                                    ( SS
                                        ( SS
                                            ( SS
                                                ( SS
                                                    ( SS
                                                        ( SS
                                                            ( SS
                                                                ( SS
                                                                    ( SS
                                                                        ( SS
                                                                            ( SS
                                                                                ( SS
                                                                                    ( SS
                                                                                        ( SS
                                                                                            ( SS
                                                                                                ( SS
                                                                                                    ( SS
                                                                                                        ( SS
                                                                                                            ( SS
                                                                                                                ( SS
                                                                                                                    ( SS
                                                                                                                        ( SS
                                                                                                                            ( SS
                                                                                                                                ( SS
                                                                                                                                    ( SS
                                                                                                                                        ( SS
                                                                                                                                            ( SS
                                                                                                                                                ( SS
                                                                                                                                                    ( SS
                                                                                                                                                        ( SS
                                                                                                                                                            ( SS
                                                                                                                                                                ( SS
                                                                                                                                                                    ( SS
                                                                                                                                                                        ( SS
                                                                                                                                                                            (SS (SS SZ))
                                                                                                                                                                        )
                                                                                                                                                                    )
                                                                                                                                                                )
                                                                                                                                                            )
                                                                                                                                                        )
                                                                                                                                                    )
                                                                                                                                                )
                                                                                                                                            )
                                                                                                                                        )
                                                                                                                                    )
                                                                                                                                )
                                                                                                                            )
                                                                                                                        )
                                                                                                                    )
                                                                                                                )
                                                                                                            )
                                                                                                        )
                                                                                                    )
                                                                                                )
                                                                                            )
                                                                                        )
                                                                                    )
                                                                                )
                                                                            )
                                                                        )
                                                                    )
                                                                )
                                                            )
                                                        )
                                                    )
                                                )
                                            )
                                        )
                                    )
                                )
                            )
                        )
                    )
                )
            )
        )

-- | Capacity certificate for 'netDupEra': @g = 8, s = 4, m = 5@ (@8 + 4 = 12 < 13@).
capDupEra :: LE (Succ (plus N8 N4)) (VMPredAlph (Succ (Succ (Succ (Succ (Succ Zero))))))
capDupEra =
    capLE
        (SS (SS (SS (SS (SS (SS (SS (SS (SS (SS (SS (SS (SS SZ)))))))))))))

-- | Capacity certificate for 'netCycle': @g = 6, s = 3, m = 2@ (@6 + 3 = 9 < 10@).
capCycle :: LE (Succ (plus N6 N3)) (VMPredAlph (Succ (Succ Zero)))
capCycle =
    capLE
        (SS (SS (SS (SS (SS (SS (SS (SS (SS (SS SZ))))))))))

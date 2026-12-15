{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Verified looped length-indexed RASP (@LoopedDRASP@) and looped discrete
Transformer Programs (@LoopedTProgram@), with certified bidirectional
compilation, adaptive fixed-point halting stability, length-polymorphic
running-XOR / parity beyond AC0, and a constant-weight Geometry of Interaction
traced routing machine.

See Note [Looped DRASP and Looped Transformer Programs],
Note [Length-polymorphic parity beyond AC0], and
Note [Looped TPrograms and Geometry of Interaction].
-}
module Data.Transformer.RASP.Looped.Dependent (
    -- * Block tag, natural bounds, sequence equality, and right-neighbor routing
    FixedBlock (..),
    leNat (..),
    leNatStepFalse,
    leNatFinBound,
    leNatFinPredBound,
    eqSSeqFin (..),
    eqSSeqFinRefl,
    eqSSeqFinSound,
    sseqAtApplyMLP2,
    nextTokStream (..),
    nextTokAtMax,
    nextTokAtWeaken,
    FinView (..),
    liftFinView (..),
    viewMax (..),
    unviewMax (..),
    unviewViewMax,
    viewUnviewMax,
    eqFinWeaken,
    neWeakenMax,
    neMaxWeaken,

    -- * Looped DRASP and Looped Transformer Programs
    LoopedDRASP (..),
    LoopedTProgram (..),
    unLoopedDRASP (..),
    unLoopedTP (..),
    stepLoopedDRASP (..),
    stepLoopedTP (..),
    evalLoopedDRASP (..),
    evalLoopedTP (..),
    ifFixedContinueDRASP (..),
    evalLoopedUntilFixDRASP (..),
    ifFixedContinueTP (..),
    evalLoopedUntilFixTP (..),

    -- * Bidirectional certified compiler/decompiler bridge for looped programs
    compileLoopedToTP (..),
    decompileLoopedTP (..),
    compileLoopedStepSound,
    decompileLoopedStepSound,
    compileLoopedSound,
    decompileLoopedSound,
    compileDecompileLoopedId,
    loopedTpRoundTripSem,
    loopedDraspRoundTripSem,

    -- * Loop composition, adaptive fixed-point stability, and early-halting equivalence
    evalLoopedAddDRASP,
    evalLoopedAddTP,
    evalLoopedFixedPointDRASP,
    evalLoopedFixedPointTP,
    evalLoopedAfterFixedPointDRASP,
    evalLoopedAfterFixedPointTP,
    evalLoopedUntilFixEqDRASP,
    evalLoopedUntilFixEqTP,

    -- * Flagship Circuit 1: Exact length-polymorphic running-XOR / parity beyond AC0
    ParityAlph,
    xorBool (..),
    xorBoolComm,
    encodePendingBit (..),
    encodePendingSeq (..),
    encodeDoneBit (..),
    initHeadBit (..),
    encodeParityInit (..),
    decodeParityBit (..),
    decodeParitySeq (..),
    parityFromPrev (..),
    parityStepFn (..),
    parityStepRow (..),
    parityStepTable (..),
    lookupParityRow,
    lookupParityTable,
    ParityCtx,
    tpLoopParityWith (..),
    draspLoopParityWith (..),
    tpLoopParity (..),
    draspLoopParity (..),
    decompileLoopParityEq,
    compileLoopParityEq,
    runningXorAcc (..),
    runningXorRef (..),
    foldXorAcc (..),
    foldXorRef (..),
    ifBoolVal (..),
    ifLeNat (..),
    parityExpectedState (..),
    evalRunningXorTP (..),
    evalRunningXorDRASP (..),
    evalWholeParityTP (..),
    evalWholeParityDRASP (..),
    tpLoopParityFrontier,
    tpLoopParityCorrect,
    draspLoopParityCorrect,
    tpLoopParityWholeCorrect,
    draspLoopParityWholeCorrect,
    tpLoopParityFixedPoint,
    tpLoopParityExtraStepsStable,

    -- * Flagship Circuit 2: Constant-weight Geometry of Interaction traced routing machine
    GoIAlph,
    GoIGate (..),
    GoIDir (..),
    invertGoIDir (..),
    GoIConfig (..),
    emitsRight (..),
    emitsLeft (..),
    goiIncomingFromBools (..),
    goiIncomingFn (..),
    goiIncomingRow (..),
    goiIncomingTable (..),
    goiUpdateWire (..),
    goiUpdateTurn (..),
    goiUpdateExitEmpty (..),
    goiUpdateFn (..),
    goiUpdateRow (..),
    goiUpdateTable (..),
    lookupGoiIncomingRow,
    lookupGoiIncomingTable,
    lookupGoiUpdateRow,
    lookupGoiUpdateTable,
    GoICtx,
    GoITable,
    tpLoopGoI (..),
    draspLoopGoI (..),
    stdGoILoopTP,
    stdGoILoopDRASP,
    decompileLoopGoIEq,
    compileLoopGoIEq,
    goiEmptyCell (..),
    goiActiveCell (..),
    goiCellAt (..),
    encodeGoIRow (..),
    indicesVec (..),
    mapFSVecLocal (..),
    encodeGoIConfig (..),
    sseqAtEncodeGoI,
    leftIdxOf (..),
    rightIdxOn (..),
    rightIdxOf (..),
    goiLandOn (..),
    goiLand (..),
    goiMoveROn (..),
    goiMoveR (..),
    goiMoveL (..),
    goiStepOnGate (..),
    goiStep (..),
    iterGoI (..),
    GoINotExit (..),
    GoIWF (..),
    goiStepPreservesWF,
    tpGoIStepSim,
    tpGoISim,
    draspGoISim,
    tpGoIHaltFixedPoint,
    tpGoIHaltExtraStepsStable,
) where

import Data.Fin.Dependent (Fin (..), finToNat (..), weakenFin (..))
import Data.Nat.Dependent (Nat (..), plus (..))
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
    andBool (..),
    decompileTP (..),
    decompileTPSoundCat,
    eqFin (..),
    eqFinRefl,
    eqFinSound,
    evalDRASPCat (..),
    evalTPCat (..),
    finToNatWeaken,
    fromSNat (..),
    lookupTable1 (..),
    lookupTable2 (..),
    maxFin (..),
    raspReverse (..),
    raspReversePointwise,
    revFin (..),
    revFinInvol,
    revFinMax,
    revFinWeaken,
    sseqAt (..),
    sseqExt,
    tpApplyMLP2 (..),
 )
import Data.Transformer.RASP.Tracr.Dependent (
    compileDRASPToTP (..),
    compileDecompileTPId,
    compileToTPSoundCat,
    prevTokAtSucc,
    prevTokAtZero,
    prevTokStream (..),
 )
import Data.Type.Equality.Dependent (cong, sym, trans, (:~:) (Refl))
import Data.Vec.Dependent (Vec (..))
import GHC.List (List)
import Prelude (Bool (..))

{- Note [Looped DRASP and Looped Transformer Programs]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
This module extends length-indexed DRASP and discrete Transformer Programs to
weight-shared looped execution with certified totality.

Primary sources:
1. Mostafa Dehghani, Stephan Gouws, Oriol Vinyals, Jakob Uszkoreit, and
   Lukasz Kaiser (ICLR 2019, arXiv:1807.03819), "Universal Transformers":
   - Section 2.1 defines the parallel-in-time recurrent weight-shared
     Transformer transition block applied across steps t = 1..T.
   - Section 2.2 and Appendix C define Dynamic Halting (Adaptive Computation
     Time), where halted positions freeze and copy their state forward.
   - Appendix B analyzes the computational separation between recurrent
     Universal Transformers and fixed-depth Transformers.
2. Angeliki Giannou, Shashank Rajput, Jy-Yong Sohn, Kangwook Lee, Jason D. Lee,
   and Dimitris Papailiopoulos (ICML 2023, arXiv:2301.13196), "Looped
   Transformers as Programmable Computers":
   - Section 3 ("Iterative computation through a simple loop", "Input sequence
     format") feeds the output state of a constant-depth Transformer block back
     as the next step's input over a fixed sequence scratchpad.
   - Sections 4 and 5.1 ("The importance of loops", "Step 7 - Program
     Termination") construct constant-weight iterative blocks that converge to
     a fixed point upon termination.
3. Nikunj Saunshi, Nishanth Dikkala, Zhiyuan Li, Sanjiv Kumar, and Sashank J.
   Reddi (ICLR 2025, arXiv:2502.17416), "Reasoning with Latent Thoughts: On
   the Power of Looped Transformers":
   - Section 5.1 formalizes weight-shared looped blocks TF_{theta, T}.
   - Section 5.2 (Theorem 5.1) proves that a constant-depth looped block solves
     finite group composition for arbitrary lengths with shared parameters.
   - Section 5.3 (Theorem 5.2) and Section 5.4 (Theorem 5.4) relate looped
     latent iterations to deep unlooped networks and explicit Chain-of-Thought.

Design and totality invariants:
- A 'LoopedTProgram k ctx' wraps one constant-depth discrete 'TProgram k ctx
  VCat' mapping a categorical state stream @SSeq n (Fin k)@ to the next state
  stream @SSeq n (Fin k)@. A 'LoopedDRASP k ctx' wraps one 'DRASPProg k ctx
  VCat'. Both representations are independent of sequence length @n@ and
  iteration budget @t@.
- 'evalLoopedTP' and 'evalLoopedDRASP' iterate by structural recursion on the
  Peano step budget @t :: Nat@, so every definition and proof in this module
  remains strictly total with zero partiality and zero TERMINATING assumptions.
- 'evalLoopedUntilFixTP' and 'evalLoopedUntilFixDRASP' implement discrete
  adaptive halting: execution stops immediately when @step s == s@. Theorems
  'evalLoopedUntilFixEqTP' and 'evalLoopedUntilFixEqDRASP' prove that early
  halting on convergence always equals full-budget execution for every budget
  @t@, length @n@, looped program, and initial state.
- 'evalLoopedAfterFixedPointTP' proves adaptive test-time compute stability:
  once a state reaches a fixed point after @t@ steps, running any @extra@
  additional steps preserves the exact state stream.
-}

{- Note [Length-polymorphic parity beyond AC0]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Unlooped fixed-depth hard-attention Transformers belong to AC0 and cannot
compute Parity (or running XOR) over unbounded sequence lengths (Michael Hahn,
TACL 2020, arXiv:1906.06755, "Theoretical Limitations of Self-Attention in
Neural Sequence Models"; Furst, Saxe, and Sipser 1984). Parity is also the
simplest finite group composition task (G = Z_2; cf. Saunshi et al., ICLR 2025,
arXiv:2502.17416, Section 5.2, Theorem 5.1).

'tpLoopParity' is a 2-layer constant-weight 'LoopedTProgram' over alphabet
@ParityAlph = 6@ (independent of sequence length @n@):
- Each cell stores @(inputBit, status)@ where @status@ is Pending, Done 0, or
  Done 1.
- Layer 1 reads the left neighbor via causal 'PosPrev' + 'CatNearestLeft'
  attention ('prevTokStream').
- Layer 2 applies a 6x6 'TCatMLP2' table ('parityStepTable'): positions that
  are already Done freeze forever (discrete ACT state copying), while a Pending
  position transitions to @Done (inputBit xor prevParity)@ as soon as its left
  neighbor is Done.
- Theorem 'tpLoopParityFrontier' proves the exact prefix-frontier invariant at
  every step @t@ and every position @i@ for every length @n@.
- Theorems 'tpLoopParityCorrect' and 'tpLoopParityWholeCorrect' deduce exact
  running-XOR at all positions and exact whole-sequence parity after @n@ steps
  for every @n :: Nat@.
- Theorems 'tpLoopParityFixedPoint' and 'tpLoopParityExtraStepsStable' prove
  that step @n@ is an exact fixed point, so any additional test-time iterations
  leave the output unchanged.
-}

{- Note [Looped TPrograms and Geometry of Interaction]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
In Jean-Yves Girard's Geometry of Interaction (GoI I, 1989) and the categorical
axiomatization by Samson Abramsky, Esfandiar Haghverdi, and Philip J. Scott
(MSCS 2002, "Geometry of Interaction and Linear Combinatory Algebras"),
cut-elimination executes dynamically by routing a polarized token around a
static wiring graph through Girard's Execution Formula

    Ex(u, sigma) = (1 - sigma^2) * sum_{k >= 0} u (sigma u)^k (1 - sigma^2),

which is categorically the trace operator Tr^U_{X,Y}(f) of a traced symmetric
monoidal category (Joyal, Street, and Verity 1996, Int-construction).

Structural correspondence and exact scope boundary:
1. Acyclic fixed-depth 'TProgram's can compose only a fixed constant number of
   hops per forward pass. They cannot evaluate the feedback sum of Ex(u, sigma)
   over wiring graphs of arbitrary length @n@.
2. A constant-weight 'LoopedTProgram' adds a genuine feedback loop over the
   residual state @SSeq n (Fin k)@. 'tpLoopGoI' is a 6-layer constant-weight
   'LoopedTProgram' over alphabet @GoIAlph = 8@ (4 positional routing heads
   computing left and right neighbors via 'PosPrev' and 'PosAntiDiag', plus 2
   'TCatMLP2' tables encoding local wires, axiom/cut reflectors, and absorbing
   interface exit ports).
3. Theorem 'tpGoISim' proves that for every sequence length @n = Succ m@, every
   boundary-closed wiring net @gates :: SSeq (Succ m) GoIGate@, every
   well-formed token configuration @cfg@, and every iteration budget @t@,
   @evalLoopedTP t sn (tpLoopGoI MkFixedBlock)@ simulates @iterGoI t sm gates cfg@
   step-for-step. Theorem 'tpGoIHaltFixedPoint' proves that arrival at any
   interface exit port reaches an exact fixed point of the looped block.
4. Boundary between fixed-tape looped routing and full dynamic GoI /
   Interaction Nets (Lafont 1990): a fixed-length 'LoopedTProgram' over
   @SSeq n (Fin k)@ faithfully realizes bounded-space, static-topology traced
   token machines (multiplicative/additive linear wiring, axiom-cut reflection,
   and terminating trace loops on any fixed input length @n@). Full
   exponential-box duplication (!-boxes with unbounded token-copy stacks) or
   dynamic graph-rewriting Interaction Nets that allocate fresh nodes require
   either a bounded exponential depth encoded in @k@ and @n@, or dynamic tape
   growth (autoregressive scratchpad expansion; cf. Dehghani et al. 2019
   Appendix B and Saunshi et al. 2025 Section 5.4 Theorem 5.4).
-}

--------------------------------------------------------------------------------
-- 1. Block tag, natural bounds, sequence equality, and right-neighbor routing
--------------------------------------------------------------------------------

-- | Single-constructor tag giving fixed-weight tables and looped blocks checked equations.
data FixedBlock
    = MkFixedBlock

-- | Boolean less-than-or-equal comparison on Peano naturals.
leNat :: Nat -> Nat -> Bool
leNat Zero _ = True
leNat (Succ _) Zero = False
leNat (Succ a) (Succ b) = leNat a b

-- | If @a <= r@ is 'False', then @Succ a <= r@ is also 'False'.
leNatStepFalse ::
    foreach (a :: Nat) ->
    foreach (r :: Nat) ->
    leNat a r :~: False ->
    leNat (Succ a) r :~: False
leNatStepFalse Zero _ eq = case eq of {}
leNatStepFalse (Succ _) Zero _ = Refl
leNatStepFalse (Succ a') (Succ r') eq = leNatStepFalse a' r' eq

-- | Every index @i :: Fin (Succ m)@ satisfies @finToNat i <= m@.
leNatFinPredBound ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (i :: Fin (Succ m)) ->
    leNat (finToNat i) (fromSNat sm) :~: True
leNatFinPredBound _ FZ = Refl
leNatFinPredBound SZ (FS z) = case z of {}
leNatFinPredBound (SS sm') (FS j) = leNatFinPredBound sm' j

-- | Every index @i :: Fin n@ satisfies @finToNat i <= n@.
leNatFinBound ::
    forall {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (i :: Fin n) ->
    leNat (finToNat i) (fromSNat sn) :~: True
leNatFinBound SZ i = case i of {}
leNatFinBound (SS _) FZ = Refl
leNatFinBound (SS sm) (FS j) = leNatFinBound sm j

-- | Structural equality check on two categorical state streams.
eqSSeqFin :: forall {k :: Nat} {n :: Nat}. SSeq n (Fin k) -> SSeq n (Fin k) -> Bool
eqSSeqFin VNil VNil = True
eqSSeqFin (VCons x xs) (VCons y ys) = andBool (eqFin x y) (eqSSeqFin xs ys)

-- | 'eqSSeqFin' is reflexive.
eqSSeqFinRefl ::
    forall {k :: Nat} {n :: Nat}.
    foreach (xs :: SSeq n (Fin k)) ->
    eqSSeqFin xs xs :~: True
eqSSeqFinRefl VNil = Refl
eqSSeqFinRefl (VCons x xs) =
    case eqFinRefl x of
        Refl -> eqSSeqFinRefl xs

-- | Boolean helper: @andBool a b ~ True@ implies @a ~ True@.
andBoolTrueL ::
    foreach (a :: Bool) ->
    foreach (b :: Bool) ->
    andBool a b :~: True ->
    a :~: True
andBoolTrueL True _ _ = Refl
andBoolTrueL False _ eq = case eq of {}

-- | Boolean helper: @andBool a b ~ True@ implies @b ~ True@.
andBoolTrueR ::
    foreach (a :: Bool) ->
    foreach (b :: Bool) ->
    andBool a b :~: True ->
    b :~: True
andBoolTrueR True _ eq = eq
andBoolTrueR False _ eq = case eq of {}

-- | Soundness of 'eqSSeqFin': 'True' implies propositional equality.
eqSSeqFinSound ::
    forall {k :: Nat} {n :: Nat}.
    foreach (xs :: SSeq n (Fin k)) ->
    foreach (ys :: SSeq n (Fin k)) ->
    eqSSeqFin xs ys :~: True ->
    xs :~: ys
eqSSeqFinSound VNil VNil _ = Refl
eqSSeqFinSound (VCons x xs) (VCons y ys) eq =
    case eqFinSound x y (andBoolTrueL (eqFin x y) (eqSSeqFin xs ys) eq) of
        Refl ->
            case eqSSeqFinSound xs ys (andBoolTrueR (eqFin x x) (eqSSeqFin xs ys) eq) of
                Refl -> Refl

-- | Reading @tpApplyMLP2 tbl xs ys@ at position @i@ looks up @(xs[i], ys[i])@.
sseqAtApplyMLP2 ::
    forall {k :: Nat} {n :: Nat}.
    foreach (tbl :: Vec (Vec (Fin k) k) k) ->
    foreach (xs :: SSeq n (Fin k)) ->
    foreach (ys :: SSeq n (Fin k)) ->
    foreach (i :: Fin n) ->
    sseqAt (tpApplyMLP2 tbl xs ys) i :~: lookupTable2 tbl (sseqAt xs i) (sseqAt ys i)
sseqAtApplyMLP2 _ VNil VNil i = case i of {}
sseqAtApplyMLP2 _ (VCons _ _) (VCons _ _) FZ = Refl
sseqAtApplyMLP2 tbl (VCons _ xs) (VCons _ ys) (FS j) = sseqAtApplyMLP2 tbl xs ys j

-- | Right-neighbor stream built from 'raspReverse' and 'prevTokStream'.
nextTokStream :: forall {k :: Nat} {n :: Nat}. SNat n -> SSeq n (Fin k) -> SSeq n (Fin k)
nextTokStream SZ VNil = VNil
nextTokStream (SS m) xs = raspReverse (SS m) (prevTokStream (SS m) (raspReverse (SS m) xs))

-- | At the last position @maxFin sm@, 'nextTokStream' falls back to @xs[maxFin sm]@.
nextTokAtMax ::
    forall {k :: Nat} {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (xs :: SSeq (Succ m) (Fin k)) ->
    sseqAt (nextTokStream (SS sm) xs) (maxFin sm) :~: sseqAt xs (maxFin sm)
nextTokAtMax sm xs =
    trans
        (raspReversePointwise (SS sm) (prevTokStream (SS sm) (raspReverse (SS sm) xs)) (maxFin sm))
        ( case revFinMax sm of
            Refl ->
                trans
                    (prevTokAtZero sm (raspReverse (SS sm) xs))
                    ( trans
                        (raspReversePointwise (SS sm) xs FZ)
                        ( case revFinMax sm of
                            Refl ->
                                case revFinInvol (SS sm) (maxFin sm) of
                                    Refl -> Refl
                        )
                    )
        )

-- | At any non-final position @weakenFin j@, 'nextTokStream' reads the right neighbor @xs[FS j]@.
nextTokAtWeaken ::
    forall {k :: Nat} {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (xs :: SSeq (Succ m) (Fin k)) ->
    foreach (j :: Fin m) ->
    sseqAt (nextTokStream (SS sm) xs) (weakenFin j) :~: sseqAt xs (FS j)
nextTokAtWeaken sm xs j =
    trans
        (raspReversePointwise (SS sm) (prevTokStream (SS sm) (raspReverse (SS sm) xs)) (weakenFin j))
        ( case revFinWeaken sm j of
            Refl ->
                trans
                    (prevTokAtSucc sm (raspReverse (SS sm) xs) (revFin sm j))
                    ( trans
                        (raspReversePointwise (SS sm) xs (weakenFin (revFin sm j)))
                        ( case revFinWeaken sm (revFin sm j) of
                            Refl ->
                                case revFinInvol sm j of
                                    Refl -> Refl
                        )
                    )
        )

-- | Classification of an index in @Fin (Succ m)@ as either the maximum index or strictly below it.
data FinView (m :: Nat)
    = AtMax
    | BelowMax (Fin m)

-- | Shift a 'FinView' one step right.
liftFinView :: forall {m :: Nat}. FinView m -> FinView (Succ m)
liftFinView AtMax = AtMax
liftFinView (BelowMax r) = BelowMax (FS r)

-- | Decompose an index in @Fin (Succ m)@ into 'AtMax' or @BelowMax r@.
viewMax :: forall {m :: Nat}. SNat m -> Fin (Succ m) -> FinView m
viewMax SZ FZ = AtMax
viewMax SZ (FS z) = case z of {}
viewMax (SS _) FZ = BelowMax FZ
viewMax (SS m') (FS j) = liftFinView (viewMax m' j)

-- | Reconstruct an index in @Fin (Succ m)@ from a 'FinView'.
unviewMax :: forall {m :: Nat}. SNat m -> FinView m -> Fin (Succ m)
unviewMax sm AtMax = maxFin sm
unviewMax _ (BelowMax r) = weakenFin r

-- | Helper: @unviewMax (SS m') (liftFinView v) :~: FS (unviewMax m' v)@.
unviewLift ::
    forall {m' :: Nat}.
    foreach (sm' :: SNat m') ->
    foreach (v :: FinView m') ->
    unviewMax (SS sm') (liftFinView v) :~: FS (unviewMax sm' v)
unviewLift _ AtMax = Refl
unviewLift _ (BelowMax _) = Refl

-- | 'unviewMax' is a left inverse of 'viewMax'.
unviewViewMax ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (i :: Fin (Succ m)) ->
    unviewMax sm (viewMax sm i) :~: i
unviewViewMax SZ FZ = Refl
unviewViewMax SZ (FS z) = case z of {}
unviewViewMax (SS _) FZ = Refl
unviewViewMax (SS m') (FS j) =
    trans
        (unviewLift m' (viewMax m' j))
        (cong FS (unviewViewMax m' j))

-- | 'viewMax' is a left inverse of 'unviewMax'.
viewUnviewMax ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (v :: FinView m) ->
    viewMax sm (unviewMax sm v) :~: v
viewUnviewMax SZ AtMax = Refl
viewUnviewMax SZ (BelowMax r) = case r of {}
viewUnviewMax (SS m') AtMax =
    case viewUnviewMax m' AtMax of
        Refl -> Refl
viewUnviewMax (SS _) (BelowMax FZ) = Refl
viewUnviewMax (SS m') (BelowMax (FS r')) =
    case viewUnviewMax m' (BelowMax r') of
        Refl -> Refl

-- | 'weakenFin' preserves 'eqFin'.
eqFinWeaken ::
    forall {m :: Nat}.
    foreach (j :: Fin m) ->
    foreach (r :: Fin m) ->
    eqFin (weakenFin j) (weakenFin r) :~: eqFin j r
eqFinWeaken FZ FZ = Refl
eqFinWeaken FZ (FS _) = Refl
eqFinWeaken (FS _) FZ = Refl
eqFinWeaken (FS j') (FS r') = eqFinWeaken j' r'

-- | A weakened index never equals 'maxFin'.
neWeakenMax ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (r :: Fin m) ->
    eqFin (weakenFin r) (maxFin sm) :~: False
neWeakenMax SZ r = case r of {}
neWeakenMax (SS _) FZ = Refl
neWeakenMax (SS m') (FS r') = neWeakenMax m' r'

-- | 'maxFin' never equals a weakened index.
neMaxWeaken ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (r :: Fin m) ->
    eqFin (maxFin sm) (weakenFin r) :~: False
neMaxWeaken SZ r = case r of {}
neMaxWeaken (SS _) FZ = Refl
neMaxWeaken (SS m') (FS r') = neMaxWeaken m' r'

--------------------------------------------------------------------------------
-- 2. Looped DRASP, Looped Transformer Programs, and Bidirectional Bridge
--------------------------------------------------------------------------------

-- | A constant-depth length-polymorphic 'DRASPProg' iterated in a weight-shared loop.
data LoopedDRASP (k :: Nat) (ctx :: List VarTy)
    = MkLoopedDRASP (DRASPProg k ctx VCat)

-- | A constant-depth discrete 'TProgram' iterated in a weight-shared loop.
data LoopedTProgram (k :: Nat) (ctx :: List VarTy)
    = MkLoopedTProgram (TProgram k ctx VCat)

-- | Extract the step block of a 'LoopedDRASP'.
unLoopedDRASP :: forall {k :: Nat} {ctx :: List VarTy}. LoopedDRASP k ctx -> DRASPProg k ctx VCat
unLoopedDRASP (MkLoopedDRASP prog) = prog

-- | Extract the step block of a 'LoopedTProgram'.
unLoopedTP :: forall {k :: Nat} {ctx :: List VarTy}. LoopedTProgram k ctx -> TProgram k ctx VCat
unLoopedTP (MkLoopedTProgram tp) = tp

-- | Execute one iteration of a 'LoopedDRASP' on a sequence state of length @n@.
stepLoopedDRASP ::
    forall {k :: Nat} {n :: Nat} {ctx :: List VarTy}.
    SNat n ->
    LoopedDRASP k ctx ->
    SSeq n (Fin k) ->
    SSeq n (Fin k)
stepLoopedDRASP sn (MkLoopedDRASP prog) s = evalDRASPCat sn prog s

-- | Execute one iteration of a 'LoopedTProgram' on a sequence state of length @n@.
stepLoopedTP ::
    forall {k :: Nat} {n :: Nat} {ctx :: List VarTy}.
    SNat n ->
    LoopedTProgram k ctx ->
    SSeq n (Fin k) ->
    SSeq n (Fin k)
stepLoopedTP sn (MkLoopedTProgram tp) s = evalTPCat sn tp s

-- | Run a 'LoopedDRASP' for exactly @t@ weight-shared loop iterations.
evalLoopedDRASP ::
    forall {k :: Nat} {n :: Nat} {ctx :: List VarTy}.
    Nat ->
    SNat n ->
    LoopedDRASP k ctx ->
    SSeq n (Fin k) ->
    SSeq n (Fin k)
evalLoopedDRASP Zero _ _ s = s
evalLoopedDRASP (Succ t) sn lp s = evalLoopedDRASP t sn lp (stepLoopedDRASP sn lp s)

-- | Run a 'LoopedTProgram' for exactly @t@ weight-shared loop iterations.
evalLoopedTP ::
    forall {k :: Nat} {n :: Nat} {ctx :: List VarTy}.
    Nat ->
    SNat n ->
    LoopedTProgram k ctx ->
    SSeq n (Fin k) ->
    SSeq n (Fin k)
evalLoopedTP Zero _ _ s = s
evalLoopedTP (Succ t) sn lp s = evalLoopedTP t sn lp (stepLoopedTP sn lp s)

-- | Branch helper for early-exit halting on convergence ('LoopedDRASP').
ifFixedContinueDRASP ::
    forall {k :: Nat} {n :: Nat} {ctx :: List VarTy}.
    Bool ->
    Nat ->
    SNat n ->
    LoopedDRASP k ctx ->
    SSeq n (Fin k) ->
    SSeq n (Fin k) ->
    SSeq n (Fin k)
ifFixedContinueDRASP True _ _ _ s _ = s
ifFixedContinueDRASP False t sn lp _ next = evalLoopedUntilFixDRASP t sn lp next

-- | Run a 'LoopedDRASP' up to @t@ iterations, halting early as soon as @step s == s@.
evalLoopedUntilFixDRASP ::
    forall {k :: Nat} {n :: Nat} {ctx :: List VarTy}.
    Nat ->
    SNat n ->
    LoopedDRASP k ctx ->
    SSeq n (Fin k) ->
    SSeq n (Fin k)
evalLoopedUntilFixDRASP Zero _ _ s = s
evalLoopedUntilFixDRASP (Succ t) sn lp s =
    ifFixedContinueDRASP (eqSSeqFin s (stepLoopedDRASP sn lp s)) t sn lp s (stepLoopedDRASP sn lp s)

-- | Branch helper for early-exit halting on convergence ('LoopedTProgram').
ifFixedContinueTP ::
    forall {k :: Nat} {n :: Nat} {ctx :: List VarTy}.
    Bool ->
    Nat ->
    SNat n ->
    LoopedTProgram k ctx ->
    SSeq n (Fin k) ->
    SSeq n (Fin k) ->
    SSeq n (Fin k)
ifFixedContinueTP True _ _ _ s _ = s
ifFixedContinueTP False t sn lp _ next = evalLoopedUntilFixTP t sn lp next

-- | Run a 'LoopedTProgram' up to @t@ iterations, halting early as soon as @step s == s@.
evalLoopedUntilFixTP ::
    forall {k :: Nat} {n :: Nat} {ctx :: List VarTy}.
    Nat ->
    SNat n ->
    LoopedTProgram k ctx ->
    SSeq n (Fin k) ->
    SSeq n (Fin k)
evalLoopedUntilFixTP Zero _ _ s = s
evalLoopedUntilFixTP (Succ t) sn lp s =
    ifFixedContinueTP (eqSSeqFin s (stepLoopedTP sn lp s)) t sn lp s (stepLoopedTP sn lp s)

-- | Forward Tracr compiler lifted to 'LoopedDRASP' -> 'LoopedTProgram'.
compileLoopedToTP ::
    forall {k :: Nat} {ctx :: List VarTy}.
    SNat k ->
    LoopedDRASP k ctx ->
    LoopedTProgram k ctx
compileLoopedToTP sk (MkLoopedDRASP prog) = MkLoopedTProgram (compileDRASPToTP sk prog)

-- | Lossless decompiler lifted to 'LoopedTProgram' -> 'LoopedDRASP'.
decompileLoopedTP ::
    forall {k :: Nat} {ctx :: List VarTy}.
    SNat k ->
    LoopedTProgram k ctx ->
    LoopedDRASP k ctx
decompileLoopedTP sk (MkLoopedTProgram tp) = MkLoopedDRASP (decompileTP sk tp)

-- | Single-step soundness of 'compileLoopedToTP'.
compileLoopedStepSound ::
    forall {k :: Nat} {n :: Nat} {ctx :: List VarTy}.
    foreach (sk :: SNat k) ->
    foreach (sn :: SNat n) ->
    foreach (lp :: LoopedDRASP k ctx) ->
    foreach (s :: SSeq n (Fin k)) ->
    stepLoopedTP sn (compileLoopedToTP sk lp) s :~: stepLoopedDRASP sn lp s
compileLoopedStepSound sk sn (MkLoopedDRASP prog) s = compileToTPSoundCat sk sn prog s

-- | Single-step soundness of 'decompileLoopedTP'.
decompileLoopedStepSound ::
    forall {k :: Nat} {n :: Nat} {ctx :: List VarTy}.
    foreach (sk :: SNat k) ->
    foreach (sn :: SNat n) ->
    foreach (lp :: LoopedTProgram k ctx) ->
    foreach (s :: SSeq n (Fin k)) ->
    stepLoopedDRASP sn (decompileLoopedTP sk lp) s :~: stepLoopedTP sn lp s
decompileLoopedStepSound sk sn (MkLoopedTProgram tp) s = decompileTPSoundCat sk sn tp s

-- | Multi-step soundness of 'compileLoopedToTP' for all loop budgets @t@ and sequence lengths @n@.
compileLoopedSound ::
    forall {k :: Nat} {n :: Nat} {ctx :: List VarTy}.
    foreach (sk :: SNat k) ->
    foreach (t :: Nat) ->
    foreach (sn :: SNat n) ->
    foreach (lp :: LoopedDRASP k ctx) ->
    foreach (s :: SSeq n (Fin k)) ->
    evalLoopedTP t sn (compileLoopedToTP sk lp) s :~: evalLoopedDRASP t sn lp s
compileLoopedSound _ Zero _ _ _ = Refl
compileLoopedSound sk (Succ t') sn lp s =
    case compileLoopedStepSound sk sn lp s of
        Refl -> compileLoopedSound sk t' sn lp (stepLoopedDRASP sn lp s)

-- | Multi-step soundness of 'decompileLoopedTP' for all loop budgets @t@ and sequence lengths @n@.
decompileLoopedSound ::
    forall {k :: Nat} {n :: Nat} {ctx :: List VarTy}.
    foreach (sk :: SNat k) ->
    foreach (t :: Nat) ->
    foreach (sn :: SNat n) ->
    foreach (lp :: LoopedTProgram k ctx) ->
    foreach (s :: SSeq n (Fin k)) ->
    evalLoopedDRASP t sn (decompileLoopedTP sk lp) s :~: evalLoopedTP t sn lp s
decompileLoopedSound _ Zero _ _ _ = Refl
decompileLoopedSound sk (Succ t') sn lp s =
    case decompileLoopedStepSound sk sn lp s of
        Refl -> decompileLoopedSound sk t' sn lp (stepLoopedTP sn lp s)

-- | Exact syntactic round-trip: 'compileLoopedToTP' is a left inverse of 'decompileLoopedTP'.
compileDecompileLoopedId ::
    forall {k :: Nat} {ctx :: List VarTy}.
    foreach (sk :: SNat k) ->
    foreach (lp :: LoopedTProgram k ctx) ->
    compileLoopedToTP sk (decompileLoopedTP sk lp) :~: lp
compileDecompileLoopedId sk (MkLoopedTProgram tp) = cong MkLoopedTProgram (compileDecompileTPId sk tp)

-- | Semantic round-trip on 'LoopedTProgram': @decompileLoopedTP@ then @compileLoopedToTP@.
loopedTpRoundTripSem ::
    forall {k :: Nat} {n :: Nat} {ctx :: List VarTy}.
    foreach (sk :: SNat k) ->
    foreach (t :: Nat) ->
    foreach (sn :: SNat n) ->
    foreach (lp :: LoopedTProgram k ctx) ->
    foreach (s :: SSeq n (Fin k)) ->
    evalLoopedTP t sn (compileLoopedToTP sk (decompileLoopedTP sk lp)) s :~: evalLoopedTP t sn lp s
loopedTpRoundTripSem sk t sn lp s =
    trans
        (compileLoopedSound sk t sn (decompileLoopedTP sk lp) s)
        (decompileLoopedSound sk t sn lp s)

-- | Semantic round-trip on 'LoopedDRASP': @compileLoopedToTP@ then @decompileLoopedTP@.
loopedDraspRoundTripSem ::
    forall {k :: Nat} {n :: Nat} {ctx :: List VarTy}.
    foreach (sk :: SNat k) ->
    foreach (t :: Nat) ->
    foreach (sn :: SNat n) ->
    foreach (lp :: LoopedDRASP k ctx) ->
    foreach (s :: SSeq n (Fin k)) ->
    evalLoopedDRASP t sn (decompileLoopedTP sk (compileLoopedToTP sk lp)) s :~: evalLoopedDRASP t sn lp s
loopedDraspRoundTripSem sk t sn lp s =
    trans
        (decompileLoopedSound sk t sn (compileLoopedToTP sk lp) s)
        (compileLoopedSound sk t sn lp s)

--------------------------------------------------------------------------------
-- 3. Loop composition, adaptive fixed-point stability, and early halting
--------------------------------------------------------------------------------

-- | Running @plus t extra@ iterations of a 'LoopedDRASP' equals running @t@ then @extra@.
evalLoopedAddDRASP ::
    forall {k :: Nat} {n :: Nat} {ctx :: List VarTy}.
    foreach (t :: Nat) ->
    foreach (extra :: Nat) ->
    foreach (sn :: SNat n) ->
    foreach (lp :: LoopedDRASP k ctx) ->
    foreach (s :: SSeq n (Fin k)) ->
    evalLoopedDRASP (plus t extra) sn lp s :~: evalLoopedDRASP extra sn lp (evalLoopedDRASP t sn lp s)
evalLoopedAddDRASP Zero _ _ _ _ = Refl
evalLoopedAddDRASP (Succ t') extra sn lp s = evalLoopedAddDRASP t' extra sn lp (stepLoopedDRASP sn lp s)

-- | Running @plus t extra@ iterations of a 'LoopedTProgram' equals running @t@ then @extra@.
evalLoopedAddTP ::
    forall {k :: Nat} {n :: Nat} {ctx :: List VarTy}.
    foreach (t :: Nat) ->
    foreach (extra :: Nat) ->
    foreach (sn :: SNat n) ->
    foreach (lp :: LoopedTProgram k ctx) ->
    foreach (s :: SSeq n (Fin k)) ->
    evalLoopedTP (plus t extra) sn lp s :~: evalLoopedTP extra sn lp (evalLoopedTP t sn lp s)
evalLoopedAddTP Zero _ _ _ _ = Refl
evalLoopedAddTP (Succ t') extra sn lp s = evalLoopedAddTP t' extra sn lp (stepLoopedTP sn lp s)

-- | A fixed point of a 'LoopedDRASP' step block stays invariant under any number of iterations.
evalLoopedFixedPointDRASP ::
    forall {k :: Nat} {n :: Nat} {ctx :: List VarTy}.
    foreach (extra :: Nat) ->
    foreach (sn :: SNat n) ->
    foreach (lp :: LoopedDRASP k ctx) ->
    foreach (s :: SSeq n (Fin k)) ->
    stepLoopedDRASP sn lp s :~: s ->
    evalLoopedDRASP extra sn lp s :~: s
evalLoopedFixedPointDRASP Zero _ _ _ _ = Refl
evalLoopedFixedPointDRASP (Succ extra') sn lp s fp =
    case fp of
        Refl -> evalLoopedFixedPointDRASP extra' sn lp s fp

-- | A fixed point of a 'LoopedTProgram' step block stays invariant under any number of iterations.
evalLoopedFixedPointTP ::
    forall {k :: Nat} {n :: Nat} {ctx :: List VarTy}.
    foreach (extra :: Nat) ->
    foreach (sn :: SNat n) ->
    foreach (lp :: LoopedTProgram k ctx) ->
    foreach (s :: SSeq n (Fin k)) ->
    stepLoopedTP sn lp s :~: s ->
    evalLoopedTP extra sn lp s :~: s
evalLoopedFixedPointTP Zero _ _ _ _ = Refl
evalLoopedFixedPointTP (Succ extra') sn lp s fp =
    case fp of
        Refl -> evalLoopedFixedPointTP extra' sn lp s fp

-- | Adaptive test-time compute stability ('LoopedDRASP'): extra iterations after a fixed point do nothing.
evalLoopedAfterFixedPointDRASP ::
    forall {k :: Nat} {n :: Nat} {ctx :: List VarTy}.
    foreach (t :: Nat) ->
    foreach (extra :: Nat) ->
    foreach (sn :: SNat n) ->
    foreach (lp :: LoopedDRASP k ctx) ->
    foreach (s :: SSeq n (Fin k)) ->
    stepLoopedDRASP sn lp (evalLoopedDRASP t sn lp s) :~: evalLoopedDRASP t sn lp s ->
    evalLoopedDRASP (plus t extra) sn lp s :~: evalLoopedDRASP t sn lp s
evalLoopedAfterFixedPointDRASP t extra sn lp s fp =
    trans
        (evalLoopedAddDRASP t extra sn lp s)
        (evalLoopedFixedPointDRASP extra sn lp (evalLoopedDRASP t sn lp s) fp)

-- | Adaptive test-time compute stability ('LoopedTProgram'): extra iterations after a fixed point do nothing.
evalLoopedAfterFixedPointTP ::
    forall {k :: Nat} {n :: Nat} {ctx :: List VarTy}.
    foreach (t :: Nat) ->
    foreach (extra :: Nat) ->
    foreach (sn :: SNat n) ->
    foreach (lp :: LoopedTProgram k ctx) ->
    foreach (s :: SSeq n (Fin k)) ->
    stepLoopedTP sn lp (evalLoopedTP t sn lp s) :~: evalLoopedTP t sn lp s ->
    evalLoopedTP (plus t extra) sn lp s :~: evalLoopedTP t sn lp s
evalLoopedAfterFixedPointTP t extra sn lp s fp =
    trans
        (evalLoopedAddTP t extra sn lp s)
        (evalLoopedFixedPointTP extra sn lp (evalLoopedTP t sn lp s) fp)

-- | Helper for 'evalLoopedUntilFixEqDRASP'.
evalLoopedUntilFixBranchDRASP ::
    forall {k :: Nat} {n :: Nat} {ctx :: List VarTy}.
    foreach (b :: Bool) ->
    foreach (t :: Nat) ->
    foreach (sn :: SNat n) ->
    foreach (lp :: LoopedDRASP k ctx) ->
    foreach (s :: SSeq n (Fin k)) ->
    eqSSeqFin s (stepLoopedDRASP sn lp s) :~: b ->
    ifFixedContinueDRASP b t sn lp s (stepLoopedDRASP sn lp s) :~: evalLoopedDRASP t sn lp (stepLoopedDRASP sn lp s)
evalLoopedUntilFixBranchDRASP True t sn lp s eqB =
    case eqSSeqFinSound s (stepLoopedDRASP sn lp s) eqB of
        Refl -> sym (evalLoopedFixedPointDRASP t sn lp s (sym (eqSSeqFinSound s (stepLoopedDRASP sn lp s) eqB)))
evalLoopedUntilFixBranchDRASP False t sn lp s _ =
    evalLoopedUntilFixEqDRASP t sn lp (stepLoopedDRASP sn lp s)

-- | Early-exit convergence halting equals full-budget execution for every 'LoopedDRASP'.
evalLoopedUntilFixEqDRASP ::
    forall {k :: Nat} {n :: Nat} {ctx :: List VarTy}.
    foreach (t :: Nat) ->
    foreach (sn :: SNat n) ->
    foreach (lp :: LoopedDRASP k ctx) ->
    foreach (s :: SSeq n (Fin k)) ->
    evalLoopedUntilFixDRASP t sn lp s :~: evalLoopedDRASP t sn lp s
evalLoopedUntilFixEqDRASP Zero _ _ _ = Refl
evalLoopedUntilFixEqDRASP (Succ t') sn lp s =
    evalLoopedUntilFixBranchDRASP (eqSSeqFin s (stepLoopedDRASP sn lp s)) t' sn lp s Refl

-- | Helper for 'evalLoopedUntilFixEqTP'.
evalLoopedUntilFixBranchTP ::
    forall {k :: Nat} {n :: Nat} {ctx :: List VarTy}.
    foreach (b :: Bool) ->
    foreach (t :: Nat) ->
    foreach (sn :: SNat n) ->
    foreach (lp :: LoopedTProgram k ctx) ->
    foreach (s :: SSeq n (Fin k)) ->
    eqSSeqFin s (stepLoopedTP sn lp s) :~: b ->
    ifFixedContinueTP b t sn lp s (stepLoopedTP sn lp s) :~: evalLoopedTP t sn lp (stepLoopedTP sn lp s)
evalLoopedUntilFixBranchTP True t sn lp s eqB =
    case eqSSeqFinSound s (stepLoopedTP sn lp s) eqB of
        Refl -> sym (evalLoopedFixedPointTP t sn lp s (sym (eqSSeqFinSound s (stepLoopedTP sn lp s) eqB)))
evalLoopedUntilFixBranchTP False t sn lp s _ =
    evalLoopedUntilFixEqTP t sn lp (stepLoopedTP sn lp s)

-- | Early-exit convergence halting equals full-budget execution for every 'LoopedTProgram'.
evalLoopedUntilFixEqTP ::
    forall {k :: Nat} {n :: Nat} {ctx :: List VarTy}.
    foreach (t :: Nat) ->
    foreach (sn :: SNat n) ->
    foreach (lp :: LoopedTProgram k ctx) ->
    foreach (s :: SSeq n (Fin k)) ->
    evalLoopedUntilFixTP t sn lp s :~: evalLoopedTP t sn lp s
evalLoopedUntilFixEqTP Zero _ _ _ = Refl
evalLoopedUntilFixEqTP (Succ t') sn lp s =
    evalLoopedUntilFixBranchTP (eqSSeqFin s (stepLoopedTP sn lp s)) t' sn lp s Refl

--------------------------------------------------------------------------------
-- 4. Flagship Circuit 1: Exact Length-Polymorphic Running-XOR / Parity
--------------------------------------------------------------------------------

-- | Six-state alphabet @(inputBit, Pending | Done 0 | Done 1)@ for looped parity.
type ParityAlph = Succ (Succ (Succ (Succ (Succ (Succ Zero)))))

-- | Exclusive OR on booleans.
xorBool :: Bool -> Bool -> Bool
xorBool False b = b
xorBool True False = True
xorBool True True = False

-- | Commutativity of 'xorBool'.
xorBoolComm :: foreach (a :: Bool) -> foreach (b :: Bool) -> xorBool a b :~: xorBool b a
xorBoolComm False False = Refl
xorBoolComm False True = Refl
xorBoolComm True False = Refl
xorBoolComm True True = Refl

-- | Encode a bit as a Pending cell (@0 = In0Pending@, @1 = In1Pending@).
encodePendingBit :: Bool -> Fin ParityAlph
encodePendingBit False = FZ
encodePendingBit True = FS FZ

-- | Encode a bit and its resolved prefix parity as a Done cell (@2..5@).
encodeDoneBit :: Bool -> Bool -> Fin ParityAlph
encodeDoneBit False False = FS (FS FZ)
encodeDoneBit False True = FS (FS (FS FZ))
encodeDoneBit True False = FS (FS (FS (FS FZ)))
encodeDoneBit True True = FS (FS (FS (FS (FS FZ))))

-- | Encode the position-0 bit as immediately Done with its own parity.
initHeadBit :: Bool -> Fin ParityAlph
initHeadBit False = FS (FS FZ)
initHeadBit True = FS (FS (FS (FS (FS FZ))))

-- | Encode a stream of bits as Pending cells.
encodePendingSeq :: forall {n :: Nat}. SSeq n Bool -> SSeq n (Fin ParityAlph)
encodePendingSeq VNil = VNil
encodePendingSeq (VCons b bs) = VCons (encodePendingBit b) (encodePendingSeq bs)

-- | Reading @encodePendingSeq bs@ at @i@ yields @encodePendingBit (sseqAt bs i)@.
sseqAtEncodePendingSeq ::
    forall {n :: Nat}.
    foreach (bs :: SSeq n Bool) ->
    foreach (i :: Fin n) ->
    sseqAt (encodePendingSeq bs) i :~: encodePendingBit (sseqAt bs i)
sseqAtEncodePendingSeq VNil i = case i of {}
sseqAtEncodePendingSeq (VCons _ _) FZ = Refl
sseqAtEncodePendingSeq (VCons _ bs) (FS j) = sseqAtEncodePendingSeq bs j

-- | Encode an input bit stream into the initial looped-parity scratchpad state.
encodeParityInit :: forall {n :: Nat}. SSeq n Bool -> SSeq n (Fin ParityAlph)
encodeParityInit VNil = VNil
encodeParityInit (VCons b bs) = VCons (initHeadBit b) (encodePendingSeq bs)

-- | Read the resolved parity bit from a 'ParityAlph' state cell.
decodeParityBit :: Fin ParityAlph -> Bool
decodeParityBit FZ = False
decodeParityBit (FS FZ) = False
decodeParityBit (FS (FS FZ)) = False
decodeParityBit (FS (FS (FS FZ))) = True
decodeParityBit (FS (FS (FS (FS FZ)))) = False
decodeParityBit (FS (FS (FS (FS (FS FZ))))) = True
decodeParityBit (FS (FS (FS (FS (FS (FS z)))))) = case z of {}

-- | Decode every cell in a parity state stream to its resolved parity bit.
decodeParitySeq :: forall {n :: Nat}. SSeq n (Fin ParityAlph) -> SSeq n Bool
decodeParitySeq VNil = VNil
decodeParitySeq (VCons c cs) = VCons (decodeParityBit c) (decodeParitySeq cs)

-- | Reading @decodeParitySeq cs@ at @i@ yields @decodeParityBit (sseqAt cs i)@.
sseqAtDecodeParitySeq ::
    forall {n :: Nat}.
    foreach (cs :: SSeq n (Fin ParityAlph)) ->
    foreach (i :: Fin n) ->
    sseqAt (decodeParitySeq cs) i :~: decodeParityBit (sseqAt cs i)
sseqAtDecodeParitySeq VNil i = case i of {}
sseqAtDecodeParitySeq (VCons _ _) FZ = Refl
sseqAtDecodeParitySeq (VCons _ cs) (FS j) = sseqAtDecodeParitySeq cs j

-- | Decoding a Done cell recovers the stored parity bit.
decodeDoneBit ::
    foreach (b :: Bool) ->
    foreach (p :: Bool) ->
    decodeParityBit (encodeDoneBit b p) :~: p
decodeDoneBit False False = Refl
decodeDoneBit False True = Refl
decodeDoneBit True False = Refl
decodeDoneBit True True = Refl

-- | Helper: transition a Pending cell with input bit @b@ given left neighbor @prev@.
parityFromPrev :: Bool -> Fin ParityAlph -> Fin ParityAlph
parityFromPrev b FZ = encodePendingBit b
parityFromPrev b (FS FZ) = encodePendingBit b
parityFromPrev b (FS (FS FZ)) = encodeDoneBit b (xorBool b False)
parityFromPrev b (FS (FS (FS FZ))) = encodeDoneBit b (xorBool b True)
parityFromPrev b (FS (FS (FS (FS FZ)))) = encodeDoneBit b (xorBool b False)
parityFromPrev b (FS (FS (FS (FS (FS FZ))))) = encodeDoneBit b (xorBool b True)
parityFromPrev _ (FS (FS (FS (FS (FS (FS z)))))) = case z of {}

-- | Pointwise 2-ary transition rule @(self, prev) -> next@ for looped parity.
parityStepFn :: Fin ParityAlph -> Fin ParityAlph -> Fin ParityAlph
parityStepFn FZ prev = parityFromPrev False prev
parityStepFn (FS FZ) prev = parityFromPrev True prev
parityStepFn (FS (FS FZ)) _ = FS (FS FZ)
parityStepFn (FS (FS (FS FZ))) _ = FS (FS (FS FZ))
parityStepFn (FS (FS (FS (FS FZ)))) _ = FS (FS (FS (FS FZ)))
parityStepFn (FS (FS (FS (FS (FS FZ))))) _ = FS (FS (FS (FS (FS FZ))))
parityStepFn (FS (FS (FS (FS (FS (FS z)))))) _ = case z of {}

-- | One row of 'parityStepTable' for a fixed @self@ state.
parityStepRow :: Fin ParityAlph -> Vec (Fin ParityAlph) ParityAlph
parityStepRow self =
    VCons
        (parityStepFn self FZ)
        ( VCons
            (parityStepFn self (FS FZ))
            ( VCons
                (parityStepFn self (FS (FS FZ)))
                ( VCons
                    (parityStepFn self (FS (FS (FS FZ))))
                    ( VCons
                        (parityStepFn self (FS (FS (FS (FS FZ)))))
                        (VCons (parityStepFn self (FS (FS (FS (FS (FS FZ)))))) VNil)
                    )
                )
            )
        )

-- | Materialized 6x6 'TCatMLP2' lookup table for the looped parity step block.
parityStepTable :: FixedBlock -> Vec (Vec (Fin ParityAlph) ParityAlph) ParityAlph
parityStepTable MkFixedBlock =
    VCons
        (parityStepRow FZ)
        ( VCons
            (parityStepRow (FS FZ))
            ( VCons
                (parityStepRow (FS (FS FZ)))
                ( VCons
                    (parityStepRow (FS (FS (FS FZ))))
                    ( VCons
                        (parityStepRow (FS (FS (FS (FS FZ)))))
                        (VCons (parityStepRow (FS (FS (FS (FS (FS FZ)))))) VNil)
                    )
                )
            )
        )

-- | Looking up @prev@ in @parityStepRow self@ equals @parityStepFn self prev@.
lookupParityRow ::
    foreach (self :: Fin ParityAlph) ->
    foreach (prev :: Fin ParityAlph) ->
    lookupTable1 (parityStepRow self) prev :~: parityStepFn self prev
lookupParityRow _ FZ = Refl
lookupParityRow _ (FS FZ) = Refl
lookupParityRow _ (FS (FS FZ)) = Refl
lookupParityRow _ (FS (FS (FS FZ))) = Refl
lookupParityRow _ (FS (FS (FS (FS FZ)))) = Refl
lookupParityRow _ (FS (FS (FS (FS (FS FZ))))) = Refl
lookupParityRow _ (FS (FS (FS (FS (FS (FS z)))))) = case z of {}

-- | Looking up @(self, prev)@ in @parityStepTable MkFixedBlock@ equals @parityStepFn self prev@.
lookupParityTable ::
    foreach (self :: Fin ParityAlph) ->
    foreach (prev :: Fin ParityAlph) ->
    lookupTable2 (parityStepTable MkFixedBlock) self prev :~: parityStepFn self prev
lookupParityTable FZ prev = lookupParityRow FZ prev
lookupParityTable (FS FZ) prev = lookupParityRow (FS FZ) prev
lookupParityTable (FS (FS FZ)) prev = lookupParityRow (FS (FS FZ)) prev
lookupParityTable (FS (FS (FS FZ))) prev = lookupParityRow (FS (FS (FS FZ))) prev
lookupParityTable (FS (FS (FS (FS FZ)))) prev = lookupParityRow (FS (FS (FS (FS FZ)))) prev
lookupParityTable (FS (FS (FS (FS (FS FZ))))) prev = lookupParityRow (FS (FS (FS (FS (FS FZ))))) prev
lookupParityTable (FS (FS (FS (FS (FS (FS z)))))) _ = case z of {}

-- | Residual context of the 2-layer looped parity block.
type ParityCtx = VCat : VCat : InitCtx

-- | Parameterized 2-layer looped parity 'LoopedTProgram' over an arbitrary 6x6 MLP table.
tpLoopParityWith ::
    Vec (Vec (Fin ParityAlph) ParityAlph) ParityAlph ->
    LoopedTProgram ParityAlph ParityCtx
tpLoopParityWith tbl =
    MkLoopedTProgram
        ( MkTProgram
            ( TLSnoc
                ( TLSnoc
                    TLNil
                    (TPosCatAttnHead (VThere (VThere VHere)) (VThere (VThere VHere)) VHere PosPrev Causal CatNearestLeft)
                )
                (TCatMLP2 (VThere VHere) VHere tbl)
            )
            VHere
        )

-- | Parameterized 2-layer looped parity 'LoopedDRASP' over an arbitrary 6x6 MLP table.
draspLoopParityWith ::
    Vec (Vec (Fin ParityAlph) ParityAlph) ParityAlph ->
    LoopedDRASP ParityAlph ParityCtx
draspLoopParityWith tbl =
    MkLoopedDRASP
        ( MkDRASPProg
            ( RLSnoc
                ( RLSnoc
                    RLNil
                    (RSelectAggPos (VThere (VThere VHere)) (VThere (VThere VHere)) VHere PosPrev Causal CatNearestLeft)
                )
                (RZipCatTable (VThere VHere) VHere tbl)
            )
            VHere
        )

-- | Constant-weight 2-layer 'LoopedTProgram' computing running-XOR / parity for all lengths @n@.
tpLoopParity :: FixedBlock -> LoopedTProgram ParityAlph ParityCtx
tpLoopParity MkFixedBlock = tpLoopParityWith (parityStepTable MkFixedBlock)

-- | Decompiled 2-layer 'LoopedDRASP' counterpart of 'tpLoopParity'.
draspLoopParity :: FixedBlock -> LoopedDRASP ParityAlph ParityCtx
draspLoopParity MkFixedBlock = draspLoopParityWith (parityStepTable MkFixedBlock)

-- | Helper: decompiling @tpLoopParityWith tbl@ yields @draspLoopParityWith tbl@ without expanding @tbl@.
decompileLoopParityEqWith ::
    foreach (tbl :: Vec (Vec (Fin ParityAlph) ParityAlph) ParityAlph) ->
    decompileLoopedTP (SS (SS (SS (SS (SS (SS SZ)))))) (tpLoopParityWith tbl) :~: draspLoopParityWith tbl
decompileLoopParityEqWith _ = Refl

-- | Helper: compiling @draspLoopParityWith tbl@ yields @tpLoopParityWith tbl@ without expanding @tbl@.
compileLoopParityEqWith ::
    foreach (tbl :: Vec (Vec (Fin ParityAlph) ParityAlph) ParityAlph) ->
    compileLoopedToTP (SS (SS (SS (SS (SS (SS SZ)))))) (draspLoopParityWith tbl) :~: tpLoopParityWith tbl
compileLoopParityEqWith _ = Refl

-- | Decompiling @tpLoopParity MkFixedBlock@ yields @draspLoopParity MkFixedBlock@ identically.
decompileLoopParityEq ::
    decompileLoopedTP (SS (SS (SS (SS (SS (SS SZ)))))) (tpLoopParity MkFixedBlock) :~: draspLoopParity MkFixedBlock
decompileLoopParityEq = decompileLoopParityEqWith (parityStepTable MkFixedBlock)

-- | Compiling @draspLoopParity MkFixedBlock@ yields @tpLoopParity MkFixedBlock@ identically.
compileLoopParityEq ::
    compileLoopedToTP (SS (SS (SS (SS (SS (SS SZ)))))) (draspLoopParity MkFixedBlock) :~: tpLoopParity MkFixedBlock
compileLoopParityEq = compileLoopParityEqWith (parityStepTable MkFixedBlock)

-- | Recursive running-XOR accumulator over inclusive prefix @0..i@.
runningXorAcc :: forall {n :: Nat}. Bool -> SSeq n Bool -> Fin n -> Bool
runningXorAcc _ VNil i = case i of {}
runningXorAcc acc (VCons b _) FZ = xorBool acc b
runningXorAcc acc (VCons b bs) (FS j) = runningXorAcc (xorBool acc b) bs j

-- | Reference running-XOR specification at position @i@.
runningXorRef :: forall {n :: Nat}. SSeq n Bool -> Fin n -> Bool
runningXorRef bs i = runningXorAcc False bs i

-- | Tail-recursive whole-sequence XOR fold.
foldXorAcc :: forall {n :: Nat}. Bool -> SSeq n Bool -> Bool
foldXorAcc acc VNil = acc
foldXorAcc acc (VCons b bs) = foldXorAcc (xorBool acc b) bs

-- | Reference whole-sequence parity specification.
foldXorRef :: forall {n :: Nat}. SSeq n Bool -> Bool
foldXorRef bs = foldXorAcc False bs

-- | Running-XOR recurrence across adjacent indices @weakenFin j@ and @FS j@.
runningXorAccSucc ::
    forall {m :: Nat}.
    foreach (acc :: Bool) ->
    foreach (b :: Bool) ->
    foreach (bs :: SSeq m Bool) ->
    foreach (j :: Fin m) ->
    runningXorAcc acc (VCons b bs) (FS j) :~: xorBool (sseqAt bs j) (runningXorAcc acc (VCons b bs) (weakenFin j))
runningXorAccSucc _ _ VNil j = case j of {}
runningXorAccSucc acc b (VCons b1 _) FZ = xorBoolComm (xorBool acc b) b1
runningXorAccSucc acc b (VCons b1 bs') (FS j') = runningXorAccSucc (xorBool acc b) b1 bs' j'

-- | Running-XOR at @FS j@ equals @bits[FS j] xor runningXorRef bits (weakenFin j)@.
runningXorSucc ::
    forall {m :: Nat}.
    foreach (b :: Bool) ->
    foreach (bs :: SSeq m Bool) ->
    foreach (j :: Fin m) ->
    runningXorRef (VCons b bs) (FS j) :~: xorBool (sseqAt (VCons b bs) (FS j)) (runningXorRef (VCons b bs) (weakenFin j))
runningXorSucc b bs j = runningXorAccSucc False b bs j

-- | Running-XOR at the last position @maxFin sm@ equals 'foldXorAcc'.
runningXorAccMax ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (acc :: Bool) ->
    foreach (bs :: SSeq (Succ m) Bool) ->
    runningXorAcc acc bs (maxFin sm) :~: foldXorAcc acc bs
runningXorAccMax SZ _ (VCons _ VNil) = Refl
runningXorAccMax (SS sm') acc (VCons b (VCons b1 bs')) =
    runningXorAccMax sm' (xorBool acc b) (VCons b1 bs')

-- | Running-XOR at @maxFin sm@ equals 'foldXorRef'.
runningXorMax ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (bs :: SSeq (Succ m) Bool) ->
    runningXorRef bs (maxFin sm) :~: foldXorRef bs
runningXorMax sm bs = runningXorAccMax sm False bs

-- | Branch on a boolean condition (helper for 'parityExpectedState').
ifBoolVal :: forall {a}. Bool -> a -> a -> a
ifBoolVal True x _ = x
ifBoolVal False _ y = y

-- | Select @x@ when @a <= b@ and @y@ otherwise.
ifLeNat :: forall {a}. Nat -> Nat -> a -> a -> a
ifLeNat a b x y = ifBoolVal (leNat a b) x y

-- | Exact prefix-frontier state at step @t@ and position @i@ for input @bits@.
parityExpectedState :: forall {n :: Nat}. Nat -> SSeq n Bool -> Fin n -> Fin ParityAlph
parityExpectedState t bits i =
    ifLeNat
        (finToNat i)
        t
        (encodeDoneBit (sseqAt bits i) (runningXorRef bits i))
        (encodePendingBit (sseqAt bits i))

-- | Running-XOR evaluated by 'tpLoopParity' in @n@ loop iterations.
evalRunningXorTP :: forall {n :: Nat}. SNat n -> SSeq n Bool -> SSeq n Bool
evalRunningXorTP sn bits =
    decodeParitySeq (evalLoopedTP (fromSNat sn) sn (tpLoopParity MkFixedBlock) (encodeParityInit bits))

-- | Running-XOR evaluated by 'draspLoopParity' in @n@ loop iterations.
evalRunningXorDRASP :: forall {n :: Nat}. SNat n -> SSeq n Bool -> SSeq n Bool
evalRunningXorDRASP sn bits =
    decodeParitySeq (evalLoopedDRASP (fromSNat sn) sn (draspLoopParity MkFixedBlock) (encodeParityInit bits))

-- | Whole-sequence parity evaluated by 'tpLoopParity' in @n@ loop iterations.
evalWholeParityTP :: forall {n :: Nat}. SNat n -> SSeq n Bool -> Bool
evalWholeParityTP SZ VNil = False
evalWholeParityTP (SS sm) bits = sseqAt (evalRunningXorTP (SS sm) bits) (maxFin sm)

-- | Whole-sequence parity evaluated by 'draspLoopParity' in @n@ loop iterations.
evalWholeParityDRASP :: forall {n :: Nat}. SNat n -> SSeq n Bool -> Bool
evalWholeParityDRASP SZ VNil = False
evalWholeParityDRASP (SS sm) bits = sseqAt (evalRunningXorDRASP (SS sm) bits) (maxFin sm)

-- | Done cells stay frozen under 'parityStepFn'.
parityStepDoneFrozen ::
    foreach (b :: Bool) ->
    foreach (p :: Bool) ->
    foreach (prev :: Fin ParityAlph) ->
    parityStepFn (encodeDoneBit b p) prev :~: encodeDoneBit b p
parityStepDoneFrozen False False _ = Refl
parityStepDoneFrozen False True _ = Refl
parityStepDoneFrozen True False _ = Refl
parityStepDoneFrozen True True _ = Refl

-- | Pending cells stay pending when their left neighbor is Pending.
parityStepPendingPending ::
    foreach (b1 :: Bool) ->
    foreach (b2 :: Bool) ->
    parityStepFn (encodePendingBit b1) (encodePendingBit b2) :~: encodePendingBit b1
parityStepPendingPending False False = Refl
parityStepPendingPending False True = Refl
parityStepPendingPending True False = Refl
parityStepPendingPending True True = Refl

-- | Pending cells resolve to @encodeDoneBit b1 (xorBool b1 pPrev)@ when their left neighbor is Done.
parityStepPendingDone ::
    foreach (b1 :: Bool) ->
    foreach (bPrev :: Bool) ->
    foreach (pPrev :: Bool) ->
    parityStepFn (encodePendingBit b1) (encodeDoneBit bPrev pPrev) :~: encodeDoneBit b1 (xorBool b1 pPrev)
parityStepPendingDone False False False = Refl
parityStepPendingDone False False True = Refl
parityStepPendingDone False True False = Refl
parityStepPendingDone False True True = Refl
parityStepPendingDone True False False = Refl
parityStepPendingDone True False True = Refl
parityStepPendingDone True True False = Refl
parityStepPendingDone True True True = Refl

-- | Helper: position @i@ of 'encodeParityInit' matches 'parityExpectedState' at @t = 0@.
encodeParityInitAt ::
    forall {n :: Nat}.
    foreach (bits :: SSeq n Bool) ->
    foreach (i :: Fin n) ->
    sseqAt (encodeParityInit bits) i :~: parityExpectedState Zero bits i
encodeParityInitAt VNil i = case i of {}
encodeParityInitAt (VCons False _) FZ = Refl
encodeParityInitAt (VCons True _) FZ = Refl
encodeParityInitAt (VCons _ bs) (FS j) = sseqAtEncodePendingSeq bs j

-- | Helper: branch on @leNat (finToNat j) r@ and @leNat (Succ (finToNat j)) r@ for the frontier step.
parityFrontierBranch ::
    forall {m :: Nat}.
    foreach (bLePrev :: Bool) ->
    foreach (bLeSelf :: Bool) ->
    foreach (r :: Nat) ->
    foreach (b0 :: Bool) ->
    foreach (bs :: SSeq m Bool) ->
    foreach (j :: Fin m) ->
    leNat (finToNat j) r :~: bLePrev ->
    leNat (Succ (finToNat j)) r :~: bLeSelf ->
    parityStepFn
        (ifBoolVal bLeSelf (encodeDoneBit (sseqAt (VCons b0 bs) (FS j)) (runningXorRef (VCons b0 bs) (FS j))) (encodePendingBit (sseqAt (VCons b0 bs) (FS j))))
        (ifBoolVal bLePrev (encodeDoneBit (sseqAt (VCons b0 bs) (weakenFin j)) (runningXorRef (VCons b0 bs) (weakenFin j))) (encodePendingBit (sseqAt (VCons b0 bs) (weakenFin j))))
        :~: ifBoolVal bLePrev (encodeDoneBit (sseqAt (VCons b0 bs) (FS j)) (runningXorRef (VCons b0 bs) (FS j))) (encodePendingBit (sseqAt (VCons b0 bs) (FS j)))
parityFrontierBranch False False _ b0 bs j _ _ =
    parityStepPendingPending (sseqAt (VCons b0 bs) (FS j)) (sseqAt (VCons b0 bs) (weakenFin j))
parityFrontierBranch False True r _ _ j eqPrev eqSelf =
    case trans (sym eqSelf) (leNatStepFalse (finToNat j) r eqPrev) of {}
parityFrontierBranch True True _ b0 bs j _ _ =
    parityStepDoneFrozen
        (sseqAt (VCons b0 bs) (FS j))
        (runningXorRef (VCons b0 bs) (FS j))
        (encodeDoneBit (sseqAt (VCons b0 bs) (weakenFin j)) (runningXorRef (VCons b0 bs) (weakenFin j)))
parityFrontierBranch True False _ b0 bs j _ _ =
    trans
        ( parityStepPendingDone
            (sseqAt (VCons b0 bs) (FS j))
            (sseqAt (VCons b0 bs) (weakenFin j))
            (runningXorRef (VCons b0 bs) (weakenFin j))
        )
        ( case runningXorSucc b0 bs j of
            Refl -> Refl
        )

-- | Pointwise step characterization of @tpLoopParityWith tbl@ without expanding @tbl@.
tpLoopParityStepAtWith ::
    forall {m :: Nat}.
    foreach (tbl :: Vec (Vec (Fin ParityAlph) ParityAlph) ParityAlph) ->
    (foreach (a :: Fin ParityAlph) -> foreach (b :: Fin ParityAlph) -> lookupTable2 tbl a b :~: parityStepFn a b) ->
    foreach (sm :: SNat m) ->
    foreach (s :: SSeq (Succ m) (Fin ParityAlph)) ->
    foreach (i :: Fin (Succ m)) ->
    sseqAt (stepLoopedTP (SS sm) (tpLoopParityWith tbl) s) i
        :~: parityStepFn (sseqAt s i) (sseqAt (prevTokStream (SS sm) s) i)
tpLoopParityStepAtWith tbl tblSpec sm s i =
    trans
        (sseqAtApplyMLP2 tbl s (prevTokStream (SS sm) s) i)
        (tblSpec (sseqAt s i) (sseqAt (prevTokStream (SS sm) s) i))

-- | Non-empty helper for 'tpLoopParityStepFrontier'.
tpLoopParityStepFrontierSucc ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (r :: Nat) ->
    foreach (b0 :: Bool) ->
    foreach (bs :: SSeq m Bool) ->
    foreach (s :: SSeq (Succ m) (Fin ParityAlph)) ->
    (foreach (k :: Fin (Succ m)) -> sseqAt s k :~: parityExpectedState r (VCons b0 bs) k) ->
    foreach (i :: Fin (Succ m)) ->
    sseqAt (stepLoopedTP (SS sm) (tpLoopParity MkFixedBlock) s) i :~: parityExpectedState (Succ r) (VCons b0 bs) i
tpLoopParityStepFrontierSucc sm r b0 bs s inv i =
    trans
        (tpLoopParityStepAtWith (parityStepTable MkFixedBlock) lookupParityTable sm s i)
        ( case i of
            FZ ->
                case inv FZ of
                    Refl ->
                        case prevTokAtZero sm s of
                            Refl ->
                                parityStepDoneFrozen b0 (runningXorRef (VCons b0 bs) FZ) (sseqAt s FZ)
            FS j ->
                case prevTokAtSucc sm s j of
                    Refl ->
                        case inv (FS j) of
                            Refl ->
                                case inv (weakenFin j) of
                                    Refl ->
                                        case finToNatWeaken j of
                                            Refl ->
                                                parityFrontierBranch
                                                    (leNat (finToNat j) r)
                                                    (leNat (Succ (finToNat j)) r)
                                                    r
                                                    b0
                                                    bs
                                                    j
                                                    Refl
                                                    Refl
        )

-- | Single-step prefix-frontier preservation for 'tpLoopParity'.
tpLoopParityStepFrontier ::
    forall {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (r :: Nat) ->
    foreach (bits :: SSeq n Bool) ->
    foreach (s :: SSeq n (Fin ParityAlph)) ->
    (foreach (k :: Fin n) -> sseqAt s k :~: parityExpectedState r bits k) ->
    foreach (i :: Fin n) ->
    sseqAt (stepLoopedTP sn (tpLoopParity MkFixedBlock) s) i :~: parityExpectedState (Succ r) bits i
tpLoopParityStepFrontier SZ = \_ bits s _ i ->
    case bits of
        VNil -> case s of VNil -> case i of {}
tpLoopParityStepFrontier (SS sm) = \r bits s inv i ->
    case bits of
        VCons b0 bs -> tpLoopParityStepFrontierSucc sm r b0 bs s inv i

-- | Arithmetic helper: @plus a (Succ b) :~: Succ (plus a b)@.
plusSuccShift :: foreach (a :: Nat) -> foreach (b :: Nat) -> plus a (Succ b) :~: Succ (plus a b)
plusSuccShift Zero _ = Refl
plusSuccShift (Succ a') b = cong Succ (plusSuccShift a' b)

-- | Arithmetic helper: @plus a Zero :~: a@.
plusZeroRight :: foreach (a :: Nat) -> plus a Zero :~: a
plusZeroRight Zero = Refl
plusZeroRight (Succ a') = cong Succ (plusZeroRight a')

-- | Multi-step prefix-frontier induction for 'tpLoopParity'.
tpLoopParityFrontierFrom ::
    forall {n :: Nat}.
    foreach (t :: Nat) ->
    foreach (sn :: SNat n) ->
    foreach (r :: Nat) ->
    foreach (bits :: SSeq n Bool) ->
    foreach (s :: SSeq n (Fin ParityAlph)) ->
    (foreach (k :: Fin n) -> sseqAt s k :~: parityExpectedState r bits k) ->
    foreach (i :: Fin n) ->
    sseqAt (evalLoopedTP t sn (tpLoopParity MkFixedBlock) s) i :~: parityExpectedState (plus t r) bits i
tpLoopParityFrontierFrom Zero _ _ _ _ inv i = inv i
tpLoopParityFrontierFrom (Succ t') sn r bits s inv i =
    trans
        ( tpLoopParityFrontierFrom
            t'
            sn
            (Succ r)
            bits
            (stepLoopedTP sn (tpLoopParity MkFixedBlock) s)
            (tpLoopParityStepFrontier sn r bits s inv)
            i
        )
        ( case plusSuccShift t' r of
            Refl -> Refl
        )

-- | Exact prefix-frontier invariant of 'tpLoopParity' after @t@ steps for every length @n@ and position @i@.
tpLoopParityFrontier ::
    forall {n :: Nat}.
    foreach (t :: Nat) ->
    foreach (sn :: SNat n) ->
    foreach (bits :: SSeq n Bool) ->
    foreach (i :: Fin n) ->
    sseqAt (evalLoopedTP t sn (tpLoopParity MkFixedBlock) (encodeParityInit bits)) i :~: parityExpectedState t bits i
tpLoopParityFrontier t sn bits i =
    trans
        (tpLoopParityFrontierFrom t sn Zero bits (encodeParityInit bits) (encodeParityInitAt bits) i)
        ( case plusZeroRight t of
            Refl -> Refl
        )

-- | Exact length-polymorphic running-XOR soundness of 'tpLoopParity' for ALL lengths @n@.
tpLoopParityCorrect ::
    forall {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (bits :: SSeq n Bool) ->
    foreach (i :: Fin n) ->
    sseqAt (evalRunningXorTP sn bits) i :~: runningXorRef bits i
tpLoopParityCorrect sn bits i =
    trans
        (sseqAtDecodeParitySeq (evalLoopedTP (fromSNat sn) sn (tpLoopParity MkFixedBlock) (encodeParityInit bits)) i)
        ( case tpLoopParityFrontier (fromSNat sn) sn bits i of
            Refl ->
                case leNatFinBound sn i of
                    Refl -> decodeDoneBit (sseqAt bits i) (runningXorRef bits i)
        )

-- | Exact length-polymorphic running-XOR soundness of decompiled 'draspLoopParity' for ALL lengths @n@.
draspLoopParityCorrect ::
    forall {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (bits :: SSeq n Bool) ->
    foreach (i :: Fin n) ->
    sseqAt (evalRunningXorDRASP sn bits) i :~: runningXorRef bits i
draspLoopParityCorrect sn bits i =
    case decompileLoopParityEq of
        Refl ->
            case decompileLoopedSound
                (SS (SS (SS (SS (SS (SS SZ))))))
                (fromSNat sn)
                sn
                (tpLoopParity MkFixedBlock)
                (encodeParityInit bits) of
                Refl -> tpLoopParityCorrect sn bits i

-- | Exact whole-sequence parity soundness of 'tpLoopParity' for ALL lengths @n@.
tpLoopParityWholeCorrect ::
    forall {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (bits :: SSeq n Bool) ->
    evalWholeParityTP sn bits :~: foldXorRef bits
tpLoopParityWholeCorrect SZ VNil = Refl
tpLoopParityWholeCorrect (SS sm) bits =
    trans
        (tpLoopParityCorrect (SS sm) bits (maxFin sm))
        (runningXorMax sm bits)

-- | Exact whole-sequence parity soundness of decompiled 'draspLoopParity' for ALL lengths @n@.
draspLoopParityWholeCorrect ::
    forall {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (bits :: SSeq n Bool) ->
    evalWholeParityDRASP sn bits :~: foldXorRef bits
draspLoopParityWholeCorrect SZ VNil = Refl
draspLoopParityWholeCorrect (SS sm) bits =
    trans
        (draspLoopParityCorrect (SS sm) bits (maxFin sm))
        (runningXorMax sm bits)

-- | After @n@ steps, 'tpLoopParity' reaches an exact fixed point for every length @n@ and bit stream.
tpLoopParityFixedPoint ::
    forall {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (bits :: SSeq n Bool) ->
    stepLoopedTP sn (tpLoopParity MkFixedBlock) (evalLoopedTP (fromSNat sn) sn (tpLoopParity MkFixedBlock) (encodeParityInit bits))
        :~: evalLoopedTP (fromSNat sn) sn (tpLoopParity MkFixedBlock) (encodeParityInit bits)
tpLoopParityFixedPoint sn bits =
    sseqExt
        sn
        (stepLoopedTP sn (tpLoopParity MkFixedBlock) (evalLoopedTP (fromSNat sn) sn (tpLoopParity MkFixedBlock) (encodeParityInit bits)))
        (evalLoopedTP (fromSNat sn) sn (tpLoopParity MkFixedBlock) (encodeParityInit bits))
        ( \i ->
            trans
                ( tpLoopParityStepFrontier
                    sn
                    (fromSNat sn)
                    bits
                    (evalLoopedTP (fromSNat sn) sn (tpLoopParity MkFixedBlock) (encodeParityInit bits))
                    (tpLoopParityFrontier (fromSNat sn) sn bits)
                    i
                )
                ( trans
                    ( case leNatFinBound (SS sn) (weakenFin i) of
                        Refl ->
                            case finToNatWeaken i of
                                Refl ->
                                    case leNatFinBound sn i of
                                        Refl -> Refl
                    )
                    (sym (tpLoopParityFrontier (fromSNat sn) sn bits i))
                )
        )

-- | Adaptive test-time compute stability for 'tpLoopParity': @plus n extra@ steps equal @n@ steps.
tpLoopParityExtraStepsStable ::
    forall {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (extra :: Nat) ->
    foreach (bits :: SSeq n Bool) ->
    evalLoopedTP (plus (fromSNat sn) extra) sn (tpLoopParity MkFixedBlock) (encodeParityInit bits)
        :~: evalLoopedTP (fromSNat sn) sn (tpLoopParity MkFixedBlock) (encodeParityInit bits)
tpLoopParityExtraStepsStable sn extra bits =
    evalLoopedAfterFixedPointTP
        (fromSNat sn)
        extra
        sn
        (tpLoopParity MkFixedBlock)
        (encodeParityInit bits)
        (tpLoopParityFixedPoint sn bits)

--------------------------------------------------------------------------------
-- 5. Flagship Circuit 2: Constant-Weight GoI Traced Routing Machine
--------------------------------------------------------------------------------

{-
Eight-state cell alphabet for the bidirectional Geometry of Interaction machine:
  0 : WireEmpty  -- pass-through wire, no token
  1 : WireR      -- pass-through wire, token moving right (+)
  2 : WireL      -- pass-through wire, token moving left  (-)
  3 : TurnEmpty  -- axiom/cut reflector, no token
  4 : TurnR      -- axiom/cut reflector, token arrived moving right -> reflects left
  5 : TurnL      -- axiom/cut reflector, token arrived moving left  -> reflects right
  6 : ExitEmpty  -- interface exit port, no token
  7 : ExitHalt   -- interface exit port, token halted (fixed point)
-}

-- | Eight-state cell alphabet for the constant-weight GoI traced routing machine.
type GoIAlph = Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))

-- | Static local GoI wiring primitive at one sequence position.
data GoIGate
    = GWire
    | GTurn
    | GExit

-- | Polarized token flow direction along the 1D GoI cut-net.
data GoIDir
    = DirR
    | DirL

-- | Invert token direction at a cut/axiom reflector.
invertGoIDir :: GoIDir -> GoIDir
invertGoIDir DirR = DirL
invertGoIDir DirL = DirR

-- | Single-token GoI Execution Formula configuration over a net of length @n@.
data GoIConfig (n :: Nat)
    = GoIActive (Fin n) GoIDir
    | GoIHalted (Fin n)

-- | True when a cell emits a rightward token to @i + 1@ on the next step.
emitsRight :: Fin GoIAlph -> Bool
emitsRight FZ = False
emitsRight (FS FZ) = True
emitsRight (FS (FS FZ)) = False
emitsRight (FS (FS (FS FZ))) = False
emitsRight (FS (FS (FS (FS FZ)))) = False
emitsRight (FS (FS (FS (FS (FS FZ))))) = True
emitsRight (FS (FS (FS (FS (FS (FS FZ)))))) = False
emitsRight (FS (FS (FS (FS (FS (FS (FS FZ))))))) = False
emitsRight (FS (FS (FS (FS (FS (FS (FS (FS z)))))))) = case z of {}

-- | True when a cell emits a leftward token to @i - 1@ on the next step.
emitsLeft :: Fin GoIAlph -> Bool
emitsLeft FZ = False
emitsLeft (FS FZ) = False
emitsLeft (FS (FS FZ)) = True
emitsLeft (FS (FS (FS FZ))) = False
emitsLeft (FS (FS (FS (FS FZ)))) = True
emitsLeft (FS (FS (FS (FS (FS FZ))))) = False
emitsLeft (FS (FS (FS (FS (FS (FS FZ)))))) = False
emitsLeft (FS (FS (FS (FS (FS (FS (FS FZ))))))) = False
emitsLeft (FS (FS (FS (FS (FS (FS (FS (FS z)))))))) = case z of {}

-- | Pack @(fromLeft, fromRight)@ arrival flags into @Fin GoIAlph@ (@0..3@).
goiIncomingFromBools :: Bool -> Bool -> Fin GoIAlph
goiIncomingFromBools False False = FZ
goiIncomingFromBools True False = FS FZ
goiIncomingFromBools False True = FS (FS FZ)
goiIncomingFromBools True True = FS (FS (FS FZ))

-- | Compute the incoming token code from @(leftNbr, rightNbr)@.
goiIncomingFn :: Fin GoIAlph -> Fin GoIAlph -> Fin GoIAlph
goiIncomingFn l r = goiIncomingFromBools (emitsRight l) (emitsLeft r)

-- | One row of 'goiIncomingTable'.
goiIncomingRow :: Fin GoIAlph -> Vec (Fin GoIAlph) GoIAlph
goiIncomingRow l =
    VCons
        (goiIncomingFn l FZ)
        ( VCons
            (goiIncomingFn l (FS FZ))
            ( VCons
                (goiIncomingFn l (FS (FS FZ)))
                ( VCons
                    (goiIncomingFn l (FS (FS (FS FZ))))
                    ( VCons
                        (goiIncomingFn l (FS (FS (FS (FS FZ)))))
                        ( VCons
                            (goiIncomingFn l (FS (FS (FS (FS (FS FZ))))))
                            ( VCons
                                (goiIncomingFn l (FS (FS (FS (FS (FS (FS FZ)))))))
                                (VCons (goiIncomingFn l (FS (FS (FS (FS (FS (FS (FS FZ)))))))) VNil)
                            )
                        )
                    )
                )
            )
        )

-- | Materialized 8x8 'TCatMLP2' table encoding neighbor arrivals.
goiIncomingTable :: FixedBlock -> Vec (Vec (Fin GoIAlph) GoIAlph) GoIAlph
goiIncomingTable MkFixedBlock =
    VCons
        (goiIncomingRow FZ)
        ( VCons
            (goiIncomingRow (FS FZ))
            ( VCons
                (goiIncomingRow (FS (FS FZ)))
                ( VCons
                    (goiIncomingRow (FS (FS (FS FZ))))
                    ( VCons
                        (goiIncomingRow (FS (FS (FS (FS FZ)))))
                        ( VCons
                            (goiIncomingRow (FS (FS (FS (FS (FS FZ))))))
                            ( VCons
                                (goiIncomingRow (FS (FS (FS (FS (FS (FS FZ)))))))
                                (VCons (goiIncomingRow (FS (FS (FS (FS (FS (FS (FS FZ)))))))) VNil)
                            )
                        )
                    )
                )
            )
        )

-- | Next cell state for a 'GWire' position given an incoming code.
goiUpdateWire :: Fin GoIAlph -> Fin GoIAlph
goiUpdateWire FZ = FZ
goiUpdateWire (FS FZ) = FS FZ
goiUpdateWire (FS (FS FZ)) = FS (FS FZ)
goiUpdateWire (FS (FS (FS _))) = FS FZ

-- | Next cell state for a 'GTurn' position given an incoming code.
goiUpdateTurn :: Fin GoIAlph -> Fin GoIAlph
goiUpdateTurn FZ = FS (FS (FS FZ))
goiUpdateTurn (FS FZ) = FS (FS (FS (FS FZ)))
goiUpdateTurn (FS (FS FZ)) = FS (FS (FS (FS (FS FZ))))
goiUpdateTurn (FS (FS (FS _))) = FS (FS (FS (FS FZ)))

-- | Next cell state for an empty 'GExit' position given an incoming code.
goiUpdateExitEmpty :: Fin GoIAlph -> Fin GoIAlph
goiUpdateExitEmpty FZ = FS (FS (FS (FS (FS (FS FZ)))))
goiUpdateExitEmpty (FS _) = FS (FS (FS (FS (FS (FS (FS FZ))))))

-- | Pointwise 2-ary cell update @(self, incoming) -> next@ for the GoI machine.
goiUpdateFn :: Fin GoIAlph -> Fin GoIAlph -> Fin GoIAlph
goiUpdateFn FZ inc = goiUpdateWire inc
goiUpdateFn (FS FZ) inc = goiUpdateWire inc
goiUpdateFn (FS (FS FZ)) inc = goiUpdateWire inc
goiUpdateFn (FS (FS (FS FZ))) inc = goiUpdateTurn inc
goiUpdateFn (FS (FS (FS (FS FZ)))) inc = goiUpdateTurn inc
goiUpdateFn (FS (FS (FS (FS (FS FZ))))) inc = goiUpdateTurn inc
goiUpdateFn (FS (FS (FS (FS (FS (FS FZ)))))) inc = goiUpdateExitEmpty inc
goiUpdateFn (FS (FS (FS (FS (FS (FS (FS FZ))))))) _ = FS (FS (FS (FS (FS (FS (FS FZ))))))
goiUpdateFn (FS (FS (FS (FS (FS (FS (FS (FS z)))))))) _ = case z of {}

-- | One row of 'goiUpdateTable'.
goiUpdateRow :: Fin GoIAlph -> Vec (Fin GoIAlph) GoIAlph
goiUpdateRow self =
    VCons
        (goiUpdateFn self FZ)
        ( VCons
            (goiUpdateFn self (FS FZ))
            ( VCons
                (goiUpdateFn self (FS (FS FZ)))
                ( VCons
                    (goiUpdateFn self (FS (FS (FS FZ))))
                    ( VCons
                        (goiUpdateFn self (FS (FS (FS (FS FZ)))))
                        ( VCons
                            (goiUpdateFn self (FS (FS (FS (FS (FS FZ))))))
                            ( VCons
                                (goiUpdateFn self (FS (FS (FS (FS (FS (FS FZ)))))))
                                (VCons (goiUpdateFn self (FS (FS (FS (FS (FS (FS (FS FZ)))))))) VNil)
                            )
                        )
                    )
                )
            )
        )

-- | Materialized 8x8 'TCatMLP2' table encoding local GoI gate transitions.
goiUpdateTable :: FixedBlock -> Vec (Vec (Fin GoIAlph) GoIAlph) GoIAlph
goiUpdateTable MkFixedBlock =
    VCons
        (goiUpdateRow FZ)
        ( VCons
            (goiUpdateRow (FS FZ))
            ( VCons
                (goiUpdateRow (FS (FS FZ)))
                ( VCons
                    (goiUpdateRow (FS (FS (FS FZ))))
                    ( VCons
                        (goiUpdateRow (FS (FS (FS (FS FZ)))))
                        ( VCons
                            (goiUpdateRow (FS (FS (FS (FS (FS FZ))))))
                            ( VCons
                                (goiUpdateRow (FS (FS (FS (FS (FS (FS FZ)))))))
                                (VCons (goiUpdateRow (FS (FS (FS (FS (FS (FS (FS FZ)))))))) VNil)
                            )
                        )
                    )
                )
            )
        )

-- | Looking up @r@ in @goiIncomingRow l@ equals @goiIncomingFn l r@.
lookupGoiIncomingRow ::
    foreach (l :: Fin GoIAlph) ->
    foreach (r :: Fin GoIAlph) ->
    lookupTable1 (goiIncomingRow l) r :~: goiIncomingFn l r
lookupGoiIncomingRow _ FZ = Refl
lookupGoiIncomingRow _ (FS FZ) = Refl
lookupGoiIncomingRow _ (FS (FS FZ)) = Refl
lookupGoiIncomingRow _ (FS (FS (FS FZ))) = Refl
lookupGoiIncomingRow _ (FS (FS (FS (FS FZ)))) = Refl
lookupGoiIncomingRow _ (FS (FS (FS (FS (FS FZ))))) = Refl
lookupGoiIncomingRow _ (FS (FS (FS (FS (FS (FS FZ)))))) = Refl
lookupGoiIncomingRow _ (FS (FS (FS (FS (FS (FS (FS FZ))))))) = Refl
lookupGoiIncomingRow _ (FS (FS (FS (FS (FS (FS (FS (FS z)))))))) = case z of {}

-- | Looking up @(l, r)@ in @goiIncomingTable MkFixedBlock@ equals @goiIncomingFn l r@.
lookupGoiIncomingTable ::
    foreach (l :: Fin GoIAlph) ->
    foreach (r :: Fin GoIAlph) ->
    lookupTable2 (goiIncomingTable MkFixedBlock) l r :~: goiIncomingFn l r
lookupGoiIncomingTable FZ r = lookupGoiIncomingRow FZ r
lookupGoiIncomingTable (FS FZ) r = lookupGoiIncomingRow (FS FZ) r
lookupGoiIncomingTable (FS (FS FZ)) r = lookupGoiIncomingRow (FS (FS FZ)) r
lookupGoiIncomingTable (FS (FS (FS FZ))) r = lookupGoiIncomingRow (FS (FS (FS FZ))) r
lookupGoiIncomingTable (FS (FS (FS (FS FZ)))) r = lookupGoiIncomingRow (FS (FS (FS (FS FZ)))) r
lookupGoiIncomingTable (FS (FS (FS (FS (FS FZ))))) r = lookupGoiIncomingRow (FS (FS (FS (FS (FS FZ))))) r
lookupGoiIncomingTable (FS (FS (FS (FS (FS (FS FZ)))))) r = lookupGoiIncomingRow (FS (FS (FS (FS (FS (FS FZ)))))) r
lookupGoiIncomingTable (FS (FS (FS (FS (FS (FS (FS FZ))))))) r = lookupGoiIncomingRow (FS (FS (FS (FS (FS (FS (FS FZ))))))) r
lookupGoiIncomingTable (FS (FS (FS (FS (FS (FS (FS (FS z)))))))) _ = case z of {}

-- | Looking up @inc@ in @goiUpdateRow self@ equals @goiUpdateFn self inc@.
lookupGoiUpdateRow ::
    foreach (self :: Fin GoIAlph) ->
    foreach (inc :: Fin GoIAlph) ->
    lookupTable1 (goiUpdateRow self) inc :~: goiUpdateFn self inc
lookupGoiUpdateRow _ FZ = Refl
lookupGoiUpdateRow _ (FS FZ) = Refl
lookupGoiUpdateRow _ (FS (FS FZ)) = Refl
lookupGoiUpdateRow _ (FS (FS (FS FZ))) = Refl
lookupGoiUpdateRow _ (FS (FS (FS (FS FZ)))) = Refl
lookupGoiUpdateRow _ (FS (FS (FS (FS (FS FZ))))) = Refl
lookupGoiUpdateRow _ (FS (FS (FS (FS (FS (FS FZ)))))) = Refl
lookupGoiUpdateRow _ (FS (FS (FS (FS (FS (FS (FS FZ))))))) = Refl
lookupGoiUpdateRow _ (FS (FS (FS (FS (FS (FS (FS (FS z)))))))) = case z of {}

-- | Looking up @(self, inc)@ in @goiUpdateTable MkFixedBlock@ equals @goiUpdateFn self inc@.
lookupGoiUpdateTable ::
    foreach (self :: Fin GoIAlph) ->
    foreach (inc :: Fin GoIAlph) ->
    lookupTable2 (goiUpdateTable MkFixedBlock) self inc :~: goiUpdateFn self inc
lookupGoiUpdateTable FZ inc = lookupGoiUpdateRow FZ inc
lookupGoiUpdateTable (FS FZ) inc = lookupGoiUpdateRow (FS FZ) inc
lookupGoiUpdateTable (FS (FS FZ)) inc = lookupGoiUpdateRow (FS (FS FZ)) inc
lookupGoiUpdateTable (FS (FS (FS FZ))) inc = lookupGoiUpdateRow (FS (FS (FS FZ))) inc
lookupGoiUpdateTable (FS (FS (FS (FS FZ)))) inc = lookupGoiUpdateRow (FS (FS (FS (FS FZ)))) inc
lookupGoiUpdateTable (FS (FS (FS (FS (FS FZ))))) inc = lookupGoiUpdateRow (FS (FS (FS (FS (FS FZ))))) inc
lookupGoiUpdateTable (FS (FS (FS (FS (FS (FS FZ)))))) inc = lookupGoiUpdateRow (FS (FS (FS (FS (FS (FS FZ)))))) inc
lookupGoiUpdateTable (FS (FS (FS (FS (FS (FS (FS FZ))))))) inc = lookupGoiUpdateRow (FS (FS (FS (FS (FS (FS (FS FZ))))))) inc
lookupGoiUpdateTable (FS (FS (FS (FS (FS (FS (FS (FS z)))))))) _ = case z of {}

-- | Residual context of the 6-layer constant-weight GoI traced routing block.
type GoICtx = VCat : VCat : VCat : VCat : VCat : VCat : InitCtx

-- | Type alias for an 8x8 GoI 'TCatMLP2' transition table.
type GoITable = Vec (Vec (Fin GoIAlph) GoIAlph) GoIAlph

-- | Constant-weight 6-layer GoI traced routing 'LoopedTProgram' over 8x8 transition tables.
tpLoopGoI :: GoITable -> GoITable -> LoopedTProgram GoIAlph GoICtx
tpLoopGoI tblIn tblUpd =
    MkLoopedTProgram
        ( MkTProgram
            ( TLSnoc
                ( TLSnoc
                    ( TLSnoc
                        ( TLSnoc
                            ( TLSnoc
                                ( TLSnoc
                                    TLNil
                                    (TPosCatAttnHead (VThere (VThere VHere)) (VThere (VThere VHere)) VHere PosPrev Causal CatNearestLeft)
                                )
                                ( TPosCatAttnHead
                                    (VThere (VThere (VThere VHere)))
                                    (VThere (VThere (VThere VHere)))
                                    (VThere VHere)
                                    PosAntiDiag
                                    BiDir
                                    CatFirst
                                )
                            )
                            ( TPosCatAttnHead
                                (VThere (VThere (VThere (VThere VHere))))
                                (VThere (VThere (VThere (VThere VHere))))
                                VHere
                                PosPrev
                                Causal
                                CatNearestLeft
                            )
                        )
                        ( TPosCatAttnHead
                            (VThere (VThere (VThere (VThere (VThere VHere)))))
                            (VThere (VThere (VThere (VThere (VThere VHere)))))
                            VHere
                            PosAntiDiag
                            BiDir
                            CatFirst
                        )
                    )
                    (TCatMLP2 (VThere (VThere (VThere VHere))) VHere tblIn)
                )
                (TCatMLP2 (VThere (VThere (VThere (VThere (VThere VHere))))) VHere tblUpd)
            )
            VHere
        )

-- | Decompiled 6-layer 'LoopedDRASP' counterpart of 'tpLoopGoI'.
draspLoopGoI :: GoITable -> GoITable -> LoopedDRASP GoIAlph GoICtx
draspLoopGoI tblIn tblUpd =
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
                                ( RSelectAggPos
                                    (VThere (VThere (VThere VHere)))
                                    (VThere (VThere (VThere VHere)))
                                    (VThere VHere)
                                    PosAntiDiag
                                    BiDir
                                    CatFirst
                                )
                            )
                            ( RSelectAggPos
                                (VThere (VThere (VThere (VThere VHere))))
                                (VThere (VThere (VThere (VThere VHere))))
                                VHere
                                PosPrev
                                Causal
                                CatNearestLeft
                            )
                        )
                        ( RSelectAggPos
                            (VThere (VThere (VThere (VThere (VThere VHere)))))
                            (VThere (VThere (VThere (VThere (VThere VHere)))))
                            VHere
                            PosAntiDiag
                            BiDir
                            CatFirst
                        )
                    )
                    (RZipCatTable (VThere (VThere (VThere VHere))) VHere tblIn)
                )
                (RZipCatTable (VThere (VThere (VThere (VThere (VThere VHere))))) VHere tblUpd)
            )
            VHere
        )

-- | Concrete standard GoI 'LoopedTProgram' instantiated on 'goiIncomingTable' and 'goiUpdateTable'.
stdGoILoopTP :: LoopedTProgram GoIAlph GoICtx
stdGoILoopTP = tpLoopGoI (goiIncomingTable MkFixedBlock) (goiUpdateTable MkFixedBlock)

-- | Concrete standard GoI 'LoopedDRASP' instantiated on 'goiIncomingTable' and 'goiUpdateTable'.
stdGoILoopDRASP :: LoopedDRASP GoIAlph GoICtx
stdGoILoopDRASP = draspLoopGoI (goiIncomingTable MkFixedBlock) (goiUpdateTable MkFixedBlock)

-- | Decompiling @tpLoopGoI tblIn tblUpd@ yields @draspLoopGoI tblIn tblUpd@ identically.
decompileLoopGoIEq ::
    foreach (tblIn :: GoITable) ->
    foreach (tblUpd :: GoITable) ->
    decompileLoopedTP (SS (SS (SS (SS (SS (SS (SS (SS SZ)))))))) (tpLoopGoI tblIn tblUpd)
        :~: draspLoopGoI tblIn tblUpd
decompileLoopGoIEq _ _ = Refl

-- | Compiling @draspLoopGoI tblIn tblUpd@ yields @tpLoopGoI tblIn tblUpd@ identically.
compileLoopGoIEq ::
    foreach (tblIn :: GoITable) ->
    foreach (tblUpd :: GoITable) ->
    compileLoopedToTP (SS (SS (SS (SS (SS (SS (SS (SS SZ)))))))) (draspLoopGoI tblIn tblUpd)
        :~: tpLoopGoI tblIn tblUpd
compileLoopGoIEq _ _ = Refl

-- | Empty cell code for a static 'GoIGate'.
goiEmptyCell :: GoIGate -> Fin GoIAlph
goiEmptyCell GWire = FZ
goiEmptyCell GTurn = FS (FS (FS FZ))
goiEmptyCell GExit = FS (FS (FS (FS (FS (FS FZ)))))

-- | Active-token cell code for @(gate, dir)@.
goiActiveCell :: GoIGate -> GoIDir -> Fin GoIAlph
goiActiveCell GWire DirR = FS FZ
goiActiveCell GWire DirL = FS (FS FZ)
goiActiveCell GTurn DirR = FS (FS (FS (FS FZ)))
goiActiveCell GTurn DirL = FS (FS (FS (FS (FS FZ))))
goiActiveCell GExit _ = FS (FS (FS (FS (FS (FS (FS FZ))))))

-- | Cell code at position @i@ for a GoI configuration @cfg@ over net @gates@.
goiCellAt :: forall {n :: Nat}. SSeq n GoIGate -> GoIConfig n -> Fin n -> Fin GoIAlph
goiCellAt gates (GoIActive p dir) i =
    ifBoolVal (eqFin i p) (goiActiveCell (sseqAt gates i) dir) (goiEmptyCell (sseqAt gates i))
goiCellAt gates (GoIHalted p) i =
    ifBoolVal (eqFin i p) (FS (FS (FS (FS (FS (FS (FS FZ))))))) (goiEmptyCell (sseqAt gates i))

-- | Build the encoded 'SSeq' over a vector of positions.
encodeGoIRow ::
    forall {n :: Nat} {m :: Nat}.
    SSeq n GoIGate ->
    GoIConfig n ->
    Vec (Fin n) m ->
    Vec (Fin GoIAlph) m
encodeGoIRow _ _ VNil = VNil
encodeGoIRow gates cfg (VCons idx idxs) = VCons (goiCellAt gates cfg idx) (encodeGoIRow gates cfg idxs)

-- | Map 'FS' over a vector of bounded indices.
mapFSVecLocal :: forall {k :: Nat} {m :: Nat}. Vec (Fin k) m -> Vec (Fin (Succ k)) m
mapFSVecLocal VNil = VNil
mapFSVecLocal (VCons x xs) = VCons (FS x) (mapFSVecLocal xs)

-- | Index vector @0 .. n-1@ (structural helper for 'encodeGoIConfig').
indicesVec :: forall {n :: Nat}. SNat n -> Vec (Fin n) n
indicesVec SZ = VNil
indicesVec (SS m) = VCons FZ (mapFSVecLocal (indicesVec m))

-- | Encode a 'GoIConfig' on net @gates@ into a state stream @SSeq n (Fin GoIAlph)@.
encodeGoIConfig :: forall {n :: Nat}. SNat n -> SSeq n GoIGate -> GoIConfig n -> SSeq n (Fin GoIAlph)
encodeGoIConfig sn gates cfg = encodeGoIRow gates cfg (indicesVec sn)

-- | Reading @mapFSVecLocal xs@ at @i@ yields @FS (sseqAt xs i)@.
sseqAtMapFSLocal ::
    forall {k :: Nat} {m :: Nat}.
    foreach (xs :: Vec (Fin k) m) ->
    foreach (i :: Fin m) ->
    sseqAt (mapFSVecLocal xs) i :~: FS (sseqAt xs i)
sseqAtMapFSLocal VNil i = case i of {}
sseqAtMapFSLocal (VCons _ _) FZ = Refl
sseqAtMapFSLocal (VCons _ xs) (FS j) = sseqAtMapFSLocal xs j

-- | Reading @indicesVec sn@ at @i@ yields @i@.
sseqAtIndicesVec ::
    forall {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (i :: Fin n) ->
    sseqAt (indicesVec sn) i :~: i
sseqAtIndicesVec SZ i = case i of {}
sseqAtIndicesVec (SS _) FZ = Refl
sseqAtIndicesVec (SS m) (FS j) =
    trans (sseqAtMapFSLocal (indicesVec m) j) (cong FS (sseqAtIndicesVec m j))

-- | Reading @encodeGoIRow gates cfg idxs@ at @i@ evaluates @goiCellAt@ at @idxs[i]@.
sseqAtEncodeGoIRow ::
    forall {n :: Nat} {m :: Nat}.
    foreach (gates :: SSeq n GoIGate) ->
    foreach (cfg :: GoIConfig n) ->
    foreach (idxs :: Vec (Fin n) m) ->
    foreach (i :: Fin m) ->
    sseqAt (encodeGoIRow gates cfg idxs) i :~: goiCellAt gates cfg (sseqAt idxs i)
sseqAtEncodeGoIRow _ _ VNil i = case i of {}
sseqAtEncodeGoIRow _ _ (VCons _ _) FZ = Refl
sseqAtEncodeGoIRow gates cfg (VCons _ idxs) (FS j) = sseqAtEncodeGoIRow gates cfg idxs j

-- | Reading @encodeGoIConfig sn gates cfg@ at @i@ yields @goiCellAt gates cfg i@.
sseqAtEncodeGoI ::
    forall {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (gates :: SSeq n GoIGate) ->
    foreach (cfg :: GoIConfig n) ->
    foreach (i :: Fin n) ->
    sseqAt (encodeGoIConfig sn gates cfg) i :~: goiCellAt gates cfg i
sseqAtEncodeGoI sn gates cfg i =
    trans
        (sseqAtEncodeGoIRow gates cfg (indicesVec sn) i)
        ( case sseqAtIndicesVec sn i of
            Refl -> Refl
        )

-- | Land a token on gate @g@ at position @q@ moving in direction @dir@.
goiLandOn :: forall {n :: Nat}. GoIGate -> Fin n -> GoIDir -> GoIConfig n
goiLandOn GExit q _ = GoIHalted q
goiLandOn GWire q dir = GoIActive q dir
goiLandOn GTurn q dir = GoIActive q dir

-- | Land a token at position @q@ in net @gates@.
goiLand :: forall {n :: Nat}. SSeq n GoIGate -> Fin n -> GoIDir -> GoIConfig n
goiLand gates q dir = goiLandOn (sseqAt gates q) q dir

-- | Move right by one position using a 'FinView'.
goiMoveROn :: forall {m :: Nat}. SNat m -> SSeq (Succ m) GoIGate -> FinView m -> GoIConfig (Succ m)
goiMoveROn sm _ AtMax = GoIHalted (maxFin sm)
goiMoveROn _ gates (BelowMax r) = goiLand gates (FS r) DirR

-- | Move one wire right from position @p@.
goiMoveR :: forall {m :: Nat}. SNat m -> SSeq (Succ m) GoIGate -> Fin (Succ m) -> GoIConfig (Succ m)
goiMoveR sm gates p = goiMoveROn sm gates (viewMax sm p)

-- | Move one wire left from position @p@.
goiMoveL :: forall {m :: Nat}. SNat m -> SSeq (Succ m) GoIGate -> Fin (Succ m) -> GoIConfig (Succ m)
goiMoveL _ _ FZ = GoIHalted FZ
goiMoveL _ gates (FS r) = goiLand gates (weakenFin r) DirL

-- | Dispatch an active GoI token according to the local gate @g@ and incoming direction @dir@.
goiStepOnGate ::
    forall {m :: Nat}.
    SNat m ->
    SSeq (Succ m) GoIGate ->
    Fin (Succ m) ->
    GoIGate ->
    GoIDir ->
    GoIConfig (Succ m)
goiStepOnGate _ _ p GExit _ = GoIHalted p
goiStepOnGate sm gates p GWire DirR = goiMoveR sm gates p
goiStepOnGate sm gates p GWire DirL = goiMoveL sm gates p
goiStepOnGate sm gates p GTurn DirR = goiMoveL sm gates p
goiStepOnGate sm gates p GTurn DirL = goiMoveR sm gates p

-- | One step of the abstract 1D GoI Execution Formula transition system.
goiStep :: forall {m :: Nat}. SNat m -> SSeq (Succ m) GoIGate -> GoIConfig (Succ m) -> GoIConfig (Succ m)
goiStep _ _ (GoIHalted p) = GoIHalted p
goiStep sm gates (GoIActive p dir) = goiStepOnGate sm gates p (sseqAt gates p) dir

-- | Iterate the abstract GoI transition system for @t@ steps.
iterGoI ::
    forall {m :: Nat}.
    Nat ->
    SNat m ->
    SSeq (Succ m) GoIGate ->
    GoIConfig (Succ m) ->
    GoIConfig (Succ m)
iterGoI Zero _ _ cfg = cfg
iterGoI (Succ t) sm gates cfg = iterGoI t sm gates (goiStep sm gates cfg)

-- | Proof that a gate is interior ('GWire' or 'GTurn', not an 'GExit' port).
data GoINotExit (g :: GoIGate) where
    NotExitWire :: GoINotExit GWire
    NotExitTurn :: GoINotExit GTurn

-- | Well-formedness of a GoI configuration: active tokens occupy interior gates, halted tokens occupy exit ports.
data GoIWF (n :: Nat) (gates :: SSeq n GoIGate) (cfg :: GoIConfig n) where
    WFActive ::
        forall {n :: Nat} {gates :: SSeq n GoIGate} {p :: Fin n} {dir :: GoIDir}.
        GoINotExit (sseqAt gates p) ->
        GoIWF n gates (GoIActive p dir)
    WFHalted ::
        forall {n :: Nat} {gates :: SSeq n GoIGate} {p :: Fin n}.
        sseqAt gates p :~: GExit ->
        GoIWF n gates (GoIHalted p)

-- | Case helper for 'goiLandWF'.
goiLandOnWF ::
    forall {n :: Nat}.
    foreach (g :: GoIGate) ->
    foreach (gates :: SSeq n GoIGate) ->
    foreach (q :: Fin n) ->
    foreach (dir :: GoIDir) ->
    sseqAt gates q :~: g ->
    GoIWF n gates (goiLandOn g q dir)
goiLandOnWF GExit _ _ _ eqG = WFHalted eqG
goiLandOnWF GWire _ _ _ eqG = case eqG of Refl -> WFActive NotExitWire
goiLandOnWF GTurn _ _ _ eqG = case eqG of Refl -> WFActive NotExitTurn

-- | Helper: landing on any position preserves 'GoIWF'.
goiLandWF ::
    forall {n :: Nat}.
    foreach (gates :: SSeq n GoIGate) ->
    foreach (q :: Fin n) ->
    foreach (dir :: GoIDir) ->
    GoIWF n gates (goiLand gates q dir)
goiLandWF gates q dir = goiLandOnWF (sseqAt gates q) gates q dir Refl

-- | An empty cell never emits right.
emitsRightEmpty :: foreach (g :: GoIGate) -> emitsRight (goiEmptyCell g) :~: False
emitsRightEmpty GWire = Refl
emitsRightEmpty GTurn = Refl
emitsRightEmpty GExit = Refl

-- | An empty cell never emits left.
emitsLeftEmpty :: foreach (g :: GoIGate) -> emitsLeft (goiEmptyCell g) :~: False
emitsLeftEmpty GWire = Refl
emitsLeftEmpty GTurn = Refl
emitsLeftEmpty GExit = Refl

-- | Updating an empty cell with incoming code 0 keeps it empty.
goiUpdateEmptyZero :: foreach (g :: GoIGate) -> goiUpdateFn (goiEmptyCell g) FZ :~: goiEmptyCell g
goiUpdateEmptyZero GWire = Refl
goiUpdateEmptyZero GTurn = Refl
goiUpdateEmptyZero GExit = Refl

-- | Updating any interior active cell with incoming code 0 clears it to its empty gate cell.
goiUpdateActiveZero ::
    foreach (g :: GoIGate) ->
    foreach (dir :: GoIDir) ->
    GoINotExit g ->
    goiUpdateFn (goiActiveCell g dir) FZ :~: goiEmptyCell g
goiUpdateActiveZero GWire DirR NotExitWire = Refl
goiUpdateActiveZero GWire DirL NotExitWire = Refl
goiUpdateActiveZero GTurn DirR NotExitTurn = Refl
goiUpdateActiveZero GTurn DirL NotExitTurn = Refl

-- | Updating any cell with incoming code 1 (arriving moving right) produces @goiActiveCell g DirR@.
goiUpdateEmptyOne :: foreach (g :: GoIGate) -> goiUpdateFn (goiEmptyCell g) (FS FZ) :~: goiActiveCell g DirR
goiUpdateEmptyOne GWire = Refl
goiUpdateEmptyOne GTurn = Refl
goiUpdateEmptyOne GExit = Refl

-- | Updating any cell with incoming code 2 (arriving moving left) produces @goiActiveCell g DirL@.
goiUpdateEmptyTwo :: foreach (g :: GoIGate) -> goiUpdateFn (goiEmptyCell g) (FS (FS FZ)) :~: goiActiveCell g DirL
goiUpdateEmptyTwo GWire = Refl
goiUpdateEmptyTwo GTurn = Refl
goiUpdateEmptyTwo GExit = Refl

-- | Helper: any cell in a 'GoIHalted' configuration never emits right.
haltedEmitsRightFalse ::
    forall {n :: Nat}.
    foreach (gates :: SSeq n GoIGate) ->
    foreach (p :: Fin n) ->
    foreach (k :: Fin n) ->
    emitsRight (goiCellAt gates (GoIHalted p) k) :~: False
haltedEmitsRightFalse gates p k = go (eqFin k p)
  where
    go ::
        foreach (b :: Bool) ->
        emitsRight (ifBoolVal b (FS (FS (FS (FS (FS (FS (FS FZ))))))) (goiEmptyCell (sseqAt gates k))) :~: False
    go True = Refl
    go False = emitsRightEmpty (sseqAt gates k)

-- | Helper: any cell in a 'GoIHalted' configuration never emits left.
haltedEmitsLeftFalse ::
    forall {n :: Nat}.
    foreach (gates :: SSeq n GoIGate) ->
    foreach (p :: Fin n) ->
    foreach (k :: Fin n) ->
    emitsLeft (goiCellAt gates (GoIHalted p) k) :~: False
haltedEmitsLeftFalse gates p k = go (eqFin k p)
  where
    go ::
        foreach (b :: Bool) ->
        emitsLeft (ifBoolVal b (FS (FS (FS (FS (FS (FS (FS FZ))))))) (goiEmptyCell (sseqAt gates k))) :~: False
    go True = Refl
    go False = emitsLeftEmpty (sseqAt gates k)

-- | Helper: updating a cell in a 'GoIHalted' configuration with incoming 0 preserves it.
haltedUpdateZero ::
    forall {n :: Nat}.
    foreach (gates :: SSeq n GoIGate) ->
    foreach (p :: Fin n) ->
    foreach (i :: Fin n) ->
    goiUpdateFn (goiCellAt gates (GoIHalted p) i) FZ :~: goiCellAt gates (GoIHalted p) i
haltedUpdateZero gates p i = go (eqFin i p)
  where
    go ::
        foreach (b :: Bool) ->
        goiUpdateFn
            (ifBoolVal b (FS (FS (FS (FS (FS (FS (FS FZ))))))) (goiEmptyCell (sseqAt gates i)))
            FZ
            :~: ifBoolVal b (FS (FS (FS (FS (FS (FS (FS FZ))))))) (goiEmptyCell (sseqAt gates i))
    go True = Refl
    go False = goiUpdateEmptyZero (sseqAt gates i)

-- | Pointwise characterization of one step of @tpLoopGoI tblIn tblUpd@.
tpLoopGoIStepAt ::
    forall {m :: Nat}.
    foreach (tblIn :: GoITable) ->
    foreach (tblUpd :: GoITable) ->
    (foreach (l :: Fin GoIAlph) -> foreach (r :: Fin GoIAlph) -> lookupTable2 tblIn l r :~: goiIncomingFn l r) ->
    (foreach (self :: Fin GoIAlph) -> foreach (inc :: Fin GoIAlph) -> lookupTable2 tblUpd self inc :~: goiUpdateFn self inc) ->
    foreach (sm :: SNat m) ->
    foreach (s :: SSeq (Succ m) (Fin GoIAlph)) ->
    foreach (i :: Fin (Succ m)) ->
    sseqAt (stepLoopedTP (SS sm) (tpLoopGoI tblIn tblUpd) s) i
        :~: goiUpdateFn
                (sseqAt s i)
                (goiIncomingFn (sseqAt (prevTokStream (SS sm) s) i) (sseqAt (nextTokStream (SS sm) s) i))
tpLoopGoIStepAt tblIn tblUpd inSpec updSpec sm s i =
    trans
        ( sseqAtApplyMLP2
            tblUpd
            s
            (tpApplyMLP2 tblIn (prevTokStream (SS sm) s) (nextTokStream (SS sm) s))
            i
        )
        ( trans
            ( updSpec
                (sseqAt s i)
                (sseqAt (tpApplyMLP2 tblIn (prevTokStream (SS sm) s) (nextTokStream (SS sm) s)) i)
            )
            ( case trans
                (sseqAtApplyMLP2 tblIn (prevTokStream (SS sm) s) (nextTokStream (SS sm) s) i)
                (inSpec (sseqAt (prevTokStream (SS sm) s) i) (sseqAt (nextTokStream (SS sm) s) i)) of
                Refl -> Refl
            )
        )

-- | Left neighbor index at @i@ (returns @FZ@ at @FZ@ and @weakenFin j@ at @FS j@).
leftIdxOf :: forall {m :: Nat}. Fin (Succ m) -> Fin (Succ m)
leftIdxOf FZ = FZ
leftIdxOf (FS j) = weakenFin j

-- | Helper for 'rightIdxOf'.
rightIdxOn :: forall {m :: Nat}. SNat m -> FinView m -> Fin (Succ m)
rightIdxOn sm AtMax = maxFin sm
rightIdxOn _ (BelowMax r) = FS r

-- | Right neighbor index at @i@ (returns @maxFin sm@ at @maxFin sm@ and @FS r@ at @weakenFin r@).
rightIdxOf :: forall {m :: Nat}. SNat m -> Fin (Succ m) -> Fin (Succ m)
rightIdxOf sm i = rightIdxOn sm (viewMax sm i)

-- | Reading @prevTokStream@ at @i@ equals reading @s@ at @leftIdxOf i@.
prevTokAtIdx ::
    forall {k :: Nat} {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (s :: SSeq (Succ m) (Fin k)) ->
    foreach (i :: Fin (Succ m)) ->
    sseqAt (prevTokStream (SS sm) s) i :~: sseqAt s (leftIdxOf i)
prevTokAtIdx sm s FZ = prevTokAtZero sm s
prevTokAtIdx sm s (FS j) = prevTokAtSucc sm s j

-- | Reading @nextTokStream@ at @i@ equals reading @s@ at @rightIdxOf sm i@.
nextTokAtIdx ::
    forall {k :: Nat} {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (s :: SSeq (Succ m) (Fin k)) ->
    foreach (i :: Fin (Succ m)) ->
    sseqAt (nextTokStream (SS sm) s) i :~: sseqAt s (rightIdxOf sm i)
nextTokAtIdx sm s i =
    case unviewViewMax sm i of
        Refl -> go (viewMax sm i)
  where
    go ::
        foreach (v :: FinView m) ->
        sseqAt (nextTokStream (SS sm) s) (unviewMax sm v) :~: sseqAt s (rightIdxOn sm v)
    go AtMax = nextTokAtMax sm s
    go (BelowMax r) = nextTokAtWeaken sm s r

-- | Contradiction helper: an index with 'GoINotExit' cannot equal an 'GExit' position.
neFromNotExit ::
    forall {n :: Nat}.
    foreach (gates :: SSeq n GoIGate) ->
    foreach (a :: Fin n) ->
    foreach (b :: Fin n) ->
    sseqAt gates a :~: GExit ->
    GoINotExit (sseqAt gates b) ->
    eqFin a b :~: False
neFromNotExit _ a b eqA notExitB = go (eqFin a b) Refl
  where
    go :: foreach (eqB :: Bool) -> eqFin a b :~: eqB -> eqB :~: False
    go False _ = Refl
    go True eqTrue =
        case eqFinSound a b eqTrue of
            Refl ->
                case eqA of
                    Refl -> case notExitB of {}

-- | Helper: any active cell that moves right never emits left at any position.
rightMoverEmitsLeftFalse ::
    forall {n :: Nat}.
    foreach (gates :: SSeq n GoIGate) ->
    foreach (p :: Fin n) ->
    foreach (dir :: GoIDir) ->
    emitsLeft (goiActiveCell (sseqAt gates p) dir) :~: False ->
    foreach (k :: Fin n) ->
    emitsLeft (goiCellAt gates (GoIActive p dir) k) :~: False
rightMoverEmitsLeftFalse gates p dir noLeft k = go (eqFin k p) Refl
  where
    go ::
        foreach (b :: Bool) ->
        eqFin k p :~: b ->
        emitsLeft (ifBoolVal b (goiActiveCell (sseqAt gates k) dir) (goiEmptyCell (sseqAt gates k))) :~: False
    go False _ = emitsLeftEmpty (sseqAt gates k)
    go True eqKP =
        case eqFinSound k p eqKP of
            Refl -> noLeft

-- | Helper: any active cell that moves left never emits right at any position.
leftMoverEmitsRightFalse ::
    forall {n :: Nat}.
    foreach (gates :: SSeq n GoIGate) ->
    foreach (p :: Fin n) ->
    foreach (dir :: GoIDir) ->
    emitsRight (goiActiveCell (sseqAt gates p) dir) :~: False ->
    foreach (k :: Fin n) ->
    emitsRight (goiCellAt gates (GoIActive p dir) k) :~: False
leftMoverEmitsRightFalse gates p dir noRight k = go (eqFin k p) Refl
  where
    go ::
        foreach (b :: Bool) ->
        eqFin k p :~: b ->
        emitsRight (ifBoolVal b (goiActiveCell (sseqAt gates k) dir) (goiEmptyCell (sseqAt gates k))) :~: False
    go False _ = emitsRightEmpty (sseqAt gates k)
    go True eqKP =
        case eqFinSound k p eqKP of
            Refl -> noRight

-- | Landing cell code at target @q@ equals @goiActiveCell (sseqAt gates q) dir@ regardless of gate.
goiCellAtLandHit ::
    forall {n :: Nat}.
    foreach (gates :: SSeq n GoIGate) ->
    foreach (q :: Fin n) ->
    foreach (dir :: GoIDir) ->
    goiCellAt gates (goiLand gates q dir) q :~: goiActiveCell (sseqAt gates q) dir
goiCellAtLandHit gates q dir = go (sseqAt gates q) Refl
  where
    go ::
        foreach (g :: GoIGate) ->
        sseqAt gates q :~: g ->
        goiCellAt gates (goiLandOn g q dir) q :~: goiActiveCell g dir
    go GExit _ = case eqFinRefl q of Refl -> Refl
    go GWire eqG = case eqFinRefl q of Refl -> case eqG of Refl -> Refl
    go GTurn eqG = case eqFinRefl q of Refl -> case eqG of Refl -> Refl

-- | Landing cell code at any non-target position @i@ with @eqFin i q ~ False@ equals @goiEmptyCell (sseqAt gates i)@.
goiCellAtLandMiss ::
    forall {n :: Nat}.
    foreach (gates :: SSeq n GoIGate) ->
    foreach (q :: Fin n) ->
    foreach (dir :: GoIDir) ->
    foreach (i :: Fin n) ->
    eqFin i q :~: False ->
    goiCellAt gates (goiLand gates q dir) i :~: goiEmptyCell (sseqAt gates i)
goiCellAtLandMiss gates q dir i neIQ = go (sseqAt gates q)
  where
    go ::
        foreach (g :: GoIGate) ->
        goiCellAt gates (goiLandOn g q dir) i :~: goiEmptyCell (sseqAt gates i)
    go GExit = case neIQ of Refl -> Refl
    go GWire = case neIQ of Refl -> Refl
    go GTurn = case neIQ of Refl -> Refl

-- | Helper: any cell @goiCellAt gates (GoIActive p dir) i@ updated with incoming 0 becomes @goiEmptyCell (sseqAt gates i)@.
activeCellUpdateZero ::
    forall {n :: Nat}.
    foreach (gates :: SSeq n GoIGate) ->
    foreach (p :: Fin n) ->
    foreach (dir :: GoIDir) ->
    GoINotExit (sseqAt gates p) ->
    foreach (i :: Fin n) ->
    goiUpdateFn (goiCellAt gates (GoIActive p dir) i) FZ :~: goiEmptyCell (sseqAt gates i)
activeCellUpdateZero gates p dir notExitP i = go (eqFin i p) Refl
  where
    go ::
        foreach (b :: Bool) ->
        eqFin i p :~: b ->
        goiUpdateFn
            (ifBoolVal b (goiActiveCell (sseqAt gates i) dir) (goiEmptyCell (sseqAt gates i)))
            FZ
            :~: goiEmptyCell (sseqAt gates i)
    go False _ = goiUpdateEmptyZero (sseqAt gates i)
    go True eqIP =
        case eqFinSound i p eqIP of
            Refl -> goiUpdateActiveZero (sseqAt gates p) dir notExitP

-- | Helper: index @FS r@ never equals @weakenFin r@.
neFSWeakenSelf :: foreach (r :: Fin m) -> eqFin (FS r) (weakenFin r) :~: False
neFSWeakenSelf FZ = Refl
neFSWeakenSelf (FS r') = neFSWeakenSelf r'

-- | Helper: index @weakenFin r@ never equals @FS r@.
neWeakenFSSelf :: foreach (r :: Fin m) -> eqFin (weakenFin r) (FS r) :~: False
neWeakenFSSelf FZ = Refl
neWeakenFSSelf (FS r') = neWeakenFSSelf r'

-- | One-step simulation helper when an active token moves right from @p = weakenFin r@ to @FS r@.
simMoveRightAt ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (gates :: SSeq (Succ m) GoIGate) ->
    foreach (r :: Fin m) ->
    foreach (dir :: GoIDir) ->
    sseqAt gates FZ :~: GExit ->
    GoINotExit (sseqAt gates (weakenFin r)) ->
    emitsRight (goiActiveCell (sseqAt gates (weakenFin r)) dir) :~: True ->
    emitsLeft (goiActiveCell (sseqAt gates (weakenFin r)) dir) :~: False ->
    foreach (i :: Fin (Succ m)) ->
    goiUpdateFn
        (goiCellAt gates (GoIActive (weakenFin r) dir) i)
        ( goiIncomingFn
            (goiCellAt gates (GoIActive (weakenFin r) dir) (leftIdxOf i))
            (goiCellAt gates (GoIActive (weakenFin r) dir) (rightIdxOf sm i))
        )
        :~: goiCellAt gates (goiLand gates (FS r) DirR) i
simMoveRightAt sm gates r dir exit0 notExitP yesR noL i =
    case rightMoverEmitsLeftFalse gates (weakenFin r) dir noL (rightIdxOf sm i) of
        Refl ->
            case i of
                FZ ->
                    case neFromNotExit gates FZ (weakenFin r) exit0 notExitP of
                        Refl ->
                            case emitsRightEmpty (sseqAt gates FZ) of
                                Refl ->
                                    trans
                                        (goiUpdateEmptyZero (sseqAt gates FZ))
                                        (sym (goiCellAtLandMiss gates (FS r) DirR FZ Refl))
                FS j ->
                    case eqFinWeaken j r of
                        Refl -> goJ (eqFin j r) Refl
                  where
                    goJ ::
                        foreach (b :: Bool) ->
                        eqFin j r :~: b ->
                        goiUpdateFn
                            (goiCellAt gates (GoIActive (weakenFin r) dir) (FS j))
                            ( goiIncomingFromBools
                                ( emitsRight
                                    ( ifBoolVal
                                        b
                                        (goiActiveCell (sseqAt gates (weakenFin j)) dir)
                                        (goiEmptyCell (sseqAt gates (weakenFin j)))
                                    )
                                )
                                False
                            )
                            :~: goiCellAt gates (goiLand gates (FS r) DirR) (FS j)
                    goJ True eqJR =
                        case eqFinSound j r eqJR of
                            Refl ->
                                case yesR of
                                    Refl ->
                                        case neFSWeakenSelf r of
                                            Refl ->
                                                trans
                                                    (goiUpdateEmptyOne (sseqAt gates (FS r)))
                                                    (sym (goiCellAtLandHit gates (FS r) DirR))
                    goJ False neJR =
                        case emitsRightEmpty (sseqAt gates (weakenFin j)) of
                            Refl ->
                                trans
                                    (activeCellUpdateZero gates (weakenFin r) dir notExitP (FS j))
                                    (sym (goiCellAtLandMiss gates (FS r) DirR (FS j) neJR))

-- | One-step simulation helper when an active token moves left from @p = FS r@ to @weakenFin r@.
simMoveLeftAt ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (gates :: SSeq (Succ m) GoIGate) ->
    foreach (r :: Fin m) ->
    foreach (dir :: GoIDir) ->
    sseqAt gates (maxFin sm) :~: GExit ->
    GoINotExit (sseqAt gates (FS r)) ->
    emitsRight (goiActiveCell (sseqAt gates (FS r)) dir) :~: False ->
    emitsLeft (goiActiveCell (sseqAt gates (FS r)) dir) :~: True ->
    foreach (i :: Fin (Succ m)) ->
    goiUpdateFn
        (goiCellAt gates (GoIActive (FS r) dir) i)
        ( goiIncomingFn
            (goiCellAt gates (GoIActive (FS r) dir) (leftIdxOf i))
            (goiCellAt gates (GoIActive (FS r) dir) (rightIdxOf sm i))
        )
        :~: goiCellAt gates (goiLand gates (weakenFin r) DirL) i
simMoveLeftAt sm gates r dir exitMax notExitP noR yesL i =
    case leftMoverEmitsRightFalse gates (FS r) dir noR (leftIdxOf i) of
        Refl ->
            case unviewViewMax sm i of
                Refl -> goView (viewMax sm i)
          where
            goView ::
                foreach (v :: FinView m) ->
                goiUpdateFn
                    (goiCellAt gates (GoIActive (FS r) dir) (unviewMax sm v))
                    ( goiIncomingFromBools
                        False
                        (emitsLeft (goiCellAt gates (GoIActive (FS r) dir) (rightIdxOn sm v)))
                    )
                    :~: goiCellAt gates (goiLand gates (weakenFin r) DirL) (unviewMax sm v)
            goView AtMax =
                case neFromNotExit gates (maxFin sm) (FS r) exitMax notExitP of
                    Refl ->
                        case emitsLeftEmpty (sseqAt gates (maxFin sm)) of
                            Refl ->
                                trans
                                    (goiUpdateEmptyZero (sseqAt gates (maxFin sm)))
                                    (sym (goiCellAtLandMiss gates (weakenFin r) DirL (maxFin sm) (neMaxWeaken sm r)))
            goView (BelowMax j) = goJ (eqFin j r) Refl
              where
                goJ ::
                    foreach (b :: Bool) ->
                    eqFin j r :~: b ->
                    goiUpdateFn
                        (goiCellAt gates (GoIActive (FS r) dir) (weakenFin j))
                        ( goiIncomingFromBools
                            False
                            ( emitsLeft
                                ( ifBoolVal
                                    b
                                    (goiActiveCell (sseqAt gates (FS j)) dir)
                                    (goiEmptyCell (sseqAt gates (FS j)))
                                )
                            )
                        )
                        :~: goiCellAt gates (goiLand gates (weakenFin r) DirL) (weakenFin j)
                goJ True eqJR =
                    case eqFinSound j r eqJR of
                        Refl ->
                            case yesL of
                                Refl ->
                                    case neWeakenFSSelf r of
                                        Refl ->
                                            trans
                                                (goiUpdateEmptyTwo (sseqAt gates (weakenFin r)))
                                                (sym (goiCellAtLandHit gates (weakenFin r) DirL))
                goJ False neJR =
                    case emitsLeftEmpty (sseqAt gates (FS j)) of
                        Refl ->
                            trans
                                (activeCellUpdateZero gates (FS r) dir notExitP (weakenFin j))
                                ( sym
                                    ( goiCellAtLandMiss
                                        gates
                                        (weakenFin r)
                                        DirL
                                        (weakenFin j)
                                        (trans (eqFinWeaken j r) neJR)
                                    )
                                )

-- | One step of 'goiStep' preserves well-formedness 'GoIWF'.
goiStepPreservesWF ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (gates :: SSeq (Succ m) GoIGate) ->
    sseqAt gates FZ :~: GExit ->
    sseqAt gates (maxFin sm) :~: GExit ->
    foreach (cfg :: GoIConfig (Succ m)) ->
    GoIWF (Succ m) gates cfg ->
    GoIWF (Succ m) gates (goiStep sm gates cfg)
goiStepPreservesWF _ _ _ _ (GoIHalted _) (WFHalted eqP) = WFHalted eqP
goiStepPreservesWF sm gates exit0 exitMax (GoIActive p dir) (WFActive notExitP) =
    goGate (sseqAt gates p) Refl notExitP
  where
    goGate ::
        foreach (g :: GoIGate) ->
        sseqAt gates p :~: g ->
        GoINotExit g ->
        GoIWF (Succ m) gates (goiStepOnGate sm gates p g dir)
    goGate GWire _ NotExitWire =
        case dir of
            DirR -> goMoveR (viewMax sm p)
            DirL -> goMoveL p
    goGate GTurn _ NotExitTurn =
        case dir of
            DirR -> goMoveL p
            DirL -> goMoveR (viewMax sm p)
    goMoveR :: foreach (v :: FinView m) -> GoIWF (Succ m) gates (goiMoveROn sm gates v)
    goMoveR AtMax = WFHalted exitMax
    goMoveR (BelowMax r) = goiLandWF gates (FS r) DirR
    goMoveL :: foreach (q :: Fin (Succ m)) -> GoIWF (Succ m) gates (goiMoveL sm gates q)
    goMoveL FZ = WFHalted exit0
    goMoveL (FS r) = goiLandWF gates (weakenFin r) DirL

-- | Pure pointwise simulation lemma for local GoI cell transitions (independent of weight tables).
goiLocalSim ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (gates :: SSeq (Succ m) GoIGate) ->
    sseqAt gates FZ :~: GExit ->
    sseqAt gates (maxFin sm) :~: GExit ->
    foreach (c :: GoIConfig (Succ m)) ->
    GoIWF (Succ m) gates c ->
    foreach (i :: Fin (Succ m)) ->
    goiUpdateFn
        (goiCellAt gates c i)
        (goiIncomingFn (goiCellAt gates c (leftIdxOf i)) (goiCellAt gates c (rightIdxOf sm i)))
        :~: goiCellAt gates (goiStep sm gates c) i
goiLocalSim sm gates _ _ (GoIHalted p) (WFHalted _) i =
    case haltedEmitsRightFalse gates p (leftIdxOf i) of
        Refl ->
            case haltedEmitsLeftFalse gates p (rightIdxOf sm i) of
                Refl -> haltedUpdateZero gates p i
goiLocalSim sm gates exit0 exitMax (GoIActive p dir) (WFActive notExitP) i =
    goGate (sseqAt gates p) Refl notExitP
  where
    goGate ::
        foreach (g :: GoIGate) ->
        sseqAt gates p :~: g ->
        GoINotExit g ->
        goiUpdateFn
            (goiCellAt gates (GoIActive p dir) i)
            ( goiIncomingFn
                (goiCellAt gates (GoIActive p dir) (leftIdxOf i))
                (goiCellAt gates (GoIActive p dir) (rightIdxOf sm i))
            )
            :~: goiCellAt gates (goiStepOnGate sm gates p g dir) i
    goGate GWire eqG NotExitWire =
        case dir of
            DirR ->
                case unviewViewMax sm p of
                    Refl ->
                        case viewUnviewMax sm (viewMax sm p) of
                            Refl -> goMoveRCase (viewMax sm p) eqG
              where
                goMoveRCase ::
                    foreach (v :: FinView m) ->
                    sseqAt gates (unviewMax sm v) :~: GWire ->
                    goiUpdateFn
                        (goiCellAt gates (GoIActive (unviewMax sm v) DirR) i)
                        ( goiIncomingFn
                            (goiCellAt gates (GoIActive (unviewMax sm v) DirR) (leftIdxOf i))
                            (goiCellAt gates (GoIActive (unviewMax sm v) DirR) (rightIdxOf sm i))
                        )
                        :~: goiCellAt gates (goiMoveROn sm gates v) i
                goMoveRCase AtMax eqWire =
                    case trans (sym exitMax) eqWire of {}
                goMoveRCase (BelowMax r) eqWire =
                    simMoveRightAt
                        sm
                        gates
                        r
                        DirR
                        exit0
                        (case eqWire of Refl -> NotExitWire)
                        (case eqWire of Refl -> Refl)
                        (case eqWire of Refl -> Refl)
                        i
            DirL ->
                case p of
                    FZ -> case trans (sym exit0) eqG of {}
                    FS r ->
                        simMoveLeftAt
                            sm
                            gates
                            r
                            DirL
                            exitMax
                            (case eqG of Refl -> NotExitWire)
                            (case eqG of Refl -> Refl)
                            (case eqG of Refl -> Refl)
                            i
    goGate GTurn eqG NotExitTurn =
        case dir of
            DirR ->
                case p of
                    FZ -> case trans (sym exit0) eqG of {}
                    FS r ->
                        simMoveLeftAt
                            sm
                            gates
                            r
                            DirR
                            exitMax
                            (case eqG of Refl -> NotExitTurn)
                            (case eqG of Refl -> Refl)
                            (case eqG of Refl -> Refl)
                            i
            DirL ->
                case unviewViewMax sm p of
                    Refl ->
                        case viewUnviewMax sm (viewMax sm p) of
                            Refl -> goMoveRCase (viewMax sm p) eqG
              where
                goMoveRCase ::
                    foreach (v :: FinView m) ->
                    sseqAt gates (unviewMax sm v) :~: GTurn ->
                    goiUpdateFn
                        (goiCellAt gates (GoIActive (unviewMax sm v) DirL) i)
                        ( goiIncomingFn
                            (goiCellAt gates (GoIActive (unviewMax sm v) DirL) (leftIdxOf i))
                            (goiCellAt gates (GoIActive (unviewMax sm v) DirL) (rightIdxOf sm i))
                        )
                        :~: goiCellAt gates (goiMoveROn sm gates v) i
                goMoveRCase AtMax eqTurn =
                    case trans (sym exitMax) eqTurn of {}
                goMoveRCase (BelowMax r) eqTurn =
                    simMoveRightAt
                        sm
                        gates
                        r
                        DirL
                        exit0
                        (case eqTurn of Refl -> NotExitTurn)
                        (case eqTurn of Refl -> Refl)
                        (case eqTurn of Refl -> Refl)
                        i

-- | Generic one-step GoI simulation for any 'LoopedTProgram' satisfying the local GoI step equation.
goiLoopedStepSim ::
    forall {m :: Nat} {ctx :: List VarTy}.
    foreach (sm :: SNat m) ->
    foreach (lp :: LoopedTProgram GoIAlph ctx) ->
    ( foreach (s :: SSeq (Succ m) (Fin GoIAlph)) ->
      foreach (i :: Fin (Succ m)) ->
      sseqAt (stepLoopedTP (SS sm) lp s) i
        :~: goiUpdateFn
                (sseqAt s i)
                (goiIncomingFn (sseqAt (prevTokStream (SS sm) s) i) (sseqAt (nextTokStream (SS sm) s) i))
    ) ->
    foreach (gates :: SSeq (Succ m) GoIGate) ->
    sseqAt gates FZ :~: GExit ->
    sseqAt gates (maxFin sm) :~: GExit ->
    foreach (cfg :: GoIConfig (Succ m)) ->
    GoIWF (Succ m) gates cfg ->
    stepLoopedTP (SS sm) lp (encodeGoIConfig (SS sm) gates cfg)
        :~: encodeGoIConfig (SS sm) gates (goiStep sm gates cfg)
goiLoopedStepSim sm lp stepSpec gates exit0 exitMax cfg wf =
    sseqExt
        (SS sm)
        (stepLoopedTP (SS sm) lp (encodeGoIConfig (SS sm) gates cfg))
        (encodeGoIConfig (SS sm) gates (goiStep sm gates cfg))
        ( \i ->
            trans
                (stepSpec (encodeGoIConfig (SS sm) gates cfg) i)
                ( case prevTokAtIdx sm (encodeGoIConfig (SS sm) gates cfg) i of
                    Refl ->
                        case nextTokAtIdx sm (encodeGoIConfig (SS sm) gates cfg) i of
                            Refl ->
                                case sseqAtEncodeGoI (SS sm) gates cfg i of
                                    Refl ->
                                        case sseqAtEncodeGoI (SS sm) gates cfg (leftIdxOf i) of
                                            Refl ->
                                                case sseqAtEncodeGoI (SS sm) gates cfg (rightIdxOf sm i) of
                                                    Refl ->
                                                        trans
                                                            (goiLocalSim sm gates exit0 exitMax cfg wf i)
                                                            (sym (sseqAtEncodeGoI (SS sm) gates (goiStep sm gates cfg) i))
                )
        )

-- | Generic multi-step GoI simulation for any 'LoopedTProgram' satisfying the local GoI step equation.
goiLoopedSim ::
    forall {m :: Nat} {ctx :: List VarTy}.
    foreach (sm :: SNat m) ->
    foreach (lp :: LoopedTProgram GoIAlph ctx) ->
    ( foreach (s :: SSeq (Succ m) (Fin GoIAlph)) ->
      foreach (i :: Fin (Succ m)) ->
      sseqAt (stepLoopedTP (SS sm) lp s) i
        :~: goiUpdateFn
                (sseqAt s i)
                (goiIncomingFn (sseqAt (prevTokStream (SS sm) s) i) (sseqAt (nextTokStream (SS sm) s) i))
    ) ->
    foreach (t :: Nat) ->
    foreach (gates :: SSeq (Succ m) GoIGate) ->
    sseqAt gates FZ :~: GExit ->
    sseqAt gates (maxFin sm) :~: GExit ->
    foreach (cfg :: GoIConfig (Succ m)) ->
    GoIWF (Succ m) gates cfg ->
    evalLoopedTP t (SS sm) lp (encodeGoIConfig (SS sm) gates cfg)
        :~: encodeGoIConfig (SS sm) gates (iterGoI t sm gates cfg)
goiLoopedSim _ _ _ Zero _ _ _ _ _ = Refl
goiLoopedSim sm lp stepSpec (Succ t') gates exit0 exitMax cfg wf =
    case goiLoopedStepSim sm lp stepSpec gates exit0 exitMax cfg wf of
        Refl ->
            goiLoopedSim
                sm
                lp
                stepSpec
                t'
                gates
                exit0
                exitMax
                (goiStep sm gates cfg)
                (goiStepPreservesWF sm gates exit0 exitMax cfg wf)

-- | Generic adaptive fixed-point stability for any GoI 'LoopedTProgram'.
goiLoopedHaltExtraStepsStable ::
    forall {m :: Nat} {ctx :: List VarTy}.
    foreach (sm :: SNat m) ->
    foreach (lp :: LoopedTProgram GoIAlph ctx) ->
    ( foreach (s :: SSeq (Succ m) (Fin GoIAlph)) ->
      foreach (i :: Fin (Succ m)) ->
      sseqAt (stepLoopedTP (SS sm) lp s) i
        :~: goiUpdateFn
                (sseqAt s i)
                (goiIncomingFn (sseqAt (prevTokStream (SS sm) s) i) (sseqAt (nextTokStream (SS sm) s) i))
    ) ->
    foreach (t :: Nat) ->
    foreach (extra :: Nat) ->
    foreach (gates :: SSeq (Succ m) GoIGate) ->
    sseqAt gates FZ :~: GExit ->
    sseqAt gates (maxFin sm) :~: GExit ->
    foreach (cfg :: GoIConfig (Succ m)) ->
    GoIWF (Succ m) gates cfg ->
    foreach (q :: Fin (Succ m)) ->
    sseqAt gates q :~: GExit ->
    iterGoI t sm gates cfg :~: GoIHalted q ->
    evalLoopedTP (plus t extra) (SS sm) lp (encodeGoIConfig (SS sm) gates cfg)
        :~: evalLoopedTP t (SS sm) lp (encodeGoIConfig (SS sm) gates cfg)
goiLoopedHaltExtraStepsStable sm lp stepSpec t extra gates exit0 exitMax cfg wf q eqQ eqHalt =
    evalLoopedAfterFixedPointTP
        t
        extra
        (SS sm)
        lp
        (encodeGoIConfig (SS sm) gates cfg)
        ( case goiLoopedSim sm lp stepSpec t gates exit0 exitMax cfg wf of
            Refl ->
                case eqHalt of
                    Refl -> goiLoopedStepSim sm lp stepSpec gates exit0 exitMax (GoIHalted q) (WFHalted eqQ)
        )

-- | One-step exact simulation of the GoI Execution Formula by constant-weight 'tpLoopGoI'.
tpGoIStepSim ::
    forall {m :: Nat}.
    foreach (tblIn :: GoITable) ->
    foreach (tblUpd :: GoITable) ->
    (foreach (l :: Fin GoIAlph) -> foreach (r :: Fin GoIAlph) -> lookupTable2 tblIn l r :~: goiIncomingFn l r) ->
    (foreach (self :: Fin GoIAlph) -> foreach (inc :: Fin GoIAlph) -> lookupTable2 tblUpd self inc :~: goiUpdateFn self inc) ->
    foreach (sm :: SNat m) ->
    foreach (gates :: SSeq (Succ m) GoIGate) ->
    sseqAt gates FZ :~: GExit ->
    sseqAt gates (maxFin sm) :~: GExit ->
    foreach (cfg :: GoIConfig (Succ m)) ->
    GoIWF (Succ m) gates cfg ->
    stepLoopedTP (SS sm) (tpLoopGoI tblIn tblUpd) (encodeGoIConfig (SS sm) gates cfg)
        :~: encodeGoIConfig (SS sm) gates (goiStep sm gates cfg)
tpGoIStepSim tblIn tblUpd inSpec updSpec sm gates exit0 exitMax cfg wf =
    goiLoopedStepSim
        sm
        (tpLoopGoI tblIn tblUpd)
        (tpLoopGoIStepAt tblIn tblUpd inSpec updSpec sm)
        gates
        exit0
        exitMax
        cfg
        wf

-- | Multi-step exact simulation of the GoI Execution Formula by 'tpLoopGoI' for ALL @t@ and @n = Succ m@.
tpGoISim ::
    forall {m :: Nat}.
    foreach (tblIn :: GoITable) ->
    foreach (tblUpd :: GoITable) ->
    (foreach (l :: Fin GoIAlph) -> foreach (r :: Fin GoIAlph) -> lookupTable2 tblIn l r :~: goiIncomingFn l r) ->
    (foreach (self :: Fin GoIAlph) -> foreach (inc :: Fin GoIAlph) -> lookupTable2 tblUpd self inc :~: goiUpdateFn self inc) ->
    foreach (t :: Nat) ->
    foreach (sm :: SNat m) ->
    foreach (gates :: SSeq (Succ m) GoIGate) ->
    sseqAt gates FZ :~: GExit ->
    sseqAt gates (maxFin sm) :~: GExit ->
    foreach (cfg :: GoIConfig (Succ m)) ->
    GoIWF (Succ m) gates cfg ->
    evalLoopedTP t (SS sm) (tpLoopGoI tblIn tblUpd) (encodeGoIConfig (SS sm) gates cfg)
        :~: encodeGoIConfig (SS sm) gates (iterGoI t sm gates cfg)
tpGoISim tblIn tblUpd inSpec updSpec t sm gates exit0 exitMax cfg wf =
    goiLoopedSim
        sm
        (tpLoopGoI tblIn tblUpd)
        (tpLoopGoIStepAt tblIn tblUpd inSpec updSpec sm)
        t
        gates
        exit0
        exitMax
        cfg
        wf

-- | Multi-step exact simulation of the GoI Execution Formula by decompiled 'draspLoopGoI'.
draspGoISim ::
    forall {m :: Nat}.
    foreach (tblIn :: GoITable) ->
    foreach (tblUpd :: GoITable) ->
    (foreach (l :: Fin GoIAlph) -> foreach (r :: Fin GoIAlph) -> lookupTable2 tblIn l r :~: goiIncomingFn l r) ->
    (foreach (self :: Fin GoIAlph) -> foreach (inc :: Fin GoIAlph) -> lookupTable2 tblUpd self inc :~: goiUpdateFn self inc) ->
    foreach (t :: Nat) ->
    foreach (sm :: SNat m) ->
    foreach (gates :: SSeq (Succ m) GoIGate) ->
    sseqAt gates FZ :~: GExit ->
    sseqAt gates (maxFin sm) :~: GExit ->
    foreach (cfg :: GoIConfig (Succ m)) ->
    GoIWF (Succ m) gates cfg ->
    evalLoopedDRASP t (SS sm) (draspLoopGoI tblIn tblUpd) (encodeGoIConfig (SS sm) gates cfg)
        :~: encodeGoIConfig (SS sm) gates (iterGoI t sm gates cfg)
draspGoISim tblIn tblUpd inSpec updSpec t sm gates exit0 exitMax cfg wf =
    case decompileLoopGoIEq tblIn tblUpd of
        Refl ->
            trans
                ( decompileLoopedSound
                    (SS (SS (SS (SS (SS (SS (SS (SS SZ))))))))
                    t
                    (SS sm)
                    (tpLoopGoI tblIn tblUpd)
                    (encodeGoIConfig (SS sm) gates cfg)
                )
                (tpGoISim tblIn tblUpd inSpec updSpec t sm gates exit0 exitMax cfg wf)

-- | Arrival at any exit port @q@ is an exact fixed point of 'tpLoopGoI'.
tpGoIHaltFixedPoint ::
    forall {m :: Nat}.
    foreach (tblIn :: GoITable) ->
    foreach (tblUpd :: GoITable) ->
    (foreach (l :: Fin GoIAlph) -> foreach (r :: Fin GoIAlph) -> lookupTable2 tblIn l r :~: goiIncomingFn l r) ->
    (foreach (self :: Fin GoIAlph) -> foreach (inc :: Fin GoIAlph) -> lookupTable2 tblUpd self inc :~: goiUpdateFn self inc) ->
    foreach (sm :: SNat m) ->
    foreach (gates :: SSeq (Succ m) GoIGate) ->
    sseqAt gates FZ :~: GExit ->
    sseqAt gates (maxFin sm) :~: GExit ->
    foreach (q :: Fin (Succ m)) ->
    sseqAt gates q :~: GExit ->
    stepLoopedTP (SS sm) (tpLoopGoI tblIn tblUpd) (encodeGoIConfig (SS sm) gates (GoIHalted q))
        :~: encodeGoIConfig (SS sm) gates (GoIHalted q)
tpGoIHaltFixedPoint tblIn tblUpd inSpec updSpec sm gates exit0 exitMax q eqQ =
    goiLoopedStepSim
        sm
        (tpLoopGoI tblIn tblUpd)
        (tpLoopGoIStepAt tblIn tblUpd inSpec updSpec sm)
        gates
        exit0
        exitMax
        (GoIHalted q)
        (WFHalted eqQ)

-- | Adaptive test-time compute stability for 'tpLoopGoI': once halted at @t@, any @extra@ steps preserve the state.
tpGoIHaltExtraStepsStable ::
    forall {m :: Nat}.
    foreach (tblIn :: GoITable) ->
    foreach (tblUpd :: GoITable) ->
    (foreach (l :: Fin GoIAlph) -> foreach (r :: Fin GoIAlph) -> lookupTable2 tblIn l r :~: goiIncomingFn l r) ->
    (foreach (self :: Fin GoIAlph) -> foreach (inc :: Fin GoIAlph) -> lookupTable2 tblUpd self inc :~: goiUpdateFn self inc) ->
    foreach (t :: Nat) ->
    foreach (extra :: Nat) ->
    foreach (sm :: SNat m) ->
    foreach (gates :: SSeq (Succ m) GoIGate) ->
    sseqAt gates FZ :~: GExit ->
    sseqAt gates (maxFin sm) :~: GExit ->
    foreach (cfg :: GoIConfig (Succ m)) ->
    GoIWF (Succ m) gates cfg ->
    foreach (q :: Fin (Succ m)) ->
    sseqAt gates q :~: GExit ->
    iterGoI t sm gates cfg :~: GoIHalted q ->
    evalLoopedTP (plus t extra) (SS sm) (tpLoopGoI tblIn tblUpd) (encodeGoIConfig (SS sm) gates cfg)
        :~: evalLoopedTP t (SS sm) (tpLoopGoI tblIn tblUpd) (encodeGoIConfig (SS sm) gates cfg)
tpGoIHaltExtraStepsStable tblIn tblUpd inSpec updSpec t extra sm gates exit0 exitMax cfg wf q eqQ eqHalt =
    goiLoopedHaltExtraStepsStable
        sm
        (tpLoopGoI tblIn tblUpd)
        (tpLoopGoIStepAt tblIn tblUpd inSpec updSpec sm)
        t
        extra
        gates
        exit0
        exitMax
        cfg
        wf
        q
        eqQ
        eqHalt

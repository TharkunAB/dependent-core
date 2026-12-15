{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Length-indexed total RASP (@DRASP@) and lossless decompilation of discrete
Transformer Programs.

See Note [Length-indexed RASP and selector conventions] and Note [Discrete
Transformer Programs and lossless decompilation].
-}
module Data.Transformer.RASP.Dependent (
    -- * Length singletons, sequence streams, and functional bridge
    SNat (..),
    toSNat (..),
    fromSNat (..),
    SSeq,
    FSeq,
    FSelector,
    sseqHead (..),
    sseqAt (..),
    tabulateSSeq (..),
    sreplicate (..),
    sseqLen (..),
    sseqLenEq,
    sseqExt,
    sseqAtReplicate,
    sseqAtMap,
    sseqAtZipWith,
    sseqAtTabulate,
    tabulateSSeqAt,

    -- * Booleans, bounded index arithmetic, and anti-diagonal mirror
    andBool (..),
    orBool (..),
    notBool (..),
    eqBool (..),
    eqFin (..),
    leFin (..),
    ltFin (..),
    finSucc (..),
    absDiffNat (..),
    ltNat (..),
    maxFin (..),
    revFin (..),
    finToNatMax,
    finToNatWeaken,
    finEqNat,
    eqFinRefl,
    eqFinSound,
    revFinMax,
    revFinWeaken,
    revFinInvol,
    revFinSum,
    antiDiagPred (..),
    antiDiagEqRevFin,

    -- * DRASP primitives
    Selector,
    MaskMode (..),
    CatAggKind (..),
    PosPred (..),
    tokens (..),
    mapFSVec (..),
    indices (..),
    sseqAtIndices,
    smap (..),
    szipWith (..),
    selectRow (..),
    select (..),
    selAt (..),
    tabulateSel (..),
    selAndRow (..),
    selAnd (..),
    selOrRow (..),
    selOr (..),
    selNotRow (..),
    selNot (..),
    selAll (..),
    selNone (..),
    evalPosPred (..),
    selectPosRow (..),
    selectPos (..),
    causalSel (..),
    strictCausalSel (..),
    antiDiagSel (..),
    eqSel (..),
    maskSel (..),

    -- * Row scans, selector_width, and categorical / numeric aggregations
    MaybeVal (..),
    BestMatch (..),
    AvgAcc (..),
    stepCount (..),
    countRow (..),
    selectorWidth (..),
    pickFirst (..),
    aggFirstRow (..),
    pickLastMaybe (..),
    aggLastMaybe (..),
    fromMaybeVal (..),
    aggLastAcc (..),
    chooseCloser (..),
    insertMatch (..),
    stepClosest (..),
    aggClosestAcc (..),
    addIfBool (..),
    aggSumRow (..),
    stepAvg (..),
    aggAvgAcc (..),
    finishClosest (..),
    finishAvg (..),
    aggFirstRows (..),
    aggregateFirst (..),
    aggregateFirstBOS (..),
    aggLastRows (..),
    aggregateNearestLeft (..),
    aggregateNearestLeftBOS (..),
    aggClosestRows (..),
    aggregateClosest (..),
    aggregateClosestBOS (..),
    aggregateCatBOS (..),
    aggSumRows (..),
    aggregateSum (..),
    aggAvgRows (..),
    aggregateAvg (..),
    oneHotRow (..),

    -- * Disentangled residual stream and discrete Transformer Programs
    VarTy (..),
    InitCtx,
    VarIx (..),
    tokVar (..),
    onesVar (..),
    posVar (..),
    ResStream (..),
    TypedSeq (..),
    unTSCat (..),
    unTSNum (..),
    unTSPos (..),
    readCat (..),
    readNum (..),
    readPos (..),
    readTyped (..),
    initStream (..),
    PredTable,
    evalPredTable (..),
    predTableToFn (..),
    eqPredTable (..),
    lePredTable (..),
    constKeyPredTable (..),
    mapPredTable (..),
    evalEqPredTable,
    TStep (..),
    TLayers (..),
    TProgram (..),
    tpDotBoolNat (..),
    tpAttendCatBOS (..),
    tpAttendNumRows (..),
    tpAttendNum (..),
    lookupTable1 (..),
    lookupTable2 (..),
    tpApplyMLP1 (..),
    tpApplyMLP2 (..),
    selectPredTableRow (..),
    selectPredTable (..),
    evalTStep (..),
    evalTLayers (..),
    evalTP (..),
    evalTPCat (..),
    evalTPNum (..),

    -- * First-order DRASP target language and lossless decompiler
    RaspCatPred (..),
    elemFin (..),
    evalRaspCatPred (..),
    mapFS (..),
    consIfTrue (..),
    extractRow (..),
    extractRows (..),
    eqBoolVec (..),
    eqBoolMat (..),
    isEqPredTable (..),
    isEqPredTableEq,
    pickDecompiledPred (..),
    decompilePredTable (..),
    decompilePredEqTable,
    decompilePredSound,
    DRASPStep (..),
    DRASPLayers (..),
    DRASPProg (..),
    decompileStep (..),
    decompileLayers (..),
    decompileTP (..),
    selectRaspPredRow (..),
    selectRaspPred (..),
    raspMapTable1 (..),
    raspZipTable2 (..),
    evalDRASPStep (..),
    evalDRASPLayers (..),
    evalDRASP (..),
    evalDRASPCat (..),
    evalDRASPNum (..),

    -- * Core Theorem 1: Lossless decompilation soundness
    dotOnesEqCountRow,
    decompileStepSound,
    decompileLayersSound,
    decompileTPSound,
    decompileTPSoundCat,
    decompileTPSoundNum,

    -- * Core Theorem 2: Length-polymorphic RASP benchmark proofs
    raspReverse (..),
    raspReversePointwise,
    raspReverseInvol,
    raspCausalWidth (..),
    raspCausalWidthSpec,
    raspStrictCausalWidth (..),
    raspStrictCausalWidthSpec,
    raspHistWith (..),
    raspHistNat (..),
    raspHistFin (..),
    raspHistGeOne,
    raspHistUpperBound,
    raspHistConst,
    raspHistMatch,
    raspHistNatGeOne,
    raspHistNatConst,
    raspHistFinGeOne,
    raspHistFinConst,

    -- * Explicit discrete Transformer Program circuits and end-to-end proofs
    tpReverse (..),
    tpReverseDecompiledEq,
    tpReverseSpec,
    tpReversePointwise,
    tpReverseInvol,
    tpHist (..),
    tpHistDecompiledEq,
    tpHistSpec,
    tpHistGeOne,
    tpHistConst,
    tpCausalWidth (..),
    tpCausalWidthDecompiledEq,
    tpCausalWidthSpec,
    tpPrevShift (..),
    tpPrevShiftSpecZero,
    tpPrevShiftSpecSucc,
    tpPairLookup (..),
) where

import Data.Fin.Dependent (Fin (..), finToNat (..), weakenFin (..))
import Data.Nat.Dependent (LE (..), Nat (..), eqNat (..), plus (..))
import Data.Nat.Dependent.Properties (eqNatPlusL, eqNatRefl, leSuccR)
import Data.Transformer.Number.Dependent (Q (..), Z (..), addQ (..), mulQ (..))
import Data.Type.Equality.Dependent (cong, cong2, sym, trans, (:~:) (Refl))
import Data.Vec.Dependent (Vec (..))
import GHC.List (List)
import Prelude (Bool (..))

{- Note [Length-indexed RASP and selector conventions]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
This module formalizes a length-indexed total subset of RASP (Restricted
Access Sequence Processing Language):

  * Gail Weiss, Yoav Goldberg, and Eran Yahav, "Thinking Like Transformers",
    Proceedings of the 38th International Conference on Machine Learning
    (ICML 2021), PMLR 139, pp. 11080-11090, arXiv:2106.06981 (Sections 2, 3,
    3.1, 5, and Appendix B.1-B.2; Figures 2, 4, 5, 9, 10, and 11).

  * David Lindner, Janos Kramar, Sebastian Farquhar, Matthew Rahtz, Thomas
    McGrath, and Vladimir Mikulik, "Tracr: Compiled Transformers as a
    Laboratory for Interpretability", 37th Conference on Neural Information
    Processing Systems (NeurIPS 2023), arXiv:2301.05062 (Sections 2.2, 3,
    and Appendices B and D.1-D.3).

Every sequence stream has type @SSeq n a = Vec a n@, where @n :: Nat@ is the
sequence length. Every selector has type @Selector n = SSeq n (SSeq n Bool)@,
representing an @n x n@ boolean attention matrix (Weiss et al. 2021, Section
2). The functional views @FSeq n a = Fin n -> a@ and @FSelector n = Fin n ->
Fin n -> Bool@ support direct indexed access via 'sseqAt', 'tabulateSSeq',
'selAt', and 'tabulateSel'. Lemmas 'sseqExt', 'sseqAtTabulate', and
'tabulateSSeqAt' prove the intensional round-trip correspondence without a
function-extensionality axiom.

Row @qPos :: Fin n@ is the output (query) position and column @kPos :: Fin n@
is the attended (key) position. Function @select p keys queries@ sets entry
@(qPos, kPos)@ to @p (keys[kPos]) (queries[qPos])@, matching Weiss et al.
(2021, Section 3, Figure 2).

Aggregation supports categorical hard-attention rules (first match,
nearest-left match, and closest match with BOS or explicit default fallback)
and numeric rules ('selectorWidth', weighted sum 'aggregateSum', and exact
rational average 'aggregateAvg' over 'Q').

Computational length-indexed definitions take the Peano singleton @SNat n@
over ordinary @forall@ and @->@ arrows so GHC certifies their checked source
equations directly and verifies 100% strict totality under both -O0 and -O2.
-}

{- Note [Discrete Transformer Programs and lossless decompilation]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
This module models discrete, disentangled Transformer Programs and proves
lossless decompilation into length-polymorphic DRASP:

  * Dan Friedman, Alexander Wettig, and Danqi Chen, "Learning Transformer
    Programs", 37th Conference on Neural Information Processing Systems
    (NeurIPS 2023), arXiv:2306.01128 (Sections 3.1-3.3, 4.1-4.2, and
    Appendices A.1-A.4 and C.3; Figures 2, 3, 4, 8, and 9).

Disentangled residual stream (Section 3.1; Lindner et al. 2023, Section 3,
Step 5): the residual stream @ResStream k n ctx@ holds a typed sequence of
orthogonal variable slots indexed by @VarIx t ctx@. Every module reads fixed
variables through static @VarIx@ indices (modeling the discrete one-hot read
gates @pi_K, pi_Q, pi_V@) and appends its output to a dedicated fresh slot.
The initial schema @InitCtx@ provides three input slots: categorical tokens
(@Fin k@), frozen numeric @ones@ (constant @1@ at every position, Section 3.3
and Appendix A.2), and length-polymorphic positions (@Fin n@).

Transformer Program modules (Sections 3.2-3.3, Appendices A.1-A.2):

  * Categorical attention heads ('TCatAttnHead' and 'TPosCatAttnHead') build
    the binary attention matrix @S :: Selector n@ from a finite predicate
    matrix @PredTable k = Vec (Vec Bool k) k@ or positional predicate
    @PosPred@, optionally apply a causal mask, and select one output value
    per row using deterministic hard attention ('CatFirst',
    'CatNearestLeft', or 'CatClosest') with BOS fallback to position 0.
  * Numerical attention heads ('TNumAttnHead', 'TWidthAttnHead',
    'TPosNumAttnHead', 'TPosWidthAttnHead') compute the binary score matrix
    @S@ and take each row's inner product with a numerical value stream
    (@sum_j S[i, j] * val[j]@). Width heads take the inner product with the
    frozen @ones@ vector (Appendix A.2, p. 15).
  * Discrete feed-forward layers ('TCatMLP1' and 'TCatMLP2') evaluate finite
    1-ary (@Vec (Fin k) k@) and 2-ary (@Vec (Vec (Fin k) k) k@) lookup tables
    over categorical residual variables (Section 3.3 and Appendix A.2).

Lossless decompiler (Section 3.2 and Appendix A.3): 'decompileTP' converts
every layer into a first-order length-polymorphic 'DRASPProg'. For predicate
matrices, 'decompilePredTable' checks whether @W_predicate@ is the identity
matrix ('isEqPredTable'); if so it emits symbolic 'RPEq', and otherwise it
extracts sparse query-indexed key branch lists ('RPRules'). Width heads
decompile directly to RASP 'selectorWidth' (justified by
'dotOnesEqCountRow').

Theorem 'decompileTPSound' proves propositional equality
@evalDRASP sn (decompileTP sk tp) xs :~: evalTP sn tp xs@ for every alphabet
size @k@, every sequence length @n :: Nat@, every discrete program @tp@, and
every input stream @xs :: SSeq n (Fin k)@.
-}

--------------------------------------------------------------------------------
-- 1. Length singletons, sequence streams, and functional bridge
--------------------------------------------------------------------------------

-- | Peano natural singleton indexing sequence lengths and finite alphabet sizes.
data SNat (n :: Nat) where
    SZ :: SNat Zero
    SS :: SNat n -> SNat (Succ n)

-- | Convert a retained Peano natural into its singleton.
toSNat :: foreach (n :: Nat) -> SNat n
toSNat Zero = SZ
toSNat (Succ n) = SS (toSNat n)

-- | Forget the type index of a Peano singleton.
fromSNat :: forall {n :: Nat}. SNat n -> Nat
fromSNat SZ = Zero
fromSNat (SS n) = Succ (fromSNat n)

-- | A length-indexed sequence stream of @n@ elements of type @a@.
type SSeq (n :: Nat) a = Vec a n

-- | The functional view of a length-@n@ sequence stream.
type FSeq (n :: Nat) a = Fin n -> a

-- | The functional view of a length-@n@ selector matrix.
type FSelector (n :: Nat) = Fin n -> Fin n -> Bool

-- | First element of a non-empty stream (BOS position 0).
sseqHead :: forall {m :: Nat} {a}. SSeq (Succ m) a -> a
sseqHead (VCons x0 _) = x0

-- | Read the element at position @i@ from a sequence stream.
sseqAt :: forall {n :: Nat} {a}. SSeq n a -> Fin n -> a
sseqAt VNil i = case i of {}
sseqAt (VCons x _) FZ = x
sseqAt (VCons _ xs) (FS i) = sseqAt xs i

-- | Tabulate a functional stream @Fin n -> a@ into a length-indexed vector.
tabulateSSeq :: forall {n :: Nat} {a}. SNat n -> FSeq n a -> SSeq n a
tabulateSSeq SZ _ = VNil
tabulateSSeq (SS m) f = smap f (indices (SS m))

-- | Build a constant stream of length @n@.
sreplicate :: forall {n :: Nat} {a}. SNat n -> a -> SSeq n a
sreplicate SZ _ = VNil
sreplicate (SS m) x = VCons x (sreplicate m x)

-- | Compute the Peano length of a stream from its spine.
sseqLen :: forall {n :: Nat} {a}. SSeq n a -> Nat
sseqLen VNil = Zero
sseqLen (VCons _ xs) = Succ (sseqLen xs)

-- | The spine length of a length-@n@ stream equals @n@.
sseqLenEq :: forall {a} {n :: Nat}. foreach (sn :: SNat n) -> foreach (xs :: SSeq n a) -> sseqLen xs :~: n
sseqLenEq SZ VNil = Refl
sseqLenEq (SS m) (VCons _ xs) = cong Succ (sseqLenEq m xs)

-- | Elementwise unary map over a sequence stream (MLP sublayer abstraction).
smap :: forall {n :: Nat} {a} {b}. (a -> b) -> SSeq n a -> SSeq n b
smap _ VNil = VNil
smap f (VCons x xs) = VCons (f x) (smap f xs)

-- | Elementwise binary combination of two sequence streams.
szipWith :: forall {n :: Nat} {a} {b} {c}. (a -> b -> c) -> SSeq n a -> SSeq n b -> SSeq n c
szipWith _ VNil VNil = VNil
szipWith f (VCons x xs) (VCons y ys) = VCons (f x y) (szipWith f xs ys)

-- | Pointwise equality on @Fin n@ implies propositional equality of streams.
sseqExt ::
    forall {a} {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (xs :: SSeq n a) ->
    foreach (ys :: SSeq n a) ->
    (foreach (i :: Fin n) -> sseqAt xs i :~: sseqAt ys i) ->
    xs :~: ys
sseqExt SZ VNil VNil _ = Refl
sseqExt (SS m) (VCons _ xs) (VCons _ ys) pw =
    case pw FZ of
        Refl -> case sseqExt m xs ys (\j -> pw (FS j)) of
            Refl -> Refl

-- | Reading a constant stream at any position yields the replicated value.
sseqAtReplicate ::
    forall {a} {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (x :: a) ->
    foreach (i :: Fin n) ->
    sseqAt (sreplicate sn x) i :~: x
sseqAtReplicate SZ _ i = case i of {}
sseqAtReplicate (SS _) _ FZ = Refl
sseqAtReplicate (SS m) x (FS j) = sseqAtReplicate m x j

-- | Reading a mapped stream at position @i@ applies @f@ to element @i@.
sseqAtMap ::
    forall {a} {b} {n :: Nat}.
    foreach (f :: a -> b) ->
    foreach (xs :: SSeq n a) ->
    foreach (i :: Fin n) ->
    sseqAt (smap f xs) i :~: f (sseqAt xs i)
sseqAtMap _ VNil i = case i of {}
sseqAtMap _ (VCons _ _) FZ = Refl
sseqAtMap f (VCons _ xs) (FS j) = sseqAtMap f xs j

-- | Reading a zipped stream at position @i@ combines the @i@-th elements.
sseqAtZipWith ::
    forall {a} {b} {c} {n :: Nat}.
    foreach (f :: a -> b -> c) ->
    foreach (xs :: SSeq n a) ->
    foreach (ys :: SSeq n b) ->
    foreach (i :: Fin n) ->
    sseqAt (szipWith f xs ys) i :~: f (sseqAt xs i) (sseqAt ys i)
sseqAtZipWith _ VNil VNil i = case i of {}
sseqAtZipWith _ (VCons _ _) (VCons _ _) FZ = Refl
sseqAtZipWith f (VCons _ xs) (VCons _ ys) (FS j) = sseqAtZipWith f xs ys j

-- | Reading a tabulated stream at position @i@ returns @f i@.
sseqAtTabulate ::
    forall {a} {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (i :: Fin n) ->
    foreach (f :: FSeq n a) ->
    sseqAt (tabulateSSeq sn f) i :~: f i
sseqAtTabulate SZ = \i _ -> case i of {}
sseqAtTabulate (SS m) = \i f ->
    trans (sseqAtMap f (indices (SS m)) i) (cong f (sseqAtIndices (SS m) i))

-- | Tabulating the lookup function of a stream reconstructs the stream.
tabulateSSeqAt ::
    forall {a} {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (xs :: SSeq n a) ->
    tabulateSSeq sn (sseqAt xs) :~: xs
tabulateSSeqAt sn xs =
    sseqExt sn (tabulateSSeq sn (sseqAt xs)) xs (\i -> sseqAtTabulate sn i (sseqAt xs))

--------------------------------------------------------------------------------
-- 2. Boolean helpers, bounded index arithmetic, and anti-diagonal mirror
--------------------------------------------------------------------------------

-- | Conjunction by structural clauses.
andBool :: Bool -> Bool -> Bool
andBool True b = b
andBool False _ = False

-- | Disjunction by structural clauses.
orBool :: Bool -> Bool -> Bool
orBool True _ = True
orBool False b = b

-- | Negation by structural clauses.
notBool :: Bool -> Bool
notBool True = False
notBool False = True

-- | Boolean equality by structural clauses.
eqBool :: Bool -> Bool -> Bool
eqBool True True = True
eqBool True False = False
eqBool False True = False
eqBool False False = True

-- | Left projection from a true conjunction.
andBoolL :: foreach (x :: Bool) -> foreach (y :: Bool) -> andBool x y :~: True -> x :~: True
andBoolL True _ _ = Refl
andBoolL False _ eq = case eq of {}

-- | Right projection from a true conjunction.
andBoolR :: foreach (x :: Bool) -> foreach (y :: Bool) -> andBool x y :~: True -> y :~: True
andBoolR True _ eq = eq
andBoolR False _ eq = case eq of {}

-- | Right zero of 'andBool'.
andBoolFalseR :: foreach (b :: Bool) -> andBool b False :~: False
andBoolFalseR True = Refl
andBoolFalseR False = Refl

-- | Reflexivity of 'eqBool'.
eqBoolRefl :: foreach (b :: Bool) -> eqBool b b :~: True
eqBoolRefl True = Refl
eqBoolRefl False = Refl

-- | Soundness of 'eqBool'.
eqBoolSound :: foreach (a :: Bool) -> foreach (b :: Bool) -> eqBool a b :~: True -> a :~: b
eqBoolSound True True _ = Refl
eqBoolSound True False eq = case eq of {}
eqBoolSound False True eq = case eq of {}
eqBoolSound False False _ = Refl

-- | Unmatchable wrapper around 'FS' for mapping over streams.
finSucc :: forall {n :: Nat}. Fin n -> Fin (Succ n)
finSucc i = FS i

-- | Structural equality on @Fin n@.
eqFin :: forall {n :: Nat}. Fin n -> Fin n -> Bool
eqFin FZ FZ = True
eqFin FZ (FS _) = False
eqFin (FS _) FZ = False
eqFin (FS a) (FS b) = eqFin a b

-- | Non-strict order @a <= b@ on @Fin n@.
leFin :: forall {n :: Nat}. Fin n -> Fin n -> Bool
leFin FZ FZ = True
leFin FZ (FS _) = True
leFin (FS _) FZ = False
leFin (FS a) (FS b) = leFin a b

-- | Strict order @a < b@ on @Fin n@.
ltFin :: forall {n :: Nat}. Fin n -> Fin n -> Bool
ltFin FZ FZ = False
ltFin FZ (FS _) = True
ltFin (FS _) FZ = False
ltFin (FS a) (FS b) = ltFin a b

-- | Symmetric absolute difference @|m - n|@ on Peano naturals.
absDiffNat :: Nat -> Nat -> Nat
absDiffNat Zero Zero = Zero
absDiffNat Zero (Succ n) = Succ n
absDiffNat (Succ m) Zero = Succ m
absDiffNat (Succ m) (Succ n) = absDiffNat m n

-- | Strict order @m < n@ on Peano naturals.
ltNat :: Nat -> Nat -> Bool
ltNat Zero Zero = False
ltNat Zero (Succ _) = True
ltNat (Succ _) Zero = False
ltNat (Succ m) (Succ n) = ltNat m n

-- | Largest position @n@ inside @Fin (Succ n)@.
maxFin :: forall {n :: Nat}. SNat n -> Fin (Succ n)
maxFin SZ = FZ
maxFin (SS m) = FS (maxFin m)

-- | Mirror position @i@ inside @Fin n@ to @n - 1 - i@.
revFin :: forall {n :: Nat}. SNat n -> Fin n -> Fin n
revFin SZ i = case i of {}
revFin (SS m) FZ = maxFin m
revFin (SS m) (FS i) = weakenFin (revFin m i)

-- | Numeric value of @maxFin m@ is @m@.
finToNatMax :: forall {m :: Nat}. foreach (sm :: SNat m) -> finToNat (maxFin sm) :~: m
finToNatMax SZ = Refl
finToNatMax (SS k) = cong Succ (finToNatMax k)

-- | Weakening a bounded position preserves its numeric value.
finToNatWeaken :: forall {m :: Nat}. foreach (k :: Fin m) -> finToNat (weakenFin k) :~: finToNat k
finToNatWeaken FZ = Refl
finToNatWeaken (FS r) = cong Succ (finToNatWeaken r)

-- | Bounded equality agrees with natural equality on numeric values.
finEqNat ::
    forall {n :: Nat}.
    foreach (a :: Fin n) ->
    foreach (b :: Fin n) ->
    eqFin a b :~: eqNat (finToNat a) (finToNat b)
finEqNat FZ FZ = Refl
finEqNat FZ (FS _) = Refl
finEqNat (FS _) FZ = Refl
finEqNat (FS a) (FS b) = finEqNat a b

-- | Reflexivity of 'eqFin'.
eqFinRefl :: forall {n :: Nat}. foreach (i :: Fin n) -> eqFin i i :~: True
eqFinRefl FZ = Refl
eqFinRefl (FS j) = eqFinRefl j

-- | Soundness of 'eqFin'.
eqFinSound ::
    forall {n :: Nat}.
    foreach (a :: Fin n) ->
    foreach (b :: Fin n) ->
    eqFin a b :~: True ->
    a :~: b
eqFinSound FZ FZ _ = Refl
eqFinSound FZ (FS _) eq = case eq of {}
eqFinSound (FS _) FZ eq = case eq of {}
eqFinSound (FS a) (FS b) eq = cong FS (eqFinSound a b eq)

-- | Mirroring the largest position yields @FZ@.
revFinMax :: forall {m :: Nat}. foreach (sm :: SNat m) -> revFin (SS sm) (maxFin sm) :~: FZ
revFinMax SZ = Refl
revFinMax (SS k) = cong weakenFin (revFinMax k)

-- | Mirroring a weakened position shifts the mirrored position by 'FS'.
revFinWeaken ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (k :: Fin m) ->
    revFin (SS sm) (weakenFin k) :~: FS (revFin sm k)
revFinWeaken SZ k = case k of {}
revFinWeaken (SS _) FZ = Refl
revFinWeaken (SS p) (FS r) = cong weakenFin (revFinWeaken p r)

-- | Mirroring positions is an involution for every length @n@.
revFinInvol :: forall {n :: Nat}. foreach (sn :: SNat n) -> foreach (i :: Fin n) -> revFin sn (revFin sn i) :~: i
revFinInvol SZ i = case i of {}
revFinInvol (SS m) FZ = revFinMax m
revFinInvol (SS m) (FS j) = trans (revFinWeaken m (revFin m j)) (cong FS (revFinInvol m j))

-- | Position @i@ and its mirror @revFin (SS sm) i@ satisfy @i + revFin i = m@.
revFinSum ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (i :: Fin (Succ m)) ->
    plus (finToNat i) (finToNat (revFin (SS sm) i)) :~: m
revFinSum sm FZ = finToNatMax sm
revFinSum SZ (FS j) = case j of {}
revFinSum (SS p) (FS j) =
    cong
        Succ
        ( case finToNatWeaken (revFin (SS p) j) of
            Refl -> revFinSum p j
        )

-- | Arithmetic anti-diagonal predicate: @q + k == n - 1@ for @n = Succ m@.
antiDiagPred :: forall {n :: Nat}. SNat n -> Fin n -> Fin n -> Bool
antiDiagPred SZ _ _ = False
antiDiagPred (SS m) k q = eqNat (plus (finToNat q) (finToNat k)) (fromSNat m)

-- | Helper: @fromSNat sm@ equals @m@.
fromSNatEq :: forall {m :: Nat}. foreach (sm :: SNat m) -> fromSNat sm :~: m
fromSNatEq SZ = Refl
fromSNatEq (SS k) = cong Succ (fromSNatEq k)

-- | The anti-diagonal equation @i + j = m@ holds iff @j = revFin (SS sm) i@.
antiDiagEqRevFin ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (i :: Fin (Succ m)) ->
    foreach (j :: Fin (Succ m)) ->
    antiDiagPred (SS sm) j i :~: eqFin j (revFin (SS sm) i)
antiDiagEqRevFin sm i j =
    case fromSNatEq sm of
        Refl ->
            case revFinSum sm i of
                Refl ->
                    trans
                        (eqNatPlusL (finToNat i) (finToNat j) (finToNat (revFin (SS sm) i)))
                        (sym (finEqNat j (revFin (SS sm) i)))

--------------------------------------------------------------------------------
-- 3. DRASP primitives: first-order selectors and combinators
--------------------------------------------------------------------------------

-- | A length-@n@ boolean attention matrix indexed by @(queryPos, keyPos)@.
type Selector (n :: Nat) = SSeq n (SSeq n Bool)

-- | Attention masking mode (Friedman et al. 2023, Section 2; Lindner et al. 2023, Appendix D.3).
data MaskMode
    = BiDir
    | Causal

-- | Deterministic hard-attention tie-breaking rule for categorical heads.
data CatAggKind
    = CatFirst
    | CatNearestLeft
    | CatClosest

-- | Length-polymorphic positional predicates over @Fin n@.
data PosPred
    = PosEq
    | PosLe
    | PosLt
    | PosAntiDiag
    | PosPrev

-- | Built-in @tokens@ sequence operator (Weiss et al. 2021, Section 3).
tokens :: forall {n :: Nat} {a}. SSeq n a -> SSeq n a
tokens xs = xs

-- | Lift every bounded index in a vector by one 'FS' step.
mapFSVec :: forall {m :: Nat} {n :: Nat}. Vec (Fin n) m -> Vec (Fin (Succ n)) m
mapFSVec VNil = VNil
mapFSVec (VCons i is) = VCons (FS i) (mapFSVec is)

-- | Reading @mapFSVec xs@ at position @i@ yields @FS (sseqAt xs i)@.
sseqAtMapFSVec ::
    forall {m :: Nat} {n :: Nat}.
    foreach (xs :: Vec (Fin n) m) ->
    foreach (i :: Fin m) ->
    sseqAt (mapFSVec xs) i :~: FS (sseqAt xs i)
sseqAtMapFSVec VNil i = case i of {}
sseqAtMapFSVec (VCons _ _) FZ = Refl
sseqAtMapFSVec (VCons _ xs) (FS j) = sseqAtMapFSVec xs j

-- | Built-in @indices@ sequence operator producing @[0, 1, ..., n - 1]@.
indices :: forall {n :: Nat}. SNat n -> SSeq n (Fin n)
indices SZ = VNil
indices (SS m) = VCons FZ (mapFSVec (indices m))

-- | Reading @indices sn@ at position @i@ returns @i@.
sseqAtIndices :: forall {n :: Nat}. foreach (sn :: SNat n) -> foreach (i :: Fin n) -> sseqAt (indices sn) i :~: i
sseqAtIndices SZ i = case i of {}
sseqAtIndices (SS _) FZ = Refl
sseqAtIndices (SS m) (FS j) =
    trans (sseqAtMapFSVec (indices m) j) (cong FS (sseqAtIndices m j))

-- | Build one selector row by comparing every key against one query value.
selectRow :: forall {n :: Nat} {k} {q}. (k -> q -> Bool) -> SSeq n k -> q -> SSeq n Bool
selectRow _ VNil _ = VNil
selectRow p (VCons k ks) q = VCons (p k q) (selectRow p ks q)

-- | Construct a boolean selector matrix from a key-query predicate, key stream, and query stream.
select ::
    forall {m :: Nat} {n :: Nat} {k} {q}.
    (k -> q -> Bool) ->
    SSeq n k ->
    Vec q m ->
    Vec (SSeq n Bool) m
select _ _ VNil = VNil
select p ks (VCons q qs) = VCons (selectRow p ks q) (select p ks qs)

-- | Read entry @(qPos, kPos)@ of a selector matrix.
selAt :: forall {n :: Nat}. Selector n -> Fin n -> Fin n -> Bool
selAt sel qPos kPos = sseqAt (sseqAt sel qPos) kPos

-- | Tabulate a functional selector @FSelector n@ into a selector matrix.
tabulateSel :: forall {n :: Nat}. SNat n -> FSelector n -> Selector n
tabulateSel sn fsel = tabulateSSeq sn (\i -> tabulateSSeq sn (fsel i))

-- | Reading row @i@ of @select p ks qs@ equals @selectRow p ks (sseqAt qs i)@.
sseqAtSelect ::
    forall {m :: Nat} {n :: Nat} {k} {q}.
    foreach (p :: k -> q -> Bool) ->
    foreach (ks :: SSeq n k) ->
    foreach (qs :: Vec q m) ->
    foreach (i :: Fin m) ->
    sseqAt (select p ks qs) i :~: selectRow p ks (sseqAt qs i)
sseqAtSelect _ _ VNil i = case i of {}
sseqAtSelect _ _ (VCons _ _) FZ = Refl
sseqAtSelect p ks (VCons _ qs) (FS j) = sseqAtSelect p ks qs j

-- | Reading column @j@ of @selectRow p ks q@ yields @p (sseqAt ks j) q@.
sseqAtSelectRow ::
    forall {n :: Nat} {k} {q}.
    foreach (p :: k -> q -> Bool) ->
    foreach (ks :: SSeq n k) ->
    foreach (q :: q) ->
    foreach (j :: Fin n) ->
    sseqAt (selectRow p ks q) j :~: p (sseqAt ks j) q
sseqAtSelectRow _ VNil _ j = case j of {}
sseqAtSelectRow _ (VCons _ _) _ FZ = Refl
sseqAtSelectRow p (VCons _ ks) q (FS j) = sseqAtSelectRow p ks q j

-- | Entry @(i, j)@ of @select p ks qs@ is @p (sseqAt ks j) (sseqAt qs i)@.
selAtSelect ::
    forall {n :: Nat} {k} {q}.
    foreach (p :: k -> q -> Bool) ->
    foreach (ks :: SSeq n k) ->
    foreach (qs :: SSeq n q) ->
    foreach (i :: Fin n) ->
    foreach (j :: Fin n) ->
    selAt (select p ks qs) i j :~: p (sseqAt ks j) (sseqAt qs i)
selAtSelect p ks qs i j =
    trans
        (cong (\row -> sseqAt row j) (sseqAtSelect p ks qs i))
        (sseqAtSelectRow p ks (sseqAt qs i) j)

-- | Pointwise conjunction of two selector rows.
selAndRow :: forall {n :: Nat}. SSeq n Bool -> SSeq n Bool -> SSeq n Bool
selAndRow VNil VNil = VNil
selAndRow (VCons a as) (VCons b bs) = VCons (andBool a b) (selAndRow as bs)

-- | Pointwise conjunction of two selectors (Weiss et al. 2021, Section 3).
selAnd :: forall {m :: Nat} {n :: Nat}. Vec (SSeq n Bool) m -> Vec (SSeq n Bool) m -> Vec (SSeq n Bool) m
selAnd VNil VNil = VNil
selAnd (VCons r1 rs1) (VCons r2 rs2) = VCons (selAndRow r1 r2) (selAnd rs1 rs2)

-- | Pointwise disjunction of two selector rows.
selOrRow :: forall {n :: Nat}. SSeq n Bool -> SSeq n Bool -> SSeq n Bool
selOrRow VNil VNil = VNil
selOrRow (VCons a as) (VCons b bs) = VCons (orBool a b) (selOrRow as bs)

-- | Pointwise disjunction of two selectors.
selOr :: forall {m :: Nat} {n :: Nat}. Vec (SSeq n Bool) m -> Vec (SSeq n Bool) m -> Vec (SSeq n Bool) m
selOr VNil VNil = VNil
selOr (VCons r1 rs1) (VCons r2 rs2) = VCons (selOrRow r1 r2) (selOr rs1 rs2)

-- | Pointwise negation of one selector row.
selNotRow :: forall {n :: Nat}. SSeq n Bool -> SSeq n Bool
selNotRow VNil = VNil
selNotRow (VCons a as) = VCons (notBool a) (selNotRow as)

-- | Pointwise negation of a selector.
selNot :: forall {m :: Nat} {n :: Nat}. Vec (SSeq n Bool) m -> Vec (SSeq n Bool) m
selNot VNil = VNil
selNot (VCons r rs) = VCons (selNotRow r) (selNot rs)

-- | Universal selector selecting every key position for every query position.
selAll :: forall {n :: Nat}. SNat n -> Selector n
selAll SZ = VNil
selAll (SS m) = sreplicate (SS m) (sreplicate (SS m) True)

-- | Empty selector selecting no key position for any query position.
selNone :: forall {n :: Nat}. SNat n -> Selector n
selNone SZ = VNil
selNone (SS m) = sreplicate (SS m) (sreplicate (SS m) False)

-- | Evaluate a positional predicate on @(keyPos, queryPos)@.
evalPosPred :: forall {n :: Nat}. SNat n -> PosPred -> Fin n -> Fin n -> Bool
evalPosPred _ PosEq kPos qPos = eqFin kPos qPos
evalPosPred _ PosLe kPos qPos = leFin kPos qPos
evalPosPred _ PosLt kPos qPos = ltFin kPos qPos
evalPosPred sn PosAntiDiag kPos qPos = antiDiagPred sn kPos qPos
evalPosPred _ PosPrev kPos qPos = eqNat (Succ (finToNat kPos)) (finToNat qPos)

-- | Build one positional selector row by comparing every key against @qPos@.
selectPosRow :: forall {c :: Nat} {n :: Nat}. SNat n -> PosPred -> Vec (Fin n) c -> Fin n -> Vec Bool c
selectPosRow _ _ VNil _ = VNil
selectPosRow sn pPred (VCons k ks) q = VCons (evalPosPred sn pPred k q) (selectPosRow sn pPred ks q)

-- | Build a positional selector from a 'PosPred' and key/query position streams.
selectPos ::
    forall {m :: Nat} {c :: Nat} {n :: Nat}.
    SNat n ->
    PosPred ->
    Vec (Fin n) c ->
    Vec (Fin n) m ->
    Vec (Vec Bool c) m
selectPos _ _ _ VNil = VNil
selectPos sn pPred ks (VCons q qs) = VCons (selectPosRow sn pPred ks q) (selectPos sn pPred ks qs)

-- | Reading row @i@ of @selectPos sn pPred ks qs@ equals @selectPosRow sn pPred ks (sseqAt qs i)@.
sseqAtSelectPos ::
    forall {m :: Nat} {c :: Nat} {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (pPred :: PosPred) ->
    foreach (ks :: Vec (Fin n) c) ->
    foreach (qs :: Vec (Fin n) m) ->
    foreach (i :: Fin m) ->
    sseqAt (selectPos sn pPred ks qs) i :~: selectPosRow sn pPred ks (sseqAt qs i)
sseqAtSelectPos _ _ _ VNil i = case i of {}
sseqAtSelectPos _ _ _ (VCons _ _) FZ = Refl
sseqAtSelectPos sn pPred ks (VCons _ qs) (FS j) = sseqAtSelectPos sn pPred ks qs j

-- | Reading column @j@ of @selectPosRow sn pPred ks q@ yields @evalPosPred sn pPred (sseqAt ks j) q@.
sseqAtSelectPosRow ::
    forall {c :: Nat} {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (pPred :: PosPred) ->
    foreach (ks :: Vec (Fin n) c) ->
    foreach (q :: Fin n) ->
    foreach (j :: Fin c) ->
    sseqAt (selectPosRow sn pPred ks q) j :~: evalPosPred sn pPred (sseqAt ks j) q
sseqAtSelectPosRow _ _ VNil _ j = case j of {}
sseqAtSelectPosRow _ _ (VCons _ _) _ FZ = Refl
sseqAtSelectPosRow sn pPred (VCons _ ks) q (FS j) = sseqAtSelectPosRow sn pPred ks q j

-- | Entry @(i, j)@ of @selectPos sn pPred ks qs@ is @evalPosPred sn pPred (sseqAt ks j) (sseqAt qs i)@.
selAtSelectPos ::
    forall {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (pPred :: PosPred) ->
    foreach (ks :: SSeq n (Fin n)) ->
    foreach (qs :: SSeq n (Fin n)) ->
    foreach (i :: Fin n) ->
    foreach (j :: Fin n) ->
    selAt (selectPos sn pPred ks qs) i j :~: evalPosPred sn pPred (sseqAt ks j) (sseqAt qs i)
selAtSelectPos sn pPred ks qs i j =
    trans
        (cong (\row -> sseqAt row j) (sseqAtSelectPos sn pPred ks qs i))
        (sseqAtSelectPosRow sn pPred ks (sseqAt qs i) j)

-- | Causal selector selecting all keys @j <= i@.
causalSel :: forall {n :: Nat}. SNat n -> Selector n
causalSel SZ = VNil
causalSel (SS m) = selectPos (SS m) PosLe (indices (SS m)) (indices (SS m))

-- | Strict causal selector selecting all keys @j < i@.
strictCausalSel :: forall {n :: Nat}. SNat n -> Selector n
strictCausalSel SZ = VNil
strictCausalSel (SS m) = selectPos (SS m) PosLt (indices (SS m)) (indices (SS m))

-- | Anti-diagonal selector selecting key @j@ where @i + j = n - 1@.
antiDiagSel :: forall {n :: Nat}. SNat n -> Selector n
antiDiagSel SZ = VNil
antiDiagSel (SS m) = selectPos (SS m) PosAntiDiag (indices (SS m)) (indices (SS m))

-- | Equality selector selecting keys equal to the query under @eqA@.
eqSel :: forall {n :: Nat} {a}. (a -> a -> Bool) -> SSeq n a -> Selector n
eqSel eqA xs = select eqA xs xs

-- | Intersect a selector with 'causalSel' when masking is 'Causal'.
maskSel :: forall {n :: Nat}. MaskMode -> SNat n -> Selector n -> Selector n
maskSel BiDir _ s = s
maskSel Causal sn s = selAnd (causalSel sn) s

--------------------------------------------------------------------------------
-- 4. Row scans, selector_width, and categorical / numeric aggregations
--------------------------------------------------------------------------------

-- | Increment an accumulator when a selector entry holds.
stepCount :: Bool -> Nat -> Nat
stepCount True acc = Succ acc
stepCount False acc = acc

-- | Count how many entries in a boolean row are 'True'.
countRow :: forall {n :: Nat}. SSeq n Bool -> Nat
countRow VNil = Zero
countRow (VCons b bs) = stepCount b (countRow bs)

-- | RASP @selector_width@ counting selected keys per row (Weiss et al. 2021, Section 3).
selectorWidth :: forall {m :: Nat} {n :: Nat}. Vec (SSeq n Bool) m -> Vec Nat m
selectorWidth VNil = VNil
selectorWidth (VCons row rows) = VCons (countRow row) (selectorWidth rows)

-- | Reading @selectorWidth sel@ at position @i@ equals @countRow (sseqAt sel i)@.
sseqAtSelectorWidth ::
    forall {m :: Nat} {n :: Nat}.
    foreach (sel :: Vec (SSeq n Bool) m) ->
    foreach (i :: Fin m) ->
    sseqAt (selectorWidth sel) i :~: countRow (sseqAt sel i)
sseqAtSelectorWidth VNil i = case i of {}
sseqAtSelectorWidth (VCons _ _) FZ = Refl
sseqAtSelectorWidth (VCons _ rows) (FS j) = sseqAtSelectorWidth rows j

-- | Choose the current value if selected, otherwise continue scanning.
pickFirst :: forall {a}. Bool -> a -> a -> a
pickFirst True x _ = x
pickFirst False _ rest = rest

-- | Scan a selector row left-to-right for the first selected value, else return @def@.
aggFirstRow :: forall {n :: Nat} {a}. SSeq n Bool -> SSeq n a -> a -> a
aggFirstRow VNil VNil def = def
aggFirstRow (VCons b bs) (VCons v vs) def = pickFirst b v (aggFirstRow bs vs def)

-- | Optional selected value for structurally recursive rightmost row scans.
data MaybeVal a
    = NoVal
    | HasVal a

-- | Keep a later selected value, otherwise select the current value when enabled.
pickLastMaybe :: forall {a}. Bool -> a -> MaybeVal a -> MaybeVal a
pickLastMaybe _ _ (HasVal v) = HasVal v
pickLastMaybe True v NoVal = HasVal v
pickLastMaybe False _ NoVal = NoVal

-- | Scan a selector row structurally for the rightmost selected value.
aggLastMaybe :: forall {n :: Nat} {a}. SSeq n Bool -> SSeq n a -> MaybeVal a
aggLastMaybe VNil VNil = NoVal
aggLastMaybe (VCons b bs) (VCons v vs) = pickLastMaybe b v (aggLastMaybe bs vs)

-- | Extract a selected value from 'MaybeVal', falling back to @def@.
fromMaybeVal :: forall {a}. a -> MaybeVal a -> a
fromMaybeVal def NoVal = def
fromMaybeVal _ (HasVal v) = v

-- | Scan a selector row keeping the last selected value, falling back to @def@.
aggLastAcc :: forall {n :: Nat} {a}. SSeq n Bool -> SSeq n a -> a -> a
aggLastAcc row vs def = fromMaybeVal def (aggLastMaybe row vs)

-- | Closest-match scan accumulator recording distance @|q - j|@ and value.
data BestMatch a
    = NoMatch
    | HasMatch Nat a

-- | Choose the strictly closer candidate, breaking ties toward the earlier position.
chooseCloser :: forall {a}. Bool -> Nat -> a -> Nat -> a -> BestMatch a
chooseCloser True d v _ _ = HasMatch d v
chooseCloser False _ _ dBest vBest = HasMatch dBest vBest

-- | Update a 'BestMatch' accumulator with a new candidate distance and value.
insertMatch :: forall {a}. Nat -> a -> BestMatch a -> BestMatch a
insertMatch d v NoMatch = HasMatch d v
insertMatch d v (HasMatch dBest vBest) = chooseCloser (ltNat d dBest) d v dBest vBest

-- | Conditionally update a 'BestMatch' accumulator when a key is selected.
stepClosest :: forall {a}. Bool -> Nat -> Nat -> a -> BestMatch a -> BestMatch a
stepClosest False _ _ _ best = best
stepClosest True qNat kNat v best = insertMatch (absDiffNat qNat kNat) v best

-- | Scan a selector row for the selected key minimizing @|qNat - kNat|@.
aggClosestAcc ::
    forall {n :: Nat} {a}.
    Nat ->
    Nat ->
    SSeq n Bool ->
    SSeq n a ->
    BestMatch a ->
    BestMatch a
aggClosestAcc _ _ VNil VNil best = best
aggClosestAcc qNat kNat (VCons b bs) (VCons v vs) best =
    aggClosestAcc qNat (Succ kNat) bs vs (stepClosest b qNat kNat v best)

-- | Extract the winning value from 'BestMatch', falling back to @def@.
finishClosest :: forall {a}. a -> BestMatch a -> a
finishClosest def NoMatch = def
finishClosest _ (HasMatch _ v) = v

-- | Add @v@ to an accumulator when selected.
addIfBool :: Bool -> Nat -> Nat -> Nat
addIfBool True v acc = plus v acc
addIfBool False _ acc = acc

-- | Sum the values at all selected positions in a row (Friedman et al. 2023, Section 3.3).
aggSumRow :: forall {n :: Nat}. SSeq n Bool -> SSeq n Nat -> Nat
aggSumRow VNil VNil = Zero
aggSumRow (VCons b bs) (VCons v vs) = addIfBool b v (aggSumRow bs vs)

-- | Accumulator for exact rational averaging: sum and count minus one.
data AvgAcc
    = NoAvg
    | HasAvg Q Nat

-- | Update an exact rational average accumulator when selected.
stepAvg :: Bool -> Q -> AvgAcc -> AvgAcc
stepAvg False _ acc = acc
stepAvg True v NoAvg = HasAvg v Zero
stepAvg True v (HasAvg s c) = HasAvg (addQ s v) (Succ c)

-- | Scan a selector row accumulating exact rational sum and count of selected values.
aggAvgAcc :: forall {n :: Nat}. SSeq n Bool -> SSeq n Q -> AvgAcc -> AvgAcc
aggAvgAcc VNil VNil acc = acc
aggAvgAcc (VCons b bs) (VCons v vs) acc = aggAvgAcc bs vs (stepAvg b v acc)

-- | Divide the rational sum by the selection count, or return @def@ if empty.
finishAvg :: Q -> AvgAcc -> Q
finishAvg def NoAvg = def
finishAvg _ (HasAvg s c) = mulQ s (MkQ (MkZ (Succ Zero) Zero) c)

-- | Apply 'aggFirstRow' to every row of a selector matrix.
aggFirstRows :: forall {m :: Nat} {n :: Nat} {a}. Vec (SSeq n Bool) m -> SSeq n a -> a -> Vec a m
aggFirstRows VNil _ _ = VNil
aggFirstRows (VCons row rows) vs def = VCons (aggFirstRow row vs def) (aggFirstRows rows vs def)

-- | Leftmost categorical aggregation with an explicit default value.
aggregateFirst :: forall {n :: Nat} {a}. Selector n -> SSeq n a -> a -> SSeq n a
aggregateFirst sel vs def = aggFirstRows sel vs def

-- | Leftmost categorical aggregation defaulting to position 0 (BOS) on empty rows.
aggregateFirstBOS :: forall {n :: Nat} {a}. Selector n -> SSeq n a -> SSeq n a
aggregateFirstBOS VNil VNil = VNil
aggregateFirstBOS sel (VCons x0 xs) = aggFirstRows sel (VCons x0 xs) x0

-- | Apply rightmost selection to every row of a selector matrix.
aggLastRows :: forall {m :: Nat} {n :: Nat} {a}. Vec (SSeq n Bool) m -> SSeq n a -> a -> Vec a m
aggLastRows VNil _ _ = VNil
aggLastRows (VCons row rows) vs def = VCons (fromMaybeVal def (aggLastMaybe row vs)) (aggLastRows rows vs def)

-- | Nearest-left (@j <= i@) categorical aggregation with an explicit default value.
aggregateNearestLeft :: forall {n :: Nat} {a}. SNat n -> Selector n -> SSeq n a -> a -> SSeq n a
aggregateNearestLeft sn sel vs def = aggLastRows (selAnd (causalSel sn) sel) vs def

-- | Nearest-left (@j <= i@) categorical aggregation with BOS fallback to position 0.
aggregateNearestLeftBOS :: forall {n :: Nat} {a}. SNat n -> Selector n -> SSeq n a -> SSeq n a
aggregateNearestLeftBOS SZ VNil VNil = VNil
aggregateNearestLeftBOS (SS m) sel (VCons x0 xs) =
    aggLastRows (selAnd (causalSel (SS m)) sel) (VCons x0 xs) x0

-- | Apply 'aggClosestAcc' to every row starting from query index @qNat@.
aggClosestRows :: forall {m :: Nat} {n :: Nat} {a}. Nat -> Vec (SSeq n Bool) m -> SSeq n a -> a -> Vec a m
aggClosestRows _ VNil _ _ = VNil
aggClosestRows qNat (VCons row rows) vs def =
    VCons (finishClosest def (aggClosestAcc qNat Zero row vs NoMatch)) (aggClosestRows (Succ qNat) rows vs def)

-- | Closest-match categorical aggregation (@select_closest@) with explicit default.
aggregateClosest :: forall {n :: Nat} {a}. Selector n -> SSeq n a -> a -> SSeq n a
aggregateClosest sel vs def = aggClosestRows Zero sel vs def

-- | Closest-match categorical aggregation with BOS fallback to position 0.
aggregateClosestBOS :: forall {n :: Nat} {a}. Selector n -> SSeq n a -> SSeq n a
aggregateClosestBOS VNil VNil = VNil
aggregateClosestBOS sel (VCons x0 xs) = aggClosestRows Zero sel (VCons x0 xs) x0

-- | Dispatch BOS-default categorical aggregation by 'CatAggKind'.
aggregateCatBOS :: forall {n :: Nat} {a}. CatAggKind -> SNat n -> Selector n -> SSeq n a -> SSeq n a
aggregateCatBOS CatFirst _ sel vs = aggregateFirstBOS sel vs
aggregateCatBOS CatNearestLeft sn sel vs = aggregateNearestLeftBOS sn sel vs
aggregateCatBOS CatClosest _ sel vs = aggregateClosestBOS sel vs

-- | Apply 'aggSumRow' to every row of a selector matrix.
aggSumRows :: forall {m :: Nat} {n :: Nat}. Vec (SSeq n Bool) m -> SSeq n Nat -> Vec Nat m
aggSumRows VNil _ = VNil
aggSumRows (VCons row rows) vs = VCons (aggSumRow row vs) (aggSumRows rows vs)

-- | Numeric weighted-sum aggregation over a selector and natural stream.
aggregateSum :: forall {n :: Nat}. Selector n -> SSeq n Nat -> SSeq n Nat
aggregateSum sel vs = aggSumRows sel vs

-- | Apply 'aggAvgAcc' to every row of a selector matrix.
aggAvgRows :: forall {m :: Nat} {n :: Nat}. Vec (SSeq n Bool) m -> SSeq n Q -> Q -> Vec Q m
aggAvgRows VNil _ _ = VNil
aggAvgRows (VCons row rows) vs def = VCons (finishAvg def (aggAvgAcc row vs NoAvg)) (aggAvgRows rows vs def)

-- | Exact rational average aggregation over a selector and rational stream.
aggregateAvg :: forall {n :: Nat}. Selector n -> SSeq n Q -> Q -> SSeq n Q
aggregateAvg sel vs def = aggAvgRows sel vs def

--------------------------------------------------------------------------------
-- 5. Structural lemmas on rows, counts, and one-hot selection
--------------------------------------------------------------------------------

-- | One-hot boolean row with 'True' at position @k@ and 'False' elsewhere.
oneHotRow :: forall {n :: Nat}. SNat n -> Fin n -> SSeq n Bool
oneHotRow SZ i = case i of {}
oneHotRow (SS m) FZ = VCons True (sreplicate m False)
oneHotRow (SS m) (FS j) = VCons False (oneHotRow m j)

-- | Reading @oneHotRow sn k@ at position @j@ equals @eqFin j k@.
sseqAtOneHotRow ::
    forall {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (k :: Fin n) ->
    foreach (j :: Fin n) ->
    sseqAt (oneHotRow sn k) j :~: eqFin j k
sseqAtOneHotRow SZ k _ = case k of {}
sseqAtOneHotRow (SS _) FZ FZ = Refl
sseqAtOneHotRow (SS m) FZ (FS j) = sseqAtReplicate m False j
sseqAtOneHotRow (SS _) (FS _) FZ = Refl
sseqAtOneHotRow (SS m) (FS k') (FS j') = sseqAtOneHotRow m k' j'

-- | First-match aggregation over a one-hot row selects @xs[k]@.
aggFirstOneHot ::
    forall {a} {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (k :: Fin n) ->
    foreach (xs :: SSeq n a) ->
    foreach (def :: a) ->
    aggFirstRow (oneHotRow sn k) xs def :~: sseqAt xs k
aggFirstOneHot SZ k VNil _ = case k of {}
aggFirstOneHot (SS _) FZ (VCons _ _) _ = Refl
aggFirstOneHot (SS m) (FS k') (VCons _ xs) def = aggFirstOneHot m k' xs def

-- | Rightmost scan over an all-false row yields 'NoVal'.
aggLastMaybeReplicateFalse ::
    forall {a} {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (xs :: SSeq n a) ->
    aggLastMaybe (sreplicate sn False) xs :~: NoVal
aggLastMaybeReplicateFalse SZ VNil = Refl
aggLastMaybeReplicateFalse (SS m) (VCons _ xs) =
    case aggLastMaybeReplicateFalse m xs of
        Refl -> Refl

-- | Last-match aggregation over an all-false row preserves @def@.
aggLastReplicateFalse ::
    forall {a} {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (xs :: SSeq n a) ->
    foreach (def :: a) ->
    fromMaybeVal def (aggLastMaybe (sreplicate sn False) xs) :~: def
aggLastReplicateFalse sn xs def = cong (fromMaybeVal def) (aggLastMaybeReplicateFalse sn xs)

-- | Rightmost scan over a one-hot row selects @HasVal (sseqAt xs k)@.
aggLastMaybeOneHot ::
    forall {a} {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (k :: Fin n) ->
    foreach (xs :: SSeq n a) ->
    aggLastMaybe (oneHotRow sn k) xs :~: HasVal (sseqAt xs k)
aggLastMaybeOneHot SZ k VNil = case k of {}
aggLastMaybeOneHot (SS m) FZ (VCons _ xs) =
    case aggLastMaybeReplicateFalse m xs of
        Refl -> Refl
aggLastMaybeOneHot (SS m) (FS k') (VCons _ xs) =
    case aggLastMaybeOneHot m k' xs of
        Refl -> Refl

-- | Last-match aggregation over a one-hot row selects @xs[k]@.
aggLastOneHot ::
    forall {a} {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (k :: Fin n) ->
    foreach (xs :: SSeq n a) ->
    foreach (def :: a) ->
    fromMaybeVal def (aggLastMaybe (oneHotRow sn k) xs) :~: sseqAt xs k
aggLastOneHot sn k xs def = cong (fromMaybeVal def) (aggLastMaybeOneHot sn k xs)

-- | Non-empty 'aggregateFirstBOS' expands to 'aggFirstRows' with BOS default @sseqHead xs@.
aggregateFirstBOSNonEmpty ::
    forall {a} {m :: Nat}.
    foreach (sel :: Selector (Succ m)) ->
    foreach (xs :: SSeq (Succ m) a) ->
    aggregateFirstBOS sel xs :~: aggFirstRows sel xs (sseqHead xs)
aggregateFirstBOSNonEmpty (VCons _ _) (VCons _ _) = Refl

-- | Non-empty 'aggregateNearestLeftBOS' expands to 'aggLastRows' with BOS default @sseqHead xs@.
aggregateNearestLeftBOSNonEmpty ::
    forall {a} {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (sel :: Selector (Succ m)) ->
    foreach (xs :: SSeq (Succ m) a) ->
    aggregateNearestLeftBOS (SS sm) sel xs :~: aggLastRows (selAnd (causalSel (SS sm)) sel) xs (sseqHead xs)
aggregateNearestLeftBOSNonEmpty _ _ (VCons _ _) = Refl

-- | Reading @aggFirstRows rows vs def@ at @i@ gives @aggFirstRow (sseqAt rows i) vs def@.
sseqAtAggFirstRows ::
    forall {a} {m :: Nat} {n :: Nat}.
    foreach (rows :: Vec (SSeq n Bool) m) ->
    foreach (vs :: SSeq n a) ->
    foreach (def :: a) ->
    foreach (i :: Fin m) ->
    sseqAt (aggFirstRows rows vs def) i :~: aggFirstRow (sseqAt rows i) vs def
sseqAtAggFirstRows VNil _ _ i = case i of {}
sseqAtAggFirstRows (VCons _ _) _ _ FZ = Refl
sseqAtAggFirstRows (VCons _ rows) vs def (FS j) = sseqAtAggFirstRows rows vs def j

-- | Reading @aggLastRows rows vs def@ at @i@ gives @fromMaybeVal def (aggLastMaybe (sseqAt rows i) vs)@.
sseqAtAggLastRows ::
    forall {a} {m :: Nat} {n :: Nat}.
    foreach (rows :: Vec (SSeq n Bool) m) ->
    foreach (vs :: SSeq n a) ->
    foreach (def :: a) ->
    foreach (i :: Fin m) ->
    sseqAt (aggLastRows rows vs def) i :~: fromMaybeVal def (aggLastMaybe (sseqAt rows i) vs)
sseqAtAggLastRows VNil _ _ i = case i of {}
sseqAtAggLastRows (VCons _ _) _ _ FZ = Refl
sseqAtAggLastRows (VCons _ rows) vs def (FS j) = sseqAtAggLastRows rows vs def j

-- | Reading row @i@ of @selAnd s1 s2@ equals @selAndRow (sseqAt s1 i) (sseqAt s2 i)@.
sseqAtSelAnd ::
    forall {m :: Nat} {n :: Nat}.
    foreach (s1 :: Vec (SSeq n Bool) m) ->
    foreach (s2 :: Vec (SSeq n Bool) m) ->
    foreach (i :: Fin m) ->
    sseqAt (selAnd s1 s2) i :~: selAndRow (sseqAt s1 i) (sseqAt s2 i)
sseqAtSelAnd VNil VNil i = case i of {}
sseqAtSelAnd (VCons _ _) (VCons _ _) FZ = Refl
sseqAtSelAnd (VCons _ rs1) (VCons _ rs2) (FS j) = sseqAtSelAnd rs1 rs2 j

-- | Reading entry @j@ of @selAndRow r1 r2@ equals @andBool (sseqAt r1 j) (sseqAt r2 j)@.
sseqAtSelAndRow ::
    forall {n :: Nat}.
    foreach (r1 :: SSeq n Bool) ->
    foreach (r2 :: SSeq n Bool) ->
    foreach (j :: Fin n) ->
    sseqAt (selAndRow r1 r2) j :~: andBool (sseqAt r1 j) (sseqAt r2 j)
sseqAtSelAndRow VNil VNil j = case j of {}
sseqAtSelAndRow (VCons _ _) (VCons _ _) FZ = Refl
sseqAtSelAndRow (VCons _ as) (VCons _ bs) (FS j) = sseqAtSelAndRow as bs j

-- | Count of an all-false row is 'Zero'.
countReplicateFalse :: forall {n :: Nat}. foreach (sn :: SNat n) -> countRow (sreplicate sn False) :~: Zero
countReplicateFalse SZ = Refl
countReplicateFalse (SS m) = countReplicateFalse m

-- | Count of an all-true row is @n@.
countReplicateTrue :: forall {n :: Nat}. foreach (sn :: SNat n) -> countRow (sreplicate sn True) :~: n
countReplicateTrue SZ = Refl
countReplicateTrue (SS m) = cong Succ (countReplicateTrue m)

-- | Stepping a count preserves a lower bound of 1.
stepCountGeOne :: foreach (b :: Bool) -> foreach (c :: Nat) -> LE (Succ Zero) c -> LE (Succ Zero) (stepCount b c)
stepCountGeOne True _ _ = LESucc LEZero
stepCountGeOne False _ ev = ev

-- | If position @k@ of @row@ is 'True', then @countRow row >= 1@.
countRowGeOne ::
    forall {n :: Nat}.
    foreach (row :: SSeq n Bool) ->
    foreach (k :: Fin n) ->
    sseqAt row k :~: True ->
    LE (Succ Zero) (countRow row)
countRowGeOne VNil k _ = case k of {}
countRowGeOne (VCons True _) FZ _ = LESucc LEZero
countRowGeOne (VCons False _) FZ eq = case eq of {}
countRowGeOne (VCons b bs) (FS j) eq = stepCountGeOne b (countRow bs) (countRowGeOne bs j eq)

-- | Stepping a count preserves @c <= m@ into @stepCount b c <= Succ m@.
stepCountLeSucc ::
    forall {m :: Nat}.
    foreach (b :: Bool) ->
    foreach (c :: Nat) ->
    LE c m ->
    LE (stepCount b c) (Succ m)
stepCountLeSucc True _ ev = LESucc ev
stepCountLeSucc False _ ev = leSuccR ev

-- | Row count never exceeds the sequence length @n@.
countRowLeLen :: forall {n :: Nat}. foreach (sn :: SNat n) -> foreach (row :: SSeq n Bool) -> LE (countRow row) n
countRowLeLen SZ VNil = LEZero
countRowLeLen (SS m) (VCons b bs) = stepCountLeSucc b (countRow bs) (countRowLeLen m bs)

--------------------------------------------------------------------------------
-- 6. Disentangled residual stream and discrete Transformer Programs
--------------------------------------------------------------------------------

-- | Variable sorts in a disentangled residual stream (Friedman et al. 2023, Sections 3.1-3.3).
data VarTy
    = VCat
    | VNum
    | VPos

-- | Initial residual-stream schema: @tokens@ ('VCat'), @ones@ ('VNum'), and @positions@ ('VPos').
type InitCtx = VCat : VNum : VPos : []

-- | Static one-hot read-gate index into the residual stream schema @ctx@.
data VarIx (t :: VarTy) (ctx :: List VarTy) where
    VHere :: forall {t :: VarTy} {ctx :: List VarTy}. VarIx t (t : ctx)
    VThere :: forall {t :: VarTy} {u :: VarTy} {ctx :: List VarTy}. VarIx t ctx -> VarIx t (u : ctx)

-- | Input slot for the categorical @tokens@ stream.
tokVar :: VarIx VCat InitCtx
tokVar = VHere

-- | Input slot for the frozen numerical @ones@ stream.
onesVar :: VarIx VNum InitCtx
onesVar = VThere VHere

-- | Input slot for the length-polymorphic @positions@ stream.
posVar :: VarIx VPos InitCtx
posVar = VThere (VThere VHere)

-- | Orthogonal disentangled residual stream for alphabet size @k@ and sequence length @n@.
data ResStream (k :: Nat) (n :: Nat) (ctx :: List VarTy) where
    ResNil :: ResStream k n []
    ResCat :: SSeq n (Fin k) -> ResStream k n ctx -> ResStream k n (VCat : ctx)
    ResNum :: SSeq n Nat -> ResStream k n ctx -> ResStream k n (VNum : ctx)
    ResPos :: SSeq n (Fin n) -> ResStream k n ctx -> ResStream k n (VPos : ctx)

-- | Output stream tagged by its residual-stream variable sort.
data TypedSeq (k :: Nat) (n :: Nat) (t :: VarTy) where
    TSCat :: SSeq n (Fin k) -> TypedSeq k n VCat
    TSNum :: SSeq n Nat -> TypedSeq k n VNum
    TSPos :: SSeq n (Fin n) -> TypedSeq k n VPos

-- | Unwrap a categorical output stream.
unTSCat :: forall {k :: Nat} {n :: Nat}. TypedSeq k n VCat -> SSeq n (Fin k)
unTSCat (TSCat xs) = xs

-- | Unwrap a numerical output stream.
unTSNum :: forall {k :: Nat} {n :: Nat}. TypedSeq k n VNum -> SSeq n Nat
unTSNum (TSNum xs) = xs

-- | Unwrap a positional output stream.
unTSPos :: forall {k :: Nat} {n :: Nat}. TypedSeq k n VPos -> SSeq n (Fin n)
unTSPos (TSPos xs) = xs

-- | Read a categorical variable from the residual stream.
readCat :: forall {k :: Nat} {n :: Nat} {ctx :: List VarTy}. VarIx VCat ctx -> ResStream k n ctx -> SSeq n (Fin k)
readCat VHere (ResCat s _) = s
readCat (VThere i) (ResCat _ rest) = readCat i rest
readCat (VThere i) (ResNum _ rest) = readCat i rest
readCat (VThere i) (ResPos _ rest) = readCat i rest

-- | Read a numerical variable from the residual stream.
readNum :: forall {k :: Nat} {n :: Nat} {ctx :: List VarTy}. VarIx VNum ctx -> ResStream k n ctx -> SSeq n Nat
readNum VHere (ResNum s _) = s
readNum (VThere i) (ResCat _ rest) = readNum i rest
readNum (VThere i) (ResNum _ rest) = readNum i rest
readNum (VThere i) (ResPos _ rest) = readNum i rest

-- | Read a positional variable from the residual stream.
readPos :: forall {k :: Nat} {n :: Nat} {ctx :: List VarTy}. VarIx VPos ctx -> ResStream k n ctx -> SSeq n (Fin n)
readPos VHere (ResPos s _) = s
readPos (VThere i) (ResCat _ rest) = readPos i rest
readPos (VThere i) (ResNum _ rest) = readPos i rest
readPos (VThere i) (ResPos _ rest) = readPos i rest

-- | Read any typed variable from the residual stream.
readTyped ::
    forall {k :: Nat} {n :: Nat} {t :: VarTy} {ctx :: List VarTy}.
    VarIx t ctx ->
    ResStream k n ctx ->
    TypedSeq k n t
readTyped VHere (ResCat s _) = TSCat s
readTyped VHere (ResNum s _) = TSNum s
readTyped VHere (ResPos s _) = TSPos s
readTyped (VThere i) (ResCat _ rest) = readTyped i rest
readTyped (VThere i) (ResNum _ rest) = readTyped i rest
readTyped (VThere i) (ResPos _ rest) = readTyped i rest

-- | Initialize the layer-0 residual stream with @tokens@, @ones@, and @positions@.
initStream :: forall {k :: Nat} {n :: Nat}. SNat n -> SSeq n (Fin k) -> ResStream k n InitCtx
initStream sn xs = ResCat xs (ResNum (sreplicate sn (Succ Zero)) (ResPos (indices sn) ResNil))

-- | Binary predicate matrix @W_predicate in {0, 1}^{k x k}@ indexed by @(queryVal, keyVal)@.
type PredTable (k :: Nat) = Vec (Vec Bool k) k

-- | Look up entry @(qVal, kVal)@ in a binary predicate matrix.
evalPredTable :: forall {k :: Nat}. PredTable k -> Fin k -> Fin k -> Bool
evalPredTable tbl qVal kVal = sseqAt (sseqAt tbl qVal) kVal

-- | Key-first predicate view of a 'PredTable' for 'select'.
predTableToFn :: forall {k :: Nat}. PredTable k -> Fin k -> Fin k -> Bool
predTableToFn tbl kVal qVal = evalPredTable tbl qVal kVal

-- | Identity binary predicate matrix @W_predicate = I_k@ (matching @key == query@).
eqPredTable :: forall {k :: Nat}. SNat k -> PredTable k
eqPredTable SZ = VNil
eqPredTable (SS m) = selectPos (SS m) PosEq (indices (SS m)) (indices (SS m))

-- | Lower-triangular binary predicate matrix matching @key <= query@.
lePredTable :: forall {k :: Nat}. SNat k -> PredTable k
lePredTable SZ = VNil
lePredTable (SS m) = selectPos (SS m) PosLe (indices (SS m)) (indices (SS m))

-- | Constant-key binary predicate matrix matching @key == target@ for every query.
constKeyPredTable :: forall {k :: Nat}. SNat k -> Fin k -> PredTable k
constKeyPredTable sk target = sreplicate sk (oneHotRow sk target)

-- | Binary predicate matrix with a single @True@ at @(q, f q)@ in each row.
mapPredTable :: forall {k :: Nat}. SNat k -> (Fin k -> Fin k) -> PredTable k
mapPredTable sk f = smap (oneHotRow sk) (smap f (indices sk))

-- | Evaluating the identity predicate table equals 'eqFin'.
evalEqPredTable ::
    forall {k :: Nat}.
    foreach (sk :: SNat k) ->
    foreach (q :: Fin k) ->
    foreach (key :: Fin k) ->
    evalPredTable (eqPredTable sk) q key :~: eqFin key q
evalEqPredTable SZ = \q _ -> case q of {}
evalEqPredTable (SS m) = \q key ->
    trans
        (selAtSelectPos (SS m) PosEq (indices (SS m)) (indices (SS m)) q key)
        (cong2 eqFin (sseqAtIndices (SS m) key) (sseqAtIndices (SS m) q))

-- | One discrete Transformer Program module writing a fresh orthogonal slot of sort @out@.
data TStep (k :: Nat) (ctx :: List VarTy) (out :: VarTy) where
    -- | Categorical attention head over categorical key, query, and value slots.
    TCatAttnHead ::
        VarIx VCat ctx ->
        VarIx VCat ctx ->
        VarIx VCat ctx ->
        PredTable k ->
        MaskMode ->
        CatAggKind ->
        TStep k ctx VCat
    -- | Categorical attention head over positional key and query slots.
    TPosCatAttnHead ::
        VarIx VPos ctx ->
        VarIx VPos ctx ->
        VarIx VCat ctx ->
        PosPred ->
        MaskMode ->
        CatAggKind ->
        TStep k ctx VCat
    -- | Numerical weighted-sum attention head over categorical key/query and numerical value.
    TNumAttnHead ::
        VarIx VCat ctx ->
        VarIx VCat ctx ->
        VarIx VNum ctx ->
        PredTable k ->
        MaskMode ->
        TStep k ctx VNum
    -- | Numerical width head taking the inner product of categorical scores with frozen @ones@.
    TWidthAttnHead ::
        VarIx VCat ctx ->
        VarIx VCat ctx ->
        PredTable k ->
        MaskMode ->
        TStep k ctx VNum
    -- | Numerical weighted-sum attention head over positional key/query and numerical value.
    TPosNumAttnHead ::
        VarIx VPos ctx ->
        VarIx VPos ctx ->
        VarIx VNum ctx ->
        PosPred ->
        MaskMode ->
        TStep k ctx VNum
    -- | Numerical width head taking the inner product of positional scores with frozen @ones@.
    TPosWidthAttnHead ::
        VarIx VPos ctx ->
        VarIx VPos ctx ->
        PosPred ->
        MaskMode ->
        TStep k ctx VNum
    -- | Pointwise 1-input discrete MLP lookup table over a categorical slot.
    TCatMLP1 ::
        VarIx VCat ctx ->
        Vec (Fin k) k ->
        TStep k ctx VCat
    -- | Pointwise 2-input discrete MLP lookup table over two categorical slots.
    TCatMLP2 ::
        VarIx VCat ctx ->
        VarIx VCat ctx ->
        Vec (Vec (Fin k) k) k ->
        TStep k ctx VCat

-- | Snoc-ordered stack of discrete Transformer Program layers building schema @ctx@.
data TLayers (k :: Nat) (ctx :: List VarTy) where
    TLNil :: TLayers k InitCtx
    TLSnoc :: TLayers k ctx -> TStep k ctx t -> TLayers k (t : ctx)

-- | Complete discrete Transformer Program: layer stack building schema @ctx@ plus readout slot.
data TProgram (k :: Nat) (ctx :: List VarTy) (outTy :: VarTy) where
    MkTProgram :: TLayers k ctx -> VarIx outTy ctx -> TProgram k ctx outTy

--------------------------------------------------------------------------------
-- 7. Exact Transformer Program forward evaluator
--------------------------------------------------------------------------------

-- | Hard-attention forward pass over a binary score matrix with BOS fallback.
tpAttendCatBOS ::
    forall {n :: Nat} {a}.
    CatAggKind ->
    SNat n ->
    Selector n ->
    SSeq n a ->
    SSeq n a
tpAttendCatBOS CatFirst _ scores vs = aggregateFirstBOS scores vs
tpAttendCatBOS CatNearestLeft sn scores vs = aggregateNearestLeftBOS sn scores vs
tpAttendCatBOS CatClosest _ scores vs = aggregateClosestBOS scores vs

-- | Binary-score inner product @sum_j S[i, j] * val[j]@ (Friedman et al. 2023, Section 3.3).
tpDotBoolNat :: forall {n :: Nat}. SSeq n Bool -> SSeq n Nat -> Nat
tpDotBoolNat VNil VNil = Zero
tpDotBoolNat (VCons b bs) (VCons v vs) = addIfBool b v (tpDotBoolNat bs vs)

-- | Apply 'tpDotBoolNat' across all rows of a binary attention score matrix.
tpAttendNumRows :: forall {m :: Nat} {n :: Nat}. Vec (SSeq n Bool) m -> SSeq n Nat -> Vec Nat m
tpAttendNumRows VNil _ = VNil
tpAttendNumRows (VCons row rows) vs = VCons (tpDotBoolNat row vs) (tpAttendNumRows rows vs)

-- | Numerical weighted-sum attention forward pass.
tpAttendNum :: forall {n :: Nat}. Selector n -> SSeq n Nat -> SSeq n Nat
tpAttendNum scores vs = tpAttendNumRows scores vs

-- | Lookup function for a 1-ary categorical MLP table.
lookupTable1 :: forall {k :: Nat} {m :: Nat}. Vec (Fin k) m -> Fin m -> Fin k
lookupTable1 VNil i = case i of {}
lookupTable1 (VCons y _) FZ = y
lookupTable1 (VCons _ ys) (FS i) = lookupTable1 ys i

-- | Lookup function for a 2-ary categorical MLP table.
lookupTable2 :: forall {k :: Nat} {m :: Nat}. Vec (Vec (Fin k) k) m -> Fin m -> Fin k -> Fin k
lookupTable2 VNil i _ = case i of {}
lookupTable2 (VCons row _) FZ y = lookupTable1 row y
lookupTable2 (VCons _ rows) (FS i) y = lookupTable2 rows i y

-- | Apply a 1-ary categorical MLP lookup table position by position.
tpApplyMLP1 :: forall {k :: Nat} {n :: Nat}. Vec (Fin k) k -> SSeq n (Fin k) -> SSeq n (Fin k)
tpApplyMLP1 _ VNil = VNil
tpApplyMLP1 tbl (VCons x xs) = VCons (lookupTable1 tbl x) (tpApplyMLP1 tbl xs)

-- | Apply a 2-ary categorical MLP lookup table position by position.
tpApplyMLP2 ::
    forall {k :: Nat} {n :: Nat}.
    Vec (Vec (Fin k) k) k ->
    SSeq n (Fin k) ->
    SSeq n (Fin k) ->
    SSeq n (Fin k)
tpApplyMLP2 _ VNil VNil = VNil
tpApplyMLP2 tbl (VCons x xs) (VCons y ys) = VCons (lookupTable2 tbl x y) (tpApplyMLP2 tbl xs ys)

-- | Build one binary attention row from a 'PredTable', key stream, and query value.
selectPredTableRow :: forall {k :: Nat} {n :: Nat}. PredTable k -> SSeq n (Fin k) -> Fin k -> SSeq n Bool
selectPredTableRow _ VNil _ = VNil
selectPredTableRow tbl (VCons kVal ks) qVal = VCons (evalPredTable tbl qVal kVal) (selectPredTableRow tbl ks qVal)

-- | Build a binary attention matrix from a 'PredTable', key stream, and query stream.
selectPredTable ::
    forall {k :: Nat} {m :: Nat} {n :: Nat}.
    PredTable k ->
    SSeq n (Fin k) ->
    Vec (Fin k) m ->
    Vec (SSeq n Bool) m
selectPredTable _ _ VNil = VNil
selectPredTable tbl ks (VCons qVal qs) = VCons (selectPredTableRow tbl ks qVal) (selectPredTable tbl ks qs)

-- | Evaluate one discrete Transformer Program step on a residual stream.
evalTStep ::
    forall {k :: Nat} {n :: Nat} {ctx :: List VarTy} {t :: VarTy}.
    SNat n ->
    TStep k ctx t ->
    ResStream k n ctx ->
    ResStream k n (t : ctx)
evalTStep sn (TCatAttnHead kVar qVar vVar tbl mask agg) env =
    ResCat
        (tpAttendCatBOS agg sn (maskSel mask sn (selectPredTable tbl (readCat kVar env) (readCat qVar env))) (readCat vVar env))
        env
evalTStep sn (TPosCatAttnHead kVar qVar vVar pPred mask agg) env =
    ResCat
        (tpAttendCatBOS agg sn (maskSel mask sn (selectPos sn pPred (readPos kVar env) (readPos qVar env))) (readCat vVar env))
        env
evalTStep sn (TNumAttnHead kVar qVar vVar tbl mask) env =
    ResNum
        (tpAttendNum (maskSel mask sn (selectPredTable tbl (readCat kVar env) (readCat qVar env))) (readNum vVar env))
        env
evalTStep sn (TWidthAttnHead kVar qVar tbl mask) env =
    ResNum
        (tpAttendNum (maskSel mask sn (selectPredTable tbl (readCat kVar env) (readCat qVar env))) (sreplicate sn (Succ Zero)))
        env
evalTStep sn (TPosNumAttnHead kVar qVar vVar pPred mask) env =
    ResNum
        (tpAttendNum (maskSel mask sn (selectPos sn pPred (readPos kVar env) (readPos qVar env))) (readNum vVar env))
        env
evalTStep sn (TPosWidthAttnHead kVar qVar pPred mask) env =
    ResNum
        (tpAttendNum (maskSel mask sn (selectPos sn pPred (readPos kVar env) (readPos qVar env))) (sreplicate sn (Succ Zero)))
        env
evalTStep _ (TCatMLP1 inVar tbl) env =
    ResCat (tpApplyMLP1 tbl (readCat inVar env)) env
evalTStep _ (TCatMLP2 inVar1 inVar2 tbl) env =
    ResCat (tpApplyMLP2 tbl (readCat inVar1 env) (readCat inVar2 env)) env

-- | Evaluate a stack of discrete Transformer Program layers on an input token stream.
evalTLayers ::
    forall {k :: Nat} {n :: Nat} {ctx :: List VarTy}.
    SNat n ->
    TLayers k ctx ->
    SSeq n (Fin k) ->
    ResStream k n ctx
evalTLayers sn TLNil xs = initStream sn xs
evalTLayers sn (TLSnoc prev step) xs = evalTStep sn step (evalTLayers sn prev xs)

-- | Evaluate a complete discrete Transformer Program on an input token stream.
evalTP ::
    forall {k :: Nat} {n :: Nat} {ctx :: List VarTy} {outTy :: VarTy}.
    SNat n ->
    TProgram k ctx outTy ->
    SSeq n (Fin k) ->
    TypedSeq k n outTy
evalTP sn (MkTProgram ls outVar) xs = readTyped outVar (evalTLayers sn ls xs)

-- | Evaluate a categorical-output discrete Transformer Program.
evalTPCat ::
    forall {k :: Nat} {n :: Nat} {ctx :: List VarTy}.
    SNat n ->
    TProgram k ctx VCat ->
    SSeq n (Fin k) ->
    SSeq n (Fin k)
evalTPCat sn tp xs = unTSCat (evalTP sn tp xs)

-- | Evaluate a numerical-output discrete Transformer Program.
evalTPNum ::
    forall {k :: Nat} {n :: Nat} {ctx :: List VarTy}.
    SNat n ->
    TProgram k ctx VNum ->
    SSeq n (Fin k) ->
    SSeq n Nat
evalTPNum sn tp xs = unTSNum (evalTP sn tp xs)

--------------------------------------------------------------------------------
-- 8. First-order DRASP target language and lossless decompiler
--------------------------------------------------------------------------------

-- | First-order RASP categorical predicate syntax extracted from a Transformer Program.
data RaspCatPred (k :: Nat)
    = RPEq
    | RPLe
    | RPLt
    | RPNot (RaspCatPred k)
    | RPAnd (RaspCatPred k) (RaspCatPred k)
    | RPOr (RaspCatPred k) (RaspCatPred k)
    | RPRules (Vec (List (Fin k)) k)

-- | Test membership of a bounded position in a finite list.
elemFin :: forall {k :: Nat}. Fin k -> List (Fin k) -> Bool
elemFin _ [] = False
elemFin x (y : ys) = orBool (eqFin x y) (elemFin x ys)

-- | Evaluate a first-order RASP categorical predicate on @(keyVal, queryVal)@.
evalRaspCatPred :: forall {k :: Nat}. RaspCatPred k -> Fin k -> Fin k -> Bool
evalRaspCatPred RPEq kVal qVal = eqFin kVal qVal
evalRaspCatPred RPLe kVal qVal = leFin kVal qVal
evalRaspCatPred RPLt kVal qVal = ltFin kVal qVal
evalRaspCatPred (RPNot p) kVal qVal = notBool (evalRaspCatPred p kVal qVal)
evalRaspCatPred (RPAnd p1 p2) kVal qVal = andBool (evalRaspCatPred p1 kVal qVal) (evalRaspCatPred p2 kVal qVal)
evalRaspCatPred (RPOr p1 p2) kVal qVal = orBool (evalRaspCatPred p1 kVal qVal) (evalRaspCatPred p2 kVal qVal)
evalRaspCatPred (RPRules branches) kVal qVal = elemFin kVal (sseqAt branches qVal)

-- | Lift every bounded index in a list by one 'FS' step.
mapFS :: forall {m :: Nat}. List (Fin m) -> List (Fin (Succ m))
mapFS [] = []
mapFS (x : xs) = FS x : mapFS xs

-- | Prepend @FZ@ when the head boolean holds.
consIfTrue :: forall {m :: Nat}. Bool -> List (Fin (Succ m)) -> List (Fin (Succ m))
consIfTrue True xs = FZ : xs
consIfTrue False xs = xs

-- | Extract the sparse list of matching key values from one boolean table row.
extractRow :: forall {k :: Nat}. Vec Bool k -> List (Fin k)
extractRow VNil = []
extractRow (VCons b bs) = consIfTrue b (mapFS (extractRow bs))

-- | Check whether two boolean vectors agree entry by entry.
eqBoolVec :: forall {n :: Nat}. Vec Bool n -> Vec Bool n -> Bool
eqBoolVec VNil VNil = True
eqBoolVec (VCons a as) (VCons b bs) = andBool (eqBool a b) (eqBoolVec as bs)

-- | Soundness of 'eqBoolVec'.
eqBoolVecSound ::
    forall {n :: Nat}.
    foreach (as :: Vec Bool n) ->
    foreach (bs :: Vec Bool n) ->
    eqBoolVec as bs :~: True ->
    as :~: bs
eqBoolVecSound VNil VNil _ = Refl
eqBoolVecSound (VCons a as) (VCons b bs) eq =
    case eqBoolSound a b (andBoolL (eqBool a b) (eqBoolVec as bs) eq) of
        Refl -> case eqBoolVecSound as bs (andBoolR (eqBool a b) (eqBoolVec as bs) eq) of
            Refl -> Refl

-- | Reflexivity of 'eqBoolVec'.
eqBoolVecRefl :: forall {n :: Nat}. foreach (as :: Vec Bool n) -> eqBoolVec as as :~: True
eqBoolVecRefl VNil = Refl
eqBoolVecRefl (VCons a as) =
    case eqBoolRefl a of
        Refl -> eqBoolVecRefl as

-- | Check whether two boolean matrices agree entry by entry.
eqBoolMat :: forall {m :: Nat} {n :: Nat}. Vec (Vec Bool n) m -> Vec (Vec Bool n) m -> Bool
eqBoolMat VNil VNil = True
eqBoolMat (VCons r1 rs1) (VCons r2 rs2) = andBool (eqBoolVec r1 r2) (eqBoolMat rs1 rs2)

-- | Soundness of 'eqBoolMat'.
eqBoolMatSound ::
    forall {m :: Nat} {n :: Nat}.
    foreach (m1 :: Vec (Vec Bool n) m) ->
    foreach (m2 :: Vec (Vec Bool n) m) ->
    eqBoolMat m1 m2 :~: True ->
    m1 :~: m2
eqBoolMatSound VNil VNil _ = Refl
eqBoolMatSound (VCons r1 rs1) (VCons r2 rs2) eq =
    case eqBoolVecSound r1 r2 (andBoolL (eqBoolVec r1 r2) (eqBoolMat rs1 rs2) eq) of
        Refl -> case eqBoolMatSound rs1 rs2 (andBoolR (eqBoolVec r1 r2) (eqBoolMat rs1 rs2) eq) of
            Refl -> Refl

-- | Reflexivity of 'eqBoolMat'.
eqBoolMatRefl :: forall {m :: Nat} {n :: Nat}. foreach (mat :: Vec (Vec Bool n) m) -> eqBoolMat mat mat :~: True
eqBoolMatRefl VNil = Refl
eqBoolMatRefl (VCons r rs) =
    case eqBoolVecRefl r of
        Refl -> eqBoolMatRefl rs

-- | Decide whether a binary predicate matrix is the identity matrix @I_k@.
isEqPredTable :: forall {k :: Nat}. SNat k -> PredTable k -> Bool
isEqPredTable sk tbl = eqBoolMat tbl (eqPredTable sk)

-- | Every entry of an identity-recognized predicate table equals 'eqFin'.
isEqPredTableSound ::
    forall {k :: Nat}.
    foreach (sk :: SNat k) ->
    foreach (tbl :: PredTable k) ->
    isEqPredTable sk tbl :~: True ->
    foreach (q :: Fin k) ->
    foreach (key :: Fin k) ->
    evalPredTable tbl q key :~: eqFin key q
isEqPredTableSound sk tbl ok q key =
    case eqBoolMatSound tbl (eqPredTable sk) ok of
        Refl -> evalEqPredTable sk q key

-- | The canonical identity predicate table always passes 'isEqPredTable'.
isEqPredTableEq :: forall {k :: Nat}. foreach (sk :: SNat k) -> isEqPredTable sk (eqPredTable sk) :~: True
isEqPredTableEq sk = eqBoolMatRefl (eqPredTable sk)

-- | Extract sparse matching key lists for every row of a boolean matrix.
extractRows :: forall {m :: Nat} {k :: Nat}. Vec (Vec Bool k) m -> Vec (List (Fin k)) m
extractRows VNil = VNil
extractRows (VCons r rs) = VCons (extractRow r) (extractRows rs)

-- | Reading row @q@ of @extractRows rows@ equals @extractRow (sseqAt rows q)@.
sseqAtExtractRows ::
    forall {m :: Nat} {k :: Nat}.
    foreach (rows :: Vec (Vec Bool k) m) ->
    foreach (q :: Fin m) ->
    sseqAt (extractRows rows) q :~: extractRow (sseqAt rows q)
sseqAtExtractRows VNil q = case q of {}
sseqAtExtractRows (VCons _ _) FZ = Refl
sseqAtExtractRows (VCons _ rs) (FS j) = sseqAtExtractRows rs j

-- | Choose between symbolic 'RPEq' and sparse branch rules 'RPRules'.
pickDecompiledPred :: forall {k :: Nat}. Bool -> PredTable k -> RaspCatPred k
pickDecompiledPred True _ = RPEq
pickDecompiledPred False tbl = RPRules (extractRows tbl)

-- | Decompile a binary predicate matrix into symbolic 'RPEq' or sparse 'RPRules'.
decompilePredTable :: forall {k :: Nat}. SNat k -> PredTable k -> RaspCatPred k
decompilePredTable sk tbl = pickDecompiledPred (isEqPredTable sk tbl) tbl

-- | Decompiling the identity predicate matrix yields symbolic 'RPEq' for all @k@.
decompilePredEqTable :: forall {k :: Nat}. foreach (sk :: SNat k) -> decompilePredTable sk (eqPredTable sk) :~: RPEq
decompilePredEqTable sk =
    cong (\b -> pickDecompiledPred b (eqPredTable sk)) (isEqPredTableEq sk)

-- | Membership of @FZ@ in a @mapFS@ list is always 'False'.
elemFinFZMapFS ::
    forall {m :: Nat}.
    foreach (ys :: List (Fin m)) ->
    elemFin FZ (mapFS ys) :~: False
elemFinFZMapFS [] = Refl
elemFinFZMapFS (_ : ys) = elemFinFZMapFS ys

-- | Membership of @FS x@ in @mapFS ys@ equals membership of @x@ in @ys@.
elemFinFSMapFS ::
    forall {m :: Nat}.
    foreach (x :: Fin m) ->
    foreach (ys :: List (Fin m)) ->
    elemFin (FS x) (mapFS ys) :~: elemFin x ys
elemFinFSMapFS _ [] = Refl
elemFinFSMapFS x (y : ys) = cong (orBool (eqFin x y)) (elemFinFSMapFS x ys)

-- | Membership in an extracted sparse row equals the original boolean entry.
elemExtractRow ::
    forall {k :: Nat}.
    foreach (row :: Vec Bool k) ->
    foreach (j :: Fin k) ->
    elemFin j (extractRow row) :~: sseqAt row j
elemExtractRow VNil j = case j of {}
elemExtractRow (VCons True _) FZ = Refl
elemExtractRow (VCons False bs) FZ = elemFinFZMapFS (extractRow bs)
elemExtractRow (VCons True bs) (FS j) =
    trans (elemFinFSMapFS j (extractRow bs)) (elemExtractRow bs j)
elemExtractRow (VCons False bs) (FS j) =
    trans (elemFinFSMapFS j (extractRow bs)) (elemExtractRow bs j)

-- | Soundness helper for 'decompilePredTable' parameterized by the check outcome.
decompilePredSoundAt ::
    forall {k :: Nat}.
    foreach (sk :: SNat k) ->
    foreach (b :: Bool) ->
    foreach (tbl :: PredTable k) ->
    isEqPredTable sk tbl :~: b ->
    foreach (q :: Fin k) ->
    foreach (key :: Fin k) ->
    evalRaspCatPred (pickDecompiledPred b tbl) key q :~: evalPredTable tbl q key
decompilePredSoundAt sk True tbl eq q key = sym (isEqPredTableSound sk tbl eq q key)
decompilePredSoundAt _ False tbl _ q key =
    trans
        (cong (elemFin key) (sseqAtExtractRows tbl q))
        (elemExtractRow (sseqAt tbl q) key)

-- | Extracted RASP predicates agree with the original predicate matrix on all inputs.
decompilePredSound ::
    forall {k :: Nat}.
    foreach (sk :: SNat k) ->
    foreach (tbl :: PredTable k) ->
    foreach (q :: Fin k) ->
    foreach (key :: Fin k) ->
    evalRaspCatPred (decompilePredTable sk tbl) key q :~: evalPredTable tbl q key
decompilePredSound sk tbl q key =
    decompilePredSoundAt sk (isEqPredTable sk tbl) tbl Refl q key

-- | First-order length-polymorphic DRASP statement writing a fresh slot of sort @out@.
data DRASPStep (k :: Nat) (ctx :: List VarTy) (out :: VarTy) where
    -- | Categorical select-aggregate over a first-order RASP predicate.
    RSelectAggCat ::
        VarIx VCat ctx ->
        VarIx VCat ctx ->
        VarIx VCat ctx ->
        RaspCatPred k ->
        MaskMode ->
        CatAggKind ->
        DRASPStep k ctx VCat
    -- | Categorical select-aggregate over a positional selector.
    RSelectAggPos ::
        VarIx VPos ctx ->
        VarIx VPos ctx ->
        VarIx VCat ctx ->
        PosPred ->
        MaskMode ->
        CatAggKind ->
        DRASPStep k ctx VCat
    -- | Numeric weighted-sum select-aggregate over a categorical predicate.
    RSelectSumCat ::
        VarIx VCat ctx ->
        VarIx VCat ctx ->
        VarIx VNum ctx ->
        RaspCatPred k ->
        MaskMode ->
        DRASPStep k ctx VNum
    -- | RASP @selector_width@ over a categorical predicate.
    RSelectWidthCat ::
        VarIx VCat ctx ->
        VarIx VCat ctx ->
        RaspCatPred k ->
        MaskMode ->
        DRASPStep k ctx VNum
    -- | Numeric weighted-sum select-aggregate over a positional predicate.
    RSelectSumPos ::
        VarIx VPos ctx ->
        VarIx VPos ctx ->
        VarIx VNum ctx ->
        PosPred ->
        MaskMode ->
        DRASPStep k ctx VNum
    -- | RASP @selector_width@ over a positional predicate.
    RSelectWidthPos ::
        VarIx VPos ctx ->
        VarIx VPos ctx ->
        PosPred ->
        MaskMode ->
        DRASPStep k ctx VNum
    -- | Pointwise 1-ary categorical table map (@smap@).
    RMapCatTable ::
        VarIx VCat ctx ->
        Vec (Fin k) k ->
        DRASPStep k ctx VCat
    -- | Pointwise 2-ary categorical table zip (@szipWith@).
    RZipCatTable ::
        VarIx VCat ctx ->
        VarIx VCat ctx ->
        Vec (Vec (Fin k) k) k ->
        DRASPStep k ctx VCat

-- | Snoc-ordered stack of typed DRASP statements building schema @ctx@.
data DRASPLayers (k :: Nat) (ctx :: List VarTy) where
    RLNil :: DRASPLayers k InitCtx
    RLSnoc :: DRASPLayers k ctx -> DRASPStep k ctx t -> DRASPLayers k (t : ctx)

-- | Complete length-polymorphic DRASP program with schema @ctx@ and readout slot.
data DRASPProg (k :: Nat) (ctx :: List VarTy) (outTy :: VarTy) where
    MkDRASPProg :: DRASPLayers k ctx -> VarIx outTy ctx -> DRASPProg k ctx outTy

-- | Decompile one discrete Transformer Program layer into a DRASP statement.
decompileStep ::
    forall {k :: Nat} {ctx :: List VarTy} {t :: VarTy}.
    SNat k ->
    TStep k ctx t ->
    DRASPStep k ctx t
decompileStep sk (TCatAttnHead kVar qVar vVar tbl mask agg) =
    RSelectAggCat kVar qVar vVar (decompilePredTable sk tbl) mask agg
decompileStep _ (TPosCatAttnHead kVar qVar vVar pPred mask agg) =
    RSelectAggPos kVar qVar vVar pPred mask agg
decompileStep sk (TNumAttnHead kVar qVar vVar tbl mask) =
    RSelectSumCat kVar qVar vVar (decompilePredTable sk tbl) mask
decompileStep sk (TWidthAttnHead kVar qVar tbl mask) =
    RSelectWidthCat kVar qVar (decompilePredTable sk tbl) mask
decompileStep _ (TPosNumAttnHead kVar qVar vVar pPred mask) =
    RSelectSumPos kVar qVar vVar pPred mask
decompileStep _ (TPosWidthAttnHead kVar qVar pPred mask) =
    RSelectWidthPos kVar qVar pPred mask
decompileStep _ (TCatMLP1 inVar tbl) =
    RMapCatTable inVar tbl
decompileStep _ (TCatMLP2 inVar1 inVar2 tbl) =
    RZipCatTable inVar1 inVar2 tbl

-- | Decompile a stack of discrete Transformer Program layers.
decompileLayers ::
    forall {k :: Nat} {ctx :: List VarTy}.
    SNat k ->
    TLayers k ctx ->
    DRASPLayers k ctx
decompileLayers _ TLNil = RLNil
decompileLayers sk (TLSnoc prev step) = RLSnoc (decompileLayers sk prev) (decompileStep sk step)

-- | Losslessly decompile a discrete Transformer Program into a length-polymorphic DRASP program.
decompileTP ::
    forall {k :: Nat} {ctx :: List VarTy} {outTy :: VarTy}.
    SNat k ->
    TProgram k ctx outTy ->
    DRASPProg k ctx outTy
decompileTP sk (MkTProgram ls outVar) = MkDRASPProg (decompileLayers sk ls) outVar

-- | Build one selector row from a first-order 'RaspCatPred', key stream, and query value.
selectRaspPredRow :: forall {k :: Nat} {n :: Nat}. RaspCatPred k -> SSeq n (Fin k) -> Fin k -> SSeq n Bool
selectRaspPredRow _ VNil _ = VNil
selectRaspPredRow rPred (VCons kVal ks) qVal = VCons (evalRaspCatPred rPred kVal qVal) (selectRaspPredRow rPred ks qVal)

-- | Build a selector matrix from a first-order 'RaspCatPred', key stream, and query stream.
selectRaspPred ::
    forall {k :: Nat} {m :: Nat} {n :: Nat}.
    RaspCatPred k ->
    SSeq n (Fin k) ->
    Vec (Fin k) m ->
    Vec (SSeq n Bool) m
selectRaspPred _ _ VNil = VNil
selectRaspPred rPred ks (VCons qVal qs) = VCons (selectRaspPredRow rPred ks qVal) (selectRaspPred rPred ks qs)

-- | First-order RASP table map matching @smap (lookupTable1 tbl)@.
raspMapTable1 :: forall {k :: Nat} {n :: Nat}. Vec (Fin k) k -> SSeq n (Fin k) -> SSeq n (Fin k)
raspMapTable1 _ VNil = VNil
raspMapTable1 tbl (VCons x xs) = VCons (lookupTable1 tbl x) (raspMapTable1 tbl xs)

-- | First-order RASP 2-ary table zip matching @szipWith (lookupTable2 tbl)@.
raspZipTable2 ::
    forall {k :: Nat} {n :: Nat}.
    Vec (Vec (Fin k) k) k ->
    SSeq n (Fin k) ->
    SSeq n (Fin k) ->
    SSeq n (Fin k)
raspZipTable2 _ VNil VNil = VNil
raspZipTable2 tbl (VCons x xs) (VCons y ys) = VCons (lookupTable2 tbl x y) (raspZipTable2 tbl xs ys)

-- | Reading @raspMapTable1 tbl xs@ at position @i@ yields @lookupTable1 tbl (sseqAt xs i)@.
sseqAtRaspMapTable1 ::
    forall {k :: Nat} {n :: Nat}.
    foreach (tbl :: Vec (Fin k) k) ->
    foreach (xs :: SSeq n (Fin k)) ->
    foreach (i :: Fin n) ->
    sseqAt (raspMapTable1 tbl xs) i :~: lookupTable1 tbl (sseqAt xs i)
sseqAtRaspMapTable1 _ VNil i = case i of {}
sseqAtRaspMapTable1 _ (VCons _ _) FZ = Refl
sseqAtRaspMapTable1 tbl (VCons _ xs) (FS j) = sseqAtRaspMapTable1 tbl xs j

-- | Evaluate one DRASP statement using RASP @select@, @aggregate*@, @selectorWidth@, @smap@, and @szipWith@.
evalDRASPStep ::
    forall {k :: Nat} {n :: Nat} {ctx :: List VarTy} {t :: VarTy}.
    SNat n ->
    DRASPStep k ctx t ->
    ResStream k n ctx ->
    ResStream k n (t : ctx)
evalDRASPStep sn (RSelectAggCat kVar qVar vVar rPred mask agg) env =
    ResCat
        (aggregateCatBOS agg sn (maskSel mask sn (selectRaspPred rPred (readCat kVar env) (readCat qVar env))) (readCat vVar env))
        env
evalDRASPStep sn (RSelectAggPos kVar qVar vVar pPred mask agg) env =
    ResCat
        (aggregateCatBOS agg sn (maskSel mask sn (selectPos sn pPred (readPos kVar env) (readPos qVar env))) (readCat vVar env))
        env
evalDRASPStep sn (RSelectSumCat kVar qVar vVar rPred mask) env =
    ResNum
        (aggregateSum (maskSel mask sn (selectRaspPred rPred (readCat kVar env) (readCat qVar env))) (readNum vVar env))
        env
evalDRASPStep sn (RSelectWidthCat kVar qVar rPred mask) env =
    ResNum
        (selectorWidth (maskSel mask sn (selectRaspPred rPred (readCat kVar env) (readCat qVar env))))
        env
evalDRASPStep sn (RSelectSumPos kVar qVar vVar pPred mask) env =
    ResNum
        (aggregateSum (maskSel mask sn (selectPos sn pPred (readPos kVar env) (readPos qVar env))) (readNum vVar env))
        env
evalDRASPStep sn (RSelectWidthPos kVar qVar pPred mask) env =
    ResNum
        (selectorWidth (maskSel mask sn (selectPos sn pPred (readPos kVar env) (readPos qVar env))))
        env
evalDRASPStep _ (RMapCatTable inVar tbl) env =
    ResCat (raspMapTable1 tbl (readCat inVar env)) env
evalDRASPStep _ (RZipCatTable inVar1 inVar2 tbl) env =
    ResCat (raspZipTable2 tbl (readCat inVar1 env) (readCat inVar2 env)) env

-- | Evaluate a stack of DRASP statements on an input token stream.
evalDRASPLayers ::
    forall {k :: Nat} {n :: Nat} {ctx :: List VarTy}.
    SNat n ->
    DRASPLayers k ctx ->
    SSeq n (Fin k) ->
    ResStream k n ctx
evalDRASPLayers sn RLNil xs = initStream sn xs
evalDRASPLayers sn (RLSnoc prev step) xs = evalDRASPStep sn step (evalDRASPLayers sn prev xs)

-- | Evaluate a length-polymorphic DRASP program on an input token stream.
evalDRASP ::
    forall {k :: Nat} {n :: Nat} {ctx :: List VarTy} {outTy :: VarTy}.
    SNat n ->
    DRASPProg k ctx outTy ->
    SSeq n (Fin k) ->
    TypedSeq k n outTy
evalDRASP sn (MkDRASPProg ls outVar) xs = readTyped outVar (evalDRASPLayers sn ls xs)

-- | Evaluate a categorical-output DRASP program.
evalDRASPCat ::
    forall {k :: Nat} {n :: Nat} {ctx :: List VarTy}.
    SNat n ->
    DRASPProg k ctx VCat ->
    SSeq n (Fin k) ->
    SSeq n (Fin k)
evalDRASPCat sn p xs = unTSCat (evalDRASP sn p xs)

-- | Evaluate a numerical-output DRASP program.
evalDRASPNum ::
    forall {k :: Nat} {n :: Nat} {ctx :: List VarTy}.
    SNat n ->
    DRASPProg k ctx VNum ->
    SSeq n (Fin k) ->
    SSeq n Nat
evalDRASPNum sn p xs = unTSNum (evalDRASP sn p xs)

--------------------------------------------------------------------------------
-- 9. Core Theorem 1: Lossless Decompilation Soundness (decompileTPSound)
--------------------------------------------------------------------------------

-- | Adding @1@ conditionally equals 'stepCount'.
addOneIfEqStepCount :: foreach (b :: Bool) -> foreach (acc :: Nat) -> stepCount b acc :~: addIfBool b (Succ Zero) acc
addOneIfEqStepCount True _ = Refl
addOneIfEqStepCount False _ = Refl

{- | Numerical attention reading the frozen @ones@ stream equals RASP
'countRow' / 'selectorWidth' (Friedman et al. 2023, Appendix A.2, p. 15).
-}
dotOnesEqCountRow ::
    forall {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (row :: SSeq n Bool) ->
    countRow row :~: tpDotBoolNat row (sreplicate sn (Succ Zero))
dotOnesEqCountRow SZ VNil = Refl
dotOnesEqCountRow (SS m) (VCons b bs) =
    trans
        (addOneIfEqStepCount b (countRow bs))
        (cong (addIfBool b (Succ Zero)) (dotOnesEqCountRow m bs))

-- | Row-wise equivalence between 'selectorWidth' and 'tpAttendNumRows' on @ones@.
widthMatchesTP ::
    forall {m :: Nat} {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (rows :: Vec (SSeq n Bool) m) ->
    selectorWidth rows :~: tpAttendNumRows rows (sreplicate sn (Succ Zero))
widthMatchesTP _ VNil = Refl
widthMatchesTP sn (VCons row rows) =
    cong2 VCons (dotOnesEqCountRow sn row) (widthMatchesTP sn rows)

-- | Row-wise equivalence between 'aggSumRow' and 'tpDotBoolNat'.
aggSumRowMatchesTP ::
    forall {n :: Nat}.
    foreach (row :: SSeq n Bool) ->
    foreach (vs :: SSeq n Nat) ->
    aggSumRow row vs :~: tpDotBoolNat row vs
aggSumRowMatchesTP VNil VNil = Refl
aggSumRowMatchesTP (VCons b bs) (VCons v vs) = cong (addIfBool b v) (aggSumRowMatchesTP bs vs)

-- | RASP 'aggregateSum' equals Transformer Program 'tpAttendNum'.
aggSumMatchesTP ::
    forall {m :: Nat} {n :: Nat}.
    foreach (rows :: Vec (SSeq n Bool) m) ->
    foreach (vs :: SSeq n Nat) ->
    aggSumRows rows vs :~: tpAttendNumRows rows vs
aggSumMatchesTP VNil _ = Refl
aggSumMatchesTP (VCons row rows) vs =
    cong2 VCons (aggSumRowMatchesTP row vs) (aggSumMatchesTP rows vs)

-- | RASP 'aggregateCatBOS' equals Transformer Program 'tpAttendCatBOS'.
aggCatBOSMatchesTP ::
    forall {n :: Nat} {a}.
    foreach (agg :: CatAggKind) ->
    foreach (sn :: SNat n) ->
    foreach (sel :: Selector n) ->
    foreach (vs :: SSeq n a) ->
    aggregateCatBOS agg sn sel vs :~: tpAttendCatBOS agg sn sel vs
aggCatBOSMatchesTP CatFirst _ _ _ = Refl
aggCatBOSMatchesTP CatNearestLeft _ _ _ = Refl
aggCatBOSMatchesTP CatClosest _ _ _ = Refl

-- | Extracted predicate row selection equals original predicate matrix row selection.
selectRowDecompileEq ::
    forall {k :: Nat} {n :: Nat}.
    foreach (sk :: SNat k) ->
    foreach (tbl :: PredTable k) ->
    foreach (ks :: SSeq n (Fin k)) ->
    foreach (q :: Fin k) ->
    selectRaspPredRow (decompilePredTable sk tbl) ks q :~: selectPredTableRow tbl ks q
selectRowDecompileEq _ _ VNil _ = Refl
selectRowDecompileEq sk tbl (VCons kVal ks) q =
    cong2 VCons (decompilePredSound sk tbl q kVal) (selectRowDecompileEq sk tbl ks q)

-- | Extracted predicate matrix selection equals original predicate matrix selection.
selectPredDecompileEq ::
    forall {k :: Nat} {m :: Nat} {n :: Nat}.
    foreach (sk :: SNat k) ->
    foreach (tbl :: PredTable k) ->
    foreach (ks :: SSeq n (Fin k)) ->
    foreach (qs :: Vec (Fin k) m) ->
    selectRaspPred (decompilePredTable sk tbl) ks qs :~: selectPredTable tbl ks qs
selectPredDecompileEq _ _ _ VNil = Refl
selectPredDecompileEq sk tbl ks (VCons q qs) =
    cong2 VCons (selectRowDecompileEq sk tbl ks q) (selectPredDecompileEq sk tbl ks qs)

-- | Symbolic 'RPEq' row selection equals @selectRow eqFin@.
selectRaspPredRowEqFin ::
    forall {k :: Nat} {n :: Nat}.
    foreach (ks :: SSeq n (Fin k)) ->
    foreach (q :: Fin k) ->
    selectRaspPredRow RPEq ks q :~: selectRow eqFin ks q
selectRaspPredRowEqFin VNil _ = Refl
selectRaspPredRowEqFin (VCons kVal ks) q = cong (VCons (eqFin kVal q)) (selectRaspPredRowEqFin ks q)

-- | Symbolic 'RPEq' matrix selection equals @select eqFin@.
selectRaspPredEqFin ::
    forall {k :: Nat} {m :: Nat} {n :: Nat}.
    foreach (ks :: SSeq n (Fin k)) ->
    foreach (qs :: Vec (Fin k) m) ->
    selectRaspPred RPEq ks qs :~: select eqFin ks qs
selectRaspPredEqFin _ VNil = Refl
selectRaspPredEqFin ks (VCons q qs) =
    cong2 VCons (selectRaspPredRowEqFin ks q) (selectRaspPredEqFin ks qs)

-- | RASP 'raspMapTable1' equals @tpApplyMLP1 tbl@.
raspMapTable1MatchesMLP1 ::
    forall {k :: Nat} {n :: Nat}.
    foreach (tbl :: Vec (Fin k) k) ->
    foreach (xs :: SSeq n (Fin k)) ->
    raspMapTable1 tbl xs :~: tpApplyMLP1 tbl xs
raspMapTable1MatchesMLP1 _ VNil = Refl
raspMapTable1MatchesMLP1 tbl (VCons x xs) = cong (VCons (lookupTable1 tbl x)) (raspMapTable1MatchesMLP1 tbl xs)

-- | RASP 'raspZipTable2' equals @tpApplyMLP2 tbl@.
raspZipTable2MatchesMLP2 ::
    forall {k :: Nat} {n :: Nat}.
    foreach (tbl :: Vec (Vec (Fin k) k) k) ->
    foreach (xs :: SSeq n (Fin k)) ->
    foreach (ys :: SSeq n (Fin k)) ->
    raspZipTable2 tbl xs ys :~: tpApplyMLP2 tbl xs ys
raspZipTable2MatchesMLP2 _ VNil VNil = Refl
raspZipTable2MatchesMLP2 tbl (VCons x xs) (VCons y ys) =
    cong (VCons (lookupTable2 tbl x y)) (raspZipTable2MatchesMLP2 tbl xs ys)

-- | Single-step lossless decompilation soundness.
decompileStepSound ::
    forall {k :: Nat} {n :: Nat} {ctx :: List VarTy} {t :: VarTy}.
    foreach (sk :: SNat k) ->
    foreach (sn :: SNat n) ->
    foreach (step :: TStep k ctx t) ->
    foreach (env :: ResStream k n ctx) ->
    evalDRASPStep sn (decompileStep sk step) env :~: evalTStep sn step env
decompileStepSound sk sn (TCatAttnHead kVar qVar vVar tbl mask agg) env =
    cong
        (\out -> ResCat out env)
        ( trans
            ( cong
                (\sel -> aggregateCatBOS agg sn (maskSel mask sn sel) (readCat vVar env))
                (selectPredDecompileEq sk tbl (readCat kVar env) (readCat qVar env))
            )
            (aggCatBOSMatchesTP agg sn (maskSel mask sn (selectPredTable tbl (readCat kVar env) (readCat qVar env))) (readCat vVar env))
        )
decompileStepSound _ sn (TPosCatAttnHead kVar qVar vVar pPred mask agg) env =
    cong
        (\out -> ResCat out env)
        (aggCatBOSMatchesTP agg sn (maskSel mask sn (selectPos sn pPred (readPos kVar env) (readPos qVar env))) (readCat vVar env))
decompileStepSound sk sn (TNumAttnHead kVar qVar vVar tbl mask) env =
    cong
        (\out -> ResNum out env)
        ( trans
            ( cong
                (\sel -> aggregateSum (maskSel mask sn sel) (readNum vVar env))
                (selectPredDecompileEq sk tbl (readCat kVar env) (readCat qVar env))
            )
            (aggSumMatchesTP (maskSel mask sn (selectPredTable tbl (readCat kVar env) (readCat qVar env))) (readNum vVar env))
        )
decompileStepSound sk sn (TWidthAttnHead kVar qVar tbl mask) env =
    cong
        (\out -> ResNum out env)
        ( trans
            ( cong
                (\sel -> selectorWidth (maskSel mask sn sel))
                (selectPredDecompileEq sk tbl (readCat kVar env) (readCat qVar env))
            )
            (widthMatchesTP sn (maskSel mask sn (selectPredTable tbl (readCat kVar env) (readCat qVar env))))
        )
decompileStepSound _ sn (TPosNumAttnHead kVar qVar vVar pPred mask) env =
    cong
        (\out -> ResNum out env)
        (aggSumMatchesTP (maskSel mask sn (selectPos sn pPred (readPos kVar env) (readPos qVar env))) (readNum vVar env))
decompileStepSound _ sn (TPosWidthAttnHead kVar qVar pPred mask) env =
    cong
        (\out -> ResNum out env)
        (widthMatchesTP sn (maskSel mask sn (selectPos sn pPred (readPos kVar env) (readPos qVar env))))
decompileStepSound _ _ (TCatMLP1 inVar tbl) env =
    cong (\out -> ResCat out env) (raspMapTable1MatchesMLP1 tbl (readCat inVar env))
decompileStepSound _ _ (TCatMLP2 inVar1 inVar2 tbl) env =
    cong (\out -> ResCat out env) (raspZipTable2MatchesMLP2 tbl (readCat inVar1 env) (readCat inVar2 env))

-- | Multi-layer lossless decompilation soundness.
decompileLayersSound ::
    forall {k :: Nat} {n :: Nat} {ctx :: List VarTy}.
    foreach (sk :: SNat k) ->
    foreach (sn :: SNat n) ->
    foreach (ls :: TLayers k ctx) ->
    foreach (xs :: SSeq n (Fin k)) ->
    evalDRASPLayers sn (decompileLayers sk ls) xs :~: evalTLayers sn ls xs
decompileLayersSound _ _ TLNil _ = Refl
decompileLayersSound sk sn (TLSnoc prev step) xs =
    trans
        (cong (evalDRASPStep sn (decompileStep sk step)) (decompileLayersSound sk sn prev xs))
        (decompileStepSound sk sn step (evalTLayers sn prev xs))

{- | Core Theorem 1 (Lossless Decompilation Soundness): for every alphabet
size @k@, every sequence length @n :: Nat@, every discrete Transformer
Program @tp@, and every input sequence @xs :: SSeq n (Fin k)@, evaluating
the decompiled length-polymorphic DRASP program gives the exact same output
stream as evaluating the Transformer Program.
-}
decompileTPSound ::
    forall {k :: Nat} {n :: Nat} {ctx :: List VarTy} {outTy :: VarTy}.
    foreach (sk :: SNat k) ->
    foreach (sn :: SNat n) ->
    foreach (tp :: TProgram k ctx outTy) ->
    foreach (xs :: SSeq n (Fin k)) ->
    evalDRASP sn (decompileTP sk tp) xs :~: evalTP sn tp xs
decompileTPSound sk sn (MkTProgram ls outVar) xs =
    cong (readTyped outVar) (decompileLayersSound sk sn ls xs)

-- | Corollary of 'decompileTPSound' for categorical-output Transformer Programs.
decompileTPSoundCat ::
    forall {k :: Nat} {n :: Nat} {ctx :: List VarTy}.
    foreach (sk :: SNat k) ->
    foreach (sn :: SNat n) ->
    foreach (tp :: TProgram k ctx VCat) ->
    foreach (xs :: SSeq n (Fin k)) ->
    evalDRASPCat sn (decompileTP sk tp) xs :~: evalTPCat sn tp xs
decompileTPSoundCat sk sn tp xs = cong unTSCat (decompileTPSound sk sn tp xs)

-- | Corollary of 'decompileTPSound' for numerical-output Transformer Programs.
decompileTPSoundNum ::
    forall {k :: Nat} {n :: Nat} {ctx :: List VarTy}.
    foreach (sk :: SNat k) ->
    foreach (sn :: SNat n) ->
    foreach (tp :: TProgram k ctx VNum) ->
    foreach (xs :: SSeq n (Fin k)) ->
    evalDRASPNum sn (decompileTP sk tp) xs :~: evalTPNum sn tp xs
decompileTPSoundNum sk sn tp xs = cong unTSNum (decompileTPSound sk sn tp xs)

--------------------------------------------------------------------------------
-- 10. Core Theorem 2: Mechanized Length-Polymorphic RASP Benchmarks
--------------------------------------------------------------------------------

{- | RASP sequence reversal via the anti-diagonal selector @i + j = n - 1@
(Weiss et al. 2021, Section 3, Figure 4, Figure 10).
-}
raspReverse :: forall {a} {n :: Nat}. SNat n -> SSeq n a -> SSeq n a
raspReverse sn xs = aggregateFirstBOS (antiDiagSel sn) xs

-- | Row @i@ of @antiDiagSel (SS sm)@ equals the one-hot row at @revFin (SS sm) i@.
antiDiagRowOneHot ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (i :: Fin (Succ m)) ->
    sseqAt (antiDiagSel (SS sm)) i :~: oneHotRow (SS sm) (revFin (SS sm) i)
antiDiagRowOneHot sm i =
    sseqExt
        (SS sm)
        (sseqAt (antiDiagSel (SS sm)) i)
        (oneHotRow (SS sm) (revFin (SS sm) i))
        ( \j ->
            trans
                (selAtSelectPos (SS sm) PosAntiDiag (indices (SS sm)) (indices (SS sm)) i j)
                ( trans
                    (cong2 (antiDiagPred (SS sm)) (sseqAtIndices (SS sm) j) (sseqAtIndices (SS sm) i))
                    ( trans
                        (antiDiagEqRevFin sm i j)
                        (sym (sseqAtOneHotRow (SS sm) (revFin (SS sm) i) j))
                    )
                )
        )

-- | Non-empty helper for 'raspReversePointwise'.
raspReversePointwiseSucc ::
    forall {a} {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (xs :: SSeq (Succ m) a) ->
    foreach (i :: Fin (Succ m)) ->
    sseqAt (raspReverse (SS sm) xs) i :~: sseqAt xs (revFin (SS sm) i)
raspReversePointwiseSucc sm xs i =
    case aggregateFirstBOSNonEmpty (antiDiagSel (SS sm)) xs of
        Refl ->
            trans
                (sseqAtAggFirstRows (antiDiagSel (SS sm)) xs (sseqHead xs) i)
                ( trans
                    (cong (\row -> aggFirstRow row xs (sseqHead xs)) (antiDiagRowOneHot sm i))
                    (aggFirstOneHot (SS sm) (revFin (SS sm) i) xs (sseqHead xs))
                )

-- | Pointwise specification of 'raspReverse': output at @i@ is @xs[revFin sn i]@.
raspReversePointwise ::
    forall {a} {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (xs :: SSeq n a) ->
    foreach (i :: Fin n) ->
    sseqAt (raspReverse sn xs) i :~: sseqAt xs (revFin sn i)
raspReversePointwise SZ = \xs i -> case xs of VNil -> case i of {}
raspReversePointwise (SS sm) = \xs i -> raspReversePointwiseSucc sm xs i

-- | Involution theorem: @raspReverse sn (raspReverse sn xs) :~: xs@ for all lengths @n@.
raspReverseInvol ::
    forall {a} {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (xs :: SSeq n a) ->
    raspReverse sn (raspReverse sn xs) :~: xs
raspReverseInvol sn xs =
    sseqExt
        sn
        (raspReverse sn (raspReverse sn xs))
        xs
        ( \i ->
            trans
                (raspReversePointwise sn (raspReverse sn xs) i)
                ( trans
                    (raspReversePointwise sn xs (revFin sn i))
                    (cong (sseqAt xs) (revFinInvol sn i))
                )
        )

-- | RASP causal prefix width: @selector_width@ of @select (<=) indices indices@.
raspCausalWidth :: forall {n :: Nat}. SNat n -> SSeq n Nat
raspCausalWidth sn = selectorWidth (causalSel sn)

-- | Prefix boolean row with @i + 1@ leading 'True' entries and trailing 'False' entries.
causalRowVec :: forall {n :: Nat}. SNat n -> Fin n -> SSeq n Bool
causalRowVec SZ i = case i of {}
causalRowVec (SS m) FZ = VCons True (sreplicate m False)
causalRowVec (SS m) (FS j) = VCons True (causalRowVec m j)

-- | Reading @causalRowVec sn i@ at column @j@ equals @leFin j i@.
sseqAtCausalRowVec ::
    forall {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (i :: Fin n) ->
    foreach (j :: Fin n) ->
    sseqAt (causalRowVec sn i) j :~: leFin j i
sseqAtCausalRowVec SZ i _ = case i of {}
sseqAtCausalRowVec (SS _) FZ FZ = Refl
sseqAtCausalRowVec (SS m) FZ (FS j) = sseqAtReplicate m False j
sseqAtCausalRowVec (SS _) (FS _) FZ = Refl
sseqAtCausalRowVec (SS m) (FS i') (FS j') = sseqAtCausalRowVec m i' j'

-- | Count of 'True' entries in @causalRowVec sn i@ equals @Succ (finToNat i)@.
countCausalRowVec ::
    forall {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (i :: Fin n) ->
    countRow (causalRowVec sn i) :~: Succ (finToNat i)
countCausalRowVec SZ i = case i of {}
countCausalRowVec (SS m) FZ = cong Succ (countReplicateFalse m)
countCausalRowVec (SS m) (FS j) = cong Succ (countCausalRowVec m j)

-- | Row @i@ of @causalSel sn@ equals @causalRowVec sn i@.
causalSelRowEq ::
    forall {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (i :: Fin n) ->
    sseqAt (causalSel sn) i :~: causalRowVec sn i
causalSelRowEq SZ = \i -> case i of {}
causalSelRowEq (SS m) = \i ->
    sseqExt
        (SS m)
        (sseqAt (causalSel (SS m)) i)
        (causalRowVec (SS m) i)
        ( \j ->
            trans
                (selAtSelectPos (SS m) PosLe (indices (SS m)) (indices (SS m)) i j)
                ( trans
                    (cong2 leFin (sseqAtIndices (SS m) j) (sseqAtIndices (SS m) i))
                    (sym (sseqAtCausalRowVec (SS m) i j))
                )
        )

-- | Exact specification of 'raspCausalWidth': position @i@ has width @Succ (finToNat i)@.
raspCausalWidthSpec ::
    forall {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (i :: Fin n) ->
    sseqAt (raspCausalWidth sn) i :~: Succ (finToNat i)
raspCausalWidthSpec sn i =
    trans
        (sseqAtSelectorWidth (causalSel sn) i)
        ( trans
            (cong countRow (causalSelRowEq sn i))
            (countCausalRowVec sn i)
        )

-- | RASP strict causal prefix width: @selector_width@ of @select (<) indices indices@.
raspStrictCausalWidth :: forall {n :: Nat}. SNat n -> SSeq n Nat
raspStrictCausalWidth sn = selectorWidth (strictCausalSel sn)

-- | Strict prefix boolean row with @i@ leading 'True' entries and trailing 'False' entries.
strictCausalRowVec :: forall {n :: Nat}. SNat n -> Fin n -> SSeq n Bool
strictCausalRowVec SZ i = case i of {}
strictCausalRowVec (SS m) FZ = VCons False (sreplicate m False)
strictCausalRowVec (SS m) (FS j) = VCons True (strictCausalRowVec m j)

-- | Reading @strictCausalRowVec sn i@ at column @j@ equals @ltFin j i@.
sseqAtStrictCausalRowVec ::
    forall {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (i :: Fin n) ->
    foreach (j :: Fin n) ->
    sseqAt (strictCausalRowVec sn i) j :~: ltFin j i
sseqAtStrictCausalRowVec SZ i _ = case i of {}
sseqAtStrictCausalRowVec (SS _) FZ FZ = Refl
sseqAtStrictCausalRowVec (SS m) FZ (FS j) = sseqAtReplicate m False j
sseqAtStrictCausalRowVec (SS _) (FS _) FZ = Refl
sseqAtStrictCausalRowVec (SS m) (FS i') (FS j') = sseqAtStrictCausalRowVec m i' j'

-- | Count of 'True' entries in @strictCausalRowVec sn i@ equals @finToNat i@.
countStrictCausalRowVec ::
    forall {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (i :: Fin n) ->
    countRow (strictCausalRowVec sn i) :~: finToNat i
countStrictCausalRowVec SZ i = case i of {}
countStrictCausalRowVec (SS m) FZ = countReplicateFalse m
countStrictCausalRowVec (SS m) (FS j) = cong Succ (countStrictCausalRowVec m j)

-- | Row @i@ of @strictCausalSel sn@ equals @strictCausalRowVec sn i@.
strictCausalSelRowEq ::
    forall {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (i :: Fin n) ->
    sseqAt (strictCausalSel sn) i :~: strictCausalRowVec sn i
strictCausalSelRowEq SZ = \i -> case i of {}
strictCausalSelRowEq (SS m) = \i ->
    sseqExt
        (SS m)
        (sseqAt (strictCausalSel (SS m)) i)
        (strictCausalRowVec (SS m) i)
        ( \j ->
            trans
                (selAtSelectPos (SS m) PosLt (indices (SS m)) (indices (SS m)) i j)
                ( trans
                    (cong2 ltFin (sseqAtIndices (SS m) j) (sseqAtIndices (SS m) i))
                    (sym (sseqAtStrictCausalRowVec (SS m) i j))
                )
        )

-- | Exact specification of 'raspStrictCausalWidth': position @i@ has width @finToNat i@.
raspStrictCausalWidthSpec ::
    forall {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (i :: Fin n) ->
    sseqAt (raspStrictCausalWidth sn) i :~: finToNat i
raspStrictCausalWidthSpec sn i =
    trans
        (sseqAtSelectorWidth (strictCausalSel sn) i)
        ( trans
            (cong countRow (strictCausalSelRowEq sn i))
            (countStrictCausalRowVec sn i)
        )

{- | RASP token histogram parameterized by a token equality test
(Weiss et al. 2021, Section 3, Figure 5, Figure 11).
-}
raspHistWith :: forall {a} {n :: Nat}. (a -> a -> Bool) -> SSeq n a -> SSeq n Nat
raspHistWith eqA xs = selectorWidth (eqSel eqA xs)

-- | RASP token histogram for natural-number tokens.
raspHistNat :: forall {n :: Nat}. SSeq n Nat -> SSeq n Nat
raspHistNat xs = raspHistWith eqNat xs

-- | RASP token histogram for finite categorical tokens in @Fin k@.
raspHistFin :: forall {k :: Nat} {n :: Nat}. SSeq n (Fin k) -> SSeq n Nat
raspHistFin xs = raspHistWith eqFin xs

-- | Lower bound: every position in a histogram has frequency at least 1.
raspHistGeOne ::
    forall {a} {n :: Nat}.
    foreach (eqA :: a -> a -> Bool) ->
    (foreach (x :: a) -> eqA x x :~: True) ->
    foreach (xs :: SSeq n a) ->
    foreach (i :: Fin n) ->
    LE (Succ Zero) (sseqAt (raspHistWith eqA xs) i)
raspHistGeOne eqA eqRefl xs i =
    case sym (sseqAtSelectorWidth (eqSel eqA xs) i) of
        Refl ->
            countRowGeOne
                (sseqAt (eqSel eqA xs) i)
                i
                (trans (selAtSelect eqA xs xs i i) (eqRefl (sseqAt xs i)))

-- | Upper bound: every position in a histogram has frequency at most @n@.
raspHistUpperBound ::
    forall {a} {n :: Nat}.
    foreach (eqA :: a -> a -> Bool) ->
    foreach (sn :: SNat n) ->
    foreach (xs :: SSeq n a) ->
    foreach (i :: Fin n) ->
    LE (sseqAt (raspHistWith eqA xs) i) n
raspHistUpperBound eqA sn xs i =
    case sym (sseqAtSelectorWidth (eqSel eqA xs) i) of
        Refl -> countRowLeLen sn (sseqAt (eqSel eqA xs) i)

-- | Selecting equal elements in a constant stream produces an all-true row.
selectRowConstTrue ::
    forall {a} {n :: Nat}.
    foreach (eqA :: a -> a -> Bool) ->
    (foreach (x :: a) -> eqA x x :~: True) ->
    foreach (sn :: SNat n) ->
    foreach (c :: a) ->
    selectRow eqA (sreplicate sn c) c :~: sreplicate sn True
selectRowConstTrue _ _ SZ _ = Refl
selectRowConstTrue eqA eqRefl (SS m) c =
    cong2 VCons (eqRefl c) (selectRowConstTrue eqA eqRefl m c)

-- | Constant-sequence theorem: every position in @sreplicate sn c@ has histogram count @n@.
raspHistConst ::
    forall {a} {n :: Nat}.
    foreach (eqA :: a -> a -> Bool) ->
    (foreach (x :: a) -> eqA x x :~: True) ->
    foreach (sn :: SNat n) ->
    foreach (c :: a) ->
    foreach (i :: Fin n) ->
    sseqAt (raspHistWith eqA (sreplicate sn c)) i :~: n
raspHistConst eqA eqRefl sn c i =
    trans
        (sseqAtSelectorWidth (eqSel eqA (sreplicate sn c)) i)
        ( trans
            ( cong
                countRow
                ( trans
                    (sseqAtSelect eqA (sreplicate sn c) (sreplicate sn c) i)
                    ( trans
                        (cong (selectRow eqA (sreplicate sn c)) (sseqAtReplicate sn c i))
                        (selectRowConstTrue eqA eqRefl sn c)
                    )
                )
            )
            (countReplicateTrue sn)
        )

-- | Congruence theorem: equal tokens at two positions receive identical histogram counts.
raspHistMatch ::
    forall {a} {n :: Nat}.
    foreach (eqA :: a -> a -> Bool) ->
    foreach (xs :: SSeq n a) ->
    foreach (i :: Fin n) ->
    foreach (j :: Fin n) ->
    sseqAt xs i :~: sseqAt xs j ->
    sseqAt (raspHistWith eqA xs) i :~: sseqAt (raspHistWith eqA xs) j
raspHistMatch eqA xs i j eqTok =
    trans
        (sseqAtSelectorWidth (eqSel eqA xs) i)
        ( trans
            ( cong
                countRow
                ( trans
                    (sseqAtSelect eqA xs xs i)
                    ( trans
                        (cong (selectRow eqA xs) eqTok)
                        (sym (sseqAtSelect eqA xs xs j))
                    )
                )
            )
            (sym (sseqAtSelectorWidth (eqSel eqA xs) j))
        )

-- | Lower bound for natural-token histograms: every position has count at least 1.
raspHistNatGeOne ::
    forall {n :: Nat}.
    foreach (xs :: SSeq n Nat) ->
    foreach (i :: Fin n) ->
    LE (Succ Zero) (sseqAt (raspHistNat xs) i)
raspHistNatGeOne xs i = raspHistGeOne eqNat eqNatRefl xs i

-- | Constant-sequence theorem for natural-token histograms.
raspHistNatConst ::
    forall {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (c :: Nat) ->
    foreach (i :: Fin n) ->
    sseqAt (raspHistNat (sreplicate sn c)) i :~: n
raspHistNatConst sn c i = raspHistConst eqNat eqNatRefl sn c i

-- | Lower bound for categorical-token histograms: every position has count at least 1.
raspHistFinGeOne ::
    forall {k :: Nat} {n :: Nat}.
    foreach (xs :: SSeq n (Fin k)) ->
    foreach (i :: Fin n) ->
    LE (Succ Zero) (sseqAt (raspHistFin xs) i)
raspHistFinGeOne xs i = raspHistGeOne eqFin eqFinRefl xs i

-- | Constant-sequence theorem for categorical-token histograms.
raspHistFinConst ::
    forall {k :: Nat} {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (c :: Fin k) ->
    foreach (i :: Fin n) ->
    sseqAt (raspHistFin (sreplicate sn c)) i :~: n
raspHistFinConst sn c i = raspHistConst eqFin eqFinRefl sn c i

--------------------------------------------------------------------------------
-- 11. Explicit Discrete Transformer Programs and End-to-End Proofs
--------------------------------------------------------------------------------

-- | One-layer discrete Transformer Program implementing sequence reversal.
tpReverse :: forall {k :: Nat}. SNat k -> TProgram k (VCat : InitCtx) VCat
tpReverse SZ =
    MkTProgram
        (TLSnoc TLNil (TPosCatAttnHead (VThere (VThere VHere)) (VThere (VThere VHere)) VHere PosAntiDiag BiDir CatFirst))
        VHere
tpReverse (SS _) =
    MkTProgram
        (TLSnoc TLNil (TPosCatAttnHead (VThere (VThere VHere)) (VThere (VThere VHere)) VHere PosAntiDiag BiDir CatFirst))
        VHere

-- | The decompiled 'tpReverse' DRASP program matches 'raspReverse' for all @k@ and @n@.
tpReverseDecompiledEq ::
    forall {k :: Nat} {n :: Nat}.
    foreach (sk :: SNat k) ->
    foreach (sn :: SNat n) ->
    foreach (xs :: SSeq n (Fin k)) ->
    evalDRASPCat sn (decompileTP sk (tpReverse sk)) xs :~: raspReverse sn xs
tpReverseDecompiledEq SZ SZ VNil = Refl
tpReverseDecompiledEq SZ (SS _) _ = Refl
tpReverseDecompiledEq (SS _) SZ VNil = Refl
tpReverseDecompiledEq (SS _) (SS _) _ = Refl

-- | End-to-end specification of 'tpReverse' derived through 'decompileTPSoundCat'.
tpReverseSpec ::
    forall {k :: Nat} {n :: Nat}.
    foreach (sk :: SNat k) ->
    foreach (sn :: SNat n) ->
    foreach (xs :: SSeq n (Fin k)) ->
    evalTPCat sn (tpReverse sk) xs :~: raspReverse sn xs
tpReverseSpec sk sn xs =
    trans (sym (decompileTPSoundCat sk sn (tpReverse sk) xs)) (tpReverseDecompiledEq sk sn xs)

-- | Pointwise specification of 'tpReverse' for all sequence lengths @n@.
tpReversePointwise ::
    forall {k :: Nat} {n :: Nat}.
    foreach (sk :: SNat k) ->
    foreach (sn :: SNat n) ->
    foreach (xs :: SSeq n (Fin k)) ->
    foreach (i :: Fin n) ->
    sseqAt (evalTPCat sn (tpReverse sk) xs) i :~: sseqAt xs (revFin sn i)
tpReversePointwise sk sn xs i =
    trans (cong (\s -> sseqAt s i) (tpReverseSpec sk sn xs)) (raspReversePointwise sn xs i)

-- | Involution theorem for the trained discrete Transformer Program 'tpReverse'.
tpReverseInvol ::
    forall {k :: Nat} {n :: Nat}.
    foreach (sk :: SNat k) ->
    foreach (sn :: SNat n) ->
    foreach (xs :: SSeq n (Fin k)) ->
    evalTPCat sn (tpReverse sk) (evalTPCat sn (tpReverse sk) xs) :~: xs
tpReverseInvol sk sn xs =
    trans
        (cong (evalTPCat sn (tpReverse sk)) (tpReverseSpec sk sn xs))
        (trans (tpReverseSpec sk sn (raspReverse sn xs)) (raspReverseInvol sn xs))

{- | One-layer discrete Transformer Program implementing token histograms via
the identity predicate matrix @I_k@ and frozen @ones@ (Friedman et al. 2023,
Section 3.3, Appendix A.2, Figure 8).
-}
tpHist :: forall {k :: Nat}. SNat k -> TProgram k (VNum : InitCtx) VNum
tpHist SZ =
    MkTProgram
        (TLSnoc TLNil (TWidthAttnHead VHere VHere (eqPredTable SZ) BiDir))
        VHere
tpHist (SS m) =
    MkTProgram
        (TLSnoc TLNil (TWidthAttnHead VHere VHere (eqPredTable (SS m)) BiDir))
        VHere

-- | The decompiled 'tpHist' DRASP program matches 'raspHistFin' for all @k@ and @n@.
tpHistDecompiledEq ::
    forall {k :: Nat} {n :: Nat}.
    foreach (sk :: SNat k) ->
    foreach (sn :: SNat n) ->
    foreach (xs :: SSeq n (Fin k)) ->
    evalDRASPNum sn (decompileTP sk (tpHist sk)) xs :~: raspHistFin xs
tpHistDecompiledEq SZ = \_ xs ->
    trans
        (cong (\rp -> selectorWidth (selectRaspPred rp xs xs)) (decompilePredEqTable SZ))
        (cong selectorWidth (selectRaspPredEqFin xs xs))
tpHistDecompiledEq (SS m) = \_ xs ->
    trans
        (cong (\rp -> selectorWidth (selectRaspPred rp xs xs)) (decompilePredEqTable (SS m)))
        (cong selectorWidth (selectRaspPredEqFin xs xs))

-- | End-to-end specification of 'tpHist' derived through 'decompileTPSoundNum'.
tpHistSpec ::
    forall {k :: Nat} {n :: Nat}.
    foreach (sk :: SNat k) ->
    foreach (sn :: SNat n) ->
    foreach (xs :: SSeq n (Fin k)) ->
    evalTPNum sn (tpHist sk) xs :~: raspHistFin xs
tpHistSpec sk sn xs =
    trans (sym (decompileTPSoundNum sk sn (tpHist sk) xs)) (tpHistDecompiledEq sk sn xs)

-- | End-to-end lower bound for 'tpHist': every output frequency is at least 1.
tpHistGeOne ::
    forall {k :: Nat} {n :: Nat}.
    foreach (sk :: SNat k) ->
    foreach (sn :: SNat n) ->
    foreach (xs :: SSeq n (Fin k)) ->
    foreach (i :: Fin n) ->
    LE (Succ Zero) (sseqAt (evalTPNum sn (tpHist sk) xs) i)
tpHistGeOne sk sn xs i =
    case sym (cong (\s -> sseqAt s i) (tpHistSpec sk sn xs)) of
        Refl -> raspHistFinGeOne xs i

-- | End-to-end constant-sequence theorem for 'tpHist'.
tpHistConst ::
    forall {k :: Nat} {n :: Nat}.
    foreach (sk :: SNat k) ->
    foreach (sn :: SNat n) ->
    foreach (c :: Fin k) ->
    foreach (i :: Fin n) ->
    sseqAt (evalTPNum sn (tpHist sk) (sreplicate sn c)) i :~: n
tpHistConst sk sn c i =
    trans
        (cong (\s -> sseqAt s i) (tpHistSpec sk sn (sreplicate sn c)))
        (raspHistFinConst sn c i)

-- | One-layer discrete Transformer Program computing causal prefix widths.
tpCausalWidth :: forall {k :: Nat}. SNat k -> TProgram k (VNum : InitCtx) VNum
tpCausalWidth SZ =
    MkTProgram
        (TLSnoc TLNil (TPosWidthAttnHead (VThere (VThere VHere)) (VThere (VThere VHere)) PosLe BiDir))
        VHere
tpCausalWidth (SS _) =
    MkTProgram
        (TLSnoc TLNil (TPosWidthAttnHead (VThere (VThere VHere)) (VThere (VThere VHere)) PosLe BiDir))
        VHere

-- | The decompiled 'tpCausalWidth' DRASP program matches 'raspCausalWidth'.
tpCausalWidthDecompiledEq ::
    forall {k :: Nat} {n :: Nat}.
    foreach (sk :: SNat k) ->
    foreach (sn :: SNat n) ->
    foreach (xs :: SSeq n (Fin k)) ->
    evalDRASPNum sn (decompileTP sk (tpCausalWidth sk)) xs :~: raspCausalWidth sn
tpCausalWidthDecompiledEq SZ SZ VNil = Refl
tpCausalWidthDecompiledEq SZ (SS _) _ = Refl
tpCausalWidthDecompiledEq (SS _) SZ VNil = Refl
tpCausalWidthDecompiledEq (SS _) (SS _) _ = Refl

-- | End-to-end length-polymorphic specification of 'tpCausalWidth' via 'decompileTPSoundNum'.
tpCausalWidthSpec ::
    forall {k :: Nat} {n :: Nat}.
    foreach (sk :: SNat k) ->
    foreach (sn :: SNat n) ->
    foreach (xs :: SSeq n (Fin k)) ->
    foreach (i :: Fin n) ->
    sseqAt (evalTPNum sn (tpCausalWidth sk) xs) i :~: Succ (finToNat i)
tpCausalWidthSpec sk sn xs i =
    trans
        (cong (\s -> sseqAt s i) (trans (sym (decompileTPSoundNum sk sn (tpCausalWidth sk) xs)) (tpCausalWidthDecompiledEq sk sn xs)))
        (raspCausalWidthSpec sn i)

{- | Two-layer discrete Transformer Program combining a causal previous-token
attention head with a 1-ary categorical MLP lookup table.
-}
tpPrevShift :: forall {k :: Nat}. SNat k -> Vec (Fin k) k -> TProgram k (VCat : VCat : InitCtx) VCat
tpPrevShift SZ mlpTbl =
    MkTProgram
        ( TLSnoc
            (TLSnoc TLNil (TPosCatAttnHead (VThere (VThere VHere)) (VThere (VThere VHere)) VHere PosPrev Causal CatNearestLeft))
            (TCatMLP1 VHere mlpTbl)
        )
        VHere
tpPrevShift (SS _) mlpTbl =
    MkTProgram
        ( TLSnoc
            (TLSnoc TLNil (TPosCatAttnHead (VThere (VThere VHere)) (VThere (VThere VHere)) VHere PosPrev Causal CatNearestLeft))
            (TCatMLP1 VHere mlpTbl)
        )
        VHere

-- | Weakening a position satisfies @weakenFin j <= FS j@.
leFinWeakenSucc :: forall {m :: Nat}. foreach (j :: Fin m) -> leFin (weakenFin j) (FS j) :~: True
leFinWeakenSucc FZ = Refl
leFinWeakenSucc (FS j') = leFinWeakenSucc j'

-- | Helper: @andBool b (eqFin kPos target) :~: eqFin kPos target@ when @b = True@ at @kPos = target@.
andEqTargetAt ::
    forall {n :: Nat}.
    foreach (b :: Bool) ->
    foreach (kPos :: Fin n) ->
    foreach (target :: Fin n) ->
    (kPos :~: target -> b :~: True) ->
    andBool b (eqFin kPos target) :~: eqFin kPos target
andEqTargetAt b kPos target h = go (eqFin kPos target) Refl
  where
    go :: foreach (e :: Bool) -> eqFin kPos target :~: e -> andBool b e :~: e
    go True eq =
        case h (eqFinSound kPos target eq) of
            Refl -> Refl
    go False _ = andBoolFalseR b

-- | Row @FZ@ of the causal previous-token selector is all-'False'.
prevRowZeroFalse ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    sseqAt (selAnd (causalSel (SS sm)) (maskSel Causal (SS sm) (selectPos (SS sm) PosPrev (indices (SS sm)) (indices (SS sm))))) FZ
        :~: sreplicate (SS sm) False
prevRowZeroFalse sm =
    let sPrev = selectPos (SS sm) PosPrev (indices (SS sm)) (indices (SS sm))
        sMask = maskSel Causal (SS sm) sPrev
        sFull = selAnd (causalSel (SS sm)) sMask
     in sseqExt
            (SS sm)
            (sseqAt sFull FZ)
            (sreplicate (SS sm) False)
            ( \kPos ->
                let pFalse :: selAt sPrev FZ kPos :~: False
                    pFalse =
                        trans
                            (selAtSelectPos (SS sm) PosPrev (indices (SS sm)) (indices (SS sm)) FZ kPos)
                            (cong (eqNat (Succ (finToNat (sseqAt (indices (SS sm)) kPos)))) (cong finToNat (sseqAtIndices (SS sm) FZ)))
                    mFalse :: selAt sMask FZ kPos :~: False
                    mFalse =
                        trans
                            (cong (\r -> sseqAt r kPos) (sseqAtSelAnd (causalSel (SS sm)) sPrev FZ))
                            ( trans
                                (sseqAtSelAndRow (sseqAt (causalSel (SS sm)) FZ) (sseqAt sPrev FZ) kPos)
                                ( trans
                                    (cong (andBool (selAt (causalSel (SS sm)) FZ kPos)) pFalse)
                                    (andBoolFalseR (selAt (causalSel (SS sm)) FZ kPos))
                                )
                            )
                    fFalse :: selAt sFull FZ kPos :~: False
                    fFalse =
                        trans
                            (cong (\r -> sseqAt r kPos) (sseqAtSelAnd (causalSel (SS sm)) sMask FZ))
                            ( trans
                                (sseqAtSelAndRow (sseqAt (causalSel (SS sm)) FZ) (sseqAt sMask FZ) kPos)
                                ( trans
                                    (cong (andBool (selAt (causalSel (SS sm)) FZ kPos)) mFalse)
                                    (andBoolFalseR (selAt (causalSel (SS sm)) FZ kPos))
                                )
                            )
                 in trans fFalse (sym (sseqAtReplicate (SS sm) False kPos))
            )

-- | Row @FS j@ of the causal previous-token selector is one-hot at @weakenFin j@.
prevRowSuccOneHot ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (j :: Fin m) ->
    sseqAt (selAnd (causalSel (SS sm)) (maskSel Causal (SS sm) (selectPos (SS sm) PosPrev (indices (SS sm)) (indices (SS sm))))) (FS j)
        :~: oneHotRow (SS sm) (weakenFin j)
prevRowSuccOneHot sm j =
    let sPrev = selectPos (SS sm) PosPrev (indices (SS sm)) (indices (SS sm))
        sMask = maskSel Causal (SS sm) sPrev
        sFull = selAnd (causalSel (SS sm)) sMask
     in sseqExt
            (SS sm)
            (sseqAt sFull (FS j))
            (oneHotRow (SS sm) (weakenFin j))
            ( \kPos ->
                let cEq :: selAt (causalSel (SS sm)) (FS j) kPos :~: leFin kPos (FS j)
                    cEq =
                        trans
                            (selAtSelectPos (SS sm) PosLe (indices (SS sm)) (indices (SS sm)) (FS j) kPos)
                            (cong2 leFin (sseqAtIndices (SS sm) kPos) (sseqAtIndices (SS sm) (FS j)))
                    pEq :: selAt sPrev (FS j) kPos :~: eqFin kPos (weakenFin j)
                    pEq =
                        trans
                            (selAtSelectPos (SS sm) PosPrev (indices (SS sm)) (indices (SS sm)) (FS j) kPos)
                            ( trans
                                (cong2 (evalPosPred (SS sm) PosPrev) (sseqAtIndices (SS sm) kPos) (sseqAtIndices (SS sm) (FS j)))
                                ( case finToNatWeaken j of
                                    Refl -> sym (finEqNat kPos (weakenFin j))
                                )
                            )
                    cAtTarget :: kPos :~: weakenFin j -> selAt (causalSel (SS sm)) (FS j) kPos :~: True
                    cAtTarget Refl = trans cEq (leFinWeakenSucc j)
                    mEq :: selAt sMask (FS j) kPos :~: eqFin kPos (weakenFin j)
                    mEq =
                        trans
                            (cong (\r -> sseqAt r kPos) (sseqAtSelAnd (causalSel (SS sm)) sPrev (FS j)))
                            ( trans
                                (sseqAtSelAndRow (sseqAt (causalSel (SS sm)) (FS j)) (sseqAt sPrev (FS j)) kPos)
                                ( trans
                                    (cong (andBool (selAt (causalSel (SS sm)) (FS j) kPos)) pEq)
                                    (andEqTargetAt (selAt (causalSel (SS sm)) (FS j) kPos) kPos (weakenFin j) cAtTarget)
                                )
                            )
                    fEq :: selAt sFull (FS j) kPos :~: eqFin kPos (weakenFin j)
                    fEq =
                        trans
                            (cong (\r -> sseqAt r kPos) (sseqAtSelAnd (causalSel (SS sm)) sMask (FS j)))
                            ( trans
                                (sseqAtSelAndRow (sseqAt (causalSel (SS sm)) (FS j)) (sseqAt sMask (FS j)) kPos)
                                ( trans
                                    (cong (andBool (selAt (causalSel (SS sm)) (FS j) kPos)) mEq)
                                    (andEqTargetAt (selAt (causalSel (SS sm)) (FS j) kPos) kPos (weakenFin j) cAtTarget)
                                )
                            )
                 in trans fEq (sym (sseqAtOneHotRow (SS sm) (weakenFin j) kPos))
            )

-- | Non-empty alphabet helper for 'tpPrevShiftSpecZero'.
tpPrevShiftSpecZeroSucc ::
    forall {k' :: Nat} {m :: Nat}.
    foreach (sk' :: SNat k') ->
    foreach (mlpTbl :: Vec (Fin (Succ k')) (Succ k')) ->
    foreach (sm :: SNat m) ->
    foreach (xs :: SSeq (Succ m) (Fin (Succ k'))) ->
    sseqAt (evalTPCat (SS sm) (tpPrevShift (SS sk') mlpTbl) xs) FZ :~: lookupTable1 mlpTbl (sseqAt xs FZ)
tpPrevShiftSpecZeroSucc sk' mlpTbl sm xs =
    let sMask = maskSel Causal (SS sm) (selectPos (SS sm) PosPrev (indices (SS sm)) (indices (SS sm)))
        sFull = selAnd (causalSel (SS sm)) sMask
     in case decompileTPSoundCat (SS sk') (SS sm) (tpPrevShift (SS sk') mlpTbl) xs of
            Refl ->
                case aggregateNearestLeftBOSNonEmpty sm sMask xs of
                    Refl ->
                        trans
                            (sseqAtRaspMapTable1 mlpTbl (aggLastRows sFull xs (sseqHead xs)) FZ)
                            ( cong
                                (lookupTable1 mlpTbl)
                                ( trans
                                    (sseqAtAggLastRows sFull xs (sseqHead xs) FZ)
                                    ( trans
                                        (cong (\row -> fromMaybeVal (sseqHead xs) (aggLastMaybe row xs)) (prevRowZeroFalse sm))
                                        ( trans
                                            (aggLastReplicateFalse (SS sm) xs (sseqHead xs))
                                            (sseqHeadEqAtFZ xs)
                                        )
                                    )
                                )
                            )

-- | First element 'sseqHead' equals @sseqAt xs FZ@.
sseqHeadEqAtFZ :: forall {a} {m :: Nat}. foreach (xs :: SSeq (Succ m) a) -> sseqHead xs :~: sseqAt xs FZ
sseqHeadEqAtFZ (VCons _ _) = Refl

-- | At position 0, 'tpPrevShift' selects nothing, falls back to BOS @xs[0]@, and applies @mlpTbl@.
tpPrevShiftSpecZero ::
    forall {k :: Nat} {m :: Nat}.
    foreach (sk :: SNat k) ->
    foreach (mlpTbl :: Vec (Fin k) k) ->
    foreach (sm :: SNat m) ->
    foreach (xs :: SSeq (Succ m) (Fin k)) ->
    sseqAt (evalTPCat (SS sm) (tpPrevShift sk mlpTbl) xs) FZ :~: lookupTable1 mlpTbl (sseqAt xs FZ)
tpPrevShiftSpecZero SZ = \_ _ xs -> case xs of VCons x0 _ -> case x0 of {}
tpPrevShiftSpecZero (SS sk') = \mlpTbl sm xs -> tpPrevShiftSpecZeroSucc sk' mlpTbl sm xs

-- | Non-empty alphabet helper for 'tpPrevShiftSpecSucc'.
tpPrevShiftSpecSuccHelper ::
    forall {k' :: Nat} {m :: Nat}.
    foreach (sk' :: SNat k') ->
    foreach (mlpTbl :: Vec (Fin (Succ k')) (Succ k')) ->
    foreach (sm :: SNat m) ->
    foreach (xs :: SSeq (Succ m) (Fin (Succ k'))) ->
    foreach (j :: Fin m) ->
    sseqAt (evalTPCat (SS sm) (tpPrevShift (SS sk') mlpTbl) xs) (FS j)
        :~: lookupTable1 mlpTbl (sseqAt xs (weakenFin j))
tpPrevShiftSpecSuccHelper sk' mlpTbl sm xs j =
    let sMask = maskSel Causal (SS sm) (selectPos (SS sm) PosPrev (indices (SS sm)) (indices (SS sm)))
        sFull = selAnd (causalSel (SS sm)) sMask
     in case decompileTPSoundCat (SS sk') (SS sm) (tpPrevShift (SS sk') mlpTbl) xs of
            Refl ->
                case aggregateNearestLeftBOSNonEmpty sm sMask xs of
                    Refl ->
                        trans
                            (sseqAtRaspMapTable1 mlpTbl (aggLastRows sFull xs (sseqHead xs)) (FS j))
                            ( cong
                                (lookupTable1 mlpTbl)
                                ( trans
                                    (sseqAtAggLastRows sFull xs (sseqHead xs) (FS j))
                                    ( trans
                                        (cong (\row -> fromMaybeVal (sseqHead xs) (aggLastMaybe row xs)) (prevRowSuccOneHot sm j))
                                        (aggLastOneHot (SS sm) (weakenFin j) xs (sseqHead xs))
                                    )
                                )
                            )

-- | At position @FS j@, 'tpPrevShift' copies @xs[weakenFin j]@ and applies @mlpTbl@.
tpPrevShiftSpecSucc ::
    forall {k :: Nat} {m :: Nat}.
    foreach (sk :: SNat k) ->
    foreach (mlpTbl :: Vec (Fin k) k) ->
    foreach (sm :: SNat m) ->
    foreach (xs :: SSeq (Succ m) (Fin k)) ->
    foreach (j :: Fin m) ->
    sseqAt (evalTPCat (SS sm) (tpPrevShift sk mlpTbl) xs) (FS j)
        :~: lookupTable1 mlpTbl (sseqAt xs (weakenFin j))
tpPrevShiftSpecSucc SZ = \_ _ xs _ -> case xs of VCons x0 _ -> case x0 of {}
tpPrevShiftSpecSucc (SS sk') = \mlpTbl sm xs j -> tpPrevShiftSpecSuccHelper sk' mlpTbl sm xs j

{- | Two-layer discrete Transformer Program combining a categorical attention
head (arbitrary predicate matrix) with a 2-input categorical MLP lookup table
(Friedman et al. 2023, Section 3.3 and Figure 9).
-}
tpPairLookup ::
    forall {k :: Nat}.
    SNat k ->
    PredTable k ->
    MaskMode ->
    CatAggKind ->
    Vec (Vec (Fin k) k) k ->
    TProgram k (VCat : VCat : InitCtx) VCat
tpPairLookup _ predTbl mask agg mlp2Tbl =
    MkTProgram
        ( TLSnoc
            (TLSnoc TLNil (TCatAttnHead VHere VHere VHere predTbl mask agg))
            (TCatMLP2 (VThere VHere) VHere mlp2Tbl)
        )
        VHere

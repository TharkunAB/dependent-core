{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Verified forward Tracr-style compilation from length-indexed DRASP to
discrete Transformer Programs, length-polymorphic Dyck-1 and induction-head
proofs, and structured checkpoint export.

See Note [Verified Tracr forward compilation and bidirectional bridge],
Note [Length-polymorphic Dyck-1 verification], and Note [Two-layer induction
head associative recall].
-}
module Data.Transformer.RASP.Tracr.Dependent (
    -- * Verified forward Tracr-style compiler (DRASP -> TProgram)
    compileRaspPred (..),
    compileStepToTP (..),
    compileLayersToTP (..),
    compileDRASPToTP (..),
    evalCompileRaspPred,
    selectCompilePredEq,
    compilePredEqTable,
    compileDecompilePredTable,
    compileStepSound,
    compileLayersSound,
    compileToTPSound,
    compileToTPSoundCat,
    compileToTPSoundNum,
    compileDecompileStepId,
    compileDecompileLayersId,
    compileDecompileTPId,
    tpRoundTripSem,
    draspRoundTripSem,

    -- * Dyck-1 balanced parentheses (RASP, compiled Transformer Program, and stack spec)
    DyckAlph,
    tokOpen (..),
    tokClose (..),
    DyckPTF (..),
    isDyckT (..),
    ifEqPTF (..),
    classifyPTF (..),
    zipLtNat (..),
    selectKeyFlag (..),
    causalFlagCount (..),
    zipClassifyPTF (..),
    constKeyRaspPred (..),
    draspTokCount (..),
    tpTokCount (..),
    dyck1PTFBody (..),
    raspDyck1PTF (..),
    tpDyck1PTF (..),
    raspDyck1 (..),
    tpDyck1 (..),
    StackState (..),
    stepStack (..),
    runStack (..),
    runStackPrefix (..),
    stateToPTF (..),
    dyck1PrefixRef (..),
    isDyck1Ref (..),
    countTokPrefix (..),
    countTruePrefix (..),
    draspTokCountSpec,
    tpTokCountSpec,
    tpDyck1PTFEqRasp,
    tpDyck1EqRasp,
    raspDyck1PTFCorrect,
    tpDyck1PTFCorrect,
    raspDyck1Correct,
    tpDyck1Correct,

    -- * Two-layer induction head (in-context key-value associative recall)
    draspInductionHead (..),
    tpInductionHead (..),
    prevTokStream (..),
    decompileInductionHeadEq,
    compileInductionHeadEq,
    prevTokAtZero,
    prevTokAtSucc,
    aggLastMaybeLastTrue,
    tpInductionHeadRecall,

    -- * Structured checkpoint IR for human-readable Dependent Haskell and S-expression export
    SlotName (..),
    EmitPred (..),
    EmitStmt (..),
    EmitProgram (..),
    draspDepth (..),
    listLen (..),
    appendList (..),
    finVecToNats (..),
    finMatToNats (..),
    finListToNats (..),
    rulesToNats (..),
    emitPredOf (..),
    resolveBaseSlot1 (..),
    resolveBaseSlot (..),
    resolveSlot (..),
    toEmitStmt (..),
    toEmitStmts (..),
    toEmitProgram (..),
    emitStmtCountEq,
) where

import Data.Fin.Dependent (Fin (..), finToNat (..), weakenFin (..))
import Data.Nat.Dependent (Nat (..), eqNat (..), plus (..))
import Data.Nat.Dependent.Properties (plusSucc, plusZero)
import Data.Transformer.RASP.Dependent (
    CatAggKind (..),
    DRASPLayers (..),
    DRASPProg (..),
    DRASPStep (..),
    InitCtx,
    MaskMode (..),
    MaybeVal (..),
    PosPred (..),
    PredTable,
    RaspCatPred (..),
    ResStream (..),
    SNat (..),
    SSeq,
    Selector,
    TLayers (..),
    TProgram (..),
    TStep (..),
    VarIx (..),
    VarTy (..),
    addIfBool (..),
    aggLastMaybe (..),
    aggLastRows (..),
    aggSumRow (..),
    aggSumRows (..),
    aggregateCatBOS (..),
    aggregateNearestLeftBOS (..),
    andBool (..),
    causalSel (..),
    countRow (..),
    decompileLayers (..),
    decompilePredEqTable,
    decompilePredSound,
    decompilePredTable (..),
    decompileStep (..),
    decompileTP (..),
    decompileTPSound,
    decompileTPSoundCat,
    dotOnesEqCountRow,
    eqFin (..),
    eqFinRefl,
    eqFinSound,
    eqPredTable (..),
    evalDRASP (..),
    evalDRASPCat (..),
    evalDRASPLayers (..),
    evalDRASPNum (..),
    evalDRASPStep (..),
    evalEqPredTable,
    evalPosPred (..),
    evalPredTable (..),
    evalRaspCatPred (..),
    evalTLayers (..),
    evalTP (..),
    evalTPCat (..),
    evalTPNum (..),
    evalTStep (..),
    finEqNat,
    finToNatWeaken,
    fromMaybeVal (..),
    fromSNat (..),
    indices (..),
    leFin (..),
    ltFin (..),
    ltNat (..),
    maskSel (..),
    maxFin (..),
    oneHotRow (..),
    raspMapTable1 (..),
    raspZipTable2 (..),
    readCat (..),
    readNum (..),
    readPos (..),
    readTyped (..),
    selAnd (..),
    selAndRow (..),
    selAt (..),
    selectPos (..),
    selectPosRow (..),
    selectPredTable (..),
    selectPredTableRow (..),
    selectRaspPred (..),
    selectRaspPredRow (..),
    selectorWidth (..),
    sreplicate (..),
    sseqAt (..),
    sseqAtIndices,
    sseqAtReplicate,
    sseqExt,
    sseqHead (..),
    stepCount (..),
    tpApplyMLP1 (..),
    tpApplyMLP2 (..),
    tpAttendCatBOS (..),
    tpAttendNum (..),
    tpAttendNumRows (..),
    tpDotBoolNat (..),
    unTSCat (..),
    unTSNum (..),
 )
import Data.Type.Equality.Dependent (cong, cong2, sym, trans, (:~:) (Refl))
import Data.Vec.Dependent (Vec (..))
import GHC.List (List)
import Prelude (Bool (..))

{- Note [Verified Tracr forward compilation and bidirectional bridge]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
This module implements a verified forward compiler from first-order
length-polymorphic DRASP ('DRASPProg') into discrete Transformer Programs
('TProgram'), modeled on Tracr:

  * David Lindner, Janos Kramar, Sebastian Farquhar, Matthew Rahtz, Thomas
    McGrath, and Vladimir Mikulik, "Tracr: Compiled Transformers as a
    Laboratory for Interpretability", 37th Conference on Neural Information
    Processing Systems (NeurIPS 2023), arXiv:2301.05062 (Section 3, Steps
    1-6, Figure 4; Appendix B; Appendix D.1-D.3).

  * Dan Friedman, Alexander Wettig, and Danqi Chen, "Learning Transformer
    Programs", 37th Conference on Neural Information Processing Systems
    (NeurIPS 2023), arXiv:2306.01128 (Sections 3.1-3.3; Appendices A.1-A.3).

Tracr compilation correspondence:

  1. Residual-stream slot allocation (Lindner et al. 2023, Section 3, Step 5):
     each 'DRASPStep' writes a dedicated fresh orthogonal slot in schema
     @t : ctx@, and reads earlier variables through static indices @VarIx@.
  2. Direct attention matrix materialization (Appendix D.1):
     'compileRaspPred' evaluates any categorical predicate 'RaspCatPred'
     (including symbolic 'RPEq', order predicates, boolean combinations, and
     sparse 'RPRules') over @Fin k x Fin k@ to produce a concrete binary
     predicate matrix @PredTable k@.
  3. Width and MLP blocks (Appendices D.1-D.3): 'RSelectWidthCat' and
     'RSelectWidthPos' compile to width attention heads ('TWidthAttnHead' and
     'TPosWidthAttnHead') reading the frozen @ones@ stream; 'RMapCatTable'
     and 'RZipCatTable' compile to discrete 1-ary and 2-ary lookup-table MLPs;
     causal masking ('Causal') maps directly to causal attention heads.

Core theorems proved for all alphabet sizes @k@ and sequence lengths @n@:

  * 'compileToTPSound': @evalTP sn (compileDRASPToTP sk prog) xs :~:
    evalDRASP sn prog xs@.
  * 'compileDecompileTPId': @compileDRASPToTP sk (decompileTP sk tp) :~: tp@
    (exact syntactic recovery of every predicate matrix and layer).
  * 'tpRoundTripSem' and 'draspRoundTripSem': together with
    'decompileTPSound' from "Data.Transformer.RASP.Dependent", the compiler
    and decompiler form a verified bidirectional bridge between DRASP and
    discrete Transformer Programs.
-}

{- Note [Length-polymorphic Dyck-1 verification]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
This module formalizes the Dyck-1 balanced-parentheses task and its per-prefix
PTF classification (T = balanced legal prefix, P = valid open prefix, F =
illegal prefix):

  * Gail Weiss, Yoav Goldberg, and Eran Yahav, "Thinking Like Transformers",
    Proceedings of the 38th International Conference on Machine Learning
    (ICML 2021), PMLR 139, pp. 11080-11090, arXiv:2106.06981 (Section 2,
    Figure 3; Section 4; Section 5, Task 6; Appendix B.2, Figure 15;
    Figure 18).

  * David Lindner et al. (NeurIPS 2023), arXiv:2301.05062 (Appendix G,
    Figure 10 @pair_balance@ and @dyck-n@).

The RASP circuit ('raspDyck1PTF' / 'raspDyck1') computes causal prefix open
and close counts via causal 'selectorWidth' ('draspTokCount'), tests prefix
imbalance @opens < closes@ pointwise, counts earlier imbalances causally via
'causalFlagCount', and classifies each prefix. The compiled Transformer
Program version ('tpDyck1PTF' / 'tpDyck1') executes 'tpTokCount' compiled by
'compileDRASPToTP'.

Theorems 'raspDyck1PTFCorrect', 'tpDyck1PTFCorrect', 'raspDyck1Correct', and
'tpDyck1Correct' prove soundness and completeness against the recursive
stack-depth automaton ('runStack' / 'isDyck1Ref') for every sequence length
@n :: Nat@ and every parenthesis sequence @xs :: SSeq n (Fin DyckAlph)@.
-}

{- Note [Two-layer induction head associative recall]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
This module constructs the canonical two-layer induction head circuit:

  * Catherine Olsson, Nelson Elhage, Neel Nanda, Nicholas Joseph, Nova
    DasSarma, Tom Henighan, Ben Mann, Amanda Askell, Yuntao Bai, Anna Chen,
    Tom Conerly, Dawn Drain, Deep Ganguli, Zac Hatfield-Dodds, Danny
    Hernandez, Scott Johnston, Andy Jones, Jackson Kernion, Liane Lovitt,
    Kamal Ndousse, Dario Amodei, Tom Brown, Jack Clark, Jared Kaplan, Sam
    McCandlish, and Chris Olah, "In-context Learning and Induction Heads",
    Transformer Circuits Thread (2022), cited in Lindner et al. (2023,
    Section 6) and Friedman et al. (2023, Section 4).

Layer 1 is a causal previous-token positional head ('PosPrev',
'CatNearestLeft') writing @prevTok[j + 1] = tokens[j]@ (with BOS fallback at
position 0). Layer 2 is a causal categorical head matching @prevTok ==
tokens@ using the identity predicate matrix @eqPredTable sk@ (which
'decompileTP' recognizes as symbolic 'RPEq') and reading @tokens@ as values.

Theorem 'tpInductionHeadRecall' proves through 'decompileTPSoundCat' that for
every alphabet size @k@, every non-empty length @n = Succ m@, every prompt
@xs@, every query position @i@, and every causal key-value pair @(j, j + 1)@
with @xs[j] == xs[i]@ and no strictly later match in @(j + 1, i]@, the
two-layer discrete Transformer Program outputs @xs[j + 1]@.
-}

--------------------------------------------------------------------------------
-- 1. Shared structural lemmas
--------------------------------------------------------------------------------

-- | Right zero of 'andBool'.
trAndBoolFalseR :: foreach (b :: Bool) -> andBool b False :~: False
trAndBoolFalseR True = Refl
trAndBoolFalseR False = Refl

-- | Reading row @i@ of @selectRaspPred rPred ks qs@ equals @selectRaspPredRow rPred ks (sseqAt qs i)@.
sseqAtSelectRaspPred ::
    forall {k :: Nat} {m :: Nat} {n :: Nat}.
    foreach (rPred :: RaspCatPred k) ->
    foreach (ks :: SSeq n (Fin k)) ->
    foreach (qs :: Vec (Fin k) m) ->
    foreach (i :: Fin m) ->
    sseqAt (selectRaspPred rPred ks qs) i :~: selectRaspPredRow rPred ks (sseqAt qs i)
sseqAtSelectRaspPred _ _ VNil i = case i of {}
sseqAtSelectRaspPred _ _ (VCons _ _) FZ = Refl
sseqAtSelectRaspPred rPred ks (VCons _ qs) (FS j) = sseqAtSelectRaspPred rPred ks qs j

-- | Reading column @j@ of @selectRaspPredRow rPred ks q@ equals @evalRaspCatPred rPred (sseqAt ks j) q@.
sseqAtSelectRaspPredRow ::
    forall {k :: Nat} {n :: Nat}.
    foreach (rPred :: RaspCatPred k) ->
    foreach (ks :: SSeq n (Fin k)) ->
    foreach (q :: Fin k) ->
    foreach (j :: Fin n) ->
    sseqAt (selectRaspPredRow rPred ks q) j :~: evalRaspCatPred rPred (sseqAt ks j) q
sseqAtSelectRaspPredRow _ VNil _ j = case j of {}
sseqAtSelectRaspPredRow _ (VCons _ _) _ FZ = Refl
sseqAtSelectRaspPredRow rPred (VCons _ ks) q (FS j) = sseqAtSelectRaspPredRow rPred ks q j

-- | Entry @(i, j)@ of @selectRaspPred rPred ks qs@ equals @evalRaspCatPred rPred (sseqAt ks j) (sseqAt qs i)@.
selAtSelectRaspPred ::
    forall {k :: Nat} {n :: Nat}.
    foreach (rPred :: RaspCatPred k) ->
    foreach (ks :: SSeq n (Fin k)) ->
    foreach (qs :: SSeq n (Fin k)) ->
    foreach (i :: Fin n) ->
    foreach (j :: Fin n) ->
    selAt (selectRaspPred rPred ks qs) i j :~: evalRaspCatPred rPred (sseqAt ks j) (sseqAt qs i)
selAtSelectRaspPred rPred ks qs i j =
    trans
        (cong (\row -> sseqAt row j) (sseqAtSelectRaspPred rPred ks qs i))
        (sseqAtSelectRaspPredRow rPred ks (sseqAt qs i) j)

-- | Reading row @i@ of @selectPos sn pPred ks qs@ equals @selectPosRow sn pPred ks (sseqAt qs i)@.
trSseqAtSelectPos ::
    forall {m :: Nat} {c :: Nat} {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (pPred :: PosPred) ->
    foreach (ks :: Vec (Fin n) c) ->
    foreach (qs :: Vec (Fin n) m) ->
    foreach (i :: Fin m) ->
    sseqAt (selectPos sn pPred ks qs) i :~: selectPosRow sn pPred ks (sseqAt qs i)
trSseqAtSelectPos _ _ _ VNil i = case i of {}
trSseqAtSelectPos _ _ _ (VCons _ _) FZ = Refl
trSseqAtSelectPos sn pPred ks (VCons _ qs) (FS j) = trSseqAtSelectPos sn pPred ks qs j

-- | Reading column @j@ of @selectPosRow sn pPred ks q@ yields @evalPosPred sn pPred (sseqAt ks j) q@.
trSseqAtSelectPosRow ::
    forall {c :: Nat} {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (pPred :: PosPred) ->
    foreach (ks :: Vec (Fin n) c) ->
    foreach (q :: Fin n) ->
    foreach (j :: Fin c) ->
    sseqAt (selectPosRow sn pPred ks q) j :~: evalPosPred sn pPred (sseqAt ks j) q
trSseqAtSelectPosRow _ _ VNil _ j = case j of {}
trSseqAtSelectPosRow _ _ (VCons _ _) _ FZ = Refl
trSseqAtSelectPosRow sn pPred (VCons _ ks) q (FS j) = trSseqAtSelectPosRow sn pPred ks q j

-- | Entry @(i, j)@ of @selectPos sn pPred ks qs@ is @evalPosPred sn pPred (sseqAt ks j) (sseqAt qs i)@.
trSelAtSelectPos ::
    forall {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (pPred :: PosPred) ->
    foreach (ks :: SSeq n (Fin n)) ->
    foreach (qs :: SSeq n (Fin n)) ->
    foreach (i :: Fin n) ->
    foreach (j :: Fin n) ->
    selAt (selectPos sn pPred ks qs) i j :~: evalPosPred sn pPred (sseqAt ks j) (sseqAt qs i)
trSelAtSelectPos sn pPred ks qs i j =
    trans
        (cong (\row -> sseqAt row j) (trSseqAtSelectPos sn pPred ks qs i))
        (trSseqAtSelectPosRow sn pPred ks (sseqAt qs i) j)

-- | Reading row @i@ of @selAnd s1 s2@ equals @selAndRow (sseqAt s1 i) (sseqAt s2 i)@.
trSseqAtSelAnd ::
    forall {m :: Nat} {n :: Nat}.
    foreach (s1 :: Vec (SSeq n Bool) m) ->
    foreach (s2 :: Vec (SSeq n Bool) m) ->
    foreach (i :: Fin m) ->
    sseqAt (selAnd s1 s2) i :~: selAndRow (sseqAt s1 i) (sseqAt s2 i)
trSseqAtSelAnd VNil VNil i = case i of {}
trSseqAtSelAnd (VCons _ _) (VCons _ _) FZ = Refl
trSseqAtSelAnd (VCons _ rs1) (VCons _ rs2) (FS j) = trSseqAtSelAnd rs1 rs2 j

-- | Reading entry @j@ of @selAndRow r1 r2@ equals @andBool (sseqAt r1 j) (sseqAt r2 j)@.
trSseqAtSelAndRow ::
    forall {n :: Nat}.
    foreach (r1 :: SSeq n Bool) ->
    foreach (r2 :: SSeq n Bool) ->
    foreach (j :: Fin n) ->
    sseqAt (selAndRow r1 r2) j :~: andBool (sseqAt r1 j) (sseqAt r2 j)
trSseqAtSelAndRow VNil VNil j = case j of {}
trSseqAtSelAndRow (VCons _ _) (VCons _ _) FZ = Refl
trSseqAtSelAndRow (VCons _ as) (VCons _ bs) (FS j) = trSseqAtSelAndRow as bs j

-- | Entry @(i, j)@ of @selAnd s1 s2@ equals @andBool (selAt s1 i j) (selAt s2 i j)@.
trSelAtSelAnd ::
    forall {n :: Nat}.
    foreach (s1 :: Selector n) ->
    foreach (s2 :: Selector n) ->
    foreach (i :: Fin n) ->
    foreach (j :: Fin n) ->
    selAt (selAnd s1 s2) i j :~: andBool (selAt s1 i j) (selAt s2 i j)
trSelAtSelAnd s1 s2 i j =
    trans
        (cong (\row -> sseqAt row j) (trSseqAtSelAnd s1 s2 i))
        (trSseqAtSelAndRow (sseqAt s1 i) (sseqAt s2 i) j)

-- | Entry @(i, j)@ of @causalSel sn@ equals @leFin j i@.
trSelAtCausalSel ::
    forall {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (i :: Fin n) ->
    foreach (j :: Fin n) ->
    selAt (causalSel sn) i j :~: leFin j i
trSelAtCausalSel SZ = \i _ -> case i of {}
trSelAtCausalSel (SS m) = \i j ->
    trans
        (trSelAtSelectPos (SS m) PosLe (indices (SS m)) (indices (SS m)) i j)
        ( case sseqAtIndices (SS m) j of
            Refl -> case sseqAtIndices (SS m) i of
                Refl -> Refl
        )

-- | Reading @selectorWidth sel@ at position @i@ equals @countRow (sseqAt sel i)@.
trSseqAtSelectorWidth ::
    forall {m :: Nat} {n :: Nat}.
    foreach (sel :: Vec (SSeq n Bool) m) ->
    foreach (i :: Fin m) ->
    sseqAt (selectorWidth sel) i :~: countRow (sseqAt sel i)
trSseqAtSelectorWidth VNil i = case i of {}
trSseqAtSelectorWidth (VCons _ _) FZ = Refl
trSseqAtSelectorWidth (VCons _ rows) (FS j) = trSseqAtSelectorWidth rows j

-- | Count of an all-false row is 'Zero'.
trCountReplicateFalse :: forall {n :: Nat}. foreach (sn :: SNat n) -> countRow (sreplicate sn False) :~: Zero
trCountReplicateFalse SZ = Refl
trCountReplicateFalse (SS m) = trCountReplicateFalse m

-- | Row-wise equivalence between 'selectorWidth' and 'tpAttendNumRows' on @ones@.
trWidthMatchesTP ::
    forall {m :: Nat} {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (rows :: Vec (SSeq n Bool) m) ->
    selectorWidth rows :~: tpAttendNumRows rows (sreplicate sn (Succ Zero))
trWidthMatchesTP _ VNil = Refl
trWidthMatchesTP sn (VCons row rows) =
    cong2 VCons (dotOnesEqCountRow sn row) (trWidthMatchesTP sn rows)

-- | Row-wise equivalence between 'aggSumRow' and 'tpDotBoolNat'.
trAggSumRowMatchesTP ::
    forall {n :: Nat}.
    foreach (row :: SSeq n Bool) ->
    foreach (vs :: SSeq n Nat) ->
    aggSumRow row vs :~: tpDotBoolNat row vs
trAggSumRowMatchesTP VNil VNil = Refl
trAggSumRowMatchesTP (VCons b bs) (VCons v vs) = cong (addIfBool b v) (trAggSumRowMatchesTP bs vs)

-- | RASP 'aggregateSum' equals Transformer Program 'tpAttendNum'.
trAggSumMatchesTP ::
    forall {m :: Nat} {n :: Nat}.
    foreach (rows :: Vec (SSeq n Bool) m) ->
    foreach (vs :: SSeq n Nat) ->
    aggSumRows rows vs :~: tpAttendNumRows rows vs
trAggSumMatchesTP VNil _ = Refl
trAggSumMatchesTP (VCons row rows) vs =
    cong2 VCons (trAggSumRowMatchesTP row vs) (trAggSumMatchesTP rows vs)

-- | RASP 'aggregateCatBOS' equals Transformer Program 'tpAttendCatBOS'.
trAggCatBOSMatchesTP ::
    forall {n :: Nat} {a}.
    foreach (agg :: CatAggKind) ->
    foreach (sn :: SNat n) ->
    foreach (sel :: Selector n) ->
    foreach (vs :: SSeq n a) ->
    aggregateCatBOS agg sn sel vs :~: tpAttendCatBOS agg sn sel vs
trAggCatBOSMatchesTP CatFirst _ _ _ = Refl
trAggCatBOSMatchesTP CatNearestLeft _ _ _ = Refl
trAggCatBOSMatchesTP CatClosest _ _ _ = Refl

-- | RASP 'raspMapTable1' equals @tpApplyMLP1 tbl@.
trRaspMapTable1MatchesMLP1 ::
    forall {k :: Nat} {n :: Nat}.
    foreach (tbl :: Vec (Fin k) k) ->
    foreach (xs :: SSeq n (Fin k)) ->
    raspMapTable1 tbl xs :~: tpApplyMLP1 tbl xs
trRaspMapTable1MatchesMLP1 _ VNil = Refl
trRaspMapTable1MatchesMLP1 tbl (VCons _ xs) =
    case trRaspMapTable1MatchesMLP1 tbl xs of
        Refl -> Refl

-- | RASP 'raspZipTable2' equals @tpApplyMLP2 tbl@.
trRaspZipTable2MatchesMLP2 ::
    forall {k :: Nat} {n :: Nat}.
    foreach (tbl :: Vec (Vec (Fin k) k) k) ->
    foreach (xs :: SSeq n (Fin k)) ->
    foreach (ys :: SSeq n (Fin k)) ->
    raspZipTable2 tbl xs ys :~: tpApplyMLP2 tbl xs ys
trRaspZipTable2MatchesMLP2 _ VNil VNil = Refl
trRaspZipTable2MatchesMLP2 tbl (VCons _ xs) (VCons _ ys) =
    case trRaspZipTable2MatchesMLP2 tbl xs ys of
        Refl -> Refl

-- | Reading @oneHotRow sn k@ at position @j@ equals @eqFin j k@.
trSseqAtOneHotRow ::
    forall {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (k :: Fin n) ->
    foreach (j :: Fin n) ->
    sseqAt (oneHotRow sn k) j :~: eqFin j k
trSseqAtOneHotRow SZ k _ = case k of {}
trSseqAtOneHotRow (SS _) FZ FZ = Refl
trSseqAtOneHotRow (SS m) FZ (FS j) = sseqAtReplicate m False j
trSseqAtOneHotRow (SS _) (FS _) FZ = Refl
trSseqAtOneHotRow (SS m) (FS k') (FS j') = trSseqAtOneHotRow m k' j'

-- | Rightmost scan over an all-false row yields 'NoVal'.
trAggLastMaybeReplicateFalse ::
    forall {a} {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (xs :: SSeq n a) ->
    aggLastMaybe (sreplicate sn False) xs :~: NoVal
trAggLastMaybeReplicateFalse SZ VNil = Refl
trAggLastMaybeReplicateFalse (SS m) (VCons _ xs) =
    case trAggLastMaybeReplicateFalse m xs of
        Refl -> Refl

-- | Rightmost scan over a one-hot row selects @HasVal (sseqAt xs k)@.
trAggLastMaybeOneHot ::
    forall {a} {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (k :: Fin n) ->
    foreach (xs :: SSeq n a) ->
    aggLastMaybe (oneHotRow sn k) xs :~: HasVal (sseqAt xs k)
trAggLastMaybeOneHot SZ k VNil = case k of {}
trAggLastMaybeOneHot (SS m) FZ (VCons _ xs) =
    case trAggLastMaybeReplicateFalse m xs of
        Refl -> Refl
trAggLastMaybeOneHot (SS m) (FS k') (VCons _ xs) =
    case trAggLastMaybeOneHot m k' xs of
        Refl -> Refl

-- | Non-empty 'aggregateNearestLeftBOS' expands to 'aggLastRows' with BOS default @sseqHead xs@.
trAggNearestLeftBOSNonEmpty ::
    forall {a} {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (sel :: Selector (Succ m)) ->
    foreach (xs :: SSeq (Succ m) a) ->
    aggregateNearestLeftBOS (SS sm) sel xs :~: aggLastRows (selAnd (causalSel (SS sm)) sel) xs (sseqHead xs)
trAggNearestLeftBOSNonEmpty _ _ (VCons _ _) = Refl

-- | Reading @aggLastRows rows vs def@ at @i@ gives @fromMaybeVal def (aggLastMaybe (sseqAt rows i) vs)@.
trSseqAtAggLastRows ::
    forall {a} {m :: Nat} {n :: Nat}.
    foreach (rows :: Vec (SSeq n Bool) m) ->
    foreach (vs :: SSeq n a) ->
    foreach (def :: a) ->
    foreach (i :: Fin m) ->
    sseqAt (aggLastRows rows vs def) i :~: fromMaybeVal def (aggLastMaybe (sseqAt rows i) vs)
trSseqAtAggLastRows VNil _ _ i = case i of {}
trSseqAtAggLastRows (VCons _ _) _ _ FZ = Refl
trSseqAtAggLastRows (VCons _ rows) vs def (FS j) = trSseqAtAggLastRows rows vs def j

-- | First element 'sseqHead' equals @sseqAt xs FZ@.
trSseqHeadEqAtFZ :: forall {a} {m :: Nat}. foreach (xs :: SSeq (Succ m) a) -> sseqHead xs :~: sseqAt xs FZ
trSseqHeadEqAtFZ (VCons _ _) = Refl

--------------------------------------------------------------------------------
-- 2. Verified forward Tracr-style compiler (DRASP -> TProgram)
--------------------------------------------------------------------------------

{- | Materialize a first-order RASP categorical predicate into a binary
predicate matrix @W_predicate in {0, 1}^{k x k}@ (Lindner et al. 2023,
Section 3, Step 3 and Appendix D.1).
-}
compileRaspPred :: forall {k :: Nat}. SNat k -> RaspCatPred k -> PredTable k
compileRaspPred SZ _ = VNil
compileRaspPred (SS m) rPred = selectRaspPred rPred (indices (SS m)) (indices (SS m))

-- | Evaluating a compiled predicate matrix matches 'evalRaspCatPred' on every @(q, key)@.
evalCompileRaspPred ::
    forall {k :: Nat}.
    foreach (sk :: SNat k) ->
    foreach (rPred :: RaspCatPred k) ->
    foreach (q :: Fin k) ->
    foreach (key :: Fin k) ->
    evalPredTable (compileRaspPred sk rPred) q key :~: evalRaspCatPred rPred key q
evalCompileRaspPred SZ = \_ q _ -> case q of {}
evalCompileRaspPred (SS m) = \rPred q key ->
    trans
        (selAtSelectRaspPred rPred (indices (SS m)) (indices (SS m)) q key)
        ( case sseqAtIndices (SS m) key of
            Refl -> case sseqAtIndices (SS m) q of
                Refl -> Refl
        )

-- | Compiled predicate row selection matches DRASP predicate row selection.
selectRowCompileEq ::
    forall {k :: Nat} {n :: Nat}.
    foreach (sk :: SNat k) ->
    foreach (rPred :: RaspCatPred k) ->
    foreach (ks :: SSeq n (Fin k)) ->
    foreach (q :: Fin k) ->
    selectPredTableRow (compileRaspPred sk rPred) ks q :~: selectRaspPredRow rPred ks q
selectRowCompileEq _ _ VNil _ = Refl
selectRowCompileEq sk rPred (VCons kVal ks) q =
    cong2 VCons (evalCompileRaspPred sk rPred q kVal) (selectRowCompileEq sk rPred ks q)

-- | Compiled predicate matrix selection matches DRASP predicate matrix selection.
selectCompilePredEq ::
    forall {k :: Nat} {m :: Nat} {n :: Nat}.
    foreach (sk :: SNat k) ->
    foreach (rPred :: RaspCatPred k) ->
    foreach (ks :: SSeq n (Fin k)) ->
    foreach (qs :: Vec (Fin k) m) ->
    selectPredTable (compileRaspPred sk rPred) ks qs :~: selectRaspPred rPred ks qs
selectCompilePredEq _ _ _ VNil = Refl
selectCompilePredEq sk rPred ks (VCons q qs) =
    cong2 VCons (selectRowCompileEq sk rPred ks q) (selectCompilePredEq sk rPred ks qs)

-- | Compiling symbolic 'RPEq' produces the canonical identity matrix 'eqPredTable'.
compilePredEqTable ::
    forall {k :: Nat}.
    foreach (sk :: SNat k) ->
    compileRaspPred sk RPEq :~: eqPredTable sk
compilePredEqTable SZ = Refl
compilePredEqTable (SS m) =
    sseqExt
        (SS m)
        (compileRaspPred (SS m) RPEq)
        (eqPredTable (SS m))
        ( \q ->
            sseqExt
                (SS m)
                (sseqAt (compileRaspPred (SS m) RPEq) q)
                (sseqAt (eqPredTable (SS m)) q)
                ( \key ->
                    trans
                        (evalCompileRaspPred (SS m) RPEq q key)
                        (sym (evalEqPredTable (SS m) q key))
                )
        )

-- | Exact syntactic left inverse on predicate matrices: @compile . decompile = id@.
compileDecompilePredTable ::
    forall {k :: Nat}.
    foreach (sk :: SNat k) ->
    foreach (tbl :: PredTable k) ->
    compileRaspPred sk (decompilePredTable sk tbl) :~: tbl
compileDecompilePredTable sk tbl =
    sseqExt
        sk
        (compileRaspPred sk (decompilePredTable sk tbl))
        tbl
        ( \q ->
            sseqExt
                sk
                (sseqAt (compileRaspPred sk (decompilePredTable sk tbl)) q)
                (sseqAt tbl q)
                ( \key ->
                    trans
                        (evalCompileRaspPred sk (decompilePredTable sk tbl) q key)
                        (decompilePredSound sk tbl q key)
                )
        )

{- | Compile one DRASP statement into a discrete Transformer Program module
(Lindner et al. 2023, Section 3, Steps 3-5 and Appendices D.1-D.3).
-}
compileStepToTP ::
    forall {k :: Nat} {ctx :: List VarTy} {t :: VarTy}.
    SNat k ->
    DRASPStep k ctx t ->
    TStep k ctx t
compileStepToTP sk (RSelectAggCat kVar qVar vVar rPred mask agg) =
    TCatAttnHead kVar qVar vVar (compileRaspPred sk rPred) mask agg
compileStepToTP _ (RSelectAggPos kVar qVar vVar pPred mask agg) =
    TPosCatAttnHead kVar qVar vVar pPred mask agg
compileStepToTP sk (RSelectSumCat kVar qVar vVar rPred mask) =
    TNumAttnHead kVar qVar vVar (compileRaspPred sk rPred) mask
compileStepToTP sk (RSelectWidthCat kVar qVar rPred mask) =
    TWidthAttnHead kVar qVar (compileRaspPred sk rPred) mask
compileStepToTP _ (RSelectSumPos kVar qVar vVar pPred mask) =
    TPosNumAttnHead kVar qVar vVar pPred mask
compileStepToTP _ (RSelectWidthPos kVar qVar pPred mask) =
    TPosWidthAttnHead kVar qVar pPred mask
compileStepToTP _ (RMapCatTable inVar tbl) =
    TCatMLP1 inVar tbl
compileStepToTP _ (RZipCatTable inVar1 inVar2 tbl) =
    TCatMLP2 inVar1 inVar2 tbl

-- | Compile a stack of DRASP statements into discrete Transformer Program layers.
compileLayersToTP ::
    forall {k :: Nat} {ctx :: List VarTy}.
    SNat k ->
    DRASPLayers k ctx ->
    TLayers k ctx
compileLayersToTP _ RLNil = TLNil
compileLayersToTP sk (RLSnoc prev step) =
    TLSnoc (compileLayersToTP sk prev) (compileStepToTP sk step)

-- | Forward Tracr-style compiler from a length-polymorphic 'DRASPProg' to a discrete 'TProgram'.
compileDRASPToTP ::
    forall {k :: Nat} {ctx :: List VarTy} {outTy :: VarTy}.
    SNat k ->
    DRASPProg k ctx outTy ->
    TProgram k ctx outTy
compileDRASPToTP sk (MkDRASPProg ls outVar) =
    MkTProgram (compileLayersToTP sk ls) outVar

-- | Single-step forward compilation soundness.
compileStepSound ::
    forall {k :: Nat} {n :: Nat} {ctx :: List VarTy} {t :: VarTy}.
    foreach (sk :: SNat k) ->
    foreach (sn :: SNat n) ->
    foreach (step :: DRASPStep k ctx t) ->
    foreach (env :: ResStream k n ctx) ->
    evalTStep sn (compileStepToTP sk step) env :~: evalDRASPStep sn step env
compileStepSound sk sn (RSelectAggCat kVar qVar vVar rPred mask agg) env =
    cong
        (\out -> ResCat out env)
        ( trans
            ( cong
                (\sel -> tpAttendCatBOS agg sn (maskSel mask sn sel) (readCat vVar env))
                (selectCompilePredEq sk rPred (readCat kVar env) (readCat qVar env))
            )
            (sym (trAggCatBOSMatchesTP agg sn (maskSel mask sn (selectRaspPred rPred (readCat kVar env) (readCat qVar env))) (readCat vVar env)))
        )
compileStepSound _ sn (RSelectAggPos kVar qVar vVar pPred mask agg) env =
    cong
        (\out -> ResCat out env)
        (sym (trAggCatBOSMatchesTP agg sn (maskSel mask sn (selectPos sn pPred (readPos kVar env) (readPos qVar env))) (readCat vVar env)))
compileStepSound sk sn (RSelectSumCat kVar qVar vVar rPred mask) env =
    cong
        (\out -> ResNum out env)
        ( trans
            ( cong
                (\sel -> tpAttendNum (maskSel mask sn sel) (readNum vVar env))
                (selectCompilePredEq sk rPred (readCat kVar env) (readCat qVar env))
            )
            (sym (trAggSumMatchesTP (maskSel mask sn (selectRaspPred rPred (readCat kVar env) (readCat qVar env))) (readNum vVar env)))
        )
compileStepSound sk sn (RSelectWidthCat kVar qVar rPred mask) env =
    cong
        (\out -> ResNum out env)
        ( trans
            ( cong
                (\sel -> tpAttendNum (maskSel mask sn sel) (sreplicate sn (Succ Zero)))
                (selectCompilePredEq sk rPred (readCat kVar env) (readCat qVar env))
            )
            (sym (trWidthMatchesTP sn (maskSel mask sn (selectRaspPred rPred (readCat kVar env) (readCat qVar env)))))
        )
compileStepSound _ sn (RSelectSumPos kVar qVar vVar pPred mask) env =
    cong
        (\out -> ResNum out env)
        (sym (trAggSumMatchesTP (maskSel mask sn (selectPos sn pPred (readPos kVar env) (readPos qVar env))) (readNum vVar env)))
compileStepSound _ sn (RSelectWidthPos kVar qVar pPred mask) env =
    cong
        (\out -> ResNum out env)
        (sym (trWidthMatchesTP sn (maskSel mask sn (selectPos sn pPred (readPos kVar env) (readPos qVar env)))))
compileStepSound _ _ (RMapCatTable inVar tbl) env =
    cong (\out -> ResCat out env) (sym (trRaspMapTable1MatchesMLP1 tbl (readCat inVar env)))
compileStepSound _ _ (RZipCatTable inVar1 inVar2 tbl) env =
    cong (\out -> ResCat out env) (sym (trRaspZipTable2MatchesMLP2 tbl (readCat inVar1 env) (readCat inVar2 env)))

-- | Multi-layer forward compilation soundness.
compileLayersSound ::
    forall {k :: Nat} {n :: Nat} {ctx :: List VarTy}.
    foreach (sk :: SNat k) ->
    foreach (sn :: SNat n) ->
    foreach (ls :: DRASPLayers k ctx) ->
    foreach (xs :: SSeq n (Fin k)) ->
    evalTLayers sn (compileLayersToTP sk ls) xs :~: evalDRASPLayers sn ls xs
compileLayersSound _ _ RLNil _ = Refl
compileLayersSound sk sn (RLSnoc prev step) xs =
    trans
        (cong (evalTStep sn (compileStepToTP sk step)) (compileLayersSound sk sn prev xs))
        (compileStepSound sk sn step (evalDRASPLayers sn prev xs))

{- | Core Round-Trip Soundness Theorem: for every alphabet size @k@, every
sequence length @n :: Nat@, every 'DRASPProg', and every input sequence @xs@,
evaluating the Tracr-compiled 'TProgram' gives the exact same output stream
as evaluating the source 'DRASPProg'.
-}
compileToTPSound ::
    forall {k :: Nat} {n :: Nat} {ctx :: List VarTy} {outTy :: VarTy}.
    foreach (sk :: SNat k) ->
    foreach (sn :: SNat n) ->
    foreach (prog :: DRASPProg k ctx outTy) ->
    foreach (xs :: SSeq n (Fin k)) ->
    evalTP sn (compileDRASPToTP sk prog) xs :~: evalDRASP sn prog xs
compileToTPSound sk sn (MkDRASPProg ls outVar) xs =
    cong (readTyped outVar) (compileLayersSound sk sn ls xs)

-- | Categorical-output corollary of 'compileToTPSound'.
compileToTPSoundCat ::
    forall {k :: Nat} {n :: Nat} {ctx :: List VarTy}.
    foreach (sk :: SNat k) ->
    foreach (sn :: SNat n) ->
    foreach (prog :: DRASPProg k ctx VCat) ->
    foreach (xs :: SSeq n (Fin k)) ->
    evalTPCat sn (compileDRASPToTP sk prog) xs :~: evalDRASPCat sn prog xs
compileToTPSoundCat sk sn prog xs = cong unTSCat (compileToTPSound sk sn prog xs)

-- | Numerical-output corollary of 'compileToTPSound'.
compileToTPSoundNum ::
    forall {k :: Nat} {n :: Nat} {ctx :: List VarTy}.
    foreach (sk :: SNat k) ->
    foreach (sn :: SNat n) ->
    foreach (prog :: DRASPProg k ctx VNum) ->
    foreach (xs :: SSeq n (Fin k)) ->
    evalTPNum sn (compileDRASPToTP sk prog) xs :~: evalDRASPNum sn prog xs
compileToTPSoundNum sk sn prog xs = cong unTSNum (compileToTPSound sk sn prog xs)

-- | Single-step syntactic left-inverse theorem: @compileStepToTP . decompileStep = id@.
compileDecompileStepId ::
    forall {k :: Nat} {ctx :: List VarTy} {t :: VarTy}.
    foreach (sk :: SNat k) ->
    foreach (step :: TStep k ctx t) ->
    compileStepToTP sk (decompileStep sk step) :~: step
compileDecompileStepId sk (TCatAttnHead kVar qVar vVar tbl mask agg) =
    cong (\t' -> TCatAttnHead kVar qVar vVar t' mask agg) (compileDecompilePredTable sk tbl)
compileDecompileStepId _ (TPosCatAttnHead _ _ _ _ _ _) = Refl
compileDecompileStepId sk (TNumAttnHead kVar qVar vVar tbl mask) =
    cong (\t' -> TNumAttnHead kVar qVar vVar t' mask) (compileDecompilePredTable sk tbl)
compileDecompileStepId sk (TWidthAttnHead kVar qVar tbl mask) =
    cong (\t' -> TWidthAttnHead kVar qVar t' mask) (compileDecompilePredTable sk tbl)
compileDecompileStepId _ (TPosNumAttnHead _ _ _ _ _) = Refl
compileDecompileStepId _ (TPosWidthAttnHead _ _ _ _) = Refl
compileDecompileStepId _ (TCatMLP1 _ _) = Refl
compileDecompileStepId _ (TCatMLP2 _ _ _) = Refl

-- | Layer-stack syntactic left-inverse theorem: @compileLayersToTP . decompileLayers = id@.
compileDecompileLayersId ::
    forall {k :: Nat} {ctx :: List VarTy}.
    foreach (sk :: SNat k) ->
    foreach (ls :: TLayers k ctx) ->
    compileLayersToTP sk (decompileLayers sk ls) :~: ls
compileDecompileLayersId _ TLNil = Refl
compileDecompileLayersId sk (TLSnoc prev step) =
    cong2 TLSnoc (compileDecompileLayersId sk prev) (compileDecompileStepId sk step)

-- | Exact syntactic round-trip theorem: compiling a decompiled 'TProgram' recovers it identically.
compileDecompileTPId ::
    forall {k :: Nat} {ctx :: List VarTy} {outTy :: VarTy}.
    foreach (sk :: SNat k) ->
    foreach (tp :: TProgram k ctx outTy) ->
    compileDRASPToTP sk (decompileTP sk tp) :~: tp
compileDecompileTPId sk (MkTProgram ls outVar) =
    cong (\ls' -> MkTProgram ls' outVar) (compileDecompileLayersId sk ls)

-- | Bidirectional semantic round-trip on 'TProgram': @evalTP (compile (decompile tp)) = evalTP tp@.
tpRoundTripSem ::
    forall {k :: Nat} {n :: Nat} {ctx :: List VarTy} {outTy :: VarTy}.
    foreach (sk :: SNat k) ->
    foreach (sn :: SNat n) ->
    foreach (tp :: TProgram k ctx outTy) ->
    foreach (xs :: SSeq n (Fin k)) ->
    evalTP sn (compileDRASPToTP sk (decompileTP sk tp)) xs :~: evalTP sn tp xs
tpRoundTripSem sk sn tp xs =
    trans
        (compileToTPSound sk sn (decompileTP sk tp) xs)
        (decompileTPSound sk sn tp xs)

-- | Bidirectional semantic round-trip on 'DRASPProg': @evalDRASP (decompile (compile prog)) = evalDRASP prog@.
draspRoundTripSem ::
    forall {k :: Nat} {n :: Nat} {ctx :: List VarTy} {outTy :: VarTy}.
    foreach (sk :: SNat k) ->
    foreach (sn :: SNat n) ->
    foreach (prog :: DRASPProg k ctx outTy) ->
    foreach (xs :: SSeq n (Fin k)) ->
    evalDRASP sn (decompileTP sk (compileDRASPToTP sk prog)) xs :~: evalDRASP sn prog xs
draspRoundTripSem sk sn prog xs =
    trans
        (decompileTPSound sk sn (compileDRASPToTP sk prog) xs)
        (compileToTPSound sk sn prog xs)

--------------------------------------------------------------------------------
-- 3. Dyck-1 balanced parentheses: RASP, compiled TProgram, and stack-depth spec
--------------------------------------------------------------------------------

-- | Binary parenthesis alphabet size: @0 = '('@, @1 = ')'@.
type DyckAlph = Succ (Succ Zero)

-- | Opening parenthesis token @'('@.
tokOpen :: Fin DyckAlph
tokOpen = FZ

-- | Closing parenthesis token @')'@.
tokClose :: Fin DyckAlph
tokClose = FS FZ

-- | Per-prefix Dyck-1-PTF classification (Weiss et al. 2021, Section 5, Task 6).
data DyckPTF
    = DyckT
    | DyckP
    | DyckF

-- | Check whether a 'DyckPTF' tag denotes a balanced legal prefix ('DyckT').
isDyckT :: DyckPTF -> Bool
isDyckT DyckT = True
isDyckT DyckP = False
isDyckT DyckF = False

-- | Choose 'DyckT' when balance is zero and 'DyckP' otherwise.
ifEqPTF :: Bool -> DyckPTF
ifEqPTF True = DyckT
ifEqPTF False = DyckP

-- | Classify a prefix from its causal imbalance count, open count, and close count.
classifyPTF :: Nat -> Nat -> Nat -> DyckPTF
classifyPTF Zero o c = ifEqPTF (eqNat o c)
classifyPTF (Succ _) _ _ = DyckF

-- | Pointwise strict comparison @o < c@ over open and close prefix-count streams.
zipLtNat :: forall {n :: Nat}. SSeq n Nat -> SSeq n Nat -> SSeq n Bool
zipLtNat VNil VNil = VNil
zipLtNat (VCons o os) (VCons c cs) = VCons (ltNat o c) (zipLtNat os cs)

-- | Broadcast a boolean key-flag vector across @m@ query rows.
selectKeyFlag :: forall {m :: Nat} {n :: Nat} {a}. SSeq n Bool -> Vec a m -> Vec (SSeq n Bool) m
selectKeyFlag _ VNil = VNil
selectKeyFlag flags (VCons _ qs) = VCons flags (selectKeyFlag flags qs)

-- | Reading row @i@ of @selectKeyFlag flags qs@ yields @flags@.
sseqAtSelectKeyFlag ::
    forall {m :: Nat} {n :: Nat} {a}.
    foreach (flags :: SSeq n Bool) ->
    foreach (qs :: Vec a m) ->
    foreach (i :: Fin m) ->
    sseqAt (selectKeyFlag flags qs) i :~: flags
sseqAtSelectKeyFlag _ VNil i = case i of {}
sseqAtSelectKeyFlag _ (VCons _ _) FZ = Refl
sseqAtSelectKeyFlag flags (VCons _ qs) (FS j) = sseqAtSelectKeyFlag flags qs j

-- | Causal count of positions @j <= i@ where @flags[j] == True@ (Weiss et al. 2021, Figure 15).
causalFlagCount :: forall {n :: Nat}. SNat n -> SSeq n Bool -> SSeq n Nat
causalFlagCount SZ VNil = VNil
causalFlagCount (SS m) flags = selectorWidth (maskSel Causal (SS m) (selectKeyFlag flags flags))

-- | Pointwise 3-way PTF classification from imbalance, open, and close counts.
zipClassifyPTF :: forall {n :: Nat}. SSeq n Nat -> SSeq n Nat -> SSeq n Nat -> SSeq n DyckPTF
zipClassifyPTF VNil VNil VNil = VNil
zipClassifyPTF (VCons bad bads) (VCons o os) (VCons c cs) =
    VCons (classifyPTF bad o c) (zipClassifyPTF bads os cs)

-- | Reading @zipClassifyPTF bads os cs@ at @i@ yields @classifyPTF bads[i] os[i] cs[i]@.
sseqAtZipClassifyPTF ::
    forall {n :: Nat}.
    foreach (bads :: SSeq n Nat) ->
    foreach (os :: SSeq n Nat) ->
    foreach (cs :: SSeq n Nat) ->
    foreach (i :: Fin n) ->
    sseqAt (zipClassifyPTF bads os cs) i :~: classifyPTF (sseqAt bads i) (sseqAt os i) (sseqAt cs i)
sseqAtZipClassifyPTF VNil VNil VNil i = case i of {}
sseqAtZipClassifyPTF (VCons _ _) (VCons _ _) (VCons _ _) FZ = Refl
sseqAtZipClassifyPTF (VCons _ bads) (VCons _ os) (VCons _ cs) (FS j) =
    sseqAtZipClassifyPTF bads os cs j

-- | First-order RASP constant-key predicate matching @key == tok@ for every query.
constKeyRaspPred :: Fin DyckAlph -> RaspCatPred DyckAlph
constKeyRaspPred FZ = RPRules (VCons (FZ : []) (VCons (FZ : []) VNil))
constKeyRaspPred (FS FZ) = RPRules (VCons (FS FZ : []) (VCons (FS FZ : []) VNil))
constKeyRaspPred (FS (FS z)) = case z of {}

-- | Evaluating @constKeyRaspPred tok@ on @(kVal, qVal)@ equals @eqFin kVal tok@.
evalConstKeyRaspPred ::
    foreach (tok :: Fin DyckAlph) ->
    foreach (kVal :: Fin DyckAlph) ->
    foreach (qVal :: Fin DyckAlph) ->
    evalRaspCatPred (constKeyRaspPred tok) kVal qVal :~: eqFin kVal tok
evalConstKeyRaspPred FZ FZ FZ = Refl
evalConstKeyRaspPred FZ FZ (FS FZ) = Refl
evalConstKeyRaspPred FZ FZ (FS (FS z)) = case z of {}
evalConstKeyRaspPred FZ (FS FZ) FZ = Refl
evalConstKeyRaspPred FZ (FS FZ) (FS FZ) = Refl
evalConstKeyRaspPred FZ (FS FZ) (FS (FS z)) = case z of {}
evalConstKeyRaspPred FZ (FS (FS z)) _ = case z of {}
evalConstKeyRaspPred (FS FZ) FZ FZ = Refl
evalConstKeyRaspPred (FS FZ) FZ (FS FZ) = Refl
evalConstKeyRaspPred (FS FZ) FZ (FS (FS z)) = case z of {}
evalConstKeyRaspPred (FS FZ) (FS FZ) FZ = Refl
evalConstKeyRaspPred (FS FZ) (FS FZ) (FS FZ) = Refl
evalConstKeyRaspPred (FS FZ) (FS FZ) (FS (FS z)) = case z of {}
evalConstKeyRaspPred (FS FZ) (FS (FS z)) _ = case z of {}
evalConstKeyRaspPred (FS (FS z)) _ _ = case z of {}

-- | One-layer DRASP program counting causal occurrences of parenthesis token @tok@.
draspTokCount :: Fin DyckAlph -> DRASPProg DyckAlph (VNum : InitCtx) VNum
draspTokCount tok =
    MkDRASPProg (RLSnoc RLNil (RSelectWidthCat VHere VHere (constKeyRaspPred tok) Causal)) VHere

-- | Tracr-compiled one-layer discrete Transformer Program counting causal occurrences of @tok@.
tpTokCount :: Fin DyckAlph -> TProgram DyckAlph (VNum : InitCtx) VNum
tpTokCount tok = compileDRASPToTP (SS (SS SZ)) (draspTokCount tok)

-- | Shared Dyck-1-PTF post-count pipeline (Weiss et al. 2021, Figure 15).
dyck1PTFBody :: forall {n :: Nat}. SNat n -> SSeq n Nat -> SSeq n Nat -> SSeq n DyckPTF
dyck1PTFBody sn opens closes =
    zipClassifyPTF (causalFlagCount sn (zipLtNat opens closes)) opens closes

-- | Length-polymorphic RASP Dyck-1-PTF classifier over causal open/close width heads.
raspDyck1PTF :: forall {n :: Nat}. SNat n -> SSeq n (Fin DyckAlph) -> SSeq n DyckPTF
raspDyck1PTF sn xs =
    dyck1PTFBody
        sn
        (evalDRASPNum sn (draspTokCount FZ) xs)
        (evalDRASPNum sn (draspTokCount (FS FZ)) xs)

-- | Compiled Transformer Program Dyck-1-PTF classifier using 'tpTokCount'.
tpDyck1PTF :: forall {n :: Nat}. SNat n -> SSeq n (Fin DyckAlph) -> SSeq n DyckPTF
tpDyck1PTF sn xs =
    dyck1PTFBody
        sn
        (evalTPNum sn (tpTokCount FZ) xs)
        (evalTPNum sn (tpTokCount (FS FZ)) xs)

-- | Whole-sequence RASP Dyck-1 balanced-parentheses recognizer.
raspDyck1 :: forall {n :: Nat}. SNat n -> SSeq n (Fin DyckAlph) -> Bool
raspDyck1 SZ VNil = True
raspDyck1 (SS sm) xs = isDyckT (sseqAt (raspDyck1PTF (SS sm) xs) (maxFin sm))

-- | Whole-sequence compiled Transformer Program Dyck-1 recognizer.
tpDyck1 :: forall {n :: Nat}. SNat n -> SSeq n (Fin DyckAlph) -> Bool
tpDyck1 SZ VNil = True
tpDyck1 (SS sm) xs = isDyckT (sseqAt (tpDyck1PTF (SS sm) xs) (maxFin sm))

-- | Compiled Transformer Program Dyck-1-PTF equals RASP Dyck-1-PTF via 'compileToTPSoundNum'.
tpDyck1PTFEqRasp ::
    forall {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (xs :: SSeq n (Fin DyckAlph)) ->
    tpDyck1PTF sn xs :~: raspDyck1PTF sn xs
tpDyck1PTFEqRasp sn xs =
    cong2
        (dyck1PTFBody sn)
        (compileToTPSoundNum (SS (SS SZ)) sn (draspTokCount FZ) xs)
        (compileToTPSoundNum (SS (SS SZ)) sn (draspTokCount (FS FZ)) xs)

-- | Compiled Transformer Program Dyck-1 recognizer equals RASP Dyck-1 recognizer for all lengths @n@.
tpDyck1EqRasp ::
    forall {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (xs :: SSeq n (Fin DyckAlph)) ->
    tpDyck1 sn xs :~: raspDyck1 sn xs
tpDyck1EqRasp SZ VNil = Refl
tpDyck1EqRasp (SS sm) xs =
    cong (\s -> isDyckT (sseqAt s (maxFin sm))) (tpDyck1PTFEqRasp (SS sm) xs)

-- | Reference stack-depth automaton state for Dyck-1.
data StackState
    = StackOk Nat
    | StackBad

-- | Single-token transition of the reference Dyck-1 stack automaton.
stepStack :: StackState -> Fin DyckAlph -> StackState
stepStack StackBad _ = StackBad
stepStack (StackOk d) FZ = StackOk (Succ d)
stepStack (StackOk Zero) (FS FZ) = StackBad
stepStack (StackOk (Succ d)) (FS FZ) = StackOk d
stepStack (StackOk _) (FS (FS z)) = case z of {}

-- | Run the reference Dyck-1 stack automaton across an entire sequence.
runStack :: forall {n :: Nat}. StackState -> SSeq n (Fin DyckAlph) -> StackState
runStack st VNil = st
runStack st (VCons tok rest) = runStack (stepStack st tok) rest

-- | Run the reference Dyck-1 stack automaton on the inclusive prefix @0..i@.
runStackPrefix :: forall {n :: Nat}. StackState -> SSeq n (Fin DyckAlph) -> Fin n -> StackState
runStackPrefix _ VNil i = case i of {}
runStackPrefix st (VCons tok _) FZ = stepStack st tok
runStackPrefix st (VCons tok rest) (FS j) = runStackPrefix (stepStack st tok) rest j

-- | Map a 'StackState' to its 'DyckPTF' tag.
stateToPTF :: StackState -> DyckPTF
stateToPTF StackBad = DyckF
stateToPTF (StackOk Zero) = DyckT
stateToPTF (StackOk (Succ _)) = DyckP

-- | Reference Dyck-1-PTF specification for prefix @0..i@.
dyck1PrefixRef :: forall {n :: Nat}. SSeq n (Fin DyckAlph) -> Fin n -> DyckPTF
dyck1PrefixRef xs i = stateToPTF (runStackPrefix (StackOk Zero) xs i)

-- | Reference whole-sequence Dyck-1 specification.
isDyck1Ref :: forall {n :: Nat}. SSeq n (Fin DyckAlph) -> Bool
isDyck1Ref xs = isDyckT (stateToPTF (runStack (StackOk Zero) xs))

-- | Running 'runStackPrefix' to the final position @maxFin sm@ equals 'runStack'.
runStackMax ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (st :: StackState) ->
    foreach (xs :: SSeq (Succ m) (Fin DyckAlph)) ->
    runStackPrefix st xs (maxFin sm) :~: runStack st xs
runStackMax SZ _ (VCons _ VNil) = Refl
runStackMax (SS p) st (VCons tok rest) = runStackMax p (stepStack st tok) rest

-- | Recursive prefix count of occurrences of token @tok@ in @xs[0..i]@.
countTokPrefix :: forall {n :: Nat}. Fin DyckAlph -> SSeq n (Fin DyckAlph) -> Fin n -> Nat
countTokPrefix _ VNil i = case i of {}
countTokPrefix tok (VCons x _) FZ = stepCount (eqFin x tok) Zero
countTokPrefix tok (VCons x xs) (FS j) = stepCount (eqFin x tok) (countTokPrefix tok xs j)

-- | Recursive prefix count of 'True' entries in @flags[0..i]@.
countTruePrefix :: forall {n :: Nat}. SSeq n Bool -> Fin n -> Nat
countTruePrefix VNil i = case i of {}
countTruePrefix (VCons b _) FZ = stepCount b Zero
countTruePrefix (VCons b bs) (FS j) = stepCount b (countTruePrefix bs j)

-- | Causal boolean mask row for token @tok@ at query position @i@.
causalTokRow :: forall {n :: Nat}. Fin DyckAlph -> SNat n -> SSeq n (Fin DyckAlph) -> Fin n -> SSeq n Bool
causalTokRow _ SZ VNil i = case i of {}
causalTokRow tok (SS m) (VCons x _) FZ = VCons (eqFin x tok) (sreplicate m False)
causalTokRow tok (SS m) (VCons x xs) (FS j) = VCons (eqFin x tok) (causalTokRow tok m xs j)

-- | Counting 'causalTokRow' matches 'countTokPrefix'.
countCausalTokRow ::
    forall {n :: Nat}.
    foreach (tok :: Fin DyckAlph) ->
    foreach (sn :: SNat n) ->
    foreach (xs :: SSeq n (Fin DyckAlph)) ->
    foreach (i :: Fin n) ->
    countRow (causalTokRow tok sn xs i) :~: countTokPrefix tok xs i
countCausalTokRow _ SZ VNil i = case i of {}
countCausalTokRow _ (SS m) (VCons _ _) FZ =
    case trCountReplicateFalse m of
        Refl -> Refl
countCausalTokRow tok (SS m) (VCons _ xs) (FS j) =
    case countCausalTokRow tok m xs j of
        Refl -> Refl

-- | Entry @j@ of @causalTokRow tok sn xs i@ equals @andBool (leFin j i) (eqFin xs[j] tok)@.
sseqAtCausalTokRow ::
    forall {n :: Nat}.
    foreach (tok :: Fin DyckAlph) ->
    foreach (sn :: SNat n) ->
    foreach (xs :: SSeq n (Fin DyckAlph)) ->
    foreach (i :: Fin n) ->
    foreach (j :: Fin n) ->
    sseqAt (causalTokRow tok sn xs i) j :~: andBool (leFin j i) (eqFin (sseqAt xs j) tok)
sseqAtCausalTokRow _ SZ VNil i _ = case i of {}
sseqAtCausalTokRow _ (SS _) (VCons _ _) FZ FZ = Refl
sseqAtCausalTokRow _ (SS m) (VCons _ _) FZ (FS j) = sseqAtReplicate m False j
sseqAtCausalTokRow _ (SS _) (VCons _ _) (FS _) FZ = Refl
sseqAtCausalTokRow tok (SS m) (VCons _ xs) (FS i') (FS j') =
    sseqAtCausalTokRow tok m xs i' j'

-- | Row @i@ of the causal token-matching selector equals 'causalTokRow'.
causalTokSelRowEq ::
    forall {n :: Nat}.
    foreach (tok :: Fin DyckAlph) ->
    foreach (sn :: SNat n) ->
    foreach (xs :: SSeq n (Fin DyckAlph)) ->
    foreach (i :: Fin n) ->
    sseqAt (maskSel Causal sn (selectRaspPred (constKeyRaspPred tok) xs xs)) i
        :~: causalTokRow tok sn xs i
causalTokSelRowEq tok sn xs i =
    sseqExt
        sn
        (sseqAt (maskSel Causal sn (selectRaspPred (constKeyRaspPred tok) xs xs)) i)
        (causalTokRow tok sn xs i)
        ( \j ->
            trans
                (trSelAtSelAnd (causalSel sn) (selectRaspPred (constKeyRaspPred tok) xs xs) i j)
                ( trans
                    ( cong2
                        andBool
                        (trSelAtCausalSel sn i j)
                        ( trans
                            (selAtSelectRaspPred (constKeyRaspPred tok) xs xs i j)
                            (evalConstKeyRaspPred tok (sseqAt xs j) (sseqAt xs i))
                        )
                    )
                    (sym (sseqAtCausalTokRow tok sn xs i j))
                )
        )

-- | Exact prefix-count specification of 'draspTokCount' for all lengths @n@.
draspTokCountSpec ::
    forall {n :: Nat}.
    foreach (tok :: Fin DyckAlph) ->
    foreach (sn :: SNat n) ->
    foreach (xs :: SSeq n (Fin DyckAlph)) ->
    foreach (i :: Fin n) ->
    sseqAt (evalDRASPNum sn (draspTokCount tok) xs) i :~: countTokPrefix tok xs i
draspTokCountSpec tok sn xs i =
    trans
        (trSseqAtSelectorWidth (maskSel Causal sn (selectRaspPred (constKeyRaspPred tok) xs xs)) i)
        ( trans
            (cong countRow (causalTokSelRowEq tok sn xs i))
            (countCausalTokRow tok sn xs i)
        )

-- | Exact prefix-count specification of compiled 'tpTokCount' via 'compileToTPSoundNum'.
tpTokCountSpec ::
    forall {n :: Nat}.
    foreach (tok :: Fin DyckAlph) ->
    foreach (sn :: SNat n) ->
    foreach (xs :: SSeq n (Fin DyckAlph)) ->
    foreach (i :: Fin n) ->
    sseqAt (evalTPNum sn (tpTokCount tok) xs) i :~: countTokPrefix tok xs i
tpTokCountSpec tok sn xs i =
    trans
        (cong (\s -> sseqAt s i) (compileToTPSoundNum (SS (SS SZ)) sn (draspTokCount tok) xs))
        (draspTokCountSpec tok sn xs i)

-- | Causal boolean mask row for flag stream @flags@ at query position @i@.
causalFlagRow :: forall {n :: Nat}. SNat n -> SSeq n Bool -> Fin n -> SSeq n Bool
causalFlagRow SZ VNil i = case i of {}
causalFlagRow (SS m) (VCons b _) FZ = VCons b (sreplicate m False)
causalFlagRow (SS m) (VCons b bs) (FS j) = VCons b (causalFlagRow m bs j)

-- | Counting 'causalFlagRow' matches 'countTruePrefix'.
countCausalFlagRow ::
    forall {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (flags :: SSeq n Bool) ->
    foreach (i :: Fin n) ->
    countRow (causalFlagRow sn flags i) :~: countTruePrefix flags i
countCausalFlagRow SZ VNil i = case i of {}
countCausalFlagRow (SS m) (VCons b _) FZ = cong (stepCount b) (trCountReplicateFalse m)
countCausalFlagRow (SS m) (VCons b bs) (FS j) = cong (stepCount b) (countCausalFlagRow m bs j)

-- | Entry @j@ of @causalFlagRow sn flags i@ equals @andBool (leFin j i) (sseqAt flags j)@.
sseqAtCausalFlagRow ::
    forall {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (flags :: SSeq n Bool) ->
    foreach (i :: Fin n) ->
    foreach (j :: Fin n) ->
    sseqAt (causalFlagRow sn flags i) j :~: andBool (leFin j i) (sseqAt flags j)
sseqAtCausalFlagRow SZ VNil i _ = case i of {}
sseqAtCausalFlagRow (SS _) (VCons _ _) FZ FZ = Refl
sseqAtCausalFlagRow (SS m) (VCons _ _) FZ (FS j) = sseqAtReplicate m False j
sseqAtCausalFlagRow (SS _) (VCons _ _) (FS _) FZ = Refl
sseqAtCausalFlagRow (SS m) (VCons _ bs) (FS i') (FS j') = sseqAtCausalFlagRow m bs i' j'

-- | Row @i@ of the causal flag selector equals 'causalFlagRow'.
causalFlagSelRowEq ::
    forall {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (flags :: SSeq n Bool) ->
    foreach (i :: Fin n) ->
    sseqAt (maskSel Causal sn (selectKeyFlag flags flags)) i :~: causalFlagRow sn flags i
causalFlagSelRowEq sn flags i =
    sseqExt
        sn
        (sseqAt (maskSel Causal sn (selectKeyFlag flags flags)) i)
        (causalFlagRow sn flags i)
        ( \j ->
            trans
                (trSelAtSelAnd (causalSel sn) (selectKeyFlag flags flags) i j)
                ( trans
                    ( cong2
                        andBool
                        (trSelAtCausalSel sn i j)
                        (cong (\row -> sseqAt row j) (sseqAtSelectKeyFlag flags flags i))
                    )
                    (sym (sseqAtCausalFlagRow sn flags i j))
                )
        )

-- | Reading @causalFlagCount sn flags@ at position @i@ yields @countTruePrefix flags i@.
causalFlagCountAt ::
    forall {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (flags :: SSeq n Bool) ->
    foreach (i :: Fin n) ->
    sseqAt (causalFlagCount sn flags) i :~: countTruePrefix flags i
causalFlagCountAt SZ VNil i = case i of {}
causalFlagCountAt (SS m) (VCons b bs) i =
    trans
        (trSseqAtSelectorWidth (maskSel Causal (SS m) (selectKeyFlag (VCons b bs) (VCons b bs))) i)
        ( trans
            (cong countRow (causalFlagSelRowEq (SS m) (VCons b bs) i))
            (countCausalFlagRow (SS m) (VCons b bs) i)
        )

-- | Arithmetic helper: @plus c d < c@ is always 'False'.
ltNatPlusR :: foreach (c :: Nat) -> foreach (d :: Nat) -> ltNat (plus c d) c :~: False
ltNatPlusR Zero Zero = Refl
ltNatPlusR Zero (Succ _) = Refl
ltNatPlusR (Succ c') d = ltNatPlusR c' d

-- | Arithmetic helper: @c < Succ c@ is always 'True'.
ltNatSelfSucc :: foreach (c :: Nat) -> ltNat c (Succ c) :~: True
ltNatSelfSucc Zero = Refl
ltNatSelfSucc (Succ c') = ltNatSelfSucc c'

-- | Arithmetic helper: @eqNat (plus c Zero) c@ is 'True'.
eqNatPlusZeroR :: foreach (c :: Nat) -> eqNat (plus c Zero) c :~: True
eqNatPlusZeroR Zero = Refl
eqNatPlusZeroR (Succ c') = eqNatPlusZeroR c'

-- | Arithmetic helper: @eqNat (plus c (Succ d)) c@ is 'False'.
eqNatPlusSuccR :: foreach (c :: Nat) -> foreach (d :: Nat) -> eqNat (plus c (Succ d)) c :~: False
eqNatPlusSuccR Zero _ = Refl
eqNatPlusSuccR (Succ c') d = eqNatPlusSuccR c' d

-- | Arithmetic helper: @plus o0 (stepCount b k) :~: plus (plus o0 (stepCount b Zero)) k@.
plusStepCount ::
    foreach (b :: Bool) ->
    foreach (o0 :: Nat) ->
    foreach (k :: Nat) ->
    plus o0 (stepCount b k) :~: plus (plus o0 (stepCount b Zero)) k
plusStepCount False o0 _ =
    case plusZero o0 of
        Refl -> Refl
plusStepCount True o0 k =
    case plusSucc o0 Zero of
        Refl -> case plusZero o0 of
            Refl -> plusSucc o0 k

-- | Invariant linking cumulative open/close counts and imbalance count to 'StackState'.
data StackInv (bad0 :: Nat) (o0 :: Nat) (c0 :: Nat) (st :: StackState) where
    InvOk ::
        forall {o0 :: Nat} {c0 :: Nat} {d :: Nat}.
        o0 :~: plus c0 d ->
        StackInv Zero o0 c0 (StackOk d)
    InvBad ::
        forall {b :: Nat} {o0 :: Nat} {c0 :: Nat}.
        StackInv (Succ b) o0 c0 StackBad

-- | Helper: when @o = plus c d@ and imbalance count is 'Zero', 'classifyPTF' matches @stateToPTF (StackOk d)@.
classifyOkAt ::
    foreach (c :: Nat) ->
    foreach (d :: Nat) ->
    classifyPTF Zero (plus c d) c :~: stateToPTF (StackOk d)
classifyOkAt c Zero = cong ifEqPTF (eqNatPlusZeroR c)
classifyOkAt c (Succ d') = cong ifEqPTF (eqNatPlusSuccR c d')

-- | Shift a prefix-count equation from @VCons h t@ to the tail @t@ with base count @h@.
shiftCountEq ::
    forall {m :: Nat}.
    foreach (tok :: Fin DyckAlph) ->
    foreach (x :: Fin DyckAlph) ->
    foreach (xs' :: SSeq m (Fin DyckAlph)) ->
    foreach (h :: Nat) ->
    foreach (t :: SSeq m Nat) ->
    foreach (c0 :: Nat) ->
    (foreach (j :: Fin (Succ m)) -> sseqAt (VCons h t) j :~: plus c0 (countTokPrefix tok (VCons x xs') j)) ->
    foreach (j :: Fin m) ->
    sseqAt t j :~: plus h (countTokPrefix tok xs' j)
shiftCountEq tok x xs' _ _ c0 eqAll j =
    trans
        (eqAll (FS j))
        ( case eqAll FZ of
            Refl -> plusStepCount (eqFin x tok) c0 (countTokPrefix tok xs' j)
        )

-- | Generalized prefix-classification induction proving RASP balance checking equals 'runStackPrefix'.
classifyPrefixInv ::
    forall {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (xs :: SSeq n (Fin DyckAlph)) ->
    foreach (opens :: SSeq n Nat) ->
    foreach (closes :: SSeq n Nat) ->
    foreach (bad0 :: Nat) ->
    foreach (o0 :: Nat) ->
    foreach (c0 :: Nat) ->
    foreach (st :: StackState) ->
    StackInv bad0 o0 c0 st ->
    (foreach (j :: Fin n) -> sseqAt opens j :~: plus o0 (countTokPrefix FZ xs j)) ->
    (foreach (j :: Fin n) -> sseqAt closes j :~: plus c0 (countTokPrefix (FS FZ) xs j)) ->
    foreach (i :: Fin n) ->
    classifyPTF (plus bad0 (countTruePrefix (zipLtNat opens closes) i)) (sseqAt opens i) (sseqAt closes i)
        :~: stateToPTF (runStackPrefix st xs i)
classifyPrefixInv SZ VNil VNil VNil _ _ _ _ _ _ _ i = case i of {}
classifyPrefixInv (SS m) (VCons x xs') (VCons oHead oTail) (VCons cHead cTail) bad0 o0 c0 st inv openEq closeEq i =
    case inv of
        InvBad ->
            case i of
                FZ -> Refl
                FS j ->
                    case plusStepCount (ltNat oHead cHead) bad0 (countTruePrefix (zipLtNat oTail cTail) j) of
                        Refl ->
                            classifyPrefixInv
                                m
                                xs'
                                oTail
                                cTail
                                (plus bad0 (stepCount (ltNat oHead cHead) Zero))
                                oHead
                                cHead
                                StackBad
                                InvBad
                                (shiftCountEq FZ x xs' oHead oTail o0 openEq)
                                (shiftCountEq (FS FZ) x xs' cHead cTail c0 closeEq)
                                j
        InvOk eqOC ->
            case st of
                StackOk d ->
                    case x of
                        FZ ->
                            case openEq FZ of
                                Refl -> case closeEq FZ of
                                    Refl -> case eqOC of
                                        Refl -> case plusSucc (plus c0 d) Zero of
                                            Refl -> case plusZero (plus c0 d) of
                                                Refl -> case plusZero c0 of
                                                    Refl -> case sym (plusSucc c0 d) of
                                                        Refl -> case ltNatPlusR c0 (Succ d) of
                                                            Refl ->
                                                                case i of
                                                                    FZ -> classifyOkAt c0 (Succ d)
                                                                    FS j ->
                                                                        classifyPrefixInv
                                                                            m
                                                                            xs'
                                                                            oTail
                                                                            cTail
                                                                            Zero
                                                                            oHead
                                                                            cHead
                                                                            (StackOk (Succ d))
                                                                            (InvOk Refl)
                                                                            (shiftCountEq FZ FZ xs' oHead oTail o0 openEq)
                                                                            (shiftCountEq (FS FZ) FZ xs' cHead cTail c0 closeEq)
                                                                            j
                        FS FZ ->
                            case openEq FZ of
                                Refl -> case closeEq FZ of
                                    Refl -> case eqOC of
                                        Refl -> case plusZero (plus c0 d) of
                                            Refl -> case plusSucc c0 Zero of
                                                Refl -> case plusZero c0 of
                                                    Refl ->
                                                        case d of
                                                            Zero ->
                                                                case plusZero c0 of
                                                                    Refl -> case ltNatSelfSucc c0 of
                                                                        Refl ->
                                                                            case i of
                                                                                FZ -> Refl
                                                                                FS j ->
                                                                                    classifyPrefixInv
                                                                                        m
                                                                                        xs'
                                                                                        oTail
                                                                                        cTail
                                                                                        (Succ Zero)
                                                                                        oHead
                                                                                        cHead
                                                                                        StackBad
                                                                                        InvBad
                                                                                        (shiftCountEq FZ (FS FZ) xs' oHead oTail o0 openEq)
                                                                                        (shiftCountEq (FS FZ) (FS FZ) xs' cHead cTail c0 closeEq)
                                                                                        j
                                                            Succ d' ->
                                                                case plusSucc c0 d' of
                                                                    Refl -> case ltNatPlusR (Succ c0) d' of
                                                                        Refl ->
                                                                            case i of
                                                                                FZ -> classifyOkAt (Succ c0) d'
                                                                                FS j ->
                                                                                    classifyPrefixInv
                                                                                        m
                                                                                        xs'
                                                                                        oTail
                                                                                        cTail
                                                                                        Zero
                                                                                        oHead
                                                                                        cHead
                                                                                        (StackOk d')
                                                                                        (InvOk Refl)
                                                                                        (shiftCountEq FZ (FS FZ) xs' oHead oTail o0 openEq)
                                                                                        (shiftCountEq (FS FZ) (FS FZ) xs' cHead cTail c0 closeEq)
                                                                                        j
                        FS (FS z) -> case z of {}

-- | Generalized Dyck-1-PTF body correctness for any open/close streams satisfying prefix count specs.
raspDyck1PTFBodyCorrect ::
    forall {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (xs :: SSeq n (Fin DyckAlph)) ->
    foreach (opens :: SSeq n Nat) ->
    foreach (closes :: SSeq n Nat) ->
    (foreach (j :: Fin n) -> sseqAt opens j :~: countTokPrefix FZ xs j) ->
    (foreach (j :: Fin n) -> sseqAt closes j :~: countTokPrefix (FS FZ) xs j) ->
    foreach (i :: Fin n) ->
    sseqAt (dyck1PTFBody sn opens closes) i :~: dyck1PrefixRef xs i
raspDyck1PTFBodyCorrect sn xs opens closes openSpec closeSpec i =
    trans
        (sseqAtZipClassifyPTF (causalFlagCount sn (zipLtNat opens closes)) opens closes i)
        ( case causalFlagCountAt sn (zipLtNat opens closes) i of
            Refl ->
                classifyPrefixInv
                    sn
                    xs
                    opens
                    closes
                    Zero
                    Zero
                    Zero
                    (StackOk Zero)
                    (InvOk Refl)
                    openSpec
                    closeSpec
                    i
        )

-- | Soundness and completeness of RASP Dyck-1-PTF at every position @i@ for every length @n@.
raspDyck1PTFCorrect ::
    forall {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (xs :: SSeq n (Fin DyckAlph)) ->
    foreach (i :: Fin n) ->
    sseqAt (raspDyck1PTF sn xs) i :~: dyck1PrefixRef xs i
raspDyck1PTFCorrect sn xs i =
    raspDyck1PTFBodyCorrect
        sn
        xs
        (evalDRASPNum sn (draspTokCount FZ) xs)
        (evalDRASPNum sn (draspTokCount (FS FZ)) xs)
        (draspTokCountSpec FZ sn xs)
        (draspTokCountSpec (FS FZ) sn xs)
        i

-- | Soundness and completeness of compiled Transformer Program Dyck-1-PTF at every position @i@.
tpDyck1PTFCorrect ::
    forall {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (xs :: SSeq n (Fin DyckAlph)) ->
    foreach (i :: Fin n) ->
    sseqAt (tpDyck1PTF sn xs) i :~: dyck1PrefixRef xs i
tpDyck1PTFCorrect sn xs i =
    trans
        (cong (\s -> sseqAt s i) (tpDyck1PTFEqRasp sn xs))
        (raspDyck1PTFCorrect sn xs i)

-- | Soundness and completeness of whole-sequence RASP Dyck-1 recognition for all lengths @n@.
raspDyck1Correct ::
    forall {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (xs :: SSeq n (Fin DyckAlph)) ->
    raspDyck1 sn xs :~: isDyck1Ref xs
raspDyck1Correct SZ VNil = Refl
raspDyck1Correct (SS sm) xs =
    trans
        (cong isDyckT (raspDyck1PTFCorrect (SS sm) xs (maxFin sm)))
        (cong (\st -> isDyckT (stateToPTF st)) (runStackMax sm (StackOk Zero) xs))

-- | Soundness and completeness of whole-sequence compiled Transformer Program Dyck-1 recognition.
tpDyck1Correct ::
    forall {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (xs :: SSeq n (Fin DyckAlph)) ->
    tpDyck1 sn xs :~: isDyck1Ref xs
tpDyck1Correct sn xs = trans (tpDyck1EqRasp sn xs) (raspDyck1Correct sn xs)

--------------------------------------------------------------------------------
-- 4. Two-layer induction head: in-context key-value associative recall
--------------------------------------------------------------------------------

-- | Two-layer length-polymorphic DRASP induction head (Olsson et al. 2022).
draspInductionHead :: forall {k :: Nat}. SNat k -> DRASPProg k (VCat : VCat : InitCtx) VCat
draspInductionHead SZ =
    MkDRASPProg
        ( RLSnoc
            (RLSnoc RLNil (RSelectAggPos (VThere (VThere VHere)) (VThere (VThere VHere)) VHere PosPrev Causal CatNearestLeft))
            (RSelectAggCat VHere (VThere VHere) (VThere VHere) RPEq Causal CatNearestLeft)
        )
        VHere
draspInductionHead (SS _) =
    MkDRASPProg
        ( RLSnoc
            (RLSnoc RLNil (RSelectAggPos (VThere (VThere VHere)) (VThere (VThere VHere)) VHere PosPrev Causal CatNearestLeft))
            (RSelectAggCat VHere (VThere VHere) (VThere VHere) RPEq Causal CatNearestLeft)
        )
        VHere

-- | Two-layer discrete Transformer Program implementing an induction head.
tpInductionHead :: forall {k :: Nat}. SNat k -> TProgram k (VCat : VCat : InitCtx) VCat
tpInductionHead SZ =
    MkTProgram
        ( TLSnoc
            (TLSnoc TLNil (TPosCatAttnHead (VThere (VThere VHere)) (VThere (VThere VHere)) VHere PosPrev Causal CatNearestLeft))
            (TCatAttnHead VHere (VThere VHere) (VThere VHere) (eqPredTable SZ) Causal CatNearestLeft)
        )
        VHere
tpInductionHead (SS m) =
    MkTProgram
        ( TLSnoc
            (TLSnoc TLNil (TPosCatAttnHead (VThere (VThere VHere)) (VThere (VThere VHere)) VHere PosPrev Causal CatNearestLeft))
            (TCatAttnHead VHere (VThere VHere) (VThere VHere) (eqPredTable (SS m)) Causal CatNearestLeft)
        )
        VHere

-- | Decompiling 'tpInductionHead' recovers symbolic 'RPEq' in Layer 2 ('draspInductionHead').
decompileInductionHeadEq ::
    forall {k :: Nat}.
    foreach (sk :: SNat k) ->
    decompileTP sk (tpInductionHead sk) :~: draspInductionHead sk
decompileInductionHeadEq SZ =
    cong
        ( \rp ->
            MkDRASPProg
                ( RLSnoc
                    (RLSnoc RLNil (RSelectAggPos (VThere (VThere VHere)) (VThere (VThere VHere)) VHere PosPrev Causal CatNearestLeft))
                    (RSelectAggCat VHere (VThere VHere) (VThere VHere) rp Causal CatNearestLeft)
                )
                VHere
        )
        (decompilePredEqTable SZ)
decompileInductionHeadEq (SS m) =
    cong
        ( \rp ->
            MkDRASPProg
                ( RLSnoc
                    (RLSnoc RLNil (RSelectAggPos (VThere (VThere VHere)) (VThere (VThere VHere)) VHere PosPrev Causal CatNearestLeft))
                    (RSelectAggCat VHere (VThere VHere) (VThere VHere) rp Causal CatNearestLeft)
                )
                VHere
        )
        (decompilePredEqTable (SS m))

-- | Forward Tracr compilation of 'draspInductionHead' recovers 'tpInductionHead' identically.
compileInductionHeadEq ::
    forall {k :: Nat}.
    foreach (sk :: SNat k) ->
    compileDRASPToTP sk (draspInductionHead sk) :~: tpInductionHead sk
compileInductionHeadEq sk =
    trans
        (cong (compileDRASPToTP sk) (sym (decompileInductionHeadEq sk)))
        (compileDecompileTPId sk (tpInductionHead sk))

-- | Layer-1 previous-token stream produced by the causal 'PosPrev' head.
prevTokStream :: forall {k :: Nat} {n :: Nat}. SNat n -> SSeq n (Fin k) -> SSeq n (Fin k)
prevTokStream SZ VNil = VNil
prevTokStream (SS m) xs =
    aggregateNearestLeftBOS
        (SS m)
        (maskSel Causal (SS m) (selectPos (SS m) PosPrev (indices (SS m)) (indices (SS m))))
        xs

-- | Weakening a position satisfies @weakenFin j <= FS j@.
trLeFinWeakenSucc :: forall {m :: Nat}. foreach (j :: Fin m) -> leFin (weakenFin j) (FS j) :~: True
trLeFinWeakenSucc FZ = Refl
trLeFinWeakenSucc (FS j') = trLeFinWeakenSucc j'

-- | Helper: @andBool b (eqFin kPos target) :~: eqFin kPos target@ when @b = True@ at @kPos = target@.
trAndEqTargetAt ::
    forall {n :: Nat}.
    foreach (b :: Bool) ->
    foreach (kPos :: Fin n) ->
    foreach (target :: Fin n) ->
    (kPos :~: target -> b :~: True) ->
    andBool b (eqFin kPos target) :~: eqFin kPos target
trAndEqTargetAt b kPos target h = go (eqFin kPos target) Refl
  where
    go :: foreach (e :: Bool) -> eqFin kPos target :~: e -> andBool b e :~: e
    go True eq =
        case h (eqFinSound kPos target eq) of
            Refl -> Refl
    go False _ = trAndBoolFalseR b

-- | Row @FZ@ of the causal previous-token selector is all-'False'.
trPrevRowZeroFalse ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    sseqAt (selAnd (causalSel (SS sm)) (maskSel Causal (SS sm) (selectPos (SS sm) PosPrev (indices (SS sm)) (indices (SS sm))))) FZ
        :~: sreplicate (SS sm) False
trPrevRowZeroFalse sm =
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
                            (trSelAtSelectPos (SS sm) PosPrev (indices (SS sm)) (indices (SS sm)) FZ kPos)
                            ( case sseqAtIndices (SS sm) FZ of
                                Refl -> Refl
                            )
                    mFalse :: selAt sMask FZ kPos :~: False
                    mFalse =
                        trans
                            (trSelAtSelAnd (causalSel (SS sm)) sPrev FZ kPos)
                            ( case pFalse of
                                Refl -> trAndBoolFalseR (selAt (causalSel (SS sm)) FZ kPos)
                            )
                    fFalse :: selAt sFull FZ kPos :~: False
                    fFalse =
                        trans
                            (trSelAtSelAnd (causalSel (SS sm)) sMask FZ kPos)
                            ( case mFalse of
                                Refl -> trAndBoolFalseR (selAt (causalSel (SS sm)) FZ kPos)
                            )
                 in trans fFalse (sym (sseqAtReplicate (SS sm) False kPos))
            )

-- | Row @FS j@ of the causal previous-token selector is one-hot at @weakenFin j@.
trPrevRowSuccOneHot ::
    forall {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (j :: Fin m) ->
    sseqAt (selAnd (causalSel (SS sm)) (maskSel Causal (SS sm) (selectPos (SS sm) PosPrev (indices (SS sm)) (indices (SS sm))))) (FS j)
        :~: oneHotRow (SS sm) (weakenFin j)
trPrevRowSuccOneHot sm j =
    let sPrev = selectPos (SS sm) PosPrev (indices (SS sm)) (indices (SS sm))
        sMask = maskSel Causal (SS sm) sPrev
        sFull = selAnd (causalSel (SS sm)) sMask
     in sseqExt
            (SS sm)
            (sseqAt sFull (FS j))
            (oneHotRow (SS sm) (weakenFin j))
            ( \kPos ->
                let cEq :: selAt (causalSel (SS sm)) (FS j) kPos :~: leFin kPos (FS j)
                    cEq = trSelAtCausalSel (SS sm) (FS j) kPos
                    pEq :: selAt sPrev (FS j) kPos :~: eqFin kPos (weakenFin j)
                    pEq =
                        trans
                            (trSelAtSelectPos (SS sm) PosPrev (indices (SS sm)) (indices (SS sm)) (FS j) kPos)
                            ( case sseqAtIndices (SS sm) kPos of
                                Refl -> case sseqAtIndices (SS sm) (FS j) of
                                    Refl -> case finToNatWeaken j of
                                        Refl -> sym (finEqNat kPos (weakenFin j))
                            )
                    cAtTarget :: kPos :~: weakenFin j -> selAt (causalSel (SS sm)) (FS j) kPos :~: True
                    cAtTarget Refl = trans cEq (trLeFinWeakenSucc j)
                    mEq :: selAt sMask (FS j) kPos :~: eqFin kPos (weakenFin j)
                    mEq =
                        trans
                            (trSelAtSelAnd (causalSel (SS sm)) sPrev (FS j) kPos)
                            ( case pEq of
                                Refl -> trAndEqTargetAt (selAt (causalSel (SS sm)) (FS j) kPos) kPos (weakenFin j) cAtTarget
                            )
                    fEq :: selAt sFull (FS j) kPos :~: eqFin kPos (weakenFin j)
                    fEq =
                        trans
                            (trSelAtSelAnd (causalSel (SS sm)) sMask (FS j) kPos)
                            ( case mEq of
                                Refl -> trAndEqTargetAt (selAt (causalSel (SS sm)) (FS j) kPos) kPos (weakenFin j) cAtTarget
                            )
                 in trans fEq (sym (trSseqAtOneHotRow (SS sm) (weakenFin j) kPos))
            )

-- | Layer 1 at position 0 falls back to BOS @xs[0]@.
prevTokAtZero ::
    forall {k :: Nat} {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (xs :: SSeq (Succ m) (Fin k)) ->
    sseqAt (prevTokStream (SS sm) xs) FZ :~: sseqAt xs FZ
prevTokAtZero sm xs =
    let sMask = maskSel Causal (SS sm) (selectPos (SS sm) PosPrev (indices (SS sm)) (indices (SS sm)))
        sFull = selAnd (causalSel (SS sm)) sMask
     in case trAggNearestLeftBOSNonEmpty sm sMask xs of
            Refl ->
                trans
                    (trSseqAtAggLastRows sFull xs (sseqHead xs) FZ)
                    ( case trPrevRowZeroFalse sm of
                        Refl ->
                            case trAggLastMaybeReplicateFalse (SS sm) xs of
                                Refl -> trSseqHeadEqAtFZ xs
                    )

-- | Layer 1 at position @FS j@ copies the preceding token @xs[weakenFin j]@.
prevTokAtSucc ::
    forall {k :: Nat} {m :: Nat}.
    foreach (sm :: SNat m) ->
    foreach (xs :: SSeq (Succ m) (Fin k)) ->
    foreach (j :: Fin m) ->
    sseqAt (prevTokStream (SS sm) xs) (FS j) :~: sseqAt xs (weakenFin j)
prevTokAtSucc sm xs j =
    let sMask = maskSel Causal (SS sm) (selectPos (SS sm) PosPrev (indices (SS sm)) (indices (SS sm)))
        sFull = selAnd (causalSel (SS sm)) sMask
     in case trAggNearestLeftBOSNonEmpty sm sMask xs of
            Refl ->
                trans
                    (trSseqAtAggLastRows sFull xs (sseqHead xs) (FS j))
                    ( case trPrevRowSuccOneHot sm j of
                        Refl ->
                            case trAggLastMaybeOneHot (SS sm) (weakenFin j) xs of
                                Refl -> Refl
                    )

-- | If @target@ is the rightmost 'True' entry of @row@, 'aggLastMaybe' selects @HasVal xs[target]@.
aggLastMaybeLastTrue ::
    forall {a} {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (row :: SSeq n Bool) ->
    foreach (xs :: SSeq n a) ->
    foreach (target :: Fin n) ->
    sseqAt row target :~: True ->
    (foreach (p :: Fin n) -> ltFin target p :~: True -> sseqAt row p :~: False) ->
    aggLastMaybe row xs :~: HasVal (sseqAt xs target)
aggLastMaybeLastTrue SZ VNil VNil target _ _ = case target of {}
aggLastMaybeLastTrue (SS m) (VCons _ bs) (VCons _ xs') FZ hit laterFalse =
    case hit of
        Refl ->
            let bsFalse :: bs :~: sreplicate m False
                bsFalse =
                    sseqExt
                        m
                        bs
                        (sreplicate m False)
                        (\q -> trans (laterFalse (FS q) Refl) (sym (sseqAtReplicate m False q)))
             in case bsFalse of
                    Refl ->
                        case trAggLastMaybeReplicateFalse m xs' of
                            Refl -> Refl
aggLastMaybeLastTrue (SS m) (VCons _ bs) (VCons _ xs') (FS target') hit laterFalse =
    case aggLastMaybeLastTrue m bs xs' target' hit (\q lt -> laterFalse (FS q) lt) of
        Refl -> Refl

-- | Non-empty alphabet helper for 'tpInductionHeadRecall'.
tpInductionHeadRecallSucc ::
    forall {k' :: Nat} {m :: Nat}.
    foreach (sk' :: SNat k') ->
    foreach (sm :: SNat m) ->
    foreach (xs :: SSeq (Succ m) (Fin (Succ k'))) ->
    foreach (i :: Fin (Succ m)) ->
    foreach (j :: Fin m) ->
    leFin (FS j) i :~: True ->
    sseqAt xs (weakenFin j) :~: sseqAt xs i ->
    ( foreach (p :: Fin (Succ m)) ->
      ltFin (FS j) p :~: True ->
      leFin p i :~: True ->
      eqFin (sseqAt (prevTokStream (SS sm) xs) p) (sseqAt xs i) :~: False
    ) ->
    sseqAt (evalTPCat (SS sm) (tpInductionHead (SS sk')) xs) i :~: sseqAt xs (FS j)
tpInductionHeadRecallSucc sk' sm xs i j inCausal keyMatch noLater =
    let prevs = prevTokStream (SS sm) xs
        sMatch = selectRaspPred RPEq prevs xs
        sMask2 = maskSel Causal (SS sm) sMatch
        sFull2 = selAnd (causalSel (SS sm)) sMask2
        entryAt ::
            foreach (p :: Fin (Succ m)) ->
            selAt sFull2 i p :~: andBool (leFin p i) (andBool (leFin p i) (eqFin (sseqAt prevs p) (sseqAt xs i)))
        entryAt p =
            trans
                (trSelAtSelAnd (causalSel (SS sm)) sMask2 i p)
                ( cong2
                    andBool
                    (trSelAtCausalSel (SS sm) i p)
                    ( trans
                        (trSelAtSelAnd (causalSel (SS sm)) sMatch i p)
                        ( cong2
                            andBool
                            (trSelAtCausalSel (SS sm) i p)
                            (selAtSelectRaspPred RPEq prevs xs i p)
                        )
                    )
                )
        hitAtTarget :: selAt sFull2 i (FS j) :~: True
        hitAtTarget =
            trans
                (entryAt (FS j))
                ( case inCausal of
                    Refl ->
                        case prevTokAtSucc sm xs j of
                            Refl ->
                                case keyMatch of
                                    Refl -> eqFinRefl (sseqAt xs i)
                )
        laterFalse ::
            foreach (p :: Fin (Succ m)) ->
            ltFin (FS j) p :~: True ->
            selAt sFull2 i p :~: False
        laterFalse p ltP =
            trans (entryAt p) (go (leFin p i) Refl)
          where
            go ::
                foreach (b :: Bool) ->
                leFin p i :~: b ->
                andBool b (andBool b (eqFin (sseqAt prevs p) (sseqAt xs i))) :~: False
            go False _ = Refl
            go True leP = noLater p ltP leP
     in case decompileTPSoundCat (SS sk') (SS sm) (tpInductionHead (SS sk')) xs of
            Refl ->
                case decompileInductionHeadEq (SS sk') of
                    Refl ->
                        case trAggNearestLeftBOSNonEmpty sm sMask2 xs of
                            Refl ->
                                trans
                                    (trSseqAtAggLastRows sFull2 xs (sseqHead xs) i)
                                    ( case aggLastMaybeLastTrue (SS sm) (sseqAt sFull2 i) xs (FS j) hitAtTarget laterFalse of
                                        Refl -> Refl
                                    )

{- | Length-polymorphic in-context associative recall theorem for 'tpInductionHead':
for every alphabet size @k@, every non-empty sequence length @n = Succ m@,
every prompt @xs@, every query position @i@, and every causal key-value pair
@(j, j + 1)@ whose key @xs[j]@ matches query @xs[i]@ with no strictly later
match in @(j + 1, i]@, 'tpInductionHead' retrieves value @xs[j + 1]@.
-}
tpInductionHeadRecall ::
    forall {k :: Nat} {m :: Nat}.
    foreach (sk :: SNat k) ->
    foreach (sm :: SNat m) ->
    foreach (xs :: SSeq (Succ m) (Fin k)) ->
    foreach (i :: Fin (Succ m)) ->
    foreach (j :: Fin m) ->
    leFin (FS j) i :~: True ->
    sseqAt xs (weakenFin j) :~: sseqAt xs i ->
    ( foreach (p :: Fin (Succ m)) ->
      ltFin (FS j) p :~: True ->
      leFin p i :~: True ->
      eqFin (sseqAt (prevTokStream (SS sm) xs) p) (sseqAt xs i) :~: False
    ) ->
    sseqAt (evalTPCat (SS sm) (tpInductionHead sk) xs) i :~: sseqAt xs (FS j)
tpInductionHeadRecall SZ = \_ xs _ _ _ _ _ -> case xs of VCons x0 _ -> case x0 of {}
tpInductionHeadRecall (SS sk') = \sm xs i j inCausal keyMatch noLater ->
    tpInductionHeadRecallSucc sk' sm xs i j inCausal keyMatch noLater

--------------------------------------------------------------------------------
-- 5. Structured pure checkpoint IR for Dependent Haskell & S-expression export
--------------------------------------------------------------------------------

-- | Named residual-stream slot in an exported program.
data SlotName
    = SlotTokens
    | SlotOnes
    | SlotIndices
    | SlotVar Nat

-- | First-order printable representation of a RASP categorical predicate.
data EmitPred
    = EPEq
    | EPLe
    | EPLt
    | EPNot EmitPred
    | EPAnd EmitPred EmitPred
    | EPOr EmitPred EmitPred
    | EPRules (List (List Nat))

-- | One forward-ordered exported DRASP statement binding variable @SlotVar idx@.
data EmitStmt
    = ESelectAggCat Nat SlotName SlotName SlotName EmitPred MaskMode CatAggKind
    | ESelectAggPos Nat SlotName SlotName SlotName PosPred MaskMode CatAggKind
    | ESelectSumCat Nat SlotName SlotName SlotName EmitPred MaskMode
    | ESelectWidthCat Nat SlotName SlotName EmitPred MaskMode
    | ESelectSumPos Nat SlotName SlotName SlotName PosPred MaskMode
    | ESelectWidthPos Nat SlotName SlotName PosPred MaskMode
    | EMapCatTable Nat SlotName (List Nat)
    | EZipCatTable Nat SlotName SlotName (List (List Nat))

-- | Complete exported program IR: alphabet size @k@, output sort, statements, and readout slot.
data EmitProgram
    = MkEmitProgram Nat VarTy (List EmitStmt) SlotName

-- | Number of layers in a 'DRASPLayers' stack.
draspDepth :: forall {k :: Nat} {ctx :: List VarTy}. DRASPLayers k ctx -> Nat
draspDepth RLNil = Zero
draspDepth (RLSnoc prev _) = Succ (draspDepth prev)

-- | Length of a list as a Peano natural.
listLen :: forall {a}. List a -> Nat
listLen [] = Zero
listLen (_ : xs) = Succ (listLen xs)

-- | Structural list concatenation.
appendList :: forall {a}. List a -> List a -> List a
appendList [] ys = ys
appendList (x : xs) ys = x : appendList xs ys

-- | Length of @appendList xs ys@ equals @plus (listLen xs) (listLen ys)@.
listLenAppend ::
    forall {a}.
    foreach (xs :: List a) ->
    foreach (ys :: List a) ->
    listLen (appendList xs ys) :~: plus (listLen xs) (listLen ys)
listLenAppend [] _ = Refl
listLenAppend (_ : xs) ys = cong Succ (listLenAppend xs ys)

-- | Convert a list of bounded indices to a list of Peano naturals.
finListToNats :: forall {k :: Nat}. List (Fin k) -> List Nat
finListToNats [] = []
finListToNats (x : xs) = finToNat x : finListToNats xs

-- | Convert a vector of bounded indices to a list of Peano naturals.
finVecToNats :: forall {k :: Nat} {m :: Nat}. Vec (Fin k) m -> List Nat
finVecToNats VNil = []
finVecToNats (VCons x xs) = finToNat x : finVecToNats xs

-- | Convert a 2D lookup table of bounded indices to nested lists of Peano naturals.
finMatToNats :: forall {k :: Nat} {m :: Nat}. Vec (Vec (Fin k) k) m -> List (List Nat)
finMatToNats VNil = []
finMatToNats (VCons row rows) = finVecToNats row : finMatToNats rows

-- | Convert sparse predicate rule rows to nested lists of Peano naturals.
rulesToNats :: forall {k :: Nat} {m :: Nat}. Vec (List (Fin k)) m -> List (List Nat)
rulesToNats VNil = []
rulesToNats (VCons r rs) = finListToNats r : rulesToNats rs

-- | Convert a 'RaspCatPred' into an 'EmitPred'.
emitPredOf :: forall {k :: Nat}. RaspCatPred k -> EmitPred
emitPredOf RPEq = EPEq
emitPredOf RPLe = EPLe
emitPredOf RPLt = EPLt
emitPredOf (RPNot p) = EPNot (emitPredOf p)
emitPredOf (RPAnd p1 p2) = EPAnd (emitPredOf p1) (emitPredOf p2)
emitPredOf (RPOr p1 p2) = EPOr (emitPredOf p1) (emitPredOf p2)
emitPredOf (RPRules rows) = EPRules (rulesToNats rows)

-- | Resolve tail indices in the initial 3-slot residual context ('SlotOnes' / 'SlotIndices').
resolveBaseSlot1 :: forall {t :: VarTy} {ctx :: List VarTy}. VarIx t ctx -> SlotName
resolveBaseSlot1 VHere = SlotOnes
resolveBaseSlot1 (VThere _) = SlotIndices

-- | Resolve a De Bruijn 'VarIx' in the initial 3-slot residual context.
resolveBaseSlot :: forall {t :: VarTy} {ctx :: List VarTy}. VarIx t ctx -> SlotName
resolveBaseSlot VHere = SlotTokens
resolveBaseSlot (VThere i) = resolveBaseSlot1 i

-- | Resolve a De Bruijn 'VarIx' at layer depth @d@ into its named 'SlotName'.
resolveSlot :: forall {t :: VarTy} {ctx :: List VarTy}. Nat -> VarIx t ctx -> SlotName
resolveSlot Zero i = resolveBaseSlot i
resolveSlot (Succ d) VHere = SlotVar d
resolveSlot (Succ d) (VThere i) = resolveSlot d i

-- | Convert one 'DRASPStep' at depth @d@ into an 'EmitStmt' binding @SlotVar d@.
toEmitStmt :: forall {k :: Nat} {ctx :: List VarTy} {t :: VarTy}. Nat -> DRASPStep k ctx t -> EmitStmt
toEmitStmt d (RSelectAggCat kVar qVar vVar rPred mask agg) =
    ESelectAggCat d (resolveSlot d kVar) (resolveSlot d qVar) (resolveSlot d vVar) (emitPredOf rPred) mask agg
toEmitStmt d (RSelectAggPos kVar qVar vVar pPred mask agg) =
    ESelectAggPos d (resolveSlot d kVar) (resolveSlot d qVar) (resolveSlot d vVar) pPred mask agg
toEmitStmt d (RSelectSumCat kVar qVar vVar rPred mask) =
    ESelectSumCat d (resolveSlot d kVar) (resolveSlot d qVar) (resolveSlot d vVar) (emitPredOf rPred) mask
toEmitStmt d (RSelectWidthCat kVar qVar rPred mask) =
    ESelectWidthCat d (resolveSlot d kVar) (resolveSlot d qVar) (emitPredOf rPred) mask
toEmitStmt d (RSelectSumPos kVar qVar vVar pPred mask) =
    ESelectSumPos d (resolveSlot d kVar) (resolveSlot d qVar) (resolveSlot d vVar) pPred mask
toEmitStmt d (RSelectWidthPos kVar qVar pPred mask) =
    ESelectWidthPos d (resolveSlot d kVar) (resolveSlot d qVar) pPred mask
toEmitStmt d (RMapCatTable inVar tbl) =
    EMapCatTable d (resolveSlot d inVar) (finVecToNats tbl)
toEmitStmt d (RZipCatTable inVar1 inVar2 tbl) =
    EZipCatTable d (resolveSlot d inVar1) (resolveSlot d inVar2) (finMatToNats tbl)

-- | Convert a 'DRASPLayers' stack into forward-ordered 'EmitStmt's.
toEmitStmts :: forall {k :: Nat} {ctx :: List VarTy}. DRASPLayers k ctx -> List EmitStmt
toEmitStmts RLNil = []
toEmitStmts (RLSnoc prev step) =
    appendList (toEmitStmts prev) (toEmitStmt (draspDepth prev) step : [])

-- | Export a 'DRASPProg' into a pure structured 'EmitProgram' checkpoint IR.
toEmitProgram ::
    forall {k :: Nat} {ctx :: List VarTy} {outTy :: VarTy}.
    SNat k ->
    VarTy ->
    DRASPProg k ctx outTy ->
    EmitProgram
toEmitProgram sk outTy (MkDRASPProg ls outVar) =
    MkEmitProgram (fromSNat sk) outTy (toEmitStmts ls) (resolveSlot (draspDepth ls) outVar)

-- | The number of emitted statements equals the layer depth @draspDepth ls@.
emitStmtCountEq ::
    forall {k :: Nat} {ctx :: List VarTy}.
    foreach (ls :: DRASPLayers k ctx) ->
    listLen (toEmitStmts ls) :~: draspDepth ls
emitStmtCountEq RLNil = Refl
emitStmtCountEq (RLSnoc prev step) =
    trans
        (listLenAppend (toEmitStmts prev) (toEmitStmt (draspDepth prev) step : []))
        ( trans
            (plusSucc (listLen (toEmitStmts prev)) Zero)
            ( trans
                (cong Succ (plusZero (listLen (toEmitStmts prev))))
                (cong Succ (emitStmtCountEq prev))
            )
        )

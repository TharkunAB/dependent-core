{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Standalone verification suite for "Data.Transformer.RASP.Dependent".

Checks compile-time length-polymorphic proofs ('decompileTPSound',
'raspReverseInvol', 'raspCausalWidthSpec', 'raspHistConst', and end-to-end
discrete Transformer Program specifications), concrete compile-time 'Refl'
identities, runtime evaluations across lengths @n = 0, 1, 2, 5, 8@, and
negative controls for empty selections, causal masking, non-matching
predicate matrices, and hard-attention tie-breaking.
-}
module DepRASP (main) where

import Control.Monad (unless)
import Data.Fin.Dependent (Fin (..), finToNat (..))
import Data.Nat.Dependent (LE (..), Nat (..))
import Data.Transformer.Number.Dependent (Q (..), Z (..), eqQ, eqQs, fromNatQ)
import Data.Transformer.RASP.Dependent
import Data.Type.Equality.Dependent ((:~:) (Refl))
import Data.Vec.Dependent (Vec (..), toListVec)
import GHC.List (List)
import GHC.Tuple (Tuple2, Unit)
import System.Exit (exitFailure)

--------------------------------------------------------------------------------
-- Shared Peano naturals, singletons, and Fin literals (alphabet size k = 4)
--------------------------------------------------------------------------------

type N0 = Zero
type N1 = Succ N0
type N2 = Succ N1
type N3 = Succ N2
type N4 = Succ N3
type N5 = Succ N4
type N6 = Succ N5
type N7 = Succ N6
type N8 = Succ N7

n0, n1, n2, n3, n4, n5, n6, n7, n8 :: Nat
n0 = Zero
n1 = Succ n0
n2 = Succ n1
n3 = Succ n2
n4 = Succ n3
n5 = Succ n4
n6 = Succ n5
n7 = Succ n6
n8 = Succ n7

s0 :: SNat N0
s0 = SZ

s1 :: SNat N1
s1 = SS s0

s2 :: SNat N2
s2 = SS s1

s3 :: SNat N3
s3 = SS s2

s4 :: SNat N4
s4 = SS s3

s5 :: SNat N5
s5 = SS s4

s7 :: SNat N7
s7 = SS (SS s5)

s8 :: SNat N8
s8 = SS s7

c0, c1, c2, c3 :: Fin N4
c0 = FZ
c1 = FS FZ
c2 = FS (FS FZ)
c3 = FS (FS (FS FZ))

-- | Concrete length-0, 1, 2, 5, and 8 streams over @Fin 4@.
seq0 :: SSeq N0 (Fin N4)
seq0 = VNil

seq1 :: SSeq N1 (Fin N4)
seq1 = VCons c2 VNil

seq2 :: SSeq N2 (Fin N4)
seq2 = VCons c1 (VCons c3 VNil)

seq5 :: SSeq N5 (Fin N4)
seq5 = VCons c1 (VCons c2 (VCons c1 (VCons c0 (VCons c1 VNil))))

seq8 :: SSeq N8 (Fin N4)
seq8 =
    VCons
        c0
        ( VCons
            c1
            ( VCons
                c2
                (VCons c1 (VCons c0 (VCons c3 (VCons c1 (VCons c0 VNil)))))
            )
        )

-- | Concrete length-5 natural stream @[1, 2, 1, 0, 1]@.
natSeq5 :: SSeq N5 Nat
natSeq5 = VCons n1 (VCons n2 (VCons n1 (VCons n0 (VCons n1 VNil))))

-- | Cyclic successor on @Fin 4@: @0 -> 1 -> 2 -> 3 -> 0@.
nextCat4 :: Fin N4 -> Fin N4
nextCat4 FZ = FS FZ
nextCat4 (FS FZ) = FS (FS FZ)
nextCat4 (FS (FS FZ)) = FS (FS (FS FZ))
nextCat4 (FS (FS (FS FZ))) = FZ
nextCat4 (FS (FS (FS (FS z)))) = case z of {}

-- | 1-ary MLP lookup table encoding 'nextCat4'.
shiftTbl4 :: Vec (Fin N4) N4
shiftTbl4 = tabulateSSeq s4 nextCat4

-- | Binary mixing function on @Fin 4@ for a 2-input MLP lookup table.
mixCat4 :: Fin N4 -> Fin N4 -> Fin N4
mixCat4 FZ y = y
mixCat4 (FS FZ) y = nextCat4 y
mixCat4 (FS (FS FZ)) y = nextCat4 (nextCat4 y)
mixCat4 (FS (FS (FS FZ))) y = nextCat4 (nextCat4 (nextCat4 y))
mixCat4 (FS (FS (FS (FS z)))) _ = case z of {}

-- | 2-ary MLP lookup table encoding 'mixCat4'.
mixTbl4 :: Vec (Vec (Fin N4) N4) N4
mixTbl4 = tabulateSSeq s4 (\x -> tabulateSSeq s4 (mixCat4 x))

-- | All-false binary predicate matrix of size @k x k@ (negative control).
emptyPredTable :: forall {k :: Nat}. SNat k -> PredTable k
emptyPredTable sk = sreplicate sk (sreplicate sk False)

-- | Two-layer numerical Transformer Program: histogram counts, then sum of counts over matching tokens.
tpDoubleCount :: forall {k :: Nat}. SNat k -> TProgram k (VNum : VNum : InitCtx) VNum
tpDoubleCount sk =
    MkTProgram
        ( TLSnoc
            (TLSnoc TLNil (TWidthAttnHead tokVar tokVar (eqPredTable sk) BiDir))
            (TNumAttnHead (VThere tokVar) (VThere tokVar) VHere (eqPredTable sk) BiDir)
        )
        VHere

--------------------------------------------------------------------------------
-- Compile-time theorem witnesses and Refl checks
--------------------------------------------------------------------------------

-- | Compile-time witness of Core Theorem 1 ('decompileTPSound').
ctDecompileTPSound ::
    forall {k :: Nat} {n :: Nat} {ctx :: List VarTy} {outTy :: VarTy}.
    foreach (sk :: SNat k) ->
    foreach (sn :: SNat n) ->
    foreach (tp :: TProgram k ctx outTy) ->
    foreach (xs :: SSeq n (Fin k)) ->
    evalDRASP sn (decompileTP sk tp) xs :~: evalTP sn tp xs
ctDecompileTPSound = decompileTPSound

-- | Compile-time witness of 'raspReverseInvol' for all @n@ and @xs@.
ctRaspReverseInvol ::
    forall {a} {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (xs :: SSeq n a) ->
    raspReverse sn (raspReverse sn xs) :~: xs
ctRaspReverseInvol = raspReverseInvol

-- | Compile-time witness of 'raspReversePointwise' for all @n@, @xs@, and @i@.
ctRaspReversePointwise ::
    forall {a} {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (xs :: SSeq n a) ->
    foreach (i :: Fin n) ->
    sseqAt (raspReverse sn xs) i :~: sseqAt xs (revFin sn i)
ctRaspReversePointwise = raspReversePointwise

-- | Compile-time witness of 'raspCausalWidthSpec' for all @n@ and @i@.
ctRaspCausalWidthSpec ::
    forall {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (i :: Fin n) ->
    sseqAt (raspCausalWidth sn) i :~: Succ (finToNat i)
ctRaspCausalWidthSpec = raspCausalWidthSpec

-- | Compile-time witness of 'raspStrictCausalWidthSpec' for all @n@ and @i@.
ctRaspStrictCausalWidthSpec ::
    forall {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (i :: Fin n) ->
    sseqAt (raspStrictCausalWidth sn) i :~: finToNat i
ctRaspStrictCausalWidthSpec = raspStrictCausalWidthSpec

-- | Compile-time witness of 'raspHistNatConst' for all @n@, @c@, and @i@.
ctRaspHistConst ::
    forall {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (c :: Nat) ->
    foreach (i :: Fin n) ->
    sseqAt (raspHistNat (sreplicate sn c)) i :~: n
ctRaspHistConst = raspHistNatConst

-- | Compile-time witness of 'raspHistNatGeOne' for all @n@, @xs@, and @i@.
ctRaspHistGeOne ::
    forall {n :: Nat}.
    foreach (xs :: SSeq n Nat) ->
    foreach (i :: Fin n) ->
    LE (Succ Zero) (sseqAt (raspHistNat xs) i)
ctRaspHistGeOne = raspHistNatGeOne

-- | Compile-time witness of 'tpReverseInvol' derived through 'decompileTPSound'.
ctTpReverseInvol ::
    forall {k :: Nat} {n :: Nat}.
    foreach (sk :: SNat k) ->
    foreach (sn :: SNat n) ->
    foreach (xs :: SSeq n (Fin k)) ->
    evalTPCat sn (tpReverse sk) (evalTPCat sn (tpReverse sk) xs) :~: xs
ctTpReverseInvol = tpReverseInvol

-- | Compile-time witness of 'tpHistConst' derived through 'decompileTPSound'.
ctTpHistConst ::
    forall {k :: Nat} {n :: Nat}.
    foreach (sk :: SNat k) ->
    foreach (sn :: SNat n) ->
    foreach (c :: Fin k) ->
    foreach (i :: Fin n) ->
    sseqAt (evalTPNum sn (tpHist sk) (sreplicate sn c)) i :~: n
ctTpHistConst = tpHistConst

-- | Compile-time witness of 'tpCausalWidthSpec' derived through 'decompileTPSound'.
ctTpCausalWidthSpec ::
    forall {k :: Nat} {n :: Nat}.
    foreach (sk :: SNat k) ->
    foreach (sn :: SNat n) ->
    foreach (xs :: SSeq n (Fin k)) ->
    foreach (i :: Fin n) ->
    sseqAt (evalTPNum sn (tpCausalWidth sk) xs) i :~: Succ (finToNat i)
ctTpCausalWidthSpec = tpCausalWidthSpec

-- | Compile-time witness that 'decompilePredTable' recognizes 'eqPredTable' as 'RPEq' for all @k@.
ctDecompilePredEq :: forall {k :: Nat}. foreach (sk :: SNat k) -> decompilePredTable sk (eqPredTable sk) :~: RPEq
ctDecompilePredEq = decompilePredEqTable

-- | Concrete compile-time 'Refl' check: reversing @[1, 2, 1, 0, 1]@ yields @[1, 0, 1, 2, 1]@.
ctReverseConcrete5 ::
    raspReverse
        (SS (SS (SS (SS (SS SZ)))))
        (VCons (Succ Zero) (VCons (Succ (Succ Zero)) (VCons (Succ Zero) (VCons Zero (VCons (Succ Zero) VNil)))))
        :~: VCons (Succ Zero) (VCons Zero (VCons (Succ Zero) (VCons (Succ (Succ Zero)) (VCons (Succ Zero) VNil))))
ctReverseConcrete5 = Refl

-- | Concrete compile-time 'Refl' check: causal width at length 5 is @[1, 2, 3, 4, 5]@.
ctCausalWidthConcrete5 ::
    raspCausalWidth (SS (SS (SS (SS (SS SZ)))))
        :~: VCons
                (Succ Zero)
                ( VCons
                    (Succ (Succ Zero))
                    ( VCons
                        (Succ (Succ (Succ Zero)))
                        ( VCons
                            (Succ (Succ (Succ (Succ Zero))))
                            (VCons (Succ (Succ (Succ (Succ (Succ Zero))))) VNil)
                        )
                    )
                )
ctCausalWidthConcrete5 = Refl

-- | Concrete compile-time 'Refl' check: histogram of @[1, 2, 1, 0, 1]@ is @[3, 1, 3, 1, 3]@.
ctHistConcrete5 ::
    raspHistNat
        (VCons (Succ Zero) (VCons (Succ (Succ Zero)) (VCons (Succ Zero) (VCons Zero (VCons (Succ Zero) VNil)))))
        :~: VCons
                (Succ (Succ (Succ Zero)))
                ( VCons
                    (Succ Zero)
                    (VCons (Succ (Succ (Succ Zero))) (VCons (Succ Zero) (VCons (Succ (Succ (Succ Zero))) VNil)))
                )
ctHistConcrete5 = Refl

-- | Concrete compile-time 'Refl' check: 'decompilePredTable' on @I_4@ produces 'RPEq'.
ctDecompileId4 :: decompilePredTable (SS (SS (SS (SS SZ)))) (eqPredTable (SS (SS (SS (SS SZ))))) :~: RPEq
ctDecompileId4 = Refl

--------------------------------------------------------------------------------
-- Proof witness forcing helpers
--------------------------------------------------------------------------------

-- | Force an equality proof to 'Refl'.
forceRefl :: forall {a} {x :: a} {y :: a}. x :~: y -> Bool
forceRefl Refl = True

-- | Force a 'LE' witness to a boolean.
forceLE :: forall {m :: Nat} {n :: Nat}. LE m n -> Bool
forceLE LEZero = True
forceLE (LESucc ev) = forceLE ev

-- | Check a property at every position @i :: Fin n@.
checkAllFin :: forall {n :: Nat}. SNat n -> (Fin n -> Bool) -> Bool
checkAllFin SZ _ = True
checkAllFin (SS m) f = f FZ && checkAllFin m (\j -> f (FS j))

-- | Verify all compiled theorems and concrete outputs for one length @n@ and stream @xs@.
checkLengthSuite ::
    forall {n :: Nat}.
    SNat n ->
    SSeq n (Fin N4) ->
    List (Fin N4) ->
    List Nat ->
    List Nat ->
    List Nat ->
    Bool
checkLengthSuite sn xs expectedRev expectedCausal expectedStrict expectedHist =
    let revOut = raspReverse sn xs
        causalOut = raspCausalWidth sn
        strictOut = raspStrictCausalWidth sn
        histOut = raspHistFin xs
        constStream = sreplicate sn c2
        bridgeOk =
            forceRefl (tabulateSSeqAt sn xs)
                && checkAllFin sn (\i -> forceRefl (sseqAtTabulate sn i (sseqAt xs)))
        revOk =
            toListVec revOut == expectedRev
                && forceRefl (ctRaspReverseInvol sn xs)
                && checkAllFin sn (\i -> forceRefl (ctRaspReversePointwise sn xs i))
        causalOk =
            toListVec causalOut == expectedCausal
                && toListVec strictOut == expectedStrict
                && checkAllFin sn (\i -> forceRefl (ctRaspCausalWidthSpec sn i) && forceRefl (ctRaspStrictCausalWidthSpec sn i))
        histOk =
            toListVec histOut == expectedHist
                && checkAllFin sn (\i -> forceLE (raspHistFinGeOne xs i) && forceLE (raspHistUpperBound eqFin sn xs i))
                && checkAllFin sn (\i -> forceRefl (raspHistFinConst sn c2 i))
                && toListVec (raspHistFin constStream) == toListVec (sreplicate sn (fromSNat sn))
        tpRev = tpReverse s4
        tpH = tpHist s4
        tpCW = tpCausalWidth s4
        tpPS = tpPrevShift s4 shiftTbl4
        tpPairBi = tpPairLookup s4 (mapPredTable s4 nextCat4) BiDir CatClosest mixTbl4
        tpPairCausal = tpPairLookup s4 (mapPredTable s4 nextCat4) Causal CatNearestLeft mixTbl4
        tpDC = tpDoubleCount s4
        tpSoundOk =
            forceRefl (ctDecompileTPSound s4 sn tpRev xs)
                && forceRefl (ctDecompileTPSound s4 sn tpH xs)
                && forceRefl (ctDecompileTPSound s4 sn tpCW xs)
                && forceRefl (ctDecompileTPSound s4 sn tpPS xs)
                && forceRefl (ctDecompileTPSound s4 sn tpPairBi xs)
                && forceRefl (ctDecompileTPSound s4 sn tpPairCausal xs)
                && forceRefl (ctDecompileTPSound s4 sn tpDC xs)
                && evalDRASPCat sn (decompileTP s4 tpRev) xs == evalTPCat sn tpRev xs
                && evalDRASPNum sn (decompileTP s4 tpH) xs == evalTPNum sn tpH xs
                && evalDRASPNum sn (decompileTP s4 tpCW) xs == evalTPNum sn tpCW xs
                && evalDRASPCat sn (decompileTP s4 tpPS) xs == evalTPCat sn tpPS xs
                && evalDRASPCat sn (decompileTP s4 tpPairBi) xs == evalTPCat sn tpPairBi xs
                && evalDRASPCat sn (decompileTP s4 tpPairCausal) xs == evalTPCat sn tpPairCausal xs
                && evalDRASPNum sn (decompileTP s4 tpDC) xs == evalTPNum sn tpDC xs
        tpEndToEndOk =
            forceRefl (tpReverseSpec s4 sn xs)
                && forceRefl (ctTpReverseInvol s4 sn xs)
                && forceRefl (tpHistSpec s4 sn xs)
                && checkAllFin sn (\i -> forceLE (tpHistGeOne s4 sn xs i) && forceRefl (ctTpHistConst s4 sn c2 i))
                && checkAllFin sn (\i -> forceRefl (ctTpCausalWidthSpec s4 sn xs i))
     in bridgeOk && revOk && causalOk && histOk && tpSoundOk && tpEndToEndOk

-- | Check 'tpPrevShiftSpecZero' and 'tpPrevShiftSpecSucc' on non-empty streams.
checkPrevShiftNonEmpty ::
    forall {m :: Nat}.
    SNat m ->
    SSeq (Succ m) (Fin N4) ->
    Bool
checkPrevShiftNonEmpty sm xs =
    forceRefl (tpPrevShiftSpecZero s4 shiftTbl4 sm xs)
        && checkAllFin sm (\j -> forceRefl (tpPrevShiftSpecSucc s4 shiftTbl4 sm xs j))

-- | Verify rational averaging matches Weiss et al. (2021, Section 3) and defaults cleanly.
checkRationalAvg :: Bool
checkRationalAvg =
    let q0 = fromNatQ n0
        q7 = fromNatQ n7
        q10 = fromNatQ (Succ (Succ n8))
        q15 = fromNatQ (Succ (Succ (Succ (Succ (Succ (Succ (Succ n8)))))))
        q20 = MkQ (MkZ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))) Zero) Zero
        q30 = MkQ (MkZ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))))))))))))) Zero) Zero
        vals3 = VCons q10 (VCons q20 (VCons q30 VNil))
        causalAvgs = toListVec (aggregateAvg (causalSel s3) vals3 q0)
        emptyAvgs = toListVec (aggregateAvg (selNone s3) vals3 q7)
     in eqQs causalAvgs [q10, q15, q20]
            && eqQs emptyAvgs [q7, q7, q7]
            && eqQ (sseqAt (aggregateAvg (selNone s1) (VCons q10 VNil) q7) FZ) q7

-- | Verify empty-selection default behavior across explicit-default, BOS, width, and sum modes.
checkEmptySelectionControls :: Bool
checkEmptySelectionControls =
    let f5 = aggregateFirst (selNone s5) seq5 c3
        nl5 = aggregateNearestLeft s5 (selNone s5) seq5 c3
        cl5 = aggregateClosest (selNone s5) seq5 c3
        fb5 = aggregateFirstBOS (selNone s5) seq5
        nlb5 = aggregateNearestLeftBOS s5 (selNone s5) seq5
        clb5 = aggregateClosestBOS (selNone s5) seq5
        w5 = selectorWidth (selNone s5)
        sum5 = aggregateSum (selNone s5) natSeq5
        emptyTP :: TProgram N4 (VCat : InitCtx) VCat
        emptyTP = MkTProgram (TLSnoc TLNil (TCatAttnHead tokVar tokVar tokVar (emptyPredTable s4) BiDir CatFirst)) VHere
        emptyWidthTP :: TProgram N4 (VNum : InitCtx) VNum
        emptyWidthTP = MkTProgram (TLSnoc TLNil (TWidthAttnHead tokVar tokVar (emptyPredTable s4) BiDir)) VHere
        emptyRec = isEqPredTable s4 (emptyPredTable s4)
        tpEmptyCatOut = evalTPCat s5 emptyTP seq5
        drEmptyCatOut = evalDRASPCat s5 (decompileTP s4 emptyTP) seq5
        tpEmptyNumOut = evalTPNum s5 emptyWidthTP seq5
        drEmptyNumOut = evalDRASPNum s5 (decompileTP s4 emptyWidthTP) seq5
     in toListVec f5 == [c3, c3, c3, c3, c3]
            && toListVec nl5 == [c3, c3, c3, c3, c3]
            && toListVec cl5 == [c3, c3, c3, c3, c3]
            && toListVec fb5 == [c1, c1, c1, c1, c1]
            && toListVec nlb5 == [c1, c1, c1, c1, c1]
            && toListVec clb5 == [c1, c1, c1, c1, c1]
            && toListVec w5 == [n0, n0, n0, n0, n0]
            && toListVec sum5 == [n0, n0, n0, n0, n0]
            && not emptyRec
            && tpEmptyCatOut == drEmptyCatOut
            && toListVec tpEmptyCatOut == [c1, c1, c1, c1, c1]
            && tpEmptyNumOut == drEmptyNumOut
            && toListVec tpEmptyNumOut == [n0, n0, n0, n0, n0]

-- | Verify causal masking blocks future matches while bidirectional attention sees them.
checkCausalMaskControl :: Bool
checkCausalMaskControl =
    let xs = VCons c0 (VCons c1 (VCons c2 (VCons c3 (VCons c2 VNil))))
        tbl = constKeyPredTable s4 c3
        tpBi = MkTProgram (TLSnoc TLNil (TCatAttnHead tokVar tokVar tokVar tbl BiDir CatFirst)) VHere
        tpCa = MkTProgram (TLSnoc TLNil (TCatAttnHead tokVar tokVar tokVar tbl Causal CatFirst)) VHere
        biOut = evalTPCat s5 tpBi xs
        caOut = evalTPCat s5 tpCa xs
     in biOut == evalDRASPCat s5 (decompileTP s4 tpBi) xs
            && caOut == evalDRASPCat s5 (decompileTP s4 tpCa) xs
            && toListVec biOut == [c3, c3, c3, c3, c3]
            && toListVec caOut == [c0, c0, c0, c3, c3]
            && biOut /= caOut

-- | Verify 'CatFirst', 'CatNearestLeft', and 'CatClosest' break ties distinctly on multi-match rows.
checkTieBreakingControl :: Bool
checkTieBreakingControl =
    let vals = VCons c0 (VCons c1 (VCons c2 (VCons c3 (VCons c2 VNil))))
        sel :: Selector N5
        sel = tabulateSel s5 (\_ k -> eqFin k FZ || eqFin k (FS FZ) || eqFin k (FS (FS (FS (FS FZ)))))
        q3 = FS (FS (FS FZ))
        firstAt3 = sseqAt (aggregateFirstBOS sel vals) q3
        nearLeftAt3 = sseqAt (aggregateNearestLeftBOS s5 sel vals) q3
        closestAt3 = sseqAt (aggregateClosestBOS sel vals) q3
     in firstAt3 == c0 && nearLeftAt3 == c1 && closestAt3 == c2

-- | Verify non-identity predicate tables decompile to sparse 'RPRules' rather than 'RPEq'.
checkNonIdentityDecompile :: Bool
checkNonIdentityDecompile =
    let rotTbl = mapPredTable s4 nextCat4
        isId = isEqPredTable s4 rotTbl
        isRules = case decompilePredTable s4 rotTbl of
            RPRules _ -> True
            _ -> False
        histPredIsEq = case decompilePredTable s4 (eqPredTable s4) of
            RPEq -> True
            _ -> False
     in not isId && isRules && histPredIsEq && forceRefl (ctDecompilePredEq s4)

-- | Verify non-constant histogram counts differ from constant-@n@ sequences and satisfy 'raspHistMatch'.
checkHistDiscrimination :: Bool
checkHistDiscrimination =
    let xs = VCons c0 (VCons c1 (VCons c2 (VCons c3 (VCons c0 VNil))))
        h = raspHistFin xs
        match04 =
            forceRefl
                ( raspHistMatch
                    eqFin
                    (VCons c0 (VCons c1 (VCons c2 (VCons c3 (VCons c0 VNil)))))
                    FZ
                    (FS (FS (FS (FS FZ))))
                    Refl
                )
     in toListVec h == [n2, n1, n1, n1, n2]
            && toListVec h /= [n5, n5, n5, n5, n5]
            && match04
            && forceLE (ctRaspHistGeOne natSeq5 (FS FZ))
            && forceRefl (ctRaspHistConst s5 n3 (FS (FS FZ)))

-- | All runtime and proof-forcing checks.
allTests :: List (Tuple2 String Bool)
allTests =
    [ ("compile-time Refl checks (reverse5, causalWidth5, hist5, decompileId4)", forceRefl ctReverseConcrete5 && forceRefl ctCausalWidthConcrete5 && forceRefl ctHistConcrete5 && forceRefl ctDecompileId4)
    , ("length n = 0 full DRASP + TProgram + proof suite", checkLengthSuite s0 seq0 [] [] [] [])
    , ("length n = 1 full DRASP + TProgram + proof suite", checkLengthSuite s1 seq1 [c2] [n1] [n0] [n1])
    , ("length n = 2 full DRASP + TProgram + proof suite", checkLengthSuite s2 seq2 [c3, c1] [n1, n2] [n0, n1] [n1, n1])
    , ("length n = 5 full DRASP + TProgram + proof suite", checkLengthSuite s5 seq5 [c1, c0, c1, c2, c1] [n1, n2, n3, n4, n5] [n0, n1, n2, n3, n4] [n3, n1, n3, n1, n3])
    , ("length n = 8 full DRASP + TProgram + proof suite", checkLengthSuite s8 seq8 [c0, c1, c3, c0, c1, c2, c1, c0] [n1, n2, n3, n4, n5, n6, n7, n8] [n0, n1, n2, n3, n4, n5, n6, n7] [n3, n3, n1, n3, n3, n1, n3, n3])
    , ("2-layer tpPrevShift end-to-end proofs (n = 1, 2, 5, 8)", checkPrevShiftNonEmpty s0 seq1 && checkPrevShiftNonEmpty s1 seq2 && checkPrevShiftNonEmpty s4 seq5 && checkPrevShiftNonEmpty s7 seq8)
    , ("exact rational average aggregation (Q) and empty default", checkRationalAvg)
    , ("negative control: empty selection and empty PredTable defaults", checkEmptySelectionControls)
    , ("negative control: Causal vs BiDir masking blocks future tokens", checkCausalMaskControl)
    , ("negative control: CatFirst vs CatNearestLeft vs CatClosest tie-breaking", checkTieBreakingControl)
    , ("decompiler recognition: eqPredTable -> RPEq vs cyclic PredTable -> RPRules", checkNonIdentityDecompile)
    , ("negative control: distinct-token histogram and raspHistMatch", checkHistDiscrimination)
    ]

-- | Run all checks, print one line per check, and exit non-zero on failure.
main :: IO Unit
main = do
    results <- traverse runOne allTests
    let failures = length (filter not results)
        passed = length results - failures
    putStrLn ("DepRASP: " ++ show passed ++ "/" ++ show (length results) ++ " passed")
    unless (failures == 0) exitFailure
  where
    runOne :: Tuple2 String Bool -> IO Bool
    runOne (name, ok) = do
        putStrLn ((if ok then "PASS " else "FAIL ") ++ name)
        pure ok

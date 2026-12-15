{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Standalone verification suite for "Data.Transformer.RASP.Tracr.Dependent".

Checks compile-time length-polymorphic proofs ('compileToTPSound',
'compileDecompileTPId', 'tpRoundTripSem', 'draspRoundTripSem',
'raspDyck1PTFCorrect', 'tpDyck1PTFCorrect', 'raspDyck1Correct',
'tpDyck1Correct', 'decompileInductionHeadEq', 'compileInductionHeadEq',
'tpInductionHeadRecall', and 'emitStmtCountEq'), concrete compile-time 'Refl'
identities, exhaustive Dyck-1 checks across lengths 0 through 6 plus length 8,
induction-head associative recall positive and negative controls, and
human-readable Dependent Haskell and S-expression checkpoint export.
-}
module DepRASPTracr (main, emitDependentHaskell, emitSExpr) where

import Control.Monad (unless)
import Data.Fin.Dependent (Fin (..), weakenFin (..))
import Data.List (intercalate, isInfixOf)
import Data.Nat.Dependent (Nat (..))
import Data.Transformer.RASP.Dependent
import Data.Transformer.RASP.Tracr.Dependent
import Data.Type.Equality.Dependent ((:~:) (Refl))
import Data.Vec.Dependent (Vec (..), toListVec)
import GHC.List (List)
import GHC.Tuple (Tuple2, Unit)
import System.Exit (exitFailure)

--------------------------------------------------------------------------------
-- Shared Peano naturals, singletons, and alphabet tokens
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

s6 :: SNat N6
s6 = SS s5

s7 :: SNat N7
s7 = SS s6

s8 :: SNat N8
s8 = SS s7

c0, c1, c2, c3 :: Fin N4
c0 = FZ
c1 = FS FZ
c2 = FS (FS FZ)
c3 = FS (FS (FS FZ))

op, cl :: Fin DyckAlph
op = tokOpen
cl = tokClose

-- | Structural equality on 'DyckPTF'.
eqDyckPTF :: DyckPTF -> DyckPTF -> Bool
eqDyckPTF DyckT DyckT = True
eqDyckPTF DyckP DyckP = True
eqDyckPTF DyckF DyckF = True
eqDyckPTF _ _ = False

-- | Elementwise equality on lists of 'DyckPTF'.
eqDyckPTFs :: List DyckPTF -> List DyckPTF -> Bool
eqDyckPTFs [] [] = True
eqDyckPTFs (a : as) (b : bs) = eqDyckPTF a b && eqDyckPTFs as bs
eqDyckPTFs _ _ = False

-- | Cyclic successor on @Fin 4@.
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

-- | Composite boolean DRASP predicate exercising 'RPAnd', 'RPOr', 'RPNot', 'RPLe', and 'RPLt'.
draspBoolPredProg :: DRASPProg N4 (VCat : InitCtx) VCat
draspBoolPredProg =
    let predExpr = RPOr (RPAnd RPLe (RPNot RPLt)) (RPAnd RPLt (RPNot RPEq))
     in MkDRASPProg
            (RLSnoc RLNil (RSelectAggCat tokVar tokVar tokVar predExpr Causal CatFirst))
            VHere

-- | Two-layer DRASP program combining 'RSelectWidthCat' with 'RSelectSumCat'.
draspNumSumProg :: DRASPProg N4 (VNum : VNum : InitCtx) VNum
draspNumSumProg =
    MkDRASPProg
        ( RLSnoc
            (RLSnoc RLNil (RSelectWidthCat tokVar tokVar RPLe BiDir))
            (RSelectSumCat (VThere tokVar) (VThere tokVar) VHere RPEq Causal)
        )
        VHere

--------------------------------------------------------------------------------
-- Compile-time theorem witnesses and concrete Refl checks
--------------------------------------------------------------------------------

-- | Compile-time witness of 'compileToTPSound'.
ctCompileToTPSound ::
    forall {k :: Nat} {n :: Nat} {ctx :: List VarTy} {outTy :: VarTy}.
    foreach (sk :: SNat k) ->
    foreach (sn :: SNat n) ->
    foreach (prog :: DRASPProg k ctx outTy) ->
    foreach (xs :: SSeq n (Fin k)) ->
    evalTP sn (compileDRASPToTP sk prog) xs :~: evalDRASP sn prog xs
ctCompileToTPSound = compileToTPSound

-- | Compile-time witness of exact syntactic round-trip 'compileDecompileTPId'.
ctCompileDecompileTPId ::
    forall {k :: Nat} {ctx :: List VarTy} {outTy :: VarTy}.
    foreach (sk :: SNat k) ->
    foreach (tp :: TProgram k ctx outTy) ->
    compileDRASPToTP sk (decompileTP sk tp) :~: tp
ctCompileDecompileTPId = compileDecompileTPId

-- | Compile-time witness of bidirectional round-trip 'tpRoundTripSem'.
ctTpRoundTripSem ::
    forall {k :: Nat} {n :: Nat} {ctx :: List VarTy} {outTy :: VarTy}.
    foreach (sk :: SNat k) ->
    foreach (sn :: SNat n) ->
    foreach (tp :: TProgram k ctx outTy) ->
    foreach (xs :: SSeq n (Fin k)) ->
    evalTP sn (compileDRASPToTP sk (decompileTP sk tp)) xs :~: evalTP sn tp xs
ctTpRoundTripSem = tpRoundTripSem

-- | Compile-time witness of bidirectional round-trip 'draspRoundTripSem'.
ctDraspRoundTripSem ::
    forall {k :: Nat} {n :: Nat} {ctx :: List VarTy} {outTy :: VarTy}.
    foreach (sk :: SNat k) ->
    foreach (sn :: SNat n) ->
    foreach (prog :: DRASPProg k ctx outTy) ->
    foreach (xs :: SSeq n (Fin k)) ->
    evalDRASP sn (decompileTP sk (compileDRASPToTP sk prog)) xs :~: evalDRASP sn prog xs
ctDraspRoundTripSem = draspRoundTripSem

-- | Compile-time witness of 'raspDyck1PTFCorrect' for all lengths @n@.
ctRaspDyck1PTFCorrect ::
    forall {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (xs :: SSeq n (Fin DyckAlph)) ->
    foreach (i :: Fin n) ->
    sseqAt (raspDyck1PTF sn xs) i :~: dyck1PrefixRef xs i
ctRaspDyck1PTFCorrect = raspDyck1PTFCorrect

-- | Compile-time witness of 'tpDyck1PTFCorrect' for all lengths @n@.
ctTpDyck1PTFCorrect ::
    forall {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (xs :: SSeq n (Fin DyckAlph)) ->
    foreach (i :: Fin n) ->
    sseqAt (tpDyck1PTF sn xs) i :~: dyck1PrefixRef xs i
ctTpDyck1PTFCorrect = tpDyck1PTFCorrect

-- | Compile-time witness of 'raspDyck1Correct' for all lengths @n@.
ctRaspDyck1Correct ::
    forall {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (xs :: SSeq n (Fin DyckAlph)) ->
    raspDyck1 sn xs :~: isDyck1Ref xs
ctRaspDyck1Correct = raspDyck1Correct

-- | Compile-time witness of 'tpDyck1Correct' for all lengths @n@.
ctTpDyck1Correct ::
    forall {n :: Nat}.
    foreach (sn :: SNat n) ->
    foreach (xs :: SSeq n (Fin DyckAlph)) ->
    tpDyck1 sn xs :~: isDyck1Ref xs
ctTpDyck1Correct = tpDyck1Correct

-- | Compile-time witness of 'decompileInductionHeadEq' for all @k@.
ctDecompileInductionHeadEq ::
    forall {k :: Nat}.
    foreach (sk :: SNat k) ->
    decompileTP sk (tpInductionHead sk) :~: draspInductionHead sk
ctDecompileInductionHeadEq = decompileInductionHeadEq

-- | Compile-time witness of 'compileInductionHeadEq' for all @k@.
ctCompileInductionHeadEq ::
    forall {k :: Nat}.
    foreach (sk :: SNat k) ->
    compileDRASPToTP sk (draspInductionHead sk) :~: tpInductionHead sk
ctCompileInductionHeadEq = compileInductionHeadEq

-- | Compile-time witness of 'tpInductionHeadRecall' for all @k@ and @m@.
ctTpInductionHeadRecall ::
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
ctTpInductionHeadRecall = tpInductionHeadRecall

-- | Compile-time witness of 'emitStmtCountEq'.
ctEmitStmtCountEq ::
    forall {k :: Nat} {ctx :: List VarTy}.
    foreach (ls :: DRASPLayers k ctx) ->
    listLen (toEmitStmts ls) :~: draspDepth ls
ctEmitStmtCountEq = emitStmtCountEq

-- | Concrete compile-time 'Refl' check: Dyck-1-PTF on @"()())"@ is @"PTPTF"@ (Weiss et al. 2021, Section 5).
ctDyck1PTFConcrete5 ::
    raspDyck1PTF
        (SS (SS (SS (SS (SS SZ)))))
        (VCons FZ (VCons (FS FZ) (VCons FZ (VCons (FS FZ) (VCons (FS FZ) VNil)))))
        :~: VCons DyckP (VCons DyckT (VCons DyckP (VCons DyckT (VCons DyckF VNil))))
ctDyck1PTFConcrete5 = Refl

-- | Concrete compile-time 'Refl' check: compiled 'tpDyck1' accepts @"(())()"@.
ctDyck1Balanced6 ::
    tpDyck1
        (SS (SS (SS (SS (SS (SS SZ))))))
        (VCons FZ (VCons FZ (VCons (FS FZ) (VCons (FS FZ) (VCons FZ (VCons (FS FZ) VNil))))))
        :~: True
ctDyck1Balanced6 = Refl

-- | Concrete compile-time 'Refl' check: compiled 'tpDyck1' rejects @"()())"@.
ctDyck1Unbalanced5 ::
    tpDyck1
        (SS (SS (SS (SS (SS SZ)))))
        (VCons FZ (VCons (FS FZ) (VCons FZ (VCons (FS FZ) (VCons (FS FZ) VNil)))))
        :~: False
ctDyck1Unbalanced5 = Refl

-- | Concrete compile-time 'Refl' check: 2-layer 'tpInductionHead' recalls @c2@ on @[c1, c2, c0, c3, c1]@.
ctInductionRecall5 ::
    sseqAt
        ( evalTPCat
            (SS (SS (SS (SS (SS SZ)))))
            (tpInductionHead (SS (SS (SS (SS SZ)))))
            (VCons (FS FZ) (VCons (FS (FS FZ)) (VCons FZ (VCons (FS (FS (FS FZ))) (VCons (FS FZ) VNil)))))
        )
        (FS (FS (FS (FS FZ))))
        :~: FS (FS FZ)
ctInductionRecall5 = Refl

-- | Helper witness: no strictly later match exists in @[c1, c2, c0, c3, c1]@ after index 1.
ctNoLaterP5 ::
    foreach (p :: Fin N5) ->
    ltFin (FS FZ) p :~: True ->
    leFin p (FS (FS (FS (FS FZ)))) :~: True ->
    eqFin
        ( sseqAt
            ( prevTokStream
                (SS (SS (SS (SS (SS SZ)))))
                (VCons (FS FZ) (VCons (FS (FS FZ)) (VCons FZ (VCons (FS (FS (FS FZ))) (VCons (FS FZ) VNil)))) :: SSeq N5 (Fin N4))
            )
            p
        )
        ( sseqAt
            (VCons (FS FZ) (VCons (FS (FS FZ)) (VCons FZ (VCons (FS (FS (FS FZ))) (VCons (FS FZ) VNil)))) :: SSeq N5 (Fin N4))
            (FS (FS (FS (FS FZ))))
        )
        :~: False
ctNoLaterP5 FZ ltP _ = case ltP of {}
ctNoLaterP5 (FS FZ) ltP _ = case ltP of {}
ctNoLaterP5 (FS (FS FZ)) _ _ = Refl
ctNoLaterP5 (FS (FS (FS FZ))) _ _ = Refl
ctNoLaterP5 (FS (FS (FS (FS FZ)))) _ _ = Refl
ctNoLaterP5 (FS (FS (FS (FS (FS z))))) _ _ = case z of {}

-- | Instantiated proof witness via 'ctTpInductionHeadRecall' on @[c1, c2, c0, c3, c1]@ at @(i = 4, j = 0)@.
ctInductionRecallWitness5 ::
    sseqAt
        ( evalTPCat
            (SS (SS (SS (SS (SS SZ)))))
            (tpInductionHead (SS (SS (SS (SS SZ)))))
            (VCons (FS FZ) (VCons (FS (FS FZ)) (VCons FZ (VCons (FS (FS (FS FZ))) (VCons (FS FZ) VNil)))))
        )
        (FS (FS (FS (FS FZ))))
        :~: FS (FS FZ)
ctInductionRecallWitness5 =
    ctTpInductionHeadRecall
        (SS (SS (SS (SS SZ))))
        (SS (SS (SS (SS SZ))))
        (VCons (FS FZ) (VCons (FS (FS FZ)) (VCons FZ (VCons (FS (FS (FS FZ))) (VCons (FS FZ) VNil)))))
        (FS (FS (FS (FS FZ))))
        FZ
        Refl
        Refl
        ctNoLaterP5

--------------------------------------------------------------------------------
-- Human-readable Dependent Haskell and S-expression checkpoint printers
--------------------------------------------------------------------------------

-- | Convert a Peano natural to an 'Int' for formatting.
natToInt :: Nat -> Int
natToInt Zero = 0
natToInt (Succ n) = 1 + natToInt n

-- | Render a 'SlotName' as a Haskell identifier.
renderSlot :: SlotName -> String
renderSlot SlotTokens = "tokens"
renderSlot SlotOnes = "ones"
renderSlot SlotIndices = "indices"
renderSlot (SlotVar d) = "v" ++ show (natToInt d)

-- | Render a 'MaskMode' constructor.
renderMask :: MaskMode -> String
renderMask BiDir = "BiDir"
renderMask Causal = "Causal"

-- | Render a 'CatAggKind' constructor.
renderAgg :: CatAggKind -> String
renderAgg CatFirst = "CatFirst"
renderAgg CatNearestLeft = "CatNearestLeft"
renderAgg CatClosest = "CatClosest"

-- | Render a 'PosPred' constructor.
renderPosPred :: PosPred -> String
renderPosPred PosEq = "PosEq"
renderPosPred PosLe = "PosLe"
renderPosPred PosLt = "PosLt"
renderPosPred PosAntiDiag = "PosAntiDiag"
renderPosPred PosPrev = "PosPrev"

-- | Render a 'VarTy' output stream type.
renderOutType :: Nat -> VarTy -> String
renderOutType k VCat = "SSeq n (Fin " ++ show (natToInt k) ++ ")"
renderOutType _ VNum = "SSeq n Nat"
renderOutType _ VPos = "SSeq n (Fin n)"

-- | Render a Peano natural list as a compact bracketed list.
renderNatList :: List Nat -> String
renderNatList ns = "[" ++ intercalate ", " (map (show . natToInt) ns) ++ "]"

-- | Render nested Peano natural lists.
renderNatMat :: List (List Nat) -> String
renderNatMat rows = "[" ++ intercalate ", " (map renderNatList rows) ++ "]"

-- | Render an 'EmitPred' in Dependent Haskell syntax.
renderPredHS :: EmitPred -> String
renderPredHS EPEq = "RPEq"
renderPredHS EPLe = "RPLe"
renderPredHS EPLt = "RPLt"
renderPredHS (EPNot p) = "(RPNot " ++ renderPredHS p ++ ")"
renderPredHS (EPAnd p1 p2) = "(RPAnd " ++ renderPredHS p1 ++ " " ++ renderPredHS p2 ++ ")"
renderPredHS (EPOr p1 p2) = "(RPOr " ++ renderPredHS p1 ++ " " ++ renderPredHS p2 ++ ")"
renderPredHS (EPRules rows) = "(RPRules " ++ renderNatMat rows ++ ")"

-- | Render one 'EmitStmt' as a @let@-binding in Dependent Haskell syntax.
renderStmtHS :: EmitStmt -> String
renderStmtHS (ESelectAggCat d kS qS vS p mask agg) =
    "    v"
        ++ show (natToInt d)
        ++ " = aggregateCatBOS "
        ++ renderAgg agg
        ++ " sn (maskSel "
        ++ renderMask mask
        ++ " sn (selectRaspPred "
        ++ renderPredHS p
        ++ " "
        ++ renderSlot kS
        ++ " "
        ++ renderSlot qS
        ++ ")) "
        ++ renderSlot vS
renderStmtHS (ESelectAggPos d kS qS vS p mask agg) =
    "    v"
        ++ show (natToInt d)
        ++ " = aggregateCatBOS "
        ++ renderAgg agg
        ++ " sn (maskSel "
        ++ renderMask mask
        ++ " sn (selectPos sn "
        ++ renderPosPred p
        ++ " "
        ++ renderSlot kS
        ++ " "
        ++ renderSlot qS
        ++ ")) "
        ++ renderSlot vS
renderStmtHS (ESelectSumCat d kS qS vS p mask) =
    "    v"
        ++ show (natToInt d)
        ++ " = aggregateSum (maskSel "
        ++ renderMask mask
        ++ " sn (selectRaspPred "
        ++ renderPredHS p
        ++ " "
        ++ renderSlot kS
        ++ " "
        ++ renderSlot qS
        ++ ")) "
        ++ renderSlot vS
renderStmtHS (ESelectWidthCat d kS qS p mask) =
    "    v"
        ++ show (natToInt d)
        ++ " = selectorWidth (maskSel "
        ++ renderMask mask
        ++ " sn (selectRaspPred "
        ++ renderPredHS p
        ++ " "
        ++ renderSlot kS
        ++ " "
        ++ renderSlot qS
        ++ "))"
renderStmtHS (ESelectSumPos d kS qS vS p mask) =
    "    v"
        ++ show (natToInt d)
        ++ " = aggregateSum (maskSel "
        ++ renderMask mask
        ++ " sn (selectPos sn "
        ++ renderPosPred p
        ++ " "
        ++ renderSlot kS
        ++ " "
        ++ renderSlot qS
        ++ ")) "
        ++ renderSlot vS
renderStmtHS (ESelectWidthPos d kS qS p mask) =
    "    v"
        ++ show (natToInt d)
        ++ " = selectorWidth (maskSel "
        ++ renderMask mask
        ++ " sn (selectPos sn "
        ++ renderPosPred p
        ++ " "
        ++ renderSlot kS
        ++ " "
        ++ renderSlot qS
        ++ "))"
renderStmtHS (EMapCatTable d inS tbl) =
    "    v"
        ++ show (natToInt d)
        ++ " = smap (lookupTable1 "
        ++ renderNatList tbl
        ++ ") "
        ++ renderSlot inS
renderStmtHS (EZipCatTable d inS1 inS2 tbl) =
    "    v"
        ++ show (natToInt d)
        ++ " = szipWith (lookupTable2 "
        ++ renderNatMat tbl
        ++ ") "
        ++ renderSlot inS1
        ++ " "
        ++ renderSlot inS2

-- | Pretty-print a decompiled 'DRASPProg' as human-readable Dependent Haskell source.
emitDependentHaskell ::
    forall {k :: Nat} {ctx :: List VarTy} {outTy :: VarTy}.
    String ->
    SNat k ->
    VarTy ->
    DRASPProg k ctx outTy ->
    String
emitDependentHaskell fnName sk outTy prog =
    case toEmitProgram sk outTy prog of
        MkEmitProgram kNat ty stmts outSlot ->
            unlines
                ( [ fnName ++ " :: forall {n :: Nat}. SNat n -> SSeq n (Fin " ++ show (natToInt kNat) ++ ") -> " ++ renderOutType kNat ty
                  , fnName ++ " sn tokens ="
                  , "  let ones = sreplicate sn (Succ Zero)"
                  , "      indices = Data.Transformer.RASP.Dependent.indices sn"
                  ]
                    ++ map ("  " ++) (map renderStmtHS stmts)
                    ++ ["   in " ++ renderSlot outSlot]
                )

-- | Render an 'EmitPred' as an S-expression.
renderPredSExpr :: EmitPred -> String
renderPredSExpr EPEq = "eq"
renderPredSExpr EPLe = "le"
renderPredSExpr EPLt = "lt"
renderPredSExpr (EPNot p) = "(not " ++ renderPredSExpr p ++ ")"
renderPredSExpr (EPAnd p1 p2) = "(and " ++ renderPredSExpr p1 ++ " " ++ renderPredSExpr p2 ++ ")"
renderPredSExpr (EPOr p1 p2) = "(or " ++ renderPredSExpr p1 ++ " " ++ renderPredSExpr p2 ++ ")"
renderPredSExpr (EPRules rows) = "(rules " ++ unwords (map renderNatList rows) ++ ")"

-- | Render one 'EmitStmt' as an S-expression.
renderStmtSExpr :: EmitStmt -> String
renderStmtSExpr (ESelectAggCat d kS qS vS p mask agg) =
    "(let v" ++ show (natToInt d) ++ " (agg-cat " ++ renderAgg agg ++ " " ++ renderMask mask ++ " " ++ renderPredSExpr p ++ " " ++ renderSlot kS ++ " " ++ renderSlot qS ++ " " ++ renderSlot vS ++ "))"
renderStmtSExpr (ESelectAggPos d kS qS vS p mask agg) =
    "(let v" ++ show (natToInt d) ++ " (agg-pos " ++ renderAgg agg ++ " " ++ renderMask mask ++ " " ++ renderPosPred p ++ " " ++ renderSlot kS ++ " " ++ renderSlot qS ++ " " ++ renderSlot vS ++ "))"
renderStmtSExpr (ESelectSumCat d kS qS vS p mask) =
    "(let v" ++ show (natToInt d) ++ " (sum-cat " ++ renderMask mask ++ " " ++ renderPredSExpr p ++ " " ++ renderSlot kS ++ " " ++ renderSlot qS ++ " " ++ renderSlot vS ++ "))"
renderStmtSExpr (ESelectWidthCat d kS qS p mask) =
    "(let v" ++ show (natToInt d) ++ " (width-cat " ++ renderMask mask ++ " " ++ renderPredSExpr p ++ " " ++ renderSlot kS ++ " " ++ renderSlot qS ++ "))"
renderStmtSExpr (ESelectSumPos d kS qS vS p mask) =
    "(let v" ++ show (natToInt d) ++ " (sum-pos " ++ renderMask mask ++ " " ++ renderPosPred p ++ " " ++ renderSlot kS ++ " " ++ renderSlot qS ++ " " ++ renderSlot vS ++ "))"
renderStmtSExpr (ESelectWidthPos d kS qS p mask) =
    "(let v" ++ show (natToInt d) ++ " (width-pos " ++ renderMask mask ++ " " ++ renderPosPred p ++ " " ++ renderSlot kS ++ " " ++ renderSlot qS ++ "))"
renderStmtSExpr (EMapCatTable d inS tbl) =
    "(let v" ++ show (natToInt d) ++ " (mlp1 " ++ renderSlot inS ++ " " ++ renderNatList tbl ++ "))"
renderStmtSExpr (EZipCatTable d inS1 inS2 tbl) =
    "(let v" ++ show (natToInt d) ++ " (mlp2 " ++ renderSlot inS1 ++ " " ++ renderSlot inS2 ++ " " ++ renderNatMat tbl ++ "))"

-- | Pretty-print a decompiled 'DRASPProg' as a checkpoint S-expression.
emitSExpr ::
    forall {k :: Nat} {ctx :: List VarTy} {outTy :: VarTy}.
    SNat k ->
    VarTy ->
    DRASPProg k ctx outTy ->
    String
emitSExpr sk outTy prog =
    case toEmitProgram sk outTy prog of
        MkEmitProgram kNat _ stmts outSlot ->
            "(drasp-program (alphabet "
                ++ show (natToInt kNat)
                ++ ") "
                ++ unwords (map renderStmtSExpr stmts)
                ++ " (out "
                ++ renderSlot outSlot
                ++ "))"

--------------------------------------------------------------------------------
-- Proof witness forcing and exhaustive runtime suites
--------------------------------------------------------------------------------

-- | Force an equality proof to 'Refl'.
forceRefl :: forall {a} {x :: a} {y :: a}. x :~: y -> Bool
forceRefl Refl = True

-- | Check a property at every position @i :: Fin n@.
checkAllFin :: forall {n :: Nat}. SNat n -> (Fin n -> Bool) -> Bool
checkAllFin SZ _ = True
checkAllFin (SS m) f = f FZ && checkAllFin m (\j -> f (FS j))

-- | Enumerate all @2^n@ binary parenthesis sequences of length @n@.
allDyckSeqs :: forall {n :: Nat}. SNat n -> List (SSeq n (Fin DyckAlph))
allDyckSeqs SZ = [VNil]
allDyckSeqs (SS m) =
    let rest = allDyckSeqs m
     in map (VCons op) rest ++ map (VCons cl) rest

-- | Verify all bidirectional Tracr compiler / decompiler theorems on one input stream.
checkBidirectionalOn :: forall {n :: Nat}. SNat n -> SSeq n (Fin N4) -> Bool
checkBidirectionalOn sn xs =
    let tRev = tpReverse s4
        tHist = tpHist s4
        tCW = tpCausalWidth s4
        tPS = tpPrevShift s4 shiftTbl4
        tPair = tpPairLookup s4 (mapPredTable s4 nextCat4) Causal CatNearestLeft mixTbl4
        tInd = tpInductionHead s4
        dBool = draspBoolPredProg
        dSum = draspNumSumProg
        tBool = compileDRASPToTP s4 dBool
        tSum = compileDRASPToTP s4 dSum
     in forceRefl (ctCompileDecompileTPId s4 tRev)
            && forceRefl (ctCompileDecompileTPId s4 tHist)
            && forceRefl (ctCompileDecompileTPId s4 tCW)
            && forceRefl (ctCompileDecompileTPId s4 tPS)
            && forceRefl (ctCompileDecompileTPId s4 tPair)
            && forceRefl (ctCompileDecompileTPId s4 tInd)
            && forceRefl (ctTpRoundTripSem s4 sn tRev xs)
            && forceRefl (ctTpRoundTripSem s4 sn tHist xs)
            && forceRefl (ctTpRoundTripSem s4 sn tCW xs)
            && forceRefl (ctTpRoundTripSem s4 sn tPS xs)
            && forceRefl (ctTpRoundTripSem s4 sn tPair xs)
            && forceRefl (ctTpRoundTripSem s4 sn tInd xs)
            && forceRefl (ctCompileToTPSound s4 sn dBool xs)
            && forceRefl (ctCompileToTPSound s4 sn dSum xs)
            && forceRefl (ctDraspRoundTripSem s4 sn dBool xs)
            && forceRefl (ctDraspRoundTripSem s4 sn dSum xs)
            && evalTPCat sn tBool xs == evalDRASPCat sn dBool xs
            && evalTPNum sn tSum xs == evalDRASPNum sn dSum xs
            && evalTPCat sn tInd xs == evalDRASPCat sn (draspInductionHead s4) xs

-- | Check bidirectional bridge across lengths @n = 0, 1, 2, 5, 8@.
checkBidirectionalSuite :: Bool
checkBidirectionalSuite =
    let q0 = VNil
        q1 = VCons c2 VNil
        q2 = VCons c1 (VCons c3 VNil)
        q5 = VCons c1 (VCons c2 (VCons c0 (VCons c3 (VCons c1 VNil))))
        q8 = VCons c0 (VCons c1 (VCons c2 (VCons c1 (VCons c0 (VCons c3 (VCons c1 (VCons c0 VNil)))))))
        nextTbl = mapPredTable s4 nextCat4
     in checkBidirectionalOn s0 q0
            && checkBidirectionalOn s1 q1
            && checkBidirectionalOn s2 q2
            && checkBidirectionalOn s5 q5
            && checkBidirectionalOn s8 q8
            && forceRefl (compilePredEqTable s4)
            && forceRefl (compileDecompilePredTable s4 nextTbl)

-- | Check one parenthesis sequence against RASP, compiled TProgram, and stack-depth spec.
checkOneDyck :: forall {n :: Nat}. SNat n -> SSeq n (Fin DyckAlph) -> Bool
checkOneDyck sn xs =
    let rWhole = raspDyck1 sn xs
        tWhole = tpDyck1 sn xs
        refWhole = isDyck1Ref xs
        rPTF = toListVec (raspDyck1PTF sn xs)
        tPTF = toListVec (tpDyck1PTF sn xs)
        refPTF = toListVec (tabulateSSeq sn (dyck1PrefixRef xs))
     in rWhole == refWhole
            && tWhole == refWhole
            && eqDyckPTFs rPTF refPTF
            && eqDyckPTFs tPTF refPTF
            && forceRefl (ctRaspDyck1Correct sn xs)
            && forceRefl (ctTpDyck1Correct sn xs)
            && checkAllFin sn (\i -> forceRefl (ctRaspDyck1PTFCorrect sn xs i) && forceRefl (ctTpDyck1PTFCorrect sn xs i))
            && checkAllFin sn (\i -> forceRefl (draspTokCountSpec op sn xs i) && forceRefl (tpTokCountSpec cl sn xs i))

-- | Exhaustively verify all @2^n@ sequences for @n = 0..6@ (127 sequences total).
checkDyckExhaustive0to6 :: Bool
checkDyckExhaustive0to6 =
    let c0s = all (checkOneDyck s0) (allDyckSeqs s0)
        c1s = all (checkOneDyck s1) (allDyckSeqs s1)
        c2s = all (checkOneDyck s2) (allDyckSeqs s2)
        c3s = all (checkOneDyck s3) (allDyckSeqs s3)
        c4s = all (checkOneDyck s4) (allDyckSeqs s4)
        c5s = all (checkOneDyck s5) (allDyckSeqs s5)
        c6s = all (checkOneDyck s6) (allDyckSeqs s6)
        balancedCount6 = length (filter (tpDyck1 s6) (allDyckSeqs s6))
     in -- Catalan number C_3 = 5 balanced Dyck-1 strings of length 6.
        c0s && c1s && c2s && c3s && c4s && c5s && c6s && balancedCount6 == 5

-- | Check length-8 balanced and unbalanced Dyck-1 edge cases and negative controls.
checkDyckLength8Controls :: Bool
checkDyckLength8Controls =
    let nested8 = VCons op (VCons op (VCons op (VCons op (VCons cl (VCons cl (VCons cl (VCons cl VNil)))))))
        mixed8 = VCons op (VCons op (VCons cl (VCons op (VCons cl (VCons cl (VCons op (VCons cl VNil)))))))
        underflow8 = VCons op (VCons op (VCons cl (VCons cl (VCons cl (VCons op (VCons op (VCons cl VNil)))))))
        openEnd8 = VCons op (VCons op (VCons op (VCons op (VCons op (VCons op (VCons op (VCons op VNil)))))))
        closeFirst8 = VCons cl (VCons op (VCons op (VCons cl (VCons op (VCons cl (VCons op (VCons cl VNil)))))))
     in checkOneDyck s8 nested8
            && checkOneDyck s8 mixed8
            && checkOneDyck s8 underflow8
            && checkOneDyck s8 openEnd8
            && checkOneDyck s8 closeFirst8
            && tpDyck1 s8 nested8
            && tpDyck1 s8 mixed8
            && not (tpDyck1 s8 underflow8)
            && not (tpDyck1 s8 openEnd8)
            && not (tpDyck1 s8 closeFirst8)
            -- Underflow at position 4 permanently locks DyckF even though final open == close == 4.
            && eqDyckPTF (sseqAt (tpDyck1PTF s8 underflow8) (maxFin s7)) DyckF

-- | Verify 2-layer induction head associative recall, recency tie-breaking, and BOS fallback.
checkInductionHeadSuite :: Bool
checkInductionHeadSuite =
    let
        -- [c1, c2, c0, c3, c1]: query c1 at index 4 recalls c2 (after c1 at index 0).
        p5 = VCons c1 (VCons c2 (VCons c0 (VCons c3 (VCons c1 VNil))))
        out5 = evalTPCat s5 (tpInductionHead s4) p5
        -- [c0, c2, c1, c3, c2, c0, c1, c0]: at index 6 (c1) recalls c3; at index 7 (c0) recalls c1.
        p8 = VCons c0 (VCons c2 (VCons c1 (VCons c3 (VCons c2 (VCons c0 (VCons c1 (VCons c0 VNil)))))))
        out8 = evalTPCat s8 (tpInductionHead s4) p8
        -- Overwritten key [c1, c2, c1, c3, c0, c1]: index 5 (c1) recalls most recent value c3 (not c2).
        pRec = VCons c1 (VCons c2 (VCons c1 (VCons c3 (VCons c0 (VCons c1 VNil)))))
        outRec = evalTPCat s6 (tpInductionHead s4) pRec
        -- Negative control: unseen query c3 at index 3 falls back to BOS c0.
        pNeg = VCons c0 (VCons c1 (VCons c2 (VCons c3 VNil)))
        outNeg = evalTPCat s4 (tpInductionHead s4) pNeg
        i4 = FS (FS (FS (FS FZ)))
        i5 = FS i4
        i6 = FS (FS (FS (FS (FS (FS FZ)))))
        i7 = FS i6
        recallWitnessOk = forceRefl ctInductionRecallWitness5
     in
        forceRefl (ctDecompileInductionHeadEq s4)
            && forceRefl (ctCompileInductionHeadEq s4)
            && recallWitnessOk
            && sseqAt out5 i4 == c2
            && sseqAt out8 i6 == c3
            && sseqAt out8 i7 == c1
            && sseqAt outRec i5 == c3
            && sseqAt outRec i5 /= c2
            && sseqAt outNeg (FS (FS (FS FZ))) == c0
            && forceRefl (prevTokAtZero s4 p5)
            && checkAllFin s4 (\j -> forceRefl (prevTokAtSucc s4 p5 j))

-- | Verify Dependent Haskell and S-expression export on decompiled Transformer Programs.
checkCheckpointExport :: Bool
checkCheckpointExport =
    let dRev = decompileTP s4 (tpReverse s4)
        dHist = decompileTP s4 (tpHist s4)
        dCW = decompileTP s4 (tpCausalWidth s4)
        dOpen = decompileTP s2 (tpTokCount op)
        dInd = decompileTP s4 (tpInductionHead s4)
        dPair = decompileTP s4 (tpPairLookup s4 (mapPredTable s4 nextCat4) Causal CatNearestLeft mixTbl4)
        hsRev = emitDependentHaskell "decompiledReverse" s4 VCat dRev
        hsHist = emitDependentHaskell "decompiledHist" s4 VNum dHist
        hsCW = emitDependentHaskell "decompiledCausalWidth" s4 VNum dCW
        hsOpen = emitDependentHaskell "decompiledOpenCount" s2 VNum dOpen
        hsInd = emitDependentHaskell "decompiledInductionHead" s4 VCat dInd
        hsPair = emitDependentHaskell "decompiledPairLookup" s4 VCat dPair
        sxInd = emitSExpr s4 VCat dInd
        sxHist = emitSExpr s4 VNum dHist
        countsOk =
            case (dRev, dHist, dInd, dPair) of
                (MkDRASPProg l1 _, MkDRASPProg l2 _, MkDRASPProg l3 _, MkDRASPProg l4 _) ->
                    forceRefl (ctEmitStmtCountEq l1)
                        && forceRefl (ctEmitStmtCountEq l2)
                        && forceRefl (ctEmitStmtCountEq l3)
                        && forceRefl (ctEmitStmtCountEq l4)
     in countsOk
            && ("PosAntiDiag" `isInfixOf` hsRev)
            && ("CatFirst" `isInfixOf` hsRev)
            && ("selectorWidth" `isInfixOf` hsHist)
            && ("RPEq" `isInfixOf` hsHist)
            && ("PosLe" `isInfixOf` hsCW)
            && ("Causal" `isInfixOf` hsOpen)
            && ("RPRules" `isInfixOf` hsOpen)
            && ("PosPrev" `isInfixOf` hsInd)
            && ("RPEq" `isInfixOf` hsInd)
            && ("CatNearestLeft" `isInfixOf` hsInd)
            && ("lookupTable2" `isInfixOf` hsPair)
            && ("(agg-pos CatNearestLeft Causal PosPrev indices indices tokens)" `isInfixOf` sxInd)
            && ("(agg-cat CatNearestLeft Causal eq v0 tokens tokens)" `isInfixOf` sxInd)
            && ("(width-cat BiDir eq tokens tokens)" `isInfixOf` sxHist)

-- | All runtime and proof-forcing checks.
allTests :: List (Tuple2 String Bool)
allTests =
    [ ("compile-time Refl checks (Dyck1PTF5, Dyck1Balanced6, Dyck1Unbalanced5, InductionRecall5)", forceRefl ctDyck1PTFConcrete5 && forceRefl ctDyck1Balanced6 && forceRefl ctDyck1Unbalanced5 && forceRefl ctInductionRecall5)
    , ("bidirectional Tracr compiler/decompiler suite (n = 0, 1, 2, 5, 8 + boolean preds)", checkBidirectionalSuite)
    , ("Dyck-1 exhaustive verification across all 127 strings of lengths 0..6 (Catalan C_3 = 5)", checkDyckExhaustive0to6)
    , ("Dyck-1 length-8 balanced, unbalanced, underflow, and negative controls", checkDyckLength8Controls)
    , ("2-layer induction head associative recall, recency, proof witness, and BOS fallback", checkInductionHeadSuite)
    , ("decompiled checkpoint export (Dependent Haskell + S-expression + layer-count proof)", checkCheckpointExport)
    ]

-- | Run one named check and print PASS or FAIL.
runOne :: Tuple2 String Bool -> IO Bool
runOne (name, ok) = do
    putStrLn ((if ok then "PASS " else "FAIL ") ++ name)
    pure ok

-- | Run all checks, print sample decompiled Dependent Haskell output, and exit non-zero on failure.
main :: IO Unit
main = do
    results <- traverse runOne allTests
    putStrLn "--- Sample decompiled Dependent Haskell (tpInductionHead, k = 4) ---"
    putStr (emitDependentHaskell "decompiledInductionHead" s4 VCat (decompileTP s4 (tpInductionHead s4)))
    putStrLn "--- Sample checkpoint S-expression (tpInductionHead, k = 4) ---"
    putStrLn (emitSExpr s4 VCat (decompileTP s4 (tpInductionHead s4)))
    let failures = length (filter not results)
        passed = length results - failures
    putStrLn ("DepRASPTracr: " ++ show passed ++ "/" ++ show (length results) ++ " passed")
    unless (failures == 0) exitFailure

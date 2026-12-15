{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE LambdaCase #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Standalone verification suite for Lafont Interaction Combinators and lock-free parallel confluence.
module Main (main) where

import Data.Algebra.Combinatory.GoI.Dependent (
    Addr (..),
    AtomKind (..),
    GoI (..),
    Wire (..),
    compileBCI (..),
 )
import Data.Algebra.Combinatory.GoI.INet.Dependent (
    ActivePair (..),
    CellEntry (..),
    CellEqv (..),
    CellId (..),
    CellKind (..),
    DisjointActiveBatch (..),
    DisjointFromBatch (..),
    DisjointPairs (..),
    Endpoint (..),
    INet (..),
    IsActivePair (..),
    IsCellKind (..),
    NetEqv (..),
    ReadoutTree (..),
    Slot (..),
    WireEqv (..),
    WireOp (..),
    applyCellEntries (..),
    applyWireOps (..),
    bciRedexISound,
    compileBCIGoIAgree,
    compileBCIIsConOnly,
    compileBCIToINet (..),
    compileBCIValidNet,
    compileGoIToINet (..),
    findDisjointBatch,
    isActivePairBool,
    lookupCell (..),
    lookupWire (..),
    netCells (..),
    netWires (..),
    normalizeNet,
    readoutNet,
    stepPair (..),
    stepPairCommutes,
    stepPairPreservesConOnly,
    stepPairPreservesValid,
    stepParallelLockFree (..),
    stepParallelLockFreeEqSeq,
    stepParallelSwap,
 )
import Data.Logic.Hilbert.Dependent (HTerm (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality.Dependent ((:~:) (Refl))
import System.Exit (exitFailure)

-- ---------------------------------------------------------------------------
-- Helpers and concrete test nets
-- ---------------------------------------------------------------------------

n0, n1, n2, n3, n4, n5, n20 :: Nat
n0 = Zero
n1 = Succ n0
n2 = Succ n1
n3 = Succ n2
n4 = Succ n3
n5 = Succ n4
n20 = Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))

-- | Build an 'INet' from explicit cell declarations and undirected wire pairs.
mkNet :: [CellEntry] -> [(Endpoint, Endpoint)] -> INet
mkNet cs ws = MkINet (applyCellEntries cs []) (applyWireOps [WOConnectFresh a b | (a, b) <- ws] [])

-- | Check pointwise agreement on a list of cells and endpoints.
netsAgreeOn :: INet -> INet -> [CellId] -> [Endpoint] -> Bool
netsAgreeOn net1 net2 cs es =
    all (\c -> lookupCell (netCells net1) c == lookupCell (netCells net2) c) cs
        && all (\e -> lookupWire (netWires net1) e == lookupWire (netWires net2) e) es

-- | Two disjoint CON-CON active pairs connected aux-to-aux: A -- v1.a1, u1.a1 -- u2.a1, v2.a1 -- B.
chainTwoConNet :: INet
chainTwoConNet =
    mkNet
        [ MkCellEntry (RootCell n0) (Just CKCon)
        , MkCellEntry (RootCell n1) (Just CKCon)
        , MkCellEntry (RootCell n2) (Just CKCon)
        , MkCellEntry (RootCell n3) (Just CKCon)
        ]
        [ (EPort (RootCell n0) SPrin, EPort (RootCell n1) SPrin)
        , (EPort (RootCell n2) SPrin, EPort (RootCell n3) SPrin)
        , (EFree n0, EPort (RootCell n1) SAux1)
        , (EPort (RootCell n0) SAux1, EPort (RootCell n2) SAux1)
        , (EPort (RootCell n3) SAux1, EFree n1)
        , (EFree n2, EPort (RootCell n0) SAux2)
        , (EPort (RootCell n1) SAux2, EFree n3)
        , (EFree n4, EPort (RootCell n2) SAux2)
        , (EPort (RootCell n3) SAux2, EFree n5)
        ]

-- | Mixed parallel net: pair 1 is DUP(0)-CON commutation, pair 2 is CON-CON annihilation, linked aux-to-aux.
mixedCommuteAnnihilateNet :: INet
mixedCommuteAnnihilateNet =
    mkNet
        [ MkCellEntry (RootCell n0) (Just (CKDup n0))
        , MkCellEntry (RootCell n1) (Just CKCon)
        , MkCellEntry (RootCell n2) (Just CKCon)
        , MkCellEntry (RootCell n3) (Just CKCon)
        ]
        [ (EPort (RootCell n0) SPrin, EPort (RootCell n1) SPrin)
        , (EPort (RootCell n2) SPrin, EPort (RootCell n3) SPrin)
        , (EPort (RootCell n0) SAux1, EPort (RootCell n2) SAux1)
        , (EPort (RootCell n3) SAux1, EFree n0)
        , (EPort (RootCell n0) SAux2, EFree n1)
        , (EPort (RootCell n1) SAux1, EFree n2)
        , (EPort (RootCell n1) SAux2, EFree n3)
        , (EPort (RootCell n2) SAux2, EFree n4)
        , (EPort (RootCell n3) SAux2, EFree n5)
        ]

-- | Two disjoint active pairs whose auxiliary ports form a closed 4-cycle: u1.a1 <-> u2.a1, v1.a1 <-> v2.a1.
fourCycleNet :: INet
fourCycleNet =
    mkNet
        [ MkCellEntry (RootCell n0) (Just CKCon)
        , MkCellEntry (RootCell n1) (Just CKCon)
        , MkCellEntry (RootCell n2) (Just CKCon)
        , MkCellEntry (RootCell n3) (Just CKCon)
        ]
        [ (EPort (RootCell n0) SPrin, EPort (RootCell n1) SPrin)
        , (EPort (RootCell n2) SPrin, EPort (RootCell n3) SPrin)
        , (EPort (RootCell n0) SAux1, EPort (RootCell n2) SAux1)
        , (EPort (RootCell n1) SAux1, EPort (RootCell n3) SAux1)
        , (EPort (RootCell n0) SAux2, EFree n0)
        , (EPort (RootCell n1) SAux2, EFree n1)
        , (EPort (RootCell n2) SAux2, EFree n2)
        , (EPort (RootCell n3) SAux2, EFree n3)
        ]

-- | DUP-DUP net parameterized by the two duplicator levels.
dupDupNet :: Nat -> Nat -> INet
dupDupNet l1 l2 =
    mkNet
        [ MkCellEntry (RootCell n0) (Just (CKDup l1))
        , MkCellEntry (RootCell n1) (Just (CKDup l2))
        ]
        [ (EPort (RootCell n0) SPrin, EPort (RootCell n1) SPrin)
        , (EPort (RootCell n0) SAux1, EFree n0)
        , (EPort (RootCell n0) SAux2, EFree n1)
        , (EPort (RootCell n1) SAux1, EFree n2)
        , (EPort (RootCell n1) SAux2, EFree n3)
        ]

-- | ERA-CON erasure net: ERA(0) meets CON(1) with aux ports wired to free ports 0 and 1.
eraConNet :: INet
eraConNet =
    mkNet
        [ MkCellEntry (RootCell n0) (Just CKEra)
        , MkCellEntry (RootCell n1) (Just CKCon)
        ]
        [ (EPort (RootCell n0) SPrin, EPort (RootCell n1) SPrin)
        , (EPort (RootCell n1) SAux1, EFree n0)
        , (EPort (RootCell n1) SAux2, EFree n1)
        ]

-- | ERA-ERA erasure net.
eraEraNet :: INet
eraEraNet =
    mkNet
        [ MkCellEntry (RootCell n0) (Just CKEra)
        , MkCellEntry (RootCell n1) (Just CKEra)
        ]
        [ (EPort (RootCell n0) SPrin, EPort (RootCell n1) SPrin)
        ]

-- ---------------------------------------------------------------------------
-- Machine-checked compile-time proof witnesses exercised at runtime
-- ---------------------------------------------------------------------------

-- | Exercise universal Lafont proofs on @compileBCIToINet (HApp HI HI)@.
proofCompiledII ::
    foreach (m :: Maybe INet) ->
    compileBCIToINet (HApp HI HI) :~: m ->
    Bool
proofCompiledII Nothing eq = case eq of {}
proofCompiledII (Just net) eq =
    case compileBCIGoIAgree (HApp HI HI) (GApp (GAtom AKI) (GAtom AKI)) Refl of
        Refl ->
            case bciRedexISound
                HI
                net
                (EPort (SplitR (RootCell Zero)) SPrin)
                eq
                (case eq of Refl -> Refl)
                (\case {})
                (\case {})
                (\case {})
                (\case {})
                (\case {})
                (\case {}) of
                Refl ->
                    case stepPairPreservesValid
                        net
                        (SplitR (SplitL (RootCell Zero)))
                        (SplitL (SplitL (RootCell Zero)))
                        (compileBCIValidNet (HApp HI HI) net eq)
                        (MkIsActivePair (MkIsCellKind CKCon) (MkIsCellKind CKCon) (\case {}) (case eq of Refl -> Refl) (case eq of Refl -> Refl) (case eq of Refl -> Refl)) of
                        _ ->
                            case stepPairPreservesConOnly
                                net
                                (SplitR (SplitL (RootCell Zero)))
                                (SplitL (SplitL (RootCell Zero)))
                                (compileBCIIsConOnly (HApp HI HI) net eq)
                                (MkIsActivePair (MkIsCellKind CKCon) (MkIsCellKind CKCon) (\case {}) (case eq of Refl -> Refl) (case eq of Refl -> Refl) (case eq of Refl -> Refl)) of
                                _ -> True

-- | Exercise Disjoint Active-Pair Diamond and Lock-Free Parallel Soundness on @(I I) (I I)@.
proofTwoDisjoint ::
    foreach (m :: Maybe INet) ->
    compileBCIToINet (HApp (HApp HI HI) (HApp HI HI)) :~: m ->
    Bool
proofTwoDisjoint Nothing eq = case eq of {}
proofTwoDisjoint (Just net) eq =
    case stepParallelLockFreeEqSeq
        [ MkActivePair (SplitR (SplitL (SplitR (SplitL (RootCell Zero))))) (SplitL (SplitL (SplitR (SplitL (RootCell Zero)))))
        , MkActivePair (SplitR (SplitL (SplitR (RootCell Zero)))) (SplitL (SplitL (SplitR (RootCell Zero))))
        ]
        net
        (compileBCIValidNet (HApp (HApp HI HI) (HApp HI HI)) net eq)
        ( DABCons
            (MkIsActivePair (MkIsCellKind CKCon) (MkIsCellKind CKCon) (\case {}) (case eq of Refl -> Refl) (case eq of Refl -> Refl) (case eq of Refl -> Refl))
            (DFBCons (MkDisjointPairs (\case {}) (\case {}) (\case {}) (\case {})) DFBNil)
            (DABCons (MkIsActivePair (MkIsCellKind CKCon) (MkIsCellKind CKCon) (\case {}) (case eq of Refl -> Refl) (case eq of Refl -> Refl) (case eq of Refl -> Refl)) DFBNil DABNil)
        ) of
        Refl ->
            case stepPairCommutes
                net
                (SplitR (SplitL (SplitR (SplitL (RootCell Zero)))))
                (SplitL (SplitL (SplitR (SplitL (RootCell Zero)))))
                (SplitR (SplitL (SplitR (RootCell Zero))))
                (SplitL (SplitL (SplitR (RootCell Zero))))
                (compileBCIValidNet (HApp (HApp HI HI) (HApp HI HI)) net eq)
                (MkIsActivePair (MkIsCellKind CKCon) (MkIsCellKind CKCon) (\case {}) (case eq of Refl -> Refl) (case eq of Refl -> Refl) (case eq of Refl -> Refl))
                (MkIsActivePair (MkIsCellKind CKCon) (MkIsCellKind CKCon) (\case {}) (case eq of Refl -> Refl) (case eq of Refl -> Refl) (case eq of Refl -> Refl))
                (MkDisjointPairs (\case {}) (\case {}) (\case {}) (\case {})) of
                MkNetEqv (MkCellEqv fC) (MkWireEqv fW) ->
                    case fC (SplitL (SplitL (RootCell Zero))) of
                        Refl -> case fW (EFree Zero) of
                            Refl ->
                                case stepParallelSwap
                                    (SplitR (SplitL (SplitR (SplitL (RootCell Zero)))))
                                    (SplitL (SplitL (SplitR (SplitL (RootCell Zero)))))
                                    (SplitR (SplitL (SplitR (RootCell Zero))))
                                    (SplitL (SplitL (SplitR (RootCell Zero))))
                                    []
                                    net
                                    (compileBCIValidNet (HApp (HApp HI HI) (HApp HI HI)) net eq)
                                    ( DABCons
                                        (MkIsActivePair (MkIsCellKind CKCon) (MkIsCellKind CKCon) (\case {}) (case eq of Refl -> Refl) (case eq of Refl -> Refl) (case eq of Refl -> Refl))
                                        (DFBCons (MkDisjointPairs (\case {}) (\case {}) (\case {}) (\case {})) DFBNil)
                                        (DABCons (MkIsActivePair (MkIsCellKind CKCon) (MkIsCellKind CKCon) (\case {}) (case eq of Refl -> Refl) (case eq of Refl -> Refl) (case eq of Refl -> Refl)) DFBNil DABNil)
                                    ) of
                                    MkNetEqv _ (MkWireEqv fW2) ->
                                        case fW2 (EPort (SplitL (SplitL (RootCell Zero))) SPrin) of
                                            Refl -> True

-- | Exercise universal Lafont theorems directly on compiled BCI nets and disjoint active pairs.
proofINetTheorems :: Bool
proofINetTheorems =
    proofCompiledII (compileBCIToINet (HApp HI HI)) Refl
        && proofTwoDisjoint (compileBCIToINet (HApp (HApp HI HI) (HApp HI HI))) Refl

-- ---------------------------------------------------------------------------
-- Test runner
-- ---------------------------------------------------------------------------

check :: String -> Bool -> IO Bool
check label ok = do
    putStrLn $ (if ok then "PASS: " else "FAIL: ") ++ label
    pure ok

main :: IO ()
main = do
    let p1 = MkActivePair (RootCell n0) (RootCell n1)
        p2 = MkActivePair (RootCell n2) (RootCell n3)
        -- 1. Aux-to-aux CON-CON chain diamond & lock-free parallel check
        chain12 = stepPair p2 (stepPair p1 chainTwoConNet)
        chain21 = stepPair p1 (stepPair p2 chainTwoConNet)
        chainPar = stepParallelLockFree [p1, p2] chainTwoConNet
        chainParRev = stepParallelLockFree [p2, p1] chainTwoConNet
        chainCells = [RootCell n0, RootCell n1, RootCell n2, RootCell n3]
        chainEnds = [EFree n0, EFree n1, EFree n2, EFree n3, EFree n4, EFree n5]
        -- 2. Mixed DUP-CON + CON-CON aux-to-aux diamond & lock-free parallel check
        mix12 = stepPair p2 (stepPair p1 mixedCommuteAnnihilateNet)
        mix21 = stepPair p1 (stepPair p2 mixedCommuteAnnihilateNet)
        mixPar = stepParallelLockFree [p1, p2] mixedCommuteAnnihilateNet
        mixCells =
            [ RootCell n0
            , RootCell n1
            , RootCell n2
            , RootCell n3
            , SplitL (RootCell n0)
            , SplitR (RootCell n0)
            , SplitL (RootCell n1)
            , SplitR (RootCell n1)
            ]
        mixEnds =
            [ EFree n0
            , EFree n1
            , EFree n2
            , EFree n3
            , EFree n4
            , EFree n5
            , EPort (SplitL (RootCell n0)) SPrin
            , EPort (SplitR (RootCell n0)) SPrin
            , EPort (SplitL (RootCell n1)) SPrin
            , EPort (SplitR (RootCell n1)) SPrin
            , EPort (SplitL (RootCell n0)) SAux1
            , EPort (SplitL (RootCell n1)) SAux1
            ]
        -- 3. 4-cycle self-loop diamond check
        cyc12 = stepPair p2 (stepPair p1 fourCycleNet)
        cyc21 = stepPair p1 (stepPair p2 fourCycleNet)
        cycPar = stepParallelLockFree [p1, p2] fourCycleNet
        cycEnds = [EFree n0, EFree n1, EFree n2, EFree n3, EPort (RootCell n0) SAux1, EPort (RootCell n2) SAux1]
        -- 4. DUP-DUP same-label annihilation vs distinct-label commutation
        ddSame = stepPair p1 (dupDupNet n0 n0)
        ddDiff = stepPair p1 (dupDupNet n0 n1)
        -- 5. ERA-CON and ERA-ERA erasure
        ecStep = stepPair p1 eraConNet
        eeStep = stepPair p1 eraEraNet
        -- 6. Pure CON-only BCI compilation and parallel normalization
        hiNorm = RTCon (RTBack SAux2) (RTBack SAux1)
        evalBCI t = case compileBCIToINet t of
            Nothing -> Nothing
            Just net ->
                let nf = normalizeNet n20 net
                 in if null (findDisjointBatch nf) then Just (readoutNet n20 nf) else Nothing
        -- Terms: I, I I, B I I I, C I I I, C (C I) I I, B (C I) I I
        tII = HApp HI HI
        tBIII = HApp (HApp (HApp HB HI) HI) HI
        tCIII = HApp (HApp (HApp HC HI) HI) HI
        tCCIII = HApp (HApp (HApp (HApp HC (HApp HC HI)) HI) HI) HI
        tBCIII = HApp (HApp (HApp (HApp HB (HApp HC HI)) HI) HI) HI
        -- Verify B I I I reduces via pure CON-CON steps to normal form matching HI
        biiiStepsOk = case compileBCIToINet tBIII of
            Nothing -> False
            Just net ->
                let nf = normalizeNet n20 net
                 in isActivePairBool net (MkActivePair (SplitL (SplitL (SplitR (SplitL (SplitR (SplitL (SplitR (SplitL (RootCell n0))))))))) (SplitL (SplitL (SplitR (SplitL (SplitR (SplitL (RootCell n0))))))))
                        && null (findDisjointBatch nf)
                        && readoutNet n20 nf == hiNorm
    results <-
        sequence
            [ check "1. Universal proofs (stepPairCommutes, stepParallelLockFreeEqSeq, stepParallelSwap, compileBCIValidNet, compileBCIIsConOnly, compileBCIGoIAgree, bciRedexISound)" proofINetTheorems
            , check
                "2. CON-CON aux-to-aux chain: stepPair commutes and matches lock-free parallel in both orders (EFree 0 <-> EFree 1)"
                ( netsAgreeOn chain12 chain21 chainCells chainEnds
                    && netsAgreeOn chain12 chainPar chainCells chainEnds
                    && netsAgreeOn chain12 chainParRev chainCells chainEnds
                    && lookupWire (netWires chainPar) (EFree n0) == Just (EFree n1)
                    && lookupWire (netWires chainPar) (EFree n2) == Just (EFree n3)
                    && lookupWire (netWires chainPar) (EFree n4) == Just (EFree n5)
                )
            , check
                "3. Mixed DUP(0)-CON commutation + CON-CON annihilation aux-to-aux: exact 1-step diamond & lock-free parallel"
                ( netsAgreeOn mix12 mix21 mixCells mixEnds
                    && netsAgreeOn mix12 mixPar mixCells mixEnds
                    && lookupCell (netCells mixPar) (SplitL (RootCell n0)) == Just CKCon
                    && lookupCell (netCells mixPar) (SplitL (RootCell n1)) == Just (CKDup n0)
                    && lookupWire (netWires mixPar) (EFree n0) == Just (EPort (SplitL (RootCell n0)) SPrin)
                    && lookupWire (netWires mixPar) (EPort (SplitL (RootCell n0)) SAux1) == Just (EPort (SplitL (RootCell n1)) SAux1)
                )
            , check
                "4. Closed 4-cycle aux self-loop between two annihilating pairs: commutes cleanly with zero dangling ports"
                ( netsAgreeOn cyc12 cyc21 chainCells cycEnds
                    && netsAgreeOn cyc12 cycPar chainCells cycEnds
                    && lookupWire (netWires cycPar) (EPort (RootCell n0) SAux1) == Nothing
                    && lookupWire (netWires cycPar) (EFree n0) == Just (EFree n1)
                    && lookupWire (netWires cycPar) (EFree n2) == Just (EFree n3)
                )
            , check
                "5. DUP-DUP rules: equal levels annihilate (0 fresh cells), distinct levels commute (4 fresh cells)"
                ( lookupCell (netCells ddSame) (RootCell n0) == Nothing
                    && lookupCell (netCells ddSame) (SplitL (RootCell n0)) == Nothing
                    && lookupWire (netWires ddSame) (EFree n0) == Just (EFree n2)
                    && lookupWire (netWires ddSame) (EFree n1) == Just (EFree n3)
                    && lookupCell (netCells ddDiff) (SplitL (RootCell n0)) == Just (CKDup n1)
                    && lookupCell (netCells ddDiff) (SplitR (RootCell n0)) == Just (CKDup n1)
                    && lookupCell (netCells ddDiff) (SplitL (RootCell n1)) == Just (CKDup n0)
                    && lookupCell (netCells ddDiff) (SplitR (RootCell n1)) == Just (CKDup n0)
                    && lookupWire (netWires ddDiff) (EFree n0) == Just (EPort (SplitL (RootCell n0)) SPrin)
                )
            , check
                "6. ERA-* rules: ERA-CON spawns two fresh ERA children wired to aux ports; ERA-ERA deletes both cleanly"
                ( lookupCell (netCells ecStep) (RootCell n0) == Nothing
                    && lookupCell (netCells ecStep) (RootCell n1) == Nothing
                    && lookupCell (netCells ecStep) (SplitL (RootCell n1)) == Just CKEra
                    && lookupCell (netCells ecStep) (SplitR (RootCell n1)) == Just CKEra
                    && lookupWire (netWires ecStep) (EFree n0) == Just (EPort (SplitL (RootCell n1)) SPrin)
                    && lookupWire (netWires ecStep) (EFree n1) == Just (EPort (SplitR (RootCell n1)) SPrin)
                    && lookupCell (netCells eeStep) (RootCell n0) == Nothing
                    && lookupCell (netCells eeStep) (RootCell n1) == Nothing
                    && lookupWire (netWires eeStep) (EPort (RootCell n0) SPrin) == Nothing
                )
            , check
                "7. Pure CON-only BCI compilation & parallel normalization: I, I I, B I I I, C I I I, C (C I) I I, B (C I) I I"
                ( evalBCI HI == Just hiNorm
                    && evalBCI tII == Just hiNorm
                    && evalBCI tBIII == Just hiNorm
                    && evalBCI tCIII == Just hiNorm
                    && evalBCI tCCIII == Just hiNorm
                    && evalBCI tBCIII == Just hiNorm
                    && biiiStepsOk
                )
            , check
                "8. Stage 1 GoI -> Stage 2 INet agreement and fail-closed negative controls"
                ( (case compileBCI tBIII of Just g -> compileGoIToINet g == compileBCIToINet tBIII; Nothing -> False)
                    && compileBCIToINet (HVar n0) == Nothing
                    && compileBCIToINet HK == Nothing
                    && compileBCIToINet HW == Nothing
                    && compileBCIToINet HS == Nothing
                    && compileBCIToINet (HApp HB HK) == Nothing
                    && compileGoIToINet (GAtom (AKTable [MkWire (Base n0) (Base n1)])) == Nothing
                )
            ]
    if and results
        then putStrLn "DepGoIINet: 8/8 PASS"
        else do
            putStrLn "DepGoIINet: FAILED"
            exitFailure

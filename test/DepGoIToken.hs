{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Standalone verification suite for the linear (@BCI@) GoI token machine.
module Main (main) where

import Data.Algebra.Combinatory.GoI.Dependent (
    Addr (..),
    AtomKind (..),
    CompiledBCI (..),
    ExFuel (..),
    Exec (..),
    ExecLoop (..),
    ExistsNetEval (..),
    ExistsSteps (..),
    GoI (..),
    GoIEqv (..),
    GoIToken (..),
    IsAddr (..),
    IsNat (..),
    PortDir (..),
    StepResult (..),
    Wire (..),
    bciConvSameNetResult,
    bciConvSound,
    compileBCI (..),
    compileBCINet,
    compileBCIToWitness,
    compileGoI (..),
    cutTokenMatchesPartialSum,
    evalAtomInj,
    evalNet (..),
    execCutSum (..),
    execFun,
    execInj,
    execPartialSum (..),
    execPartialSumSound,
    execToPartialSum,
    execToRunToken,
    goiB (..),
    goiC (..),
    goiI (..),
    goiIsLinearCA,
    goiTable (..),
    isValidGoI (..),
    isValidWires,
    mul4 (..),
    netRoot,
    runToken,
    runTokenToExec,
    stepToken,
    validGoIFromBool,
 )
import Data.Algebra.Combinatory.Linear.Dependent (
    HConv (..),
    HStep (..),
    IsLinearCA (..),
 )
import Data.Logic.Hilbert.Dependent (HTerm (..), Tier (..))
import Data.Nat.Dependent (Nat (..), natToInt)
import Data.Type.Equality.Dependent ((:~:) (Refl))
import System.Exit (exitFailure)

-- ---------------------------------------------------------------------------
-- Concrete test combinators and finite partial-injection wire tables
-- ---------------------------------------------------------------------------

n0 :: Nat
n0 = Zero

n1 :: Nat
n1 = Succ n0

n2 :: Nat
n2 = Succ n1

n3 :: Nat
n3 = Succ n2

n4 :: Nat
n4 = Succ n3

n5 :: Nat
n5 = Succ n4

n15 :: Nat
n15 = Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))

n20 :: Nat
n20 = Succ (Succ (Succ (Succ (Succ n15))))

n60 :: Nat
n60 = mul4 n15

-- | Concrete swap partial injection on observable base addresses: 0 <-> 1, 2 -> 3.
swapWires :: [Wire]
swapWires =
    [ MkWire (Base n0) (Base n1)
    , MkWire (Base n1) (Base n0)
    , MkWire (Base n2) (Base n3)
    ]

-- | Concrete unary function wiring: calls its argument on Base 0 -> Base 1, maps result Base 1 -> Base 4, and Base 0 -> Base 5.
fnMapWires :: [Wire]
fnMapWires =
    [ MkWire (TagR (Base n0)) (TagL (Base n0))
    , MkWire (TagL (Base n1)) (TagR (Base n4))
    , MkWire (TagR (Base n1)) (TagL (Base n1))
    , MkWire (TagL (Base n0)) (TagR (Base n5))
    ]

-- | Concrete second unary function wiring: lifts Base 4 -> Base 2 and Base 5 -> Base 3 via its argument.
fnOuterWires :: [Wire]
fnOuterWires =
    [ MkWire (TagR (Base n0)) (TagL (Base n0))
    , MkWire (TagL (Base n4)) (TagR (Base n2))
    , MkWire (TagR (Base n1)) (TagL (Base n1))
    , MkWire (TagL (Base n5)) (TagR (Base n3))
    ]

{- | Concrete curried two-argument function wiring @f x y@:
on result Base 0, queries first arg @x@ at Base 0; when @x@ returns Base 1,
queries second arg @y@ at Base 2; when @y@ returns Base 3, outputs Base 4.
-}
curriedTwoArgWires :: [Wire]
curriedTwoArgWires =
    [ MkWire (TagR (TagR (Base n0))) (TagL (Base n0))
    , MkWire (TagL (Base n1)) (TagR (TagL (Base n2)))
    , MkWire (TagR (TagL (Base n3))) (TagR (TagR (Base n4)))
    ]

-- | Argument table @argA@: Base 0 -> Base 1.
argAWires :: [Wire]
argAWires = [MkWire (Base n0) (Base n1)]

-- | Argument table @argB@: Base 2 -> Base 3.
argBWires :: [Wire]
argBWires = [MkWire (Base n2) (Base n3)]

{- | Multi-bounce feedback cut @(loopF, loopG)@ testing exact k-th partial sums:
  * Base 0 -> TagR (Base 5) directly (0 bounces, converges at k = 0)
  * Base 1 -> TagL (Base 0) -> g: Base 1 -> f: TagR (Base 4) (1 bounce, converges at k = 1)
  * Base 2 -> TagL (Base 1) -> g: Base 2 -> f: TagL (Base 2) -> g: Base 3 -> f: TagR (Base 3) (2 bounces, converges at k = 2)
  * Base 3 -> TagL (Base 0) via 3-bounce chain using Base 10 -> 11 -> 12 -> 13 -> TagR (Base 2)
-}
loopFAtom :: AtomKind
loopFAtom =
    AKTable
        [ MkWire (TagR (Base n0)) (TagR (Base n5))
        , MkWire (TagR (Base n1)) (TagL (Base n0))
        , MkWire (TagL (Base n1)) (TagR (Base n4))
        , MkWire (TagR (Base n2)) (TagL (Base n2))
        , MkWire (TagL (Base n3)) (TagL (Base n4))
        , MkWire (TagL (Base n5)) (TagR (Base n3))
        ]

loopGAtom :: AtomKind
loopGAtom =
    AKTable
        [ MkWire (Base n0) (Base n1)
        , MkWire (Base n2) (Base n3)
        , MkWire (Base n4) (Base n5)
        ]

-- ---------------------------------------------------------------------------
-- Machine-checked compile-time proof witnesses exercised at runtime
-- ---------------------------------------------------------------------------

-- | Verify 'goiIsLinearCA' law instantiations and partial-injection injectivity.
proofLinearCA :: Bool
proofLinearCA =
    case goiIsLinearCA of
        MkIsLinearCA{lcaI = iLaw, lcaB = bLaw, lcaC = cLaw} ->
            case iLaw (goiTable swapWires) of
                MkGoIEqv iFwd _ ->
                    case bLaw
                        ( goiTable
                            [ MkWire (TagR (Base Zero)) (TagL (Base Zero))
                            , MkWire (TagL (Base (Succ (Succ (Succ (Succ Zero)))))) (TagR (Base (Succ (Succ Zero))))
                            ]
                        )
                        ( goiTable
                            [ MkWire (TagR (Base Zero)) (TagL (Base Zero))
                            , MkWire (TagL (Base (Succ Zero))) (TagR (Base (Succ (Succ (Succ (Succ Zero))))))
                            ]
                        )
                        (goiTable [MkWire (Base Zero) (Base (Succ Zero))]) of
                        MkGoIEqv bFwd _ ->
                            case cLaw
                                ( goiTable
                                    [ MkWire (TagR (TagR (Base Zero))) (TagL (Base Zero))
                                    , MkWire (TagL (Base (Succ Zero))) (TagR (TagL (Base (Succ (Succ Zero)))))
                                    , MkWire (TagR (TagL (Base (Succ (Succ (Succ Zero)))))) (TagR (TagR (Base (Succ (Succ (Succ (Succ Zero)))))))
                                    ]
                                )
                                (goiTable [MkWire (Base (Succ (Succ Zero))) (Base (Succ (Succ (Succ Zero))))])
                                (goiTable [MkWire (Base Zero) (Base (Succ Zero))]) of
                                MkGoIEqv cFwd _ ->
                                    let exDirect :: Exec (GApp goiI (goiTable swapWires)) (Base n0) (Base n1)
                                        exDirect =
                                            ExecAppEnter
                                                (ExecAtom (MkIsAddr (TagR (Base n0))) (MkIsAddr (TagL (Base n0))) Refl)
                                                ( LoopExit
                                                    (ExecAtom (MkIsAddr (Base n0)) (MkIsAddr (Base n1)) Refl)
                                                    (ExecAtom (MkIsAddr (TagL (Base n1))) (MkIsAddr (TagR (Base n1))) Refl)
                                                )
                                     in case iFwd exDirect of
                                            exX ->
                                                case validGoIFromBool (goiTable swapWires) Refl of
                                                    vf ->
                                                        case execFun exX (ExecAtom (MkIsAddr (Base n0)) (MkIsAddr (Base n1)) Refl) of
                                                            Refl ->
                                                                case execInj (goiTable swapWires) vf exX (ExecAtom (MkIsAddr (Base n0)) (MkIsAddr (Base n1)) Refl) of
                                                                    Refl ->
                                                                        case cutTokenMatchesPartialSum n0 loopFAtom loopGAtom (Base n0) of
                                                                            Refl ->
                                                                                case cutTokenMatchesPartialSum n1 loopFAtom loopGAtom (Base n1) of
                                                                                    Refl ->
                                                                                        case cutTokenMatchesPartialSum n2 loopFAtom loopGAtom (Base n2) of
                                                                                            Refl ->
                                                                                                case execToRunToken (GApp goiI (goiTable swapWires)) exDirect of
                                                                                                    MkExistsSteps (MkIsNat kStep) eqNet ->
                                                                                                        case execFun exDirect (runTokenToExec kStep (GApp goiI (goiTable swapWires)) (Base n0) (Base n1) eqNet) of
                                                                                                            Refl ->
                                                                                                                case execToPartialSum (GApp goiI (goiTable swapWires)) exDirect of
                                                                                                                    MkExFuel (MkIsNat kSum) eqSum ->
                                                                                                                        case execFun exDirect (execPartialSumSound kSum (GApp goiI (goiTable swapWires)) (Base n0) (Base n1) eqSum) of
                                                                                                                            Refl ->
                                                                                                                                case bFwd
                                                                                                                                    ( runTokenToExec
                                                                                                                                        (mul4 (mul4 (Succ (Succ (Succ (Succ Zero))))))
                                                                                                                                        ( GApp
                                                                                                                                            ( GApp
                                                                                                                                                ( GApp
                                                                                                                                                    goiB
                                                                                                                                                    ( goiTable
                                                                                                                                                        [ MkWire (TagR (Base Zero)) (TagL (Base Zero))
                                                                                                                                                        , MkWire (TagL (Base (Succ (Succ (Succ (Succ Zero)))))) (TagR (Base (Succ (Succ Zero))))
                                                                                                                                                        ]
                                                                                                                                                    )
                                                                                                                                                )
                                                                                                                                                ( goiTable
                                                                                                                                                    [ MkWire (TagR (Base Zero)) (TagL (Base Zero))
                                                                                                                                                    , MkWire (TagL (Base (Succ Zero))) (TagR (Base (Succ (Succ (Succ (Succ Zero))))))
                                                                                                                                                    ]
                                                                                                                                                )
                                                                                                                                            )
                                                                                                                                            (goiTable [MkWire (Base Zero) (Base (Succ Zero))])
                                                                                                                                        )
                                                                                                                                        (Base Zero)
                                                                                                                                        (Base (Succ (Succ Zero)))
                                                                                                                                        Refl
                                                                                                                                    ) of
                                                                                                                                    exBTarget ->
                                                                                                                                        case cFwd
                                                                                                                                            ( runTokenToExec
                                                                                                                                                (mul4 (mul4 (Succ (Succ (Succ (Succ Zero))))))
                                                                                                                                                ( GApp
                                                                                                                                                    ( GApp
                                                                                                                                                        ( GApp
                                                                                                                                                            goiC
                                                                                                                                                            ( goiTable
                                                                                                                                                                [ MkWire (TagR (TagR (Base Zero))) (TagL (Base Zero))
                                                                                                                                                                , MkWire (TagL (Base (Succ Zero))) (TagR (TagL (Base (Succ (Succ Zero)))))
                                                                                                                                                                , MkWire (TagR (TagL (Base (Succ (Succ (Succ Zero)))))) (TagR (TagR (Base (Succ (Succ (Succ (Succ Zero)))))))
                                                                                                                                                                ]
                                                                                                                                                            )
                                                                                                                                                        )
                                                                                                                                                        (goiTable [MkWire (Base (Succ (Succ Zero))) (Base (Succ (Succ (Succ Zero))))])
                                                                                                                                                    )
                                                                                                                                                    (goiTable [MkWire (Base Zero) (Base (Succ Zero))])
                                                                                                                                                )
                                                                                                                                                (Base Zero)
                                                                                                                                                (Base (Succ (Succ (Succ (Succ Zero)))))
                                                                                                                                                Refl
                                                                                                                                            ) of
                                                                                                                                            exCTarget ->
                                                                                                                                                case evalAtomInj AKB (TagR (TagR (TagR (Base n0)))) (TagR (TagR (TagR (Base n0)))) (TagL (TagR (Base n0))) Refl Refl Refl of
                                                                                                                                                    Refl ->
                                                                                                                                                        case ( execToRunToken
                                                                                                                                                                ( GApp
                                                                                                                                                                    ( goiTable
                                                                                                                                                                        [ MkWire (TagR (Base Zero)) (TagL (Base Zero))
                                                                                                                                                                        , MkWire (TagL (Base (Succ (Succ (Succ (Succ Zero)))))) (TagR (Base (Succ (Succ Zero))))
                                                                                                                                                                        ]
                                                                                                                                                                    )
                                                                                                                                                                    ( GApp
                                                                                                                                                                        ( goiTable
                                                                                                                                                                            [ MkWire (TagR (Base Zero)) (TagL (Base Zero))
                                                                                                                                                                            , MkWire (TagL (Base (Succ Zero))) (TagR (Base (Succ (Succ (Succ (Succ Zero))))))
                                                                                                                                                                            ]
                                                                                                                                                                        )
                                                                                                                                                                        (goiTable [MkWire (Base Zero) (Base (Succ Zero))])
                                                                                                                                                                    )
                                                                                                                                                                )
                                                                                                                                                                exBTarget
                                                                                                                                                             , execToRunToken
                                                                                                                                                                ( GApp
                                                                                                                                                                    ( GApp
                                                                                                                                                                        ( goiTable
                                                                                                                                                                            [ MkWire (TagR (TagR (Base Zero))) (TagL (Base Zero))
                                                                                                                                                                            , MkWire (TagL (Base (Succ Zero))) (TagR (TagL (Base (Succ (Succ Zero)))))
                                                                                                                                                                            , MkWire (TagR (TagL (Base (Succ (Succ (Succ Zero)))))) (TagR (TagR (Base (Succ (Succ (Succ (Succ Zero)))))))
                                                                                                                                                                            ]
                                                                                                                                                                        )
                                                                                                                                                                        (goiTable [MkWire (Base Zero) (Base (Succ Zero))])
                                                                                                                                                                    )
                                                                                                                                                                    (goiTable [MkWire (Base (Succ (Succ Zero))) (Base (Succ (Succ (Succ Zero))))])
                                                                                                                                                                )
                                                                                                                                                                exCTarget
                                                                                                                                                             ) of
                                                                                                                                                            (MkExistsSteps (MkIsNat kb) _, MkExistsSteps (MkIsNat kc) _) ->
                                                                                                                                                                natToInt kb > 0 && natToInt kc > 0

-- | Verify machine-checked BCI beta-conversion soundness on @B I I I = I@.
proofBCIConv :: Bool
proofBCIConv =
    let conv :: HConv TierBCI (HApp (HApp (HApp HB HI) HI) HI) HI
        conv = HCFwd HSB (HCFwd HSI (HCFwd HSI HCRefl))
        c1 :: CompiledBCI (HApp (HApp (HApp HB HI) HI) HI) (GApp (GApp (GApp goiB goiI) goiI) goiI)
        c1 = compileBCIToWitness (HApp (HApp (HApp HB HI) HI) HI) (GApp (GApp (GApp goiB goiI) goiI) goiI) Refl
        c2 :: CompiledBCI HI goiI
        c2 = compileBCIToWitness HI goiI Refl
     in case bciConvSound conv c1 c2 of
            MkGoIEqv _ _ ->
                case bciConvSameNetResult (mul4 (mul4 (Succ (Succ (Succ (Succ Zero)))))) (GApp (GApp (GApp goiB goiI) goiI) goiI) goiI (TagR (Base Zero)) (TagL (Base Zero)) conv c1 c2 Refl of
                    MkExistsNetEval (MkIsNat k) _ -> natToInt k > 0

-- ---------------------------------------------------------------------------
-- Test runner
-- ---------------------------------------------------------------------------

check :: String -> Bool -> IO Bool
check label ok = do
    putStrLn $ (if ok then "PASS: " else "FAIL: ") ++ label
    pure ok

main :: IO ()
main = do
    let cutNet = compileGoI (GApp (GAtom loopFAtom) (GAtom loopGAtom))
        stepsFor k = Succ (Succ (Succ (Succ (mul4 k))))
        -- Linear Thrush: T = C I, so T x f = C I x f = I f x = f x
        thrush = GApp goiC goiI
        -- Linear double-flip: C (C f) x y = C f y x = f x y
        fCur = goiTable curriedTwoArgWires
        aArg = goiTable argAWires
        bArg = goiTable argBWires
        fOut = goiTable fnOuterWires
        fIn = goiTable fnMapWires
        sw = goiTable swapWires
    results <-
        sequence
            [ check "1. Universal proofs (goiIsLinearCA, execFun/execInj, cutTokenMatchesPartialSum, execToRunToken/runTokenToExec)" proofLinearCA
            , check "2. BCI beta-conversion soundness (B I I I = I on compiled GoINet)" proofBCIConv
            , check
                "3. Multi-bounce cut: exact 0-, 1-, 2-bounce partial sums match evalNet (4 + 4k)"
                ( evalNet (stepsFor n0) cutNet (Base n0) == Just (Base n5)
                    && execCutSum n0 loopFAtom loopGAtom (Base n0) == Just (Base n5)
                    && evalNet (stepsFor n0) cutNet (Base n1) == Nothing
                    && execCutSum n0 loopFAtom loopGAtom (Base n1) == Nothing
                    && evalNet (stepsFor n1) cutNet (Base n1) == Just (Base n4)
                    && execCutSum n1 loopFAtom loopGAtom (Base n1) == Just (Base n4)
                    && evalNet (stepsFor n1) cutNet (Base n2) == Nothing
                    && execCutSum n1 loopFAtom loopGAtom (Base n2) == Nothing
                    && evalNet (stepsFor n2) cutNet (Base n2) == Just (Base n3)
                    && execCutSum n2 loopFAtom loopGAtom (Base n2) == Just (Base n3)
                )
            , check
                "4. Identity combinator I on swap table via fixed GoINet and execPartialSum"
                ( evalNet n20 (compileGoI (GApp goiI sw)) (Base n0) == Just (Base n1)
                    && evalNet n20 (compileGoI (GApp goiI sw)) (Base n1) == Just (Base n0)
                    && execPartialSum n20 (GApp goiI sw) (Base n2) == Just (Base n3)
                )
            , check
                "5. Composition B f g x = f (g x) and B I I x = x via fixed GoINet"
                ( evalNet n60 (compileGoI (GApp (GApp (GApp goiB fOut) fIn) sw)) (Base n0) == Just (Base n2)
                    && evalNet n60 (compileGoI (GApp fOut (GApp fIn sw))) (Base n0) == Just (Base n2)
                    && evalNet n60 (compileGoI (GApp (GApp (GApp goiB fOut) fIn) sw)) (Base n1) == Just (Base n3)
                    && evalNet n60 (compileGoI (GApp fOut (GApp fIn sw))) (Base n1) == Just (Base n3)
                    && evalNet n60 (compileGoI (GApp (GApp (GApp goiB goiI) goiI) sw)) (Base n0) == Just (Base n1)
                )
            , check
                "6. Exchange C f b a = f a b and double flip C (C f) a b = f a b"
                ( evalNet n60 (compileGoI (GApp (GApp (GApp goiC fCur) bArg) aArg)) (Base n0) == Just (Base n4)
                    && evalNet n60 (compileGoI (GApp (GApp fCur aArg) bArg)) (Base n0) == Just (Base n4)
                    && evalNet n60 (compileGoI (GApp (GApp (GApp goiC (GApp goiC fCur)) aArg) bArg)) (Base n0) == Just (Base n4)
                )
            , check
                "7. Linear Thrush (T = C I): T x f = f x on GoINet"
                ( evalNet n60 (compileGoI (GApp (GApp thrush sw) fIn)) (Base n0) == Just (Base n4)
                    && evalNet n60 (compileGoI (GApp fIn sw)) (Base n0) == Just (Base n4)
                    && evalNet n60 (compileGoI (GApp (GApp thrush sw) fIn)) (Base n1) == Just (Base n5)
                )
            , check
                "8. Single-step token transition stepToken / runToken on compiled BCI HTerm (B I I)"
                ( case compileBCINet (HApp (HApp HB HI) HI) of
                    Nothing -> False
                    Just net ->
                        let tok0 = MkGoIToken (netRoot net) DirDown (TagR (Base n0))
                         in case stepToken net tok0 of
                                StepMove _ -> runToken n60 net tok0 == StepExit (TagL (Base n0))
                                _ -> False
                )
            , check
                "9. Negative controls: non-BCI terms rejected, non-injective tables rejected, domain miss gives StepStuck"
                ( compileBCI (HVar n0) == Nothing
                    && compileBCI HK == Nothing
                    && compileBCI HW == Nothing
                    && compileBCI HS == Nothing
                    && compileBCI (HApp HB HK) == Nothing
                    && not (isValidWires [MkWire (Base n0) (Base n1), MkWire (Base n0) (Base n2)])
                    && not (isValidWires [MkWire (Base n0) (Base n1), MkWire (Base n2) (Base n1)])
                    && isValidGoI (GApp (GApp goiB (goiTable swapWires)) goiC)
                    && runToken n20 (compileGoI (GApp goiI sw)) (MkGoIToken Zero DirDown (Base n5)) == StepStuck
                )
            ]
    if and results
        then putStrLn "DepGoIToken: 9/9 PASS"
        else do
            putStrLn "DepGoIToken: FAILED"
            exitFailure

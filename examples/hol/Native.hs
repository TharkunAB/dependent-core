{-# LANGUAGE DependentTypes #-}

-- | Replay the raw ranks against the exact home HOL provider.
module Main (main) where

import Data.Bits (testBit)
import Data.Logic.Adjoint.HOL.Dependent (LinForm (..), LinTerm (..))
import Data.Nat.Dependent (Nat (..))
import FiniteHol (denote)
import HolStage (closesAfterExists)
import Rank
import RankedHOL (closesRanks, queryAtom)
import Residual (closesSmall)
import SmallSource (sourceBody, sourceWitness)
import System.Environment (getArgs)
import System.Exit (die)
import Text.Read (readMaybe)

-- | Present a raw byte to the checked program.
raw :: Int -> RankBits
raw n = RankBits (bit 7) (bit 6) (bit 5) (bit 4) (bit 3) (bit 2) (bit 1) (bit 0)
  where
    bit = testBit n

-- | Encode constants as negative values and variables as indices.
numeric :: Digit -> Int
numeric D0 = -2
numeric D1 = -1
numeric D2 = 0
numeric D3 = 1
numeric D4 = 2
numeric D5 = 3

-- | Record a decoded rank and both observations.
row :: Int -> (Int, [Bool], Maybe (Int, Int, Int), Bool, Bool)
row n = (n, fields, candidate, closesRanks bits, exact)
  where
    bits = raw n
    fields = map (`observeRank` bits) [Admitted, W1, W0, L2, L1, L0, R2, R1, R0]
    (candidate, exact) = case decodeRank bits of
        Outside -> (Nothing, False)
        Query w l r ->
            ( Just (numeric w, numeric l, numeric r)
            , closesAfterExists (literal w) (LFForall (LFPar (LFNegAtom (literal l)) (LFAtom (literal r))))
            )
    literal = denote . queryAtom

-- | Convert a nonnegative input within the fixture bound.
toNat :: Int -> Nat
toNat n
    | n <= 0 = Zero
    | otherwise = Succ (toNat (n - 1))

-- | Decode an index or a constant. Negative codes stand for constants.
toTerm :: Int -> LinTerm
toTerm n
    | n < 0 = LTConst (toNat (negate n - 1))
    | otherwise = LTVar (toNat n)

-- | Check raw input before supplying it to the checked source function.
observe :: String -> IO ()
observe line =
    case traverse readMaybe (words line) of
        Just [depth, witness, lhs, rhs]
            | depth >= 0
            , depth <= 2
            , admitted depth witness
            , admitted (depth + 2) lhs
            , admitted (depth + 2) rhs ->
                print $
                    closesAfterExists
                        (toTerm witness)
                        (LFForall (LFPar (LFNegAtom (toTerm lhs)) (LFAtom (toTerm rhs))))
        _ -> die "invalid scoped HOL input"
  where
    admitted depth n = n >= -2 && n < depth

-- | Read each finite observation in input order.
main :: IO ()
main = do
    args <- getArgs
    case args of
        ["source", file] -> readFile file >>= mapM_ observe . lines
        ["ranked"] -> mapM_ (print . row) [0 .. 255]
        ["residual"] -> mapM_ compareCase [(w, a, h) | w <- [False, True], a <- [False, True], h <- [False, True]]
        _ -> die "usage: native (source DECK|ranked|residual)"
  where
    compareCase (w, a, h) = do
        let witness = sourceWitness w
            body = sourceBody a h
        print (w, a, h, closesSmall w a h, closesAfterExists witness body)

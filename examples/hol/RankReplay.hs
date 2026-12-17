-- | Replay every ordered rank and admitted atom with the ordinary evaluator.
module Main (main) where

import Data.Bits (testBit)
import Data.GPU.INet.CombLoader
import Data.GPU.INet.Compile (FProg (..))
import Inputs
import System.Environment (getArgs)
import System.Exit (die)
import Text.Read (readMaybe)

-- | Encode the input byte as its eight written Bool fields.
rank :: Int -> Value
rank n = Value 1 0 [Value 2 (fromEnum (testBit n i)) [] | i <- [7, 6 .. 0]]

-- | Use the archived FiniteHol constructor order.
atom :: Int -> Value
atom code = Value 6 (if code < 0 then 3 - code else code) []

-- | Rank, admission and field bits, candidate, specialized and original readings.
type Reading = (Int, [Bool], Maybe (Int, Int, Int), Bool, Bool)

-- | Replay every row of the selected observation.
main :: IO ()
main = do
    args <- getArgs
    case args of
        [mode, artifact, checked, readings] -> do
            values <- readFile readings >>= maybe (die "bad native readings") pure . traverse readMaybe . lines
            let rankType = ("Rank", "RankBits", [8])
                fieldType = ("Rank", "Field", replicate 9 0)
                atomType = ("FiniteHol", "Atom", replicate 6 0)
            (signature, rows) <- case mode of
                "rank" -> pure ([rankType, fieldType], rankRows values)
                "fused" -> pure ([rankType], fusedRows values)
                "atoms" -> pure ([atomType], atomsRows values)
                _ -> die "unknown mode"
            checkBundle artifact signature
            loaded <- readFile checked >>= either die pure . parseCombV84
            p <- either die pure (combModuleToFProgWith PureCombinators loaded)
            count <- closedSize (fpMain p)
            require "remaining references or empty executable" (count > 1)
            require "not enough observations" (length rows == case mode of "rank" -> 2304; "fused" -> 256; _ -> 144)
            mapM_ (checkRow loaded) rows
            print ("ordered CPU observations", length rows, "entry nodes", count)
        _ -> die "usage: RankReplay MODE ARTIFACT COMB READINGS"
  where
    checkRow loaded (n, field, inputs, wanted) = do
        observed <- either die pure (combDecision loaded inputs)
        require ("wrong combinator result at " ++ show (n, field)) (observed == wanted)

-- | Ask for each of the nine fields.
rankRows :: [Reading] -> [(Int, Int, [Value], Bool)]
rankRows values =
    [(n, i, [Value 9 i [], rank n], b) | (n, bs, _, _, _) <- values, (i, b) <- zip [0 ..] bs]

-- | Observe the full rank-to-axiom function.
fusedRows :: [Reading] -> [(Int, Int, [Value], Bool)]
fusedRows values = [(n, 0, [rank n], b) | (n, _, _, b, _) <- values]

-- | Supply the three literals of every admitted candidate.
atomsRows :: [Reading] -> [(Int, Int, [Value], Bool)]
atomsRows values = [(n, 0, map atom [w, l, r], b) | (n, _, Just (w, l, r), b, _) <- values]

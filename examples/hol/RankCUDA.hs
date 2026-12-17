{-# LANGUAGE PackageImports #-}

-- | Replay the raw ranked HOL artifacts on the CUDA interaction-net reducer.
module Main (main) where

import Control.Exception (evaluate)
import Control.Monad (unless)
import Data.Bits (testBit)
import Data.GPU.INet.Bridge
import Data.GPU.INet.CombLoader
import Data.GPU.INet.Compile (FExpr (..), FProg (..), compileBatchProgramsWith)
import Data.GPU.Runtime.Native
import Data.Word (Word32)
import GHC.Clock (getMonotonicTimeNSec)
import Inputs
import System.Environment (getArgs)
import System.Exit (die)
import System.IO (BufferMode (LineBuffering), hSetBuffering, stdout)
import Text.Printf (printf)
import Text.Read (readMaybe)

-- | Rank, admission and field bits, candidate, specialized and original readings.
type Reading = (Int, [Bool], Maybe (Int, Int, Int), Bool, Bool)

-- | Marshal only the raw unsigned byte and the fixed admission selector.
root :: Bool -> FProg -> Int -> FExpr
root admission p r = fpMain (observeScottBool (FProg [] (FApp executable raw)))
  where
    executable = if admission then FApp (fpMain p) selector else fpMain p
    selector = foldr (FLam . ("choose" ++) . show) (FVar "choose0") ([0 .. 8] :: [Int])
    raw = FLam "rank" (foldl FApp (FVar "rank") [bit (testBit r i) | i <- [7, 6 .. 0]])
    bit set = FLam "left" (FLam "right" (FVar (if set then "right" else "left")))

-- | Bound for each initial arena and reported result.
cellLimit :: Integer
cellLimit = 16384

-- | Validate each packed batch as it streams into the reusable program.
prepare :: Bool -> FProg -> [(Int, Bool)] -> IO (FlatINet, [(Int, Bool)])
prepare admission p pairs = timed "prepare_batch_total" $ do
    let ids = map fst pairs
        expressions = map (root admission p) ids
    combinedNodes <- sum <$> mapM closedSize expressions
    timed "build_root_syntax" $ do
        bounded <- evaluate (all (`elem` [0 .. 255]) ids && not (null ids) && combinedNodes <= 12000)
        require "input syntax budget or rank exceeded" bounded
    let packed = compileBatchProgramsWith PureCombinators [] expressions
    timed "pack_and_validate" $ do
        let firstPairCount = toInteger (length (fiActive packed) `div` 2)
            perRewrite = max 4 (int (fiMaxTmpl packed) + 1)
        bounded <- evaluate (int (fiNumCells packed) + firstPairCount * perRewrite < cellLimit)
        require "first active round may exceed the arena bound" bounded
        validate (length ids) cellLimit packed
        print ("packed", ids, int (fiNumCells packed), length (fiActive packed) `div` 2, int (fiMaxTmpl packed))
    pure (packed, pairs)

-- | Encode a Boolean observation.
word :: Bool -> Word32
word = fromIntegral . fromEnum

-- | Compare raw CUDA output words with all independently checked ordered roots.
launch :: INetProg -> (FlatINet, [(Int, Bool)]) -> IO [(Int, Bool)]
launch program (packed, pairs) = timed "cuda_batch_total" $ do
    let want = map (word . snd) pairs
        accepts values result =
            irrRootTags result == map (const tagNum) values
                && irrRootVals result == values
                && irrFinalCells result > 0
                && irrFinalCells result < fromInteger cellLimit
                && irrSupersteps result > 0
                && irrSupersteps result < 256
                && irrInteractions result > 0
                && irrGpuMs result > 0
    result <- timed "cuda_call" $ execINetRoots program packed (fromInteger cellLimit) (fromInteger cellLimit) 256
    timed "cuda_verify_and_readout" $ do
        good <- evaluate (accepts want result)
        require "CUDA INet raw roots, bounds or positive work check failed" good
        case want of
            first : rest ->
                require "CUDA accepted a changed or dropped root" $
                    not (accepts (1 - first : rest) result) && not (accepts want result{irrRootVals = rest})
            _ -> die "missing CUDA numeric readout"
        print (map fst pairs, result)
        values <- traverse bitValue (irrRootVals result)
        pure (zip (map fst pairs) values)
  where
    bitValue 0 = pure False
    bitValue 1 = pure True
    bitValue other = die ("non-Bool terminal root " ++ show other)

-- | Partition the input stream in rank order.
chunks :: Int -> [a] -> [[a]]
chunks _ [] = []
chunks n xs = let (block, rest) = splitAt n xs in block : chunks n rest

-- | Require the explicit CUDA backend and compare the entire stream.
main :: IO ()
main = do
    hSetBuffering stdout LineBuffering
    args <- getArgs
    case args of
        [mode, artifact, comb, readings, output] -> timed "route_total" $ do
            require "CUDA-only native adapter required" (supportedBackends == [BackendCUDA])
            admission <- case mode of
                "admission" -> pure True
                "closure" -> pure False
                _ -> die "unknown readout mode"
            (p, cases) <- timed "setup_and_check_deck" $ do
                checkBundle artifact $ ("Rank", "RankBits", [8]) : [("Rank", "Field", replicate 9 0) | admission]
                loaded <- readFile comb >>= either die pure . parseCombV84
                p <- either die pure (combModuleToFProgWith PureCombinators loaded)
                count <- closedSize (fpMain p)
                require "unexpected FProg references or syntax budget" (count > 1 && count < 5000)
                rows <- readFile readings >>= maybe (die "invalid source readings") pure . traverse readMaybe . lines
                unless (map rowRank rows == [0 .. 255]) (die "not the full ordered byte deck")
                pure (p, map (expected admission) rows)
            let chosen = if admission then 3 else 1
                groups = chunks chosen cases
            before <- getMonotonicTimeNSec
            withGpuCtx BackendCUDA $ \context device -> do
                after <- getMonotonicTimeNSec
                printf "cuda_context ms=%.6f\n" (fromIntegral (after - before) / 1e6 :: Double)
                putStrLn ("device " ++ device)
                withINetProg context $ \program setup -> do
                    printf "cuda_nvcc_and_load ms=%.6f\n" setup
                    saw <-
                        timed "stream_total" $
                            concat <$> traverse (\group -> prepare admission p group >>= launch program) groups
                    timed "write_checked_rows" $ do
                        correct <- evaluate (saw == cases)
                        require "ordered observations not preserved" correct
                        writeFile (output ++ ".rows") (unlines (map show saw))
            print ("checked ordered rows", length cases, mode, "batch width", chosen)
        _ -> die "usage: RankCUDA MODE ARTIFACT COMB READINGS OUT_PREFIX"
  where
    rowRank :: Reading -> Int
    rowRank (n, _, _, _, _) = n
    expected admission (n, fields, _, closed, _) =
        (n, if admission then True `elem` take 1 fields else closed)

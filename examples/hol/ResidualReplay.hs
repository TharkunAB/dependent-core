{-# LANGUAGE PackageImports #-}

-- | Compare explicit CUDA and CPU observers of the checked HOL residual.
module Main (main) where

import Control.Exception (evaluate)
import Control.Monad (forM_, when)
import Data.GPU.DeltaVM
import Data.GPU.DeltaVM.Comb (decodeGoIScottBool, fprogToUnreducedFlatINet, goiProbeScottBool)
import Data.GPU.INet.Bridge
import Data.GPU.INet.CombLoader
import Data.GPU.INet.Compile (FExpr (..), FProg (..), FVal (..), compileBatchProgramsWith, evalFProg)
import Data.GPU.Runtime.Native
import Data.Word (Word32, Word64)
import GHC.Clock (getMonotonicTimeNSec)
import Inputs
import System.Environment (getArgs, lookupEnv)
import System.Exit (die)
import System.IO (BufferMode (LineBuffering), hSetBuffering, stdout)
import Text.Printf (printf)
import Text.Read (readMaybe)
import "dependent-base" Data.Nat.Dependent (Nat (..))

-- | Convert a finite step count.
nat :: Int -> Nat
nat n = foldr (const Succ) Zero [1 .. n]

-- | Encode an observation for native readout.
word :: Bool -> Word32
word = fromIntegral . fromEnum

-- | Three input bits and two observed answers.
type Reading = (Bool, Bool, Bool, Bool, Bool)

-- | Encode each inspected input, independently decode it, then apply the entry.
input :: LoadedCombModule -> FProg -> Reading -> IO (FProg, Bool)
input loaded p (witness, ambient, high, bounded, exact) = do
    let bits = [witness, ambient, high]
    seen <- either die pure (combDecision loaded [Value 2 (fromEnum b) [] | b <- bits])
    require "runtime and combinator outcomes differ" (seen == bounded && seen == exact)
    let variable b = FLam "f" (FLam "t" (FVar (if b then "t" else "f")))
    let encoded = map variable bits
    let observe e = evalFProg (observeScottBool (FProg [] e))
    let check b e = case observe e of
            VNum n -> n == word b
            _ -> False
    require "input tag does not survive reification" (and (zipWith check bits encoded))
    let actual = FProg [] (foldl FApp (fpMain p) encoded)
    _ <- closedSize (fpMain actual)
    require "independent FProg/native mismatch" (check seen (fpMain actual))
    pure (actual, seen)

-- | Apply the library's numeric output observer, then verify every packed root.
inet :: Bool -> [(FProg, Bool)] -> IO ()
inet cuda cases = do
    let expected = map (RTNum . word . snd) cases
    let programs = map (fpMain . observeScottBool . fst) cases
    let packed = compileBatchProgramsWith PureCombinators [] programs
    let cellLimit = 16384
    timed "inet.pack_and_validate" $ validate (length expected) cellLimit packed
    require "observer unexpectedly added scalar code" (null (fiScalarCode packed))
    let reduced = reduceINetCPU (nat 256) packed
    timed "inet.reduce" $ do
        let cells = int (cpuFinalCells reduced)
        require "INet reducer returned its round limit or exceeded the arena limit" $
            int (cpuSupersteps reduced) < 256
                && int (cpuSupersteps reduced) > 0
                && cells < cellLimit
                && toInteger (length (cpuTags reduced)) == cells
                && toInteger (length (cpuPorts reduced)) == 4 * cells
    let seen = readoutAllRoots (Succ Zero) (cpuTags reduced) (cpuPorts reduced) (fiRootCells packed)
    timed "inet.readout_and_validate" $ do
        require "wrong INet root, ordering or empty run" (seen == expected && int (cpuInteractions reduced) > 0)
        case expected of
            RTNum bit : rest -> require "synthetic first-root change passed" (seen /= RTNum (1 - bit) : rest)
            _ -> die "missing first numeric observation"
        print ("inet", int (fiNumCells packed), int (cpuFinalCells reduced), int (cpuSupersteps reduced), int (cpuInteractions reduced), seen)
    when cuda $ do
        let want = map (word . snd) cases
        let accepts values result =
                irrRootTags result == map (const tagNum) values
                    && irrRootVals result == values
                    && irrFinalCells result > 0
                    && irrFinalCells result < fromInteger cellLimit
                    && irrSupersteps result > 0
                    && irrSupersteps result < 256
                    && irrInteractions result > 0
                    && irrGpuMs result > 0
        before <- getMonotonicTimeNSec
        withGpuCtx BackendCUDA $ \context adapter -> do
            reportSince "inet.context" before
            putStrLn ("device " ++ adapter)
            withINetProg context $ \program setup -> do
                printf "inet.nvcc_and_load_ms=%.6f\n" setup
                forM_ [1 .. (3 :: Int)] $ \repeatNo -> do
                    print ("inet.trial", repeatNo)
                    result <- timed "inet.cuda_call" $ execINetRoots program packed (fromInteger cellLimit) (fromInteger cellLimit) 256
                    timed "inet.cuda_validate" $ do
                        require "CUDA INet readout or positive work check failed" (accepts want result)
                        case want of
                            first : rest ->
                                require "CUDA INet accepted a changed observation" $
                                    not (accepts (1 - first : rest) result)
                                        && not (accepts want result{irrRootVals = rest})
                            _ -> die "missing CUDA numeric readout"
                    print result

-- | Check the static graph dimensions before allocating the Delta tables.
graphFor :: (FProg, Bool) -> IO (GoIGraphFlat, Bool)
graphFor (actual, expected) = do
    graph <- timed "goi.emit_and_validate_graph" $ do
        flat <- either die pure (fprogToUnreducedFlatINet 0 actual)
        validate 1 16384 flat
        require "flat size changed" (int (fiNumCells flat) == 262 && fiRootCells flat == [0])
        graph <- either die pure (flatINetToGoIGraph flat)
        let ports = goiGraphSize graph
        let wires (MkGoIPortFlat _ a b) = a < ports && b < ports
        require "GoI ports out of bounds" (ports == 618 && ggEntryPort graph < ports && all wires (ggPorts graph))
        pure graph
    pure (graph, expected)

-- | Check every ordinary GoI state and record the first exit and its predecessor.
reference :: GoIGraphFlat -> GoIVMStateFlat -> IO (Int, GoIVMStateFlat, GoIVMStateFlat)
reference graph = go 0 Nothing
  where
    go tick previous s@(MkGoIVMStateFlat status port stack) = do
        require "GoI reference out of bounds" (tick < 1024 && port < goiGraphSize graph && length stack <= 16)
        case status of
            VMRun -> go (tick + 1) (Just s) (stepGoIVMRef 16 graph s)
            VMExit -> case previous of
                Just before -> pure (tick, before, s)
                Nothing -> die "GoI returned its initial status without work"
            VMStuck -> die ("GoI reference stuck after " ++ show tick ++ " steps: " ++ show s)

-- | Check raw state dimensions and encoding without accepting a decoded clamp.
checkState :: GoIGraphFlat -> DeltaVMState -> GoIVMStateFlat -> IO ()
checkState graph raw expected@(MkGoIVMStateFlat status port stack) = do
    let g = goiGraphSize graph
    let d = 636
    let depth = length stack
    let (row0, rest) = splitAt d (dvsMem raw)
    let (row1, row2) = splitAt d rest
    let count = fromIntegral g
    let regs = [635, port, 0, 0, encodeVMStatus status, g + fromIntegral depth, 0, 0]
    require "Delta raw register, stack or port encoding differs" $
        dvsAlphabet raw == 636
            && dvsRegs raw == regs
            && port < g
            && depth <= 16
            && length row0 == d
            && length row1 == d
            && length row2 == d
            && take depth (drop count row0) == reverse (map encodeStackTag stack)
            && MkGoIVMStateFlat (deltaVMStatus raw) (deltaVMPort raw) (readDeltaVMStack g raw) == expected
    require "Delta graph memory changed" $
        take count row0 == map (encodePortRole . gpRole) (ggPorts graph)
            && take count row1 == map gpWire1 (ggPorts graph)
            && take count row2 == map gpWire2 (ggPorts graph)

-- | GoI state and corresponding raw Delta state.
type Checkpoint = (GoIVMStateFlat, DeltaVMState)

-- | Independent observations for one applied program.
data Reference = Reference
    { referenceGraph :: GoIGraphFlat
    , referenceBool :: Bool
    , referenceInitial :: DeltaVMState
    , referenceStep :: Checkpoint
    , referenceLive :: Checkpoint
    , referenceExit :: Checkpoint
    }

-- | Validate an actual checked graph's initial state, prefixes and loop exit.
loop :: CompiledDeltaWeights -> (GoIGraphFlat, Bool) -> IO Reference
loop controller (graph, want) = do
    let start = MkGoIVMStateFlat VMRun (ggEntryPort graph) goiProbeScottBool
    let initial = loadDeltaVMState 636 graph start
    timed "goi.initial_delta_load_and_validate" $ checkState graph initial start
    (ticks, previous, terminal@(MkGoIVMStateFlat status port stack)) <- timed "goi.reference_run" $ reference graph start
    timed "goi.reference_validate" $ do
        require "reference lacks a proper Scott Bool exit" $
            ticks > 0 && status == VMExit && decodeGoIScottBool status port stack == Just want
        require "reference terminal state differs from stock loop" (runGoIVMRef (nat 1024) 16 graph start == terminal)
        require "invalid continuation, wrong port or wrong answer accepted" $
            decodeGoIScottBool VMRun port stack == Nothing
                && decodeGoIScottBool VMStuck port stack == Nothing
                && decodeGoIScottBool VMExit (goiGraphSize graph) stack == Nothing
                && decodeGoIScottBool VMExit port [TagDupL] == Nothing
                && decodeGoIScottBool VMExit port stack /= Just (not want)
    let final = evalDeltaLoopedTPCompiled (nat ticks) controller initial
    timed "delta.compiled_run" $ do
        _ <- evaluate (sum (dvsRegs final) + sum (dvsMem final))
        pure ()
    timed "delta.compiled_validate" $ do
        checkState graph final terminal
        checkState graph (evalDeltaLoopedTPCompiled (nat (ticks - 1)) controller initial) previous
        checkState graph (evalDeltaLoopedTPCompiled (nat (ticks + 1)) controller initial) terminal
    let oneReference = stepGoIVMRef 16 graph start
    let stepped = evalDeltaLoopedTPCompiled (Succ Zero) controller initial
    let liveReference = runGoIVMRef (nat 139) 16 graph start
    let live = evalDeltaLoopedTPCompiled (nat 139) controller initial
    let stable = evalDeltaLoopedTPCompiled (nat 192) controller initial
    timed "delta.cpu_batch_controls" $ do
        require "CUDA comparison tick bound changed" (ticks > 139 && ticks < 192 && oneReference /= start && gvsStatus liveReference == VMRun)
        checkState graph stepped oneReference
        checkState graph live liveReference
        checkState graph stable terminal
        require "CPU state changed after exit" (stable == final)
    print ("goi_delta", ticks, start, terminal, want)
    pure (Reference graph want initial (oneReference, stepped) (liveReference, live) (terminal, stable))

-- | Report context creation separately from kernel preparation and calls.
reportSince :: String -> Word64 -> IO ()
reportSince name start = do
    current <- getMonotonicTimeNSec
    printf "%s ms=%.6f\n" name (fromIntegral (current - start) / 1e6 :: Double)

-- | Send one verified provider's exact input states through the stock CUDA VM.
cudaDelta :: DeltaVMWeights -> [Reference] -> IO ()
cudaDelta weights refs = do
    mode <- lookupEnv "DGPU_DVM_MODE"
    require "expected the stock emitted thread kernel" (mode == Just "thread")
    let initial = map referenceInitial refs
    let soa = packDeltaVMBatch initial
    let wBytes = toInteger (length (dwFlatWeights weights)) * 4
    let sBytes = toInteger (length soa) * 4
    timed "delta.pack_and_validate" $ do
        require "Delta CUDA underfilled batch or changed layout" $
            length initial == 8
                && wBytes == 4853952
                && sBytes == 61312
                && wBytes + sBytes <= 8388608
                && unpackDeltaVMBatch 8 636 soa == initial
    print ("delta.cuda_bytes", wBytes, sBytes, 16 :: Int)
    before <- getMonotonicTimeNSec
    withGpuCtx BackendCUDA $ \context adapter -> do
        reportSince "delta.context" before
        putStrLn ("device " ++ adapter)
        withDeltaVMProg context $ \program setup -> do
            printf "delta.nvcc_and_load_ms=%.6f\n" setup
            let capture ticks trial checkpoint atExit = do
                    print ("delta.cuda_trial", trial, ticks)
                    let checkpoints = map checkpoint refs
                    let expected = map snd checkpoints
                    (raw, gpuMs, innerMs) <- timed "delta.cuda_call" $ execDeltaVMBatchRaw program 8 weights ticks soa
                    printf "delta.cuda_event ms=%.6f c_wall_ms=%.6f\n" gpuMs innerMs
                    let states = unpackDeltaVMBatch 8 636 raw
                    timed "delta.cuda_validate" $ do
                        let expectedWords = packDeltaVMBatch expected
                        let accepts wordsOut = length wordsOut == length soa && wordsOut == expectedWords
                        require "CUDA Delta returned stale, altered, truncated or unordered state" $
                            gpuMs > 0 && accepts raw && states == expected && not (accepts soa) && not (accepts (drop 1 raw))
                        case raw of
                            first : rest -> require "altered CUDA word accepted" (not (accepts ((first + 1) : rest)))
                            [] -> die "empty CUDA state"
                        forM_ (zip3 refs checkpoints states) $ \(ref, (cpu, _), device) -> do
                            checkState (referenceGraph ref) device cpu
                            let status = deltaVMStatus device
                            let result = decodeGoIScottBool status (deltaVMPort device) (readDeltaVMStack 618 device)
                            let want = referenceBool ref
                            if atExit
                                then require "wrong CUDA Delta terminal Bool" (status == VMExit && result == Just want && result /= Just (not want))
                                else require "CUDA intermediate checkpoint incorrectly exited" (status == VMRun && result == Nothing)
                        print ("delta.cuda_states", map deltaVMStatus states, map deltaVMPort states, map (readDeltaVMStack 618) states)
            forM_ [1 .. (3 :: Int)] $ \n -> capture 192 n referenceExit True
            capture 1 (0 :: Int) referenceStep False
            capture 139 (-1 :: Int) referenceLive False

-- | Compare the eight residual cases on the selected backends.
main :: IO ()
main = do
    hSetBuffering stdout LineBuffering
    inputs <- getArgs
    case inputs of
        [mode, artifact, checked, readings] | mode == "cpu" || mode == "cuda" -> do
            let cuda = mode == "cuda"
            when cuda $ require "CUDA-only native adapter required" (supportedBackends == [BackendCUDA])
            checkBundle artifact []
            loaded <- readFile checked >>= either die pure . parseCombV84
            p <- either die pure (combModuleToFProgWith PureCombinators loaded)
            count <- closedSize (fpMain p)
            require "wrong closed entry" (count == 200)
            values <- readFile readings >>= maybe (die "bad native readings") pure . traverse readMaybe . lines
            require "wrong input count or order" ([(w, a, h) | (w, a, h, _, _) <- values] == [(w, a, h) | w <- [False, True], a <- [False, True], h <- [False, True]])
            cases <- timed "input_validate_and_apply" $ mapM (input loaded p) values
            inet cuda cases
            graphs <- mapM graphFor cases
            let weights = compileDeltaVMWeights 618 16 636
            timed "delta.weight_geometry"
                $ require "controller weight geometry differs"
                $ dwAlphabet weights == 636
                    && dwStackBase weights == 618
                    && dwStackCap weights == 16
                    && dwTableStride weights == 636 * 636
                    && length (dwFlatWeights weights) == 3 * 636 * 636
            let controller = prepareDeltaVMWeights weights
            refs <- mapM (loop controller) graphs
            when cuda $ cudaDelta weights refs
        _ -> die "usage: ResidualReplay (cpu|cuda) ARTIFACT COMB READINGS"

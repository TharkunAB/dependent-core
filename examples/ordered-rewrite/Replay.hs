{-# LANGUAGE PackageImports #-}

module Main (main) where

import Control.Monad (unless, when)
import DHCore.Dep.EraseThm.Runtime (RTerm (..))
import DHCore.Dep.Sig (Con (MkCon), Decl (MkDecl), Sig, Slot (SField))
import DHCore.Dep.Syntax (SlotTag (TagTm))
import DHCoreHost.Combinators
import DHCoreHost.OHS
import Data.Array.Unboxed (UArray, listArray, (!))
import Data.GPU.INet.Bridge
import Data.GPU.INet.CombLoader
import Data.GPU.INet.Compile (FExpr (..), FProg (..), FVal (..), compileProgramWith, evalFProg)
import Data.Map.Strict qualified as Map
import Data.Nat.Dependent qualified as CoreNat
import Data.Word (Word32)
import Fixture (Tree (..), samples)
import System.Environment (getArgs)
import System.Exit (die)
import System.IO (BufferMode (LineBuffering), hSetBuffering, stdout)
import "dependent-base" Data.Nat.Dependent qualified as ArenaNat

-- | Constructor name and argument types.
type Variant = (String, [String])

-- | Datatypes and their constructors in Scott order.
type Schema = [(String, [Variant])]

-- | Expected runtime constructors for the normalization fixture.
schema :: Schema
schema =
    [ ("Nat", [("Z", []), ("S", ["Nat"])])
    , ("Term", [("Nil", []), ("Var", ["Nat"]), ("Rev", ["Term"]), ("Append", ["Term", "Term"])])
    , ("Rules", [("End", []), ("Next", ["Rule", "Rules"])])
    , ("Rule", [("Rule", ["Nat", "Term", "Term"])])
    , ("Result", [("Done", ["Term", "Events"]), ("Exhausted", []), ("InvalidRule", [])])
    , ("Events", [("Stop", []), ("Then", ["Event", "Events"])])
    , ("Event", [("Event", ["Nat", "Path", "Bindings", "Term"])])
    , ("Path", [("Root", []), ("UnderRev", ["Path"]), ("LeftArg", ["Path"]), ("RightArg", ["Path"])])
    , ("Bindings", [("Empty", []), ("Bind", ["Nat", "Term", "Bindings"])])
    ]

-- | Check the closed entry and its kept field counts.
verifySig :: OhsModule -> Either String Sig
verifySig artifact = do
    unless (ohsKernelChecked artifact && null (ohsImportModules artifact) && null (ohsGlobalImports artifact)) (Left "open or unchecked bundle")
    unless (all ((`elem` [OhsVerified, OhsTransparent]) . ohbStatus) (ohsBindings artifact)) (Left "unsupported bundle status")
    traverse checked schema
  where
    checked (name, variants) = case [decl | DeclDef (DKTyCon "Ordered" n []) decl@(MkDecl [] _) _ <- ohsDecls artifact, n == name] of
        [decl@(MkDecl _ ctors)] | traverse fields ctors == Just (map (length . snd) variants) -> Right decl
        _ -> Left ("invalid exact Scott signature: " ++ name)
    fields (MkCon slots)
        | all field slots = Just (length slots)
        | otherwise = Nothing
    field SField{} = True
    field _ = False

-- | Find a datatype and its constructor order.
variantsOf :: String -> Either String (Int, [Variant])
variantsOf name = case [(i, vs) | ((ty, vs), i) <- zip schema [1 ..], ty == name] of
    [answer] -> Right answer
    _ -> Left ("unexpected type " ++ name)

-- | Validated type, alternative count, tag and arguments.
data CheckedTree = CheckedTree Int Int Int [CheckedTree]

-- | Validate a constructor tree against a named type.
treeAt :: String -> Tree -> Either String CheckedTree
treeAt ty (Tree name children) = do
    (d, variants) <- variantsOf ty
    case [(tag, slots) | ((conName, slots), tag) <- zip variants [0 ..], conName == name] of
        [(tag, slots)]
            | length slots == length children ->
                CheckedTree d (length variants) tag <$> sequence (zipWith treeAt slots children)
        _ -> Left ("wrong constructor or arity " ++ show (ty, name))

-- | Convert an index for the kernel syntax.
nat :: Int -> CoreNat.Nat
nat n = foldr (const CoreNat.Succ) CoreNat.Zero [1 .. n]

-- | Build the expected erased result.
reference :: CheckedTree -> RTerm
reference (CheckedTree d _ tag slots) =
    RCon (nat d) (nat tag) (replicate (length slots) TagTm) (map reference slots)

-- | Encode constructor choices as lambda applications.
scott :: (Int -> e, Int -> e -> e, e -> e -> e) -> CheckedTree -> e
scott ops@(var, binder, app) (CheckedTree _ n tag slots) =
    foldr binder (foldl app (var tag) (map (scott ops) slots)) [0 .. n - 1]

-- | Reject instructions outside the pure basis.
decodeBasis :: LoadedCombExpr -> Either String CombExpr
decodeBasis (LCVar name) = Right (CVar name)
decodeBasis (LCApp f a) = CApp <$> decodeBasis f <*> decodeBasis a
decodeBasis (LCComb op) = case [basis | basis <- [minBound .. maxBound], show op == 'M' : show basis] of
    [basis] -> Right (CComb basis)
    _ -> Left "unsupported combinator basis operation"
decodeBasis _ = Left "unsupported non-pure combinator operation"

{- | Decode a fresh tree from the FProg output. The observer sees the schema,
not the expected tree. Every Scott alternative has its own probe.
-}
readTree :: Int -> String -> FVal -> Either String Tree
readTree depth ty value
    | depth == 0 = Left "structured observation depth exceeded"
    | otherwise = do
        (_, variants) <- variantsOf ty
        observed <- foldl apply (Right value) (zipWith handler [0 ..] (map (length . snd) variants))
        case observed of
            VPair (VNum tag) dataFields -> case drop (fromIntegral tag) variants of
                (name, slots) : _ -> do
                    children <- fieldList dataFields
                    unless (length slots == length children) (Left "wrong runtime arity")
                    Tree name <$> sequence (zipWith (readTree (depth - 1)) slots children)
                _ -> Left "out-of-range Scott tag"
            _ -> Left "non-Scott result"
  where
    apply (Right (VClosure f)) x = Right (f x)
    apply (Right _) _ = Left "invalid Scott elimination"
    apply (Left problem) _ = Left problem
    handler tag slotCount = collect slotCount []
      where
        collect 0 slots = VPair (VNum tag) (foldr VPair (VNum 0) (reverse slots))
        collect n slots = VClosure (\x -> collect (n - 1) (x : slots))
    fieldList (VPair field rest) = (field :) <$> fieldList rest
    fieldList (VNum 0) = Right []
    fieldList _ = Left "malformed Scott probe fields"

-- | Stop at a failed observation.
condition :: String -> Bool -> IO ()
condition msg = flip unless (die msg)

-- | Report a failed decoding.
require :: Either String a -> IO a
require = either die pure

-- | Compare the full result with two independent observers.
replay :: Sig -> LoadedCombModule -> [(String, CombExpr)] -> FProg -> (String, [Tree], Tree) -> IO (String, Tree, FProg)
replay sig loaded decoded program (label, incoming, want) = do
    inputs <- require (sequence (zipWith treeAt ["Nat", "Rules", "Term"] incoming))
    goal <- require (treeAt "Result" want)
    let fresh = "$normalize_replay"
        sourceRoot = lcmRoot loaded
        applyComb expressions = foldl CApp (CVar sourceRoot) expressions
        k = 250000
    exercise <- require (traverse (compileOpt . scott (LVar, LLam, LApp)) inputs)
    let actual = CombModule fresh ((fresh, applyComb exercise) : decoded)
    (matches, steps) <- require (matchCombRTerm k sig actual (reference goal))
    condition ("complete structured combinator comparison failed at " ++ label) (matches && steps > 0)

    -- Decode each input before replay, including the entire runtime rule deck.
    let str i = "$wire_" ++ show i
        encoded = map (scott (FVar . str, FLam . str, FApp)) inputs
    roundTrip <- require (sequence (zipWith readInput ["Nat", "Rules", "Term"] encoded))
    condition ("Scott input round trip " ++ label) (roundTrip == incoming)
    let applied = program{fpMain = foldl FApp (fpMain program) encoded}
    observed <- require (readTree 128 "Result" (evalFProg applied))
    condition ("structured FProg result disagrees at " ++ label) (observed == want)
    case mutant label of
        Just bad -> do
            forged <- require (treeAt "Result" bad)
            (accepted, _) <- require (matchCombRTerm k sig actual (reference forged))
            condition ("wrong outcome accepted at " ++ label) (not accepted)
        Nothing -> pure ()
    print (label, steps, observed)
    pure (label, observed, applied)
  where
    readInput ty e = readTree 128 ty (evalFProg (FProg [] e))
    mutant "fuel-zero" = Just (Tree "InvalidRule" [])
    mutant "unbound-rhs" = Just (Tree "Exhausted" [])
    mutant "29-6-L" = Just $ case want of
        Tree "Done" [nf, Tree "Then" [Tree "Event" [rule, _, env, term], rest]] ->
            Tree "Done" [nf, Tree "Then" [Tree "Event" [rule, Tree "LeftArg" [Tree "Root" []], env, term], rest]]
        _ -> error "expected real single-step witness"
    mutant _ = Nothing

-- | Inspect only the completion status. Ignore the actual normal form and trace.
observeStatus :: FExpr -> FExpr
observeStatus result = foldl FApp result [FLam "$nf" (FLam "$trace" (FNum 0)), FNum 1, FNum 2]

-- | Decode a counter from the net library.
number :: ArenaNat.Nat -> Int
number ArenaNat.Zero = 0
number (ArenaNat.Succ n) = 1 + number n

-- | Limits for CPU allocation and reduction.
maxCells, maxRounds :: Int
maxCells = 65536
maxRounds = 256

-- | Count the admitted input syntax with a rejection sentinel.
nodes :: FExpr -> Int
nodes (FApp f a) = 1 + nodes f + nodes a
nodes (FLam _ b) = 1 + nodes b
nodes (FVar _) = 1
nodes (FRef _) = 1
nodes (FNum _) = 1
nodes _ = 20001

-- | Read a counter up to a fixed bound.
boundedNat :: Int -> ArenaNat.Nat -> Either String Int
boundedNat limit = go 0
  where
    go n ArenaNat.Zero = Right n
    go n (ArenaNat.Succ x)
        | n < limit = go (n + 1) x
        | otherwise = Left "natural exceeds checked graph bound"

-- | Report a failed geometry check.
ensure :: String -> Bool -> Either String ()
ensure msg ok = unless ok (Left msg)

-- | Bound the next round before calling the reducer.
guardCells :: Int -> [Int] -> Either String Integer
guardCells count costs = do
    let upper = toInteger count + sum (map toInteger costs)
    ensure ("capacity before round " ++ show upper) (upper < toInteger maxCells)
    pure upper

-- | Check the root, connectivity and allocation costs.
validateNet :: FlatINet -> Either String ([Word32], [Int])
validateNet net = do
    count <- boundedNat (maxCells - 1) (fiNumCells net)
    book <- boundedNat count (fiBookEnd net)
    maxTmpl <- boundedNat 512 (fiMaxTmpl net)
    -- Vertex identifiers and all 4*c+slot offsets fit well within Word32 here.
    ensure "bad initial or returned SoA lengths" $
        count > 0
            && book < count
            && maxTmpl > 0
            && length (fiTags net) == count
            && length (fiPorts net) == 4 * count
            && null (fiScalarCode net)
    let tags = listArray (0, count - 1) (fiTags net) :: UArray Int Word32
        ports = listArray (0, 4 * count - 1) (fiPorts net) :: UArray Int Word32
        live n = n >= book && n < count
        index value = fromIntegral (epCell value)
        tpl c = fromIntegral (refLen (ports ! (4 * c + 3)))
        validRef c =
            let base = fromIntegral (refBase (ports ! (4 * c + 3)))
                spanLen = tpl c
             in spanLen > 0 && spanLen <= maxTmpl && base < book && spanLen <= book - base
        canFire t = t >= tagEra && t /= tagFwd
        cost c
            | tags ! c == tagRef = tpl c
            | tags ! c == tagClo = tpl c + 1
            | otherwise = 4
        next c =
            let p = ports ! (4 * c)
                d = index p
             in if not (canFire (tags ! c)) || p == epNone || epSlot p /= 0
                    then Right ([], [])
                    else
                        if not (live d)
                            then Left ("principal endpoint outside live arena at " ++ show c)
                            else
                                if not (canFire (tags ! d))
                                    then Right ([], [])
                                    else
                                        if ports ! (4 * d) /= packEp (fromIntegral c) 0 || d == c
                                            then Left ("nonreciprocal active pair at " ++ show c)
                                            else
                                                if c < d
                                                    then Right ([fromIntegral c, fromIntegral d], [max 4 (max (cost c) (cost d))])
                                                    else Right ([], [])
    ensure "input or returned REF/CLO has invalid immutable book span" $
        all (\c -> not (elem (tags ! c) [tagRef, tagClo]) || validRef c) [0 .. count - 1]
    case fiRootCells net of
        [r] ->
            ensure "wrong root count or tag" $
                number (fiNumRoots net) == 1 && live (fromIntegral r) && tags ! fromIntegral r == tagRoot
        _ -> Left "invalid initial or returned root"
    (pairs, costs) <- unzip <$> traverse next [book .. count - 1]
    pure (concat pairs, concat costs)

-- | Check the supplied queue against active principal pairs.
checkQueue :: FlatINet -> Either String [Int]
checkQueue net = do
    (active, costs) <- validateNet net
    ensure "supplied queue differs from canonical disjoint active scan" (active == fiActive net)
    pure costs

-- | Execute one bounded round at a time until the queue is empty.
reduceChecked :: Int -> Int -> FlatINet -> IO (Word32, Int, Int, Int)
reduceChecked roundNo rewrites net = do
    (active, costs) <- require (validateNet net)
    let count = number (fiNumCells net)
        pairs = length costs
        priorUpper = count + pairs * max 4 (number (fiMaxTmpl net) + 1)
        forecast = toInteger count + sum (map toInteger costs)
    if null active
        then case readoutAllRoots (ArenaNat.Succ ArenaNat.Zero) (fiTags net) (fiPorts net) (fiRootCells net) of
            [RTNum result] | rewrites > 0 -> pure (result, roundNo, rewrites, count)
            _ -> die ("non-numeric or uncomputed INet terminal at round " ++ show roundNo)
        else do
            print ("forecast", roundNo + 1, count, pairs, length (filter (> 4) costs), forecast, priorUpper)
            condition ("round limit " ++ show roundNo) (roundNo < maxRounds)
            upper <- require (guardCells count costs)
            let result = reduceINetCPU (ArenaNat.Succ ArenaNat.Zero) net{fiActive = active}
                fired = number (cpuInteractions result)
                allocated = number (cpuFinalCells result)
                next = net{fiNumCells = cpuFinalCells result, fiTags = cpuTags result, fiPorts = cpuPorts result}
            condition ("stock round stalled or violated allocation envelope " ++ show (roundNo, fired, allocated)) $
                number (cpuSupersteps result) == 1
                    && fired == pairs
                    && allocated >= count
                    && toInteger allocated <= upper
            print ("actual", roundNo + 1, fired, allocated, upper - toInteger allocated)
            reduceChecked (roundNo + 1) (rewrites + fired) next

-- | Packed tag and four port words.
type Cell = (Word32, Word32, Word32, Word32, Word32)

-- | Construct a cell with one principal wire.
simpleCell :: Word32 -> Word32 -> Cell
simpleCell tag principal = (tag, principal, epNone, epNone, 0)

-- | Build a counter in the net library.
fromNat :: Int -> ArenaNat.Nat
fromNat n = foldr (const ArenaNat.Succ) ArenaNat.Zero [1 .. n]

-- | Build a small allocator control.
fixture :: [Cell] -> [Word32] -> FlatINet
fixture live active =
    let book =
            [simpleCell tagEra epExt, simpleCell tagEra epExt]
                ++ replicate 3 (simpleCell tagFree epNone)
        cells = book ++ [simpleCell tagRoot epNone] ++ live
     in FlatINet
            (fromNat 1)
            [5]
            (fromNat 5)
            (fromNat 4)
            (fromNat (length cells))
            [t | (t, _, _, _, _) <- cells]
            (concat [[a, b, c, d] | (_, a, b, c, d) <- cells])
            active
            []

-- | Exercise the per-pair estimate and malformed queues.
forecastControls :: IO ()
forecastControls = do
    let p c = packEp c 0
        a c = packEp c 1
        ref1 toward = (tagRef, p toward, epNone, epNone, packRefPayload 0 1)
        ref4 toward = (tagRef, p toward, epNone, epNone, packRefPayload 1 4)
        clo4 toward = (tagClo, p toward, epNone, epNone, packRefPayload 1 4)
        rr = fixture [ref1 7, ref4 6] [6, 7]
        rrReversed = fixture [ref4 7, ref1 6] [6, 7]
        rd = fixture [ref4 7, simpleCell tagDupBase (p 6)] [6, 7]
        cc = fixture [clo4 7, simpleCell tagCon (p 6)] [6, 7]
        cross =
            fixture
                [ simpleCell tagEra (p 7)
                , (tagCon, p 6, a 9, epNone, 0)
                , simpleCell tagEra (p 9)
                , (tagCon, p 8, a 7, epNone, 0)
                ]
                [6, 7, 8, 9]
        asym = fixture [ref1 7, simpleCell tagCon epNone] [6, 7]
        badBook = fixture [(tagRef, p 7, epNone, epNone, packRefPayload 3 4), simpleCell tagCon (p 6)] [6, 7]
        near = fixture ([clo4 7, simpleCell tagCon (p 6)] ++ replicate (maxCells - 13) (simpleCell tagFree epNone)) [6, 7]
        expectReject label prefix attempt = case attempt of
            Left msg | take (length prefix) msg == prefix -> print ("control-refused", label, msg)
            _ -> die ("wrong refusal " ++ label)
        check label net wantedCharge delta = do
            costs <- require (checkQueue net)
            condition ("wrong forecast " ++ label) (sum costs == wantedCharge)
            let count = number (fiNumCells net)
            upper <- require (guardCells count costs)
            let result = reduceINetCPU (ArenaNat.Succ ArenaNat.Zero) net
                actual = number (cpuFinalCells result)
                next = net{fiNumCells = cpuFinalCells result, fiTags = cpuTags result, fiPorts = cpuPorts result}
            condition ("wrong stock delta " ++ label) $
                actual - count == delta
                    && toInteger actual <= upper
                    && number (cpuInteractions result) == length costs
                    && number (cpuSupersteps result) == 1
            _ <- require (validateNet next)
            print ("control-round", label, wantedCharge, delta)
    check "REF1/REF4" rr 4 1
    check "REF4/REF1" rrReversed 4 4
    check "REF4/DUP" rd 4 2
    check "CLO4/CON" cc 5 5
    check "crossing auxiliary wire" cross 8 4
    expectReject "duplicate" "supplied queue differs" (checkQueue rr{fiActive = [6, 7, 6, 7]})
    expectReject "reordered" "supplied queue differs" (checkQueue cross{fiActive = [8, 9, 6, 7]})
    expectReject "asymmetric" "nonreciprocal active pair" (checkQueue asym)
    expectReject "invalid book" "input or returned REF/CLO" (checkQueue badBook)
    costs <- require (checkQueue near)
    expectReject "oversize exact boundary" ("capacity before round " ++ show maxCells) $
        guardCells (number (fiNumCells near)) costs

-- | Read the status of the first epoch control on the CPU net.
checkStatus :: FProg -> IO ()
checkStatus program = do
    forecastControls
    let observed = program{fpMain = observeStatus (fpMain program)}
    condition "wrong program status before net packing" $ case evalFProg observed of
        VNum 0 -> True
        _ -> False
    let inputNodes = nodes (fpMain observed) + sum (map (nodes . snd) (fpDefs observed))
    condition "unsupported pure term or pre-allocation syntax too large" (inputNodes <= 12000)
    let packed = compileProgramWith PureCombinators observed
    _ <- require (checkQueue packed)
    (value, rounds, fired, cells) <- reduceChecked 0 0 packed
    condition "wrong terminal status" (value == 0)
    print ("terminal", value, rounds, fired, cells)

-- | Replay all 73 sides and optionally observe one net status.
main :: IO ()
main = do
    hSetBuffering stdout LineBuffering
    args <- getArgs
    case args of
        [mode, artifactPath, combPath] | mode == "comb" || mode == "inet" -> do
            sig <- require =<< fmap (>>= verifySig) (readOhsFile artifactPath)
            loaded <- require . parseCombV84 =<< readFile combPath
            program <- require (combModuleToFProgWith PureCombinators loaded)
            decoded <- require (traverse (traverse decodeBasis) (lcmDefs loaded))
            condition "invalid combinator entry" (lcmRoot loaded `elem` map fst decoded && "$normalize_replay" `notElem` map fst decoded)
            let cases = samples
            condition "unexpected number of ordered witness rows" (length cases == 73)
            results <- mapM (replay sig loaded decoded program) cases
            let seen = Map.fromList [(k, v) | (k, v, _) <- results]
                sameNormal a b = case (Map.lookup a seen, Map.lookup b seen) of
                    (Just (Tree "Done" [x, _]), Just (Tree "Done" [y, _])) -> x == y
                    _ -> False
            condition "missing real old/new normal-form contrast" $
                not (sameNormal "29-5-L" "29-5-R")
                    && sameNormal "29-6-L" "29-6-R"
                    && not (sameNormal "30-6-L" "30-6-R")
                    && sameNormal "30-7-L" "30-7-R"
            when (mode == "inet") $ case [p | ("29-5-L", Tree "Done" [_, _], p) <- results] of
                [p] -> checkStatus p
                _ -> die "missing status control"
        _ -> die "usage: replay (comb|inet) reachable.ohs checked.comb"

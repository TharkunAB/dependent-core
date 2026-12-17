{-# LANGUAGE DataKinds #-}
{-# LANGUAGE GADTs #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Check the Core of a @-XDependentTypes@ module with the second kernel.

Usage: dhcore-import-dep [--dep UPSTREAM.ohs ...] [--installed-proof-dir DIR] [--no-eval] [--check-linear] [--check-logical] [--show-assumptions] [--emit-ohs OUT.ohs] [--publish-native-equation NAME ... | --check-local-projection NAME] [-I DIR ...] [-i DIR ...] [-package-db PATH ...] [-package PKG ...] LIBDIR OUTDIR OPTLEVEL FILE [mutate|both|omit]

The program compiles FILE to Core with the GHC API (with Core Lint, and with
build products in OUTDIR), translates each top-level binding with
"DHCore.DepImport", checks it with the second kernel inside a 'CheckedEnv',
and compares the kernel type with the GHC type of the binder. It then evaluates
each closed binding of a datatype type with the kernel evaluator unless
@--no-eval@ is set. It exits with a failure when the kernel rejects a translated
binding or gives it another type.

With @mutate@, the program changes each binding before the check
('mutate'), and exits with a failure when the kernel accepts a changed
binding with the GHC type. This mode tests that the kernel finds errors in
real dependent Core.

With @omit@, the program drops recognized pattern-match failures before
translation to exercise omitted-alternative checking. It keeps explicit
failing alternatives when a surviving default would cover them.

With @--check-logical@, the program also runs the recognizer of the logical
fragment ('recognizeLogicalBinding') on each checked binding. It marks the
binding @[logical fix]@ for 'LTyFixNat', 'LTyFixNatR' and 'LTyFixData'.
The other logical rules give @[logical term]@. A binding outside the logical
fragment has no mark.

With @--emit-ohs OUT.ohs@, the program also writes the verified 'CheckedEnv'
(signature, types, and checked bodies) to a binary @.ohs@ artifact.

With @--publish-native-equation NAME@, the program also checks and issues
the exact native equation group that contains NAME. Use it with
@--no-eval --emit-ohs OUT.ohs@ and mode @both@. It requires a native source
table with rewrite rules disabled and rejects a request without a checked
equation and a rejected mutation for each member and group.

With @--check-local-projection NAME@, the program checks one native
projection using its closed definition in the producer. Use @--no-eval@
and mode @both@. The program cannot emit a target artifact or registry
references in this mode. See Note [Closed projections in family declarations]
in "DHCore.DepImport.Translate".

With @--dep UPSTREAM.ohs@, the program links the upstream artifacts, verifies
their rows again, and binds them before the bindings of FILE, as
@dhcore-export --dep@ followed by @dhcore-check --dep@ does. The written
@.ohs@ records the ABI of imported slots.

With @--installed-proof-dir DIR@, the importer can check supported installed
Core definitions. A nominal use may request an equation when rewrite rules
are disabled in the target. Use @dhcore-check -I DIR@ to discover these
proofs. Keep the proof files from the issuing compilation. The reader
rechecks their bodies and the ABI of the slots the target uses.
See Note [Installed term proofs] in
"DHCoreHost.InstalledTerms".
-}
module Main (main) where

import Control.Monad (foldM, forM_, unless, when)
import DHCore.DepImport (
    Binding (..),
    CheckImportResult (..),
    UpstreamEnv (..),
    emptyUpstreamEnv,
    importBindsForCheckNamed,
    importBindsForCheckWithEquations,
    importBindsForCheckWithUpstreamNamed,
    importBindsForFamiliesNamed,
    importBindsForLocalProjection,
    targetIntWidth,
 )
import DHCoreHost.CheckedEnv (
    CheckOutcome (..),
    CheckedEnv,
    checkAndExtendEnv,
    checkLinearInCheckedEnv,
    checkLogicalInCheckedEnv,
    extendAssumedInEnv,
    extendAssumedRowInEnv,
    formatAssumptions,
    inferInCheckedEnv,
    initCheckedEnv,
 )
import DHCoreHost.GhcExport (CompiledCore (..), GhcCompileOpts (..), compileWithDepsWithOpts, compileWithInstalledTerms, compileWithRequestedEquations, omitBind, toUpstreamEnv)
import DHCoreHost.InstalledTerms (InstalledTermProof (..))
import DHCoreHost.Link (
    LinkedUpstream (..),
    checkUpstreamTarget,
    discoverOhsUpstreamRoots,
    linkUpstreamOhsWithRefs,
    loadRegistryRefs,
    packOhsModuleAtWidthWithRegistered,
    registryRefFileName,
    verifyUpstreamModules,
 )
import DHCoreHost.Mutate (mutate, mutateLinear, prettyTy)
import DHCoreHost.OHS (GlobalKey (..), OhsBinding (..), OhsDeclEntry (DeclRegistered), OhsModule (ohsBindings, ohsDecls), OhsStatus (..), writeOhsFile, zeroFingerprint)
import qualified Data.IntMap.Strict as IntMap
import Data.List (intercalate, sort)
import qualified Data.Map.Strict as Map
import Data.Maybe (isJust)
import qualified Data.Set as Set
import GHC.Types.Name (getOccString)
import System.Directory (createDirectoryIfMissing)
import System.Environment (getArgs)
import System.Exit (exitFailure)

-- | The outcome of one binding.
data Outcome = Passed | Failed | Skipped
    deriving (Eq)

{- | Check the bindings as they are, check changed bindings, run both passes on
one compilation, or check the bindings with the failing alternatives dropped
('omitFailing').
-}
data Mode = Plain | Mutate | Both | Omit
    deriving (Eq)

data MainOpts = MainOpts
    { moIncDirs :: ![FilePath]
    , moPkgDbs :: ![FilePath]
    , moPkgs :: ![String]
    , moEval :: !Bool
    , moCheckLinear :: !Bool
    , moCheckLogical :: !Bool
    , moExplain :: !Bool
    , moEmitOhs :: !(Maybe FilePath)
    , moDeps :: ![FilePath]
    , moRegistryRefs :: ![FilePath]
    , moRegistryRefDirs :: ![FilePath]
    , moEmitRegistryRefs :: !(Maybe FilePath)
    , moInstalledProofs :: !(Maybe FilePath)
    , moRequestedEquations :: ![String]
    , moLocalProjection :: !Bool
    }

-- | Read importer options before the positional arguments.
parseFlags :: [String] -> (MainOpts, [String])
parseFlags = go (MainOpts [] [] [] True False False False Nothing [] [] [] Nothing Nothing [] False)
  where
    go o ("-I" : dir : rest) = go o{moIncDirs = dir : moIncDirs o} rest
    go o ("-i" : dir : rest) = go o{moIncDirs = dir : moIncDirs o} rest
    go o (('-' : 'I' : dir@(_ : _)) : rest) = go o{moIncDirs = dir : moIncDirs o} rest
    go o (('-' : 'i' : dir@(_ : _)) : rest) = go o{moIncDirs = dir : moIncDirs o} rest
    go o ("-package-db" : db : rest) = go o{moPkgDbs = db : moPkgDbs o} rest
    go o ("--package-db" : db : rest) = go o{moPkgDbs = db : moPkgDbs o} rest
    go o ("-package" : pkg : rest) = go o{moPkgs = pkg : moPkgs o} rest
    go o ("--package" : pkg : rest) = go o{moPkgs = pkg : moPkgs o} rest
    go o ("--dep" : path : rest) = go o{moDeps = path : moDeps o} rest
    go o ("--registry-ref" : path : rest) = go o{moRegistryRefs = path : moRegistryRefs o} rest
    go o ("--registry-ref-dir" : dir : rest) = go o{moRegistryRefDirs = dir : moRegistryRefDirs o} rest
    go o ("--emit-registry-refs" : dir : rest) = go o{moEmitRegistryRefs = Just dir} rest
    go o ("--installed-proof-dir" : dir : rest) = go o{moInstalledProofs = Just dir} rest
    go o ("--publish-native-equation" : name : rest) = go o{moRequestedEquations = name : moRequestedEquations o} rest
    go o ("--check-local-projection" : name : rest) = go o{moLocalProjection = True, moRequestedEquations = name : moRequestedEquations o} rest
    go o ("--no-eval" : rest) = go o{moEval = False} rest
    go o ("--check-linear" : rest) = go o{moCheckLinear = True} rest
    go o ("--check-logical" : rest) = go o{moCheckLogical = True} rest
    go o ("--show-assumptions" : rest) = go o{moExplain = True} rest
    go o ("--emit-ohs" : path : rest) = go o{moEmitOhs = Just path} rest
    go o pos =
        ( o
            { moIncDirs = reverse (moIncDirs o)
            , moPkgDbs = reverse (moPkgDbs o)
            , moPkgs = reverse (moPkgs o)
            , moDeps = reverse (moDeps o)
            , moRegistryRefs = reverse (moRegistryRefs o)
            , moRegistryRefDirs = reverse (moRegistryRefDirs o)
            , moRequestedEquations = reverse (moRequestedEquations o)
            }
        , pos
        )

-- | Print the binding or mutation totals in the normal output format.
report :: Mode -> [Outcome] -> IO ()
report mode outcomes = do
    let count x = length (filter (== x) outcomes)
    putStrLn $ case mode of
        Mutate -> show (count Passed) ++ " changed bindings rejected, " ++ show (count Failed) ++ " accepted, " ++ show (count Skipped) ++ " not changed"
        _ -> show (count Passed) ++ " checked, " ++ show (count Failed) ++ " failed, " ++ show (count Skipped) ++ " outside the subset"
    unless (count Failed == 0) exitFailure

-- | Print linear mutation control totals when @--check-linear@ runs in mutate/both mode.
reportLinearMut :: [Outcome] -> IO ()
reportLinearMut outcomes = do
    let count x = length (filter (== x) outcomes)
    putStrLn (show (count Passed) ++ " linear mutations rejected, " ++ show (count Failed) ++ " accepted, " ++ show (count Skipped) ++ " not changed")
    unless (count Failed == 0) exitFailure

-- | Check a binding and any requested mutation against the current 'CheckedEnv'.
checkBinding ::
    Mode ->
    Bool ->
    Bool ->
    Bool ->
    Bool ->
    Bool ->
    (CheckedEnv, [Outcome], [(Outcome, Maybe String)], [(Outcome, Maybe String)], [OhsBinding]) ->
    (GlobalKey, Binding) ->
    IO (CheckedEnv, [Outcome], [(Outcome, Maybe String)], [(Outcome, Maybe String)], [OhsBinding])
checkBinding mode checkLin checkLog explain keepOhs requireEquation (env, outs, mutations, linMuts, ohsRev) (gKey, Binding name tyRes exprRes transparent) =
    case tyRes of
        Left err -> do
            when (mode /= Mutate) (putStrLn ("SKIP " ++ name ++ ": " ++ err))
            let ohsRev' = if keepOhs then mkOhs OhsSkipped Nothing Nothing err : ohsRev else ohsRev
            pure (env, Skipped : outs, skippedMutation, skippedLinMut, ohsRev')
        Right ty -> case exprRes of
            Left err -> case extendAssumedInEnv env name ty err of
                CheckScopeError scopeErr -> putStrLn ("FAIL " ++ scopeErr) >> exitFailure
                -- See Note [Assumed rows whose types do not kind-check] in "DHCoreHost.CheckedEnv".
                CheckFailed env' msg -> do
                    when (mode /= Mutate) (putStrLn ("FAIL " ++ msg))
                    let ohsRev' = if keepOhs then mkOhs OhsAssumed (Just ty) Nothing msg : ohsRev else ohsRev
                    pure (env', Failed : outs, skippedMutation, skippedLinMut, ohsRev')
                CheckPassed env' _ _ -> do
                    when (mode /= Mutate) (putStrLn ("SKIP " ++ name ++ " (assumed :: " ++ prettyTy ty ++ "): " ++ err))
                    let ohsRev' = if keepOhs then mkOhs OhsAssumed (Just ty) Nothing err : ohsRev else ohsRev
                    pure (env', Skipped : outs, skippedMutation, skippedLinMut, ohsRev')
            Right expr -> do
                let mutRes =
                        if mode == Both || mode == Mutate
                            then Just (checkMutation ty expr)
                            else Nothing
                    linMutRes =
                        if checkLin && (mode == Both || mode == Mutate)
                            then Just (checkLinearMutation ty expr)
                            else Nothing
                case mode of
                    Mutate ->
                        let next env' =
                                let m = maybe (Skipped, Nothing) id mutRes
                                    lm = maybe (Skipped, Nothing) id linMutRes
                                 in fst m `seq` fst lm `seq` pure (env', Skipped : outs, m : mutations, maybe linMuts (: linMuts) linMutRes, ohsRev)
                         in case extendAssumedRowInEnv env name status ty "" of
                                CheckScopeError scopeErr -> putStrLn ("FAIL " ++ scopeErr) >> exitFailure
                                CheckFailed env' _ -> next env'
                                CheckPassed env' _ _ -> next env'
                    _ -> case checkAndExtendEnv env name status ty expr of
                        CheckScopeError scopeErr -> putStrLn ("FAIL " ++ scopeErr) >> exitFailure
                        CheckFailed env' msg -> do
                            putStrLn ("FAIL " ++ msg)
                            let muts' = maybe mutations (\m -> forceMut m `seq` m : mutations) mutRes
                                linMuts' = maybe linMuts (\m -> forceMut m `seq` m : linMuts) linMutRes
                                ohsRev' = if keepOhs then mkOhs OhsAssumed (Just ty) Nothing msg : ohsRev else ohsRev
                            muts' `seq` linMuts' `seq` pure (env', Failed : outs, muts', linMuts', ohsRev')
                        CheckPassed env' mRoots mVal ->
                            if checkLin && not (checkLinearInCheckedEnv env expr ty)
                                then do
                                    let msg = name ++ ": linear usage check failed"
                                    putStrLn ("FAIL " ++ msg)
                                    let muts' = maybe mutations (\m -> forceMut m `seq` m : mutations) mutRes
                                        linMuts' = maybe linMuts (\m -> forceMut m `seq` m : linMuts) linMutRes
                                        ohsRev' = if keepOhs then mkOhs OhsAssumed (Just ty) Nothing msg : ohsRev else ohsRev
                                    muts' `seq` linMuts' `seq` pure (env', Failed : outs, muts', linMuts', ohsRev')
                                else do
                                    when (requireEquation && not (transparent && maybe False Set.null mRoots && fmap fst mutRes == Just Passed)) $ do
                                        putStrLn ("requested native equation lacks an unconditional check or rejected mutation: " ++ name)
                                        exitFailure
                                    let assumpSuffix = case mRoots of
                                            Just roots | not (Set.null roots) -> " [assumes: " ++ formatAssumptions roots ++ "]"
                                            _ -> ""
                                        linSuffix = if checkLin then " [linear]" else ""
                                        logSuffix = case (checkLog, checkLogicalInCheckedEnv env expr) of
                                            (True, Just rule) -> " [logical " ++ rule ++ "]"
                                            _ -> ""
                                    putStrLn ("OK   " ++ name ++ " :: " ++ prettyTy ty ++ linSuffix ++ logSuffix ++ assumpSuffix)
                                    case mVal of
                                        Just valStr -> putStrLn ("     " ++ name ++ " = " ++ valStr)
                                        Nothing -> pure ()
                                    when explain $ case mRoots of
                                        Just roots -> roots `seq` putStrLn ("LOCAL ASSUMPTIONS " ++ name ++ ": " ++ formatAssumptions roots)
                                        Nothing -> pure ()
                                    let muts' = maybe mutations (\m -> forceMut m `seq` m : mutations) mutRes
                                        linMuts' = maybe linMuts (\m -> forceMut m `seq` m : linMuts) linMutRes
                                        ohsRev' = if keepOhs then mkOhs status (Just ty) (Just expr) "" : ohsRev else ohsRev
                                    muts' `seq` linMuts' `seq` pure (env', Passed : outs, muts', linMuts', ohsRev')
  where
    -- See Note [Transparent source-table rows] in "DHCore.DepImport".
    status = if transparent then OhsTransparent else OhsVerified
    mkOhs st mTy mBody reason = OhsBinding name gKey st mTy mBody reason zeroFingerprint Nothing
    forceMut (o, ms) = o `seq` maybe () (foldr seq ()) ms
    skippedMutation = if mode == Both || mode == Mutate then (Skipped, Nothing) : mutations else mutations
    skippedLinMut = if checkLin && (mode == Both || mode == Mutate) then (Skipped, Nothing) : linMuts else linMuts
    checkMutation ty original = case mutate original of
        Just changed -> case inferInCheckedEnv env changed of
            Just a | a == ty -> (Failed, Just ("MISS " ++ name ++ ": the kernel accepts the changed binding"))
            _ -> (Passed, Just ("OK   " ++ name ++ ": the kernel rejects the changed binding"))
        Nothing -> (Skipped, Nothing)
    checkLinearMutation ty original = case mutateLinear original of
        Just changed ->
            if checkLinearInCheckedEnv env changed ty
                then (Failed, Just ("MISS " ++ name ++ ": linear usage checker accepts duplicated linear binder"))
                else
                    let tyNote = case inferInCheckedEnv env changed of
                            Just a | a == ty -> " (HasType preserved)"
                            _ -> ""
                     in (Passed, Just ("OK   " ++ name ++ ": linear usage checker rejects duplicated linear binder" ++ tyNote))
        Nothing -> (Skipped, Nothing)

main :: IO ()
main = do
    (opts, posArgs) <- parseFlags <$> getArgs
    (libdir, out, opt, file, mode) <- case posArgs of
        [l, d, o, f] -> pure (l, d, read o, f, Plain)
        [l, d, o, f, "mutate"] -> pure (l, d, read o, f, Mutate)
        [l, d, o, f, "both"] -> pure (l, d, read o, f, Both)
        [l, d, o, f, "omit"] -> pure (l, d, read o, f, Omit)
        _ -> putStrLn "usage: dhcore-import-dep [--dep UPSTREAM.ohs ...] [--installed-proof-dir DIR] [--no-eval] [--check-linear] [--check-logical] [--show-assumptions] [--emit-ohs OUT.ohs] [--publish-native-equation NAME ... | --check-local-projection NAME] [-I DIR ...] [-i DIR ...] [-package-db PATH ...] [-package PKG ...] LIBDIR OUTDIR OPTLEVEL FILE [mutate|both|omit]" >> exitFailure
    let requests = moRequestedEquations opts
        local = moLocalProjection opts
    when (local && (length requests /= 1 || mode /= Both || moEval opts || isJust (moEmitOhs opts) || isJust (moEmitRegistryRefs opts))) $ do
        putStrLn "--check-local-projection requires a single request, --no-eval, both mode and no publication"
        exitFailure
    unless (local || null requests || (mode == Both && not (moEval opts) && isJust (moEmitOhs opts))) $ do
        putStrLn "--publish-native-equation requires --no-eval, --emit-ohs, and both mode"
        exitFailure
    depMods <-
        discoverOhsUpstreamRoots (moIncDirs opts) (moDeps opts)
            >>= either (\err -> putStrLn ("failed to resolve upstream .ohs dependencies: " ++ err) >> exitFailure) pure
    let linkProofs [] = pure Nothing
        linkProofs deps = do
            regRefs <-
                loadRegistryRefs (moRegistryRefs opts) (moRegistryRefDirs opts) deps
                    >>= either (\err -> putStrLn ("failed to load canonical registry references: " ++ err) >> exitFailure) pure
            either (\err -> putStrLn ("failed to link upstream .ohs files: " ++ err) >> exitFailure) (pure . Just) (linkUpstreamOhsWithRefs regRefs deps)
        requireCompile result = either (\errs -> mapM_ putStrLn errs >> exitFailure) pure result
        ghcOpts = GhcCompileOpts (moPkgDbs opts) (moPkgs opts)
    explicitUp <- linkProofs depMods
    (cc, installed) <- case (requests, moInstalledProofs opts) of
        ([], Nothing) -> do
            result <- compileWithDepsWithOpts ghcOpts depMods (moIncDirs opts) libdir out opt file
            compiled <- requireCompile result
            pure (compiled, [])
        ([], Just dir) ->
            compileWithInstalledTerms dir ghcOpts depMods (moIncDirs opts) libdir out opt file >>= requireCompile
        (_, proofDir) ->
            compileWithRequestedEquations requests proofDir ghcOpts depMods (moIncDirs opts) libdir out opt file >>= requireCompile
    requested <- case ccRequestedEquationGroups cc of
        Left err -> putStrLn err >> exitFailure
        Right groups -> pure groups
    linkedUp <- if null installed then pure explicitUp else linkProofs (depMods ++ map itpArtifact installed)
    when (moExplain opts) $ putStrLn ("GHC Safe Haskell mode: " ++ ccSafeMode cc)
    let width = targetIntWidth (ccPlatform cc)
    either (\err -> putStrLn ("failed to match .ohs target: " ++ err) >> exitFailure) pure $
        checkUpstreamTarget (ccModuleName cc) width linkedUp
    let binds = if mode == Omit then map (omitBind []) (ccBinds cc) else ccBinds cc
        termSlots = Map.unions (map itpSlots installed)
        equationIds = Map.unions (map itpEquationIds installed)
        explicitDeclKeys = maybe Set.empty (Set.fromList . IntMap.elems . luDeclKeys) explicitUp
        keepOhs = local || isJust (moEmitOhs opts)
        importRequested = if local then importBindsForLocalProjection else importBindsForCheckWithEquations
        upstream =
            (maybe emptyUpstreamEnv toUpstreamEnv linkedUp)
                { ueExplicitDeclKeys = explicitDeclKeys
                , ueInstalledTermSlots = termSlots
                , ueInstalledEquationIds = equationIds
                }
        requestedKeys =
            Set.fromList $
                concat
                    [ map (GKBinding (ccModuleName cc)) names
                        ++ [GKGroup (ccModuleName cc) names | length names > 1]
                    | group <- Set.toList requested
                    , let names = sort (map getOccString (Set.toList group))
                    ]
        imported
            | local || not (Set.null requested) =
                importRequested requested (Just (ccModuleName cc)) (ccPlatform cc) (ccFamilies cc) (ccExtEnv cc) upstream binds
            | Just _ <- linkedUp =
                importBindsForCheckWithUpstreamNamed (Just (ccModuleName cc)) (ccPlatform cc) (ccFamilies cc) (ccExtEnv cc) upstream binds
            | moEval opts =
                importBindsForFamiliesNamed (Just (ccModuleName cc)) (ccPlatform cc) (ccFamilies cc) (ccExtEnv cc) binds
            | otherwise =
                importBindsForCheckNamed (Just (ccModuleName cc)) (ccPlatform cc) (ccFamilies cc) (ccExtEnv cc) binds
    res <- case imported of
        Left err -> putStrLn ("importer failed: " ++ err) >> exitFailure
        Right result -> pure result
    when (moExplain opts) $
        mapM_ (putStrLn . ("NATIVE FAMILY NORMALIZATION " ++)) (Set.toAscList (cirFamilyNormalizations res))
    let sig = cirSig res
        rows = cirBindings res
        trackAssump = mode /= Mutate
    -- The signature extends the linked upstream signature, and the rows
    -- refer to the upstream rows first.
    let initEnv = case linkedUp of
            Nothing -> initCheckedEnv (moEval opts) (moEval opts) trackAssump sig
            Just lu -> verifyUpstreamModules (moEval opts) (moEval opts) trackAssump sig (luModules lu)
    env0 <- case initEnv of
        Left err -> putStrLn ("importer bug: " ++ err) >> exitFailure
        Right e -> putStrLn ("signature: " ++ show (length sig) ++ " datatypes, well formed") >> pure e
    let checkRow _ (Left err) = putStrLn ("importer failed during replay: " ++ err) >> exitFailure
        checkRow st (Right row) = checkBinding mode (moCheckLinear opts) (moCheckLogical opts) (moExplain opts) keepOhs (fst row `Set.member` requestedKeys) st row
    (_, plain, mutations, linMuts, ohsRev) <- foldM checkRow (env0, [], [], [], []) rows
    when (mode /= Mutate) (report mode plain)
    when (mode == Both || mode == Mutate) $ do
        let results = reverse mutations
        mapM_ (maybe (pure ()) putStrLn . snd) results
        report Mutate (map fst results)
        when (moCheckLinear opts) $ do
            let lresults = reverse linMuts
            mapM_ (maybe (pure ()) putStrLn . snd) lresults
            reportLinearMut (map fst lresults)
    case moEmitOhs opts of
        Nothing | not local -> pure ()
        output -> do
            checkedOhs <-
                case packOhsModuleAtWidthWithRegistered (Just width) (ccModuleName cc) (fromIntegral opt) (ccSafeMode cc) (mode /= Mutate) linkedUp sig (cirDeclKeys res) (cirRegisteredDecls res) (reverse ohsRev) of
                    Left err -> putStrLn ("failed to pack .ohs: " ++ err) >> exitFailure
                    Right m -> pure m
            let published =
                    Map.fromList
                        [ (ohbKey b, fingerprint)
                        | b <- ohsBindings checkedOhs
                        , ohbKey b `Set.member` requestedKeys
                        , Just fingerprint <- [ohbEqAbiHash b]
                        ]
                missing = requestedKeys `Set.difference` Map.keysSet published
            unless (Set.null missing) $ do
                putStrLn ("missing requested checked native equations: " ++ show (Set.toAscList missing))
                exitFailure
            forM_ output $ \outPath -> writeOhsFile outPath checkedOhs
            forM_ (moEmitRegistryRefs opts) $ \refDir -> do
                let emittedRegs = [(dk, reg) | DeclRegistered dk reg _ <- ohsDecls checkedOhs]
                createDirectoryIfMissing True refDir
                forM_ emittedRegs $ \(dk, reg) ->
                    case registryRefFileName dk of
                        Nothing -> putStrLn ("cannot name registry reference for " ++ show dk) >> exitFailure
                        Just rel -> writeFile (refDir ++ "/" ++ rel) (show reg ++ "\n")
            let prefix = if local then "CHECKED LOCAL PROJECTION " else "CHECKED NATIVE EQUATION "
            mapM_ (\(key, fingerprint) -> putStrLn (prefix ++ equationName key ++ " " ++ show fingerprint)) (Map.toAscList published)
            forM_ output $ \outPath -> putStrLn ("WROTE checked .ohs -> " ++ outPath)
  where
    equationName (GKGroup _ ns) = intercalate "+" ns
    equationName (GKBinding _ n) = n

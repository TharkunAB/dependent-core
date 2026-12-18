{-# LANGUAGE BangPatterns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Development driver for the dependent Core importer.
A preview reports provisional dependencies. It does not check the target
or verify upstream rows. A watch checks the target before its first prompt.
Only SUMMARY completes a report. Discard partial rows on ERROR or EOF.
-}
module Main (main) where

import Control.Exception (SomeAsyncException, SomeException, displayException, fromException, tryJust)
import Control.Monad (foldM, forM_, when)
import DHCore.Dep.Syntax (Expr, Ty)
import DHCore.DepImport (Binding (..), CheckImportResult (..), UpstreamEnv (..), importBindsForCheckNamed, importBindsForCheckWithUpstreamNamed, targetIntWidth)
import DHCoreHost.CheckedEnv (Assumption, formatAssumptions, localAssumptions)
import DHCoreHost.GhcExport (CompiledCore (..), GhcCompileOpts (..), compileWithDepsWithOpts, compileWithInstalledTerms, toUpstreamEnv)
import DHCoreHost.Incremental (Cache, checkIncrementalNamed)
import DHCoreHost.InstalledTerms (InstalledTermProof (..))
import DHCoreHost.Link (LinkedModule (..), LinkedUpstream (..), checkUpstreamTarget, discoverOhsUpstreamRoots, linkUpstreamOhs)
import DHCoreHost.OHS (OhsBinding (..), OhsStatus (..))
import qualified Data.IntMap.Strict as IntMap
import Data.List (intercalate, isPrefixOf, isSuffixOf)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import GHC.Utils.TmpFs (withTempDirectory)
import System.Directory (copyFile, createDirectoryIfMissing, doesDirectoryExist, listDirectory)
import System.Environment (getArgs)
import System.Exit (die, exitFailure)
import System.FilePath ((</>))
import System.IO (BufferMode (LineBuffering), hFlush, hSetBuffering, isEOF, stdin, stdout)
import Text.Read (readMaybe)

-- | Static inputs for one process. A watch reopens all inputs at each request.
data Options = Options
    { includes :: [FilePath]
    , dependencies :: [FilePath]
    , installedDir :: Maybe FilePath
    , packages :: GhcCompileOpts
    , libdir :: FilePath
    , outdir :: FilePath
    , level :: Int
    , source :: FilePath
    }

-- | Keep the search order and the package order from the command line.
parseOptions :: [String] -> IO Options
parseOptions = go [] [] Nothing [] []
  where
    go inc deps installed dbs pkgs args = case args of
        "-I" : dir : rest -> go (dir : inc) deps installed dbs pkgs rest
        "--dep" : path : rest -> go inc (path : deps) installed dbs pkgs rest
        "--installed-proof-dir" : dir : rest -> go inc deps (Just dir) dbs pkgs rest
        "-package-db" : db : rest -> go inc deps installed (db : dbs) pkgs rest
        "-package" : pkg : rest -> go inc deps installed dbs (pkg : pkgs) rest
        [lib, out, opt, file]
            | not ("-" `isPrefixOf` lib)
            , Just n <- readMaybe opt
            , n >= 0 && n <= 2 ->
                pure (Options (reverse inc) (reverse deps) installed (GhcCompileOpts (reverse dbs) (reverse pkgs)) lib out n file)
        _ -> usage

-- | Print the development interface. It has no publication mode.
usage :: IO a
usage = die "usage: dhcore-dev-import (preview|watch) [--dep PATH | -I DIR | --installed-proof-dir DIR | -package-db DIR | -package PKG]* LIBDIR OUTDIR LEVEL FILE"

{- | The installed-term loader validates existing files and writes missing
files. Give it a private copy so that development never publishes proofs.
-}
withPrivateProofs :: FilePath -> FilePath -> (FilePath -> IO a) -> IO a
withPrivateProofs out dir action =
    withTempDirectory out ".dev-installed" $ \tmp -> do
        exists <- doesDirectoryExist dir
        when exists $ do
            names <- listDirectory dir
            forM_ names $ \name ->
                when ("$InstalledTerm." `isPrefixOf` name && (".ohs" `isSuffixOf` name || ".ohs.pin" `isSuffixOf` name)) $
                    copyFile (dir </> name) (tmp </> name)
        action tmp

{- | Repeat production discovery and compilation in a fresh GHC session.
Keep GHC objects out of the watch state.
-}
loadTarget :: Options -> IO (String, Maybe LinkedUpstream, CheckImportResult)
loadTarget opts = do
    let inc = includes opts
        lib = libdir opts
        out = outdir opts
        opt = level opts
        file = source opts
        link [] = pure Nothing
        link mods = either fail (pure . Just) (linkUpstreamOhs mods)
        requireCompile res = either (fail . unlines) pure res
    createDirectoryIfMissing True out
    deps <- discoverOhsUpstreamRoots inc (dependencies opts) >>= either fail pure
    explicit <- link deps
    (cc, installed) <- case installedDir opts of
        Nothing -> do
            core <- compileWithDepsWithOpts (packages opts) deps inc lib out opt file >>= requireCompile
            pure (core, [])
        Just dir -> withPrivateProofs out dir $ \tmp ->
            compileWithInstalledTerms tmp (packages opts) deps inc lib out opt file >>= requireCompile
    linked <- if null installed then pure explicit else link (deps ++ map itpArtifact installed)
    let name = ccModuleName cc
        platform = ccPlatform cc
        families = ccFamilies cc
        ext = ccExtEnv cc
        upstream lu =
            (toUpstreamEnv lu)
                { ueExplicitDeclKeys = maybe Set.empty (Set.fromList . IntMap.elems . luDeclKeys) explicit
                , ueInstalledTermSlots = Map.unions (map itpSlots installed)
                , ueInstalledEquationIds = Map.unions (map itpEquationIds installed)
                }
    either fail pure (checkUpstreamTarget name (targetIntWidth platform) linked)
    result <- either fail pure $ case linked of
        Nothing -> importBindsForCheckNamed (Just name) platform families ext (ccBinds cc)
        Just lu -> importBindsForCheckWithUpstreamNamed (Just name) platform families ext (upstream lu) (ccBinds cc)
    pure (name, linked, result)

-- | Current depth, presence of any assumptions, and roots in de Bruijn order.
data Slots = Slots !Int !Bool ![Set.Set Assumption]

{- Note [Preview assumption slots]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Mirror the successful layout in DHCoreHost.CheckedEnv. A row without a
type takes no slot. An assumed row takes one slot. It adds itself to the
roots of its type. A translated row carries the roots of its type and
body. Its equation, if present, carries the same roots as its value.
The names use one-based levels. The list starts at index zero with the
most recent slot. None of these operations validates a typing judgment.
-}

-- | Add one typed row. See Note [Preview assumption slots].
extend :: Slots -> String -> Ty -> Maybe Expr -> Bool -> (Slots, Set.Set Assumption)
extend (Slots depth hasRoots past) name ty body transparent =
    let inherited = if hasRoots then localAssumptions ty body past else Set.empty
        !roots = case body of
            Nothing -> Set.insert (name, depth + 1) inherited
            Just _ -> inherited
        !next =
            if transparent
                then Slots (depth + 2) hasRoots (roots : roots : past)
                else Slots (depth + 1) (hasRoots || not (Set.null roots)) (roots : past)
     in (next, roots)

-- | Use the linked order and the same qualified names as verifyLinkedModule.
upstreamSlots :: Maybe LinkedUpstream -> IO Slots
upstreamSlots linked = foldM addModule (Slots 0 False []) (maybe [] luModules linked)
  where
    addModule slots lm = foldM (add (lmName lm)) slots (lmBindings lm)
    add owner slots row =
        let name = owner ++ "." ++ ohbName row
         in case (ohbStatus row, ohbType row, ohbBody row) of
                (OhsSkipped, _, _) -> pure slots
                (OhsAssumed, Just ty, _) -> pure $! fst (extend slots name ty Nothing False)
                (status, Just ty, Just expr) -> pure $! fst (extend slots name ty (Just expr) (status == OhsTransparent))
                _ -> fail ("missing upstream type or body for " ++ name)

-- | Print unchecked rows without creating or replacing a checked prefix.
preview :: String -> Maybe LinkedUpstream -> CheckImportResult -> IO ()
preview name linked result = do
    slots <- upstreamSlots linked
    (_, t, a, o) <- foldM row (slots, 0 :: Int, 0 :: Int, 0 :: Int) (cirBindings result)
    putStrLn $ intercalate "\t" ["SUMMARY", "translated=" ++ show t, "assumed=" ++ show a, "outside=" ++ show o, "mode=preview", "module=" ++ name]
  where
    row _ (Left err) = fail err
    row (slots, !t, !a, !o) (Right (_, Binding label ty body transparent)) = do
        let emit status roots = putStrLn $ intercalate "\t" ["DEV", status, label, formatAssumptions roots, "unchecked"]
        case ty of
            Left _ -> do
                emit "outside" Set.empty
                pure (slots, t, a, o + 1)
            Right typ -> case body of
                Left _ -> do
                    let (next, roots) = extend slots label typ Nothing False
                    emit "assumed" roots
                    pure (next, t, a + 1, o)
                Right expr -> do
                    let (next, roots) = extend slots label typ (Just expr) transparent
                    emit "translated" roots
                    pure (next, t + 1, a, o)

{- | Recover from a bad edit. Let cancellation and other asynchronous
exceptions terminate the process.
-}
attempt :: IO a -> IO (Either SomeException a)
attempt = tryJust synchronous
  where
    synchronous e = case fromException e :: Maybe SomeAsyncException of
        Just _ -> Nothing
        Nothing -> Just e

-- | Terminate any partial report with one diagnostic line.
reportError :: SomeException -> IO ()
reportError e = putStrLn ("ERROR\t" ++ map flatten (displayException e))
  where
    flatten c | c `elem` "\n\r\t" = ' '
    flatten c = c

{- | Check once, then read one command after each READY line.
Only a successful check clears an error. A preview cannot do this.
-}
watch :: Options -> IO ()
watch opts = run Nothing False "check"
  where
    run cache !failed command = do
        response <- attempt (dispatch cache command)
        (good, bad) <- case response of
            Left e -> reportError e >> pure (cache, True)
            Right next -> pure (next, failed && command /= "check")
        putStrLn "READY"
        hFlush stdout
        done <- isEOF
        next <- if done then pure "quit" else getLine
        if next == "quit" then when bad exitFailure else run good bad next
    dispatch :: Maybe Cache -> String -> IO (Maybe Cache)
    dispatch cache "check" = do
        (name, linked, result) <- loadTarget opts
        Just <$> checkIncrementalNamed name cache linked result
    dispatch cache "preview" = do
        (name, linked, result) <- loadTarget opts
        preview name linked result
        pure cache
    dispatch _ _ = fail "expected check, preview or quit"

main :: IO ()
main = do
    hSetBuffering stdin LineBuffering
    hSetBuffering stdout LineBuffering
    args <- getArgs
    case args of
        "preview" : rest -> do
            opts <- parseOptions rest
            result <- attempt $ do
                (name, linked, target) <- loadTarget opts
                preview name linked target
            either (\e -> reportError e >> exitFailure) pure result
        "watch" : rest -> parseOptions rest >>= watch
        _ -> usage

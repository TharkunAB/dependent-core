{-# LANGUAGE LambdaCase #-}

-- | Issue opaque proofs for selected installed Core definitions.
module DHCoreHost.InstalledTerms (
    InstalledTermProof (..),
    installedTermProofs,
    writeInstalledTermProofs,
) where

import Control.Exception (bracket_)
import Control.Monad (foldM, guard, unless)
import DHCore.DepImport (
    Binding (..),
    CheckImportResult (..),
    ExtEnv (..),
    emptyExtEnv,
    exprGlobalIds,
    importBindsForCheckNamed,
    splitRecBinds,
    targetIntWidth,
 )
import DHCore.DepImport.Family (emptyFamilyEnv)
import DHCoreHost.CheckedEnv (CheckOutcome (..), checkAndExtendEnv, initCheckedEnv)
import DHCoreHost.Link (packOhsModuleAtWidth)
import DHCoreHost.OHS (
    GlobalKey (GKBinding),
    OhsBinding (..),
    OhsModule (..),
    OhsStatus (OhsVerified),
    encodeOhs,
    zeroFingerprint,
 )
import qualified Data.ByteString.Lazy as LBS
import Data.Foldable (toList)
import Data.IORef (newIORef)
import qualified Data.Map.Strict as Map
import Data.Maybe (catMaybes, isNothing, mapMaybe)
import qualified Data.Set as Set
import qualified GHC.Core as Core
import GHC.Core.TyCo.Compare (eqType)
import GHC.Core.Utils (exprType)
import GHC.Data.FastString (fsLit, zEncodeFS, zString)
import GHC.Data.Maybe (MaybeErr (Succeeded))
import GHC.Driver.DynFlags (targetPlatform)
import GHC.Driver.Env (HscEnv (hsc_dflags), hsc_all_home_unit_ids, lookupIfaceByModuleHsc)
import GHC.Fingerprint (Fingerprint, getFileHash)
import GHC.Iface.Load (findAndReadIface)
import GHC.Iface.Syntax (
    IfaceBindingX (IfaceRec),
    IfaceMaybeRhs (IfRhs, IfUseUnfoldingRhs),
    IfaceTopBndrInfo (IfGblTopBndr),
 )
import GHC.IfaceToCore (tcTopIfaceBindings)
import GHC.Tc.Utils.Monad (initIfaceLcl, initIfaceLoad, withIfaceTrackLogical)
import GHC.Types.Id (
    Id,
    idDetails,
    idName,
    idType,
    isImplicitId,
    isWithheldBodyId,
    realIdUnfolding,
    sourceTableId_maybe,
    uninterpTableId_maybe,
 )
import GHC.Types.Id.Info (IdDetails (SourceTableId, VanillaId))
import GHC.Types.Name (Name, getOccString, nameModule_maybe)
import GHC.Types.SourceFile (HscSource (HsSrcFile))
import GHC.Types.TypeEnv (emptyTypeEnv)
import GHC.Types.Var (setIdDetails)
import GHC.Unit.Finder (InstalledFindResult (InstalledFound), findExactModule, runFinderM)
import GHC.Unit.Module (Module, getModuleInstantiation, moduleName, moduleNameString, moduleStableString, moduleUnit)
import GHC.Unit.Module.Deps (Usage (UsagePackageModule, usg_mod, usg_mod_hash))
import GHC.Unit.Module.Location (ml_hi_file)
import GHC.Unit.Module.ModIface (
    IfaceSimplifiedCore (mi_sc_extra_decls),
    ModIface,
    mi_has_logical_constructs,
    mi_hsc_src,
    mi_iface_hash,
    mi_mod_hash,
    mi_module,
    mi_semantic_module,
    mi_simplified_core,
    mi_usages,
 )
import GHC.Unit.Types (GenUnit (RealUnit), IsBootInterface (NotBoot), moduleUnitId)
import GHC.Utils.Outputable (text)
import System.Directory (createDirectory, createDirectoryIfMissing, doesFileExist, removeDirectoryRecursive, renameFile)
import System.FilePath ((</>))

{- Note [Installed term proofs]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Consider only exact global value references in the compiled Core RHSs.
Try an installed payload when the normal Ids supply no unfolding. Require
an exact package usage and a single loaded unit for the module name. Read
only that interface. The package interface table discards the saved Core.
Compare the loaded interface identity and hash with the file GHC finds.

Hydrate the actual saved group. Use the importer's dependency analysis
to select a self-recursive singleton. Require its exact compiler type
and check it without other saved definitions. Keep the resulting row
opaque. Do not copy the body into IdInfo or source table caches.

An ordinary source-table owner can also have a saved term body. Clear the
table details on its binder only in this independent check. Keep its Name,
type, RHS and recursive references. That check uses an empty external
environment and requires an opaque result without family normalizations.
The client keeps the original Id and any available source equations.

The issuer maps the exact GHC Name to an opaque upstream value slot.
Use that map only in ordinary term translation. The stored proof's module
and binding names are outside the native source namespace. Even if a
later compiler session synthesizes a source table for the native Id,
explicit --dep and bundled proofs cannot match that Id. Bundling keeps
the original key and qualifies the binding name.

The issuer associates the proof with the exact installed body. It refuses
an existing proof file with different bytes. The general reader checks
an opaque provider's type ABI and proof. It can accept a different body
with the same value ABI when a caller supplies that body as an upstream
artifact. Keep the issuer's proof files pinned during independent replay.
-}

-- | A stored proof and the native references authenticated at issue time.
data InstalledTermProof = InstalledTermProof
    { itpArtifact :: !OhsModule
    , itpPin :: !String
    , itpSlots :: !(Map.Map Name GlobalKey)
    }

-- | Form a path-safe artifact module label disjoint from native modules.
installedProofModule :: Module -> String
installedProofModule owner = "$InstalledTerm." ++ zString (zEncodeFS (fsLit (moduleStableString owner)))

-- | Form a proof binding name disjoint from native occurrences.
installedProofName :: String -> String
installedProofName name = "$InstalledTerm." ++ name

-- | Return checked installed proofs for directly referenced missing terms.
installedTermProofs :: HscEnv -> ModIface -> [String] -> Int -> ExtEnv -> [Core.CoreBind] -> IO [InstalledTermProof]
installedTermProofs env client explicitModules opt ext binds =
    catMaybes <$> mapM recover (Map.toList requests)
  where
    referenced = concatMap (exprGlobalIds . snd) (Core.flattenBinds binds)
    knownModules =
        Map.fromListWith
            Set.union
            [ (moduleNameString (moduleName m), Set.singleton m)
            | m <- mi_module client : mapMaybe nameModule_maybe (Map.keys (extIds ext) ++ map idName referenced)
            ]
    requests =
        Map.fromListWith
            Map.union
            [ (m, Map.singleton (idName v) v)
            | v <- referenced
            , eligible v
            , maybe True (\known -> eligible known && idType known `eqType` idType v) (Map.lookup (idName v) (extIds ext))
            , Just m <- [nameModule_maybe (idName v)]
            , RealUnit _ <- [moduleUnit m]
            , moduleUnitId m `Set.notMember` hsc_all_home_unit_ids env
            , let label = moduleNameString (moduleName m)
            , label `notElem` explicitModules
            , installedProofModule m `notElem` explicitModules
            , Map.lookup label knownModules == Just (Set.singleton m)
            ]
    recover (owner, wanted) = do
        let usages = [abi | UsagePackageModule{usg_mod = m, usg_mod_hash = abi} <- maybe [] id (mi_usages client), m == owner]
        loaded <- lookupIfaceByModuleHsc env owner
        case loaded of
            Just iface | usages == [mi_mod_hash iface] -> do
                raw <- readInstalled env owner iface
                case raw of
                    Just (saved, digest) -> do
                        cores <- recoverGroups env owner saved wanted
                        let label = installedProofModule owner
                            check = checkedProof env label opt
                            independent = filter (maybe False (const True) . check . pure) cores
                            pin = unwords [moduleStableString owner, show (mi_mod_hash iface), show digest]
                            slots =
                                Map.fromList
                                    [ (idName v, GKBinding label (installedProofName (getOccString v)))
                                    | (v, _) <- Core.flattenBinds independent
                                    ]
                        pure (fmap (\proof -> InstalledTermProof proof pin slots) (check independent))
                    Nothing -> pure Nothing
            _ -> pure Nothing

-- | Require an ordinary value with no usable unfolding.
eligible :: Id -> Bool
eligible v =
    not (isImplicitId v || isWithheldBodyId v)
        && supportedTable
        && isNothing (uninterpTableId_maybe v)
        && isNothing (Core.maybeUnfoldingTemplate (realIdUnfolding v))
  where
    supportedTable = case sourceTableId_maybe v of
        Nothing -> True
        Just _ -> case idDetails v of
            SourceTableId{} -> True
            _ -> False

-- | Read the exact installed interface and fingerprint its body-bearing file.
readInstalled :: HscEnv -> Module -> ModIface -> IO (Maybe (ModIface, Fingerprint))
readInstalled env owner loaded = do
    let (installed, _) = getModuleInstantiation owner
    runFinderM (findExactModule env installed NotBoot) >>= \case
        InstalledFound loc -> do
            let path = ml_hi_file loc
            before <- getFileHash path
            result <- findAndReadIface env (text "installed term proof") installed owner NotBoot
            after <- getFileHash path
            pure $ case result of
                Succeeded (saved, selected)
                    | ml_hi_file selected == path
                    , before == after
                    , mi_module loaded == owner
                    , mi_module saved == owner
                    , mi_semantic_module saved == owner
                    , mi_hsc_src saved == HsSrcFile
                    , mi_mod_hash saved == mi_mod_hash loaded
                    , mi_iface_hash saved == mi_iface_hash loaded ->
                        Just (saved, before)
                _ -> Nothing
        _ -> pure Nothing

-- | Recover only a genuine self-recursive singleton from a stored group.
recoverGroups :: HscEnv -> Module -> ModIface -> Map.Map Name Id -> IO [Core.CoreBind]
recoverGroups env owner saved wanted = fmap concat $ mapM hydrate groups
  where
    groups =
        [ group
        | core <- maybe [] pure (mi_simplified_core saved)
        , group@(IfaceRec pairs) <- mi_sc_extra_decls core
        , any (\case IfGblTopBndr n -> Map.member n wanted; _ -> False) (toList group)
        , all (\case (_, IfRhs _) -> True; (_, IfUseUnfoldingRhs) -> False) pairs
        ]
    hydrate raw = do
        types <- newIORef emptyTypeEnv
        decoded <-
            initIfaceLoad env
                $ initIfaceLcl owner (text "installed term proof") NotBoot
                $ withIfaceTrackLogical (mi_has_logical_constructs saved)
                $ tcTopIfaceBindings types [raw]
        pure
            [ Core.Rec [(opaque, rhs)]
            | Core.Rec pairs <- decoded
            , Core.Rec [(v, rhs)] <- splitRecBinds pairs
            , Just requested <- [Map.lookup (idName v) wanted]
            , eligible v
            , nameModule_maybe (idName v) == Just owner
            , idType v `eqType` idType requested
            , exprType rhs `eqType` idType requested
            , Just opaque <- [opaqueStoredBinder v rhs]
            ]

-- | Use an ordinary binder for the isolated proof of a saved table owner.
-- See Note [Installed term proofs].
opaqueStoredBinder :: Id -> Core.CoreExpr -> Maybe Id
opaqueStoredBinder v rhs
    | isNothing (sourceTableId_maybe v) = Just v
    | otherwise = do
        let self = filter ((== idName v) . idName) (exprGlobalIds rhs)
        guard (not (null self) && all ((`eqType` idType v) . idType) self)
        pure (setIdDetails v VanillaId)

-- | Check candidate bodies and pack their opaque upstream rows.
checkedProof :: HscEnv -> String -> Int -> [Core.CoreBind] -> Maybe OhsModule
checkedProof _ _ _ [] = Nothing
checkedProof env label opt binds = do
    let platform = targetPlatform (hsc_dflags env)
        checked result = either (const Nothing) Just result
    result <- checked (importBindsForCheckNamed (Just label) platform emptyFamilyEnv emptyExtEnv binds)
    guard (Set.null (cirFamilyNormalizations result))
    rows <- checked (sequence (cirBindings result))
    scope <- checked (initCheckedEnv True False True (cirSig result))
    (_, rev) <- foldM add (scope, []) rows
    checked
        ( packOhsModuleAtWidth
            (Just (targetIntWidth platform))
            label
            (fromIntegral opt)
            "None"
            True
            Nothing
            (cirSig result)
            (cirDeclKeys result)
            (reverse rev)
        )
  where
    add (scope, rows) (_, b) = do
        guard (not (bindingTransparent b))
        ty <- either (const Nothing) Just (bindingType b)
        body <- either (const Nothing) Just (bindingExpr b)
        case checkAndExtendEnv scope (bindingName b) OhsVerified ty body of
            CheckPassed scope' (Just roots) _
                | Set.null roots ->
                    let name = installedProofName (bindingName b)
                        row = OhsBinding name (GKBinding label name) OhsVerified (Just ty) (Just body) "" zeroFingerprint Nothing
                     in Just (scope', row : rows)
            _ -> Nothing

-- | Retain any existing proof only if its body and input pin still match.
writeInstalledTermProofs :: FilePath -> [InstalledTermProof] -> IO ()
writeInstalledTermProofs _ [] = pure ()
writeInstalledTermProofs out proofs = do
    createDirectoryIfMissing True out
    let lock = out </> ".issuing"
    bracket_ (createDirectory lock) (removeDirectoryRecursive lock) (mapM_ (write lock) proofs)
  where
    write lock InstalledTermProof{itpArtifact = proof, itpPin = pin} = do
        let path = out </> (ohsModuleName proof ++ ".ohs")
            pinPath = path ++ ".pin"
            bytes = encodeOhs proof
        existing <- doesFileExist path
        pinned <- doesFileExist pinPath
        previous <- if existing then LBS.readFile path else pure bytes
        recorded <- if pinned then readFile pinPath else pure (pin ++ "\n")
        unless (previous == bytes && recorded == pin ++ "\n") $
            fail ("stale installed term proof: " ++ path)
        -- Publish complete files. A retry can recreate either missing file.
        unless existing $ do
            let staged = lock </> "proof"
            LBS.writeFile staged bytes
            renameFile staged path
        unless pinned $ do
            let staged = lock </> "pin"
            writeFile staged (pin ++ "\n")
            renameFile staged pinPath

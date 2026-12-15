{-# LANGUAGE LambdaCase #-}

-- | Issue checked proofs for selected installed Core definitions.
module DHCoreHost.InstalledTerms (
    InstalledTermProof (..),
    installedTermProofs,
    writeInstalledTermProofs,
) where

import Control.Exception (bracketOnError, finally)
import Control.Monad (foldM, forM, guard, unless, when)
import DHCore.DepImport (
    Binding (..),
    CheckImportResult (..),
    ExtEnv (..),
    emptyExtEnv,
    exprCoAxiomRules,
    exprGlobalIds,
    importBindsForCheckNamed,
    installedEquationPrefix,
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
    OhsStatus (OhsTransparent, OhsVerified),
    encodeOhs,
    zeroFingerprint,
 )
import qualified Data.ByteString.Lazy as LBS
import Data.Foldable (toList)
import Data.IORef (newIORef)
import qualified Data.IntMap.Strict as IntMap
import Data.List (isPrefixOf, partition, sort)
import qualified Data.Map.Strict as Map
import Data.Maybe (isNothing, mapMaybe, maybeToList)
import qualified Data.Set as Set
import qualified GHC.Core as Core
import GHC.Core.Coercion.Axiom (CoAxiomRule (BranchedAxiom), Role (Nominal), coAxiomBranches, coAxiomName, coAxiomRole, coAxiomTyCon, numBranches)
import GHC.Core.TyCo.Compare (eqType)
import GHC.Core.TyCon (closedFamilyTyConCoAxiom_maybe, tyConName)
import GHC.Core.Utils (exprType)
import GHC.Data.FastString (fsLit, zEncodeFS, zString)
import GHC.Data.Maybe (MaybeErr (Succeeded))
import GHC.Driver.DynFlags (targetPlatform)
import GHC.Driver.Env (HscEnv (hsc_dflags), hsc_all_home_unit_ids, lookupIfaceByModuleHsc)
import GHC.Fingerprint (Fingerprint, fingerprintString, getFileHash)
import GHC.IO.Handle.Lock (LockMode (ExclusiveLock), hLock)
import GHC.Iface.Load (findAndReadIface)
import GHC.Iface.Syntax (
    IfaceAlt (IfaceAlt),
    IfaceBindingX (IfaceNonRec, IfaceRec),
    IfaceExpr (..),
    IfaceInfoItem (HsUnfold),
    IfaceLetBndr (IfLetBndr),
    IfaceMaybeRhs (IfRhs, IfUseUnfoldingRhs),
    IfaceTickish (IfaceBreakpoint),
    IfaceTopBndrInfo (IfGblTopBndr, IfLclTopBndr),
    IfaceUnfolding (IfCoreUnfold, IfDFunUnfold),
 )
import GHC.Iface.Type (IfLclName, IfaceBndr (IfaceIdBndr, IfaceTvBndr), mkIfLclName)
import GHC.IfaceToCore (tcTopIfaceBindings)
import GHC.Tc.Utils.Monad (initIfaceLcl, initIfaceLoad, withIfaceTrackLogical)
import GHC.Types.Basic (SourceTableOrigin (FinalCoreSourceTable, NominalSourceTable))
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
import GHC.Types.Name (Name, getOccName, getOccString, nameModule_maybe)
import GHC.Types.Name.Occurrence (OccName, occNameFS)
import GHC.Types.SourceFile (HscSource (HsSrcFile))
import GHC.Types.TypeEnv (emptyTypeEnv)
import GHC.Types.Var (setIdDetails)
import GHC.Unit.Finder (InstalledFindResult (InstalledFound), findExactModule, runFinderM)
import GHC.Unit.Module (Module, getModuleInstantiation, moduleName, moduleNameString, moduleStableString, moduleUnit)
import GHC.Unit.Module.Deps (Usage (UsageHomeModule, UsageHomeModuleBytecode, UsageHomeModuleInterface, UsageMergedRequirement, UsagePackageModule, usg_entities, usg_iface_hash, usg_mod, usg_mod_hash, usg_mod_name, usg_unit_id))
import GHC.Unit.Module.Location (ml_hi_file)
import GHC.Unit.Module.ModIface (
    IfaceSimplifiedCore (mi_sc_extra_decls),
    ModIface,
    mi_has_logical_constructs,
    mi_hash_fn,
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
import System.Directory (createDirectoryIfMissing, doesFileExist, removeFile, renameFile)
import System.FilePath ((</>))
import System.IO (Handle, IOMode (WriteMode), hClose, hPutStr, openBinaryTempFile, openTempFile, withFile)

{- Note [Installed term proofs]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Consider only exact global value references in the compiled Core RHSs.
Try an installed payload when the normal Ids supply no unfolding. Require
an exact package usage and a single loaded unit for the module name. Read
only that interface. The package interface table discards the saved Core.
Compare the loaded interface identity and hash with the file GHC finds.
See Note [Installed value usages] for a second route to an opaque term.

Hydrate the actual saved group. Use the importer's dependency analysis
to select a self-recursive singleton. Require its exact compiler type
and check it without other saved definitions. Keep the resulting row
opaque. Do not copy the body into IdInfo or source table caches.

An ordinary source-table owner can also have a saved term body. Clear the
table details on its binder only in this independent check. Keep its Name,
type, RHS and recursive references. That check uses an empty external
environment and requires an opaque result without family normalizations.
The client keeps the original Id and any available source equations.

With rewrite rules disabled for the target, an explicit nominal coercion
can also request a separate equation proof. Match it against the exact
closed source table of the live owner from the same compiler invocation.
GHC can certify a table directly from final installed Core. Require a
nominal axiom for that route too.
Attach only those table details to the saved binder. Independently check
its actual body, and leave the reduction of each used native equation to
the client proof. The equation and term artifacts use distinct namespaces.
The equation artifact key identifies one exact native module and binding.
Its pin also identifies the body-bearing file. The native exporter matches
that key only with this invocation's authorization. This holds when an
explicit dependency or a bundle carries the reserved key.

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
    , itpEquationIds :: !(Map.Map GlobalKey Id)
    }

-- | Form a path-safe artifact module prefix disjoint from native modules.
installedProofModulePrefix :: Module -> String
installedProofModulePrefix owner = "$InstalledTerm." ++ zString (zEncodeFS (fsLit (moduleStableString owner)))

-- | Form a path-safe artifact module label scoped to the requested bindings and optimization level.
installedProofModule :: Module -> Int -> [String] -> String
installedProofModule owner opt names =
    installedProofModulePrefix owner
        ++ "."
        ++ show (fingerprintString (unlines (moduleStableString owner : show opt : sort names)))

-- | Form a proof binding name disjoint from native occurrences.
installedProofName :: String -> String
installedProofName name = "$InstalledTerm." ++ name

-- | Return independently checked term and equation proofs for installed bindings.
installedTermProofs :: HscEnv -> ModIface -> [String] -> Int -> Bool -> ExtEnv -> [Core.CoreBind] -> IO [InstalledTermProof]
installedTermProofs env client explicitModules opt rulesDisabled ext binds =
    concat <$> mapM recover (Map.toList requests)
  where
    bodies = map snd (Core.flattenBinds binds)
    referenced = concatMap exprGlobalIds bodies
    termNames = Set.fromList [idName v | v <- referenced, eligible v]
    equationOwners =
        Map.fromList [(idName v, v) | rulesDisabled, v <- mapMaybe (liveEquationOwner ext) (concatMap exprCoAxiomRules bodies)]
    knownModules =
        Map.fromListWith
            Set.union
            [ (moduleNameString (moduleName m), Set.singleton m)
            | m <- mi_module client : mapMaybe nameModule_maybe (Map.keys (extIds ext) ++ map idName referenced ++ Map.keys equationOwners)
            ]
    requests =
        Map.fromListWith
            Map.union
            [ (m, Map.singleton (idName v) v)
            | v <- referenced ++ Map.elems equationOwners
            , eligible v
            , maybe True (\known -> eligible known && idType known `eqType` idType v) (Map.lookup (idName v) (extIds ext))
            , Just m <- [nameModule_maybe (idName v)]
            , RealUnit _ <- [moduleUnit m]
            , moduleUnitId m `Set.notMember` hsc_all_home_unit_ids env
            , let label = moduleNameString (moduleName m)
            , label `notElem` explicitModules
            , not (any (installedProofModulePrefix m `isPrefixOf`) explicitModules)
            , Map.lookup label knownModules == Just (Set.singleton m)
            ]
    usages = interfaceUsages client
    recover (owner, wanted) =
        lookupIfaceByModuleHsc env owner >>= \case
            Just iface
                | Just ordinary <- ordinaryOwnerUsages iface usages -> recoverUsing iface ordinary
            _ -> pure []
      where
        recoverUsing iface ordinary
            | [abi | UsagePackageModule{usg_mod = m, usg_mod_hash = abi} <- ordinary, m == owner] == [mi_mod_hash iface] =
                recoverAuthorized True iface wanted
            | not (any (usageNamesModule owner) ordinary) = do
                evidence <- intermediateUsages env iface ordinary
                let opaqueTerms = Map.filterWithKey (\name _ -> Set.member name termNames && attestsTerm iface evidence (getOccName name)) wanted
                recoverAuthorized False iface opaqueTerms
            | otherwise = pure []
        recoverAuthorized withEquations iface authorized
            | Map.null authorized = pure []
            | otherwise =
                readInstalled env owner iface >>= \case
                    Just (saved, digest) -> do
                        cores <- recoverGroups env owner saved authorized
                        let probe = checkedProof env (installedProofModulePrefix owner) opt OhsVerified
                            independent = filter (maybe False (const True) . probe . pure) (mapMaybe asTerm cores)
                            names = [getOccString v | (v, _) <- Core.flattenBinds independent]
                            label = installedProofModule owner opt names
                            pin = unwords [moduleStableString owner, show (mi_mod_hash iface), show digest]
                            slots =
                                Map.fromList
                                    [ (idName v, GKBinding label (installedProofName (getOccString v)))
                                    | (v, _) <- Core.flattenBinds independent
                                    ]
                            terms =
                                if label `elem` explicitModules
                                    then []
                                    else maybeToList ((\proof -> InstalledTermProof proof pin slots Map.empty) <$> checkedProof env label opt OhsVerified independent)
                        pure (terms ++ if withEquations then mapMaybe (asEquation owner pin) cores else [])
                    Nothing -> pure []
    asTerm (Core.Rec [(v, rhs)]) = do
        guard (Set.member (idName v) termNames)
        opaque <- opaqueStoredBinder v rhs
        pure (Core.Rec [(opaque, rhs)])
    asTerm _ = Nothing
    asEquation owner pin (Core.Rec [(v, rhs)]) = do
        live <- Map.lookup (idName v) equationOwners
        guard (idType live `eqType` idType v && storedSelfMatches v rhs)
        let sameTable = sourceTableId_maybe v == sourceTableId_maybe live
        guard $ case idDetails v of
            VanillaId -> True
            SourceTableId _ _ origin -> equationOrigin origin && sameTable
            _ -> False
        let occ = getOccString v
            label = installedEquationPrefix ++ zString (zEncodeFS (fsLit (unwords [moduleStableString owner, occ, show opt])))
            key = GKBinding label occ
        guard (label `notElem` explicitModules)
        proof <- checkedProof env label opt OhsTransparent [Core.Rec [(setIdDetails v (idDetails live), rhs)]]
        case ohsBindings proof of
            [row]
                | ohbKey row == key
                , Just _ <- ohbEqAbiHash row ->
                    pure (InstalledTermProof proof (pin ++ " " ++ occ) Map.empty (Map.singleton key live))
            _ -> Nothing
    asEquation _ _ _ = Nothing

{- | Find the live nominal source-table owner of an explicit branch use.
See Note [Installed term proofs].
-}
liveEquationOwner :: ExtEnv -> CoAxiomRule -> Maybe Id
liveEquationOwner ext (BranchedAxiom ax index) = do
    let usedTable = coAxiomTyCon ax
    v <- Map.lookup (tyConName usedTable) (extSourceTcs ext)
    SourceTableId owner _ origin <- pure (idDetails v)
    guard (equationOrigin origin)
    liveTable <- sourceTableId_maybe v
    liveAxiom <- closedFamilyTyConCoAxiom_maybe liveTable
    modl <- nameModule_maybe owner
    guard (liveTable == usedTable && liveAxiom == ax && coAxiomTyCon liveAxiom == liveTable)
    guard (coAxiomRole ax == Nominal && coAxiomRole liveAxiom == Nominal && nameModule_maybe (coAxiomName liveAxiom) == Just modl)
    guard (index >= 0 && index < numBranches (coAxiomBranches liveAxiom))
    pure v
liveEquationOwner _ _ = Nothing

-- | Allow closed tables recovered from source or the stored Core body.
equationOrigin :: SourceTableOrigin -> Bool
equationOrigin NominalSourceTable = True
equationOrigin FinalCoreSourceTable = True
equationOrigin _ = False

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

{- Note [Installed value usages]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Core can name a value from a module that a source client uses through an
installed interface. For example, an imported Show class method can expose
an ordinary call to (++) from a module in the same unit as that interface.

A client can record a proof-interface dependency on the owner. It can
come from a transitive import. Require a single record with the exact
owner module, unit and full interface fingerprint. This record supplies
no authority for the term. The ordinary usage must also pass the checks
below.

If the client has no ordinary usage for the owner's module name, consider
one intermediate module in the same installed unit. Use only its interface
from this compiler session and the client's exact package usage for it.
Read that installed interface again and compare the owner records.
Require a home-module usage for the exact owner, with current module and
entity fingerprints. At least one such usage must list the value. Refuse
conflicting records. A usage for another unit cannot attest to the owner.

This path only authorizes opaque value slots. It runs the same file,
body and kernel checks as a direct usage. Keep the owner file pin the same
for both paths so they can publish the same proof. Source equations still
require direct usage and explicit dependencies retain priority.
-}

-- | Get the compiler's recorded interface usages.
interfaceUsages :: ModIface -> [Usage]
interfaceUsages = maybe [] id . mi_usages

-- | Check any proof dependency on this owner before using ordinary usages.
ordinaryOwnerUsages :: ModIface -> [Usage] -> Maybe [Usage]
ordinaryOwnerUsages iface usages = case partition ownerProofUsage usages of
    ([], ordinary) -> Just ordinary
    ([UsageHomeModuleInterface{usg_mod = m, usg_iface_hash = fp}], ordinary)
        | m == owner && fp == mi_iface_hash iface -> Just ordinary
    _ -> Nothing
  where
    owner = mi_module iface
    ownerProofUsage usage@UsageHomeModuleInterface{} = usageNamesModule owner usage
    ownerProofUsage _ = False

-- | Detect a recorded module name even if the record gives a different unit.
usageNamesModule :: Module -> Usage -> Bool
usageNamesModule owner = \case
    UsagePackageModule{usg_mod = m} -> moduleName m == moduleName owner
    UsageHomeModule{usg_mod_name = name} -> name == moduleName owner
    UsageHomeModuleBytecode{usg_mod_name = name} -> name == moduleName owner
    UsageHomeModuleInterface{usg_mod = m} -> moduleName m == moduleName owner
    UsageMergedRequirement{usg_mod = m} -> moduleName m == moduleName owner
    _ -> False

-- | Check the owner records in directly used interfaces in its installed unit.
intermediateUsages :: HscEnv -> ModIface -> [Usage] -> IO [Maybe Usage]
intermediateUsages env ownerIface usages = fmap concat $ forM (Map.toList bridges) $ \(bridge, recorded) ->
    lookupIfaceByModuleHsc env bridge >>= \case
        Just iface -> case ownerEdges iface of
            Just [] -> pure []
            Just [edge]
                | mi_module iface == bridge
                , recorded == [mi_mod_hash iface] -> do
                    saved <- readInstalled env bridge iface
                    pure [edge <$ guard (maybe False ((== Just [edge]) . ownerEdges . fst) saved)]
            _ -> pure [Nothing]
        Nothing -> pure []
  where
    owner = mi_module ownerIface
    ownerEdges iface =
        filter (usageNamesModule owner) <$> ordinaryOwnerUsages ownerIface (interfaceUsages iface)
    bridges =
        Map.fromListWith
            (++)
            [ (bridge, [abi])
            | UsagePackageModule{usg_mod = bridge, usg_mod_hash = abi} <- usages
            , bridge /= owner
            , moduleUnit bridge == moduleUnit owner
            ]

-- | Require a live entity fingerprint and agreement between all owner records.
attestsTerm :: ModIface -> [Maybe Usage] -> OccName -> Bool
attestsTerm iface evidence occ = maybe False or (traverse check evidence)
  where
    owner = mi_module iface
    check (Just UsageHomeModule{usg_mod_name = name, usg_unit_id = unit, usg_mod_hash = abi, usg_entities = entries})
        | name == moduleName owner
        , unit == moduleUnitId owner
        , abi == mi_mod_hash iface = case [fingerprint | (entry, fingerprint) <- entries, entry == occ] of
            [] -> Just False
            [fingerprint] | mi_hash_fn iface occ == Just (occ, fingerprint) -> Just True
            _ -> Nothing
    check _ = Nothing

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
        , let scope = Set.fromList (map (topBinderName . fst) pairs)
        , all (closedRhs scope . snd) pairs
        ]
    topBinderName (IfGblTopBndr n) = mkIfLclName (occNameFS (getOccName n))
    topBinderName (IfLclTopBndr n _ _ _) = n
    closedRhs scope (IfRhs rhs) = ifaceLocalTermsInScope scope rhs
    closedRhs _ IfUseUnfoldingRhs = False
    hydrate raw = do
        types <- newIORef emptyTypeEnv
        decoded <-
            initIfaceLoad env
                $ initIfaceLcl owner (text "installed term proof") NotBoot
                $ withIfaceTrackLogical (mi_has_logical_constructs saved)
                $ tcTopIfaceBindings types [raw]
        pure
            [ Core.Rec [(v, rhs)]
            | Core.Rec pairs <- decoded
            , Core.Rec [(v, rhs)] <- splitRecBinds pairs
            , Just requested <- [Map.lookup (idName v) wanted]
            , eligible v
            , nameModule_maybe (idName v) == Just owner
            , idType v `eqType` idType requested
            , exprType rhs `eqType` idType requested
            ]

{- Note [Local scope of stored groups]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
GHC stores the whole module's local binders with its simplified Core.
It can use an IfaceLcl in one group to refer to a private binder in
another group. The compiler normally decodes those groups together.
Here we pass just one group to tcTopIfaceBindings. Reject a term reference
outside its scope before decoding it. This includes references in nested
unfoldings and breakpoint payloads. Keep the original groups and RHSs.
GHC still checks types and other interface conditions during decoding.
-}

-- | Check local term names in a raw RHS before decoding one stored group.
ifaceLocalTermsInScope :: Set.Set IfLclName -> IfaceExpr -> Bool
ifaceLocalTermsInScope scope expr = case expr of
    IfaceLcl n -> Set.member n scope
    IfaceExt{} -> True
    IfaceType{} -> True
    IfaceCo{} -> True
    IfaceTuple _ args -> all go args
    IfaceLam (binder, _, _) body -> ifaceLocalTermsInScope (withBinder scope binder) body
    IfaceApp f a -> go f && go a
    IfaceCase scrut n alts -> go scrut && all (inAlt (Set.insert n scope)) alts
    IfaceECase scrut _ -> go scrut
    IfaceLet (IfaceNonRec (IfLetBndr n _ info _) rhs) body ->
        all (inInfo scope) info && go rhs && ifaceLocalTermsInScope (Set.insert n scope) body
    IfaceLet (IfaceRec pairs) body ->
        let local = foldr (\(IfLetBndr n _ _ _, _) -> Set.insert n) scope pairs
            check (IfLetBndr _ _ info _, rhs) = all (inInfo local) info && ifaceLocalTermsInScope local rhs
         in all check pairs && ifaceLocalTermsInScope local body
    IfaceCast body _ -> go body
    IfaceLit{} -> True
    IfaceLitRubbish{} -> True
    IfaceFCall{} -> True
    IfaceTick (IfaceBreakpoint _ ids) body -> all go ids && go body
    IfaceTick _ body -> go body
    IfacePack _ _ payload -> go payload
    IfaceUnpack _ (_, n, _) package body -> go package && ifaceLocalTermsInScope (Set.insert n scope) body
    IfaceIndexedConArg _ body -> go body
    IfaceRetainedCharArg body -> go body
    IfaceRetainedNaturalArg body -> go body
    IfaceDictApp f n -> go f && Set.member n scope
  where
    go = ifaceLocalTermsInScope scope
    withBinder local (IfaceIdBndr (_, n, _)) = Set.insert n local
    withBinder local IfaceTvBndr{} = local
    inAlt local (IfaceAlt _ names body) = ifaceLocalTermsInScope (foldr Set.insert local names) body
    inInfo local (HsUnfold _ (IfCoreUnfold _ _ _ rhs)) = ifaceLocalTermsInScope local rhs
    inInfo local (HsUnfold _ (IfDFunUnfold bs rhss)) = all (ifaceLocalTermsInScope (foldl withBinder local bs)) rhss
    inInfo _ _ = True

{- | Use an ordinary binder for the isolated proof of a saved table owner.
See Note [Installed term proofs].
-}
opaqueStoredBinder :: Id -> Core.CoreExpr -> Maybe Id
opaqueStoredBinder v rhs
    | isNothing (sourceTableId_maybe v) = Just v
    | storedSelfMatches v rhs = Just (setIdDetails v VanillaId)
    | otherwise = Nothing

-- | Check the type of the references to the recovered recursive binder.
storedSelfMatches :: Id -> Core.CoreExpr -> Bool
storedSelfMatches v rhs =
    let self = filter ((== idName v) . idName) (exprGlobalIds rhs)
     in not (null self) && all ((`eqType` idType v) . idType) self

-- | Check candidate bodies and pack their upstream rows.
checkedProof :: HscEnv -> String -> Int -> OhsStatus -> [Core.CoreBind] -> Maybe OhsModule
checkedProof _ _ _ _ [] = Nothing
checkedProof env label opt status binds = do
    let platform = targetPlatform (hsc_dflags env)
        checked result = either (const Nothing) Just result
    result <- checked (importBindsForCheckNamed (Just label) platform emptyFamilyEnv emptyExtEnv binds)
    guard (Set.null (cirFamilyNormalizations result))
    guard (IntMap.null (cirRegisteredDecls result))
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
        guard (bindingTransparent b == (status == OhsTransparent))
        ty <- either (const Nothing) Just (bindingType b)
        body <- either (const Nothing) Just (bindingExpr b)
        case checkAndExtendEnv scope (bindingName b) status ty body of
            CheckPassed scope' (Just roots) _
                | Set.null roots ->
                    let name = if status == OhsTransparent then bindingName b else installedProofName (bindingName b)
                        row = OhsBinding name (GKBinding label name) status (Just ty) (Just body) "" zeroFingerprint Nothing
                     in Just (scope', row : rows)
            _ -> Nothing

-- | Retain any existing proof only if its body and input pin still match.
writeInstalledTermProofs :: FilePath -> [InstalledTermProof] -> IO ()
writeInstalledTermProofs _ [] = pure ()
writeInstalledTermProofs out proofs = do
    createDirectoryIfMissing True out
    withFile (out </> ".issuing.lock") WriteMode $ \lockHandle -> do
        hLock lockHandle ExclusiveLock
        mapM_ write proofs
  where
    write InstalledTermProof{itpArtifact = proof, itpPin = pin} = do
        bytes <- either fail pure (encodeOhs proof)
        let path = out </> (ohsModuleName proof ++ ".ohs")
            pinPath = path ++ ".pin"
            pinText = pin ++ "\n"
        existing <- doesFileExist path
        pinned <- doesFileExist pinPath
        previous <- if existing then LBS.readFile path else pure bytes
        recorded <- if pinned then readFile pinPath else pure pinText
        unless (previous == bytes && recorded == pinText) $
            fail ("stale installed term proof: " ++ path)
        -- Publish complete files through unique temporary files and atomic renames.
        unless existing $
            writeAtomically openBinaryTempFile out ".installed-proof.tmp" path (`LBS.hPut` bytes)
        unless pinned $
            writeAtomically openTempFile out ".installed-pin.tmp" pinPath (`hPutStr` pinText)

-- | Write a file through a unique temporary file in @dir@ and atomic rename.
writeAtomically ::
    (FilePath -> String -> IO (FilePath, Handle)) ->
    FilePath ->
    String ->
    FilePath ->
    (Handle -> IO ()) ->
    IO ()
writeAtomically openTmp dir template target fill =
    bracketOnError (openTmp dir template) cleanup $ \(tmp, h) -> do
        fill h `finally` hClose h
        renameFile tmp target
  where
    cleanup (tmp, h) = do
        hClose h
        exists <- doesFileExist tmp
        when exists (removeFile tmp)

{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Prepare an import and check or replay its top-level binding groups.
module DHCore.DepImport (
    ExtEnv (..),
    emptyExtEnv,
    exprGlobalIds,
    exprCoAxiomRules,
    installedEquationPrefix,
    splitRecBinds,
    splitRecBindsExact,
    UpstreamBinding (..),
    UpstreamEnv (..),
    emptyUpstreamEnv,
    Imported (..),
    Binding (..),
    CheckImportResult (..),
    importBinds,
    importBindsWithExt,
    importBindsFor,
    importBindsForFamilies,
    importBindsForFamiliesNamed,
    importBindsForCheck,
    importBindsForCheckNamed,
    targetIntWidth,
    importBindsForCheckWithUpstream,
    importBindsForCheckWithUpstreamNamed,
    importBindsForCheckWithEquations,
    importBindsForLocalProjection,
) where

import Control.Monad (unless)
import DHCore.Dep.Syntax (IntWidth (..))
import DHCore.Dep.Typing (Sig)
import DHCore.DepImport.CoreDependencies (exprCoAxiomRules, exprGlobalIds, splitRecBinds, splitRecBindsExact)
import DHCore.DepImport.Family qualified as Fam
import DHCore.DepImport.Translate (Binding (..), Bnd, CheckImportResult (..), ExtEnv (..), LiteralBounds (LiteralBounds), M (..), St, UpstreamBinding (..), UpstreamEnv (..), currentSig, emptyExtEnv, emptyUpstreamEnv, finishImport, importGroup, initUpstreamEnv, installedEquationPrefix, pinLocalProjection, prepareImport, seedImport)
import DHCoreHost.OHS (GlobalKey, ModuleName)
import Data.Set qualified as Set
import GHC.Core qualified as Core
import GHC.Platform (Platform, PlatformWordSize (..), platformMaxInt, platformMaxWord, platformMinInt, platformWordSize, platform_constants)
import GHC.Platform.Tag (fromDynTag, mAX_PTR_TAG)
import GHC.Types.Id (idName)
import GHC.Types.Name (Name)

-- | The result of the importer: the signature and the bindings in order.
data Imported = Imported
    { importedSig :: Sig
    , importedBindings :: [Binding]
    }

{- | Translate the top-level bindings of a module with no external unfoldings.
See 'importBindsWithExt'.
-}
importBinds :: [Core.CoreBind] -> Either String Imported
importBinds = importBindsWithExt emptyExtEnv

{- | Translate the top-level bindings of a module with external unfoldings from
'ExtEnv'. Recursive blocks are split into topological SCCs; genuine mutually
recursive groups with closed types are encoded via a tuple fixed point.
-}
importBindsWithExt :: ExtEnv -> [Core.CoreBind] -> Either String Imported
importBindsWithExt = importWithBounds (LiteralBounds (toInteger (minBound :: Int)) (toInteger (maxBound :: Int)) (toInteger (maxBound :: Word)) Nothing Nothing) Fam.emptyFamilyEnv

-- | Import Core for the target selected by the GHC driver.
importBindsFor :: Platform -> ExtEnv -> [Core.CoreBind] -> Either String Imported
importBindsFor platform = importBindsForFamilies platform Fam.emptyFamilyEnv

-- | Import ordinary user families against the authentic declarations loaded by GHC.
importBindsForFamilies :: Platform -> Fam.FamilyEnv -> ExtEnv -> [Core.CoreBind] -> Either String Imported
importBindsForFamilies platform = importWithBounds (targetBounds platform)

{- | Return the completed signature and replay bindings on demand. A driver
can release each expression after checking it and its mutation.
-}
importBindsForCheck :: Platform -> Fam.FamilyEnv -> ExtEnv -> [Core.CoreBind] -> Either String (Sig, [Either String Binding])
importBindsForCheck platform families ext binds = do
    res <- importBindsForCheckNamed Nothing platform families ext binds
    Right (cirSig res, map (fmap snd) (cirBindings res))

-- | Like 'importBindsForFamilies', returning canonical 'DeclKey's and 'GlobalKey's.
importBindsForFamiliesNamed ::
    Maybe ModuleName ->
    Platform ->
    Fam.FamilyEnv ->
    ExtEnv ->
    [Core.CoreBind] ->
    Either String CheckImportResult
importBindsForFamiliesNamed mMod platform families ext binds = do
    let (initial, groups) = prepareImport mMod (Just platform) (targetBounds platform) families ext binds
        M run = do
            bs <- go [] groups
            finishImport (map Right bs)
    fst <$> run initial
  where
    go _ [] = pure []
    go env (group : rest) = do
        (here, next) <- importGroup env group
        (here ++) <$> go next rest

-- | Like 'importBindsForCheck', returning canonical 'DeclKey's and 'GlobalKey's.
importBindsForCheckNamed ::
    Maybe ModuleName ->
    Platform ->
    Fam.FamilyEnv ->
    ExtEnv ->
    [Core.CoreBind] ->
    Either String CheckImportResult
importBindsForCheckNamed mMod platform families ext binds = do
    let (initial, groups) = prepareImport mMod (Just platform) (targetBounds platform) families ext binds
        M discover = collectForCheck [] [] groups
    fst <$> discover initial

{- | Like 'importBindsForCheck', but seeds the declaration signature, canonical
declaration keys, and initial binding telescope from pre-linked upstream
@.ohs@ v4 modules. Upstream bindings whose module, name, and kernel type match
GHC's 'Id' are bound in the base telescope so downstream bindings reference
them directly by de Bruijn variable instead of re-inlining their Core bodies
from @.hi@.
-}
importBindsForCheckWithUpstream ::
    Platform ->
    Fam.FamilyEnv ->
    ExtEnv ->
    UpstreamEnv ->
    [Core.CoreBind] ->
    Either String (Sig, [Either String Binding])
importBindsForCheckWithUpstream platform families ext up binds = do
    res <- importBindsForCheckWithUpstreamNamed Nothing platform families ext up binds
    Right (cirSig res, map (fmap snd) (cirBindings res))

-- | Like 'importBindsForCheckWithUpstream', returning canonical 'DeclKey's and 'GlobalKey's.
importBindsForCheckWithUpstreamNamed ::
    Maybe ModuleName ->
    Platform ->
    Fam.FamilyEnv ->
    ExtEnv ->
    UpstreamEnv ->
    [Core.CoreBind] ->
    Either String CheckImportResult
importBindsForCheckWithUpstreamNamed = importBindsForCheckWithEquations Set.empty

-- | Check a producer with exact equation groups from its native publication.
importBindsForCheckWithEquations :: EquationCheck
importBindsForCheckWithEquations requested mMod platform families ext up binds
    | Set.null requested && null (ueSig up) && null (ueBindings up) = importBindsForCheckNamed mMod platform families ext binds
    | otherwise = checkEquationGroups Right requested mMod platform families ext up binds

-- | Check a local projection. Never publish the resulting rows.
importBindsForLocalProjection :: EquationCheck
importBindsForLocalProjection = checkEquationGroups pinLocalProjection

-- | Check exact native groups in an import with its actual upstream context.
type EquationCheck =
    Set.Set (Set.Set Name) ->
    Maybe ModuleName ->
    Platform ->
    Fam.FamilyEnv ->
    ExtEnv ->
    UpstreamEnv ->
    [Core.CoreBind] ->
    Either String CheckImportResult

-- | Apply the selected local view after seeding the checked upstream declarations.
checkEquationGroups :: (St -> Either String St) -> EquationCheck
checkEquationGroups prepare requested mMod platform families ext up binds = do
    let (initial0, groups) = prepareImport mMod (Just platform) (targetBounds platform) families ext binds
    initial <- prepare (seedImport requested up initial0)
    let M discover = do
            env0 <- initUpstreamEnv ext up binds
            collectForCheck [] env0 groups
    unless (Set.null requested) $ do
        let imported = Set.fromList (map (Set.fromList . map idName . Core.bindersOfBinds . pure) groups)
        unless (requested `Set.isSubsetOf` imported) $
            Left "requested native equation group differs from the translated group"
    fst <$> discover initial

collectForCheck :: [ReplayGroup] -> [Bnd] -> [Core.CoreBind] -> M CheckImportResult
collectForCheck plans _ [] =
    finishImport (concatMap replay (reverse plans))
  where
    replay (RejectedRows rows) = map Right rows
    replay (ReimportGroup before env group) =
        let M step = importGroup env group
         in case step before of
                Left err -> [Left err]
                Right ((rows, _), _) -> map Right rows
collectForCheck plans env (group : rest) = do
    before <- M (\st -> Right (st, st))
    (rows, next) <- importGroup env group
    let plan
            | all (outside . snd) rows = RejectedRows rows
            | otherwise = ReimportGroup before env group
    plan `seq` collectForCheck (plan : plans) next rest
  where
    outside (Binding _ _ (Left _) _) = True
    outside _ = False

-- | Keep established skips. Regenerate accepted expressions in their original scope.
data ReplayGroup = RejectedRows [(GlobalKey, Binding)] | ReimportGroup St [Bnd] Core.CoreBind

-- | Read the machine width from the target of the imported Core.
targetIntWidth :: Platform -> IntWidth
targetIntWidth platform = case platformWordSize platform of
    PW4 -> Int32Bits
    PW8 -> Int64Bits

-- | Target bounds from the imported Core's native platform.
targetBounds :: Platform -> LiteralBounds
targetBounds platform =
    LiteralBounds
        (platformMinInt platform)
        (platformMaxInt platform)
        (platformMaxWord platform)
        (Just (targetIntWidth platform))
        (fmap (const (fromDynTag (mAX_PTR_TAG platform))) (platform_constants platform))

-- | Use the target ranges for raw Int# and Word# literals.
importWithBounds :: LiteralBounds -> Fam.FamilyEnv -> ExtEnv -> [Core.CoreBind] -> Either String Imported
importWithBounds bounds families ext binds = do
    let (initial, groups) = prepareImport Nothing Nothing bounds families ext binds
        M run = do
            bs <- go [] groups
            sig <- currentSig
            pure (Imported sig (map snd bs))
    fst <$> run initial
  where
    go _ [] = pure []
    go env (group : rest) = do
        (here, next) <- importGroup env group
        (here ++) <$> go next rest

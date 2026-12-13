{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Check exact value slots below an imported source-table helper.
module RawFormASlots (run) where

import Control.Monad (unless)
import DHCore.Dep.Sig (Decl (..))
import DHCore.DepImport (
    Binding (..),
    CheckImportResult (..),
    importBindsForCheckNamed,
    importBindsForCheckWithUpstreamNamed,
    targetIntWidth,
 )
import DHCoreHost.CheckedEnv (CheckOutcome (..), checkAndExtendEnv, inferInCheckedEnv)
import DHCoreHost.GhcExport (CompiledCore (..), compileWithDeps, toUpstreamEnv)
import DHCoreHost.Link (LinkedModule (..), LinkedUpstream (..), checkUpstreamTarget, linkUpstreamOhs, verifyUpstreamModules)
import DHCoreHost.Mutate (mutate)
import DHCoreHost.OHS (DeclKey (..), GlobalKey (..), OhsBinding (..), OhsSlotRef (..), OhsStatus (..), readOhsFile)
import DHCoreHost.Traverse (toNat, traverseDeclsDecl, traverseVarsExpr)
import Data.Foldable (toList)
import Data.Functor.Const (Const (..))
import Data.Functor.Identity (Identity (..))
import qualified Data.IntMap.Strict as IntMap
import Data.List (find, findIndex)
import Data.Monoid (Sum (..))
import Data.Nat.Dependent (natToInt)
import qualified Data.Set as Set
import qualified GHC.Core as Core
import GHC.Core.FVs (exprFreeVars)
import GHC.Types.Name (getOccString)
import GHC.Types.Var.Set (elemVarSet)

-- | Exercise Context with inline Syntax, an unrelated companion, and linked Syntax.
run :: [String] -> IO ()
run (libdir : out : context : syntaxArtifact : unrelatedArtifact : includes) = do
    syntax <- readOhsFile syntaxArtifact >>= either fail pure
    unrelated <- readOhsFile unrelatedArtifact >>= either fail pure
    inline <- check "inline" Nothing False
    companion <- check "unrelated" (Just unrelated) False
    named <- check "named" (Just syntax) True
    unless (inline == companion) (fail "the unrelated companion changed the LookupEntry declaration")
    let (params, constructors, refs) = inline
        (namedParams, namedConstructors, namedRefs) = named
    unless (namedParams == params + 2 && namedConstructors == constructors && namedRefs < refs) $
        fail "expected two exact Syntax value slots in LookupEntry"
    putStrLn "PASS Context.lookupEntryUnique with transitive Form A slots"
  where
    selected = "lookupEntryUnique"
    syntaxModule = "DHCore.Dep.Syntax"

    check label provider testSlot = do
        cc <- compileWithDeps (toList provider) includes libdir (out ++ "/" ++ label) 0 context >>= either (fail . unlines) pure
        core <- case [b | b@(Core.Rec [(v, _)]) <- ccBinds cc, getOccString v == selected] of
            [b@(Core.Rec [(v, rhs)])]
                | null [u | (u, _) <- Core.flattenBinds (ccBinds cc), u /= v, u `elemVarSet` exprFreeVars rhs] ->
                    pure [b]
            _ -> fail "expected the original singleton recursive lookupEntryUnique"
        upstream <- either fail pure (traverse (linkUpstreamOhs . (: [])) provider)
        let platform = ccPlatform cc
            name = Just (ccModuleName cc)
            families = ccFamilies cc
            ext = ccExtEnv cc
        either fail pure (checkUpstreamTarget (ccModuleName cc) (targetIntWidth platform) upstream)
        result <- either fail pure $ case upstream of
            Nothing -> importBindsForCheckNamed name platform families ext core
            Just lu -> importBindsForCheckWithUpstreamNamed name platform families ext (toUpstreamEnv lu) core
        let sig = cirSig result
        env <- either fail pure (verifyUpstreamModules False False True sig (maybe [] luModules upstream))
        (ty, expr, status) <- case cirBindings result of
            [Right (_, Binding binding (Right ty) (Right expr) transparent)]
                | binding == selected ->
                    pure (ty, expr, if transparent then OhsTransparent else OhsVerified)
            _ -> fail ("expected a translated " ++ selected ++ " binding for " ++ label)
        case checkAndExtendEnv env selected status ty expr of
            CheckPassed _ (Just roots) _ | Set.null roots -> pure ()
            _ -> fail ("the exact proof did not check without assumptions for " ++ label)
        changed <- maybe (fail "the exact binding did not produce a mutation") pure (mutate expr)
        unless (inferInCheckedEnv env changed /= Just ty) (fail "the kernel accepted the mutated proof")
        case upstream of
            Just lu | testSlot -> do
                let rows = [b | lm <- luModules lu, lmName lm == syntaxModule, b <- lmBindings lm]
                    typeOf n = find ((== n) . ohbName) rows >>= ohbType
                    slotOf n = do
                        level <- findIndex (matches n) (luSlots lu)
                        pure (luTotalSlots lu - 1 - level)
                    matches n (owner, key, slot, _) =
                        owner == syntaxModule && key == GKBinding owner n && slot == SlotVal
                case (typeOf "shiftTy", typeOf "shiftTyN", slotOf "shiftTy", slotOf "shiftTyN") of
                    (Just a, Just b, Just old, Just new) | a == b && old /= new -> do
                        let replace depth ix = Identity (if natToInt ix == depth + old then toNat (depth + new) else ix)
                            wrong = runIdentity (traverseVarsExpr replace 0 expr)
                        unless (wrong /= expr) (fail "the proof has no named shiftTy slot")
                        case checkAndExtendEnv env selected status ty wrong of
                            CheckFailed _ _ -> pure ()
                            _ -> fail "expected a type error for the same-typed shiftTyN value slot"
                    _ -> fail "missing the two exact Syntax value slots of equal type"
            _ -> pure ()
        case [ (length ks, length cs, getSum (getConst (traverseDeclsDecl (const (Const (Sum (1 :: Int)))) decl)))
             | (i, decl@(MkDecl ks cs)) <- zip [0 ..] sig
             , Just (DKTyCon "DHCore.Dep.Typing" "LookupEntry" _) <- [IntMap.lookup i (cirDeclKeys result)]
             ] of
            [shape] -> pure shape
            _ -> fail "expected one native Typing.LookupEntry declaration"
run _ = fail "expected LIBDIR OUTDIR CONTEXT SYNTAX-ARTIFACT UNRELATED-ARTIFACT [INCLUDE-DIR ...]"

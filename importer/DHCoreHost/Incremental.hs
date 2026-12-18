{-# LANGUAGE BangPatterns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Process-local proof checking for the development driver.
module DHCoreHost.Incremental (Cache, checkIncrementalNamed) where

import DHCore.Dep.Sig (Sig)
import DHCore.Dep.Syntax (Expr, Ty)
import DHCore.DepImport (Binding (..), CheckImportResult (..))
import DHCoreHost.CheckedEnv (
    Assumption,
    CheckOutcome (..),
    CheckedEnv,
    checkAndExtendEnv,
    checkedEnvDepth,
    extendAssumedInEnv,
    formatAssumptions,
    inferInCheckedEnv,
 )
import DHCoreHost.FamilyRegistry (Registry)
import DHCoreHost.Link (LinkedUpstream (..), verifyUpstreamModules)
import DHCoreHost.Mutate (mutate)
import DHCoreHost.OHS (DeclKey, GlobalKey, OhsStatus (..))
import DHCoreHost.Traverse (traverseVarsExpr, traverseVarsTy)
import Data.Functor.Const (Const (..))
import qualified Data.IntMap.Strict as IntMap
import qualified Data.IntSet as IntSet
import Data.List (intercalate)
import Data.Monoid (Any (..))
import Data.Nat.Dependent (natToInt)
import qualified Data.Set as Set
import GHC.Clock (getMonotonicTimeNSec)

{- Note [Reuse of checked development rows]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A checkpoint is the actual kernel environment after a successful row.
It has evaluation and body storage disabled. Keep the translated input
separately for structural comparison. Never load a checkpoint from disk.

Compare rows in order. Discard the suffix on a change to an entry, its
identity, a transparent equation or the set of assumed roots. For an
opaque definition the telescope contains only the type. If the new body
checks at the same type with the same roots, the old checkpoint still
describes the exact scope. Mark its level dirty so later consumers must
also pass both checks. Independent rows may use their old checkpoints.
-}

-- | The inputs that must agree before the first checkpoint can be reused.
data Header = Header !String !Sig !(IntMap.IntMap DeclKey) !(IntMap.IntMap Registry) !(Set.Set String) !(Maybe LinkedUpstream)
    deriving (Eq)

-- | Last successful check, including the verified upstream prefix.
data Cache = Cache !Header !CheckedEnv ![Checkpoint]

-- | Keep the distinction between an absent type and an assumed declaration.
data Definition = NoType !String | NoBody !Ty !String | Body !Ty !Expr

-- | The name, global identity and transparency belong to the original row.
data Row = Row !GlobalKey !String !Bool !Definition

-- | Input, validated scope, provenance and whether a mutation was rejected.
data Checkpoint = Checkpoint !Row !CheckedEnv !(Set.Set Assumption) !Bool

-- | A body edit can preserve the telescope only for an opaque row.
data Change = Same | OpaqueEdit | NewScope

-- | A missing type contributes no slot. Do not demand its expression.
rowInput :: GlobalKey -> Binding -> Row
rowInput key (Binding name ty expr transparent) =
    Row key name transparent $ case ty of
        Left err -> NoType err
        Right t -> either (NoBody t) (Body t) expr

-- | Compare exact syntax, including the equation of a transparent row.
change :: Row -> Row -> Change
change (Row key name transparent cur) (Row oldKey oldName wasTransparent old)
    | key /= oldKey || name /= oldName || transparent /= wasTransparent = NewScope
    | otherwise = case (cur, old) of
        (Body t e, Body t' e') | t == t' -> if e == e' then Same else if transparent then NewScope else OpaqueEdit
        (NoBody t msg, NoBody t' msg') | t == t' && msg == msg' -> Same
        (NoType msg, NoType msg') | msg == msg' -> Same
        _ -> NewScope

-- | A transparent row contributes a value and its equation.
width :: Row -> Int
width (Row _ _ _ NoType{}) = 0
width (Row _ _ True Body{}) = 2
width _ = 1

-- | Look for a changed outer level under any local binders, including casts.
usesChanged :: Int -> IntSet.IntSet -> Definition -> Bool
usesChanged depth dirty def
    | IntSet.null dirty = False
    | otherwise = case def of
        NoType{} -> False
        NoBody ty _ -> inType ty
        Body ty e -> inType ty || getAny (getConst (traverseVarsExpr visit 0 e))
  where
    inType ty = getAny (getConst (traverseVarsTy visit 0 ty))
    visit bound var =
        let offset = natToInt var - bound
         in Const (Any (offset >= 0 && IntSet.member (depth - 1 - offset) dirty))

-- | Validate an original row and check its mutation in the same input scope.
checkRow :: CheckedEnv -> Row -> IO Checkpoint
checkRow env row@(Row _ name transparent def) = case def of
    NoType{} -> pure (Checkpoint row env Set.empty False)
    NoBody ty reason -> accept (extendAssumedInEnv env name ty reason) (pure False)
    Body ty e -> accept (checkAndExtendEnv env name status ty e) $ case mutate e of
        Nothing -> pure False
        Just changed
            | inferInCheckedEnv env changed == Just ty -> fail ("MISS " ++ name ++ ": the kernel accepts the changed binding")
            | otherwise -> pure True
  where
    status = if transparent then OhsTransparent else OhsVerified
    accept outcome mutation = case outcome of
        CheckScopeError msg -> fail msg
        CheckFailed _ msg -> fail msg
        CheckPassed _ Nothing _ -> fail ("missing assumption provenance for " ++ name)
        CheckPassed next (Just roots) _ -> Checkpoint row next roots <$> mutation

-- | Check one revision. Return a replacement cache only after every row succeeds.
checkIncrementalNamed :: String -> Maybe Cache -> Maybe LinkedUpstream -> CheckImportResult -> IO Cache
checkIncrementalNamed name previous upstream imported = do
    start <- getMonotonicTimeNSec
    let sig = cirSig imported
        header = Header name sig (cirDeclKeys imported) (cirRegisteredDecls imported) (cirFamilyNormalizations imported) upstream
    (initial, prior) <- case previous of
        Just (Cache old env rows) | header == old -> pure (env, rows)
        _ -> do
            env <- either fail pure (verifyUpstreamModules False False True sig (maybe [] luModules upstream))
            pure (env, [])
    done <- walk (checkedEnvDepth initial) IntSet.empty initial prior [] (cirBindings imported)
    end <- getMonotonicTimeNSec
    let count status = length [() | (tag, _) <- done, tag == status]
        rejected = length [() | (_, Checkpoint _ _ _ True) <- done]
        millis = fromIntegral (end - start) / 1000000 :: Double
    putStrLn $
        intercalate
            "\t"
            [ "SUMMARY"
            , "mode=check"
            , "module=" ++ name
            , "checked=" ++ show (count "checked")
            , "reused=" ++ show (count "reused")
            , "assumed=" ++ show (count "assumed")
            , "outside=" ++ show (count "outside")
            , "skipped=" ++ show (count "assumed" + count "outside")
            , "rejected=" ++ show rejected
            , "unchanged=" ++ show (length done - rejected)
            , "elapsed_ms=" ++ show millis
            ]
    pure $! Cache header initial (reverse (map snd done))
  where
    walk !_ !_ !_ _ acc [] = pure acc
    walk _ _ _ _ _ (Left err : _) = fail ("importer failed during replay: " ++ err)
    walk !depth !dirty !env prior acc (Right (key, binding) : more) =
        let row@(Row _ label _ def) = rowInput key binding
            nextDepth = depth + width row
            advance reused saved@(Checkpoint _ next roots rejected) remaining changed = do
                let tag = case def of
                        NoType{} -> "outside"
                        NoBody{} -> "assumed"
                        Body{} -> if reused then "reused" else "checked"
                putStrLn $ intercalate "\t" ["DEV", tag, label, formatAssumptions roots, if rejected then "rejected" else "unchanged"]
                walk nextDepth changed next remaining ((tag, saved) : acc) more
            cold = do
                checked <- checkRow env row
                advance False checked [] IntSet.empty
         in case prior of
                [] -> cold
                cached@(Checkpoint old oldEnv oldRoots _) : rest -> case change row old of
                    NewScope -> cold
                    Same | not (usesChanged depth dirty def) -> advance True cached rest dirty
                    _ -> do
                        checked@(Checkpoint _ _ roots rejected) <- checkRow env row
                        if roots == oldRoots
                            then
                                let changed = foldr IntSet.insert dirty [depth .. nextDepth - 1]
                                 in advance False (Checkpoint row oldEnv roots rejected) rest changed
                            else advance False checked [] IntSet.empty

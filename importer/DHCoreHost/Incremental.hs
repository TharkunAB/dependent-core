{-# LANGUAGE BangPatterns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Process-local proof checking for the development driver.
module DHCoreHost.Incremental (Cache, checkIncrementalNamed, checkIncrementalWith) where

import Control.Monad (foldM, unless)
import DHCore.Dep.Sig (Sig)
import DHCore.Dep.Syntax (Expr, Ty)
import DHCore.DepImport (Binding (..), CheckImportResult (..))
import DHCoreHost.CheckedEnv (
    CheckOutcome (..),
    CheckedEnv,
    checkAndExtendEnv,
    checkedEnvDepth,
    extendAssumedInEnv,
    formatAssumptions,
    inferInCheckedEnv,
 )
import DHCoreHost.DevelopmentOrder (orderBindings)
import DHCoreHost.DevelopmentRoots (extend, orderUpstream, upstreamSlots)
import DHCoreHost.FamilyRegistry (Registry)
import DHCoreHost.Link (LinkedUpstream (..), verifyUpstreamModules)
import DHCoreHost.Mutate (mutate)
import DHCoreHost.OHS (DeclKey, GlobalKey, OhsModule, OhsStatus (..))
import DHCoreHost.Traverse (traverseVarsExpr, traverseVarsTy)
import Data.Functor.Const (Const (..))
import qualified Data.IntMap.Strict as IntMap
import qualified Data.IntSet as IntSet
import Data.List (intercalate)
import qualified Data.Map.Strict as Map
import Data.Monoid (Any (..))
import Data.Nat.Dependent (natToInt)
import qualified Data.Set as Set
import GHC.Clock (getMonotonicTimeNSec)

{- Note [Reuse of checked development rows]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A checkpoint is the actual kernel environment after a successful row.
It has evaluation and body storage disabled. Keep the translated input
separately for structural comparison. Never load a checkpoint from disk.

Use the previous kernel order when the dependencies still permit it.
Compare rows in that order. Discard the suffix on a change to an entry,
its identity or a transparent equation. An opaque definition adds only
its type to the telescope. After a successful edit at the same type,
mark its level dirty so that transitive consumers pass both checks again.

The importer can move an assumption even when the kernel order stays
fixed. Keep no assumption numbers in a checkpoint. Only after all checks
succeed, compute the roots in the current importer order from the original
types and bodies. Use the same slot traversal as the preview. This also
propagates a change of roots through an edited opaque definition.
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

-- | Input, validated scope and whether a mutation was rejected.
data Checkpoint = Checkpoint !Row !CheckedEnv !Bool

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
    NoType{} -> pure (Checkpoint row env False)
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
        CheckPassed next _ _ -> Checkpoint row next <$> mutation

-- | Global identity of one entry in the checked order.
checkpointKey :: Checkpoint -> GlobalKey
checkpointKey (Checkpoint (Row key _ _ _) _ _) = key

-- | Print verified results in the current importer order and slot numbering.
reportRows :: Maybe LinkedUpstream -> [(GlobalKey, Binding)] -> [(String, Checkpoint)] -> IO ()
reportRows upstream inputs done = do
    let indexed = Map.fromList [(checkpointKey cp, result) | result@(_, cp) <- done]
        restore (key, _) = maybe (fail "missing development check result") pure (Map.lookup key indexed)
    -- The positional path also handles duplicate keys in a cold check.
    ordered <-
        if map fst inputs == map (checkpointKey . snd) done
            then pure done
            else do
                unless (length inputs == length done && Map.size indexed == length done) $
                    fail "invalid development check order"
                mapM restore inputs
    slots <- upstreamSlots upstream
    _ <- foldM emit slots (zip inputs ordered)
    pure ()
  where
    emit slots ((key, binding), (tag, Checkpoint (Row _ label tr _) _ rejected)) = do
        let Row _ current transparent def = rowInput key binding
        unless (current == label && transparent == tr) $
            fail "development check result does not match input"
        let (next, roots) = case def of
                NoType{} -> (slots, Set.empty)
                NoBody ty _ -> extend slots label ty Nothing False
                Body ty e -> extend slots label ty (Just e) transparent
        putStrLn $ intercalate "\t" ["DEV", tag, label, formatAssumptions roots, if rejected then "rejected" else "unchanged"]
        pure $! next

-- | Check one revision. Return a replacement cache only after every row succeeds.
checkIncrementalNamed :: String -> Maybe Cache -> Maybe LinkedUpstream -> CheckImportResult -> IO Cache
checkIncrementalNamed = checkIncrementalWith []

{- | If the upstream order changed, try to reconstruct the exact old header
from the current artifacts. Report with the original inputs in either case.
-}
checkIncrementalWith :: [OhsModule] -> String -> Maybe Cache -> Maybe LinkedUpstream -> CheckImportResult -> IO Cache
checkIncrementalWith artifacts name previous upstream imported = do
    start <- getMonotonicTimeNSec
    inputs <- either (fail . ("importer failed during replay: " ++)) pure (sequence (cirBindings imported))
    let sig = cirSig imported
        header target = Header name (cirSig target) (cirDeclKeys target) (cirRegisteredDecls target) (cirFamilyNormalizations target)
        distinct = Set.size (Set.fromList (map fst inputs)) == length inputs
    (current, initial, prior, rows) <- case previous of
        Just (Cache old@(Header _ _ _ _ _ before) env saved)
            | header imported upstream == old -> pure (old, env, saved, inputs)
            | distinct
            , Just (ordered, candidate) <- orderUpstream artifacts before upstream imported
            , header candidate (Just ordered) == old
            , Right moved <- sequence (cirBindings candidate) ->
                pure (old, env, saved, moved)
        _ -> do
            env <- either fail pure (verifyUpstreamModules False False False sig (maybe [] luModules upstream))
            pure (header imported upstream, env, [], inputs)
    let depth = checkedEnvDepth initial
        previousRows = if distinct then prior else []
        planned = orderBindings depth (map checkpointKey previousRows) rows
    done <- reverse <$> walk depth IntSet.empty initial previousRows [] planned
    reportRows upstream inputs done
    let !cache = Cache current initial (if distinct then map snd done else [])
    end <- getMonotonicTimeNSec
    let count status = length [() | (tag, _) <- done, tag == status]
        rejected = length [() | (_, Checkpoint _ _ True) <- done]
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
    pure cache
  where
    walk !_ !_ !_ _ acc [] = pure acc
    walk !depth !dirty !env prior acc ((key, binding) : more) =
        let row@(Row _ _ _ def) = rowInput key binding
            nextDepth = depth + width row
            advance reused saved@(Checkpoint _ next _) remaining changed = do
                let tag = case def of
                        NoType{} -> "outside"
                        NoBody{} -> "assumed"
                        Body{} -> if reused then "reused" else "checked"
                walk nextDepth changed next remaining ((tag, saved) : acc) more
            cold = do
                checked <- checkRow env row
                advance False checked [] IntSet.empty
         in case prior of
                [] -> cold
                cached@(Checkpoint old oldEnv _) : rest -> case change row old of
                    NewScope -> cold
                    Same | not (usesChanged depth dirty def) -> advance True cached rest dirty
                    _ -> do
                        Checkpoint _ _ rejected <- checkRow env row
                        let changed = foldr IntSet.insert dirty [depth .. nextDepth - 1]
                        advance False (Checkpoint row oldEnv rejected) rest changed

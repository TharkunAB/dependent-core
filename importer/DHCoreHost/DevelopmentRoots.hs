{-# LANGUAGE BangPatterns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Track local assumptions in the importer's current order.
module DHCoreHost.DevelopmentRoots (Slots, extend, upstreamSlots, orderUpstream) where

import Control.Monad (foldM, guard)
import DHCore.Dep.Syntax (Expr, Ty)
import DHCore.DepImport (Binding (..), CheckImportResult (..))
import DHCoreHost.CheckedEnv (Assumption, initCheckedEnv, localAssumptions)
import qualified DHCoreHost.DevelopmentOrder as Order
import DHCoreHost.Link (LinkedModule (..), LinkedUpstream (..), linkUpstreamOhs)
import DHCoreHost.Mutate (mutate)
import DHCoreHost.OHS (DeclKey (..), OhsBinding (..), OhsModule (..), OhsStatus (..))
import DHCoreHost.Traverse (remapDecl, remapExpr, remapTy)
import qualified Data.IntMap.Strict as IntMap
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set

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

{- Note [Development upstream order]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Production discovery and linking run in the current order. An edit can
change that order without changing any provider. Try the previous order
only after the current artifacts link in both orders. Compare the whole
results, including opaque bodies. If declaration indices moved, first
validate the fresh signature. Map the upstream prefix by exact keys.
Keep the target-only suffix at its original indices. The caller compares
the entire resulting signature and header with the verified one.

The target still uses the current order. Move only its references to
upstream slots. For each row, subtract its local prefix from a free
offset. Count back from the end of the upstream context. Match a slot
by owner, key, role and ABI. Keep the original inputs for reporting.
-}

-- | Return a checking order only for an exact permutation of upstream slots.
orderUpstream ::
    [OhsModule] ->
    Maybe LinkedUpstream ->
    Maybe LinkedUpstream ->
    CheckImportResult ->
    Maybe (LinkedUpstream, CheckImportResult)
orderUpstream artifacts (Just old) (Just fresh) imported = do
    let previous = map lmName (luModules old)
        byName = Map.fromList [(ohsModuleName m, m) | m <- artifacts]
    guard (previous /= map lmName (luModules fresh))
    guard (length previous == length artifacts && Map.size byName == length artifacts)
    guard (linkUpstreamOhs artifacts == Right fresh)
    ordered <- traverse (`Map.lookup` byName) previous
    guard (linkUpstreamOhs ordered == Right old)
    aligned <-
        if luDeclKeys fresh == luDeclKeys old
            then do
                guard (luSig fresh == luSig old && luRegisteredDecls fresh == luRegisteredDecls old)
                pure imported
            else alignDeclarations old fresh imported
    rows <- either (const Nothing) Just (sequence (cirBindings aligned))
    let target = Map.fromList (zip (reverse (luSlots old)) [0 ..])
    offsets <- traverse (`Map.lookup` target) (IntMap.fromList (zip [0 ..] (reverse (luSlots fresh))))
    let move local (key, binding) = do
            let offset i
                    | i < local = Just i
                    | otherwise = (local +) <$> IntMap.lookup (i - local) offsets
            changed <- Order.renameBinding offset binding
            pure (key, changed)
        prefixes = scanl (\n row -> n + length (Order.slots row)) 0 rows
    moved <- sequence (zipWith move prefixes rows)
    pure (old, aligned{cirBindings = map Right moved})
orderUpstream _ _ _ _ = Nothing

{- | Transport an ordinary declaration permutation. Keep registered
families on the fresh path to preserve their registry indices.
See Note [Development upstream order].
-}
alignDeclarations :: LinkedUpstream -> LinkedUpstream -> CheckImportResult -> Maybe CheckImportResult
alignDeclarations old fresh imported = do
    let sig = cirSig imported
        keys = cirDeclKeys imported
        indices = [0 .. length sig - 1]
        width = length (luSig fresh)
        (prefix, suffix) = IntMap.partitionWithKey (\i _ -> i < width) keys
        destinations = IntMap.union (luDeclKeys old) suffix
        byKey = Map.fromList [(key, i) | (i, key) <- IntMap.toList destinations]
        ordinary DKRegisteredFamily{} = False
        ordinary _ = True
        require = either (const Nothing) Just
    guard (IntMap.null (cirRegisteredDecls imported) && all ordinary keys)
    guard (IntMap.keys keys == indices && IntMap.keys destinations == indices)
    guard (prefix == luDeclKeys fresh && take width sig == luSig fresh)
    guard (Map.size byKey == length sig)
    mapping <- traverse (`Map.lookup` byKey) keys
    declarations <- require (traverse (remapDecl mapping) sig)
    let arranged = IntMap.fromList (zip (IntMap.elems mapping) declarations)
    guard (IntMap.keys arranged == indices && take width (IntMap.elems arranged) == luSig old)
    _ <- require (initCheckedEnv False False False sig)
    rows <- traverse (moveRow mapping) (cirBindings imported)
    pure imported{cirDeclKeys = destinations, cirSig = IntMap.elems arranged, cirBindings = rows}
  where
    moveRow mapping row = do
        (key, b) <- either (const Nothing) Just row
        moved <- alignBinding mapping b
        pure (Right (key, moved))

{- | Transport the original mutation too. For example, 'mutate' inserts
@TCon Zero@ for @EAbsurd@. That index can denote a different declaration
after a permutation. In that case run a fresh check.
-}
alignBinding :: IntMap.IntMap Int -> Binding -> Maybe Binding
alignBinding _ b@Binding{bindingType = Left _} = Just b
alignBinding dm b@Binding{bindingType = Right ty, bindingExpr = body} = do
    let require = either (const Nothing) Just
    ty' <- require (remapTy dm ty)
    body' <- require (traverse (remapExpr dm) body)
    changed <- require (traverse (remapExpr dm) (either (const Nothing) mutate body))
    guard (changed == either (const Nothing) mutate body')
    pure b{bindingType = Right ty', bindingExpr = body'}

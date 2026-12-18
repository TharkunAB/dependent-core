{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Preserve the order of local checks across development edits.
module DHCoreHost.DevelopmentOrder (orderBindings, renameBinding, slots) where

import Control.Monad (guard)
import DHCore.DepImport (Binding (..))
import DHCoreHost.Mutate (mutate)
import DHCoreHost.OHS (GlobalKey, OhsSlotRef (..))
import DHCoreHost.Traverse (CollectIntSet (..), toNat, traverseVarsExpr, traverseVarsTy)
import qualified Data.IntMap.Strict as IntMap
import qualified Data.IntSet as IntSet
import Data.List (sortOn)
import qualified Data.Map.Strict as Map
import Data.Maybe (fromMaybe)
import Data.Nat.Dependent (natToInt)

{- Note [Development check order]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
An edit can move independent rows and invalidate many checkpoints.
Try the previous order first. Append new keys in translation order.
Take the syntax and the width of every row from the current translation.

A reference below a local binder counts back from the end of the row's
prefix. Preserve upstream levels. Identify each local slot by its owner
and role, including the equation above a transparent value. Reject the
whole permutation on a missing dependency or an out-of-scope reference.
Check the mutation in the same scope as the body. The caller still has
to validate the resulting rows against its checkpoints or the kernel.
-}

-- | Prefer the previous kernel order if all dependencies still precede their users.
orderBindings :: Int -> [GlobalKey] -> [(GlobalKey, Binding)] -> [(GlobalKey, Binding)]
orderBindings _ [] rows = rows
orderBindings upstream previous rows
    | upstream < 0 || Map.size priorities /= length previous || Map.size origins /= length rows = rows
    | map fst proposed == map fst rows = rows
    | otherwise = fromMaybe rows (traverse move (prefixes proposed))
  where
    priorities = Map.fromList (zip previous [0 :: Int ..])
    proposed = sortOn (\(key, _) -> Map.findWithDefault (Map.size priorities) key priorities) rows
    prefixes xs = zip (scanl (\n row -> n + length (slots row)) 0 xs) xs
    origins = Map.fromList [(key, n) | (n, (key, _)) <- prefixes rows]
    targets = Map.fromList (zip (concatMap slots proposed) [0 ..])
    levels = IntMap.fromList (zip [0 ..] (concatMap slots rows))
    move (dest, (key, binding)) = do
        src <- Map.lookup key origins
        let offset i
                | i >= src = do
                    guard (i - src < upstream)
                    pure (dest + (i - src))
                | otherwise = do
                    slot <- IntMap.lookup (src - 1 - i) levels
                    level <- Map.lookup slot targets
                    guard (level < dest)
                    pure (dest - 1 - level)
        renamed <- renameBinding offset binding
        pure (key, renamed)

-- | Allocate slots in increasing level order, as in "DHCoreHost.Incremental".
slots :: (GlobalKey, Binding) -> [(GlobalKey, OhsSlotRef)]
slots (key, Binding _ ty expr transparent) = case ty of
    Left _ -> []
    Right _ | transparent, Right _ <- expr -> [(key, SlotVal), (key, SlotEq)]
    Right _ -> [(key, SlotVal)]

-- | Validate all free offsets. Rebuild only rows that actually change an index.
renameBinding :: (Int -> Maybe Int) -> Binding -> Maybe Binding
renameBinding _ row@Binding{bindingType = Left _} = Just row
renameBinding offset row@Binding{bindingType = Right ty, bindingExpr = expr} = do
    let collect bound x =
            let i = natToInt x - bound
             in CollectIntSet (if i < 0 then id else IntSet.insert i)
        changed = either (const Nothing) mutate expr
        scan e = runCollectIntSet (traverseVarsExpr collect 0 e)
        refs = runCollectIntSet (traverseVarsTy collect 0 ty) (foldr scan (foldr scan IntSet.empty changed) expr)
    offsets <- traverse offset (IntMap.fromSet id refs)
    if IntMap.null (IntMap.filterWithKey (/=) offsets)
        then pure row
        else do
            let rename bound x
                    | i < 0 = Just x
                    | otherwise = do
                        j <- IntMap.lookup i offsets
                        guard (j >= 0 && j <= maxBound - bound)
                        pure (toNat (bound + j))
                  where
                    i = natToInt x - bound
                body = traverseVarsExpr rename 0
            ty' <- traverseVarsTy rename 0 ty
            expr' <- traverse body expr
            changed' <- traverse body changed
            guard (changed' == either (const Nothing) mutate expr')
            pure row{bindingType = Right ty', bindingExpr = expr'}

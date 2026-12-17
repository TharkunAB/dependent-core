{-# LANGUAGE PackageImports #-}

-- | Shared checks for the finite HOL observers.
module Inputs (Value (..), require, checkBundle, combDecision, closedSize, int, timed, validate) where

import Control.Monad (unless)
import DHCore.Dep.Sig (Con (MkCon), Decl (MkDecl), Slot (SField))
import DHCoreHost.Combinators
import DHCoreHost.OHS
import Data.Array.Unboxed (UArray, listArray, (!))
import Data.GPU.INet.Bridge
import Data.GPU.INet.CombLoader
import Data.GPU.INet.Compile (FExpr (..))
import Data.IntSet qualified as IntSet
import Data.Word (Word32)
import GHC.Clock (getMonotonicTimeNSec)
import System.Exit (die)
import Text.Printf (printf)
import "dependent-base" Data.Nat.Dependent (Nat (..))

-- | A Scott value given its constructor count, selected alternative and fields.
data Value = Value Int Int [Value]

-- | Report a failed observation.
require :: String -> Bool -> IO ()
require message ok = unless ok (die message)

-- | Encode a Scott value for the ordinary combinator compiler.
pack :: (Int -> a -> a) -> (a -> a -> a) -> (Int -> a) -> Value -> a
pack bind app var (Value arity tag args) =
    foldr bind (foldl app (var tag) (map (pack bind app var) args)) [0 .. arity - 1]

-- | Verify the retained constructor arities against the closed proof.
checkBundle :: FilePath -> [(String, String, [Int])] -> IO ()
checkBundle file expected = do
    artifact <- readOhsFile file >>= either die pure
    require "open or assumed bundle" $
        ohsKernelChecked artifact
            && null (ohsImportModules artifact)
            && null (ohsGlobalImports artifact)
            && all ((`elem` [OhsVerified, OhsTransparent]) . ohbStatus) (ohsBindings artifact)
    mapM_ (check (ohsDecls artifact)) (("GHC.Internal.Types", "Bool", [0, 0]) : expected)
  where
    check declarations (modName, name, counts) =
        require ("unexpected arities for " ++ modName ++ "." ++ name) $
            [map kept cs | DeclDef (DKTyCon m n []) (MkDecl [] cs) _ <- declarations, m == modName, n == name] == [map Just counts]
    kept (MkCon ss)
        | all field ss = Just (length ss)
        | otherwise = Nothing
    field SField{} = True
    field _ = False

-- | Apply a checked entry to Scott values in the ordinary combinator evaluator.
combDecision :: LoadedCombModule -> [Value] -> Either String Bool
combDecision loaded args = do
    let entry = "$ranked_hol_observe"
        root = lcmRoot loaded
        bindings = lcmDefs loaded
    unless (root `elem` map fst bindings && entry `notElem` map fst bindings) (Left "invalid combinator entry")
    recursive <- traverse (traverse decode) bindings
    terms <- traverse (compileOpt . pack LLam LApp LVar) args
    (value, n) <- readCombBool 100000 (CombModule entry ((entry, foldl CApp (CVar root) terms) : recursive))
    unless (n > 0) (Left "no combinator reductions")
    maybe (Left "non-Bool combinator outcome") Right value
  where
    decode (LCVar n) = Right (CVar n)
    decode (LCComb op) = case [basis | basis <- [minBound .. maxBound], show op == 'M' : show basis] of
        [basis] -> Right (CComb basis)
        _ -> Left "unknown pure combinator basis"
    decode (LCApp f a) = CApp <$> decode f <*> decode a
    decode _ = Left "unsupported non-pure combinator operation"

-- | Admit only finite terms with no reference or primitive operations.
closedSize :: FExpr -> IO Int
closedSize e = case e of
    FNum _ -> pure 1
    FVar _ -> pure 1
    FLam _ b -> (1 +) <$> closedSize b
    FApp a b -> binary a b
    FLet _ a b -> binary a b
    FPair a b -> binary a b
    _ -> die "expected a pure reference-free entry"
  where
    binary a b = (+) <$> ((1 +) <$> closedSize a) <*> closedSize b

-- | Convert a library counter to an unbounded host integer.
int :: Nat -> Integer
int Zero = 0
int (Succ n) = 1 + int n

-- | Reject malformed geometry before allocating arrays or starting the CPU reducer.
validate :: Int -> Integer -> FlatINet -> IO ()
validate count cap net = do
    let cells = fromInteger (int (fiNumCells net)) :: Int
    let book = fromInteger (int (fiBookEnd net)) :: Int
    let roots = map fromIntegral (fiRootCells net)
    let active = map fromIntegral (fiActive net)
    let live i = i >= book && i < cells
    require ("unsupported arena dimensions " ++ show (cells, cap, count)) $
        cells > 0
            && toInteger cells < cap
            && toInteger cells * 4 <= 4294967295
            && book < cells
            && int (fiMaxTmpl net) <= toInteger cells
            && length (fiTags net) == cells
            && length (fiPorts net) == 4 * cells
            && null (fiScalarCode net)
            && length roots == count
            && int (fiNumRoots net) == toInteger count
            && all live (roots ++ active)
            && IntSet.size (IntSet.fromList (roots ++ active)) == count + length active
    let tags = listArray (0, cells - 1) (fiTags net) :: UArray Int Word32
    let ports = listArray (0, 4 * cells - 1) (fiPorts net) :: UArray Int Word32
    let pair (a : b : rest) = ports ! (4 * a) == packEp (fromIntegral b) 0 && ports ! (4 * b) == packEp (fromIntegral a) 0 && pair rest
        pair [] = True
        pair [_] = False
    let arity t = if t == tagCon || t >= tagDupBase then 3 else 1
    let reciprocal p =
            let endpoint = ports ! p
                c = p `div` 4
                s = p `mod` 4
                t = tags ! c
                j = 4 * fromIntegral (epCell endpoint) + fromIntegral (epSlot endpoint)
             in s >= arity t
                    || endpoint == epNone
                    || (j >= 4 * book && j < 4 * cells && ports ! j == packEp (fromIntegral c) (fromIntegral s))
    require "unsupported roots or nonreciprocal wire" $
        length (filter (== tagRoot) (fiTags net)) == count
            && all (\r -> tags ! r == tagRoot) roots
            && pair active
            && all (\c -> let t = tags ! c in t /= tagRoot && t /= tagCon && t < tagDupBase || all reciprocal [4 * c .. 4 * c + 2]) [book .. cells - 1]

-- | Time the work forced by one observation.
timed :: String -> IO a -> IO a
timed label operation = do
    start <- getMonotonicTimeNSec
    result <- operation
    end <- getMonotonicTimeNSec
    printf "%s ms=%.6f\n" label (fromIntegral (end - start) / 1e6 :: Double)
    pure result

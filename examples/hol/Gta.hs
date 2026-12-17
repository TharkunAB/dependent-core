-- | Enumerate the finite HOL candidate grammar using CFTA.
module Main (main) where

import Control.Monad (unless)
import qualified Data.CFTA as F
import Data.CFTA.Term (Term (Node))
import Data.Functor.Identity (Identity (..))
import Data.Hashable (Hashable (..))
import Data.List (nub)
import System.Environment (getArgs)
import System.Exit (die)

-- | Nonterminals of the finite grammar.
data State = Start | Witness | Body | Pair | Negative | Positive | AtomState
    deriving (Eq, Ord, Show)

-- | Node labels in traversal order.
data Label = C1 | C0 | V0 | V1 | V2 | V3 | Query | Forall | Par | Neg | Pos
    deriving (Eq, Ord, Show, Enum)

instance Hashable Label where
    hashWithSalt salt = hashWithSalt salt . fromEnum

-- | Condition on a witness.
data Scope = Unrestricted | Scoped Int

-- | Constants and variable leaves.
atoms :: [Label]
atoms = [C1, C0, V0, V1, V2, V3]

-- | Decode a leaf to its source index.
atomCode :: Term Label -> Maybe Int
atomCode (Node label []) | label `elem` atoms = Just (fromEnum label - 2)
atomCode _ = Nothing

-- | Enforce scope before admitting a witness.
admit :: State -> F.Transition State Label Scope -> Term Label -> Identity Bool
admit _ transition term = pure $ case (F.transitionConstraint transition, term) of
    (Unrestricted, _) -> True
    (Scoped depth, Node Query [w, _]) -> maybe False (< depth) (atomCode w)
    (Scoped _, _) -> False

-- | Construct a candidate grammar at the given depth.
grammar :: Int -> Either (F.FTAError State) (F.FTA State Label Scope)
grammar bound =
    F.mkFTA
        Start
        [ (Start, [F.Transition Query [Witness, Body] (Scoped bound)])
        , (Witness, map (\a -> plain a []) atoms)
        , (Body, [plain Forall [Pair]])
        , (Pair, [plain Par [Negative, Positive]])
        , (Negative, [plain Neg [AtomState]])
        , (Positive, [plain Pos [AtomState]])
        , (AtomState, map (\a -> plain a []) atoms)
        ]
  where
    plain label children = F.Transition label children Unrestricted

-- | Read a candidate without performing substitution.
decode :: Term Label -> Maybe (Int, Int, Int)
decode (Node Query [w, Node Forall [Node Par [Node Neg [a], Node Pos [b]]]]) =
    (,,) <$> atomCode w <*> atomCode a <*> atomCode b
decode _ = Nothing

-- | Enumerate the chosen grammar and check its size.
main :: IO ()
main = do
    args <- getArgs
    bound <- case args of
        [] -> pure 2
        ["changed-scope"] -> pure 1
        _ -> die "expected no arguments or changed-scope"
    graph <- either (die . show) pure (grammar bound)
    let candidates depth = runIdentity (F.termsUpToM admit depth graph)
    unless (null (candidates 3)) (die "query admitted before its full depth")
    rows <- maybe (die "grammar produced a malformed query") pure (traverse decode (candidates 4))
    unless (length rows == length (nub rows) && length rows == (bound + 2) * 36) (die "grammar cardinality")
    mapM_ print rows

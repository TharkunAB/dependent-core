{-# LANGUAGE DependentTypes #-}

-- | Patterns for saturated type-family equations.
module DHCore.Dep.Family.Pattern (ParamPat (..), FamilyPat (..), FamilyMode (..)) where

import DHCore.Dep.Family.RegistryToken (LinkedRegistryToken)
import DHCore.Dep.Syntax (MatchFlag, TermMode)
import Data.Nat.Dependent (Nat)
import GHC.List (List)

{- | Binder-free type parameter inside a promoted family pattern.
Each 'PVar' refers to a capture variable in the rule telescope.
-}
data ParamPat
    = PVar Nat
    | PCon Nat (List ParamPat)
    | PApp ParamPat ParamPat
    | PArr TermMode ParamPat ParamPat ParamPat ParamPat
    | PMatch MatchFlag
    | PMultOne
    | PMultMany
    | PFam Nat (List ParamPat)
    | PPromoted Nat Nat (List ParamPat) (List ParamPat)
    deriving (Eq, Show)

{- | One argument pattern in a type-family equation.
Each 'Capture' binds a distinct variable; the rightmost capture has index zero.
Each 'Repeat' reuses an existing capture variable by its de Bruijn index in the
branch telescope.
-}
data FamilyPat
    = Capture
    | Repeat Nat
    | Constructor Nat (List FamilyPat)
    | Promoted Nat Nat (List ParamPat) (List FamilyPat)
    deriving (Eq, Show)

-- | Open equations are disjoint. Closed equations use declaration order.
data FamilyMode
    = OpenEquations
    | ClosedEquations
    | -- | An authenticated open registry with no executable equations.
      RegisteredNeutral LinkedRegistryToken
    deriving (Eq, Show)

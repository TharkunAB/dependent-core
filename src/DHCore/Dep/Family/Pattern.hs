{-# LANGUAGE DependentTypes #-}

-- | Patterns for saturated type-family equations.
module DHCore.Dep.Family.Pattern (
    ExSlotTag (..),
    GadtSlotPat (..),
    ParamPat (..),
    FamilyPat (..),
    FamilyMode (..),
    exSlotTag (..),
    gadtSlotOrder (..),
) where

import DHCore.Dep.Family.RegistryToken (LinkedRegistryToken)
import DHCore.Dep.Syntax (MatchFlag, SlotTag (..), TermMode)
import Data.Nat.Dependent (Nat)
import GHC.List (List)

-- | Kind-class tag of an existential slot inside a promoted GADT pattern.
data ExSlotTag
    = ExTagTy
    | ExTagTyK
    | ExTagTyArr
    deriving (Eq, Show)

{- | One constructor slot pattern inside a promoted GADT family pattern, in
declaration telescope order.
-}
data GadtSlotPat
    = GSlotEx ExSlotTag FamilyPat
    | GSlotEq ParamPat
    | GSlotField FamilyPat
    deriving (Eq, Show)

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
    | PromotedGadt Nat Nat (List ParamPat) (List GadtSlotPat)
    deriving (Eq, Show)

-- | Map an existential slot tag to its constructor 'SlotTag'.
exSlotTag :: ExSlotTag -> SlotTag
exSlotTag ExTagTy = TagTy
exSlotTag ExTagTyK = TagTyK
exSlotTag ExTagTyArr = TagTyArr

-- | Reconstruct the declaration slot order of a promoted GADT pattern.
gadtSlotOrder :: List GadtSlotPat -> List SlotTag
gadtSlotOrder [] = []
gadtSlotOrder (GSlotEx tag _ : ss) = exSlotTag tag : gadtSlotOrder ss
gadtSlotOrder (GSlotEq _ : ss) = TagCo : gadtSlotOrder ss
gadtSlotOrder (GSlotField _ : ss) = TagTm : gadtSlotOrder ss

-- | Open equations are disjoint. Closed equations use declaration order.
data FamilyMode
    = OpenEquations
    | ClosedEquations
    | -- | An authenticated open registry with no executable equations.
      RegisteredNeutral LinkedRegistryToken
    deriving (Eq, Show)

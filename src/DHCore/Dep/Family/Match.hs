{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Family pattern matches and rigid mismatches on erased nominal spines.
module DHCore.Dep.Family.Match (
    MatchU (..),
    MatchesU (..),
    MatchGadtSlotsU (..),
    MissU (..),
    MissesU (..),
    MissGadtSlotsU (..),
) where

import DHCore.Dep.Family.Pattern
import DHCore.Dep.Sig (Is (..))
import DHCore.Dep.Untyped
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (Succ))
import Data.Nat.Order.Dependent (Neq)
import Data.Type.Equality.Dependent ((:~:))
import GHC.List (List)

-- | Match one pattern and prepend its leaves to the capture suffix.
type MatchU :: FamilyPat -> U -> List U -> List U -> Type
data MatchU p u suf env where
    MatchCapture :: MatchU Capture u suf (u : suf)
    MatchRepeat :: MatchU (Repeat x) u suf suf
    MatchCon :: Is args -> uConSpine u :~: IsUConSpine d args -> MatchesU ps args suf env -> MatchU (Constructor d ps) u suf env
    MatchPromoted :: MatchesU ps args suf env -> MatchU (Promoted d i tvs ps) (UCon (Succ d) i args) suf env
    MatchPromotedGadt :: MatchGadtSlotsU ss args suf env -> MatchU (PromotedGadt d i ts ss) (UCon (Succ d) i args) suf env

-- | Match equally long lists and prepend each pattern's captures in turn.
type MatchesU :: List FamilyPat -> List U -> List U -> List U -> Type
data MatchesU ps us suf env where
    MatchNil :: MatchesU [] [] suf suf
    MatchCons :: Is mid -> MatchU p u suf mid -> MatchesU ps us mid env -> MatchesU (p : ps) (u : us) suf env

-- | Match promoted GADT slot patterns against erased constructor arguments in slot order.
type MatchGadtSlotsU :: List GadtSlotPat -> List U -> List U -> List U -> Type
data MatchGadtSlotsU ss us suf env where
    MatchGadtNil :: MatchGadtSlotsU [] [] suf suf
    MatchGadtEx :: Is mid -> MatchU p u suf mid -> MatchGadtSlotsU ss us mid env -> MatchGadtSlotsU (GSlotEx tag p : ss) (u : us) suf env
    MatchGadtEq :: MatchGadtSlotsU ss us suf env -> MatchGadtSlotsU (GSlotEq ep : ss) (u : us) suf env
    MatchGadtField :: Is mid -> MatchU p u suf mid -> MatchGadtSlotsU ss us mid env -> MatchGadtSlotsU (GSlotField p : ss) (u : us) suf env

-- | A mismatch identifies unequal nominal constructor heads at a shared position.
type MissU :: FamilyPat -> U -> Type
data MissU p u where
    MissHead :: Is args -> uConSpine u :~: IsUConSpine e args -> Neq d e -> MissU (Constructor d ps) u
    MissBelow :: Is args -> uConSpine u :~: IsUConSpine d args -> MissesU ps args -> MissU (Constructor d ps) u
    MissPromotedDecl :: Neq d e -> MissU (Promoted d i tvs ps) (UCon (Succ e) j args)
    MissPromotedTag :: Neq i j -> MissU (Promoted d i tvs ps) (UCon (Succ d) j args)
    MissPromotedBelow :: MissesU ps args -> MissU (Promoted d i tvs ps) (UCon (Succ d) i args)
    MissPromotedGadtDecl :: Neq d e -> MissU (PromotedGadt d i ts ss) (UCon (Succ e) j args)
    MissPromotedGadtTag :: Neq i j -> MissU (PromotedGadt d i ts ss) (UCon (Succ d) j args)
    MissPromotedGadtBelow :: MissGadtSlotsU ss args -> MissU (PromotedGadt d i ts ss) (UCon (Succ d) i args)

-- | A rigid mismatch in a vector of known arguments.
type MissesU :: List FamilyPat -> List U -> Type
data MissesU ps us where
    MissHere :: MissU p u -> MissesU (p : ps) (u : us)
    MissThere :: MissesU ps us -> MissesU (p : ps) (u : us)

-- | A rigid mismatch inside a promoted GADT slot list.
type MissGadtSlotsU :: List GadtSlotPat -> List U -> Type
data MissGadtSlotsU ss us where
    MissGadtExHere :: MissU p u -> MissGadtSlotsU (GSlotEx tag p : ss) (u : us)
    MissGadtFieldHere :: MissU p u -> MissGadtSlotsU (GSlotField p : ss) (u : us)
    MissGadtThere :: MissGadtSlotsU ss us -> MissGadtSlotsU (s : ss) (u : us)

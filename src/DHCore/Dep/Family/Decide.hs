{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Compute captures and rigid mismatches, and connect the results to their evidence.
module DHCore.Dep.Family.Decide (
    capturesUs (..),
    excludesUs (..),
    MatchAnswer (..),
    MissAnswer (..),
    matchingUs,
    excludingUs,
    reflectsMatches,
    reflectsMisses,
    matchExcludesNone,
) where

import DHCore.Dep.Family.Match
import DHCore.Dep.Family.Pattern
import DHCore.Dep.Sig (Is (..))
import DHCore.Dep.Untyped
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), eqNat (..))
import Data.Nat.Dependent.Properties (eqNatRefl)
import Data.Nat.Order.Dependent (Neq (..), invLTSucc, ltSucc, ltZeroSucc)
import Data.Type.Equality.Dependent (Inspect (..), inspect, (:~:) (Refl))
import GHC.List (List)

-- | Return the environment exactly when each argument matches its pattern.
capturesUs :: List FamilyPat -> List U -> List U -> Maybe (List U)
capturesUs [] [] suf = Just suf
capturesUs (p : ps) (u : us) suf = continueMatch ps us (capturesU p u suf)
capturesUs [] (_ : _) _ = Nothing
capturesUs (_ : _) [] _ = Nothing

-- | Match the remaining arguments after the current pattern succeeds.
continueMatch :: List FamilyPat -> List U -> Maybe (List U) -> Maybe (List U)
continueMatch _ _ Nothing = Nothing
continueMatch ps us (Just mid) = capturesUs ps us mid

-- | A visible promoted head uses the declaration namespace of 'UCon'.
data PromotedHead = NoPromotedHead | IsPromotedHead Nat Nat (List U)

promotedHead :: U -> PromotedHead
promotedHead (UCon (Succ d) i args) = IsPromotedHead d i args
promotedHead _ = NoPromotedHead

type PromotedHeadOf :: U -> PromotedHead -> Type
data PromotedHeadOf u head where
    UnknownPromotion :: PromotedHeadOf u NoPromotedHead
    KnownPromotion :: PromotedHeadOf (UCon (Succ d) i args) (IsPromotedHead d i args)

-- | A known head exposes the exact erased term and its field vector.
promotedHeadOf :: foreach (u :: U) -> PromotedHeadOf u (promotedHead u)
promotedHeadOf (UCon (Succ _) _ _) = KnownPromotion
promotedHeadOf (UCon Zero _ _) = UnknownPromotion
promotedHeadOf (UVar _) = UnknownPromotion
promotedHeadOf (UVisibility _) = UnknownPromotion
promotedHeadOf (ULit _) = UnknownPromotion
promotedHeadOf (ULam _) = UnknownPromotion
promotedHeadOf (UPack _ _) = UnknownPromotion
promotedHeadOf (UOpen _ _) = UnknownPromotion
promotedHeadOf (UApp _ _) = UnknownPromotion
promotedHeadOf (UNode _ _ _) = UnknownPromotion
promotedHeadOf (UTyApp _ _) = UnknownPromotion
promotedHeadOf (UBind _) = UnknownPromotion
promotedHeadOf (UNom _) = UnknownPromotion
promotedHeadOf (UCase _ _) = UnknownPromotion
promotedHeadOf (UCaseLit _ _ _ _) = UnknownPromotion
promotedHeadOf (UCaseR _ _) = UnknownPromotion
promotedHeadOf (UIntAdd _ _ _) = UnknownPromotion
promotedHeadOf (UPrimOp1 _ _ _) = UnknownPromotion
promotedHeadOf (UPrimOp2 _ _ _ _) = UnknownPromotion
promotedHeadOf (UUSum _ _) = UnknownPromotion
promotedHeadOf (UCaseUSum _ _) = UnknownPromotion
promotedHeadOf (UFam _ _) = UnknownPromotion
promotedHeadOf (UFix _) = UnknownPromotion

capturesU :: FamilyPat -> U -> List U -> Maybe (List U)
capturesU Capture u suf = Just (u : suf)
capturesU (Repeat _) _ suf = Just suf
capturesU (Constructor d ps) u suf = spineMatch d ps suf (uConSpine u)
capturesU (Promoted d i _ ps) u suf = promotedMatch d i ps suf (promotedHead u)
capturesU (PromotedGadt d i _ ss) u suf = promotedGadtMatch d i ss suf (promotedHead u)

promotedMatch :: Nat -> Nat -> List FamilyPat -> List U -> PromotedHead -> Maybe (List U)
promotedMatch _ _ _ _ NoPromotedHead = Nothing
promotedMatch d i ps suf (IsPromotedHead e j args) =
    whenSame (eqNat d e) (whenSame (eqNat i j) (capturesUs ps args suf))

promotedGadtMatch :: Nat -> Nat -> List GadtSlotPat -> List U -> PromotedHead -> Maybe (List U)
promotedGadtMatch _ _ _ _ NoPromotedHead = Nothing
promotedGadtMatch d i ss suf (IsPromotedHead e j args) =
    whenSame (eqNat d e) (whenSame (eqNat i j) (capturesGadtSlots ss args suf))

capturesGadtSlots :: List GadtSlotPat -> List U -> List U -> Maybe (List U)
capturesGadtSlots [] [] suf = Just suf
capturesGadtSlots [] (_ : _) _ = Nothing
capturesGadtSlots (_ : _) [] _ = Nothing
capturesGadtSlots (GSlotEx _ p : ss) (u : us) suf = continueMatchGadt ss us (capturesU p u suf)
capturesGadtSlots (GSlotEq _ : ss) (_ : us) suf = capturesGadtSlots ss us suf
capturesGadtSlots (GSlotField p : ss) (u : us) suf = continueMatchGadt ss us (capturesU p u suf)

continueMatchGadt :: List GadtSlotPat -> List U -> Maybe (List U) -> Maybe (List U)
continueMatchGadt _ _ Nothing = Nothing
continueMatchGadt ss us (Just mid) = capturesGadtSlots ss us mid

spineMatch :: Nat -> List FamilyPat -> List U -> UConSpine -> Maybe (List U)
spineMatch _ _ _ NoUConSpine = Nothing
spineMatch d ps suf (IsUConSpine e args) = whenSame (eqNat d e) (capturesUs ps args suf)

whenSame :: Bool -> Maybe (List U) -> Maybe (List U)
whenSame False _ = Nothing
whenSame True m = m

-- | An observed disagreement at any generative constructor rules out a branch.
excludesUs :: List FamilyPat -> List U -> Bool
excludesUs (p : ps) (u : us) = eitherMiss (excludesU p u) (excludesUs ps us)
excludesUs [] _ = False
excludesUs (_ : _) [] = False

eitherMiss :: Bool -> Bool -> Bool
eitherMiss True _ = True
eitherMiss False b = b

excludesU :: FamilyPat -> U -> Bool
excludesU Capture _ = False
excludesU (Repeat _) _ = False
excludesU (Constructor d ps) u = spineMiss d ps (uConSpine u)
excludesU (Promoted d i _ ps) u = promotedMiss d i ps (promotedHead u)
excludesU (PromotedGadt d i _ ss) u = promotedGadtMiss d i ss (promotedHead u)

promotedMiss :: Nat -> Nat -> List FamilyPat -> PromotedHead -> Bool
promotedMiss _ _ _ NoPromotedHead = False
promotedMiss d i ps (IsPromotedHead e j args) =
    atHead (eqNat d e) (atHead (eqNat i j) (excludesUs ps args))

promotedGadtMiss :: Nat -> Nat -> List GadtSlotPat -> PromotedHead -> Bool
promotedGadtMiss _ _ _ NoPromotedHead = False
promotedGadtMiss d i ss (IsPromotedHead e j args) =
    atHead (eqNat d e) (atHead (eqNat i j) (excludesGadtSlots ss args))

excludesGadtSlots :: List GadtSlotPat -> List U -> Bool
excludesGadtSlots [] _ = False
excludesGadtSlots (_ : _) [] = False
excludesGadtSlots (GSlotEx _ p : ss) (u : us) = eitherMiss (excludesU p u) (excludesGadtSlots ss us)
excludesGadtSlots (GSlotEq _ : ss) (_ : us) = excludesGadtSlots ss us
excludesGadtSlots (GSlotField p : ss) (u : us) = eitherMiss (excludesU p u) (excludesGadtSlots ss us)

spineMiss :: Nat -> List FamilyPat -> UConSpine -> Bool
spineMiss _ _ NoUConSpine = False
spineMiss d ps (IsUConSpine e args) = atHead (eqNat d e) (excludesUs ps args)

atHead :: Bool -> Bool -> Bool
atHead True sub = sub
atHead False _ = True

-- | A computed capture vector together with a proof of its match.
type MatchAnswer :: (List U -> Type) -> Maybe (List U) -> Type
data MatchAnswer proof xs where
    NoCapture :: MatchAnswer proof Nothing
    HasCapture :: Is env -> proof env -> MatchAnswer proof (Just env)

-- | A positive disagreement result supplies the path to the rigid heads.
type MissAnswer :: Type -> Bool -> Type
data MissAnswer proof flag where
    NoClash :: MissAnswer proof False
    HasClash :: proof -> MissAnswer proof True

data Heads (d :: Nat) (e :: Nat) (b :: Bool) where
    SameHead :: Heads d d True
    OtherHead :: Neq d e -> Heads d e False

heads :: foreach (d :: Nat) (e :: Nat) -> Heads d e (eqNat d e)
heads Zero Zero = SameHead
heads Zero (Succ _) = OtherHead (NeqLt ltZeroSucc)
heads (Succ _) Zero = OtherHead (NeqGt ltZeroSucc)
heads (Succ d) (Succ e) = case heads d e of
    SameHead -> SameHead
    OtherHead (NeqLt p) -> OtherHead (NeqLt (ltSucc p))
    OtherHead (NeqGt p) -> OtherHead (NeqGt (ltSucc p))

matchingU :: foreach (p :: FamilyPat) (u :: U) (suf :: List U) -> MatchAnswer (MatchU p u suf) (capturesU p u suf)
matchingU Capture u suf = HasCapture (Is (u : suf)) MatchCapture
matchingU (Repeat _) _ suf = HasCapture (Is suf) MatchRepeat
matchingU (Constructor d ps) u suf = case inspect uConSpine u of
    Reveal NoUConSpine Refl -> NoCapture
    Reveal (IsUConSpine e args) Refl -> case heads d e of
        OtherHead _ -> NoCapture
        SameHead -> case matchingUs ps args suf of
            NoCapture -> NoCapture
            HasCapture env m -> HasCapture env (MatchCon (Is args) Refl m)
matchingU (Promoted d i _ ps) u suf = case promotedHeadOf u of
    UnknownPromotion -> NoCapture
    KnownPromotion -> case u of
        UCon (Succ e) j args -> case heads d e of
            OtherHead _ -> NoCapture
            SameHead -> case heads i j of
                OtherHead _ -> NoCapture
                SameHead -> case matchingUs ps args suf of
                    NoCapture -> NoCapture
                    HasCapture env m -> HasCapture env (MatchPromoted m)
matchingU (PromotedGadt d i _ ss) u suf = case promotedHeadOf u of
    UnknownPromotion -> NoCapture
    KnownPromotion -> case u of
        UCon (Succ e) j args -> case heads d e of
            OtherHead _ -> NoCapture
            SameHead -> case heads i j of
                OtherHead _ -> NoCapture
                SameHead -> case matchingGadtSlots ss args suf of
                    NoCapture -> NoCapture
                    HasCapture env m -> HasCapture env (MatchPromotedGadt m)

matchingGadtSlots ::
    foreach (ss :: List GadtSlotPat) (us :: List U) (suf :: List U) ->
    MatchAnswer (MatchGadtSlotsU ss us suf) (capturesGadtSlots ss us suf)
matchingGadtSlots [] [] suf = HasCapture (Is suf) MatchGadtNil
matchingGadtSlots [] (_ : _) _ = NoCapture
matchingGadtSlots (_ : _) [] _ = NoCapture
matchingGadtSlots (GSlotEx _ p : ss) (u : us) suf = case matchingU p u suf of
    NoCapture -> NoCapture
    HasCapture (Is mid) m -> case matchingGadtSlots ss us mid of
        NoCapture -> NoCapture
        HasCapture env rest -> HasCapture env (MatchGadtEx (Is mid) m rest)
matchingGadtSlots (GSlotEq _ : ss) (_ : us) suf = case matchingGadtSlots ss us suf of
    NoCapture -> NoCapture
    HasCapture env rest -> HasCapture env (MatchGadtEq rest)
matchingGadtSlots (GSlotField p : ss) (u : us) suf = case matchingU p u suf of
    NoCapture -> NoCapture
    HasCapture (Is mid) m -> case matchingGadtSlots ss us mid of
        NoCapture -> NoCapture
        HasCapture env rest -> HasCapture env (MatchGadtField (Is mid) m rest)

matchingUs :: foreach (ps :: List FamilyPat) (us :: List U) (suf :: List U) -> MatchAnswer (MatchesU ps us suf) (capturesUs ps us suf)
matchingUs [] [] suf = HasCapture (Is suf) MatchNil
matchingUs [] (_ : _) _ = NoCapture
matchingUs (_ : _) [] _ = NoCapture
matchingUs (p : ps) (u : us) suf = case matchingU p u suf of
    NoCapture -> NoCapture
    HasCapture (Is mid) m -> case matchingUs ps us mid of
        NoCapture -> NoCapture
        HasCapture env rest -> HasCapture env (MatchCons (Is mid) m rest)

excludingU :: foreach (p :: FamilyPat) (u :: U) -> MissAnswer (MissU p u) (excludesU p u)
excludingU Capture _ = NoClash
excludingU (Repeat _) _ = NoClash
excludingU (Constructor d ps) u = case inspect uConSpine u of
    Reveal NoUConSpine Refl -> NoClash
    Reveal (IsUConSpine e args) Refl -> case heads d e of
        OtherHead neq -> HasClash (MissHead (Is args) Refl neq)
        SameHead -> case excludingUs ps args of
            NoClash -> NoClash
            HasClash m -> HasClash (MissBelow (Is args) Refl m)
excludingU (Promoted d i _ ps) u = case promotedHeadOf u of
    UnknownPromotion -> NoClash
    KnownPromotion -> case u of
        UCon (Succ e) j args -> case heads d e of
            OtherHead neq -> HasClash (MissPromotedDecl neq)
            SameHead -> case heads i j of
                OtherHead neq -> HasClash (MissPromotedTag neq)
                SameHead -> case excludingUs ps args of
                    NoClash -> NoClash
                    HasClash m -> HasClash (MissPromotedBelow m)
excludingU (PromotedGadt d i _ ss) u = case promotedHeadOf u of
    UnknownPromotion -> NoClash
    KnownPromotion -> case u of
        UCon (Succ e) j args -> case heads d e of
            OtherHead neq -> HasClash (MissPromotedGadtDecl neq)
            SameHead -> case heads i j of
                OtherHead neq -> HasClash (MissPromotedGadtTag neq)
                SameHead -> case excludingGadtSlots ss args of
                    NoClash -> NoClash
                    HasClash m -> HasClash (MissPromotedGadtBelow m)

excludingGadtSlots :: foreach (ss :: List GadtSlotPat) (us :: List U) -> MissAnswer (MissGadtSlotsU ss us) (excludesGadtSlots ss us)
excludingGadtSlots [] _ = NoClash
excludingGadtSlots (_ : _) [] = NoClash
excludingGadtSlots (GSlotEx _ p : ss) (u : us) = case excludingU p u of
    HasClash m -> HasClash (MissGadtExHere m)
    NoClash -> case excludingGadtSlots ss us of
        HasClash m -> HasClash (MissGadtThere m)
        NoClash -> NoClash
excludingGadtSlots (GSlotEq _ : ss) (_ : us) = case excludingGadtSlots ss us of
    HasClash m -> HasClash (MissGadtThere m)
    NoClash -> NoClash
excludingGadtSlots (GSlotField p : ss) (u : us) = case excludingU p u of
    HasClash m -> HasClash (MissGadtFieldHere m)
    NoClash -> case excludingGadtSlots ss us of
        HasClash m -> HasClash (MissGadtThere m)
        NoClash -> NoClash

excludingUs :: foreach (ps :: List FamilyPat) (us :: List U) -> MissAnswer (MissesU ps us) (excludesUs ps us)
excludingUs [] _ = NoClash
excludingUs (_ : _) [] = NoClash
excludingUs (p : ps) (u : us) = case excludingU p u of
    HasClash m -> HasClash (MissHere m)
    NoClash -> case excludingUs ps us of
        HasClash m -> HasClash (MissThere m)
        NoClash -> NoClash

reflectsMatch :: foreach (p :: FamilyPat) (u :: U) (suf :: List U) -> MatchU p u suf env -> capturesU p u suf :~: Just env
reflectsMatch Capture _ _ MatchCapture = Refl
reflectsMatch (Repeat _) _ _ MatchRepeat = Refl
reflectsMatch (Constructor d ps) _ suf (MatchCon (Is args) Refl m) = case eqNatRefl d of
    Refl -> reflectsMatches ps args suf m
reflectsMatch (Promoted d i _ ps) (UCon (Succ _) _ args) suf (MatchPromoted m) = case eqNatRefl d of
    Refl -> case eqNatRefl i of
        Refl -> reflectsMatches ps args suf m
reflectsMatch (PromotedGadt d i _ ss) (UCon (Succ _) _ args) suf (MatchPromotedGadt m) = case eqNatRefl d of
    Refl -> case eqNatRefl i of
        Refl -> reflectsMatchGadtSlots ss args suf m

reflectsMatchGadtSlots ::
    foreach (ss :: List GadtSlotPat) (us :: List U) (suf :: List U) ->
    MatchGadtSlotsU ss us suf env ->
    capturesGadtSlots ss us suf :~: Just env
reflectsMatchGadtSlots [] [] _ MatchGadtNil = Refl
reflectsMatchGadtSlots (GSlotEx _ p : ss) (u : us) suf (MatchGadtEx (Is mid) m ms) = case reflectsMatch p u suf m of
    Refl -> reflectsMatchGadtSlots ss us mid ms
reflectsMatchGadtSlots (GSlotEq _ : ss) (_ : us) suf (MatchGadtEq ms) =
    reflectsMatchGadtSlots ss us suf ms
reflectsMatchGadtSlots (GSlotField p : ss) (u : us) suf (MatchGadtField (Is mid) m ms) = case reflectsMatch p u suf m of
    Refl -> reflectsMatchGadtSlots ss us mid ms

-- | Every matching derivation returns the same ordered environment.
reflectsMatches :: foreach (ps :: List FamilyPat) (us :: List U) (suf :: List U) -> MatchesU ps us suf env -> capturesUs ps us suf :~: Just env
reflectsMatches [] [] _ MatchNil = Refl
reflectsMatches (p : ps) (u : us) suf (MatchCons (Is mid) m ms) = case reflectsMatch p u suf m of
    Refl -> reflectsMatches ps us mid ms

different :: foreach (d :: Nat) (e :: Nat) -> Neq d e -> eqNat d e :~: False
different Zero (Succ _) _ = Refl
different (Succ _) Zero _ = Refl
different Zero Zero (NeqLt p) = case p of {}
different Zero Zero (NeqGt p) = case p of {}
different (Succ d) (Succ e) (NeqLt p) = different d e (NeqLt (invLTSucc p))
different (Succ d) (Succ e) (NeqGt p) = different d e (NeqGt (invLTSucc p))

reflectsMiss :: foreach (p :: FamilyPat) (u :: U) -> MissU p u -> excludesU p u :~: True
reflectsMiss (Constructor d _) u (MissHead _ eq neq) = case inspect uConSpine u of
    Reveal (IsUConSpine e _) Refl -> case eq of
        Refl -> case different d e neq of Refl -> Refl
    Reveal NoUConSpine Refl -> case eq of {}
reflectsMiss (Constructor d ps) _ (MissBelow (Is args) Refl m) = case eqNatRefl d of
    Refl -> reflectsMisses ps args m
reflectsMiss (Promoted d _ _ _) (UCon (Succ e) _ _) (MissPromotedDecl neq) = case different d e neq of
    Refl -> Refl
reflectsMiss (Promoted d i _ _) (UCon (Succ _) j _) (MissPromotedTag neq) = case eqNatRefl d of
    Refl -> case different i j neq of
        Refl -> Refl
reflectsMiss (Promoted d i _ ps) (UCon (Succ _) _ args) (MissPromotedBelow m) = case eqNatRefl d of
    Refl -> case eqNatRefl i of
        Refl -> reflectsMisses ps args m
reflectsMiss (PromotedGadt d _ _ _) (UCon (Succ e) _ _) (MissPromotedGadtDecl neq) = case different d e neq of
    Refl -> Refl
reflectsMiss (PromotedGadt d i _ _) (UCon (Succ _) j _) (MissPromotedGadtTag neq) = case eqNatRefl d of
    Refl -> case different i j neq of
        Refl -> Refl
reflectsMiss (PromotedGadt d i _ ss) (UCon (Succ _) _ args) (MissPromotedGadtBelow m) = case eqNatRefl d of
    Refl -> case eqNatRefl i of
        Refl -> reflectsMissGadtSlots ss args m

reflectsMissGadtSlots :: foreach (ss :: List GadtSlotPat) (us :: List U) -> MissGadtSlotsU ss us -> excludesGadtSlots ss us :~: True
reflectsMissGadtSlots (GSlotEx _ p : _) (u : _) (MissGadtExHere m) = case reflectsMiss p u m of Refl -> Refl
reflectsMissGadtSlots (GSlotField p : _) (u : _) (MissGadtFieldHere m) = case reflectsMiss p u m of Refl -> Refl
reflectsMissGadtSlots (GSlotEx _ p : ss) (u : us) (MissGadtThere m) = case reflectsMissGadtSlots ss us m of
    Refl -> case excludingU p u of
        NoClash -> Refl
        HasClash _ -> Refl
reflectsMissGadtSlots (GSlotEq _ : ss) (_ : us) (MissGadtThere m) = reflectsMissGadtSlots ss us m
reflectsMissGadtSlots (GSlotField p : ss) (u : us) (MissGadtThere m) = case reflectsMissGadtSlots ss us m of
    Refl -> case excludingU p u of
        NoClash -> Refl
        HasClash _ -> Refl

-- | Every rigid mismatch persists in the Boolean decision.
reflectsMisses :: foreach (ps :: List FamilyPat) (us :: List U) -> MissesU ps us -> excludesUs ps us :~: True
reflectsMisses (p : _) (u : _) (MissHere m) = case reflectsMiss p u m of Refl -> Refl
reflectsMisses (p : ps) (u : us) (MissThere m) = case reflectsMisses ps us m of
    Refl -> case excludingU p u of
        NoClash -> Refl
        HasClash _ -> Refl

noMiss :: foreach (p :: FamilyPat) (u :: U) -> MatchU p u suf env -> excludesU p u :~: False
noMiss Capture _ MatchCapture = Refl
noMiss (Repeat _) _ MatchRepeat = Refl
noMiss (Constructor d ps) _ (MatchCon (Is args) Refl m) = case eqNatRefl d of
    Refl -> matchExcludesNone ps args m
noMiss (Promoted d i _ ps) (UCon (Succ _) _ args) (MatchPromoted m) = case eqNatRefl d of
    Refl -> case eqNatRefl i of
        Refl -> matchExcludesNone ps args m
noMiss (PromotedGadt d i _ ss) (UCon (Succ _) _ args) (MatchPromotedGadt m) = case eqNatRefl d of
    Refl -> case eqNatRefl i of
        Refl -> matchGadtSlotsExcludesNone ss args m

matchGadtSlotsExcludesNone :: foreach (ss :: List GadtSlotPat) (us :: List U) -> MatchGadtSlotsU ss us suf env -> excludesGadtSlots ss us :~: False
matchGadtSlotsExcludesNone [] [] MatchGadtNil = Refl
matchGadtSlotsExcludesNone (GSlotEx _ p : ss) (u : us) (MatchGadtEx _ m ms) = case noMiss p u m of
    Refl -> matchGadtSlotsExcludesNone ss us ms
matchGadtSlotsExcludesNone (GSlotEq _ : ss) (_ : us) (MatchGadtEq ms) =
    matchGadtSlotsExcludesNone ss us ms
matchGadtSlotsExcludesNone (GSlotField p : ss) (u : us) (MatchGadtField _ m ms) = case noMiss p u m of
    Refl -> matchGadtSlotsExcludesNone ss us ms

-- | A successful match has no rigid mismatch in any of its arguments.
matchExcludesNone :: foreach (ps :: List FamilyPat) (us :: List U) -> MatchesU ps us suf env -> excludesUs ps us :~: False
matchExcludesNone [] [] MatchNil = Refl
matchExcludesNone (p : ps) (u : us) (MatchCons _ m ms) = case noMiss p u m of
    Refl -> matchExcludesNone ps us ms

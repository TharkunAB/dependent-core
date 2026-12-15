{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# OPTIONS_GHC -Wall -Werror -Werror=incomplete-patterns #-}

-- | Agreement between the tier of a lambda binder and its saturated usage.
module DHCore.Dep.Linear.TierUsage (
    permUsageAllowed (..),
    permUsageToInPermWeak,
    permUsageToInPermContr,
    binderUsageAllowed,
    binderOkToUsage,
    binderUsageToOk,
    classifiedBinderUsage,
) where

import DHCore.Dep.Adjoint.Mode (tierToPerm (..))
import DHCore.Dep.Hilbert.Substructural (BinderOk (..), InTier (..))
import DHCore.Dep.Hilbert.SubstructuralSyntax (countFreeP (..))
import DHCore.Dep.Linear.Mult (Mult (..), Usage (..), countUsage (..))
import Data.Logic.Adjoint.Mode.Dependent (InPerm (..), StructPerm (..), StructRule (..))
import Data.Logic.Hilbert.Dependent (PTerm (..), Tier (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))

{- Note [Binder tiers and saturated usage]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A zero count needs weakening ('SRWeak'). A single use needs neither weakening
nor contraction. More uses need contraction ('SRContr'). 'tierToPerm' maps each
substructural 'Tier' to its exact 'StructPerm' subset of @{W, C}@ from
"Data.Logic.Adjoint.Mode.Dependent", so 'binderUsageAllowed' factors directly
through 'permUsageAllowed' and witnesses 'InPerm'. Call-site scaling requires
a separate usage proof.
-}

-- | Test the closed grades permitted for a structural permission set.
permUsageAllowed :: StructPerm -> Usage -> Bool
permUsageAllowed (MkStructPerm w _) UZero = w
permUsageAllowed _ (UMult MOne) = True
permUsageAllowed (MkStructPerm _ c) (UMult MMany) = c
permUsageAllowed _ _ = False

-- | An allowed zero grade witnesses weakening permission ('InPerm SRWeak').
permUsageToInPermWeak ::
    foreach (p :: StructPerm) ->
    permUsageAllowed p UZero :~: True ->
    InPerm SRWeak p
permUsageToInPermWeak (MkStructPerm True _) Refl = InPermWeak
permUsageToInPermWeak (MkStructPerm False _) impossible = case impossible of {}

-- | An allowed unrestricted grade witnesses contraction permission ('InPerm SRContr').
permUsageToInPermContr ::
    foreach (p :: StructPerm) ->
    permUsageAllowed p (UMult MMany) :~: True ->
    InPerm SRContr p
permUsageToInPermContr (MkStructPerm _ True) Refl = InPermContr
permUsageToInPermContr (MkStructPerm _ False) impossible = case impossible of {}

-- | Test the closed grades permitted for a binder in the given tier.
binderUsageAllowed :: Tier -> Usage -> Bool
binderUsageAllowed tier u = permUsageAllowed (tierToPerm tier) u

-- | A valid occurrence count has an allowed saturated grade.
binderOkToUsage ::
    foreach (n :: Nat) ->
    BinderOk tier n ->
    binderUsageAllowed tier (countUsage n) :~: True
binderOkToUsage n witness = case witness of
    BO_BCI -> Refl
    BO_BCK0 -> Refl
    BO_BCK1 -> Refl
    BO_BCIW -> case n of
        Succ Zero -> Refl
        Succ (Succ _) -> Refl
    BO_SK -> case n of
        Zero -> Refl
        Succ Zero -> Refl
        Succ (Succ _) -> Refl

-- | An allowed saturated grade gives the tier witness for its occurrence count.
binderUsageToOk ::
    foreach (tier :: Tier) (n :: Nat) ->
    binderUsageAllowed tier (countUsage n) :~: True ->
    BinderOk tier n
binderUsageToOk TierBCI Zero impossible = case impossible of {}
binderUsageToOk TierBCI (Succ Zero) Refl = BO_BCI
binderUsageToOk TierBCI (Succ (Succ _)) impossible = case impossible of {}
binderUsageToOk TierBCK Zero Refl = BO_BCK0
binderUsageToOk TierBCK (Succ Zero) Refl = BO_BCK1
binderUsageToOk TierBCK (Succ (Succ _)) impossible = case impossible of {}
binderUsageToOk TierBCIW Zero impossible = case impossible of {}
binderUsageToOk TierBCIW (Succ Zero) Refl = BO_BCIW
binderUsageToOk TierBCIW (Succ (Succ _)) Refl = BO_BCIW
binderUsageToOk TierSK _ _ = BO_SK

-- | Read the saturated grade of the outer binder from a classified lambda.
classifiedBinderUsage ::
    foreach (body :: PTerm) ->
    InTier tier (PLam body) ->
    binderUsageAllowed tier (countUsage (countFreeP Zero body)) :~: True
classifiedBinderUsage body (ITLam binder _) = binderOkToUsage (countFreeP Zero body) binder

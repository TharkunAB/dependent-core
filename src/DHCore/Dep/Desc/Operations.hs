{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Four-variable-sort syntax, shifting, and single-variable substitution.
module DHCore.Dep.Desc.Operations (
    -- * Generic four-variable-sort term spine
    VarSort (..),
    Tm4 (..),
    Arg4 (..),
    Repl4 (..),
    pick4 (..),

    -- * Shifting and single-variable substitution
    shiftTm4 (..),
    shiftTms4 (..),
    shiftArg4 (..),
    shiftArgs4 (..),
    shiftRepl4 (..),
    substVar4 (..),
    substTm4 (..),
    substTms4 (..),
    substArg4 (..),
    substArgs4 (..),
    substRepl4 (..),
) where

import DHCore.Type (shiftVar (..), thick (..))
import Data.Nat.Dependent (Nat (..))
import GHC.List (List)

-- | The variable-bearing sorts in "DHCore.Dep.Syntax".
data VarSort = VTy | VCo | VRCo | VEx | VSizeOrd | VSizeSub
    deriving (Eq, Show)

-- | A generic four-variable-sort term with static-payload constructor tags @tag@.
data Tm4 tag
    = DVar VarSort Nat
    | DCon tag (List (Arg4 tag))

-- | One constructor field: direct term, list of terms, or under one binder.
data Arg4 tag
    = AOne (Tm4 tag)
    | AMany (List (Tm4 tag))
    | AUnder (Arg4 tag)

-- | Simultaneous replacement record across all variable sorts.
data Repl4 tag = Repl4 (Tm4 tag) (Tm4 tag) (Tm4 tag) (Tm4 tag) (Tm4 tag) (Tm4 tag)

-- | Select the replacement for one variable sort.
pick4 :: forall {tag}. VarSort -> Repl4 tag -> Tm4 tag
pick4 VTy (Repl4 t _ _ _ _ _) = t
pick4 VCo (Repl4 _ co _ _ _ _) = co
pick4 VRCo (Repl4 _ _ rco _ _ _) = rco
pick4 VEx (Repl4 _ _ _ e _ _) = e
pick4 VSizeOrd (Repl4 _ _ _ _ so _) = so
pick4 VSizeSub (Repl4 _ _ _ _ _ ss) = ss

-- | Shift variables at or above cutoff @c@ by one.
shiftTm4 :: forall {tag}. Nat -> Tm4 tag -> Tm4 tag
shiftTm4 c (DVar v x) = DVar v (shiftVar c x)
shiftTm4 c (DCon tag args) = DCon tag (shiftArgs4 c args)

-- | 'shiftTm4' on each term of a list.
shiftTms4 :: forall {tag}. Nat -> List (Tm4 tag) -> List (Tm4 tag)
shiftTms4 _ [] = []
shiftTms4 c (t : ts) = shiftTm4 c t : shiftTms4 c ts

-- | 'shiftTm4' on one constructor field.
shiftArg4 :: forall {tag}. Nat -> Arg4 tag -> Arg4 tag
shiftArg4 c (AOne t) = AOne (shiftTm4 c t)
shiftArg4 c (AMany ts) = AMany (shiftTms4 c ts)
shiftArg4 c (AUnder a) = AUnder (shiftArg4 (Succ c) a)

-- | 'shiftArg4' on each constructor field of a list.
shiftArgs4 :: forall {tag}. Nat -> List (Arg4 tag) -> List (Arg4 tag)
shiftArgs4 _ [] = []
shiftArgs4 c (a : as) = shiftArg4 c a : shiftArgs4 c as

-- | 'shiftTm4' on each replacement slot.
shiftRepl4 :: forall {tag}. Nat -> Repl4 tag -> Repl4 tag
shiftRepl4 c (Repl4 t co rco e so ss) = Repl4 (shiftTm4 c t) (shiftTm4 c co) (shiftTm4 c rco) (shiftTm4 c e) (shiftTm4 c so) (shiftTm4 c ss)

{- | Substitute at one variable occurrence. Matches the thickened index before
the replacement so substitution at a fresh variable reduces for an unknown
replacement.
-}
substVar4 :: forall {tag}. VarSort -> Repl4 tag -> Maybe Nat -> Tm4 tag
substVar4 v _ (Just y) = DVar v y
substVar4 v r Nothing = pick4 v r

-- | Substitute @r@ for index @c@ and close the gap at @c@.
substTm4 :: forall {tag}. Nat -> Repl4 tag -> Tm4 tag -> Tm4 tag
substTm4 c r (DVar v x) = substVar4 v r (thick c x)
substTm4 c r (DCon tag args) = DCon tag (substArgs4 c r args)

-- | 'substTm4' on each term of a list.
substTms4 :: forall {tag}. Nat -> Repl4 tag -> List (Tm4 tag) -> List (Tm4 tag)
substTms4 _ _ [] = []
substTms4 c r (t : ts) = substTm4 c r t : substTms4 c r ts

-- | 'substTm4' on one constructor field.
substArg4 :: forall {tag}. Nat -> Repl4 tag -> Arg4 tag -> Arg4 tag
substArg4 c r (AOne t) = AOne (substTm4 c r t)
substArg4 c r (AMany ts) = AMany (substTms4 c r ts)
substArg4 c r (AUnder a) = AUnder (substArg4 (Succ c) (shiftRepl4 Zero r) a)

-- | 'substArg4' on each constructor field of a list.
substArgs4 :: forall {tag}. Nat -> Repl4 tag -> List (Arg4 tag) -> List (Arg4 tag)
substArgs4 _ _ [] = []
substArgs4 c r (a : as) = substArg4 c r a : substArgs4 c r as

-- | 'substTm4' on each replacement slot.
substRepl4 :: forall {tag}. Nat -> Repl4 tag -> Repl4 tag -> Repl4 tag
substRepl4 c s (Repl4 t co rco e so ss) = Repl4 (substTm4 c s t) (substTm4 c s co) (substTm4 c s rco) (substTm4 c s e) (substTm4 c s so) (substTm4 c s ss)

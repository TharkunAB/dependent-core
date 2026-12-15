{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Scott-encoded constructor lemmas for the untyped de Bruijn lambda calculus:
shifting and substitution commutation ('scottConShift', 'scottConSubst'),
case-dispatch simulation ('scottCaseSim'), and observable probe reduction
('probeListLLen', 'probeListLLookup', 'scottConArgsProbe', 'scottConProbe').

See Note [Upstreaming to dependent-math] in
"Data.Algebra.Combinatory.Dependent".
-}
module Data.Lambda.Scott.Dependent (
    -- * Shifting and substitution commutation for Scott constructors
    scottConShift,
    scottConSubst,

    -- * Weak call-by-name Scott case dispatch
    scottCaseSim,

    -- * Observable Scott constructor probing
    probeListLLen,
    probeListLLookup,
    scottConArgsProbe,
    scottConProbe,
) where

import Data.Lambda.Dependent (
    LTerm (..),
    appList (..),
    appProbesL (..),
    probeListL (..),
    revAccL (..),
    revL (..),
    scottCon (..),
    shiftL (..),
    shiftLList (..),
    shiftLN (..),
    shiftLNList (..),
    subNat (..),
    substL (..),
    substLList (..),
 )
import Data.Lambda.Substitution.Dependent (
    LamStepsTo,
    appWrapLams,
    lookupRevL,
    psubstLAppList,
    psubstLShiftLNList,
    shiftLAppList,
    shiftLNShiftLList,
    shiftLWrapLams,
    subNatLe,
    substLAppList,
    substLNShiftLNList,
    substLWrapLams,
 )
import Data.List.Dependent.All (Lookup (..))
import Data.List.Thinning.Dependent (Len (..), shiftVarLt, thickLt)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Nat.Dependent.Properties (plusSucc, plusZero)
import Data.Nat.Order.Dependent (LE (..), LTNat, leAddR, leTrans)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Shifting commutes with Scott constructor encoding.
scottConShift ::
    foreach (n :: Nat) (i :: Nat) (c :: Nat) (args :: List LTerm) ->
    shiftL c (scottCon n i args) :~: scottCon n i (shiftLList c args)
scottConShift Zero _ _ _ = Refl
scottConShift (Succ n') i c args =
    case shiftLWrapLams (Succ n') c (appList (LVar (subNat n' i)) (shiftLNList (Succ n') args)) of
        Refl -> case shiftLAppList (plus (Succ n') c) (LVar (subNat n' i)) (shiftLNList (Succ n') args) of
            Refl ->
                let ltIdx = leTrans (LESucc (subNatLe n' i)) (leAddR @c (Succ n'))
                 in case shiftVarLt (plus (Succ n') c) (subNat n' i) ltIdx of
                        Refl -> case shiftLNShiftLList (Succ n') c args of Refl -> Refl

-- | Substitution commutes with Scott constructor encoding.
scottConSubst ::
    foreach (n :: Nat) (i :: Nat) (c :: Nat) (s :: LTerm) (args :: List LTerm) ->
    substL c s (scottCon n i args) :~: scottCon n i (substLList c s args)
scottConSubst Zero _ _ _ _ = Refl
scottConSubst (Succ n') i c s args =
    case substLWrapLams (Succ n') c s (appList (LVar (subNat n' i)) (shiftLNList (Succ n') args)) of
        Refl -> case substLAppList (plus (Succ n') c) (shiftLN (Succ n') s) (LVar (subNat n' i)) (shiftLNList (Succ n') args) of
            Refl ->
                let ltIdx = leTrans (LESucc (subNatLe n' i)) (leAddR @c (Succ n'))
                 in case thickLt (plus (Succ n') c) (subNat n' i) ltIdx of
                        Refl -> case substLNShiftLNList (Succ n') c s args of Refl -> Refl

-- | Applying an @n@-constructor Scott value to @n@ alternatives selects alternative @i@ applied to its fields.
scottCaseSim ::
    foreach (n :: Nat) (i :: Nat) (args :: List LTerm) (alts :: List LTerm) (alt :: LTerm) ->
    Len alts n ->
    Lookup alts i alt ->
    LamStepsTo (appList (scottCon n i args) alts) (appList alt args)
scottCaseSim Zero _ _ _ _ LenNil hit = case hit of {}
scottCaseSim (Succ n') i args alts alt len hit =
    case appWrapLams (Succ n') (appList (LVar (subNat n' i)) (shiftLNList (Succ n') args)) alts len of
        steps -> case psubstLAppList Zero (revL alts) (LVar (subNat n' i)) (shiftLNList (Succ n') args) of
            Refl -> case lookupRevL alts n' i alt len hit of
                Refl -> case psubstLShiftLNList (revL alts) (Succ n') args (revLen alts (Succ n') len) of
                    Refl -> steps
  where
    revAccLen ::
        foreach (xs :: List LTerm) (acc :: List LTerm) (m :: Nat) (k :: Nat) ->
        Len xs m ->
        Len acc k ->
        Len (revAccL xs acc) (plus m k)
    revAccLen [] _ Zero _ LenNil lAcc = lAcc
    revAccLen (x : xs) acc (Succ m) k (LenCons lXs) lAcc =
        case plusSucc m k of
            Refl -> revAccLen xs (x : acc) m (Succ k) lXs (LenCons lAcc)

    revLen :: foreach (xs :: List LTerm) (m :: Nat) -> Len xs m -> Len (revL xs) m
    revLen xs m lenXs = case plusZero m of
        Refl -> revAccLen xs [] m Zero lenXs LenNil

-- | Length of @probeListL k n@ is @n@.
probeListLLen :: foreach (k :: Nat) (n :: Nat) -> Len (probeListL k n) n
probeListLLen _ Zero = LenNil
probeListLLen k (Succ n) = LenCons (probeListLLen (Succ k) n)

-- | Index @i < n@ of @probeListL k n@ is @LProbe (plus k i)@.
probeListLLookup ::
    foreach (k :: Nat) (n :: Nat) (i :: Nat) ->
    LTNat i n ->
    Lookup (probeListL k n) i (LProbe (plus k i))
probeListLLookup _ Zero _ lt = case lt of {}
probeListLLookup k (Succ _) Zero _ = case plusZero k of Refl -> LHere
probeListLLookup k (Succ n) (Succ i) (LESucc lt) =
    case plusSucc k i of
        Refl -> LThere (probeListLLookup (Succ k) n i lt)

-- | Probing a Scott constructor with @n@ probes exposes @LProbe i@ applied to its fields.
scottConArgsProbe ::
    foreach (n' :: Nat) (i :: Nat) (args :: List LTerm) ->
    LTNat i (Succ n') ->
    LamStepsTo (appProbesL (scottCon (Succ n') i args) (Succ n')) (appList (LProbe i) args)
scottConArgsProbe n' i args lt =
    scottCaseSim
        (Succ n')
        i
        args
        (probeListL Zero (Succ n'))
        (LProbe i)
        (probeListLLen Zero (Succ n'))
        (probeListLLookup Zero (Succ n') i lt)

-- | Probing a nullary Scott constructor with @n@ probes reduces directly to @LProbe i@.
scottConProbe ::
    foreach (n' :: Nat) (i :: Nat) ->
    LTNat i (Succ n') ->
    LamStepsTo (appProbesL (scottCon (Succ n') i []) (Succ n')) (LProbe i)
scottConProbe n' i lt = scottConArgsProbe n' i [] lt

{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}

{- | Downstream Dependent Haskell module for multi-module @.ohs@ linking
tests. The member types of the mutually recursive group 'pingV' and 'pongV'
mention 'plus', a transparent row of @DepLinkUp.ohs@. The member types of
'pingH' and 'pongH' mention 'plus' through the local function 'halfPlus'.
The group 'pingE' and 'pongE' is outside the subset, because it uses
'isPrefixOf'. Its members are assumed rows with open types, and 'afterE'
must still check.
-}
module DepLinkGroup (
    pingV,
    pongV,
    halfPlus,
    pingH,
    pongH,
    pingE,
    pongE,
    afterE,
    rem0,
    rem1,
    rem2,
    vec0,
    vec1,
    vec2,
) where

import Data.List (isPrefixOf)

import DepLinkUp (Nat (..), Vec (..), plus (..))

-- | 'True' after an even number of steps.
pingV :: forall a. foreach (n :: Nat) -> Vec a (plus n Z) -> Nat -> Bool
pingV _ _ Z = True
pingV n v (S k) = pongV n v k

-- | 'True' after an odd number of steps.
pongV :: forall a. foreach (n :: Nat) -> Vec a (plus n Z) -> Nat -> Bool
pongV _ _ Z = False
pongV n v (S k) = pingV n v k

-- | A local function whose body uses 'plus'.
halfPlus :: Nat -> Nat
halfPlus Z = Z
halfPlus (S k) = S (plus k Z)

-- | 'True' after an even number of steps.
pingH :: forall a. foreach (n :: Nat) -> Vec a (halfPlus n) -> Nat -> Bool
pingH _ _ Z = True
pingH n v (S k) = pongH n v k

-- | 'True' after an odd number of steps.
pongH :: forall a. foreach (n :: Nat) -> Vec a (halfPlus n) -> Nat -> Bool
pongH _ _ Z = False
pongH n v (S k) = pingH n v k

-- | 'pingV' with a use of 'isPrefixOf', which is outside the subset.
pingE :: forall a. foreach (n :: Nat) -> Vec a (plus n Z) -> Nat -> Bool
pingE _ _ Z = isPrefixOf [True] [True]
pingE n v (S k) = pongE n v k

-- | 'pongV' in the group of 'pingE'.
pongE :: forall a. foreach (n :: Nat) -> Vec a (plus n Z) -> Nat -> Bool
pongE _ _ Z = False
pongE n v (S k) = pingE n v k

-- | A row after the assumed rows 'pingE' and 'pongE'.
afterE :: Nat
afterE = S Z

-- | The remainder of n modulo three.
rem0 :: Nat -> Nat
rem0 Z = Z
rem0 (S n) = rem1 n

-- | The remainder of n + 1 modulo three.
rem1 :: Nat -> Nat
rem1 Z = S Z
rem1 (S n) = rem2 n

-- | The remainder of n + 2 modulo three.
rem2 :: Nat -> Nat
rem2 Z = S (S Z)
rem2 (S n) = rem0 n

-- | The input uses the upstream equation. The output uses the local group.
vec0 :: foreach (n :: Nat) (m :: Nat) -> Vec Bool (plus m Z) -> Vec Bool (rem0 n)
vec0 Z _ _ = VNil
vec0 (S n) m xs = vec1 n m xs

-- | Build the vector for the second member.
vec1 :: foreach (n :: Nat) (m :: Nat) -> Vec Bool (plus m Z) -> Vec Bool (rem1 n)
vec1 Z _ _ = VCons True VNil
vec1 (S n) m xs = vec2 n m xs

-- | Build the vector for the last member.
vec2 :: foreach (n :: Nat) (m :: Nat) -> Vec Bool (plus m Z) -> Vec Bool (rem2 n)
vec2 Z _ _ = VCons True (VCons True VNil)
vec2 (S n) m xs = vec0 n m xs

{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Arrow subtyping for numeral predicates in the total SK model.

This example specializes the two obligations from CIRT, section 5.2.3.
See https://arxiv.org/pdf/2611.20867#page=12. The input and result
predicates are independent. There is no solver or new typing rule.
-}
module RefinedSubtyping where

import DHCore.Dep.Realizability.CwF (NatSKPER (..), TTyPER (..), TTyPERBody)
import Data.Algebra.Combinatory.Dependent (IsCombinatoryAlgebra (..))
import Data.Algebra.Combinatory.Lowering.Dependent (SKEq, skIsCombinatoryAlgebra)
import Data.Combinator.Dependent (CombOp (..), CombTerm (..), lowerToSK (..))
import Data.Kind (Type)
import Data.Logic.Hilbert.OnePoint.Dependent (TTy (..))
import Data.Nat.Dependent (Nat (..))
import Data.Realizability.SystemT.Dependent (numeralC (..))
import Data.Void (Void)

-- | Use the same common numeral and conversion witnesses as NatSKPER.
type Numeral n = numeralC (CComb CK) (lowerToSK (CComb CJ)) n

-- | Require evidence of the predicate on that numeral.
data RefinedNat (p :: Nat -> Type) (x :: CombTerm) (y :: CombTerm) where
    Common :: foreach (n :: Nat) -> p n -> SKEq x (Numeral n) -> SKEq y (Numeral n) -> RefinedNat p x y

-- | Inclusion gives a proof for each numeral.
type Includes p q = foreach (n :: Nat) -> p n -> q n

-- | Leave both representatives and their conversions unchanged.
weakenNat :: Includes p q -> RefinedNat p x y -> RefinedNat q x y
weakenNat imply (Common n witness left right) = Common n (imply n witness) left right

-- | Relate the outputs at the chosen refinement.
type Restricted p q f g =
    foreach (x :: CombTerm) (y :: CombTerm) ->
    RefinedNat p x y ->
    RefinedNat q (CApp f x) (CApp g y)

-- | Also require the ordinary System T arrow relation.
data Arrow (p :: Nat -> Type) (q :: Nat -> Type) (f :: CombTerm) (g :: CombTerm) where
    Both :: Restricted p q f g -> TTyPERBody (TArr TNat TNat) f g -> Arrow p q f g

{- | Narrow the inputs and weaken the output guarantee.
The old function accepts each new input. The original unrestricted
proof still applies because the underlying arrow has not changed.
-}
subtype :: Includes newInput oldInput -> Includes oldResult newResult -> Arrow oldInput oldResult f g -> Arrow newInput newResult f g
subtype input output (Both restricted full) =
    Both
        (\x y p -> weakenNat output (restricted x y (weakenNat input p)))
        full

-- | Recover the ordinary arrow equality from either specification.
forgetArrow :: Arrow p q f g -> TTyPER (TArr TNat TNat) f g
forgetArrow (Both _ full) = MkTTyPER full

-- | The unrestricted predicate includes every numeral.
data AnyNat (n :: Nat) where
    AnyNumber :: AnyNat n

-- | The singleton predicate admits only zero.
data IsZero (n :: Nat) where
    JustZero :: IsZero Zero

-- | Every zero is a natural number.
zeroToNat :: Includes IsZero AnyNat
zeroToNat _ _ = AnyNumber

-- | One rules out the reverse inclusion.
noReverse :: Includes AnyNat IsZero -> Void
noReverse reverseInclusion = case reverseInclusion (Succ Zero) AnyNumber of {}

-- | K represents zero, so K K is the constant zero function.
type ConstantZero = CApp (CComb CK) (CComb CK)

-- | Use the K law on the actual input.
constantAt :: foreach (x :: CombTerm) -> SKEq (CApp ConstantZero x) (CComb CK)
constantAt x = caK skIsCombinatoryAlgebra @x (CComb CK)

-- | The source contract accepts all naturals and guarantees zero.
constantZero :: Arrow AnyNat IsZero ConstantZero ConstantZero
constantZero =
    Both
        (\x y _ -> Common Zero JustZero (constantAt x) (constantAt y))
        (\x y _ -> MkNatSKPER Zero (constantAt x) (constantAt y))

{- | The same function can serve a caller that passes only zero
and asks only for a natural number in return.
-}
restrictedZero :: Arrow IsZero AnyNat ConstantZero ConstantZero
restrictedZero = subtype zeroToNat zeroToNat constantZero

-- | The restricted contract still proves equality on all natural inputs.
underlying :: TTyPER (TArr TNat TNat) ConstantZero ConstantZero
underlying = forgetArrow restrictedZero

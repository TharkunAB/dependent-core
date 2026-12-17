{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Two checks for a refined function in the total System T model.

See CIRT, section 5.2.3, https://arxiv.org/pdf/2611.20867#page=12.
The input refinement admits zero. The result type remains Nat.
All equalities below concern realizers in the existing SK algebra.
This example does not model divergence or assume a refinement solver.
-}
module RefinedArrow where

import DHCore.Dep.Realizability.CwF (
    NatSKPER (..),
    TTyPER (..),
    TTyPERBody,
    skNumeralInj,
 )
import Data.Algebra.Combinatory.Dependent (IsCombinatoryAlgebra (..))
import Data.Algebra.Combinatory.Lowering.Dependent (SKEq, skIsCombinatoryAlgebra)
import Data.Combinator.Dependent (CombOp (..), CombTerm (..), lowerToSK (..))
import Data.Logic.Hilbert.OnePoint.Dependent (TTy (..))
import Data.Nat.Dependent (Nat (..))
import Data.Realizability.Assembly.Dependent (iCombLaw)
import Data.Realizability.SystemT.Dependent (numeralC (..))
import Data.Void (Void)

{- | In this algebra, K represents the numeral zero.
Both arguments can be any SK terms that convert to that numeral.
-}
data ZeroPER (x :: CombTerm) (y :: CombTerm) where
    AtZero :: SKEq x (CComb CK) -> SKEq y (CComb CK) -> ZeroPER x y

-- | Forget the restriction by supplying the common numeral to NatSKPER.
forgetZero :: ZeroPER x y -> NatSKPER x y
forgetZero (AtZero left right) = MkNatSKPER Zero left right

-- | Check the result relation only on inputs in the refinement.
type OnZero f g =
    foreach (x :: CombTerm) (y :: CombTerm) ->
    ZeroPER x y ->
    NatSKPER (CApp f x) (CApp g y)

-- | Use the existing arrow interpretation for the underlying type.
type OnNat f g = TTyPERBody (TArr TNat TNat) f g

-- | Keep both obligations. Narrowing the input loses observations.
data RefinedArrow (f :: CombTerm) (g :: CombTerm) where
    Both :: OnZero f g -> OnNat f g -> RefinedArrow f g

-- | Inclusion at this arrow follows by projecting the second proof.
forgetArrow :: RefinedArrow f g -> TTyPER (TArr TNat TNat) f g
forgetArrow (Both _ full) = MkTTyPER full

-- | S K K implements the identity function.
type Identity = CApp (CApp (CComb CS) (CComb CK)) (CComb CK)

-- | K applied to the numeral zero implements the constant zero function.
type ConstantZero = CApp (CComb CK) (CComb CK)

-- | The identity returns its input up to SK conversion.
identityAt :: foreach (x :: CombTerm) -> SKEq (CApp Identity x) x
identityAt x = iCombLaw (CComb CK) skIsCombinatoryAlgebra x

-- | The constant function returns zero on every input.
constantAt :: foreach (y :: CombTerm) -> SKEq (CApp ConstantZero y) (CComb CK)
constantAt y = caK skIsCombinatoryAlgebra @y (CComb CK)

-- | The identity and constant zero agree on the entire restricted domain.
agreeAtZero :: OnZero Identity ConstantZero
agreeAtZero x y (AtZero left _) =
    MkNatSKPER Zero (caTrans skIsCombinatoryAlgebra (identityAt x) left) (constantAt y)

-- | The numeral used by NatSKPER.
type Numeral n = numeralC (CComb CK) (lowerToSK (CComb CJ)) n

-- | If the two outputs represent the same numeral, the input represents zero.
agreementForcesZero ::
    foreach (x :: CombTerm) ->
    NatSKPER (CApp Identity x) (CApp ConstantZero x) ->
    SKEq x (CComb CK)
agreementForcesZero x (MkNatSKPER n left right) =
    let ca = skIsCombinatoryAlgebra
        fromX :: SKEq x (Numeral n)
        fromX = caTrans ca (caSym ca (CApp (CApp (CApp (CComb CS) (CComb CK)) (CComb CK)) x) (identityAt x)) left
        fromZero :: SKEq (CComb CK) (Numeral n)
        fromZero = caTrans ca (caSym ca (CApp (CApp (CComb CK) (CComb CK)) x) (constantAt x)) right
     in caTrans ca fromX (caSym ca (CComb CK) fromZero)

{- | A proof on all inputs would give a common numeral for one and zero.
Injectivity would then give 1 :~: 0.
-}
disagreeAtOne :: TTyPER (TArr TNat TNat) Identity ConstantZero -> Void
disagreeAtOne (MkTTyPER full) =
    let same :: SKEq (Numeral (Succ Zero)) (Numeral (Succ Zero))
        same = caRefl skIsCombinatoryAlgebra (numeralC (CComb CK) (lowerToSK (CComb CJ)) (Succ Zero))
        output :: NatSKPER (CApp Identity (Numeral (Succ Zero))) (CApp ConstantZero (Numeral (Succ Zero)))
        output =
            full
                (numeralC (CComb CK) (lowerToSK (CComb CJ)) (Succ Zero))
                (numeralC (CComb CK) (lowerToSK (CComb CJ)) (Succ Zero))
                (MkNatSKPER (Succ Zero) same same)
     in case skNumeralInj (Succ Zero) Zero (agreementForcesZero (numeralC (CComb CK) (lowerToSK (CComb CJ)) (Succ Zero)) output) of {}

-- | The second obligation excludes the pair that passed the first.
rejectPair :: RefinedArrow Identity ConstantZero -> Void
rejectPair proof = disagreeAtOne (forgetArrow proof)

-- | The identity preserves every common numeral.
identityOnNat ::
    foreach (x :: CombTerm) (y :: CombTerm) ->
    NatSKPER x y ->
    NatSKPER (CApp Identity x) (CApp Identity y)
identityOnNat x y (MkNatSKPER n left right) =
    MkNatSKPER
        n
        (caTrans skIsCombinatoryAlgebra (identityAt x) left)
        (caTrans skIsCombinatoryAlgebra (identityAt y) right)

-- | The identity satisfies both obligations with itself.
identityBoth :: RefinedArrow Identity Identity
identityBoth = Both (\x y p -> identityOnNat x y (forgetZero p)) identityOnNat

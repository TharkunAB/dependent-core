{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Verified semirings, commutative semiring bundles, and the 3-element
multiplicity semiring @{0, 1, many}@ ('MultGrade').

Re-exports the core algebraic structures from "Data.Algebra.Dependent"
('IsSemigroup', 'IsMonoid', 'IsCommutativeMonoid', 'IsSemiring',
'IsCommutativeSemiring', 'SemiringBundle', 'SemiringHom', 'natIsSemiring',
'natSemiring', 'boolSemiring') and supplies the commutative semiring witnesses
for 'Nat', 'Bool', and 'MultGrade' together with the canonical semiring
homomorphism 'natToGradeHom'.

See Note [Upstreaming to dependent-math] in
"Data.Algebra.Combinatory.Dependent".
-}
module Data.Algebra.Semiring.Dependent (
    -- * Re-exported semiring structures and bundles
    Associative,
    Commutative,
    LeftIdentity,
    RightIdentity,
    LeftZero,
    RightZero,
    LeftDistributive,
    RightDistributive,
    IsSemigroup (..),
    IsMonoid (..),
    IsCommutativeMonoid (..),
    IsSemiring (..),
    IsCommutativeSemiring (..),
    SemiringBundle (..),
    SemiringHom (..),
    MonoidHom (..),
    natIsSemiring,
    natSemiring,
    boolSemiring,

    -- * First-class commutative semiring bundle
    CommSemiringBundle (..),

    -- * Commutative semiring instances for Nat and Bool
    natIsCommSemiring,
    natCommSemiring,
    boolIsSemiring,
    boolIsCommSemiring,
    boolCommSemiring,

    -- * Three-element multiplicity semiring {0, 1, many}
    MultGrade (..),
    gradeAdd (..),
    gradeMul (..),
    gradeAddAssoc,
    gradeAddComm,
    gradeAddZeroL,
    gradeAddZeroR,
    gradeMulAssoc,
    gradeMulComm,
    gradeMulOneL,
    gradeMulOneR,
    gradeMulZeroL,
    gradeMulZeroR,
    gradeMulDistribL,
    gradeMulDistribR,
    gradeIsSemiring,
    gradeIsCommSemiring,
    gradeSemiring,
    gradeCommSemiring,

    -- * Canonical homomorphism Nat -> MultGrade
    natToGrade (..),
    natToGradeAdd,
    natToGradeMul,
    natToGradeHom,
) where

import Data.Algebra.Dependent (
    Associative,
    Commutative,
    IsCommutativeMonoid (..),
    IsCommutativeSemiring (..),
    IsMonoid (..),
    IsSemigroup (..),
    IsSemiring (..),
    LeftDistributive,
    LeftIdentity,
    LeftZero,
    MonoidHom (..),
    RightDistributive,
    RightIdentity,
    RightZero,
    SemiringBundle (..),
    SemiringHom (..),
    boolSemiring,
    natIsSemiring,
    natSemiring,
 )
import Data.Bool.Dependent (
    andAssoc,
    andComm,
    andFalseR,
    andTrueL,
    andTrueR,
    orAssoc,
    orComm,
    orFalseL,
    orFalseR,
    (&&) (..),
    (||) (..),
 )
import Data.Nat.Dependent (Nat (..), mul (..), plus (..))
import Data.Nat.Dependent.Properties (mulComm, mulZero)
import Data.Type.Equality.Dependent (Inspect (..), U, (:~:) (Refl))
import Prelude hiding ((&&), (||))

{- Note [Three-element multiplicity semiring]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'MultGrade' models the concrete usage grades @{0, 1, many}@ of linear and
graded type systems (Linear Haskell, GraD):

  * Addition combines sequential or parallel uses: @0@ is the identity,
    @1 + 1 = many@, and @many@ absorbs all additions.
  * Multiplication scales usage under binder application or composition:
    @0@ annihilates, @1@ is the identity, and @many * many = many@.

The canonical map 'natToGrade' (@0 -> MZero@, @1 -> MOne@, @>= 2 -> MMany@)
is a verified 'SemiringHom' from @(Nat, plus, Zero, mul, Succ Zero)@ to
@(MultGrade, gradeAdd, MZero, gradeMul, MOne)@.
-}

-- | First-class commutative semiring bundle pairing certified evaluators with 'IsCommutativeSemiring'.
data CommSemiringBundle a where
    MkCommSemiring ::
        forall a (addOp :: a %U -> a %U -> a) (mulOp :: a %U -> a %U -> a).
        (foreach (x :: a) -> foreach (y :: a) -> Inspect (addOp x y)) ->
        foreach (zeroEl :: a) ->
        (foreach (x :: a) -> foreach (y :: a) -> Inspect (mulOp x y)) ->
        foreach (oneEl :: a) ->
        IsCommutativeSemiring addOp zeroEl mulOp oneEl ->
        CommSemiringBundle a

-- | Commutative semiring laws for @(Nat, plus, Zero, mul, Succ Zero)@.
natIsCommSemiring :: IsCommutativeSemiring plus Zero mul (Succ Zero)
natIsCommSemiring = MkIsCommutativeSemiring natIsSemiring mulComm

-- | Commutative semiring bundle for 'Nat'.
natCommSemiring :: CommSemiringBundle Nat
natCommSemiring =
    MkCommSemiring
        (\x y -> Reveal (plus x y) Refl)
        Zero
        (\x y -> Reveal (mul x y) Refl)
        (Succ Zero)
        natIsCommSemiring

boolDistribL :: LeftDistributive @Bool (&&) (||)
boolDistribL False _ _ = Refl
boolDistribL True _ _ = Refl

boolDistribR :: RightDistributive @Bool (&&) (||)
boolDistribR False False _ = Refl
boolDistribR False True _ = Refl
boolDistribR True False False = Refl
boolDistribR True False True = Refl
boolDistribR True True False = Refl
boolDistribR True True True = Refl

-- | Semiring laws for @(Bool, ||, False, &&, True)@.
boolIsSemiring :: IsSemiring (||) False (&&) True
boolIsSemiring =
    MkIsSemiring
        (MkIsCommutativeMonoid (MkIsMonoid (MkIsSemigroup orAssoc) orFalseL orFalseR) orComm)
        (MkIsMonoid (MkIsSemigroup andAssoc) andTrueL andTrueR)
        boolDistribL
        boolDistribR
        (\_ -> Refl)
        andFalseR

-- | Commutative semiring laws for @(Bool, ||, False, &&, True)@.
boolIsCommSemiring :: IsCommutativeSemiring (||) False (&&) True
boolIsCommSemiring = MkIsCommutativeSemiring boolIsSemiring andComm

-- | Commutative semiring bundle for 'Bool'.
boolCommSemiring :: CommSemiringBundle Bool
boolCommSemiring =
    MkCommSemiring
        (\x y -> Reveal (x || y) Refl)
        False
        (\x y -> Reveal (x && y) Refl)
        True
        boolIsCommSemiring

-- ---------------------------------------------------------------------------
-- Three-element multiplicity semiring {0, 1, many}
-- ---------------------------------------------------------------------------

-- | Concrete usage multiplicity grade: unused ('MZero'), linear ('MOne'), or unrestricted ('MMany').
data MultGrade
    = MZero
    | MOne
    | MMany
    deriving (Eq, Show)

-- | Additive combination of usage multiplicities.
gradeAdd :: MultGrade -> MultGrade -> MultGrade
gradeAdd MZero y = y
gradeAdd MOne MZero = MOne
gradeAdd MOne MOne = MMany
gradeAdd MOne MMany = MMany
gradeAdd MMany _ = MMany

-- | Multiplicative scaling of usage multiplicities.
gradeMul :: MultGrade -> MultGrade -> MultGrade
gradeMul MZero _ = MZero
gradeMul MOne y = y
gradeMul MMany MZero = MZero
gradeMul MMany MOne = MMany
gradeMul MMany MMany = MMany

-- | Associativity of 'gradeAdd'.
gradeAddAssoc :: Associative @MultGrade gradeAdd
gradeAddAssoc MZero _ _ = Refl
gradeAddAssoc MOne MZero _ = Refl
gradeAddAssoc MOne MOne MZero = Refl
gradeAddAssoc MOne MOne MOne = Refl
gradeAddAssoc MOne MOne MMany = Refl
gradeAddAssoc MOne MMany _ = Refl
gradeAddAssoc MMany _ _ = Refl

-- | Commutativity of 'gradeAdd'.
gradeAddComm :: Commutative @MultGrade gradeAdd
gradeAddComm MZero MZero = Refl
gradeAddComm MZero MOne = Refl
gradeAddComm MZero MMany = Refl
gradeAddComm MOne MZero = Refl
gradeAddComm MOne MOne = Refl
gradeAddComm MOne MMany = Refl
gradeAddComm MMany MZero = Refl
gradeAddComm MMany MOne = Refl
gradeAddComm MMany MMany = Refl

-- | Left additive identity for 'gradeAdd'.
gradeAddZeroL :: LeftIdentity @MultGrade gradeAdd MZero
gradeAddZeroL _ = Refl

-- | Right additive identity for 'gradeAdd'.
gradeAddZeroR :: RightIdentity @MultGrade gradeAdd MZero
gradeAddZeroR MZero = Refl
gradeAddZeroR MOne = Refl
gradeAddZeroR MMany = Refl

-- | Associativity of 'gradeMul'.
gradeMulAssoc :: Associative @MultGrade gradeMul
gradeMulAssoc MZero _ _ = Refl
gradeMulAssoc MOne _ _ = Refl
gradeMulAssoc MMany MZero _ = Refl
gradeMulAssoc MMany MOne _ = Refl
gradeMulAssoc MMany MMany MZero = Refl
gradeMulAssoc MMany MMany MOne = Refl
gradeMulAssoc MMany MMany MMany = Refl

-- | Commutativity of 'gradeMul'.
gradeMulComm :: Commutative @MultGrade gradeMul
gradeMulComm MZero MZero = Refl
gradeMulComm MZero MOne = Refl
gradeMulComm MZero MMany = Refl
gradeMulComm MOne MZero = Refl
gradeMulComm MOne MOne = Refl
gradeMulComm MOne MMany = Refl
gradeMulComm MMany MZero = Refl
gradeMulComm MMany MOne = Refl
gradeMulComm MMany MMany = Refl

-- | Left multiplicative identity for 'gradeMul'.
gradeMulOneL :: LeftIdentity @MultGrade gradeMul MOne
gradeMulOneL _ = Refl

-- | Right multiplicative identity for 'gradeMul'.
gradeMulOneR :: RightIdentity @MultGrade gradeMul MOne
gradeMulOneR MZero = Refl
gradeMulOneR MOne = Refl
gradeMulOneR MMany = Refl

-- | Left zero annihilation for 'gradeMul'.
gradeMulZeroL :: LeftZero @MultGrade gradeMul MZero
gradeMulZeroL _ = Refl

-- | Right zero annihilation for 'gradeMul'.
gradeMulZeroR :: RightZero @MultGrade gradeMul MZero
gradeMulZeroR MZero = Refl
gradeMulZeroR MOne = Refl
gradeMulZeroR MMany = Refl

-- | Left distributivity of 'gradeMul' over 'gradeAdd'.
gradeMulDistribL :: LeftDistributive @MultGrade gradeMul gradeAdd
gradeMulDistribL MZero _ _ = Refl
gradeMulDistribL MOne _ _ = Refl
gradeMulDistribL MMany MZero MZero = Refl
gradeMulDistribL MMany MZero MOne = Refl
gradeMulDistribL MMany MZero MMany = Refl
gradeMulDistribL MMany MOne MZero = Refl
gradeMulDistribL MMany MOne MOne = Refl
gradeMulDistribL MMany MOne MMany = Refl
gradeMulDistribL MMany MMany _ = Refl

-- | Right distributivity of 'gradeMul' over 'gradeAdd'.
gradeMulDistribR :: RightDistributive @MultGrade gradeMul gradeAdd
gradeMulDistribR MZero _ _ = Refl
gradeMulDistribR MOne MZero MZero = Refl
gradeMulDistribR MOne MZero MOne = Refl
gradeMulDistribR MOne MZero MMany = Refl
gradeMulDistribR MOne MOne MZero = Refl
gradeMulDistribR MOne MOne MOne = Refl
gradeMulDistribR MOne MOne MMany = Refl
gradeMulDistribR MOne MMany MZero = Refl
gradeMulDistribR MOne MMany MOne = Refl
gradeMulDistribR MOne MMany MMany = Refl
gradeMulDistribR MMany MZero MZero = Refl
gradeMulDistribR MMany MZero MOne = Refl
gradeMulDistribR MMany MZero MMany = Refl
gradeMulDistribR MMany MOne MZero = Refl
gradeMulDistribR MMany MOne MOne = Refl
gradeMulDistribR MMany MOne MMany = Refl
gradeMulDistribR MMany MMany MZero = Refl
gradeMulDistribR MMany MMany MOne = Refl
gradeMulDistribR MMany MMany MMany = Refl

-- | Semiring laws for @(MultGrade, gradeAdd, MZero, gradeMul, MOne)@.
gradeIsSemiring :: IsSemiring gradeAdd MZero gradeMul MOne
gradeIsSemiring =
    MkIsSemiring
        (MkIsCommutativeMonoid (MkIsMonoid (MkIsSemigroup gradeAddAssoc) gradeAddZeroL gradeAddZeroR) gradeAddComm)
        (MkIsMonoid (MkIsSemigroup gradeMulAssoc) gradeMulOneL gradeMulOneR)
        gradeMulDistribL
        gradeMulDistribR
        gradeMulZeroL
        gradeMulZeroR

-- | Commutative semiring laws for @(MultGrade, gradeAdd, MZero, gradeMul, MOne)@.
gradeIsCommSemiring :: IsCommutativeSemiring gradeAdd MZero gradeMul MOne
gradeIsCommSemiring = MkIsCommutativeSemiring gradeIsSemiring gradeMulComm

-- | Semiring bundle for 'MultGrade'.
gradeSemiring :: SemiringBundle MultGrade
gradeSemiring =
    MkSemiring
        (\x y -> Reveal (gradeAdd x y) Refl)
        MZero
        (\x y -> Reveal (gradeMul x y) Refl)
        MOne
        gradeIsSemiring

-- | Commutative semiring bundle for 'MultGrade'.
gradeCommSemiring :: CommSemiringBundle MultGrade
gradeCommSemiring =
    MkCommSemiring
        (\x y -> Reveal (gradeAdd x y) Refl)
        MZero
        (\x y -> Reveal (gradeMul x y) Refl)
        MOne
        gradeIsCommSemiring

-- ---------------------------------------------------------------------------
-- Canonical semiring homomorphism Nat -> MultGrade
-- ---------------------------------------------------------------------------

-- | Collapse an exact occurrence count into a usage multiplicity grade.
natToGrade :: Nat -> MultGrade
natToGrade Zero = MZero
natToGrade (Succ Zero) = MOne
natToGrade (Succ (Succ _)) = MMany

-- | 'natToGrade' preserves addition.
natToGradeAdd ::
    foreach (x :: Nat) ->
    foreach (y :: Nat) ->
    natToGrade (plus x y) :~: gradeAdd (natToGrade x) (natToGrade y)
natToGradeAdd Zero _ = Refl
natToGradeAdd (Succ Zero) Zero = Refl
natToGradeAdd (Succ Zero) (Succ Zero) = Refl
natToGradeAdd (Succ Zero) (Succ (Succ _)) = Refl
natToGradeAdd (Succ (Succ _)) _ = Refl

-- | 'natToGrade' preserves multiplication.
natToGradeMul ::
    foreach (x :: Nat) ->
    foreach (y :: Nat) ->
    natToGrade (mul x y) :~: gradeMul (natToGrade x) (natToGrade y)
natToGradeMul Zero _ = Refl
natToGradeMul (Succ Zero) Zero = Refl
natToGradeMul (Succ Zero) (Succ Zero) = Refl
natToGradeMul (Succ Zero) (Succ (Succ _)) = Refl
natToGradeMul (Succ (Succ x)) Zero =
    case mulZero (Succ (Succ x)) of
        Refl -> Refl
natToGradeMul (Succ (Succ x)) (Succ Zero) =
    case natToGradeAdd (Succ Zero) (mul (Succ x) (Succ Zero)) of
        Refl -> case natToGradeMul (Succ x) (Succ Zero) of
            Refl -> case x of
                Zero -> Refl
                Succ _ -> Refl
natToGradeMul (Succ (Succ _)) (Succ (Succ _)) = Refl

-- | Canonical semiring homomorphism from 'Nat' to 'MultGrade'.
natToGradeHom :: SemiringHom plus Zero mul (Succ Zero) gradeAdd MZero gradeMul MOne natToGrade
natToGradeHom =
    MkSemiringHom
        (MkMonoidHom Refl natToGradeAdd)
        (MkMonoidHom Refl natToGradeMul)

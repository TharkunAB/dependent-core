{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Plain operations for dimension-indexed matrices ('Matrix') over an
arbitrary carrier.

Kept in a separate module so GHC certifies compiled source tables for every
vector and matrix operation before "Data.Matrix.Semiring.Dependent" uses
them in type-level equality laws.

See Note [Row-combination matrix multiplication] in
"Data.Matrix.Semiring.Dependent".
-}
module Data.Matrix.Semiring.Ops.Dependent (
    -- * Matrix type alias and entry indexing
    Matrix,
    matEntry (..),

    -- * Vector operations
    vecZero (..),
    vecAdd (..),
    vecScale (..),
    dotVec (..),
    vecHead (..),
    vecTail (..),
    vecHeads (..),
    vecTails (..),
    vecConsCol (..),
    consColConst (..),

    -- * Matrix operations
    matZero (..),
    matId (..),
    matAdd (..),
    matScale (..),
    matTransposeGo (..),
    dotRowCols (..),
    rowMulMatAcc (..),
    matMulAcc (..),
) where

import Data.Fin.Dependent (Fin)
import Data.Nat.Dependent (Nat (..))
import Data.Vec.Dependent (Vec (..), lookupVec (..))

-- | An @m@-by-@n@ matrix stored in row-major order as @m@ rows of length @n@.
type Matrix a (m :: Nat) (n :: Nat) = Vec (Vec a n) m

-- | Read entry @(i, j)@ of a dimension-indexed matrix without bounds failure.
matEntry :: forall a {m :: Nat} {n :: Nat}. Fin m -> Fin n -> Matrix a m n -> a
matEntry i j mat = lookupVec j (lookupVec i mat)

-- | Vector of length @n@ filled with the additive identity @z@.
vecZero :: forall a. a -> foreach (n :: Nat) -> Vec a n
vecZero _ Zero = VNil
vecZero z (Succ n) = VCons z (vecZero z n)

-- | Entrywise addition of two vectors of the same length.
vecAdd :: forall a {n :: Nat}. (a -> a -> a) -> Vec a n -> Vec a n -> Vec a n
vecAdd _ VNil VNil = VNil
vecAdd addOp (VCons x xs) (VCons y ys) = VCons (addOp x y) (vecAdd addOp xs ys)

-- | Left scalar multiplication of a vector.
vecScale :: forall a {n :: Nat}. (a -> a -> a) -> a -> Vec a n -> Vec a n
vecScale _ _ VNil = VNil
vecScale mulOp s (VCons x xs) = VCons (mulOp s x) (vecScale mulOp s xs)

-- | Inner product of two equal-length vectors over @(addOp, z, mulOp)@.
dotVec :: forall a {n :: Nat}. (a -> a -> a) -> a -> (a -> a -> a) -> Vec a n -> Vec a n -> a
dotVec _ z _ VNil VNil = z
dotVec addOp z mulOp (VCons x xs) (VCons y ys) =
    addOp (mulOp x y) (dotVec addOp z mulOp xs ys)

-- | Extract the first entry of a non-empty vector.
vecHead :: forall a {n :: Nat}. Vec a (Succ n) -> a
vecHead (VCons x _) = x

-- | Drop the first entry of a non-empty vector.
vecTail :: forall a {n :: Nat}. Vec a (Succ n) -> Vec a n
vecTail (VCons _ xs) = xs

-- | Extract the first column from a matrix with at least one column.
vecHeads :: forall a {m :: Nat} {n :: Nat}. Matrix a m (Succ n) -> Vec a m
vecHeads VNil = VNil
vecHeads (VCons (VCons x _) rows) = VCons x (vecHeads rows)

-- | Drop the first column from a matrix with at least one column.
vecTails :: forall a {m :: Nat} {n :: Nat}. Matrix a m (Succ n) -> Matrix a m n
vecTails VNil = VNil
vecTails (VCons (VCons _ xs) rows) = VCons xs (vecTails rows)

-- | Prepend a column vector to the left of a matrix.
vecConsCol :: forall a {m :: Nat} {n :: Nat}. Vec a m -> Matrix a m n -> Matrix a m (Succ n)
vecConsCol VNil VNil = VNil
vecConsCol (VCons x xs) (VCons row rows) = VCons (VCons x row) (vecConsCol xs rows)

-- | Prepend a constant entry to the left of every row of a matrix.
consColConst :: forall a {m :: Nat} {n :: Nat}. a -> Matrix a m n -> Matrix a m (Succ n)
consColConst _ VNil = VNil
consColConst x (VCons row rows) = VCons (VCons x row) (consColConst x rows)

-- | Zero @m@-by-@n@ matrix filled with the additive identity @z@.
matZero :: forall a. a -> foreach (m :: Nat) -> foreach (n :: Nat) -> Matrix a m n
matZero _ Zero _ = VNil
matZero z (Succ m) n = VCons (vecZero z n) (matZero z m n)

-- | Square @n@-by-@n@ identity matrix over additive zero @z@ and multiplicative one @o@.
matId :: forall a. a -> a -> foreach (n :: Nat) -> Matrix a n n
matId _ _ Zero = VNil
matId z o (Succ n) = VCons (VCons o (vecZero z n)) (consColConst z (matId z o n))

-- | Entrywise addition of two @m@-by-@n@ matrices.
matAdd :: forall a {m :: Nat} {n :: Nat}. (a -> a -> a) -> Matrix a m n -> Matrix a m n -> Matrix a m n
matAdd _ VNil VNil = VNil
matAdd addOp (VCons r1 rs1) (VCons r2 rs2) = VCons (vecAdd addOp r1 r2) (matAdd addOp rs1 rs2)

-- | Left scalar multiplication of a matrix.
matScale :: forall a {m :: Nat} {n :: Nat}. (a -> a -> a) -> a -> Matrix a m n -> Matrix a m n
matScale _ _ VNil = VNil
matScale mulOp s (VCons r rs) = VCons (vecScale mulOp s r) (matScale mulOp s rs)

-- | Transpose an @m@-by-@n@ matrix into an @n@-by-@m@ matrix given the @n@-by-@0@ base @matEmptyCols n@.
matTransposeGo :: forall a {m :: Nat} {n :: Nat}. Matrix a n Zero -> Matrix a m n -> Matrix a n m
matTransposeGo emptyCols VNil = emptyCols
matTransposeGo emptyCols (VCons row rows) = vecConsCol row (matTransposeGo emptyCols rows)

-- | Compute the vector of inner products of a row against each row of a matrix.
dotRowCols ::
    forall a {n :: Nat} {p :: Nat}.
    (a -> a -> a) ->
    a ->
    (a -> a -> a) ->
    Vec a n ->
    Matrix a p n ->
    Vec a p
dotRowCols _ _ _ _ VNil = VNil
dotRowCols addOp z mulOp r (VCons col cols) =
    VCons (dotVec addOp z mulOp r col) (dotRowCols addOp z mulOp r cols)

-- | Multiply a row vector of length @n@ on the right by an @n@-by-@p@ matrix given @zeroRow = vecZero z p@.
rowMulMatAcc ::
    forall a {n :: Nat} {p :: Nat}.
    (a -> a -> a) ->
    (a -> a -> a) ->
    Vec a p ->
    Vec a n ->
    Matrix a n p ->
    Vec a p
rowMulMatAcc _ _ zeroRow VNil VNil = zeroRow
rowMulMatAcc addOp mulOp zeroRow (VCons x xs) (VCons row rows) =
    vecAdd addOp (vecScale mulOp x row) (rowMulMatAcc addOp mulOp zeroRow xs rows)

-- | Dimension-indexed matrix multiplication @(m x n) * (n x p) -> (m x p)@ given @zeroRow = vecZero z p@.
matMulAcc ::
    forall a {m :: Nat} {n :: Nat} {p :: Nat}.
    (a -> a -> a) ->
    (a -> a -> a) ->
    Vec a p ->
    Matrix a m n ->
    Matrix a n p ->
    Matrix a m p
matMulAcc _ _ _ VNil _ = VNil
matMulAcc addOp mulOp zeroRow (VCons row rows) b =
    VCons (rowMulMatAcc addOp mulOp zeroRow row b) (matMulAcc addOp mulOp zeroRow rows b)

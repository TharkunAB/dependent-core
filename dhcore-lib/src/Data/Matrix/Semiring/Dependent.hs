{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Dimension-indexed matrices over any verified semiring ('IsSemiring'),
with machine-checked proofs of the vector, transpose, and matrix semiring
laws, and concrete verified instances for 'Nat', 'Bool', and 'MultGrade'.

See Note [Row-combination matrix multiplication] and
Note [Upstreaming to dependent-math] in "Data.Algebra.Combinatory.Dependent".
-}
module Data.Matrix.Semiring.Dependent (
    -- * Re-exported matrix operations
    Matrix,
    matEntry (..),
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
    matZero (..),
    matId (..),
    matAdd (..),
    matScale (..),
    matTransposeGo (..),
    dotRowCols (..),
    rowMulMatAcc (..),
    matMulAcc (..),

    -- * Vector laws
    vecAddComm,
    vecAddAssoc,
    vecAddZeroL,
    vecAddZeroR,
    vecScaleZeroL,
    vecScaleZeroR,
    vecScaleOneL,
    vecScaleAssoc,
    vecScaleDistribL,
    vecScaleDistribR,
    dotVecComm,

    -- * Matrix addition laws
    matAddComm,
    matAddAssoc,
    matAddZeroL,
    matAddZeroR,

    -- * Row-combination and matrix multiplication laws
    rowMulMatZeroL,
    rowMulMatZeroR,
    rowMulMatScaleL,
    rowMulMatAddL,
    rowMulMatAddR,
    rowMulMatAssoc,
    matMulZeroL,
    matMulZeroR,
    matMulIdL,
    matMulIdR,
    matMulAssoc,
    matMulDistribL,
    matMulDistribR,

    -- * Transpose laws
    matTransposeInvolutive,
    matTransposeZero,
    matTransposeAdd,
    matTransposeScale,
    matTransposeId,
    rowMulMatEqDot,
    matTransposeMul,

    -- * Square matrix semiring structure and concrete instances
    squareMatrixIsSemiring,
    natMatrixIsSemiring,
    boolMatrixIsSemiring,
    gradeMatrixIsSemiring,
) where

import Data.Algebra.Dependent (
    Associative,
    Commutative,
    IsCommutativeMonoid (..),
    IsCommutativeSemiring (..),
    IsMonoid (..),
    IsSemigroup (..),
    IsSemiring (..),
    commSwapMiddle,
 )
import Data.Algebra.Semiring.Dependent (
    MultGrade (..),
    boolIsSemiring,
    gradeAdd (..),
    gradeIsSemiring,
    gradeMul (..),
    natIsSemiring,
 )
import Data.Bool.Dependent ((&&) (..), (||) (..))
import Data.Matrix.Semiring.Ops.Dependent (
    Matrix,
    consColConst (..),
    dotRowCols (..),
    dotVec (..),
    matAdd (..),
    matEntry (..),
    matId (..),
    matMulAcc (..),
    matScale (..),
    matTransposeGo (..),
    matZero (..),
    rowMulMatAcc (..),
    vecAdd (..),
    vecConsCol (..),
    vecHead (..),
    vecHeads (..),
    vecScale (..),
    vecTail (..),
    vecTails (..),
    vecZero (..),
 )
import Data.Nat.Dependent (Nat (..), mul (..), plus (..))
import Data.Type.Equality.Dependent (Inspect (..), U, cong, sym, trans, (:~:) (Refl))
import Data.Vec.Dependent (Vec (..))
import Prelude hiding ((&&), (||))

{- Note [Row-combination matrix multiplication]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'Matrix' stores an @m@-by-@n@ matrix in row-major order as @Vec (Vec a n) m@.
Passing the zero row @vecZero z p@ explicitly to 'rowMulMatAcc' and
'matMulAcc' and the empty-column accumulator @vecZero VNil n@ to
'matTransposeGo' lets GHC certify compiled source tables for every matrix
operation without dependent-argument friction.

Defining multiplication by linear combinations of rows ('rowMulMatAcc') makes
every matrix law a direct structural induction without functional
extensionality:

  * 'rowMulMatAcc' is linear in the left row ('rowMulMatZeroL',
    'rowMulMatScaleL', 'rowMulMatAddL'), so 'matMulAssoc' is a 2-line
    induction on the rows of @A@.
  * 'matId' builds @I_n@ from @1@, 'vecZero', and 'consColConst', giving
    direct structural proofs of 'matMulIdL' and 'matMulIdR'.
  * 'matTransposeGo' prepends each row as a column via 'vecConsCol', so
    'matTransposeInvolutive' and 'matTransposeMul' (via 'rowMulMatEqDot')
    hold by exact propositional equality '(:~:)'.
-}

-- | Combine two vector equalities under 'VCons'.
vconsEq ::
    forall {a} {n :: Nat} {x1 :: a} {x2 :: a} {xs1 :: Vec a n} {xs2 :: Vec a n}.
    x1 :~: x2 ->
    xs1 :~: xs2 ->
    VCons x1 xs1 :~: VCons x2 xs2
vconsEq Refl Refl = Refl

-- | Combine two binary-operator argument equalities.
binOpEq ::
    forall {a} (op :: a %U -> a %U -> a) {x1 :: a} {x2 :: a} {y1 :: a} {y2 :: a}.
    x1 :~: x2 ->
    y1 :~: y2 ->
    op x1 y1 :~: op x2 y2
binOpEq Refl Refl = Refl

-- | Combine two equalities under 'vecConsCol'.
vecConsColEq ::
    forall {a} {m :: Nat} {n :: Nat} {r1 :: Vec a m} {r2 :: Vec a m} {c1 :: Matrix a m n} {c2 :: Matrix a m n}.
    r1 :~: r2 ->
    c1 :~: c2 ->
    vecConsCol r1 c1 :~: vecConsCol r2 c2
vecConsColEq Refl Refl = Refl

-- ---------------------------------------------------------------------------
-- Vector laws
-- ---------------------------------------------------------------------------

-- | Entrywise vector addition is commutative.
vecAddComm ::
    forall {a} {n :: Nat}.
    foreach (addOp :: a -> a -> a) ->
    Commutative @a addOp ->
    foreach (xs :: Vec a n) ->
    foreach (ys :: Vec a n) ->
    vecAdd addOp xs ys :~: vecAdd addOp ys xs
vecAddComm _ _ VNil VNil = Refl
vecAddComm addOp comm (VCons x xs) (VCons y ys) =
    vconsEq (comm x y) (vecAddComm addOp comm xs ys)

-- | Entrywise vector addition is associative.
vecAddAssoc ::
    forall {a} {n :: Nat}.
    foreach (addOp :: a -> a -> a) ->
    Associative @a addOp ->
    foreach (xs :: Vec a n) ->
    foreach (ys :: Vec a n) ->
    foreach (zs :: Vec a n) ->
    vecAdd addOp (vecAdd addOp xs ys) zs :~: vecAdd addOp xs (vecAdd addOp ys zs)
vecAddAssoc _ _ VNil VNil VNil = Refl
vecAddAssoc addOp assoc (VCons x xs) (VCons y ys) (VCons z zs) =
    vconsEq (assoc x y z) (vecAddAssoc addOp assoc xs ys zs)

-- | 'vecZero' is a left identity for 'vecAdd'.
vecAddZeroL ::
    forall {a}.
    foreach (addOp :: a -> a -> a) ->
    foreach (z :: a) ->
    (foreach (x :: a) -> addOp z x :~: x) ->
    foreach (n :: Nat) ->
    foreach (xs :: Vec a n) ->
    vecAdd addOp (vecZero z n) xs :~: xs
vecAddZeroL _ _ _ Zero VNil = Refl
vecAddZeroL addOp z idL (Succ n) (VCons x xs) =
    vconsEq (idL x) (vecAddZeroL addOp z idL n xs)

-- | 'vecZero' is a right identity for 'vecAdd'.
vecAddZeroR ::
    forall {a}.
    foreach (addOp :: a -> a -> a) ->
    foreach (z :: a) ->
    (foreach (x :: a) -> addOp x z :~: x) ->
    foreach (n :: Nat) ->
    foreach (xs :: Vec a n) ->
    vecAdd addOp xs (vecZero z n) :~: xs
vecAddZeroR _ _ _ Zero VNil = Refl
vecAddZeroR addOp z idR (Succ n) (VCons x xs) =
    vconsEq (idR x) (vecAddZeroR addOp z idR n xs)

-- | Scaling any vector by @z@ yields 'vecZero'.
vecScaleZeroL ::
    forall {a}.
    foreach (mulOp :: a -> a -> a) ->
    foreach (z :: a) ->
    (foreach (x :: a) -> mulOp z x :~: z) ->
    foreach (n :: Nat) ->
    foreach (xs :: Vec a n) ->
    vecScale mulOp z xs :~: vecZero z n
vecScaleZeroL _ _ _ Zero VNil = Refl
vecScaleZeroL mulOp z zeroL (Succ n) (VCons x xs) =
    vconsEq (zeroL x) (vecScaleZeroL mulOp z zeroL n xs)

-- | Scaling 'vecZero' by any scalar yields 'vecZero'.
vecScaleZeroR ::
    forall {a}.
    foreach (mulOp :: a -> a -> a) ->
    foreach (z :: a) ->
    (foreach (x :: a) -> mulOp x z :~: z) ->
    foreach (s :: a) ->
    foreach (n :: Nat) ->
    vecScale mulOp s (vecZero z n) :~: vecZero z n
vecScaleZeroR _ _ _ _ Zero = Refl
vecScaleZeroR mulOp z zeroR s (Succ n) =
    vconsEq (zeroR s) (vecScaleZeroR mulOp z zeroR s n)

-- | Scaling any vector by @o@ leaves it unchanged.
vecScaleOneL ::
    forall {a} {n :: Nat}.
    foreach (mulOp :: a -> a -> a) ->
    foreach (o :: a) ->
    (foreach (x :: a) -> mulOp o x :~: x) ->
    foreach (xs :: Vec a n) ->
    vecScale mulOp o xs :~: xs
vecScaleOneL _ _ _ VNil = Refl
vecScaleOneL mulOp o oneL (VCons x xs) =
    vconsEq (oneL x) (vecScaleOneL mulOp o oneL xs)

-- | Scalar multiplication associates with semiring multiplication.
vecScaleAssoc ::
    forall {a} {n :: Nat}.
    foreach (mulOp :: a -> a -> a) ->
    Associative @a mulOp ->
    foreach (s :: a) ->
    foreach (t :: a) ->
    foreach (xs :: Vec a n) ->
    vecScale mulOp (mulOp s t) xs :~: vecScale mulOp s (vecScale mulOp t xs)
vecScaleAssoc _ _ _ _ VNil = Refl
vecScaleAssoc mulOp assoc s t (VCons x xs) =
    vconsEq (assoc s t x) (vecScaleAssoc mulOp assoc s t xs)

-- | Scalar multiplication distributes over 'vecAdd' on the left.
vecScaleDistribL ::
    forall {a} {n :: Nat}.
    foreach (addOp :: a -> a -> a) ->
    foreach (mulOp :: a -> a -> a) ->
    (foreach (s :: a) -> foreach (x :: a) -> foreach (y :: a) -> mulOp s (addOp x y) :~: addOp (mulOp s x) (mulOp s y)) ->
    foreach (s :: a) ->
    foreach (xs :: Vec a n) ->
    foreach (ys :: Vec a n) ->
    vecScale mulOp s (vecAdd addOp xs ys) :~: vecAdd addOp (vecScale mulOp s xs) (vecScale mulOp s ys)
vecScaleDistribL _ _ _ _ VNil VNil = Refl
vecScaleDistribL addOp mulOp distL s (VCons x xs) (VCons y ys) =
    vconsEq (distL s x y) (vecScaleDistribL addOp mulOp distL s xs ys)

-- | Scalar multiplication distributes over scalar addition on the right.
vecScaleDistribR ::
    forall {a} {n :: Nat}.
    foreach (addOp :: a -> a -> a) ->
    foreach (mulOp :: a -> a -> a) ->
    (foreach (s :: a) -> foreach (t :: a) -> foreach (x :: a) -> mulOp (addOp s t) x :~: addOp (mulOp s x) (mulOp t x)) ->
    foreach (s :: a) ->
    foreach (t :: a) ->
    foreach (xs :: Vec a n) ->
    vecScale mulOp (addOp s t) xs :~: vecAdd addOp (vecScale mulOp s xs) (vecScale mulOp t xs)
vecScaleDistribR _ _ _ _ _ VNil = Refl
vecScaleDistribR addOp mulOp distR s t (VCons x xs) =
    vconsEq (distR s t x) (vecScaleDistribR addOp mulOp distR s t xs)

-- | Four-way interchange for entrywise vector addition.
vecAddSwapMiddle ::
    forall {a} {n :: Nat}.
    foreach (addOp :: a -> a -> a) ->
    (foreach (x :: a) -> foreach (y :: a) -> Inspect (addOp x y)) ->
    Associative @a addOp ->
    Commutative @a addOp ->
    foreach (u :: Vec a n) ->
    foreach (v :: Vec a n) ->
    foreach (w :: Vec a n) ->
    foreach (t :: Vec a n) ->
    vecAdd addOp (vecAdd addOp u v) (vecAdd addOp w t)
        :~: vecAdd addOp (vecAdd addOp u w) (vecAdd addOp v t)
vecAddSwapMiddle _ _ _ _ VNil VNil VNil VNil = Refl
vecAddSwapMiddle addOp evalAdd assoc comm (VCons a1 as1) (VCons b1 bs1) (VCons c1 cs1) (VCons d1 ds1) =
    vconsEq
        (commSwapMiddle evalAdd assoc comm a1 b1 c1 d1)
        (vecAddSwapMiddle addOp evalAdd assoc comm as1 bs1 cs1 ds1)

-- | Certified evaluator for 'vecScale' built from a scalar 'evalMul'.
inspectVecScale ::
    forall {a} {n :: Nat}.
    foreach (mulOp :: a -> a -> a) ->
    (foreach (x :: a) -> foreach (y :: a) -> Inspect (mulOp x y)) ->
    foreach (s :: a) ->
    foreach (xs :: Vec a n) ->
    Inspect (vecScale mulOp s xs)
inspectVecScale _ _ _ VNil = Reveal VNil Refl
inspectVecScale mulOp evalMul s (VCons x xs) =
    case evalMul s x of
        Reveal sx Refl -> case inspectVecScale mulOp evalMul s xs of
            Reveal sxs Refl -> Reveal (VCons sx sxs) Refl

-- | Certified evaluator for 'vecAdd' built from a scalar 'evalAdd'.
inspectVecAdd ::
    forall {a} {n :: Nat}.
    foreach (addOp :: a -> a -> a) ->
    (foreach (x :: a) -> foreach (y :: a) -> Inspect (addOp x y)) ->
    foreach (xs :: Vec a n) ->
    foreach (ys :: Vec a n) ->
    Inspect (vecAdd addOp xs ys)
inspectVecAdd _ _ VNil VNil = Reveal VNil Refl
inspectVecAdd addOp evalAdd (VCons x xs) (VCons y ys) =
    case evalAdd x y of
        Reveal xy Refl -> case inspectVecAdd addOp evalAdd xs ys of
            Reveal xys Refl -> Reveal (VCons xy xys) Refl

-- | Certified evaluator for 'rowMulMatAcc'.
inspectRowMulMat ::
    forall {a} {n :: Nat} {p :: Nat}.
    foreach (addOp :: a -> a -> a) ->
    (foreach (x :: a) -> foreach (y :: a) -> Inspect (addOp x y)) ->
    foreach (mulOp :: a -> a -> a) ->
    (foreach (x :: a) -> foreach (y :: a) -> Inspect (mulOp x y)) ->
    foreach (zeroRow :: Vec a p) ->
    foreach (r :: Vec a n) ->
    foreach (b :: Matrix a n p) ->
    Inspect (rowMulMatAcc addOp mulOp zeroRow r b)
inspectRowMulMat _ _ _ _ zeroRow VNil VNil = Reveal zeroRow Refl
inspectRowMulMat addOp evalAdd mulOp evalMul zeroRow (VCons x xs) (VCons row rows) =
    case inspectVecScale mulOp evalMul x row of
        Reveal sRow Refl -> case inspectRowMulMat addOp evalAdd mulOp evalMul zeroRow xs rows of
            Reveal rest Refl -> inspectVecAdd addOp evalAdd sRow rest

-- | Inner product is symmetric when semiring multiplication is commutative.
dotVecComm ::
    forall {a} {n :: Nat}.
    foreach (addOp :: a -> a -> a) ->
    foreach (z :: a) ->
    foreach (mulOp :: a -> a -> a) ->
    Commutative @a mulOp ->
    foreach (xs :: Vec a n) ->
    foreach (ys :: Vec a n) ->
    dotVec addOp z mulOp xs ys :~: dotVec addOp z mulOp ys xs
dotVecComm _ _ _ _ VNil VNil = Refl
dotVecComm addOp z mulOp mulC (VCons x xs) (VCons y ys) =
    binOpEq @addOp (mulC x y) (dotVecComm addOp z mulOp mulC xs ys)

-- ---------------------------------------------------------------------------
-- Matrix addition laws
-- ---------------------------------------------------------------------------

-- | Matrix addition is commutative.
matAddComm ::
    forall {a} {m :: Nat} {n :: Nat}.
    foreach (addOp :: a -> a -> a) ->
    Commutative @a addOp ->
    foreach (x :: Matrix a m n) ->
    foreach (y :: Matrix a m n) ->
    matAdd addOp x y :~: matAdd addOp y x
matAddComm _ _ VNil VNil = Refl
matAddComm addOp comm (VCons r1 rs1) (VCons r2 rs2) =
    vconsEq (vecAddComm addOp comm r1 r2) (matAddComm addOp comm rs1 rs2)

-- | Matrix addition is associative.
matAddAssoc ::
    forall {a} {m :: Nat} {n :: Nat}.
    foreach (addOp :: a -> a -> a) ->
    Associative @a addOp ->
    foreach (x :: Matrix a m n) ->
    foreach (y :: Matrix a m n) ->
    foreach (z :: Matrix a m n) ->
    matAdd addOp (matAdd addOp x y) z :~: matAdd addOp x (matAdd addOp y z)
matAddAssoc _ _ VNil VNil VNil = Refl
matAddAssoc addOp assoc (VCons r1 rs1) (VCons r2 rs2) (VCons r3 rs3) =
    vconsEq (vecAddAssoc addOp assoc r1 r2 r3) (matAddAssoc addOp assoc rs1 rs2 rs3)

-- | 'matZero' is a left identity for 'matAdd'.
matAddZeroL ::
    forall {a}.
    foreach (addOp :: a -> a -> a) ->
    foreach (z :: a) ->
    (foreach (x :: a) -> addOp z x :~: x) ->
    foreach (m :: Nat) ->
    foreach (n :: Nat) ->
    foreach (mat :: Matrix a m n) ->
    matAdd addOp (matZero z m n) mat :~: mat
matAddZeroL _ _ _ Zero _ VNil = Refl
matAddZeroL addOp z idL (Succ m) n (VCons r rs) =
    vconsEq (vecAddZeroL addOp z idL n r) (matAddZeroL addOp z idL m n rs)

-- | 'matZero' is a right identity for 'matAdd'.
matAddZeroR ::
    forall {a}.
    foreach (addOp :: a -> a -> a) ->
    foreach (z :: a) ->
    (foreach (x :: a) -> addOp x z :~: x) ->
    foreach (m :: Nat) ->
    foreach (n :: Nat) ->
    foreach (mat :: Matrix a m n) ->
    matAdd addOp mat (matZero z m n) :~: mat
matAddZeroR _ _ _ Zero _ VNil = Refl
matAddZeroR addOp z idR (Succ m) n (VCons r rs) =
    vconsEq (vecAddZeroR addOp z idR n r) (matAddZeroR addOp z idR m n rs)

-- ---------------------------------------------------------------------------
-- Row-combination and matrix multiplication laws
-- ---------------------------------------------------------------------------

-- | Multiplying a zero row on the right by any matrix yields a zero row.
rowMulMatZeroL ::
    forall {a}.
    foreach (addOp :: a -> a -> a) ->
    foreach (z :: a) ->
    foreach (mulOp :: a -> a -> a) ->
    foreach (o :: a) ->
    IsSemiring addOp z mulOp o ->
    foreach (n :: Nat) ->
    foreach (p :: Nat) ->
    foreach (b :: Matrix a n p) ->
    rowMulMatAcc addOp mulOp (vecZero z p) (vecZero z n) b :~: vecZero z p
rowMulMatZeroL _ _ _ _ _ Zero _ VNil = Refl
rowMulMatZeroL addOp z mulOp o sr@(MkIsSemiring (MkIsCommutativeMonoid (MkIsMonoid _ addIdL _) _) _ _ _ mulZeroL _) (Succ n) p (VCons row rows) =
    case vecScaleZeroL mulOp z mulZeroL p row of
        Refl -> case rowMulMatZeroL addOp z mulOp o sr n p rows of
            Refl -> vecAddZeroL addOp z addIdL p (vecZero z p)

-- | Multiplying any row on the right by a zero matrix yields a zero row.
rowMulMatZeroR ::
    forall {a}.
    foreach (addOp :: a -> a -> a) ->
    foreach (z :: a) ->
    foreach (mulOp :: a -> a -> a) ->
    foreach (o :: a) ->
    IsSemiring addOp z mulOp o ->
    foreach (n :: Nat) ->
    foreach (p :: Nat) ->
    foreach (r :: Vec a n) ->
    rowMulMatAcc addOp mulOp (vecZero z p) r (matZero z n p) :~: vecZero z p
rowMulMatZeroR _ _ _ _ _ Zero _ VNil = Refl
rowMulMatZeroR addOp z mulOp o sr@(MkIsSemiring (MkIsCommutativeMonoid (MkIsMonoid _ addIdL _) _) _ _ _ _ mulZeroR) (Succ n) p (VCons x xs) =
    case vecScaleZeroR mulOp z mulZeroR x p of
        Refl -> case rowMulMatZeroR addOp z mulOp o sr n p xs of
            Refl -> vecAddZeroL addOp z addIdL p (vecZero z p)

-- | Left scaling commutes with 'rowMulMatAcc'.
rowMulMatScaleL ::
    forall {a} {n :: Nat}.
    foreach (addOp :: a -> a -> a) ->
    (foreach (x :: a) -> foreach (y :: a) -> Inspect (addOp x y)) ->
    foreach (z :: a) ->
    foreach (mulOp :: a -> a -> a) ->
    (foreach (x :: a) -> foreach (y :: a) -> Inspect (mulOp x y)) ->
    foreach (o :: a) ->
    IsSemiring addOp z mulOp o ->
    foreach (p :: Nat) ->
    foreach (s :: a) ->
    foreach (r :: Vec a n) ->
    foreach (b :: Matrix a n p) ->
    rowMulMatAcc addOp mulOp (vecZero z p) (vecScale mulOp s r) b
        :~: vecScale mulOp s (rowMulMatAcc addOp mulOp (vecZero z p) r b)
rowMulMatScaleL _ _ z mulOp _ _ (MkIsSemiring _ _ _ _ _ mulZeroR) p s VNil VNil =
    sym (vecScaleZeroR mulOp z mulZeroR s p)
rowMulMatScaleL
    addOp
    evalAdd
    z
    mulOp
    evalMul
    o
    sr@(MkIsSemiring _ (MkIsMonoid (MkIsSemigroup mulAssoc) _ _) distL _ _ _)
    p
    s
    (VCons x xs)
    (VCons row rows) =
        case inspectVecScale mulOp evalMul x row of
            Reveal xRow Refl -> case inspectRowMulMat addOp evalAdd mulOp evalMul (vecZero z p) xs rows of
                Reveal rest Refl ->
                    case vecScaleAssoc mulOp mulAssoc s x row of
                        Refl -> case rowMulMatScaleL addOp evalAdd z mulOp evalMul o sr p s xs rows of
                            Refl -> sym (vecScaleDistribL addOp mulOp distL s xRow rest)

-- | 'rowMulMatAcc' distributes over left vector addition.
rowMulMatAddL ::
    forall {a} {n :: Nat}.
    foreach (addOp :: a -> a -> a) ->
    (foreach (x :: a) -> foreach (y :: a) -> Inspect (addOp x y)) ->
    foreach (z :: a) ->
    foreach (mulOp :: a -> a -> a) ->
    (foreach (x :: a) -> foreach (y :: a) -> Inspect (mulOp x y)) ->
    foreach (o :: a) ->
    IsSemiring addOp z mulOp o ->
    foreach (p :: Nat) ->
    foreach (r1 :: Vec a n) ->
    foreach (r2 :: Vec a n) ->
    foreach (b :: Matrix a n p) ->
    rowMulMatAcc addOp mulOp (vecZero z p) (vecAdd addOp r1 r2) b
        :~: vecAdd addOp (rowMulMatAcc addOp mulOp (vecZero z p) r1 b) (rowMulMatAcc addOp mulOp (vecZero z p) r2 b)
rowMulMatAddL addOp _ z _ _ _ (MkIsSemiring (MkIsCommutativeMonoid (MkIsMonoid _ addIdL _) _) _ _ _ _ _) p VNil VNil VNil =
    sym (vecAddZeroL addOp z addIdL p (vecZero z p))
rowMulMatAddL
    addOp
    evalAdd
    z
    mulOp
    evalMul
    o
    sr@(MkIsSemiring (MkIsCommutativeMonoid (MkIsMonoid (MkIsSemigroup addAssoc) _ _) addComm) _ _ distR _ _)
    p
    (VCons x1 xs1)
    (VCons x2 xs2)
    (VCons row rows) =
        case inspectVecScale mulOp evalMul x1 row of
            Reveal s1 Refl -> case inspectVecScale mulOp evalMul x2 row of
                Reveal s2 Refl -> case inspectRowMulMat addOp evalAdd mulOp evalMul (vecZero z p) xs1 rows of
                    Reveal r1' Refl -> case inspectRowMulMat addOp evalAdd mulOp evalMul (vecZero z p) xs2 rows of
                        Reveal r2' Refl ->
                            case vecScaleDistribR addOp mulOp distR x1 x2 row of
                                Refl -> case rowMulMatAddL addOp evalAdd z mulOp evalMul o sr p xs1 xs2 rows of
                                    Refl -> vecAddSwapMiddle addOp evalAdd addAssoc addComm s1 s2 r1' r2'

-- | 'rowMulMatAcc' distributes over right matrix addition.
rowMulMatAddR ::
    forall {a} {n :: Nat}.
    foreach (addOp :: a -> a -> a) ->
    (foreach (x :: a) -> foreach (y :: a) -> Inspect (addOp x y)) ->
    foreach (z :: a) ->
    foreach (mulOp :: a -> a -> a) ->
    (foreach (x :: a) -> foreach (y :: a) -> Inspect (mulOp x y)) ->
    foreach (o :: a) ->
    IsSemiring addOp z mulOp o ->
    foreach (p :: Nat) ->
    foreach (r :: Vec a n) ->
    foreach (b1 :: Matrix a n p) ->
    foreach (b2 :: Matrix a n p) ->
    rowMulMatAcc addOp mulOp (vecZero z p) r (matAdd addOp b1 b2)
        :~: vecAdd addOp (rowMulMatAcc addOp mulOp (vecZero z p) r b1) (rowMulMatAcc addOp mulOp (vecZero z p) r b2)
rowMulMatAddR addOp _ z _ _ _ (MkIsSemiring (MkIsCommutativeMonoid (MkIsMonoid _ addIdL _) _) _ _ _ _ _) p VNil VNil VNil =
    sym (vecAddZeroL addOp z addIdL p (vecZero z p))
rowMulMatAddR
    addOp
    evalAdd
    z
    mulOp
    evalMul
    o
    sr@(MkIsSemiring (MkIsCommutativeMonoid (MkIsMonoid (MkIsSemigroup addAssoc) _ _) addComm) _ distL _ _ _)
    p
    (VCons x xs)
    (VCons row1 rows1)
    (VCons row2 rows2) =
        case inspectVecScale mulOp evalMul x row1 of
            Reveal s1 Refl -> case inspectVecScale mulOp evalMul x row2 of
                Reveal s2 Refl -> case inspectRowMulMat addOp evalAdd mulOp evalMul (vecZero z p) xs rows1 of
                    Reveal r1' Refl -> case inspectRowMulMat addOp evalAdd mulOp evalMul (vecZero z p) xs rows2 of
                        Reveal r2' Refl ->
                            case vecScaleDistribL addOp mulOp distL x row1 row2 of
                                Refl -> case rowMulMatAddR addOp evalAdd z mulOp evalMul o sr p xs rows1 rows2 of
                                    Refl -> vecAddSwapMiddle addOp evalAdd addAssoc addComm s1 s2 r1' r2'

-- | Associativity of 'rowMulMatAcc' with 'matMulAcc'.
rowMulMatAssoc ::
    forall {a} {n :: Nat}.
    foreach (addOp :: a -> a -> a) ->
    (foreach (x :: a) -> foreach (y :: a) -> Inspect (addOp x y)) ->
    foreach (z :: a) ->
    foreach (mulOp :: a -> a -> a) ->
    (foreach (x :: a) -> foreach (y :: a) -> Inspect (mulOp x y)) ->
    foreach (o :: a) ->
    IsSemiring addOp z mulOp o ->
    foreach (p :: Nat) ->
    foreach (q :: Nat) ->
    foreach (r :: Vec a n) ->
    foreach (b :: Matrix a n p) ->
    foreach (c :: Matrix a p q) ->
    rowMulMatAcc addOp mulOp (vecZero z q) (rowMulMatAcc addOp mulOp (vecZero z p) r b) c
        :~: rowMulMatAcc addOp mulOp (vecZero z q) r (matMulAcc addOp mulOp (vecZero z q) b c)
rowMulMatAssoc addOp _ z mulOp _ o sr p q VNil VNil c =
    rowMulMatZeroL addOp z mulOp o sr p q c
rowMulMatAssoc addOp evalAdd z mulOp evalMul o sr p q (VCons x xs) (VCons row rows) c =
    case inspectVecScale mulOp evalMul x row of
        Reveal xRow Refl -> case inspectRowMulMat addOp evalAdd mulOp evalMul (vecZero z p) xs rows of
            Reveal rest Refl ->
                trans
                    (rowMulMatAddL addOp evalAdd z mulOp evalMul o sr q xRow rest c)
                    ( case rowMulMatScaleL addOp evalAdd z mulOp evalMul o sr q x row c of
                        Refl -> case rowMulMatAssoc addOp evalAdd z mulOp evalMul o sr p q xs rows c of
                            Refl -> Refl
                    )

-- | Multiplying a zero matrix on the left yields a zero matrix.
matMulZeroL ::
    forall {a}.
    foreach (addOp :: a -> a -> a) ->
    foreach (z :: a) ->
    foreach (mulOp :: a -> a -> a) ->
    foreach (o :: a) ->
    IsSemiring addOp z mulOp o ->
    foreach (m :: Nat) ->
    foreach (n :: Nat) ->
    foreach (p :: Nat) ->
    foreach (b :: Matrix a n p) ->
    matMulAcc addOp mulOp (vecZero z p) (matZero z m n) b :~: matZero z m p
matMulZeroL _ _ _ _ _ Zero _ _ _ = Refl
matMulZeroL addOp z mulOp o sr (Succ m) n p b =
    vconsEq
        (rowMulMatZeroL addOp z mulOp o sr n p b)
        (matMulZeroL addOp z mulOp o sr m n p b)

-- | Multiplying a zero matrix on the right yields a zero matrix.
matMulZeroR ::
    forall {a} {m :: Nat}.
    foreach (addOp :: a -> a -> a) ->
    foreach (z :: a) ->
    foreach (mulOp :: a -> a -> a) ->
    foreach (o :: a) ->
    IsSemiring addOp z mulOp o ->
    foreach (n :: Nat) ->
    foreach (p :: Nat) ->
    foreach (mA :: Matrix a m n) ->
    matMulAcc addOp mulOp (vecZero z p) mA (matZero z n p) :~: matZero z m p
matMulZeroR _ _ _ _ _ _ _ VNil = Refl
matMulZeroR addOp z mulOp o sr n p (VCons row rows) =
    vconsEq
        (rowMulMatZeroR addOp z mulOp o sr n p row)
        (matMulZeroR addOp z mulOp o sr n p rows)

-- | Helper for 'matMulIdL': multiplying @consColConst z mA@ skips the first row of @b@.
matMulConsColZero ::
    forall {a} {m :: Nat} {n :: Nat}.
    foreach (addOp :: a -> a -> a) ->
    (foreach (x :: a) -> foreach (y :: a) -> Inspect (addOp x y)) ->
    foreach (z :: a) ->
    foreach (mulOp :: a -> a -> a) ->
    (foreach (x :: a) -> foreach (y :: a) -> Inspect (mulOp x y)) ->
    foreach (o :: a) ->
    IsSemiring addOp z mulOp o ->
    foreach (p :: Nat) ->
    foreach (mA :: Matrix a m n) ->
    foreach (b0 :: Vec a p) ->
    foreach (bs :: Matrix a n p) ->
    matMulAcc addOp mulOp (vecZero z p) (consColConst z mA) (VCons b0 bs) :~: matMulAcc addOp mulOp (vecZero z p) mA bs
matMulConsColZero _ _ _ _ _ _ _ _ VNil _ _ = Refl
matMulConsColZero
    addOp
    evalAdd
    z
    mulOp
    evalMul
    o
    sr@(MkIsSemiring (MkIsCommutativeMonoid (MkIsMonoid _ addIdL _) _) _ _ _ mulZeroL _)
    p
    (VCons row rows)
    b0
    bs =
        case inspectRowMulMat addOp evalAdd mulOp evalMul (vecZero z p) row bs of
            Reveal rest Refl ->
                case vecScaleZeroL mulOp z mulZeroL p b0 of
                    Refl -> case vecAddZeroL addOp z addIdL p rest of
                        Refl -> case matMulConsColZero addOp evalAdd z mulOp evalMul o sr p rows b0 bs of
                            Refl -> Refl

-- | 'matId' is a left identity for 'matMulAcc'.
matMulIdL ::
    forall {a}.
    foreach (addOp :: a -> a -> a) ->
    (foreach (x :: a) -> foreach (y :: a) -> Inspect (addOp x y)) ->
    foreach (z :: a) ->
    foreach (mulOp :: a -> a -> a) ->
    (foreach (x :: a) -> foreach (y :: a) -> Inspect (mulOp x y)) ->
    foreach (o :: a) ->
    IsSemiring addOp z mulOp o ->
    foreach (n :: Nat) ->
    foreach (p :: Nat) ->
    foreach (b :: Matrix a n p) ->
    matMulAcc addOp mulOp (vecZero z p) (matId z o n) b :~: b
matMulIdL _ _ _ _ _ _ _ Zero _ VNil = Refl
matMulIdL
    addOp
    evalAdd
    z
    mulOp
    evalMul
    o
    sr@(MkIsSemiring (MkIsCommutativeMonoid (MkIsMonoid _ _ addIdR) _) (MkIsMonoid _ mulOneL _) _ _ _ _)
    (Succ n)
    p
    (VCons b0 bs) =
        case vecScaleOneL mulOp o mulOneL b0 of
            Refl -> case rowMulMatZeroL addOp z mulOp o sr n p bs of
                Refl -> case vecAddZeroR addOp z addIdR p b0 of
                    Refl ->
                        case trans
                            (matMulConsColZero addOp evalAdd z mulOp evalMul o sr p (matId z o n) b0 bs)
                            (matMulIdL addOp evalAdd z mulOp evalMul o sr n p bs) of
                            Refl -> Refl

-- | Helper for 'matMulIdR': multiplying a row by @consColConst z b@ prepends @z@.
rowMulConsColZero ::
    forall {a} {n :: Nat}.
    foreach (addOp :: a -> a -> a) ->
    foreach (z :: a) ->
    foreach (mulOp :: a -> a -> a) ->
    foreach (o :: a) ->
    IsSemiring addOp z mulOp o ->
    foreach (p :: Nat) ->
    foreach (r :: Vec a n) ->
    foreach (b :: Matrix a n p) ->
    rowMulMatAcc addOp mulOp (vecZero z (Succ p)) r (consColConst z b)
        :~: VCons z (rowMulMatAcc addOp mulOp (vecZero z p) r b)
rowMulConsColZero _ _ _ _ _ _ VNil VNil = Refl
rowMulConsColZero
    addOp
    z
    mulOp
    o
    sr@(MkIsSemiring (MkIsCommutativeMonoid (MkIsMonoid _ addIdL _) _) _ _ _ _ mulZeroR)
    p
    (VCons x xs)
    (VCons _ rows) =
        case rowMulConsColZero addOp z mulOp o sr p xs rows of
            Refl -> vconsEq (trans (binOpEq @addOp (mulZeroR x) Refl) (addIdL z)) Refl

-- | Helper for 'matMulIdR': multiplying any row on the right by 'matId' leaves it unchanged.
rowMulIdR ::
    forall {a}.
    foreach (addOp :: a -> a -> a) ->
    (foreach (x :: a) -> foreach (y :: a) -> Inspect (addOp x y)) ->
    foreach (z :: a) ->
    foreach (mulOp :: a -> a -> a) ->
    (foreach (x :: a) -> foreach (y :: a) -> Inspect (mulOp x y)) ->
    foreach (o :: a) ->
    IsSemiring addOp z mulOp o ->
    foreach (n :: Nat) ->
    foreach (r :: Vec a n) ->
    rowMulMatAcc addOp mulOp (vecZero z n) r (matId z o n) :~: r
rowMulIdR _ _ _ _ _ _ _ Zero VNil = Refl
rowMulIdR
    addOp
    evalAdd
    z
    mulOp
    evalMul
    o
    sr@(MkIsSemiring (MkIsCommutativeMonoid (MkIsMonoid _ addIdL addIdR) _) (MkIsMonoid _ _ mulOneR) _ _ _ mulZeroR)
    (Succ n)
    r =
        case r of
            VCons x xs ->
                case rowMulConsColZero addOp z mulOp o sr n xs (matId z o n) of
                    Refl -> case vecScaleZeroR mulOp z mulZeroR x n of
                        Refl -> case rowMulIdR addOp evalAdd z mulOp evalMul o sr n xs of
                            Refl -> vconsEq (trans (binOpEq @addOp (mulOneR x) Refl) (addIdR x)) (vecAddZeroL addOp z addIdL n xs)

-- | 'matId' is a right identity for 'matMulAcc'.
matMulIdR ::
    forall {a} {m :: Nat}.
    foreach (addOp :: a -> a -> a) ->
    (foreach (x :: a) -> foreach (y :: a) -> Inspect (addOp x y)) ->
    foreach (z :: a) ->
    foreach (mulOp :: a -> a -> a) ->
    (foreach (x :: a) -> foreach (y :: a) -> Inspect (mulOp x y)) ->
    foreach (o :: a) ->
    IsSemiring addOp z mulOp o ->
    foreach (n :: Nat) ->
    foreach (mA :: Matrix a m n) ->
    matMulAcc addOp mulOp (vecZero z n) mA (matId z o n) :~: mA
matMulIdR _ _ _ _ _ _ _ _ VNil = Refl
matMulIdR addOp evalAdd z mulOp evalMul o sr n (VCons row rows) =
    vconsEq
        (rowMulIdR addOp evalAdd z mulOp evalMul o sr n row)
        (matMulIdR addOp evalAdd z mulOp evalMul o sr n rows)

-- | Matrix multiplication is associative across any compatible dimensions @(m x n) * (n x p) * (p x q)@.
matMulAssoc ::
    forall {a} {m :: Nat} {n :: Nat}.
    foreach (addOp :: a -> a -> a) ->
    (foreach (x :: a) -> foreach (y :: a) -> Inspect (addOp x y)) ->
    foreach (z :: a) ->
    foreach (mulOp :: a -> a -> a) ->
    (foreach (x :: a) -> foreach (y :: a) -> Inspect (mulOp x y)) ->
    foreach (o :: a) ->
    IsSemiring addOp z mulOp o ->
    foreach (p :: Nat) ->
    foreach (q :: Nat) ->
    foreach (mA :: Matrix a m n) ->
    foreach (mB :: Matrix a n p) ->
    foreach (mC :: Matrix a p q) ->
    matMulAcc addOp mulOp (vecZero z q) (matMulAcc addOp mulOp (vecZero z p) mA mB) mC
        :~: matMulAcc addOp mulOp (vecZero z q) mA (matMulAcc addOp mulOp (vecZero z q) mB mC)
matMulAssoc _ _ _ _ _ _ _ _ _ VNil _ _ = Refl
matMulAssoc addOp evalAdd z mulOp evalMul o sr p q (VCons row rows) mB mC =
    vconsEq
        (rowMulMatAssoc addOp evalAdd z mulOp evalMul o sr p q row mB mC)
        (matMulAssoc addOp evalAdd z mulOp evalMul o sr p q rows mB mC)

-- | Matrix multiplication distributes over matrix addition on the left.
matMulDistribL ::
    forall {a} {m :: Nat} {n :: Nat}.
    foreach (addOp :: a -> a -> a) ->
    (foreach (x :: a) -> foreach (y :: a) -> Inspect (addOp x y)) ->
    foreach (z :: a) ->
    foreach (mulOp :: a -> a -> a) ->
    (foreach (x :: a) -> foreach (y :: a) -> Inspect (mulOp x y)) ->
    foreach (o :: a) ->
    IsSemiring addOp z mulOp o ->
    foreach (p :: Nat) ->
    foreach (mA :: Matrix a m n) ->
    foreach (b1 :: Matrix a n p) ->
    foreach (b2 :: Matrix a n p) ->
    matMulAcc addOp mulOp (vecZero z p) mA (matAdd addOp b1 b2)
        :~: matAdd addOp (matMulAcc addOp mulOp (vecZero z p) mA b1) (matMulAcc addOp mulOp (vecZero z p) mA b2)
matMulDistribL _ _ _ _ _ _ _ _ VNil _ _ = Refl
matMulDistribL addOp evalAdd z mulOp evalMul o sr p (VCons row rows) b1 b2 =
    vconsEq
        (rowMulMatAddR addOp evalAdd z mulOp evalMul o sr p row b1 b2)
        (matMulDistribL addOp evalAdd z mulOp evalMul o sr p rows b1 b2)

-- | Matrix multiplication distributes over matrix addition on the right.
matMulDistribR ::
    forall {a} {m :: Nat} {n :: Nat}.
    foreach (addOp :: a -> a -> a) ->
    (foreach (x :: a) -> foreach (y :: a) -> Inspect (addOp x y)) ->
    foreach (z :: a) ->
    foreach (mulOp :: a -> a -> a) ->
    (foreach (x :: a) -> foreach (y :: a) -> Inspect (mulOp x y)) ->
    foreach (o :: a) ->
    IsSemiring addOp z mulOp o ->
    foreach (p :: Nat) ->
    foreach (a1 :: Matrix a m n) ->
    foreach (a2 :: Matrix a m n) ->
    foreach (b :: Matrix a n p) ->
    matMulAcc addOp mulOp (vecZero z p) (matAdd addOp a1 a2) b
        :~: matAdd addOp (matMulAcc addOp mulOp (vecZero z p) a1 b) (matMulAcc addOp mulOp (vecZero z p) a2 b)
matMulDistribR _ _ _ _ _ _ _ _ VNil VNil _ = Refl
matMulDistribR addOp evalAdd z mulOp evalMul o sr p (VCons r1 rs1) (VCons r2 rs2) b =
    vconsEq
        (rowMulMatAddL addOp evalAdd z mulOp evalMul o sr p r1 r2 b)
        (matMulDistribR addOp evalAdd z mulOp evalMul o sr p rs1 rs2 b)

-- ---------------------------------------------------------------------------
-- Transpose laws
-- ---------------------------------------------------------------------------

-- | Transposing @vecZero VNil n@ recovers @VNil@.
matTransposeEmptyCols ::
    forall {a}.
    foreach (n :: Nat) ->
    matTransposeGo (VNil :: Matrix a Zero Zero) (vecZero VNil n) :~: VNil
matTransposeEmptyCols Zero = Refl
matTransposeEmptyCols (Succ n) = vecConsColEq Refl (matTransposeEmptyCols n)

-- | Transposing @vecConsCol r cs@ places @r@ as the first row above the transpose of @cs@.
matTransposeVecConsCol ::
    forall {a} {m :: Nat}.
    foreach (n :: Nat) ->
    foreach (r :: Vec a n) ->
    foreach (cs :: Matrix a n m) ->
    matTransposeGo (vecZero VNil (Succ m)) (vecConsCol r cs)
        :~: VCons r (matTransposeGo (vecZero VNil m) cs)
matTransposeVecConsCol Zero VNil VNil = Refl
matTransposeVecConsCol (Succ n) (VCons _ xs) (VCons _ cs) =
    case matTransposeVecConsCol n xs cs of
        Refl -> Refl

-- | Matrix transposition is an involution.
matTransposeInvolutive ::
    forall {a}.
    foreach (m :: Nat) ->
    foreach (n :: Nat) ->
    foreach (mat :: Matrix a m n) ->
    matTransposeGo (vecZero VNil m) (matTransposeGo (vecZero VNil n) mat) :~: mat
matTransposeInvolutive Zero n VNil = matTransposeEmptyCols n
matTransposeInvolutive (Succ m) n (VCons r rs) =
    trans
        (matTransposeVecConsCol n r (matTransposeGo (vecZero VNil n) rs))
        (cong (VCons r) (matTransposeInvolutive m n rs))

consColZeroEqConst ::
    forall {a} {n :: Nat}.
    foreach (z :: a) ->
    foreach (m :: Nat) ->
    foreach (x :: Matrix a m n) ->
    vecConsCol (vecZero z m) x :~: consColConst z x
consColZeroEqConst _ Zero VNil = Refl
consColZeroEqConst z (Succ m) (VCons r rs) = cong (VCons (VCons z r)) (consColZeroEqConst z m rs)

-- | Transposing a zero matrix swaps its dimensions.
matTransposeZero ::
    forall {a}.
    foreach (z :: a) ->
    foreach (m :: Nat) ->
    foreach (n :: Nat) ->
    matTransposeGo (vecZero VNil n) (matZero z m n) :~: matZero z n m
matTransposeZero _ Zero Zero = Refl
matTransposeZero z Zero (Succ n) = cong (VCons VNil) (matTransposeZero z Zero n)
matTransposeZero z (Succ m) n =
    trans
        (vecConsColEq Refl (matTransposeZero z m n))
        (vecConsColZeroMat z n m)
  where
    vecConsColZeroMat ::
        foreach (z0 :: a) ->
        foreach (k :: Nat) ->
        foreach (j :: Nat) ->
        vecConsCol (vecZero z0 k) (matZero z0 k j) :~: matZero z0 k (Succ j)
    vecConsColZeroMat _ Zero _ = Refl
    vecConsColZeroMat z0 (Succ k) j = vconsEq Refl (vecConsColZeroMat z0 k j)

vecConsColAdd ::
    forall {a} {m :: Nat} {n :: Nat}.
    foreach (addOp :: a -> a -> a) ->
    foreach (r1 :: Vec a n) ->
    foreach (r2 :: Vec a n) ->
    foreach (c1 :: Matrix a n m) ->
    foreach (c2 :: Matrix a n m) ->
    vecConsCol (vecAdd addOp r1 r2) (matAdd addOp c1 c2)
        :~: matAdd addOp (vecConsCol r1 c1) (vecConsCol r2 c2)
vecConsColAdd _ VNil VNil VNil VNil = Refl
vecConsColAdd addOp (VCons _ xs1) (VCons _ xs2) (VCons _ rows1) (VCons _ rows2) =
    vconsEq Refl (vecConsColAdd addOp xs1 xs2 rows1 rows2)

matAddEmptyCols ::
    forall {a}.
    foreach (addOp :: a -> a -> a) ->
    foreach (n :: Nat) ->
    matAdd addOp (vecZero VNil n) (vecZero VNil n) :~: vecZero VNil n
matAddEmptyCols _ Zero = Refl
matAddEmptyCols addOp (Succ n) = cong (VCons VNil) (matAddEmptyCols addOp n)

-- | Transposition commutes with matrix addition.
matTransposeAdd ::
    forall {a} {m :: Nat}.
    foreach (addOp :: a -> a -> a) ->
    foreach (n :: Nat) ->
    foreach (x :: Matrix a m n) ->
    foreach (y :: Matrix a m n) ->
    matTransposeGo (vecZero VNil n) (matAdd addOp x y)
        :~: matAdd addOp (matTransposeGo (vecZero VNil n) x) (matTransposeGo (vecZero VNil n) y)
matTransposeAdd addOp n VNil VNil = sym (matAddEmptyCols addOp n)
matTransposeAdd addOp n (VCons r1 rs1) (VCons r2 rs2) =
    case matTransposeAdd addOp n rs1 rs2 of
        Refl -> vecConsColAdd addOp r1 r2 (matTransposeGo (vecZero VNil n) rs1) (matTransposeGo (vecZero VNil n) rs2)

vecConsColScale ::
    forall {a} {m :: Nat} {n :: Nat}.
    foreach (mulOp :: a -> a -> a) ->
    foreach (s :: a) ->
    foreach (r :: Vec a n) ->
    foreach (c :: Matrix a n m) ->
    vecConsCol (vecScale mulOp s r) (matScale mulOp s c)
        :~: matScale mulOp s (vecConsCol r c)
vecConsColScale _ _ VNil VNil = Refl
vecConsColScale mulOp s (VCons _ xs) (VCons _ rows) =
    vconsEq Refl (vecConsColScale mulOp s xs rows)

matScaleEmptyCols ::
    forall {a}.
    foreach (mulOp :: a -> a -> a) ->
    foreach (s :: a) ->
    foreach (n :: Nat) ->
    matScale mulOp s (vecZero VNil n) :~: vecZero VNil n
matScaleEmptyCols _ _ Zero = Refl
matScaleEmptyCols mulOp s (Succ n) = cong (VCons VNil) (matScaleEmptyCols mulOp s n)

-- | Transposition commutes with left scalar multiplication.
matTransposeScale ::
    forall {a} {m :: Nat}.
    foreach (mulOp :: a -> a -> a) ->
    foreach (s :: a) ->
    foreach (n :: Nat) ->
    foreach (x :: Matrix a m n) ->
    matTransposeGo (vecZero VNil n) (matScale mulOp s x)
        :~: matScale mulOp s (matTransposeGo (vecZero VNil n) x)
matTransposeScale mulOp s n VNil = sym (matScaleEmptyCols mulOp s n)
matTransposeScale mulOp s n (VCons r rs) =
    case matTransposeScale mulOp s n rs of
        Refl -> vecConsColScale mulOp s r (matTransposeGo (vecZero VNil n) rs)

matTransposeConsColConst ::
    forall {a}.
    foreach (z :: a) ->
    foreach (m :: Nat) ->
    foreach (n :: Nat) ->
    foreach (mat :: Matrix a m n) ->
    matTransposeGo (vecZero VNil (Succ n)) (consColConst z mat)
        :~: VCons (vecZero z m) (matTransposeGo (vecZero VNil n) mat)
matTransposeConsColConst _ Zero _ VNil = Refl
matTransposeConsColConst z (Succ m) n (VCons _ rs) =
    case matTransposeConsColConst z m n rs of
        Refl -> Refl

-- | The identity matrix is symmetric under transposition.
matTransposeId ::
    forall {a}.
    foreach (z :: a) ->
    foreach (o :: a) ->
    foreach (n :: Nat) ->
    matTransposeGo (vecZero VNil n) (matId z o n) :~: matId z o n
matTransposeId _ _ Zero = Refl
matTransposeId z o (Succ n) =
    case matTransposeConsColConst z n n (matId z o n) of
        Refl -> case matTransposeId z o n of
            Refl -> vconsEq Refl (consColZeroEqConst z n (matId z o n))

dotRowColsEmptyCols ::
    forall {a}.
    foreach (addOp :: a -> a -> a) ->
    foreach (z :: a) ->
    foreach (mulOp :: a -> a -> a) ->
    foreach (p :: Nat) ->
    dotRowCols addOp z mulOp VNil (vecZero VNil p) :~: vecZero z p
dotRowColsEmptyCols _ _ _ Zero = Refl
dotRowColsEmptyCols addOp z mulOp (Succ p) =
    cong (VCons z) (dotRowColsEmptyCols addOp z mulOp p)

dotRowColsConsCol ::
    forall {a} {n :: Nat} {p :: Nat}.
    foreach (addOp :: a -> a -> a) ->
    foreach (z :: a) ->
    foreach (mulOp :: a -> a -> a) ->
    foreach (x :: a) ->
    foreach (xs :: Vec a n) ->
    foreach (row :: Vec a p) ->
    foreach (cols :: Matrix a p n) ->
    dotRowCols addOp z mulOp (VCons x xs) (vecConsCol row cols)
        :~: vecAdd addOp (vecScale mulOp x row) (dotRowCols addOp z mulOp xs cols)
dotRowColsConsCol _ _ _ _ _ VNil VNil = Refl
dotRowColsConsCol addOp z mulOp x xs (VCons _ ys) (VCons _ cols) =
    vconsEq Refl (dotRowColsConsCol addOp z mulOp x xs ys cols)

-- | Row-combination multiplication agrees with inner products against the transposed columns.
rowMulMatEqDot ::
    forall {a} {n :: Nat}.
    foreach (addOp :: a -> a -> a) ->
    foreach (z :: a) ->
    foreach (mulOp :: a -> a -> a) ->
    foreach (p :: Nat) ->
    foreach (r :: Vec a n) ->
    foreach (b :: Matrix a n p) ->
    rowMulMatAcc addOp mulOp (vecZero z p) r b :~: dotRowCols addOp z mulOp r (matTransposeGo (vecZero VNil p) b)
rowMulMatEqDot addOp z mulOp p VNil VNil = sym (dotRowColsEmptyCols addOp z mulOp p)
rowMulMatEqDot addOp z mulOp p (VCons x xs) (VCons row rows) =
    case dotRowColsConsCol addOp z mulOp x xs row (matTransposeGo (vecZero VNil p) rows) of
        Refl -> case rowMulMatEqDot addOp z mulOp p xs rows of
            Refl -> Refl

rowMulEmptyCols ::
    forall {a} {n :: Nat}.
    foreach (addOp :: a -> a -> a) ->
    foreach (mulOp :: a -> a -> a) ->
    foreach (r :: Vec a n) ->
    rowMulMatAcc addOp mulOp VNil r (vecZero VNil n) :~: VNil
rowMulEmptyCols _ _ VNil = Refl
rowMulEmptyCols addOp mulOp (VCons _ xs) =
    case rowMulEmptyCols addOp mulOp xs of
        Refl -> Refl

matMulEmptyCols ::
    forall {a} {n :: Nat}.
    foreach (addOp :: a -> a -> a) ->
    foreach (mulOp :: a -> a -> a) ->
    foreach (p :: Nat) ->
    foreach (mBT :: Matrix a p n) ->
    matMulAcc addOp mulOp VNil mBT (vecZero VNil n) :~: vecZero VNil p
matMulEmptyCols _ _ Zero VNil = Refl
matMulEmptyCols addOp mulOp (Succ p) (VCons r rs) =
    vconsEq (rowMulEmptyCols addOp mulOp r) (matMulEmptyCols addOp mulOp p rs)

rowMulVecConsCol ::
    forall {a} {n :: Nat} {m :: Nat}.
    foreach (addOp :: a -> a -> a) ->
    foreach (z :: a) ->
    foreach (mulOp :: a -> a -> a) ->
    foreach (zeroRow :: Vec a m) ->
    foreach (colB :: Vec a n) ->
    foreach (rowA :: Vec a n) ->
    foreach (colsRest :: Matrix a n m) ->
    rowMulMatAcc addOp mulOp (VCons z zeroRow) colB (vecConsCol rowA colsRest)
        :~: VCons (dotVec addOp z mulOp colB rowA) (rowMulMatAcc addOp mulOp zeroRow colB colsRest)
rowMulVecConsCol _ _ _ _ VNil VNil VNil = Refl
rowMulVecConsCol addOp z mulOp zeroRow (VCons _ ys) (VCons _ xs) (VCons _ cs) =
    case rowMulVecConsCol addOp z mulOp zeroRow ys xs cs of
        Refl -> Refl

matMulVecConsCol ::
    forall {a} {n :: Nat} {m :: Nat} {p :: Nat}.
    foreach (addOp :: a -> a -> a) ->
    foreach (z :: a) ->
    foreach (mulOp :: a -> a -> a) ->
    Commutative @a mulOp ->
    foreach (zeroRow :: Vec a m) ->
    foreach (mBT :: Matrix a p n) ->
    foreach (rowA :: Vec a n) ->
    foreach (colsRest :: Matrix a n m) ->
    matMulAcc addOp mulOp (VCons z zeroRow) mBT (vecConsCol rowA colsRest)
        :~: vecConsCol (dotRowCols addOp z mulOp rowA mBT) (matMulAcc addOp mulOp zeroRow mBT colsRest)
matMulVecConsCol _ _ _ _ _ VNil _ _ = Refl
matMulVecConsCol addOp z mulOp mulC zeroRow (VCons colB colsB) rowA colsRest =
    vconsEq
        ( trans
            (rowMulVecConsCol addOp z mulOp zeroRow colB rowA colsRest)
            (vconsEq (dotVecComm addOp z mulOp mulC colB rowA) Refl)
        )
        (matMulVecConsCol addOp z mulOp mulC zeroRow colsB rowA colsRest)

-- | Over any commutative semiring, @(A * B)^T = B^T * A^T@.
matTransposeMul ::
    forall {a}.
    foreach (addOp :: a -> a -> a) ->
    foreach (z :: a) ->
    foreach (mulOp :: a -> a -> a) ->
    foreach (o :: a) ->
    IsCommutativeSemiring addOp z mulOp o ->
    foreach (m :: Nat) ->
    foreach (n :: Nat) ->
    foreach (p :: Nat) ->
    foreach (mA :: Matrix a m n) ->
    foreach (mB :: Matrix a n p) ->
    matTransposeGo (vecZero VNil p) (matMulAcc addOp mulOp (vecZero z p) mA mB)
        :~: matMulAcc addOp mulOp (vecZero z m) (matTransposeGo (vecZero VNil p) mB) (matTransposeGo (vecZero VNil n) mA)
matTransposeMul addOp _ mulOp _ _ Zero _ p VNil mB =
    sym (matMulEmptyCols addOp mulOp p (matTransposeGo (vecZero VNil p) mB))
matTransposeMul addOp z mulOp o csr@(MkIsCommutativeSemiring _ mulC) (Succ m) n p (VCons rowA rowsA) mB =
    case rowMulMatEqDot addOp z mulOp p rowA mB of
        Refl -> case matTransposeMul addOp z mulOp o csr m n p rowsA mB of
            Refl ->
                sym
                    ( matMulVecConsCol
                        addOp
                        z
                        mulOp
                        mulC
                        (vecZero z m)
                        (matTransposeGo (vecZero VNil p) mB)
                        rowA
                        (matTransposeGo (vecZero VNil n) rowsA)
                    )

-- ---------------------------------------------------------------------------
-- Square matrix semiring structure and concrete instances
-- ---------------------------------------------------------------------------

-- | Square @n@-by-@n@ matrices over any semiring form a semiring.
squareMatrixIsSemiring ::
    forall {a}.
    foreach (addOp :: a -> a -> a) ->
    (foreach (x :: a) -> foreach (y :: a) -> Inspect (addOp x y)) ->
    foreach (z :: a) ->
    foreach (mulOp :: a -> a -> a) ->
    (foreach (x :: a) -> foreach (y :: a) -> Inspect (mulOp x y)) ->
    foreach (o :: a) ->
    IsSemiring addOp z mulOp o ->
    foreach (n :: Nat) ->
    IsSemiring (matAdd addOp) (matZero z n n) (matMulAcc addOp mulOp (vecZero z n)) (matId z o n)
squareMatrixIsSemiring addOp evalAdd z mulOp evalMul o sr@(MkIsSemiring (MkIsCommutativeMonoid (MkIsMonoid (MkIsSemigroup addAssoc) addIdL addIdR) addComm) _ _ _ _ _) n =
    MkIsSemiring
        ( MkIsCommutativeMonoid
            ( MkIsMonoid
                (MkIsSemigroup (matAddAssoc addOp addAssoc))
                (matAddZeroL addOp z addIdL n n)
                (matAddZeroR addOp z addIdR n n)
            )
            (matAddComm addOp addComm)
        )
        ( MkIsMonoid
            (MkIsSemigroup (matMulAssoc addOp evalAdd z mulOp evalMul o sr n n))
            (matMulIdL addOp evalAdd z mulOp evalMul o sr n n)
            (matMulIdR addOp evalAdd z mulOp evalMul o sr n)
        )
        (matMulDistribL addOp evalAdd z mulOp evalMul o sr n)
        (matMulDistribR addOp evalAdd z mulOp evalMul o sr n)
        (matMulZeroL addOp z mulOp o sr n n n)
        (matMulZeroR addOp z mulOp o sr n n)

-- | Square @n@-by-@n@ matrices over 'Nat' form a verified semiring.
natMatrixIsSemiring ::
    foreach (n :: Nat) ->
    IsSemiring (matAdd plus) (matZero Zero n n) (matMulAcc plus mul (vecZero Zero n)) (matId Zero (Succ Zero) n)
natMatrixIsSemiring =
    squareMatrixIsSemiring
        plus
        (\x y -> Reveal (plus x y) Refl)
        Zero
        mul
        (\x y -> Reveal (mul x y) Refl)
        (Succ Zero)
        natIsSemiring

-- | Square @n@-by-@n@ Boolean matrices form a verified semiring.
boolMatrixIsSemiring ::
    foreach (n :: Nat) ->
    IsSemiring (matAdd (||)) (matZero False n n) (matMulAcc (||) (&&) (vecZero False n)) (matId False True n)
boolMatrixIsSemiring =
    squareMatrixIsSemiring
        (||)
        (\x y -> Reveal (x || y) Refl)
        False
        (&&)
        (\x y -> Reveal (x && y) Refl)
        True
        boolIsSemiring

-- | Square @n@-by-@n@ matrices over the multiplicity semiring 'MultGrade' form a verified semiring.
gradeMatrixIsSemiring ::
    foreach (n :: Nat) ->
    IsSemiring (matAdd gradeAdd) (matZero MZero n n) (matMulAcc gradeAdd gradeMul (vecZero MZero n)) (matId MZero MOne n)
gradeMatrixIsSemiring =
    squareMatrixIsSemiring
        gradeAdd
        (\x y -> Reveal (gradeAdd x y) Refl)
        MZero
        gradeMul
        (\x y -> Reveal (gradeMul x y) Refl)
        MOne
        gradeIsSemiring

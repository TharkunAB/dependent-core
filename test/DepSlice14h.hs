{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Standalone verification suite for Slice 14h:

  * Linear (@BCI@), affine (@BCK@), relevant (@BCIW@), and exponential linear
    combinatory algebras ("Data.Algebra.Combinatory.Linear.Dependent"),
    including 'mkAffineCAFromBCK', forgetful projections from
    'combTermIsCombinatoryAlgebra', Girard's Kleisli construction
    ('lcaTermKleisliCA'), and substructural tier separation from
    "Data.Logic.Hilbert.FiniteModels.Dependent".
  * Verified semirings and the 3-element multiplicity semiring 'MultGrade'
    with 'natToGradeHom' ("Data.Algebra.Semiring.Dependent").
  * Dimension-indexed matrices over 'Nat', 'Bool', and 'MultGrade'
    ("Data.Matrix.Semiring.Dependent"), checking 'matMulAssoc', 'matMulIdL',
    'matMulIdR', 'matTransposeInvolutive', 'matTransposeMul', and
    'squareMatrixIsSemiring' at compile time and runtime.
-}
module DepSlice14h (main) where

import Data.Algebra.Combinatory.Dependent (IsCombinatoryAlgebra (..))
import Data.Algebra.Combinatory.Linear.Dependent (
    HConv (..),
    IsAffineCA (..),
    IsExpLinearCA (..),
    IsLinearCA (..),
    IsRelevantCA (..),
    LCAConv (..),
    LCATerm (..),
    caToAffineCA,
    caToExpLinearCA,
    caToLinearCA,
    caToRelevantCA,
    combTermAffineCA,
    combTermLinearCA,
    combTermRelevantCA,
    hTermBCILinearCA,
    hTermBCIWRelevantCA,
    hTermBCKAffineCA,
    lcaKleisliApp (..),
    lcaTermIsExpLinearCA,
    lcaTermKleisliCA,
    mkAffineCAFromBCK,
 )
import Data.Algebra.Combinatory.Term.Dependent (combTermIsCombinatoryAlgebra)
import Data.Algebra.Semiring.Dependent (
    MultGrade (..),
    boolIsCommSemiring,
    gradeAdd (..),
    gradeIsCommSemiring,
    gradeIsSemiring,
    gradeMul (..),
    natIsCommSemiring,
    natIsSemiring,
    natToGrade (..),
    natToGradeHom,
 )
import Data.Bool.Dependent ((&&) (..), (||) (..))
import Data.Combinator.Confluence.Dependent (CombConv)
import Data.Combinator.Dependent (CombOp (..), CombTerm (..))
import Data.Fin.Dependent (Fin (..))
import Data.Logic.Hilbert.Dependent (HTerm (..), Tier (..))
import Data.Logic.Hilbert.FiniteModels.Dependent (
    noBCIDerivK,
    noBCIDerivW,
    noBCIWDerivK,
    noBCKDerivW,
 )
import Data.Matrix.Semiring.Dependent (
    Matrix,
    boolMatrixIsSemiring,
    gradeMatrixIsSemiring,
    matAdd (..),
    matEntry (..),
    matId (..),
    matMulAcc (..),
    matMulAssoc,
    matMulIdL,
    matMulIdR,
    matTransposeGo (..),
    matTransposeInvolutive,
    matTransposeMul,
    matZero (..),
    natMatrixIsSemiring,
    vecZero (..),
 )
import Data.Nat.Dependent (Nat (..), mul (..), plus (..))
import Data.Type.Equality.Dependent (Inspect (..), (:~:) (Refl))
import Data.Vec.Dependent (Vec (..))
import System.Exit (exitFailure)
import Prelude hiding ((&&), (||))

-- ---------------------------------------------------------------------------
-- Compile-time witnesses: linear / affine / relevant / exponential combinatory algebras
-- ---------------------------------------------------------------------------

-- | Derived @I = C K K@ via 'mkAffineCAFromBCK' on the @HTerm@ @BCK@ model.
bckDerivedI :: HConv TierBCK (HApp (HApp (HApp HC HK) HK) (HVar Zero)) (HVar Zero)
bckDerivedI =
    let aff =
            mkAffineCAFromBCK
                HB
                HC
                HK
                (lcaApply (acaLinear hTermBCKAffineCA))
                (lcaRefl (acaLinear hTermBCKAffineCA))
                (lcaSym (acaLinear hTermBCKAffineCA))
                (lcaTrans (acaLinear hTermBCKAffineCA))
                (lcaAppL (acaLinear hTermBCKAffineCA))
                (lcaAppR (acaLinear hTermBCKAffineCA))
                (lcaB (acaLinear hTermBCKAffineCA))
                (lcaC (acaLinear hTermBCKAffineCA))
                (acaK hTermBCKAffineCA)
     in lcaI (acaLinear aff) (HVar Zero)

-- | Concrete @BCI@, @BCK@, and @BCIW@ law checks on @HTerm@.
hTermBCIBCheck :: HConv TierBCI (HApp (HApp (HApp HB (HVar Zero)) (HVar (Succ Zero))) (HVar (Succ (Succ Zero)))) (HApp (HVar Zero) (HApp (HVar (Succ Zero)) (HVar (Succ (Succ Zero)))))
hTermBCIBCheck = lcaB hTermBCILinearCA (HVar Zero) (HVar (Succ Zero)) (HVar (Succ (Succ Zero)))

hTermBCKKCheck :: HConv TierBCK (HApp (HApp HK (HVar Zero)) (HVar (Succ Zero))) (HVar Zero)
hTermBCKKCheck = acaK hTermBCKAffineCA @(HVar (Succ Zero)) (HVar Zero)

hTermBCIWWCheck :: HConv TierBCIW (HApp (HApp HW (HVar Zero)) (HVar (Succ Zero))) (HApp (HApp (HVar Zero) (HVar (Succ Zero))) (HVar (Succ Zero)))
hTermBCIWWCheck = rcaW hTermBCIWRelevantCA (HVar Zero) (HVar (Succ Zero))

-- | Forgetful projections from the MicroHs combinator term model.
combForgetfulCheck ::
    CombConv
        (CApp (CApp (CApp (CApp (CComb CS) (CComb CS)) (CApp (CComb CK) (CApp (CApp (CComb CS) (CComb CK)) (CComb CK)))) (CVar Zero)) (CVar (Succ Zero)))
        (CApp (CApp (CVar Zero) (CVar (Succ Zero))) (CVar (Succ Zero)))
combForgetfulCheck =
    let _lin = caToLinearCA (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra
        _aff = caToAffineCA (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra
        rel = caToRelevantCA (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra
        _elca = caToExpLinearCA (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra
        _mhsLin = combTermLinearCA
        _mhsAff = combTermAffineCA
        _mhsRel = combTermRelevantCA
     in rcaW rel (CVar Zero) (CVar (Succ Zero))

-- | Girard Kleisli @K_!@ law witness on 'LCATerm'.
kleisliKCheck ::
    LCAConv
        (lcaKleisliApp (lcaKleisliApp (LApp (LApp LB LK) LD) (LVar Zero)) (LVar (Succ Zero)))
        (LVar Zero)
kleisliKCheck = caK lcaTermKleisliCA @(LVar (Succ Zero)) (LVar Zero)

-- | Girard Kleisli @S_!@ law witness on 'LCATerm'.
kleisliSCheck ::
    LCAConv
        ( lcaKleisliApp
            ( lcaKleisliApp
                ( lcaKleisliApp
                    ( LApp
                        ( LApp
                            LB
                            ( LApp
                                (LApp LB (LApp LB LW))
                                ( LApp
                                    (LApp LB (LApp (LApp LC LB) (LApp (LApp LB (LApp (LApp LC LB) LDelta)) LF)))
                                    (LApp (LApp LB LC) (LApp LB LB))
                                )
                            )
                        )
                        LD
                    )
                    (LVar Zero)
                )
                (LVar (Succ Zero))
            )
            (LVar (Succ (Succ Zero)))
        )
        (lcaKleisliApp (lcaKleisliApp (LVar Zero) (LVar (Succ (Succ Zero)))) (lcaKleisliApp (LVar (Succ Zero)) (LVar (Succ (Succ Zero)))))
kleisliSCheck = caS lcaTermKleisliCA (LVar Zero) (LVar (Succ Zero)) (LVar (Succ (Succ Zero)))

-- | Explicit exponentiation law checks on 'lcaTermIsExpLinearCA'.
expLCADeltaCheck :: LCAConv (LApp LDelta (LBang (LVar Zero))) (LBang (LBang (LVar Zero)))
expLCADeltaCheck = elcaDelta lcaTermIsExpLinearCA (LVar Zero)

expLCAFCheck :: LCAConv (LApp (LApp LF (LBang (LVar Zero))) (LBang (LVar (Succ Zero)))) (LBang (LApp (LVar Zero) (LVar (Succ Zero))))
expLCAFCheck = elcaF lcaTermIsExpLinearCA (LVar Zero) (LVar (Succ Zero))

-- ---------------------------------------------------------------------------
-- Compile-time & runtime witnesses: semirings and dimension-indexed matrices
-- ---------------------------------------------------------------------------

n0, n1, n2, n3 :: Nat
n0 = Zero
n1 = Succ n0
n2 = Succ n1
n3 = Succ n2

matNatA :: Matrix Nat (Succ (Succ Zero)) (Succ (Succ (Succ Zero)))
matNatA =
    VCons
        (VCons n1 (VCons n2 (VCons n0 VNil)))
        (VCons (VCons n0 (VCons n1 (VCons n3 VNil))) VNil)

matNatB :: Matrix Nat (Succ (Succ (Succ Zero))) (Succ (Succ Zero))
matNatB =
    VCons
        (VCons n2 (VCons n1 VNil))
        ( VCons
            (VCons n0 (VCons n3 VNil))
            (VCons (VCons n1 (VCons n0 VNil)) VNil)
        )

matNatC :: Matrix Nat (Succ (Succ Zero)) (Succ (Succ Zero))
matNatC =
    VCons
        (VCons n1 (VCons n1 VNil))
        (VCons (VCons n2 (VCons n0 VNil)) VNil)

matGradeA :: Matrix MultGrade (Succ (Succ Zero)) (Succ (Succ Zero))
matGradeA =
    VCons
        (VCons MOne (VCons MZero VNil))
        (VCons (VCons MOne (VCons MOne VNil)) VNil)

matGradeB :: Matrix MultGrade (Succ (Succ Zero)) (Succ (Succ Zero))
matGradeB =
    VCons
        (VCons MOne (VCons MOne VNil))
        (VCons (VCons MZero (VCons MMany VNil)) VNil)

-- | Universal compile-time proof instantiations on concrete matrices.
natAssocProof ::
    matMulAcc plus mul (vecZero Zero (Succ (Succ Zero))) (matMulAcc plus mul (vecZero Zero (Succ (Succ Zero))) matNatA matNatB) matNatC
        :~: matMulAcc plus mul (vecZero Zero (Succ (Succ Zero))) matNatA (matMulAcc plus mul (vecZero Zero (Succ (Succ Zero))) matNatB matNatC)
natAssocProof =
    matMulAssoc
        plus
        (\x y -> Reveal (plus x y) Refl)
        Zero
        mul
        (\x y -> Reveal (mul x y) Refl)
        (Succ Zero)
        natIsSemiring
        (Succ (Succ Zero))
        (Succ (Succ Zero))
        matNatA
        matNatB
        matNatC

natTransposeMulProof ::
    matTransposeGo (vecZero VNil (Succ (Succ Zero))) (matMulAcc plus mul (vecZero Zero (Succ (Succ Zero))) matNatA matNatB)
        :~: matMulAcc
                plus
                mul
                (vecZero Zero (Succ (Succ Zero)))
                (matTransposeGo (vecZero VNil (Succ (Succ Zero))) matNatB)
                (matTransposeGo (vecZero VNil (Succ (Succ (Succ Zero)))) matNatA)
natTransposeMulProof =
    matTransposeMul
        plus
        Zero
        mul
        (Succ Zero)
        natIsCommSemiring
        (Succ (Succ Zero))
        (Succ (Succ (Succ Zero)))
        (Succ (Succ Zero))
        matNatA
        matNatB

natTransposeInvProof ::
    matTransposeGo (vecZero VNil (Succ (Succ Zero))) (matTransposeGo (vecZero VNil (Succ (Succ (Succ Zero)))) matNatA)
        :~: matNatA
natTransposeInvProof = matTransposeInvolutive (Succ (Succ Zero)) (Succ (Succ (Succ Zero))) matNatA

gradeIdLProof ::
    matMulAcc gradeAdd gradeMul (vecZero MZero (Succ (Succ Zero))) (matId MZero MOne (Succ (Succ Zero))) matGradeA
        :~: matGradeA
gradeIdLProof =
    matMulIdL
        gradeAdd
        (\x y -> Reveal (gradeAdd x y) Refl)
        MZero
        gradeMul
        (\x y -> Reveal (gradeMul x y) Refl)
        MOne
        gradeIsSemiring
        (Succ (Succ Zero))
        (Succ (Succ Zero))
        matGradeA

gradeIdRProof ::
    matMulAcc gradeAdd gradeMul (vecZero MZero (Succ (Succ Zero))) matGradeA (matId MZero MOne (Succ (Succ Zero)))
        :~: matGradeA
gradeIdRProof =
    matMulIdR
        gradeAdd
        (\x y -> Reveal (gradeAdd x y) Refl)
        MZero
        gradeMul
        (\x y -> Reveal (gradeMul x y) Refl)
        MOne
        gradeIsSemiring
        (Succ (Succ Zero))
        matGradeA

gradeTransposeMulProof ::
    matTransposeGo (vecZero VNil (Succ (Succ Zero))) (matMulAcc gradeAdd gradeMul (vecZero MZero (Succ (Succ Zero))) matGradeA matGradeB)
        :~: matMulAcc
                gradeAdd
                gradeMul
                (vecZero MZero (Succ (Succ Zero)))
                (matTransposeGo (vecZero VNil (Succ (Succ Zero))) matGradeB)
                (matTransposeGo (vecZero VNil (Succ (Succ Zero))) matGradeA)
gradeTransposeMulProof =
    matTransposeMul
        gradeAdd
        MZero
        gradeMul
        MOne
        gradeIsCommSemiring
        (Succ (Succ Zero))
        (Succ (Succ Zero))
        (Succ (Succ Zero))
        matGradeA
        matGradeB

main :: IO ()
main = do
    -- Force compile-time witnesses so GHC retains and checks every proof.
    let _ =
            ( bckDerivedI
            , hTermBCIBCheck
            , hTermBCKKCheck
            , hTermBCIWWCheck
            , combForgetfulCheck
            , kleisliKCheck
            , kleisliSCheck
            , expLCADeltaCheck
            , expLCAFCheck
            , noBCIDerivK
            , noBCIDerivW
            , noBCKDerivW
            , noBCIWDerivK
            , natToGradeHom
            , boolIsCommSemiring
            , natMatrixIsSemiring (Succ (Succ Zero))
            , boolMatrixIsSemiring (Succ (Succ Zero))
            , gradeMatrixIsSemiring (Succ (Succ Zero))
            , natAssocProof
            , natTransposeMulProof
            , natTransposeInvProof
            , gradeIdLProof
            , gradeIdRProof
            , gradeTransposeMulProof
            )
    -- Concrete runtime checks
    let abNat = matMulAcc plus mul (vecZero Zero (Succ (Succ Zero))) matNatA matNatB
        abNatExpected =
            VCons
                (VCons n2 (VCons (plus n1 (mul n2 n3)) VNil))
                (VCons (VCons n3 (VCons n3 VNil)) VNil)
        abGrade = matMulAcc gradeAdd gradeMul (vecZero MZero (Succ (Succ Zero))) matGradeA matGradeB
        abGradeExpected =
            VCons
                (VCons MOne (VCons MOne VNil))
                (VCons (VCons MOne (VCons MMany VNil)) VNil)
        addGrade = matAdd gradeAdd matGradeA matGradeA
        addGradeExpected =
            VCons
                (VCons MMany (VCons MZero VNil))
                (VCons (VCons MMany (VCons MMany VNil)) VNil)
        boolMat =
            VCons
                (VCons True (VCons False VNil))
                (VCons (VCons True (VCons True VNil)) VNil)
        boolSq = matMulAcc (||) (&&) (vecZero False (Succ (Succ Zero))) boolMat boolMat
        checks =
            [ ("Nat 2x3 * 3x2 multiplication matches expected entries", abNat == abNatExpected)
            , ("Nat matEntry (0,1) == 7", matEntry FZ (FS FZ) abNat == Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))
            , ("Nat (A * B)^T == B^T * A^T", matTransposeGo (vecZero VNil (Succ (Succ Zero))) abNat == matMulAcc plus mul (vecZero Zero (Succ (Succ Zero))) (matTransposeGo (vecZero VNil (Succ (Succ Zero))) matNatB) (matTransposeGo (vecZero VNil (Succ (Succ (Succ Zero)))) matNatA))
            , ("MultGrade A * B == [[1,1],[1,many]]", abGrade == abGradeExpected)
            , ("MultGrade A + A == [[many,0],[many,many]]", addGrade == addGradeExpected)
            , ("MultGrade I * A == A", matMulAcc gradeAdd gradeMul (vecZero MZero (Succ (Succ Zero))) (matId MZero MOne (Succ (Succ Zero))) matGradeA == matGradeA)
            , ("MultGrade A * 0 == 0", matMulAcc gradeAdd gradeMul (vecZero MZero (Succ (Succ Zero))) matGradeA (matZero MZero (Succ (Succ Zero)) (Succ (Succ Zero))) == matZero MZero (Succ (Succ Zero)) (Succ (Succ Zero)))
            , ("Bool transitive closure matrix idempotent", boolSq == boolMat)
            , ("natToGrade maps 0/1/2/3 -> 0/1/many/many", (natToGrade n0, natToGrade n1, natToGrade n2, natToGrade n3) == (MZero, MOne, MMany, MMany))
            ]
        failed = [lbl | (lbl, False) <- checks]
    putStrLn ("DepSlice14h: " ++ show (length checks - length failed) ++ "/" ++ show (length checks) ++ " PASS")
    if null failed
        then pure ()
        else do
            mapM_ (\l -> putStrLn ("FAIL: " ++ l)) failed
            exitFailure

{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Wall -Werror -Werror=incomplete-patterns #-}

{- | Geometric morphisms between realizability toposes induced by
computationally dense applicative morphisms (Slice 14g, Part 2).

Includes:

  * Decoding and lifting combinators ('DenseOps', 'DenseLift1', 'DenseLift2',
    'DenseLift3') built from Johnstone's computational density criterion
    ('Data.Algebra.Combinatory.Density.Dependent.CompDense').
  * The singleton-object equivalence @Y =~= Y^1@ in @RT(B)@ ('RTSing',
    'rtSingObj', 'rtSingEval', 'rtSingCurry', 'rtSingBeta', 'rtSingEta',
    'rtSingCurryCong').
  * The direct image functor @F_* : RT(B) -> RT(A)@ ('DirectRel', 'rtDirObj',
    'DirectEpsRel', 'rtDirEpsMor', 'rtGeomCounit', 'GeomTransposeRel',
    'rtGeomTranspose', 'rtGeomAdjBeta', 'rtGeomAdjEta', 'rtGeomTransposeCong',
    'rtDirMor', 'rtDirId', 'rtDirComp', 'rtDirCong', 'rtGeomUnit',
    'rtGeomTriangle1', 'rtGeomTriangle2').
  * The geometric morphism record ('RTGeometricMorphism') and main theorem
    ('compDenseGeometricMorphism'): every computationally dense applicative
    morphism @gamma : A -> B@ induces a geometric morphism @RT(B) -> RT(A)@
    with inverse image @RT(gamma)@ preserving all finite limits.
  * Regularity comparison (Faber and van Oosten Corollary 1.12): whenever
    @gamma -| delta@ in @PCA@, @RT(delta)(Y) =~= F_*(Y)@ ('rtAdjDirIso').
  * Concrete compiler instance: the geometric morphism
    @RT({S, K}) -> RT(MicroHs)@ induced by lowering
    ('skLoweringGeometricMorphism', 'skLoweringDirIso').

See Note [Geometric morphisms from computational density].
-}
module Data.Realizability.Topos.Geometric.Dependent (
    -- * Computational-density decoding and lifting
    DenseLift1 (..),
    DenseLift2 (..),
    DenseLift3 (..),
    DenseOps (..),
    mkDenseLift1,
    mkDenseLift2,
    mkDenseLift3,

    -- * Singleton-object equivalence Y =~= Y^1 in RT(B)
    RTSing,
    rtSingObj,
    rtSingEval,
    rtSingCurry,
    rtSingBeta,
    rtSingEta,
    rtSingCurryCong,

    -- * Direct image functor and adjunction F* -| F_*
    DirectRel (..),
    rtDirObj,
    DirectEpsRel (..),
    rtDirEpsMor,
    rtGeomCounit,
    GeomTransposeRel (..),
    rtGeomTranspose,
    rtGeomAdjBeta,
    rtGeomAdjEta,
    rtGeomTransposeCong,
    rtDirMor,
    rtDirId,
    rtDirComp,
    rtDirCong,
    rtGeomUnit,
    rtGeomTriangle1,
    rtGeomTriangle2,

    -- * Geometric morphism record and main theorem
    RTGeometricMorphism (..),
    compDenseGeometricMorphism,

    -- * Regular direct image comparison for PCA adjunctions (Corollary 1.12)
    rtAdjDirIso,

    -- * Concrete compiler instance: RT({S, K}) -> RT(MicroHs)
    skLoweringGeometricMorphism,
    skLoweringDirIso,
) where

import Data.Algebra.Combinatory.Density.Dependent (
    CompDense,
    CompDenseBy (..),
    DenseFiber (..),
    skLoweringDense,
 )
import Data.Algebra.Combinatory.Dependent (IsCombinatoryAlgebra (..))
import Data.Algebra.Combinatory.Lowering.Dependent (
    SKEq,
    skIsCombinatoryAlgebra,
    skLowering,
    skLoweringAdjunction,
 )
import Data.Algebra.Combinatory.Morphism.Dependent (
    ApplicativeMorphism (..),
    CombAdjunction (..),
    Exists (..),
 )
import Data.Algebra.Combinatory.Term.Dependent (combTermIsCombinatoryAlgebra)
import Data.Combinator.Confluence.Dependent (CombConv)
import Data.Combinator.Dependent (CombOp (..), CombTerm (..))
import Data.Kind (Type)
import Data.Realizability.Assembly.Dependent (apply2)
import Data.Realizability.Topos.Dependent (
    RTCurryRel (..),
    RTEvalRel (..),
    RTExpEq (..),
    SliceRel (..),
    rtCurryMor,
    rtEvalMor,
    rtExpBeta,
    rtExpEta,
    rtExpObj,
 )
import Data.Realizability.Topos.Functor.Dependent (
    AMApp1C (..),
    MapRTRel (..),
    RTAdjCounitRel,
    RTAdjUnitRel,
    mapRTSat,
    mapRTToGamma,
    mkAMApp1C,
    rtAdjCounit,
    rtAdjCounitNat,
    rtAdjTriangle1,
    rtAdjTriangle2,
    rtAdjUnit,
    rtAdjUnitNat,
    rtMapComp,
    rtMapCong,
    rtMapId,
    rtMapMor,
    rtMapObj,
    rtMapPreservesEqIso,
    rtMapPreservesPbIso,
    rtMapPreservesProdIso,
    rtMapPreservesTermIso,
 )
import Data.Realizability.Topos.Limits.Dependent (
    Arg21C (..),
    Arg22C (..),
    Arg31C (..),
    Arg32C (..),
    Arg33C (..),
    B2C (..),
    B3C (..),
    CompC (..),
    Fork1C (..),
    Fork3C (..),
    P1,
    P2,
    PairOps (..),
    RTBangRel (..),
    RTComp (..),
    RTEqObjEq,
    RTExL (..),
    RTExR (..),
    RTFstRel (..),
    RTIso (..),
    RTMor (..),
    RTMorEq (..),
    RTPair (..),
    RTPairRel (..),
    RTPbEq,
    RTProdEq (..),
    RTProdMapRel (..),
    RTRel,
    RTSet (..),
    RTTermEq (..),
    RTUnit (..),
    S1C (..),
    S2C (..),
    S3C (..),
    SomeRel (..),
    compRT,
    idRT,
    kiComb,
    mkArg21C,
    mkArg22C,
    mkArg31C,
    mkArg32C,
    mkArg33C,
    mkB2C,
    mkB3C,
    mkCompC,
    mkFork1C,
    mkFork3C,
    mkPairOps,
    mkS1C,
    mkS2C,
    mkS3C,
    p1Eq,
    p2Eq,
    rtAssoc,
    rtBangMor,
    rtBangUnique,
    rtCompCong,
    rtExL,
    rtExR,
    rtFstMor,
    rtIdLeft,
    rtIdRight,
    rtMorCod,
    rtMorDom,
    rtMorEqFromLeft,
    rtMorEqRefl,
    rtMorEqSym,
    rtMorEqTrans,
    rtPairMor,
    rtProdBeta1,
    rtProdMapMor,
    rtProdUnique,
    rtSndMor,
    rtTermObj,
    useB2,
    useB3,
    useComp,
    useP2Of,
    useS1,
    useS2,
    useS3,
 )
import Data.Type.Equality.Dependent (Inspect (..), Matchability, (:~:) (Refl))

{- Note [Geometric morphisms from computational density]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Faber and van Oosten (2014, "More on geometric morphisms between realizability
toposes", arXiv:1408.3984, section 1.3, Theorems 1.5 and 1.6) and Johnstone
(2013, "Geometric morphisms of realizability toposes", TAC 27(14), Lemma 2.5)
show that every computationally dense applicative morphism @gamma : A -> B@
induces a geometric morphism @F = (F^* -| F_*) : RT(B) -> RT(A)@.

The inverse image @F^* = RT(gamma) : RT(A) -> RT(B)@ preserves all finite
limits ("Data.Realizability.Topos.Functor.Dependent"). To construct the right
adjoint @F_* : RT(B) -> RT(A)@ constructively without assuming choice over
carrier types (Hyland, Johnstone, and Pitts 1980, Theorem 4.1; van Oosten
2008, section 2.5.2), we factor @F_*@ through the singleton object
@Y^1 = rtExpObj 1 Y@ in @RT(B)@:

  1. Given Johnstone's decoder @rDec :: b@ and preimage oracle
     @g : B -> A@ ('CompDense'), we build a single decoding combinator
     @eps c ~ rDec (cFst c) (cSnd c)@ in @B@ where @cFst@ and @cSnd@ lift
     @A@-pairing projections through @gamma@. Any 1-, 2-, or 3-argument
     combinator @t@ in @B@ lifts to an @A@-combinator @s@ whose image under
     @gamma@ decodes via @eps@ back to @t@ ('mkDenseLift1', 'mkDenseLift2',
     'mkDenseLift3').
  2. For each object @Y@ of @RT(B)@, @F_*(Y)@ has carrier @RTSing b y =
     RTRel b RTUnit y@ (the carrier of @Y^1@) and PER
     @DirectRel ... (RTExpEq 1 Y)@: @ra :: a@ realizes equality of two
     singletons when @eps rb@ realizes their equality in @Y^1@ for every
     @rb@ in @gamma(ra)@ ('rtDirObj').
  3. The counit @eps_Y : F^*(F_*(Y)) -> Y@ composes the @eps@-tracked map
     @rtDirEpsMor Y : F^*(F_*(Y)) -> Y^1@ with @rtSingEval Y : Y^1 -> Y@
     (built from 'rtEvalMor' at @1@).
  4. For any @H : F^*(X) -> Y@, currying @fst ; H : F^*(X) x 1 -> Y@ via
     'rtCurryMor' yields a morphism @M : F^*(X) -> Y^1@ whose canonical
     singleton @SliceRel ... v@ depends only on @v :: x@ (not on a realizer
     @rb@ in @gamma(ra)@). Lifting @M@ into @DirectRel@ gives the transpose
     @H^# : X -> F_*(Y)@ ('rtGeomTranspose') without inspecting 'RTExpFun'
     internals. Adjunction beta and eta ('rtGeomAdjBeta', 'rtGeomAdjEta')
     follow from 'rtExpBeta' and 'rtExpEta'.
  5. Direct image on morphisms @rtDirMor G = (eps_Y ; G)^#@, its functor
     laws ('rtDirId', 'rtDirComp', 'rtDirCong'), unit @eta_X = (id)^#@, and
     triangle identities follow equationally from beta and eta.
  6. When @gamma -| delta@ in @PCA@ ('CombAdjunction'), 'rtAdjDirIso' proves
     @RT(delta)(Y) =~= F_*(Y)@ via uniqueness of right adjoints (Faber and
     van Oosten Corollary 1.12). Instantiating at 'skLoweringAdjunction' and
     'skLoweringDense' gives 'skLoweringGeometricMorphism' and
     'skLoweringDirIso' for @RT({S, K}) -> RT(MicroHs)@.
-}

-- ---------------------------------------------------------------------------
-- 1. Computational-density decoding and lifting combinators
-- ---------------------------------------------------------------------------

-- | 1-argument dense lift witness for @t :: b@ at @s1 :: a@.
type DenseLift1 ::
    forall (a :: Type) (b :: Type) ->
    forall {m :: Matchability} {n :: Matchability}.
    (a %m -> a %m -> a) ->
    (b %n -> b %n -> b) ->
    (b -> b -> Type) ->
    (a -> b -> Type) ->
    b ->
    b ->
    b ->
    a ->
    Type
data DenseLift1 a b appA appB eqB gamma cSnd eps t s1 where
    MkDenseLift1 ::
        forall
            (a :: Type)
            (b :: Type)
            {m :: Matchability}
            {n :: Matchability}
            (appA :: a %m -> a %m -> a)
            (appB :: b %n -> b %n -> b)
            (eqB :: b -> b -> Type)
            (gamma :: a -> b -> Type)
            (cSnd :: b)
            (eps :: b)
            (t :: b)
            (s1 :: a).
        (foreach (ra :: a) (c :: b) -> gamma (appA s1 ra) c -> gamma ra (appB cSnd c)) ->
        (foreach (ra :: a) (c :: b) -> gamma (appA s1 ra) c -> eqB (appB eps c) (appB t (appB cSnd c))) ->
        DenseLift1 a b appA appB eqB gamma cSnd eps t s1

-- | 2-argument dense lift witness for @t :: b@ at @s2 :: a@.
type DenseLift2 ::
    forall (a :: Type) (b :: Type) ->
    forall {m :: Matchability} {n :: Matchability}.
    (a %m -> a %m -> a) ->
    (b %n -> b %n -> b) ->
    (b -> b -> Type) ->
    (a -> b -> Type) ->
    b ->
    b ->
    b ->
    b ->
    a ->
    Type
data DenseLift2 a b appA appB eqB gamma cFst cSnd eps t s2 where
    MkDenseLift2 ::
        forall
            (a :: Type)
            (b :: Type)
            {m :: Matchability}
            {n :: Matchability}
            (appA :: a %m -> a %m -> a)
            (appB :: b %n -> b %n -> b)
            (eqB :: b -> b -> Type)
            (gamma :: a -> b -> Type)
            (cFst :: b)
            (cSnd :: b)
            (eps :: b)
            (t :: b)
            (s2 :: a).
        (foreach (ra1 :: a) (ra2 :: a) (c :: b) -> gamma (appA (appA s2 ra1) ra2) c -> gamma ra1 (appB cFst (appB cSnd c))) ->
        (foreach (ra1 :: a) (ra2 :: a) (c :: b) -> gamma (appA (appA s2 ra1) ra2) c -> gamma ra2 (appB cSnd (appB cSnd c))) ->
        (foreach (ra1 :: a) (ra2 :: a) (c :: b) -> gamma (appA (appA s2 ra1) ra2) c -> eqB (appB eps c) (appB (appB t (appB cFst (appB cSnd c))) (appB cSnd (appB cSnd c)))) ->
        DenseLift2 a b appA appB eqB gamma cFst cSnd eps t s2

-- | 3-argument dense lift witness for @t :: b@ at @s3 :: a@.
type DenseLift3 ::
    forall (a :: Type) (b :: Type) ->
    forall {m :: Matchability} {n :: Matchability}.
    (a %m -> a %m -> a) ->
    (b %n -> b %n -> b) ->
    (b -> b -> Type) ->
    (a -> b -> Type) ->
    b ->
    b ->
    b ->
    b ->
    a ->
    Type
data DenseLift3 a b appA appB eqB gamma cFst cSnd eps t s3 where
    MkDenseLift3 ::
        forall
            (a :: Type)
            (b :: Type)
            {m :: Matchability}
            {n :: Matchability}
            (appA :: a %m -> a %m -> a)
            (appB :: b %n -> b %n -> b)
            (eqB :: b -> b -> Type)
            (gamma :: a -> b -> Type)
            (cFst :: b)
            (cSnd :: b)
            (eps :: b)
            (t :: b)
            (s3 :: a).
        (foreach (ra1 :: a) (ra2 :: a) (ra3 :: a) (c :: b) -> gamma (appA (appA (appA s3 ra1) ra2) ra3) c -> gamma ra1 (appB cFst (appB cSnd c))) ->
        (foreach (ra1 :: a) (ra2 :: a) (ra3 :: a) (c :: b) -> gamma (appA (appA (appA s3 ra1) ra2) ra3) c -> gamma ra2 (appB cFst (appB cSnd (appB cSnd c)))) ->
        (foreach (ra1 :: a) (ra2 :: a) (ra3 :: a) (c :: b) -> gamma (appA (appA (appA s3 ra1) ra2) ra3) c -> gamma ra3 (appB cSnd (appB cSnd (appB cSnd c)))) ->
        ( foreach (ra1 :: a) (ra2 :: a) (ra3 :: a) (c :: b) ->
          gamma (appA (appA (appA s3 ra1) ra2) ra3) c ->
          eqB (appB eps c) (appB (appB (appB t (appB cFst (appB cSnd c))) (appB cFst (appB cSnd (appB cSnd c)))) (appB cSnd (appB cSnd (appB cSnd c))))
        ) ->
        DenseLift3 a b appA appB eqB gamma cFst cSnd eps t s3

-- | Precomputed computational-density decoding triple @(cFst, cSnd, eps)@.
type DenseOps ::
    forall (a :: Type) (b :: Type) ->
    forall {m :: Matchability} {n :: Matchability}.
    (a %m -> a %m -> a) ->
    (a -> a -> Type) ->
    a ->
    a ->
    (b %n -> b %n -> b) ->
    (b -> b -> Type) ->
    (a -> b -> Type) ->
    b ->
    b ->
    b ->
    b ->
    Type
data DenseOps a b appA eqA kA sA appB eqB gamma rDec cFst cSnd eps where
    MkDenseOps ::
        forall
            (a :: Type)
            (b :: Type)
            {m :: Matchability}
            {n :: Matchability}
            (appA :: a %m -> a %m -> a)
            (eqA :: a -> a -> Type)
            (kA :: a)
            (sA :: a)
            (appB :: b %n -> b %n -> b)
            (eqB :: b -> b -> Type)
            (gamma :: a -> b -> Type)
            (rDec :: b)
            (cFst :: b)
            (cSnd :: b)
            (eps :: b).
        PairOps a appA eqA kA sA ->
        (foreach (u :: b) -> Exists (DenseFiber a b appB eqB gamma rDec u)) ->
        (foreach (ra :: a) (c :: b) -> gamma ra c -> gamma (P1 appA kA ra) (appB cFst c)) ->
        (foreach (ra :: a) (c :: b) -> gamma ra c -> gamma (P2 appA kA sA ra) (appB cSnd c)) ->
        (foreach (c :: b) -> eqB (appB eps c) (appB (appB rDec (appB cFst c)) (appB cSnd c))) ->
        DenseOps a b appA eqA kA sA appB eqB gamma rDec cFst cSnd eps

-- | Reveal @P1 app k x@.
p1Of ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (s :: a) (eqv :: a -> a -> Type).
    foreach (k :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    foreach (x :: a) ->
    Inspect (P1 app k x)
p1Of k ca x = caApply ca x k

-- | Reveal @P2 app k s x@.
p2Of ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    foreach (x :: a) ->
    Inspect (P2 app k s x)
p2Of k s ca x = case kiComb k s ca of
    Reveal ki Refl -> caApply ca x ki

-- | Lift a 1-argument @B@-combinator @t@ through a computationally dense morphism.
mkDenseLift1 ::
    forall
        (a :: Type)
        (b :: Type)
        {m :: Matchability}
        {n :: Matchability}
        (appA :: a %m -> a %m -> a)
        (eqA :: a -> a -> Type)
        (appB :: b %n -> b %n -> b)
        (kB :: b)
        (sB :: b)
        (eqB :: b -> b -> Type)
        (gamma :: a -> b -> Type)
        (rDec :: b)
        (eps :: b).
    foreach (kA :: a) (sA :: a) ->
    IsCombinatoryAlgebra a appA kA sA eqA ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    ApplicativeMorphism a b appA eqA appB eqB gamma ->
    foreach (cFst :: b) (cSnd :: b) ->
    DenseOps a b appA eqA kA sA appB eqB gamma rDec cFst cSnd eps ->
    foreach (t :: b) ->
    Exists (DenseLift1 a b appA appB eqB gamma cSnd eps t)
mkDenseLift1 kA sA caA caB (MkApplicativeMorphism _ closedA _ _) cFst cSnd (MkDenseOps (MkPairOps _ _ _ _ _ _ ppA p1LA p2LA) densePre hCFst hCSnd lEps) t =
    case densePre t of
        MkExists aT (MkDenseFiber hT) -> case caApply caA ppA aT of
            Reveal s1 Refl ->
                MkExists
                    s1
                    ( MkDenseLift1
                        ( \ra c gC -> case caApply caA s1 ra of
                            Reveal s1ra Refl -> case p2Of kA sA caA s1ra of
                                Reveal p2s1 Refl -> case caApply caB cSnd c of
                                    Reveal b2 Refl ->
                                        closedA p2s1 ra b2 (p2LA aT ra) (hCSnd s1ra c gC)
                        )
                        ( \ra c gC -> case caApply caA s1 ra of
                            Reveal s1ra Refl -> case p1Of kA caA s1ra of
                                Reveal p1s1 Refl -> case caApply caB cFst c of
                                    Reveal b1 Refl -> case caApply caB cSnd c of
                                        Reveal b2 Refl ->
                                            let gAT = closedA p1s1 aT b1 (p1LA aT ra) (hCFst s1ra c gC)
                                             in caTrans caB (lEps c) (caAppL caB b2 (hT b1 gAT))
                        )
                    )

-- | Lift a 2-argument @B@-combinator @t@ through a computationally dense morphism.
mkDenseLift2 ::
    forall
        (a :: Type)
        (b :: Type)
        {m :: Matchability}
        {n :: Matchability}
        (appA :: a %m -> a %m -> a)
        (eqA :: a -> a -> Type)
        (appB :: b %n -> b %n -> b)
        (eqB :: b -> b -> Type)
        (gamma :: a -> b -> Type)
        (rDec :: b)
        (eps :: b).
    foreach (kA :: a) (sA :: a) (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra a appA kA sA eqA ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    ApplicativeMorphism a b appA eqA appB eqB gamma ->
    foreach (cFst :: b) (cSnd :: b) ->
    DenseOps a b appA eqA kA sA appB eqB gamma rDec cFst cSnd eps ->
    foreach (t :: b) ->
    Exists (DenseLift2 a b appA appB eqB gamma cFst cSnd eps t)
mkDenseLift2 kA sA kB sB caA caB (MkApplicativeMorphism _ closedA _ _) cFst cSnd (MkDenseOps (MkPairOps _ _ _ _ _ _ ppA p1LA p2LA) densePre hCFst hCSnd lEps) t =
    case mkCompC kB sB caB t cFst of
        MkCompC tf lTF -> case mkS1C sB caB tf cSnd of
            MkS1C t2 lT2 -> case densePre t2 of
                MkExists aT2 (MkDenseFiber hT2) -> case caApply caA ppA aT2 of
                    Reveal ppAt2 Refl -> case mkB2C kA sA caA ppAt2 ppA of
                        MkB2C s2 lS2 ->
                            MkExists
                                s2
                                ( MkDenseLift2
                                    ( \ra1 ra2 c gC -> case apply2 caA s2 ra1 ra2 of
                                        Reveal s2r Refl -> case apply2 caA ppA ra1 ra2 of
                                            Reveal p12 Refl -> case caApply caA ppAt2 p12 of
                                                Reveal pAll Refl -> case p2Of kA sA caA pAll of
                                                    Reveal p2All Refl -> case p1Of kA caA p12 of
                                                        Reveal p1P12 Refl -> case caApply caB cSnd c of
                                                            Reveal p2 Refl -> case caApply caB cFst p2 of
                                                                Reveal b1 Refl ->
                                                                    let gAll = closedA s2r pAll c (lS2 ra1 ra2) gC
                                                                        gP12 = closedA p2All p12 p2 (p2LA aT2 p12) (hCSnd pAll c gAll)
                                                                     in closedA p1P12 ra1 b1 (p1LA ra1 ra2) (hCFst p12 p2 gP12)
                                    )
                                    ( \ra1 ra2 c gC -> case apply2 caA s2 ra1 ra2 of
                                        Reveal s2r Refl -> case apply2 caA ppA ra1 ra2 of
                                            Reveal p12 Refl -> case caApply caA ppAt2 p12 of
                                                Reveal pAll Refl -> case p2Of kA sA caA pAll of
                                                    Reveal p2All Refl -> case p2Of kA sA caA p12 of
                                                        Reveal p2P12 Refl -> case caApply caB cSnd c of
                                                            Reveal p2 Refl -> case caApply caB cSnd p2 of
                                                                Reveal b2 Refl ->
                                                                    let gAll = closedA s2r pAll c (lS2 ra1 ra2) gC
                                                                        gP12 = closedA p2All p12 p2 (p2LA aT2 p12) (hCSnd pAll c gAll)
                                                                     in closedA p2P12 ra2 b2 (p2LA ra1 ra2) (hCSnd p12 p2 gP12)
                                    )
                                    ( \ra1 ra2 c gC -> case apply2 caA s2 ra1 ra2 of
                                        Reveal s2r Refl -> case apply2 caA ppA ra1 ra2 of
                                            Reveal p12 Refl -> case caApply caA ppAt2 p12 of
                                                Reveal pAll Refl -> case p1Of kA caA pAll of
                                                    Reveal p1All Refl -> case caApply caB cFst c of
                                                        Reveal bF Refl -> case caApply caB cSnd c of
                                                            Reveal p2 Refl -> case caApply caB cFst p2 of
                                                                Reveal b1 Refl -> case caApply caB cSnd p2 of
                                                                    Reveal b2 Refl -> case caApply caB t b1 of
                                                                        Reveal tb1 Refl ->
                                                                            let gAll = closedA s2r pAll c (lS2 ra1 ra2) gC
                                                                                gAT2 = closedA p1All aT2 bF (p1LA aT2 p12) (hCFst pAll c gAll)
                                                                                e1 = caTrans caB (lEps c) (caAppL caB p2 (hT2 bF gAT2))
                                                                                e2 = useS1 caB cSnd p2 tb1 (lT2 p2) (lTF p2) (caRefl caB b2)
                                                                             in caTrans caB e1 e2
                                    )
                                )

-- | Lift a 3-argument @B@-combinator @t@ through a computationally dense morphism.
mkDenseLift3 ::
    forall
        (a :: Type)
        (b :: Type)
        {m :: Matchability}
        {n :: Matchability}
        (appA :: a %m -> a %m -> a)
        (eqA :: a -> a -> Type)
        (appB :: b %n -> b %n -> b)
        (eqB :: b -> b -> Type)
        (gamma :: a -> b -> Type)
        (rDec :: b)
        (eps :: b).
    foreach (kA :: a) (sA :: a) (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra a appA kA sA eqA ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    ApplicativeMorphism a b appA eqA appB eqB gamma ->
    foreach (cFst :: b) (cSnd :: b) ->
    DenseOps a b appA eqA kA sA appB eqB gamma rDec cFst cSnd eps ->
    foreach (t :: b) ->
    Exists (DenseLift3 a b appA appB eqB gamma cFst cSnd eps t)
mkDenseLift3 kA sA kB sB caA caB (MkApplicativeMorphism _ closedA _ _) cFst cSnd (MkDenseOps (MkPairOps _ _ _ _ _ _ ppA p1LA p2LA) densePre hCFst hCSnd lEps) t =
    case mkCompC kB sB caB cFst cSnd of
        MkCompC c21 lC21 -> case mkCompC kB sB caB cSnd cSnd of
            MkCompC c22 lC22 -> case mkCompC kB sB caB t cFst of
                MkCompC tA lTA -> case mkS1C sB caB tA c21 of
                    MkS1C tB lTB -> case mkS1C sB caB tB c22 of
                        MkS1C t3 lT3 -> case densePre t3 of
                            MkExists aT3 (MkDenseFiber hT3) -> case caApply caA ppA aT3 of
                                Reveal ppAt3 Refl -> case mkArg31C kA sA caA of
                                    MkArg31C a1 l1 -> case mkArg32C kA caA of
                                        MkArg32C a2 l2 -> case mkArg33C kA sA caA of
                                            MkArg33C a3 l3 -> case mkB3C kA sA caA ppA a2 of
                                                MkB3C p23A lP23A -> case mkS3C kA sA caA p23A a3 of
                                                    MkS3C p23C lP23C -> case mkB3C kA sA caA ppA a1 of
                                                        MkB3C p1A lP1A -> case mkS3C kA sA caA p1A p23C of
                                                            MkS3C p123C lP123C -> case mkB3C kA sA caA ppAt3 p123C of
                                                                MkB3C s3 lS3 ->
                                                                    let mkEqAll ::
                                                                            foreach (ra1 :: a) (ra2 :: a) (ra3 :: a) ->
                                                                            eqA (appA (appA (appA s3 ra1) ra2) ra3) (appA ppAt3 (appA (appA ppA ra1) (appA (appA ppA ra2) ra3)))
                                                                        mkEqAll ra1 ra2 ra3 =
                                                                            case caApply caA ppA ra1 of
                                                                                Reveal p1v Refl -> case caApply caA ppA ra2 of
                                                                                    Reveal p2v Refl -> case caApply caA p2v ra3 of
                                                                                        Reveal _ Refl ->
                                                                                            let e23 = useS3 caA a3 ra1 ra2 ra3 p2v (lP23C ra1 ra2 ra3) (useB3 caA ppA (lP23A ra1 ra2 ra3) (l2 ra1 ra2 ra3)) (l3 ra1 ra2 ra3)
                                                                                                e123 = useS3 caA p23C ra1 ra2 ra3 p1v (lP123C ra1 ra2 ra3) (useB3 caA ppA (lP1A ra1 ra2 ra3) (l1 ra1 ra2 ra3)) e23
                                                                                             in useB3 caA ppAt3 (lS3 ra1 ra2 ra3) e123
                                                                     in MkExists
                                                                            s3
                                                                            ( MkDenseLift3
                                                                                ( \ra1 ra2 ra3 c gC -> case apply2 caA s3 ra1 ra2 of
                                                                                    Reveal s312 Refl -> case caApply caA s312 ra3 of
                                                                                        Reveal s3r Refl -> case apply2 caA ppA ra2 ra3 of
                                                                                            Reveal p23 Refl -> case apply2 caA ppA ra1 p23 of
                                                                                                Reveal p123 Refl -> case caApply caA ppAt3 p123 of
                                                                                                    Reveal pAll Refl -> case p2Of kA sA caA pAll of
                                                                                                        Reveal p2All Refl -> case p1Of kA caA p123 of
                                                                                                            Reveal p1P123 Refl -> case caApply caB cSnd c of
                                                                                                                Reveal p2 Refl -> case caApply caB cFst p2 of
                                                                                                                    Reveal b1 Refl ->
                                                                                                                        let gAll = closedA s3r pAll c (mkEqAll ra1 ra2 ra3) gC
                                                                                                                            gP123 = closedA p2All p123 p2 (p2LA aT3 p123) (hCSnd pAll c gAll)
                                                                                                                         in closedA p1P123 ra1 b1 (p1LA ra1 p23) (hCFst p123 p2 gP123)
                                                                                )
                                                                                ( \ra1 ra2 ra3 c gC -> case apply2 caA s3 ra1 ra2 of
                                                                                    Reveal s312 Refl -> case caApply caA s312 ra3 of
                                                                                        Reveal s3r Refl -> case apply2 caA ppA ra2 ra3 of
                                                                                            Reveal p23 Refl -> case apply2 caA ppA ra1 p23 of
                                                                                                Reveal p123 Refl -> case caApply caA ppAt3 p123 of
                                                                                                    Reveal pAll Refl -> case p2Of kA sA caA pAll of
                                                                                                        Reveal p2All Refl -> case p2Of kA sA caA p123 of
                                                                                                            Reveal p2P123 Refl -> case p1Of kA caA p23 of
                                                                                                                Reveal p1P23 Refl -> case caApply caB cSnd c of
                                                                                                                    Reveal p2 Refl -> case caApply caB cSnd p2 of
                                                                                                                        Reveal p22 Refl -> case caApply caB cFst p22 of
                                                                                                                            Reveal b2 Refl ->
                                                                                                                                let gAll = closedA s3r pAll c (mkEqAll ra1 ra2 ra3) gC
                                                                                                                                    gP123 = closedA p2All p123 p2 (p2LA aT3 p123) (hCSnd pAll c gAll)
                                                                                                                                    gP23 = closedA p2P123 p23 p22 (p2LA ra1 p23) (hCSnd p123 p2 gP123)
                                                                                                                                 in closedA p1P23 ra2 b2 (p1LA ra2 ra3) (hCFst p23 p22 gP23)
                                                                                )
                                                                                ( \ra1 ra2 ra3 c gC -> case apply2 caA s3 ra1 ra2 of
                                                                                    Reveal s312 Refl -> case caApply caA s312 ra3 of
                                                                                        Reveal s3r Refl -> case apply2 caA ppA ra2 ra3 of
                                                                                            Reveal p23 Refl -> case apply2 caA ppA ra1 p23 of
                                                                                                Reveal p123 Refl -> case caApply caA ppAt3 p123 of
                                                                                                    Reveal pAll Refl -> case p2Of kA sA caA pAll of
                                                                                                        Reveal p2All Refl -> case p2Of kA sA caA p123 of
                                                                                                            Reveal p2P123 Refl -> case p2Of kA sA caA p23 of
                                                                                                                Reveal p2P23 Refl -> case caApply caB cSnd c of
                                                                                                                    Reveal p2 Refl -> case caApply caB cSnd p2 of
                                                                                                                        Reveal p22 Refl -> case caApply caB cSnd p22 of
                                                                                                                            Reveal b3 Refl ->
                                                                                                                                let gAll = closedA s3r pAll c (mkEqAll ra1 ra2 ra3) gC
                                                                                                                                    gP123 = closedA p2All p123 p2 (p2LA aT3 p123) (hCSnd pAll c gAll)
                                                                                                                                    gP23 = closedA p2P123 p23 p22 (p2LA ra1 p23) (hCSnd p123 p2 gP123)
                                                                                                                                 in closedA p2P23 ra3 b3 (p2LA ra2 ra3) (hCSnd p23 p22 gP23)
                                                                                )
                                                                                ( \ra1 ra2 ra3 c gC -> case apply2 caA s3 ra1 ra2 of
                                                                                    Reveal s312 Refl -> case caApply caA s312 ra3 of
                                                                                        Reveal s3r Refl -> case apply2 caA ppA ra2 ra3 of
                                                                                            Reveal p23 Refl -> case apply2 caA ppA ra1 p23 of
                                                                                                Reveal p123 Refl -> case caApply caA ppAt3 p123 of
                                                                                                    Reveal pAll Refl -> case p1Of kA caA pAll of
                                                                                                        Reveal p1All Refl -> case caApply caB cFst c of
                                                                                                            Reveal bF Refl -> case caApply caB cSnd c of
                                                                                                                Reveal p2 Refl -> case caApply caB cFst p2 of
                                                                                                                    Reveal b1 Refl -> case caApply caB cSnd p2 of
                                                                                                                        Reveal p22 Refl -> case caApply caB cFst p22 of
                                                                                                                            Reveal b2 Refl -> case caApply caB cSnd p22 of
                                                                                                                                Reveal _ Refl -> case caApply caB t b1 of
                                                                                                                                    Reveal tb1 Refl -> case caApply caB tb1 b2 of
                                                                                                                                        Reveal tb12 Refl ->
                                                                                                                                            let gAll = closedA s3r pAll c (mkEqAll ra1 ra2 ra3) gC
                                                                                                                                                gAT3 = closedA p1All aT3 bF (p1LA aT3 p123) (hCFst pAll c gAll)
                                                                                                                                                e1 = caTrans caB (lEps c) (caAppL caB p2 (hT3 bF gAT3))
                                                                                                                                                eB = useS1 caB c21 p2 tb1 (lTB p2) (lTA p2) (lC21 p2)
                                                                                                                                                e2 = useS1 caB c22 p2 tb12 (lT3 p2) eB (lC22 p2)
                                                                                                                                             in caTrans caB e1 e2
                                                                                )
                                                                            )

-- ---------------------------------------------------------------------------
-- 2. Singleton-object equivalence Y =~= Y^1 in RT(B)
-- ---------------------------------------------------------------------------

-- | Carrier of the singleton object @Y^1@ in @RT(B)@.
type RTSing :: Type -> Type -> Type
type RTSing b y = RTRel b RTUnit y

-- | The singleton object @Y^1 = rtExpObj 1 Y@ in @RT(B)@.
rtSingObj ::
    forall (b :: Type) {n :: Matchability} (appB :: b %n -> b %n -> b) (eqB :: b -> b -> Type) (y :: Type) (eqY :: y -> y -> b -> Type).
    foreach (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    RTSet b appB eqB y eqY ->
    RTSet b appB eqB (RTSing b y) (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY)
rtSingObj kB sB caB = rtExpObj kB sB caB (rtTermObj kB sB caB)

-- | Helper: @<id_Z, bang_Z> : Z -> Z x 1@.
toProdOne ::
    forall (b :: Type) {n :: Matchability} (appB :: b %n -> b %n -> b) (eqB :: b -> b -> Type) (z :: Type) (eqZ :: z -> z -> b -> Type).
    foreach (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    RTSet b appB eqB z eqZ ->
    RTMor b appB eqB z eqZ (RTPair z RTUnit) (RTProdEq b appB kB sB z RTUnit eqZ (RTTermEq b)) (RTPairRel b appB kB sB z z RTUnit eqZ (RTBangRel b z eqZ))
toProdOne kB sB caB setZ = rtPairMor kB sB caB (idRT kB sB caB setZ) (rtBangMor kB sB caB setZ)

-- | Evaluation isomorphism @singEval : Y^1 -> Y@ in @RT(B)@.
rtSingEval ::
    forall (b :: Type) {n :: Matchability} (appB :: b %n -> b %n -> b) (eqB :: b -> b -> Type) (y :: Type) (eqY :: y -> y -> b -> Type).
    foreach (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    RTSet b appB eqB y eqY ->
    RTMor
        b
        appB
        eqB
        (RTSing b y)
        (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY)
        y
        eqY
        ( RTComp
            b
            appB
            kB
            sB
            (RTSing b y)
            (RTPair (RTSing b y) RTUnit)
            y
            (RTPairRel b appB kB sB (RTSing b y) (RTSing b y) RTUnit (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY) (RTBangRel b (RTSing b y) (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY)))
            (RTEvalRel b appB eqB kB sB RTUnit y (RTTermEq b) eqY)
        )
rtSingEval kB sB caB setY =
    let y1 = rtSingObj kB sB caB setY
     in compRT kB sB caB (toProdOne kB sB caB y1) (rtEvalMor kB sB caB (rtTermObj kB sB caB) setY)

-- | Currying into @Y^1@: @singCurry H : Z -> Y^1@ from @H : Z -> Y@.
rtSingCurry ::
    forall
        (b :: Type)
        {n :: Matchability}
        (appB :: b %n -> b %n -> b)
        (eqB :: b -> b -> Type)
        (z :: Type)
        (eqZ :: z -> z -> b -> Type)
        (y :: Type)
        (eqY :: y -> y -> b -> Type)
        (relH :: z -> y -> b -> Type).
    foreach (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    RTMor b appB eqB z eqZ y eqY relH ->
    RTMor
        b
        appB
        eqB
        z
        eqZ
        (RTSing b y)
        (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY)
        ( RTCurryRel
            b
            appB
            eqB
            kB
            sB
            z
            RTUnit
            y
            eqZ
            (RTTermEq b)
            eqY
            (RTComp b appB kB sB (RTPair z RTUnit) z y (RTFstRel b appB kB sB z RTUnit eqZ (RTTermEq b)) relH)
        )
rtSingCurry kB sB caB morH =
    let setZ = rtMorDom morH
        setY = rtMorCod morH
        one = rtTermObj kB sB caB
     in rtCurryMor kB sB caB setZ one setY (compRT kB sB caB (rtFstMor kB sB caB setZ one) morH)

-- | Helper: @(K x id_1) ; fst = fst ; K@.
rtProdMapOneFst ::
    forall
        (b :: Type)
        {n :: Matchability}
        (appB :: b %n -> b %n -> b)
        (eqB :: b -> b -> Type)
        (z :: Type)
        (eqZ :: z -> z -> b -> Type)
        (w :: Type)
        (eqW :: w -> w -> b -> Type)
        (relK :: z -> w -> b -> Type).
    foreach (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    RTMor b appB eqB z eqZ w eqW relK ->
    RTMorEq
        b
        appB
        (RTPair z RTUnit)
        w
        (RTComp b appB kB sB (RTPair z RTUnit) (RTPair w RTUnit) w (RTProdMapRel b appB kB sB z RTUnit w RTUnit relK (RTTermEq b)) (RTFstRel b appB kB sB w RTUnit eqW (RTTermEq b)))
        (RTComp b appB kB sB (RTPair z RTUnit) z w (RTFstRel b appB kB sB z RTUnit eqZ (RTTermEq b)) relK)
rtProdMapOneFst kB sB caB morK@(MkRTMor setZ@(MkRTSet satZ _ _ _ _) setW satK rSLK hSLK _ _ rRelK hRelK _ _ _ _) =
    let one = rtTermObj kB sB caB
        lhs = compRT kB sB caB (rtProdMapMor kB sB caB morK (idRT kB sB caB one)) (rtFstMor kB sB caB setW one)
        rhs = compRT kB sB caB (rtFstMor kB sB caB setZ one) morK
     in case mkPairOps kB sB caB of
            po@(MkPairOps _ _ pFst lFst pSnd lSnd _ _ _) ->
                case mkCompC kB sB caB pFst pFst of
                    MkCompC p11 lP11 -> case mkCompC kB sB caB pFst pSnd of
                        MkCompC p21 lP21 -> case mkCompC kB sB caB rSLK p11 of
                            MkCompC slC lSlC -> case mkFork1C kB sB caB po slC slC of
                                MkFork1C leftC lLeft1 _ -> case mkCompC kB sB caB rRelK p11 of
                                    MkCompC rA lRA -> case mkS1C sB caB rA slC of
                                        MkS1C rB lRB -> case mkS1C sB caB rB p21 of
                                            MkS1C rightC lRightC -> case mkFork1C kB sB caB po leftC rightC of
                                                MkFork1C eLR lE1 lE2 ->
                                                    rtMorEqFromLeft
                                                        kB
                                                        sB
                                                        caB
                                                        lhs
                                                        rhs
                                                        eLR
                                                        ( \r (MkRTComp (MkRTProdMapRel rk _) (MkRTFstRel ew _)) -> case kiComb kB sB caB of
                                                            Reveal ki Refl -> case caApply caB r kB of
                                                                Reveal r1 Refl -> case caApply caB r ki of
                                                                    Reveal r2 Refl -> case caApply caB r1 kB of
                                                                        Reveal r11 Refl -> case caApply caB r2 kB of
                                                                            Reveal r21 Refl -> case caApply caB rSLK r11 of
                                                                                Reveal slv Refl -> case caApply caB rRelK r11 of
                                                                                    Reveal ra1 Refl -> case caApply caB ra1 slv of
                                                                                        Reveal rb1 Refl -> case caApply caB rb1 r21 of
                                                                                            Reveal resK Refl -> case caApply caB eLR r of
                                                                                                Reveal cr Refl -> case caApply caB cr kB of
                                                                                                    Reveal cr1 Refl -> case caApply caB cr ki of
                                                                                                        Reveal cr2 Refl -> case caApply caB cr1 kB of
                                                                                                            Reveal cr11 Refl -> case caApply caB leftC r of
                                                                                                                Reveal lcr Refl ->
                                                                                                                    let eP11 = caTrans caB (useComp caB pFst (lP11 r) (lFst r)) (lFst r1)
                                                                                                                        eP21 = caTrans caB (useComp caB pFst (lP21 r) (lSnd r)) (lFst r2)
                                                                                                                        eSL = useComp caB rSLK (lSlC r) eP11
                                                                                                                        eCr11 = caTrans caB (p1Eq kB caB cr1 lcr (lE1 r)) (caTrans caB (lLeft1 r) eSL)
                                                                                                                        eRight = useS1 caB p21 r rb1 (lRightC r) (useS1 caB slC r ra1 (lRB r) (useComp caB rRelK (lRA r) eP11) eSL) eP21
                                                                                                                        ez0 = hSLK r11 rk
                                                                                                                     in MkRTComp
                                                                                                                            (MkRTFstRel (satZ cr11 slv eCr11 ez0) MkRTTermEq)
                                                                                                                            (satK cr2 resK (caTrans caB (lE2 r) eRight) (hRelK r11 slv r21 rk ez0 ew))
                                                        )

-- | Helper: any morphism into @1@ composed with another morphism equals @bang@.
rtCompBang ::
    forall
        (b :: Type)
        {n :: Matchability}
        (appB :: b %n -> b %n -> b)
        (eqB :: b -> b -> Type)
        (x :: Type)
        (eqX :: x -> x -> b -> Type)
        (y :: Type)
        (eqY :: y -> y -> b -> Type)
        (relF :: x -> y -> b -> Type)
        (relG :: y -> RTUnit -> b -> Type).
    foreach (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    RTMor b appB eqB x eqX y eqY relF ->
    RTMor b appB eqB y eqY RTUnit (RTTermEq b) relG ->
    RTMorEq b appB x RTUnit (RTComp b appB kB sB x y RTUnit relF relG) (RTBangRel b x eqX)
rtCompBang kB sB caB morF morG = rtBangUnique kB sB caB (compRT kB sB caB morF morG)

-- | Helper: @K ; <id_W, bang_W> = <id_Z, bang_Z> ; (K x id_1)@.
rtPairOneNat ::
    forall
        (b :: Type)
        {n :: Matchability}
        (appB :: b %n -> b %n -> b)
        (eqB :: b -> b -> Type)
        (z :: Type)
        (eqZ :: z -> z -> b -> Type)
        (w :: Type)
        (eqW :: w -> w -> b -> Type)
        (relK :: z -> w -> b -> Type).
    foreach (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    RTMor b appB eqB z eqZ w eqW relK ->
    RTMorEq
        b
        appB
        z
        (RTPair w RTUnit)
        (RTComp b appB kB sB z w (RTPair w RTUnit) relK (RTPairRel b appB kB sB w w RTUnit eqW (RTBangRel b w eqW)))
        (RTComp b appB kB sB z (RTPair z RTUnit) (RTPair w RTUnit) (RTPairRel b appB kB sB z z RTUnit eqZ (RTBangRel b z eqZ)) (RTProdMapRel b appB kB sB z RTUnit w RTUnit relK (RTTermEq b)))
rtPairOneNat kB sB caB morK =
    let setZ = rtMorDom morK
        setW = rtMorCod morK
        one = rtTermObj kB sB caB
        toZ = toProdOne kB sB caB setZ
        toW = toProdOne kB sB caB setW
        kProd = rtProdMapMor kB sB caB morK (idRT kB sB caB one)
        fstW = rtFstMor kB sB caB setW one
        sndW = rtSndMor kB sB caB setW one
        lhs = compRT kB sB caB morK toW
        rhs = compRT kB sB caB toZ kProd
        bangZ = rtBangMor kB sB caB setZ
        -- Both sides compose with fstW to K, and with sndW to bangZ.
        lhsFst =
            rtMorEqTrans
                kB
                sB
                caB
                (compRT kB sB caB lhs fstW)
                morK
                (rtAssoc kB sB caB morK toW fstW)
                ( rtMorEqTrans
                    kB
                    sB
                    caB
                    (compRT kB sB caB morK (compRT kB sB caB toW fstW))
                    morK
                    (rtCompCong kB sB caB morK morK (compRT kB sB caB toW fstW) (idRT kB sB caB setW) (rtMorEqRefl kB sB caB morK) (rtProdBeta1 kB sB caB (idRT kB sB caB setW) (rtBangMor kB sB caB setW)))
                    (rtIdLeft kB sB caB morK)
                )
        lhsSnd = rtCompBang kB sB caB lhs sndW
        rhsFst =
            rtMorEqTrans
                kB
                sB
                caB
                (compRT kB sB caB rhs fstW)
                morK
                (rtAssoc kB sB caB toZ kProd fstW)
                ( rtMorEqTrans
                    kB
                    sB
                    caB
                    (compRT kB sB caB toZ (compRT kB sB caB kProd fstW))
                    morK
                    (rtCompCong kB sB caB toZ toZ (compRT kB sB caB kProd fstW) (compRT kB sB caB (rtFstMor kB sB caB setZ one) morK) (rtMorEqRefl kB sB caB toZ) (rtProdMapOneFst kB sB caB morK))
                    ( rtMorEqTrans
                        kB
                        sB
                        caB
                        (compRT kB sB caB toZ (compRT kB sB caB (rtFstMor kB sB caB setZ one) morK))
                        morK
                        (rtMorEqSym (rtAssoc kB sB caB toZ (rtFstMor kB sB caB setZ one) morK))
                        ( rtMorEqTrans
                            kB
                            sB
                            caB
                            (compRT kB sB caB (compRT kB sB caB toZ (rtFstMor kB sB caB setZ one)) morK)
                            morK
                            (rtCompCong kB sB caB (compRT kB sB caB toZ (rtFstMor kB sB caB setZ one)) (idRT kB sB caB setZ) morK morK (rtProdBeta1 kB sB caB (idRT kB sB caB setZ) bangZ) (rtMorEqRefl kB sB caB morK))
                            (rtIdRight kB sB caB morK)
                        )
                    )
                )
        rhsSnd = rtCompBang kB sB caB rhs sndW
        eqL = rtProdUnique kB sB caB morK bangZ lhs lhsFst lhsSnd
        eqR = rtProdUnique kB sB caB morK bangZ rhs rhsFst rhsSnd
     in rtMorEqTrans kB sB caB lhs rhs eqL (rtMorEqSym eqR)

-- | Singleton beta law: @singCurry H ; singEval Y = H@.
rtSingBeta ::
    forall
        (b :: Type)
        {n :: Matchability}
        (appB :: b %n -> b %n -> b)
        (eqB :: b -> b -> Type)
        (z :: Type)
        (eqZ :: z -> z -> b -> Type)
        (y :: Type)
        (eqY :: y -> y -> b -> Type)
        (relH :: z -> y -> b -> Type).
    foreach (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    RTMor b appB eqB z eqZ y eqY relH ->
    RTMorEq
        b
        appB
        z
        y
        ( RTComp
            b
            appB
            kB
            sB
            z
            (RTSing b y)
            y
            ( RTCurryRel
                b
                appB
                eqB
                kB
                sB
                z
                RTUnit
                y
                eqZ
                (RTTermEq b)
                eqY
                (RTComp b appB kB sB (RTPair z RTUnit) z y (RTFstRel b appB kB sB z RTUnit eqZ (RTTermEq b)) relH)
            )
            ( RTComp
                b
                appB
                kB
                sB
                (RTSing b y)
                (RTPair (RTSing b y) RTUnit)
                y
                (RTPairRel b appB kB sB (RTSing b y) (RTSing b y) RTUnit (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY) (RTBangRel b (RTSing b y) (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY)))
                (RTEvalRel b appB eqB kB sB RTUnit y (RTTermEq b) eqY)
            )
        )
        relH
rtSingBeta kB sB caB morH =
    let setZ = rtMorDom morH
        setY = rtMorCod morH
        one = rtTermObj kB sB caB
        y1 = rtSingObj kB sB caB setY
        cur = rtSingCurry kB sB caB morH
        toZ = toProdOne kB sB caB setZ
        toY1 = toProdOne kB sB caB y1
        ev = rtEvalMor kB sB caB one setY
        fstZ = rtFstMor kB sB caB setZ one
        h' = compRT kB sB caB fstZ morH
        curProd = rtProdMapMor kB sB caB cur (idRT kB sB caB one)
        step1 = rtMorEqSym (rtAssoc kB sB caB cur toY1 ev)
        step2 = rtCompCong kB sB caB (compRT kB sB caB cur toY1) (compRT kB sB caB toZ curProd) ev ev (rtPairOneNat kB sB caB cur) (rtMorEqRefl kB sB caB ev)
        step3 = rtAssoc kB sB caB toZ curProd ev
        step4 = rtCompCong kB sB caB toZ toZ (compRT kB sB caB curProd ev) h' (rtMorEqRefl kB sB caB toZ) (rtExpBeta kB sB caB setZ one setY h')
        step5 = rtMorEqSym (rtAssoc kB sB caB toZ fstZ morH)
        step6 = rtCompCong kB sB caB (compRT kB sB caB toZ fstZ) (idRT kB sB caB setZ) morH morH (rtProdBeta1 kB sB caB (idRT kB sB caB setZ) (rtBangMor kB sB caB setZ)) (rtMorEqRefl kB sB caB morH)
        step7 = rtIdRight kB sB caB morH
     in rtMorEqTrans
            kB
            sB
            caB
            (compRT kB sB caB cur (rtSingEval kB sB caB setY))
            morH
            step1
            ( rtMorEqTrans
                kB
                sB
                caB
                (compRT kB sB caB (compRT kB sB caB cur toY1) ev)
                morH
                step2
                ( rtMorEqTrans
                    kB
                    sB
                    caB
                    (compRT kB sB caB (compRT kB sB caB toZ curProd) ev)
                    morH
                    step3
                    ( rtMorEqTrans
                        kB
                        sB
                        caB
                        (compRT kB sB caB toZ (compRT kB sB caB curProd ev))
                        morH
                        step4
                        ( rtMorEqTrans
                            kB
                            sB
                            caB
                            (compRT kB sB caB toZ h')
                            morH
                            step5
                            ( rtMorEqTrans
                                kB
                                sB
                                caB
                                (compRT kB sB caB (compRT kB sB caB toZ fstZ) morH)
                                morH
                                step6
                                step7
                            )
                        )
                    )
                )
            )

-- | Singleton eta law: @K = singCurry (K ; singEval Y)@.
rtSingEta ::
    forall
        (b :: Type)
        {n :: Matchability}
        (appB :: b %n -> b %n -> b)
        (eqB :: b -> b -> Type)
        (z :: Type)
        (eqZ :: z -> z -> b -> Type)
        (y :: Type)
        (eqY :: y -> y -> b -> Type)
        (relK :: z -> RTSing b y -> b -> Type).
    foreach (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    RTSet b appB eqB y eqY ->
    RTMor b appB eqB z eqZ (RTSing b y) (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY) relK ->
    RTMorEq
        b
        appB
        z
        (RTSing b y)
        relK
        ( RTCurryRel
            b
            appB
            eqB
            kB
            sB
            z
            RTUnit
            y
            eqZ
            (RTTermEq b)
            eqY
            ( RTComp
                b
                appB
                kB
                sB
                (RTPair z RTUnit)
                z
                y
                (RTFstRel b appB kB sB z RTUnit eqZ (RTTermEq b))
                ( RTComp
                    b
                    appB
                    kB
                    sB
                    z
                    (RTSing b y)
                    y
                    relK
                    ( RTComp
                        b
                        appB
                        kB
                        sB
                        (RTSing b y)
                        (RTPair (RTSing b y) RTUnit)
                        y
                        (RTPairRel b appB kB sB (RTSing b y) (RTSing b y) RTUnit (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY) (RTBangRel b (RTSing b y) (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY)))
                        (RTEvalRel b appB eqB kB sB RTUnit y (RTTermEq b) eqY)
                    )
                )
            )
        )
rtSingEta kB sB caB setY morK =
    let setZ = rtMorDom morK
        one = rtTermObj kB sB caB
        y1 = rtSingObj kB sB caB setY
        toY1 = toProdOne kB sB caB y1
        ev = rtEvalMor kB sB caB one setY
        fstZ = rtFstMor kB sB caB setZ one
        fstY1 = rtFstMor kB sB caB y1 one
        sndY1 = rtSndMor kB sB caB y1 one
        kProd = rtProdMapMor kB sB caB morK (idRT kB sB caB one)
        m1 = compRT kB sB caB fstZ (compRT kB sB caB morK toY1)
        fstK = compRT kB sB caB fstZ morK
        bangZ1 = rtBangMor kB sB caB (rtMorDom fstZ)
        -- Show kProd = fstZ ; (K ; toY1) via rtProdUnique.
        eqKProd = rtProdUnique kB sB caB fstK bangZ1 kProd (rtProdMapOneFst kB sB caB morK) (rtCompBang kB sB caB kProd sndY1)
        m1Fst =
            rtMorEqTrans
                kB
                sB
                caB
                (compRT kB sB caB m1 fstY1)
                fstK
                (rtAssoc kB sB caB fstZ (compRT kB sB caB morK toY1) fstY1)
                ( rtMorEqTrans
                    kB
                    sB
                    caB
                    (compRT kB sB caB fstZ (compRT kB sB caB (compRT kB sB caB morK toY1) fstY1))
                    fstK
                    (rtCompCong kB sB caB fstZ fstZ (compRT kB sB caB (compRT kB sB caB morK toY1) fstY1) (compRT kB sB caB morK (compRT kB sB caB toY1 fstY1)) (rtMorEqRefl kB sB caB fstZ) (rtAssoc kB sB caB morK toY1 fstY1))
                    ( rtMorEqTrans
                        kB
                        sB
                        caB
                        (compRT kB sB caB fstZ (compRT kB sB caB morK (compRT kB sB caB toY1 fstY1)))
                        fstK
                        (rtCompCong kB sB caB fstZ fstZ (compRT kB sB caB morK (compRT kB sB caB toY1 fstY1)) (compRT kB sB caB morK (idRT kB sB caB y1)) (rtMorEqRefl kB sB caB fstZ) (rtCompCong kB sB caB morK morK (compRT kB sB caB toY1 fstY1) (idRT kB sB caB y1) (rtMorEqRefl kB sB caB morK) (rtProdBeta1 kB sB caB (idRT kB sB caB y1) (rtBangMor kB sB caB y1))))
                        (rtCompCong kB sB caB fstZ fstZ (compRT kB sB caB morK (idRT kB sB caB y1)) morK (rtMorEqRefl kB sB caB fstZ) (rtIdLeft kB sB caB morK))
                    )
                )
        eqM1 = rtProdUnique kB sB caB fstK bangZ1 m1 m1Fst (rtCompBang kB sB caB m1 sndY1)
        eqPair = rtMorEqTrans kB sB caB kProd m1 eqKProd (rtMorEqSym eqM1)
        hTarget = compRT kB sB caB fstZ (compRT kB sB caB morK (rtSingEval kB sB caB setY))
        betaEq =
            rtMorEqTrans
                kB
                sB
                caB
                (compRT kB sB caB kProd ev)
                hTarget
                (rtCompCong kB sB caB kProd m1 ev ev eqPair (rtMorEqRefl kB sB caB ev))
                ( rtMorEqTrans
                    kB
                    sB
                    caB
                    (compRT kB sB caB m1 ev)
                    hTarget
                    (rtAssoc kB sB caB fstZ (compRT kB sB caB morK toY1) ev)
                    (rtCompCong kB sB caB fstZ fstZ (compRT kB sB caB (compRT kB sB caB morK toY1) ev) (compRT kB sB caB morK (rtSingEval kB sB caB setY)) (rtMorEqRefl kB sB caB fstZ) (rtAssoc kB sB caB morK toY1 ev))
                )
     in rtExpEta kB sB caB setZ one setY hTarget morK betaEq

-- | Congruence of 'rtSingCurry': @H1 = H2 -> singCurry H1 = singCurry H2@.
rtSingCurryCong ::
    forall
        (b :: Type)
        {n :: Matchability}
        (appB :: b %n -> b %n -> b)
        (eqB :: b -> b -> Type)
        (z :: Type)
        (eqZ :: z -> z -> b -> Type)
        (y :: Type)
        (eqY :: y -> y -> b -> Type)
        (relH1 :: z -> y -> b -> Type)
        (relH2 :: z -> y -> b -> Type).
    foreach (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    RTMor b appB eqB z eqZ y eqY relH1 ->
    RTMor b appB eqB z eqZ y eqY relH2 ->
    RTMorEq b appB z y relH1 relH2 ->
    RTMorEq
        b
        appB
        z
        (RTSing b y)
        (RTCurryRel b appB eqB kB sB z RTUnit y eqZ (RTTermEq b) eqY (RTComp b appB kB sB (RTPair z RTUnit) z y (RTFstRel b appB kB sB z RTUnit eqZ (RTTermEq b)) relH1))
        (RTCurryRel b appB eqB kB sB z RTUnit y eqZ (RTTermEq b) eqY (RTComp b appB kB sB (RTPair z RTUnit) z y (RTFstRel b appB kB sB z RTUnit eqZ (RTTermEq b)) relH2))
rtSingCurryCong kB sB caB morH1 morH2 eqH =
    let setZ = rtMorDom morH1
        setY = rtMorCod morH1
        one = rtTermObj kB sB caB
        fstZ = rtFstMor kB sB caB setZ one
        h1' = compRT kB sB caB fstZ morH1
        h2' = compRT kB sB caB fstZ morH2
        cur1 = rtCurryMor kB sB caB setZ one setY h1'
        eq' =
            rtMorEqTrans
                kB
                sB
                caB
                (compRT kB sB caB (rtProdMapMor kB sB caB cur1 (idRT kB sB caB one)) (rtEvalMor kB sB caB one setY))
                h2'
                (rtExpBeta kB sB caB setZ one setY h1')
                (rtCompCong kB sB caB fstZ fstZ morH1 morH2 (rtMorEqRefl kB sB caB fstZ) eqH)
     in rtExpEta kB sB caB setZ one setY h2' cur1 eq'

-- ---------------------------------------------------------------------------
-- 3. Direct image functor F_* : RT(B) -> RT(A) and adjunction F^* -| F_*
-- ---------------------------------------------------------------------------

{- | Right-adjoint transport @gamma_*(rel)@ along a computationally dense
applicative morphism using the decoding combinator @eps :: b@.
See Note [Geometric morphisms from computational density].
-}
type DirectRel ::
    forall (a :: Type) (b :: Type) ->
    forall {n :: Matchability}.
    (b %n -> b %n -> b) ->
    (a -> b -> Type) ->
    b ->
    forall (p :: Type) (q :: Type) ->
    (p -> q -> b -> Type) ->
    p ->
    q ->
    a ->
    Type
data DirectRel a b appB gamma eps p q rel v w ra where
    MkDirectRel ::
        forall
            (a :: Type)
            (b :: Type)
            {n :: Matchability}
            (appB :: b %n -> b %n -> b)
            (gamma :: a -> b -> Type)
            (eps :: b)
            (p :: Type)
            (q :: Type)
            (rel :: p -> q -> b -> Type)
            {v :: p}
            {w :: q}
            {ra :: a}.
        (foreach (rb :: b) -> gamma ra rb -> rel v w (appB eps rb)) ->
        DirectRel a b appB gamma eps p q rel v w ra

-- | Saturation of 'DirectRel' under @eqA@.
directRelSat ::
    forall
        (a :: Type)
        (b :: Type)
        {m :: Matchability}
        {n :: Matchability}
        (appA :: a %m -> a %m -> a)
        (eqA :: a -> a -> Type)
        (appB :: b %n -> b %n -> b)
        (eqB :: b -> b -> Type)
        (gamma :: a -> b -> Type)
        (eps :: b)
        (p :: Type)
        (q :: Type)
        (rel :: p -> q -> b -> Type).
    ApplicativeMorphism a b appA eqA appB eqB gamma ->
    forall {v :: p} {w :: q}.
    foreach (r1 :: a) (r2 :: a) ->
    eqA r1 r2 ->
    DirectRel a b appB gamma eps p q rel v w r2 ->
    DirectRel a b appB gamma eps p q rel v w r1
directRelSat (MkApplicativeMorphism _ closedA _ _) r1 r2 e12 (MkDirectRel h) =
    MkDirectRel (\rb g1 -> h rb (closedA r1 r2 rb e12 g1))

-- | Direct image of an object @Y@ of @RT(B)@ in @RT(A)@: carrier @RTSing b y = Y^1@.
rtDirObj ::
    forall
        (a :: Type)
        (b :: Type)
        {m :: Matchability}
        {n :: Matchability}
        (appA :: a %m -> a %m -> a)
        (eqA :: a -> a -> Type)
        (appB :: b %n -> b %n -> b)
        (eqB :: b -> b -> Type)
        (gamma :: a -> b -> Type)
        (rDec :: b)
        (y :: Type)
        (eqY :: y -> y -> b -> Type).
    foreach (kA :: a) (sA :: a) (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra a appA kA sA eqA ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    ApplicativeMorphism a b appA eqA appB eqB gamma ->
    foreach (cFst :: b) (cSnd :: b) (eps :: b) ->
    DenseOps a b appA eqA kA sA appB eqB gamma rDec cFst cSnd eps ->
    RTSet b appB eqB y eqY ->
    RTSet a appA eqA (RTSing b y) (DirectRel a b appB gamma eps (RTSing b y) (RTSing b y) (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY))
rtDirObj kA sA kB sB caA caB am cFst cSnd eps dOps setY =
    case rtSingObj kB sB caB setY of
        MkRTSet satS rsymS hsymS rtrS htrS ->
            case mkCompC kB sB caB rsymS eps of
                MkCompC tSym lTSym -> case mkDenseLift1 kA sA caA caB am cFst cSnd dOps tSym of
                    MkExists sSym (MkDenseLift1 hSymG hSymE) ->
                        case mkArg21C kB caB of
                            MkArg21C b1 lb1 -> case mkArg22C kB sB caB of
                                MkArg22C b2 lb2 -> case mkB2C kB sB caB eps b1 of
                                    MkB2C e1 lE1 -> case mkB2C kB sB caB eps b2 of
                                        MkB2C e2 lE2 -> case mkB2C kB sB caB rtrS e1 of
                                            MkB2C tA lTA -> case mkS2C kB sB caB tA e2 of
                                                MkS2C tTr lTTr -> case mkDenseLift2 kA sA kB sB caA caB am cFst cSnd dOps tTr of
                                                    MkExists sTr (MkDenseLift2 hTrG1 hTrG2 hTrE) ->
                                                        MkRTSet
                                                            (\r1 r2 e12 dr -> directRelSat am r1 r2 e12 dr)
                                                            sSym
                                                            ( \ra (MkDirectRel h) ->
                                                                MkDirectRel
                                                                    ( \c gC -> case caApply caB cSnd c of
                                                                        Reveal b1v Refl -> case caApply caB eps b1v of
                                                                            Reveal eb1 Refl -> case caApply caB rsymS eb1 of
                                                                                Reveal res Refl -> case caApply caB eps c of
                                                                                    Reveal ec Refl ->
                                                                                        let eAll = caTrans caB (hSymE ra c gC) (lTSym b1v)
                                                                                         in satS ec res eAll (hsymS eb1 (h b1v (hSymG ra c gC)))
                                                                    )
                                                            )
                                                            sTr
                                                            ( \ra1 ra2 (MkDirectRel h1) (MkDirectRel h2) ->
                                                                MkDirectRel
                                                                    ( \c gC -> case caApply caB cSnd c of
                                                                        Reveal p2 Refl -> case caApply caB cFst p2 of
                                                                            Reveal b1v Refl -> case caApply caB cSnd p2 of
                                                                                Reveal b2v Refl -> case caApply caB eps b1v of
                                                                                    Reveal eb1 Refl -> case caApply caB eps b2v of
                                                                                        Reveal eb2 Refl -> case caApply caB rtrS eb1 of
                                                                                            Reveal tr1 Refl -> case caApply caB tr1 eb2 of
                                                                                                Reveal res Refl -> case caApply caB eps c of
                                                                                                    Reveal ec Refl ->
                                                                                                        let e1' = useB2 caB eps (lE1 b1v b2v) (lb1 b1v b2v)
                                                                                                            e2' = useB2 caB eps (lE2 b1v b2v) (lb2 b1v b2v)
                                                                                                            eT = useS2 caB e2 b1v b2v tr1 (lTTr b1v b2v) (useB2 caB rtrS (lTA b1v b2v) e1') e2'
                                                                                                            eAll = caTrans caB (hTrE ra1 ra2 c gC) eT
                                                                                                         in satS ec res eAll (htrS eb1 eb2 (h1 b1v (hTrG1 ra1 ra2 c gC)) (h2 b2v (hTrG2 ra1 ra2 c gC)))
                                                                    )
                                                            )

-- | Relation for the @eps@-tracked counit factor @F^*(F_*(Y)) -> Y^1@ in @RT(B)@.
type DirectEpsRel ::
    forall (a :: Type) (b :: Type) ->
    forall {n :: Matchability}.
    (b %n -> b %n -> b) ->
    (b -> b -> Type) ->
    b ->
    b ->
    (a -> b -> Type) ->
    b ->
    forall (y :: Type) ->
    (y -> y -> b -> Type) ->
    RTSing b y ->
    RTSing b y ->
    b ->
    Type
data DirectEpsRel a b appB eqB kB sB gamma eps y eqY f1 f2 r where
    MkDirectEpsRel ::
        forall
            (a :: Type)
            (b :: Type)
            {n :: Matchability}
            (appB :: b %n -> b %n -> b)
            (eqB :: b -> b -> Type)
            (kB :: b)
            (sB :: b)
            (gamma :: a -> b -> Type)
            (eps :: b)
            (y :: Type)
            (eqY :: y -> y -> b -> Type)
            {f1 :: RTSing b y}
            {f2 :: RTSing b y}
            {r :: b}.
        MapRTRel a b eqB (RTSing b y) (RTSing b y) (DirectRel a b appB gamma eps (RTSing b y) (RTSing b y) (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY)) gamma f1 f1 (P1 appB kB r) ->
        RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY f1 f2 (P2 appB kB sB r) ->
        DirectEpsRel a b appB eqB kB sB gamma eps y eqY f1 f2 r

-- | Canonical @eps@-tracked morphism @rtDirEpsMor Y : F^*(F_*(Y)) -> Y^1@ in @RT(B)@.
rtDirEpsMor ::
    forall
        (a :: Type)
        (b :: Type)
        {m :: Matchability}
        {n :: Matchability}
        (appA :: a %m -> a %m -> a)
        (eqA :: a -> a -> Type)
        (appB :: b %n -> b %n -> b)
        (eqB :: b -> b -> Type)
        (gamma :: a -> b -> Type)
        (rDec :: b)
        (y :: Type)
        (eqY :: y -> y -> b -> Type).
    foreach (kA :: a) (sA :: a) (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra a appA kA sA eqA ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    ApplicativeMorphism a b appA eqA appB eqB gamma ->
    foreach (cFst :: b) (cSnd :: b) (eps :: b) ->
    DenseOps a b appA eqA kA sA appB eqB gamma rDec cFst cSnd eps ->
    RTSet b appB eqB y eqY ->
    RTMor
        b
        appB
        eqB
        (RTSing b y)
        (MapRTRel a b eqB (RTSing b y) (RTSing b y) (DirectRel a b appB gamma eps (RTSing b y) (RTSing b y) (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY)) gamma)
        (RTSing b y)
        (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY)
        (DirectEpsRel a b appB eqB kB sB gamma eps y eqY)
rtDirEpsMor kA sA kB sB caA caB am cFst cSnd eps dOps setY =
    let dirY = rtDirObj kA sA kB sB caA caB am cFst cSnd eps dOps setY
        invDirY = rtMapObj kB sB caA caB am dirY
        y1 = rtSingObj kB sB caB setY
        dropEps ::
            forall {f1 :: RTSing b y} {f2 :: RTSing b y}.
            foreach (rb :: b) ->
            MapRTRel a b eqB (RTSing b y) (RTSing b y) (DirectRel a b appB gamma eps (RTSing b y) (RTSing b y) (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY)) gamma f1 f2 rb ->
            RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY f1 f2 (appB eps rb)
        dropEps rb (MkMapRTRel ra rb0 (MkDirectRel hDir) gr0 eb0) =
            hDir rb (mapRTToGamma caB am ra rb0 rb gr0 eb0)
     in case y1 of
            MkRTSet satS rsymS hsymS rtrS htrS ->
                case mkPairOps kB sB caB of
                    poB@(MkPairOps icB lawIB pFstB lFstB pSndB lSndB _ _ _) ->
                        case rtExR kB sB caB invDirY of
                            MkRTExR exRInv hExRInv -> case rtExR kB sB caB y1 of
                                MkRTExR exRS hExRS -> case mkCompC kB sB caB exRS pSndB of
                                    MkCompC rSR lSR -> case mkArg31C kB sB caB of
                                        MkArg31C a1 l1 -> case mkArg32C kB caB of
                                            MkArg32C a2 l2 -> case mkArg33C kB sB caB of
                                                MkArg33C a3 l3 -> case mkB3C kB sB caB exRInv a2 of
                                                    MkB3C leftC lLeftC -> case mkB3C kB sB caB eps a2 of
                                                        MkB3C eX lEX -> case mkB3C kB sB caB rsymS eX of
                                                            MkB3C sy2 lSy2 -> case mkB3C kB sB caB rtrS sy2 of
                                                                MkB3C tA lTA -> case mkB3C kB sB caB pSndB a1 of
                                                                    MkB3C ps1 lPs1 -> case mkB3C kB sB caB rtrS ps1 of
                                                                        MkB3C tB lTB -> case mkS3C kB sB caB tB a3 of
                                                                            MkS3C tC lTC -> case mkS3C kB sB caB tA tC of
                                                                                MkS3C rightC lRightC -> case mkFork3C kB sB caB poB leftC rightC of
                                                                                    MkFork3C rRel lRel1 lRel2 -> case mkArg21C kB caB of
                                                                                        MkArg21C b1 lb1 -> case mkArg22C kB sB caB of
                                                                                            MkArg22C b2 lb2 -> case mkB2C kB sB caB pSndB b1 of
                                                                                                MkB2C bs1 lBs1 -> case mkB2C kB sB caB pSndB b2 of
                                                                                                    MkB2C bs2 lBs2 -> case mkB2C kB sB caB rsymS bs1 of
                                                                                                        MkB2C sy1 lSy1 -> case mkB2C kB sB caB rtrS sy1 of
                                                                                                            MkB2C t1 lT1 -> case mkS2C kB sB caB t1 bs2 of
                                                                                                                MkS2C rSv lSv -> case mkFork1C kB sB caB poB icB eps of
                                                                                                                    MkFork1C rTot lTot1 lTot2 ->
                                                                                                                        MkRTMor
                                                                                                                            invDirY
                                                                                                                            y1
                                                                                                                            ( \r1 r2 e12 (MkDirectEpsRel e1 e2) -> case kiComb kB sB caB of
                                                                                                                                Reveal ki Refl -> case caApply caB r1 kB of
                                                                                                                                    Reveal r11 Refl -> case caApply caB r2 kB of
                                                                                                                                        Reveal r21 Refl -> case caApply caB r1 ki of
                                                                                                                                            Reveal r12 Refl -> case caApply caB r2 ki of
                                                                                                                                                Reveal r22 Refl ->
                                                                                                                                                    MkDirectEpsRel
                                                                                                                                                        (mapRTSat caB r11 r21 (p1Eq kB caB r1 r2 e12) e1)
                                                                                                                                                        (satS r12 r22 (p2Eq kB sB caB r1 r2 e12) e2)
                                                                                                                            )
                                                                                                                            pFstB
                                                                                                                            ( \r (MkDirectEpsRel e1 _) -> case caApply caB r kB of
                                                                                                                                Reveal r1 Refl -> case caApply caB pFstB r of
                                                                                                                                    Reveal cr Refl -> mapRTSat caB cr r1 (lFstB r) e1
                                                                                                                            )
                                                                                                                            rSR
                                                                                                                            ( \r (MkDirectEpsRel _ e2) -> case kiComb kB sB caB of
                                                                                                                                Reveal ki Refl -> case caApply caB r ki of
                                                                                                                                    Reveal r2 Refl -> case caApply caB exRS r2 of
                                                                                                                                        Reveal res Refl -> case caApply caB rSR r of
                                                                                                                                            Reveal cr Refl -> satS cr res (useComp caB exRS (lSR r) (lSndB r)) (hExRS r2 e2)
                                                                                                                            )
                                                                                                                            rRel
                                                                                                                            ( \rf rx ry (MkDirectEpsRel _ es0) exInv es12 -> case kiComb kB sB caB of
                                                                                                                                Reveal ki Refl -> case caApply caB rf ki of
                                                                                                                                    Reveal rf2 Refl -> case caApply caB eps rx of
                                                                                                                                        Reveal erx Refl -> case caApply caB rsymS erx of
                                                                                                                                            Reveal serx Refl -> case caApply caB rtrS serx of
                                                                                                                                                Reveal ta1 Refl -> case caApply caB rtrS rf2 of
                                                                                                                                                    Reveal tb1 Refl -> case caApply caB tb1 ry of
                                                                                                                                                        Reveal tcv Refl -> case caApply caB ta1 tcv of
                                                                                                                                                            Reveal resR Refl -> case caApply caB exRInv rx of
                                                                                                                                                                Reveal resL Refl -> case apply2 caB rRel rf rx of
                                                                                                                                                                    Reveal r12 Refl -> case caApply caB r12 ry of
                                                                                                                                                                        Reveal cr Refl -> case caApply caB cr kB of
                                                                                                                                                                            Reveal cr1 Refl -> case caApply caB cr ki of
                                                                                                                                                                                Reveal cr2 Refl -> case apply2 caB a1 rf rx of
                                                                                                                                                                                    Reveal a12 Refl -> case caApply caB a12 ry of
                                                                                                                                                                                        Reveal a1v Refl ->
                                                                                                                                                                                            let ePs1 = caTrans caB (lPs1 rf rx ry) (useP2Of kB sB caB a1v rf (lSndB a1v) (l1 rf rx ry))
                                                                                                                                                                                                eL = useB3 caB exRInv (lLeftC rf rx ry) (l2 rf rx ry)
                                                                                                                                                                                                eEx = useB3 caB eps (lEX rf rx ry) (l2 rf rx ry)
                                                                                                                                                                                                eTA = useB3 caB rtrS (lTA rf rx ry) (useB3 caB rsymS (lSy2 rf rx ry) eEx)
                                                                                                                                                                                                eTC = useS3 caB a3 rf rx ry tb1 (lTC rf rx ry) (useB3 caB rtrS (lTB rf rx ry) ePs1) (l3 rf rx ry)
                                                                                                                                                                                                eR = useS3 caB tC rf rx ry ta1 (lRightC rf rx ry) eTA eTC
                                                                                                                                                                                             in MkDirectEpsRel
                                                                                                                                                                                                    (mapRTSat caB cr1 resL (caTrans caB (lRel1 rf rx ry) eL) (hExRInv rx exInv))
                                                                                                                                                                                                    (satS cr2 resR (caTrans caB (lRel2 rf rx ry) eR) (htrS serx tcv (hsymS erx (dropEps rx exInv)) (htrS rf2 ry es0 es12)))
                                                                                                                            )
                                                                                                                            rSv
                                                                                                                            ( \r1 r2 (MkDirectEpsRel _ es1) (MkDirectEpsRel _ es2) -> case kiComb kB sB caB of
                                                                                                                                Reveal ki Refl -> case caApply caB r1 ki of
                                                                                                                                    Reveal r12 Refl -> case caApply caB r2 ki of
                                                                                                                                        Reveal r22 Refl -> case caApply caB rsymS r12 of
                                                                                                                                            Reveal s12 Refl -> case caApply caB rtrS s12 of
                                                                                                                                                Reveal ts1 Refl -> case caApply caB ts1 r22 of
                                                                                                                                                    Reveal res Refl -> case apply2 caB rSv r1 r2 of
                                                                                                                                                        Reveal cr Refl -> case apply2 caB b1 r1 r2 of
                                                                                                                                                            Reveal b1v Refl -> case apply2 caB b2 r1 r2 of
                                                                                                                                                                Reveal b2v Refl ->
                                                                                                                                                                    let e1 = caTrans caB (lBs1 r1 r2) (useP2Of kB sB caB b1v r1 (lSndB b1v) (lb1 r1 r2))
                                                                                                                                                                        e2 = caTrans caB (lBs2 r1 r2) (useP2Of kB sB caB b2v r2 (lSndB b2v) (lb2 r1 r2))
                                                                                                                                                                        eAll = useS2 caB bs2 r1 r2 ts1 (lSv r1 r2) (useB2 caB rtrS (lT1 r1 r2) (useB2 caB rsymS (lSy1 r1 r2) e1)) e2
                                                                                                                                                                     in satS cr res eAll (htrS s12 r22 (hsymS r12 es1) es2)
                                                                                                                            )
                                                                                                                            rTot
                                                                                                                            ( \rx exInv -> case kiComb kB sB caB of
                                                                                                                                Reveal ki Refl -> case caApply caB eps rx of
                                                                                                                                    Reveal erx Refl -> case caApply caB rTot rx of
                                                                                                                                        Reveal cr Refl -> case caApply caB cr kB of
                                                                                                                                            Reveal cr1 Refl -> case caApply caB cr ki of
                                                                                                                                                Reveal cr2 Refl ->
                                                                                                                                                    MkSomeRel
                                                                                                                                                        ( MkDirectEpsRel
                                                                                                                                                            (mapRTSat caB cr1 rx (caTrans caB (lTot1 rx) (lawIB rx)) exInv)
                                                                                                                                                            (satS cr2 erx (lTot2 rx) (dropEps rx exInv))
                                                                                                                                                        )
                                                                                                                            )

-- | Counit @eps_Y : F^*(F_*(Y)) -> Y@ of the geometric morphism @F^* -| F_*@.
rtGeomCounit ::
    forall
        (a :: Type)
        (b :: Type)
        {m :: Matchability}
        {n :: Matchability}
        (appA :: a %m -> a %m -> a)
        (eqA :: a -> a -> Type)
        (appB :: b %n -> b %n -> b)
        (eqB :: b -> b -> Type)
        (gamma :: a -> b -> Type)
        (rDec :: b)
        (y :: Type)
        (eqY :: y -> y -> b -> Type).
    foreach (kA :: a) (sA :: a) (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra a appA kA sA eqA ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    ApplicativeMorphism a b appA eqA appB eqB gamma ->
    foreach (cFst :: b) (cSnd :: b) (eps :: b) ->
    DenseOps a b appA eqA kA sA appB eqB gamma rDec cFst cSnd eps ->
    RTSet b appB eqB y eqY ->
    RTMor
        b
        appB
        eqB
        (RTSing b y)
        (MapRTRel a b eqB (RTSing b y) (RTSing b y) (DirectRel a b appB gamma eps (RTSing b y) (RTSing b y) (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY)) gamma)
        y
        eqY
        ( RTComp
            b
            appB
            kB
            sB
            (RTSing b y)
            (RTSing b y)
            y
            (DirectEpsRel a b appB eqB kB sB gamma eps y eqY)
            ( RTComp
                b
                appB
                kB
                sB
                (RTSing b y)
                (RTPair (RTSing b y) RTUnit)
                y
                (RTPairRel b appB kB sB (RTSing b y) (RTSing b y) RTUnit (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY) (RTBangRel b (RTSing b y) (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY)))
                (RTEvalRel b appB eqB kB sB RTUnit y (RTTermEq b) eqY)
            )
        )
rtGeomCounit kA sA kB sB caA caB am cFst cSnd eps dOps setY =
    compRT kB sB caB (rtDirEpsMor kA sA kB sB caA caB am cFst cSnd eps dOps setY) (rtSingEval kB sB caB setY)

-- | Relation for the adjunction transpose @H^# : X -> F_*(Y)@ of @H : F^*(X) -> Y@.
type GeomTransposeRel ::
    forall (a :: Type) (b :: Type) ->
    forall {m :: Matchability} {n :: Matchability}.
    (a %m -> a %m -> a) ->
    (b %n -> b %n -> b) ->
    (b -> b -> Type) ->
    a ->
    a ->
    b ->
    b ->
    (a -> b -> Type) ->
    b ->
    forall (x :: Type) ->
    (x -> x -> a -> Type) ->
    forall (y :: Type) ->
    (y -> y -> b -> Type) ->
    (x -> y -> b -> Type) ->
    x ->
    RTSing b y ->
    a ->
    Type
data GeomTransposeRel a b appA appB eqB kA sA kB sB gamma eps x eqX y eqY relH v f ra where
    MkGeomTransposeRel ::
        forall
            (a :: Type)
            (b :: Type)
            {m :: Matchability}
            {n :: Matchability}
            (appA :: a %m -> a %m -> a)
            (appB :: b %n -> b %n -> b)
            (eqB :: b -> b -> Type)
            (kA :: a)
            (sA :: a)
            (kB :: b)
            (sB :: b)
            (gamma :: a -> b -> Type)
            (eps :: b)
            (x :: Type)
            (eqX :: x -> x -> a -> Type)
            (y :: Type)
            (eqY :: y -> y -> b -> Type)
            (relH :: x -> y -> b -> Type)
            {v :: x}
            {f :: RTSing b y}
            {ra :: a}.
        eqX v v (P1 appA kA ra) ->
        DirectRel
            a
            b
            appB
            gamma
            eps
            (RTSing b y)
            (RTSing b y)
            (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY)
            (SliceRel b x RTUnit y (RTComp b appB kB sB (RTPair x RTUnit) x y (RTFstRel b appB kB sB x RTUnit (MapRTRel a b eqB x x eqX gamma) (RTTermEq b)) relH) v)
            f
            (P2 appA kA sA ra) ->
        GeomTransposeRel a b appA appB eqB kA sA kB sB gamma eps x eqX y eqY relH v f ra

-- | Adjunction transpose @H^# : X -> F_*(Y)@ for any @H : F^*(X) -> Y@.
rtGeomTranspose ::
    forall
        (a :: Type)
        (b :: Type)
        {m :: Matchability}
        {n :: Matchability}
        (appA :: a %m -> a %m -> a)
        (eqA :: a -> a -> Type)
        (appB :: b %n -> b %n -> b)
        (eqB :: b -> b -> Type)
        (gamma :: a -> b -> Type)
        (rDec :: b)
        (x :: Type)
        (eqX :: x -> x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> b -> Type)
        (relH :: x -> y -> b -> Type).
    foreach (kA :: a) (sA :: a) (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra a appA kA sA eqA ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    ApplicativeMorphism a b appA eqA appB eqB gamma ->
    foreach (cFst :: b) (cSnd :: b) (eps :: b) ->
    DenseOps a b appA eqA kA sA appB eqB gamma rDec cFst cSnd eps ->
    RTSet a appA eqA x eqX ->
    RTMor b appB eqB x (MapRTRel a b eqB x x eqX gamma) y eqY relH ->
    RTMor
        a
        appA
        eqA
        x
        eqX
        (RTSing b y)
        (DirectRel a b appB gamma eps (RTSing b y) (RTSing b y) (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY))
        (GeomTransposeRel a b appA appB eqB kA sA kB sB gamma eps x eqX y eqY relH)
rtGeomTranspose kA sA kB sB caA caB am cFst cSnd eps dOps setX@(MkRTSet satX _ _ _ _) morH =
    let setY = rtMorCod morH
        invX = rtMorDom morH
        y1 = rtSingObj kB sB caB setY
        dirY = rtDirObj kA sA kB sB caA caB am cFst cSnd eps dOps setY
        morM = rtSingCurry kB sB caB morH
        mkSelfDirect ::
            forall {f :: RTSing b y} {ra :: a}.
            (foreach (c :: b) -> gamma ra c -> RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY f f (appB eps c)) ->
            DirectRel a b appB gamma eps (RTSing b y) (RTSing b y) (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY) f f ra
        mkSelfDirect = MkDirectRel
     in case y1 of
            MkRTSet satS _ _ _ _ ->
                case dirY of
                    MkRTSet satD rsymD hsymD rtrD htrD ->
                        case morM of
                            MkRTMor _ _ _ _ _ _ _ rRelM hRelM _ _ rTotM hTotM ->
                                case mkPairOps kA sA caA of
                                    poA@(MkPairOps icA lawIA pFstA lFstA pSndA lSndA _ _ _) ->
                                        case mkPairOps kB sB caB of
                                            poB@(MkPairOps _ _ _ _ pSndB lSndB _ _ _) ->
                                                case rtExR kA sA caA setX of
                                                    MkRTExR exRX hExRX -> case rtExR kA sA caA dirY of
                                                        MkRTExR exRD hExRD -> case rtExL sB caB invX of
                                                            MkRTExL exLInv hExLInv -> case rtExL sB caB y1 of
                                                                MkRTExL exLS hExLS ->
                                                                    case mkCompC kA sA caA exRD pSndA of
                                                                        MkCompC rSR lSR ->
                                                                            -- Totality helper: lift tTot = exLS . pSndB . rTotM
                                                                            case mkCompC kB sB caB pSndB rTotM of
                                                                                MkCompC p2Tot lP2Tot -> case mkCompC kB sB caB exLS p2Tot of
                                                                                    MkCompC tTot lTTot -> case mkDenseLift1 kA sA caA caB am cFst cSnd dOps tTot of
                                                                                        MkExists sTot (MkDenseLift1 hTotG hTotE) -> case mkFork1C kA sA caA poA icA sTot of
                                                                                            MkFork1C rTot lTot1 lTot2 ->
                                                                                                -- Extensionality helper: tRel bf bx by = pSndB (rRelM (pair_B (exLInv bx) (eps bf)) bx (eps by))
                                                                                                case mkArg31C kB sB caB of
                                                                                                    MkArg31C b31 lB31 -> case mkArg32C kB caB of
                                                                                                        MkArg32C b32 lB32 -> case mkArg33C kB sB caB of
                                                                                                            MkArg33C b33 lB33 -> case mkB3C kB sB caB exLInv b32 of
                                                                                                                MkB3C exL2 lExL2 -> case mkB3C kB sB caB eps b31 of
                                                                                                                    MkB3C ef1 lEf1 -> case mkB3C kB sB caB eps b33 of
                                                                                                                        MkB3C ey3 lEy3 -> case mkFork3C kB sB caB poB exL2 ef1 of
                                                                                                                            MkFork3C argF lArg1 lArg2 -> case mkB3C kB sB caB rRelM argF of
                                                                                                                                MkB3C rmA lRmA -> case mkS3C kB sB caB rmA b32 of
                                                                                                                                    MkS3C rmB lRmB -> case mkS3C kB sB caB rmB ey3 of
                                                                                                                                        MkS3C rmC lRmC -> case mkB3C kB sB caB pSndB rmC of
                                                                                                                                            MkB3C tRel lTRel -> case mkDenseLift3 kA sA kB sB caA caB am cFst cSnd dOps tRel of
                                                                                                                                                MkExists sRel3 (MkDenseLift3 hRelG1 hRelG2 hRelG3 hRelE) ->
                                                                                                                                                    case mkArg31C kA sA caA of
                                                                                                                                                        MkArg31C a1 l1 -> case mkArg32C kA caA of
                                                                                                                                                            MkArg32C a2 l2 -> case mkArg33C kA sA caA of
                                                                                                                                                                MkArg33C a3 l3 -> case mkB3C kA sA caA exRX a2 of
                                                                                                                                                                    MkB3C leftC lLeftC -> case mkB3C kA sA caA pSndA a1 of
                                                                                                                                                                        MkB3C ps1 lPs1 -> case mkB3C kA sA caA sRel3 ps1 of
                                                                                                                                                                            MkB3C srA lSrA -> case mkS3C kA sA caA srA a2 of
                                                                                                                                                                                MkS3C srB lSrB -> case mkS3C kA sA caA srB a3 of
                                                                                                                                                                                    MkS3C rightC lRightC -> case mkFork3C kA sA caA poA leftC rightC of
                                                                                                                                                                                        MkFork3C rRel lRel1 lRel2 ->
                                                                                                                                                                                            case mkArg21C kA caA of
                                                                                                                                                                                                MkArg21C c1 lc1 -> case mkArg22C kA sA caA of
                                                                                                                                                                                                    MkArg22C c2 lc2 -> case mkB2C kA sA caA pSndA c1 of
                                                                                                                                                                                                        MkB2C cs1 lCs1 -> case mkB2C kA sA caA pSndA c2 of
                                                                                                                                                                                                            MkB2C cs2 lCs2 -> case mkB2C kA sA caA rsymD cs1 of
                                                                                                                                                                                                                MkB2C sy1 lSy1 -> case mkB2C kA sA caA rtrD sy1 of
                                                                                                                                                                                                                    MkB2C t1 lT1 -> case mkS2C kA sA caA t1 cs2 of
                                                                                                                                                                                                                        MkS2C rSv lSv ->
                                                                                                                                                                                                                            MkRTMor
                                                                                                                                                                                                                                setX
                                                                                                                                                                                                                                dirY
                                                                                                                                                                                                                                ( \r1 r2 e12 (MkGeomTransposeRel ex d) -> case kiComb kA sA caA of
                                                                                                                                                                                                                                    Reveal kiA Refl -> case caApply caA r1 kA of
                                                                                                                                                                                                                                        Reveal r11 Refl -> case caApply caA r2 kA of
                                                                                                                                                                                                                                            Reveal r21 Refl -> case caApply caA r1 kiA of
                                                                                                                                                                                                                                                Reveal r12 Refl -> case caApply caA r2 kiA of
                                                                                                                                                                                                                                                    Reveal r22 Refl ->
                                                                                                                                                                                                                                                        MkGeomTransposeRel
                                                                                                                                                                                                                                                            (satX r11 r21 (p1Eq kA caA r1 r2 e12) ex)
                                                                                                                                                                                                                                                            (satD r12 r22 (p2Eq kA sA caA r1 r2 e12) d)
                                                                                                                                                                                                                                )
                                                                                                                                                                                                                                pFstA
                                                                                                                                                                                                                                ( \r (MkGeomTransposeRel ex _) -> case caApply caA r kA of
                                                                                                                                                                                                                                    Reveal r1 Refl -> case caApply caA pFstA r of
                                                                                                                                                                                                                                        Reveal cr Refl -> satX cr r1 (lFstA r) ex
                                                                                                                                                                                                                                )
                                                                                                                                                                                                                                rSR
                                                                                                                                                                                                                                ( \r (MkGeomTransposeRel _ d) -> case kiComb kA sA caA of
                                                                                                                                                                                                                                    Reveal kiA Refl -> case caApply caA r kiA of
                                                                                                                                                                                                                                        Reveal r2 Refl -> case caApply caA exRD r2 of
                                                                                                                                                                                                                                            Reveal res Refl -> case caApply caA rSR r of
                                                                                                                                                                                                                                                Reveal cr Refl -> satD cr res (useComp caA exRD (lSR r) (lSndA r)) (hExRD r2 d)
                                                                                                                                                                                                                                )
                                                                                                                                                                                                                                rRel
                                                                                                                                                                                                                                ( \rf rx ry (MkGeomTransposeRel _ (MkDirectRel hF)) ex (MkDirectRel hY) ->
                                                                                                                                                                                                                                    case kiComb kA sA caA of
                                                                                                                                                                                                                                        Reveal kiA Refl -> case caApply caA rf kiA of
                                                                                                                                                                                                                                            Reveal rf2 Refl -> case caApply caA exRX rx of
                                                                                                                                                                                                                                                Reveal resL Refl -> case caApply caA sRel3 rf2 of
                                                                                                                                                                                                                                                    Reveal sr1 Refl -> case caApply caA sr1 rx of
                                                                                                                                                                                                                                                        Reveal sr12 Refl -> case caApply caA sr12 ry of
                                                                                                                                                                                                                                                            Reveal resR Refl -> case apply2 caA rRel rf rx of
                                                                                                                                                                                                                                                                Reveal r12 Refl -> case caApply caA r12 ry of
                                                                                                                                                                                                                                                                    Reveal cr Refl -> case caApply caA cr kA of
                                                                                                                                                                                                                                                                        Reveal cr1 Refl -> case caApply caA cr kiA of
                                                                                                                                                                                                                                                                            Reveal cr2 Refl -> case apply2 caA a1 rf rx of
                                                                                                                                                                                                                                                                                Reveal a12 Refl -> case caApply caA a12 ry of
                                                                                                                                                                                                                                                                                    Reveal a1v Refl ->
                                                                                                                                                                                                                                                                                        let ePs1 = caTrans caA (lPs1 rf rx ry) (useP2Of kA sA caA a1v rf (lSndA a1v) (l1 rf rx ry))
                                                                                                                                                                                                                                                                                            eL = useB3 caA exRX (lLeftC rf rx ry) (l2 rf rx ry)
                                                                                                                                                                                                                                                                                            eR = useS3 caA a3 rf rx ry sr12 (lRightC rf rx ry) (useS3 caA a2 rf rx ry sr1 (lSrB rf rx ry) (useB3 caA sRel3 (lSrA rf rx ry) ePs1) (l2 rf rx ry)) (l3 rf rx ry)
                                                                                                                                                                                                                                                                                            dRes =
                                                                                                                                                                                                                                                                                                MkDirectRel
                                                                                                                                                                                                                                                                                                    ( \c gC -> case kiComb kB sB caB of
                                                                                                                                                                                                                                                                                                        Reveal kiB Refl -> case caApply caB cSnd c of
                                                                                                                                                                                                                                                                                                            Reveal p2 Refl -> case caApply caB cFst p2 of
                                                                                                                                                                                                                                                                                                                Reveal bf Refl -> case caApply caB cSnd p2 of
                                                                                                                                                                                                                                                                                                                    Reveal p22 Refl -> case caApply caB cFst p22 of
                                                                                                                                                                                                                                                                                                                        Reveal bx Refl -> case caApply caB cSnd p22 of
                                                                                                                                                                                                                                                                                                                            Reveal by Refl -> case caApply caB exLInv bx of
                                                                                                                                                                                                                                                                                                                                Reveal exl Refl -> case caApply caB eps bf of
                                                                                                                                                                                                                                                                                                                                    Reveal ebf Refl -> case caApply caB eps by of
                                                                                                                                                                                                                                                                                                                                        Reveal eby Refl -> case apply2 caB argF bf bx of
                                                                                                                                                                                                                                                                                                                                            Reveal af12 Refl -> case caApply caB af12 by of
                                                                                                                                                                                                                                                                                                                                                Reveal afv Refl -> case caApply caB afv kB of
                                                                                                                                                                                                                                                                                                                                                    Reveal af1 Refl -> case caApply caB afv kiB of
                                                                                                                                                                                                                                                                                                                                                        Reveal af2 Refl -> case caApply caB rRelM afv of
                                                                                                                                                                                                                                                                                                                                                            Reveal rm1 Refl -> case caApply caB rm1 bx of
                                                                                                                                                                                                                                                                                                                                                                Reveal rm2 Refl -> case caApply caB rm2 eby of
                                                                                                                                                                                                                                                                                                                                                                    Reveal rmv Refl -> case caApply caB rmv kiB of
                                                                                                                                                                                                                                                                                                                                                                        Reveal rmv2 Refl -> case caApply caB eps c of
                                                                                                                                                                                                                                                                                                                                                                            Reveal ec Refl ->
                                                                                                                                                                                                                                                                                                                                                                                let gBf = hRelG1 rf2 rx ry c gC
                                                                                                                                                                                                                                                                                                                                                                                    gBx = hRelG2 rf2 rx ry c gC
                                                                                                                                                                                                                                                                                                                                                                                    gBy = hRelG3 rf2 rx ry c gC
                                                                                                                                                                                                                                                                                                                                                                                    exB = MkMapRTRel rx bx ex gBx (caRefl caB bx)
                                                                                                                                                                                                                                                                                                                                                                                    eExL = useB3 caB exLInv (lExL2 bf bx by) (lB32 bf bx by)
                                                                                                                                                                                                                                                                                                                                                                                    eEf = useB3 caB eps (lEf1 bf bx by) (lB31 bf bx by)
                                                                                                                                                                                                                                                                                                                                                                                    eEy = useB3 caB eps (lEy3 bf bx by) (lB33 bf bx by)
                                                                                                                                                                                                                                                                                                                                                                                    mWit = MkRTCurryRel (mapRTSat caB af1 exl (caTrans caB (lArg1 bf bx by) eExL) (hExLInv bx exB)) (satS af2 ebf (caTrans caB (lArg2 bf bx by) eEf) (hF bf gBf))
                                                                                                                                                                                                                                                                                                                                                                                    eRmC = useS3 caB ey3 bf bx by rm2 (lRmC bf bx by) (useS3 caB b32 bf bx by rm1 (lRmB bf bx by) (lRmA bf bx by) (lB32 bf bx by)) eEy
                                                                                                                                                                                                                                                                                                                                                                                    eT = caTrans caB (useB3 caB pSndB (lTRel bf bx by) eRmC) (lSndB rmv)
                                                                                                                                                                                                                                                                                                                                                                                    eAll = caTrans caB (hRelE rf2 rx ry c gC) eT
                                                                                                                                                                                                                                                                                                                                                                                 in case hRelM afv bx eby mWit exB (hY by gBy) of
                                                                                                                                                                                                                                                                                                                                                                                        MkRTCurryRel _ eqRes -> satS ec rmv2 eAll eqRes
                                                                                                                                                                                                                                                                                                    )
                                                                                                                                                                                                                                                                                         in MkGeomTransposeRel
                                                                                                                                                                                                                                                                                                (satX cr1 resL (caTrans caA (lRel1 rf rx ry) eL) (hExRX rx ex))
                                                                                                                                                                                                                                                                                                (satD cr2 resR (caTrans caA (lRel2 rf rx ry) eR) dRes)
                                                                                                                                                                                                                                )
                                                                                                                                                                                                                                rSv
                                                                                                                                                                                                                                ( \r1 r2 (MkGeomTransposeRel _ d1) (MkGeomTransposeRel _ d2) -> case kiComb kA sA caA of
                                                                                                                                                                                                                                    Reveal kiA Refl -> case caApply caA r1 kiA of
                                                                                                                                                                                                                                        Reveal r12 Refl -> case caApply caA r2 kiA of
                                                                                                                                                                                                                                            Reveal r22 Refl -> case caApply caA rsymD r12 of
                                                                                                                                                                                                                                                Reveal s12 Refl -> case caApply caA rtrD s12 of
                                                                                                                                                                                                                                                    Reveal ts1 Refl -> case caApply caA ts1 r22 of
                                                                                                                                                                                                                                                        Reveal res Refl -> case apply2 caA rSv r1 r2 of
                                                                                                                                                                                                                                                            Reveal cr Refl -> case apply2 caA c1 r1 r2 of
                                                                                                                                                                                                                                                                Reveal c1v Refl -> case apply2 caA c2 r1 r2 of
                                                                                                                                                                                                                                                                    Reveal c2v Refl ->
                                                                                                                                                                                                                                                                        let e1 = caTrans caA (lCs1 r1 r2) (useP2Of kA sA caA c1v r1 (lSndA c1v) (lc1 r1 r2))
                                                                                                                                                                                                                                                                            e2 = caTrans caA (lCs2 r1 r2) (useP2Of kA sA caA c2v r2 (lSndA c2v) (lc2 r1 r2))
                                                                                                                                                                                                                                                                            eAll = useS2 caA cs2 r1 r2 ts1 (lSv r1 r2) (useB2 caA rtrD (lT1 r1 r2) (useB2 caA rsymD (lSy1 r1 r2) e1)) e2
                                                                                                                                                                                                                                                                         in satD cr res eAll (htrD s12 r22 (hsymD r12 d1) d2)
                                                                                                                                                                                                                                )
                                                                                                                                                                                                                                rTot
                                                                                                                                                                                                                                ( \rx ex -> case kiComb kA sA caA of
                                                                                                                                                                                                                                    Reveal kiA Refl -> case caApply caA sTot rx of
                                                                                                                                                                                                                                        Reveal stx Refl -> case caApply caA rTot rx of
                                                                                                                                                                                                                                            Reveal cr Refl -> case caApply caA cr kA of
                                                                                                                                                                                                                                                Reveal cr1 Refl -> case caApply caA cr kiA of
                                                                                                                                                                                                                                                    Reveal cr2 Refl ->
                                                                                                                                                                                                                                                        MkSomeRel
                                                                                                                                                                                                                                                            ( MkGeomTransposeRel
                                                                                                                                                                                                                                                                (satX cr1 rx (caTrans caA (lTot1 rx) (lawIA rx)) ex)
                                                                                                                                                                                                                                                                ( satD
                                                                                                                                                                                                                                                                    cr2
                                                                                                                                                                                                                                                                    stx
                                                                                                                                                                                                                                                                    (lTot2 rx)
                                                                                                                                                                                                                                                                    ( mkSelfDirect
                                                                                                                                                                                                                                                                        ( \c gC -> case kiComb kB sB caB of
                                                                                                                                                                                                                                                                            Reveal kiB Refl -> case caApply caB cSnd c of
                                                                                                                                                                                                                                                                                Reveal bx Refl ->
                                                                                                                                                                                                                                                                                    let gBx = hTotG rx c gC
                                                                                                                                                                                                                                                                                        exB = MkMapRTRel rx bx ex gBx (caRefl caB bx)
                                                                                                                                                                                                                                                                                     in case hTotM bx exB of
                                                                                                                                                                                                                                                                                            MkSomeRel (MkRTCurryRel _ eqSF) -> case caApply caB rTotM bx of
                                                                                                                                                                                                                                                                                                Reveal rtm Refl -> case caApply caB rtm kiB of
                                                                                                                                                                                                                                                                                                    Reveal rtm2 Refl -> case caApply caB exLS rtm2 of
                                                                                                                                                                                                                                                                                                        Reveal resS Refl -> case caApply caB eps c of
                                                                                                                                                                                                                                                                                                            Reveal ec Refl ->
                                                                                                                                                                                                                                                                                                                let eP2 = caTrans caB (lP2Tot bx) (lSndB rtm)
                                                                                                                                                                                                                                                                                                                    eT = useComp caB exLS (lTTot bx) eP2
                                                                                                                                                                                                                                                                                                                    eAll = caTrans caB (hTotE rx c gC) eT
                                                                                                                                                                                                                                                                                                                 in satS ec resS eAll (hExLS rtm2 eqSF)
                                                                                                                                                                                                                                                                        )
                                                                                                                                                                                                                                                                    )
                                                                                                                                                                                                                                                                )
                                                                                                                                                                                                                                                            )
                                                                                                                                                                                                                                )

-- | Adjunction beta law: @F^*(H^#) ; eps_Y = H@.
rtGeomAdjBeta ::
    forall
        (a :: Type)
        (b :: Type)
        {m :: Matchability}
        {n :: Matchability}
        (appA :: a %m -> a %m -> a)
        (eqA :: a -> a -> Type)
        (appB :: b %n -> b %n -> b)
        (eqB :: b -> b -> Type)
        (gamma :: a -> b -> Type)
        (rDec :: b)
        (x :: Type)
        (eqX :: x -> x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> b -> Type)
        (relH :: x -> y -> b -> Type).
    foreach (kA :: a) (sA :: a) (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra a appA kA sA eqA ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    ApplicativeMorphism a b appA eqA appB eqB gamma ->
    foreach (cFst :: b) (cSnd :: b) (eps :: b) ->
    DenseOps a b appA eqA kA sA appB eqB gamma rDec cFst cSnd eps ->
    RTSet a appA eqA x eqX ->
    RTMor b appB eqB x (MapRTRel a b eqB x x eqX gamma) y eqY relH ->
    RTMorEq
        b
        appB
        x
        y
        ( RTComp
            b
            appB
            kB
            sB
            x
            (RTSing b y)
            y
            (MapRTRel a b eqB x (RTSing b y) (GeomTransposeRel a b appA appB eqB kA sA kB sB gamma eps x eqX y eqY relH) gamma)
            ( RTComp
                b
                appB
                kB
                sB
                (RTSing b y)
                (RTSing b y)
                y
                (DirectEpsRel a b appB eqB kB sB gamma eps y eqY)
                ( RTComp
                    b
                    appB
                    kB
                    sB
                    (RTSing b y)
                    (RTPair (RTSing b y) RTUnit)
                    y
                    (RTPairRel b appB kB sB (RTSing b y) (RTSing b y) RTUnit (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY) (RTBangRel b (RTSing b y) (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY)))
                    (RTEvalRel b appB eqB kB sB RTUnit y (RTTermEq b) eqY)
                )
            )
        )
        relH
rtGeomAdjBeta kA sA kB sB caA caB am cFst cSnd eps dOps@(MkDenseOps _ _ hCFst hCSnd _) setX morH =
    let setY = rtMorCod morH
        y1 = rtSingObj kB sB caB setY
        trH = rtGeomTranspose kA sA kB sB caA caB am cFst cSnd eps dOps setX morH
        invTrH = rtMapMor kB sB caA caB am trH
        epsM = rtDirEpsMor kA sA kB sB caA caB am cFst cSnd eps dOps setY
        sEv = rtSingEval kB sB caB setY
        morM = rtSingCurry kB sB caB morH
        -- Step 1: F^*(H^#) ; rtDirEpsMor Y = morM
        eqEps ::
            RTMorEq
                b
                appB
                x
                (RTSing b y)
                (RTComp b appB kB sB x (RTSing b y) (RTSing b y) (MapRTRel a b eqB x (RTSing b y) (GeomTransposeRel a b appA appB eqB kA sA kB sB gamma eps x eqX y eqY relH) gamma) (DirectEpsRel a b appB eqB kB sB gamma eps y eqY))
                (RTCurryRel b appB eqB kB sB x RTUnit y (MapRTRel a b eqB x x eqX gamma) (RTTermEq b) eqY (RTComp b appB kB sB (RTPair x RTUnit) x y (RTFstRel b appB kB sB x RTUnit (MapRTRel a b eqB x x eqX gamma) (RTTermEq b)) relH))
        eqEps = case y1 of
            MkRTSet satS _ _ rtrS htrS ->
                case mkPairOps kB sB caB of
                    poB@(MkPairOps _ _ pFstB lFstB pSndB lSndB _ _ _) ->
                        case mkCompC kB sB caB cFst pFstB of
                            MkCompC leftC lLeftC -> case mkCompC kB sB caB cSnd pFstB of
                                MkCompC c2 lC2 -> case mkCompC kB sB caB eps c2 of
                                    MkCompC e1 lE1 -> case mkCompC kB sB caB pSndB pSndB of
                                        MkCompC e2 lE2 -> case mkCompC kB sB caB rtrS e1 of
                                            MkCompC tA lTA -> case mkS1C sB caB tA e2 of
                                                MkS1C rightC lRightC -> case mkFork1C kB sB caB poB leftC rightC of
                                                    MkFork1C eLR lEL1 lEL2 ->
                                                        rtMorEqFromLeft
                                                            kB
                                                            sB
                                                            caB
                                                            (compRT kB sB caB invTrH epsM)
                                                            morM
                                                            eLR
                                                            ( \r (MkRTComp (MkMapRTRel ra rb0 (MkGeomTransposeRel ex (MkDirectRel hDir)) grb0 eq0) (MkDirectEpsRel _ es2)) ->
                                                                case kiComb kB sB caB of
                                                                    Reveal kiB Refl -> case caApply caB r kB of
                                                                        Reveal r1 Refl -> case caApply caB r kiB of
                                                                            Reveal r2 Refl -> case caApply caB r2 kiB of
                                                                                Reveal r22 Refl ->
                                                                                    let gr1 = mapRTToGamma caB am ra rb0 r1 grb0 eq0
                                                                                     in case caApply caA ra kA of
                                                                                            Reveal ra1 Refl -> case caApply caB cFst r1 of
                                                                                                Reveal b1 Refl -> case caApply caB cSnd r1 of
                                                                                                    Reveal b2 Refl -> case caApply caB eps b2 of
                                                                                                        Reveal eb2 Refl -> case caApply caB rtrS eb2 of
                                                                                                            Reveal ta1 Refl -> case caApply caB ta1 r22 of
                                                                                                                Reveal resS Refl -> case caApply caB eLR r of
                                                                                                                    Reveal cr Refl -> case caApply caB cr kiB of
                                                                                                                        Reveal cr2 Refl ->
                                                                                                                            let eLeft = useComp caB cFst (lLeftC r) (lFstB r)
                                                                                                                                eE1 = useComp caB eps (lE1 r) (useComp caB cSnd (lC2 r) (lFstB r))
                                                                                                                                eE2 = caTrans caB (useComp caB pSndB (lE2 r) (lSndB r)) (lSndB r2)
                                                                                                                                eRight = useS1 caB e2 r ta1 (lRightC r) (useComp caB rtrS (lTA r) eE1) eE2
                                                                                                                             in MkRTCurryRel
                                                                                                                                    (MkMapRTRel ra1 b1 ex (hCFst ra r1 gr1) (caTrans caB (lEL1 r) eLeft))
                                                                                                                                    (satS cr2 resS (caTrans caB (lEL2 r) eRight) (htrS eb2 r22 (hDir b2 (hCSnd ra r1 gr1)) es2))
                                                            )
     in rtMorEqTrans
            kB
            sB
            caB
            (compRT kB sB caB invTrH (compRT kB sB caB epsM sEv))
            morH
            (rtMorEqSym (rtAssoc kB sB caB invTrH epsM sEv))
            ( rtMorEqTrans
                kB
                sB
                caB
                (compRT kB sB caB (compRT kB sB caB invTrH epsM) sEv)
                morH
                (rtCompCong kB sB caB (compRT kB sB caB invTrH epsM) morM sEv sEv eqEps (rtMorEqRefl kB sB caB sEv))
                (rtSingBeta kB sB caB morH)
            )

-- | Adjunction eta law: @(F^*(K) ; eps_Y)^# = K@.
rtGeomAdjEta ::
    forall
        (a :: Type)
        (b :: Type)
        {m :: Matchability}
        {n :: Matchability}
        (appA :: a %m -> a %m -> a)
        (eqA :: a -> a -> Type)
        (appB :: b %n -> b %n -> b)
        (eqB :: b -> b -> Type)
        (gamma :: a -> b -> Type)
        (rDec :: b)
        (x :: Type)
        (eqX :: x -> x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> b -> Type)
        (relK :: x -> RTSing b y -> a -> Type).
    foreach (kA :: a) (sA :: a) (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra a appA kA sA eqA ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    ApplicativeMorphism a b appA eqA appB eqB gamma ->
    foreach (cFst :: b) (cSnd :: b) (eps :: b) ->
    DenseOps a b appA eqA kA sA appB eqB gamma rDec cFst cSnd eps ->
    RTSet b appB eqB y eqY ->
    RTMor a appA eqA x eqX (RTSing b y) (DirectRel a b appB gamma eps (RTSing b y) (RTSing b y) (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY)) relK ->
    RTMorEq
        a
        appA
        x
        (RTSing b y)
        ( GeomTransposeRel
            a
            b
            appA
            appB
            eqB
            kA
            sA
            kB
            sB
            gamma
            eps
            x
            eqX
            y
            eqY
            ( RTComp
                b
                appB
                kB
                sB
                x
                (RTSing b y)
                y
                (MapRTRel a b eqB x (RTSing b y) relK gamma)
                ( RTComp
                    b
                    appB
                    kB
                    sB
                    (RTSing b y)
                    (RTSing b y)
                    y
                    (DirectEpsRel a b appB eqB kB sB gamma eps y eqY)
                    ( RTComp
                        b
                        appB
                        kB
                        sB
                        (RTSing b y)
                        (RTPair (RTSing b y) RTUnit)
                        y
                        (RTPairRel b appB kB sB (RTSing b y) (RTSing b y) RTUnit (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY) (RTBangRel b (RTSing b y) (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY)))
                        (RTEvalRel b appB eqB kB sB RTUnit y (RTTermEq b) eqY)
                    )
                )
            )
        )
        relK
rtGeomAdjEta kA sA kB sB caA caB am cFst cSnd eps dOps setY morK@(MkRTMor setX@(MkRTSet satX _ _ _ _) dirY _ rSLK hSLK _ _ _ _ _ _ _ _) =
    let invK = rtMapMor kB sB caA caB am morK
        epsM = rtDirEpsMor kA sA kB sB caA caB am cFst cSnd eps dOps setY
        sEv = rtSingEval kB sB caB setY
        counit = compRT kB sB caB epsM sEv
        morH = compRT kB sB caB invK counit
        morK1 = compRT kB sB caB invK epsM
        morH2 = compRT kB sB caB morK1 sEv
        y1 = rtSingObj kB sB caB setY
        trH = rtGeomTranspose kA sA kB sB caA caB am cFst cSnd eps dOps setX morH
        -- Show K1 = singCurry morH via rtSingEta + rtSingCurryCong
        eqK1ToCur =
            rtMorEqTrans
                kB
                sB
                caB
                morK1
                (rtSingCurry kB sB caB morH)
                (rtSingEta kB sB caB setY morK1)
                (rtSingCurryCong kB sB caB morH2 morH (rtAssoc kB sB caB invK epsM sEv))
     in case dirY of
            MkRTSet satD _ _ _ _ ->
                case y1 of
                    MkRTSet satS _ _ _ _ ->
                        case invK of
                            MkRTMor _ _ _ _ _ rSRInv hSRInv _ _ _ _ _ _ ->
                                case eqK1ToCur of
                                    MkRTMorEq eCur hCur _ _ ->
                                        case mkPairOps kA sA caA of
                                            poA ->
                                                case mkPairOps kB sB caB of
                                                    poB@(MkPairOps icB lawIB _ _ pSndB lSndB _ _ _) ->
                                                        -- Build tB rb = pSndB (eCur (pair_B rb (pair_B (rSRInv rb) (eps (rSRInv rb)))))
                                                        case mkCompC kB sB caB eps rSRInv of
                                                            MkCompC epsSR lEpsSR -> case mkFork1C kB sB caB poB rSRInv epsSR of
                                                                MkFork1C epsArg lEA1 lEA2 -> case mkFork1C kB sB caB poB icB epsArg of
                                                                    MkFork1C k1Arg lK1 lK2 -> case mkCompC kB sB caB eCur k1Arg of
                                                                        MkCompC curV lCurV -> case mkCompC kB sB caB pSndB curV of
                                                                            MkCompC tB lTB -> case mkDenseLift1 kA sA caA caB am cFst cSnd dOps tB of
                                                                                MkExists sB' (MkDenseLift1 hBG hBE) -> case mkFork1C kA sA caA poA rSLK sB' of
                                                                                    MkFork1C eLR lEL1 lEL2 ->
                                                                                        rtMorEqSym
                                                                                            ( rtMorEqFromLeft
                                                                                                kA
                                                                                                sA
                                                                                                caA
                                                                                                morK
                                                                                                trH
                                                                                                eLR
                                                                                                ( \ra hk -> case kiComb kA sA caA of
                                                                                                    Reveal kiA Refl -> case caApply caA rSLK ra of
                                                                                                        Reveal slv Refl -> case caApply caA sB' ra of
                                                                                                            Reveal sbr Refl -> case caApply caA eLR ra of
                                                                                                                Reveal cr Refl -> case caApply caA cr kA of
                                                                                                                    Reveal cr1 Refl -> case caApply caA cr kiA of
                                                                                                                        Reveal cr2 Refl ->
                                                                                                                            let dRes =
                                                                                                                                    MkDirectRel
                                                                                                                                        ( \c gC -> case kiComb kB sB caB of
                                                                                                                                            Reveal kiB Refl -> case caApply caB cSnd c of
                                                                                                                                                Reveal rb Refl ->
                                                                                                                                                    let grb = hBG ra c gC
                                                                                                                                                        hkB = MkMapRTRel ra rb hk grb (caRefl caB rb)
                                                                                                                                                     in case hSRInv rb hkB of
                                                                                                                                                            invD@(MkMapRTRel raD rbD0 (MkDirectRel hDirD) grD0 eqD0) ->
                                                                                                                                                                case caApply caB rSRInv rb of
                                                                                                                                                                    Reveal srB Refl ->
                                                                                                                                                                        let gSr = mapRTToGamma caB am raD rbD0 srB grD0 eqD0
                                                                                                                                                                         in case caApply caB eps srB of
                                                                                                                                                                                Reveal esrB Refl -> case caApply caB epsArg rb of
                                                                                                                                                                                    Reveal eav Refl -> case caApply caB k1Arg rb of
                                                                                                                                                                                        Reveal k1v Refl -> case caApply caB k1v kB of
                                                                                                                                                                                            Reveal k11 Refl -> case caApply caB k1v kiB of
                                                                                                                                                                                                Reveal k12 Refl -> case caApply caB k12 kB of
                                                                                                                                                                                                    Reveal k121 Refl -> case caApply caB k12 kiB of
                                                                                                                                                                                                        Reveal k122 Refl -> case caApply caB eCur k1v of
                                                                                                                                                                                                            Reveal cv Refl -> case caApply caB cv kiB of
                                                                                                                                                                                                                Reveal cv2 Refl -> case caApply caB eps c of
                                                                                                                                                                                                                    Reveal ec Refl ->
                                                                                                                                                                                                                        let eK2 = lK2 rb
                                                                                                                                                                                                                            eK121 = caTrans caB (p1Eq kB caB k12 eav eK2) (lEA1 rb)
                                                                                                                                                                                                                            eK122 = caTrans caB (p2Eq kB sB caB k12 eav eK2) (caTrans caB (lEA2 rb) (lEpsSR rb))
                                                                                                                                                                                                                            k1Wit =
                                                                                                                                                                                                                                MkRTComp
                                                                                                                                                                                                                                    (mapRTSat caB k11 rb (caTrans caB (lK1 rb) (lawIB rb)) hkB)
                                                                                                                                                                                                                                    ( MkDirectEpsRel
                                                                                                                                                                                                                                        (mapRTSat caB k121 srB eK121 invD)
                                                                                                                                                                                                                                        (satS k122 esrB eK122 (hDirD srB gSr))
                                                                                                                                                                                                                                    )
                                                                                                                                                                                                                            eT = caTrans caB (useComp caB pSndB (lTB rb) (lCurV rb)) (lSndB cv)
                                                                                                                                                                                                                            eAll = caTrans caB (hBE ra c gC) eT
                                                                                                                                                                                                                         in case hCur k1v k1Wit of
                                                                                                                                                                                                                                MkRTCurryRel _ eqRes -> satS ec cv2 eAll eqRes
                                                                                                                                        )
                                                                                                                             in MkGeomTransposeRel
                                                                                                                                    (satX cr1 slv (lEL1 ra) (hSLK ra hk))
                                                                                                                                    (satD cr2 sbr (lEL2 ra) dRes)
                                                                                                )
                                                                                            )

-- | Congruence of adjunction transpose: @H1 = H2 -> H1^# = H2^#@.
rtGeomTransposeCong ::
    forall
        (a :: Type)
        (b :: Type)
        {m :: Matchability}
        {n :: Matchability}
        (appA :: a %m -> a %m -> a)
        (eqA :: a -> a -> Type)
        (appB :: b %n -> b %n -> b)
        (eqB :: b -> b -> Type)
        (gamma :: a -> b -> Type)
        (rDec :: b)
        (x :: Type)
        (eqX :: x -> x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> b -> Type)
        (relH1 :: x -> y -> b -> Type)
        (relH2 :: x -> y -> b -> Type).
    foreach (kA :: a) (sA :: a) (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra a appA kA sA eqA ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    ApplicativeMorphism a b appA eqA appB eqB gamma ->
    foreach (cFst :: b) (cSnd :: b) (eps :: b) ->
    DenseOps a b appA eqA kA sA appB eqB gamma rDec cFst cSnd eps ->
    RTSet a appA eqA x eqX ->
    RTMor b appB eqB x (MapRTRel a b eqB x x eqX gamma) y eqY relH1 ->
    RTMor b appB eqB x (MapRTRel a b eqB x x eqX gamma) y eqY relH2 ->
    RTMorEq b appB x y relH1 relH2 ->
    RTMorEq
        a
        appA
        x
        (RTSing b y)
        (GeomTransposeRel a b appA appB eqB kA sA kB sB gamma eps x eqX y eqY relH1)
        (GeomTransposeRel a b appA appB eqB kA sA kB sB gamma eps x eqX y eqY relH2)
rtGeomTransposeCong kA sA kB sB caA caB am cFst cSnd eps dOps setX morH1 morH2 eqH =
    let setY = rtMorCod morH1
        tr1 = rtGeomTranspose kA sA kB sB caA caB am cFst cSnd eps dOps setX morH1
        tr2 = rtGeomTranspose kA sA kB sB caA caB am cFst cSnd eps dOps setX morH2
        y1 = rtSingObj kB sB caB setY
        dirY = rtDirObj kA sA kB sB caA caB am cFst cSnd eps dOps setY
        eqCur = rtSingCurryCong kB sB caB morH1 morH2 eqH
     in case dirY of
            MkRTSet satD _ _ _ _ ->
                case y1 of
                    MkRTSet satS _ _ _ _ ->
                        case eqCur of
                            MkRTMorEq eCur hCur _ _ ->
                                case mkPairOps kA sA caA of
                                    poA@(MkPairOps _ _ pFstA lFstA pSndA lSndA _ _ _) ->
                                        case mkPairOps kB sB caB of
                                            MkPairOps _ _ _ _ pSndB lSndB ppB p1LB p2LB ->
                                                -- Build t2 rb1 rb2 = pSndB (eCur (pair_B rb1 (eps rb2)))
                                                -- Lift to s2 :: a taking (P1 ra, P2 ra)
                                                case mkArg21C kB caB of
                                                    MkArg21C b1 lb1 -> case mkArg22C kB sB caB of
                                                        MkArg22C b2 lb2 -> case mkB2C kB sB caB eps b2 of
                                                            MkB2C e2 lE2 ->
                                                                case mkB2C kB sB caB ppB b1 of
                                                                    MkB2C pb1 lPb1 -> case mkS2C kB sB caB pb1 e2 of
                                                                        MkS2C arg2 lArg2 -> case mkB2C kB sB caB eCur arg2 of
                                                                            MkB2C cv2C lCv2 -> case mkB2C kB sB caB pSndB cv2C of
                                                                                MkB2C t2 lT2 -> case mkDenseLift2 kA sA kB sB caA caB am cFst cSnd dOps t2 of
                                                                                    MkExists s2 (MkDenseLift2 h2G1 h2G2 h2E) ->
                                                                                        case mkCompC kA sA caA s2 pFstA of
                                                                                            MkCompC s2A lS2A -> case mkS1C sA caA s2A pSndA of
                                                                                                MkS1C rightC lRightC -> case mkFork1C kA sA caA poA pFstA rightC of
                                                                                                    MkFork1C eLR lEL1 lEL2 ->
                                                                                                        rtMorEqFromLeft
                                                                                                            kA
                                                                                                            sA
                                                                                                            caA
                                                                                                            tr1
                                                                                                            tr2
                                                                                                            eLR
                                                                                                            ( \ra (MkGeomTransposeRel ex (MkDirectRel hDir1)) -> case kiComb kA sA caA of
                                                                                                                Reveal kiA Refl -> case caApply caA ra kA of
                                                                                                                    Reveal ra1 Refl -> case caApply caA ra kiA of
                                                                                                                        Reveal ra2 Refl -> case apply2 caA s2 ra1 ra2 of
                                                                                                                            Reveal s2v Refl -> case caApply caA eLR ra of
                                                                                                                                Reveal cr Refl -> case caApply caA cr kA of
                                                                                                                                    Reveal cr1 Refl -> case caApply caA cr kiA of
                                                                                                                                        Reveal cr2 Refl -> case caApply caA s2 ra1 of
                                                                                                                                            Reveal s21 Refl ->
                                                                                                                                                let eR = useS1 caA pSndA ra s21 (lRightC ra) (useComp caA s2 (lS2A ra) (lFstA ra)) (lSndA ra)
                                                                                                                                                    dRes =
                                                                                                                                                        MkDirectRel
                                                                                                                                                            ( \c gC -> case kiComb kB sB caB of
                                                                                                                                                                Reveal kiB Refl -> case caApply caB cSnd c of
                                                                                                                                                                    Reveal p2 Refl -> case caApply caB cFst p2 of
                                                                                                                                                                        Reveal b1v Refl -> case caApply caB cSnd p2 of
                                                                                                                                                                            Reveal b2v Refl -> case caApply caB eps b2v of
                                                                                                                                                                                Reveal eb2 Refl -> case apply2 caB ppB b1v eb2 of
                                                                                                                                                                                    Reveal pv Refl -> case apply2 caB arg2 b1v b2v of
                                                                                                                                                                                        Reveal av Refl -> case caApply caB av kB of
                                                                                                                                                                                            Reveal _ Refl -> case caApply caB av kiB of
                                                                                                                                                                                                Reveal av2 Refl -> case caApply caB eCur av of
                                                                                                                                                                                                    Reveal cv Refl -> case caApply caB cv kiB of
                                                                                                                                                                                                        Reveal cv2 Refl -> case caApply caB eps c of
                                                                                                                                                                                                            Reveal ec Refl -> case caApply caB ppB b1v of
                                                                                                                                                                                                                Reveal ppb1 Refl ->
                                                                                                                                                                                                                    let g1 = h2G1 ra1 ra2 c gC
                                                                                                                                                                                                                        g2 = h2G2 ra1 ra2 c gC
                                                                                                                                                                                                                        eE2 = useB2 caB eps (lE2 b1v b2v) (lb2 b1v b2v)
                                                                                                                                                                                                                        eAv = useS2 caB e2 b1v b2v ppb1 (lArg2 b1v b2v) (useB2 caB ppB (lPb1 b1v b2v) (lb1 b1v b2v)) eE2
                                                                                                                                                                                                                        eAv1 = caTrans caB (p1Eq kB caB av pv eAv) (p1LB b1v eb2)
                                                                                                                                                                                                                        eAv2 = caTrans caB (p2Eq kB sB caB av pv eAv) (p2LB b1v eb2)
                                                                                                                                                                                                                        m1Wit = MkRTCurryRel (MkMapRTRel ra1 b1v ex g1 eAv1) (satS av2 eb2 eAv2 (hDir1 b2v g2))
                                                                                                                                                                                                                        eT = caTrans caB (useB2 caB pSndB (lT2 b1v b2v) (lCv2 b1v b2v)) (lSndB cv)
                                                                                                                                                                                                                        eAll = caTrans caB (h2E ra1 ra2 c gC) eT
                                                                                                                                                                                                                     in case hCur av m1Wit of
                                                                                                                                                                                                                            MkRTCurryRel _ eqRes -> satS ec cv2 eAll eqRes
                                                                                                                                                            )
                                                                                                                                                 in case setX of
                                                                                                                                                        MkRTSet satX _ _ _ _ ->
                                                                                                                                                            MkGeomTransposeRel
                                                                                                                                                                (satX cr1 ra1 (caTrans caA (lEL1 ra) (lFstA ra)) ex)
                                                                                                                                                                (satD cr2 s2v (caTrans caA (lEL2 ra) eR) dRes)
                                                                                                            )

-- | Direct image of a morphism @G : Y -> Z@ of @RT(B)@: @F_*(G) = (eps_Y ; G)^#@.
rtDirMor ::
    forall
        (a :: Type)
        (b :: Type)
        {m :: Matchability}
        {n :: Matchability}
        (appA :: a %m -> a %m -> a)
        (eqA :: a -> a -> Type)
        (appB :: b %n -> b %n -> b)
        (eqB :: b -> b -> Type)
        (gamma :: a -> b -> Type)
        (rDec :: b)
        (y :: Type)
        (eqY :: y -> y -> b -> Type)
        (z :: Type)
        (eqZ :: z -> z -> b -> Type)
        (relG :: y -> z -> b -> Type).
    foreach (kA :: a) (sA :: a) (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra a appA kA sA eqA ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    ApplicativeMorphism a b appA eqA appB eqB gamma ->
    foreach (cFst :: b) (cSnd :: b) (eps :: b) ->
    DenseOps a b appA eqA kA sA appB eqB gamma rDec cFst cSnd eps ->
    RTMor b appB eqB y eqY z eqZ relG ->
    RTMor
        a
        appA
        eqA
        (RTSing b y)
        (DirectRel a b appB gamma eps (RTSing b y) (RTSing b y) (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY))
        (RTSing b z)
        (DirectRel a b appB gamma eps (RTSing b z) (RTSing b z) (RTExpEq b appB eqB kB sB RTUnit z (RTTermEq b) eqZ))
        ( GeomTransposeRel
            a
            b
            appA
            appB
            eqB
            kA
            sA
            kB
            sB
            gamma
            eps
            (RTSing b y)
            (DirectRel a b appB gamma eps (RTSing b y) (RTSing b y) (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY))
            z
            eqZ
            ( RTComp
                b
                appB
                kB
                sB
                (RTSing b y)
                y
                z
                ( RTComp
                    b
                    appB
                    kB
                    sB
                    (RTSing b y)
                    (RTSing b y)
                    y
                    (DirectEpsRel a b appB eqB kB sB gamma eps y eqY)
                    ( RTComp
                        b
                        appB
                        kB
                        sB
                        (RTSing b y)
                        (RTPair (RTSing b y) RTUnit)
                        y
                        (RTPairRel b appB kB sB (RTSing b y) (RTSing b y) RTUnit (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY) (RTBangRel b (RTSing b y) (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY)))
                        (RTEvalRel b appB eqB kB sB RTUnit y (RTTermEq b) eqY)
                    )
                )
                relG
            )
        )
rtDirMor kA sA kB sB caA caB am cFst cSnd eps dOps morG =
    let setY = rtMorDom morG
        dirY = rtDirObj kA sA kB sB caA caB am cFst cSnd eps dOps setY
        counitY = rtGeomCounit kA sA kB sB caA caB am cFst cSnd eps dOps setY
     in rtGeomTranspose kA sA kB sB caA caB am cFst cSnd eps dOps dirY (compRT kB sB caB counitY morG)

-- | Direct image preserves identities: @F_*(id_Y) = id_(F_*(Y))@.
rtDirId ::
    forall
        (a :: Type)
        (b :: Type)
        {m :: Matchability}
        {n :: Matchability}
        (appA :: a %m -> a %m -> a)
        (eqA :: a -> a -> Type)
        (appB :: b %n -> b %n -> b)
        (eqB :: b -> b -> Type)
        (gamma :: a -> b -> Type)
        (rDec :: b)
        (y :: Type)
        (eqY :: y -> y -> b -> Type).
    foreach (kA :: a) (sA :: a) (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra a appA kA sA eqA ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    ApplicativeMorphism a b appA eqA appB eqB gamma ->
    foreach (cFst :: b) (cSnd :: b) (eps :: b) ->
    DenseOps a b appA eqA kA sA appB eqB gamma rDec cFst cSnd eps ->
    RTSet b appB eqB y eqY ->
    RTMorEq
        a
        appA
        (RTSing b y)
        (RTSing b y)
        ( GeomTransposeRel
            a
            b
            appA
            appB
            eqB
            kA
            sA
            kB
            sB
            gamma
            eps
            (RTSing b y)
            (DirectRel a b appB gamma eps (RTSing b y) (RTSing b y) (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY))
            y
            eqY
            ( RTComp
                b
                appB
                kB
                sB
                (RTSing b y)
                y
                y
                ( RTComp
                    b
                    appB
                    kB
                    sB
                    (RTSing b y)
                    (RTSing b y)
                    y
                    (DirectEpsRel a b appB eqB kB sB gamma eps y eqY)
                    ( RTComp
                        b
                        appB
                        kB
                        sB
                        (RTSing b y)
                        (RTPair (RTSing b y) RTUnit)
                        y
                        (RTPairRel b appB kB sB (RTSing b y) (RTSing b y) RTUnit (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY) (RTBangRel b (RTSing b y) (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY)))
                        (RTEvalRel b appB eqB kB sB RTUnit y (RTTermEq b) eqY)
                    )
                )
                eqY
            )
        )
        (DirectRel a b appB gamma eps (RTSing b y) (RTSing b y) (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY))
rtDirId kA sA kB sB caA caB am cFst cSnd eps dOps setY =
    let dirY = rtDirObj kA sA kB sB caA caB am cFst cSnd eps dOps setY
        idDirY = idRT kA sA caA dirY
        counitY = rtGeomCounit kA sA kB sB caA caB am cFst cSnd eps dOps setY
        h1 = compRT kB sB caB counitY (idRT kB sB caB setY)
        h2 = compRT kB sB caB (rtMapMor kB sB caA caB am idDirY) counitY
        eqH =
            rtMorEqTrans
                kB
                sB
                caB
                h1
                h2
                (rtIdLeft kB sB caB counitY)
                ( rtMorEqTrans
                    kB
                    sB
                    caB
                    counitY
                    h2
                    (rtMorEqSym (rtIdRight kB sB caB counitY))
                    (rtCompCong kB sB caB (idRT kB sB caB (rtMapObj kB sB caA caB am dirY)) (rtMapMor kB sB caA caB am idDirY) counitY counitY (rtMorEqSym (rtMapId kB sB caA caB am dirY)) (rtMorEqRefl kB sB caB counitY))
                )
     in rtMorEqTrans
            kA
            sA
            caA
            (rtGeomTranspose kA sA kB sB caA caB am cFst cSnd eps dOps dirY h1)
            idDirY
            (rtGeomTransposeCong kA sA kB sB caA caB am cFst cSnd eps dOps dirY h1 h2 eqH)
            (rtGeomAdjEta kA sA kB sB caA caB am cFst cSnd eps dOps setY idDirY)

-- | Direct image preserves composition: @F_*(G ; H) = F_*(G) ; F_*(H)@.
rtDirComp ::
    forall
        (a :: Type)
        (b :: Type)
        {m :: Matchability}
        {n :: Matchability}
        (appA :: a %m -> a %m -> a)
        (eqA :: a -> a -> Type)
        (appB :: b %n -> b %n -> b)
        (eqB :: b -> b -> Type)
        (gamma :: a -> b -> Type)
        (rDec :: b)
        (y :: Type)
        (eqY :: y -> y -> b -> Type)
        (z :: Type)
        (eqZ :: z -> z -> b -> Type)
        (w :: Type)
        (eqW :: w -> w -> b -> Type)
        (relG :: y -> z -> b -> Type)
        (relH :: z -> w -> b -> Type).
    foreach (kA :: a) (sA :: a) (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra a appA kA sA eqA ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    ApplicativeMorphism a b appA eqA appB eqB gamma ->
    foreach (cFst :: b) (cSnd :: b) (eps :: b) ->
    DenseOps a b appA eqA kA sA appB eqB gamma rDec cFst cSnd eps ->
    RTMor b appB eqB y eqY z eqZ relG ->
    RTMor b appB eqB z eqZ w eqW relH ->
    RTMorEq
        a
        appA
        (RTSing b y)
        (RTSing b w)
        ( GeomTransposeRel
            a
            b
            appA
            appB
            eqB
            kA
            sA
            kB
            sB
            gamma
            eps
            (RTSing b y)
            (DirectRel a b appB gamma eps (RTSing b y) (RTSing b y) (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY))
            w
            eqW
            ( RTComp
                b
                appB
                kB
                sB
                (RTSing b y)
                y
                w
                ( RTComp
                    b
                    appB
                    kB
                    sB
                    (RTSing b y)
                    (RTSing b y)
                    y
                    (DirectEpsRel a b appB eqB kB sB gamma eps y eqY)
                    ( RTComp
                        b
                        appB
                        kB
                        sB
                        (RTSing b y)
                        (RTPair (RTSing b y) RTUnit)
                        y
                        (RTPairRel b appB kB sB (RTSing b y) (RTSing b y) RTUnit (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY) (RTBangRel b (RTSing b y) (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY)))
                        (RTEvalRel b appB eqB kB sB RTUnit y (RTTermEq b) eqY)
                    )
                )
                (RTComp b appB kB sB y z w relG relH)
            )
        )
        ( RTComp
            a
            appA
            kA
            sA
            (RTSing b y)
            (RTSing b z)
            (RTSing b w)
            ( GeomTransposeRel
                a
                b
                appA
                appB
                eqB
                kA
                sA
                kB
                sB
                gamma
                eps
                (RTSing b y)
                (DirectRel a b appB gamma eps (RTSing b y) (RTSing b y) (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY))
                z
                eqZ
                ( RTComp
                    b
                    appB
                    kB
                    sB
                    (RTSing b y)
                    y
                    z
                    ( RTComp
                        b
                        appB
                        kB
                        sB
                        (RTSing b y)
                        (RTSing b y)
                        y
                        (DirectEpsRel a b appB eqB kB sB gamma eps y eqY)
                        ( RTComp
                            b
                            appB
                            kB
                            sB
                            (RTSing b y)
                            (RTPair (RTSing b y) RTUnit)
                            y
                            (RTPairRel b appB kB sB (RTSing b y) (RTSing b y) RTUnit (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY) (RTBangRel b (RTSing b y) (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY)))
                            (RTEvalRel b appB eqB kB sB RTUnit y (RTTermEq b) eqY)
                        )
                    )
                    relG
                )
            )
            ( GeomTransposeRel
                a
                b
                appA
                appB
                eqB
                kA
                sA
                kB
                sB
                gamma
                eps
                (RTSing b z)
                (DirectRel a b appB gamma eps (RTSing b z) (RTSing b z) (RTExpEq b appB eqB kB sB RTUnit z (RTTermEq b) eqZ))
                w
                eqW
                ( RTComp
                    b
                    appB
                    kB
                    sB
                    (RTSing b z)
                    z
                    w
                    ( RTComp
                        b
                        appB
                        kB
                        sB
                        (RTSing b z)
                        (RTSing b z)
                        z
                        (DirectEpsRel a b appB eqB kB sB gamma eps z eqZ)
                        ( RTComp
                            b
                            appB
                            kB
                            sB
                            (RTSing b z)
                            (RTPair (RTSing b z) RTUnit)
                            z
                            (RTPairRel b appB kB sB (RTSing b z) (RTSing b z) RTUnit (RTExpEq b appB eqB kB sB RTUnit z (RTTermEq b) eqZ) (RTBangRel b (RTSing b z) (RTExpEq b appB eqB kB sB RTUnit z (RTTermEq b) eqZ)))
                            (RTEvalRel b appB eqB kB sB RTUnit z (RTTermEq b) eqZ)
                        )
                    )
                    relH
                )
            )
        )
rtDirComp kA sA kB sB caA caB am cFst cSnd eps dOps morG morH =
    let setY = rtMorDom morG
        setZ = rtMorCod morG
        setW = rtMorCod morH
        dirY = rtDirObj kA sA kB sB caA caB am cFst cSnd eps dOps setY
        dirZ = rtDirObj kA sA kB sB caA caB am cFst cSnd eps dOps setZ
        counitY = rtGeomCounit kA sA kB sB caA caB am cFst cSnd eps dOps setY
        counitZ = rtGeomCounit kA sA kB sB caA caB am cFst cSnd eps dOps setZ
        counitW = rtGeomCounit kA sA kB sB caA caB am cFst cSnd eps dOps setW
        dirG = rtDirMor kA sA kB sB caA caB am cFst cSnd eps dOps morG
        dirH = rtDirMor kA sA kB sB caA caB am cFst cSnd eps dOps morH
        dirGH = compRT kA sA caA dirG dirH
        invDirG = rtMapMor kB sB caA caB am dirG
        invDirH = rtMapMor kB sB caA caB am dirH
        invDirGH = rtMapMor kB sB caA caB am dirGH
        m1 = compRT kB sB caB counitY (compRT kB sB caB morG morH)
        m2 = compRT kB sB caB (compRT kB sB caB counitY morG) morH
        m3 = compRT kB sB caB (compRT kB sB caB invDirG counitZ) morH
        m4 = compRT kB sB caB invDirG (compRT kB sB caB counitZ morH)
        m5 = compRT kB sB caB invDirG (compRT kB sB caB invDirH counitW)
        m7 = compRT kB sB caB invDirGH counitW
        eq12 = rtMorEqSym (rtAssoc kB sB caB counitY morG morH)
        eq23 = rtCompCong kB sB caB (compRT kB sB caB counitY morG) (compRT kB sB caB invDirG counitZ) morH morH (rtMorEqSym (rtGeomAdjBeta kA sA kB sB caA caB am cFst cSnd eps dOps dirY (compRT kB sB caB counitY morG))) (rtMorEqRefl kB sB caB morH)
        eq34 = rtAssoc kB sB caB invDirG counitZ morH
        eq45 = rtCompCong kB sB caB invDirG invDirG (compRT kB sB caB counitZ morH) (compRT kB sB caB invDirH counitW) (rtMorEqRefl kB sB caB invDirG) (rtMorEqSym (rtGeomAdjBeta kA sA kB sB caA caB am cFst cSnd eps dOps dirZ (compRT kB sB caB counitZ morH)))
        eq56 = rtMorEqSym (rtAssoc kB sB caB invDirG invDirH counitW)
        eq67 = rtCompCong kB sB caB (compRT kB sB caB invDirG invDirH) invDirGH counitW counitW (rtMorEqSym (rtMapComp kA sA kB sB caA caB am dirG dirH)) (rtMorEqRefl kB sB caB counitW)
        eq17 =
            rtMorEqTrans
                kB
                sB
                caB
                m1
                m7
                eq12
                ( rtMorEqTrans
                    kB
                    sB
                    caB
                    m2
                    m7
                    eq23
                    ( rtMorEqTrans
                        kB
                        sB
                        caB
                        m3
                        m7
                        eq34
                        ( rtMorEqTrans
                            kB
                            sB
                            caB
                            m4
                            m7
                            eq45
                            (rtMorEqTrans kB sB caB m5 m7 eq56 eq67)
                        )
                    )
                )
     in rtMorEqTrans
            kA
            sA
            caA
            (rtGeomTranspose kA sA kB sB caA caB am cFst cSnd eps dOps dirY m1)
            dirGH
            (rtGeomTransposeCong kA sA kB sB caA caB am cFst cSnd eps dOps dirY m1 m7 eq17)
            (rtGeomAdjEta kA sA kB sB caA caB am cFst cSnd eps dOps setW dirGH)

-- | Direct image preserves morphism equality: @G1 = G2 -> F_*(G1) = F_*(G2)@.
rtDirCong ::
    forall
        (a :: Type)
        (b :: Type)
        {m :: Matchability}
        {n :: Matchability}
        (appA :: a %m -> a %m -> a)
        (eqA :: a -> a -> Type)
        (appB :: b %n -> b %n -> b)
        (eqB :: b -> b -> Type)
        (gamma :: a -> b -> Type)
        (rDec :: b)
        (y :: Type)
        (eqY :: y -> y -> b -> Type)
        (z :: Type)
        (eqZ :: z -> z -> b -> Type)
        (relG1 :: y -> z -> b -> Type)
        (relG2 :: y -> z -> b -> Type).
    foreach (kA :: a) (sA :: a) (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra a appA kA sA eqA ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    ApplicativeMorphism a b appA eqA appB eqB gamma ->
    foreach (cFst :: b) (cSnd :: b) (eps :: b) ->
    DenseOps a b appA eqA kA sA appB eqB gamma rDec cFst cSnd eps ->
    RTMor b appB eqB y eqY z eqZ relG1 ->
    RTMor b appB eqB y eqY z eqZ relG2 ->
    RTMorEq b appB y z relG1 relG2 ->
    RTMorEq
        a
        appA
        (RTSing b y)
        (RTSing b z)
        ( GeomTransposeRel
            a
            b
            appA
            appB
            eqB
            kA
            sA
            kB
            sB
            gamma
            eps
            (RTSing b y)
            (DirectRel a b appB gamma eps (RTSing b y) (RTSing b y) (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY))
            z
            eqZ
            ( RTComp
                b
                appB
                kB
                sB
                (RTSing b y)
                y
                z
                ( RTComp
                    b
                    appB
                    kB
                    sB
                    (RTSing b y)
                    (RTSing b y)
                    y
                    (DirectEpsRel a b appB eqB kB sB gamma eps y eqY)
                    ( RTComp
                        b
                        appB
                        kB
                        sB
                        (RTSing b y)
                        (RTPair (RTSing b y) RTUnit)
                        y
                        (RTPairRel b appB kB sB (RTSing b y) (RTSing b y) RTUnit (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY) (RTBangRel b (RTSing b y) (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY)))
                        (RTEvalRel b appB eqB kB sB RTUnit y (RTTermEq b) eqY)
                    )
                )
                relG1
            )
        )
        ( GeomTransposeRel
            a
            b
            appA
            appB
            eqB
            kA
            sA
            kB
            sB
            gamma
            eps
            (RTSing b y)
            (DirectRel a b appB gamma eps (RTSing b y) (RTSing b y) (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY))
            z
            eqZ
            ( RTComp
                b
                appB
                kB
                sB
                (RTSing b y)
                y
                z
                ( RTComp
                    b
                    appB
                    kB
                    sB
                    (RTSing b y)
                    (RTSing b y)
                    y
                    (DirectEpsRel a b appB eqB kB sB gamma eps y eqY)
                    ( RTComp
                        b
                        appB
                        kB
                        sB
                        (RTSing b y)
                        (RTPair (RTSing b y) RTUnit)
                        y
                        (RTPairRel b appB kB sB (RTSing b y) (RTSing b y) RTUnit (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY) (RTBangRel b (RTSing b y) (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY)))
                        (RTEvalRel b appB eqB kB sB RTUnit y (RTTermEq b) eqY)
                    )
                )
                relG2
            )
        )
rtDirCong kA sA kB sB caA caB am cFst cSnd eps dOps morG1 morG2 eqG =
    let setY = rtMorDom morG1
        dirY = rtDirObj kA sA kB sB caA caB am cFst cSnd eps dOps setY
        counitY = rtGeomCounit kA sA kB sB caA caB am cFst cSnd eps dOps setY
     in rtGeomTransposeCong
            kA
            sA
            kB
            sB
            caA
            caB
            am
            cFst
            cSnd
            eps
            dOps
            dirY
            (compRT kB sB caB counitY morG1)
            (compRT kB sB caB counitY morG2)
            (rtCompCong kB sB caB counitY counitY morG1 morG2 (rtMorEqRefl kB sB caB counitY) eqG)

-- | Unit @eta_X : X -> F_*(F^*(X))@ of the geometric morphism @F^* -| F_*@.
rtGeomUnit ::
    forall
        (a :: Type)
        (b :: Type)
        {m :: Matchability}
        {n :: Matchability}
        (appA :: a %m -> a %m -> a)
        (eqA :: a -> a -> Type)
        (appB :: b %n -> b %n -> b)
        (eqB :: b -> b -> Type)
        (gamma :: a -> b -> Type)
        (rDec :: b)
        (x :: Type)
        (eqX :: x -> x -> a -> Type).
    foreach (kA :: a) (sA :: a) (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra a appA kA sA eqA ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    ApplicativeMorphism a b appA eqA appB eqB gamma ->
    foreach (cFst :: b) (cSnd :: b) (eps :: b) ->
    DenseOps a b appA eqA kA sA appB eqB gamma rDec cFst cSnd eps ->
    RTSet a appA eqA x eqX ->
    RTMor
        a
        appA
        eqA
        x
        eqX
        (RTSing b x)
        (DirectRel a b appB gamma eps (RTSing b x) (RTSing b x) (RTExpEq b appB eqB kB sB RTUnit x (RTTermEq b) (MapRTRel a b eqB x x eqX gamma)))
        (GeomTransposeRel a b appA appB eqB kA sA kB sB gamma eps x eqX x (MapRTRel a b eqB x x eqX gamma) (MapRTRel a b eqB x x eqX gamma))
rtGeomUnit kA sA kB sB caA caB am cFst cSnd eps dOps setX =
    rtGeomTranspose kA sA kB sB caA caB am cFst cSnd eps dOps setX (idRT kB sB caB (rtMapObj kB sB caA caB am setX))

-- | First triangle identity: @F^*(eta_X) ; eps_(F^*(X)) = id_(F^*(X))@.
rtGeomTriangle1 ::
    forall
        (a :: Type)
        (b :: Type)
        {m :: Matchability}
        {n :: Matchability}
        (appA :: a %m -> a %m -> a)
        (eqA :: a -> a -> Type)
        (appB :: b %n -> b %n -> b)
        (eqB :: b -> b -> Type)
        (gamma :: a -> b -> Type)
        (rDec :: b)
        (x :: Type)
        (eqX :: x -> x -> a -> Type).
    foreach (kA :: a) (sA :: a) (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra a appA kA sA eqA ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    ApplicativeMorphism a b appA eqA appB eqB gamma ->
    foreach (cFst :: b) (cSnd :: b) (eps :: b) ->
    DenseOps a b appA eqA kA sA appB eqB gamma rDec cFst cSnd eps ->
    RTSet a appA eqA x eqX ->
    RTMorEq
        b
        appB
        x
        x
        ( RTComp
            b
            appB
            kB
            sB
            x
            (RTSing b x)
            x
            (MapRTRel a b eqB x (RTSing b x) (GeomTransposeRel a b appA appB eqB kA sA kB sB gamma eps x eqX x (MapRTRel a b eqB x x eqX gamma) (MapRTRel a b eqB x x eqX gamma)) gamma)
            ( RTComp
                b
                appB
                kB
                sB
                (RTSing b x)
                (RTSing b x)
                x
                (DirectEpsRel a b appB eqB kB sB gamma eps x (MapRTRel a b eqB x x eqX gamma))
                ( RTComp
                    b
                    appB
                    kB
                    sB
                    (RTSing b x)
                    (RTPair (RTSing b x) RTUnit)
                    x
                    (RTPairRel b appB kB sB (RTSing b x) (RTSing b x) RTUnit (RTExpEq b appB eqB kB sB RTUnit x (RTTermEq b) (MapRTRel a b eqB x x eqX gamma)) (RTBangRel b (RTSing b x) (RTExpEq b appB eqB kB sB RTUnit x (RTTermEq b) (MapRTRel a b eqB x x eqX gamma))))
                    (RTEvalRel b appB eqB kB sB RTUnit x (RTTermEq b) (MapRTRel a b eqB x x eqX gamma))
                )
            )
        )
        (MapRTRel a b eqB x x eqX gamma)
rtGeomTriangle1 kA sA kB sB caA caB am cFst cSnd eps dOps setX =
    rtGeomAdjBeta kA sA kB sB caA caB am cFst cSnd eps dOps setX (idRT kB sB caB (rtMapObj kB sB caA caB am setX))

-- | Second triangle identity: @eta_(F_*(Y)) ; F_*(eps_Y) = id_(F_*(Y))@.
rtGeomTriangle2 ::
    forall
        (a :: Type)
        (b :: Type)
        {m :: Matchability}
        {n :: Matchability}
        (appA :: a %m -> a %m -> a)
        (eqA :: a -> a -> Type)
        (appB :: b %n -> b %n -> b)
        (eqB :: b -> b -> Type)
        (gamma :: a -> b -> Type)
        (rDec :: b)
        (y :: Type)
        (eqY :: y -> y -> b -> Type).
    foreach (kA :: a) (sA :: a) (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra a appA kA sA eqA ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    ApplicativeMorphism a b appA eqA appB eqB gamma ->
    foreach (cFst :: b) (cSnd :: b) (eps :: b) ->
    DenseOps a b appA eqA kA sA appB eqB gamma rDec cFst cSnd eps ->
    RTSet b appB eqB y eqY ->
    RTMorEq
        a
        appA
        (RTSing b y)
        (RTSing b y)
        ( RTComp
            a
            appA
            kA
            sA
            (RTSing b y)
            (RTSing b (RTSing b y))
            (RTSing b y)
            (GeomTransposeRel a b appA appB eqB kA sA kB sB gamma eps (RTSing b y) (DirectRel a b appB gamma eps (RTSing b y) (RTSing b y) (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY)) (RTSing b y) (MapRTRel a b eqB (RTSing b y) (RTSing b y) (DirectRel a b appB gamma eps (RTSing b y) (RTSing b y) (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY)) gamma) (MapRTRel a b eqB (RTSing b y) (RTSing b y) (DirectRel a b appB gamma eps (RTSing b y) (RTSing b y) (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY)) gamma))
            ( GeomTransposeRel
                a
                b
                appA
                appB
                eqB
                kA
                sA
                kB
                sB
                gamma
                eps
                (RTSing b (RTSing b y))
                (DirectRel a b appB gamma eps (RTSing b (RTSing b y)) (RTSing b (RTSing b y)) (RTExpEq b appB eqB kB sB RTUnit (RTSing b y) (RTTermEq b) (MapRTRel a b eqB (RTSing b y) (RTSing b y) (DirectRel a b appB gamma eps (RTSing b y) (RTSing b y) (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY)) gamma)))
                y
                eqY
                ( RTComp
                    b
                    appB
                    kB
                    sB
                    (RTSing b (RTSing b y))
                    (RTSing b y)
                    y
                    ( RTComp
                        b
                        appB
                        kB
                        sB
                        (RTSing b (RTSing b y))
                        (RTSing b (RTSing b y))
                        (RTSing b y)
                        (DirectEpsRel a b appB eqB kB sB gamma eps (RTSing b y) (MapRTRel a b eqB (RTSing b y) (RTSing b y) (DirectRel a b appB gamma eps (RTSing b y) (RTSing b y) (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY)) gamma))
                        ( RTComp
                            b
                            appB
                            kB
                            sB
                            (RTSing b (RTSing b y))
                            (RTPair (RTSing b (RTSing b y)) RTUnit)
                            (RTSing b y)
                            (RTPairRel b appB kB sB (RTSing b (RTSing b y)) (RTSing b (RTSing b y)) RTUnit (RTExpEq b appB eqB kB sB RTUnit (RTSing b y) (RTTermEq b) (MapRTRel a b eqB (RTSing b y) (RTSing b y) (DirectRel a b appB gamma eps (RTSing b y) (RTSing b y) (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY)) gamma)) (RTBangRel b (RTSing b (RTSing b y)) (RTExpEq b appB eqB kB sB RTUnit (RTSing b y) (RTTermEq b) (MapRTRel a b eqB (RTSing b y) (RTSing b y) (DirectRel a b appB gamma eps (RTSing b y) (RTSing b y) (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY)) gamma))))
                            (RTEvalRel b appB eqB kB sB RTUnit (RTSing b y) (RTTermEq b) (MapRTRel a b eqB (RTSing b y) (RTSing b y) (DirectRel a b appB gamma eps (RTSing b y) (RTSing b y) (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY)) gamma))
                        )
                    )
                    ( RTComp
                        b
                        appB
                        kB
                        sB
                        (RTSing b y)
                        (RTSing b y)
                        y
                        (DirectEpsRel a b appB eqB kB sB gamma eps y eqY)
                        ( RTComp
                            b
                            appB
                            kB
                            sB
                            (RTSing b y)
                            (RTPair (RTSing b y) RTUnit)
                            y
                            (RTPairRel b appB kB sB (RTSing b y) (RTSing b y) RTUnit (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY) (RTBangRel b (RTSing b y) (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY)))
                            (RTEvalRel b appB eqB kB sB RTUnit y (RTTermEq b) eqY)
                        )
                    )
                )
            )
        )
        (DirectRel a b appB gamma eps (RTSing b y) (RTSing b y) (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY))
rtGeomTriangle2 kA sA kB sB caA caB am cFst cSnd eps dOps setY =
    let dirY = rtDirObj kA sA kB sB caA caB am cFst cSnd eps dOps setY
        invDirY = rtMapObj kB sB caA caB am dirY
        eta = rtGeomUnit kA sA kB sB caA caB am cFst cSnd eps dOps dirY
        counitY = rtGeomCounit kA sA kB sB caA caB am cFst cSnd eps dOps setY
        counitInv = rtGeomCounit kA sA kB sB caA caB am cFst cSnd eps dOps invDirY
        dirCounit = rtDirMor kA sA kB sB caA caB am cFst cSnd eps dOps counitY
        lhs = compRT kA sA caA eta dirCounit
        idDirY = idRT kA sA caA dirY
        invEta = rtMapMor kB sB caA caB am eta
        invDirC = rtMapMor kB sB caA caB am dirCounit
        invLhs = rtMapMor kB sB caA caB am lhs
        -- Show F^*(eta ; F_*(eps_Y)) ; eps_Y = F^*(id) ; eps_Y, then use rtGeomAdjEta on both sides!
        m1 = compRT kB sB caB invLhs counitY
        m2 = compRT kB sB caB (compRT kB sB caB invEta invDirC) counitY
        m3 = compRT kB sB caB invEta (compRT kB sB caB invDirC counitY)
        m4 = compRT kB sB caB invEta (compRT kB sB caB counitInv counitY)
        m5 = compRT kB sB caB (compRT kB sB caB invEta counitInv) counitY
        m7 = compRT kB sB caB (rtMapMor kB sB caA caB am idDirY) counitY
        eq12 = rtCompCong kB sB caB invLhs (compRT kB sB caB invEta invDirC) counitY counitY (rtMapComp kA sA kB sB caA caB am eta dirCounit) (rtMorEqRefl kB sB caB counitY)
        eq23 = rtAssoc kB sB caB invEta invDirC counitY
        eq34 = rtCompCong kB sB caB invEta invEta (compRT kB sB caB invDirC counitY) (compRT kB sB caB counitInv counitY) (rtMorEqRefl kB sB caB invEta) (rtGeomAdjBeta kA sA kB sB caA caB am cFst cSnd eps dOps (rtDirObj kA sA kB sB caA caB am cFst cSnd eps dOps invDirY) (compRT kB sB caB counitInv counitY))
        eq45 = rtMorEqSym (rtAssoc kB sB caB invEta counitInv counitY)
        eq56 = rtCompCong kB sB caB (compRT kB sB caB invEta counitInv) (idRT kB sB caB invDirY) counitY counitY (rtGeomTriangle1 kA sA kB sB caA caB am cFst cSnd eps dOps dirY) (rtMorEqRefl kB sB caB counitY)
        eq67 = rtCompCong kB sB caB (idRT kB sB caB invDirY) (rtMapMor kB sB caA caB am idDirY) counitY counitY (rtMorEqSym (rtMapId kB sB caA caB am dirY)) (rtMorEqRefl kB sB caB counitY)
        eq17 =
            rtMorEqTrans
                kB
                sB
                caB
                m1
                m7
                eq12
                ( rtMorEqTrans
                    kB
                    sB
                    caB
                    m2
                    m7
                    eq23
                    ( rtMorEqTrans
                        kB
                        sB
                        caB
                        m3
                        m7
                        eq34
                        ( rtMorEqTrans
                            kB
                            sB
                            caB
                            m4
                            m7
                            eq45
                            (rtMorEqTrans kB sB caB m5 m7 eq56 eq67)
                        )
                    )
                )
        eqTr = rtGeomTransposeCong kA sA kB sB caA caB am cFst cSnd eps dOps dirY m1 m7 eq17
     in rtMorEqTrans
            kA
            sA
            caA
            lhs
            idDirY
            (rtMorEqSym (rtGeomAdjEta kA sA kB sB caA caB am cFst cSnd eps dOps setY lhs))
            ( rtMorEqTrans
                kA
                sA
                caA
                (rtGeomTranspose kA sA kB sB caA caB am cFst cSnd eps dOps dirY m1)
                idDirY
                eqTr
                (rtGeomAdjEta kA sA kB sB caA caB am cFst cSnd eps dOps setY idDirY)
            )

-- ---------------------------------------------------------------------------
-- 4. Geometric morphism record and main theorem
-- ---------------------------------------------------------------------------

{- | Geometric morphism @F = (F^* -| F_*) : RT(B) -> RT(A)@ induced by a
computationally dense applicative morphism @gamma : A -> B@ with decoding
combinator @eps :: b@.
See Note [Geometric morphisms from computational density].
-}
type RTGeometricMorphism ::
    forall (a :: Type) (b :: Type) ->
    forall {m :: Matchability} {n :: Matchability}.
    (a %m -> a %m -> a) ->
    (a -> a -> Type) ->
    a ->
    a ->
    (b %n -> b %n -> b) ->
    (b -> b -> Type) ->
    b ->
    b ->
    (a -> b -> Type) ->
    b ->
    Type
data RTGeometricMorphism a b appA eqA kA sA appB eqB kB sB gamma eps where
    MkRTGeometricMorphism ::
        forall
            (a :: Type)
            (b :: Type)
            {m :: Matchability}
            {n :: Matchability}
            (appA :: a %m -> a %m -> a)
            (eqA :: a -> a -> Type)
            (kA :: a)
            (sA :: a)
            (appB :: b %n -> b %n -> b)
            (eqB :: b -> b -> Type)
            (kB :: b)
            (sB :: b)
            (gamma :: a -> b -> Type)
            (eps :: b).
        -- | Inverse image on objects @F^* : RT(A) -> RT(B)@.
        ( forall (x :: Type) (eqX :: x -> x -> a -> Type).
          RTSet a appA eqA x eqX ->
          RTSet b appB eqB x (MapRTRel a b eqB x x eqX gamma)
        ) ->
        -- | Inverse image on morphisms @F^* : RT(A) -> RT(B)@.
        ( forall (x :: Type) (eqX :: x -> x -> a -> Type) (y :: Type) (eqY :: y -> y -> a -> Type) (relF :: x -> y -> a -> Type).
          RTMor a appA eqA x eqX y eqY relF ->
          RTMor b appB eqB x (MapRTRel a b eqB x x eqX gamma) y (MapRTRel a b eqB y y eqY gamma) (MapRTRel a b eqB x y relF gamma)
        ) ->
        -- | Inverse image preserves terminal objects.
        RTIso b appB eqB kB sB RTUnit (MapRTRel a b eqB RTUnit RTUnit (RTTermEq a) gamma) RTUnit (RTTermEq b) (MapRTRel a b eqB RTUnit RTUnit (RTTermEq a) gamma) (RTTermEq b) ->
        -- | Inverse image preserves binary products.
        ( forall (x :: Type) (eqX :: x -> x -> a -> Type) (y :: Type) (eqY :: y -> y -> a -> Type).
          RTSet a appA eqA x eqX ->
          RTSet a appA eqA y eqY ->
          RTIso
            b
            appB
            eqB
            kB
            sB
            (RTPair x y)
            (MapRTRel a b eqB (RTPair x y) (RTPair x y) (RTProdEq a appA kA sA x y eqX eqY) gamma)
            (RTPair x y)
            (RTProdEq b appB kB sB x y (MapRTRel a b eqB x x eqX gamma) (MapRTRel a b eqB y y eqY gamma))
            (MapRTRel a b eqB (RTPair x y) (RTPair x y) (RTProdEq a appA kA sA x y eqX eqY) gamma)
            (RTProdEq b appB kB sB x y (MapRTRel a b eqB x x eqX gamma) (MapRTRel a b eqB y y eqY gamma))
        ) ->
        -- | Inverse image preserves equalizers.
        ( forall (x :: Type) (eqX :: x -> x -> a -> Type) (y :: Type) (eqY :: y -> y -> a -> Type) (relF :: x -> y -> a -> Type) (relG :: x -> y -> a -> Type).
          RTMor a appA eqA x eqX y eqY relF ->
          RTMor a appA eqA x eqX y eqY relG ->
          RTIso
            b
            appB
            eqB
            kB
            sB
            x
            (MapRTRel a b eqB x x (RTEqObjEq a appA kA sA x y eqX relF relG) gamma)
            x
            (RTEqObjEq b appB kB sB x y (MapRTRel a b eqB x x eqX gamma) (MapRTRel a b eqB x y relF gamma) (MapRTRel a b eqB x y relG gamma))
            (MapRTRel a b eqB x x (RTEqObjEq a appA kA sA x y eqX relF relG) gamma)
            (RTEqObjEq b appB kB sB x y (MapRTRel a b eqB x x eqX gamma) (MapRTRel a b eqB x y relF gamma) (MapRTRel a b eqB x y relG gamma))
        ) ->
        -- | Inverse image preserves pullbacks.
        ( forall (x :: Type) (eqX :: x -> x -> a -> Type) (y :: Type) (eqY :: y -> y -> a -> Type) (z :: Type) (eqZ :: z -> z -> a -> Type) (relF :: x -> z -> a -> Type) (relG :: y -> z -> a -> Type).
          RTMor a appA eqA x eqX z eqZ relF ->
          RTMor a appA eqA y eqY z eqZ relG ->
          RTIso
            b
            appB
            eqB
            kB
            sB
            (RTPair x y)
            (MapRTRel a b eqB (RTPair x y) (RTPair x y) (RTPbEq a appA kA sA x y z eqX eqY relF relG) gamma)
            (RTPair x y)
            (RTPbEq b appB kB sB x y z (MapRTRel a b eqB x x eqX gamma) (MapRTRel a b eqB y y eqY gamma) (MapRTRel a b eqB x z relF gamma) (MapRTRel a b eqB y z relG gamma))
            (MapRTRel a b eqB (RTPair x y) (RTPair x y) (RTPbEq a appA kA sA x y z eqX eqY relF relG) gamma)
            (RTPbEq b appB kB sB x y z (MapRTRel a b eqB x x eqX gamma) (MapRTRel a b eqB y y eqY gamma) (MapRTRel a b eqB x z relF gamma) (MapRTRel a b eqB y z relG gamma))
        ) ->
        -- | Direct image on objects @F_* : RT(B) -> RT(A)@.
        ( forall (y :: Type) (eqY :: y -> y -> b -> Type).
          RTSet b appB eqB y eqY ->
          RTSet a appA eqA (RTSing b y) (DirectRel a b appB gamma eps (RTSing b y) (RTSing b y) (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY))
        ) ->
        -- | Counit @eps_Y : F^*(F_*(Y)) -> Y@.
        ( forall (y :: Type) (eqY :: y -> y -> b -> Type).
          RTSet b appB eqB y eqY ->
          RTMor
            b
            appB
            eqB
            (RTSing b y)
            (MapRTRel a b eqB (RTSing b y) (RTSing b y) (DirectRel a b appB gamma eps (RTSing b y) (RTSing b y) (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY)) gamma)
            y
            eqY
            ( RTComp
                b
                appB
                kB
                sB
                (RTSing b y)
                (RTSing b y)
                y
                (DirectEpsRel a b appB eqB kB sB gamma eps y eqY)
                ( RTComp
                    b
                    appB
                    kB
                    sB
                    (RTSing b y)
                    (RTPair (RTSing b y) RTUnit)
                    y
                    (RTPairRel b appB kB sB (RTSing b y) (RTSing b y) RTUnit (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY) (RTBangRel b (RTSing b y) (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY)))
                    (RTEvalRel b appB eqB kB sB RTUnit y (RTTermEq b) eqY)
                )
            )
        ) ->
        -- | Adjunction transpose @H^# : X -> F_*(Y)@.
        ( forall (x :: Type) (eqX :: x -> x -> a -> Type) (y :: Type) (eqY :: y -> y -> b -> Type) (relH :: x -> y -> b -> Type).
          RTSet a appA eqA x eqX ->
          RTMor b appB eqB x (MapRTRel a b eqB x x eqX gamma) y eqY relH ->
          RTMor
            a
            appA
            eqA
            x
            eqX
            (RTSing b y)
            (DirectRel a b appB gamma eps (RTSing b y) (RTSing b y) (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY))
            (GeomTransposeRel a b appA appB eqB kA sA kB sB gamma eps x eqX y eqY relH)
        ) ->
        -- | Adjunction beta law: @F^*(H^#) ; eps_Y = H@.
        ( forall (x :: Type) (eqX :: x -> x -> a -> Type) (y :: Type) (eqY :: y -> y -> b -> Type) (relH :: x -> y -> b -> Type).
          RTSet a appA eqA x eqX ->
          RTMor b appB eqB x (MapRTRel a b eqB x x eqX gamma) y eqY relH ->
          RTMorEq
            b
            appB
            x
            y
            ( RTComp
                b
                appB
                kB
                sB
                x
                (RTSing b y)
                y
                (MapRTRel a b eqB x (RTSing b y) (GeomTransposeRel a b appA appB eqB kA sA kB sB gamma eps x eqX y eqY relH) gamma)
                ( RTComp
                    b
                    appB
                    kB
                    sB
                    (RTSing b y)
                    (RTSing b y)
                    y
                    (DirectEpsRel a b appB eqB kB sB gamma eps y eqY)
                    ( RTComp
                        b
                        appB
                        kB
                        sB
                        (RTSing b y)
                        (RTPair (RTSing b y) RTUnit)
                        y
                        (RTPairRel b appB kB sB (RTSing b y) (RTSing b y) RTUnit (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY) (RTBangRel b (RTSing b y) (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY)))
                        (RTEvalRel b appB eqB kB sB RTUnit y (RTTermEq b) eqY)
                    )
                )
            )
            relH
        ) ->
        -- | Adjunction eta law: @(F^*(K) ; eps_Y)^# = K@.
        ( forall (x :: Type) (eqX :: x -> x -> a -> Type) (y :: Type) (eqY :: y -> y -> b -> Type) (relK :: x -> RTSing b y -> a -> Type).
          RTSet b appB eqB y eqY ->
          RTMor a appA eqA x eqX (RTSing b y) (DirectRel a b appB gamma eps (RTSing b y) (RTSing b y) (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY)) relK ->
          RTMorEq
            a
            appA
            x
            (RTSing b y)
            ( GeomTransposeRel
                a
                b
                appA
                appB
                eqB
                kA
                sA
                kB
                sB
                gamma
                eps
                x
                eqX
                y
                eqY
                ( RTComp
                    b
                    appB
                    kB
                    sB
                    x
                    (RTSing b y)
                    y
                    (MapRTRel a b eqB x (RTSing b y) relK gamma)
                    ( RTComp
                        b
                        appB
                        kB
                        sB
                        (RTSing b y)
                        (RTSing b y)
                        y
                        (DirectEpsRel a b appB eqB kB sB gamma eps y eqY)
                        ( RTComp
                            b
                            appB
                            kB
                            sB
                            (RTSing b y)
                            (RTPair (RTSing b y) RTUnit)
                            y
                            (RTPairRel b appB kB sB (RTSing b y) (RTSing b y) RTUnit (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY) (RTBangRel b (RTSing b y) (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY)))
                            (RTEvalRel b appB eqB kB sB RTUnit y (RTTermEq b) eqY)
                        )
                    )
                )
            )
            relK
        ) ->
        -- | Transpose congruence: @H1 = H2 -> H1^# = H2^#@.
        ( forall (x :: Type) (eqX :: x -> x -> a -> Type) (y :: Type) (eqY :: y -> y -> b -> Type) (relH1 :: x -> y -> b -> Type) (relH2 :: x -> y -> b -> Type).
          RTSet a appA eqA x eqX ->
          RTMor b appB eqB x (MapRTRel a b eqB x x eqX gamma) y eqY relH1 ->
          RTMor b appB eqB x (MapRTRel a b eqB x x eqX gamma) y eqY relH2 ->
          RTMorEq b appB x y relH1 relH2 ->
          RTMorEq
            a
            appA
            x
            (RTSing b y)
            (GeomTransposeRel a b appA appB eqB kA sA kB sB gamma eps x eqX y eqY relH1)
            (GeomTransposeRel a b appA appB eqB kA sA kB sB gamma eps x eqX y eqY relH2)
        ) ->
        RTGeometricMorphism a b appA eqA kA sA appB eqB kB sB gamma eps

{- | Faber and van Oosten (arXiv:1408.3984, Theorem 1.5 and Theorem 1.6):
every computationally dense applicative morphism @gamma : A -> B@ induces a
geometric morphism @RT(B) -> RT(A)@ whose inverse image @RT(gamma)@ preserves
all finite limits.
See Note [Geometric morphisms from computational density].
-}
compDenseGeometricMorphism ::
    forall
        (a :: Type)
        (b :: Type)
        {m :: Matchability}
        {n :: Matchability}
        (appA :: a %m -> a %m -> a)
        (eqA :: a -> a -> Type)
        (appB :: b %n -> b %n -> b)
        (eqB :: b -> b -> Type)
        (gamma :: a -> b -> Type).
    foreach (kA :: a) (sA :: a) (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra a appA kA sA eqA ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    ApplicativeMorphism a b appA eqA appB eqB gamma ->
    CompDense a b appB eqB gamma ->
    Exists (RTGeometricMorphism a b appA eqA kA sA appB eqB kB sB gamma)
compDenseGeometricMorphism kA sA kB sB caA caB am@(MkApplicativeMorphism _ closedA _ _) (MkExists rDec (MkCompDenseBy densePre)) =
    case mkPairOps kA sA caA of
        poA@(MkPairOps _ _ pFstA lFstA pSndA lSndA _ _ _) ->
            case mkAMApp1C caB am pFstA of
                MkAMApp1C cFst hCFst -> case mkAMApp1C caB am pSndA of
                    MkAMApp1C cSnd hCSnd -> case mkCompC kB sB caB rDec cFst of
                        MkCompC dF lDF -> case mkS1C sB caB dF cSnd of
                            MkS1C eps lEps ->
                                let dOps =
                                        MkDenseOps
                                            poA
                                            densePre
                                            (\ra c g -> case caApply caA pFstA ra of Reveal pfa Refl -> case p1Of kA caA ra of Reveal p1r Refl -> case caApply caB cFst c of Reveal cf Refl -> closedA pfa p1r cf (lFstA ra) (hCFst ra c g))
                                            (\ra c g -> case caApply caA pSndA ra of Reveal psa Refl -> case p2Of kA sA caA ra of Reveal p2r Refl -> case caApply caB cSnd c of Reveal cs Refl -> closedA psa p2r cs (lSndA ra) (hCSnd ra c g))
                                            ( \c -> case caApply caB cFst c of
                                                Reveal cf Refl -> case caApply caB rDec cf of
                                                    Reveal rdcf Refl -> case caApply caB cSnd c of
                                                        Reveal cs Refl -> useS1 caB cSnd c rdcf (lEps c) (lDF c) (caRefl caB cs)
                                            )
                                 in MkExists
                                        eps
                                        ( MkRTGeometricMorphism
                                            (rtMapObj kB sB caA caB am)
                                            (rtMapMor kB sB caA caB am)
                                            (rtMapPreservesTermIso kA sA kB sB caA caB am)
                                            (rtMapPreservesProdIso kA sA kB sB caA caB am)
                                            (rtMapPreservesEqIso kA sA kB sB caA caB am)
                                            (rtMapPreservesPbIso kA sA kB sB caA caB am)
                                            (rtDirObj kA sA kB sB caA caB am cFst cSnd eps dOps)
                                            (rtGeomCounit kA sA kB sB caA caB am cFst cSnd eps dOps)
                                            (rtGeomTranspose kA sA kB sB caA caB am cFst cSnd eps dOps)
                                            (rtGeomAdjBeta kA sA kB sB caA caB am cFst cSnd eps dOps)
                                            (rtGeomAdjEta kA sA kB sB caA caB am cFst cSnd eps dOps)
                                            (rtGeomTransposeCong kA sA kB sB caA caB am cFst cSnd eps dOps)
                                        )

-- ---------------------------------------------------------------------------
-- 5. Regular direct image comparison for PCA adjunctions (Corollary 1.12)
-- ---------------------------------------------------------------------------

{- | Faber and van Oosten (arXiv:1408.3984, Corollary 1.12): when
@gamma -| delta@ in @PCA@, the direct image @F_*(Y)@ of the geometric morphism
is canonically isomorphic in @RT(A)@ to the finite-limit-preserving functor
@RT(delta)(Y)@.
See Note [Geometric morphisms from computational density].
-}
rtAdjDirIso ::
    forall
        (a :: Type)
        (b :: Type)
        {m :: Matchability}
        {n :: Matchability}
        (appA :: a %m -> a %m -> a)
        (eqA :: a -> a -> Type)
        (appB :: b %n -> b %n -> b)
        (eqB :: b -> b -> Type)
        (gamma :: a -> b -> Type)
        (delta :: b -> a -> Type)
        (eps :: b)
        (y :: Type)
        (eqY :: y -> y -> b -> Type).
    foreach (kA :: a) (sA :: a) (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra a appA kA sA eqA ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    CombAdjunction a b appA eqA appB eqB gamma delta ->
    RTGeometricMorphism a b appA eqA kA sA appB eqB kB sB gamma eps ->
    RTSet b appB eqB y eqY ->
    RTIso
        a
        appA
        eqA
        kA
        sA
        y
        (MapRTRel b a eqA y y eqY delta)
        (RTSing b y)
        (DirectRel a b appB gamma eps (RTSing b y) (RTSing b y) (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY))
        (GeomTransposeRel a b appA appB eqB kA sA kB sB gamma eps y (MapRTRel b a eqA y y eqY delta) y eqY (RTAdjCounitRel a b appB kB sB eqA eqB y eqY gamma delta))
        ( RTComp
            a
            appA
            kA
            sA
            (RTSing b y)
            (RTSing b y)
            y
            (RTAdjUnitRel a b appA kA sA eqA eqB (RTSing b y) (DirectRel a b appB gamma eps (RTSing b y) (RTSing b y) (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY)) gamma delta)
            ( MapRTRel
                b
                a
                eqA
                (RTSing b y)
                y
                ( RTComp
                    b
                    appB
                    kB
                    sB
                    (RTSing b y)
                    (RTSing b y)
                    y
                    (DirectEpsRel a b appB eqB kB sB gamma eps y eqY)
                    ( RTComp
                        b
                        appB
                        kB
                        sB
                        (RTSing b y)
                        (RTPair (RTSing b y) RTUnit)
                        y
                        (RTPairRel b appB kB sB (RTSing b y) (RTSing b y) RTUnit (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY) (RTBangRel b (RTSing b y) (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) eqY)))
                        (RTEvalRel b appB eqB kB sB RTUnit y (RTTermEq b) eqY)
                    )
                )
                delta
            )
        )
rtAdjDirIso kA sA kB sB caA caB adj@(MkCombAdjunction amG amD _ _) (MkRTGeometricMorphism _ _ _ _ _ _ dirObj geomCounit geomTranspose geomBeta geomEta geomTrCong) setY =
    let delY = rtMapObj kA sA caB caA amD setY
        dirY = dirObj setY
        epsAdjY = rtAdjCounit kA sA kB sB caA caB adj setY
        epsGeomY = geomCounit setY
        etaDirY = rtAdjUnit kA sA kB sB caA caB adj dirY
        etaDelY = rtAdjUnit kA sA kB sB caA caB adj delY
        toDir = geomTranspose delY epsAdjY
        delEpsG = rtMapMor kA sA caB caA amD epsGeomY
        fromDir = compRT kA sA caA etaDirY delEpsG
        -- Round trip 1: toDir ; fromDir = id_(RT(delta)(Y))
        rt1 =
            let m1 = compRT kA sA caA toDir fromDir
                m2 = compRT kA sA caA (compRT kA sA caA toDir etaDirY) delEpsG
                m3 = compRT kA sA caA (compRT kA sA caA etaDelY (rtMapMor kA sA caB caA amD (rtMapMor kB sB caA caB amG toDir))) delEpsG
                m4 = compRT kA sA caA etaDelY (compRT kA sA caA (rtMapMor kA sA caB caA amD (rtMapMor kB sB caA caB amG toDir)) delEpsG)
                m5 = compRT kA sA caA etaDelY (rtMapMor kA sA caB caA amD (compRT kB sB caB (rtMapMor kB sB caA caB amG toDir) epsGeomY))
                e12 = rtMorEqSym (rtAssoc kA sA caA toDir etaDirY delEpsG)
                e23 = rtCompCong kA sA caA (compRT kA sA caA toDir etaDirY) (compRT kA sA caA etaDelY (rtMapMor kA sA caB caA amD (rtMapMor kB sB caA caB amG toDir))) delEpsG delEpsG (rtAdjUnitNat kA sA kB sB caA caB adj toDir) (rtMorEqRefl kA sA caA delEpsG)
                e34 = rtAssoc kA sA caA etaDelY (rtMapMor kA sA caB caA amD (rtMapMor kB sB caA caB amG toDir)) delEpsG
                e45 = rtCompCong kA sA caA etaDelY etaDelY (compRT kA sA caA (rtMapMor kA sA caB caA amD (rtMapMor kB sB caA caB amG toDir)) delEpsG) (rtMapMor kA sA caB caA amD (compRT kB sB caB (rtMapMor kB sB caA caB amG toDir) epsGeomY)) (rtMorEqRefl kA sA caA etaDelY) (rtMorEqSym (rtMapComp kB sB kA sA caB caA amD (rtMapMor kB sB caA caB amG toDir) epsGeomY))
                e56 = rtCompCong kA sA caA etaDelY etaDelY (rtMapMor kA sA caB caA amD (compRT kB sB caB (rtMapMor kB sB caA caB amG toDir) epsGeomY)) (rtMapMor kA sA caB caA amD epsAdjY) (rtMorEqRefl kA sA caA etaDelY) (rtMapCong caB caA amD (geomBeta delY epsAdjY))
                e67 = rtAdjTriangle2 kA sA kB sB caA caB adj setY
                idDelY = idRT kA sA caA delY
             in rtMorEqTrans
                    kA
                    sA
                    caA
                    m1
                    idDelY
                    e12
                    ( rtMorEqTrans
                        kA
                        sA
                        caA
                        m2
                        idDelY
                        e23
                        ( rtMorEqTrans
                            kA
                            sA
                            caA
                            m3
                            idDelY
                            e34
                            ( rtMorEqTrans
                                kA
                                sA
                                caA
                                m4
                                idDelY
                                e45
                                (rtMorEqTrans kA sA caA m5 idDelY e56 e67)
                            )
                        )
                    )
        -- Round trip 2: fromDir ; toDir = id_(F_*(Y))
        rt2 =
            let lhs = compRT kA sA caA fromDir toDir
                idDirY = idRT kA sA caA dirY
                invFrom = rtMapMor kB sB caA caB amG fromDir
                invTo = rtMapMor kB sB caA caB amG toDir
                invEtaD = rtMapMor kB sB caA caB amG etaDirY
                invDelE = rtMapMor kB sB caA caB amG delEpsG
                epsAdjInv = rtAdjCounit kA sA kB sB caA caB adj (rtMapObj kB sB caA caB amG dirY)
                -- Show F^*(fromDir ; toDir) ; epsGeomY = F^*(idDirY) ; epsGeomY
                n1 = compRT kB sB caB (rtMapMor kB sB caA caB amG lhs) epsGeomY
                n2 = compRT kB sB caB (compRT kB sB caB invFrom invTo) epsGeomY
                n3 = compRT kB sB caB invFrom (compRT kB sB caB invTo epsGeomY)
                n4 = compRT kB sB caB invFrom epsAdjY
                n5 = compRT kB sB caB (compRT kB sB caB invEtaD invDelE) epsAdjY
                n6 = compRT kB sB caB invEtaD (compRT kB sB caB invDelE epsAdjY)
                n7 = compRT kB sB caB invEtaD (compRT kB sB caB epsAdjInv epsGeomY)
                n8 = compRT kB sB caB (compRT kB sB caB invEtaD epsAdjInv) epsGeomY
                n10 = compRT kB sB caB (rtMapMor kB sB caA caB amG idDirY) epsGeomY
                f12 = rtCompCong kB sB caB (rtMapMor kB sB caA caB amG lhs) (compRT kB sB caB invFrom invTo) epsGeomY epsGeomY (rtMapComp kA sA kB sB caA caB amG fromDir toDir) (rtMorEqRefl kB sB caB epsGeomY)
                f23 = rtAssoc kB sB caB invFrom invTo epsGeomY
                f34 = rtCompCong kB sB caB invFrom invFrom (compRT kB sB caB invTo epsGeomY) epsAdjY (rtMorEqRefl kB sB caB invFrom) (geomBeta delY epsAdjY)
                f45 = rtCompCong kB sB caB invFrom (compRT kB sB caB invEtaD invDelE) epsAdjY epsAdjY (rtMapComp kA sA kB sB caA caB amG etaDirY delEpsG) (rtMorEqRefl kB sB caB epsAdjY)
                f56 = rtAssoc kB sB caB invEtaD invDelE epsAdjY
                f67 = rtCompCong kB sB caB invEtaD invEtaD (compRT kB sB caB invDelE epsAdjY) (compRT kB sB caB epsAdjInv epsGeomY) (rtMorEqRefl kB sB caB invEtaD) (rtAdjCounitNat kA sA kB sB caA caB adj epsGeomY)
                f78 = rtMorEqSym (rtAssoc kB sB caB invEtaD epsAdjInv epsGeomY)
                f89 = rtCompCong kB sB caB (compRT kB sB caB invEtaD epsAdjInv) (idRT kB sB caB (rtMapObj kB sB caA caB amG dirY)) epsGeomY epsGeomY (rtAdjTriangle1 kA sA kB sB caA caB adj dirY) (rtMorEqRefl kB sB caB epsGeomY)
                f910 = rtCompCong kB sB caB (idRT kB sB caB (rtMapObj kB sB caA caB amG dirY)) (rtMapMor kB sB caA caB amG idDirY) epsGeomY epsGeomY (rtMorEqSym (rtMapId kB sB caA caB amG dirY)) (rtMorEqRefl kB sB caB epsGeomY)
                eqN =
                    rtMorEqTrans
                        kB
                        sB
                        caB
                        n1
                        n10
                        f12
                        ( rtMorEqTrans
                            kB
                            sB
                            caB
                            n2
                            n10
                            f23
                            ( rtMorEqTrans
                                kB
                                sB
                                caB
                                n3
                                n10
                                f34
                                ( rtMorEqTrans
                                    kB
                                    sB
                                    caB
                                    n4
                                    n10
                                    f45
                                    ( rtMorEqTrans
                                        kB
                                        sB
                                        caB
                                        n5
                                        n10
                                        f56
                                        ( rtMorEqTrans
                                            kB
                                            sB
                                            caB
                                            n6
                                            n10
                                            f67
                                            ( rtMorEqTrans
                                                kB
                                                sB
                                                caB
                                                n7
                                                n10
                                                f78
                                                (rtMorEqTrans kB sB caB n8 n10 f89 f910)
                                            )
                                        )
                                    )
                                )
                            )
                        )
             in rtMorEqTrans
                    kA
                    sA
                    caA
                    lhs
                    idDirY
                    (rtMorEqSym (geomEta setY lhs))
                    ( rtMorEqTrans
                        kA
                        sA
                        caA
                        (geomTranspose dirY n1)
                        idDirY
                        (geomTrCong dirY n1 n10 eqN)
                        (geomEta setY idDirY)
                    )
     in MkRTIso toDir fromDir rt1 rt2

-- ---------------------------------------------------------------------------
-- 6. Concrete compiler instance: RT({S, K}) -> RT(MicroHs)
-- ---------------------------------------------------------------------------

{- | Geometric morphism @RT({S, K}) -> RT(MicroHs)@ induced by lowering
('skLowering', 'skLoweringDense'). Its inverse image is @RT(skLowering) :
RT(MicroHs) -> RT({S, K})@, preserving all finite limits.
See Note [Geometric morphisms from computational density].
-}
skLoweringGeometricMorphism ::
    Exists
        ( RTGeometricMorphism
            CombTerm
            CombTerm
            CApp
            CombConv
            (CComb CK)
            (CComb CS)
            CApp
            SKEq
            (CComb CK)
            (CComb CS)
            SKEq
        )
skLoweringGeometricMorphism =
    compDenseGeometricMorphism
        (CComb CK)
        (CComb CS)
        (CComb CK)
        (CComb CS)
        combTermIsCombinatoryAlgebra
        skIsCombinatoryAlgebra
        skLowering
        skLoweringDense

{- | Regularity comparison for @RT({S, K}) -> RT(MicroHs)@ (Corollary 1.12):
for every object @Y@ of @RT({S, K})@, the direct image @F_*(Y)@ is canonically
isomorphic in @RT(MicroHs)@ to @RT(skPreimage)(Y)@.
-}
skLoweringDirIso ::
    forall (eps :: CombTerm) (y :: Type) (eqY :: y -> y -> CombTerm -> Type).
    RTGeometricMorphism CombTerm CombTerm CApp CombConv (CComb CK) (CComb CS) CApp SKEq (CComb CK) (CComb CS) SKEq eps ->
    RTSet CombTerm CApp SKEq y eqY ->
    RTIso
        CombTerm
        CApp
        CombConv
        (CComb CK)
        (CComb CS)
        y
        (MapRTRel CombTerm CombTerm CombConv y y eqY SKEq)
        (RTSing CombTerm y)
        (DirectRel CombTerm CombTerm CApp SKEq eps (RTSing CombTerm y) (RTSing CombTerm y) (RTExpEq CombTerm CApp SKEq (CComb CK) (CComb CS) RTUnit y (RTTermEq CombTerm) eqY))
        (GeomTransposeRel CombTerm CombTerm CApp CApp SKEq (CComb CK) (CComb CS) (CComb CK) (CComb CS) SKEq eps y (MapRTRel CombTerm CombTerm CombConv y y eqY SKEq) y eqY (RTAdjCounitRel CombTerm CombTerm CApp (CComb CK) (CComb CS) CombConv SKEq y eqY SKEq SKEq))
        ( RTComp
            CombTerm
            CApp
            (CComb CK)
            (CComb CS)
            (RTSing CombTerm y)
            (RTSing CombTerm y)
            y
            (RTAdjUnitRel CombTerm CombTerm CApp (CComb CK) (CComb CS) CombConv SKEq (RTSing CombTerm y) (DirectRel CombTerm CombTerm CApp SKEq eps (RTSing CombTerm y) (RTSing CombTerm y) (RTExpEq CombTerm CApp SKEq (CComb CK) (CComb CS) RTUnit y (RTTermEq CombTerm) eqY)) SKEq SKEq)
            ( MapRTRel
                CombTerm
                CombTerm
                CombConv
                (RTSing CombTerm y)
                y
                ( RTComp
                    CombTerm
                    CApp
                    (CComb CK)
                    (CComb CS)
                    (RTSing CombTerm y)
                    (RTSing CombTerm y)
                    y
                    (DirectEpsRel CombTerm CombTerm CApp SKEq (CComb CK) (CComb CS) SKEq eps y eqY)
                    ( RTComp
                        CombTerm
                        CApp
                        (CComb CK)
                        (CComb CS)
                        (RTSing CombTerm y)
                        (RTPair (RTSing CombTerm y) RTUnit)
                        y
                        (RTPairRel CombTerm CApp (CComb CK) (CComb CS) (RTSing CombTerm y) (RTSing CombTerm y) RTUnit (RTExpEq CombTerm CApp SKEq (CComb CK) (CComb CS) RTUnit y (RTTermEq CombTerm) eqY) (RTBangRel CombTerm (RTSing CombTerm y) (RTExpEq CombTerm CApp SKEq (CComb CK) (CComb CS) RTUnit y (RTTermEq CombTerm) eqY)))
                        (RTEvalRel CombTerm CApp SKEq (CComb CK) (CComb CS) RTUnit y (RTTermEq CombTerm) eqY)
                    )
                )
                SKEq
            )
        )
skLoweringDirIso gm setY =
    rtAdjDirIso
        (CComb CK)
        (CComb CS)
        (CComb CK)
        (CComb CS)
        combTermIsCombinatoryAlgebra
        skIsCombinatoryAlgebra
        skLoweringAdjunction
        gm
        setY

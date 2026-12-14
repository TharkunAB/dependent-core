{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Longley's correspondence (Slice 14g): every applicative morphism
@gamma : A -> B@ induces a finite-limit-preserving functor
@Asm(gamma) : Asm(A) -> Asm(B)@, every inequality @gamma ≼ delta@ induces
a natural transformation @Asm(gamma) => Asm(delta)@, and every adjunction
@gamma ⊣ delta@ induces unit and counit morphisms on assemblies.

Includes concrete compiler instances for the Slice 14b morphisms
('skLowering', 'skInclusion', 'skPreimage', 'skLoweringAdjunction', and
'skToIotaMorphism').

See Note [Functors between categories of assemblies] and
Note [Upstreaming to dependent-math] in "Data.Algebra.Combinatory.Dependent".
-}
module Data.Realizability.Assembly.Functor.Dependent (
    -- * Induced assembly functor Asm(gamma)
    MapAsmReal (..),
    asmMapObj,
    asmMapMor,
    asmFunctorId,
    asmFunctorComp,
    asmFunctorCong,

    -- * 2-functoriality: AMLe natural transformations and adjunctions
    asmLeNatTrans,
    asmLeNaturality,
    asmIsoInv1,
    asmIsoInv2,
    asmIdTo,
    asmIdFrom,
    asmCompTo,
    asmCompFrom,
    asmAdjUnit,
    asmAdjCounit,

    -- * Finite-limit preservation
    asmPreservesUnitTo,
    asmPreservesUnitFrom,
    asmPreservesProdTo,
    asmPreservesProdFrom,
    asmPreservesProdIso1,
    asmPreservesProdIso2,
    asmPreservesEqTo,
    asmPreservesEqFrom,
    asmPreservesPbTo,
    asmPreservesPbFrom,

    -- * Concrete compiler instances from Slice 14b
    skLoweringAsmObj,
    skLoweringAsmMor,
    skInclusionAsmObj,
    skInclusionAsmMor,
    skPreimageAsmObj,
    skPreimageAsmMor,
    skLoweringAsmUnit,
    skLoweringAsmCounit,
    skToIotaAsmObj,
    skToIotaAsmMor,
) where

import Data.Algebra.Combinatory.Dependent (IsCombinatoryAlgebra (..))
import Data.Algebra.Combinatory.Iota.Dependent (SKIota, iotaIsCombinatoryAlgebra, skToIotaMorphism)
import Data.Algebra.Combinatory.Lowering.Dependent (
    SKEq,
    SKIncl,
    skInclusion,
    skIsCombinatoryAlgebra,
    skLowering,
    skLoweringAdjunction,
    skPreimage,
 )
import Data.Algebra.Combinatory.Morphism.Dependent (
    AMLe,
    AMLeBy (..),
    AMRealizer (..),
    ApplicativeMorphism (..),
    CombAdjunction (..),
    CompRel (..),
    Exists (..),
 )
import Data.Algebra.Combinatory.Term.Dependent (combTermIsCombinatoryAlgebra)
import Data.Combinator.Confluence.Dependent (CombConv)
import Data.Combinator.Dependent (CombTerm (..))
import Data.Combinator.Iota.Dependent (IotaTerm (..))
import Data.Combinator.Iota.Properties.Dependent (IotaStep)
import Data.Kind (Type)
import Data.Realizability.Assembly.Dependent (
    AsmMor (..),
    AsmMorEq (..),
    AsmPair (..),
    AsmUnit (..),
    Assembly (..),
    EqEq (..),
    EqObj,
    EqReal (..),
    IsSetoid (..),
    PbEq (..),
    PbObj,
    PbReal (..),
    PbWitness,
    ProdEq (..),
    ProdReal (..),
    RelTrackedBy (..),
    UnitEq (..),
    UnitReal (..),
    apply2,
    asmMorEqRefl,
    bComb,
    bCombLaw,
    forkComb,
    forkFstLaw,
    forkSndLaw,
    fstComb,
    fstCombLaw,
    iComb,
    iCombLaw,
    pairComb,
    pairFstLaw,
    pairOpComb,
    pairOpCombLaw,
    pairSndLaw,
    sndComb,
    sndCombLaw,
 )
import Data.Relation.Rewriting.Dependent (Conv)
import Data.Type.Equality.Dependent (Inspect (..), Matchability, (:~:) (Refl))

{- Note [Functors between categories of assemblies]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Longley's correspondence connects applicative morphisms @gamma : A -> B@
between combinatory algebras to finite-limit-preserving functors
@Asm(gamma) : Asm(A) -> Asm(B)@ that commute with the underlying setoid
forgetful functors:

  * On objects ('asmMapObj'), @Asm(gamma)(X)@ keeps the carrier setoid
    @(x, eqX)@ and defines realizers in @B@ by 'MapAsmReal': @rb@ realizes
    @v@ when there exist @ra :: a@ and @rb0 :: b@ with @relX v ra@,
    @gamma ra rb0@, and @eqB rb rb0@. Recording @eqB rb rb0@ explicitly
    matches the same subset (since @gamma@ is closed under @eqB@) while
    making backward saturation ('asmSaturated') hold directly via 'caTrans'
    without retaining the erased realizers @r@ and @r'@.
  * On morphisms ('asmMapMor'), @Asm(gamma)(f)@ keeps the exact same
    functional graph @grF@. If @rf :: a@ tracks @f@ in @A@, @rGamma :: b@
    realizes @gamma@, and @bf :: b@ lies in @gamma(rf)@, then
    @appB rGamma bf@ tracks @f@ in @B@. Because the graph does not change,
    functoriality ('asmFunctorId', 'asmFunctorComp', 'asmFunctorCong')
    holds directly.
  * Every preorder witness @s@ for @gamma ≼ delta@ ('AMLe') induces a
    natural transformation @Asm(gamma)(X) -> Asm(delta)(X)@ with underlying
    identity graph @eqX@ tracked by @s@ ('asmLeNatTrans', 'asmLeNaturality').
  * Finite limits are preserved: terminal objects ('asmPreservesUnitTo',
    'asmPreservesUnitFrom'), equalizers ('asmPreservesEqTo',
    'asmPreservesEqFrom'), binary products ('asmPreservesProdTo',
    'asmPreservesProdFrom'), and pullbacks ('asmPreservesPbTo',
    'asmPreservesPbFrom'). The product inverse tracker maps Church pairing
    'pairOpComb' from @A@ through @gamma@ into @B@ via the combinator
    @S (B rGamma (B (rGamma bPairOp) fstB)) sndB@.
-}

-- ---------------------------------------------------------------------------
-- Induced assembly functor Asm(gamma)
-- ---------------------------------------------------------------------------

{- | Realizability relation of @Asm(gamma)(X)@ over @B@: @rb@ realizes @v@
when @rb@ is equivalent to some @rb0@ in @gamma(ra)@ for a realizer @ra@
of @v@ in @X@.
See Note [Functors between categories of assemblies].
-}
type MapAsmReal ::
    forall (a :: Type) (b :: Type) ->
    (b -> b -> Type) ->
    forall (x :: Type) ->
    (x -> a -> Type) ->
    (a -> b -> Type) ->
    x ->
    b ->
    Type
data MapAsmReal a b eqB x relX gamma v rb where
    MkMapAsmReal ::
        forall
            (a :: Type)
            (b :: Type)
            (eqB :: b -> b -> Type)
            (x :: Type)
            (relX :: x -> a -> Type)
            (gamma :: a -> b -> Type)
            (v :: x)
            (rb :: b).
        foreach (ra :: a) (rb0 :: b) ->
        relX v ra ->
        gamma ra rb0 ->
        eqB rb rb0 ->
        MapAsmReal a b eqB x relX gamma v rb

-- | Recover a direct @gamma ra rb@ witness from 'MapAsmReal' when @rb@ is retained.
mapAsmToGamma ::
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
        (gamma :: a -> b -> Type).
    IsCombinatoryAlgebra b appB kB sB eqB ->
    ApplicativeMorphism a b appA eqA appB eqB gamma ->
    foreach (ra :: a) (rb0 :: b) (rb :: b) ->
    gamma ra rb0 ->
    eqB rb rb0 ->
    gamma ra rb
mapAsmToGamma caB (MkApplicativeMorphism _ _ closedB _) ra rb0 rb grb0 eq =
    closedB ra rb0 rb (caSym caB rb eq) grb0

-- | Action of @Asm(gamma)@ on an assembly @X@ over @A@.
asmMapObj ::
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
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type).
    IsCombinatoryAlgebra b appB kB sB eqB ->
    ApplicativeMorphism a b appA eqA appB eqB gamma ->
    Assembly a eqA x eqX relX ->
    Assembly b eqB x eqX (MapAsmReal a b eqB x relX gamma)
asmMapObj caB (MkApplicativeMorphism _ _ _ amTot) asmX =
    MkAssembly
        { asmSetoid = asmSetoid asmX
        , asmInhabited = \v -> case asmInhabited asmX v of
            MkExists ra rva -> case amTot ra of
                MkExists rb0 grb0 -> MkExists rb0 (MkMapAsmReal ra rb0 rva grb0 (caRefl caB rb0))
        , asmSaturated = \_ eq (MkMapAsmReal ra rb0 rva grb0 eq0) ->
            MkMapAsmReal ra rb0 rva grb0 (caTrans caB eq eq0)
        , asmRespectsEq = \v1 v2 eqx (MkMapAsmReal ra rb0 rv1 grb0 eq0) ->
            MkMapAsmReal ra rb0 (asmRespectsEq asmX v1 v2 eqx rv1) grb0 eq0
        }

-- | Action of @Asm(gamma)@ on a morphism @f : X -> Y@ in @Asm(A)@.
asmMapMor ::
    forall
        (a :: Type)
        (b :: Type)
        {m :: Matchability}
        {n :: Matchability}
        (appA :: a %m -> a %m -> a)
        (kA :: a)
        (sA :: a)
        (eqA :: a -> a -> Type)
        (appB :: b %n -> b %n -> b)
        (kB :: b)
        (sB :: b)
        (eqB :: b -> b -> Type)
        (gamma :: a -> b -> Type)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (relY :: y -> a -> Type)
        (grF :: x -> y -> Type).
    IsCombinatoryAlgebra a appA kA sA eqA ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    ApplicativeMorphism a b appA eqA appB eqB gamma ->
    AsmMor a appA x eqX relX y eqY relY grF ->
    AsmMor
        b
        appB
        x
        eqX
        (MapAsmReal a b eqB x relX gamma)
        y
        eqY
        (MapAsmReal a b eqB y relY gamma)
        grF
asmMapMor caA caB am@(MkApplicativeMorphism (MkExists rGam (MkAMRealizer runGam)) _ _ amTot) morF =
    case morTracked morF of
        MkExists rf (MkRelTrackedBy runF) -> case amTot rf of
            MkExists bf gbf -> case caApply caB rGam bf of
                Reveal tr Refl ->
                    MkAsmMor
                        { morTotal = morTotal morF
                        , morFunc = morFunc morF
                        , morClosedY = morClosedY morF
                        , morTracked =
                            MkExists
                                tr
                                ( MkRelTrackedBy
                                    ( \v w rb g (MkMapAsmReal ra rb0 rva grb0 eq0) ->
                                        let grb = mapAsmToGamma caB am ra rb0 rb grb0 eq0
                                         in case caApply caA rf ra of
                                                Reveal rfa Refl -> case caApply caB tr rb of
                                                    Reveal trb Refl ->
                                                        MkMapAsmReal
                                                            rfa
                                                            trb
                                                            (runF v w ra g rva)
                                                            (runGam rf ra bf rb gbf grb)
                                                            (caRefl caB trb)
                                    )
                                )
                        }

-- | Functor identity law: @Asm(gamma)(id_X) ~ id_{Asm(gamma)(X)}@.
asmFunctorId ::
    forall (x :: Type) (eqX :: x -> x -> Type).
    IsSetoid x eqX ->
    AsmMorEq x x eqX eqX eqX
asmFunctorId sx = MkAsmMorEq (\v w1 w2 e1 e2 -> setTrans sx w1 v w2 (setSym sx v w1 e1) e2)

-- | Functor composition law: @Asm(gamma)(f ; g) ~ Asm(gamma)(f) ; Asm(gamma)(g)@.
asmFunctorComp ::
    forall
        (b :: Type)
        {n :: Matchability}
        (appB :: b %n -> b %n -> b)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> b -> Type)
        (y :: Type)
        (z :: Type)
        (eqZ :: z -> z -> Type)
        (relZ :: z -> b -> Type)
        (grF :: x -> y -> Type)
        (grG :: y -> z -> Type).
    IsSetoid x eqX ->
    AsmMor b appB x eqX relX z eqZ relZ (CompRel grF grG) ->
    AsmMorEq x z eqZ (CompRel grF grG) (CompRel grF grG)
asmFunctorComp = asmMorEqRefl

-- | Functor congruence: equal morphisms in @Asm(A)@ map to equal morphisms in @Asm(B)@.
asmFunctorCong ::
    forall (x :: Type) (y :: Type) (eqY :: y -> y -> Type) (grF :: x -> y -> Type) (grG :: x -> y -> Type).
    AsmMorEq x y eqY grF grG ->
    AsmMorEq x y eqY grF grG
asmFunctorCong eq = eq

-- ---------------------------------------------------------------------------
-- 2-functoriality: AMLe natural transformations, composition, and adjunctions
-- ---------------------------------------------------------------------------

-- | Component of the natural transformation @Asm(gamma)(X) -> Asm(delta)(X)@ induced by @gamma ≼ delta@.
asmLeNatTrans ::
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
        (delta :: a -> b -> Type)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type).
    IsCombinatoryAlgebra b appB kB sB eqB ->
    ApplicativeMorphism a b appA eqA appB eqB gamma ->
    AMLe appB gamma delta ->
    Assembly a eqA x eqX relX ->
    AsmMor
        b
        appB
        x
        eqX
        (MapAsmReal a b eqB x relX gamma)
        x
        eqX
        (MapAsmReal a b eqB x relX delta)
        eqX
asmLeNatTrans caB amGam (MkExists tr (MkAMLeBy runLe)) asmX =
    let sx = asmSetoid asmX
     in MkAsmMor
            { morTotal = \v -> MkExists v (setRefl sx v)
            , morFunc = \v1 v2 w1 w2 eq12 e1 e2 -> setTrans sx w1 v1 w2 (setSym sx v1 w1 e1) (setTrans sx v1 v2 w2 eq12 e2)
            , morClosedY = \v w1 w2 eqw e1 -> setTrans sx v w1 w2 e1 eqw
            , morTracked =
                MkExists
                    tr
                    ( MkRelTrackedBy
                        ( \v w rb eqvw (MkMapAsmReal ra rb0 rva grb0 eq0) ->
                            let grb = mapAsmToGamma caB amGam ra rb0 rb grb0 eq0
                             in case caApply caB tr rb of
                                    Reveal trb Refl ->
                                        MkMapAsmReal
                                            ra
                                            trb
                                            (asmRespectsEq asmX v w eqvw rva)
                                            (runLe ra rb grb)
                                            (caRefl caB trb)
                        )
                    )
            }

-- | Naturality square of 'asmLeNatTrans': @eta_X ; Asm(delta)(f) ~ Asm(gamma)(f) ; eta_Y@.
asmLeNaturality ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (relY :: y -> a -> Type)
        (grF :: x -> y -> Type).
    IsSetoid x eqX ->
    IsSetoid y eqY ->
    AsmMor a app x eqX relX y eqY relY grF ->
    AsmMorEq x y eqY (CompRel eqX grF) (CompRel grF eqY)
asmLeNaturality sx sy morF =
    MkAsmMorEq
        ( \v w1 w2 (MkCompRel x1 ex1 fx1) (MkCompRel y2 fy2 ey2) ->
            setTrans sy w1 y2 w2 (morFunc morF x1 v w1 y2 (setSym sx v x1 ex1) fx1 fy2) ey2
        )

-- | First inverse law for 'AMIso': @eta ; etaInv ~ id@.
asmIsoInv1 ::
    forall (x :: Type) (eqX :: x -> x -> Type).
    IsSetoid x eqX ->
    AsmMorEq x x eqX (CompRel eqX eqX) eqX
asmIsoInv1 sx =
    MkAsmMorEq
        (\v w1 w2 (MkCompRel u e1 e2) e3 -> setTrans sx w1 v w2 (setSym sx v w1 (setTrans sx v u w1 e1 e2)) e3)

-- | Second inverse law for 'AMIso': @etaInv ; eta ~ id@.
asmIsoInv2 ::
    forall (x :: Type) (eqX :: x -> x -> Type).
    IsSetoid x eqX ->
    AsmMorEq x x eqX (CompRel eqX eqX) eqX
asmIsoInv2 = asmIsoInv1

-- | Canonical isomorphism @Asm(id_A)(X) -> X@, tracked by @I = S K K@.
asmIdTo ::
    forall
        (a :: Type)
        {m :: Matchability}
        (appA :: a %m -> a %m -> a)
        (eqA :: a -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type).
    foreach (kA :: a) (sA :: a) ->
    IsCombinatoryAlgebra a appA kA sA eqA ->
    Assembly a eqA x eqX relX ->
    AsmMor a appA x eqX (MapAsmReal a a eqA x relX eqA) x eqX relX eqX
asmIdTo kA sA caA asmX =
    let sx = asmSetoid asmX
     in case iComb kA sA caA of
            Reveal i Refl ->
                MkAsmMor
                    { morTotal = \v -> MkExists v (setRefl sx v)
                    , morFunc = \v1 v2 w1 w2 eq12 e1 e2 -> setTrans sx w1 v1 w2 (setSym sx v1 w1 e1) (setTrans sx v1 v2 w2 eq12 e2)
                    , morClosedY = \v w1 w2 eqw e1 -> setTrans sx v w1 w2 e1 eqw
                    , morTracked =
                        MkExists
                            i
                            ( MkRelTrackedBy
                                ( \v w rb eqvw (MkMapAsmReal ra _ rva eqab eq0) ->
                                    let eqr = caTrans caA (iCombLaw kA caA rb) (caTrans caA eq0 (caSym caA ra eqab))
                                     in asmSaturated asmX w eqr (asmRespectsEq asmX v w eqvw rva)
                                )
                            )
                    }

-- | Canonical inverse isomorphism @X -> Asm(id_A)(X)@, tracked by @I = S K K@.
asmIdFrom ::
    forall
        (a :: Type)
        {m :: Matchability}
        (appA :: a %m -> a %m -> a)
        (eqA :: a -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type).
    foreach (kA :: a) (sA :: a) ->
    IsCombinatoryAlgebra a appA kA sA eqA ->
    Assembly a eqA x eqX relX ->
    AsmMor a appA x eqX relX x eqX (MapAsmReal a a eqA x relX eqA) eqX
asmIdFrom kA sA caA asmX =
    let sx = asmSetoid asmX
     in case iComb kA sA caA of
            Reveal i Refl ->
                MkAsmMor
                    { morTotal = \v -> MkExists v (setRefl sx v)
                    , morFunc = \v1 v2 w1 w2 eq12 e1 e2 -> setTrans sx w1 v1 w2 (setSym sx v1 w1 e1) (setTrans sx v1 v2 w2 eq12 e2)
                    , morClosedY = \v w1 w2 eqw e1 -> setTrans sx v w1 w2 e1 eqw
                    , morTracked =
                        MkExists
                            i
                            ( MkRelTrackedBy
                                ( \v w ra eqvw rva ->
                                    MkMapAsmReal ra ra (asmRespectsEq asmX v w eqvw rva) (caRefl caA ra) (iCombLaw kA caA ra)
                                )
                            )
                    }

-- | Canonical isomorphism @Asm(delta . gamma)(X) -> Asm(delta)(Asm(gamma)(X))@, tracked by @I@.
asmCompTo ::
    forall
        (a :: Type)
        (b :: Type)
        (c :: Type)
        {n :: Matchability}
        {p :: Matchability}
        (eqA :: a -> a -> Type)
        (appB :: b %n -> b %n -> b)
        (kB :: b)
        (sB :: b)
        (eqB :: b -> b -> Type)
        (appC :: c %p -> c %p -> c)
        (eqC :: c -> c -> Type)
        (gamma :: a -> b -> Type)
        (delta :: b -> c -> Type)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type).
    foreach (kC :: c) (sC :: c) ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    IsCombinatoryAlgebra c appC kC sC eqC ->
    Assembly a eqA x eqX relX ->
    AsmMor
        c
        appC
        x
        eqX
        (MapAsmReal a c eqC x relX (CompRel gamma delta))
        x
        eqX
        (MapAsmReal b c eqC x (MapAsmReal a b eqB x relX gamma) delta)
        eqX
asmCompTo kC sC caB caC asmX =
    let sx = asmSetoid asmX
     in case iComb kC sC caC of
            Reveal i Refl ->
                MkAsmMor
                    { morTotal = \v -> MkExists v (setRefl sx v)
                    , morFunc = \v1 v2 w1 w2 eq12 e1 e2 -> setTrans sx w1 v1 w2 (setSym sx v1 w1 e1) (setTrans sx v1 v2 w2 eq12 e2)
                    , morClosedY = \v w1 w2 eqw e1 -> setTrans sx v w1 w2 e1 eqw
                    , morTracked =
                        MkExists
                            i
                            ( MkRelTrackedBy
                                ( \v w rc eqvw (MkMapAsmReal ra rc0 rva (MkCompRel rb grb drc0) eq0) ->
                                    MkMapAsmReal
                                        rb
                                        rc0
                                        (MkMapAsmReal ra rb (asmRespectsEq asmX v w eqvw rva) grb (caRefl caB rb))
                                        drc0
                                        (caTrans caC (iCombLaw kC caC rc) eq0)
                                )
                            )
                    }

-- | Canonical inverse isomorphism @Asm(delta)(Asm(gamma)(X)) -> Asm(delta . gamma)(X)@, tracked by @I@.
asmCompFrom ::
    forall
        (a :: Type)
        (b :: Type)
        (c :: Type)
        {m :: Matchability}
        {n :: Matchability}
        {p :: Matchability}
        (appA :: a %m -> a %m -> a)
        (eqA :: a -> a -> Type)
        (appB :: b %n -> b %n -> b)
        (kB :: b)
        (sB :: b)
        (eqB :: b -> b -> Type)
        (appC :: c %p -> c %p -> c)
        (eqC :: c -> c -> Type)
        (gamma :: a -> b -> Type)
        (delta :: b -> c -> Type)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type).
    foreach (kC :: c) (sC :: c) ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    IsCombinatoryAlgebra c appC kC sC eqC ->
    ApplicativeMorphism a b appA eqA appB eqB gamma ->
    Assembly a eqA x eqX relX ->
    AsmMor
        c
        appC
        x
        eqX
        (MapAsmReal b c eqC x (MapAsmReal a b eqB x relX gamma) delta)
        x
        eqX
        (MapAsmReal a c eqC x relX (CompRel gamma delta))
        eqX
asmCompFrom kC sC caB caC amGam asmX =
    let sx = asmSetoid asmX
     in case iComb kC sC caC of
            Reveal i Refl ->
                MkAsmMor
                    { morTotal = \v -> MkExists v (setRefl sx v)
                    , morFunc = \v1 v2 w1 w2 eq12 e1 e2 -> setTrans sx w1 v1 w2 (setSym sx v1 w1 e1) (setTrans sx v1 v2 w2 eq12 e2)
                    , morClosedY = \v w1 w2 eqw e1 -> setTrans sx v w1 w2 e1 eqw
                    , morTracked =
                        MkExists
                            i
                            ( MkRelTrackedBy
                                ( \v w rc eqvw (MkMapAsmReal rb rc0 (MkMapAsmReal ra rb0 rva grb0 eqb) drc0 eqc) ->
                                    let grb = mapAsmToGamma caB amGam ra rb0 rb grb0 eqb
                                     in MkMapAsmReal
                                            ra
                                            rc0
                                            (asmRespectsEq asmX v w eqvw rva)
                                            (MkCompRel rb grb drc0)
                                            (caTrans caC (iCombLaw kC caC rc) eqc)
                                )
                            )
                    }

-- | Unit morphism @X -> Asm(delta)(Asm(gamma)(X))@ induced by an adjunction @gamma ⊣ delta@.
asmAdjUnit ::
    forall
        (a :: Type)
        (b :: Type)
        {m :: Matchability}
        {n :: Matchability}
        (appA :: a %m -> a %m -> a)
        (kA :: a)
        (sA :: a)
        (eqA :: a -> a -> Type)
        (appB :: b %n -> b %n -> b)
        (kB :: b)
        (sB :: b)
        (eqB :: b -> b -> Type)
        (gamma :: a -> b -> Type)
        (delta :: b -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type).
    IsCombinatoryAlgebra a appA kA sA eqA ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    CombAdjunction a b appA eqA appB eqB gamma delta ->
    Assembly a eqA x eqX relX ->
    AsmMor
        a
        appA
        x
        eqX
        relX
        x
        eqX
        (MapAsmReal b a eqA x (MapAsmReal a b eqB x relX gamma) delta)
        eqX
asmAdjUnit caA caB (MkCombAdjunction _ _ (MkExists u (MkAMLeBy runUnit)) _) asmX =
    let sx = asmSetoid asmX
     in MkAsmMor
            { morTotal = \v -> MkExists v (setRefl sx v)
            , morFunc = \v1 v2 w1 w2 eq12 e1 e2 -> setTrans sx w1 v1 w2 (setSym sx v1 w1 e1) (setTrans sx v1 v2 w2 eq12 e2)
            , morClosedY = \v w1 w2 eqw e1 -> setTrans sx v w1 w2 e1 eqw
            , morTracked =
                MkExists
                    u
                    ( MkRelTrackedBy
                        ( \v w ra eqvw rva -> case caApply caA u ra of
                            Reveal ura Refl -> case runUnit ra ra (caRefl caA ra) of
                                MkCompRel rb grb dua ->
                                    MkMapAsmReal
                                        rb
                                        ura
                                        (MkMapAsmReal ra rb (asmRespectsEq asmX v w eqvw rva) grb (caRefl caB rb))
                                        dua
                                        (caRefl caA ura)
                        )
                    )
            }

-- | Counit morphism @Asm(gamma)(Asm(delta)(Y)) -> Y@ induced by an adjunction @gamma ⊣ delta@.
asmAdjCounit ::
    forall
        (a :: Type)
        (b :: Type)
        {m :: Matchability}
        {n :: Matchability}
        (appA :: a %m -> a %m -> a)
        (kA :: a)
        (sA :: a)
        (eqA :: a -> a -> Type)
        (appB :: b %n -> b %n -> b)
        (kB :: b)
        (sB :: b)
        (eqB :: b -> b -> Type)
        (gamma :: a -> b -> Type)
        (delta :: b -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (relY :: y -> b -> Type).
    IsCombinatoryAlgebra a appA kA sA eqA ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    CombAdjunction a b appA eqA appB eqB gamma delta ->
    Assembly b eqB y eqY relY ->
    AsmMor
        b
        appB
        y
        eqY
        (MapAsmReal a b eqB y (MapAsmReal b a eqA y relY delta) gamma)
        y
        eqY
        relY
        eqY
asmAdjCounit caA caB (MkCombAdjunction amGam amDel _ (MkExists c (MkAMLeBy runCounit))) asmY =
    let sy = asmSetoid asmY
     in MkAsmMor
            { morTotal = \v -> MkExists v (setRefl sy v)
            , morFunc = \v1 v2 w1 w2 eq12 e1 e2 -> setTrans sy w1 v1 w2 (setSym sy v1 w1 e1) (setTrans sy v1 v2 w2 eq12 e2)
            , morClosedY = \v w1 w2 eqw e1 -> setTrans sy v w1 w2 e1 eqw
            , morTracked =
                MkExists
                    c
                    ( MkRelTrackedBy
                        ( \v w rb eqvw (MkMapAsmReal ra rb0 (MkMapAsmReal rb1 ra0 rvb1 dr0 eqa) grb0 eqb) ->
                            let dra = mapAsmToGamma caA amDel rb1 ra0 ra dr0 eqa
                                grb = mapAsmToGamma caB amGam ra rb0 rb grb0 eqb
                                eqcb = runCounit rb1 rb (MkCompRel ra dra grb)
                             in asmSaturated asmY w (caSym caB rb1 eqcb) (asmRespectsEq asmY v w eqvw rvb1)
                        )
                    )
            }

-- ---------------------------------------------------------------------------
-- Finite-limit preservation
-- ---------------------------------------------------------------------------

-- | @Asm(gamma)(1) -> 1@, tracked by @I_B@.
asmPreservesUnitTo ::
    forall
        (a :: Type)
        (b :: Type)
        {n :: Matchability}
        (appB :: b %n -> b %n -> b)
        (eqB :: b -> b -> Type)
        (gamma :: a -> b -> Type).
    foreach (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    AsmMor b appB AsmUnit UnitEq (MapAsmReal a b eqB AsmUnit (UnitReal a) gamma) AsmUnit UnitEq (UnitReal b) UnitEq
asmPreservesUnitTo kB sB caB =
    case iComb kB sB caB of
        Reveal i Refl ->
            MkAsmMor
                { morTotal = \_ -> MkExists MkAsmUnit MkUnitEq
                , morFunc = \_ _ _ _ _ _ _ -> MkUnitEq
                , morClosedY = \_ _ _ _ _ -> MkUnitEq
                , morTracked = MkExists i (MkRelTrackedBy (\_ _ _ _ _ -> MkUnitReal))
                }

-- | @1 -> Asm(gamma)(1)@, tracked by @I_B@.
asmPreservesUnitFrom ::
    forall
        (a :: Type)
        (b :: Type)
        {m :: Matchability}
        {n :: Matchability}
        (appA :: a %m -> a %m -> a)
        (eqA :: a -> a -> Type)
        (appB :: b %n -> b %n -> b)
        (sB :: b)
        (eqB :: b -> b -> Type)
        (gamma :: a -> b -> Type).
    foreach (kA :: a) (kB :: b) ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    ApplicativeMorphism a b appA eqA appB eqB gamma ->
    AsmMor b appB AsmUnit UnitEq (UnitReal b) AsmUnit UnitEq (MapAsmReal a b eqB AsmUnit (UnitReal a) gamma) UnitEq
asmPreservesUnitFrom kA kB caB (MkApplicativeMorphism _ _ _ amTot) =
    case amTot kA of
        MkExists bkA gbkA -> case caApply caB kB bkA of
            Reveal constBk Refl ->
                MkAsmMor
                    { morTotal = \_ -> MkExists MkAsmUnit MkUnitEq
                    , morFunc = \_ _ _ _ _ _ _ -> MkUnitEq
                    , morClosedY = \_ _ _ _ _ -> MkUnitEq
                    , morTracked =
                        MkExists
                            constBk
                            ( MkRelTrackedBy
                                ( \_ _ rb _ _ ->
                                    MkMapAsmReal kA bkA MkUnitReal gbkA (caK caB @rb bkA)
                                )
                            )
                    }

-- | Totality helper for 'ProdEq' as an identity morphism graph.
prodEqMorTotal ::
    forall (x :: Type) (eqX :: x -> x -> Type) (y :: Type) (eqY :: y -> y -> Type).
    IsSetoid x eqX ->
    IsSetoid y eqY ->
    foreach (p :: AsmPair x y) ->
    Exists (ProdEq eqX eqY p)
prodEqMorTotal sx sy (MkAsmPair vx vy) = MkExists (MkAsmPair vx vy) (MkProdEq (setRefl sx vx) (setRefl sy vy))

-- | Functionality helper for 'ProdEq' as an identity morphism graph.
prodEqMorFunc ::
    forall (x :: Type) (eqX :: x -> x -> Type) (y :: Type) (eqY :: y -> y -> Type).
    IsSetoid x eqX ->
    IsSetoid y eqY ->
    foreach (p1 :: AsmPair x y) (p2 :: AsmPair x y) (q1 :: AsmPair x y) (q2 :: AsmPair x y) ->
    ProdEq eqX eqY p1 p2 ->
    ProdEq eqX eqY p1 q1 ->
    ProdEq eqX eqY p2 q2 ->
    ProdEq eqX eqY q1 q2
prodEqMorFunc sx sy (MkAsmPair x1 y1) (MkAsmPair x2 y2) (MkAsmPair u1 v1) (MkAsmPair u2 v2) eq12 e1 e2 =
    case eq12 of
        MkProdEq ex ey -> case e1 of
            MkProdEq e1x e1y -> case e2 of
                MkProdEq e2x e2y ->
                    MkProdEq
                        (setTrans sx u1 x1 u2 (setSym sx x1 u1 e1x) (setTrans sx x1 x2 u2 ex e2x))
                        (setTrans sy v1 y1 v2 (setSym sy y1 v1 e1y) (setTrans sy y1 y2 v2 ey e2y))

-- | Closure helper for 'ProdEq' as an identity morphism graph.
prodEqMorClosedY ::
    forall (x :: Type) (eqX :: x -> x -> Type) (y :: Type) (eqY :: y -> y -> Type).
    IsSetoid x eqX ->
    IsSetoid y eqY ->
    foreach (p :: AsmPair x y) (q1 :: AsmPair x y) (q2 :: AsmPair x y) ->
    ProdEq eqX eqY q1 q2 ->
    ProdEq eqX eqY p q1 ->
    ProdEq eqX eqY p q2
prodEqMorClosedY sx sy (MkAsmPair x0 y0) (MkAsmPair u1 v1) (MkAsmPair u2 v2) eqq e1 =
    case eqq of
        MkProdEq ex ey -> case e1 of
            MkProdEq e1x e1y ->
                MkProdEq (setTrans sx x0 u1 u2 e1x ex) (setTrans sy y0 v1 v2 e1y ey)

-- | Tracking helper for 'asmPreservesProdTo'.
prodToTracked ::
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
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (relY :: y -> a -> Type).
    foreach (kA :: a) (sA :: a) (kB :: b) (sB :: b) (fcA :: a) (scA :: a) (rGam :: b) (bFst :: b) (bSnd :: b) (t1 :: b) (t2 :: b) (fk :: b) ->
    t1 :~: appB rGam bFst ->
    t2 :~: appB rGam bSnd ->
    (foreach (ra :: a) -> eqA (appA fcA ra) (appA ra kA)) ->
    (foreach (ra :: a) -> eqA (appA scA ra) (appA ra (appA kA (appA (appA sA kA) kA)))) ->
    (foreach (rb :: b) -> eqB (appB (appB fk rb) kB) (appB t1 rb)) ->
    (foreach (rb :: b) -> eqB (appB (appB fk rb) (appB kB (appB (appB sB kB) kB))) (appB t2 rb)) ->
    IsCombinatoryAlgebra a appA kA sA eqA ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    ApplicativeMorphism a b appA eqA appB eqB gamma ->
    AMRealizer appA appB gamma rGam ->
    gamma fcA bFst ->
    gamma scA bSnd ->
    Assembly a eqA x eqX relX ->
    Assembly a eqA y eqY relY ->
    foreach (p :: AsmPair x y) (q :: AsmPair x y) (rb :: b) ->
    ProdEq eqX eqY p q ->
    MapAsmReal a b eqB (AsmPair x y) (ProdReal a appA kA sA x relX y relY) gamma p rb ->
    ProdReal b appB kB sB x (MapAsmReal a b eqB x relX gamma) y (MapAsmReal a b eqB y relY gamma) q (appB fk rb)
prodToTracked _ _ _ _ fcA scA _ bFst bSnd t1 t2 _ Refl Refl lawFstA lawSndA lawFstB lawSndB caA caB am (MkAMRealizer runGam) gFst gSnd asmX asmY (MkAsmPair x0 y0) (MkAsmPair u0 v0) rb ep (MkMapAsmReal ra rb0 pr grb0 eq0) =
    case ep of
        MkProdEq ex ey -> case pr of
            MkProdReal px py ->
                let grb = mapAsmToGamma caB am ra rb0 rb grb0 eq0
                 in case caApply caA fcA ra of
                        Reveal fcaRa Refl -> case caApply caA scA ra of
                            Reveal scaRa Refl -> case caApply caB t1 rb of
                                Reveal t1rb Refl -> case caApply caB t2 rb of
                                    Reveal t2rb Refl ->
                                        let px' = asmSaturated asmX u0 (lawFstA ra) (asmRespectsEq asmX x0 u0 ex px)
                                            py' = asmSaturated asmY v0 (lawSndA ra) (asmRespectsEq asmY y0 v0 ey py)
                                         in MkProdReal
                                                (MkMapAsmReal fcaRa t1rb px' (runGam fcA ra bFst rb gFst grb) (lawFstB rb))
                                                (MkMapAsmReal scaRa t2rb py' (runGam scA ra bSnd rb gSnd grb) (lawSndB rb))

-- | Forward product comparison @Asm(gamma)(X × Y) -> Asm(gamma)(X) × Asm(gamma)(Y)@.
asmPreservesProdTo ::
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
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (relY :: y -> a -> Type).
    foreach (kA :: a) (sA :: a) (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra a appA kA sA eqA ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    ApplicativeMorphism a b appA eqA appB eqB gamma ->
    Assembly a eqA x eqX relX ->
    Assembly a eqA y eqY relY ->
    AsmMor
        b
        appB
        (AsmPair x y)
        (ProdEq eqX eqY)
        (MapAsmReal a b eqB (AsmPair x y) (ProdReal a appA kA sA x relX y relY) gamma)
        (AsmPair x y)
        (ProdEq eqX eqY)
        (ProdReal b appB kB sB x (MapAsmReal a b eqB x relX gamma) y (MapAsmReal a b eqB y relY gamma))
        (ProdEq eqX eqY)
asmPreservesProdTo kA sA kB sB caA caB am@(MkApplicativeMorphism (MkExists rGam amR) _ _ amTot) asmX asmY =
    let sx = asmSetoid asmX
        sy = asmSetoid asmY
     in case fstComb kA sA caA of
            Reveal fcA Refl -> case sndComb kA sA caA of
                Reveal scA Refl -> case amTot fcA of
                    MkExists bFst gFst -> case amTot scA of
                        MkExists bSnd gSnd -> case caApply caB rGam bFst of
                            Reveal t1 Refl -> case caApply caB rGam bSnd of
                                Reveal t2 Refl -> case forkComb kB sB caB t1 t2 of
                                    Reveal fk Refl ->
                                        MkAsmMor
                                            { morTotal = prodEqMorTotal sx sy
                                            , morFunc = prodEqMorFunc sx sy
                                            , morClosedY = prodEqMorClosedY sx sy
                                            , morTracked =
                                                MkExists
                                                    fk
                                                    ( MkRelTrackedBy
                                                        ( prodToTracked
                                                            kA
                                                            sA
                                                            kB
                                                            sB
                                                            fcA
                                                            scA
                                                            rGam
                                                            bFst
                                                            bSnd
                                                            t1
                                                            t2
                                                            fk
                                                            Refl
                                                            Refl
                                                            (fstCombLaw kA sA caA)
                                                            (sndCombLaw kA sA caA)
                                                            (forkFstLaw kB sB caB t1 t2)
                                                            (forkSndLaw kB sB caB t1 t2)
                                                            caA
                                                            caB
                                                            am
                                                            amR
                                                            gFst
                                                            gSnd
                                                            asmX
                                                            asmY
                                                        )
                                                    )
                                            }

-- | Tracking helper for 'asmPreservesProdFrom'.
prodFromTracked ::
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
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (relY :: y -> a -> Type).
    foreach (kA :: a) (sA :: a) (kB :: b) (sB :: b) (popA :: a) (rGam :: b) (bPop :: b) (g1 :: b) (tr :: b) ->
    g1 :~: appB rGam bPop ->
    ( foreach (rx :: a) (ry :: a) ->
      eqA (appA (appA popA rx) ry) (appA (appA sA (appA (appA sA (appA (appA sA kA) kA)) (appA kA rx))) (appA kA ry))
    ) ->
    ( foreach (rp :: b) ->
      eqB (appB tr rp) (appB (appB rGam (appB g1 (appB rp kB))) (appB rp (appB kB (appB (appB sB kB) kB))))
    ) ->
    IsCombinatoryAlgebra a appA kA sA eqA ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    ApplicativeMorphism a b appA eqA appB eqB gamma ->
    AMRealizer appA appB gamma rGam ->
    gamma popA bPop ->
    Assembly a eqA x eqX relX ->
    Assembly a eqA y eqY relY ->
    foreach (p :: AsmPair x y) (q :: AsmPair x y) (rp :: b) ->
    ProdEq eqX eqY p q ->
    ProdReal b appB kB sB x (MapAsmReal a b eqB x relX gamma) y (MapAsmReal a b eqB y relY gamma) p rp ->
    MapAsmReal a b eqB (AsmPair x y) (ProdReal a appA kA sA x relX y relY) gamma q (appB tr rp)
prodFromTracked kA sA kB sB popA rGam bPop g1 _ Refl lawPop lawTr caA caB am@(MkApplicativeMorphism _ closedA _ _) (MkAMRealizer runGam) gPop asmX asmY (MkAsmPair x0 y0) (MkAsmPair u0 v0) rp ep pr =
    case ep of
        MkProdEq ex ey -> case pr of
            MkProdReal (MkMapAsmReal rx rbx0 rvx grx0 eqx0) (MkMapAsmReal ry rby0 rvy gry0 eqy0) ->
                case iComb kB sB caB of
                    Reveal iB Refl -> case caApply caB kB iB of
                        Reveal kiB Refl -> case caApply caB rp kB of
                            Reveal rpk Refl -> case caApply caB rp kiB of
                                Reveal rpki Refl -> case caApply caB g1 rpk of
                                    Reveal g1rpk Refl -> case caApply caB rGam g1rpk of
                                        Reveal rg1rpk Refl -> case caApply caB rg1rpk rpki of
                                            Reveal targetB Refl -> case caApply caA popA rx of
                                                Reveal popRx Refl -> case caApply caA popRx ry of
                                                    Reveal popRxRy Refl -> case pairComb kA sA caA rx ry of
                                                        Reveal prA Refl ->
                                                            let grx = mapAsmToGamma caB am rx rbx0 rpk grx0 eqx0
                                                                gry = mapAsmToGamma caB am ry rby0 rpki gry0 eqy0
                                                                gStep1 = runGam popA rx bPop rpk gPop grx
                                                                gStep2 = runGam popRx ry g1rpk rpki gStep1 gry
                                                                gPair = closedA popRxRy prA targetB (lawPop rx ry) gStep2
                                                                pRealA =
                                                                    MkProdReal
                                                                        (asmSaturated asmX u0 (pairFstLaw kA sA caA rx ry) (asmRespectsEq asmX x0 u0 ex rvx))
                                                                        (asmSaturated asmY v0 (pairSndLaw kA sA caA rx ry) (asmRespectsEq asmY y0 v0 ey rvy))
                                                             in MkMapAsmReal prA targetB pRealA gPair (lawTr rp)

-- | Inverse product comparison @Asm(gamma)(X) × Asm(gamma)(Y) -> Asm(gamma)(X × Y)@.
asmPreservesProdFrom ::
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
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (relY :: y -> a -> Type).
    foreach (kA :: a) (sA :: a) (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra a appA kA sA eqA ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    ApplicativeMorphism a b appA eqA appB eqB gamma ->
    Assembly a eqA x eqX relX ->
    Assembly a eqA y eqY relY ->
    AsmMor
        b
        appB
        (AsmPair x y)
        (ProdEq eqX eqY)
        (ProdReal b appB kB sB x (MapAsmReal a b eqB x relX gamma) y (MapAsmReal a b eqB y relY gamma))
        (AsmPair x y)
        (ProdEq eqX eqY)
        (MapAsmReal a b eqB (AsmPair x y) (ProdReal a appA kA sA x relX y relY) gamma)
        (ProdEq eqX eqY)
asmPreservesProdFrom kA sA kB sB caA caB am@(MkApplicativeMorphism (MkExists rGam amR) _ _ amTot) asmX asmY =
    let sx = asmSetoid asmX
        sy = asmSetoid asmY
     in case pairOpComb kA sA caA of
            Reveal popA Refl -> case amTot popA of
                MkExists bPop gPop -> case caApply caB rGam bPop of
                    Reveal g1 Refl -> case fstComb kB sB caB of
                        Reveal fcB Refl -> case sndComb kB sB caB of
                            Reveal scB Refl -> case bComb kB sB caB g1 fcB of
                                Reveal bf1 Refl -> case bComb kB sB caB rGam bf1 of
                                    Reveal bf2 Refl -> case apply2 caB sB bf2 scB of
                                        Reveal tr Refl ->
                                            MkAsmMor
                                                { morTotal = prodEqMorTotal sx sy
                                                , morFunc = prodEqMorFunc sx sy
                                                , morClosedY = prodEqMorClosedY sx sy
                                                , morTracked =
                                                    MkExists
                                                        tr
                                                        ( MkRelTrackedBy
                                                            ( prodFromTracked
                                                                kA
                                                                sA
                                                                kB
                                                                sB
                                                                popA
                                                                rGam
                                                                bPop
                                                                g1
                                                                tr
                                                                Refl
                                                                (pairOpCombLaw kA sA caA)
                                                                ( \rp -> case caApply caB scB rp of
                                                                    Reveal scBrp Refl -> case caApply caB rp kB of
                                                                        Reveal rpk Refl -> case caApply caB g1 rpk of
                                                                            Reveal g1rpk Refl -> case caApply caB rGam g1rpk of
                                                                                Reveal rg1rpk Refl ->
                                                                                    let eqBf2 =
                                                                                            caTrans
                                                                                                caB
                                                                                                (bCombLaw kB caB rGam bf1 rp)
                                                                                                (caAppR caB rGam (caTrans caB (bCombLaw kB caB g1 fcB rp) (caAppR caB g1 (fstCombLaw kB sB caB rp))))
                                                                                     in caTrans
                                                                                            caB
                                                                                            (caS caB bf2 scB rp)
                                                                                            (caTrans caB (caAppL caB scBrp eqBf2) (caAppR caB rg1rpk (sndCombLaw kB sB caB rp)))
                                                                )
                                                                caA
                                                                caB
                                                                am
                                                                amR
                                                                gPop
                                                                asmX
                                                                asmY
                                                            )
                                                        )
                                                }

-- | First product-preservation isomorphism law: @prodTo ; prodFrom ~ id@.
asmPreservesProdIso1 ::
    forall (x :: Type) (eqX :: x -> x -> Type) (y :: Type) (eqY :: y -> y -> Type).
    IsSetoid x eqX ->
    IsSetoid y eqY ->
    AsmMorEq (AsmPair x y) (AsmPair x y) (ProdEq eqX eqY) (CompRel (ProdEq eqX eqY) (ProdEq eqX eqY)) (ProdEq eqX eqY)
asmPreservesProdIso1 sx sy =
    MkAsmMorEq
        ( \p q1 q2 (MkCompRel r e1 e2) e3 -> case p of
            MkAsmPair x0 y0 -> case q1 of
                MkAsmPair u1 v1 -> case q2 of
                    MkAsmPair u2 v2 -> case r of
                        MkAsmPair rx ry -> case e1 of
                            MkProdEq e1x e1y -> case e2 of
                                MkProdEq e2x e2y -> case e3 of
                                    MkProdEq e3x e3y ->
                                        MkProdEq
                                            (setTrans sx u1 x0 u2 (setSym sx x0 u1 (setTrans sx x0 rx u1 e1x e2x)) e3x)
                                            (setTrans sy v1 y0 v2 (setSym sy y0 v1 (setTrans sy y0 ry v1 e1y e2y)) e3y)
        )

-- | Second product-preservation isomorphism law: @prodFrom ; prodTo ~ id@.
asmPreservesProdIso2 ::
    forall (x :: Type) (eqX :: x -> x -> Type) (y :: Type) (eqY :: y -> y -> Type).
    IsSetoid x eqX ->
    IsSetoid y eqY ->
    AsmMorEq (AsmPair x y) (AsmPair x y) (ProdEq eqX eqY) (CompRel (ProdEq eqX eqY) (ProdEq eqX eqY)) (ProdEq eqX eqY)
asmPreservesProdIso2 = asmPreservesProdIso1

-- | Totality helper for 'EqEq' as an identity morphism graph.
eqEqMorTotal ::
    forall (x :: Type) (y :: Type) (eqX :: x -> x -> Type) (eqY :: y -> y -> Type) (grF :: x -> y -> Type) (grG :: x -> y -> Type).
    IsSetoid x eqX ->
    foreach (e :: EqObj x y eqY grF grG) ->
    Exists (EqEq x y eqX eqY grF grG e)
eqEqMorTotal sx (MkExists v w) = MkExists (MkExists v w) (MkEqEq (setRefl sx v))

-- | Functionality helper for 'EqEq' as an identity morphism graph.
eqEqMorFunc ::
    forall (x :: Type) (y :: Type) (eqX :: x -> x -> Type) (eqY :: y -> y -> Type) (grF :: x -> y -> Type) (grG :: x -> y -> Type).
    IsSetoid x eqX ->
    foreach (e1 :: EqObj x y eqY grF grG) (e2 :: EqObj x y eqY grF grG) (u1 :: EqObj x y eqY grF grG) (u2 :: EqObj x y eqY grF grG) ->
    EqEq x y eqX eqY grF grG e1 e2 ->
    EqEq x y eqX eqY grF grG e1 u1 ->
    EqEq x y eqX eqY grF grG e2 u2 ->
    EqEq x y eqX eqY grF grG u1 u2
eqEqMorFunc sx (MkExists v1 _) (MkExists v2 _) (MkExists w1 _) (MkExists w2 _) eq12 f1 f2 =
    case eq12 of
        MkEqEq ex -> case f1 of
            MkEqEq e1x -> case f2 of
                MkEqEq e2x -> MkEqEq (setTrans sx w1 v1 w2 (setSym sx v1 w1 e1x) (setTrans sx v1 v2 w2 ex e2x))

-- | Closure helper for 'EqEq' as an identity morphism graph.
eqEqMorClosedY ::
    forall (x :: Type) (y :: Type) (eqX :: x -> x -> Type) (eqY :: y -> y -> Type) (grF :: x -> y -> Type) (grG :: x -> y -> Type).
    IsSetoid x eqX ->
    foreach (e0 :: EqObj x y eqY grF grG) (u1 :: EqObj x y eqY grF grG) (u2 :: EqObj x y eqY grF grG) ->
    EqEq x y eqX eqY grF grG u1 u2 ->
    EqEq x y eqX eqY grF grG e0 u1 ->
    EqEq x y eqX eqY grF grG e0 u2
eqEqMorClosedY sx (MkExists v0 _) (MkExists w1 _) (MkExists w2 _) eqq f1 =
    case eqq of
        MkEqEq ex -> case f1 of
            MkEqEq e1x -> MkEqEq (setTrans sx v0 w1 w2 e1x ex)

-- | Tracking helper for 'asmPreservesEqTo'.
eqToTracked ::
    forall
        (a :: Type)
        (b :: Type)
        {n :: Matchability}
        (appB :: b %n -> b %n -> b)
        (eqA :: a -> a -> Type)
        (eqB :: b -> b -> Type)
        (gamma :: a -> b -> Type)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (grF :: x -> y -> Type)
        (grG :: x -> y -> Type).
    foreach (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    Assembly a eqA x eqX relX ->
    foreach (e0 :: EqObj x y eqY grF grG) (u0 :: EqObj x y eqY grF grG) (rb :: b) ->
    EqEq x y eqX eqY grF grG e0 u0 ->
    MapAsmReal a b eqB (EqObj x y eqY grF grG) (EqReal a x y relX eqY grF grG) gamma e0 rb ->
    EqReal b x y (MapAsmReal a b eqB x relX gamma) eqY grF grG u0 (appB (appB (appB sB kB) kB) rb)
eqToTracked kB _ caB asmX (MkExists v0 _) (MkExists w0 _) rb eq (MkMapAsmReal ra rb0 er grb0 eq0) =
    case eq of
        MkEqEq ex -> case er of
            MkEqReal rv0 ->
                MkEqReal
                    ( MkMapAsmReal
                        ra
                        rb0
                        (asmRespectsEq asmX v0 w0 ex rv0)
                        grb0
                        (caTrans caB (iCombLaw kB caB rb) eq0)
                    )

-- | Tracking helper for 'asmPreservesEqFrom'.
eqFromTracked ::
    forall
        (a :: Type)
        (b :: Type)
        {n :: Matchability}
        (appB :: b %n -> b %n -> b)
        (eqA :: a -> a -> Type)
        (eqB :: b -> b -> Type)
        (gamma :: a -> b -> Type)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (grF :: x -> y -> Type)
        (grG :: x -> y -> Type).
    foreach (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    Assembly a eqA x eqX relX ->
    foreach (e0 :: EqObj x y eqY grF grG) (u0 :: EqObj x y eqY grF grG) (rb :: b) ->
    EqEq x y eqX eqY grF grG e0 u0 ->
    EqReal b x y (MapAsmReal a b eqB x relX gamma) eqY grF grG e0 rb ->
    MapAsmReal a b eqB (EqObj x y eqY grF grG) (EqReal a x y relX eqY grF grG) gamma u0 (appB (appB (appB sB kB) kB) rb)
eqFromTracked kB _ caB asmX (MkExists v0 _) (MkExists w0 _) rb eq er =
    case eq of
        MkEqEq ex -> case er of
            MkEqReal (MkMapAsmReal ra rb0 rv0 grb0 eq0) ->
                MkMapAsmReal
                    ra
                    rb0
                    (MkEqReal (asmRespectsEq asmX v0 w0 ex rv0))
                    grb0
                    (caTrans caB (iCombLaw kB caB rb) eq0)

-- | Equalizer preservation forward isomorphism @Asm(gamma)(Eq(f, g)) -> Eq(Asm(gamma)(f), Asm(gamma)(g))@.
asmPreservesEqTo ::
    forall
        (a :: Type)
        (b :: Type)
        {n :: Matchability}
        (appB :: b %n -> b %n -> b)
        (eqA :: a -> a -> Type)
        (eqB :: b -> b -> Type)
        (gamma :: a -> b -> Type)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (grF :: x -> y -> Type)
        (grG :: x -> y -> Type).
    foreach (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    Assembly a eqA x eqX relX ->
    AsmMor
        b
        appB
        (EqObj x y eqY grF grG)
        (EqEq x y eqX eqY grF grG)
        (MapAsmReal a b eqB (EqObj x y eqY grF grG) (EqReal a x y relX eqY grF grG) gamma)
        (EqObj x y eqY grF grG)
        (EqEq x y eqX eqY grF grG)
        (EqReal b x y (MapAsmReal a b eqB x relX gamma) eqY grF grG)
        (EqEq x y eqX eqY grF grG)
asmPreservesEqTo kB sB caB asmX =
    let sx = asmSetoid asmX
     in case iComb kB sB caB of
            Reveal i Refl ->
                MkAsmMor
                    { morTotal = eqEqMorTotal sx
                    , morFunc = eqEqMorFunc sx
                    , morClosedY = eqEqMorClosedY sx
                    , morTracked = MkExists i (MkRelTrackedBy (eqToTracked kB sB caB asmX))
                    }

-- | Equalizer preservation inverse isomorphism @Eq(Asm(gamma)(f), Asm(gamma)(g)) -> Asm(gamma)(Eq(f, g))@.
asmPreservesEqFrom ::
    forall
        (a :: Type)
        (b :: Type)
        {n :: Matchability}
        (appB :: b %n -> b %n -> b)
        (eqA :: a -> a -> Type)
        (eqB :: b -> b -> Type)
        (gamma :: a -> b -> Type)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (grF :: x -> y -> Type)
        (grG :: x -> y -> Type).
    foreach (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    Assembly a eqA x eqX relX ->
    AsmMor
        b
        appB
        (EqObj x y eqY grF grG)
        (EqEq x y eqX eqY grF grG)
        (EqReal b x y (MapAsmReal a b eqB x relX gamma) eqY grF grG)
        (EqObj x y eqY grF grG)
        (EqEq x y eqX eqY grF grG)
        (MapAsmReal a b eqB (EqObj x y eqY grF grG) (EqReal a x y relX eqY grF grG) gamma)
        (EqEq x y eqX eqY grF grG)
asmPreservesEqFrom kB sB caB asmX =
    let sx = asmSetoid asmX
     in case iComb kB sB caB of
            Reveal i Refl ->
                MkAsmMor
                    { morTotal = eqEqMorTotal sx
                    , morFunc = eqEqMorFunc sx
                    , morClosedY = eqEqMorClosedY sx
                    , morTracked = MkExists i (MkRelTrackedBy (eqFromTracked kB sB caB asmX))
                    }

-- | Helper for totality of 'PbEq' on an unpacked pair.
pbEqMorTotalPair ::
    forall (x :: Type) (y :: Type) (z :: Type) (eqX :: x -> x -> Type) (eqY :: y -> y -> Type) (eqZ :: z -> z -> Type) (grF :: x -> z -> Type) (grG :: y -> z -> Type).
    IsSetoid x eqX ->
    IsSetoid y eqY ->
    foreach (p :: AsmPair x y) (w :: PbWitness x y z eqZ grF grG p) ->
    Exists (PbEq x y z eqX eqY eqZ grF grG (MkExists p w))
pbEqMorTotalPair sx sy (MkAsmPair vx vy) w =
    MkExists (MkExists (MkAsmPair vx vy) w) (MkPbEq (MkProdEq (setRefl sx vx) (setRefl sy vy)))

-- | Totality helper for 'PbEq' as an identity morphism graph.
pbEqMorTotal ::
    forall (x :: Type) (y :: Type) (z :: Type) (eqX :: x -> x -> Type) (eqY :: y -> y -> Type) (eqZ :: z -> z -> Type) (grF :: x -> z -> Type) (grG :: y -> z -> Type).
    IsSetoid x eqX ->
    IsSetoid y eqY ->
    foreach (pb :: PbObj x y z eqZ grF grG) ->
    Exists (PbEq x y z eqX eqY eqZ grF grG pb)
pbEqMorTotal sx sy (MkExists p w) = pbEqMorTotalPair sx sy p w

-- | Functionality helper for 'PbEq' as an identity morphism graph.
pbEqMorFunc ::
    forall (x :: Type) (y :: Type) (z :: Type) (eqX :: x -> x -> Type) (eqY :: y -> y -> Type) (eqZ :: z -> z -> Type) (grF :: x -> z -> Type) (grG :: y -> z -> Type).
    IsSetoid x eqX ->
    IsSetoid y eqY ->
    foreach (pb1 :: PbObj x y z eqZ grF grG) (pb2 :: PbObj x y z eqZ grF grG) (q1 :: PbObj x y z eqZ grF grG) (q2 :: PbObj x y z eqZ grF grG) ->
    PbEq x y z eqX eqY eqZ grF grG pb1 pb2 ->
    PbEq x y z eqX eqY eqZ grF grG pb1 q1 ->
    PbEq x y z eqX eqY eqZ grF grG pb2 q2 ->
    PbEq x y z eqX eqY eqZ grF grG q1 q2
pbEqMorFunc sx sy (MkExists p1 _) (MkExists p2 _) (MkExists r1 _) (MkExists r2 _) eq12 f1 f2 =
    case eq12 of
        MkPbEq ep -> case f1 of
            MkPbEq e1 -> case f2 of
                MkPbEq e2 -> MkPbEq (prodEqMorFunc sx sy p1 p2 r1 r2 ep e1 e2)

-- | Closure helper for 'PbEq' as an identity morphism graph.
pbEqMorClosedY ::
    forall (x :: Type) (y :: Type) (z :: Type) (eqX :: x -> x -> Type) (eqY :: y -> y -> Type) (eqZ :: z -> z -> Type) (grF :: x -> z -> Type) (grG :: y -> z -> Type).
    IsSetoid x eqX ->
    IsSetoid y eqY ->
    foreach (pb :: PbObj x y z eqZ grF grG) (q1 :: PbObj x y z eqZ grF grG) (q2 :: PbObj x y z eqZ grF grG) ->
    PbEq x y z eqX eqY eqZ grF grG q1 q2 ->
    PbEq x y z eqX eqY eqZ grF grG pb q1 ->
    PbEq x y z eqX eqY eqZ grF grG pb q2
pbEqMorClosedY sx sy (MkExists p0 _) (MkExists r1 _) (MkExists r2 _) eqq f1 =
    case eqq of
        MkPbEq eq -> case f1 of
            MkPbEq e1 -> MkPbEq (prodEqMorClosedY sx sy p0 r1 r2 eq e1)

-- | Tracking helper for 'asmPreservesPbTo'.
pbToTracked ::
    forall
        (a :: Type)
        (b :: Type)
        {m :: Matchability}
        {n :: Matchability}
        (appA :: a %m -> a %m -> a)
        (kA :: a)
        (sA :: a)
        (appB :: b %n -> b %n -> b)
        (kB :: b)
        (sB :: b)
        (eqB :: b -> b -> Type)
        (gamma :: a -> b -> Type)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (relY :: y -> a -> Type)
        (z :: Type)
        (eqZ :: z -> z -> Type)
        (grF :: x -> z -> Type)
        (grG :: y -> z -> Type)
        (tr :: b).
    RelTrackedBy
        b
        appB
        (AsmPair x y)
        (MapAsmReal a b eqB (AsmPair x y) (ProdReal a appA kA sA x relX y relY) gamma)
        (AsmPair x y)
        (ProdReal b appB kB sB x (MapAsmReal a b eqB x relX gamma) y (MapAsmReal a b eqB y relY gamma))
        (ProdEq eqX eqY)
        tr ->
    foreach (pb :: PbObj x y z eqZ grF grG) (q :: PbObj x y z eqZ grF grG) (rb :: b) ->
    PbEq x y z eqX eqY eqZ grF grG pb q ->
    MapAsmReal a b eqB (PbObj x y z eqZ grF grG) (PbReal a appA kA sA x y z relX relY eqZ grF grG) gamma pb rb ->
    PbReal b appB kB sB x y z (MapAsmReal a b eqB x relX gamma) (MapAsmReal a b eqB y relY gamma) eqZ grF grG q (appB tr rb)
pbToTracked (MkRelTrackedBy runProd) (MkExists p0 _) (MkExists r0 _) rb eq (MkMapAsmReal ra rb0 pr grb0 eq0) =
    case eq of
        MkPbEq ep -> case pr of
            MkPbReal pr0 -> MkPbReal (runProd p0 r0 rb ep (MkMapAsmReal ra rb0 pr0 grb0 eq0))

-- | Tracking helper for 'asmPreservesPbFrom'.
pbFromTracked ::
    forall
        (a :: Type)
        (b :: Type)
        {m :: Matchability}
        {n :: Matchability}
        (appA :: a %m -> a %m -> a)
        (kA :: a)
        (sA :: a)
        (appB :: b %n -> b %n -> b)
        (kB :: b)
        (sB :: b)
        (eqB :: b -> b -> Type)
        (gamma :: a -> b -> Type)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (relY :: y -> a -> Type)
        (z :: Type)
        (eqZ :: z -> z -> Type)
        (grF :: x -> z -> Type)
        (grG :: y -> z -> Type)
        (tr :: b).
    RelTrackedBy
        b
        appB
        (AsmPair x y)
        (ProdReal b appB kB sB x (MapAsmReal a b eqB x relX gamma) y (MapAsmReal a b eqB y relY gamma))
        (AsmPair x y)
        (MapAsmReal a b eqB (AsmPair x y) (ProdReal a appA kA sA x relX y relY) gamma)
        (ProdEq eqX eqY)
        tr ->
    foreach (pb :: PbObj x y z eqZ grF grG) (q :: PbObj x y z eqZ grF grG) (rb :: b) ->
    PbEq x y z eqX eqY eqZ grF grG pb q ->
    PbReal b appB kB sB x y z (MapAsmReal a b eqB x relX gamma) (MapAsmReal a b eqB y relY gamma) eqZ grF grG pb rb ->
    MapAsmReal a b eqB (PbObj x y z eqZ grF grG) (PbReal a appA kA sA x y z relX relY eqZ grF grG) gamma q (appB tr rb)
pbFromTracked (MkRelTrackedBy runProd) (MkExists p0 _) (MkExists r0 _) rb eq pr =
    case eq of
        MkPbEq ep -> case pr of
            MkPbReal pr0 -> case runProd p0 r0 rb ep pr0 of
                MkMapAsmReal ra rb0 prA grb0 eq0 -> MkMapAsmReal ra rb0 (MkPbReal prA) grb0 eq0

-- | Pullback preservation forward isomorphism @Asm(gamma)(Pb(f, g)) -> Pb(Asm(gamma)(f), Asm(gamma)(g))@.
asmPreservesPbTo ::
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
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (relY :: y -> a -> Type)
        (z :: Type)
        (eqZ :: z -> z -> Type)
        (grF :: x -> z -> Type)
        (grG :: y -> z -> Type).
    foreach (kA :: a) (sA :: a) (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra a appA kA sA eqA ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    ApplicativeMorphism a b appA eqA appB eqB gamma ->
    Assembly a eqA x eqX relX ->
    Assembly a eqA y eqY relY ->
    AsmMor
        b
        appB
        (PbObj x y z eqZ grF grG)
        (PbEq x y z eqX eqY eqZ grF grG)
        (MapAsmReal a b eqB (PbObj x y z eqZ grF grG) (PbReal a appA kA sA x y z relX relY eqZ grF grG) gamma)
        (PbObj x y z eqZ grF grG)
        (PbEq x y z eqX eqY eqZ grF grG)
        (PbReal b appB kB sB x y z (MapAsmReal a b eqB x relX gamma) (MapAsmReal a b eqB y relY gamma) eqZ grF grG)
        (PbEq x y z eqX eqY eqZ grF grG)
asmPreservesPbTo kA sA kB sB caA caB am asmX asmY =
    let sx = asmSetoid asmX
        sy = asmSetoid asmY
        prodTo = asmPreservesProdTo kA sA kB sB caA caB am asmX asmY
     in case morTracked prodTo of
            MkExists tr trProd ->
                MkAsmMor
                    { morTotal = pbEqMorTotal sx sy
                    , morFunc = pbEqMorFunc sx sy
                    , morClosedY = pbEqMorClosedY sx sy
                    , morTracked = MkExists tr (MkRelTrackedBy (pbToTracked trProd))
                    }

-- | Pullback preservation inverse isomorphism @Pb(Asm(gamma)(f), Asm(gamma)(g)) -> Asm(gamma)(Pb(f, g))@.
asmPreservesPbFrom ::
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
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (relY :: y -> a -> Type)
        (z :: Type)
        (eqZ :: z -> z -> Type)
        (grF :: x -> z -> Type)
        (grG :: y -> z -> Type).
    foreach (kA :: a) (sA :: a) (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra a appA kA sA eqA ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    ApplicativeMorphism a b appA eqA appB eqB gamma ->
    Assembly a eqA x eqX relX ->
    Assembly a eqA y eqY relY ->
    AsmMor
        b
        appB
        (PbObj x y z eqZ grF grG)
        (PbEq x y z eqX eqY eqZ grF grG)
        (PbReal b appB kB sB x y z (MapAsmReal a b eqB x relX gamma) (MapAsmReal a b eqB y relY gamma) eqZ grF grG)
        (PbObj x y z eqZ grF grG)
        (PbEq x y z eqX eqY eqZ grF grG)
        (MapAsmReal a b eqB (PbObj x y z eqZ grF grG) (PbReal a appA kA sA x y z relX relY eqZ grF grG) gamma)
        (PbEq x y z eqX eqY eqZ grF grG)
asmPreservesPbFrom kA sA kB sB caA caB am asmX asmY =
    let sx = asmSetoid asmX
        sy = asmSetoid asmY
        prodFrom = asmPreservesProdFrom kA sA kB sB caA caB am asmX asmY
     in case morTracked prodFrom of
            MkExists tr trProd ->
                MkAsmMor
                    { morTotal = pbEqMorTotal sx sy
                    , morFunc = pbEqMorFunc sx sy
                    , morClosedY = pbEqMorClosedY sx sy
                    , morTracked = MkExists tr (MkRelTrackedBy (pbFromTracked trProd))
                    }

-- ---------------------------------------------------------------------------
-- Concrete compiler instances from Slice 14b
-- ---------------------------------------------------------------------------

-- | Induced functor @Asm(skLowering)@ on objects: @Asm(CombTerm) -> Asm({S, K})@.
skLoweringAsmObj ::
    forall (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> CombTerm -> Type).
    Assembly CombTerm CombConv x eqX relX ->
    Assembly CombTerm SKEq x eqX (MapAsmReal CombTerm CombTerm SKEq x relX SKEq)
skLoweringAsmObj = asmMapObj skIsCombinatoryAlgebra skLowering

-- | Induced functor @Asm(skLowering)@ on morphisms: @Asm(CombTerm) -> Asm({S, K})@.
skLoweringAsmMor ::
    forall (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> CombTerm -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> CombTerm -> Type) (grF :: x -> y -> Type).
    AsmMor CombTerm CApp x eqX relX y eqY relY grF ->
    AsmMor
        CombTerm
        CApp
        x
        eqX
        (MapAsmReal CombTerm CombTerm SKEq x relX SKEq)
        y
        eqY
        (MapAsmReal CombTerm CombTerm SKEq y relY SKEq)
        grF
skLoweringAsmMor = asmMapMor combTermIsCombinatoryAlgebra skIsCombinatoryAlgebra skLowering

-- | Induced functor @Asm(skInclusion)@ on objects: @Asm({S, K}) -> Asm(CombTerm)@.
skInclusionAsmObj ::
    forall (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> CombTerm -> Type).
    Assembly CombTerm SKEq x eqX relX ->
    Assembly CombTerm CombConv x eqX (MapAsmReal CombTerm CombTerm CombConv x relX SKIncl)
skInclusionAsmObj = asmMapObj combTermIsCombinatoryAlgebra skInclusion

-- | Induced functor @Asm(skInclusion)@ on morphisms: @Asm({S, K}) -> Asm(CombTerm)@.
skInclusionAsmMor ::
    forall (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> CombTerm -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> CombTerm -> Type) (grF :: x -> y -> Type).
    AsmMor CombTerm CApp x eqX relX y eqY relY grF ->
    AsmMor
        CombTerm
        CApp
        x
        eqX
        (MapAsmReal CombTerm CombTerm CombConv x relX SKIncl)
        y
        eqY
        (MapAsmReal CombTerm CombTerm CombConv y relY SKIncl)
        grF
skInclusionAsmMor = asmMapMor skIsCombinatoryAlgebra combTermIsCombinatoryAlgebra skInclusion

-- | Induced functor @Asm(skPreimage)@ on objects: @Asm({S, K}) -> Asm(CombTerm)@.
skPreimageAsmObj ::
    forall (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> CombTerm -> Type).
    Assembly CombTerm SKEq x eqX relX ->
    Assembly CombTerm CombConv x eqX (MapAsmReal CombTerm CombTerm CombConv x relX SKEq)
skPreimageAsmObj = asmMapObj combTermIsCombinatoryAlgebra skPreimage

-- | Induced functor @Asm(skPreimage)@ on morphisms: @Asm({S, K}) -> Asm(CombTerm)@.
skPreimageAsmMor ::
    forall (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> CombTerm -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> CombTerm -> Type) (grF :: x -> y -> Type).
    AsmMor CombTerm CApp x eqX relX y eqY relY grF ->
    AsmMor
        CombTerm
        CApp
        x
        eqX
        (MapAsmReal CombTerm CombTerm CombConv x relX SKEq)
        y
        eqY
        (MapAsmReal CombTerm CombTerm CombConv y relY SKEq)
        grF
skPreimageAsmMor = asmMapMor skIsCombinatoryAlgebra combTermIsCombinatoryAlgebra skPreimage

-- | Adjunction unit on assemblies for @skLowering ⊣ skPreimage@.
skLoweringAsmUnit ::
    forall (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> CombTerm -> Type).
    Assembly CombTerm CombConv x eqX relX ->
    AsmMor
        CombTerm
        CApp
        x
        eqX
        relX
        x
        eqX
        (MapAsmReal CombTerm CombTerm CombConv x (MapAsmReal CombTerm CombTerm SKEq x relX SKEq) SKEq)
        eqX
skLoweringAsmUnit = asmAdjUnit combTermIsCombinatoryAlgebra skIsCombinatoryAlgebra skLoweringAdjunction

-- | Adjunction counit on assemblies for @skLowering ⊣ skPreimage@.
skLoweringAsmCounit ::
    forall (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> CombTerm -> Type).
    Assembly CombTerm SKEq y eqY relY ->
    AsmMor
        CombTerm
        CApp
        y
        eqY
        (MapAsmReal CombTerm CombTerm SKEq y (MapAsmReal CombTerm CombTerm CombConv y relY SKEq) SKEq)
        y
        eqY
        relY
        eqY
skLoweringAsmCounit = asmAdjCounit combTermIsCombinatoryAlgebra skIsCombinatoryAlgebra skLoweringAdjunction

-- | Induced functor @Asm(skToIotaMorphism)@ on objects: @Asm({S, K}) -> Asm(Iota)@.
skToIotaAsmObj ::
    forall (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> CombTerm -> Type).
    Assembly CombTerm SKEq x eqX relX ->
    Assembly IotaTerm (Conv IotaStep) x eqX (MapAsmReal CombTerm IotaTerm (Conv IotaStep) x relX SKIota)
skToIotaAsmObj = asmMapObj iotaIsCombinatoryAlgebra skToIotaMorphism

-- | Induced functor @Asm(skToIotaMorphism)@ on morphisms: @Asm({S, K}) -> Asm(Iota)@.
skToIotaAsmMor ::
    forall (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> CombTerm -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> CombTerm -> Type) (grF :: x -> y -> Type).
    AsmMor CombTerm CApp x eqX relX y eqY relY grF ->
    AsmMor
        IotaTerm
        IApp
        x
        eqX
        (MapAsmReal CombTerm IotaTerm (Conv IotaStep) x relX SKIota)
        y
        eqY
        (MapAsmReal CombTerm IotaTerm (Conv IotaStep) y relY SKIota)
        grF
skToIotaAsmMor = asmMapMor skIsCombinatoryAlgebra iotaIsCombinatoryAlgebra skToIotaMorphism

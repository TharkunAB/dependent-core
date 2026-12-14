{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Wall -Werror -Werror=incomplete-patterns #-}

{- | Longley's induced functors between realizability toposes (Slice 14g):
every applicative morphism @gamma : A -> B@ induces a finite-limit-preserving
functor @RT(gamma) : RT(A) -> RT(B)@.

Includes:

  * Transport relation 'MapRTRel', object map 'rtMapObj', morphism map
    'rtMapMor', and functoriality laws ('rtMapId', 'rtMapComp', 'rtMapCong').
  * Same-carrier isomorphism builder ('rtSameCarrierMor', 'rtSameCarrierIso').
  * Finite-limit preservation up to isomorphism in @RT(B)@: terminal object
    ('rtMapPreservesTermIso'), binary products ('rtMapPreservesProdIso',
    'rtMapPreservesProdFst', 'rtMapPreservesProdSnd'), equalizers
    ('rtMapPreservesEqIso', 'rtMapPreservesEqIncl'), and pullbacks
    ('rtMapPreservesPbIso', 'rtMapPreservesPbP1', 'rtMapPreservesPbP2').
  * Compatibility with the Slice 14f assembly embedding ('rtMapEmbedIso').
  * Preorder natural transformations ('rtLeNatTrans', 'rtLeNaturality') and
    direct topos adjunctions from 'CombAdjunction' ('rtAdjUnit',
    'rtAdjCounit', 'rtAdjTriangle1', 'rtAdjTriangle2').

See Note [Applicative morphisms induce finite-limit-preserving functors on RT].
-}
module Data.Realizability.Topos.Functor.Dependent (
    -- * Applicative-morphism realizer transport helpers
    AMApp1C (..),
    AMApp2C (..),
    AMApp3C (..),
    mkAMApp1C,
    mkAMApp2C,
    mkAMApp3C,
    mapRTToGamma,
    mapRTSat,

    -- * Same-carrier isomorphism builder
    rtSameCarrierMor,
    rtSameCarrierIso,

    -- * Induced functor RT(gamma)
    MapRTRel (..),
    rtMapObj,
    rtMapMor,
    rtMapId,
    rtMapComp,
    rtMapCong,

    -- * Finite-limit preservation
    rtMapPreservesTermIso,
    rtMapPreservesProdIso,
    rtMapPreservesProdFst,
    rtMapPreservesProdSnd,
    rtMapPreservesEqIso,
    rtMapPreservesEqIncl,
    rtMapPreservesPbIso,
    rtMapPreservesPbP1,
    rtMapPreservesPbP2,

    -- * Compatibility with Asm(gamma) and Asm -> RT
    rtMapEmbedIso,

    -- * 2-functoriality and PCA adjunctions lifted to RT
    RTLeRel (..),
    rtLeNatTrans,
    rtLeNaturality,
    RTAdjUnitRel (..),
    RTAdjCounitRel (..),
    rtAdjUnit,
    rtAdjCounit,
    rtAdjUnitNat,
    rtAdjCounitNat,
    rtAdjTriangle1,
    rtAdjTriangle2,
) where

import Data.Algebra.Combinatory.Dependent (IsCombinatoryAlgebra (..))
import Data.Algebra.Combinatory.Morphism.Dependent (
    AMLe,
    AMLeBy (..),
    AMRealizer (..),
    ApplicativeMorphism (..),
    CombAdjunction (..),
    CompRel (..),
    Exists (..),
 )
import Data.Kind (Type)
import Data.Realizability.Assembly.Dependent (Assembly (..), apply2)
import Data.Realizability.Assembly.Functor.Dependent (MapAsmReal (..), asmMapObj)
import Data.Realizability.Topos.Embed.Dependent (AsmToRTEq (..), asmToRTObj)
import Data.Realizability.Topos.Limits.Dependent (
    Arg21C (..),
    Arg22C (..),
    Arg31C (..),
    Arg32C (..),
    Arg33C (..),
    B2C (..),
    B3C (..),
    CompC (..),
    ConstC (..),
    Fork1C (..),
    Fork3C (..),
    IdC (..),
    P1,
    P2,
    PairOps (..),
    RTComp (..),
    RTEqObjEq (..),
    RTExL (..),
    RTExR (..),
    RTFstRel (..),
    RTIso (..),
    RTMor (..),
    RTMorEq (..),
    RTPair (..),
    RTPbEq (..),
    RTPbP1Rel (..),
    RTPbP2Rel (..),
    RTProdEq (..),
    RTSet (..),
    RTSndRel (..),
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
    mkConstC,
    mkFork1C,
    mkFork3C,
    mkIdC,
    mkPairOps,
    mkS1C,
    mkS2C,
    mkS3C,
    p1Eq,
    p2Eq,
    rtEqObj,
    rtExL,
    rtExR,
    rtFstMor,
    rtMorCod,
    rtMorDom,
    rtMorEqFromLeft,
    rtMorEqRefl,
    rtPbObj,
    rtPbP1Mor,
    rtPbP2Mor,
    rtProdObj,
    rtSndMor,
    rtTermObj,
    useB2,
    useB3,
    useComp,
    useP1Of,
    useP2Of,
    useS1,
    useS2,
    useS3,
 )
import Data.Type.Equality.Dependent (Inspect (..), Matchability, (:~:) (Refl))

{- Note [Applicative morphisms induce finite-limit-preserving functors on RT]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
An applicative morphism @gamma : A -> B@ between total combinatory algebras
induces a regular, finite-limit-preserving functor @RT(gamma) : RT(A) -> RT(B)@
(van Oosten, "Realizability: an introduction to its categorical side", 2008,
section 2.6; Faber and van Oosten, arXiv:1408.3984, section 1.3):

  * On objects ('rtMapObj') and morphisms ('rtMapMor'), @RT(gamma)@ preserves
    carriers and transports every @A@-realized relation @rel@ to
    @MapRTRel ... rel gamma@, where @rb@ realizes @(v, w)@ when some @ra@
    realizes @rel v w@ and @rb@ is equivalent in @B@ to some @rb0@ in
    @gamma(ra)@. Recording @eqB rb rb0@ explicitly makes saturation under
    @eqB@ direct without retaining erased realizers.
  * Every @1@-, @2@-, or @3@-argument tracker @fa :: a@ lifts through @gamma@
    via 'mkAMApp1C', 'mkAMApp2C', and 'mkAMApp3C' using the realizer @rGam@ of
    @gamma@ and a chosen witness @bf@ in @gamma(fa)@.
  * Terminal objects, binary products, equalizers, pullbacks, and embedded
    assemblies all keep the same carrier under @RT(gamma)@. 'rtSameCarrierIso'
    constructs an 'RTIso' between any two partial setoids on a common carrier
    from forward and backward realizer translators, giving all four finite-
    limit preservation isomorphisms and compatibility with @Asm(gamma)@.
  * A preorder witness @gamma <= delta@ ('AMLe') induces a natural
    transformation @RT(gamma) => RT(delta)@ ('rtLeNatTrans', 'rtLeNaturality').
    An adjoint pair @gamma -| delta@ ('CombAdjunction') induces a direct
    adjunction @RT(gamma) -| RT(delta)@ ('rtAdjUnit', 'rtAdjCounit',
    'rtAdjTriangle1', 'rtAdjTriangle2').
-}

-- ---------------------------------------------------------------------------
-- 1. Applicative-morphism realizer transport helpers
-- ---------------------------------------------------------------------------

-- | One-argument lifted combinator: @gamma ra rb -> gamma (appA fa ra) (appB c rb)@.
type AMApp1C ::
    forall (a :: Type) (b :: Type) ->
    forall {m :: Matchability} {n :: Matchability}.
    (a %m -> a %m -> a) ->
    (b %n -> b %n -> b) ->
    (a -> b -> Type) ->
    a ->
    Type
data AMApp1C a b appA appB gamma fa where
    MkAMApp1C ::
        forall
            (a :: Type)
            (b :: Type)
            {m :: Matchability}
            {n :: Matchability}
            (appA :: a %m -> a %m -> a)
            (appB :: b %n -> b %n -> b)
            (gamma :: a -> b -> Type)
            (fa :: a).
        foreach (c :: b) ->
        (foreach (ra :: a) (rb :: b) -> gamma ra rb -> gamma (appA fa ra) (appB c rb)) ->
        AMApp1C a b appA appB gamma fa

-- | Build a 1-argument lifted combinator @c = appB rGam bf@ for @bf@ in @gamma(fa)@.
mkAMApp1C ::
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
    foreach (fa :: a) ->
    AMApp1C a b appA appB gamma fa
mkAMApp1C caB (MkApplicativeMorphism (MkExists rGam (MkAMRealizer runGam)) _ _ totG) fa =
    case totG fa of
        MkExists bf gbf -> case caApply caB rGam bf of
            Reveal c Refl ->
                MkAMApp1C c (\ra rb grb -> runGam fa ra bf rb gbf grb)

-- | Two-argument lifted combinator: @gamma ra1 rb1 -> gamma ra2 rb2 -> gamma (appA (appA fa ra1) ra2) (appB (appB c rb1) rb2)@.
type AMApp2C ::
    forall (a :: Type) (b :: Type) ->
    forall {m :: Matchability} {n :: Matchability}.
    (a %m -> a %m -> a) ->
    (b %n -> b %n -> b) ->
    (a -> b -> Type) ->
    a ->
    Type
data AMApp2C a b appA appB gamma fa where
    MkAMApp2C ::
        forall
            (a :: Type)
            (b :: Type)
            {m :: Matchability}
            {n :: Matchability}
            (appA :: a %m -> a %m -> a)
            (appB :: b %n -> b %n -> b)
            (gamma :: a -> b -> Type)
            (fa :: a).
        foreach (c :: b) ->
        ( foreach (ra1 :: a) (ra2 :: a) (rb1 :: b) (rb2 :: b) ->
          gamma ra1 rb1 ->
          gamma ra2 rb2 ->
          gamma (appA (appA fa ra1) ra2) (appB (appB c rb1) rb2)
        ) ->
        AMApp2C a b appA appB gamma fa

-- | Build a 2-argument lifted combinator @c x y ~ rGam (rGam bf x) y@.
mkAMApp2C ::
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
        (eqB :: b -> b -> Type)
        (gamma :: a -> b -> Type).
    foreach (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra a appA kA sA eqA ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    ApplicativeMorphism a b appA eqA appB eqB gamma ->
    foreach (fa :: a) ->
    AMApp2C a b appA appB gamma fa
mkAMApp2C kB sB caA caB (MkApplicativeMorphism (MkExists rGam (MkAMRealizer runGam)) _ closedB totG) fa =
    case totG fa of
        MkExists bf gbf -> case caApply caB rGam bf of
            Reveal c1 Refl -> case mkArg21C kB caB of
                MkArg21C b1 lb1 -> case mkArg22C kB sB caB of
                    MkArg22C b2 lb2 -> case mkB2C kB sB caB c1 b1 of
                        MkB2C h1 lh1 -> case mkB2C kB sB caB rGam h1 of
                            MkB2C h2 lh2 -> case mkS2C kB sB caB h2 b2 of
                                MkS2C c lc ->
                                    MkAMApp2C
                                        c
                                        ( \ra1 ra2 rb1 rb2 gr1 gr2 ->
                                            case caApply caA fa ra1 of
                                                Reveal fa1 Refl -> case caApply caA fa1 ra2 of
                                                    Reveal fa12 Refl -> case caApply caB c1 rb1 of
                                                        Reveal g1v Refl -> case caApply caB rGam g1v of
                                                            Reveal rg1v Refl -> case caApply caB rg1v rb2 of
                                                                Reveal res Refl -> case apply2 caB c rb1 rb2 of
                                                                    Reveal cr Refl ->
                                                                        let eAll = useS2 caB b2 rb1 rb2 rg1v (lc rb1 rb2) (useB2 caB rGam (lh2 rb1 rb2) (useB2 caB c1 (lh1 rb1 rb2) (lb1 rb1 rb2))) (lb2 rb1 rb2)
                                                                            g1 = runGam fa ra1 bf rb1 gbf gr1
                                                                            g2 = runGam fa1 ra2 g1v rb2 g1 gr2
                                                                         in closedB fa12 res cr (caSym caB cr eAll) g2
                                        )

-- | Three-argument lifted combinator: @gamma (fa ra1 ra2 ra3) (c rb1 rb2 rb3)@.
type AMApp3C ::
    forall (a :: Type) (b :: Type) ->
    forall {m :: Matchability} {n :: Matchability}.
    (a %m -> a %m -> a) ->
    (b %n -> b %n -> b) ->
    (a -> b -> Type) ->
    a ->
    Type
data AMApp3C a b appA appB gamma fa where
    MkAMApp3C ::
        forall
            (a :: Type)
            (b :: Type)
            {m :: Matchability}
            {n :: Matchability}
            (appA :: a %m -> a %m -> a)
            (appB :: b %n -> b %n -> b)
            (gamma :: a -> b -> Type)
            (fa :: a).
        foreach (c :: b) ->
        ( foreach (ra1 :: a) (ra2 :: a) (ra3 :: a) (rb1 :: b) (rb2 :: b) (rb3 :: b) ->
          gamma ra1 rb1 ->
          gamma ra2 rb2 ->
          gamma ra3 rb3 ->
          gamma (appA (appA (appA fa ra1) ra2) ra3) (appB (appB (appB c rb1) rb2) rb3)
        ) ->
        AMApp3C a b appA appB gamma fa

-- | Build a 3-argument lifted combinator @c x y z ~ rGam (rGam (rGam bf x) y) z@.
mkAMApp3C ::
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
        (eqB :: b -> b -> Type)
        (gamma :: a -> b -> Type).
    foreach (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra a appA kA sA eqA ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    ApplicativeMorphism a b appA eqA appB eqB gamma ->
    foreach (fa :: a) ->
    AMApp3C a b appA appB gamma fa
mkAMApp3C kB sB caA caB (MkApplicativeMorphism (MkExists rGam (MkAMRealizer runGam)) _ closedB totG) fa =
    case totG fa of
        MkExists bf gbf -> case caApply caB rGam bf of
            Reveal c1 Refl -> case mkArg31C kB sB caB of
                MkArg31C a1 l1 -> case mkArg32C kB caB of
                    MkArg32C a2 l2 -> case mkArg33C kB sB caB of
                        MkArg33C a3 l3 -> case mkB3C kB sB caB c1 a1 of
                            MkB3C h1 lh1 -> case mkB3C kB sB caB rGam h1 of
                                MkB3C h2 lh2 -> case mkS3C kB sB caB h2 a2 of
                                    MkS3C h3 lh3 -> case mkB3C kB sB caB rGam h3 of
                                        MkB3C h4 lh4 -> case mkS3C kB sB caB h4 a3 of
                                            MkS3C c lc ->
                                                MkAMApp3C
                                                    c
                                                    ( \ra1 ra2 ra3 rb1 rb2 rb3 gr1 gr2 gr3 ->
                                                        case caApply caA fa ra1 of
                                                            Reveal fa1 Refl -> case caApply caA fa1 ra2 of
                                                                Reveal fa12 Refl -> case caApply caA fa12 ra3 of
                                                                    Reveal fa123 Refl -> case caApply caB c1 rb1 of
                                                                        Reveal g1v Refl -> case caApply caB rGam g1v of
                                                                            Reveal rg1v Refl -> case caApply caB rg1v rb2 of
                                                                                Reveal g2v Refl -> case caApply caB rGam g2v of
                                                                                    Reveal rg2v Refl -> case caApply caB rg2v rb3 of
                                                                                        Reveal res Refl -> case apply2 caB c rb1 rb2 of
                                                                                            Reveal c12 Refl -> case caApply caB c12 rb3 of
                                                                                                Reveal cr Refl ->
                                                                                                    let e2 = useS3 caB a2 rb1 rb2 rb3 rg1v (lh3 rb1 rb2 rb3) (useB3 caB rGam (lh2 rb1 rb2 rb3) (useB3 caB c1 (lh1 rb1 rb2 rb3) (l1 rb1 rb2 rb3))) (l2 rb1 rb2 rb3)
                                                                                                        eAll = useS3 caB a3 rb1 rb2 rb3 rg2v (lc rb1 rb2 rb3) (useB3 caB rGam (lh4 rb1 rb2 rb3) e2) (l3 rb1 rb2 rb3)
                                                                                                        g1 = runGam fa ra1 bf rb1 gbf gr1
                                                                                                        g2 = runGam fa1 ra2 g1v rb2 g1 gr2
                                                                                                        g3 = runGam fa12 ra3 g2v rb3 g2 gr3
                                                                                                     in closedB fa123 res cr (caSym caB cr eAll) g3
                                                    )

-- | Recover a direct @gamma ra rb@ witness from @gamma ra rb0@ and @eqB rb rb0@.
mapRTToGamma ::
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
mapRTToGamma caB (MkApplicativeMorphism _ _ closedB _) ra rb0 rb grb0 eq =
    closedB ra rb0 rb (caSym caB rb eq) grb0

-- ---------------------------------------------------------------------------
-- 2. Same-carrier isomorphism builder
-- ---------------------------------------------------------------------------

-- | Morphism @(z, eq1) -> (z, eq2)@ on a common carrier from mutual realizer translators.
rtSameCarrierMor ::
    forall
        (b :: Type)
        {n :: Matchability}
        (appB :: b %n -> b %n -> b)
        (eqB :: b -> b -> Type)
        (z :: Type)
        (eq1 :: z -> z -> b -> Type)
        (eq2 :: z -> z -> b -> Type).
    foreach (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    RTSet b appB eqB z eq1 ->
    RTSet b appB eqB z eq2 ->
    foreach (cFwd :: b) ->
    (forall {v1 :: z} {v2 :: z}. foreach (r :: b) -> eq1 v1 v2 r -> eq2 v1 v2 (appB cFwd r)) ->
    foreach (cBwd :: b) ->
    (forall {v1 :: z} {v2 :: z}. foreach (r :: b) -> eq2 v1 v2 r -> eq1 v1 v2 (appB cBwd r)) ->
    RTMor b appB eqB z eq1 z eq2 eq1
rtSameCarrierMor kB sB caB set1@(MkRTSet sat1 rsym1 hsym1 rtr1 htr1) set2@(MkRTSet sat2 _ _ _ _) cFwd hFwd cBwd hBwd =
    case mkIdC kB sB caB of
        MkIdC ic lawI -> case rtExL sB caB set1 of
            MkRTExL exL1 hExL1 -> case rtExR kB sB caB set2 of
                MkRTExR exR2 hExR2 -> case mkCompC kB sB caB exR2 cFwd of
                    MkCompC rSR lSR -> case mkArg31C kB sB caB of
                        MkArg31C a1 l1 -> case mkArg32C kB caB of
                            MkArg32C a2 l2 -> case mkArg33C kB sB caB of
                                MkArg33C a3 l3 -> case mkB3C kB sB caB rsym1 a2 of
                                    MkB3C sx2 lSx2 -> case mkB3C kB sB caB rtr1 sx2 of
                                        MkB3C trA lTrA -> case mkB3C kB sB caB cBwd a3 of
                                            MkB3C bw3 lBw3 -> case mkB3C kB sB caB rtr1 a1 of
                                                MkB3C trB lTrB -> case mkS3C kB sB caB trB bw3 of
                                                    MkS3C trC lTrC -> case mkS3C kB sB caB trA trC of
                                                        MkS3C rRel lRel -> case mkArg21C kB caB of
                                                            MkArg21C b1 lb1 -> case mkArg22C kB sB caB of
                                                                MkArg22C b2 lb2 -> case mkB2C kB sB caB rsym1 b1 of
                                                                    MkB2C sy1 lSy1 -> case mkB2C kB sB caB rtr1 sy1 of
                                                                        MkB2C t1 lT1 -> case mkS2C kB sB caB t1 b2 of
                                                                            MkS2C sv1 lSv1 -> case mkB2C kB sB caB cFwd sv1 of
                                                                                MkB2C rSv lSv ->
                                                                                    MkRTMor
                                                                                        set1
                                                                                        set2
                                                                                        sat1
                                                                                        exL1
                                                                                        hExL1
                                                                                        rSR
                                                                                        ( \r e1 -> case caApply caB cFwd r of
                                                                                            Reveal fr Refl -> case caApply caB exR2 fr of
                                                                                                Reveal res Refl -> case caApply caB rSR r of
                                                                                                    Reveal cr Refl -> sat2 cr res (lSR r) (hExR2 fr (hFwd r e1))
                                                                                        )
                                                                                        rRel
                                                                                        ( \rf rx ry ef ex ey ->
                                                                                            case caApply caB rsym1 rx of
                                                                                                Reveal srx Refl -> case caApply caB rtr1 srx of
                                                                                                    Reveal trs Refl -> case caApply caB cBwd ry of
                                                                                                        Reveal by Refl -> case caApply caB rtr1 rf of
                                                                                                            Reveal trf Refl -> case caApply caB trf by of
                                                                                                                Reveal tfy Refl -> case caApply caB trs tfy of
                                                                                                                    Reveal res Refl -> case apply2 caB rRel rf rx of
                                                                                                                        Reveal r12 Refl -> case caApply caB r12 ry of
                                                                                                                            Reveal cr Refl ->
                                                                                                                                let eA = useB3 caB rtr1 (lTrA rf rx ry) (useB3 caB rsym1 (lSx2 rf rx ry) (l2 rf rx ry))
                                                                                                                                    eC = useS3 caB bw3 rf rx ry trf (lTrC rf rx ry) (useB3 caB rtr1 (lTrB rf rx ry) (l1 rf rx ry)) (useB3 caB cBwd (lBw3 rf rx ry) (l3 rf rx ry))
                                                                                                                                    eAll = useS3 caB trC rf rx ry trs (lRel rf rx ry) eA eC
                                                                                                                                 in sat1 cr res eAll (htr1 srx tfy (hsym1 rx ex) (htr1 rf by ef (hBwd ry ey)))
                                                                                        )
                                                                                        rSv
                                                                                        ( \r1 r2 e1 e2 ->
                                                                                            case caApply caB rsym1 r1 of
                                                                                                Reveal sr1 Refl -> case caApply caB rtr1 sr1 of
                                                                                                    Reveal tsr1 Refl -> case caApply caB tsr1 r2 of
                                                                                                        Reveal mid Refl -> case caApply caB cFwd mid of
                                                                                                            Reveal res Refl -> case apply2 caB rSv r1 r2 of
                                                                                                                Reveal cr Refl ->
                                                                                                                    let eMid = useS2 caB b2 r1 r2 tsr1 (lSv1 r1 r2) (useB2 caB rtr1 (lT1 r1 r2) (useB2 caB rsym1 (lSy1 r1 r2) (lb1 r1 r2))) (lb2 r1 r2)
                                                                                                                        eAll = useB2 caB cFwd (lSv r1 r2) eMid
                                                                                                                     in sat2 cr res eAll (hFwd mid (htr1 sr1 r2 (hsym1 r1 e1) e2))
                                                                                        )
                                                                                        ic
                                                                                        ( \rx ex -> case caApply caB ic rx of
                                                                                            Reveal cr Refl -> MkSomeRel (sat1 cr rx (lawI rx) ex)
                                                                                        )

-- | Isomorphism @(z, eq1) =~= (z, eq2)@ on a common carrier from mutual realizer translators.
rtSameCarrierIso ::
    forall
        (b :: Type)
        {n :: Matchability}
        (appB :: b %n -> b %n -> b)
        (eqB :: b -> b -> Type)
        (z :: Type)
        (eq1 :: z -> z -> b -> Type)
        (eq2 :: z -> z -> b -> Type).
    foreach (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    RTSet b appB eqB z eq1 ->
    RTSet b appB eqB z eq2 ->
    foreach (cFwd :: b) ->
    (forall {v1 :: z} {v2 :: z}. foreach (r :: b) -> eq1 v1 v2 r -> eq2 v1 v2 (appB cFwd r)) ->
    foreach (cBwd :: b) ->
    (forall {v1 :: z} {v2 :: z}. foreach (r :: b) -> eq2 v1 v2 r -> eq1 v1 v2 (appB cBwd r)) ->
    RTIso b appB eqB kB sB z eq1 z eq2 eq1 eq2
rtSameCarrierIso kB sB caB set1@(MkRTSet sat1 _ _ rtr1 htr1) set2@(MkRTSet sat2 _ _ rtr2 htr2) cFwd hFwd cBwd hBwd =
    let morF = rtSameCarrierMor kB sB caB set1 set2 cFwd hFwd cBwd hBwd
        morG = rtSameCarrierMor kB sB caB set2 set1 cBwd hBwd cFwd hFwd
     in case mkPairOps kB sB caB of
            MkPairOps _ _ pFst lFst pSnd lSnd _ _ _ ->
                case mkCompC kB sB caB rtr1 pFst of
                    MkCompC t1A lT1A -> case mkCompC kB sB caB cBwd pSnd of
                        MkCompC bw2 lBw2 -> case mkS1C sB caB t1A bw2 of
                            MkS1C eFG lEFG -> case mkCompC kB sB caB rtr2 pFst of
                                MkCompC t2A lT2A -> case mkCompC kB sB caB cFwd pSnd of
                                    MkCompC fw2 lFw2 -> case mkS1C sB caB t2A fw2 of
                                        MkS1C eGF lEGF ->
                                            MkRTIso
                                                morF
                                                morG
                                                ( rtMorEqFromLeft
                                                    kB
                                                    sB
                                                    caB
                                                    (compRT kB sB caB morF morG)
                                                    (idRT kB sB caB set1)
                                                    eFG
                                                    ( \r (MkRTComp e1 e2) -> case kiComb kB sB caB of
                                                        Reveal ki Refl -> case caApply caB r kB of
                                                            Reveal r1 Refl -> case caApply caB r ki of
                                                                Reveal r2 Refl -> case caApply caB cBwd r2 of
                                                                    Reveal br2 Refl -> case caApply caB rtr1 r1 of
                                                                        Reveal tr1 Refl -> case caApply caB tr1 br2 of
                                                                            Reveal res Refl -> case caApply caB eFG r of
                                                                                Reveal cr Refl ->
                                                                                    let eAll = useS1 caB bw2 r tr1 (lEFG r) (useComp caB rtr1 (lT1A r) (lFst r)) (useComp caB cBwd (lBw2 r) (lSnd r))
                                                                                     in sat1 cr res eAll (htr1 r1 br2 e1 (hBwd r2 e2))
                                                    )
                                                )
                                                ( rtMorEqFromLeft
                                                    kB
                                                    sB
                                                    caB
                                                    (compRT kB sB caB morG morF)
                                                    (idRT kB sB caB set2)
                                                    eGF
                                                    ( \r (MkRTComp e2 e1) -> case kiComb kB sB caB of
                                                        Reveal ki Refl -> case caApply caB r kB of
                                                            Reveal r1 Refl -> case caApply caB r ki of
                                                                Reveal r2 Refl -> case caApply caB cFwd r2 of
                                                                    Reveal fr2 Refl -> case caApply caB rtr2 r1 of
                                                                        Reveal tr2 Refl -> case caApply caB tr2 fr2 of
                                                                            Reveal res Refl -> case caApply caB eGF r of
                                                                                Reveal cr Refl ->
                                                                                    let eAll = useS1 caB fw2 r tr2 (lEGF r) (useComp caB rtr2 (lT2A r) (lFst r)) (useComp caB cFwd (lFw2 r) (lSnd r))
                                                                                     in sat2 cr res eAll (htr2 r1 fr2 e2 (hFwd r2 e1))
                                                    )
                                                )

-- ---------------------------------------------------------------------------
-- 3. Induced functor RT(gamma)
-- ---------------------------------------------------------------------------

{- | Transport of an @A@-realized relation @rel@ along an applicative morphism
@gamma : A -> B@.
See Note [Applicative morphisms induce finite-limit-preserving functors on RT].
-}
type MapRTRel ::
    forall (a :: Type) (b :: Type) ->
    (b -> b -> Type) ->
    forall (x :: Type) (y :: Type) ->
    (x -> y -> a -> Type) ->
    (a -> b -> Type) ->
    x ->
    y ->
    b ->
    Type
data MapRTRel a b eqB x y rel gamma v w rb where
    MkMapRTRel ::
        forall
            (a :: Type)
            (b :: Type)
            (eqB :: b -> b -> Type)
            (x :: Type)
            (y :: Type)
            (rel :: x -> y -> a -> Type)
            (gamma :: a -> b -> Type)
            {v :: x}
            {w :: y}
            {rb :: b}.
        foreach (ra :: a) (rb0 :: b) ->
        rel v w ra ->
        gamma ra rb0 ->
        eqB rb rb0 ->
        MapRTRel a b eqB x y rel gamma v w rb

-- | Saturation of 'MapRTRel' under @eqB@.
mapRTSat ::
    forall
        (a :: Type)
        (b :: Type)
        {n :: Matchability}
        (appB :: b %n -> b %n -> b)
        (kB :: b)
        (sB :: b)
        (eqB :: b -> b -> Type)
        (x :: Type)
        (y :: Type)
        (rel :: x -> y -> a -> Type)
        (gamma :: a -> b -> Type).
    IsCombinatoryAlgebra b appB kB sB eqB ->
    forall {v :: x} {w :: y}.
    foreach (r1 :: b) (r2 :: b) ->
    eqB r1 r2 ->
    MapRTRel a b eqB x y rel gamma v w r2 ->
    MapRTRel a b eqB x y rel gamma v w r1
mapRTSat caB _ _ e12 (MkMapRTRel ra rb0 hr grb0 eq0) =
    MkMapRTRel ra rb0 hr grb0 (caTrans caB e12 eq0)

-- | Action of @RT(gamma)@ on an object @X@ of @RT(A)@.
rtMapObj ::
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
        (eqB :: b -> b -> Type)
        (gamma :: a -> b -> Type)
        (x :: Type)
        (eqX :: x -> x -> a -> Type).
    foreach (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra a appA kA sA eqA ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    ApplicativeMorphism a b appA eqA appB eqB gamma ->
    RTSet a appA eqA x eqX ->
    RTSet b appB eqB x (MapRTRel a b eqB x x eqX gamma)
rtMapObj kB sB caA caB am (MkRTSet _ rsymX hsymX rtrX htrX) =
    case mkAMApp1C caB am rsymX of
        MkAMApp1C cSym hSym -> case mkAMApp2C kB sB caA caB am rtrX of
            MkAMApp2C cTr hTr ->
                MkRTSet
                    (\r1 r2 e12 mr -> mapRTSat caB r1 r2 e12 mr)
                    cSym
                    ( \rb (MkMapRTRel ra rb0 ex grb0 eq0) ->
                        let grb = mapRTToGamma caB am ra rb0 rb grb0 eq0
                         in case caApply caA rsymX ra of
                                Reveal sra Refl -> case caApply caB cSym rb of
                                    Reveal cr Refl ->
                                        MkMapRTRel sra cr (hsymX ra ex) (hSym ra rb grb) (caRefl caB cr)
                    )
                    cTr
                    ( \rb1 rb2 (MkMapRTRel ra1 rb01 ex1 gr1 eq1) (MkMapRTRel ra2 rb02 ex2 gr2 eq2) ->
                        let g1 = mapRTToGamma caB am ra1 rb01 rb1 gr1 eq1
                            g2 = mapRTToGamma caB am ra2 rb02 rb2 gr2 eq2
                         in case apply2 caA rtrX ra1 ra2 of
                                Reveal tra Refl -> case apply2 caB cTr rb1 rb2 of
                                    Reveal cr Refl ->
                                        MkMapRTRel tra cr (htrX ra1 ra2 ex1 ex2) (hTr ra1 ra2 rb1 rb2 g1 g2) (caRefl caB cr)
                    )

-- | Action of @RT(gamma)@ on a morphism @F : X -> Y@ of @RT(A)@.
rtMapMor ::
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
        (eqB :: b -> b -> Type)
        (gamma :: a -> b -> Type)
        (x :: Type)
        (eqX :: x -> x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> a -> Type)
        (relF :: x -> y -> a -> Type).
    foreach (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra a appA kA sA eqA ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    ApplicativeMorphism a b appA eqA appB eqB gamma ->
    RTMor a appA eqA x eqX y eqY relF ->
    RTMor b appB eqB x (MapRTRel a b eqB x x eqX gamma) y (MapRTRel a b eqB y y eqY gamma) (MapRTRel a b eqB x y relF gamma)
rtMapMor kB sB caA caB am (MkRTMor setX setY _ rSL hSL rSR hSR rRel hRel rSv hSv rTot hTot) =
    case mkAMApp1C caB am rSL of
        MkAMApp1C cSL hCSL -> case mkAMApp1C caB am rSR of
            MkAMApp1C cSR hCSR -> case mkAMApp3C kB sB caA caB am rRel of
                MkAMApp3C cRel hCRel -> case mkAMApp2C kB sB caA caB am rSv of
                    MkAMApp2C cSv hCSv -> case mkAMApp1C caB am rTot of
                        MkAMApp1C cTot hCTot ->
                            MkRTMor
                                (rtMapObj kB sB caA caB am setX)
                                (rtMapObj kB sB caA caB am setY)
                                (\r1 r2 e12 mr -> mapRTSat caB r1 r2 e12 mr)
                                cSL
                                ( \rb (MkMapRTRel ra rb0 rf grb0 eq0) ->
                                    let grb = mapRTToGamma caB am ra rb0 rb grb0 eq0
                                     in case caApply caA rSL ra of
                                            Reveal ares Refl -> case caApply caB cSL rb of
                                                Reveal bres Refl ->
                                                    MkMapRTRel ares bres (hSL ra rf) (hCSL ra rb grb) (caRefl caB bres)
                                )
                                cSR
                                ( \rb (MkMapRTRel ra rb0 rf grb0 eq0) ->
                                    let grb = mapRTToGamma caB am ra rb0 rb grb0 eq0
                                     in case caApply caA rSR ra of
                                            Reveal ares Refl -> case caApply caB cSR rb of
                                                Reveal bres Refl ->
                                                    MkMapRTRel ares bres (hSR ra rf) (hCSR ra rb grb) (caRefl caB bres)
                                )
                                cRel
                                ( \rbf rbx rby (MkMapRTRel raf bf0 hf gf0 ef0) (MkMapRTRel rax bx0 hx gx0 ex0) (MkMapRTRel ray by0 hy gy0 ey0) ->
                                    let gf = mapRTToGamma caB am raf bf0 rbf gf0 ef0
                                        gx = mapRTToGamma caB am rax bx0 rbx gx0 ex0
                                        gy = mapRTToGamma caB am ray by0 rby gy0 ey0
                                     in case apply2 caA rRel raf rax of
                                            Reveal a12 Refl -> case caApply caA a12 ray of
                                                Reveal ares Refl -> case apply2 caB cRel rbf rbx of
                                                    Reveal b12 Refl -> case caApply caB b12 rby of
                                                        Reveal bres Refl ->
                                                            MkMapRTRel ares bres (hRel raf rax ray hf hx hy) (hCRel raf rax ray rbf rbx rby gf gx gy) (caRefl caB bres)
                                )
                                cSv
                                ( \rb1 rb2 (MkMapRTRel ra1 b10 h1 g10 e10) (MkMapRTRel ra2 b20 h2 g20 e20) ->
                                    let g1 = mapRTToGamma caB am ra1 b10 rb1 g10 e10
                                        g2 = mapRTToGamma caB am ra2 b20 rb2 g20 e20
                                     in case apply2 caA rSv ra1 ra2 of
                                            Reveal ares Refl -> case apply2 caB cSv rb1 rb2 of
                                                Reveal bres Refl ->
                                                    MkMapRTRel ares bres (hSv ra1 ra2 h1 h2) (hCSv ra1 ra2 rb1 rb2 g1 g2) (caRefl caB bres)
                                )
                                cTot
                                ( \rbx (MkMapRTRel rax bx0 ex gx0 ex0) ->
                                    let gx = mapRTToGamma caB am rax bx0 rbx gx0 ex0
                                     in case hTot rax ex of
                                            MkSomeRel hr -> case caApply caA rTot rax of
                                                Reveal ares Refl -> case caApply caB cTot rbx of
                                                    Reveal bres Refl ->
                                                        MkSomeRel (MkMapRTRel ares bres hr (hCTot rax rbx gx) (caRefl caB bres))
                                )

-- | Functor identity law: @RT(gamma)(id_X) = id_(RT(gamma)(X))@.
rtMapId ::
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
        (eqB :: b -> b -> Type)
        (gamma :: a -> b -> Type)
        (x :: Type)
        (eqX :: x -> x -> a -> Type).
    foreach (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra a appA kA sA eqA ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    ApplicativeMorphism a b appA eqA appB eqB gamma ->
    RTSet a appA eqA x eqX ->
    RTMorEq b appB x x (MapRTRel a b eqB x x eqX gamma) (MapRTRel a b eqB x x eqX gamma)
rtMapId kB sB caA caB am setX =
    rtMorEqRefl kB sB caB (idRT kB sB caB (rtMapObj kB sB caA caB am setX))

-- | Functor composition law: @RT(gamma)(F ; G) = RT(gamma)(F) ; RT(gamma)(G)@.
rtMapComp ::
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
        (eqX :: x -> x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> a -> Type)
        (z :: Type)
        (eqZ :: z -> z -> a -> Type)
        (relF :: x -> y -> a -> Type)
        (relG :: y -> z -> a -> Type).
    foreach (kA :: a) (sA :: a) (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra a appA kA sA eqA ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    ApplicativeMorphism a b appA eqA appB eqB gamma ->
    RTMor a appA eqA x eqX y eqY relF ->
    RTMor a appA eqA y eqY z eqZ relG ->
    RTMorEq
        b
        appB
        x
        z
        (MapRTRel a b eqB x z (RTComp a appA kA sA x y z relF relG) gamma)
        (RTComp b appB kB sB x y z (MapRTRel a b eqB x y relF gamma) (MapRTRel a b eqB y z relG gamma))
rtMapComp kA sA kB sB caA caB am@(MkApplicativeMorphism _ closedA _ _) morF morG =
    case mkPairOps kA sA caA of
        MkPairOps _ _ pFstA lFstA pSndA lSndA _ _ _ ->
            case mkPairOps kB sB caB of
                poB ->
                    case mkAMApp1C caB am pFstA of
                        MkAMApp1C cP1 hCP1 -> case mkAMApp1C caB am pSndA of
                            MkAMApp1C cP2 hCP2 -> case mkFork1C kB sB caB poB cP1 cP2 of
                                MkFork1C eLR lE1 lE2 ->
                                    rtMorEqFromLeft
                                        kB
                                        sB
                                        caB
                                        (rtMapMor kB sB caA caB am (compRT kA sA caA morF morG))
                                        (compRT kB sB caB (rtMapMor kB sB caA caB am morF) (rtMapMor kB sB caA caB am morG))
                                        eLR
                                        ( \rb (MkMapRTRel ra rb0 (MkRTComp rf rg) grb0 eq0) ->
                                            let grb = mapRTToGamma caB am ra rb0 rb grb0 eq0
                                             in case kiComb kA sA caA of
                                                    Reveal kiA Refl -> case caApply caA ra kA of
                                                        Reveal ra1 Refl -> case caApply caA ra kiA of
                                                            Reveal ra2 Refl -> case caApply caA pFstA ra of
                                                                Reveal p1a Refl -> case caApply caA pSndA ra of
                                                                    Reveal p2a Refl -> case caApply caB cP1 rb of
                                                                        Reveal b1 Refl -> case caApply caB cP2 rb of
                                                                            Reveal b2 Refl ->
                                                                                let g1 = closedA p1a ra1 b1 (lFstA ra) (hCP1 ra rb grb)
                                                                                    g2 = closedA p2a ra2 b2 (lSndA ra) (hCP2 ra rb grb)
                                                                                 in MkRTComp
                                                                                        (MkMapRTRel ra1 b1 rf g1 (lE1 rb))
                                                                                        (MkMapRTRel ra2 b2 rg g2 (lE2 rb))
                                        )

-- | Functor congruence: equal morphisms in @RT(A)@ map to equal morphisms in @RT(B)@.
rtMapCong ::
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
        (y :: Type)
        (relF :: x -> y -> a -> Type)
        (relG :: x -> y -> a -> Type).
    IsCombinatoryAlgebra a appA kA sA eqA ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    ApplicativeMorphism a b appA eqA appB eqB gamma ->
    RTMorEq a appA x y relF relG ->
    RTMorEq b appB x y (MapRTRel a b eqB x y relF gamma) (MapRTRel a b eqB x y relG gamma)
rtMapCong caA caB am (MkRTMorEq eLR hLR eRL hRL) =
    case mkAMApp1C caB am eLR of
        MkAMApp1C cLR hCLR -> case mkAMApp1C caB am eRL of
            MkAMApp1C cRL hCRL ->
                MkRTMorEq
                    cLR
                    ( \rb (MkMapRTRel ra rb0 hf grb0 eq0) ->
                        let grb = mapRTToGamma caB am ra rb0 rb grb0 eq0
                         in case caApply caA eLR ra of
                                Reveal ares Refl -> case caApply caB cLR rb of
                                    Reveal bres Refl ->
                                        MkMapRTRel ares bres (hLR ra hf) (hCLR ra rb grb) (caRefl caB bres)
                    )
                    cRL
                    ( \rb (MkMapRTRel ra rb0 hg grb0 eq0) ->
                        let grb = mapRTToGamma caB am ra rb0 rb grb0 eq0
                         in case caApply caA eRL ra of
                                Reveal ares Refl -> case caApply caB cRL rb of
                                    Reveal bres Refl ->
                                        MkMapRTRel ares bres (hRL ra hg) (hCRL ra rb grb) (caRefl caB bres)
                    )

-- ---------------------------------------------------------------------------
-- 4. Finite-limit preservation
-- ---------------------------------------------------------------------------

-- | @RT(gamma)@ preserves the terminal object up to isomorphism in @RT(B)@.
rtMapPreservesTermIso ::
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
    RTIso b appB eqB kB sB RTUnit (MapRTRel a b eqB RTUnit RTUnit (RTTermEq a) gamma) RTUnit (RTTermEq b) (MapRTRel a b eqB RTUnit RTUnit (RTTermEq a) gamma) (RTTermEq b)
rtMapPreservesTermIso kA sA kB sB caA caB am@(MkApplicativeMorphism _ _ _ totG) =
    case mkIdC kB sB caB of
        MkIdC ic _ -> case totG kA of
            MkExists b0 gb0 -> case mkConstC kB caB b0 of
                MkConstC cBwd lBwd ->
                    rtSameCarrierIso
                        kB
                        sB
                        caB
                        (rtMapObj kB sB caA caB am (rtTermObj kA sA caA))
                        (rtTermObj kB sB caB)
                        ic
                        (\_ _ -> MkRTTermEq)
                        cBwd
                        (\rb _ -> MkMapRTRel kA b0 MkRTTermEq gb0 (lBwd rb))

-- | @RT(gamma)@ preserves binary products up to isomorphism in @RT(B)@.
rtMapPreservesProdIso ::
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
        (eqX :: x -> x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> a -> Type).
    foreach (kA :: a) (sA :: a) (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra a appA kA sA eqA ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    ApplicativeMorphism a b appA eqA appB eqB gamma ->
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
rtMapPreservesProdIso kA sA kB sB caA caB am@(MkApplicativeMorphism _ closedA _ _) setX@(MkRTSet satX _ _ _ _) setY@(MkRTSet satY _ _ _ _) =
    case mkPairOps kA sA caA of
        MkPairOps _ _ pFstA lFstA pSndA lSndA ppA p1LA p2LA ->
            case mkPairOps kB sB caB of
                poB@(MkPairOps _ _ pFstB lFstB pSndB lSndB _ _ _) ->
                    case mkAMApp1C caB am pFstA of
                        MkAMApp1C cP1 hCP1 -> case mkAMApp1C caB am pSndA of
                            MkAMApp1C cP2 hCP2 -> case mkFork1C kB sB caB poB cP1 cP2 of
                                MkFork1C cFwd lF1 lF2 -> case mkAMApp2C kB sB caA caB am ppA of
                                    MkAMApp2C cPP hCPP -> case mkCompC kB sB caB cPP pFstB of
                                        MkCompC ppF lPPF -> case mkS1C sB caB ppF pSndB of
                                            MkS1C cBwd lBwd ->
                                                rtSameCarrierIso
                                                    kB
                                                    sB
                                                    caB
                                                    (rtMapObj kB sB caA caB am (rtProdObj kA sA caA setX setY))
                                                    (rtProdObj kB sB caB (rtMapObj kB sB caA caB am setX) (rtMapObj kB sB caA caB am setY))
                                                    cFwd
                                                    ( \rb (MkMapRTRel ra rb0 (MkRTProdEq ex ey) grb0 eq0) ->
                                                        let grb = mapRTToGamma caB am ra rb0 rb grb0 eq0
                                                         in case kiComb kA sA caA of
                                                                Reveal kiA Refl -> case caApply caA ra kA of
                                                                    Reveal ra1 Refl -> case caApply caA ra kiA of
                                                                        Reveal ra2 Refl -> case caApply caA pFstA ra of
                                                                            Reveal p1a Refl -> case caApply caA pSndA ra of
                                                                                Reveal p2a Refl -> case caApply caB cP1 rb of
                                                                                    Reveal b1 Refl -> case caApply caB cP2 rb of
                                                                                        Reveal b2 Refl ->
                                                                                            let g1 = closedA p1a ra1 b1 (lFstA ra) (hCP1 ra rb grb)
                                                                                                g2 = closedA p2a ra2 b2 (lSndA ra) (hCP2 ra rb grb)
                                                                                             in MkRTProdEq
                                                                                                    (MkMapRTRel ra1 b1 ex g1 (lF1 rb))
                                                                                                    (MkMapRTRel ra2 b2 ey g2 (lF2 rb))
                                                    )
                                                    cBwd
                                                    ( \rb (MkRTProdEq (MkMapRTRel ra1 b10 ex g10 e10) (MkMapRTRel ra2 b20 ey g20 e20)) ->
                                                        case kiComb kA sA caA of
                                                            Reveal kiA Refl -> case kiComb kB sB caB of
                                                                Reveal kiB Refl -> case caApply caB rb kB of
                                                                    Reveal rb1 Refl -> case caApply caB rb kiB of
                                                                        Reveal rb2 Refl ->
                                                                            let g1 = mapRTToGamma caB am ra1 b10 rb1 g10 e10
                                                                                g2 = mapRTToGamma caB am ra2 b20 rb2 g20 e20
                                                                             in case apply2 caA ppA ra1 ra2 of
                                                                                    Reveal pa Refl -> case caApply caA pa kA of
                                                                                        Reveal pa1 Refl -> case caApply caA pa kiA of
                                                                                            Reveal pa2 Refl -> case caApply caB cPP rb1 of
                                                                                                Reveal cp1 Refl -> case caApply caB cp1 rb2 of
                                                                                                    Reveal bres Refl ->
                                                                                                        let eAll = useS1 caB pSndB rb cp1 (lBwd rb) (useComp caB cPP (lPPF rb) (lFstB rb)) (lSndB rb)
                                                                                                            pWit = MkRTProdEq (satX pa1 ra1 (p1LA ra1 ra2) ex) (satY pa2 ra2 (p2LA ra1 ra2) ey)
                                                                                                         in MkMapRTRel pa bres pWit (hCPP ra1 ra2 rb1 rb2 g1 g2) eAll
                                                    )

-- | First projection commutes with 'rtMapPreservesProdIso': @fwd ; fst_B = RT(gamma)(fst_A)@.
rtMapPreservesProdFst ::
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
        (eqX :: x -> x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> a -> Type).
    foreach (kA :: a) (sA :: a) (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra a appA kA sA eqA ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    ApplicativeMorphism a b appA eqA appB eqB gamma ->
    RTSet a appA eqA x eqX ->
    RTSet a appA eqA y eqY ->
    RTMorEq
        b
        appB
        (RTPair x y)
        x
        ( RTComp
            b
            appB
            kB
            sB
            (RTPair x y)
            (RTPair x y)
            x
            (MapRTRel a b eqB (RTPair x y) (RTPair x y) (RTProdEq a appA kA sA x y eqX eqY) gamma)
            (RTFstRel b appB kB sB x y (MapRTRel a b eqB x x eqX gamma) (MapRTRel a b eqB y y eqY gamma))
        )
        (MapRTRel a b eqB (RTPair x y) x (RTFstRel a appA kA sA x y eqX eqY) gamma)
rtMapPreservesProdFst kA sA kB sB caA caB am setX@(MkRTSet satX _ _ rtrX htrX) setY@(MkRTSet satY _ _ _ _) =
    case rtMapPreservesProdIso kA sA kB sB caA caB am setX setY of
        MkRTIso fwd _ _ _ ->
            let fstB = rtFstMor kB sB caB (rtMapObj kB sB caA caB am setX) (rtMapObj kB sB caA caB am setY)
                lhs = compRT kB sB caB fwd fstB
                rhs = rtMapMor kB sB caA caB am (rtFstMor kA sA caA setX setY)
             in case mkPairOps kA sA caA of
                    MkPairOps _ _ pFstA lFstA pSndA lSndA ppA p1LA p2LA ->
                        case mkPairOps kB sB caB of
                            MkPairOps _ _ pFstB lFstB pSndB lSndB _ _ _ ->
                                case rtExL sA caA setY of
                                    MkRTExL exLY hExLY ->
                                        case mkAMApp1C caB am pFstA of
                                            MkAMApp1C cP1 hCP1 -> case mkAMApp1C caB am pSndA of
                                                MkAMApp1C cP2 hCP2 -> case mkAMApp1C caB am exLY of
                                                    MkAMApp1C cExY hCExY -> case mkAMApp2C kB sB caA caB am rtrX of
                                                        MkAMApp2C cTrX hCTrX -> case mkAMApp2C kB sB caA caB am ppA of
                                                            MkAMApp2C cPP hCPP ->
                                                                case mkCompC kB sB caB cP1 pFstB of
                                                                    MkCompC f1 lF1 -> case mkCompC kB sB caB pFstB pSndB of
                                                                        MkCompC f2 lF2 -> case mkCompC kB sB caB cTrX f1 of
                                                                            MkCompC trA lTrA -> case mkS1C sB caB trA f2 of
                                                                                MkS1C leftC lLeftC -> case mkCompC kB sB caB cP2 pFstB of
                                                                                    MkCompC s1 lS1 -> case mkCompC kB sB caB cExY s1 of
                                                                                        MkCompC rightC lRightC -> case mkCompC kB sB caB cPP leftC of
                                                                                            MkCompC ppA1 lPPA1 -> case mkS1C sB caB ppA1 rightC of
                                                                                                MkS1C eLR lELR ->
                                                                                                    rtMorEqFromLeft
                                                                                                        kB
                                                                                                        sB
                                                                                                        caB
                                                                                                        lhs
                                                                                                        rhs
                                                                                                        eLR
                                                                                                        ( \r (MkRTComp (MkMapRTRel ra rb0 (MkRTProdEq ex1 ey1) grb0 eq0) (MkRTFstRel (MkMapRTRel ra2 b20 ex2 g20 e20) _)) ->
                                                                                                            case kiComb kA sA caA of
                                                                                                                Reveal kiA Refl -> case kiComb kB sB caB of
                                                                                                                    Reveal kiB Refl -> case caApply caB r kB of
                                                                                                                        Reveal r1 Refl -> case caApply caB r kiB of
                                                                                                                            Reveal r2 Refl -> case caApply caB r2 kB of
                                                                                                                                Reveal r21 Refl ->
                                                                                                                                    let gr1 = mapRTToGamma caB am ra rb0 r1 grb0 eq0
                                                                                                                                        gr21 = mapRTToGamma caB am ra2 b20 r21 g20 e20
                                                                                                                                     in case caApply caA ra kA of
                                                                                                                                            Reveal ra1 Refl -> case caApply caA ra kiA of
                                                                                                                                                Reveal ray1 Refl -> case caApply caA pFstA ra of
                                                                                                                                                    Reveal p1a Refl -> case caApply caA pSndA ra of
                                                                                                                                                        Reveal p2a Refl -> case caApply caA exLY p2a of
                                                                                                                                                            Reveal y1a Refl -> case apply2 caA rtrX p1a ra2 of
                                                                                                                                                                Reveal x1a Refl -> case apply2 caA ppA x1a y1a of
                                                                                                                                                                    Reveal pa Refl -> case caApply caA pa kA of
                                                                                                                                                                        Reveal pa1 Refl -> case caApply caA pa kiA of
                                                                                                                                                                            Reveal pa2 Refl -> case caApply caB cP1 r1 of
                                                                                                                                                                                Reveal bp1 Refl -> case caApply caB cP2 r1 of
                                                                                                                                                                                    Reveal bp2 Refl -> case caApply caB cExY bp2 of
                                                                                                                                                                                        Reveal by1 Refl -> case caApply caB cTrX bp1 of
                                                                                                                                                                                            Reveal ctr1 Refl -> case caApply caB ctr1 r21 of
                                                                                                                                                                                                Reveal bx1 Refl -> case caApply caB cPP bx1 of
                                                                                                                                                                                                    Reveal cpp1 Refl -> case caApply caB cpp1 by1 of
                                                                                                                                                                                                        Reveal bres Refl ->
                                                                                                                                                                                                            let eF1 = useComp caB cP1 (lF1 r) (lFstB r)
                                                                                                                                                                                                                eF2 = caTrans caB (useComp caB pFstB (lF2 r) (lSndB r)) (lFstB r2)
                                                                                                                                                                                                                eLeft = useS1 caB f2 r ctr1 (lLeftC r) (useComp caB cTrX (lTrA r) eF1) eF2
                                                                                                                                                                                                                eRight = useComp caB cExY (lRightC r) (useComp caB cP2 (lS1 r) (lFstB r))
                                                                                                                                                                                                                eAll = useS1 caB rightC r cpp1 (lELR r) (useComp caB cPP (lPPA1 r) eLeft) eRight
                                                                                                                                                                                                                ex1' = satX p1a ra1 (lFstA ra) ex1
                                                                                                                                                                                                                ey1' = satY p2a ray1 (lSndA ra) ey1
                                                                                                                                                                                                                gx1 = hCTrX p1a ra2 bp1 r21 (hCP1 ra r1 gr1) gr21
                                                                                                                                                                                                                gy1 = hCExY p2a bp2 (hCP2 ra r1 gr1)
                                                                                                                                                                                                                gPa = hCPP x1a y1a bx1 by1 gx1 gy1
                                                                                                                                                                                                                fWit = MkRTFstRel (satX pa1 x1a (p1LA x1a y1a) (htrX p1a ra2 ex1' ex2)) (satY pa2 y1a (p2LA x1a y1a) (hExLY p2a ey1'))
                                                                                                                                                                                                             in MkMapRTRel pa bres fWit gPa eAll
                                                                                                        )

-- | Second projection commutes with 'rtMapPreservesProdIso': @fwd ; snd_B = RT(gamma)(snd_A)@.
rtMapPreservesProdSnd ::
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
        (eqX :: x -> x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> a -> Type).
    foreach (kA :: a) (sA :: a) (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra a appA kA sA eqA ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    ApplicativeMorphism a b appA eqA appB eqB gamma ->
    RTSet a appA eqA x eqX ->
    RTSet a appA eqA y eqY ->
    RTMorEq
        b
        appB
        (RTPair x y)
        y
        ( RTComp
            b
            appB
            kB
            sB
            (RTPair x y)
            (RTPair x y)
            y
            (MapRTRel a b eqB (RTPair x y) (RTPair x y) (RTProdEq a appA kA sA x y eqX eqY) gamma)
            (RTSndRel b appB kB sB x y (MapRTRel a b eqB x x eqX gamma) (MapRTRel a b eqB y y eqY gamma))
        )
        (MapRTRel a b eqB (RTPair x y) y (RTSndRel a appA kA sA x y eqX eqY) gamma)
rtMapPreservesProdSnd kA sA kB sB caA caB am setX@(MkRTSet satX _ _ _ _) setY@(MkRTSet satY _ _ rtrY htrY) =
    case rtMapPreservesProdIso kA sA kB sB caA caB am setX setY of
        MkRTIso fwd _ _ _ ->
            let sndB = rtSndMor kB sB caB (rtMapObj kB sB caA caB am setX) (rtMapObj kB sB caA caB am setY)
                lhs = compRT kB sB caB fwd sndB
                rhs = rtMapMor kB sB caA caB am (rtSndMor kA sA caA setX setY)
             in case mkPairOps kA sA caA of
                    MkPairOps _ _ pFstA lFstA pSndA lSndA ppA p1LA p2LA ->
                        case mkPairOps kB sB caB of
                            MkPairOps _ _ pFstB lFstB pSndB lSndB _ _ _ ->
                                case rtExL sA caA setX of
                                    MkRTExL exLX hExLX ->
                                        case mkAMApp1C caB am pFstA of
                                            MkAMApp1C cP1 hCP1 -> case mkAMApp1C caB am pSndA of
                                                MkAMApp1C cP2 hCP2 -> case mkAMApp1C caB am exLX of
                                                    MkAMApp1C cExX hCExX -> case mkAMApp2C kB sB caA caB am rtrY of
                                                        MkAMApp2C cTrY hCTrY -> case mkAMApp2C kB sB caA caB am ppA of
                                                            MkAMApp2C cPP hCPP ->
                                                                case mkCompC kB sB caB cP1 pFstB of
                                                                    MkCompC f1 lF1 -> case mkCompC kB sB caB cExX f1 of
                                                                        MkCompC leftC lLeftC -> case mkCompC kB sB caB cP2 pFstB of
                                                                            MkCompC s1 lS1 -> case mkCompC kB sB caB pSndB pSndB of
                                                                                MkCompC s2 lS2 -> case mkCompC kB sB caB cTrY s1 of
                                                                                    MkCompC trA lTrA -> case mkS1C sB caB trA s2 of
                                                                                        MkS1C rightC lRightC -> case mkCompC kB sB caB cPP leftC of
                                                                                            MkCompC ppA1 lPPA1 -> case mkS1C sB caB ppA1 rightC of
                                                                                                MkS1C eLR lELR ->
                                                                                                    rtMorEqFromLeft
                                                                                                        kB
                                                                                                        sB
                                                                                                        caB
                                                                                                        lhs
                                                                                                        rhs
                                                                                                        eLR
                                                                                                        ( \r (MkRTComp (MkMapRTRel ra rb0 (MkRTProdEq ex1 ey1) grb0 eq0) (MkRTSndRel _ (MkMapRTRel ra2 b20 ey2 g20 e20))) ->
                                                                                                            case kiComb kA sA caA of
                                                                                                                Reveal kiA Refl -> case kiComb kB sB caB of
                                                                                                                    Reveal kiB Refl -> case caApply caB r kB of
                                                                                                                        Reveal r1 Refl -> case caApply caB r kiB of
                                                                                                                            Reveal r2 Refl -> case caApply caB r2 kiB of
                                                                                                                                Reveal r22 Refl ->
                                                                                                                                    let gr1 = mapRTToGamma caB am ra rb0 r1 grb0 eq0
                                                                                                                                        gr22 = mapRTToGamma caB am ra2 b20 r22 g20 e20
                                                                                                                                     in case caApply caA ra kA of
                                                                                                                                            Reveal ra1 Refl -> case caApply caA ra kiA of
                                                                                                                                                Reveal ray1 Refl -> case caApply caA pFstA ra of
                                                                                                                                                    Reveal p1a Refl -> case caApply caA pSndA ra of
                                                                                                                                                        Reveal p2a Refl -> case caApply caA exLX p1a of
                                                                                                                                                            Reveal x1a Refl -> case apply2 caA rtrY p2a ra2 of
                                                                                                                                                                Reveal y1a Refl -> case apply2 caA ppA x1a y1a of
                                                                                                                                                                    Reveal pa Refl -> case caApply caA pa kA of
                                                                                                                                                                        Reveal pa1 Refl -> case caApply caA pa kiA of
                                                                                                                                                                            Reveal pa2 Refl -> case caApply caB cP1 r1 of
                                                                                                                                                                                Reveal bp1 Refl -> case caApply caB cP2 r1 of
                                                                                                                                                                                    Reveal bp2 Refl -> case caApply caB cExX bp1 of
                                                                                                                                                                                        Reveal bx1 Refl -> case caApply caB cTrY bp2 of
                                                                                                                                                                                            Reveal ctr1 Refl -> case caApply caB ctr1 r22 of
                                                                                                                                                                                                Reveal by1 Refl -> case caApply caB cPP bx1 of
                                                                                                                                                                                                    Reveal cpp1 Refl -> case caApply caB cpp1 by1 of
                                                                                                                                                                                                        Reveal bres Refl ->
                                                                                                                                                                                                            let eLeft = useComp caB cExX (lLeftC r) (useComp caB cP1 (lF1 r) (lFstB r))
                                                                                                                                                                                                                eS1 = useComp caB cP2 (lS1 r) (lFstB r)
                                                                                                                                                                                                                eS2 = caTrans caB (useComp caB pSndB (lS2 r) (lSndB r)) (lSndB r2)
                                                                                                                                                                                                                eRight = useS1 caB s2 r ctr1 (lRightC r) (useComp caB cTrY (lTrA r) eS1) eS2
                                                                                                                                                                                                                eAll = useS1 caB rightC r cpp1 (lELR r) (useComp caB cPP (lPPA1 r) eLeft) eRight
                                                                                                                                                                                                                ex1' = satX p1a ra1 (lFstA ra) ex1
                                                                                                                                                                                                                ey1' = satY p2a ray1 (lSndA ra) ey1
                                                                                                                                                                                                                gx1 = hCExX p1a bp1 (hCP1 ra r1 gr1)
                                                                                                                                                                                                                gy1 = hCTrY p2a ra2 bp2 r22 (hCP2 ra r1 gr1) gr22
                                                                                                                                                                                                                gPa = hCPP x1a y1a bx1 by1 gx1 gy1
                                                                                                                                                                                                                sWit = MkRTSndRel (satX pa1 x1a (p1LA x1a y1a) (hExLX p1a ex1')) (satY pa2 y1a (p2LA x1a y1a) (htrY p2a ra2 ey1' ey2))
                                                                                                                                                                                                             in MkMapRTRel pa bres sWit gPa eAll
                                                                                                        )

-- | @RT(gamma)@ preserves equalizers up to isomorphism in @RT(B)@.
rtMapPreservesEqIso ::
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
        (eqX :: x -> x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> a -> Type)
        (relF :: x -> y -> a -> Type)
        (relG :: x -> y -> a -> Type).
    foreach (kA :: a) (sA :: a) (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra a appA kA sA eqA ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    ApplicativeMorphism a b appA eqA appB eqB gamma ->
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
rtMapPreservesEqIso kA sA kB sB caA caB am@(MkApplicativeMorphism _ closedA _ _) morF@(MkRTMor (MkRTSet satX _ _ _ _) _ satF _ _ _ _ _ _ _ _ _ _) morG@(MkRTMor _ _ satG _ _ _ _ _ _ _ _ _ _) =
    case mkPairOps kA sA caA of
        MkPairOps _ _ pFstA lFstA pSndA lSndA ppA p1LA p2LA ->
            case mkPairOps kB sB caB of
                poB@(MkPairOps _ _ pFstB lFstB pSndB lSndB _ _ _) ->
                    case mkAMApp1C caB am pFstA of
                        MkAMApp1C cP1 hCP1 -> case mkAMApp1C caB am pSndA of
                            MkAMApp1C cP2 hCP2 -> case mkCompC kB sB caB cP1 cP2 of
                                MkCompC c21 lC21 -> case mkCompC kB sB caB cP2 cP2 of
                                    MkCompC c22 lC22 -> case mkFork1C kB sB caB poB c21 c22 of
                                        MkFork1C cR lCR1 lCR2 -> case mkFork1C kB sB caB poB cP1 cR of
                                            MkFork1C cFwd lF1 lF2 -> case mkAMApp2C kB sB caA caB am ppA of
                                                MkAMApp2C cPP hCPP ->
                                                    case mkCompC kB sB caB pFstB pSndB of
                                                        MkCompC b21 lB21 -> case mkCompC kB sB caB pSndB pSndB of
                                                            MkCompC b22 lB22 -> case mkCompC kB sB caB cPP b21 of
                                                                MkCompC ppR lPPR -> case mkS1C sB caB ppR b22 of
                                                                    MkS1C bPairR lBPR -> case mkCompC kB sB caB cPP pFstB of
                                                                        MkCompC ppL lPPL -> case mkS1C sB caB ppL bPairR of
                                                                            MkS1C cBwd lBwd ->
                                                                                rtSameCarrierIso
                                                                                    kB
                                                                                    sB
                                                                                    caB
                                                                                    (rtMapObj kB sB caA caB am (rtEqObj kA sA caA morF morG))
                                                                                    (rtEqObj kB sB caB (rtMapMor kB sB caA caB am morF) (rtMapMor kB sB caA caB am morG))
                                                                                    cFwd
                                                                                    ( \rb (MkMapRTRel ra rb0 (MkRTEqObjEq ex rf rg) grb0 eq0) ->
                                                                                        let grb = mapRTToGamma caB am ra rb0 rb grb0 eq0
                                                                                         in case kiComb kA sA caA of
                                                                                                Reveal kiA Refl -> case kiComb kB sB caB of
                                                                                                    Reveal kiB Refl -> case caApply caA ra kA of
                                                                                                        Reveal ra1 Refl -> case caApply caA ra kiA of
                                                                                                            Reveal ra2 Refl -> case caApply caA ra2 kA of
                                                                                                                Reveal ra21 Refl -> case caApply caA ra2 kiA of
                                                                                                                    Reveal ra22 Refl -> case caApply caA pFstA ra of
                                                                                                                        Reveal p1a Refl -> case caApply caA pSndA ra of
                                                                                                                            Reveal p2a Refl -> case caApply caA pFstA p2a of
                                                                                                                                Reveal p21a Refl -> case caApply caA pSndA p2a of
                                                                                                                                    Reveal p22a Refl -> case caApply caB cP1 rb of
                                                                                                                                        Reveal b1 Refl -> case caApply caB cP2 rb of
                                                                                                                                            Reveal b2 Refl -> case caApply caB cP1 b2 of
                                                                                                                                                Reveal b21v Refl -> case caApply caB cP2 b2 of
                                                                                                                                                    Reveal b22v Refl -> case caApply caB cFwd rb of
                                                                                                                                                        Reveal cf Refl -> case caApply caB cf kiB of
                                                                                                                                                            Reveal cf2 Refl -> case caApply caB cR rb of
                                                                                                                                                                Reveal crr Refl ->
                                                                                                                                                                    let g1 = closedA p1a ra1 b1 (lFstA ra) (hCP1 ra rb grb)
                                                                                                                                                                        g21 = closedA p21a ra21 b21v (caTrans caA (lFstA p2a) (p1Eq kA caA p2a ra2 (lSndA ra))) (hCP1 p2a b2 (hCP2 ra rb grb))
                                                                                                                                                                        g22 = closedA p22a ra22 b22v (caTrans caA (lSndA p2a) (p2Eq kA sA caA p2a ra2 (lSndA ra))) (hCP2 p2a b2 (hCP2 ra rb grb))
                                                                                                                                                                        e21 = caTrans caB (p1Eq kB caB cf2 crr (lF2 rb)) (caTrans caB (lCR1 rb) (lC21 rb))
                                                                                                                                                                        e22 = caTrans caB (p2Eq kB sB caB cf2 crr (lF2 rb)) (caTrans caB (lCR2 rb) (lC22 rb))
                                                                                                                                                                     in MkRTEqObjEq
                                                                                                                                                                            (MkMapRTRel ra1 b1 ex g1 (lF1 rb))
                                                                                                                                                                            (MkMapRTRel ra21 b21v rf g21 e21)
                                                                                                                                                                            (MkMapRTRel ra22 b22v rg g22 e22)
                                                                                    )
                                                                                    cBwd
                                                                                    ( \rb (MkRTEqObjEq (MkMapRTRel ra1 b10 ex g10 e10) (MkMapRTRel ra21 b210 rf g210 e210) (MkMapRTRel ra22 b220 rg g220 e220)) ->
                                                                                        case kiComb kA sA caA of
                                                                                            Reveal kiA Refl -> case kiComb kB sB caB of
                                                                                                Reveal kiB Refl -> case caApply caB rb kB of
                                                                                                    Reveal rb1 Refl -> case caApply caB rb kiB of
                                                                                                        Reveal rb2 Refl -> case caApply caB rb2 kB of
                                                                                                            Reveal rb21 Refl -> case caApply caB rb2 kiB of
                                                                                                                Reveal rb22 Refl ->
                                                                                                                    let g1 = mapRTToGamma caB am ra1 b10 rb1 g10 e10
                                                                                                                        g21 = mapRTToGamma caB am ra21 b210 rb21 g210 e210
                                                                                                                        g22 = mapRTToGamma caB am ra22 b220 rb22 g220 e220
                                                                                                                     in case apply2 caA ppA ra21 ra22 of
                                                                                                                            Reveal pa2 Refl -> case apply2 caA ppA ra1 pa2 of
                                                                                                                                Reveal pa Refl -> case caApply caA pa kA of
                                                                                                                                    Reveal pa1v Refl -> case caApply caA pa kiA of
                                                                                                                                        Reveal pa2v Refl -> case caApply caA pa2v kA of
                                                                                                                                            Reveal pa21v Refl -> case caApply caA pa2v kiA of
                                                                                                                                                Reveal pa22v Refl -> case caApply caB cPP rb21 of
                                                                                                                                                    Reveal cp21 Refl -> case caApply caB cp21 rb22 of
                                                                                                                                                        Reveal bp2 Refl -> case caApply caB cPP rb1 of
                                                                                                                                                            Reveal cp1 Refl -> case caApply caB cp1 bp2 of
                                                                                                                                                                Reveal bres Refl ->
                                                                                                                                                                    let eB21 = caTrans caB (useComp caB pFstB (lB21 rb) (lSndB rb)) (lFstB rb2)
                                                                                                                                                                        eB22 = caTrans caB (useComp caB pSndB (lB22 rb) (lSndB rb)) (lSndB rb2)
                                                                                                                                                                        ePR = useS1 caB b22 rb cp21 (lBPR rb) (useComp caB cPP (lPPR rb) eB21) eB22
                                                                                                                                                                        eAll = useS1 caB bPairR rb cp1 (lBwd rb) (useComp caB cPP (lPPL rb) (lFstB rb)) ePR
                                                                                                                                                                        ePa2 = p2LA ra1 pa2
                                                                                                                                                                        ePa21 = caTrans caA (p1Eq kA caA pa2v pa2 ePa2) (p1LA ra21 ra22)
                                                                                                                                                                        ePa22 = caTrans caA (p2Eq kA sA caA pa2v pa2 ePa2) (p2LA ra21 ra22)
                                                                                                                                                                        eqWit = MkRTEqObjEq (satX pa1v ra1 (p1LA ra1 pa2) ex) (satF pa21v ra21 ePa21 rf) (satG pa22v ra22 ePa22 rg)
                                                                                                                                                                        gPa2 = hCPP ra21 ra22 rb21 rb22 g21 g22
                                                                                                                                                                        gPa = hCPP ra1 pa2 rb1 bp2 g1 gPa2
                                                                                                                                                                     in MkMapRTRel pa bres eqWit gPa eAll
                                                                                    )

-- | Equalizer inclusion commutes with 'rtMapPreservesEqIso': @fwd ; eqIncl_B = RT(gamma)(eqIncl_A)@.
rtMapPreservesEqIncl ::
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
        (eqX :: x -> x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> a -> Type)
        (relF :: x -> y -> a -> Type)
        (relG :: x -> y -> a -> Type).
    foreach (kA :: a) (sA :: a) (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra a appA kA sA eqA ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    ApplicativeMorphism a b appA eqA appB eqB gamma ->
    RTMor a appA eqA x eqX y eqY relF ->
    RTMor a appA eqA x eqX y eqY relG ->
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
            x
            x
            (MapRTRel a b eqB x x (RTEqObjEq a appA kA sA x y eqX relF relG) gamma)
            (RTEqObjEq b appB kB sB x y (MapRTRel a b eqB x x eqX gamma) (MapRTRel a b eqB x y relF gamma) (MapRTRel a b eqB x y relG gamma))
        )
        (MapRTRel a b eqB x x (RTEqObjEq a appA kA sA x y eqX relF relG) gamma)
rtMapPreservesEqIncl kA sA kB sB caA caB am morF morG =
    case rtMapPreservesEqIso kA sA kB sB caA caB am morF morG of
        MkRTIso _ _ eqId _ -> eqId

-- | @RT(gamma)@ preserves pullbacks up to isomorphism in @RT(B)@.
rtMapPreservesPbIso ::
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
        (eqX :: x -> x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> a -> Type)
        (z :: Type)
        (eqZ :: z -> z -> a -> Type)
        (relF :: x -> z -> a -> Type)
        (relG :: y -> z -> a -> Type).
    foreach (kA :: a) (sA :: a) (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra a appA kA sA eqA ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    ApplicativeMorphism a b appA eqA appB eqB gamma ->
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
rtMapPreservesPbIso kA sA kB sB caA caB am@(MkApplicativeMorphism _ closedA _ _) morF@(MkRTMor (MkRTSet satX _ _ _ _) _ satF _ _ _ _ _ _ _ _ _ _) morG@(MkRTMor (MkRTSet satY _ _ _ _) _ satG _ _ _ _ _ _ _ _ _ _) =
    case mkPairOps kA sA caA of
        MkPairOps _ _ pFstA lFstA pSndA lSndA ppA p1LA p2LA ->
            case mkPairOps kB sB caB of
                poB@(MkPairOps _ _ pFstB lFstB pSndB lSndB _ _ _) ->
                    case mkAMApp1C caB am pFstA of
                        MkAMApp1C cP1 hCP1 -> case mkAMApp1C caB am pSndA of
                            MkAMApp1C cP2 hCP2 ->
                                case mkCompC kB sB caB cP1 cP1 of
                                    MkCompC c11 lC11 -> case mkCompC kB sB caB cP2 cP1 of
                                        MkCompC c12 lC12 -> case mkCompC kB sB caB cP1 cP2 of
                                            MkCompC c21 lC21 -> case mkCompC kB sB caB cP2 cP2 of
                                                MkCompC c22 lC22 -> case mkFork1C kB sB caB poB c11 c12 of
                                                    MkFork1C cL lCL1 lCL2 -> case mkFork1C kB sB caB poB c21 c22 of
                                                        MkFork1C cR lCR1 lCR2 -> case mkFork1C kB sB caB poB cL cR of
                                                            MkFork1C cFwd lF1 lF2 ->
                                                                case mkAMApp2C kB sB caA caB am ppA of
                                                                    MkAMApp2C cPP hCPP ->
                                                                        case mkCompC kB sB caB pFstB pFstB of
                                                                            MkCompC b11 lB11 -> case mkCompC kB sB caB pSndB pFstB of
                                                                                MkCompC b12 lB12 -> case mkCompC kB sB caB pFstB pSndB of
                                                                                    MkCompC b21 lB21 -> case mkCompC kB sB caB pSndB pSndB of
                                                                                        MkCompC b22 lB22 -> case mkCompC kB sB caB cPP b11 of
                                                                                            MkCompC ppL1 lPPL1 -> case mkS1C sB caB ppL1 b12 of
                                                                                                MkS1C bPairL lBPL -> case mkCompC kB sB caB cPP b21 of
                                                                                                    MkCompC ppR1 lPPR1 -> case mkS1C sB caB ppR1 b22 of
                                                                                                        MkS1C bPairR lBPR -> case mkCompC kB sB caB cPP bPairL of
                                                                                                            MkCompC ppAll lPPAll -> case mkS1C sB caB ppAll bPairR of
                                                                                                                MkS1C cBwd lBwd ->
                                                                                                                    rtSameCarrierIso
                                                                                                                        kB
                                                                                                                        sB
                                                                                                                        caB
                                                                                                                        (rtMapObj kB sB caA caB am (rtPbObj kA sA caA morF morG))
                                                                                                                        (rtPbObj kB sB caB (rtMapMor kB sB caA caB am morF) (rtMapMor kB sB caA caB am morG))
                                                                                                                        cFwd
                                                                                                                        ( \rb (MkMapRTRel ra rb0 (MkRTPbEq ex ey rf rg) grb0 eq0) ->
                                                                                                                            let grb = mapRTToGamma caB am ra rb0 rb grb0 eq0
                                                                                                                             in case kiComb kA sA caA of
                                                                                                                                    Reveal kiA Refl -> case kiComb kB sB caB of
                                                                                                                                        Reveal kiB Refl -> case caApply caA ra kA of
                                                                                                                                            Reveal ra1 Refl -> case caApply caA ra kiA of
                                                                                                                                                Reveal ra2 Refl -> case caApply caA ra1 kA of
                                                                                                                                                    Reveal ra11 Refl -> case caApply caA ra1 kiA of
                                                                                                                                                        Reveal ra12 Refl -> case caApply caA ra2 kA of
                                                                                                                                                            Reveal ra21 Refl -> case caApply caA ra2 kiA of
                                                                                                                                                                Reveal ra22 Refl -> case caApply caA pFstA ra of
                                                                                                                                                                    Reveal p1a Refl -> case caApply caA pSndA ra of
                                                                                                                                                                        Reveal p2a Refl -> case caApply caA pFstA p1a of
                                                                                                                                                                            Reveal p11a Refl -> case caApply caA pSndA p1a of
                                                                                                                                                                                Reveal p12a Refl -> case caApply caA pFstA p2a of
                                                                                                                                                                                    Reveal p21a Refl -> case caApply caA pSndA p2a of
                                                                                                                                                                                        Reveal p22a Refl -> case caApply caB cP1 rb of
                                                                                                                                                                                            Reveal b1 Refl -> case caApply caB cP2 rb of
                                                                                                                                                                                                Reveal b2 Refl -> case caApply caB cP1 b1 of
                                                                                                                                                                                                    Reveal b11v Refl -> case caApply caB cP2 b1 of
                                                                                                                                                                                                        Reveal b12v Refl -> case caApply caB cP1 b2 of
                                                                                                                                                                                                            Reveal b21v Refl -> case caApply caB cP2 b2 of
                                                                                                                                                                                                                Reveal b22v Refl -> case caApply caB cFwd rb of
                                                                                                                                                                                                                    Reveal cf Refl -> case caApply caB cf kB of
                                                                                                                                                                                                                        Reveal cf1 Refl -> case caApply caB cf kiB of
                                                                                                                                                                                                                            Reveal cf2 Refl -> case caApply caB cL rb of
                                                                                                                                                                                                                                Reveal clr Refl -> case caApply caB cR rb of
                                                                                                                                                                                                                                    Reveal crr Refl ->
                                                                                                                                                                                                                                        let g11 = closedA p11a ra11 b11v (caTrans caA (lFstA p1a) (p1Eq kA caA p1a ra1 (lFstA ra))) (hCP1 p1a b1 (hCP1 ra rb grb))
                                                                                                                                                                                                                                            g12 = closedA p12a ra12 b12v (caTrans caA (lSndA p1a) (p2Eq kA sA caA p1a ra1 (lFstA ra))) (hCP2 p1a b1 (hCP1 ra rb grb))
                                                                                                                                                                                                                                            g21 = closedA p21a ra21 b21v (caTrans caA (lFstA p2a) (p1Eq kA caA p2a ra2 (lSndA ra))) (hCP1 p2a b2 (hCP2 ra rb grb))
                                                                                                                                                                                                                                            g22 = closedA p22a ra22 b22v (caTrans caA (lSndA p2a) (p2Eq kA sA caA p2a ra2 (lSndA ra))) (hCP2 p2a b2 (hCP2 ra rb grb))
                                                                                                                                                                                                                                            e11 = caTrans caB (p1Eq kB caB cf1 clr (lF1 rb)) (caTrans caB (lCL1 rb) (lC11 rb))
                                                                                                                                                                                                                                            e12 = caTrans caB (p2Eq kB sB caB cf1 clr (lF1 rb)) (caTrans caB (lCL2 rb) (lC12 rb))
                                                                                                                                                                                                                                            e21 = caTrans caB (p1Eq kB caB cf2 crr (lF2 rb)) (caTrans caB (lCR1 rb) (lC21 rb))
                                                                                                                                                                                                                                            e22 = caTrans caB (p2Eq kB sB caB cf2 crr (lF2 rb)) (caTrans caB (lCR2 rb) (lC22 rb))
                                                                                                                                                                                                                                         in MkRTPbEq
                                                                                                                                                                                                                                                (MkMapRTRel ra11 b11v ex g11 e11)
                                                                                                                                                                                                                                                (MkMapRTRel ra12 b12v ey g12 e12)
                                                                                                                                                                                                                                                (MkMapRTRel ra21 b21v rf g21 e21)
                                                                                                                                                                                                                                                (MkMapRTRel ra22 b22v rg g22 e22)
                                                                                                                        )
                                                                                                                        cBwd
                                                                                                                        ( \rb (MkRTPbEq (MkMapRTRel ra11 b110 ex g110 e110) (MkMapRTRel ra12 b120 ey g120 e120) (MkMapRTRel ra21 b210 rf g210 e210) (MkMapRTRel ra22 b220 rg g220 e220)) ->
                                                                                                                            case kiComb kA sA caA of
                                                                                                                                Reveal kiA Refl -> case kiComb kB sB caB of
                                                                                                                                    Reveal kiB Refl -> case caApply caB rb kB of
                                                                                                                                        Reveal rb1 Refl -> case caApply caB rb kiB of
                                                                                                                                            Reveal rb2 Refl -> case caApply caB rb1 kB of
                                                                                                                                                Reveal rb11 Refl -> case caApply caB rb1 kiB of
                                                                                                                                                    Reveal rb12 Refl -> case caApply caB rb2 kB of
                                                                                                                                                        Reveal rb21 Refl -> case caApply caB rb2 kiB of
                                                                                                                                                            Reveal rb22 Refl ->
                                                                                                                                                                let g11 = mapRTToGamma caB am ra11 b110 rb11 g110 e110
                                                                                                                                                                    g12 = mapRTToGamma caB am ra12 b120 rb12 g120 e120
                                                                                                                                                                    g21 = mapRTToGamma caB am ra21 b210 rb21 g210 e210
                                                                                                                                                                    g22 = mapRTToGamma caB am ra22 b220 rb22 g220 e220
                                                                                                                                                                 in case apply2 caA ppA ra11 ra12 of
                                                                                                                                                                        Reveal pa1 Refl -> case apply2 caA ppA ra21 ra22 of
                                                                                                                                                                            Reveal pa2 Refl -> case apply2 caA ppA pa1 pa2 of
                                                                                                                                                                                Reveal pa Refl -> case caApply caA pa kA of
                                                                                                                                                                                    Reveal pa1v Refl -> case caApply caA pa kiA of
                                                                                                                                                                                        Reveal pa2v Refl -> case caApply caA pa1v kA of
                                                                                                                                                                                            Reveal pa11v Refl -> case caApply caA pa1v kiA of
                                                                                                                                                                                                Reveal pa12v Refl -> case caApply caA pa2v kA of
                                                                                                                                                                                                    Reveal pa21v Refl -> case caApply caA pa2v kiA of
                                                                                                                                                                                                        Reveal pa22v Refl -> case caApply caB cPP rb11 of
                                                                                                                                                                                                            Reveal cp11 Refl -> case caApply caB cp11 rb12 of
                                                                                                                                                                                                                Reveal bp1 Refl -> case caApply caB cPP rb21 of
                                                                                                                                                                                                                    Reveal cp21 Refl -> case caApply caB cp21 rb22 of
                                                                                                                                                                                                                        Reveal bp2 Refl -> case caApply caB cPP bp1 of
                                                                                                                                                                                                                            Reveal cpAll Refl -> case caApply caB cpAll bp2 of
                                                                                                                                                                                                                                Reveal bres Refl ->
                                                                                                                                                                                                                                    let eB11 = caTrans caB (useComp caB pFstB (lB11 rb) (lFstB rb)) (lFstB rb1)
                                                                                                                                                                                                                                        eB12 = caTrans caB (useComp caB pSndB (lB12 rb) (lFstB rb)) (lSndB rb1)
                                                                                                                                                                                                                                        eB21 = caTrans caB (useComp caB pFstB (lB21 rb) (lSndB rb)) (lFstB rb2)
                                                                                                                                                                                                                                        eB22 = caTrans caB (useComp caB pSndB (lB22 rb) (lSndB rb)) (lSndB rb2)
                                                                                                                                                                                                                                        ePL = useS1 caB b12 rb cp11 (lBPL rb) (useComp caB cPP (lPPL1 rb) eB11) eB12
                                                                                                                                                                                                                                        ePR = useS1 caB b22 rb cp21 (lBPR rb) (useComp caB cPP (lPPR1 rb) eB21) eB22
                                                                                                                                                                                                                                        eAll = useS1 caB bPairR rb cpAll (lBwd rb) (useComp caB cPP (lPPAll rb) ePL) ePR
                                                                                                                                                                                                                                        ePa1 = p1LA pa1 pa2
                                                                                                                                                                                                                                        ePa2 = p2LA pa1 pa2
                                                                                                                                                                                                                                        ePa11 = caTrans caA (p1Eq kA caA pa1v pa1 ePa1) (p1LA ra11 ra12)
                                                                                                                                                                                                                                        ePa12 = caTrans caA (p2Eq kA sA caA pa1v pa1 ePa1) (p2LA ra11 ra12)
                                                                                                                                                                                                                                        ePa21 = caTrans caA (p1Eq kA caA pa2v pa2 ePa2) (p1LA ra21 ra22)
                                                                                                                                                                                                                                        ePa22 = caTrans caA (p2Eq kA sA caA pa2v pa2 ePa2) (p2LA ra21 ra22)
                                                                                                                                                                                                                                        pbWit = MkRTPbEq (satX pa11v ra11 ePa11 ex) (satY pa12v ra12 ePa12 ey) (satF pa21v ra21 ePa21 rf) (satG pa22v ra22 ePa22 rg)
                                                                                                                                                                                                                                        gPa1 = hCPP ra11 ra12 rb11 rb12 g11 g12
                                                                                                                                                                                                                                        gPa2 = hCPP ra21 ra22 rb21 rb22 g21 g22
                                                                                                                                                                                                                                        gPa = hCPP pa1 pa2 bp1 bp2 gPa1 gPa2
                                                                                                                                                                                                                                     in MkMapRTRel pa bres pbWit gPa eAll
                                                                                                                        )

-- | First pullback leg commutes with 'rtMapPreservesPbIso': @fwd ; pbP1_B = RT(gamma)(pbP1_A)@.
rtMapPreservesPbP1 ::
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
        (eqX :: x -> x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> a -> Type)
        (z :: Type)
        (eqZ :: z -> z -> a -> Type)
        (relF :: x -> z -> a -> Type)
        (relG :: y -> z -> a -> Type).
    foreach (kA :: a) (sA :: a) (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra a appA kA sA eqA ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    ApplicativeMorphism a b appA eqA appB eqB gamma ->
    RTMor a appA eqA x eqX z eqZ relF ->
    RTMor a appA eqA y eqY z eqZ relG ->
    RTMorEq
        b
        appB
        (RTPair x y)
        x
        ( RTComp
            b
            appB
            kB
            sB
            (RTPair x y)
            (RTPair x y)
            x
            (MapRTRel a b eqB (RTPair x y) (RTPair x y) (RTPbEq a appA kA sA x y z eqX eqY relF relG) gamma)
            (RTPbP1Rel b appB kB sB x y z (MapRTRel a b eqB x x eqX gamma) (MapRTRel a b eqB y y eqY gamma) (MapRTRel a b eqB x z relF gamma) (MapRTRel a b eqB y z relG gamma))
        )
        (MapRTRel a b eqB (RTPair x y) x (RTPbP1Rel a appA kA sA x y z eqX eqY relF relG) gamma)
rtMapPreservesPbP1 kA sA kB sB caA caB am morF@(MkRTMor (MkRTSet satX _ _ rtrX htrX) _ satF _ _ _ _ _ _ _ _ _ _) morG@(MkRTMor setY@(MkRTSet satY _ _ _ _) _ satG _ _ _ _ _ _ _ _ _ _) =
    case rtMapPreservesPbIso kA sA kB sB caA caB am morF morG of
        MkRTIso fwd _ _ _ ->
            let p1B = rtPbP1Mor kB sB caB (rtMapMor kB sB caA caB am morF) (rtMapMor kB sB caA caB am morG)
                lhs = compRT kB sB caB fwd p1B
                rhs = rtMapMor kB sB caA caB am (rtPbP1Mor kA sA caA morF morG)
             in case mkPairOps kA sA caA of
                    MkPairOps _ _ pFstA lFstA pSndA lSndA ppA p1LA p2LA ->
                        case mkPairOps kB sB caB of
                            MkPairOps _ _ pFstB lFstB pSndB lSndB _ _ _ ->
                                case rtExL sA caA setY of
                                    MkRTExL exLY hExLY ->
                                        case mkAMApp1C caB am pFstA of
                                            MkAMApp1C cP1 hCP1 -> case mkAMApp1C caB am pSndA of
                                                MkAMApp1C cP2 hCP2 -> case mkAMApp1C caB am exLY of
                                                    MkAMApp1C cExY hCExY -> case mkAMApp2C kB sB caA caB am rtrX of
                                                        MkAMApp2C cTrX hCTrX -> case mkAMApp2C kB sB caA caB am ppA of
                                                            MkAMApp2C cPP hCPP ->
                                                                -- P1 r = ra : MapRTRel (RTPbEq x1 x2 y1 y2 u)
                                                                -- P2 r : RTPbP1Rel (MapRTRel eqX x2 v) ...
                                                                -- Build in A: pair (pair (rtrX (P1 (P1 ra)) x2v) (exLY (P2 (P1 ra)))) (P2 ra)
                                                                case mkCompC kB sB caB cP1 pFstB of
                                                                    MkCompC a1 lA1 -> case mkCompC kB sB caB cP1 a1 of
                                                                        MkCompC a11 lA11 -> case mkCompC kB sB caB cP2 a1 of
                                                                            MkCompC a12 lA12 -> case mkCompC kB sB caB cP2 pFstB of
                                                                                MkCompC a2 lA2 -> case mkCompC kB sB caB pFstB pSndB of
                                                                                    MkCompC b21 lB21 -> case mkCompC kB sB caB pFstB b21 of
                                                                                        MkCompC b211 lB211 -> case mkCompC kB sB caB cTrX a11 of
                                                                                            MkCompC trA lTrA -> case mkS1C sB caB trA b211 of
                                                                                                MkS1C xOut lXOut -> case mkCompC kB sB caB cExY a12 of
                                                                                                    MkCompC yOut lYOut -> case mkCompC kB sB caB cPP xOut of
                                                                                                        MkCompC pp1 lPP1 -> case mkS1C sB caB pp1 yOut of
                                                                                                            MkS1C lOut lLOut -> case mkCompC kB sB caB cPP lOut of
                                                                                                                MkCompC pp2 lPP2 -> case mkS1C sB caB pp2 a2 of
                                                                                                                    MkS1C eLR lELR ->
                                                                                                                        rtMorEqFromLeft
                                                                                                                            kB
                                                                                                                            sB
                                                                                                                            caB
                                                                                                                            lhs
                                                                                                                            rhs
                                                                                                                            eLR
                                                                                                                            ( \r (MkRTComp (MkMapRTRel ra rb0 (MkRTPbEq ex1 ey1 rf1 rg1) grb0 eq0) (MkRTPbP1Rel (MkMapRTRel rax2 bx20 ex2 gx20 ex20) _ _ _)) ->
                                                                                                                                case kiComb kA sA caA of
                                                                                                                                    Reveal kiA Refl -> case kiComb kB sB caB of
                                                                                                                                        Reveal kiB Refl -> case caApply caB r kB of
                                                                                                                                            Reveal r1 Refl -> case caApply caB r kiB of
                                                                                                                                                Reveal r2 Refl -> case caApply caB r2 kB of
                                                                                                                                                    Reveal r21 Refl -> case caApply caB r21 kB of
                                                                                                                                                        Reveal r211 Refl ->
                                                                                                                                                            let gr1 = mapRTToGamma caB am ra rb0 r1 grb0 eq0
                                                                                                                                                                gr211 = mapRTToGamma caB am rax2 bx20 r211 gx20 ex20
                                                                                                                                                             in case caApply caA ra kA of
                                                                                                                                                                    Reveal ra1 Refl -> case caApply caA ra kiA of
                                                                                                                                                                        Reveal ra2 Refl -> case caApply caA ra1 kA of
                                                                                                                                                                            Reveal ra11 Refl -> case caApply caA ra1 kiA of
                                                                                                                                                                                Reveal ra12 Refl -> case caApply caA ra2 kA of
                                                                                                                                                                                    Reveal ra21 Refl -> case caApply caA ra2 kiA of
                                                                                                                                                                                        Reveal ra22 Refl -> case caApply caA pFstA ra of
                                                                                                                                                                                            Reveal p1a Refl -> case caApply caA pSndA ra of
                                                                                                                                                                                                Reveal p2a Refl -> case caApply caA pFstA p1a of
                                                                                                                                                                                                    Reveal p11a Refl -> case caApply caA pSndA p1a of
                                                                                                                                                                                                        Reveal p12a Refl -> case apply2 caA rtrX p11a rax2 of
                                                                                                                                                                                                            Reveal xa Refl -> case caApply caA exLY p12a of
                                                                                                                                                                                                                Reveal ya Refl -> case apply2 caA ppA xa ya of
                                                                                                                                                                                                                    Reveal plA Refl -> case apply2 caA ppA plA p2a of
                                                                                                                                                                                                                        Reveal pa Refl -> case caApply caA pa kA of
                                                                                                                                                                                                                            Reveal pa1v Refl -> case caApply caA pa kiA of
                                                                                                                                                                                                                                Reveal pa2v Refl -> case caApply caA pa1v kA of
                                                                                                                                                                                                                                    Reveal pa11v Refl -> case caApply caA pa1v kiA of
                                                                                                                                                                                                                                        Reveal pa12v Refl -> case caApply caA pa2v kA of
                                                                                                                                                                                                                                            Reveal pa21v Refl -> case caApply caA pa2v kiA of
                                                                                                                                                                                                                                                Reveal pa22v Refl -> case caApply caB cP1 r1 of
                                                                                                                                                                                                                                                    Reveal bp1 Refl -> case caApply caB cP2 r1 of
                                                                                                                                                                                                                                                        Reveal bp2 Refl -> case caApply caB cP1 bp1 of
                                                                                                                                                                                                                                                            Reveal bp11 Refl -> case caApply caB cP2 bp1 of
                                                                                                                                                                                                                                                                Reveal bp12 Refl -> case caApply caB cTrX bp11 of
                                                                                                                                                                                                                                                                    Reveal ctr1 Refl -> case caApply caB ctr1 r211 of
                                                                                                                                                                                                                                                                        Reveal bxv Refl -> case caApply caB cExY bp12 of
                                                                                                                                                                                                                                                                            Reveal byv Refl -> case caApply caB cPP bxv of
                                                                                                                                                                                                                                                                                Reveal cpp1 Refl -> case caApply caB cpp1 byv of
                                                                                                                                                                                                                                                                                    Reveal blv Refl -> case caApply caB cPP blv of
                                                                                                                                                                                                                                                                                        Reveal cpp2 Refl -> case caApply caB cpp2 bp2 of
                                                                                                                                                                                                                                                                                            Reveal bres Refl -> case caApply caB b21 r of
                                                                                                                                                                                                                                                                                                Reveal b21r Refl ->
                                                                                                                                                                                                                                                                                                    let eA1 = useComp caB cP1 (lA1 r) (lFstB r)
                                                                                                                                                                                                                                                                                                        eA11 = useComp caB cP1 (lA11 r) eA1
                                                                                                                                                                                                                                                                                                        eA12 = useComp caB cP2 (lA12 r) eA1
                                                                                                                                                                                                                                                                                                        eA2 = useComp caB cP2 (lA2 r) (lFstB r)
                                                                                                                                                                                                                                                                                                        eB21 = caTrans caB (useComp caB pFstB (lB21 r) (lSndB r)) (lFstB r2)
                                                                                                                                                                                                                                                                                                        eB211 = caTrans caB (lB211 r) (useP1Of kB caB b21r r21 (lFstB b21r) eB21)
                                                                                                                                                                                                                                                                                                        eXOut = useS1 caB b211 r ctr1 (lXOut r) (useComp caB cTrX (lTrA r) eA11) eB211
                                                                                                                                                                                                                                                                                                        eYOut = useComp caB cExY (lYOut r) eA12
                                                                                                                                                                                                                                                                                                        eLOut = useS1 caB yOut r cpp1 (lLOut r) (useComp caB cPP (lPP1 r) eXOut) eYOut
                                                                                                                                                                                                                                                                                                        eAll = useS1 caB a2 r cpp2 (lELR r) (useComp caB cPP (lPP2 r) eLOut) eA2
                                                                                                                                                                                                                                                                                                        eP11 = caTrans caA (lFstA p1a) (p1Eq kA caA p1a ra1 (lFstA ra))
                                                                                                                                                                                                                                                                                                        eP12 = caTrans caA (lSndA p1a) (p2Eq kA sA caA p1a ra1 (lFstA ra))
                                                                                                                                                                                                                                                                                                        ex1' = satX p11a ra11 eP11 ex1
                                                                                                                                                                                                                                                                                                        ey1' = satY p12a ra12 eP12 ey1
                                                                                                                                                                                                                                                                                                        ePa1 = p1LA plA p2a
                                                                                                                                                                                                                                                                                                        ePa2 = caTrans caA (p2LA plA p2a) (lSndA ra)
                                                                                                                                                                                                                                                                                                        ePa11 = caTrans caA (p1Eq kA caA pa1v plA ePa1) (p1LA xa ya)
                                                                                                                                                                                                                                                                                                        ePa12 = caTrans caA (p2Eq kA sA caA pa1v plA ePa1) (p2LA xa ya)
                                                                                                                                                                                                                                                                                                        ePa21 = p1Eq kA caA pa2v ra2 ePa2
                                                                                                                                                                                                                                                                                                        ePa22 = p2Eq kA sA caA pa2v ra2 ePa2
                                                                                                                                                                                                                                                                                                        gp1 = hCP1 ra r1 gr1
                                                                                                                                                                                                                                                                                                        gp2 = hCP2 ra r1 gr1
                                                                                                                                                                                                                                                                                                        gX = hCTrX p11a rax2 bp11 r211 (hCP1 p1a bp1 gp1) gr211
                                                                                                                                                                                                                                                                                                        gY = hCExY p12a bp12 (hCP2 p1a bp1 gp1)
                                                                                                                                                                                                                                                                                                        gPa = hCPP plA p2a blv bp2 (hCPP xa ya bxv byv gX gY) gp2
                                                                                                                                                                                                                                                                                                        wP1 =
                                                                                                                                                                                                                                                                                                            MkRTPbP1Rel
                                                                                                                                                                                                                                                                                                                (satX pa11v xa ePa11 (htrX p11a rax2 ex1' ex2))
                                                                                                                                                                                                                                                                                                                (satY pa12v ya ePa12 (hExLY p12a ey1'))
                                                                                                                                                                                                                                                                                                                (satF pa21v ra21 ePa21 rf1)
                                                                                                                                                                                                                                                                                                                (satG pa22v ra22 ePa22 rg1)
                                                                                                                                                                                                                                                                                                     in MkMapRTRel pa bres wP1 gPa eAll
                                                                                                                            )

-- | Second pullback leg commutes with 'rtMapPreservesPbIso': @fwd ; pbP2_B = RT(gamma)(pbP2_A)@.
rtMapPreservesPbP2 ::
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
        (eqX :: x -> x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> a -> Type)
        (z :: Type)
        (eqZ :: z -> z -> a -> Type)
        (relF :: x -> z -> a -> Type)
        (relG :: y -> z -> a -> Type).
    foreach (kA :: a) (sA :: a) (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra a appA kA sA eqA ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    ApplicativeMorphism a b appA eqA appB eqB gamma ->
    RTMor a appA eqA x eqX z eqZ relF ->
    RTMor a appA eqA y eqY z eqZ relG ->
    RTMorEq
        b
        appB
        (RTPair x y)
        y
        ( RTComp
            b
            appB
            kB
            sB
            (RTPair x y)
            (RTPair x y)
            y
            (MapRTRel a b eqB (RTPair x y) (RTPair x y) (RTPbEq a appA kA sA x y z eqX eqY relF relG) gamma)
            (RTPbP2Rel b appB kB sB x y z (MapRTRel a b eqB x x eqX gamma) (MapRTRel a b eqB y y eqY gamma) (MapRTRel a b eqB x z relF gamma) (MapRTRel a b eqB y z relG gamma))
        )
        (MapRTRel a b eqB (RTPair x y) y (RTPbP2Rel a appA kA sA x y z eqX eqY relF relG) gamma)
rtMapPreservesPbP2 kA sA kB sB caA caB am morF@(MkRTMor setX@(MkRTSet satX _ _ _ _) _ satF _ _ _ _ _ _ _ _ _ _) morG@(MkRTMor (MkRTSet satY _ _ rtrY htrY) _ satG _ _ _ _ _ _ _ _ _ _) =
    case rtMapPreservesPbIso kA sA kB sB caA caB am morF morG of
        MkRTIso fwd _ _ _ ->
            let p2B = rtPbP2Mor kB sB caB (rtMapMor kB sB caA caB am morF) (rtMapMor kB sB caA caB am morG)
                lhs = compRT kB sB caB fwd p2B
                rhs = rtMapMor kB sB caA caB am (rtPbP2Mor kA sA caA morF morG)
             in case mkPairOps kA sA caA of
                    MkPairOps _ _ pFstA lFstA pSndA lSndA ppA p1LA p2LA ->
                        case mkPairOps kB sB caB of
                            MkPairOps _ _ pFstB lFstB pSndB lSndB _ _ _ ->
                                case rtExL sA caA setX of
                                    MkRTExL exLX hExLX ->
                                        case mkAMApp1C caB am pFstA of
                                            MkAMApp1C cP1 hCP1 -> case mkAMApp1C caB am pSndA of
                                                MkAMApp1C cP2 hCP2 -> case mkAMApp1C caB am exLX of
                                                    MkAMApp1C cExX hCExX -> case mkAMApp2C kB sB caA caB am rtrY of
                                                        MkAMApp2C cTrY hCTrY -> case mkAMApp2C kB sB caA caB am ppA of
                                                            MkAMApp2C cPP hCPP ->
                                                                case mkCompC kB sB caB cP1 pFstB of
                                                                    MkCompC a1 lA1 -> case mkCompC kB sB caB cP1 a1 of
                                                                        MkCompC a11 lA11 -> case mkCompC kB sB caB cP2 a1 of
                                                                            MkCompC a12 lA12 -> case mkCompC kB sB caB cP2 pFstB of
                                                                                MkCompC a2 lA2 -> case mkCompC kB sB caB pFstB pSndB of
                                                                                    MkCompC b21 lB21 -> case mkCompC kB sB caB pSndB b21 of
                                                                                        MkCompC b212 lB212 -> case mkCompC kB sB caB cExX a11 of
                                                                                            MkCompC xOut lXOut -> case mkCompC kB sB caB cTrY a12 of
                                                                                                MkCompC trA lTrA -> case mkS1C sB caB trA b212 of
                                                                                                    MkS1C yOut lYOut -> case mkCompC kB sB caB cPP xOut of
                                                                                                        MkCompC pp1 lPP1 -> case mkS1C sB caB pp1 yOut of
                                                                                                            MkS1C lOut lLOut -> case mkCompC kB sB caB cPP lOut of
                                                                                                                MkCompC pp2 lPP2 -> case mkS1C sB caB pp2 a2 of
                                                                                                                    MkS1C eLR lELR ->
                                                                                                                        rtMorEqFromLeft
                                                                                                                            kB
                                                                                                                            sB
                                                                                                                            caB
                                                                                                                            lhs
                                                                                                                            rhs
                                                                                                                            eLR
                                                                                                                            ( \r (MkRTComp (MkMapRTRel ra rb0 (MkRTPbEq ex1 ey1 rf1 rg1) grb0 eq0) (MkRTPbP2Rel _ (MkMapRTRel ray2 by20 ey2 gy20 ey20) _ _)) ->
                                                                                                                                case kiComb kA sA caA of
                                                                                                                                    Reveal kiA Refl -> case kiComb kB sB caB of
                                                                                                                                        Reveal kiB Refl -> case caApply caB r kB of
                                                                                                                                            Reveal r1 Refl -> case caApply caB r kiB of
                                                                                                                                                Reveal r2 Refl -> case caApply caB r2 kB of
                                                                                                                                                    Reveal r21 Refl -> case caApply caB r21 kiB of
                                                                                                                                                        Reveal r212 Refl ->
                                                                                                                                                            let gr1 = mapRTToGamma caB am ra rb0 r1 grb0 eq0
                                                                                                                                                                gr212 = mapRTToGamma caB am ray2 by20 r212 gy20 ey20
                                                                                                                                                             in case caApply caA ra kA of
                                                                                                                                                                    Reveal ra1 Refl -> case caApply caA ra kiA of
                                                                                                                                                                        Reveal ra2 Refl -> case caApply caA ra1 kA of
                                                                                                                                                                            Reveal ra11 Refl -> case caApply caA ra1 kiA of
                                                                                                                                                                                Reveal ra12 Refl -> case caApply caA ra2 kA of
                                                                                                                                                                                    Reveal ra21 Refl -> case caApply caA ra2 kiA of
                                                                                                                                                                                        Reveal ra22 Refl -> case caApply caA pFstA ra of
                                                                                                                                                                                            Reveal p1a Refl -> case caApply caA pSndA ra of
                                                                                                                                                                                                Reveal p2a Refl -> case caApply caA pFstA p1a of
                                                                                                                                                                                                    Reveal p11a Refl -> case caApply caA pSndA p1a of
                                                                                                                                                                                                        Reveal p12a Refl -> case caApply caA exLX p11a of
                                                                                                                                                                                                            Reveal xa Refl -> case apply2 caA rtrY p12a ray2 of
                                                                                                                                                                                                                Reveal ya Refl -> case apply2 caA ppA xa ya of
                                                                                                                                                                                                                    Reveal plA Refl -> case apply2 caA ppA plA p2a of
                                                                                                                                                                                                                        Reveal pa Refl -> case caApply caA pa kA of
                                                                                                                                                                                                                            Reveal pa1v Refl -> case caApply caA pa kiA of
                                                                                                                                                                                                                                Reveal pa2v Refl -> case caApply caA pa1v kA of
                                                                                                                                                                                                                                    Reveal pa11v Refl -> case caApply caA pa1v kiA of
                                                                                                                                                                                                                                        Reveal pa12v Refl -> case caApply caA pa2v kA of
                                                                                                                                                                                                                                            Reveal pa21v Refl -> case caApply caA pa2v kiA of
                                                                                                                                                                                                                                                Reveal pa22v Refl -> case caApply caB cP1 r1 of
                                                                                                                                                                                                                                                    Reveal bp1 Refl -> case caApply caB cP2 r1 of
                                                                                                                                                                                                                                                        Reveal bp2 Refl -> case caApply caB cP1 bp1 of
                                                                                                                                                                                                                                                            Reveal bp11 Refl -> case caApply caB cP2 bp1 of
                                                                                                                                                                                                                                                                Reveal bp12 Refl -> case caApply caB cExX bp11 of
                                                                                                                                                                                                                                                                    Reveal bxv Refl -> case caApply caB cTrY bp12 of
                                                                                                                                                                                                                                                                        Reveal ctr1 Refl -> case caApply caB ctr1 r212 of
                                                                                                                                                                                                                                                                            Reveal byv Refl -> case caApply caB cPP bxv of
                                                                                                                                                                                                                                                                                Reveal cpp1 Refl -> case caApply caB cpp1 byv of
                                                                                                                                                                                                                                                                                    Reveal blv Refl -> case caApply caB cPP blv of
                                                                                                                                                                                                                                                                                        Reveal cpp2 Refl -> case caApply caB cpp2 bp2 of
                                                                                                                                                                                                                                                                                            Reveal bres Refl -> case caApply caB b21 r of
                                                                                                                                                                                                                                                                                                Reveal b21r Refl ->
                                                                                                                                                                                                                                                                                                    let eA1 = useComp caB cP1 (lA1 r) (lFstB r)
                                                                                                                                                                                                                                                                                                        eA11 = useComp caB cP1 (lA11 r) eA1
                                                                                                                                                                                                                                                                                                        eA12 = useComp caB cP2 (lA12 r) eA1
                                                                                                                                                                                                                                                                                                        eA2 = useComp caB cP2 (lA2 r) (lFstB r)
                                                                                                                                                                                                                                                                                                        eB21 = caTrans caB (useComp caB pFstB (lB21 r) (lSndB r)) (lFstB r2)
                                                                                                                                                                                                                                                                                                        eB212 = caTrans caB (lB212 r) (useP2Of kB sB caB b21r r21 (lSndB b21r) eB21)
                                                                                                                                                                                                                                                                                                        eXOut = useComp caB cExX (lXOut r) eA11
                                                                                                                                                                                                                                                                                                        eYOut = useS1 caB b212 r ctr1 (lYOut r) (useComp caB cTrY (lTrA r) eA12) eB212
                                                                                                                                                                                                                                                                                                        eLOut = useS1 caB yOut r cpp1 (lLOut r) (useComp caB cPP (lPP1 r) eXOut) eYOut
                                                                                                                                                                                                                                                                                                        eAll = useS1 caB a2 r cpp2 (lELR r) (useComp caB cPP (lPP2 r) eLOut) eA2
                                                                                                                                                                                                                                                                                                        eP11 = caTrans caA (lFstA p1a) (p1Eq kA caA p1a ra1 (lFstA ra))
                                                                                                                                                                                                                                                                                                        eP12 = caTrans caA (lSndA p1a) (p2Eq kA sA caA p1a ra1 (lFstA ra))
                                                                                                                                                                                                                                                                                                        ex1' = satX p11a ra11 eP11 ex1
                                                                                                                                                                                                                                                                                                        ey1' = satY p12a ra12 eP12 ey1
                                                                                                                                                                                                                                                                                                        ePa1 = p1LA plA p2a
                                                                                                                                                                                                                                                                                                        ePa2 = caTrans caA (p2LA plA p2a) (lSndA ra)
                                                                                                                                                                                                                                                                                                        ePa11 = caTrans caA (p1Eq kA caA pa1v plA ePa1) (p1LA xa ya)
                                                                                                                                                                                                                                                                                                        ePa12 = caTrans caA (p2Eq kA sA caA pa1v plA ePa1) (p2LA xa ya)
                                                                                                                                                                                                                                                                                                        ePa21 = p1Eq kA caA pa2v ra2 ePa2
                                                                                                                                                                                                                                                                                                        ePa22 = p2Eq kA sA caA pa2v ra2 ePa2
                                                                                                                                                                                                                                                                                                        gp1 = hCP1 ra r1 gr1
                                                                                                                                                                                                                                                                                                        gp2 = hCP2 ra r1 gr1
                                                                                                                                                                                                                                                                                                        gX = hCExX p11a bp11 (hCP1 p1a bp1 gp1)
                                                                                                                                                                                                                                                                                                        gY = hCTrY p12a ray2 bp12 r212 (hCP2 p1a bp1 gp1) gr212
                                                                                                                                                                                                                                                                                                        gPa = hCPP plA p2a blv bp2 (hCPP xa ya bxv byv gX gY) gp2
                                                                                                                                                                                                                                                                                                        wP2 =
                                                                                                                                                                                                                                                                                                            MkRTPbP2Rel
                                                                                                                                                                                                                                                                                                                (satX pa11v xa ePa11 (hExLX p11a ex1'))
                                                                                                                                                                                                                                                                                                                (satY pa12v ya ePa12 (htrY p12a ray2 ey1' ey2))
                                                                                                                                                                                                                                                                                                                (satF pa21v ra21 ePa21 rf1)
                                                                                                                                                                                                                                                                                                                (satG pa22v ra22 ePa22 rg1)
                                                                                                                                                                                                                                                                                                     in MkMapRTRel pa bres wP2 gPa eAll
                                                                                                                            )

-- ---------------------------------------------------------------------------
-- 5. Compatibility with Asm(gamma) and the embedding Asm -> RT
-- ---------------------------------------------------------------------------

-- | @RT(gamma)(emb_A(X)) =~= emb_B(Asm(gamma)(X))@ for every assembly @X@ over @A@.
rtMapEmbedIso ::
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
        (relX :: x -> a -> Type).
    foreach (kA :: a) (sA :: a) (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra a appA kA sA eqA ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    ApplicativeMorphism a b appA eqA appB eqB gamma ->
    Assembly a eqA x eqX relX ->
    RTIso
        b
        appB
        eqB
        kB
        sB
        x
        (MapRTRel a b eqB x x (AsmToRTEq a x eqX relX) gamma)
        x
        (AsmToRTEq b x eqX (MapAsmReal a b eqB x relX gamma))
        (MapRTRel a b eqB x x (AsmToRTEq a x eqX relX) gamma)
        (AsmToRTEq b x eqX (MapAsmReal a b eqB x relX gamma))
rtMapEmbedIso kA sA kB sB caA caB am asmX =
    case mkIdC kB sB caB of
        MkIdC ic lawI ->
            rtSameCarrierIso
                kB
                sB
                caB
                (rtMapObj kB sB caA caB am (asmToRTObj kA sA caA asmX))
                (asmToRTObj kB sB caB (asmMapObj caB am asmX))
                ic
                ( \rb (MkMapRTRel ra rb0 (MkAsmToRTEq iv1 iv2 eqx rx) grb0 eq0) ->
                    MkAsmToRTEq iv1 iv2 eqx (MkMapAsmReal ra rb0 rx grb0 (caTrans caB (lawI rb) eq0))
                )
                ic
                ( \rb (MkAsmToRTEq iv1 iv2 eqx (MkMapAsmReal ra rb0 rx grb0 eq0)) ->
                    MkMapRTRel ra rb0 (MkAsmToRTEq iv1 iv2 eqx rx) grb0 (caTrans caB (lawI rb) eq0)
                )

-- ---------------------------------------------------------------------------
-- 6. 2-functoriality and PCA adjunctions lifted to RT
-- ---------------------------------------------------------------------------

-- | Relation for the natural transformation @RT(gamma)(X) -> RT(delta)(X)@ induced by @gamma <= delta@.
type RTLeRel ::
    forall (a :: Type) (b :: Type) ->
    forall {n :: Matchability}.
    (b %n -> b %n -> b) ->
    b ->
    b ->
    (b -> b -> Type) ->
    forall (x :: Type) ->
    (x -> x -> a -> Type) ->
    (a -> b -> Type) ->
    (a -> b -> Type) ->
    x ->
    x ->
    b ->
    Type
data RTLeRel a b appB kB sB eqB x eqX gamma delta v1 v2 r where
    MkRTLeRel ::
        forall
            (a :: Type)
            (b :: Type)
            {n :: Matchability}
            (appB :: b %n -> b %n -> b)
            (kB :: b)
            (sB :: b)
            (eqB :: b -> b -> Type)
            (x :: Type)
            (eqX :: x -> x -> a -> Type)
            (gamma :: a -> b -> Type)
            (delta :: a -> b -> Type)
            {v1 :: x}
            {v2 :: x}
            {r :: b}.
        MapRTRel a b eqB x x eqX gamma v1 v1 (P1 appB kB r) ->
        MapRTRel a b eqB x x eqX delta v1 v2 (P2 appB kB sB r) ->
        RTLeRel a b appB kB sB eqB x eqX gamma delta v1 v2 r

-- | Natural transformation @RT(gamma)(X) -> RT(delta)(X)@ from @gamma <= delta@.
rtLeNatTrans ::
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
        (eqB :: b -> b -> Type)
        (gamma :: a -> b -> Type)
        (delta :: a -> b -> Type)
        (x :: Type)
        (eqX :: x -> x -> a -> Type).
    foreach (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra a appA kA sA eqA ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    ApplicativeMorphism a b appA eqA appB eqB gamma ->
    ApplicativeMorphism a b appA eqA appB eqB delta ->
    AMLe appB gamma delta ->
    RTSet a appA eqA x eqX ->
    RTMor b appB eqB x (MapRTRel a b eqB x x eqX gamma) x (MapRTRel a b eqB x x eqX delta) (RTLeRel a b appB kB sB eqB x eqX gamma delta)
rtLeNatTrans kB sB caA caB amG amD (MkExists tr (MkAMLeBy hLe)) setX =
    let objG = rtMapObj kB sB caA caB amG setX
        objD = rtMapObj kB sB caA caB amD setX
     in case objD of
            MkRTSet satD rsymD hsymD rtrD htrD ->
                case mkPairOps kB sB caB of
                    poB@(MkPairOps ic lawI pFst lFst pSnd lSnd _ _ _) ->
                        case rtExR kB sB caB objG of
                            MkRTExR exRG hExRG -> case rtExR kB sB caB objD of
                                MkRTExR exRD hExRD -> case mkCompC kB sB caB exRD pSnd of
                                    MkCompC rSR lSR -> case mkArg31C kB sB caB of
                                        MkArg31C a1 l1 -> case mkArg32C kB caB of
                                            MkArg32C a2 l2 -> case mkArg33C kB sB caB of
                                                MkArg33C a3 l3 -> case mkB3C kB sB caB exRG a2 of
                                                    MkB3C leftC lLeftC -> case mkB3C kB sB caB tr a2 of
                                                        MkB3C trX lTrX -> case mkB3C kB sB caB rsymD trX of
                                                            MkB3C sx2 lSx2 -> case mkB3C kB sB caB rtrD sx2 of
                                                                MkB3C tA lTA -> case mkB3C kB sB caB pSnd a1 of
                                                                    MkB3C ps1 lPs1 -> case mkB3C kB sB caB rtrD ps1 of
                                                                        MkB3C tB lTB -> case mkS3C kB sB caB tB a3 of
                                                                            MkS3C tC lTC -> case mkS3C kB sB caB tA tC of
                                                                                MkS3C rightC lRightC -> case mkFork3C kB sB caB poB leftC rightC of
                                                                                    MkFork3C rRel lRel1 lRel2 -> case mkArg21C kB caB of
                                                                                        MkArg21C b1 lb1 -> case mkArg22C kB sB caB of
                                                                                            MkArg22C b2 lb2 -> case mkB2C kB sB caB pSnd b1 of
                                                                                                MkB2C bs1 lBs1 -> case mkB2C kB sB caB pSnd b2 of
                                                                                                    MkB2C bs2 lBs2 -> case mkB2C kB sB caB rsymD bs1 of
                                                                                                        MkB2C sy1 lSy1 -> case mkB2C kB sB caB rtrD sy1 of
                                                                                                            MkB2C t1 lT1 -> case mkS2C kB sB caB t1 bs2 of
                                                                                                                MkS2C rSv lSv -> case mkFork1C kB sB caB poB ic tr of
                                                                                                                    MkFork1C rTot lTot1 lTot2 ->
                                                                                                                        MkRTMor
                                                                                                                            objG
                                                                                                                            objD
                                                                                                                            ( \r1 r2 e12 (MkRTLeRel eg ed) -> case kiComb kB sB caB of
                                                                                                                                Reveal ki Refl -> case caApply caB r1 kB of
                                                                                                                                    Reveal r11 Refl -> case caApply caB r2 kB of
                                                                                                                                        Reveal r21 Refl -> case caApply caB r1 ki of
                                                                                                                                            Reveal r12 Refl -> case caApply caB r2 ki of
                                                                                                                                                Reveal r22 Refl ->
                                                                                                                                                    MkRTLeRel
                                                                                                                                                        (mapRTSat caB r11 r21 (p1Eq kB caB r1 r2 e12) eg)
                                                                                                                                                        (satD r12 r22 (p2Eq kB sB caB r1 r2 e12) ed)
                                                                                                                            )
                                                                                                                            pFst
                                                                                                                            ( \r (MkRTLeRel eg _) -> case caApply caB r kB of
                                                                                                                                Reveal r1 Refl -> case caApply caB pFst r of
                                                                                                                                    Reveal cr Refl -> mapRTSat caB cr r1 (lFst r) eg
                                                                                                                            )
                                                                                                                            rSR
                                                                                                                            ( \r (MkRTLeRel _ ed) -> case kiComb kB sB caB of
                                                                                                                                Reveal ki Refl -> case caApply caB r ki of
                                                                                                                                    Reveal r2 Refl -> case caApply caB exRD r2 of
                                                                                                                                        Reveal res Refl -> case caApply caB rSR r of
                                                                                                                                            Reveal cr Refl -> satD cr res (useComp caB exRD (lSR r) (lSnd r)) (hExRD r2 ed)
                                                                                                                            )
                                                                                                                            rRel
                                                                                                                            ( \rf rx ry (MkRTLeRel _ ed) exG@(MkMapRTRel rax bx0 exA gx0 ex0) eyD ->
                                                                                                                                let gxb = mapRTToGamma caB amG rax bx0 rx gx0 ex0
                                                                                                                                 in case kiComb kB sB caB of
                                                                                                                                        Reveal ki Refl -> case caApply caB rf ki of
                                                                                                                                            Reveal rf2 Refl -> case caApply caB tr rx of
                                                                                                                                                Reveal trx Refl -> case caApply caB rsymD trx of
                                                                                                                                                    Reveal strx Refl -> case caApply caB rtrD strx of
                                                                                                                                                        Reveal ta1 Refl -> case caApply caB rtrD rf2 of
                                                                                                                                                            Reveal tb1 Refl -> case caApply caB tb1 ry of
                                                                                                                                                                Reveal tcv Refl -> case caApply caB ta1 tcv of
                                                                                                                                                                    Reveal resD Refl -> case caApply caB exRG rx of
                                                                                                                                                                        Reveal resG Refl -> case apply2 caB rRel rf rx of
                                                                                                                                                                            Reveal r12 Refl -> case caApply caB r12 ry of
                                                                                                                                                                                Reveal cr Refl -> case caApply caB cr kB of
                                                                                                                                                                                    Reveal cr1 Refl -> case caApply caB cr ki of
                                                                                                                                                                                        Reveal cr2 Refl -> case apply2 caB a1 rf rx of
                                                                                                                                                                                            Reveal a12 Refl -> case caApply caB a12 ry of
                                                                                                                                                                                                Reveal a1v Refl ->
                                                                                                                                                                                                    let ePs1 = caTrans caB (lPs1 rf rx ry) (useP2Of kB sB caB a1v rf (lSnd a1v) (l1 rf rx ry))
                                                                                                                                                                                                        eL = useB3 caB exRG (lLeftC rf rx ry) (l2 rf rx ry)
                                                                                                                                                                                                        eTrX = useB3 caB tr (lTrX rf rx ry) (l2 rf rx ry)
                                                                                                                                                                                                        eTA = useB3 caB rtrD (lTA rf rx ry) (useB3 caB rsymD (lSx2 rf rx ry) eTrX)
                                                                                                                                                                                                        eTC = useS3 caB a3 rf rx ry tb1 (lTC rf rx ry) (useB3 caB rtrD (lTB rf rx ry) ePs1) (l3 rf rx ry)
                                                                                                                                                                                                        eR = useS3 caB tC rf rx ry ta1 (lRightC rf rx ry) eTA eTC
                                                                                                                                                                                                        exD = MkMapRTRel rax trx exA (hLe rax rx gxb) (caRefl caB trx)
                                                                                                                                                                                                     in MkRTLeRel
                                                                                                                                                                                                            (mapRTSat caB cr1 resG (caTrans caB (lRel1 rf rx ry) eL) (hExRG rx exG))
                                                                                                                                                                                                            (satD cr2 resD (caTrans caB (lRel2 rf rx ry) eR) (htrD strx tcv (hsymD trx exD) (htrD rf2 ry ed eyD)))
                                                                                                                            )
                                                                                                                            rSv
                                                                                                                            ( \r1 r2 (MkRTLeRel _ ed1) (MkRTLeRel _ ed2) -> case kiComb kB sB caB of
                                                                                                                                Reveal ki Refl -> case caApply caB r1 ki of
                                                                                                                                    Reveal r12 Refl -> case caApply caB r2 ki of
                                                                                                                                        Reveal r22 Refl -> case caApply caB rsymD r12 of
                                                                                                                                            Reveal s12 Refl -> case caApply caB rtrD s12 of
                                                                                                                                                Reveal ts1 Refl -> case caApply caB ts1 r22 of
                                                                                                                                                    Reveal res Refl -> case apply2 caB rSv r1 r2 of
                                                                                                                                                        Reveal cr Refl -> case apply2 caB b1 r1 r2 of
                                                                                                                                                            Reveal b1v Refl -> case apply2 caB b2 r1 r2 of
                                                                                                                                                                Reveal b2v Refl ->
                                                                                                                                                                    let e1 = caTrans caB (lBs1 r1 r2) (useP2Of kB sB caB b1v r1 (lSnd b1v) (lb1 r1 r2))
                                                                                                                                                                        e2 = caTrans caB (lBs2 r1 r2) (useP2Of kB sB caB b2v r2 (lSnd b2v) (lb2 r1 r2))
                                                                                                                                                                        eAll = useS2 caB bs2 r1 r2 ts1 (lSv r1 r2) (useB2 caB rtrD (lT1 r1 r2) (useB2 caB rsymD (lSy1 r1 r2) e1)) e2
                                                                                                                                                                     in satD cr res eAll (htrD s12 r22 (hsymD r12 ed1) ed2)
                                                                                                                            )
                                                                                                                            rTot
                                                                                                                            ( \rx exG@(MkMapRTRel rax bx0 exA gx0 ex0) ->
                                                                                                                                let gxb = mapRTToGamma caB amG rax bx0 rx gx0 ex0
                                                                                                                                 in case caApply caB tr rx of
                                                                                                                                        Reveal trx Refl -> case caApply caB rTot rx of
                                                                                                                                            Reveal cr Refl -> case caApply caB cr kB of
                                                                                                                                                Reveal cr1 Refl ->
                                                                                                                                                    MkSomeRel
                                                                                                                                                        ( MkRTLeRel
                                                                                                                                                            (mapRTSat caB cr1 rx (caTrans caB (lTot1 rx) (lawI rx)) exG)
                                                                                                                                                            (MkMapRTRel rax trx exA (hLe rax rx gxb) (lTot2 rx))
                                                                                                                                                        )
                                                                                                                            )

-- | Naturality of 'rtLeNatTrans': @RT(gamma)(F) ; eta_Y = eta_X ; RT(delta)(F)@.
rtLeNaturality ::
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
        (eqB :: b -> b -> Type)
        (gamma :: a -> b -> Type)
        (delta :: a -> b -> Type)
        (x :: Type)
        (eqX :: x -> x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> a -> Type)
        (relF :: x -> y -> a -> Type).
    foreach (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra a appA kA sA eqA ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    ApplicativeMorphism a b appA eqA appB eqB gamma ->
    ApplicativeMorphism a b appA eqA appB eqB delta ->
    AMLe appB gamma delta ->
    RTMor a appA eqA x eqX y eqY relF ->
    RTMorEq
        b
        appB
        x
        y
        (RTComp b appB kB sB x y y (MapRTRel a b eqB x y relF gamma) (RTLeRel a b appB kB sB eqB y eqY gamma delta))
        (RTComp b appB kB sB x x y (RTLeRel a b appB kB sB eqB x eqX gamma delta) (MapRTRel a b eqB x y relF delta))
rtLeNaturality kB sB caA caB amG amD leGD@(MkExists tr (MkAMLeBy hLe)) morF =
    let morFG = rtMapMor kB sB caA caB amG morF
        morFD = rtMapMor kB sB caA caB amD morF
        etaX = rtLeNatTrans kB sB caA caB amG amD leGD (rtMorDom morF)
        etaY = rtLeNatTrans kB sB caA caB amG amD leGD (rtMorCod morF)
        lhs = compRT kB sB caB morFG etaY
        rhs = compRT kB sB caB etaX morFD
     in case morFG of
            MkRTMor _ _ _ rSLG hSLG _ _ _ _ _ _ _ _ ->
                case morFD of
                    MkRTMor _ _ satFD rSLD hSLD _ _ rRelD hRelD _ _ _ _ ->
                        case mkPairOps kB sB caB of
                            poB@(MkPairOps _ _ pFst lFst pSnd lSnd _ _ _) ->
                                case mkCompC kB sB caB rSLG pFst of
                                    MkCompC cSLG lCSLG -> case mkCompC kB sB caB tr cSLG of
                                        MkCompC cSLD lCSLD -> case mkFork1C kB sB caB poB cSLG cSLD of
                                            MkFork1C leftC lLeft1 lLeft2 -> case mkCompC kB sB caB tr pFst of
                                                MkCompC fD lFD -> case mkCompC kB sB caB rSLD fD of
                                                    MkCompC rxD lRxD -> case mkCompC kB sB caB pSnd pSnd of
                                                        MkCompC ryD lRyD -> case mkCompC kB sB caB rRelD fD of
                                                            MkCompC rA lRA -> case mkS1C sB caB rA rxD of
                                                                MkS1C rB lRB -> case mkS1C sB caB rB ryD of
                                                                    MkS1C rightC lRightC -> case mkFork1C kB sB caB poB leftC rightC of
                                                                        MkFork1C eLR lE1 lE2 ->
                                                                            rtMorEqFromLeft
                                                                                kB
                                                                                sB
                                                                                caB
                                                                                lhs
                                                                                rhs
                                                                                eLR
                                                                                ( \r (MkRTComp hfG@(MkMapRTRel raf bf0 hfA gf0 ef0) (MkRTLeRel _ eyD)) ->
                                                                                    case kiComb kB sB caB of
                                                                                        Reveal ki Refl -> case caApply caB r kB of
                                                                                            Reveal r1 Refl -> case caApply caB r ki of
                                                                                                Reveal r2 Refl -> case caApply caB r2 ki of
                                                                                                    Reveal r22 Refl ->
                                                                                                        let g1 = mapRTToGamma caB amG raf bf0 r1 gf0 ef0
                                                                                                         in case hSLG r1 hfG of
                                                                                                                exG@(MkMapRTRel rax bx0 exA gx0 ex0) ->
                                                                                                                    case caApply caB rSLG r1 of
                                                                                                                        Reveal slg Refl ->
                                                                                                                            let gxg = mapRTToGamma caB amG rax bx0 slg gx0 ex0
                                                                                                                             in case caApply caB tr slg of
                                                                                                                                    Reveal sld Refl -> case caApply caB tr r1 of
                                                                                                                                        Reveal fdv Refl -> case caApply caB rSLD fdv of
                                                                                                                                            Reveal rxdv Refl -> case caApply caB rRelD fdv of
                                                                                                                                                Reveal ra1 Refl -> case caApply caB ra1 rxdv of
                                                                                                                                                    Reveal rb1 Refl -> case caApply caB rb1 r22 of
                                                                                                                                                        Reveal resF Refl -> case caApply caB eLR r of
                                                                                                                                                            Reveal cr Refl -> case caApply caB cr kB of
                                                                                                                                                                Reveal cr1 Refl -> case caApply caB cr ki of
                                                                                                                                                                    Reveal cr2 Refl -> case caApply caB cr1 kB of
                                                                                                                                                                        Reveal cr11 Refl -> case caApply caB leftC r of
                                                                                                                                                                            Reveal lcr Refl ->
                                                                                                                                                                                let eSLG = useComp caB rSLG (lCSLG r) (lFst r)
                                                                                                                                                                                    eSLD = useComp caB tr (lCSLD r) eSLG
                                                                                                                                                                                    eFD = useComp caB tr (lFD r) (lFst r)
                                                                                                                                                                                    eRxD = useComp caB rSLD (lRxD r) eFD
                                                                                                                                                                                    eRyD = caTrans caB (useComp caB pSnd (lRyD r) (lSnd r)) (lSnd r2)
                                                                                                                                                                                    eRight = useS1 caB ryD r rb1 (lRightC r) (useS1 caB rxD r ra1 (lRB r) (useComp caB rRelD (lRA r) eFD) eRxD) eRyD
                                                                                                                                                                                    eCr1 = lE1 r
                                                                                                                                                                                    eCr11 = caTrans caB (p1Eq kB caB cr1 lcr eCr1) (caTrans caB (lLeft1 r) eSLG)
                                                                                                                                                                                    eCr12 = caTrans caB (p2Eq kB sB caB cr1 lcr eCr1) (caTrans caB (lLeft2 r) eSLD)
                                                                                                                                                                                    hfD = MkMapRTRel raf fdv hfA (hLe raf r1 g1) (caRefl caB fdv)
                                                                                                                                                                                 in MkRTComp
                                                                                                                                                                                        ( MkRTLeRel
                                                                                                                                                                                            (mapRTSat caB cr11 slg eCr11 exG)
                                                                                                                                                                                            (MkMapRTRel rax sld exA (hLe rax slg gxg) eCr12)
                                                                                                                                                                                        )
                                                                                                                                                                                        (satFD cr2 resF (caTrans caB (lE2 r) eRight) (hRelD fdv rxdv r22 hfD (hSLD fdv hfD) eyD))
                                                                                )

-- | Unit relation @X -> RT(delta)(RT(gamma)(X))@ for a PCA adjunction @gamma -| delta@.
type RTAdjUnitRel ::
    forall (a :: Type) (b :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    a ->
    a ->
    (a -> a -> Type) ->
    (b -> b -> Type) ->
    forall (x :: Type) ->
    (x -> x -> a -> Type) ->
    (a -> b -> Type) ->
    (b -> a -> Type) ->
    x ->
    x ->
    a ->
    Type
data RTAdjUnitRel a b appA kA sA eqA eqB x eqX gamma delta v1 v2 r where
    MkRTAdjUnitRel ::
        forall
            (a :: Type)
            (b :: Type)
            {m :: Matchability}
            (appA :: a %m -> a %m -> a)
            (kA :: a)
            (sA :: a)
            (eqA :: a -> a -> Type)
            (eqB :: b -> b -> Type)
            (x :: Type)
            (eqX :: x -> x -> a -> Type)
            (gamma :: a -> b -> Type)
            (delta :: b -> a -> Type)
            {v1 :: x}
            {v2 :: x}
            {r :: a}.
        eqX v1 v1 (P1 appA kA r) ->
        MapRTRel b a eqA x x (MapRTRel a b eqB x x eqX gamma) delta v1 v2 (P2 appA kA sA r) ->
        RTAdjUnitRel a b appA kA sA eqA eqB x eqX gamma delta v1 v2 r

-- | Counit relation @RT(gamma)(RT(delta)(Y)) -> Y@ for a PCA adjunction @gamma -| delta@.
type RTAdjCounitRel ::
    forall (a :: Type) (b :: Type) ->
    forall {n :: Matchability}.
    (b %n -> b %n -> b) ->
    b ->
    b ->
    (a -> a -> Type) ->
    (b -> b -> Type) ->
    forall (y :: Type) ->
    (y -> y -> b -> Type) ->
    (a -> b -> Type) ->
    (b -> a -> Type) ->
    y ->
    y ->
    b ->
    Type
data RTAdjCounitRel a b appB kB sB eqA eqB y eqY gamma delta w1 w2 r where
    MkRTAdjCounitRel ::
        forall
            (a :: Type)
            (b :: Type)
            {n :: Matchability}
            (appB :: b %n -> b %n -> b)
            (kB :: b)
            (sB :: b)
            (eqA :: a -> a -> Type)
            (eqB :: b -> b -> Type)
            (y :: Type)
            (eqY :: y -> y -> b -> Type)
            (gamma :: a -> b -> Type)
            (delta :: b -> a -> Type)
            {w1 :: y}
            {w2 :: y}
            {r :: b}.
        MapRTRel a b eqB y y (MapRTRel b a eqA y y eqY delta) gamma w1 w1 (P1 appB kB r) ->
        eqY w1 w2 (P2 appB kB sB r) ->
        RTAdjCounitRel a b appB kB sB eqA eqB y eqY gamma delta w1 w2 r

-- | Unit @eta_X : X -> RT(delta)(RT(gamma)(X))@ of the lifted adjunction @RT(gamma) -| RT(delta)@.
rtAdjUnit ::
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
        (x :: Type)
        (eqX :: x -> x -> a -> Type).
    foreach (kA :: a) (sA :: a) (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra a appA kA sA eqA ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    CombAdjunction a b appA eqA appB eqB gamma delta ->
    RTSet a appA eqA x eqX ->
    RTMor
        a
        appA
        eqA
        x
        eqX
        x
        (MapRTRel b a eqA x x (MapRTRel a b eqB x x eqX gamma) delta)
        (RTAdjUnitRel a b appA kA sA eqA eqB x eqX gamma delta)
rtAdjUnit kA sA kB sB caA caB (MkCombAdjunction amG amD (MkExists uA (MkAMLeBy hUnit)) _) setX@(MkRTSet satX _ _ _ _) =
    let objDG = rtMapObj kA sA caB caA amD (rtMapObj kB sB caA caB amG setX)
     in case objDG of
            MkRTSet satDG rsymDG hsymDG rtrDG htrDG ->
                case mkPairOps kA sA caA of
                    poA@(MkPairOps icA lawIA pFstA lFstA pSndA lSndA _ _ _) ->
                        case rtExR kA sA caA setX of
                            MkRTExR exRX hExRX -> case rtExR kA sA caA objDG of
                                MkRTExR exRDG hExRDG -> case mkCompC kA sA caA exRDG pSndA of
                                    MkCompC rSR lSR -> case mkArg31C kA sA caA of
                                        MkArg31C a1 l1 -> case mkArg32C kA caA of
                                            MkArg32C a2 l2 -> case mkArg33C kA sA caA of
                                                MkArg33C a3 l3 -> case mkB3C kA sA caA exRX a2 of
                                                    MkB3C leftC lLeftC -> case mkB3C kA sA caA uA a2 of
                                                        MkB3C uX lUX -> case mkB3C kA sA caA rsymDG uX of
                                                            MkB3C sx2 lSx2 -> case mkB3C kA sA caA rtrDG sx2 of
                                                                MkB3C tA lTA -> case mkB3C kA sA caA pSndA a1 of
                                                                    MkB3C ps1 lPs1 -> case mkB3C kA sA caA rtrDG ps1 of
                                                                        MkB3C tB lTB -> case mkS3C kA sA caA tB a3 of
                                                                            MkS3C tC lTC -> case mkS3C kA sA caA tA tC of
                                                                                MkS3C rightC lRightC -> case mkFork3C kA sA caA poA leftC rightC of
                                                                                    MkFork3C rRel lRel1 lRel2 -> case mkArg21C kA caA of
                                                                                        MkArg21C b1 lb1 -> case mkArg22C kA sA caA of
                                                                                            MkArg22C b2 lb2 -> case mkB2C kA sA caA pSndA b1 of
                                                                                                MkB2C bs1 lBs1 -> case mkB2C kA sA caA pSndA b2 of
                                                                                                    MkB2C bs2 lBs2 -> case mkB2C kA sA caA rsymDG bs1 of
                                                                                                        MkB2C sy1 lSy1 -> case mkB2C kA sA caA rtrDG sy1 of
                                                                                                            MkB2C t1 lT1 -> case mkS2C kA sA caA t1 bs2 of
                                                                                                                MkS2C rSv lSv -> case mkFork1C kA sA caA poA icA uA of
                                                                                                                    MkFork1C rTot lTot1 lTot2 ->
                                                                                                                        let liftU ::
                                                                                                                                forall {v1 :: x} {v2 :: x}.
                                                                                                                                foreach (rx :: a) ->
                                                                                                                                eqX v1 v2 rx ->
                                                                                                                                MapRTRel b a eqA x x (MapRTRel a b eqB x x eqX gamma) delta v1 v2 (appA uA rx)
                                                                                                                            liftU rx ex = case hUnit rx rx (caRefl caA rx) of
                                                                                                                                MkCompRel rb grb drb -> case caApply caA uA rx of
                                                                                                                                    Reveal urx Refl ->
                                                                                                                                        MkMapRTRel rb urx (MkMapRTRel rx rb ex grb (caRefl caB rb)) drb (caRefl caA urx)
                                                                                                                         in MkRTMor
                                                                                                                                setX
                                                                                                                                objDG
                                                                                                                                ( \r1 r2 e12 (MkRTAdjUnitRel ex edg) -> case kiComb kA sA caA of
                                                                                                                                    Reveal ki Refl -> case caApply caA r1 kA of
                                                                                                                                        Reveal r11 Refl -> case caApply caA r2 kA of
                                                                                                                                            Reveal r21 Refl -> case caApply caA r1 ki of
                                                                                                                                                Reveal r12 Refl -> case caApply caA r2 ki of
                                                                                                                                                    Reveal r22 Refl ->
                                                                                                                                                        MkRTAdjUnitRel
                                                                                                                                                            (satX r11 r21 (p1Eq kA caA r1 r2 e12) ex)
                                                                                                                                                            (satDG r12 r22 (p2Eq kA sA caA r1 r2 e12) edg)
                                                                                                                                )
                                                                                                                                pFstA
                                                                                                                                ( \r (MkRTAdjUnitRel ex _) -> case caApply caA r kA of
                                                                                                                                    Reveal r1 Refl -> case caApply caA pFstA r of
                                                                                                                                        Reveal cr Refl -> satX cr r1 (lFstA r) ex
                                                                                                                                )
                                                                                                                                rSR
                                                                                                                                ( \r (MkRTAdjUnitRel _ edg) -> case kiComb kA sA caA of
                                                                                                                                    Reveal ki Refl -> case caApply caA r ki of
                                                                                                                                        Reveal r2 Refl -> case caApply caA exRDG r2 of
                                                                                                                                            Reveal res Refl -> case caApply caA rSR r of
                                                                                                                                                Reveal cr Refl -> satDG cr res (useComp caA exRDG (lSR r) (lSndA r)) (hExRDG r2 edg)
                                                                                                                                )
                                                                                                                                rRel
                                                                                                                                ( \rf rx ry (MkRTAdjUnitRel _ edg) ex ey -> case kiComb kA sA caA of
                                                                                                                                    Reveal ki Refl -> case caApply caA rf ki of
                                                                                                                                        Reveal rf2 Refl -> case caApply caA uA rx of
                                                                                                                                            Reveal urx Refl -> case caApply caA rsymDG urx of
                                                                                                                                                Reveal surx Refl -> case caApply caA rtrDG surx of
                                                                                                                                                    Reveal ta1 Refl -> case caApply caA rtrDG rf2 of
                                                                                                                                                        Reveal tb1 Refl -> case caApply caA tb1 ry of
                                                                                                                                                            Reveal tcv Refl -> case caApply caA ta1 tcv of
                                                                                                                                                                Reveal resR Refl -> case caApply caA exRX rx of
                                                                                                                                                                    Reveal resL Refl -> case apply2 caA rRel rf rx of
                                                                                                                                                                        Reveal r12 Refl -> case caApply caA r12 ry of
                                                                                                                                                                            Reveal cr Refl -> case caApply caA cr kA of
                                                                                                                                                                                Reveal cr1 Refl -> case caApply caA cr ki of
                                                                                                                                                                                    Reveal cr2 Refl -> case apply2 caA a1 rf rx of
                                                                                                                                                                                        Reveal a12 Refl -> case caApply caA a12 ry of
                                                                                                                                                                                            Reveal a1v Refl ->
                                                                                                                                                                                                let ePs1 = caTrans caA (lPs1 rf rx ry) (useP2Of kA sA caA a1v rf (lSndA a1v) (l1 rf rx ry))
                                                                                                                                                                                                    eL = useB3 caA exRX (lLeftC rf rx ry) (l2 rf rx ry)
                                                                                                                                                                                                    eUX = useB3 caA uA (lUX rf rx ry) (l2 rf rx ry)
                                                                                                                                                                                                    eTA = useB3 caA rtrDG (lTA rf rx ry) (useB3 caA rsymDG (lSx2 rf rx ry) eUX)
                                                                                                                                                                                                    eTC = useS3 caA a3 rf rx ry tb1 (lTC rf rx ry) (useB3 caA rtrDG (lTB rf rx ry) ePs1) (l3 rf rx ry)
                                                                                                                                                                                                    eR = useS3 caA tC rf rx ry ta1 (lRightC rf rx ry) eTA eTC
                                                                                                                                                                                                 in MkRTAdjUnitRel
                                                                                                                                                                                                        (satX cr1 resL (caTrans caA (lRel1 rf rx ry) eL) (hExRX rx ex))
                                                                                                                                                                                                        (satDG cr2 resR (caTrans caA (lRel2 rf rx ry) eR) (htrDG surx tcv (hsymDG urx (liftU rx ex)) (htrDG rf2 ry edg ey)))
                                                                                                                                )
                                                                                                                                rSv
                                                                                                                                ( \r1 r2 (MkRTAdjUnitRel _ ed1) (MkRTAdjUnitRel _ ed2) -> case kiComb kA sA caA of
                                                                                                                                    Reveal ki Refl -> case caApply caA r1 ki of
                                                                                                                                        Reveal r12 Refl -> case caApply caA r2 ki of
                                                                                                                                            Reveal r22 Refl -> case caApply caA rsymDG r12 of
                                                                                                                                                Reveal s12 Refl -> case caApply caA rtrDG s12 of
                                                                                                                                                    Reveal ts1 Refl -> case caApply caA ts1 r22 of
                                                                                                                                                        Reveal res Refl -> case apply2 caA rSv r1 r2 of
                                                                                                                                                            Reveal cr Refl -> case apply2 caA b1 r1 r2 of
                                                                                                                                                                Reveal b1v Refl -> case apply2 caA b2 r1 r2 of
                                                                                                                                                                    Reveal b2v Refl ->
                                                                                                                                                                        let e1 = caTrans caA (lBs1 r1 r2) (useP2Of kA sA caA b1v r1 (lSndA b1v) (lb1 r1 r2))
                                                                                                                                                                            e2 = caTrans caA (lBs2 r1 r2) (useP2Of kA sA caA b2v r2 (lSndA b2v) (lb2 r1 r2))
                                                                                                                                                                            eAll = useS2 caA bs2 r1 r2 ts1 (lSv r1 r2) (useB2 caA rtrDG (lT1 r1 r2) (useB2 caA rsymDG (lSy1 r1 r2) e1)) e2
                                                                                                                                                                         in satDG cr res eAll (htrDG s12 r22 (hsymDG r12 ed1) ed2)
                                                                                                                                )
                                                                                                                                rTot
                                                                                                                                ( \rx ex -> case kiComb kA sA caA of
                                                                                                                                    Reveal ki Refl -> case caApply caA uA rx of
                                                                                                                                        Reveal urx Refl -> case caApply caA rTot rx of
                                                                                                                                            Reveal cr Refl -> case caApply caA cr kA of
                                                                                                                                                Reveal cr1 Refl -> case caApply caA cr ki of
                                                                                                                                                    Reveal cr2 Refl ->
                                                                                                                                                        MkSomeRel
                                                                                                                                                            ( MkRTAdjUnitRel
                                                                                                                                                                (satX cr1 rx (caTrans caA (lTot1 rx) (lawIA rx)) ex)
                                                                                                                                                                (satDG cr2 urx (lTot2 rx) (liftU rx ex))
                                                                                                                                                            )
                                                                                                                                )

-- | Counit @eps_Y : RT(gamma)(RT(delta)(Y)) -> Y@ of the lifted adjunction @RT(gamma) -| RT(delta)@.
rtAdjCounit ::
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
        (y :: Type)
        (eqY :: y -> y -> b -> Type).
    foreach (kA :: a) (sA :: a) (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra a appA kA sA eqA ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    CombAdjunction a b appA eqA appB eqB gamma delta ->
    RTSet b appB eqB y eqY ->
    RTMor
        b
        appB
        eqB
        y
        (MapRTRel a b eqB y y (MapRTRel b a eqA y y eqY delta) gamma)
        y
        eqY
        (RTAdjCounitRel a b appB kB sB eqA eqB y eqY gamma delta)
rtAdjCounit kA sA kB sB caA caB (MkCombAdjunction amG amD _ (MkExists cB (MkAMLeBy hCounit))) setY@(MkRTSet satY rsymY hsymY rtrY htrY) =
    let objGD = rtMapObj kB sB caA caB amG (rtMapObj kA sA caB caA amD setY)
        dropC ::
            forall {w1 :: y} {w2 :: y}.
            foreach (rb :: b) ->
            MapRTRel a b eqB y y (MapRTRel b a eqA y y eqY delta) gamma w1 w2 rb ->
            eqY w1 w2 (appB cB rb)
        dropC rb (MkMapRTRel ra rb0 (MkMapRTRel rb' ra0 ey dr0 ea0) gr0 eb0) =
            let gra = mapRTToGamma caB amG ra rb0 rb gr0 eb0
                drb = mapRTToGamma caA amD rb' ra0 ra dr0 ea0
             in case caApply caB cB rb of
                    Reveal crb Refl ->
                        satY crb rb' (caSym caB rb' (hCounit rb' rb (MkCompRel ra drb gra))) ey
     in case mkPairOps kB sB caB of
            poB@(MkPairOps icB lawIB pFstB lFstB pSndB lSndB _ _ _) ->
                case rtExR kB sB caB objGD of
                    MkRTExR exRGD hExRGD -> case rtExR kB sB caB setY of
                        MkRTExR exRY hExRY -> case mkCompC kB sB caB exRY pSndB of
                            MkCompC rSR lSR -> case mkArg31C kB sB caB of
                                MkArg31C a1 l1 -> case mkArg32C kB caB of
                                    MkArg32C a2 l2 -> case mkArg33C kB sB caB of
                                        MkArg33C a3 l3 -> case mkB3C kB sB caB exRGD a2 of
                                            MkB3C leftC lLeftC -> case mkB3C kB sB caB cB a2 of
                                                MkB3C cX lCX -> case mkB3C kB sB caB rsymY cX of
                                                    MkB3C sy2 lSy2 -> case mkB3C kB sB caB rtrY sy2 of
                                                        MkB3C tA lTA -> case mkB3C kB sB caB pSndB a1 of
                                                            MkB3C ps1 lPs1 -> case mkB3C kB sB caB rtrY ps1 of
                                                                MkB3C tB lTB -> case mkS3C kB sB caB tB a3 of
                                                                    MkS3C tC lTC -> case mkS3C kB sB caB tA tC of
                                                                        MkS3C rightC lRightC -> case mkFork3C kB sB caB poB leftC rightC of
                                                                            MkFork3C rRel lRel1 lRel2 -> case mkArg21C kB caB of
                                                                                MkArg21C b1 lb1 -> case mkArg22C kB sB caB of
                                                                                    MkArg22C b2 lb2 -> case mkB2C kB sB caB pSndB b1 of
                                                                                        MkB2C bs1 lBs1 -> case mkB2C kB sB caB pSndB b2 of
                                                                                            MkB2C bs2 lBs2 -> case mkB2C kB sB caB rsymY bs1 of
                                                                                                MkB2C sy1 lSy1 -> case mkB2C kB sB caB rtrY sy1 of
                                                                                                    MkB2C t1 lT1 -> case mkS2C kB sB caB t1 bs2 of
                                                                                                        MkS2C rSv lSv -> case mkFork1C kB sB caB poB icB cB of
                                                                                                            MkFork1C rTot lTot1 lTot2 ->
                                                                                                                MkRTMor
                                                                                                                    objGD
                                                                                                                    setY
                                                                                                                    ( \r1 r2 e12 (MkRTAdjCounitRel egd ey) -> case kiComb kB sB caB of
                                                                                                                        Reveal ki Refl -> case caApply caB r1 kB of
                                                                                                                            Reveal r11 Refl -> case caApply caB r2 kB of
                                                                                                                                Reveal r21 Refl -> case caApply caB r1 ki of
                                                                                                                                    Reveal r12 Refl -> case caApply caB r2 ki of
                                                                                                                                        Reveal r22 Refl ->
                                                                                                                                            MkRTAdjCounitRel
                                                                                                                                                (mapRTSat caB r11 r21 (p1Eq kB caB r1 r2 e12) egd)
                                                                                                                                                (satY r12 r22 (p2Eq kB sB caB r1 r2 e12) ey)
                                                                                                                    )
                                                                                                                    pFstB
                                                                                                                    ( \r (MkRTAdjCounitRel egd _) -> case caApply caB r kB of
                                                                                                                        Reveal r1 Refl -> case caApply caB pFstB r of
                                                                                                                            Reveal cr Refl -> mapRTSat caB cr r1 (lFstB r) egd
                                                                                                                    )
                                                                                                                    rSR
                                                                                                                    ( \r (MkRTAdjCounitRel _ ey) -> case kiComb kB sB caB of
                                                                                                                        Reveal ki Refl -> case caApply caB r ki of
                                                                                                                            Reveal r2 Refl -> case caApply caB exRY r2 of
                                                                                                                                Reveal res Refl -> case caApply caB rSR r of
                                                                                                                                    Reveal cr Refl -> satY cr res (useComp caB exRY (lSR r) (lSndB r)) (hExRY r2 ey)
                                                                                                                    )
                                                                                                                    rRel
                                                                                                                    ( \rf rx ry (MkRTAdjCounitRel _ ey0) exGD ey12 -> case kiComb kB sB caB of
                                                                                                                        Reveal ki Refl -> case caApply caB rf ki of
                                                                                                                            Reveal rf2 Refl -> case caApply caB cB rx of
                                                                                                                                Reveal crx Refl -> case caApply caB rsymY crx of
                                                                                                                                    Reveal scrx Refl -> case caApply caB rtrY scrx of
                                                                                                                                        Reveal ta1 Refl -> case caApply caB rtrY rf2 of
                                                                                                                                            Reveal tb1 Refl -> case caApply caB tb1 ry of
                                                                                                                                                Reveal tcv Refl -> case caApply caB ta1 tcv of
                                                                                                                                                    Reveal resR Refl -> case caApply caB exRGD rx of
                                                                                                                                                        Reveal resL Refl -> case apply2 caB rRel rf rx of
                                                                                                                                                            Reveal r12 Refl -> case caApply caB r12 ry of
                                                                                                                                                                Reveal cr Refl -> case caApply caB cr kB of
                                                                                                                                                                    Reveal cr1 Refl -> case caApply caB cr ki of
                                                                                                                                                                        Reveal cr2 Refl -> case apply2 caB a1 rf rx of
                                                                                                                                                                            Reveal a12 Refl -> case caApply caB a12 ry of
                                                                                                                                                                                Reveal a1v Refl ->
                                                                                                                                                                                    let ePs1 = caTrans caB (lPs1 rf rx ry) (useP2Of kB sB caB a1v rf (lSndB a1v) (l1 rf rx ry))
                                                                                                                                                                                        eL = useB3 caB exRGD (lLeftC rf rx ry) (l2 rf rx ry)
                                                                                                                                                                                        eCX = useB3 caB cB (lCX rf rx ry) (l2 rf rx ry)
                                                                                                                                                                                        eTA = useB3 caB rtrY (lTA rf rx ry) (useB3 caB rsymY (lSy2 rf rx ry) eCX)
                                                                                                                                                                                        eTC = useS3 caB a3 rf rx ry tb1 (lTC rf rx ry) (useB3 caB rtrY (lTB rf rx ry) ePs1) (l3 rf rx ry)
                                                                                                                                                                                        eR = useS3 caB tC rf rx ry ta1 (lRightC rf rx ry) eTA eTC
                                                                                                                                                                                     in MkRTAdjCounitRel
                                                                                                                                                                                            (mapRTSat caB cr1 resL (caTrans caB (lRel1 rf rx ry) eL) (hExRGD rx exGD))
                                                                                                                                                                                            (satY cr2 resR (caTrans caB (lRel2 rf rx ry) eR) (htrY scrx tcv (hsymY crx (dropC rx exGD)) (htrY rf2 ry ey0 ey12)))
                                                                                                                    )
                                                                                                                    rSv
                                                                                                                    ( \r1 r2 (MkRTAdjCounitRel _ ey1) (MkRTAdjCounitRel _ ey2) -> case kiComb kB sB caB of
                                                                                                                        Reveal ki Refl -> case caApply caB r1 ki of
                                                                                                                            Reveal r12 Refl -> case caApply caB r2 ki of
                                                                                                                                Reveal r22 Refl -> case caApply caB rsymY r12 of
                                                                                                                                    Reveal s12 Refl -> case caApply caB rtrY s12 of
                                                                                                                                        Reveal ts1 Refl -> case caApply caB ts1 r22 of
                                                                                                                                            Reveal res Refl -> case apply2 caB rSv r1 r2 of
                                                                                                                                                Reveal cr Refl -> case apply2 caB b1 r1 r2 of
                                                                                                                                                    Reveal b1v Refl -> case apply2 caB b2 r1 r2 of
                                                                                                                                                        Reveal b2v Refl ->
                                                                                                                                                            let e1 = caTrans caB (lBs1 r1 r2) (useP2Of kB sB caB b1v r1 (lSndB b1v) (lb1 r1 r2))
                                                                                                                                                                e2 = caTrans caB (lBs2 r1 r2) (useP2Of kB sB caB b2v r2 (lSndB b2v) (lb2 r1 r2))
                                                                                                                                                                eAll = useS2 caB bs2 r1 r2 ts1 (lSv r1 r2) (useB2 caB rtrY (lT1 r1 r2) (useB2 caB rsymY (lSy1 r1 r2) e1)) e2
                                                                                                                                                             in satY cr res eAll (htrY s12 r22 (hsymY r12 ey1) ey2)
                                                                                                                    )
                                                                                                                    rTot
                                                                                                                    ( \rx exGD -> case kiComb kB sB caB of
                                                                                                                        Reveal ki Refl -> case caApply caB cB rx of
                                                                                                                            Reveal crx Refl -> case caApply caB rTot rx of
                                                                                                                                Reveal cr Refl -> case caApply caB cr kB of
                                                                                                                                    Reveal cr1 Refl -> case caApply caB cr ki of
                                                                                                                                        Reveal cr2 Refl ->
                                                                                                                                            MkSomeRel
                                                                                                                                                ( MkRTAdjCounitRel
                                                                                                                                                    (mapRTSat caB cr1 rx (caTrans caB (lTot1 rx) (lawIB rx)) exGD)
                                                                                                                                                    (satY cr2 crx (lTot2 rx) (dropC rx exGD))
                                                                                                                                                )
                                                                                                                    )

-- | First triangle identity of @RT(gamma) -| RT(delta)@: @RT(gamma)(eta_X) ; eps_(RT(gamma)(X)) = id_(RT(gamma)(X))@.
rtAdjTriangle1 ::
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
        (x :: Type)
        (eqX :: x -> x -> a -> Type).
    foreach (kA :: a) (sA :: a) (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra a appA kA sA eqA ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    CombAdjunction a b appA eqA appB eqB gamma delta ->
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
            x
            x
            (MapRTRel a b eqB x x (RTAdjUnitRel a b appA kA sA eqA eqB x eqX gamma delta) gamma)
            (RTAdjCounitRel a b appB kB sB eqA eqB x (MapRTRel a b eqB x x eqX gamma) gamma delta)
        )
        (MapRTRel a b eqB x x eqX gamma)
rtAdjTriangle1 kA sA kB sB caA caB adj@(MkCombAdjunction amG amD _ (MkExists cB (MkAMLeBy hCounit))) setX =
    let objG = rtMapObj kB sB caA caB amG setX
        lhs = compRT kB sB caB (rtMapMor kB sB caA caB amG (rtAdjUnit kA sA kB sB caA caB adj setX)) (rtAdjCounit kA sA kB sB caA caB adj objG)
        rhs = idRT kB sB caB objG
     in case objG of
            MkRTSet satG _ _ rtrG htrG ->
                case mkPairOps kA sA caA of
                    MkPairOps _ _ _ _ pSndA lSndA _ _ _ ->
                        case mkPairOps kB sB caB of
                            MkPairOps _ _ pFstB lFstB pSndB lSndB _ _ _ ->
                                case mkAMApp1C caB amG pSndA of
                                    MkAMApp1C cP2 hCP2 -> case mkCompC kB sB caB cP2 pFstB of
                                        MkCompC s1 lS1 -> case mkCompC kB sB caB cB s1 of
                                            MkCompC drop1 lDrop1 -> case mkCompC kB sB caB rtrG drop1 of
                                                MkCompC tA lTA -> case mkCompC kB sB caB pSndB pSndB of
                                                    MkCompC s2 lS2 -> case mkS1C sB caB tA s2 of
                                                        MkS1C eLR lELR ->
                                                            rtMorEqFromLeft
                                                                kB
                                                                sB
                                                                caB
                                                                lhs
                                                                rhs
                                                                eLR
                                                                ( \r (MkRTComp (MkMapRTRel ra rb0 (MkRTAdjUnitRel _ (MkMapRTRel rb1 ra0 g1 d10 ea0)) grb0 eq0) (MkRTAdjCounitRel _ g2)) ->
                                                                    case kiComb kB sB caB of
                                                                        Reveal kiB Refl -> case caApply caB r kB of
                                                                            Reveal r1 Refl -> case caApply caB r kiB of
                                                                                Reveal r2 Refl -> case caApply caB r2 kiB of
                                                                                    Reveal r22 Refl ->
                                                                                        let gr1 = mapRTToGamma caB amG ra rb0 r1 grb0 eq0
                                                                                         in case caApply caA pSndA ra of
                                                                                                Reveal p2a Refl -> case caApply caB cP2 r1 of
                                                                                                    Reveal bp2 Refl -> case caApply caB cB bp2 of
                                                                                                        Reveal d1v Refl -> case caApply caB rtrG d1v of
                                                                                                            Reveal ta1 Refl -> case caApply caB ta1 r22 of
                                                                                                                Reveal res Refl -> case caApply caB eLR r of
                                                                                                                    Reveal cr Refl ->
                                                                                                                        let drb1 = mapRTToGamma caA amD rb1 ra0 p2a d10 (caTrans caA (lSndA ra) ea0)
                                                                                                                            gp2 = hCP2 ra r1 gr1
                                                                                                                            eC = caSym caB rb1 (hCounit rb1 bp2 (MkCompRel p2a drb1 gp2))
                                                                                                                            eDrop = useComp caB cB (lDrop1 r) (useComp caB cP2 (lS1 r) (lFstB r))
                                                                                                                            eS2 = caTrans caB (useComp caB pSndB (lS2 r) (lSndB r)) (lSndB r2)
                                                                                                                            eAll = useS1 caB s2 r ta1 (lELR r) (useComp caB rtrG (lTA r) eDrop) eS2
                                                                                                                         in satG cr res eAll (htrG d1v r22 (satG d1v rb1 eC g1) g2)
                                                                )

-- | Second triangle identity of @RT(gamma) -| RT(delta)@: @eta_(RT(delta)(Y)) ; RT(delta)(eps_Y) = id_(RT(delta)(Y))@.
rtAdjTriangle2 ::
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
        (y :: Type)
        (eqY :: y -> y -> b -> Type).
    foreach (kA :: a) (sA :: a) (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra a appA kA sA eqA ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    CombAdjunction a b appA eqA appB eqB gamma delta ->
    RTSet b appB eqB y eqY ->
    RTMorEq
        a
        appA
        y
        y
        ( RTComp
            a
            appA
            kA
            sA
            y
            y
            y
            (RTAdjUnitRel a b appA kA sA eqA eqB y (MapRTRel b a eqA y y eqY delta) gamma delta)
            (MapRTRel b a eqA y y (RTAdjCounitRel a b appB kB sB eqA eqB y eqY gamma delta) delta)
        )
        (MapRTRel b a eqA y y eqY delta)
rtAdjTriangle2 kA sA kB sB caA caB adj@(MkCombAdjunction amG amD _ (MkExists cB (MkAMLeBy hCounit))) setY =
    let objD = rtMapObj kA sA caB caA amD setY
        lhs = compRT kA sA caA (rtAdjUnit kA sA kB sB caA caB adj objD) (rtMapMor kA sA caB caA amD (rtAdjCounit kA sA kB sB caA caB adj setY))
        rhs = idRT kA sA caA objD
     in case setY of
            MkRTSet satY _ _ _ _ ->
                case objD of
                    MkRTSet satD _ _ rtrD htrD ->
                        case mkPairOps kA sA caA of
                            MkPairOps _ _ pFstA lFstA pSndA lSndA _ _ _ ->
                                case mkPairOps kB sB caB of
                                    MkPairOps _ _ _ _ pSndB lSndB _ _ _ ->
                                        case mkAMApp1C caA amD pSndB of
                                            MkAMApp1C cP2 hCP2 -> case mkAMApp1C caA amD cB of
                                                MkAMApp1C cDrop hCDrop -> case mkCompC kA sA caA pSndA pFstA of
                                                    MkCompC u2 lU2 -> case mkCompC kA sA caA cDrop u2 of
                                                        MkCompC d1 lD1 -> case mkCompC kA sA caA rtrD d1 of
                                                            MkCompC tA lTA -> case mkCompC kA sA caA cP2 pSndA of
                                                                MkCompC d2 lD2 -> case mkS1C sA caA tA d2 of
                                                                    MkS1C eLR lELR ->
                                                                        rtMorEqFromLeft
                                                                            kA
                                                                            sA
                                                                            caA
                                                                            lhs
                                                                            rhs
                                                                            eLR
                                                                            ( \r (MkRTComp (MkRTAdjUnitRel _ (MkMapRTRel rb1 ra10 (MkMapRTRel ra0 rb00 dm1 gr0 eb0) dr10 ea10)) (MkMapRTRel rb2 ra20 (MkRTAdjCounitRel _ ey2) dr20 ea20)) ->
                                                                                case kiComb kA sA caA of
                                                                                    Reveal kiA Refl -> case kiComb kB sB caB of
                                                                                        Reveal kiB Refl -> case caApply caA r kA of
                                                                                            Reveal r1 Refl -> case caApply caA r kiA of
                                                                                                Reveal r2 Refl -> case caApply caA r1 kiA of
                                                                                                    Reveal r12 Refl ->
                                                                                                        let dr1 = mapRTToGamma caA amD rb1 ra10 r12 dr10 ea10
                                                                                                            dr2 = mapRTToGamma caA amD rb2 ra20 r2 dr20 ea20
                                                                                                            gr1 = mapRTToGamma caB amG ra0 rb00 rb1 gr0 eb0
                                                                                                         in case dm1 of
                                                                                                                MkMapRTRel rb' ra00 ey1 dr' ea' ->
                                                                                                                    let dr0 = mapRTToGamma caA amD rb' ra00 ra0 dr' ea'
                                                                                                                     in case caApply caB cB rb1 of
                                                                                                                            Reveal crb1 Refl -> case caApply caB rb2 kiB of
                                                                                                                                Reveal rb22 Refl -> case caApply caB pSndB rb2 of
                                                                                                                                    Reveal p2b Refl -> case caApply caA cDrop r12 of
                                                                                                                                        Reveal ad1 Refl -> case caApply caA cP2 r2 of
                                                                                                                                            Reveal ad2 Refl -> case caApply caA rtrD ad1 of
                                                                                                                                                Reveal ta1 Refl -> case caApply caA ta1 ad2 of
                                                                                                                                                    Reveal res Refl -> case caApply caA eLR r of
                                                                                                                                                        Reveal cr Refl ->
                                                                                                                                                            let eC = caSym caB rb' (hCounit rb' rb1 (MkCompRel ra0 dr0 gr1))
                                                                                                                                                                d1' = MkMapRTRel crb1 ad1 (satY crb1 rb' eC ey1) (hCDrop rb1 r12 dr1) (caRefl caA ad1)
                                                                                                                                                                d2' = MkMapRTRel p2b ad2 (satY p2b rb22 (lSndB rb2) ey2) (hCP2 rb2 r2 dr2) (caRefl caA ad2)
                                                                                                                                                                eU2 = caTrans caA (useComp caA pSndA (lU2 r) (lFstA r)) (lSndA r1)
                                                                                                                                                                eD1 = useComp caA cDrop (lD1 r) eU2
                                                                                                                                                                eD2 = useComp caA cP2 (lD2 r) (lSndA r)
                                                                                                                                                                eAll = useS1 caA d2 r ta1 (lELR r) (useComp caA rtrD (lTA r) eD1) eD2
                                                                                                                                                             in satD cr res eAll (htrD ad1 ad2 d1' d2')
                                                                            )

-- | Naturality of 'rtAdjUnit': @F ; eta_Y = eta_X ; RT(delta)(RT(gamma)(F))@.
rtAdjUnitNat ::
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
        (x :: Type)
        (eqX :: x -> x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> a -> Type)
        (relF :: x -> y -> a -> Type).
    foreach (kA :: a) (sA :: a) (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra a appA kA sA eqA ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    CombAdjunction a b appA eqA appB eqB gamma delta ->
    RTMor a appA eqA x eqX y eqY relF ->
    RTMorEq
        a
        appA
        x
        y
        (RTComp a appA kA sA x y y relF (RTAdjUnitRel a b appA kA sA eqA eqB y eqY gamma delta))
        (RTComp a appA kA sA x x y (RTAdjUnitRel a b appA kA sA eqA eqB x eqX gamma delta) (MapRTRel b a eqA x y (MapRTRel a b eqB x y relF gamma) delta))
rtAdjUnitNat kA sA kB sB caA caB adj@(MkCombAdjunction amG amD (MkExists uA (MkAMLeBy hUnit)) _) morF@(MkRTMor setX@(MkRTSet satX _ _ _ _) setY _ rSLF hSLF _ _ _ _ _ _ _ _) =
    let morDG = rtMapMor kA sA caB caA amD (rtMapMor kB sB caA caB amG morF)
        etaX = rtAdjUnit kA sA kB sB caA caB adj setX
        etaY = rtAdjUnit kA sA kB sB caA caB adj setY
        lhs = compRT kA sA caA morF etaY
        rhs = compRT kA sA caA etaX morDG
     in case morDG of
            MkRTMor _ _ satDG rSLDG hSLDG _ _ rRelDG hRelDG _ _ _ _ ->
                case mkPairOps kA sA caA of
                    poA@(MkPairOps _ _ pFstA lFstA pSndA lSndA _ _ _) ->
                        case mkCompC kA sA caA rSLF pFstA of
                            MkCompC slF lSLF -> case mkCompC kA sA caA uA slF of
                                MkCompC uSlF lUSlF -> case mkFork1C kA sA caA poA slF uSlF of
                                    MkFork1C leftC lLeft1 lLeft2 -> case mkCompC kA sA caA uA pFstA of
                                        MkCompC uF lUF -> case mkCompC kA sA caA rSLDG uF of
                                            MkCompC rxDG lRxDG -> case mkCompC kA sA caA pSndA pSndA of
                                                MkCompC ryDG lRyDG -> case mkCompC kA sA caA rRelDG uF of
                                                    MkCompC rA lRA -> case mkS1C sA caA rA rxDG of
                                                        MkS1C rB lRB -> case mkS1C sA caA rB ryDG of
                                                            MkS1C rightC lRightC -> case mkFork1C kA sA caA poA leftC rightC of
                                                                MkFork1C eLR lE1 lE2 ->
                                                                    rtMorEqFromLeft
                                                                        kA
                                                                        sA
                                                                        caA
                                                                        lhs
                                                                        rhs
                                                                        eLR
                                                                        ( \r (MkRTComp hf (MkRTAdjUnitRel _ edgY)) ->
                                                                            case kiComb kA sA caA of
                                                                                Reveal kiA Refl -> case caApply caA r kA of
                                                                                    Reveal r1 Refl -> case caApply caA r kiA of
                                                                                        Reveal r2 Refl -> case caApply caA r2 kiA of
                                                                                            Reveal r22 Refl -> case caApply caA rSLF r1 of
                                                                                                Reveal slv Refl -> case caApply caA uA slv of
                                                                                                    Reveal uslv Refl -> case caApply caA uA r1 of
                                                                                                        Reveal ufv Refl -> case caApply caA rSLDG ufv of
                                                                                                            Reveal rxdv Refl -> case caApply caA rRelDG ufv of
                                                                                                                Reveal ra1 Refl -> case caApply caA ra1 rxdv of
                                                                                                                    Reveal rb1 Refl -> case caApply caA rb1 r22 of
                                                                                                                        Reveal resR Refl -> case caApply caA eLR r of
                                                                                                                            Reveal cr Refl -> case caApply caA cr kA of
                                                                                                                                Reveal cr1 Refl -> case caApply caA cr kiA of
                                                                                                                                    Reveal cr2 Refl -> case caApply caA cr1 kA of
                                                                                                                                        Reveal cr11 Refl -> case caApply caA cr1 kiA of
                                                                                                                                            Reveal cr12 Refl -> case caApply caA leftC r of
                                                                                                                                                Reveal lcr Refl ->
                                                                                                                                                    case hUnit slv slv (caRefl caA slv) of
                                                                                                                                                        MkCompRel rbS grbS drbS ->
                                                                                                                                                            case hUnit r1 r1 (caRefl caA r1) of
                                                                                                                                                                MkCompRel rbF grbF drbF ->
                                                                                                                                                                    let eSL = useComp caA rSLF (lSLF r) (lFstA r)
                                                                                                                                                                        eUSL = useComp caA uA (lUSlF r) eSL
                                                                                                                                                                        eUF = useComp caA uA (lUF r) (lFstA r)
                                                                                                                                                                        eRx = useComp caA rSLDG (lRxDG r) eUF
                                                                                                                                                                        eRy = caTrans caA (useComp caA pSndA (lRyDG r) (lSndA r)) (lSndA r2)
                                                                                                                                                                        eR = useS1 caA ryDG r rb1 (lRightC r) (useS1 caA rxDG r ra1 (lRB r) (useComp caA rRelDG (lRA r) eUF) eRx) eRy
                                                                                                                                                                        eCr1 = lE1 r
                                                                                                                                                                        eCr11 = caTrans caA (p1Eq kA caA cr1 lcr eCr1) (caTrans caA (lLeft1 r) eSL)
                                                                                                                                                                        eCr12 = caTrans caA (p2Eq kA sA caA cr1 lcr eCr1) (caTrans caA (lLeft2 r) eUSL)
                                                                                                                                                                        exS = hSLF r1 hf
                                                                                                                                                                        exDG = MkMapRTRel rbS uslv (MkMapRTRel slv rbS exS grbS (caRefl caB rbS)) drbS (caRefl caA uslv)
                                                                                                                                                                        hfDG = MkMapRTRel rbF ufv (MkMapRTRel r1 rbF hf grbF (caRefl caB rbF)) drbF (caRefl caA ufv)
                                                                                                                                                                     in MkRTComp
                                                                                                                                                                            (MkRTAdjUnitRel (satX cr11 slv eCr11 exS) (mapRTSat caA cr12 uslv eCr12 exDG))
                                                                                                                                                                            (satDG cr2 resR (caTrans caA (lE2 r) eR) (hRelDG ufv rxdv r22 hfDG (hSLDG ufv hfDG) edgY))
                                                                        )

-- | Naturality of 'rtAdjCounit': @RT(gamma)(RT(delta)(G)) ; eps_Z = eps_Y ; G@.
rtAdjCounitNat ::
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
        (y :: Type)
        (eqY :: y -> y -> b -> Type)
        (z :: Type)
        (eqZ :: z -> z -> b -> Type)
        (relG :: y -> z -> b -> Type).
    foreach (kA :: a) (sA :: a) (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra a appA kA sA eqA ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    CombAdjunction a b appA eqA appB eqB gamma delta ->
    RTMor b appB eqB y eqY z eqZ relG ->
    RTMorEq
        b
        appB
        y
        z
        (RTComp b appB kB sB y z z (MapRTRel a b eqB y z (MapRTRel b a eqA y z relG delta) gamma) (RTAdjCounitRel a b appB kB sB eqA eqB z eqZ gamma delta))
        (RTComp b appB kB sB y y z (RTAdjCounitRel a b appB kB sB eqA eqB y eqY gamma delta) relG)
rtAdjCounitNat kA sA kB sB caA caB adj@(MkCombAdjunction amG amD _ (MkExists cB (MkAMLeBy hCounit))) morG@(MkRTMor setY@(MkRTSet satY _ _ _ _) setZ satG rSLG hSLG _ _ rRelG hRelG _ _ _ _) =
    let morGD = rtMapMor kB sB caA caB amG (rtMapMor kA sA caB caA amD morG)
        epsY = rtAdjCounit kA sA kB sB caA caB adj setY
        epsZ = rtAdjCounit kA sA kB sB caA caB adj setZ
        lhs = compRT kB sB caB morGD epsZ
        rhs = compRT kB sB caB epsY morG
     in case morGD of
            MkRTMor _ _ _ rSLGD hSLGD _ _ _ _ _ _ _ _ ->
                case mkPairOps kB sB caB of
                    poB@(MkPairOps _ _ pFstB lFstB pSndB lSndB _ _ _) ->
                        case mkCompC kB sB caB rSLGD pFstB of
                            MkCompC slGD lSLGD -> case mkCompC kB sB caB cB slGD of
                                MkCompC cSlGD lCSlGD -> case mkFork1C kB sB caB poB slGD cSlGD of
                                    MkFork1C leftC lLeft1 lLeft2 -> case mkCompC kB sB caB cB pFstB of
                                        MkCompC cG lCG -> case mkCompC kB sB caB rSLG cG of
                                            MkCompC ryG lRyG -> case mkCompC kB sB caB pSndB pSndB of
                                                MkCompC rzG lRzG -> case mkCompC kB sB caB rRelG cG of
                                                    MkCompC rA lRA -> case mkS1C sB caB rA ryG of
                                                        MkS1C rB lRB -> case mkS1C sB caB rB rzG of
                                                            MkS1C rightC lRightC -> case mkFork1C kB sB caB poB leftC rightC of
                                                                MkFork1C eLR lE1 lE2 ->
                                                                    rtMorEqFromLeft
                                                                        kB
                                                                        sB
                                                                        caB
                                                                        lhs
                                                                        rhs
                                                                        eLR
                                                                        ( \r (MkRTComp hgGD@(MkMapRTRel ra rb0 (MkMapRTRel rb' ra0 hg dr0 ea0) gr0 eb0) (MkRTAdjCounitRel _ ez)) ->
                                                                            case kiComb kB sB caB of
                                                                                Reveal kiB Refl -> case caApply caB r kB of
                                                                                    Reveal r1 Refl -> case caApply caB r kiB of
                                                                                        Reveal r2 Refl -> case caApply caB r2 kiB of
                                                                                            Reveal r22 Refl ->
                                                                                                let gra = mapRTToGamma caB amG ra rb0 r1 gr0 eb0
                                                                                                    drb = mapRTToGamma caA amD rb' ra0 ra dr0 ea0
                                                                                                 in case hSLGD r1 hgGD of
                                                                                                        eyGD@(MkMapRTRel raY rbY0 (MkMapRTRel rbY' raY0 ey drY0 eaY0) grY0 ebY0) ->
                                                                                                            case caApply caB rSLGD r1 of
                                                                                                                Reveal slv Refl ->
                                                                                                                    let graY = mapRTToGamma caB amG raY rbY0 slv grY0 ebY0
                                                                                                                        drbY = mapRTToGamma caA amD rbY' raY0 raY drY0 eaY0
                                                                                                                     in case caApply caB cB slv of
                                                                                                                            Reveal cslv Refl -> case caApply caB cB r1 of
                                                                                                                                Reveal cgv Refl -> case caApply caB rSLG cgv of
                                                                                                                                    Reveal ryv Refl -> case caApply caB rRelG cgv of
                                                                                                                                        Reveal ra1 Refl -> case caApply caB ra1 ryv of
                                                                                                                                            Reveal rb1 Refl -> case caApply caB rb1 r22 of
                                                                                                                                                Reveal resR Refl -> case caApply caB eLR r of
                                                                                                                                                    Reveal cr Refl -> case caApply caB cr kB of
                                                                                                                                                        Reveal cr1 Refl -> case caApply caB cr kiB of
                                                                                                                                                            Reveal cr2 Refl -> case caApply caB cr1 kB of
                                                                                                                                                                Reveal cr11 Refl -> case caApply caB cr1 kiB of
                                                                                                                                                                    Reveal cr12 Refl -> case caApply caB leftC r of
                                                                                                                                                                        Reveal lcr Refl ->
                                                                                                                                                                            let eSL = useComp caB rSLGD (lSLGD r) (lFstB r)
                                                                                                                                                                                eCSL = useComp caB cB (lCSlGD r) eSL
                                                                                                                                                                                eCG = useComp caB cB (lCG r) (lFstB r)
                                                                                                                                                                                eRy = useComp caB rSLG (lRyG r) eCG
                                                                                                                                                                                eRz = caTrans caB (useComp caB pSndB (lRzG r) (lSndB r)) (lSndB r2)
                                                                                                                                                                                eR = useS1 caB rzG r rb1 (lRightC r) (useS1 caB ryG r ra1 (lRB r) (useComp caB rRelG (lRA r) eCG) eRy) eRz
                                                                                                                                                                                eCr1 = lE1 r
                                                                                                                                                                                eCr11 = caTrans caB (p1Eq kB caB cr1 lcr eCr1) (caTrans caB (lLeft1 r) eSL)
                                                                                                                                                                                eCr12 = caTrans caB (p2Eq kB sB caB cr1 lcr eCr1) (caTrans caB (lLeft2 r) eCSL)
                                                                                                                                                                                ey' = satY cslv rbY' (caSym caB rbY' (hCounit rbY' slv (MkCompRel raY drbY graY))) ey
                                                                                                                                                                                hg' = satG cgv rb' (caSym caB rb' (hCounit rb' r1 (MkCompRel ra drb gra))) hg
                                                                                                                                                                             in MkRTComp
                                                                                                                                                                                    (MkRTAdjCounitRel (mapRTSat caB cr11 slv eCr11 eyGD) (satY cr12 cslv eCr12 ey'))
                                                                                                                                                                                    (satG cr2 resR (caTrans caB (lE2 r) eR) (hRelG cgv ryv r22 hg' (hSLG cgv hg') ez))
                                                                        )

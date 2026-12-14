{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Wall -Werror -Werror=incomplete-patterns #-}

{- | Full, faithful, finite-limit-preserving embedding of the category of
assemblies @Asm(A)@ into the realizability topos @RT(A)@ over any total
combinatory algebra @A@.

Includes:

  * Object map 'asmToRTObj' via 'AsmToRTEq' (retaining carrier elements via
    'Inspect' so assembly operations remain constructive).
  * Morphism map 'asmMorToRT' via 'AsmMorToRT' with functoriality laws
    'asmToRTId' and 'asmToRTComp'.
  * Faithfulness ('asmToRTFaithful') and fullness ('RTToAsmRel', 'rtToAsmMor',
    'asmToRTFull').
  * Finite-limit preservation up to isomorphism in @RT(A)@: terminal object
    ('asmToRTTermIso') and binary products ('asmToRTProdIso').

See Note [Embedding assemblies into RT(A)].
-}
module Data.Realizability.Topos.Embed.Dependent (
    -- * Embedded objects and morphisms
    AsmToRTEq (..),
    AsmMorToRT (..),
    asmToRTObj,
    asmMorToRT,

    -- * Functoriality
    asmToRTId,
    asmToRTComp,

    -- * Faithfulness and fullness
    asmToRTFaithful,
    RTToAsmRel (..),
    rtToAsmMor,
    asmToRTFull,

    -- * Finite-limit preservation (terminal object and binary products)
    TermToRTRel (..),
    RTToTermRel (..),
    asmToRTTermIso,
    ProdToRTRel (..),
    RTToProdRel (..),
    asmToRTProdIso,
) where

import Data.Algebra.Combinatory.Dependent (IsCombinatoryAlgebra (..))
import Data.Algebra.Combinatory.Morphism.Dependent (CompRel (..), Exists (..))
import Data.Kind (Type)
import Data.Realizability.Assembly.Dependent (
    AsmMor (..),
    AsmMorEq (..),
    AsmPair (..),
    AsmUnit (..),
    Assembly (..),
    IsSetoid (..),
    ProdEq (..),
    ProdReal (..),
    RelTrackedBy (..),
    UnitEq (..),
    UnitReal (..),
    apply2,
    compAsmMor,
    idAsmMor,
    prodAssembly,
    unitAssembly,
 )
import Data.Realizability.Topos.Limits.Dependent (
    Arg21C (..),
    Arg32C (..),
    B2C (..),
    CompC (..),
    Fork1C (..),
    IdC (..),
    P1,
    P2,
    PairOps (..),
    RTComp (..),
    RTIso (..),
    RTMor (..),
    RTMorEq (..),
    RTPair (..),
    RTProdEq (..),
    RTSet (..),
    RTTermEq (..),
    RTUnit (..),
    SomeRel (..),
    compRT,
    idRT,
    mkArg21C,
    mkArg32C,
    mkB2C,
    mkCompC,
    mkFork1C,
    mkIdC,
    mkPairOps,
    p1Eq,
    p2Eq,
    rtMorEqFromLeft,
    rtMorEqSym,
    rtProdObj,
    rtTermObj,
    useB2,
 )
import Data.Type.Equality.Dependent (Inspect (..), Matchability, (:~:) (Refl))

{- Note [Embedding assemblies into RT(A)]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
In @Asm(A)@, morphisms and setoid axioms quantify over retained carrier
elements (@foreach (v :: x)@), whereas in @RT(A)@ carrier elements are erased
(@forall {v :: x}@) so higher-order carriers such as @RTPred a@ and @RTRel a x y@
require no runtime witness.

To bridge the two constructively, 'AsmToRTEq' and 'AsmMorToRT' store 'Inspect'
witnesses for their carrier elements. Matching an 'AsmToRTEq' witness inside an
erased @RT(A)@ function recovers retained carrier elements without any choice
axiom, making object embedding ('asmToRTObj'), morphism embedding
('asmMorToRT'), faithfulness ('asmToRTFaithful'), and fullness ('asmToRTFull')
100% constructive and total.
-}

-- ---------------------------------------------------------------------------
-- 1. Object and morphism embedding
-- ---------------------------------------------------------------------------

-- | Partial equivalence relation in @RT(A)@ induced by an assembly.
data AsmToRTEq (a :: Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (v1 :: x) (v2 :: x) (r :: a) where
    MkAsmToRTEq ::
        forall (a :: Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) {v1 :: x} {v2 :: x} {r :: a}.
        Inspect v1 ->
        Inspect v2 ->
        eqX v1 v2 ->
        relX v1 r ->
        AsmToRTEq a x eqX relX v1 v2 r

-- | Functional relation in @RT(A)@ induced by an assembly morphism.
data AsmMorToRT (a :: Type) (x :: Type) (y :: Type) (relX :: x -> a -> Type) (grF :: x -> y -> Type) (v :: x) (w :: y) (r :: a) where
    MkAsmMorToRT ::
        forall (a :: Type) (x :: Type) (y :: Type) (relX :: x -> a -> Type) (grF :: x -> y -> Type) {v :: x} {w :: y} {r :: a}.
        Inspect v ->
        Inspect w ->
        relX v r ->
        grF v w ->
        AsmMorToRT a x y relX grF v w r

-- | Embed an assembly @X@ in @Asm(A)@ as a partial setoid in @RT(A)@.
asmToRTObj ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    Assembly a eqv x eqX relX ->
    RTSet a app eqv x (AsmToRTEq a x eqX relX)
asmToRTObj k s ca asmX =
    let sx = asmSetoid asmX
     in case mkIdC k s ca of
            MkIdC ic lawI ->
                MkRTSet
                    ( \_ _ e12 (MkAsmToRTEq iv1 iv2 eq12 rx) ->
                        case iv1 of
                            Reveal v1 Refl ->
                                MkAsmToRTEq (Reveal v1 Refl) iv2 eq12 (asmSaturated asmX v1 e12 rx)
                    )
                    ic
                    ( \r (MkAsmToRTEq iv1 iv2 eq12 rx) ->
                        case (iv1, iv2) of
                            (Reveal v1 Refl, Reveal v2 Refl) ->
                                MkAsmToRTEq
                                    (Reveal v2 Refl)
                                    (Reveal v1 Refl)
                                    (setSym sx v1 v2 eq12)
                                    (asmSaturated asmX v2 (lawI r) (asmRespectsEq asmX v1 v2 eq12 rx))
                    )
                    k
                    ( \r1 r2 (MkAsmToRTEq iv1 iv2 eq12 rx1) (MkAsmToRTEq _ iv3 eq23 _) ->
                        case (iv1, iv2, iv3) of
                            (Reveal v1 Refl, Reveal v2 Refl, Reveal v3 Refl) ->
                                MkAsmToRTEq
                                    (Reveal v1 Refl)
                                    (Reveal v3 Refl)
                                    (setTrans sx v1 v2 v3 eq12 eq23)
                                    (asmSaturated asmX v1 (caK ca @r2 r1) rx1)
                    )

-- | Embed an assembly morphism @F : X -> Y@ into @RT(A)@.
asmMorToRT ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (relY :: y -> a -> Type)
        (grF :: x -> y -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    Assembly a eqv x eqX relX ->
    Assembly a eqv y eqY relY ->
    AsmMor a app x eqX relX y eqY relY grF ->
    RTMor a app eqv x (AsmToRTEq a x eqX relX) y (AsmToRTEq a y eqY relY) (AsmMorToRT a x y relX grF)
asmMorToRT k s ca asmX asmY morF =
    let sx = asmSetoid asmX
        sy = asmSetoid asmY
        rtX = asmToRTObj k s ca asmX
        rtY = asmToRTObj k s ca asmY
     in case morTracked morF of
            MkExists trF (MkRelTrackedBy hTrF) -> case mkIdC k s ca of
                MkIdC ic lawI -> case mkArg32C k ca of
                    MkArg32C a2 l2 -> case mkArg21C k ca of
                        MkArg21C b1 lb1 -> case mkB2C k s ca trF b1 of
                            MkB2C rSv lSv ->
                                MkRTMor
                                    rtX
                                    rtY
                                    ( \_ _ e12 (MkAsmMorToRT iv iw rx gr) ->
                                        case iv of
                                            Reveal v Refl ->
                                                MkAsmMorToRT (Reveal v Refl) iw (asmSaturated asmX v e12 rx) gr
                                    )
                                    ic
                                    ( \r (MkAsmMorToRT iv _ rx _) -> case iv of
                                        Reveal v Refl ->
                                            MkAsmToRTEq (Reveal v Refl) (Reveal v Refl) (setRefl sx v) (asmSaturated asmX v (lawI r) rx)
                                    )
                                    trF
                                    ( \r (MkAsmMorToRT iv iw rx gr) -> case (iv, iw) of
                                        (Reveal v Refl, Reveal w Refl) ->
                                            MkAsmToRTEq (Reveal w Refl) (Reveal w Refl) (setRefl sy w) (hTrF v w r gr rx)
                                    )
                                    a2
                                    ( \rf rx ry (MkAsmMorToRT iv1 iw1 _ gr1) (MkAsmToRTEq _ iv2 eq12 rel1) (MkAsmToRTEq _ iw2 eqW12 _) ->
                                        case (iv1, iv2, iw1, iw2) of
                                            (Reveal v1 Refl, Reveal v2 Refl, Reveal w1 Refl, Reveal w2 Refl) ->
                                                case morTotal morF v2 of
                                                    MkExists w2' gr2' ->
                                                        let eqW12' = morFunc morF v1 v2 w1 w2' eq12 gr1 gr2'
                                                            eqW2'2 = setTrans sy w2' w1 w2 (setSym sy w1 w2' eqW12') eqW12
                                                            gr2 = morClosedY morF v2 w2' w2 eqW2'2 gr2'
                                                            rel2 = asmRespectsEq asmX v1 v2 eq12 rel1
                                                         in MkAsmMorToRT
                                                                (Reveal v2 Refl)
                                                                (Reveal w2 Refl)
                                                                (asmSaturated asmX v2 (l2 rf rx ry) rel2)
                                                                gr2
                                    )
                                    rSv
                                    ( \r1 r2 (MkAsmMorToRT iv1 iw1 rx1 gr1) (MkAsmMorToRT _ iw2 _ gr2) ->
                                        case (iv1, iw1, iw2) of
                                            (Reveal v Refl, Reveal w1 Refl, Reveal w2 Refl) ->
                                                let eqW = morFunc morF v v w1 w2 (setRefl sx v) gr1 gr2
                                                    ry1 = hTrF v w1 r1 gr1 rx1
                                                 in MkAsmToRTEq
                                                        (Reveal w1 Refl)
                                                        (Reveal w2 Refl)
                                                        eqW
                                                        (asmSaturated asmY w1 (useB2 ca trF (lSv r1 r2) (lb1 r1 r2)) ry1)
                                    )
                                    ic
                                    ( \rx (MkAsmToRTEq iv _ _ relV) -> case iv of
                                        Reveal v Refl -> case morTotal morF v of
                                            MkExists w gr ->
                                                MkSomeRel
                                                    ( MkAsmMorToRT
                                                        (Reveal v Refl)
                                                        (Reveal w Refl)
                                                        (asmSaturated asmX v (lawI rx) relV)
                                                        gr
                                                    )
                                    )

-- ---------------------------------------------------------------------------
-- 2. Functoriality laws
-- ---------------------------------------------------------------------------

-- | The embedding preserves identity morphisms: @emb(id_X) = id_(emb X)@.
asmToRTId ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    Assembly a eqv x eqX relX ->
    RTMorEq a app x x (AsmMorToRT a x x relX eqX) (AsmToRTEq a x eqX relX)
asmToRTId k s ca asmX =
    let morEmb = asmMorToRT k s ca asmX asmX (idAsmMor k s ca asmX)
        morId = idRT k s ca (asmToRTObj k s ca asmX)
     in case mkIdC k s ca of
            MkIdC ic lawI ->
                rtMorEqFromLeft
                    k
                    s
                    ca
                    morEmb
                    morId
                    ic
                    ( \r (MkAsmMorToRT iv iw rx eq) -> case iv of
                        Reveal v Refl ->
                            MkAsmToRTEq (Reveal v Refl) iw eq (asmSaturated asmX v (lawI r) rx)
                    )

-- | The embedding preserves composition: @emb(G . F) = emb(G) . emb(F)@.
asmToRTComp ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (relY :: y -> a -> Type)
        (z :: Type)
        (eqZ :: z -> z -> Type)
        (relZ :: z -> a -> Type)
        (grF :: x -> y -> Type)
        (grG :: y -> z -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    Assembly a eqv x eqX relX ->
    Assembly a eqv y eqY relY ->
    Assembly a eqv z eqZ relZ ->
    AsmMor a app x eqX relX y eqY relY grF ->
    AsmMor a app y eqY relY z eqZ relZ grG ->
    RTMorEq
        a
        app
        x
        z
        (AsmMorToRT a x z relX (CompRel grF grG))
        (RTComp a app k s x y z (AsmMorToRT a x y relX grF) (AsmMorToRT a y z relY grG))
asmToRTComp k s ca asmX asmY asmZ morF morG =
    case mkPairOps k s ca of
        po@(MkPairOps ic lawI _ _ _ _ _ _ _) ->
            let lhs = asmMorToRT k s ca asmX asmZ (compAsmMor k s ca asmZ morF morG)
                rhs = compRT k s ca (asmMorToRT k s ca asmX asmY morF) (asmMorToRT k s ca asmY asmZ morG)
             in case morTracked morF of
                    MkExists trF (MkRelTrackedBy hTrF) -> case mkFork1C k s ca po ic trF of
                        MkFork1C eLR lE1 lE2 ->
                            rtMorEqFromLeft
                                k
                                s
                                ca
                                lhs
                                rhs
                                eLR
                                ( \r (MkAsmMorToRT iv iu rx (MkCompRel w grf grg)) ->
                                    case (iv, iu) of
                                        (Reveal v Refl, Reveal u Refl) ->
                                            MkRTComp
                                                ( MkAsmMorToRT
                                                    (Reveal v Refl)
                                                    (Reveal w Refl)
                                                    (asmSaturated asmX v (caTrans ca (lE1 r) (lawI r)) rx)
                                                    grf
                                                )
                                                ( MkAsmMorToRT
                                                    (Reveal w Refl)
                                                    (Reveal u Refl)
                                                    (asmSaturated asmY w (lE2 r) (hTrF v w r grf rx))
                                                    grg
                                                )
                                )

-- ---------------------------------------------------------------------------
-- 3. Faithfulness and fullness
-- ---------------------------------------------------------------------------

-- | The embedding @Asm(A) -> RT(A)@ is faithful.
asmToRTFaithful ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (relY :: y -> a -> Type)
        (grF :: x -> y -> Type)
        (grG :: x -> y -> Type).
    Assembly a eqv x eqX relX ->
    AsmMor a app x eqX relX y eqY relY grG ->
    RTMorEq a app x y (AsmMorToRT a x y relX grF) (AsmMorToRT a x y relX grG) ->
    AsmMorEq x y eqY grF grG
asmToRTFaithful asmX morG (MkRTMorEq _ hLR _ _) =
    let sx = asmSetoid asmX
     in MkAsmMorEq
            ( \v w1 w2 grf grg -> case asmInhabited asmX v of
                MkExists r rx -> case hLR r (MkAsmMorToRT (Reveal v Refl) (Reveal w1 Refl) rx grf) of
                    MkAsmMorToRT _ _ _ grg' -> morFunc morG v v w1 w2 (setRefl sx v) grg' grg
            )

-- | Assembly graph extracted from a morphism in @RT(A)@ between embedded assemblies.
data RTToAsmRel (a :: Type) (x :: Type) (y :: Type) (relH :: x -> y -> a -> Type) (v :: x) (w :: y) where
    MkRTToAsmRel ::
        forall (a :: Type) (x :: Type) (y :: Type) (relH :: x -> y -> a -> Type) (v :: x) (w :: y).
        foreach (r :: a) ->
        relH v w r ->
        RTToAsmRel a x y relH v w

-- | Extract an assembly morphism from any morphism in @RT(A)@ between embedded assemblies.
rtToAsmMor ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (relY :: y -> a -> Type)
        (relH :: x -> y -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    Assembly a eqv x eqX relX ->
    Assembly a eqv y eqY relY ->
    RTMor a app eqv x (AsmToRTEq a x eqX relX) y (AsmToRTEq a y eqY relY) relH ->
    AsmMor a app x eqX relX y eqY relY (RTToAsmRel a x y relH)
rtToAsmMor k s ca asmX asmY (MkRTMor _ _ _ _ _ rSRH hSRH rRelH hRelH _ hSvH rTotH hTotH) =
    let sx = asmSetoid asmX
        sy = asmSetoid asmY
     in case mkCompC k s ca rSRH rTotH of
            MkCompC trH lawTr ->
                MkAsmMor
                    { morTotal = \v -> case asmInhabited asmX v of
                        MkExists rx relV ->
                            case hTotH rx (MkAsmToRTEq (Reveal v Refl) (Reveal v Refl) (setRefl sx v) relV) of
                                MkSomeRel rh -> case caApply ca rTotH rx of
                                    Reveal rth Refl -> case hSRH rth rh of
                                        MkAsmToRTEq (Reveal w Refl) _ _ _ ->
                                            MkExists w (MkRTToAsmRel rth rh)
                    , morFunc = \v1 v2 w1 _ eq12 gr1 gr2 -> case (gr1, gr2) of
                        (MkRTToAsmRel r1 rh1, MkRTToAsmRel r2 rh2) ->
                            case asmInhabited asmX v1 of
                                MkExists rx rel1 -> case asmInhabited asmY w1 of
                                    MkExists ry relW1 ->
                                        let rh1' =
                                                hRelH
                                                    r1
                                                    rx
                                                    ry
                                                    rh1
                                                    (MkAsmToRTEq (Reveal v1 Refl) (Reveal v2 Refl) eq12 rel1)
                                                    (MkAsmToRTEq (Reveal w1 Refl) (Reveal w1 Refl) (setRefl sy w1) relW1)
                                         in case apply2 ca rRelH r1 rx of
                                                Reveal r1x Refl -> case caApply ca r1x ry of
                                                    Reveal r1' Refl -> case hSvH r1' r2 rh1' rh2 of
                                                        MkAsmToRTEq _ _ eqW _ -> eqW
                    , morClosedY = \v w1 w2 eqW gr1 -> case gr1 of
                        MkRTToAsmRel r1 rh1 ->
                            case asmInhabited asmX v of
                                MkExists rx relV -> case asmInhabited asmY w1 of
                                    MkExists ry relW1 ->
                                        case apply2 ca rRelH r1 rx of
                                            Reveal r1x Refl -> case caApply ca r1x ry of
                                                Reveal r1' Refl ->
                                                    MkRTToAsmRel
                                                        r1'
                                                        ( hRelH
                                                            r1
                                                            rx
                                                            ry
                                                            rh1
                                                            (MkAsmToRTEq (Reveal v Refl) (Reveal v Refl) (setRefl sx v) relV)
                                                            (MkAsmToRTEq (Reveal w1 Refl) (Reveal w2 Refl) eqW relW1)
                                                        )
                    , morTracked =
                        MkExists
                            trH
                            ( MkRelTrackedBy
                                ( \v w r gr0 rx -> case gr0 of
                                    MkRTToAsmRel r0 rh0 ->
                                        case caApply ca rTotH r of
                                            Reveal rtr Refl ->
                                                case hTotH r (MkAsmToRTEq (Reveal v Refl) (Reveal v Refl) (setRefl sx v) rx) of
                                                    MkSomeRel rh' -> case hSRH rtr rh' of
                                                        MkAsmToRTEq (Reveal w' Refl) _ _ ry' ->
                                                            case hSvH rtr r0 rh' rh0 of
                                                                MkAsmToRTEq _ _ eqW' _ ->
                                                                    asmSaturated
                                                                        asmY
                                                                        w
                                                                        (lawTr r)
                                                                        (asmRespectsEq asmY w' w eqW' ry')
                                )
                            )
                    }

-- | Fullness of @Asm(A) -> RT(A)@: every morphism between embedded assemblies is in the essential image.
asmToRTFull ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (relY :: y -> a -> Type)
        (relH :: x -> y -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    Assembly a eqv x eqX relX ->
    Assembly a eqv y eqY relY ->
    RTMor a app eqv x (AsmToRTEq a x eqX relX) y (AsmToRTEq a y eqY relY) relH ->
    RTMorEq a app x y (AsmMorToRT a x y relX (RTToAsmRel a x y relH)) relH
asmToRTFull k s ca asmX asmY morH@(MkRTMor _ _ _ rSLH hSLH _ hSRH _ _ _ _ _ _) =
    let embBack = asmMorToRT k s ca asmX asmY (rtToAsmMor k s ca asmX asmY morH)
     in rtMorEqSym
            ( rtMorEqFromLeft
                k
                s
                ca
                morH
                embBack
                rSLH
                ( \r rh -> case (hSLH r rh, hSRH r rh) of
                    (MkAsmToRTEq iv _ _ rx, MkAsmToRTEq iw _ _ _) ->
                        MkAsmMorToRT iv iw rx (MkRTToAsmRel r rh)
                )
            )

-- ---------------------------------------------------------------------------
-- 4. Finite-limit preservation: terminal object and binary products
-- ---------------------------------------------------------------------------

-- | Forward isomorphism relation @emb(1) -> 1_RT@.
data TermToRTRel (a :: Type) (v :: AsmUnit) (u :: RTUnit) (r :: a) where
    MkTermToRTRel :: forall (a :: Type) {u :: RTUnit} {r :: a}. TermToRTRel a MkAsmUnit u r

-- | Inverse isomorphism relation @1_RT -> emb(1)@.
data RTToTermRel (a :: Type) (u :: RTUnit) (v :: AsmUnit) (r :: a) where
    MkRTToTermRel :: forall (a :: Type) {u :: RTUnit} {r :: a}. RTToTermRel a u MkAsmUnit r

-- | The embedding preserves the terminal object up to isomorphism in @RT(A)@.
asmToRTTermIso ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTIso
        a
        app
        eqv
        k
        s
        AsmUnit
        (AsmToRTEq a AsmUnit UnitEq (UnitReal a))
        RTUnit
        (RTTermEq a)
        (TermToRTRel a)
        (RTToTermRel a)
asmToRTTermIso k s ca =
    let emb1 = asmToRTObj k s ca (unitAssembly k)
        rt1 = rtTermObj k s ca
     in case mkIdC k s ca of
            MkIdC ic _ -> case mkArg32C k ca of
                MkArg32C a2 _ ->
                    let fwd :: RTMor a app eqv AsmUnit (AsmToRTEq a AsmUnit UnitEq (UnitReal a)) RTUnit (RTTermEq a) (TermToRTRel a)
                        fwd =
                            MkRTMor
                                emb1
                                rt1
                                (\_ _ _ MkTermToRTRel -> MkTermToRTRel)
                                ic
                                (\_ MkTermToRTRel -> MkAsmToRTEq (Reveal MkAsmUnit Refl) (Reveal MkAsmUnit Refl) MkUnitEq MkUnitReal)
                                ic
                                (\_ MkTermToRTRel -> MkRTTermEq)
                                a2
                                (\_ _ _ MkTermToRTRel (MkAsmToRTEq _ (Reveal MkAsmUnit Refl) _ _) _ -> MkTermToRTRel)
                                k
                                (\_ _ _ _ -> MkRTTermEq)
                                ic
                                (\_ (MkAsmToRTEq (Reveal MkAsmUnit Refl) _ _ _) -> MkSomeRel MkTermToRTRel)
                        bwd :: RTMor a app eqv RTUnit (RTTermEq a) AsmUnit (AsmToRTEq a AsmUnit UnitEq (UnitReal a)) (RTToTermRel a)
                        bwd =
                            MkRTMor
                                rt1
                                emb1
                                (\_ _ _ MkRTToTermRel -> MkRTToTermRel)
                                ic
                                (\_ MkRTToTermRel -> MkRTTermEq)
                                ic
                                (\_ MkRTToTermRel -> MkAsmToRTEq (Reveal MkAsmUnit Refl) (Reveal MkAsmUnit Refl) MkUnitEq MkUnitReal)
                                a2
                                (\_ _ _ MkRTToTermRel _ (MkAsmToRTEq _ (Reveal MkAsmUnit Refl) _ _) -> MkRTToTermRel)
                                k
                                (\_ _ MkRTToTermRel MkRTToTermRel -> MkAsmToRTEq (Reveal MkAsmUnit Refl) (Reveal MkAsmUnit Refl) MkUnitEq MkUnitReal)
                                ic
                                (\_ MkRTTermEq -> MkSomeRel MkRTToTermRel)
                     in MkRTIso
                            fwd
                            bwd
                            ( rtMorEqFromLeft
                                k
                                s
                                ca
                                (compRT k s ca fwd bwd)
                                (idRT k s ca emb1)
                                ic
                                (\_ (MkRTComp MkTermToRTRel MkRTToTermRel) -> MkAsmToRTEq (Reveal MkAsmUnit Refl) (Reveal MkAsmUnit Refl) MkUnitEq MkUnitReal)
                            )
                            ( rtMorEqFromLeft
                                k
                                s
                                ca
                                (compRT k s ca bwd fwd)
                                (idRT k s ca rt1)
                                ic
                                (\_ _ -> MkRTTermEq)
                            )

-- | Forward isomorphism relation @emb(X x Y) -> emb(X) x emb(Y)@.
type ProdToRTRel ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    a ->
    a ->
    forall (x :: Type) ->
    (x -> x -> Type) ->
    (x -> a -> Type) ->
    forall (y :: Type) ->
    (y -> y -> Type) ->
    (y -> a -> Type) ->
    AsmPair x y ->
    RTPair x y ->
    a ->
    Type
data ProdToRTRel a app k s x eqX relX y eqY relY p q r where
    MkProdToRTRel ::
        forall
            (a :: Type)
            {m :: Matchability}
            (app :: a %m -> a %m -> a)
            (k :: a)
            (s :: a)
            (x :: Type)
            (eqX :: x -> x -> Type)
            (relX :: x -> a -> Type)
            (y :: Type)
            (eqY :: y -> y -> Type)
            (relY :: y -> a -> Type)
            {x1 :: x}
            {y1 :: y}
            {x2 :: x}
            {y2 :: y}
            {r :: a}.
        Inspect x1 ->
        Inspect y1 ->
        Inspect x2 ->
        Inspect y2 ->
        eqX x1 x2 ->
        eqY y1 y2 ->
        relX x1 (P1 app k r) ->
        relY y1 (P2 app k s r) ->
        ProdToRTRel a app k s x eqX relX y eqY relY (MkAsmPair x1 y1) (MkRTPair x2 y2) r

-- | Inverse isomorphism relation @emb(X) x emb(Y) -> emb(X x Y)@.
type RTToProdRel ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    a ->
    a ->
    forall (x :: Type) ->
    (x -> x -> Type) ->
    (x -> a -> Type) ->
    forall (y :: Type) ->
    (y -> y -> Type) ->
    (y -> a -> Type) ->
    RTPair x y ->
    AsmPair x y ->
    a ->
    Type
data RTToProdRel a app k s x eqX relX y eqY relY p q r where
    MkRTToProdRel ::
        forall
            (a :: Type)
            {m :: Matchability}
            (app :: a %m -> a %m -> a)
            (k :: a)
            (s :: a)
            (x :: Type)
            (eqX :: x -> x -> Type)
            (relX :: x -> a -> Type)
            (y :: Type)
            (eqY :: y -> y -> Type)
            (relY :: y -> a -> Type)
            {x1 :: x}
            {y1 :: y}
            {x2 :: x}
            {y2 :: y}
            {r :: a}.
        Inspect x1 ->
        Inspect y1 ->
        Inspect x2 ->
        Inspect y2 ->
        eqX x1 x2 ->
        eqY y1 y2 ->
        relX x1 (P1 app k r) ->
        relY y1 (P2 app k s r) ->
        RTToProdRel a app k s x eqX relX y eqY relY (MkRTPair x1 y1) (MkAsmPair x2 y2) r

-- | The embedding preserves binary products up to isomorphism in @RT(A)@.
asmToRTProdIso ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (relY :: y -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    Assembly a eqv x eqX relX ->
    Assembly a eqv y eqY relY ->
    RTIso
        a
        app
        eqv
        k
        s
        (AsmPair x y)
        (AsmToRTEq a (AsmPair x y) (ProdEq eqX eqY) (ProdReal a app k s x relX y relY))
        (RTPair x y)
        (RTProdEq a app k s x y (AsmToRTEq a x eqX relX) (AsmToRTEq a y eqY relY))
        (ProdToRTRel a app k s x eqX relX y eqY relY)
        (RTToProdRel a app k s x eqX relX y eqY relY)
asmToRTProdIso k s ca asmX asmY =
    let sx = asmSetoid asmX
        sy = asmSetoid asmY
        embProd = asmToRTObj k s ca (prodAssembly k s ca asmX asmY)
        rtProd = rtProdObj k s ca (asmToRTObj k s ca asmX) (asmToRTObj k s ca asmY)
     in case mkPairOps k s ca of
            MkPairOps ic lawI pFst lFst _ _ _ _ _ -> case mkArg32C k ca of
                MkArg32C a2 l2 -> case mkArg21C k ca of
                    MkArg21C b1 lb1 ->
                        let fwd ::
                                RTMor
                                    a
                                    app
                                    eqv
                                    (AsmPair x y)
                                    (AsmToRTEq a (AsmPair x y) (ProdEq eqX eqY) (ProdReal a app k s x relX y relY))
                                    (RTPair x y)
                                    (RTProdEq a app k s x y (AsmToRTEq a x eqX relX) (AsmToRTEq a y eqY relY))
                                    (ProdToRTRel a app k s x eqX relX y eqY relY)
                            fwd =
                                MkRTMor
                                    embProd
                                    rtProd
                                    ( \r1 r2 e12 (MkProdToRTRel ix1 iy1 ix2 iy2 ex ey rx ry) ->
                                        case (ix1, iy1) of
                                            (Reveal v1 Refl, Reveal w1 Refl) ->
                                                MkProdToRTRel
                                                    (Reveal v1 Refl)
                                                    (Reveal w1 Refl)
                                                    ix2
                                                    iy2
                                                    ex
                                                    ey
                                                    (asmSaturated asmX v1 (p1Eq k ca r1 r2 e12) rx)
                                                    (asmSaturated asmY w1 (p2Eq k s ca r1 r2 e12) ry)
                                    )
                                    ic
                                    ( \r (MkProdToRTRel ix1 iy1 _ _ _ _ rx ry) ->
                                        case (ix1, iy1) of
                                            (Reveal v1 Refl, Reveal w1 Refl) -> case caApply ca ic r of
                                                Reveal cr Refl ->
                                                    MkAsmToRTEq
                                                        (Reveal (MkAsmPair v1 w1) Refl)
                                                        (Reveal (MkAsmPair v1 w1) Refl)
                                                        (MkProdEq (setRefl sx v1) (setRefl sy w1))
                                                        ( MkProdReal
                                                            (asmSaturated asmX v1 (p1Eq k ca cr r (lawI r)) rx)
                                                            (asmSaturated asmY w1 (p2Eq k s ca cr r (lawI r)) ry)
                                                        )
                                    )
                                    ic
                                    ( \r (MkProdToRTRel ix1 iy1 ix2 iy2 ex ey rx ry) ->
                                        case (ix1, iy1, ix2, iy2) of
                                            (Reveal v1 Refl, Reveal w1 Refl, Reveal v2 Refl, Reveal w2 Refl) -> case caApply ca ic r of
                                                Reveal cr Refl ->
                                                    MkRTProdEq
                                                        ( MkAsmToRTEq
                                                            (Reveal v2 Refl)
                                                            (Reveal v2 Refl)
                                                            (setRefl sx v2)
                                                            (asmSaturated asmX v2 (p1Eq k ca cr r (lawI r)) (asmRespectsEq asmX v1 v2 ex rx))
                                                        )
                                                        ( MkAsmToRTEq
                                                            (Reveal w2 Refl)
                                                            (Reveal w2 Refl)
                                                            (setRefl sy w2)
                                                            (asmSaturated asmY w2 (p2Eq k s ca cr r (lawI r)) (asmRespectsEq asmY w1 w2 ey ry))
                                                        )
                                    )
                                    a2
                                    ( \rf rx ry (MkProdToRTRel ix1 iy1 ix2 iy2 ex0 ey0 _ _) (MkAsmToRTEq _ ip2 (MkProdEq ex12 ey12) (MkProdReal relX1 relY1)) (MkRTProdEq (MkAsmToRTEq _ ix3 ex23 _) (MkAsmToRTEq _ iy3 ey23 _)) ->
                                        case (ix1, iy1, ix2, iy2, ip2, ix3, iy3) of
                                            (Reveal v1 Refl, Reveal w1 Refl, Reveal v2 Refl, Reveal w2 Refl, Reveal (MkAsmPair v1' w1') Refl, Reveal v3 Refl, Reveal w3 Refl) ->
                                                case apply2 ca a2 rf rx of
                                                    Reveal a12 Refl -> case caApply ca a12 ry of
                                                        Reveal cr Refl ->
                                                            let ex' = setTrans sx v1' v1 v3 (setSym sx v1 v1' ex12) (setTrans sx v1 v2 v3 ex0 ex23)
                                                                ey' = setTrans sy w1' w1 w3 (setSym sy w1 w1' ey12) (setTrans sy w1 w2 w3 ey0 ey23)
                                                                eAll = l2 rf rx ry
                                                             in MkProdToRTRel
                                                                    (Reveal v1' Refl)
                                                                    (Reveal w1' Refl)
                                                                    (Reveal v3 Refl)
                                                                    (Reveal w3 Refl)
                                                                    ex'
                                                                    ey'
                                                                    (asmSaturated asmX v1' (p1Eq k ca cr rx eAll) (asmRespectsEq asmX v1 v1' ex12 relX1))
                                                                    (asmSaturated asmY w1' (p2Eq k s ca cr rx eAll) (asmRespectsEq asmY w1 w1' ey12 relY1))
                                    )
                                    b1
                                    ( \r1 r2 (MkProdToRTRel ix1 iy1 ix2 iy2 ex1 ey1 rx1 ry1) (MkProdToRTRel _ _ ix3 iy3 ex2 ey2 _ _) ->
                                        case (ix1, iy1, ix2, iy2, ix3, iy3) of
                                            (Reveal v1 Refl, Reveal w1 Refl, Reveal v2 Refl, Reveal w2 Refl, Reveal v3 Refl, Reveal w3 Refl) ->
                                                case apply2 ca b1 r1 r2 of
                                                    Reveal cr Refl ->
                                                        let eAll = lb1 r1 r2
                                                         in MkRTProdEq
                                                                ( MkAsmToRTEq
                                                                    (Reveal v2 Refl)
                                                                    (Reveal v3 Refl)
                                                                    (setTrans sx v2 v1 v3 (setSym sx v1 v2 ex1) ex2)
                                                                    (asmSaturated asmX v2 (p1Eq k ca cr r1 eAll) (asmRespectsEq asmX v1 v2 ex1 rx1))
                                                                )
                                                                ( MkAsmToRTEq
                                                                    (Reveal w2 Refl)
                                                                    (Reveal w3 Refl)
                                                                    (setTrans sy w2 w1 w3 (setSym sy w1 w2 ey1) ey2)
                                                                    (asmSaturated asmY w2 (p2Eq k s ca cr r1 eAll) (asmRespectsEq asmY w1 w2 ey1 ry1))
                                                                )
                                    )
                                    ic
                                    ( \r (MkAsmToRTEq ip1 _ _ (MkProdReal rx ry)) -> case ip1 of
                                        Reveal (MkAsmPair v1 w1) Refl -> case caApply ca ic r of
                                            Reveal cr Refl ->
                                                MkSomeRel
                                                    ( MkProdToRTRel
                                                        (Reveal v1 Refl)
                                                        (Reveal w1 Refl)
                                                        (Reveal v1 Refl)
                                                        (Reveal w1 Refl)
                                                        (setRefl sx v1)
                                                        (setRefl sy w1)
                                                        (asmSaturated asmX v1 (p1Eq k ca cr r (lawI r)) rx)
                                                        (asmSaturated asmY w1 (p2Eq k s ca cr r (lawI r)) ry)
                                                    )
                                    )
                            bwd ::
                                RTMor
                                    a
                                    app
                                    eqv
                                    (RTPair x y)
                                    (RTProdEq a app k s x y (AsmToRTEq a x eqX relX) (AsmToRTEq a y eqY relY))
                                    (AsmPair x y)
                                    (AsmToRTEq a (AsmPair x y) (ProdEq eqX eqY) (ProdReal a app k s x relX y relY))
                                    (RTToProdRel a app k s x eqX relX y eqY relY)
                            bwd =
                                MkRTMor
                                    rtProd
                                    embProd
                                    ( \r1 r2 e12 (MkRTToProdRel ix1 iy1 ix2 iy2 ex ey rx ry) ->
                                        case (ix1, iy1) of
                                            (Reveal v1 Refl, Reveal w1 Refl) ->
                                                MkRTToProdRel
                                                    (Reveal v1 Refl)
                                                    (Reveal w1 Refl)
                                                    ix2
                                                    iy2
                                                    ex
                                                    ey
                                                    (asmSaturated asmX v1 (p1Eq k ca r1 r2 e12) rx)
                                                    (asmSaturated asmY w1 (p2Eq k s ca r1 r2 e12) ry)
                                    )
                                    ic
                                    ( \r (MkRTToProdRel ix1 iy1 _ _ _ _ rx ry) ->
                                        case (ix1, iy1) of
                                            (Reveal v1 Refl, Reveal w1 Refl) -> case caApply ca ic r of
                                                Reveal cr Refl ->
                                                    MkRTProdEq
                                                        (MkAsmToRTEq (Reveal v1 Refl) (Reveal v1 Refl) (setRefl sx v1) (asmSaturated asmX v1 (p1Eq k ca cr r (lawI r)) rx))
                                                        (MkAsmToRTEq (Reveal w1 Refl) (Reveal w1 Refl) (setRefl sy w1) (asmSaturated asmY w1 (p2Eq k s ca cr r (lawI r)) ry))
                                    )
                                    ic
                                    ( \r (MkRTToProdRel ix1 iy1 ix2 iy2 ex ey rx ry) ->
                                        case (ix1, iy1, ix2, iy2) of
                                            (Reveal v1 Refl, Reveal w1 Refl, Reveal v2 Refl, Reveal w2 Refl) -> case caApply ca ic r of
                                                Reveal cr Refl ->
                                                    MkAsmToRTEq
                                                        (Reveal (MkAsmPair v2 w2) Refl)
                                                        (Reveal (MkAsmPair v2 w2) Refl)
                                                        (MkProdEq (setRefl sx v2) (setRefl sy w2))
                                                        ( MkProdReal
                                                            (asmSaturated asmX v2 (p1Eq k ca cr r (lawI r)) (asmRespectsEq asmX v1 v2 ex rx))
                                                            (asmSaturated asmY w2 (p2Eq k s ca cr r (lawI r)) (asmRespectsEq asmY w1 w2 ey ry))
                                                        )
                                    )
                                    a2
                                    ( \rf rx ry (MkRTToProdRel ix1 iy1 ix2 iy2 ex0 ey0 _ _) (MkRTProdEq (MkAsmToRTEq _ ix1' ex12 relX1) (MkAsmToRTEq _ iy1' ey12 relY1)) (MkAsmToRTEq _ ip3 (MkProdEq ex23 ey23) _) ->
                                        case (ix1, iy1, ix2, iy2, ix1', iy1', ip3) of
                                            (Reveal v1 Refl, Reveal w1 Refl, Reveal v2 Refl, Reveal w2 Refl, Reveal v1' Refl, Reveal w1' Refl, Reveal (MkAsmPair v3 w3) Refl) ->
                                                case apply2 ca a2 rf rx of
                                                    Reveal a12 Refl -> case caApply ca a12 ry of
                                                        Reveal cr Refl ->
                                                            let ex' = setTrans sx v1' v1 v3 (setSym sx v1 v1' ex12) (setTrans sx v1 v2 v3 ex0 ex23)
                                                                ey' = setTrans sy w1' w1 w3 (setSym sy w1 w1' ey12) (setTrans sy w1 w2 w3 ey0 ey23)
                                                                eAll = l2 rf rx ry
                                                             in MkRTToProdRel
                                                                    (Reveal v1' Refl)
                                                                    (Reveal w1' Refl)
                                                                    (Reveal v3 Refl)
                                                                    (Reveal w3 Refl)
                                                                    ex'
                                                                    ey'
                                                                    (asmSaturated asmX v1' (p1Eq k ca cr rx eAll) (asmRespectsEq asmX v1 v1' ex12 relX1))
                                                                    (asmSaturated asmY w1' (p2Eq k s ca cr rx eAll) (asmRespectsEq asmY w1 w1' ey12 relY1))
                                    )
                                    b1
                                    ( \r1 r2 (MkRTToProdRel ix1 iy1 ix2 iy2 ex1 ey1 rx1 ry1) (MkRTToProdRel _ _ ix3 iy3 ex2 ey2 _ _) ->
                                        case (ix1, iy1, ix2, iy2, ix3, iy3) of
                                            (Reveal v1 Refl, Reveal w1 Refl, Reveal v2 Refl, Reveal w2 Refl, Reveal v3 Refl, Reveal w3 Refl) ->
                                                case apply2 ca b1 r1 r2 of
                                                    Reveal cr Refl ->
                                                        let eAll = lb1 r1 r2
                                                         in MkAsmToRTEq
                                                                (Reveal (MkAsmPair v2 w2) Refl)
                                                                (Reveal (MkAsmPair v3 w3) Refl)
                                                                (MkProdEq (setTrans sx v2 v1 v3 (setSym sx v1 v2 ex1) ex2) (setTrans sy w2 w1 w3 (setSym sy w1 w2 ey1) ey2))
                                                                ( MkProdReal
                                                                    (asmSaturated asmX v2 (p1Eq k ca cr r1 eAll) (asmRespectsEq asmX v1 v2 ex1 rx1))
                                                                    (asmSaturated asmY w2 (p2Eq k s ca cr r1 eAll) (asmRespectsEq asmY w1 w2 ey1 ry1))
                                                                )
                                    )
                                    ic
                                    ( \r (MkRTProdEq (MkAsmToRTEq ix1 _ _ rx) (MkAsmToRTEq iy1 _ _ ry)) ->
                                        case (ix1, iy1) of
                                            (Reveal v1 Refl, Reveal w1 Refl) -> case caApply ca ic r of
                                                Reveal cr Refl ->
                                                    MkSomeRel
                                                        ( MkRTToProdRel
                                                            (Reveal v1 Refl)
                                                            (Reveal w1 Refl)
                                                            (Reveal v1 Refl)
                                                            (Reveal w1 Refl)
                                                            (setRefl sx v1)
                                                            (setRefl sy w1)
                                                            (asmSaturated asmX v1 (p1Eq k ca cr r (lawI r)) rx)
                                                            (asmSaturated asmY w1 (p2Eq k s ca cr r (lawI r)) ry)
                                                        )
                                    )
                         in MkRTIso
                                fwd
                                bwd
                                ( rtMorEqFromLeft
                                    k
                                    s
                                    ca
                                    (compRT k s ca fwd bwd)
                                    (idRT k s ca embProd)
                                    pFst
                                    ( \r (MkRTComp (MkProdToRTRel ix1 iy1 ix2 iy2 ex1 ey1 rx1 ry1) (MkRTToProdRel _ _ ix3 iy3 ex2 ey2 _ _)) ->
                                        case (ix1, iy1, ix2, iy2, ix3, iy3) of
                                            (Reveal v1 Refl, Reveal w1 Refl, Reveal v2 Refl, Reveal w2 Refl, Reveal v3 Refl, Reveal w3 Refl) ->
                                                case caApply ca r k of
                                                    Reveal r1 Refl -> case caApply ca pFst r of
                                                        Reveal cr Refl ->
                                                            MkAsmToRTEq
                                                                (Reveal (MkAsmPair v1 w1) Refl)
                                                                (Reveal (MkAsmPair v3 w3) Refl)
                                                                (MkProdEq (setTrans sx v1 v2 v3 ex1 ex2) (setTrans sy w1 w2 w3 ey1 ey2))
                                                                ( MkProdReal
                                                                    (asmSaturated asmX v1 (p1Eq k ca cr r1 (lFst r)) rx1)
                                                                    (asmSaturated asmY w1 (p2Eq k s ca cr r1 (lFst r)) ry1)
                                                                )
                                    )
                                )
                                ( rtMorEqFromLeft
                                    k
                                    s
                                    ca
                                    (compRT k s ca bwd fwd)
                                    (idRT k s ca rtProd)
                                    pFst
                                    ( \r (MkRTComp (MkRTToProdRel ix1 iy1 ix2 iy2 ex1 ey1 rx1 ry1) (MkProdToRTRel _ _ ix3 iy3 ex2 ey2 _ _)) ->
                                        case (ix1, iy1, ix2, iy2, ix3, iy3) of
                                            (Reveal v1 Refl, Reveal w1 Refl, Reveal v2 Refl, Reveal w2 Refl, Reveal v3 Refl, Reveal w3 Refl) ->
                                                case caApply ca r k of
                                                    Reveal r1 Refl -> case caApply ca pFst r of
                                                        Reveal cr Refl ->
                                                            MkRTProdEq
                                                                ( MkAsmToRTEq
                                                                    (Reveal v1 Refl)
                                                                    (Reveal v3 Refl)
                                                                    (setTrans sx v1 v2 v3 ex1 ex2)
                                                                    (asmSaturated asmX v1 (p1Eq k ca cr r1 (lFst r)) rx1)
                                                                )
                                                                ( MkAsmToRTEq
                                                                    (Reveal w1 Refl)
                                                                    (Reveal w3 Refl)
                                                                    (setTrans sy w1 w2 w3 ey1 ey2)
                                                                    (asmSaturated asmY w1 (p2Eq k s ca cr r1 (lFst r)) ry1)
                                                                )
                                    )
                                )

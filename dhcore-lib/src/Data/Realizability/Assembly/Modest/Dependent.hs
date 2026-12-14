{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Modest sets, partial equivalence relations (PERs), the object-level
equivalence @Mod(A) ≃ PER(A)@, and impredicative PER intersections for
System F over any total combinatory algebra ('IsCombinatoryAlgebra').

See Note [Modest sets, partial equivalence relations, and System F] and
Note [Upstreaming to dependent-math] in "Data.Algebra.Combinatory.Dependent".
-}
module Data.Realizability.Assembly.Modest.Dependent (
    -- * Modest sets
    IsModest (..),
    selfIsModest,
    unitIsModest,
    prodIsModest,
    eqIsModest,
    pbIsModest,

    -- * Partial equivalence relations
    IsPER (..),
    perSatR,
    perReflL,
    perReflR,

    -- * PERs as modest assemblies
    InPERDom (..),
    PERDom,
    PERDomEq (..),
    PERDomReal (..),
    perDomAssembly,
    perDomIsModest,

    -- * Modest assemblies as PERs and round-trip isomorphisms
    ModestPER (..),
    modestToIsPER,
    perRoundTripTo,
    perRoundTripFrom,
    ModToPerGr (..),
    PerToModGr (..),
    modToPerMor,
    perToModMor,
    modPerRoundTrip1,
    modPerRoundTrip2,

    -- * PER morphisms
    PERMap (..),
    PERAppRel (..),
    LiftPERRel (..),
    PERMapGr,
    perMapToAsmMor,

    -- * PER constructors and impredicative System F intersection
    UnitPER (..),
    unitIsPER,
    ProdPER (..),
    prodIsPER,
    ArrowPER (..),
    arrowIsPER,
    IntersectPER (..),
    intersectIsPER,
    PolyIdBody,
    polyIdPER,
    ChurchBoolBody,
    churchTruePER,
    churchFalsePER,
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
    EqEq (..),
    EqObj,
    EqReal (..),
    IsSetoid (..),
    PbEq (..),
    PbObj,
    PbReal (..),
    ProdEq (..),
    ProdReal (..),
    RelTrackedBy (..),
    UnitEq (..),
    UnitReal (..),
    iComb,
    iCombLaw,
 )
import Data.Type.Equality.Dependent (Inspect (..), Matchability, U, (:~:) (Refl))

{- Note [Modest sets, partial equivalence relations, and System F]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
An assembly @(X, eqX, rel)@ is modest ('IsModest') when every realizer
realizes at most one element up to the setoid equivalence @eqX@:
if @rel v1 r@ and @rel v2 r@, then @eqX v1 v2@.

Modest sets are closed under all finite limits in @Asm(A)@ ('unitIsModest',
'prodIsModest', 'eqIsModest', 'pbIsModest'), and the underlying combinatory
algebra is itself a modest set ('selfIsModest').

Modest sets correspond to partial equivalence relations ('IsPER') on the
combinatory algebra @A@ that are saturated under @eqv@:

  * Given a PER @R@, its domain @PERDom R@ carries the pairs @(r, R r r)@,
    equated by @R r1 r2@ and realized by @r'@ when @R r r'@. This defines a
    modest assembly ('perDomAssembly', 'perDomIsModest').
  * Given a modest assembly @X@, its associated PER 'ModestPER' relates @r1@
    and @r2@ when some @v@ in @X@ is realized by both @r1@ and @r2@
    ('modestToIsPER').
  * Both round trips are verified: @ModestPER (PERDom R)@ is logically
    equivalent to @R@ ('perRoundTripTo', 'perRoundTripFrom'), and every
    modest assembly @X@ is isomorphic in @Asm(A)@ to @PERDom (ModestPER X)@
    via 'modToPerMor' and 'perToModMor', both tracked by @I = S K K@
    ('modPerRoundTrip1', 'modPerRoundTrip2').

'IntersectPER' interprets impredicative System F universal quantification
@forall alpha. F(alpha)@ as the intersection over all saturated PERs
@p :: a -> a -> Type@ together with @IsPER a eqv p@. Because @p@ appears
only in the target of the arrow inside 'MkIntersectPER' and the constructor
carries no negative recursive occurrence of 'IntersectPER', the positivity
checker accepts 'IntersectPER' as strictly positive and every binding in
this module is total. 'polyIdPER', 'churchTruePER', and 'churchFalsePER'
realize the polymorphic identity and the two Church booleans.
-}

-- ---------------------------------------------------------------------------
-- Modest sets
-- ---------------------------------------------------------------------------

{- | An assembly is modest when each realizer realizes at most one element
up to the setoid equivalence @eqX@.
See Note [Modest sets, partial equivalence relations, and System F].
-}
type IsModest ::
    forall (a :: Type) (x :: Type) ->
    (x -> x -> Type) ->
    (x -> a -> Type) ->
    Type
data IsModest a x eqX rel where
    MkIsModest ::
        forall (a :: Type) (x :: Type) (eqX :: x -> x -> Type) (rel :: x -> a -> Type).
        (foreach (v1 :: x) (v2 :: x) (r :: a) -> rel v1 r -> rel v2 r -> eqX v1 v2) ->
        IsModest a x eqX rel

-- | The self-realized combinatory algebra @A@ is modest.
selfIsModest ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (k :: a) (s :: a) (eqv :: a -> a -> Type).
    IsCombinatoryAlgebra a app k s eqv ->
    IsModest a a eqv eqv
selfIsModest ca = MkIsModest (\_ v2 _ p1 p2 -> caTrans ca p1 (caSym ca v2 p2))

-- | The terminal assembly @1@ is modest.
unitIsModest :: forall (a :: Type). IsModest a AsmUnit UnitEq (UnitReal a)
unitIsModest = MkIsModest (\_ _ _ _ _ -> MkUnitEq)

-- | Binary products preserve modesty.
prodIsModest ::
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
    IsModest a x eqX relX ->
    IsModest a y eqY relY ->
    IsModest a (AsmPair x y) (ProdEq eqX eqY) (ProdReal a app k s x relX y relY)
prodIsModest k s ca (MkIsModest modX) (MkIsModest modY) =
    MkIsModest
        ( \p1 p2 r pr1 pr2 -> case p1 of
            MkAsmPair x1 y1 -> case p2 of
                MkAsmPair x2 y2 -> case pr1 of
                    MkProdReal rx1 ry1 -> case pr2 of
                        MkProdReal rx2 ry2 -> case caApply ca r k of
                            Reveal rk Refl -> case iComb k s ca of
                                Reveal i Refl -> case caApply ca k i of
                                    Reveal ki Refl -> case caApply ca r ki of
                                        Reveal rki Refl ->
                                            MkProdEq (modX x1 x2 rk rx1 rx2) (modY y1 y2 rki ry1 ry2)
        )

-- | Equalizers preserve modesty.
eqIsModest ::
    forall
        (a :: Type)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (grF :: x -> y -> Type)
        (grG :: x -> y -> Type).
    IsModest a x eqX relX ->
    IsModest a (EqObj x y eqY grF grG) (EqEq x y eqX eqY grF grG) (EqReal a x y relX eqY grF grG)
eqIsModest (MkIsModest modX) =
    MkIsModest
        ( \e1 e2 r er1 er2 -> case e1 of
            MkExists v1 _ -> case e2 of
                MkExists v2 _ -> case er1 of
                    MkEqReal rx1 -> case er2 of
                        MkEqReal rx2 -> MkEqEq (modX v1 v2 r rx1 rx2)
        )

-- | Pullbacks preserve modesty.
pbIsModest ::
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
        (grF :: x -> z -> Type)
        (grG :: y -> z -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    IsModest a x eqX relX ->
    IsModest a y eqY relY ->
    IsModest a (PbObj x y z eqZ grF grG) (PbEq x y z eqX eqY eqZ grF grG) (PbReal a app k s x y z relX relY eqZ grF grG)
pbIsModest k s ca modX modY =
    case prodIsModest k s ca modX modY of
        MkIsModest modP ->
            MkIsModest
                ( \pb1 pb2 r pr1 pr2 -> case pb1 of
                    MkExists p1 _ -> case pb2 of
                        MkExists p2 _ -> case pr1 of
                            MkPbReal r1 -> case pr2 of
                                MkPbReal r2 -> MkPbEq (modP p1 p2 r r1 r2)
                )

-- ---------------------------------------------------------------------------
-- Partial equivalence relations
-- ---------------------------------------------------------------------------

{- | A partial equivalence relation (PER) on @a@, saturated under @eqv@.
See Note [Modest sets, partial equivalence relations, and System F].
-}
type IsPER :: forall (a :: Type) -> (a -> a -> Type) -> (a -> a -> Type) -> Type
data IsPER a eqv per where
    MkIsPER ::
        forall (a :: Type) (eqv :: a -> a -> Type) (per :: a -> a -> Type).
        { perSym :: forall {r1 :: a} {r2 :: a}. per r1 r2 -> per r2 r1
        , perTrans :: forall {r1 :: a} {r3 :: a}. foreach (r2 :: a) -> per r1 r2 -> per r2 r3 -> per r1 r3
        , perSatL :: forall {r1 :: a} {r1' :: a} {r2 :: a}. eqv r1 r1' -> per r1' r2 -> per r1 r2
        } ->
        IsPER a eqv per

-- | Saturation of a PER on the right argument.
perSatR ::
    forall (a :: Type) (eqv :: a -> a -> Type) (per :: a -> a -> Type) {r1 :: a} {r2 :: a} {r2' :: a}.
    IsPER a eqv per ->
    eqv r2 r2' ->
    per r1 r2' ->
    per r1 r2
perSatR p eq pr = perSym p (perSatL p eq (perSym p pr))

-- | Left reflexivity on the domain of a PER: @per r1 r2@ implies @per r1 r1@.
perReflL ::
    forall (a :: Type) (eqv :: a -> a -> Type) (per :: a -> a -> Type) {r1 :: a}.
    IsPER a eqv per ->
    foreach (r2 :: a) ->
    per r1 r2 ->
    per r1 r1
perReflL p r2 pr = perTrans p r2 pr (perSym p pr)

-- | Right reflexivity on the domain of a PER: @per r1 r2@ implies @per r2 r2@.
perReflR ::
    forall (a :: Type) (eqv :: a -> a -> Type) (per :: a -> a -> Type) {r2 :: a}.
    IsPER a eqv per ->
    foreach (r1 :: a) ->
    per r1 r2 ->
    per r2 r2
perReflR p r1 pr = perTrans p r1 (perSym p pr) pr

-- ---------------------------------------------------------------------------
-- PERs as modest assemblies
-- ---------------------------------------------------------------------------

-- | Witness that @r@ belongs to the domain of @per@.
type InPERDom :: forall (a :: Type) -> (a -> a -> Type) -> a -> Type
data InPERDom a per r where
    MkInPERDom :: forall (a :: Type) (per :: a -> a -> Type) (r :: a). per r r -> InPERDom a per r

-- | Carrier of the modest assembly generated by a PER @per@.
type PERDom a per = Exists (InPERDom a per)

-- | Setoid equivalence on @PERDom a per@: compares representatives via @per@.
type PERDomEq :: forall (a :: Type) -> forall (per :: a -> a -> Type) -> PERDom a per -> PERDom a per -> Type
data PERDomEq a per d1 d2 where
    MkPERDomEq ::
        forall (a :: Type) (per :: a -> a -> Type) (r1 :: a) (w1 :: InPERDom a per r1) (r2 :: a) (w2 :: InPERDom a per r2).
        per r1 r2 ->
        PERDomEq a per (MkExists r1 w1) (MkExists r2 w2)

-- | Realizability relation on @PERDom a per@: @r@ realizes @(r0, w0)@ when @per r0 r@.
type PERDomReal :: forall (a :: Type) -> forall (per :: a -> a -> Type) -> PERDom a per -> a -> Type
data PERDomReal a per d r where
    MkPERDomReal ::
        forall (a :: Type) (per :: a -> a -> Type) (r0 :: a) (w0 :: InPERDom a per r0) (r :: a).
        per r0 r ->
        PERDomReal a per (MkExists r0 w0) r

-- | Reflexivity of 'PERDomEq'.
perDomSetRefl ::
    forall (a :: Type) (per :: a -> a -> Type).
    foreach (d :: PERDom a per) ->
    PERDomEq a per d d
perDomSetRefl (MkExists _ w) = case w of
    MkInPERDom pr -> MkPERDomEq pr

-- | Inhabitation of 'PERDomReal'.
perDomInhabited ::
    forall (a :: Type) (per :: a -> a -> Type).
    foreach (d :: PERDom a per) ->
    Exists (PERDomReal a per d)
perDomInhabited (MkExists r w) = case w of
    MkInPERDom pr -> MkExists r (MkPERDomReal pr)

-- | The modest assembly associated with a PER @per@.
perDomAssembly ::
    forall (a :: Type) (eqv :: a -> a -> Type) (per :: a -> a -> Type).
    IsPER a eqv per ->
    Assembly a eqv (PERDom a per) (PERDomEq a per) (PERDomReal a per)
perDomAssembly p =
    MkAssembly
        { asmSetoid =
            MkIsSetoid
                { setRefl = perDomSetRefl
                , setSym = \_ _ eq -> case eq of
                    MkPERDomEq pr -> MkPERDomEq (perSym p pr)
                , setTrans = \_ d2 _ eq1 eq2 -> case d2 of
                    MkExists r2 _ -> case eq1 of
                        MkPERDomEq p12 -> case eq2 of
                            MkPERDomEq p23 -> MkPERDomEq (perTrans p r2 p12 p23)
                }
        , asmInhabited = perDomInhabited
        , asmSaturated = \_ eq dr -> case dr of
            MkPERDomReal pr -> MkPERDomReal (perSatR p eq pr)
        , asmRespectsEq = \d1 _ eq dr -> case d1 of
            MkExists r1 _ -> case eq of
                MkPERDomEq p12 -> case dr of
                    MkPERDomReal p1r -> MkPERDomReal (perTrans p r1 (perSym p p12) p1r)
        }

-- | The assembly 'perDomAssembly' is modest.
perDomIsModest ::
    forall (a :: Type) (eqv :: a -> a -> Type) (per :: a -> a -> Type).
    IsPER a eqv per ->
    IsModest a (PERDom a per) (PERDomEq a per) (PERDomReal a per)
perDomIsModest p =
    MkIsModest
        ( \_ _ r dr1 dr2 -> case dr1 of
            MkPERDomReal p1r -> case dr2 of
                MkPERDomReal p2r -> MkPERDomEq (perTrans p r p1r (perSym p p2r))
        )

-- ---------------------------------------------------------------------------
-- Modest assemblies as PERs and round-trip isomorphisms
-- ---------------------------------------------------------------------------

-- | The PER induced by a modest assembly: @r1@ and @r2@ realize a common element @v@.
type ModestPER :: forall (a :: Type) (x :: Type) -> (x -> a -> Type) -> a -> a -> Type
data ModestPER a x rel r1 r2 where
    MkModestPER ::
        forall (a :: Type) (x :: Type) (rel :: x -> a -> Type) (r1 :: a) (r2 :: a).
        foreach (v :: x) ->
        rel v r1 ->
        rel v r2 ->
        ModestPER a x rel r1 r2

-- | A modest assembly induces a saturated PER on @a@.
modestToIsPER ::
    forall (a :: Type) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (rel :: x -> a -> Type).
    Assembly a eqv x eqX rel ->
    IsModest a x eqX rel ->
    IsPER a eqv (ModestPER a x rel)
modestToIsPER asm (MkIsModest modX) =
    MkIsPER
        { perSym = \(MkModestPER v p1 p2) -> MkModestPER v p2 p1
        , perTrans = \r2 (MkModestPER v1 p1 p2) (MkModestPER v2 q2 q3) ->
            MkModestPER v1 p1 (asmRespectsEq asm v2 v1 (modX v2 v1 r2 q2 p2) q3)
        , perSatL = \eq (MkModestPER v p1' p2) ->
            MkModestPER v (asmSaturated asm v eq p1') p2
        }

-- | Pack a representative into @ModestPER@ of @PERDom per@.
mkPerRoundTrip ::
    forall (a :: Type) (per :: a -> a -> Type) (r2 :: a).
    foreach (r1 :: a) (w1 :: InPERDom a per r1) ->
    per r1 r1 ->
    per r1 r2 ->
    ModestPER a (PERDom a per) (PERDomReal a per) r1 r2
mkPerRoundTrip r1 w1 p11 p12 = MkModestPER (MkExists r1 w1) (MkPERDomReal p11) (MkPERDomReal p12)

-- | Forward round trip on PERs: @per r1 r2@ implies @ModestPER (PERDom per) r1 r2@.
perRoundTripTo ::
    forall (a :: Type) (eqv :: a -> a -> Type) (per :: a -> a -> Type).
    IsPER a eqv per ->
    foreach (r1 :: a) (r2 :: a) ->
    per r1 r2 ->
    ModestPER a (PERDom a per) (PERDomReal a per) r1 r2
perRoundTripTo p r1 r2 pr =
    let p11 = perReflL p r2 pr
     in mkPerRoundTrip r1 (MkInPERDom p11) p11 pr

-- | Backward round trip on PERs: @ModestPER (PERDom per) r1 r2@ implies @per r1 r2@.
perRoundTripFrom ::
    forall (a :: Type) (eqv :: a -> a -> Type) (per :: a -> a -> Type) {r1 :: a} {r2 :: a}.
    IsPER a eqv per ->
    ModestPER a (PERDom a per) (PERDomReal a per) r1 r2 ->
    per r1 r2
perRoundTripFrom p (MkModestPER d dr1 dr2) = case d of
    MkExists r0 _ -> case dr1 of
        MkPERDomReal p01 -> case dr2 of
            MkPERDomReal p02 -> perTrans p r0 (perSym p p01) p02

-- | Graph of the canonical isomorphism @X -> PERDom (ModestPER X)@.
type ModToPerGr ::
    forall (a :: Type) (x :: Type) ->
    forall (rel :: x -> a -> Type) ->
    x ->
    PERDom a (ModestPER a x rel) ->
    Type
data ModToPerGr a x rel v d where
    MkModToPerGr ::
        forall (a :: Type) (x :: Type) (rel :: x -> a -> Type) (v :: x) (r :: a) (w :: InPERDom a (ModestPER a x rel) r).
        rel v r ->
        ModToPerGr a x rel v (MkExists r w)

-- | Graph of the canonical inverse isomorphism @PERDom (ModestPER X) -> X@.
type PerToModGr ::
    forall (a :: Type) (x :: Type) ->
    forall (rel :: x -> a -> Type) ->
    PERDom a (ModestPER a x rel) ->
    x ->
    Type
data PerToModGr a x rel d v where
    MkPerToModGr ::
        forall (a :: Type) (x :: Type) (rel :: x -> a -> Type) (r :: a) (w :: InPERDom a (ModestPER a x rel) r) (v :: x).
        rel v r ->
        PerToModGr a x rel (MkExists r w) v

-- | Helper for totality of 'ModToPerGr'.
mkModToPerExists ::
    forall (a :: Type) (x :: Type) (rel :: x -> a -> Type) (v :: x).
    foreach (r :: a) (w :: InPERDom a (ModestPER a x rel) r) ->
    rel v r ->
    Exists (ModToPerGr a x rel v)
mkModToPerExists r w rv = MkExists (MkExists r w) (MkModToPerGr rv)

-- | Canonical isomorphism @X -> PERDom (ModestPER X)@, tracked by @I = S K K@.
modToPerMor ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (rel :: x -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    Assembly a eqv x eqX rel ->
    IsModest a x eqX rel ->
    AsmMor
        a
        app
        x
        eqX
        rel
        (PERDom a (ModestPER a x rel))
        (PERDomEq a (ModestPER a x rel))
        (PERDomReal a (ModestPER a x rel))
        (ModToPerGr a x rel)
modToPerMor k s ca asm (MkIsModest modX) =
    case iComb k s ca of
        Reveal i Refl ->
            MkAsmMor
                { morTotal = \v -> case asmInhabited asm v of
                    MkExists r rv -> mkModToPerExists r (MkInPERDom (MkModestPER v rv rv)) rv
                , morFunc = \v1 v2 d1 d2 eqx g1 g2 -> case d1 of
                    MkExists _ _ -> case d2 of
                        MkExists _ _ -> case g1 of
                            MkModToPerGr rv1 -> case g2 of
                                MkModToPerGr rv2 -> MkPERDomEq (MkModestPER v2 (asmRespectsEq asm v1 v2 eqx rv1) rv2)
                , morClosedY = \v d1 d2 eqd g1 -> case d1 of
                    MkExists r1 _ -> case d2 of
                        MkExists _ _ -> case eqd of
                            MkPERDomEq (MkModestPER v0 p1 p2) -> case g1 of
                                MkModToPerGr rv1 ->
                                    MkModToPerGr (asmRespectsEq asm v0 v (modX v0 v r1 p1 rv1) p2)
                , morTracked =
                    MkExists
                        i
                        ( MkRelTrackedBy
                            ( \v d rx g rvx -> case d of
                                MkExists _ _ -> case g of
                                    MkModToPerGr rvr ->
                                        MkPERDomReal (MkModestPER v rvr (asmSaturated asm v (iCombLaw k ca rx) rvx))
                            )
                        )
                }

-- | Totality of 'PerToModGr'.
perToModMorTotal ::
    forall (a :: Type) (x :: Type) (rel :: x -> a -> Type).
    foreach (d :: PERDom a (ModestPER a x rel)) ->
    Exists (PerToModGr a x rel d)
perToModMorTotal (MkExists _ w) = case w of
    MkInPERDom (MkModestPER v rv _) -> MkExists v (MkPerToModGr rv)

-- | Canonical inverse isomorphism @PERDom (ModestPER X) -> X@, tracked by @I = S K K@.
perToModMor ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (rel :: x -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    Assembly a eqv x eqX rel ->
    IsModest a x eqX rel ->
    AsmMor
        a
        app
        (PERDom a (ModestPER a x rel))
        (PERDomEq a (ModestPER a x rel))
        (PERDomReal a (ModestPER a x rel))
        x
        eqX
        rel
        (PerToModGr a x rel)
perToModMor k s ca asm (MkIsModest modX) =
    let sx = asmSetoid asm
     in case iComb k s ca of
            Reveal i Refl ->
                MkAsmMor
                    { morTotal = perToModMorTotal
                    , morFunc = \d1 d2 v1 v2 eqd g1 g2 -> case d1 of
                        MkExists r1 _ -> case d2 of
                            MkExists r2 _ -> case eqd of
                                MkPERDomEq (MkModestPER v0 p1 p2) -> case g1 of
                                    MkPerToModGr rv1 -> case g2 of
                                        MkPerToModGr rv2 ->
                                            setTrans sx v1 v0 v2 (modX v1 v0 r1 rv1 p1) (modX v0 v2 r2 p2 rv2)
                    , morClosedY = \d v1 v2 eqx g1 -> case d of
                        MkExists _ _ -> case g1 of
                            MkPerToModGr rv1 -> MkPerToModGr (asmRespectsEq asm v1 v2 eqx rv1)
                    , morTracked =
                        MkExists
                            i
                            ( MkRelTrackedBy
                                ( \d v rx g rd -> case d of
                                    MkExists r0 _ -> case g of
                                        MkPerToModGr rv0 -> case rd of
                                            MkPERDomReal (MkModestPER v0 p0 prx) ->
                                                asmSaturated
                                                    asm
                                                    v
                                                    (iCombLaw k ca rx)
                                                    (asmRespectsEq asm v0 v (modX v0 v r0 p0 rv0) prx)
                                )
                            )
                    }

-- | First round-trip isomorphism law: @modToPer ; perToMod ~ id_X@.
modPerRoundTrip1 ::
    forall (a :: Type) (x :: Type) (eqX :: x -> x -> Type) (rel :: x -> a -> Type).
    IsSetoid x eqX ->
    IsModest a x eqX rel ->
    AsmMorEq x x eqX (CompRel (ModToPerGr a x rel) (PerToModGr a x rel)) eqX
modPerRoundTrip1 sx (MkIsModest modX) =
    MkAsmMorEq
        ( \v w1 w2 c eqvw2 -> case c of
            MkCompRel d g1 g2 -> case d of
                MkExists r _ -> case g1 of
                    MkModToPerGr rv -> case g2 of
                        MkPerToModGr rw1 -> setTrans sx w1 v w2 (modX w1 v r rw1 rv) eqvw2
        )

-- | Second round-trip isomorphism law: @perToMod ; modToPer ~ id_{PERDom(ModestPER X)}@.
modPerRoundTrip2 ::
    forall (a :: Type) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (rel :: x -> a -> Type).
    Assembly a eqv x eqX rel ->
    IsModest a x eqX rel ->
    AsmMorEq
        (PERDom a (ModestPER a x rel))
        (PERDom a (ModestPER a x rel))
        (PERDomEq a (ModestPER a x rel))
        (CompRel (PerToModGr a x rel) (ModToPerGr a x rel))
        (PERDomEq a (ModestPER a x rel))
modPerRoundTrip2 asm (MkIsModest modX) =
    MkAsmMorEq
        ( \d0 d1 d2 c id2 -> case d0 of
            MkExists r0 _ -> case d1 of
                MkExists _ _ -> case d2 of
                    MkExists _ _ -> case c of
                        MkCompRel v g1 g2 -> case g1 of
                            MkPerToModGr rv0 -> case g2 of
                                MkModToPerGr rv1 -> case id2 of
                                    MkPERDomEq (MkModestPER v0 p0 p2) ->
                                        MkPERDomEq (MkModestPER v rv1 (asmRespectsEq asm v0 v (modX v0 v r0 p0 rv0) p2))
        )

-- ---------------------------------------------------------------------------
-- PER morphisms
-- ---------------------------------------------------------------------------

-- | A tracker @r@ inducing a morphism between two PERs @perX@ and @perY@.
type PERMap ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    (a -> a -> Type) ->
    (a -> a -> Type) ->
    a ->
    Type
data PERMap a app perX perY r where
    MkPERMap ::
        forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (perX :: a -> a -> Type) (perY :: a -> a -> Type) (r :: a).
        (foreach (x1 :: a) (x2 :: a) -> perX x1 x2 -> perY (app r x1) (app r x2)) ->
        PERMap a app perX perY r

-- | Relation @perY (app r x0) y0@ parameterized universally on @x0@ and @y0@.
type PERAppRel ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    (a -> a -> Type) ->
    a ->
    a ->
    a ->
    Type
data PERAppRel a app perY r x0 y0 where
    MkPERAppRel ::
        forall
            (a :: Type)
            {m :: Matchability}
            (app :: a %m -> a %m -> a)
            (perY :: a -> a -> Type)
            (r :: a)
            (x0 :: a)
            (y0 :: a).
        perY (app r x0) y0 ->
        PERAppRel a app perY r x0 y0

-- | Lift a relation on @a@ to the domains of two PERs @perX@ and @perY@.
type LiftPERRel ::
    forall (a :: Type) ->
    forall (perX :: a -> a -> Type) (perY :: a -> a -> Type) ->
    (a -> a -> Type) ->
    PERDom a perX ->
    PERDom a perY ->
    Type
data LiftPERRel a perX perY rel dx dy where
    MkLiftPERRel ::
        forall
            (a :: Type)
            (perX :: a -> a -> Type)
            (perY :: a -> a -> Type)
            (rel :: a -> a -> Type)
            (x0 :: a)
            (wx :: InPERDom a perX x0)
            (y0 :: a)
            (wy :: InPERDom a perY y0).
        rel x0 y0 ->
        LiftPERRel a perX perY rel (MkExists x0 wx) (MkExists y0 wy)

-- | Graph of the assembly morphism induced by a 'PERMap'.
type PERMapGr a app perX perY r = LiftPERRel a perX perY (PERAppRel a app perY r)

-- | Helper packing the output representative of a 'PERMap'.
mkPerMapExists ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (perX :: a -> a -> Type)
        (perY :: a -> a -> Type)
        (r :: a)
        (x0 :: a)
        (wx :: InPERDom a perX x0).
    foreach (y0 :: a) (wy :: InPERDom a perY y0) ->
    perY (app r x0) y0 ->
    Exists (PERMapGr a app perX perY r (MkExists x0 wx))
mkPerMapExists y0 wy pr = MkExists (MkExists y0 wy) (MkLiftPERRel (MkPERAppRel pr))

-- | Totality helper for 'PERMapGr'.
perMapMorTotal ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (k :: a)
        (s :: a)
        (eqv :: a -> a -> Type)
        (perX :: a -> a -> Type)
        (perY :: a -> a -> Type).
    IsCombinatoryAlgebra a app k s eqv ->
    foreach (r :: a) ->
    PERMap a app perX perY r ->
    foreach (dx :: PERDom a perX) ->
    Exists (PERMapGr a app perX perY r dx)
perMapMorTotal ca r (MkPERMap run) (MkExists x0 wx) =
    case wx of
        MkInPERDom px -> case caApply ca r x0 of
            Reveal rx0 Refl ->
                let pr = run x0 x0 px
                 in mkPerMapExists rx0 (MkInPERDom pr) pr

-- | Functionality helper for 'perMapToAsmMor'.
perMapMorFunc ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (k :: a)
        (s :: a)
        (eqv :: a -> a -> Type)
        (perX :: a -> a -> Type)
        (perY :: a -> a -> Type).
    IsCombinatoryAlgebra a app k s eqv ->
    IsPER a eqv perY ->
    foreach (r :: a) ->
    PERMap a app perX perY r ->
    foreach (dx1 :: PERDom a perX) (dx2 :: PERDom a perX) (dy1 :: PERDom a perY) (dy2 :: PERDom a perY) ->
    PERDomEq a perX dx1 dx2 ->
    PERMapGr a app perX perY r dx1 dy1 ->
    PERMapGr a app perX perY r dx2 dy2 ->
    PERDomEq a perY dy1 dy2
perMapMorFunc ca pY r (MkPERMap run) (MkExists x1 _) (MkExists x2 _) (MkExists _ _) (MkExists _ _) eqx g1 g2 =
    case eqx of
        MkPERDomEq px12 -> case g1 of
            MkLiftPERRel (MkPERAppRel py1) -> case g2 of
                MkLiftPERRel (MkPERAppRel py2) -> case caApply ca r x1 of
                    Reveal rx1 Refl -> case caApply ca r x2 of
                        Reveal rx2 Refl ->
                            MkPERDomEq (perTrans pY rx1 (perSym pY py1) (perTrans pY rx2 (run x1 x2 px12) py2))

-- | Closure helper for 'perMapToAsmMor'.
perMapMorClosedY ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (k :: a)
        (s :: a)
        (eqv :: a -> a -> Type)
        (perX :: a -> a -> Type)
        (perY :: a -> a -> Type).
    IsCombinatoryAlgebra a app k s eqv ->
    IsPER a eqv perY ->
    foreach (r :: a) (dx :: PERDom a perX) (dy1 :: PERDom a perY) (dy2 :: PERDom a perY) ->
    PERDomEq a perY dy1 dy2 ->
    PERMapGr a app perX perY r dx dy1 ->
    PERMapGr a app perX perY r dx dy2
perMapMorClosedY _ pY _ (MkExists _ _) (MkExists y1 _) (MkExists _ _) eqy g1 =
    case eqy of
        MkPERDomEq py12 -> case g1 of
            MkLiftPERRel (MkPERAppRel pg1) -> MkLiftPERRel (MkPERAppRel (perTrans pY y1 pg1 py12))

-- | Tracking helper for 'perMapToAsmMor'.
perMapMorTracked ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (k :: a)
        (s :: a)
        (eqv :: a -> a -> Type)
        (perX :: a -> a -> Type)
        (perY :: a -> a -> Type).
    IsCombinatoryAlgebra a app k s eqv ->
    IsPER a eqv perY ->
    foreach (r :: a) ->
    PERMap a app perX perY r ->
    foreach (dx :: PERDom a perX) (dy :: PERDom a perY) (rx :: a) ->
    PERMapGr a app perX perY r dx dy ->
    PERDomReal a perX dx rx ->
    PERDomReal a perY dy (app r rx)
perMapMorTracked ca pY r (MkPERMap run) (MkExists x0 _) (MkExists _ _) rx g rdx =
    case g of
        MkLiftPERRel (MkPERAppRel pg) -> case rdx of
            MkPERDomReal px -> case caApply ca r x0 of
                Reveal rx0 Refl -> MkPERDomReal (perTrans pY rx0 (perSym pY pg) (run x0 rx px))

-- | Convert a 'PERMap' into a morphism in @Asm(A)@ between the corresponding modest assemblies.
perMapToAsmMor ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (k :: a)
        (s :: a)
        (eqv :: a -> a -> Type)
        (perX :: a -> a -> Type)
        (perY :: a -> a -> Type).
    IsCombinatoryAlgebra a app k s eqv ->
    IsPER a eqv perY ->
    foreach (r :: a) ->
    PERMap a app perX perY r ->
    AsmMor
        a
        app
        (PERDom a perX)
        (PERDomEq a perX)
        (PERDomReal a perX)
        (PERDom a perY)
        (PERDomEq a perY)
        (PERDomReal a perY)
        (PERMapGr a app perX perY r)
perMapToAsmMor ca pY r pm =
    MkAsmMor
        { morTotal = perMapMorTotal ca r pm
        , morFunc = perMapMorFunc ca pY r pm
        , morClosedY = perMapMorClosedY ca pY r
        , morTracked = MkExists r (MkRelTrackedBy (perMapMorTracked ca pY r pm))
        }

-- ---------------------------------------------------------------------------
-- PER constructors and impredicative System F intersection
-- ---------------------------------------------------------------------------

-- | The terminal PER: all realizers are related.
type UnitPER :: forall (a :: Type) -> a -> a -> Type
data UnitPER a r1 r2 where
    MkUnitPER :: forall (a :: Type) (r1 :: a) (r2 :: a). UnitPER a r1 r2

-- | 'UnitPER' is a saturated PER.
unitIsPER :: forall (a :: Type) (eqv :: a -> a -> Type). IsPER a eqv (UnitPER a)
unitIsPER =
    MkIsPER
        { perSym = \MkUnitPER -> MkUnitPER
        , perTrans = \_ MkUnitPER MkUnitPER -> MkUnitPER
        , perSatL = \_ MkUnitPER -> MkUnitPER
        }

-- | Binary product of two PERs using Church pairing projections @r K@ and @r (K I)@.
type ProdPER ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    a ->
    a ->
    (a -> a -> Type) ->
    (a -> a -> Type) ->
    a ->
    a ->
    Type
data ProdPER a app k s perX perY r1 r2 where
    MkProdPER ::
        forall
            (a :: Type)
            {m :: Matchability}
            (app :: a %m -> a %m -> a)
            (k :: a)
            (s :: a)
            (perX :: a -> a -> Type)
            (perY :: a -> a -> Type)
            (r1 :: a)
            (r2 :: a).
        perX (app r1 k) (app r2 k) ->
        perY (app r1 (app k (app (app s k) k))) (app r2 (app k (app (app s k) k))) ->
        ProdPER a app k s perX perY r1 r2

-- | 'ProdPER' is a saturated PER.
prodIsPER ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (perX :: a -> a -> Type)
        (perY :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    IsPER a eqv perX ->
    IsPER a eqv perY ->
    IsPER a eqv (ProdPER a app k s perX perY)
prodIsPER k s ca pX pY =
    MkIsPER
        { perSym = \(MkProdPER px py) -> MkProdPER (perSym pX px) (perSym pY py)
        , perTrans = \r2 (MkProdPER px12 py12) (MkProdPER px23 py23) -> case iComb k s ca of
            Reveal i Refl -> case caApply ca k i of
                Reveal ki Refl -> case caApply ca r2 k of
                    Reveal r2k Refl -> case caApply ca r2 ki of
                        Reveal r2ki Refl -> MkProdPER (perTrans pX r2k px12 px23) (perTrans pY r2ki py12 py23)
        , perSatL = \eq (MkProdPER px py) -> case iComb k s ca of
            Reveal i Refl -> case caApply ca k i of
                Reveal ki Refl -> MkProdPER (perSatL pX (caAppL ca k eq) px) (perSatL pY (caAppL ca ki eq) py)
        }

-- | Function-space (exponential) PER @perX => perY@.
type ArrowPER ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    (a -> a -> Type) ->
    (a -> a -> Type) ->
    a ->
    a ->
    Type
data ArrowPER a app perX perY f1 f2 where
    MkArrowPER ::
        forall
            (a :: Type)
            {m :: Matchability}
            (app :: a %m -> a %m -> a)
            (perX :: a -> a -> Type)
            (perY :: a -> a -> Type)
            (f1 :: a)
            (f2 :: a).
        (foreach (u1 :: a) (u2 :: a) -> perX u1 u2 -> perY (app f1 u1) (app f2 u2)) ->
        ArrowPER a app perX perY f1 f2

-- | 'ArrowPER' is a saturated PER whenever @perX@ and @perY@ are saturated PERs.
arrowIsPER ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (k :: a)
        (s :: a)
        (eqv :: a -> a -> Type)
        (perX :: a -> a -> Type)
        (perY :: a -> a -> Type).
    IsCombinatoryAlgebra a app k s eqv ->
    IsPER a eqv perX ->
    IsPER a eqv perY ->
    IsPER a eqv (ArrowPER a app perX perY)
arrowIsPER ca pX pY =
    MkIsPER
        { perSym = \(MkArrowPER h) ->
            MkArrowPER (\u1 u2 px -> perSym pY (h u2 u1 (perSym pX px)))
        , perTrans = \f2 (MkArrowPER h12) (MkArrowPER h23) ->
            MkArrowPER
                ( \u1 u2 px -> case caApply ca f2 u1 of
                    Reveal f2u1 Refl -> perTrans pY f2u1 (h12 u1 u1 (perReflL pX u2 px)) (h23 u1 u2 px)
                )
        , perSatL = \eq (MkArrowPER h) ->
            MkArrowPER (\u1 u2 px -> perSatL pY (caAppL ca u1 eq) (h u1 u2 px))
        }

{- | Impredicative intersection of a family of PERs indexed by all saturated PERs
on @a@ (System F universal quantification @forall alpha. F(alpha)@).
See Note [Modest sets, partial equivalence relations, and System F].
-}
type IntersectPER ::
    forall (a :: Type) ->
    (a -> a -> Type) ->
    forall {mf :: Matchability}.
    ((a -> a -> Type) %mf -> a -> a -> Type) ->
    a ->
    a ->
    Type
data IntersectPER a eqv f r1 r2 where
    MkIntersectPER ::
        forall
            (a :: Type)
            (eqv :: a -> a -> Type)
            {mf :: Matchability}
            (f :: (a -> a -> Type) %mf -> a -> a -> Type)
            (r1 :: a)
            (r2 :: a).
        (forall (p :: a -> a -> Type). IsPER a eqv p -> f p r1 r2) ->
        IntersectPER a eqv f r1 r2

-- | The impredicative intersection of a family of saturated PERs is a saturated PER.
intersectIsPER ::
    forall
        (a :: Type)
        (eqv :: a -> a -> Type)
        {mf :: Matchability}
        (f :: (a -> a -> Type) %mf -> a -> a -> Type).
    (forall (p :: a -> a -> Type). IsPER a eqv p -> IsPER a eqv (f p)) ->
    IsPER a eqv (IntersectPER a eqv f)
intersectIsPER mkP =
    MkIsPER
        { perSym = \(MkIntersectPER h) -> MkIntersectPER (\p -> perSym (mkP p) (h p))
        , perTrans = \r2 (MkIntersectPER h12) (MkIntersectPER h23) ->
            MkIntersectPER (\p -> perTrans (mkP p) r2 (h12 p) (h23 p))
        , perSatL = \eq (MkIntersectPER h) ->
            MkIntersectPER (\p -> perSatL (mkP p) eq (h p))
        }

-- | Type body of the System F polymorphic identity @forall alpha. alpha -> alpha@.
type PolyIdBody ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    (a -> a -> Type) %U ->
    a ->
    a ->
    Type
type PolyIdBody a app p = ArrowPER a app p p

-- | @I = S K K@ realizes the polymorphic identity @forall alpha. alpha -> alpha@.
polyIdPER ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (s :: a) (eqv :: a -> a -> Type).
    foreach (k :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    IntersectPER a eqv (PolyIdBody a app) (app (app s k) k) (app (app s k) k)
polyIdPER k ca =
    MkIntersectPER
        ( \p ->
            MkArrowPER
                (\u1 u2 pu -> perSatL p (iCombLaw k ca u1) (perSatR p (iCombLaw k ca u2) pu))
        )

-- | Type body of System F Church booleans @forall alpha. alpha -> alpha -> alpha@.
type ChurchBoolBody ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    (a -> a -> Type) %U ->
    a ->
    a ->
    Type
type ChurchBoolBody a app p = ArrowPER a app p (ArrowPER a app p p)

-- | @K@ realizes Church @true : forall alpha. alpha -> alpha -> alpha@.
churchTruePER ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (k :: a) (s :: a) (eqv :: a -> a -> Type).
    IsCombinatoryAlgebra a app k s eqv ->
    IntersectPER a eqv (ChurchBoolBody a app) k k
churchTruePER ca =
    MkIntersectPER
        ( \p ->
            MkArrowPER
                ( \x1 x2 px ->
                    MkArrowPER
                        (\y1 y2 _ -> perSatL p (caK ca @y1 x1) (perSatR p (caK ca @y2 x2) px))
                )
        )

-- | @K I@ realizes Church @false : forall alpha. alpha -> alpha -> alpha@.
churchFalsePER ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    IntersectPER a eqv (ChurchBoolBody a app) (app k (app (app s k) k)) (app k (app (app s k) k))
churchFalsePER k s ca =
    case iComb k s ca of
        Reveal i Refl ->
            MkIntersectPER
                ( \p ->
                    MkArrowPER
                        ( \x1 x2 _ ->
                            MkArrowPER
                                ( \y1 y2 py ->
                                    let eq1 = caTrans ca (caAppL ca y1 (caK ca @x1 i)) (iCombLaw k ca y1)
                                        eq2 = caTrans ca (caAppL ca y2 (caK ca @x2 i)) (iCombLaw k ca y2)
                                     in perSatL p eq1 (perSatR p eq2 py)
                                )
                        )
                )

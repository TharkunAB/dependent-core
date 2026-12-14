{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Wall -Werror -Werror=incomplete-patterns #-}

{- | The realizability topos @RT(A)@ over any total combinatory algebra @A@,
constructed directly via tracked partial setoids (partial equivalence
relations valued in @A@-predicates).

Includes:

  * Objects ('RTSet'), functional-relation morphisms ('RTMor'), tracked
    bi-implication equality ('RTMorEq'), the one-direction equality lemma
    ('rtMorEqFromLeft'), and category laws ('idRT', 'compRT', 'rtIdLeft',
    'rtIdRight', 'rtAssoc', 'rtCompCong').
  * All finite limits: terminal object ('rtTermObj'), binary products
    ('rtProdObj', 'rtProdMapMor'), equalizers ('rtEqObj'), and pullbacks
    ('rtPbObj').
  * Monomorphisms ('RTIsMono') and constructive kernel-pair injectivity
    ('rtMonoToInj', 'rtInjToMono', 'rtEqInclIsMono').
  * The subobject classifier @Omega@, exponentials @Y^X@, power objects
    @P(X) = Omega^X@, and the local elementary topos record
    ('IsRealizabilityTopos', 'realizabilityTopos').

See Note [Tracked partial setoids and RT(A)] and
Note [Local topos record vs dependent-math ElementaryTopos].
-}
module Data.Realizability.Topos.Limits.Dependent (
    -- * Combinator projections and atomic combinator builders
    P1,
    P2,
    kiComb,
    p1Eq,
    p2Eq,
    IdC (..),
    ConstC (..),
    CompC (..),
    S1C (..),
    FlipC (..),
    K2C (..),
    Arg21C (..),
    Arg22C (..),
    B2C (..),
    S2C (..),
    K3C (..),
    Arg31C (..),
    Arg32C (..),
    Arg33C (..),
    B3C (..),
    S3C (..),
    PairOps (..),
    Fork1C (..),
    Fork2C (..),
    Fork3C (..),
    mkIdC,
    mkConstC,
    mkCompC,
    mkS1C,
    mkFlipC,
    mkK2C,
    mkArg21C,
    mkArg22C,
    mkB2C,
    mkS2C,
    mkK3C,
    mkArg31C,
    mkArg32C,
    mkArg33C,
    mkB3C,
    mkS3C,
    mkPairOps,
    mkFork1C,
    mkFork2C,
    mkFork3C,
    useComp,
    useS1,
    useB2,
    useS2,
    useB3,
    useS3,
    useP1Of,
    useP2Of,

    -- * Carriers and existentials
    RTPred,
    RTRel,
    RTUnit (..),
    RTPair (..),
    PairFst,
    PairSnd,
    SomeRel (..),
    SomeSatRel (..),

    -- * Objects, morphisms, equality, and category laws
    RTSet (..),
    RTMor (..),
    RTMorEq (..),
    RTComp (..),
    RTIso (..),
    RTExL (..),
    RTExR (..),
    rtExL,
    rtExR,
    rtMorDom,
    rtMorCod,
    rtMorEqRefl,
    rtMorEqSym,
    rtMorEqTrans,
    rtMorEqFromLeft,
    idRT,
    compRT,
    rtIdLeft,
    rtIdRight,
    rtAssoc,
    rtCompCong,

    -- * Finite limits: terminal object
    RTTermEq (..),
    RTBangRel (..),
    rtTermObj,
    rtBangMor,
    rtBangUnique,

    -- * Finite limits: binary products and product maps
    RTProdEq (..),
    RTFstRel (..),
    RTSndRel (..),
    RTPairRel (..),
    RTProdMapRel (..),
    rtProdObj,
    rtFstMor,
    rtSndMor,
    rtPairMor,
    rtProdBeta1,
    rtProdBeta2,
    rtProdUnique,
    rtProdMapMor,

    -- * Finite limits: equalizers
    RTEqObjEq (..),
    rtEqObj,
    rtEqInclMor,
    rtEqForks,
    rtEqFactorMor,
    rtEqBeta,
    rtEqUnique,

    -- * Finite limits: pullbacks
    RTPbEq (..),
    RTPbP1Rel (..),
    RTPbP2Rel (..),
    rtPbObj,
    rtPbP1Mor,
    rtPbP2Mor,
    rtPbSquare,
    rtPbFactorMor,
    rtPbBeta1,
    rtPbBeta2,
    rtPbUnique,

    -- * Monomorphisms and kernel-pair injectivity
    RTIsMono (..),
    RTTrackedInj (..),
    rtMonoToInj,
    rtInjToMono,
    rtEqInclIsMono,

    -- * Subobject classifier datatypes (populated in next pass)
    SatPred (..),
    satPredIntro,
    satPredSat,
) where

import Data.Algebra.Combinatory.Dependent (IsCombinatoryAlgebra (..))
import Data.Kind (Type)
import Data.Realizability.Assembly.Dependent (
    apply2,
    bComb,
    bCombLaw,
    bOpComb,
    bOpCombLaw,
    fstComb,
    fstCombLaw,
    iComb,
    iCombLaw,
    sndComb,
    sndCombLaw,
    thrCombLaw,
 )
import Data.Type.Equality.Dependent (Inspect (..), Matchability (Matchable), (:~:) (Refl))

{- Note [Tracked partial setoids and RT(A)]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
We build the realizability topos @RT(A)@ directly as the category of tracked
partial setoids over a total combinatory algebra @(a, app, k, s, eqv)@
(nLab, "effective topos" and "effective topos proofs"; van Oosten,
"Realizability: an introduction to its categorical side", 2008, section 2.1).

  * An object 'RTSet' is a carrier @x@ with a partial equivalence relation
    @eqX :: x -> x -> a -> Type@ that is saturated under @eqv@ and has uniform
    combinator trackers for symmetry and transitivity.
  * A morphism 'RTMor' is a functional relation @relF :: x -> y -> a -> Type@
    carrying its domain and codomain objects, saturation under @eqv@, and
    uniform combinator trackers for strictness, extensionality,
    single-valuedness, and totality.
  * Morphism equality 'RTMorEq' is tracked bi-implication. By
    'rtMorEqFromLeft' (van Oosten Proposition 2.1.2), one tracked implication
    between valid functional relations implies the reverse direction.
  * Carrier elements are quantified as erased arguments (@forall {v :: x}@).
    This allows higher-order carriers such as @RTPred a@ for @Omega@ and
    @RTRel a x y@ for @Y^X@ without runtime inspection of types.
  * Every intermediate combinator is packaged behind a small atomic existential
    specification ('IdC', 'CompC', 'S1C', 'PairOps', 'Fork1C', 'S2C', 'S3C').
    This keeps all combinator terms at constant size in GHC types and makes
    both @-O0@ and @-O2@ verification fast.
-}

{- Note [Local topos record vs dependent-math ElementaryTopos]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The @ElementaryTopos@ record in @dependent-math@'s
@Data.Category.Topos.Dependent@ is indexed by @GenCat@, which uses open type
families (@IdMor@, @CompMor@, @MorEq@) and class constraints in constructors.
Under the fork's totality checker, datatypes that store an @Inspect@ of an
open type family or wrap @MorEq@ in @EqMor@ are flagged non-positive until
positivity modulo open type-family instances is implemented.

Therefore this module defines a local, strictly positive record
'IsRealizabilityTopos' over the relation-indexed realizability category
('RTSet', 'RTMor', 'RTMorEq'), witnessing all finite limits, the subobject
classifier @Omega@ with pullback and uniqueness laws, and all exponentials
@Y^X@ (and hence power objects @Omega^X@). When @dependent-math@ adopts a
positivity-aware category interface, 'realizabilityTopos' can instantiate it.
-}

-- ---------------------------------------------------------------------------
-- 1. Combinator projections and atomic combinator builders
-- ---------------------------------------------------------------------------

-- | First projection from a Church pair realizer @r@.
type P1 :: forall {a :: Type} {m :: Matchability}. (a %m -> a %m -> a) -> a -> a -> a
type P1 app k r = app r k

-- | Second projection from a Church pair realizer @r@.
type P2 :: forall {a :: Type} {m :: Matchability}. (a %m -> a %m -> a) -> a -> a -> a -> a
type P2 app k s r = app r (app k (app (app s k) k))

-- | Build the Church second-projection selector @K I = K (S K K)@.
kiComb ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    Inspect (app k (app (app s k) k))
kiComb k s ca = case iComb k s ca of
    Reveal ic Refl -> caApply ca k ic

-- | First projection preserves combinatory equivalence.
p1Eq ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (s :: a) (eqv :: a -> a -> Type).
    foreach (k :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    foreach (r1 :: a) (r2 :: a) ->
    eqv r1 r2 ->
    eqv (P1 app k r1) (P1 app k r2)
p1Eq k ca _ _ = caAppL ca k

-- | Second projection preserves combinatory equivalence.
p2Eq ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    foreach (r1 :: a) (r2 :: a) ->
    eqv r1 r2 ->
    eqv (P2 app k s r1) (P2 app k s r2)
p2Eq k s ca _ _ e = case iComb k s ca of
    Reveal _ Refl -> case kiComb k s ca of
        Reveal ki Refl -> caAppL ca ki e

-- | Atomic identity combinator specification: @app c x ~ x@.
type IdC :: forall (a :: Type) -> forall {m :: Matchability}. (a %m -> a %m -> a) -> (a -> a -> Type) -> Type
data IdC a app eqv where
    MkIdC ::
        forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
        foreach (c :: a) ->
        (foreach (x :: a) -> eqv (app c x) x) ->
        IdC a app eqv

-- | Build an atomic identity combinator.
mkIdC ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    IdC a app eqv
mkIdC k s ca = case iComb k s ca of
    Reveal ic Refl -> MkIdC ic (iCombLaw k ca)

-- | Atomic constant combinator specification: @app c x ~ y@.
type ConstC :: forall (a :: Type) -> forall {m :: Matchability}. (a %m -> a %m -> a) -> (a -> a -> Type) -> a -> Type
data ConstC a app eqv y where
    MkConstC ::
        forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (y :: a).
        foreach (c :: a) ->
        (foreach (x :: a) -> eqv (app c x) y) ->
        ConstC a app eqv y

-- | Build an atomic constant combinator.
mkConstC ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (s :: a) (eqv :: a -> a -> Type).
    foreach (k :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    foreach (y :: a) ->
    ConstC a app eqv y
mkConstC k ca y = case caApply ca k y of
    Reveal ky Refl -> MkConstC ky (\x -> caK ca @x y)

-- | Atomic composition combinator specification: @app c x ~ app f (app g x)@.
type CompC :: forall (a :: Type) -> forall {m :: Matchability}. (a %m -> a %m -> a) -> (a -> a -> Type) -> a -> a -> Type
data CompC a app eqv f g where
    MkCompC ::
        forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (f :: a) (g :: a).
        foreach (c :: a) ->
        (foreach (x :: a) -> eqv (app c x) (app f (app g x))) ->
        CompC a app eqv f g

-- | Build an atomic composition combinator @B f g@.
mkCompC ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    foreach (f :: a) (g :: a) ->
    CompC a app eqv f g
mkCompC k s ca f g = case bComb k s ca f g of
    Reveal bf Refl -> MkCompC bf (bCombLaw k ca f g)

-- | Atomic S-combinator specification: @app c x ~ app (app f x) (app g x)@.
type S1C :: forall (a :: Type) -> forall {m :: Matchability}. (a %m -> a %m -> a) -> (a -> a -> Type) -> a -> a -> Type
data S1C a app eqv f g where
    MkS1C ::
        forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (f :: a) (g :: a).
        foreach (c :: a) ->
        (foreach (x :: a) -> eqv (app c x) (app (app f x) (app g x))) ->
        S1C a app eqv f g

-- | Build an atomic S-application combinator @S f g@.
mkS1C ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (k :: a) (eqv :: a -> a -> Type).
    foreach (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    foreach (f :: a) (g :: a) ->
    S1C a app eqv f g
mkS1C s ca f g = case apply2 ca s f g of
    Reveal sfg Refl -> MkS1C sfg (caS ca f g)

-- | Atomic flip combinator specification: @app (app c x) y ~ app (app f y) x@.
type FlipC :: forall (a :: Type) -> forall {m :: Matchability}. (a %m -> a %m -> a) -> (a -> a -> Type) -> a -> Type
data FlipC a app eqv f where
    MkFlipC ::
        forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (f :: a).
        foreach (c :: a) ->
        (foreach (x :: a) (y :: a) -> eqv (app (app c x) y) (app (app f y) x)) ->
        FlipC a app eqv f

-- | Build an atomic flip combinator @C f = B (S f) K@.
mkFlipC ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    foreach (f :: a) ->
    FlipC a app eqv f
mkFlipC k s ca f = case caApply ca s f of
    Reveal sf Refl -> case mkCompC k s ca sf k of
        MkCompC c law ->
            MkFlipC
                c
                ( \x y -> case caApply ca k x of
                    Reveal kx Refl -> case caApply ca f y of
                        Reveal fy Refl ->
                            caTrans
                                ca
                                (caAppL ca y (law x))
                                (caTrans ca (caS ca f kx y) (caAppR ca fy (caK ca @y x)))
                )

-- | Two-argument constant combinator: @app (app c x) y ~ v@.
type K2C :: forall (a :: Type) -> forall {m :: Matchability}. (a %m -> a %m -> a) -> (a -> a -> Type) -> a -> Type
data K2C a app eqv v where
    MkK2C ::
        forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (v :: a).
        foreach (c :: a) ->
        (foreach (x :: a) (y :: a) -> eqv (app (app c x) y) v) ->
        K2C a app eqv v

-- | Build a two-argument constant combinator @K (K v)@.
mkK2C ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (s :: a) (eqv :: a -> a -> Type).
    foreach (k :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    foreach (v :: a) ->
    K2C a app eqv v
mkK2C k ca v = case mkConstC k ca v of
    MkConstC kv law1 -> case mkConstC k ca kv of
        MkConstC kkv law2 ->
            MkK2C kkv (\x y -> caTrans ca (caAppL ca y (law2 x)) (law1 y))

-- | Two-argument first projection: @app (app c x) y ~ x@.
type Arg21C :: forall (a :: Type) -> forall {m :: Matchability}. (a %m -> a %m -> a) -> (a -> a -> Type) -> Type
data Arg21C a app eqv where
    MkArg21C ::
        forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
        foreach (c :: a) ->
        (foreach (x :: a) (y :: a) -> eqv (app (app c x) y) x) ->
        Arg21C a app eqv

-- | Build two-argument first projection @K@.
mkArg21C ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (s :: a) (eqv :: a -> a -> Type).
    foreach (k :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    Arg21C a app eqv
mkArg21C k ca = MkArg21C k (\x y -> caK ca @y x)

-- | Two-argument second projection: @app (app c x) y ~ y@.
type Arg22C :: forall (a :: Type) -> forall {m :: Matchability}. (a %m -> a %m -> a) -> (a -> a -> Type) -> Type
data Arg22C a app eqv where
    MkArg22C ::
        forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
        foreach (c :: a) ->
        (foreach (x :: a) (y :: a) -> eqv (app (app c x) y) y) ->
        Arg22C a app eqv

-- | Build two-argument second projection @K I@.
mkArg22C ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    Arg22C a app eqv
mkArg22C k s ca = case mkIdC k s ca of
    MkIdC ic lawI -> case mkConstC k ca ic of
        MkConstC ki lawK ->
            MkArg22C ki (\x y -> caTrans ca (caAppL ca y (lawK x)) (lawI y))

-- | Post-composition of a two-argument combinator: @app (app c x) y ~ app f (app (app g x) y)@.
type B2C :: forall (a :: Type) -> forall {m :: Matchability}. (a %m -> a %m -> a) -> (a -> a -> Type) -> a -> a -> Type
data B2C a app eqv f g where
    MkB2C ::
        forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (f :: a) (g :: a).
        foreach (c :: a) ->
        (foreach (x :: a) (y :: a) -> eqv (app (app c x) y) (app f (app (app g x) y))) ->
        B2C a app eqv f g

-- | Build @B (B_op f) g@ so @c x y ~ f (g x y)@.
mkB2C ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    foreach (f :: a) (g :: a) ->
    B2C a app eqv f g
mkB2C k s ca f g = case bOpComb k s ca of
    Reveal bo Refl -> case caApply ca bo f of
        Reveal bof Refl -> case mkCompC k s ca bof g of
            MkCompC c law ->
                MkB2C
                    c
                    ( \x y -> case caApply ca g x of
                        Reveal gx Refl ->
                            caTrans ca (caAppL ca y (law x)) (bOpCombLaw k s ca f gx y)
                    )

-- | Two-argument S-application: @app (app c x) y ~ app (app (app f x) y) (app (app g x) y)@.
type S2C :: forall (a :: Type) -> forall {m :: Matchability}. (a %m -> a %m -> a) -> (a -> a -> Type) -> a -> a -> Type
data S2C a app eqv f g where
    MkS2C ::
        forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (f :: a) (g :: a).
        foreach (c :: a) ->
        (foreach (x :: a) (y :: a) -> eqv (app (app c x) y) (app (app (app f x) y) (app (app g x) y))) ->
        S2C a app eqv f g

-- | Build @S (B S f) g@ so @c x y ~ (f x y) (g x y)@.
mkS2C ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    foreach (f :: a) (g :: a) ->
    S2C a app eqv f g
mkS2C k s ca f g = case mkCompC k s ca s f of
    MkCompC bsf lawB -> case mkS1C s ca bsf g of
        MkS1C c lawS ->
            MkS2C
                c
                ( \x y -> case caApply ca f x of
                    Reveal fx Refl -> case caApply ca g x of
                        Reveal gx Refl ->
                            caTrans
                                ca
                                (caAppL ca y (caTrans ca (lawS x) (caAppL ca gx (lawB x))))
                                (caS ca fx gx y)
                )

-- | Three-argument constant combinator: @app (app (app c x) y) z ~ v@.
type K3C :: forall (a :: Type) -> forall {m :: Matchability}. (a %m -> a %m -> a) -> (a -> a -> Type) -> a -> Type
data K3C a app eqv v where
    MkK3C ::
        forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (v :: a).
        foreach (c :: a) ->
        (foreach (x :: a) (y :: a) (z :: a) -> eqv (app (app (app c x) y) z) v) ->
        K3C a app eqv v

-- | Build a three-argument constant combinator.
mkK3C ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (s :: a) (eqv :: a -> a -> Type).
    foreach (k :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    foreach (v :: a) ->
    K3C a app eqv v
mkK3C k ca v = case mkK2C k ca v of
    MkK2C kv law2 -> case mkConstC k ca kv of
        MkConstC c law1 ->
            MkK3C c (\x y z -> caTrans ca (caAppL ca z (caAppL ca y (law1 x))) (law2 y z))

-- | Three-argument first projection: @c x y z ~ x@.
type Arg31C :: forall (a :: Type) -> forall {m :: Matchability}. (a %m -> a %m -> a) -> (a -> a -> Type) -> Type
data Arg31C a app eqv where
    MkArg31C ::
        forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
        foreach (c :: a) ->
        (foreach (x :: a) (y :: a) (z :: a) -> eqv (app (app (app c x) y) z) x) ->
        Arg31C a app eqv

-- | Build three-argument first projection @B K K@.
mkArg31C ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    Arg31C a app eqv
mkArg31C k s ca = case mkCompC k s ca k k of
    MkCompC c law ->
        MkArg31C
            c
            ( \x y z -> case caApply ca k x of
                Reveal kx Refl ->
                    caTrans ca (caAppL ca z (caTrans ca (caAppL ca y (law x)) (caK ca @y kx))) (caK ca @z x)
            )

-- | Three-argument second projection: @c x y z ~ y@.
type Arg32C :: forall (a :: Type) -> forall {m :: Matchability}. (a %m -> a %m -> a) -> (a -> a -> Type) -> Type
data Arg32C a app eqv where
    MkArg32C ::
        forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
        foreach (c :: a) ->
        (foreach (x :: a) (y :: a) (z :: a) -> eqv (app (app (app c x) y) z) y) ->
        Arg32C a app eqv

-- | Build three-argument second projection @K K@.
mkArg32C ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (s :: a) (eqv :: a -> a -> Type).
    foreach (k :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    Arg32C a app eqv
mkArg32C k ca = case mkConstC k ca k of
    MkConstC c law ->
        MkArg32C c (\x y z -> caTrans ca (caAppL ca z (caAppL ca y (law x))) (caK ca @z y))

-- | Three-argument third projection: @c x y z ~ z@.
type Arg33C :: forall (a :: Type) -> forall {m :: Matchability}. (a %m -> a %m -> a) -> (a -> a -> Type) -> Type
data Arg33C a app eqv where
    MkArg33C ::
        forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
        foreach (c :: a) ->
        (foreach (x :: a) (y :: a) (z :: a) -> eqv (app (app (app c x) y) z) z) ->
        Arg33C a app eqv

-- | Build three-argument third projection @K (K I)@.
mkArg33C ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    Arg33C a app eqv
mkArg33C k s ca = case mkArg22C k s ca of
    MkArg22C ki law2 -> case mkConstC k ca ki of
        MkConstC c law1 ->
            MkArg33C c (\x y z -> caTrans ca (caAppL ca z (caAppL ca y (law1 x))) (law2 y z))

-- | Post-composition of a three-argument combinator: @c x y z ~ f (g x y z)@.
type B3C :: forall (a :: Type) -> forall {m :: Matchability}. (a %m -> a %m -> a) -> (a -> a -> Type) -> a -> a -> Type
data B3C a app eqv f g where
    MkB3C ::
        forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (f :: a) (g :: a).
        foreach (c :: a) ->
        (foreach (x :: a) (y :: a) (z :: a) -> eqv (app (app (app c x) y) z) (app f (app (app (app g x) y) z))) ->
        B3C a app eqv f g

-- | Build @B2 (B_op f) g@ so @c x y z ~ f (g x y z)@.
mkB3C ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    foreach (f :: a) (g :: a) ->
    B3C a app eqv f g
mkB3C k s ca f g = case bOpComb k s ca of
    Reveal bo Refl -> case caApply ca bo f of
        Reveal bof Refl -> case mkB2C k s ca bof g of
            MkB2C c law ->
                MkB3C
                    c
                    ( \x y z -> case apply2 ca g x y of
                        Reveal gxy Refl ->
                            caTrans ca (caAppL ca z (law x y)) (bOpCombLaw k s ca f gxy z)
                    )

-- | Three-argument S-application: @c x y z ~ (f x y z) (g x y z)@.
type S3C :: forall (a :: Type) -> forall {m :: Matchability}. (a %m -> a %m -> a) -> (a -> a -> Type) -> a -> a -> Type
data S3C a app eqv f g where
    MkS3C ::
        forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (f :: a) (g :: a).
        foreach (c :: a) ->
        (foreach (x :: a) (y :: a) (z :: a) -> eqv (app (app (app c x) y) z) (app (app (app (app f x) y) z) (app (app (app g x) y) z))) ->
        S3C a app eqv f g

-- | Build @S2 (B2 S f) g@ so @c x y z ~ (f x y z) (g x y z)@.
mkS3C ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    foreach (f :: a) (g :: a) ->
    S3C a app eqv f g
mkS3C k s ca f g = case mkB2C k s ca s f of
    MkB2C bsf lawB -> case mkS2C k s ca bsf g of
        MkS2C c lawS ->
            MkS3C
                c
                ( \x y z -> case apply2 ca f x y of
                    Reveal fxy Refl -> case apply2 ca g x y of
                        Reveal gxy Refl ->
                            caTrans
                                ca
                                (caAppL ca z (caTrans ca (lawS x y) (caAppL ca gxy (lawB x y))))
                                (caS ca fxy gxy z)
                )

-- | Atomic Church pairing operations over a total combinatory algebra.
type PairOps :: forall (a :: Type) -> forall {m :: Matchability}. (a %m -> a %m -> a) -> (a -> a -> Type) -> a -> a -> Type
data PairOps a app eqv k s where
    MkPairOps ::
        forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (k :: a) (s :: a).
        foreach (poId :: a) ->
        (foreach (x :: a) -> eqv (app poId x) x) ->
        foreach (poFst :: a) ->
        (foreach (r :: a) -> eqv (app poFst r) (P1 app k r)) ->
        foreach (poSnd :: a) ->
        (foreach (r :: a) -> eqv (app poSnd r) (P2 app k s r)) ->
        foreach (poPair :: a) ->
        (foreach (x :: a) (y :: a) -> eqv (P1 app k (app (app poPair x) y)) x) ->
        (foreach (x :: a) (y :: a) -> eqv (P2 app k s (app (app poPair x) y)) y) ->
        PairOps a app eqv k s

-- | Build atomic Church pairing operations @I@, @fst@, @snd@, and curried @pair@.
mkPairOps ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    PairOps a app eqv k s
mkPairOps k s ca = case iComb k s ca of
    Reveal ic Refl ->
        let lawI :: foreach (x :: a) -> eqv (app ic x) x
            lawI = iCombLaw k ca
         in case fstComb k s ca of
                Reveal fc Refl -> case sndComb k s ca of
                    Reveal sc Refl -> case caApply ca s ic of
                        Reveal si Refl -> case mkCompC k s ca si k of
                            MkCompC tComb tLaw -> case mkCompC k s ca s tComb of
                                MkCompC p1Comb p1Law -> case bOpComb k s ca of
                                    Reveal bo Refl -> case mkFlipC k s ca bo of
                                        MkFlipC cBo cBoLaw -> case caApply ca cBo k of
                                            Reveal cBoK Refl -> case mkCompC k s ca cBoK p1Comb of
                                                MkCompC pComb pLaw ->
                                                    let pairBeta ::
                                                            foreach (x :: a) (y :: a) (f :: a) ->
                                                            eqv (app (app (app pComb x) y) f) (app (app f x) y)
                                                        pairBeta x y f = case caApply ca p1Comb x of
                                                            Reveal p1x Refl -> case caApply ca k y of
                                                                Reveal ky Refl -> case caApply ca tComb x of
                                                                    Reveal tx Refl -> case caApply ca ky f of
                                                                        Reveal kyf Refl -> case caApply ca f x of
                                                                            Reveal fx Refl ->
                                                                                let s1 = caTrans ca (pLaw x) (cBoLaw k p1x)
                                                                                    s2 = caTrans ca (caAppL ca y s1) (bOpCombLaw k s ca p1x k y)
                                                                                    s3 = caTrans ca (caAppL ca f s2) (caAppL ca f (caAppL ca ky (p1Law x)))
                                                                                    s4 = caTrans ca s3 (caS ca tx ky f)
                                                                                    s5 = caTrans ca (caAppL ca f (tLaw x)) (thrCombLaw k s ca x f)
                                                                                 in caTrans ca s4 (caTrans ca (caAppL ca kyf s5) (caAppR ca fx (caK ca @f y)))
                                                     in MkPairOps
                                                            ic
                                                            lawI
                                                            fc
                                                            (fstCombLaw k s ca)
                                                            sc
                                                            (sndCombLaw k s ca)
                                                            pComb
                                                            (\x y -> caTrans ca (pairBeta x y k) (caK ca @y x))
                                                            ( \x y -> case kiComb k s ca of
                                                                Reveal ki Refl ->
                                                                    caTrans
                                                                        ca
                                                                        (pairBeta x y ki)
                                                                        (caTrans ca (caAppL ca y (caK ca @x ic)) (lawI y))
                                                            )

-- | One-argument fork specification: @P1 (c x) ~ f x@ and @P2 (c x) ~ g x@.
type Fork1C :: forall (a :: Type) -> forall {m :: Matchability}. (a %m -> a %m -> a) -> (a -> a -> Type) -> a -> a -> a -> a -> Type
data Fork1C a app eqv k s f g where
    MkFork1C ::
        forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (k :: a) (s :: a) (f :: a) (g :: a).
        foreach (c :: a) ->
        (foreach (x :: a) -> eqv (P1 app k (app c x)) (app f x)) ->
        (foreach (x :: a) -> eqv (P2 app k s (app c x)) (app g x)) ->
        Fork1C a app eqv k s f g

-- | Build @fork1 f g = S (B pair f) g@.
mkFork1C ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    PairOps a app eqv k s ->
    foreach (f :: a) (g :: a) ->
    Fork1C a app eqv k s f g
mkFork1C k s ca (MkPairOps _ _ _ _ _ _ pp p1L p2L) f g =
    case mkCompC k s ca pp f of
        MkCompC bpf lawB -> case mkS1C s ca bpf g of
            MkS1C c lawS ->
                MkFork1C
                    c
                    ( \x -> case caApply ca f x of
                        Reveal fx Refl -> case caApply ca g x of
                            Reveal gx Refl ->
                                caTrans ca (caAppL ca k (caTrans ca (lawS x) (caAppL ca gx (lawB x)))) (p1L fx gx)
                    )
                    ( \x -> case kiComb k s ca of
                        Reveal ki Refl -> case caApply ca f x of
                            Reveal fx Refl -> case caApply ca g x of
                                Reveal gx Refl ->
                                    caTrans ca (caAppL ca ki (caTrans ca (lawS x) (caAppL ca gx (lawB x)))) (p2L fx gx)
                    )

-- | Two-argument fork specification: @P1 (c x y) ~ f x y@ and @P2 (c x y) ~ g x y@.
type Fork2C :: forall (a :: Type) -> forall {m :: Matchability}. (a %m -> a %m -> a) -> (a -> a -> Type) -> a -> a -> a -> a -> Type
data Fork2C a app eqv k s f g where
    MkFork2C ::
        forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (k :: a) (s :: a) (f :: a) (g :: a).
        foreach (c :: a) ->
        (foreach (x :: a) (y :: a) -> eqv (P1 app k (app (app c x) y)) (app (app f x) y)) ->
        (foreach (x :: a) (y :: a) -> eqv (P2 app k s (app (app c x) y)) (app (app g x) y)) ->
        Fork2C a app eqv k s f g

-- | Build @fork2 f g = S2 (B2 pair f) g@.
mkFork2C ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    PairOps a app eqv k s ->
    foreach (f :: a) (g :: a) ->
    Fork2C a app eqv k s f g
mkFork2C k s ca (MkPairOps _ _ _ _ _ _ pp p1L p2L) f g =
    case mkB2C k s ca pp f of
        MkB2C bpf lawB -> case mkS2C k s ca bpf g of
            MkS2C c lawS ->
                MkFork2C
                    c
                    ( \x y -> case apply2 ca f x y of
                        Reveal fxy Refl -> case apply2 ca g x y of
                            Reveal gxy Refl ->
                                caTrans ca (caAppL ca k (caTrans ca (lawS x y) (caAppL ca gxy (lawB x y)))) (p1L fxy gxy)
                    )
                    ( \x y -> case kiComb k s ca of
                        Reveal ki Refl -> case apply2 ca f x y of
                            Reveal fxy Refl -> case apply2 ca g x y of
                                Reveal gxy Refl ->
                                    caTrans ca (caAppL ca ki (caTrans ca (lawS x y) (caAppL ca gxy (lawB x y)))) (p2L fxy gxy)
                    )

-- | Three-argument fork specification: @P1 (c x y z) ~ f x y z@ and @P2 (c x y z) ~ g x y z@.
type Fork3C :: forall (a :: Type) -> forall {m :: Matchability}. (a %m -> a %m -> a) -> (a -> a -> Type) -> a -> a -> a -> a -> Type
data Fork3C a app eqv k s f g where
    MkFork3C ::
        forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (k :: a) (s :: a) (f :: a) (g :: a).
        foreach (c :: a) ->
        (foreach (x :: a) (y :: a) (z :: a) -> eqv (P1 app k (app (app (app c x) y) z)) (app (app (app f x) y) z)) ->
        (foreach (x :: a) (y :: a) (z :: a) -> eqv (P2 app k s (app (app (app c x) y) z)) (app (app (app g x) y) z)) ->
        Fork3C a app eqv k s f g

-- | Build @fork3 f g = S3 (B3 pair f) g@.
mkFork3C ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    PairOps a app eqv k s ->
    foreach (f :: a) (g :: a) ->
    Fork3C a app eqv k s f g
mkFork3C k s ca (MkPairOps _ _ _ _ _ _ pp p1L p2L) f g =
    case mkB3C k s ca pp f of
        MkB3C bpf lawB -> case mkS3C k s ca bpf g of
            MkS3C c lawS ->
                MkFork3C
                    c
                    ( \x y z -> case apply2 ca f x y of
                        Reveal fxy Refl -> case caApply ca fxy z of
                            Reveal fxyz Refl -> case apply2 ca g x y of
                                Reveal gxy Refl -> case caApply ca gxy z of
                                    Reveal gxyz Refl ->
                                        caTrans ca (caAppL ca k (caTrans ca (lawS x y z) (caAppL ca gxyz (lawB x y z)))) (p1L fxyz gxyz)
                    )
                    ( \x y z -> case kiComb k s ca of
                        Reveal ki Refl -> case apply2 ca f x y of
                            Reveal fxy Refl -> case caApply ca fxy z of
                                Reveal fxyz Refl -> case apply2 ca g x y of
                                    Reveal gxy Refl -> case caApply ca gxy z of
                                        Reveal gxyz Refl ->
                                            caTrans ca (caAppL ca ki (caTrans ca (lawS x y z) (caAppL ca gxyz (lawB x y z)))) (p2L fxyz gxyz)
                    )

-- | Chain helper for 'CompC': @lhs ~ f v@ from @lhs ~ f gx@ and @gx ~ v@.
useComp ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (k :: a) (s :: a) (eqv :: a -> a -> Type) (lhs :: a) (gx :: a) (v :: a).
    IsCombinatoryAlgebra a app k s eqv ->
    foreach (f :: a) ->
    eqv lhs (app f gx) ->
    eqv gx v ->
    eqv lhs (app f v)
useComp ca f e0 ev = caTrans ca e0 (caAppR ca f ev)

-- | Chain helper for 'S1C': @lhs ~ v1 v2@ from @lhs ~ fx (g x)@, @fx ~ v1@, @g x ~ v2@.
useS1 ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (k :: a) (s :: a) (eqv :: a -> a -> Type) (lhs :: a) (fx :: a) (v2 :: a).
    IsCombinatoryAlgebra a app k s eqv ->
    foreach (g :: a) (x :: a) (v1 :: a) ->
    eqv lhs (app fx (app g x)) ->
    eqv fx v1 ->
    eqv (app g x) v2 ->
    eqv lhs (app v1 v2)
useS1 ca g x v1 e0 e1 e2 = case caApply ca g x of
    Reveal gx Refl -> caTrans ca e0 (caTrans ca (caAppL ca gx e1) (caAppR ca v1 e2))

-- | Chain helper for 'B2C': @lhs ~ f v@ from @lhs ~ f gxy@ and @gxy ~ v@.
useB2 ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (k :: a) (s :: a) (eqv :: a -> a -> Type) (lhs :: a) (gxy :: a) (v :: a).
    IsCombinatoryAlgebra a app k s eqv ->
    foreach (f :: a) ->
    eqv lhs (app f gxy) ->
    eqv gxy v ->
    eqv lhs (app f v)
useB2 ca f e0 ev = caTrans ca e0 (caAppR ca f ev)

-- | Chain helper for 'S2C': @lhs ~ v1 v2@ from @lhs ~ fxy (g x y)@, @fxy ~ v1@, @g x y ~ v2@.
useS2 ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (k :: a) (s :: a) (eqv :: a -> a -> Type) (lhs :: a) (fxy :: a) (v2 :: a).
    IsCombinatoryAlgebra a app k s eqv ->
    foreach (g :: a) (x :: a) (y :: a) (v1 :: a) ->
    eqv lhs (app fxy (app (app g x) y)) ->
    eqv fxy v1 ->
    eqv (app (app g x) y) v2 ->
    eqv lhs (app v1 v2)
useS2 ca g x y v1 e0 e1 e2 = case apply2 ca g x y of
    Reveal gxy Refl -> caTrans ca e0 (caTrans ca (caAppL ca gxy e1) (caAppR ca v1 e2))

-- | Chain helper for 'B3C': @lhs ~ f v@ from @lhs ~ f gxyz@ and @gxyz ~ v@.
useB3 ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (k :: a) (s :: a) (eqv :: a -> a -> Type) (lhs :: a) (gxyz :: a) (v :: a).
    IsCombinatoryAlgebra a app k s eqv ->
    foreach (f :: a) ->
    eqv lhs (app f gxyz) ->
    eqv gxyz v ->
    eqv lhs (app f v)
useB3 ca f e0 ev = caTrans ca e0 (caAppR ca f ev)

-- | Chain helper for 'S3C': @lhs ~ v1 v2@ from @lhs ~ fxyz (g x y z)@, @fxyz ~ v1@, @g x y z ~ v2@.
useS3 ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (k :: a) (s :: a) (eqv :: a -> a -> Type) (lhs :: a) (fxyz :: a) (v2 :: a).
    IsCombinatoryAlgebra a app k s eqv ->
    foreach (g :: a) (x :: a) (y :: a) (z :: a) (v1 :: a) ->
    eqv lhs (app fxyz (app (app (app g x) y) z)) ->
    eqv fxyz v1 ->
    eqv (app (app (app g x) y) z) v2 ->
    eqv lhs (app v1 v2)
useS3 ca g x y z v1 e0 e1 e2 = case apply2 ca g x y of
    Reveal gxy Refl -> case caApply ca gxy z of
        Reveal gxyz Refl -> caTrans ca e0 (caTrans ca (caAppL ca gxyz e1) (caAppR ca v1 e2))

-- | Apply 'poFst' equivalence to an inner realizer equivalence.
useP1Of ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (s :: a) (eqv :: a -> a -> Type) (lhs :: a).
    foreach (k :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    foreach (u :: a) (v :: a) ->
    eqv lhs (P1 app k u) ->
    eqv u v ->
    eqv lhs (P1 app k v)
useP1Of k ca u v eFst euv = caTrans ca eFst (p1Eq k ca u v euv)

-- | Apply 'poSnd' equivalence to an inner realizer equivalence.
useP2Of ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (lhs :: a).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    foreach (u :: a) (v :: a) ->
    eqv lhs (P2 app k s u) ->
    eqv u v ->
    eqv lhs (P2 app k s v)
useP2Of k s ca u v eSnd euv = caTrans ca eSnd (p2Eq k s ca u v euv)

-- ---------------------------------------------------------------------------
-- 2. Carriers, existentials, objects, morphisms, and equality
-- ---------------------------------------------------------------------------

-- | Matchable realizability predicate type (carrier of @Omega@).
type RTPred :: Type -> Type
type RTPred a = a %Matchable -> Type

-- | Matchable realizability relation type (carrier of @Y^X@).
type RTRel :: Type -> Type -> Type -> Type
type RTRel a x y = x %Matchable -> y %Matchable -> a %Matchable -> Type

-- | Unit carrier for the terminal partial setoid.
data RTUnit = MkRTUnit

-- | Pair carrier for binary products and pullbacks in @RT(A)@.
data RTPair (x :: Type) (y :: Type) where
    MkRTPair :: forall (x :: Type) (y :: Type). x -> y -> RTPair x y

-- | First type-level projection from 'RTPair'.
type family PairFst (p :: RTPair x y) :: x where
    PairFst (MkRTPair v _) = v

-- | Second type-level projection from 'RTPair'.
type family PairSnd (p :: RTPair x y) :: y where
    PairSnd (MkRTPair _ w) = w

-- | Saturation of an arbitrary predicate under @eqv@.
data SatPred (a :: Type) (eqv :: a -> a -> Type) (p :: a -> Type) (r :: a) where
    MkSatPred ::
        forall (a :: Type) (eqv :: a -> a -> Type) (p :: a -> Type) (r :: a).
        foreach (r' :: a) ->
        eqv r r' ->
        p r' ->
        SatPred a eqv p r

-- | Introduce a saturated predicate witness directly.
satPredIntro ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (k :: a) (s :: a) (eqv :: a -> a -> Type) (p :: a -> Type).
    IsCombinatoryAlgebra a app k s eqv ->
    foreach (r :: a) ->
    p r ->
    SatPred a eqv p r
satPredIntro ca r pr = MkSatPred r (caRefl ca r) pr

-- | Saturation preserves 'SatPred'.
satPredSat ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (k :: a) (s :: a) (eqv :: a -> a -> Type) (p :: a -> Type).
    IsCombinatoryAlgebra a app k s eqv ->
    foreach (r1 :: a) (r2 :: a) ->
    eqv r1 r2 ->
    SatPred a eqv p r2 ->
    SatPred a eqv p r1
satPredSat ca _ _ e12 (MkSatPred r' e2' pr) = MkSatPred r' (caTrans ca e12 e2') pr

-- | Erased existential witness for a relation @relF v w r@.
data SomeRel (a :: Type) (x :: Type) (y :: Type) (relF :: x -> y -> a -> Type) (v :: x) (r :: a) where
    MkSomeRel ::
        forall (a :: Type) (x :: Type) (y :: Type) (relF :: x -> y -> a -> Type) {v :: x} {w :: y} {r :: a}.
        relF v w r ->
        SomeRel a x y relF v r

-- | Erased existential witness for a saturated relation @SatPred (f v w) r@.
data SomeSatRel (a :: Type) (eqv :: a -> a -> Type) (x :: Type) (y :: Type) (f :: x -> y -> a -> Type) (v :: x) (r :: a) where
    MkSomeSatRel ::
        forall (a :: Type) (eqv :: a -> a -> Type) (x :: Type) (y :: Type) (f :: x -> y -> a -> Type) {v :: x} {w :: y} {r :: a}.
        SatPred a eqv (f v w) r ->
        SomeSatRel a eqv x y f v r

-- | Object of @RT(A)@: a carrier with a tracked partial equivalence relation.
type RTSet ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    (a -> a -> Type) ->
    forall (x :: Type) ->
    (x -> x -> a -> Type) ->
    Type
data RTSet a app eqv x eqX where
    MkRTSet ::
        forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> a -> Type).
        (forall {v1 :: x} {v2 :: x}. foreach (r1 :: a) (r2 :: a) -> eqv r1 r2 -> eqX v1 v2 r2 -> eqX v1 v2 r1) ->
        foreach (rsym :: a) ->
        (forall {v1 :: x} {v2 :: x}. foreach (r :: a) -> eqX v1 v2 r -> eqX v2 v1 (app rsym r)) ->
        foreach (rtrans :: a) ->
        (forall {v1 :: x} {v2 :: x} {v3 :: x}. foreach (r1 :: a) (r2 :: a) -> eqX v1 v2 r1 -> eqX v2 v3 r2 -> eqX v1 v3 (app (app rtrans r1) r2)) ->
        RTSet a app eqv x eqX

-- | Morphism of @RT(A)@: a tracked functional relation between partial setoids.
type RTMor ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    (a -> a -> Type) ->
    forall (x :: Type) ->
    (x -> x -> a -> Type) ->
    forall (y :: Type) ->
    (y -> y -> a -> Type) ->
    (x -> y -> a -> Type) ->
    Type
data RTMor a app eqv x eqX y eqY relF where
    MkRTMor ::
        forall
            (a :: Type)
            {m :: Matchability}
            (app :: a %m -> a %m -> a)
            (eqv :: a -> a -> Type)
            (x :: Type)
            (eqX :: x -> x -> a -> Type)
            (y :: Type)
            (eqY :: y -> y -> a -> Type)
            (relF :: x -> y -> a -> Type).
        RTSet a app eqv x eqX ->
        RTSet a app eqv y eqY ->
        (forall {v :: x} {w :: y}. foreach (r1 :: a) (r2 :: a) -> eqv r1 r2 -> relF v w r2 -> relF v w r1) ->
        foreach (rStrictL :: a) ->
        (forall {v :: x} {w :: y}. foreach (r :: a) -> relF v w r -> eqX v v (app rStrictL r)) ->
        foreach (rStrictR :: a) ->
        (forall {v :: x} {w :: y}. foreach (r :: a) -> relF v w r -> eqY w w (app rStrictR r)) ->
        foreach (rRel :: a) ->
        ( forall {v1 :: x} {v2 :: x} {w1 :: y} {w2 :: y}.
          foreach (rf :: a) (rx :: a) (ry :: a) ->
          relF v1 w1 rf ->
          eqX v1 v2 rx ->
          eqY w1 w2 ry ->
          relF v2 w2 (app (app (app rRel rf) rx) ry)
        ) ->
        foreach (rSv :: a) ->
        (forall {v :: x} {w1 :: y} {w2 :: y}. foreach (r1 :: a) (r2 :: a) -> relF v w1 r1 -> relF v w2 r2 -> eqY w1 w2 (app (app rSv r1) r2)) ->
        foreach (rTot :: a) ->
        (forall {v :: x}. foreach (rx :: a) -> eqX v v rx -> SomeRel a x y relF v (app rTot rx)) ->
        RTMor a app eqv x eqX y eqY relF

-- | Domain object of a morphism in @RT(A)@.
rtMorDom ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> a -> Type) (y :: Type) (eqY :: y -> y -> a -> Type) (relF :: x -> y -> a -> Type).
    RTMor a app eqv x eqX y eqY relF ->
    RTSet a app eqv x eqX
rtMorDom (MkRTMor setX _ _ _ _ _ _ _ _ _ _ _ _) = setX

-- | Codomain object of a morphism in @RT(A)@.
rtMorCod ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> a -> Type) (y :: Type) (eqY :: y -> y -> a -> Type) (relF :: x -> y -> a -> Type).
    RTMor a app eqv x eqX y eqY relF ->
    RTSet a app eqv y eqY
rtMorCod (MkRTMor _ setY _ _ _ _ _ _ _ _ _ _ _) = setY

-- | Equality of morphisms in @RT(A)@: tracked bi-implication of relations.
type RTMorEq ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    forall (x :: Type) ->
    forall (y :: Type) ->
    (x -> y -> a -> Type) ->
    (x -> y -> a -> Type) ->
    Type
data RTMorEq a app x y relF relG where
    MkRTMorEq ::
        forall
            (a :: Type)
            {m :: Matchability}
            (app :: a %m -> a %m -> a)
            (x :: Type)
            (y :: Type)
            (relF :: x -> y -> a -> Type)
            (relG :: x -> y -> a -> Type).
        foreach (eLR :: a) ->
        (forall {v :: x} {w :: y}. foreach (r :: a) -> relF v w r -> relG v w (app eLR r)) ->
        foreach (eRL :: a) ->
        (forall {v :: x} {w :: y}. foreach (r :: a) -> relG v w r -> relF v w (app eRL r)) ->
        RTMorEq a app x y relF relG

-- | Composition of relations in @RT(A)@.
type RTComp ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    a ->
    a ->
    forall (x :: Type) ->
    forall (y :: Type) ->
    forall (z :: Type) ->
    (x -> y -> a -> Type) ->
    (y -> z -> a -> Type) ->
    x ->
    z ->
    a ->
    Type
data RTComp a app k s x y z relF relG v u r where
    MkRTComp ::
        forall
            (a :: Type)
            {m :: Matchability}
            (app :: a %m -> a %m -> a)
            (k :: a)
            (s :: a)
            (x :: Type)
            (y :: Type)
            (z :: Type)
            (relF :: x -> y -> a -> Type)
            (relG :: y -> z -> a -> Type)
            {v :: x}
            {u :: z}
            {w :: y}
            {r :: a}.
        relF v w (P1 app k r) ->
        relG w u (P2 app k s r) ->
        RTComp a app k s x y z relF relG v u r

-- | Isomorphism in @RT(A)@.
type RTIso ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    (a -> a -> Type) ->
    a ->
    a ->
    forall (x :: Type) ->
    (x -> x -> a -> Type) ->
    forall (y :: Type) ->
    (y -> y -> a -> Type) ->
    (x -> y -> a -> Type) ->
    (y -> x -> a -> Type) ->
    Type
data RTIso a app eqv k s x eqX y eqY relF relG where
    MkRTIso ::
        forall
            (a :: Type)
            {m :: Matchability}
            (app :: a %m -> a %m -> a)
            (eqv :: a -> a -> Type)
            (k :: a)
            (s :: a)
            (x :: Type)
            (eqX :: x -> x -> a -> Type)
            (y :: Type)
            (eqY :: y -> y -> a -> Type)
            (relF :: x -> y -> a -> Type)
            (relG :: y -> x -> a -> Type).
        RTMor a app eqv x eqX y eqY relF ->
        RTMor a app eqv y eqY x eqX relG ->
        RTMorEq a app x x (RTComp a app k s x y x relF relG) eqX ->
        RTMorEq a app y y (RTComp a app k s y x y relG relF) eqY ->
        RTIso a app eqv k s x eqX y eqY relF relG

-- | Left existence tracker: @eqX v1 v2 r -> eqX v1 v1 (app c r)@.
type RTExL :: forall (a :: Type) -> forall {m :: Matchability}. (a %m -> a %m -> a) -> forall (x :: Type) -> (x -> x -> a -> Type) -> Type
data RTExL a app x eqX where
    MkRTExL ::
        forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (x :: Type) (eqX :: x -> x -> a -> Type).
        foreach (c :: a) ->
        (forall {v1 :: x} {v2 :: x}. foreach (r :: a) -> eqX v1 v2 r -> eqX v1 v1 (app c r)) ->
        RTExL a app x eqX

-- | Right existence tracker: @eqX v1 v2 r -> eqX v2 v2 (app c r)@.
type RTExR :: forall (a :: Type) -> forall {m :: Matchability}. (a %m -> a %m -> a) -> forall (x :: Type) -> (x -> x -> a -> Type) -> Type
data RTExR a app x eqX where
    MkRTExR ::
        forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (x :: Type) (eqX :: x -> x -> a -> Type).
        foreach (c :: a) ->
        (forall {v1 :: x} {v2 :: x}. foreach (r :: a) -> eqX v1 v2 r -> eqX v2 v2 (app c r)) ->
        RTExR a app x eqX

-- | Derive left existence from symmetry and transitivity: @c = S rtrans rsym@.
rtExL ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (k :: a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> a -> Type).
    foreach (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTSet a app eqv x eqX ->
    RTExL a app x eqX
rtExL s ca (MkRTSet sat rsym hsym rtrans htrans) = case mkS1C s ca rtrans rsym of
    MkS1C c law ->
        MkRTExL
            c
            ( \r eq -> case caApply ca c r of
                Reveal cr Refl -> case caApply ca rsym r of
                    Reveal sr Refl -> case apply2 ca rtrans r sr of
                        Reveal trsr Refl -> sat cr trsr (law r) (htrans r sr eq (hsym r eq))
            )

-- | Derive right existence from symmetry and transitivity: @c = S (B rtrans rsym) I@.
rtExR ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTSet a app eqv x eqX ->
    RTExR a app x eqX
rtExR k s ca (MkRTSet sat rsym hsym rtrans htrans) = case mkIdC k s ca of
    MkIdC ic lawI -> case mkCompC k s ca rtrans rsym of
        MkCompC bts lawB -> case mkS1C s ca bts ic of
            MkS1C c lawS ->
                MkRTExR
                    c
                    ( \r eq -> case caApply ca c r of
                        Reveal cr Refl -> case caApply ca rsym r of
                            Reveal sr Refl -> case caApply ca rtrans sr of
                                Reveal trs Refl -> case caApply ca trs r of
                                    Reveal res Refl ->
                                        let e1 = useS1 ca ic r trs (lawS r) (lawB r) (lawI r)
                                         in sat cr res e1 (htrans sr r (hsym r eq) eq)
                    )

-- | Reflexivity of 'RTMorEq'.
rtMorEqRefl ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> a -> Type) (y :: Type) (eqY :: y -> y -> a -> Type) (relF :: x -> y -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTMor a app eqv x eqX y eqY relF ->
    RTMorEq a app x y relF relF
rtMorEqRefl k s ca (MkRTMor _ _ sat _ _ _ _ _ _ _ _ _ _) = case mkIdC k s ca of
    MkIdC ic lawI ->
        let go :: forall {v :: x} {w :: y}. foreach (r :: a) -> relF v w r -> relF v w (app ic r)
            go r rf = case caApply ca ic r of
                Reveal ir Refl -> sat ir r (lawI r) rf
         in MkRTMorEq ic go ic go

-- | Symmetry of 'RTMorEq'.
rtMorEqSym ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (x :: Type) (y :: Type) (relF :: x -> y -> a -> Type) (relG :: x -> y -> a -> Type).
    RTMorEq a app x y relF relG ->
    RTMorEq a app x y relG relF
rtMorEqSym (MkRTMorEq eLR hLR eRL hRL) = MkRTMorEq eRL hRL eLR hLR

-- | Transitivity of 'RTMorEq'.
rtMorEqTrans ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> a -> Type)
        (relF :: x -> y -> a -> Type)
        (relG :: x -> y -> a -> Type)
        (relH :: x -> y -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTMor a app eqv x eqX y eqY relF ->
    RTMor a app eqv x eqX y eqY relH ->
    RTMorEq a app x y relF relG ->
    RTMorEq a app x y relG relH ->
    RTMorEq a app x y relF relH
rtMorEqTrans k s ca (MkRTMor _ _ satF _ _ _ _ _ _ _ _ _ _) (MkRTMor _ _ satH _ _ _ _ _ _ _ _ _ _) (MkRTMorEq e12 h12 e21 h21) (MkRTMorEq e23 h23 e32 h32) =
    case mkCompC k s ca e23 e12 of
        MkCompC cLR lawLR -> case mkCompC k s ca e21 e32 of
            MkCompC cRL lawRL ->
                MkRTMorEq
                    cLR
                    ( \r rf -> case caApply ca cLR r of
                        Reveal cr Refl -> case caApply ca e12 r of
                            Reveal r12 Refl -> case caApply ca e23 r12 of
                                Reveal r23 Refl -> satH cr r23 (lawLR r) (h23 r12 (h12 r rf))
                    )
                    cRL
                    ( \r rh -> case caApply ca cRL r of
                        Reveal cr Refl -> case caApply ca e32 r of
                            Reveal r32 Refl -> case caApply ca e21 r32 of
                                Reveal r21 Refl -> satF cr r21 (lawRL r) (h21 r32 (h32 r rh))
                    )

{- | One-direction morphism equality lemma (van Oosten Proposition 2.1.2):
a single tracked implication @F => G@ between valid functional relations
implies the reverse tracked implication @G => F@, hence @RTMorEq F G@.
-}
rtMorEqFromLeft ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> a -> Type)
        (relF :: x -> y -> a -> Type)
        (relG :: x -> y -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTMor a app eqv x eqX y eqY relF ->
    RTMor a app eqv x eqX y eqY relG ->
    foreach (eLR :: a) ->
    (forall {v :: x} {w :: y}. foreach (r :: a) -> relF v w r -> relG v w (app eLR r)) ->
    RTMorEq a app x y relF relG
rtMorEqFromLeft
    k
    s
    ca
    (MkRTMor _ _ satF _ _ _ _ rRelF hRelF _ _ rTotF hTotF)
    (MkRTMor _ _ _ rStrictLG hStrictLG _ _ _ _ rSvG hSvG _ _)
    eLR
    hLR =
        case mkCompC k s ca rTotF rStrictLG of
            MkCompC tF lawTF -> case mkCompC k s ca eLR tF of
                MkCompC gF lawGF -> case mkCompC k s ca rSvG gF of
                    MkCompC svF lawSvF -> case mkIdC k s ca of
                        MkIdC ic lawI -> case mkS1C s ca svF ic of
                            MkS1C eqYComb lawEqY -> case mkCompC k s ca rRelF tF of
                                MkCompC rel1 lawRel1 -> case mkS1C s ca rel1 rStrictLG of
                                    MkS1C rel2 lawRel2 -> case mkS1C s ca rel2 eqYComb of
                                        MkS1C eRL lawRL ->
                                            MkRTMorEq
                                                eLR
                                                hLR
                                                eRL
                                                ( \r rg -> case caApply ca rStrictLG r of
                                                    Reveal rx Refl ->
                                                        let ex = hStrictLG r rg
                                                         in case hTotF rx ex of
                                                                MkSomeRel rf' -> case caApply ca rTotF rx of
                                                                    Reveal rtf Refl -> case caApply ca eLR rtf of
                                                                        Reveal rg' Refl ->
                                                                            let g' = hLR rtf rf'
                                                                                ey = hSvG rg' r g' rg
                                                                             in case caApply ca rSvG rg' of
                                                                                    Reveal svrg' Refl -> case caApply ca svrg' r of
                                                                                        Reveal rey Refl ->
                                                                                            let rfOut = hRelF rtf rx rey rf' ex ey
                                                                                             in case caApply ca eRL r of
                                                                                                    Reveal cr Refl -> case caApply ca rRelF rtf of
                                                                                                        Reveal relf1 Refl -> case caApply ca relf1 rx of
                                                                                                            Reveal relfx Refl -> case caApply ca relfx rey of
                                                                                                                Reveal res Refl ->
                                                                                                                    let eTF = lawTF r
                                                                                                                        eGF = useComp ca eLR (lawGF r) eTF
                                                                                                                        eSvF = useComp ca rSvG (lawSvF r) eGF
                                                                                                                        eEqY = useS1 ca ic r svrg' (lawEqY r) eSvF (lawI r)
                                                                                                                        eR1 = useComp ca rRelF (lawRel1 r) eTF
                                                                                                                        eR2 = useS1 ca rStrictLG r relf1 (lawRel2 r) eR1 (caRefl ca rx)
                                                                                                                        eAll = useS1 ca eqYComb r relfx (lawRL r) eR2 eEqY
                                                                                                                     in satF cr res eAll rfOut
                                                )

-- ---------------------------------------------------------------------------
-- 3. Identity, composition, and category laws
-- ---------------------------------------------------------------------------

-- | Identity morphism @id_X : X -> X@ in @RT(A)@.
idRT ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTSet a app eqv x eqX ->
    RTMor a app eqv x eqX x eqX eqX
idRT k s ca setX@(MkRTSet sat rsym hsym rtrans htrans) =
    case rtExL s ca setX of
        MkRTExL exL hExL -> case rtExR k s ca setX of
            MkRTExR exR hExR -> case mkIdC k s ca of
                MkIdC ic lawI ->
                    case mkArg31C k s ca of
                        MkArg31C a1 l1 -> case mkArg32C k ca of
                            MkArg32C a2 l2 -> case mkArg33C k s ca of
                                MkArg33C a3 l3 -> case mkB3C k s ca rsym a2 of
                                    MkB3C sym2 lSym2 -> case mkB3C k s ca rtrans sym2 of
                                        MkB3C trL lTrL -> case mkB3C k s ca rtrans a1 of
                                            MkB3C tr1 lTr1 -> case mkS3C k s ca tr1 a3 of
                                                MkS3C inner lInner -> case mkS3C k s ca trL inner of
                                                    MkS3C rRel lRel ->
                                                        case mkArg21C k ca of
                                                            MkArg21C b1 lb1 -> case mkArg22C k s ca of
                                                                MkArg22C b2 lb2 -> case mkB2C k s ca rsym b1 of
                                                                    MkB2C sym1 lSym1 -> case mkB2C k s ca rtrans sym1 of
                                                                        MkB2C trS lTrS -> case mkS2C k s ca trS b2 of
                                                                            MkS2C rSv lSv ->
                                                                                MkRTMor
                                                                                    setX
                                                                                    setX
                                                                                    sat
                                                                                    exL
                                                                                    hExL
                                                                                    exR
                                                                                    hExR
                                                                                    rRel
                                                                                    ( \rf rx ry eq0 eq1 eq2 ->
                                                                                        case caApply ca rsym rx of
                                                                                            Reveal srx Refl -> case caApply ca rtrans srx of
                                                                                                Reveal tsx Refl -> case caApply ca rtrans rf of
                                                                                                    Reveal trf Refl -> case caApply ca trf ry of
                                                                                                        Reveal t02 Refl -> case caApply ca tsx t02 of
                                                                                                            Reveal res Refl -> case apply2 ca rRel rf rx of
                                                                                                                Reveal rel12 Refl -> case caApply ca rel12 ry of
                                                                                                                    Reveal cr Refl ->
                                                                                                                        let eSym = useB3 ca rsym (lSym2 rf rx ry) (l2 rf rx ry)
                                                                                                                            eTrL = useB3 ca rtrans (lTrL rf rx ry) eSym
                                                                                                                            eTr1 = useB3 ca rtrans (lTr1 rf rx ry) (l1 rf rx ry)
                                                                                                                            eIn = useS3 ca a3 rf rx ry trf (lInner rf rx ry) eTr1 (l3 rf rx ry)
                                                                                                                            eAll = useS3 ca inner rf rx ry tsx (lRel rf rx ry) eTrL eIn
                                                                                                                         in sat cr res eAll (htrans srx t02 (hsym rx eq1) (htrans rf ry eq0 eq2))
                                                                                    )
                                                                                    rSv
                                                                                    ( \r1 r2 eq1 eq2 ->
                                                                                        case caApply ca rsym r1 of
                                                                                            Reveal sr1 Refl -> case caApply ca rtrans sr1 of
                                                                                                Reveal tsr1 Refl -> case caApply ca tsr1 r2 of
                                                                                                    Reveal res Refl -> case apply2 ca rSv r1 r2 of
                                                                                                        Reveal cr Refl ->
                                                                                                            let eSym = useB2 ca rsym (lSym1 r1 r2) (lb1 r1 r2)
                                                                                                                eTr = useB2 ca rtrans (lTrS r1 r2) eSym
                                                                                                                eAll = useS2 ca b2 r1 r2 tsr1 (lSv r1 r2) eTr (lb2 r1 r2)
                                                                                                             in sat cr res eAll (htrans sr1 r2 (hsym r1 eq1) eq2)
                                                                                    )
                                                                                    ic
                                                                                    ( \rx ex -> case caApply ca ic rx of
                                                                                        Reveal irx Refl -> MkSomeRel (sat irx rx (lawI rx) ex)
                                                                                    )

-- | Composition of morphisms @G . F : X -> Z@ in @RT(A)@.
compRT ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> a -> Type)
        (z :: Type)
        (eqZ :: z -> z -> a -> Type)
        (relF :: x -> y -> a -> Type)
        (relG :: y -> z -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTMor a app eqv x eqX y eqY relF ->
    RTMor a app eqv y eqY z eqZ relG ->
    RTMor a app eqv x eqX z eqZ (RTComp a app k s x y z relF relG)
compRT
    k
    s
    ca
    (MkRTMor setX@(MkRTSet satX _ _ _ _) _ satF rSLF hSLF rSRF hSRF rRelF hRelF rSvF hSvF rTotF hTotF)
    (MkRTMor _ setZ@(MkRTSet satZ _ _ _ _) satG _ _ rSRG hSRG rRelG hRelG rSvG hSvG rTotG hTotG) =
        case mkPairOps k s ca of
            po@(MkPairOps _ _ pFst lFst pSnd lSnd _ _ _) ->
                let satComp ::
                        forall {v :: x} {u :: z}.
                        foreach (r1 :: a) (r2 :: a) ->
                        eqv r1 r2 ->
                        RTComp a app k s x y z relF relG v u r2 ->
                        RTComp a app k s x y z relF relG v u r1
                    satComp r1 r2 e12 (MkRTComp rf rg) =
                        case caApply ca r1 k of
                            Reveal r11 Refl -> case caApply ca r2 k of
                                Reveal r21 Refl -> case kiComb k s ca of
                                    Reveal ki Refl -> case caApply ca r1 ki of
                                        Reveal r12 Refl -> case caApply ca r2 ki of
                                            Reveal r22 Refl ->
                                                MkRTComp
                                                    (satF r11 r21 (p1Eq k ca r1 r2 e12) rf)
                                                    (satG r12 r22 (p2Eq k s ca r1 r2 e12) rg)
                 in case mkCompC k s ca rSLF pFst of
                        MkCompC rStrictL lStrictL -> case mkCompC k s ca rSRG pSnd of
                            MkCompC rStrictR lStrictR ->
                                case mkArg31C k s ca of
                                    MkArg31C a1 l1 -> case mkArg32C k ca of
                                        MkArg32C a2 l2 -> case mkArg33C k s ca of
                                            MkArg33C a3 l3 -> case mkB3C k s ca pFst a1 of
                                                MkB3C pf1 lPf1 -> case mkB3C k s ca pSnd a1 of
                                                    MkB3C ps1 lPs1 -> case mkB3C k s ca rSRF pf1 of
                                                        MkB3C ey1 lEy1 -> case mkB3C k s ca rRelF pf1 of
                                                            MkB3C rfA lRfA -> case mkS3C k s ca rfA a2 of
                                                                MkS3C rfB lRfB -> case mkS3C k s ca rfB ey1 of
                                                                    MkS3C leftC lLeftC -> case mkB3C k s ca rRelG ps1 of
                                                                        MkB3C rgA lRgA -> case mkS3C k s ca rgA ey1 of
                                                                            MkS3C rgB lRgB -> case mkS3C k s ca rgB a3 of
                                                                                MkS3C rightC lRightC -> case mkFork3C k s ca po leftC rightC of
                                                                                    MkFork3C rRel lRelP1 lRelP2 ->
                                                                                        case mkArg21C k ca of
                                                                                            MkArg21C b1 lb1 -> case mkArg22C k s ca of
                                                                                                MkArg22C b2 lb2 -> case mkB2C k s ca pFst b1 of
                                                                                                    MkB2C bf1 lBf1 -> case mkB2C k s ca pFst b2 of
                                                                                                        MkB2C bf2 lBf2 -> case mkB2C k s ca pSnd b1 of
                                                                                                            MkB2C bs1 lBs1 -> case mkB2C k s ca pSnd b2 of
                                                                                                                MkB2C bs2 lBs2 -> case mkB2C k s ca rSvF bf1 of
                                                                                                                    MkB2C svFA lSvFA -> case mkS2C k s ca svFA bf2 of
                                                                                                                        MkS2C svY lSvY -> case mkB2C k s ca rSRG bs1 of
                                                                                                                            MkB2C srZ1 lSrZ1 -> case mkB2C k s ca rRelG bs1 of
                                                                                                                                MkB2C rg1 lRg1 -> case mkS2C k s ca rg1 svY of
                                                                                                                                    MkS2C rg2 lRg2 -> case mkS2C k s ca rg2 srZ1 of
                                                                                                                                        MkS2C rg3 lRg3 -> case mkB2C k s ca rSvG rg3 of
                                                                                                                                            MkB2C svGA lSvGA -> case mkS2C k s ca svGA bs2 of
                                                                                                                                                MkS2C rSv lSv ->
                                                                                                                                                    case mkCompC k s ca rSRF rTotF of
                                                                                                                                                        MkCompC yTot lYTot -> case mkCompC k s ca rTotG yTot of
                                                                                                                                                            MkCompC gTot lGTot -> case mkFork1C k s ca po rTotF gTot of
                                                                                                                                                                MkFork1C rTot lTotP1 lTotP2 ->
                                                                                                                                                                    MkRTMor
                                                                                                                                                                        setX
                                                                                                                                                                        setZ
                                                                                                                                                                        satComp
                                                                                                                                                                        rStrictL
                                                                                                                                                                        ( \r (MkRTComp rf _) -> case caApply ca r k of
                                                                                                                                                                            Reveal r1 Refl -> case caApply ca rSLF r1 of
                                                                                                                                                                                Reveal res Refl -> case caApply ca rStrictL r of
                                                                                                                                                                                    Reveal cr Refl ->
                                                                                                                                                                                        satX cr res (useComp ca rSLF (lStrictL r) (lFst r)) (hSLF r1 rf)
                                                                                                                                                                        )
                                                                                                                                                                        rStrictR
                                                                                                                                                                        ( \r (MkRTComp _ rg) -> case kiComb k s ca of
                                                                                                                                                                            Reveal ki Refl -> case caApply ca r ki of
                                                                                                                                                                                Reveal r2 Refl -> case caApply ca rSRG r2 of
                                                                                                                                                                                    Reveal res Refl -> case caApply ca rStrictR r of
                                                                                                                                                                                        Reveal cr Refl ->
                                                                                                                                                                                            satZ cr res (useComp ca rSRG (lStrictR r) (lSnd r)) (hSRG r2 rg)
                                                                                                                                                                        )
                                                                                                                                                                        rRel
                                                                                                                                                                        ( \r rx rz (MkRTComp rf rg) ex ez ->
                                                                                                                                                                            case caApply ca r k of
                                                                                                                                                                                Reveal r1 Refl -> case kiComb k s ca of
                                                                                                                                                                                    Reveal ki Refl -> case caApply ca r ki of
                                                                                                                                                                                        Reveal r2 Refl -> case caApply ca rSRF r1 of
                                                                                                                                                                                            Reveal ry Refl -> case caApply ca rRelF r1 of
                                                                                                                                                                                                Reveal relf1 Refl -> case caApply ca relf1 rx of
                                                                                                                                                                                                    Reveal relfx Refl -> case caApply ca relfx ry of
                                                                                                                                                                                                        Reveal resL Refl -> case caApply ca rRelG r2 of
                                                                                                                                                                                                            Reveal relg1 Refl -> case caApply ca relg1 ry of
                                                                                                                                                                                                                Reveal relgy Refl -> case caApply ca relgy rz of
                                                                                                                                                                                                                    Reveal resR Refl -> case apply2 ca rRel r rx of
                                                                                                                                                                                                                        Reveal rel12 Refl -> case caApply ca rel12 rz of
                                                                                                                                                                                                                            Reveal cr Refl -> case caApply ca cr k of
                                                                                                                                                                                                                                Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                                                                                                                                    Reveal cr2 Refl ->
                                                                                                                                                                                                                                        case apply2 ca a1 r rx of
                                                                                                                                                                                                                                            Reveal a12 Refl -> case caApply ca a12 rz of
                                                                                                                                                                                                                                                Reveal a1v Refl ->
                                                                                                                                                                                                                                                    let eP1' = caTrans ca (lPf1 r rx rz) (useP1Of k ca a1v r (lFst a1v) (l1 r rx rz))
                                                                                                                                                                                                                                                        eP2' = caTrans ca (lPs1 r rx rz) (useP2Of k s ca a1v r (lSnd a1v) (l1 r rx rz))
                                                                                                                                                                                                                                                        eEy' = useB3 ca rSRF (lEy1 r rx rz) eP1'
                                                                                                                                                                                                                                                        eRfA' = useB3 ca rRelF (lRfA r rx rz) eP1'
                                                                                                                                                                                                                                                        eRfB' = useS3 ca a2 r rx rz relf1 (lRfB r rx rz) eRfA' (l2 r rx rz)
                                                                                                                                                                                                                                                        eL' = useS3 ca ey1 r rx rz relfx (lLeftC r rx rz) eRfB' eEy'
                                                                                                                                                                                                                                                        eRgA' = useB3 ca rRelG (lRgA r rx rz) eP2'
                                                                                                                                                                                                                                                        eRgB' = useS3 ca ey1 r rx rz relg1 (lRgB r rx rz) eRgA' eEy'
                                                                                                                                                                                                                                                        eR' = useS3 ca a3 r rx rz relgy (lRightC r rx rz) eRgB' (l3 r rx rz)
                                                                                                                                                                                                                                                        ey = hSRF r1 rf
                                                                                                                                                                                                                                                     in MkRTComp
                                                                                                                                                                                                                                                            (satF cr1 resL (caTrans ca (lRelP1 r rx rz) eL') (hRelF r1 rx ry rf ex ey))
                                                                                                                                                                                                                                                            (satG cr2 resR (caTrans ca (lRelP2 r rx rz) eR') (hRelG r2 ry rz rg ey ez))
                                                                                                                                                                        )
                                                                                                                                                                        rSv
                                                                                                                                                                        ( \r1 r2 (MkRTComp rf1 rg1v) (MkRTComp rf2 rg2v) ->
                                                                                                                                                                            case kiComb k s ca of
                                                                                                                                                                                Reveal ki Refl -> case caApply ca r1 k of
                                                                                                                                                                                    Reveal r11 Refl -> case caApply ca r1 ki of
                                                                                                                                                                                        Reveal r12 Refl -> case caApply ca r2 k of
                                                                                                                                                                                            Reveal r21 Refl -> case caApply ca r2 ki of
                                                                                                                                                                                                Reveal r22 Refl -> case caApply ca rSvF r11 of
                                                                                                                                                                                                    Reveal svf1 Refl -> case caApply ca svf1 r21 of
                                                                                                                                                                                                        Reveal rvy Refl -> case caApply ca rSRG r12 of
                                                                                                                                                                                                            Reveal rz1 Refl -> case caApply ca rRelG r12 of
                                                                                                                                                                                                                Reveal rg1a Refl -> case caApply ca rg1a rvy of
                                                                                                                                                                                                                    Reveal rg1b Refl -> case caApply ca rg1b rz1 of
                                                                                                                                                                                                                        Reveal rg1c Refl -> case caApply ca rSvG rg1c of
                                                                                                                                                                                                                            Reveal svg1 Refl -> case caApply ca svg1 r22 of
                                                                                                                                                                                                                                Reveal res Refl -> case apply2 ca rSv r1 r2 of
                                                                                                                                                                                                                                    Reveal cr Refl -> case apply2 ca b1 r1 r2 of
                                                                                                                                                                                                                                        Reveal b1v Refl -> case apply2 ca b2 r1 r2 of
                                                                                                                                                                                                                                            Reveal b2v Refl ->
                                                                                                                                                                                                                                                let eF1 = caTrans ca (lBf1 r1 r2) (useP1Of k ca b1v r1 (lFst b1v) (lb1 r1 r2))
                                                                                                                                                                                                                                                    eF2 = caTrans ca (lBf2 r1 r2) (useP1Of k ca b2v r2 (lFst b2v) (lb2 r1 r2))
                                                                                                                                                                                                                                                    eS1 = caTrans ca (lBs1 r1 r2) (useP2Of k s ca b1v r1 (lSnd b1v) (lb1 r1 r2))
                                                                                                                                                                                                                                                    eS2 = caTrans ca (lBs2 r1 r2) (useP2Of k s ca b2v r2 (lSnd b2v) (lb2 r1 r2))
                                                                                                                                                                                                                                                    eSvFA = useB2 ca rSvF (lSvFA r1 r2) eF1
                                                                                                                                                                                                                                                    eSvY = useS2 ca bf2 r1 r2 svf1 (lSvY r1 r2) eSvFA eF2
                                                                                                                                                                                                                                                    eSrZ = useB2 ca rSRG (lSrZ1 r1 r2) eS1
                                                                                                                                                                                                                                                    eRg1 = useB2 ca rRelG (lRg1 r1 r2) eS1
                                                                                                                                                                                                                                                    eRg2 = useS2 ca svY r1 r2 rg1a (lRg2 r1 r2) eRg1 eSvY
                                                                                                                                                                                                                                                    eRg3 = useS2 ca srZ1 r1 r2 rg1b (lRg3 r1 r2) eRg2 eSrZ
                                                                                                                                                                                                                                                    eSvGA = useB2 ca rSvG (lSvGA r1 r2) eRg3
                                                                                                                                                                                                                                                    eAll = useS2 ca bs2 r1 r2 svg1 (lSv r1 r2) eSvGA eS2
                                                                                                                                                                                                                                                    ey = hSvF r11 r21 rf1 rf2
                                                                                                                                                                                                                                                    ez1 = hSRG r12 rg1v
                                                                                                                                                                                                                                                    rg1' = hRelG r12 rvy rz1 rg1v ey ez1
                                                                                                                                                                                                                                                 in satZ cr res eAll (hSvG rg1c r22 rg1' rg2v)
                                                                                                                                                                        )
                                                                                                                                                                        rTot
                                                                                                                                                                        ( \rx ex -> case hTotF rx ex of
                                                                                                                                                                            MkSomeRel rf -> case caApply ca rTotF rx of
                                                                                                                                                                                Reveal rtf Refl -> case caApply ca rSRF rtf of
                                                                                                                                                                                    Reveal ry Refl -> case hTotG ry (hSRF rtf rf) of
                                                                                                                                                                                        MkSomeRel rg -> case caApply ca rTotG ry of
                                                                                                                                                                                            Reveal rtg Refl -> case caApply ca rTot rx of
                                                                                                                                                                                                Reveal cr Refl -> case caApply ca cr k of
                                                                                                                                                                                                    Reveal cr1 Refl -> case kiComb k s ca of
                                                                                                                                                                                                        Reveal ki Refl -> case caApply ca cr ki of
                                                                                                                                                                                                            Reveal cr2 Refl ->
                                                                                                                                                                                                                let eG = useComp ca rTotG (lGTot rx) (lYTot rx)
                                                                                                                                                                                                                 in MkSomeRel
                                                                                                                                                                                                                        ( MkRTComp
                                                                                                                                                                                                                            (satF cr1 rtf (lTotP1 rx) rf)
                                                                                                                                                                                                                            (satG cr2 rtg (caTrans ca (lTotP2 rx) eG) rg)
                                                                                                                                                                                                                        )
                                                                                                                                                                        )

-- | Left identity law: @id_Y . F = F@.
rtIdLeft ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> a -> Type) (y :: Type) (eqY :: y -> y -> a -> Type) (relF :: x -> y -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTMor a app eqv x eqX y eqY relF ->
    RTMorEq a app x y (RTComp a app k s x y y relF eqY) relF
rtIdLeft k s ca morF@(MkRTMor _ setY satF rSLF hSLF _ _ rRelF hRelF _ _ _ _) =
    case mkPairOps k s ca of
        po@(MkPairOps _ _ pFst lFst pSnd lSnd _ _ _) ->
            let compF = compRT k s ca morF (idRT k s ca setY)
             in case mkCompC k s ca rSLF pFst of
                    MkCompC slC lSlC -> case mkCompC k s ca rRelF pFst of
                        MkCompC rel1 lRel1 -> case mkS1C s ca rel1 slC of
                            MkS1C rel2 lRel2 -> case mkS1C s ca rel2 pSnd of
                                MkS1C eLR lELR ->
                                    rtMorEqFromLeft
                                        k
                                        s
                                        ca
                                        compF
                                        morF
                                        eLR
                                        ( \r (MkRTComp rf eqy) -> case caApply ca r k of
                                            Reveal r1 Refl -> case kiComb k s ca of
                                                Reveal ki Refl -> case caApply ca r ki of
                                                    Reveal r2 Refl -> case caApply ca rSLF r1 of
                                                        Reveal rx Refl -> case caApply ca rRelF r1 of
                                                            Reveal relf1 Refl -> case caApply ca relf1 rx of
                                                                Reveal relfx Refl -> case caApply ca relfx r2 of
                                                                    Reveal res Refl -> case caApply ca eLR r of
                                                                        Reveal cr Refl ->
                                                                            let eSl = useComp ca rSLF (lSlC r) (lFst r)
                                                                                eR1 = useComp ca rRelF (lRel1 r) (lFst r)
                                                                                eR2 = useS1 ca slC r relf1 (lRel2 r) eR1 eSl
                                                                                eAll = useS1 ca pSnd r relfx (lELR r) eR2 (lSnd r)
                                                                             in case po of
                                                                                    _ -> satF cr res eAll (hRelF r1 rx r2 rf (hSLF r1 rf) eqy)
                                        )

-- | Right identity law: @F . id_X = F@.
rtIdRight ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> a -> Type) (y :: Type) (eqY :: y -> y -> a -> Type) (relF :: x -> y -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTMor a app eqv x eqX y eqY relF ->
    RTMorEq a app x y (RTComp a app k s x x y eqX relF) relF
rtIdRight k s ca morF@(MkRTMor setX@(MkRTSet _ rsymX hsymX _ _) _ satF _ _ rSRF hSRF rRelF hRelF _ _ _ _) =
    case mkPairOps k s ca of
        po@(MkPairOps _ _ pFst lFst pSnd lSnd _ _ _) ->
            let compF = compRT k s ca (idRT k s ca setX) morF
             in case mkCompC k s ca rsymX pFst of
                    MkCompC symX lSymX -> case mkCompC k s ca rSRF pSnd of
                        MkCompC srC lSrC -> case mkCompC k s ca rRelF pSnd of
                            MkCompC rel1 lRel1 -> case mkS1C s ca rel1 symX of
                                MkS1C rel2 lRel2 -> case mkS1C s ca rel2 srC of
                                    MkS1C eLR lELR ->
                                        rtMorEqFromLeft
                                            k
                                            s
                                            ca
                                            compF
                                            morF
                                            eLR
                                            ( \r (MkRTComp eqx rf) -> case caApply ca r k of
                                                Reveal r1 Refl -> case kiComb k s ca of
                                                    Reveal ki Refl -> case caApply ca r ki of
                                                        Reveal r2 Refl -> case caApply ca rsymX r1 of
                                                            Reveal sx Refl -> case caApply ca rSRF r2 of
                                                                Reveal ry Refl -> case caApply ca rRelF r2 of
                                                                    Reveal relf1 Refl -> case caApply ca relf1 sx of
                                                                        Reveal relfx Refl -> case caApply ca relfx ry of
                                                                            Reveal res Refl -> case caApply ca eLR r of
                                                                                Reveal cr Refl ->
                                                                                    let eSym = useComp ca rsymX (lSymX r) (lFst r)
                                                                                        eSr = useComp ca rSRF (lSrC r) (lSnd r)
                                                                                        eR1 = useComp ca rRelF (lRel1 r) (lSnd r)
                                                                                        eR2 = useS1 ca symX r relf1 (lRel2 r) eR1 eSym
                                                                                        eAll = useS1 ca srC r relfx (lELR r) eR2 eSr
                                                                                     in case po of
                                                                                            _ -> satF cr res eAll (hRelF r2 sx ry rf (hsymX r1 eqx) (hSRF r2 rf))
                                            )

-- | Associativity of composition: @(H . G) . F = H . (G . F)@.
rtAssoc ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (w :: Type)
        (eqW :: w -> w -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> a -> Type)
        (z :: Type)
        (eqZ :: z -> z -> a -> Type)
        (relF :: w -> x -> a -> Type)
        (relG :: x -> y -> a -> Type)
        (relH :: y -> z -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTMor a app eqv w eqW x eqX relF ->
    RTMor a app eqv x eqX y eqY relG ->
    RTMor a app eqv y eqY z eqZ relH ->
    RTMorEq
        a
        app
        w
        z
        (RTComp a app k s w y z (RTComp a app k s w x y relF relG) relH)
        (RTComp a app k s w x z relF (RTComp a app k s x y z relG relH))
rtAssoc
    k
    s
    ca
    morF@(MkRTMor _ _ satF _ _ _ _ _ _ _ _ _ _)
    morG@(MkRTMor _ _ satG _ _ _ _ _ _ _ _ _ _)
    morH@(MkRTMor _ _ satH _ _ _ _ _ _ _ _ _ _) =
        case mkPairOps k s ca of
            po@(MkPairOps _ _ pFst lFst pSnd lSnd _ _ _) ->
                let lhs = compRT k s ca (compRT k s ca morF morG) morH
                    rhs = compRT k s ca morF (compRT k s ca morG morH)
                 in case mkCompC k s ca pFst pFst of
                        MkCompC p11 lP11 -> case mkCompC k s ca pSnd pFst of
                            MkCompC p12 lP12 -> case mkFork1C k s ca po p12 pSnd of
                                MkFork1C ghC lGh1 lGh2 -> case mkFork1C k s ca po p11 ghC of
                                    MkFork1C eLR lE1 lE2 ->
                                        rtMorEqFromLeft
                                            k
                                            s
                                            ca
                                            lhs
                                            rhs
                                            eLR
                                            ( \r (MkRTComp (MkRTComp rf rg) rh) ->
                                                case kiComb k s ca of
                                                    Reveal ki Refl -> case caApply ca r k of
                                                        Reveal r1 Refl -> case caApply ca r ki of
                                                            Reveal r2 Refl -> case caApply ca r1 k of
                                                                Reveal r11 Refl -> case caApply ca r1 ki of
                                                                    Reveal r12 Refl -> case caApply ca eLR r of
                                                                        Reveal cr Refl -> case caApply ca cr k of
                                                                            Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                Reveal cr2 Refl -> case caApply ca cr2 k of
                                                                                    Reveal cr21 Refl -> case caApply ca cr2 ki of
                                                                                        Reveal cr22 Refl -> case caApply ca ghC r of
                                                                                            Reveal ghr Refl ->
                                                                                                let e11 = useComp ca pFst (lP11 r) (lFst r)
                                                                                                    e11' = caTrans ca e11 (lFst r1)
                                                                                                    e12 = useComp ca pSnd (lP12 r) (lFst r)
                                                                                                    e12' = caTrans ca e12 (lSnd r1)
                                                                                                    eCr1 = caTrans ca (lE1 r) e11'
                                                                                                    eCr2 = lE2 r
                                                                                                    eCr21 = caTrans ca (p1Eq k ca cr2 ghr eCr2) (caTrans ca (lGh1 r) e12')
                                                                                                    eCr22 = caTrans ca (p2Eq k s ca cr2 ghr eCr2) (caTrans ca (lGh2 r) (lSnd r))
                                                                                                 in MkRTComp
                                                                                                        (satF cr1 r11 eCr1 rf)
                                                                                                        (MkRTComp (satG cr21 r12 eCr21 rg) (satH cr22 r2 eCr22 rh))
                                            )

-- | Composition respects 'RTMorEq'.
rtCompCong ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> a -> Type)
        (z :: Type)
        (eqZ :: z -> z -> a -> Type)
        (relF1 :: x -> y -> a -> Type)
        (relF2 :: x -> y -> a -> Type)
        (relG1 :: y -> z -> a -> Type)
        (relG2 :: y -> z -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTMor a app eqv x eqX y eqY relF1 ->
    RTMor a app eqv x eqX y eqY relF2 ->
    RTMor a app eqv y eqY z eqZ relG1 ->
    RTMor a app eqv y eqY z eqZ relG2 ->
    RTMorEq a app x y relF1 relF2 ->
    RTMorEq a app y z relG1 relG2 ->
    RTMorEq a app x z (RTComp a app k s x y z relF1 relG1) (RTComp a app k s x y z relF2 relG2)
rtCompCong
    k
    s
    ca
    morF1
    morF2@(MkRTMor _ _ satF2 _ _ _ _ _ _ _ _ _ _)
    morG1
    morG2@(MkRTMor _ _ satG2 _ _ _ _ _ _ _ _ _ _)
    (MkRTMorEq eF hF _ _)
    (MkRTMorEq eG hG _ _) =
        case mkPairOps k s ca of
            po@(MkPairOps _ _ pFst lFst pSnd lSnd _ _ _) ->
                let lhs = compRT k s ca morF1 morG1
                    rhs = compRT k s ca morF2 morG2
                 in case mkCompC k s ca eF pFst of
                        MkCompC cF lCF -> case mkCompC k s ca eG pSnd of
                            MkCompC cG lCG -> case mkFork1C k s ca po cF cG of
                                MkFork1C eLR lE1 lE2 ->
                                    rtMorEqFromLeft
                                        k
                                        s
                                        ca
                                        lhs
                                        rhs
                                        eLR
                                        ( \r (MkRTComp rf rg) -> case kiComb k s ca of
                                            Reveal ki Refl -> case caApply ca r k of
                                                Reveal r1 Refl -> case caApply ca r ki of
                                                    Reveal r2 Refl -> case caApply ca eF r1 of
                                                        Reveal rf' Refl -> case caApply ca eG r2 of
                                                            Reveal rg' Refl -> case caApply ca eLR r of
                                                                Reveal cr Refl -> case caApply ca cr k of
                                                                    Reveal cr1 Refl -> case caApply ca cr ki of
                                                                        Reveal cr2 Refl ->
                                                                            MkRTComp
                                                                                (satF2 cr1 rf' (caTrans ca (lE1 r) (useComp ca eF (lCF r) (lFst r))) (hF r1 rf))
                                                                                (satG2 cr2 rg' (caTrans ca (lE2 r) (useComp ca eG (lCG r) (lSnd r))) (hG r2 rg))
                                        )

-- ---------------------------------------------------------------------------
-- 4. Finite limits: terminal object
-- ---------------------------------------------------------------------------

-- | Terminal partial equivalence relation (total on 'RTUnit').
data RTTermEq (a :: Type) (v1 :: RTUnit) (v2 :: RTUnit) (r :: a) where
    MkRTTermEq :: forall (a :: Type) {v1 :: RTUnit} {v2 :: RTUnit} {r :: a}. RTTermEq a v1 v2 r

-- | Terminal morphism relation @bang_X : X -> 1@.
data RTBangRel (a :: Type) (x :: Type) (eqX :: x -> x -> a -> Type) (v :: x) (u :: RTUnit) (r :: a) where
    MkRTBangRel :: forall (a :: Type) (x :: Type) (eqX :: x -> x -> a -> Type) {v :: x} {u :: RTUnit} {r :: a}. eqX v v r -> RTBangRel a x eqX v u r

-- | Terminal object @1@ in @RT(A)@.
rtTermObj ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTSet a app eqv RTUnit (RTTermEq a)
rtTermObj k s ca = case mkIdC k s ca of
    MkIdC ic _ ->
        MkRTSet
            (\_ _ _ _ -> MkRTTermEq)
            ic
            (\_ _ -> MkRTTermEq)
            k
            (\_ _ _ _ -> MkRTTermEq)

-- | Unique morphism @bang_X : X -> 1@.
rtBangMor ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTSet a app eqv x eqX ->
    RTMor a app eqv x eqX RTUnit (RTTermEq a) (RTBangRel a x eqX)
rtBangMor k s ca setX@(MkRTSet satX _ _ _ _) =
    case mkIdC k s ca of
        MkIdC ic lawI -> case rtExR k s ca setX of
            MkRTExR exR hExR -> case mkArg32C k ca of
                MkArg32C a2 l2 -> case mkB3C k s ca exR a2 of
                    MkB3C rRel lRel ->
                        MkRTMor
                            setX
                            (rtTermObj k s ca)
                            (\r1 r2 e12 (MkRTBangRel ex) -> MkRTBangRel (satX r1 r2 e12 ex))
                            ic
                            (\r (MkRTBangRel ex) -> case caApply ca ic r of Reveal cr Refl -> satX cr r (lawI r) ex)
                            ic
                            (\_ _ -> MkRTTermEq)
                            rRel
                            ( \rf rx ry _ ex12 _ -> case caApply ca exR rx of
                                Reveal res Refl -> case apply2 ca rRel rf rx of
                                    Reveal rel12 Refl -> case caApply ca rel12 ry of
                                        Reveal cr Refl ->
                                            MkRTBangRel (satX cr res (useB3 ca exR (lRel rf rx ry) (l2 rf rx ry)) (hExR rx ex12))
                            )
                            k
                            (\_ _ _ _ -> MkRTTermEq)
                            ic
                            (\rx ex -> case caApply ca ic rx of Reveal cr Refl -> MkSomeRel (MkRTBangRel (satX cr rx (lawI rx) ex)))

-- | Uniqueness of morphisms into @1@.
rtBangUnique ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> a -> Type) (relF :: x -> RTUnit -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTMor a app eqv x eqX RTUnit (RTTermEq a) relF ->
    RTMorEq a app x RTUnit relF (RTBangRel a x eqX)
rtBangUnique k s ca morF@(MkRTMor setX _ _ rSLF hSLF _ _ _ _ _ _ _ _) =
    rtMorEqFromLeft k s ca morF (rtBangMor k s ca setX) rSLF (\r rf -> MkRTBangRel (hSLF r rf))

-- ---------------------------------------------------------------------------
-- 5. Finite limits: binary products and product maps
-- ---------------------------------------------------------------------------

-- | Binary product partial equivalence relation.
type RTProdEq ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    a ->
    a ->
    forall (x :: Type) ->
    forall (y :: Type) ->
    (x -> x -> a -> Type) ->
    (y -> y -> a -> Type) ->
    RTPair x y ->
    RTPair x y ->
    a ->
    Type
data RTProdEq a app k s x y eqX eqY p1 p2 r where
    MkRTProdEq ::
        forall
            (a :: Type)
            {m :: Matchability}
            (app :: a %m -> a %m -> a)
            (k :: a)
            (s :: a)
            (x :: Type)
            (y :: Type)
            (eqX :: x -> x -> a -> Type)
            (eqY :: y -> y -> a -> Type)
            {x1 :: x}
            {x2 :: x}
            {y1 :: y}
            {y2 :: y}
            {r :: a}.
        eqX x1 x2 (P1 app k r) ->
        eqY y1 y2 (P2 app k s r) ->
        RTProdEq a app k s x y eqX eqY (MkRTPair x1 y1) (MkRTPair x2 y2) r

-- | First projection relation @fst : X x Y -> X@.
type RTFstRel ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    a ->
    a ->
    forall (x :: Type) ->
    forall (y :: Type) ->
    (x -> x -> a -> Type) ->
    (y -> y -> a -> Type) ->
    RTPair x y ->
    x ->
    a ->
    Type
data RTFstRel a app k s x y eqX eqY p v r where
    MkRTFstRel ::
        forall
            (a :: Type)
            {m :: Matchability}
            (app :: a %m -> a %m -> a)
            (k :: a)
            (s :: a)
            (x :: Type)
            (y :: Type)
            (eqX :: x -> x -> a -> Type)
            (eqY :: y -> y -> a -> Type)
            {x1 :: x}
            {y1 :: y}
            {v :: x}
            {r :: a}.
        eqX x1 v (P1 app k r) ->
        eqY y1 y1 (P2 app k s r) ->
        RTFstRel a app k s x y eqX eqY (MkRTPair x1 y1) v r

-- | Second projection relation @snd : X x Y -> Y@.
type RTSndRel ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    a ->
    a ->
    forall (x :: Type) ->
    forall (y :: Type) ->
    (x -> x -> a -> Type) ->
    (y -> y -> a -> Type) ->
    RTPair x y ->
    y ->
    a ->
    Type
data RTSndRel a app k s x y eqX eqY p w r where
    MkRTSndRel ::
        forall
            (a :: Type)
            {m :: Matchability}
            (app :: a %m -> a %m -> a)
            (k :: a)
            (s :: a)
            (x :: Type)
            (y :: Type)
            (eqX :: x -> x -> a -> Type)
            (eqY :: y -> y -> a -> Type)
            {x1 :: x}
            {y1 :: y}
            {w :: y}
            {r :: a}.
        eqX x1 x1 (P1 app k r) ->
        eqY y1 w (P2 app k s r) ->
        RTSndRel a app k s x y eqX eqY (MkRTPair x1 y1) w r

-- | Product pairing relation @<F, G> : Z -> X x Y@.
type RTPairRel ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    a ->
    a ->
    forall (z :: Type) ->
    forall (x :: Type) ->
    forall (y :: Type) ->
    (z -> x -> a -> Type) ->
    (z -> y -> a -> Type) ->
    z ->
    RTPair x y ->
    a ->
    Type
data RTPairRel a app k s z x y relF relG v p r where
    MkRTPairRel ::
        forall
            (a :: Type)
            {m :: Matchability}
            (app :: a %m -> a %m -> a)
            (k :: a)
            (s :: a)
            (z :: Type)
            (x :: Type)
            (y :: Type)
            (relF :: z -> x -> a -> Type)
            (relG :: z -> y -> a -> Type)
            {v :: z}
            {x1 :: x}
            {y1 :: y}
            {r :: a}.
        relF v x1 (P1 app k r) ->
        relG v y1 (P2 app k s r) ->
        RTPairRel a app k s z x y relF relG v (MkRTPair x1 y1) r

-- | Product map relation @F x G : X x Y -> X' x Y'@.
type RTProdMapRel ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    a ->
    a ->
    forall (x :: Type) ->
    forall (y :: Type) ->
    forall (x' :: Type) ->
    forall (y' :: Type) ->
    (x -> x' -> a -> Type) ->
    (y -> y' -> a -> Type) ->
    RTPair x y ->
    RTPair x' y' ->
    a ->
    Type
data RTProdMapRel a app k s x y x' y' relF relG p q r where
    MkRTProdMapRel ::
        forall
            (a :: Type)
            {m :: Matchability}
            (app :: a %m -> a %m -> a)
            (k :: a)
            (s :: a)
            (x :: Type)
            (y :: Type)
            (x' :: Type)
            (y' :: Type)
            (relF :: x -> x' -> a -> Type)
            (relG :: y -> y' -> a -> Type)
            {v :: x}
            {w :: y}
            {v' :: x'}
            {w' :: y'}
            {r :: a}.
        relF v v' (P1 app k r) ->
        relG w w' (P2 app k s r) ->
        RTProdMapRel a app k s x y x' y' relF relG (MkRTPair v w) (MkRTPair v' w') r

-- | Binary product object @X x Y@ in @RT(A)@.
rtProdObj ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> a -> Type) (y :: Type) (eqY :: y -> y -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTSet a app eqv x eqX ->
    RTSet a app eqv y eqY ->
    RTSet a app eqv (RTPair x y) (RTProdEq a app k s x y eqX eqY)
rtProdObj k s ca (MkRTSet satX rsymX hsymX rtrX htrX) (MkRTSet satY rsymY hsymY rtrY htrY) =
    case mkPairOps k s ca of
        po@(MkPairOps _ _ pFst lFst pSnd lSnd _ _ _) ->
            case mkCompC k s ca rsymX pFst of
                MkCompC sx lSx -> case mkCompC k s ca rsymY pSnd of
                    MkCompC sy lSy -> case mkFork1C k s ca po sx sy of
                        MkFork1C rsym lSym1 lSym2 ->
                            case mkArg21C k ca of
                                MkArg21C b1 lb1 -> case mkArg22C k s ca of
                                    MkArg22C b2 lb2 -> case mkB2C k s ca pFst b1 of
                                        MkB2C bf1 lBf1 -> case mkB2C k s ca pFst b2 of
                                            MkB2C bf2 lBf2 -> case mkB2C k s ca pSnd b1 of
                                                MkB2C bs1 lBs1 -> case mkB2C k s ca pSnd b2 of
                                                    MkB2C bs2 lBs2 -> case mkB2C k s ca rtrX bf1 of
                                                        MkB2C txA lTxA -> case mkS2C k s ca txA bf2 of
                                                            MkS2C txC lTxC -> case mkB2C k s ca rtrY bs1 of
                                                                MkB2C tyA lTyA -> case mkS2C k s ca tyA bs2 of
                                                                    MkS2C tyC lTyC -> case mkFork2C k s ca po txC tyC of
                                                                        MkFork2C rtr lTr1 lTr2 ->
                                                                            MkRTSet
                                                                                ( \r1 r2 e12 (MkRTProdEq ex ey) -> case kiComb k s ca of
                                                                                    Reveal ki Refl -> case caApply ca r1 k of
                                                                                        Reveal r11 Refl -> case caApply ca r2 k of
                                                                                            Reveal r21 Refl -> case caApply ca r1 ki of
                                                                                                Reveal r12 Refl -> case caApply ca r2 ki of
                                                                                                    Reveal r22 Refl ->
                                                                                                        MkRTProdEq
                                                                                                            (satX r11 r21 (p1Eq k ca r1 r2 e12) ex)
                                                                                                            (satY r12 r22 (p2Eq k s ca r1 r2 e12) ey)
                                                                                )
                                                                                rsym
                                                                                ( \r (MkRTProdEq ex ey) -> case kiComb k s ca of
                                                                                    Reveal ki Refl -> case caApply ca r k of
                                                                                        Reveal r1 Refl -> case caApply ca r ki of
                                                                                            Reveal r2 Refl -> case caApply ca rsymX r1 of
                                                                                                Reveal rx' Refl -> case caApply ca rsymY r2 of
                                                                                                    Reveal ry' Refl -> case caApply ca rsym r of
                                                                                                        Reveal cr Refl -> case caApply ca cr k of
                                                                                                            Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                Reveal cr2 Refl ->
                                                                                                                    MkRTProdEq
                                                                                                                        (satX cr1 rx' (caTrans ca (lSym1 r) (useComp ca rsymX (lSx r) (lFst r))) (hsymX r1 ex))
                                                                                                                        (satY cr2 ry' (caTrans ca (lSym2 r) (useComp ca rsymY (lSy r) (lSnd r))) (hsymY r2 ey))
                                                                                )
                                                                                rtr
                                                                                ( \r1 r2 (MkRTProdEq ex1 ey1) (MkRTProdEq ex2 ey2) -> case kiComb k s ca of
                                                                                    Reveal ki Refl -> case caApply ca r1 k of
                                                                                        Reveal r11 Refl -> case caApply ca r1 ki of
                                                                                            Reveal r12 Refl -> case caApply ca r2 k of
                                                                                                Reveal r21 Refl -> case caApply ca r2 ki of
                                                                                                    Reveal r22 Refl -> case caApply ca rtrX r11 of
                                                                                                        Reveal tx1 Refl -> case caApply ca tx1 r21 of
                                                                                                            Reveal resX Refl -> case caApply ca rtrY r12 of
                                                                                                                Reveal ty1 Refl -> case caApply ca ty1 r22 of
                                                                                                                    Reveal resY Refl -> case apply2 ca rtr r1 r2 of
                                                                                                                        Reveal cr Refl -> case caApply ca cr k of
                                                                                                                            Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                                Reveal cr2 Refl -> case apply2 ca b1 r1 r2 of
                                                                                                                                    Reveal b1v Refl -> case apply2 ca b2 r1 r2 of
                                                                                                                                        Reveal b2v Refl ->
                                                                                                                                            let eF1 = caTrans ca (lBf1 r1 r2) (useP1Of k ca b1v r1 (lFst b1v) (lb1 r1 r2))
                                                                                                                                                eF2 = caTrans ca (lBf2 r1 r2) (useP1Of k ca b2v r2 (lFst b2v) (lb2 r1 r2))
                                                                                                                                                eS1 = caTrans ca (lBs1 r1 r2) (useP2Of k s ca b1v r1 (lSnd b1v) (lb1 r1 r2))
                                                                                                                                                eS2 = caTrans ca (lBs2 r1 r2) (useP2Of k s ca b2v r2 (lSnd b2v) (lb2 r1 r2))
                                                                                                                                                eX = useS2 ca bf2 r1 r2 tx1 (lTxC r1 r2) (useB2 ca rtrX (lTxA r1 r2) eF1) eF2
                                                                                                                                                eY = useS2 ca bs2 r1 r2 ty1 (lTyC r1 r2) (useB2 ca rtrY (lTyA r1 r2) eS1) eS2
                                                                                                                                             in MkRTProdEq
                                                                                                                                                    (satX cr1 resX (caTrans ca (lTr1 r1 r2) eX) (htrX r11 r21 ex1 ex2))
                                                                                                                                                    (satY cr2 resY (caTrans ca (lTr2 r1 r2) eY) (htrY r12 r22 ey1 ey2))
                                                                                )

-- | First projection morphism @fst : X x Y -> X@.
rtFstMor ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> a -> Type) (y :: Type) (eqY :: y -> y -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTSet a app eqv x eqX ->
    RTSet a app eqv y eqY ->
    RTMor a app eqv (RTPair x y) (RTProdEq a app k s x y eqX eqY) x eqX (RTFstRel a app k s x y eqX eqY)
rtFstMor k s ca setX@(MkRTSet satX rsymX hsymX rtrX htrX) setY@(MkRTSet satY _ _ _ _) =
    case mkPairOps k s ca of
        po@(MkPairOps ic lawI pFst lFst pSnd lSnd _ _ _) ->
            let prodObj = rtProdObj k s ca setX setY
             in case rtExL s ca setX of
                    MkRTExL exLX hExLX -> case rtExR k s ca setX of
                        MkRTExR exRX hExRX -> case rtExR k s ca setY of
                            MkRTExR exRY hExRY -> case mkCompC k s ca exLX pFst of
                                MkCompC sl1 lSl1 -> case mkFork1C k s ca po sl1 pSnd of
                                    MkFork1C rStrictL lSL1 lSL2 -> case mkCompC k s ca exRX pFst of
                                        MkCompC rStrictR lStrictR ->
                                            -- rRel rf rx ry = pair (trans (sym (P1 rx)) (trans (P1 rf) ry)) (exRY (P2 rx))
                                            case mkArg31C k s ca of
                                                MkArg31C a1 l1 -> case mkArg32C k ca of
                                                    MkArg32C a2 l2 -> case mkArg33C k s ca of
                                                        MkArg33C a3 l3 -> case mkB3C k s ca pFst a1 of
                                                            MkB3C pf1 lPf1 -> case mkB3C k s ca pFst a2 of
                                                                MkB3C pf2 lPf2 -> case mkB3C k s ca pSnd a2 of
                                                                    MkB3C ps2 lPs2 -> case mkB3C k s ca rsymX pf2 of
                                                                        MkB3C sx2 lSx2 -> case mkB3C k s ca rtrX sx2 of
                                                                            MkB3C trA lTrA -> case mkB3C k s ca rtrX pf1 of
                                                                                MkB3C trB lTrB -> case mkS3C k s ca trB a3 of
                                                                                    MkS3C trC lTrC -> case mkS3C k s ca trA trC of
                                                                                        MkS3C leftC lLeftC -> case mkB3C k s ca exRY ps2 of
                                                                                            MkB3C rightC lRightC -> case mkFork3C k s ca po leftC rightC of
                                                                                                MkFork3C rRel lRel1 lRel2 ->
                                                                                                    -- rSv r1 r2 = trans (sym (P1 r1)) (P1 r2)
                                                                                                    case mkArg21C k ca of
                                                                                                        MkArg21C b1 lb1 -> case mkArg22C k s ca of
                                                                                                            MkArg22C b2 lb2 -> case mkB2C k s ca pFst b1 of
                                                                                                                MkB2C bf1 lBf1 -> case mkB2C k s ca pFst b2 of
                                                                                                                    MkB2C bf2 lBf2 -> case mkB2C k s ca rsymX bf1 of
                                                                                                                        MkB2C s1 lS1 -> case mkB2C k s ca rtrX s1 of
                                                                                                                            MkB2C t1 lT1 -> case mkS2C k s ca t1 bf2 of
                                                                                                                                MkS2C rSv lSv ->
                                                                                                                                    MkRTMor
                                                                                                                                        prodObj
                                                                                                                                        setX
                                                                                                                                        ( \r1 r2 e12 (MkRTFstRel ex ey) -> case kiComb k s ca of
                                                                                                                                            Reveal ki Refl -> case caApply ca r1 k of
                                                                                                                                                Reveal r11 Refl -> case caApply ca r2 k of
                                                                                                                                                    Reveal r21 Refl -> case caApply ca r1 ki of
                                                                                                                                                        Reveal r12 Refl -> case caApply ca r2 ki of
                                                                                                                                                            Reveal r22 Refl ->
                                                                                                                                                                MkRTFstRel
                                                                                                                                                                    (satX r11 r21 (p1Eq k ca r1 r2 e12) ex)
                                                                                                                                                                    (satY r12 r22 (p2Eq k s ca r1 r2 e12) ey)
                                                                                                                                        )
                                                                                                                                        rStrictL
                                                                                                                                        ( \r (MkRTFstRel ex ey) -> case kiComb k s ca of
                                                                                                                                            Reveal ki Refl -> case caApply ca r k of
                                                                                                                                                Reveal r1 Refl -> case caApply ca r ki of
                                                                                                                                                    Reveal r2 Refl -> case caApply ca exLX r1 of
                                                                                                                                                        Reveal rx Refl -> case caApply ca rStrictL r of
                                                                                                                                                            Reveal cr Refl -> case caApply ca cr k of
                                                                                                                                                                Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                                                                    Reveal cr2 Refl ->
                                                                                                                                                                        MkRTProdEq
                                                                                                                                                                            (satX cr1 rx (caTrans ca (lSL1 r) (useComp ca exLX (lSl1 r) (lFst r))) (hExLX r1 ex))
                                                                                                                                                                            (satY cr2 r2 (caTrans ca (lSL2 r) (lSnd r)) ey)
                                                                                                                                        )
                                                                                                                                        rStrictR
                                                                                                                                        ( \r (MkRTFstRel ex _) -> case caApply ca r k of
                                                                                                                                            Reveal r1 Refl -> case caApply ca exRX r1 of
                                                                                                                                                Reveal res Refl -> case caApply ca rStrictR r of
                                                                                                                                                    Reveal cr Refl ->
                                                                                                                                                        satX cr res (useComp ca exRX (lStrictR r) (lFst r)) (hExRX r1 ex)
                                                                                                                                        )
                                                                                                                                        rRel
                                                                                                                                        ( \rf rx ry (MkRTFstRel ex0 _) (MkRTProdEq ex12 ey12) ev12 ->
                                                                                                                                            case kiComb k s ca of
                                                                                                                                                Reveal ki Refl -> case caApply ca rf k of
                                                                                                                                                    Reveal rf1 Refl -> case caApply ca rx k of
                                                                                                                                                        Reveal rx1 Refl -> case caApply ca rx ki of
                                                                                                                                                            Reveal rx2 Refl -> case caApply ca rsymX rx1 of
                                                                                                                                                                Reveal srx1 Refl -> case caApply ca rtrX srx1 of
                                                                                                                                                                    Reveal trs Refl -> case caApply ca rtrX rf1 of
                                                                                                                                                                        Reveal trf Refl -> case caApply ca trf ry of
                                                                                                                                                                            Reveal t0v Refl -> case caApply ca trs t0v of
                                                                                                                                                                                Reveal resL Refl -> case caApply ca exRY rx2 of
                                                                                                                                                                                    Reveal resR Refl -> case apply2 ca rRel rf rx of
                                                                                                                                                                                        Reveal r12 Refl -> case caApply ca r12 ry of
                                                                                                                                                                                            Reveal cr Refl -> case caApply ca cr k of
                                                                                                                                                                                                Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                                                                                                    Reveal cr2 Refl -> case apply2 ca a1 rf rx of
                                                                                                                                                                                                        Reveal a12 Refl -> case caApply ca a12 ry of
                                                                                                                                                                                                            Reveal a1v Refl -> case apply2 ca a2 rf rx of
                                                                                                                                                                                                                Reveal a22 Refl -> case caApply ca a22 ry of
                                                                                                                                                                                                                    Reveal a2v Refl ->
                                                                                                                                                                                                                        let ePf1 = caTrans ca (lPf1 rf rx ry) (useP1Of k ca a1v rf (lFst a1v) (l1 rf rx ry))
                                                                                                                                                                                                                            ePf2 = caTrans ca (lPf2 rf rx ry) (useP1Of k ca a2v rx (lFst a2v) (l2 rf rx ry))
                                                                                                                                                                                                                            ePs2 = caTrans ca (lPs2 rf rx ry) (useP2Of k s ca a2v rx (lSnd a2v) (l2 rf rx ry))
                                                                                                                                                                                                                            eSx = useB3 ca rsymX (lSx2 rf rx ry) ePf2
                                                                                                                                                                                                                            eTrA = useB3 ca rtrX (lTrA rf rx ry) eSx
                                                                                                                                                                                                                            eTrB = useB3 ca rtrX (lTrB rf rx ry) ePf1
                                                                                                                                                                                                                            eTrC = useS3 ca a3 rf rx ry trf (lTrC rf rx ry) eTrB (l3 rf rx ry)
                                                                                                                                                                                                                            eL = useS3 ca trC rf rx ry trs (lLeftC rf rx ry) eTrA eTrC
                                                                                                                                                                                                                            eR = useB3 ca exRY (lRightC rf rx ry) ePs2
                                                                                                                                                                                                                         in MkRTFstRel
                                                                                                                                                                                                                                (satX cr1 resL (caTrans ca (lRel1 rf rx ry) eL) (htrX srx1 t0v (hsymX rx1 ex12) (htrX rf1 ry ex0 ev12)))
                                                                                                                                                                                                                                (satY cr2 resR (caTrans ca (lRel2 rf rx ry) eR) (hExRY rx2 ey12))
                                                                                                                                        )
                                                                                                                                        rSv
                                                                                                                                        ( \r1 r2 (MkRTFstRel ex1 _) (MkRTFstRel ex2 _) ->
                                                                                                                                            case caApply ca r1 k of
                                                                                                                                                Reveal r11 Refl -> case caApply ca r2 k of
                                                                                                                                                    Reveal r21 Refl -> case caApply ca rsymX r11 of
                                                                                                                                                        Reveal s11 Refl -> case caApply ca rtrX s11 of
                                                                                                                                                            Reveal ts1 Refl -> case caApply ca ts1 r21 of
                                                                                                                                                                Reveal res Refl -> case apply2 ca rSv r1 r2 of
                                                                                                                                                                    Reveal cr Refl -> case apply2 ca b1 r1 r2 of
                                                                                                                                                                        Reveal b1v Refl -> case apply2 ca b2 r1 r2 of
                                                                                                                                                                            Reveal b2v Refl ->
                                                                                                                                                                                let e1 = caTrans ca (lBf1 r1 r2) (useP1Of k ca b1v r1 (lFst b1v) (lb1 r1 r2))
                                                                                                                                                                                    e2 = caTrans ca (lBf2 r1 r2) (useP1Of k ca b2v r2 (lFst b2v) (lb2 r1 r2))
                                                                                                                                                                                    eS = useB2 ca rsymX (lS1 r1 r2) e1
                                                                                                                                                                                    eT = useB2 ca rtrX (lT1 r1 r2) eS
                                                                                                                                                                                    eAll = useS2 ca bf2 r1 r2 ts1 (lSv r1 r2) eT e2
                                                                                                                                                                                 in satX cr res eAll (htrX s11 r21 (hsymX r11 ex1) ex2)
                                                                                                                                        )
                                                                                                                                        ic
                                                                                                                                        ( \rx (MkRTProdEq ex ey) -> case kiComb k s ca of
                                                                                                                                            Reveal ki Refl -> case caApply ca ic rx of
                                                                                                                                                Reveal cr Refl -> case caApply ca cr k of
                                                                                                                                                    Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                                                        Reveal cr2 Refl -> case caApply ca rx k of
                                                                                                                                                            Reveal rx1 Refl -> case caApply ca rx ki of
                                                                                                                                                                Reveal rx2 Refl ->
                                                                                                                                                                    MkSomeRel
                                                                                                                                                                        ( MkRTFstRel
                                                                                                                                                                            (satX cr1 rx1 (p1Eq k ca cr rx (lawI rx)) ex)
                                                                                                                                                                            (satY cr2 rx2 (p2Eq k s ca cr rx (lawI rx)) ey)
                                                                                                                                                                        )
                                                                                                                                        )

-- | Second projection morphism @snd : X x Y -> Y@.
rtSndMor ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> a -> Type) (y :: Type) (eqY :: y -> y -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTSet a app eqv x eqX ->
    RTSet a app eqv y eqY ->
    RTMor a app eqv (RTPair x y) (RTProdEq a app k s x y eqX eqY) y eqY (RTSndRel a app k s x y eqX eqY)
rtSndMor k s ca setX@(MkRTSet satX _ _ _ _) setY@(MkRTSet satY rsymY hsymY rtrY htrY) =
    case mkPairOps k s ca of
        po@(MkPairOps ic lawI pFst lFst pSnd lSnd _ _ _) ->
            let prodObj = rtProdObj k s ca setX setY
             in case rtExL s ca setY of
                    MkRTExL exLY hExLY -> case rtExR k s ca setY of
                        MkRTExR exRY hExRY -> case rtExR k s ca setX of
                            MkRTExR exRX hExRX -> case mkCompC k s ca exLY pSnd of
                                MkCompC sl2 lSl2 -> case mkFork1C k s ca po pFst sl2 of
                                    MkFork1C rStrictL lSL1 lSL2 -> case mkCompC k s ca exRY pSnd of
                                        MkCompC rStrictR lStrictR ->
                                            case mkArg31C k s ca of
                                                MkArg31C a1 l1 -> case mkArg32C k ca of
                                                    MkArg32C a2 l2 -> case mkArg33C k s ca of
                                                        MkArg33C a3 l3 -> case mkB3C k s ca pSnd a1 of
                                                            MkB3C ps1 lPs1 -> case mkB3C k s ca pFst a2 of
                                                                MkB3C pf2 lPf2 -> case mkB3C k s ca pSnd a2 of
                                                                    MkB3C ps2 lPs2 -> case mkB3C k s ca exRX pf2 of
                                                                        MkB3C leftC lLeftC -> case mkB3C k s ca rsymY ps2 of
                                                                            MkB3C sy2 lSy2 -> case mkB3C k s ca rtrY sy2 of
                                                                                MkB3C trA lTrA -> case mkB3C k s ca rtrY ps1 of
                                                                                    MkB3C trB lTrB -> case mkS3C k s ca trB a3 of
                                                                                        MkS3C trC lTrC -> case mkS3C k s ca trA trC of
                                                                                            MkS3C rightC lRightC -> case mkFork3C k s ca po leftC rightC of
                                                                                                MkFork3C rRel lRel1 lRel2 ->
                                                                                                    case mkArg21C k ca of
                                                                                                        MkArg21C b1 lb1 -> case mkArg22C k s ca of
                                                                                                            MkArg22C b2 lb2 -> case mkB2C k s ca pSnd b1 of
                                                                                                                MkB2C bs1 lBs1 -> case mkB2C k s ca pSnd b2 of
                                                                                                                    MkB2C bs2 lBs2 -> case mkB2C k s ca rsymY bs1 of
                                                                                                                        MkB2C s1 lS1 -> case mkB2C k s ca rtrY s1 of
                                                                                                                            MkB2C t1 lT1 -> case mkS2C k s ca t1 bs2 of
                                                                                                                                MkS2C rSv lSv ->
                                                                                                                                    MkRTMor
                                                                                                                                        prodObj
                                                                                                                                        setY
                                                                                                                                        ( \r1 r2 e12 (MkRTSndRel ex ey) -> case kiComb k s ca of
                                                                                                                                            Reveal ki Refl -> case caApply ca r1 k of
                                                                                                                                                Reveal r11 Refl -> case caApply ca r2 k of
                                                                                                                                                    Reveal r21 Refl -> case caApply ca r1 ki of
                                                                                                                                                        Reveal r12 Refl -> case caApply ca r2 ki of
                                                                                                                                                            Reveal r22 Refl ->
                                                                                                                                                                MkRTSndRel
                                                                                                                                                                    (satX r11 r21 (p1Eq k ca r1 r2 e12) ex)
                                                                                                                                                                    (satY r12 r22 (p2Eq k s ca r1 r2 e12) ey)
                                                                                                                                        )
                                                                                                                                        rStrictL
                                                                                                                                        ( \r (MkRTSndRel ex ey) -> case kiComb k s ca of
                                                                                                                                            Reveal ki Refl -> case caApply ca r k of
                                                                                                                                                Reveal r1 Refl -> case caApply ca r ki of
                                                                                                                                                    Reveal r2 Refl -> case caApply ca exLY r2 of
                                                                                                                                                        Reveal ry Refl -> case caApply ca rStrictL r of
                                                                                                                                                            Reveal cr Refl -> case caApply ca cr k of
                                                                                                                                                                Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                                                                    Reveal cr2 Refl ->
                                                                                                                                                                        MkRTProdEq
                                                                                                                                                                            (satX cr1 r1 (caTrans ca (lSL1 r) (lFst r)) ex)
                                                                                                                                                                            (satY cr2 ry (caTrans ca (lSL2 r) (useComp ca exLY (lSl2 r) (lSnd r))) (hExLY r2 ey))
                                                                                                                                        )
                                                                                                                                        rStrictR
                                                                                                                                        ( \r (MkRTSndRel _ ey) -> case kiComb k s ca of
                                                                                                                                            Reveal ki Refl -> case caApply ca r ki of
                                                                                                                                                Reveal r2 Refl -> case caApply ca exRY r2 of
                                                                                                                                                    Reveal res Refl -> case caApply ca rStrictR r of
                                                                                                                                                        Reveal cr Refl ->
                                                                                                                                                            satY cr res (useComp ca exRY (lStrictR r) (lSnd r)) (hExRY r2 ey)
                                                                                                                                        )
                                                                                                                                        rRel
                                                                                                                                        ( \rf rx ry (MkRTSndRel _ ey0) (MkRTProdEq ex12 ey12) ew12 ->
                                                                                                                                            case kiComb k s ca of
                                                                                                                                                Reveal ki Refl -> case caApply ca rf ki of
                                                                                                                                                    Reveal rf2 Refl -> case caApply ca rx k of
                                                                                                                                                        Reveal rx1 Refl -> case caApply ca rx ki of
                                                                                                                                                            Reveal rx2 Refl -> case caApply ca exRX rx1 of
                                                                                                                                                                Reveal resL Refl -> case caApply ca rsymY rx2 of
                                                                                                                                                                    Reveal sry2 Refl -> case caApply ca rtrY sry2 of
                                                                                                                                                                        Reveal trs Refl -> case caApply ca rtrY rf2 of
                                                                                                                                                                            Reveal trf Refl -> case caApply ca trf ry of
                                                                                                                                                                                Reveal t0w Refl -> case caApply ca trs t0w of
                                                                                                                                                                                    Reveal resR Refl -> case apply2 ca rRel rf rx of
                                                                                                                                                                                        Reveal r12 Refl -> case caApply ca r12 ry of
                                                                                                                                                                                            Reveal cr Refl -> case caApply ca cr k of
                                                                                                                                                                                                Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                                                                                                    Reveal cr2 Refl -> case apply2 ca a1 rf rx of
                                                                                                                                                                                                        Reveal a12 Refl -> case caApply ca a12 ry of
                                                                                                                                                                                                            Reveal a1v Refl -> case apply2 ca a2 rf rx of
                                                                                                                                                                                                                Reveal a22 Refl -> case caApply ca a22 ry of
                                                                                                                                                                                                                    Reveal a2v Refl ->
                                                                                                                                                                                                                        let ePs1 = caTrans ca (lPs1 rf rx ry) (useP2Of k s ca a1v rf (lSnd a1v) (l1 rf rx ry))
                                                                                                                                                                                                                            ePf2 = caTrans ca (lPf2 rf rx ry) (useP1Of k ca a2v rx (lFst a2v) (l2 rf rx ry))
                                                                                                                                                                                                                            ePs2 = caTrans ca (lPs2 rf rx ry) (useP2Of k s ca a2v rx (lSnd a2v) (l2 rf rx ry))
                                                                                                                                                                                                                            eL = useB3 ca exRX (lLeftC rf rx ry) ePf2
                                                                                                                                                                                                                            eSy = useB3 ca rsymY (lSy2 rf rx ry) ePs2
                                                                                                                                                                                                                            eTrA = useB3 ca rtrY (lTrA rf rx ry) eSy
                                                                                                                                                                                                                            eTrB = useB3 ca rtrY (lTrB rf rx ry) ePs1
                                                                                                                                                                                                                            eTrC = useS3 ca a3 rf rx ry trf (lTrC rf rx ry) eTrB (l3 rf rx ry)
                                                                                                                                                                                                                            eR = useS3 ca trC rf rx ry trs (lRightC rf rx ry) eTrA eTrC
                                                                                                                                                                                                                         in MkRTSndRel
                                                                                                                                                                                                                                (satX cr1 resL (caTrans ca (lRel1 rf rx ry) eL) (hExRX rx1 ex12))
                                                                                                                                                                                                                                (satY cr2 resR (caTrans ca (lRel2 rf rx ry) eR) (htrY sry2 t0w (hsymY rx2 ey12) (htrY rf2 ry ey0 ew12)))
                                                                                                                                        )
                                                                                                                                        rSv
                                                                                                                                        ( \r1 r2 (MkRTSndRel _ ey1) (MkRTSndRel _ ey2) ->
                                                                                                                                            case kiComb k s ca of
                                                                                                                                                Reveal ki Refl -> case caApply ca r1 ki of
                                                                                                                                                    Reveal r12 Refl -> case caApply ca r2 ki of
                                                                                                                                                        Reveal r22 Refl -> case caApply ca rsymY r12 of
                                                                                                                                                            Reveal s12 Refl -> case caApply ca rtrY s12 of
                                                                                                                                                                Reveal ts1 Refl -> case caApply ca ts1 r22 of
                                                                                                                                                                    Reveal res Refl -> case apply2 ca rSv r1 r2 of
                                                                                                                                                                        Reveal cr Refl -> case apply2 ca b1 r1 r2 of
                                                                                                                                                                            Reveal b1v Refl -> case apply2 ca b2 r1 r2 of
                                                                                                                                                                                Reveal b2v Refl ->
                                                                                                                                                                                    let e1 = caTrans ca (lBs1 r1 r2) (useP2Of k s ca b1v r1 (lSnd b1v) (lb1 r1 r2))
                                                                                                                                                                                        e2 = caTrans ca (lBs2 r1 r2) (useP2Of k s ca b2v r2 (lSnd b2v) (lb2 r1 r2))
                                                                                                                                                                                        eS = useB2 ca rsymY (lS1 r1 r2) e1
                                                                                                                                                                                        eT = useB2 ca rtrY (lT1 r1 r2) eS
                                                                                                                                                                                        eAll = useS2 ca bs2 r1 r2 ts1 (lSv r1 r2) eT e2
                                                                                                                                                                                     in satY cr res eAll (htrY s12 r22 (hsymY r12 ey1) ey2)
                                                                                                                                        )
                                                                                                                                        ic
                                                                                                                                        ( \rx (MkRTProdEq ex ey) -> case kiComb k s ca of
                                                                                                                                            Reveal ki Refl -> case caApply ca ic rx of
                                                                                                                                                Reveal cr Refl -> case caApply ca cr k of
                                                                                                                                                    Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                                                        Reveal cr2 Refl -> case caApply ca rx k of
                                                                                                                                                            Reveal rx1 Refl -> case caApply ca rx ki of
                                                                                                                                                                Reveal rx2 Refl ->
                                                                                                                                                                    MkSomeRel
                                                                                                                                                                        ( MkRTSndRel
                                                                                                                                                                            (satX cr1 rx1 (p1Eq k ca cr rx (lawI rx)) ex)
                                                                                                                                                                            (satY cr2 rx2 (p2Eq k s ca cr rx (lawI rx)) ey)
                                                                                                                                                                        )
                                                                                                                                        )

-- | Product pairing morphism @<F, G> : Z -> X x Y@.
rtPairMor ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (z :: Type)
        (eqZ :: z -> z -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> a -> Type)
        (relF :: z -> x -> a -> Type)
        (relG :: z -> y -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTMor a app eqv z eqZ x eqX relF ->
    RTMor a app eqv z eqZ y eqY relG ->
    RTMor a app eqv z eqZ (RTPair x y) (RTProdEq a app k s x y eqX eqY) (RTPairRel a app k s z x y relF relG)
rtPairMor
    k
    s
    ca
    (MkRTMor setZ@(MkRTSet satZ _ _ _ _) setX@(MkRTSet satX _ _ _ _) satF rSLF hSLF rSRF hSRF rRelF hRelF rSvF hSvF rTotF hTotF)
    (MkRTMor _ setY@(MkRTSet satY _ _ _ _) satG _ _ rSRG hSRG rRelG hRelG rSvG hSvG rTotG hTotG) =
        case mkPairOps k s ca of
            po@(MkPairOps _ _ pFst lFst pSnd lSnd _ _ _) ->
                let prodObj = rtProdObj k s ca setX setY
                 in case mkCompC k s ca rSLF pFst of
                        MkCompC rStrictL lStrictL -> case mkCompC k s ca rSRF pFst of
                            MkCompC sr1 lSr1 -> case mkCompC k s ca rSRG pSnd of
                                MkCompC sr2 lSr2 -> case mkFork1C k s ca po sr1 sr2 of
                                    MkFork1C rStrictR lSR1 lSR2 ->
                                        case mkArg31C k s ca of
                                            MkArg31C a1 l1 -> case mkArg32C k ca of
                                                MkArg32C a2 l2 -> case mkArg33C k s ca of
                                                    MkArg33C a3 l3 -> case mkB3C k s ca pFst a1 of
                                                        MkB3C pf1 lPf1 -> case mkB3C k s ca pSnd a1 of
                                                            MkB3C ps1 lPs1 -> case mkB3C k s ca pFst a3 of
                                                                MkB3C pf3 lPf3 -> case mkB3C k s ca pSnd a3 of
                                                                    MkB3C ps3 lPs3 -> case mkB3C k s ca rRelF pf1 of
                                                                        MkB3C rfA lRfA -> case mkS3C k s ca rfA a2 of
                                                                            MkS3C rfB lRfB -> case mkS3C k s ca rfB pf3 of
                                                                                MkS3C leftC lLeftC -> case mkB3C k s ca rRelG ps1 of
                                                                                    MkB3C rgA lRgA -> case mkS3C k s ca rgA a2 of
                                                                                        MkS3C rgB lRgB -> case mkS3C k s ca rgB ps3 of
                                                                                            MkS3C rightC lRightC -> case mkFork3C k s ca po leftC rightC of
                                                                                                MkFork3C rRel lRel1 lRel2 ->
                                                                                                    case mkArg21C k ca of
                                                                                                        MkArg21C b1 lb1 -> case mkArg22C k s ca of
                                                                                                            MkArg22C b2 lb2 -> case mkB2C k s ca pFst b1 of
                                                                                                                MkB2C bf1 lBf1 -> case mkB2C k s ca pFst b2 of
                                                                                                                    MkB2C bf2 lBf2 -> case mkB2C k s ca pSnd b1 of
                                                                                                                        MkB2C bs1 lBs1 -> case mkB2C k s ca pSnd b2 of
                                                                                                                            MkB2C bs2 lBs2 -> case mkB2C k s ca rSvF bf1 of
                                                                                                                                MkB2C svFA lSvFA -> case mkS2C k s ca svFA bf2 of
                                                                                                                                    MkS2C svFC lSvFC -> case mkB2C k s ca rSvG bs1 of
                                                                                                                                        MkB2C svGA lSvGA -> case mkS2C k s ca svGA bs2 of
                                                                                                                                            MkS2C svGC lSvGC -> case mkFork2C k s ca po svFC svGC of
                                                                                                                                                MkFork2C rSv lSv1 lSv2 -> case mkFork1C k s ca po rTotF rTotG of
                                                                                                                                                    MkFork1C rTot lTot1 lTot2 ->
                                                                                                                                                        MkRTMor
                                                                                                                                                            setZ
                                                                                                                                                            prodObj
                                                                                                                                                            ( \r1 r2 e12 (MkRTPairRel rf rg) -> case kiComb k s ca of
                                                                                                                                                                Reveal ki Refl -> case caApply ca r1 k of
                                                                                                                                                                    Reveal r11 Refl -> case caApply ca r2 k of
                                                                                                                                                                        Reveal r21 Refl -> case caApply ca r1 ki of
                                                                                                                                                                            Reveal r12 Refl -> case caApply ca r2 ki of
                                                                                                                                                                                Reveal r22 Refl ->
                                                                                                                                                                                    MkRTPairRel
                                                                                                                                                                                        (satF r11 r21 (p1Eq k ca r1 r2 e12) rf)
                                                                                                                                                                                        (satG r12 r22 (p2Eq k s ca r1 r2 e12) rg)
                                                                                                                                                            )
                                                                                                                                                            rStrictL
                                                                                                                                                            ( \r (MkRTPairRel rf _) -> case caApply ca r k of
                                                                                                                                                                Reveal r1 Refl -> case caApply ca rSLF r1 of
                                                                                                                                                                    Reveal res Refl -> case caApply ca rStrictL r of
                                                                                                                                                                        Reveal cr Refl ->
                                                                                                                                                                            satZ cr res (useComp ca rSLF (lStrictL r) (lFst r)) (hSLF r1 rf)
                                                                                                                                                            )
                                                                                                                                                            rStrictR
                                                                                                                                                            ( \r (MkRTPairRel rf rg) -> case kiComb k s ca of
                                                                                                                                                                Reveal ki Refl -> case caApply ca r k of
                                                                                                                                                                    Reveal r1 Refl -> case caApply ca r ki of
                                                                                                                                                                        Reveal r2 Refl -> case caApply ca rSRF r1 of
                                                                                                                                                                            Reveal rx Refl -> case caApply ca rSRG r2 of
                                                                                                                                                                                Reveal ry Refl -> case caApply ca rStrictR r of
                                                                                                                                                                                    Reveal cr Refl -> case caApply ca cr k of
                                                                                                                                                                                        Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                                                                                            Reveal cr2 Refl ->
                                                                                                                                                                                                MkRTProdEq
                                                                                                                                                                                                    (satX cr1 rx (caTrans ca (lSR1 r) (useComp ca rSRF (lSr1 r) (lFst r))) (hSRF r1 rf))
                                                                                                                                                                                                    (satY cr2 ry (caTrans ca (lSR2 r) (useComp ca rSRG (lSr2 r) (lSnd r))) (hSRG r2 rg))
                                                                                                                                                            )
                                                                                                                                                            rRel
                                                                                                                                                            ( \rf rz rp (MkRTPairRel f1 g1) ez (MkRTProdEq ex ey) ->
                                                                                                                                                                case kiComb k s ca of
                                                                                                                                                                    Reveal ki Refl -> case caApply ca rf k of
                                                                                                                                                                        Reveal rf1 Refl -> case caApply ca rf ki of
                                                                                                                                                                            Reveal rf2 Refl -> case caApply ca rp k of
                                                                                                                                                                                Reveal rp1 Refl -> case caApply ca rp ki of
                                                                                                                                                                                    Reveal rp2 Refl -> case caApply ca rRelF rf1 of
                                                                                                                                                                                        Reveal relf1 Refl -> case caApply ca relf1 rz of
                                                                                                                                                                                            Reveal relfz Refl -> case caApply ca relfz rp1 of
                                                                                                                                                                                                Reveal resL Refl -> case caApply ca rRelG rf2 of
                                                                                                                                                                                                    Reveal relg1 Refl -> case caApply ca relg1 rz of
                                                                                                                                                                                                        Reveal relgz Refl -> case caApply ca relgz rp2 of
                                                                                                                                                                                                            Reveal resR Refl -> case apply2 ca rRel rf rz of
                                                                                                                                                                                                                Reveal r12 Refl -> case caApply ca r12 rp of
                                                                                                                                                                                                                    Reveal cr Refl -> case caApply ca cr k of
                                                                                                                                                                                                                        Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                                                                                                                            Reveal cr2 Refl -> case apply2 ca a1 rf rz of
                                                                                                                                                                                                                                Reveal a12 Refl -> case caApply ca a12 rp of
                                                                                                                                                                                                                                    Reveal a1v Refl -> case apply2 ca a3 rf rz of
                                                                                                                                                                                                                                        Reveal a32 Refl -> case caApply ca a32 rp of
                                                                                                                                                                                                                                            Reveal a3v Refl ->
                                                                                                                                                                                                                                                let ePf1 = caTrans ca (lPf1 rf rz rp) (useP1Of k ca a1v rf (lFst a1v) (l1 rf rz rp))
                                                                                                                                                                                                                                                    ePs1 = caTrans ca (lPs1 rf rz rp) (useP2Of k s ca a1v rf (lSnd a1v) (l1 rf rz rp))
                                                                                                                                                                                                                                                    ePf3 = caTrans ca (lPf3 rf rz rp) (useP1Of k ca a3v rp (lFst a3v) (l3 rf rz rp))
                                                                                                                                                                                                                                                    ePs3 = caTrans ca (lPs3 rf rz rp) (useP2Of k s ca a3v rp (lSnd a3v) (l3 rf rz rp))
                                                                                                                                                                                                                                                    eL = useS3 ca pf3 rf rz rp relfz (lLeftC rf rz rp) (useS3 ca a2 rf rz rp relf1 (lRfB rf rz rp) (useB3 ca rRelF (lRfA rf rz rp) ePf1) (l2 rf rz rp)) ePf3
                                                                                                                                                                                                                                                    eR = useS3 ca ps3 rf rz rp relgz (lRightC rf rz rp) (useS3 ca a2 rf rz rp relg1 (lRgB rf rz rp) (useB3 ca rRelG (lRgA rf rz rp) ePs1) (l2 rf rz rp)) ePs3
                                                                                                                                                                                                                                                 in MkRTPairRel
                                                                                                                                                                                                                                                        (satF cr1 resL (caTrans ca (lRel1 rf rz rp) eL) (hRelF rf1 rz rp1 f1 ez ex))
                                                                                                                                                                                                                                                        (satG cr2 resR (caTrans ca (lRel2 rf rz rp) eR) (hRelG rf2 rz rp2 g1 ez ey))
                                                                                                                                                            )
                                                                                                                                                            rSv
                                                                                                                                                            ( \r1 r2 (MkRTPairRel f1 g1) (MkRTPairRel f2 g2) ->
                                                                                                                                                                case kiComb k s ca of
                                                                                                                                                                    Reveal ki Refl -> case caApply ca r1 k of
                                                                                                                                                                        Reveal r11 Refl -> case caApply ca r1 ki of
                                                                                                                                                                            Reveal r12 Refl -> case caApply ca r2 k of
                                                                                                                                                                                Reveal r21 Refl -> case caApply ca r2 ki of
                                                                                                                                                                                    Reveal r22 Refl -> case caApply ca rSvF r11 of
                                                                                                                                                                                        Reveal svf1 Refl -> case caApply ca svf1 r21 of
                                                                                                                                                                                            Reveal resX Refl -> case caApply ca rSvG r12 of
                                                                                                                                                                                                Reveal svg1 Refl -> case caApply ca svg1 r22 of
                                                                                                                                                                                                    Reveal resY Refl -> case apply2 ca rSv r1 r2 of
                                                                                                                                                                                                        Reveal cr Refl -> case caApply ca cr k of
                                                                                                                                                                                                            Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                                                                                                                Reveal cr2 Refl -> case apply2 ca b1 r1 r2 of
                                                                                                                                                                                                                    Reveal b1v Refl -> case apply2 ca b2 r1 r2 of
                                                                                                                                                                                                                        Reveal b2v Refl ->
                                                                                                                                                                                                                            let eF1 = caTrans ca (lBf1 r1 r2) (useP1Of k ca b1v r1 (lFst b1v) (lb1 r1 r2))
                                                                                                                                                                                                                                eF2 = caTrans ca (lBf2 r1 r2) (useP1Of k ca b2v r2 (lFst b2v) (lb2 r1 r2))
                                                                                                                                                                                                                                eS1 = caTrans ca (lBs1 r1 r2) (useP2Of k s ca b1v r1 (lSnd b1v) (lb1 r1 r2))
                                                                                                                                                                                                                                eS2 = caTrans ca (lBs2 r1 r2) (useP2Of k s ca b2v r2 (lSnd b2v) (lb2 r1 r2))
                                                                                                                                                                                                                                eX = useS2 ca bf2 r1 r2 svf1 (lSvFC r1 r2) (useB2 ca rSvF (lSvFA r1 r2) eF1) eF2
                                                                                                                                                                                                                                eY = useS2 ca bs2 r1 r2 svg1 (lSvGC r1 r2) (useB2 ca rSvG (lSvGA r1 r2) eS1) eS2
                                                                                                                                                                                                                             in MkRTProdEq
                                                                                                                                                                                                                                    (satX cr1 resX (caTrans ca (lSv1 r1 r2) eX) (hSvF r11 r21 f1 f2))
                                                                                                                                                                                                                                    (satY cr2 resY (caTrans ca (lSv2 r1 r2) eY) (hSvG r12 r22 g1 g2))
                                                                                                                                                            )
                                                                                                                                                            rTot
                                                                                                                                                            ( \rz ez -> case hTotF rz ez of
                                                                                                                                                                MkSomeRel rf -> case hTotG rz ez of
                                                                                                                                                                    MkSomeRel rg -> case caApply ca rTotF rz of
                                                                                                                                                                        Reveal rtf Refl -> case caApply ca rTotG rz of
                                                                                                                                                                            Reveal rtg Refl -> case caApply ca rTot rz of
                                                                                                                                                                                Reveal cr Refl -> case kiComb k s ca of
                                                                                                                                                                                    Reveal ki Refl -> case caApply ca cr k of
                                                                                                                                                                                        Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                                                                                            Reveal cr2 Refl ->
                                                                                                                                                                                                MkSomeRel
                                                                                                                                                                                                    ( MkRTPairRel
                                                                                                                                                                                                        (satF cr1 rtf (lTot1 rz) rf)
                                                                                                                                                                                                        (satG cr2 rtg (lTot2 rz) rg)
                                                                                                                                                                                                    )
                                                                                                                                                            )

-- | First product beta law: @fst . <F, G> = F@.
rtProdBeta1 ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (z :: Type)
        (eqZ :: z -> z -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> a -> Type)
        (relF :: z -> x -> a -> Type)
        (relG :: z -> y -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTMor a app eqv z eqZ x eqX relF ->
    RTMor a app eqv z eqZ y eqY relG ->
    RTMorEq
        a
        app
        z
        x
        (RTComp a app k s z (RTPair x y) x (RTPairRel a app k s z x y relF relG) (RTFstRel a app k s x y eqX eqY))
        relF
rtProdBeta1 k s ca morF@(MkRTMor _ setX satF rSLF hSLF _ _ rRelF hRelF _ _ _ _) morG@(MkRTMor _ setY _ _ _ _ _ _ _ _ _ _ _) =
    case mkPairOps k s ca of
        po@(MkPairOps _ _ pFst lFst pSnd lSnd _ _ _) ->
            let lhs = compRT k s ca (rtPairMor k s ca morF morG) (rtFstMor k s ca setX setY)
             in case mkCompC k s ca pFst pFst of
                    MkCompC p11 lP11 -> case mkCompC k s ca pFst pSnd of
                        MkCompC p21 lP21 -> case mkCompC k s ca rSLF p11 of
                            MkCompC slC lSlC -> case mkCompC k s ca rRelF p11 of
                                MkCompC r1C lR1C -> case mkS1C s ca r1C slC of
                                    MkS1C r2C lR2C -> case mkS1C s ca r2C p21 of
                                        MkS1C eLR lELR ->
                                            rtMorEqFromLeft
                                                k
                                                s
                                                ca
                                                lhs
                                                morF
                                                eLR
                                                ( \r (MkRTComp (MkRTPairRel rf _) (MkRTFstRel ex _)) ->
                                                    case kiComb k s ca of
                                                        Reveal ki Refl -> case caApply ca r k of
                                                            Reveal r1 Refl -> case caApply ca r ki of
                                                                Reveal r2 Refl -> case caApply ca r1 k of
                                                                    Reveal r11 Refl -> case caApply ca r2 k of
                                                                        Reveal r21 Refl -> case caApply ca rSLF r11 of
                                                                            Reveal rz Refl -> case caApply ca rRelF r11 of
                                                                                Reveal rf1 Refl -> case caApply ca rf1 rz of
                                                                                    Reveal rfz Refl -> case caApply ca rfz r21 of
                                                                                        Reveal res Refl -> case caApply ca eLR r of
                                                                                            Reveal cr Refl ->
                                                                                                let e11 = caTrans ca (useComp ca pFst (lP11 r) (lFst r)) (lFst r1)
                                                                                                    e21 = caTrans ca (useComp ca pFst (lP21 r) (lSnd r)) (lFst r2)
                                                                                                    eSl = useComp ca rSLF (lSlC r) e11
                                                                                                    eR1 = useComp ca rRelF (lR1C r) e11
                                                                                                    eR2 = useS1 ca slC r rf1 (lR2C r) eR1 eSl
                                                                                                    eAll = useS1 ca p21 r rfz (lELR r) eR2 e21
                                                                                                 in case po of
                                                                                                        _ -> satF cr res eAll (hRelF r11 rz r21 rf (hSLF r11 rf) ex)
                                                )

-- | Second product beta law: @snd . <F, G> = G@.
rtProdBeta2 ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (z :: Type)
        (eqZ :: z -> z -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> a -> Type)
        (relF :: z -> x -> a -> Type)
        (relG :: z -> y -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTMor a app eqv z eqZ x eqX relF ->
    RTMor a app eqv z eqZ y eqY relG ->
    RTMorEq
        a
        app
        z
        y
        (RTComp a app k s z (RTPair x y) y (RTPairRel a app k s z x y relF relG) (RTSndRel a app k s x y eqX eqY))
        relG
rtProdBeta2 k s ca morF@(MkRTMor _ setX _ _ _ _ _ _ _ _ _ _ _) morG@(MkRTMor _ setY satG rSLG hSLG _ _ rRelG hRelG _ _ _ _) =
    case mkPairOps k s ca of
        (MkPairOps _ _ pFst lFst pSnd lSnd _ _ _) ->
            let lhs = compRT k s ca (rtPairMor k s ca morF morG) (rtSndMor k s ca setX setY)
             in case mkCompC k s ca pSnd pFst of
                    MkCompC p12 lP12 -> case mkCompC k s ca pSnd pSnd of
                        MkCompC p22 lP22 -> case mkCompC k s ca rSLG p12 of
                            MkCompC slC lSlC -> case mkCompC k s ca rRelG p12 of
                                MkCompC r1C lR1C -> case mkS1C s ca r1C slC of
                                    MkS1C r2C lR2C -> case mkS1C s ca r2C p22 of
                                        MkS1C eLR lELR ->
                                            rtMorEqFromLeft
                                                k
                                                s
                                                ca
                                                lhs
                                                morG
                                                eLR
                                                ( \r (MkRTComp (MkRTPairRel _ rg) (MkRTSndRel _ ey)) ->
                                                    case kiComb k s ca of
                                                        Reveal ki Refl -> case caApply ca r k of
                                                            Reveal r1 Refl -> case caApply ca r ki of
                                                                Reveal r2 Refl -> case caApply ca r1 ki of
                                                                    Reveal r12 Refl -> case caApply ca r2 ki of
                                                                        Reveal r22 Refl -> case caApply ca rSLG r12 of
                                                                            Reveal rz Refl -> case caApply ca rRelG r12 of
                                                                                Reveal rg1 Refl -> case caApply ca rg1 rz of
                                                                                    Reveal rgz Refl -> case caApply ca rgz r22 of
                                                                                        Reveal res Refl -> case caApply ca eLR r of
                                                                                            Reveal cr Refl ->
                                                                                                let e12 = caTrans ca (useComp ca pSnd (lP12 r) (lFst r)) (lSnd r1)
                                                                                                    e22 = caTrans ca (useComp ca pSnd (lP22 r) (lSnd r)) (lSnd r2)
                                                                                                    eSl = useComp ca rSLG (lSlC r) e12
                                                                                                    eR1 = useComp ca rRelG (lR1C r) e12
                                                                                                    eR2 = useS1 ca slC r rg1 (lR2C r) eR1 eSl
                                                                                                    eAll = useS1 ca p22 r rgz (lELR r) eR2 e22
                                                                                                 in satG cr res eAll (hRelG r12 rz r22 rg (hSLG r12 rg) ey)
                                                )

-- | Product uniqueness: if @fst . H = F@ and @snd . H = G@, then @H = <F, G>@.
rtProdUnique ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (z :: Type)
        (eqZ :: z -> z -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> a -> Type)
        (relF :: z -> x -> a -> Type)
        (relG :: z -> y -> a -> Type)
        (relH :: z -> RTPair x y -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTMor a app eqv z eqZ x eqX relF ->
    RTMor a app eqv z eqZ y eqY relG ->
    RTMor a app eqv z eqZ (RTPair x y) (RTProdEq a app k s x y eqX eqY) relH ->
    RTMorEq a app z x (RTComp a app k s z (RTPair x y) x relH (RTFstRel a app k s x y eqX eqY)) relF ->
    RTMorEq a app z y (RTComp a app k s z (RTPair x y) y relH (RTSndRel a app k s x y eqX eqY)) relG ->
    RTMorEq a app z (RTPair x y) relH (RTPairRel a app k s z x y relF relG)
rtProdUnique
    k
    s
    ca
    morF@(MkRTMor _ _ satF _ _ _ _ _ _ _ _ _ _)
    morG@(MkRTMor _ _ satG _ _ _ _ _ _ _ _ _ _)
    morH@(MkRTMor _ _ _ _ _ rSRH hSRH _ _ _ _ _ _)
    (MkRTMorEq eF hF _ _)
    (MkRTMorEq eG hG _ _) =
        case mkPairOps k s ca of
            po@(MkPairOps ic lawI _ _ _ _ _ _ _) ->
                let pairM = rtPairMor k s ca morF morG
                 in case mkFork1C k s ca po ic rSRH of
                        MkFork1C pairHR lHR1 lHR2 -> case mkCompC k s ca eF pairHR of
                            MkCompC fC lFC -> case mkCompC k s ca eG pairHR of
                                MkCompC gC lGC -> case mkFork1C k s ca po fC gC of
                                    MkFork1C eLR lE1 lE2 ->
                                        rtMorEqFromLeft
                                            k
                                            s
                                            ca
                                            morH
                                            pairM
                                            eLR
                                            ( \r rh -> case hSRH r rh of
                                                MkRTProdEq ex ey ->
                                                    case kiComb k s ca of
                                                        Reveal ki Refl -> case caApply ca rSRH r of
                                                            Reveal rsr Refl -> case caApply ca rsr k of
                                                                Reveal rsr1 Refl -> case caApply ca rsr ki of
                                                                    Reveal rsr2 Refl -> case caApply ca pairHR r of
                                                                        Reveal phr Refl -> case caApply ca phr k of
                                                                            Reveal phr1 Refl -> case caApply ca phr ki of
                                                                                Reveal phr2 Refl -> case caApply ca phr2 k of
                                                                                    Reveal phr21 Refl -> case caApply ca phr2 ki of
                                                                                        Reveal phr22 Refl -> case caApply ca eF phr of
                                                                                            Reveal rf' Refl -> case caApply ca eG phr of
                                                                                                Reveal rg' Refl -> case caApply ca eLR r of
                                                                                                    Reveal cr Refl -> case caApply ca cr k of
                                                                                                        Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                            Reveal cr2 Refl ->
                                                                                                                case morH of
                                                                                                                    MkRTMor _ _ satH _ _ _ _ _ _ _ _ _ _ ->
                                                                                                                        case morF of
                                                                                                                            MkRTMor _ (MkRTSet satX _ _ _ _) _ _ _ _ _ _ _ _ _ _ _ ->
                                                                                                                                case morG of
                                                                                                                                    MkRTMor _ (MkRTSet satY _ _ _ _) _ _ _ _ _ _ _ _ _ _ _ ->
                                                                                                                                        let rh' = satH phr1 r (caTrans ca (lHR1 r) (lawI r)) rh
                                                                                                                                            ex' = satX phr21 rsr1 (p1Eq k ca phr2 rsr (lHR2 r)) ex
                                                                                                                                            ey' = satY phr22 rsr2 (p2Eq k s ca phr2 rsr (lHR2 r)) ey
                                                                                                                                            comp1 = MkRTComp rh' (MkRTFstRel ex' ey')
                                                                                                                                            comp2 = MkRTComp rh' (MkRTSndRel ex' ey')
                                                                                                                                         in MkRTPairRel
                                                                                                                                                (satF cr1 rf' (caTrans ca (lE1 r) (lFC r)) (hF phr comp1))
                                                                                                                                                (satG cr2 rg' (caTrans ca (lE2 r) (lGC r)) (hG phr comp2))
                                            )

-- | Functorial product map @F x G : X x Y -> X' x Y'@.
rtProdMapMor ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> a -> Type)
        (x' :: Type)
        (eqX' :: x' -> x' -> a -> Type)
        (y' :: Type)
        (eqY' :: y' -> y' -> a -> Type)
        (relF :: x -> x' -> a -> Type)
        (relG :: y -> y' -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTMor a app eqv x eqX x' eqX' relF ->
    RTMor a app eqv y eqY y' eqY' relG ->
    RTMor
        a
        app
        eqv
        (RTPair x y)
        (RTProdEq a app k s x y eqX eqY)
        (RTPair x' y')
        (RTProdEq a app k s x' y' eqX' eqY')
        (RTProdMapRel a app k s x y x' y' relF relG)
rtProdMapMor
    k
    s
    ca
    (MkRTMor setX@(MkRTSet satX _ _ _ _) setX'@(MkRTSet satX' _ _ _ _) satF rSLF hSLF rSRF hSRF rRelF hRelF rSvF hSvF rTotF hTotF)
    (MkRTMor setY@(MkRTSet satY _ _ _ _) setY'@(MkRTSet satY' _ _ _ _) satG rSLG hSLG rSRG hSRG rRelG hRelG rSvG hSvG rTotG hTotG) =
        case mkPairOps k s ca of
            po@(MkPairOps _ _ pFst lFst pSnd lSnd _ _ _) ->
                let domObj = rtProdObj k s ca setX setY
                    codObj = rtProdObj k s ca setX' setY'
                 in case mkCompC k s ca rSLF pFst of
                        MkCompC sl1 lSl1 -> case mkCompC k s ca rSLG pSnd of
                            MkCompC sl2 lSl2 -> case mkFork1C k s ca po sl1 sl2 of
                                MkFork1C rStrictL lSL1 lSL2 -> case mkCompC k s ca rSRF pFst of
                                    MkCompC sr1 lSr1 -> case mkCompC k s ca rSRG pSnd of
                                        MkCompC sr2 lSr2 -> case mkFork1C k s ca po sr1 sr2 of
                                            MkFork1C rStrictR lSR1 lSR2 ->
                                                case mkArg31C k s ca of
                                                    MkArg31C a1 l1 -> case mkArg32C k ca of
                                                        MkArg32C a2 l2 -> case mkArg33C k s ca of
                                                            MkArg33C a3 l3 -> case mkB3C k s ca pFst a1 of
                                                                MkB3C pf1 lPf1 -> case mkB3C k s ca pSnd a1 of
                                                                    MkB3C ps1 lPs1 -> case mkB3C k s ca pFst a2 of
                                                                        MkB3C pf2 lPf2 -> case mkB3C k s ca pSnd a2 of
                                                                            MkB3C ps2 lPs2 -> case mkB3C k s ca pFst a3 of
                                                                                MkB3C pf3 lPf3 -> case mkB3C k s ca pSnd a3 of
                                                                                    MkB3C ps3 lPs3 -> case mkB3C k s ca rRelF pf1 of
                                                                                        MkB3C rfA lRfA -> case mkS3C k s ca rfA pf2 of
                                                                                            MkS3C rfB lRfB -> case mkS3C k s ca rfB pf3 of
                                                                                                MkS3C leftC lLeftC -> case mkB3C k s ca rRelG ps1 of
                                                                                                    MkB3C rgA lRgA -> case mkS3C k s ca rgA ps2 of
                                                                                                        MkS3C rgB lRgB -> case mkS3C k s ca rgB ps3 of
                                                                                                            MkS3C rightC lRightC -> case mkFork3C k s ca po leftC rightC of
                                                                                                                MkFork3C rRel lRel1 lRel2 ->
                                                                                                                    case mkArg21C k ca of
                                                                                                                        MkArg21C b1 lb1 -> case mkArg22C k s ca of
                                                                                                                            MkArg22C b2 lb2 -> case mkB2C k s ca pFst b1 of
                                                                                                                                MkB2C bf1 lBf1 -> case mkB2C k s ca pFst b2 of
                                                                                                                                    MkB2C bf2 lBf2 -> case mkB2C k s ca pSnd b1 of
                                                                                                                                        MkB2C bs1 lBs1 -> case mkB2C k s ca pSnd b2 of
                                                                                                                                            MkB2C bs2 lBs2 -> case mkB2C k s ca rSvF bf1 of
                                                                                                                                                MkB2C svFA lSvFA -> case mkS2C k s ca svFA bf2 of
                                                                                                                                                    MkS2C svFC lSvFC -> case mkB2C k s ca rSvG bs1 of
                                                                                                                                                        MkB2C svGA lSvGA -> case mkS2C k s ca svGA bs2 of
                                                                                                                                                            MkS2C svGC lSvGC -> case mkFork2C k s ca po svFC svGC of
                                                                                                                                                                MkFork2C rSv lSv1 lSv2 -> case mkCompC k s ca rTotF pFst of
                                                                                                                                                                    MkCompC t1 lT1 -> case mkCompC k s ca rTotG pSnd of
                                                                                                                                                                        MkCompC t2 lT2 -> case mkFork1C k s ca po t1 t2 of
                                                                                                                                                                            MkFork1C rTot lTot1 lTot2 ->
                                                                                                                                                                                MkRTMor
                                                                                                                                                                                    domObj
                                                                                                                                                                                    codObj
                                                                                                                                                                                    ( \r1 r2 e12 (MkRTProdMapRel rf rg) -> case kiComb k s ca of
                                                                                                                                                                                        Reveal ki Refl -> case caApply ca r1 k of
                                                                                                                                                                                            Reveal r11 Refl -> case caApply ca r2 k of
                                                                                                                                                                                                Reveal r21 Refl -> case caApply ca r1 ki of
                                                                                                                                                                                                    Reveal r12 Refl -> case caApply ca r2 ki of
                                                                                                                                                                                                        Reveal r22 Refl ->
                                                                                                                                                                                                            MkRTProdMapRel
                                                                                                                                                                                                                (satF r11 r21 (p1Eq k ca r1 r2 e12) rf)
                                                                                                                                                                                                                (satG r12 r22 (p2Eq k s ca r1 r2 e12) rg)
                                                                                                                                                                                    )
                                                                                                                                                                                    rStrictL
                                                                                                                                                                                    ( \r (MkRTProdMapRel rf rg) -> case kiComb k s ca of
                                                                                                                                                                                        Reveal ki Refl -> case caApply ca r k of
                                                                                                                                                                                            Reveal r1 Refl -> case caApply ca r ki of
                                                                                                                                                                                                Reveal r2 Refl -> case caApply ca rSLF r1 of
                                                                                                                                                                                                    Reveal rx Refl -> case caApply ca rSLG r2 of
                                                                                                                                                                                                        Reveal ry Refl -> case caApply ca rStrictL r of
                                                                                                                                                                                                            Reveal cr Refl -> case caApply ca cr k of
                                                                                                                                                                                                                Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                                                                                                                    Reveal cr2 Refl ->
                                                                                                                                                                                                                        MkRTProdEq
                                                                                                                                                                                                                            (satX cr1 rx (caTrans ca (lSL1 r) (useComp ca rSLF (lSl1 r) (lFst r))) (hSLF r1 rf))
                                                                                                                                                                                                                            (satY cr2 ry (caTrans ca (lSL2 r) (useComp ca rSLG (lSl2 r) (lSnd r))) (hSLG r2 rg))
                                                                                                                                                                                    )
                                                                                                                                                                                    rStrictR
                                                                                                                                                                                    ( \r (MkRTProdMapRel rf rg) -> case kiComb k s ca of
                                                                                                                                                                                        Reveal ki Refl -> case caApply ca r k of
                                                                                                                                                                                            Reveal r1 Refl -> case caApply ca r ki of
                                                                                                                                                                                                Reveal r2 Refl -> case caApply ca rSRF r1 of
                                                                                                                                                                                                    Reveal rx' Refl -> case caApply ca rSRG r2 of
                                                                                                                                                                                                        Reveal ry' Refl -> case caApply ca rStrictR r of
                                                                                                                                                                                                            Reveal cr Refl -> case caApply ca cr k of
                                                                                                                                                                                                                Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                                                                                                                    Reveal cr2 Refl ->
                                                                                                                                                                                                                        MkRTProdEq
                                                                                                                                                                                                                            (satX' cr1 rx' (caTrans ca (lSR1 r) (useComp ca rSRF (lSr1 r) (lFst r))) (hSRF r1 rf))
                                                                                                                                                                                                                            (satY' cr2 ry' (caTrans ca (lSR2 r) (useComp ca rSRG (lSr2 r) (lSnd r))) (hSRG r2 rg))
                                                                                                                                                                                    )
                                                                                                                                                                                    rRel
                                                                                                                                                                                    ( \rf rx ry (MkRTProdMapRel f1 g1) (MkRTProdEq ex ey) (MkRTProdEq ex' ey') ->
                                                                                                                                                                                        case kiComb k s ca of
                                                                                                                                                                                            Reveal ki Refl -> case caApply ca rf k of
                                                                                                                                                                                                Reveal rf1 Refl -> case caApply ca rf ki of
                                                                                                                                                                                                    Reveal rf2 Refl -> case caApply ca rx k of
                                                                                                                                                                                                        Reveal rx1 Refl -> case caApply ca rx ki of
                                                                                                                                                                                                            Reveal rx2 Refl -> case caApply ca ry k of
                                                                                                                                                                                                                Reveal ry1 Refl -> case caApply ca ry ki of
                                                                                                                                                                                                                    Reveal ry2 Refl -> case caApply ca rRelF rf1 of
                                                                                                                                                                                                                        Reveal relf1 Refl -> case caApply ca relf1 rx1 of
                                                                                                                                                                                                                            Reveal relfx Refl -> case caApply ca relfx ry1 of
                                                                                                                                                                                                                                Reveal resL Refl -> case caApply ca rRelG rf2 of
                                                                                                                                                                                                                                    Reveal relg1 Refl -> case caApply ca relg1 rx2 of
                                                                                                                                                                                                                                        Reveal relgx Refl -> case caApply ca relgx ry2 of
                                                                                                                                                                                                                                            Reveal resR Refl -> case apply2 ca rRel rf rx of
                                                                                                                                                                                                                                                Reveal r12 Refl -> case caApply ca r12 ry of
                                                                                                                                                                                                                                                    Reveal cr Refl -> case caApply ca cr k of
                                                                                                                                                                                                                                                        Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                                                                                                                                                            Reveal cr2 Refl -> case apply2 ca a1 rf rx of
                                                                                                                                                                                                                                                                Reveal a12 Refl -> case caApply ca a12 ry of
                                                                                                                                                                                                                                                                    Reveal a1v Refl -> case apply2 ca a2 rf rx of
                                                                                                                                                                                                                                                                        Reveal a22 Refl -> case caApply ca a22 ry of
                                                                                                                                                                                                                                                                            Reveal a2v Refl -> case apply2 ca a3 rf rx of
                                                                                                                                                                                                                                                                                Reveal a32 Refl -> case caApply ca a32 ry of
                                                                                                                                                                                                                                                                                    Reveal a3v Refl ->
                                                                                                                                                                                                                                                                                        let ePf1 = caTrans ca (lPf1 rf rx ry) (useP1Of k ca a1v rf (lFst a1v) (l1 rf rx ry))
                                                                                                                                                                                                                                                                                            ePs1 = caTrans ca (lPs1 rf rx ry) (useP2Of k s ca a1v rf (lSnd a1v) (l1 rf rx ry))
                                                                                                                                                                                                                                                                                            ePf2 = caTrans ca (lPf2 rf rx ry) (useP1Of k ca a2v rx (lFst a2v) (l2 rf rx ry))
                                                                                                                                                                                                                                                                                            ePs2 = caTrans ca (lPs2 rf rx ry) (useP2Of k s ca a2v rx (lSnd a2v) (l2 rf rx ry))
                                                                                                                                                                                                                                                                                            ePf3 = caTrans ca (lPf3 rf rx ry) (useP1Of k ca a3v ry (lFst a3v) (l3 rf rx ry))
                                                                                                                                                                                                                                                                                            ePs3 = caTrans ca (lPs3 rf rx ry) (useP2Of k s ca a3v ry (lSnd a3v) (l3 rf rx ry))
                                                                                                                                                                                                                                                                                            eL = useS3 ca pf3 rf rx ry relfx (lLeftC rf rx ry) (useS3 ca pf2 rf rx ry relf1 (lRfB rf rx ry) (useB3 ca rRelF (lRfA rf rx ry) ePf1) ePf2) ePf3
                                                                                                                                                                                                                                                                                            eR = useS3 ca ps3 rf rx ry relgx (lRightC rf rx ry) (useS3 ca ps2 rf rx ry relg1 (lRgB rf rx ry) (useB3 ca rRelG (lRgA rf rx ry) ePs1) ePs2) ePs3
                                                                                                                                                                                                                                                                                         in MkRTProdMapRel
                                                                                                                                                                                                                                                                                                (satF cr1 resL (caTrans ca (lRel1 rf rx ry) eL) (hRelF rf1 rx1 ry1 f1 ex ex'))
                                                                                                                                                                                                                                                                                                (satG cr2 resR (caTrans ca (lRel2 rf rx ry) eR) (hRelG rf2 rx2 ry2 g1 ey ey'))
                                                                                                                                                                                    )
                                                                                                                                                                                    rSv
                                                                                                                                                                                    ( \r1 r2 (MkRTProdMapRel f1 g1) (MkRTProdMapRel f2 g2) ->
                                                                                                                                                                                        case kiComb k s ca of
                                                                                                                                                                                            Reveal ki Refl -> case caApply ca r1 k of
                                                                                                                                                                                                Reveal r11 Refl -> case caApply ca r1 ki of
                                                                                                                                                                                                    Reveal r12 Refl -> case caApply ca r2 k of
                                                                                                                                                                                                        Reveal r21 Refl -> case caApply ca r2 ki of
                                                                                                                                                                                                            Reveal r22 Refl -> case caApply ca rSvF r11 of
                                                                                                                                                                                                                Reveal svf1 Refl -> case caApply ca svf1 r21 of
                                                                                                                                                                                                                    Reveal resX Refl -> case caApply ca rSvG r12 of
                                                                                                                                                                                                                        Reveal svg1 Refl -> case caApply ca svg1 r22 of
                                                                                                                                                                                                                            Reveal resY Refl -> case apply2 ca rSv r1 r2 of
                                                                                                                                                                                                                                Reveal cr Refl -> case caApply ca cr k of
                                                                                                                                                                                                                                    Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                                                                                                                                        Reveal cr2 Refl -> case apply2 ca b1 r1 r2 of
                                                                                                                                                                                                                                            Reveal b1v Refl -> case apply2 ca b2 r1 r2 of
                                                                                                                                                                                                                                                Reveal b2v Refl ->
                                                                                                                                                                                                                                                    let eF1 = caTrans ca (lBf1 r1 r2) (useP1Of k ca b1v r1 (lFst b1v) (lb1 r1 r2))
                                                                                                                                                                                                                                                        eF2 = caTrans ca (lBf2 r1 r2) (useP1Of k ca b2v r2 (lFst b2v) (lb2 r1 r2))
                                                                                                                                                                                                                                                        eS1 = caTrans ca (lBs1 r1 r2) (useP2Of k s ca b1v r1 (lSnd b1v) (lb1 r1 r2))
                                                                                                                                                                                                                                                        eS2 = caTrans ca (lBs2 r1 r2) (useP2Of k s ca b2v r2 (lSnd b2v) (lb2 r1 r2))
                                                                                                                                                                                                                                                        eX = useS2 ca bf2 r1 r2 svf1 (lSvFC r1 r2) (useB2 ca rSvF (lSvFA r1 r2) eF1) eF2
                                                                                                                                                                                                                                                        eY = useS2 ca bs2 r1 r2 svg1 (lSvGC r1 r2) (useB2 ca rSvG (lSvGA r1 r2) eS1) eS2
                                                                                                                                                                                                                                                     in MkRTProdEq
                                                                                                                                                                                                                                                            (satX' cr1 resX (caTrans ca (lSv1 r1 r2) eX) (hSvF r11 r21 f1 f2))
                                                                                                                                                                                                                                                            (satY' cr2 resY (caTrans ca (lSv2 r1 r2) eY) (hSvG r12 r22 g1 g2))
                                                                                                                                                                                    )
                                                                                                                                                                                    rTot
                                                                                                                                                                                    ( \r (MkRTProdEq ex ey) -> case kiComb k s ca of
                                                                                                                                                                                        Reveal ki Refl -> case caApply ca r k of
                                                                                                                                                                                            Reveal r1 Refl -> case caApply ca r ki of
                                                                                                                                                                                                Reveal r2 Refl -> case hTotF r1 ex of
                                                                                                                                                                                                    MkSomeRel rf -> case hTotG r2 ey of
                                                                                                                                                                                                        MkSomeRel rg -> case caApply ca rTotF r1 of
                                                                                                                                                                                                            Reveal rtf Refl -> case caApply ca rTotG r2 of
                                                                                                                                                                                                                Reveal rtg Refl -> case caApply ca rTot r of
                                                                                                                                                                                                                    Reveal cr Refl -> case caApply ca cr k of
                                                                                                                                                                                                                        Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                                                                                                                            Reveal cr2 Refl ->
                                                                                                                                                                                                                                MkSomeRel
                                                                                                                                                                                                                                    ( MkRTProdMapRel
                                                                                                                                                                                                                                        (satF cr1 rtf (caTrans ca (lTot1 r) (useComp ca rTotF (lT1 r) (lFst r))) rf)
                                                                                                                                                                                                                                        (satG cr2 rtg (caTrans ca (lTot2 r) (useComp ca rTotG (lT2 r) (lSnd r))) rg)
                                                                                                                                                                                                                                    )
                                                                                                                                                                                    )

-- ---------------------------------------------------------------------------
-- 6. Finite limits: equalizers
-- ---------------------------------------------------------------------------

-- | Equalizer partial equivalence relation for @F, G : X -> Y@.
type RTEqObjEq ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    a ->
    a ->
    forall (x :: Type) ->
    forall (y :: Type) ->
    (x -> x -> a -> Type) ->
    (x -> y -> a -> Type) ->
    (x -> y -> a -> Type) ->
    x ->
    x ->
    a ->
    Type
data RTEqObjEq a app k s x y eqX relF relG v1 v2 r where
    MkRTEqObjEq ::
        forall
            (a :: Type)
            {m :: Matchability}
            (app :: a %m -> a %m -> a)
            (k :: a)
            (s :: a)
            (x :: Type)
            (y :: Type)
            (eqX :: x -> x -> a -> Type)
            (relF :: x -> y -> a -> Type)
            (relG :: x -> y -> a -> Type)
            {v1 :: x}
            {v2 :: x}
            {w :: y}
            {r :: a}.
        eqX v1 v2 (P1 app k r) ->
        relF v1 w (P1 app k (P2 app k s r)) ->
        relG v1 w (P2 app k s (P2 app k s r)) ->
        RTEqObjEq a app k s x y eqX relF relG v1 v2 r

-- | Equalizer object @Eq(F, G)@ in @RT(A)@.
rtEqObj ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> a -> Type)
        (relF :: x -> y -> a -> Type)
        (relG :: x -> y -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTMor a app eqv x eqX y eqY relF ->
    RTMor a app eqv x eqX y eqY relG ->
    RTSet a app eqv x (RTEqObjEq a app k s x y eqX relF relG)
rtEqObj
    k
    s
    ca
    (MkRTMor (MkRTSet satX rsymX hsymX rtrX htrX) _ satF _ _ rSRF hSRF rRelF hRelF _ _ _ _)
    (MkRTMor _ _ satG _ _ _ _ rRelG hRelG _ _ _ _) =
        case mkPairOps k s ca of
            po@(MkPairOps _ _ pFst lFst pSnd lSnd _ _ _) ->
                case mkCompC k s ca pFst pSnd of
                    MkCompC p21 lP21 -> case mkCompC k s ca pSnd pSnd of
                        MkCompC p22 lP22 -> case mkCompC k s ca rsymX pFst of
                            MkCompC sx lSx -> case mkCompC k s ca rSRF p21 of
                                MkCompC eyC lEyC -> case mkCompC k s ca rRelF p21 of
                                    MkCompC rfA lRfA -> case mkS1C s ca rfA pFst of
                                        MkS1C rfB lRfB -> case mkS1C s ca rfB eyC of
                                            MkS1C rfNew lRfNew -> case mkCompC k s ca rRelG p22 of
                                                MkCompC rgA lRgA -> case mkS1C s ca rgA pFst of
                                                    MkS1C rgB lRgB -> case mkS1C s ca rgB eyC of
                                                        MkS1C rgNew lRgNew -> case mkFork1C k s ca po rfNew rgNew of
                                                            MkFork1C witNew lW1 lW2 -> case mkFork1C k s ca po sx witNew of
                                                                MkFork1C rsym lSym1 lSym2 ->
                                                                    case mkArg21C k ca of
                                                                        MkArg21C b1 lb1 -> case mkArg22C k s ca of
                                                                            MkArg22C b2 lb2 -> case mkB2C k s ca pFst b1 of
                                                                                MkB2C bf1 lBf1 -> case mkB2C k s ca pFst b2 of
                                                                                    MkB2C bf2 lBf2 -> case mkB2C k s ca pSnd b1 of
                                                                                        MkB2C bs1 lBs1 -> case mkB2C k s ca rtrX bf1 of
                                                                                            MkB2C txA lTxA -> case mkS2C k s ca txA bf2 of
                                                                                                MkS2C txC lTxC -> case mkFork2C k s ca po txC bs1 of
                                                                                                    MkFork2C rtr lTr1 lTr2 ->
                                                                                                        MkRTSet
                                                                                                            ( \r1 r2 e12 (MkRTEqObjEq ex rf rg) -> case kiComb k s ca of
                                                                                                                Reveal ki Refl -> case caApply ca r1 k of
                                                                                                                    Reveal r11 Refl -> case caApply ca r2 k of
                                                                                                                        Reveal r21 Refl -> case caApply ca r1 ki of
                                                                                                                            Reveal r12 Refl -> case caApply ca r2 ki of
                                                                                                                                Reveal r22 Refl -> case caApply ca r12 k of
                                                                                                                                    Reveal r121 Refl -> case caApply ca r22 k of
                                                                                                                                        Reveal r221 Refl -> case caApply ca r12 ki of
                                                                                                                                            Reveal r122 Refl -> case caApply ca r22 ki of
                                                                                                                                                Reveal r222 Refl ->
                                                                                                                                                    let e2 = p2Eq k s ca r1 r2 e12
                                                                                                                                                     in MkRTEqObjEq
                                                                                                                                                            (satX r11 r21 (p1Eq k ca r1 r2 e12) ex)
                                                                                                                                                            (satF r121 r221 (p1Eq k ca r12 r22 e2) rf)
                                                                                                                                                            (satG r122 r222 (p2Eq k s ca r12 r22 e2) rg)
                                                                                                            )
                                                                                                            rsym
                                                                                                            ( \r (MkRTEqObjEq ex rf rg) -> case kiComb k s ca of
                                                                                                                Reveal ki Refl -> case caApply ca r k of
                                                                                                                    Reveal r1 Refl -> case caApply ca r ki of
                                                                                                                        Reveal r2 Refl -> case caApply ca r2 k of
                                                                                                                            Reveal r21 Refl -> case caApply ca r2 ki of
                                                                                                                                Reveal r22 Refl -> case caApply ca rsymX r1 of
                                                                                                                                    Reveal sx1 Refl -> case caApply ca rSRF r21 of
                                                                                                                                        Reveal ry Refl -> case caApply ca rRelF r21 of
                                                                                                                                            Reveal rf1 Refl -> case caApply ca rf1 r1 of
                                                                                                                                                Reveal rf11 Refl -> case caApply ca rf11 ry of
                                                                                                                                                    Reveal resF Refl -> case caApply ca rRelG r22 of
                                                                                                                                                        Reveal rg1 Refl -> case caApply ca rg1 r1 of
                                                                                                                                                            Reveal rg11 Refl -> case caApply ca rg11 ry of
                                                                                                                                                                Reveal resG Refl -> case caApply ca rsym r of
                                                                                                                                                                    Reveal cr Refl -> case caApply ca cr k of
                                                                                                                                                                        Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                                                                            Reveal cr2 Refl -> case caApply ca cr2 k of
                                                                                                                                                                                Reveal cr21 Refl -> case caApply ca cr2 ki of
                                                                                                                                                                                    Reveal cr22 Refl -> case caApply ca witNew r of
                                                                                                                                                                                        Reveal wnr Refl ->
                                                                                                                                                                                            let e21 = caTrans ca (useComp ca pFst (lP21 r) (lSnd r)) (lFst r2)
                                                                                                                                                                                                e22 = caTrans ca (useComp ca pSnd (lP22 r) (lSnd r)) (lSnd r2)
                                                                                                                                                                                                eEy = useComp ca rSRF (lEyC r) e21
                                                                                                                                                                                                eRF = useS1 ca eyC r rf11 (lRfNew r) (useS1 ca pFst r rf1 (lRfB r) (useComp ca rRelF (lRfA r) e21) (lFst r)) eEy
                                                                                                                                                                                                eRG = useS1 ca eyC r rg11 (lRgNew r) (useS1 ca pFst r rg1 (lRgB r) (useComp ca rRelG (lRgA r) e22) (lFst r)) eEy
                                                                                                                                                                                                eW = lSym2 r
                                                                                                                                                                                                ey = hSRF r21 rf
                                                                                                                                                                                             in MkRTEqObjEq
                                                                                                                                                                                                    (satX cr1 sx1 (caTrans ca (lSym1 r) (useComp ca rsymX (lSx r) (lFst r))) (hsymX r1 ex))
                                                                                                                                                                                                    (satF cr21 resF (caTrans ca (p1Eq k ca cr2 wnr eW) (caTrans ca (lW1 r) eRF)) (hRelF r21 r1 ry rf ex ey))
                                                                                                                                                                                                    (satG cr22 resG (caTrans ca (p2Eq k s ca cr2 wnr eW) (caTrans ca (lW2 r) eRG)) (hRelG r22 r1 ry rg ex ey))
                                                                                                            )
                                                                                                            rtr
                                                                                                            ( \r1 r2 (MkRTEqObjEq ex1 rf1 rg1) (MkRTEqObjEq ex2 _ _) -> case kiComb k s ca of
                                                                                                                Reveal ki Refl -> case caApply ca r1 k of
                                                                                                                    Reveal r11 Refl -> case caApply ca r1 ki of
                                                                                                                        Reveal r12 Refl -> case caApply ca r12 k of
                                                                                                                            Reveal r121 Refl -> case caApply ca r12 ki of
                                                                                                                                Reveal r122 Refl -> case caApply ca r2 k of
                                                                                                                                    Reveal r21 Refl -> case caApply ca rtrX r11 of
                                                                                                                                        Reveal tx1 Refl -> case caApply ca tx1 r21 of
                                                                                                                                            Reveal resX Refl -> case apply2 ca rtr r1 r2 of
                                                                                                                                                Reveal cr Refl -> case caApply ca cr k of
                                                                                                                                                    Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                                                        Reveal cr2 Refl -> case caApply ca cr2 k of
                                                                                                                                                            Reveal cr21 Refl -> case caApply ca cr2 ki of
                                                                                                                                                                Reveal cr22 Refl -> case apply2 ca b1 r1 r2 of
                                                                                                                                                                    Reveal b1v Refl -> case apply2 ca b2 r1 r2 of
                                                                                                                                                                        Reveal b2v Refl ->
                                                                                                                                                                            let eF1 = caTrans ca (lBf1 r1 r2) (useP1Of k ca b1v r1 (lFst b1v) (lb1 r1 r2))
                                                                                                                                                                                eF2 = caTrans ca (lBf2 r1 r2) (useP1Of k ca b2v r2 (lFst b2v) (lb2 r1 r2))
                                                                                                                                                                                eS1 = caTrans ca (lBs1 r1 r2) (useP2Of k s ca b1v r1 (lSnd b1v) (lb1 r1 r2))
                                                                                                                                                                                eX = useS2 ca bf2 r1 r2 tx1 (lTxC r1 r2) (useB2 ca rtrX (lTxA r1 r2) eF1) eF2
                                                                                                                                                                                eW = caTrans ca (lTr2 r1 r2) eS1
                                                                                                                                                                             in MkRTEqObjEq
                                                                                                                                                                                    (satX cr1 resX (caTrans ca (lTr1 r1 r2) eX) (htrX r11 r21 ex1 ex2))
                                                                                                                                                                                    (satF cr21 r121 (p1Eq k ca cr2 r12 eW) rf1)
                                                                                                                                                                                    (satG cr22 r122 (p2Eq k s ca cr2 r12 eW) rg1)
                                                                                                            )

-- | Equalizer inclusion morphism @incl : Eq(F, G) -> X@.
rtEqInclMor ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> a -> Type)
        (relF :: x -> y -> a -> Type)
        (relG :: x -> y -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTMor a app eqv x eqX y eqY relF ->
    RTMor a app eqv x eqX y eqY relG ->
    RTMor a app eqv x (RTEqObjEq a app k s x y eqX relF relG) x eqX (RTEqObjEq a app k s x y eqX relF relG)
rtEqInclMor
    k
    s
    ca
    morF@(MkRTMor setX@(MkRTSet satX rsymX hsymX rtrX htrX) _ satF _ _ rSRF hSRF rRelF hRelF _ _ _ _)
    morG@(MkRTMor _ _ satG _ _ _ _ rRelG hRelG _ _ _ _) =
        case mkPairOps k s ca of
            po@(MkPairOps ic lawI pFst lFst pSnd lSnd _ _ _) ->
                case rtEqObj k s ca morF morG of
                    eqObj@(MkRTSet satEq _ _ _ _) -> case rtExL s ca eqObj of
                        MkRTExL exLEq hExLEq -> case rtExR k s ca setX of
                            MkRTExR exRX hExRX -> case mkCompC k s ca exRX pFst of
                                MkCompC rStrictR lStrictR ->
                                    -- rRel rf rx ry = pair (trans (sym (P1 rx)) (trans (P1 rf) ry)) (pair (rRelF (P1 (P2 rf)) (P1 rx) (rSRF (P1 (P2 rf)))) (rRelG (P2 (P2 rf)) (P1 rx) (rSRF (P1 (P2 rf)))))
                                    case mkArg31C k s ca of
                                        MkArg31C a1 l1 -> case mkArg32C k ca of
                                            MkArg32C a2 l2 -> case mkArg33C k s ca of
                                                MkArg33C a3 l3 -> case mkB3C k s ca pFst a1 of
                                                    MkB3C pf1 lPf1 -> case mkB3C k s ca pSnd a1 of
                                                        MkB3C ps1 lPs1 -> case mkB3C k s ca pFst ps1 of
                                                            MkB3C pf21 lPf21 -> case mkB3C k s ca pSnd ps1 of
                                                                MkB3C ps22 lPs22 -> case mkB3C k s ca pFst a2 of
                                                                    MkB3C pf2 lPf2 -> case mkB3C k s ca rsymX pf2 of
                                                                        MkB3C sx2 lSx2 -> case mkB3C k s ca rtrX sx2 of
                                                                            MkB3C trA lTrA -> case mkB3C k s ca rtrX pf1 of
                                                                                MkB3C trB lTrB -> case mkS3C k s ca trB a3 of
                                                                                    MkS3C trC lTrC -> case mkS3C k s ca trA trC of
                                                                                        MkS3C leftC lLeftC -> case mkB3C k s ca rSRF pf21 of
                                                                                            MkB3C eyC lEyC -> case mkB3C k s ca rRelF pf21 of
                                                                                                MkB3C rfA lRfA -> case mkS3C k s ca rfA pf2 of
                                                                                                    MkS3C rfB lRfB -> case mkS3C k s ca rfB eyC of
                                                                                                        MkS3C rfNew lRfNew -> case mkB3C k s ca rRelG ps22 of
                                                                                                            MkB3C rgA lRgA -> case mkS3C k s ca rgA pf2 of
                                                                                                                MkS3C rgB lRgB -> case mkS3C k s ca rgB eyC of
                                                                                                                    MkS3C rgNew lRgNew -> case mkFork3C k s ca po rfNew rgNew of
                                                                                                                        MkFork3C rightC lR1 lR2 -> case mkFork3C k s ca po leftC rightC of
                                                                                                                            MkFork3C rRel lRel1 lRel2 ->
                                                                                                                                case mkArg21C k ca of
                                                                                                                                    MkArg21C b1 lb1 -> case mkArg22C k s ca of
                                                                                                                                        MkArg22C b2 lb2 -> case mkB2C k s ca pFst b1 of
                                                                                                                                            MkB2C bf1 lBf1 -> case mkB2C k s ca pFst b2 of
                                                                                                                                                MkB2C bf2 lBf2 -> case mkB2C k s ca rsymX bf1 of
                                                                                                                                                    MkB2C s1 lS1 -> case mkB2C k s ca rtrX s1 of
                                                                                                                                                        MkB2C t1 lT1 -> case mkS2C k s ca t1 bf2 of
                                                                                                                                                            MkS2C rSv lSv ->
                                                                                                                                                                MkRTMor
                                                                                                                                                                    eqObj
                                                                                                                                                                    setX
                                                                                                                                                                    satEq
                                                                                                                                                                    exLEq
                                                                                                                                                                    hExLEq
                                                                                                                                                                    rStrictR
                                                                                                                                                                    ( \r (MkRTEqObjEq ex _ _) -> case caApply ca r k of
                                                                                                                                                                        Reveal r1 Refl -> case caApply ca exRX r1 of
                                                                                                                                                                            Reveal res Refl -> case caApply ca rStrictR r of
                                                                                                                                                                                Reveal cr Refl -> satX cr res (useComp ca exRX (lStrictR r) (lFst r)) (hExRX r1 ex)
                                                                                                                                                                    )
                                                                                                                                                                    rRel
                                                                                                                                                                    ( \rf rx ry (MkRTEqObjEq ex0 f0 g0) (MkRTEqObjEq ex12 _ _) exW ->
                                                                                                                                                                        case kiComb k s ca of
                                                                                                                                                                            Reveal ki Refl -> case caApply ca rf k of
                                                                                                                                                                                Reveal rf1 Refl -> case caApply ca rf ki of
                                                                                                                                                                                    Reveal rf2 Refl -> case caApply ca rf2 k of
                                                                                                                                                                                        Reveal rf21 Refl -> case caApply ca rf2 ki of
                                                                                                                                                                                            Reveal rf22 Refl -> case caApply ca rx k of
                                                                                                                                                                                                Reveal rx1 Refl -> case caApply ca rsymX rx1 of
                                                                                                                                                                                                    Reveal srx1 Refl -> case caApply ca rtrX srx1 of
                                                                                                                                                                                                        Reveal trs Refl -> case caApply ca rtrX rf1 of
                                                                                                                                                                                                            Reveal trf Refl -> case caApply ca trf ry of
                                                                                                                                                                                                                Reveal t0w Refl -> case caApply ca trs t0w of
                                                                                                                                                                                                                    Reveal resX Refl -> case caApply ca rSRF rf21 of
                                                                                                                                                                                                                        Reveal eyv Refl -> case caApply ca rRelF rf21 of
                                                                                                                                                                                                                            Reveal rfA1 Refl -> case caApply ca rfA1 rx1 of
                                                                                                                                                                                                                                Reveal rfB1 Refl -> case caApply ca rfB1 eyv of
                                                                                                                                                                                                                                    Reveal resF Refl -> case caApply ca rRelG rf22 of
                                                                                                                                                                                                                                        Reveal rgA1 Refl -> case caApply ca rgA1 rx1 of
                                                                                                                                                                                                                                            Reveal rgB1 Refl -> case caApply ca rgB1 eyv of
                                                                                                                                                                                                                                                Reveal resG Refl -> case apply2 ca rRel rf rx of
                                                                                                                                                                                                                                                    Reveal r12 Refl -> case caApply ca r12 ry of
                                                                                                                                                                                                                                                        Reveal cr Refl -> case caApply ca cr k of
                                                                                                                                                                                                                                                            Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                                                                                                                                                                Reveal cr2 Refl -> case caApply ca cr2 k of
                                                                                                                                                                                                                                                                    Reveal cr21 Refl -> case caApply ca cr2 ki of
                                                                                                                                                                                                                                                                        Reveal cr22 Refl -> case apply2 ca a1 rf rx of
                                                                                                                                                                                                                                                                            Reveal a12 Refl -> case caApply ca a12 ry of
                                                                                                                                                                                                                                                                                Reveal a1v Refl -> case apply2 ca a2 rf rx of
                                                                                                                                                                                                                                                                                    Reveal a22 Refl -> case caApply ca a22 ry of
                                                                                                                                                                                                                                                                                        Reveal a2v Refl -> case apply2 ca ps1 rf rx of
                                                                                                                                                                                                                                                                                            Reveal ps12 Refl -> case caApply ca ps12 ry of
                                                                                                                                                                                                                                                                                                Reveal ps1v Refl -> case apply2 ca rightC rf rx of
                                                                                                                                                                                                                                                                                                    Reveal rc12 Refl -> case caApply ca rc12 ry of
                                                                                                                                                                                                                                                                                                        Reveal rcv Refl ->
                                                                                                                                                                                                                                                                                                            let ePf1 = caTrans ca (lPf1 rf rx ry) (useP1Of k ca a1v rf (lFst a1v) (l1 rf rx ry))
                                                                                                                                                                                                                                                                                                                ePs1 = caTrans ca (lPs1 rf rx ry) (useP2Of k s ca a1v rf (lSnd a1v) (l1 rf rx ry))
                                                                                                                                                                                                                                                                                                                ePf21 = caTrans ca (lPf21 rf rx ry) (useP1Of k ca ps1v rf2 (lFst ps1v) ePs1)
                                                                                                                                                                                                                                                                                                                ePs22 = caTrans ca (lPs22 rf rx ry) (useP2Of k s ca ps1v rf2 (lSnd ps1v) ePs1)
                                                                                                                                                                                                                                                                                                                ePf2 = caTrans ca (lPf2 rf rx ry) (useP1Of k ca a2v rx (lFst a2v) (l2 rf rx ry))
                                                                                                                                                                                                                                                                                                                eSx = useB3 ca rsymX (lSx2 rf rx ry) ePf2
                                                                                                                                                                                                                                                                                                                eTrA = useB3 ca rtrX (lTrA rf rx ry) eSx
                                                                                                                                                                                                                                                                                                                eTrB = useB3 ca rtrX (lTrB rf rx ry) ePf1
                                                                                                                                                                                                                                                                                                                eTrC = useS3 ca a3 rf rx ry trf (lTrC rf rx ry) eTrB (l3 rf rx ry)
                                                                                                                                                                                                                                                                                                                eL = useS3 ca trC rf rx ry trs (lLeftC rf rx ry) eTrA eTrC
                                                                                                                                                                                                                                                                                                                eEy = useB3 ca rSRF (lEyC rf rx ry) ePf21
                                                                                                                                                                                                                                                                                                                eRF = useS3 ca eyC rf rx ry rfB1 (lRfNew rf rx ry) (useS3 ca pf2 rf rx ry rfA1 (lRfB rf rx ry) (useB3 ca rRelF (lRfA rf rx ry) ePf21) ePf2) eEy
                                                                                                                                                                                                                                                                                                                eRG = useS3 ca eyC rf rx ry rgB1 (lRgNew rf rx ry) (useS3 ca pf2 rf rx ry rgA1 (lRgB rf rx ry) (useB3 ca rRelG (lRgA rf rx ry) ePs22) ePf2) eEy
                                                                                                                                                                                                                                                                                                                eCr2 = lRel2 rf rx ry
                                                                                                                                                                                                                                                                                                                ey = hSRF rf21 f0
                                                                                                                                                                                                                                                                                                             in MkRTEqObjEq
                                                                                                                                                                                                                                                                                                                    (satX cr1 resX (caTrans ca (lRel1 rf rx ry) eL) (htrX srx1 t0w (hsymX rx1 ex12) (htrX rf1 ry ex0 exW)))
                                                                                                                                                                                                                                                                                                                    (satF cr21 resF (caTrans ca (p1Eq k ca cr2 rcv eCr2) (caTrans ca (lR1 rf rx ry) eRF)) (hRelF rf21 rx1 eyv f0 ex12 ey))
                                                                                                                                                                                                                                                                                                                    (satG cr22 resG (caTrans ca (p2Eq k s ca cr2 rcv eCr2) (caTrans ca (lR2 rf rx ry) eRG)) (hRelG rf22 rx1 eyv g0 ex12 ey))
                                                                                                                                                                    )
                                                                                                                                                                    rSv
                                                                                                                                                                    ( \r1 r2 (MkRTEqObjEq ex1 _ _) (MkRTEqObjEq ex2 _ _) ->
                                                                                                                                                                        case caApply ca r1 k of
                                                                                                                                                                            Reveal r11 Refl -> case caApply ca r2 k of
                                                                                                                                                                                Reveal r21 Refl -> case caApply ca rsymX r11 of
                                                                                                                                                                                    Reveal s11 Refl -> case caApply ca rtrX s11 of
                                                                                                                                                                                        Reveal ts1 Refl -> case caApply ca ts1 r21 of
                                                                                                                                                                                            Reveal res Refl -> case apply2 ca rSv r1 r2 of
                                                                                                                                                                                                Reveal cr Refl -> case apply2 ca b1 r1 r2 of
                                                                                                                                                                                                    Reveal b1v Refl -> case apply2 ca b2 r1 r2 of
                                                                                                                                                                                                        Reveal b2v Refl ->
                                                                                                                                                                                                            let e1 = caTrans ca (lBf1 r1 r2) (useP1Of k ca b1v r1 (lFst b1v) (lb1 r1 r2))
                                                                                                                                                                                                                e2 = caTrans ca (lBf2 r1 r2) (useP1Of k ca b2v r2 (lFst b2v) (lb2 r1 r2))
                                                                                                                                                                                                                eS = useB2 ca rsymX (lS1 r1 r2) e1
                                                                                                                                                                                                                eT = useB2 ca rtrX (lT1 r1 r2) eS
                                                                                                                                                                                                                eAll = useS2 ca bf2 r1 r2 ts1 (lSv r1 r2) eT e2
                                                                                                                                                                                                             in satX cr res eAll (htrX s11 r21 (hsymX r11 ex1) ex2)
                                                                                                                                                                    )
                                                                                                                                                                    ic
                                                                                                                                                                    ( \rx eqv0 -> case caApply ca ic rx of
                                                                                                                                                                        Reveal cr Refl -> MkSomeRel (satEq cr rx (lawI rx) eqv0)
                                                                                                                                                                    )

-- | Equalizer fork law: @F . incl = G . incl@.
rtEqForks ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> a -> Type)
        (relF :: x -> y -> a -> Type)
        (relG :: x -> y -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTMor a app eqv x eqX y eqY relF ->
    RTMor a app eqv x eqX y eqY relG ->
    RTMorEq
        a
        app
        x
        y
        (RTComp a app k s x x y (RTEqObjEq a app k s x y eqX relF relG) relF)
        (RTComp a app k s x x y (RTEqObjEq a app k s x y eqX relF relG) relG)
rtEqForks
    k
    s
    ca
    morF@(MkRTMor _ _ _ _ _ rSRF hSRF rRelF hRelF rSvF hSvF _ _)
    morG@(MkRTMor _ _ satG _ _ _ _ rRelG hRelG _ _ _ _) =
        case mkPairOps k s ca of
            po@(MkPairOps _ _ pFst lFst pSnd lSnd _ _ _) ->
                let incl = rtEqInclMor k s ca morF morG
                    lhs = compRT k s ca incl morF
                    rhs = compRT k s ca incl morG
                 in case rtMorDom incl of
                        MkRTSet eqSat _ _ _ _ -> case mkCompC k s ca pFst pFst of
                            MkCompC p11 lP11 -> case mkCompC k s ca pSnd pFst of
                                MkCompC p12 lP12 -> case mkCompC k s ca pFst p12 of
                                    MkCompC p121 lP121 -> case mkCompC k s ca pSnd p12 of
                                        MkCompC p122 lP122 -> case mkCompC k s ca rSRF p121 of
                                            MkCompC ey0 lEy0 -> case mkCompC k s ca rRelF p121 of
                                                MkCompC rfA lRfA -> case mkS1C s ca rfA p11 of
                                                    MkS1C rfB lRfB -> case mkS1C s ca rfB ey0 of
                                                        MkS1C rf2 lRf2 -> case mkCompC k s ca rSvF rf2 of
                                                            MkCompC svA lSvA -> case mkS1C s ca svA pSnd of
                                                                MkS1C ey12 lEy12 -> case mkCompC k s ca rRelG p122 of
                                                                    MkCompC rgA lRgA -> case mkS1C s ca rgA p11 of
                                                                        MkS1C rgB lRgB -> case mkS1C s ca rgB ey12 of
                                                                            MkS1C rgNew lRgNew -> case mkFork1C k s ca po pFst rgNew of
                                                                                MkFork1C eLR lE1 lE2 ->
                                                                                    rtMorEqFromLeft
                                                                                        k
                                                                                        s
                                                                                        ca
                                                                                        lhs
                                                                                        rhs
                                                                                        eLR
                                                                                        ( \r (MkRTComp eqv0@(MkRTEqObjEq ex f0 g0) rf) ->
                                                                                            case kiComb k s ca of
                                                                                                Reveal ki Refl -> case caApply ca r k of
                                                                                                    Reveal r1 Refl -> case caApply ca r ki of
                                                                                                        Reveal r2 Refl -> case caApply ca r1 k of
                                                                                                            Reveal r11 Refl -> case caApply ca r1 ki of
                                                                                                                Reveal r12 Refl -> case caApply ca r12 k of
                                                                                                                    Reveal r121 Refl -> case caApply ca r12 ki of
                                                                                                                        Reveal r122 Refl -> case caApply ca rSRF r121 of
                                                                                                                            Reveal ry0 Refl -> case caApply ca rRelF r121 of
                                                                                                                                Reveal rfA1 Refl -> case caApply ca rfA1 r11 of
                                                                                                                                    Reveal rfB1 Refl -> case caApply ca rfB1 ry0 of
                                                                                                                                        Reveal rf2v Refl -> case caApply ca rSvF rf2v of
                                                                                                                                            Reveal svA1 Refl -> case caApply ca svA1 r2 of
                                                                                                                                                Reveal ry12 Refl -> case caApply ca rRelG r122 of
                                                                                                                                                    Reveal rgA1 Refl -> case caApply ca rgA1 r11 of
                                                                                                                                                        Reveal rgB1 Refl -> case caApply ca rgB1 ry12 of
                                                                                                                                                            Reveal resG Refl -> case caApply ca eLR r of
                                                                                                                                                                Reveal cr Refl -> case caApply ca cr k of
                                                                                                                                                                    Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                                                                        Reveal cr2 Refl -> case caApply ca p12 r of
                                                                                                                                                                            Reveal p12r Refl ->
                                                                                                                                                                                let e11 = caTrans ca (useComp ca pFst (lP11 r) (lFst r)) (lFst r1)
                                                                                                                                                                                    e12 = caTrans ca (useComp ca pSnd (lP12 r) (lFst r)) (lSnd r1)
                                                                                                                                                                                    e121 = caTrans ca (lP121 r) (useP1Of k ca p12r r12 (lFst p12r) e12)
                                                                                                                                                                                    e122 = caTrans ca (lP122 r) (useP2Of k s ca p12r r12 (lSnd p12r) e12)
                                                                                                                                                                                    eEy0 = useComp ca rSRF (lEy0 r) e121
                                                                                                                                                                                    eRf2 = useS1 ca ey0 r rfB1 (lRf2 r) (useS1 ca p11 r rfA1 (lRfB r) (useComp ca rRelF (lRfA r) e121) e11) eEy0
                                                                                                                                                                                    eEy12 = useS1 ca pSnd r svA1 (lEy12 r) (useComp ca rSvF (lSvA r) eRf2) (lSnd r)
                                                                                                                                                                                    eRG = useS1 ca ey12 r rgB1 (lRgNew r) (useS1 ca p11 r rgA1 (lRgB r) (useComp ca rRelG (lRgA r) e122) e11) eEy12
                                                                                                                                                                                    rf2' = hRelF r121 r11 ry0 f0 ex (hSRF r121 f0)
                                                                                                                                                                                    ey' = hSvF rf2v r2 rf2' rf
                                                                                                                                                                                 in MkRTComp
                                                                                                                                                                                        (eqSat cr1 r1 (caTrans ca (lE1 r) (lFst r)) eqv0)
                                                                                                                                                                                        (satG cr2 resG (caTrans ca (lE2 r) eRG) (hRelG r122 r11 ry12 g0 ex ey'))
                                                                                        )

-- | Universal equalizer factorization @factor H : Z -> Eq(F, G)@ using @relH@ itself.
rtEqFactorMor ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (z :: Type)
        (eqZ :: z -> z -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> a -> Type)
        (relF :: x -> y -> a -> Type)
        (relG :: x -> y -> a -> Type)
        (relH :: z -> x -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTMor a app eqv x eqX y eqY relF ->
    RTMor a app eqv x eqX y eqY relG ->
    RTMor a app eqv z eqZ x eqX relH ->
    RTMorEq a app z y (RTComp a app k s z x y relH relF) (RTComp a app k s z x y relH relG) ->
    RTMor a app eqv z eqZ x (RTEqObjEq a app k s x y eqX relF relG) relH
rtEqFactorMor
    k
    s
    ca
    morF@(MkRTMor (MkRTSet satX _ _ _ _) _ satF _ _ _ _ _ _ _ _ rTotF hTotF)
    morG@(MkRTMor _ _ satG _ _ rSRG hSRG rRelG hRelG _ _ _ _)
    (MkRTMor setZ _ satH rSLH hSLH rSRH hSRH rRelH hRelH rSvH hSvH rTotH hTotH)
    (MkRTMorEq eFG hFG _ _) =
        case mkPairOps k s ca of
            po@(MkPairOps ic lawI pFst lFst pSnd lSnd _ _ _) ->
                let eqObj = rtEqObj k s ca morF morG
                 in -- Given rh : relH z x r, build witness (rf, rg') for x:
                    --   rf = rTotF (rSRH r)
                    --   comp = eFG (pair r rf)  ->  (rh', rg)
                    --   ex' = rSvH (P1 comp) r
                    --   rg' = rRelG (P2 comp) ex' (rSRG (P2 comp))
                    case mkCompC k s ca rTotF rSRH of
                        MkCompC rfC lRfC -> case mkFork1C k s ca po ic rfC of
                            MkFork1C pairHF lHF1 lHF2 -> case mkCompC k s ca eFG pairHF of
                                MkCompC compC lCompC -> case mkCompC k s ca pFst compC of
                                    MkCompC rh'C lRh'C -> case mkCompC k s ca pSnd compC of
                                        MkCompC rgC lRgC -> case mkCompC k s ca rSvH rh'C of
                                            MkCompC svA lSvA -> case mkS1C s ca svA ic of
                                                MkS1C ex'C lEx'C -> case mkCompC k s ca rSRG rgC of
                                                    MkCompC eyC lEyC -> case mkCompC k s ca rRelG rgC of
                                                        MkCompC rgA lRgA -> case mkS1C s ca rgA ex'C of
                                                            MkS1C rgB lRgB -> case mkS1C s ca rgB eyC of
                                                                MkS1C rg'C lRg'C -> case mkFork1C k s ca po rfC rg'C of
                                                                    MkFork1C witC lW1 lW2 -> case mkFork1C k s ca po rSRH witC of
                                                                        MkFork1C rStrictR lSR1 lSR2 ->
                                                                            -- rRel rf rz req = rRelH rf rz (P1 req)
                                                                            case mkArg31C k s ca of
                                                                                MkArg31C a1 l1 -> case mkArg32C k ca of
                                                                                    MkArg32C a2 l2 -> case mkArg33C k s ca of
                                                                                        MkArg33C a3 l3 -> case mkB3C k s ca pFst a3 of
                                                                                            MkB3C pf3 lPf3 -> case mkB3C k s ca rRelH a1 of
                                                                                                MkB3C rhA lRhA -> case mkS3C k s ca rhA a2 of
                                                                                                    MkS3C rhB lRhB -> case mkS3C k s ca rhB pf3 of
                                                                                                        MkS3C rRel lRel ->
                                                                                                            -- rSv r1 r2 = pair (rSvH r1 r2) (witC r1)
                                                                                                            case mkArg21C k ca of
                                                                                                                MkArg21C b1 lb1 -> case mkB2C k s ca witC b1 of
                                                                                                                    MkB2C w1C lW1C -> case mkFork2C k s ca po rSvH w1C of
                                                                                                                        MkFork2C rSv lSv1 lSv2 ->
                                                                                                                            let mkWit ::
                                                                                                                                    forall {u :: z} {v :: x}.
                                                                                                                                    foreach (r :: a) ->
                                                                                                                                    relH u v r ->
                                                                                                                                    RTEqObjEq a app k s x y eqX relF relG v v (app rStrictR r)
                                                                                                                                mkWit r rh =
                                                                                                                                    case kiComb k s ca of
                                                                                                                                        Reveal ki Refl -> case caApply ca rSRH r of
                                                                                                                                            Reveal rx Refl ->
                                                                                                                                                let ex = hSRH r rh
                                                                                                                                                 in case hTotF rx ex of
                                                                                                                                                        MkSomeRel rf -> case caApply ca rTotF rx of
                                                                                                                                                            Reveal rtf Refl -> case caApply ca pairHF r of
                                                                                                                                                                Reveal phf Refl -> case caApply ca phf k of
                                                                                                                                                                    Reveal phf1 Refl -> case caApply ca phf ki of
                                                                                                                                                                        Reveal phf2 Refl ->
                                                                                                                                                                            let rh1 = satH phf1 r (caTrans ca (lHF1 r) (lawI r)) rh
                                                                                                                                                                                rf1 = satF phf2 rtf (caTrans ca (lHF2 r) (lRfC r)) rf
                                                                                                                                                                             in case hFG phf (MkRTComp rh1 rf1) of
                                                                                                                                                                                    MkRTComp rh' rg -> case caApply ca eFG phf of
                                                                                                                                                                                        Reveal ephf Refl -> case caApply ca ephf k of
                                                                                                                                                                                            Reveal r1' Refl -> case caApply ca ephf ki of
                                                                                                                                                                                                Reveal r2' Refl -> case caApply ca rSvH r1' of
                                                                                                                                                                                                    Reveal sv1 Refl -> case caApply ca sv1 r of
                                                                                                                                                                                                        Reveal rex' Refl -> case caApply ca rSRG r2' of
                                                                                                                                                                                                            Reveal rey Refl -> case caApply ca rRelG r2' of
                                                                                                                                                                                                                Reveal rgA1 Refl -> case caApply ca rgA1 rex' of
                                                                                                                                                                                                                    Reveal rgB1 Refl -> case caApply ca rgB1 rey of
                                                                                                                                                                                                                        Reveal resG Refl -> case caApply ca rStrictR r of
                                                                                                                                                                                                                            Reveal cr Refl -> case caApply ca cr k of
                                                                                                                                                                                                                                Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                                                                                                                                    Reveal cr2 Refl -> case caApply ca cr2 k of
                                                                                                                                                                                                                                        Reveal cr21 Refl -> case caApply ca cr2 ki of
                                                                                                                                                                                                                                            Reveal cr22 Refl -> case caApply ca witC r of
                                                                                                                                                                                                                                                Reveal wr Refl -> case caApply ca compC r of
                                                                                                                                                                                                                                                    Reveal cmpr Refl ->
                                                                                                                                                                                                                                                        let eComp = lCompC r
                                                                                                                                                                                                                                                            eRh' = caTrans ca (lRh'C r) (useP1Of k ca cmpr ephf (lFst cmpr) eComp)
                                                                                                                                                                                                                                                            eRg = caTrans ca (lRgC r) (useP2Of k s ca cmpr ephf (lSnd cmpr) eComp)
                                                                                                                                                                                                                                                            eEx' = useS1 ca ic r sv1 (lEx'C r) (useComp ca rSvH (lSvA r) eRh') (lawI r)
                                                                                                                                                                                                                                                            eEy = useComp ca rSRG (lEyC r) eRg
                                                                                                                                                                                                                                                            eRg' = useS1 ca eyC r rgB1 (lRg'C r) (useS1 ca ex'C r rgA1 (lRgB r) (useComp ca rRelG (lRgA r) eRg) eEx') eEy
                                                                                                                                                                                                                                                            eCr2 = lSR2 r
                                                                                                                                                                                                                                                            ex' = hSvH r1' r rh' rh
                                                                                                                                                                                                                                                            ey = hSRG r2' rg
                                                                                                                                                                                                                                                         in MkRTEqObjEq
                                                                                                                                                                                                                                                                (satX cr1 rx (lSR1 r) ex)
                                                                                                                                                                                                                                                                (satF cr21 rtf (caTrans ca (p1Eq k ca cr2 wr eCr2) (caTrans ca (lW1 r) (lRfC r))) rf)
                                                                                                                                                                                                                                                                (satG cr22 resG (caTrans ca (p2Eq k s ca cr2 wr eCr2) (caTrans ca (lW2 r) eRg')) (hRelG r2' rex' rey rg ex' ey))
                                                                                                                             in MkRTMor
                                                                                                                                    setZ
                                                                                                                                    eqObj
                                                                                                                                    satH
                                                                                                                                    rSLH
                                                                                                                                    hSLH
                                                                                                                                    rStrictR
                                                                                                                                    mkWit
                                                                                                                                    rRel
                                                                                                                                    ( \rf rz req rh ez (MkRTEqObjEq ex _ _) ->
                                                                                                                                        case caApply ca req k of
                                                                                                                                            Reveal req1 Refl -> case caApply ca rRelH rf of
                                                                                                                                                Reveal rh1 Refl -> case caApply ca rh1 rz of
                                                                                                                                                    Reveal rhz Refl -> case caApply ca rhz req1 of
                                                                                                                                                        Reveal res Refl -> case apply2 ca rRel rf rz of
                                                                                                                                                            Reveal r12 Refl -> case caApply ca r12 req of
                                                                                                                                                                Reveal cr Refl -> case apply2 ca a3 rf rz of
                                                                                                                                                                    Reveal a32 Refl -> case caApply ca a32 req of
                                                                                                                                                                        Reveal a3v Refl ->
                                                                                                                                                                            let ePf3 = caTrans ca (lPf3 rf rz req) (useP1Of k ca a3v req (lFst a3v) (l3 rf rz req))
                                                                                                                                                                                eAll = useS3 ca pf3 rf rz req rhz (lRel rf rz req) (useS3 ca a2 rf rz req rh1 (lRhB rf rz req) (useB3 ca rRelH (lRhA rf rz req) (l1 rf rz req)) (l2 rf rz req)) ePf3
                                                                                                                                                                             in satH cr res eAll (hRelH rf rz req1 rh ez ex)
                                                                                                                                    )
                                                                                                                                    rSv
                                                                                                                                    ( \r1 r2 rh1 rh2 -> case mkWit r1 rh1 of
                                                                                                                                        MkRTEqObjEq _ rf1 rg1 -> case kiComb k s ca of
                                                                                                                                            Reveal ki Refl -> case apply2 ca rSvH r1 r2 of
                                                                                                                                                Reveal ex12 Refl -> case caApply ca rStrictR r1 of
                                                                                                                                                    Reveal sr1 Refl -> case caApply ca sr1 ki of
                                                                                                                                                        Reveal sr12 Refl -> case caApply ca sr12 k of
                                                                                                                                                            Reveal sr121 Refl -> case caApply ca sr12 ki of
                                                                                                                                                                Reveal sr122 Refl -> case caApply ca witC r1 of
                                                                                                                                                                    Reveal _ Refl -> case apply2 ca rSv r1 r2 of
                                                                                                                                                                        Reveal cr Refl -> case caApply ca cr k of
                                                                                                                                                                            Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                                                                                Reveal cr2 Refl -> case caApply ca cr2 k of
                                                                                                                                                                                    Reveal cr21 Refl -> case caApply ca cr2 ki of
                                                                                                                                                                                        Reveal cr22 Refl ->
                                                                                                                                                                                            let eW = caTrans ca (lSv2 r1 r2) (useB2 ca witC (lW1C r1 r2) (lb1 r1 r2))
                                                                                                                                                                                                eW2 = caTrans ca eW (caSym ca sr12 (lSR2 r1))
                                                                                                                                                                                             in MkRTEqObjEq
                                                                                                                                                                                                    (satX cr1 ex12 (lSv1 r1 r2) (hSvH r1 r2 rh1 rh2))
                                                                                                                                                                                                    (satF cr21 sr121 (p1Eq k ca cr2 sr12 eW2) rf1)
                                                                                                                                                                                                    (satG cr22 sr122 (p2Eq k s ca cr2 sr12 eW2) rg1)
                                                                                                                                    )
                                                                                                                                    rTotH
                                                                                                                                    hTotH

-- | Equalizer beta law: @incl . factor H = H@.
rtEqBeta ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (z :: Type)
        (eqZ :: z -> z -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> a -> Type)
        (relF :: x -> y -> a -> Type)
        (relG :: x -> y -> a -> Type)
        (relH :: z -> x -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTMor a app eqv x eqX y eqY relF ->
    RTMor a app eqv x eqX y eqY relG ->
    RTMor a app eqv z eqZ x eqX relH ->
    RTMorEq a app z y (RTComp a app k s z x y relH relF) (RTComp a app k s z x y relH relG) ->
    RTMorEq a app z x (RTComp a app k s z x x relH (RTEqObjEq a app k s x y eqX relF relG)) relH
rtEqBeta k s ca morF morG morH@(MkRTMor _ _ satH rSLH hSLH _ _ rRelH hRelH _ _ _ _) eqFG =
    case mkPairOps k s ca of
        po@(MkPairOps _ _ pFst lFst pSnd lSnd _ _ _) ->
            let lhs = compRT k s ca (rtEqFactorMor k s ca morF morG morH eqFG) (rtEqInclMor k s ca morF morG)
             in case mkCompC k s ca rSLH pFst of
                    MkCompC slC lSlC -> case mkCompC k s ca pFst pSnd of
                        MkCompC p21 lP21 -> case mkCompC k s ca rRelH pFst of
                            MkCompC r1C lR1C -> case mkS1C s ca r1C slC of
                                MkS1C r2C lR2C -> case mkS1C s ca r2C p21 of
                                    MkS1C eLR lELR ->
                                        rtMorEqFromLeft
                                            k
                                            s
                                            ca
                                            lhs
                                            morH
                                            eLR
                                            ( \r (MkRTComp rh (MkRTEqObjEq ex _ _)) ->
                                                case kiComb k s ca of
                                                    Reveal ki Refl -> case caApply ca r k of
                                                        Reveal r1 Refl -> case caApply ca r ki of
                                                            Reveal r2 Refl -> case caApply ca r2 k of
                                                                Reveal r21 Refl -> case caApply ca rSLH r1 of
                                                                    Reveal rz Refl -> case caApply ca rRelH r1 of
                                                                        Reveal rh1 Refl -> case caApply ca rh1 rz of
                                                                            Reveal rhz Refl -> case caApply ca rhz r21 of
                                                                                Reveal res Refl -> case caApply ca eLR r of
                                                                                    Reveal cr Refl ->
                                                                                        let eSl = useComp ca rSLH (lSlC r) (lFst r)
                                                                                            e21 = caTrans ca (useComp ca pFst (lP21 r) (lSnd r)) (lFst r2)
                                                                                            eR1 = useComp ca rRelH (lR1C r) (lFst r)
                                                                                            eR2 = useS1 ca slC r rh1 (lR2C r) eR1 eSl
                                                                                            eAll = useS1 ca p21 r rhz (lELR r) eR2 e21
                                                                                         in case po of
                                                                                                _ -> satH cr res eAll (hRelH r1 rz r21 rh (hSLH r1 rh) ex)
                                            )

-- | Equalizer uniqueness: if @incl . K = H@, then @K = factor H@.
rtEqUnique ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (z :: Type)
        (eqZ :: z -> z -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> a -> Type)
        (relF :: x -> y -> a -> Type)
        (relG :: x -> y -> a -> Type)
        (relH :: z -> x -> a -> Type)
        (relK :: z -> x -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTMor a app eqv x eqX y eqY relF ->
    RTMor a app eqv x eqX y eqY relG ->
    RTMor a app eqv z eqZ x eqX relH ->
    RTMorEq a app z y (RTComp a app k s z x y relH relF) (RTComp a app k s z x y relH relG) ->
    RTMor a app eqv z eqZ x (RTEqObjEq a app k s x y eqX relF relG) relK ->
    RTMorEq a app z x (RTComp a app k s z x x relK (RTEqObjEq a app k s x y eqX relF relG)) relH ->
    RTMorEq a app z x relK relH
rtEqUnique
    k
    s
    ca
    morF
    morG
    morH@(MkRTMor _ _ satH _ _ _ _ _ _ _ _ _ _)
    eqFG
    morK@(MkRTMor _ (MkRTSet satEq _ _ _ _) satK _ _ rSRK hSRK _ _ _ _ _ _)
    (MkRTMorEq eKH hKH _ _) =
        case mkPairOps k s ca of
            po@(MkPairOps ic lawI _ _ _ _ _ _ _) ->
                let facM = rtEqFactorMor k s ca morF morG morH eqFG
                 in case mkFork1C k s ca po ic rSRK of
                        MkFork1C pairK lK1 lK2 -> case mkCompC k s ca eKH pairK of
                            MkCompC eLR lELR ->
                                rtMorEqFromLeft
                                    k
                                    s
                                    ca
                                    morK
                                    facM
                                    eLR
                                    ( \r rk -> case kiComb k s ca of
                                        Reveal ki Refl -> case caApply ca rSRK r of
                                            Reveal eqr Refl -> case caApply ca pairK r of
                                                Reveal pk Refl -> case caApply ca pk k of
                                                    Reveal pk1 Refl -> case caApply ca pk ki of
                                                        Reveal pk2 Refl -> case caApply ca eKH pk of
                                                            Reveal res Refl -> case caApply ca eLR r of
                                                                Reveal cr Refl ->
                                                                    let rk' = satK pk1 r (caTrans ca (lK1 r) (lawI r)) rk
                                                                        eq' = satEq pk2 eqr (lK2 r) (hSRK r rk)
                                                                     in satH cr res (lELR r) (hKH pk (MkRTComp rk' eq'))
                                    )

-- ---------------------------------------------------------------------------
-- 7. Finite limits: pullbacks
-- ---------------------------------------------------------------------------

-- | Pullback partial equivalence relation for @F : X -> Z@ and @G : Y -> Z@.
type RTPbEq ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    a ->
    a ->
    forall (x :: Type) ->
    forall (y :: Type) ->
    forall (z :: Type) ->
    (x -> x -> a -> Type) ->
    (y -> y -> a -> Type) ->
    (x -> z -> a -> Type) ->
    (y -> z -> a -> Type) ->
    RTPair x y ->
    RTPair x y ->
    a ->
    Type
data RTPbEq a app k s x y z eqX eqY relF relG p1 p2 r where
    MkRTPbEq ::
        forall
            (a :: Type)
            {m :: Matchability}
            (app :: a %m -> a %m -> a)
            (k :: a)
            (s :: a)
            (x :: Type)
            (y :: Type)
            (z :: Type)
            (eqX :: x -> x -> a -> Type)
            (eqY :: y -> y -> a -> Type)
            (relF :: x -> z -> a -> Type)
            (relG :: y -> z -> a -> Type)
            {x1 :: x}
            {x2 :: x}
            {y1 :: y}
            {y2 :: y}
            {u :: z}
            {r :: a}.
        eqX x1 x2 (P1 app k (P1 app k r)) ->
        eqY y1 y2 (P2 app k s (P1 app k r)) ->
        relF x1 u (P1 app k (P2 app k s r)) ->
        relG y1 u (P2 app k s (P2 app k s r)) ->
        RTPbEq a app k s x y z eqX eqY relF relG (MkRTPair x1 y1) (MkRTPair x2 y2) r

-- | First pullback projection relation @p1 : Pb(F, G) -> X@.
type RTPbP1Rel ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    a ->
    a ->
    forall (x :: Type) ->
    forall (y :: Type) ->
    forall (z :: Type) ->
    (x -> x -> a -> Type) ->
    (y -> y -> a -> Type) ->
    (x -> z -> a -> Type) ->
    (y -> z -> a -> Type) ->
    RTPair x y ->
    x ->
    a ->
    Type
data RTPbP1Rel a app k s x y z eqX eqY relF relG p v r where
    MkRTPbP1Rel ::
        forall
            (a :: Type)
            {m :: Matchability}
            (app :: a %m -> a %m -> a)
            (k :: a)
            (s :: a)
            (x :: Type)
            (y :: Type)
            (z :: Type)
            (eqX :: x -> x -> a -> Type)
            (eqY :: y -> y -> a -> Type)
            (relF :: x -> z -> a -> Type)
            (relG :: y -> z -> a -> Type)
            {x1 :: x}
            {y1 :: y}
            {v :: x}
            {u :: z}
            {r :: a}.
        eqX x1 v (P1 app k (P1 app k r)) ->
        eqY y1 y1 (P2 app k s (P1 app k r)) ->
        relF x1 u (P1 app k (P2 app k s r)) ->
        relG y1 u (P2 app k s (P2 app k s r)) ->
        RTPbP1Rel a app k s x y z eqX eqY relF relG (MkRTPair x1 y1) v r

-- | Second pullback projection relation @p2 : Pb(F, G) -> Y@.
type RTPbP2Rel ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    a ->
    a ->
    forall (x :: Type) ->
    forall (y :: Type) ->
    forall (z :: Type) ->
    (x -> x -> a -> Type) ->
    (y -> y -> a -> Type) ->
    (x -> z -> a -> Type) ->
    (y -> z -> a -> Type) ->
    RTPair x y ->
    y ->
    a ->
    Type
data RTPbP2Rel a app k s x y z eqX eqY relF relG p w r where
    MkRTPbP2Rel ::
        forall
            (a :: Type)
            {m :: Matchability}
            (app :: a %m -> a %m -> a)
            (k :: a)
            (s :: a)
            (x :: Type)
            (y :: Type)
            (z :: Type)
            (eqX :: x -> x -> a -> Type)
            (eqY :: y -> y -> a -> Type)
            (relF :: x -> z -> a -> Type)
            (relG :: y -> z -> a -> Type)
            {x1 :: x}
            {y1 :: y}
            {w :: y}
            {u :: z}
            {r :: a}.
        eqX x1 x1 (P1 app k (P1 app k r)) ->
        eqY y1 w (P2 app k s (P1 app k r)) ->
        relF x1 u (P1 app k (P2 app k s r)) ->
        relG y1 u (P2 app k s (P2 app k s r)) ->
        RTPbP2Rel a app k s x y z eqX eqY relF relG (MkRTPair x1 y1) w r

-- | Pullback object @Pb(F, G)@ in @RT(A)@.
rtPbObj ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> a -> Type)
        (z :: Type)
        (eqZ :: z -> z -> a -> Type)
        (relF :: x -> z -> a -> Type)
        (relG :: y -> z -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTMor a app eqv x eqX z eqZ relF ->
    RTMor a app eqv y eqY z eqZ relG ->
    RTSet a app eqv (RTPair x y) (RTPbEq a app k s x y z eqX eqY relF relG)
rtPbObj
    k
    s
    ca
    (MkRTMor (MkRTSet satX rsymX hsymX rtrX htrX) _ satF _ _ rSRF hSRF rRelF hRelF _ _ _ _)
    (MkRTMor (MkRTSet satY rsymY hsymY rtrY htrY) _ satG _ _ _ _ rRelG hRelG _ _ _ _) =
        case mkPairOps k s ca of
            po@(MkPairOps _ _ pFst lFst pSnd lSnd _ _ _) ->
                case mkCompC k s ca pFst pFst of
                    MkCompC p11 lP11 -> case mkCompC k s ca pSnd pFst of
                        MkCompC p12 lP12 -> case mkCompC k s ca pFst pSnd of
                            MkCompC p21 lP21 -> case mkCompC k s ca pSnd pSnd of
                                MkCompC p22 lP22 -> case mkCompC k s ca rsymX p11 of
                                    MkCompC sx lSx -> case mkCompC k s ca rsymY p12 of
                                        MkCompC sy lSy -> case mkFork1C k s ca po sx sy of
                                            MkFork1C symXY lSymXY1 lSymXY2 -> case mkCompC k s ca rSRF p21 of
                                                MkCompC ezC lEzC -> case mkCompC k s ca rRelF p21 of
                                                    MkCompC rfA lRfA -> case mkS1C s ca rfA p11 of
                                                        MkS1C rfB lRfB -> case mkS1C s ca rfB ezC of
                                                            MkS1C rfNew lRfNew -> case mkCompC k s ca rRelG p22 of
                                                                MkCompC rgA lRgA -> case mkS1C s ca rgA p12 of
                                                                    MkS1C rgB lRgB -> case mkS1C s ca rgB ezC of
                                                                        MkS1C rgNew lRgNew -> case mkFork1C k s ca po rfNew rgNew of
                                                                            MkFork1C witNew lW1 lW2 -> case mkFork1C k s ca po symXY witNew of
                                                                                MkFork1C rsym lSym1 lSym2 ->
                                                                                    case mkArg21C k ca of
                                                                                        MkArg21C b1 lb1 -> case mkArg22C k s ca of
                                                                                            MkArg22C b2 lb2 -> case mkB2C k s ca p11 b1 of
                                                                                                MkB2C b11 lB11 -> case mkB2C k s ca p11 b2 of
                                                                                                    MkB2C b21 lB21 -> case mkB2C k s ca p12 b1 of
                                                                                                        MkB2C b12 lB12 -> case mkB2C k s ca p12 b2 of
                                                                                                            MkB2C b22 lB22 -> case mkB2C k s ca pSnd b1 of
                                                                                                                MkB2C bs1 lBs1 -> case mkB2C k s ca rtrX b11 of
                                                                                                                    MkB2C txA lTxA -> case mkS2C k s ca txA b21 of
                                                                                                                        MkS2C txC lTxC -> case mkB2C k s ca rtrY b12 of
                                                                                                                            MkB2C tyA lTyA -> case mkS2C k s ca tyA b22 of
                                                                                                                                MkS2C tyC lTyC -> case mkFork2C k s ca po txC tyC of
                                                                                                                                    MkFork2C trXY lTrXY1 lTrXY2 -> case mkFork2C k s ca po trXY bs1 of
                                                                                                                                        MkFork2C rtr lTr1 lTr2 ->
                                                                                                                                            MkRTSet
                                                                                                                                                ( \r1 r2 e12 (MkRTPbEq ex ey rf rg) -> case kiComb k s ca of
                                                                                                                                                    Reveal ki Refl -> case caApply ca r1 k of
                                                                                                                                                        Reveal r11 Refl -> case caApply ca r2 k of
                                                                                                                                                            Reveal r21 Refl -> case caApply ca r1 ki of
                                                                                                                                                                Reveal r12 Refl -> case caApply ca r2 ki of
                                                                                                                                                                    Reveal r22 Refl -> case caApply ca r11 k of
                                                                                                                                                                        Reveal r111 Refl -> case caApply ca r21 k of
                                                                                                                                                                            Reveal r211 Refl -> case caApply ca r11 ki of
                                                                                                                                                                                Reveal r112 Refl -> case caApply ca r21 ki of
                                                                                                                                                                                    Reveal r212 Refl -> case caApply ca r12 k of
                                                                                                                                                                                        Reveal r121 Refl -> case caApply ca r22 k of
                                                                                                                                                                                            Reveal r221 Refl -> case caApply ca r12 ki of
                                                                                                                                                                                                Reveal r122 Refl -> case caApply ca r22 ki of
                                                                                                                                                                                                    Reveal r222 Refl ->
                                                                                                                                                                                                        let e1 = p1Eq k ca r1 r2 e12
                                                                                                                                                                                                            e2 = p2Eq k s ca r1 r2 e12
                                                                                                                                                                                                         in MkRTPbEq
                                                                                                                                                                                                                (satX r111 r211 (p1Eq k ca r11 r21 e1) ex)
                                                                                                                                                                                                                (satY r112 r212 (p2Eq k s ca r11 r21 e1) ey)
                                                                                                                                                                                                                (satF r121 r221 (p1Eq k ca r12 r22 e2) rf)
                                                                                                                                                                                                                (satG r122 r222 (p2Eq k s ca r12 r22 e2) rg)
                                                                                                                                                )
                                                                                                                                                rsym
                                                                                                                                                ( \r (MkRTPbEq ex ey rf rg) -> case kiComb k s ca of
                                                                                                                                                    Reveal ki Refl -> case caApply ca r k of
                                                                                                                                                        Reveal r1 Refl -> case caApply ca r ki of
                                                                                                                                                            Reveal r2 Refl -> case caApply ca r1 k of
                                                                                                                                                                Reveal r11 Refl -> case caApply ca r1 ki of
                                                                                                                                                                    Reveal r12 Refl -> case caApply ca r2 k of
                                                                                                                                                                        Reveal r21 Refl -> case caApply ca r2 ki of
                                                                                                                                                                            Reveal r22 Refl -> case caApply ca rsymX r11 of
                                                                                                                                                                                Reveal sx1 Refl -> case caApply ca rsymY r12 of
                                                                                                                                                                                    Reveal sy1 Refl -> case caApply ca rSRF r21 of
                                                                                                                                                                                        Reveal rz Refl -> case caApply ca rRelF r21 of
                                                                                                                                                                                            Reveal rfA1 Refl -> case caApply ca rfA1 r11 of
                                                                                                                                                                                                Reveal rfB1 Refl -> case caApply ca rfB1 rz of
                                                                                                                                                                                                    Reveal resF Refl -> case caApply ca rRelG r22 of
                                                                                                                                                                                                        Reveal rgA1 Refl -> case caApply ca rgA1 r12 of
                                                                                                                                                                                                            Reveal rgB1 Refl -> case caApply ca rgB1 rz of
                                                                                                                                                                                                                Reveal resG Refl -> case caApply ca rsym r of
                                                                                                                                                                                                                    Reveal cr Refl -> case caApply ca cr k of
                                                                                                                                                                                                                        Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                                                                                                                            Reveal cr2 Refl -> case caApply ca cr1 k of
                                                                                                                                                                                                                                Reveal cr11 Refl -> case caApply ca cr1 ki of
                                                                                                                                                                                                                                    Reveal cr12 Refl -> case caApply ca cr2 k of
                                                                                                                                                                                                                                        Reveal cr21 Refl -> case caApply ca cr2 ki of
                                                                                                                                                                                                                                            Reveal cr22 Refl -> case caApply ca symXY r of
                                                                                                                                                                                                                                                Reveal sxyr Refl -> case caApply ca witNew r of
                                                                                                                                                                                                                                                    Reveal wnr Refl ->
                                                                                                                                                                                                                                                        let e11 = caTrans ca (useComp ca pFst (lP11 r) (lFst r)) (lFst r1)
                                                                                                                                                                                                                                                            e12 = caTrans ca (useComp ca pSnd (lP12 r) (lFst r)) (lSnd r1)
                                                                                                                                                                                                                                                            e21 = caTrans ca (useComp ca pFst (lP21 r) (lSnd r)) (lFst r2)
                                                                                                                                                                                                                                                            e22 = caTrans ca (useComp ca pSnd (lP22 r) (lSnd r)) (lSnd r2)
                                                                                                                                                                                                                                                            eCr1 = lSym1 r
                                                                                                                                                                                                                                                            eCr2 = lSym2 r
                                                                                                                                                                                                                                                            eEz = useComp ca rSRF (lEzC r) e21
                                                                                                                                                                                                                                                            eRF = useS1 ca ezC r rfB1 (lRfNew r) (useS1 ca p11 r rfA1 (lRfB r) (useComp ca rRelF (lRfA r) e21) e11) eEz
                                                                                                                                                                                                                                                            eRG = useS1 ca ezC r rgB1 (lRgNew r) (useS1 ca p12 r rgA1 (lRgB r) (useComp ca rRelG (lRgA r) e22) e12) eEz
                                                                                                                                                                                                                                                            ez = hSRF r21 rf
                                                                                                                                                                                                                                                         in MkRTPbEq
                                                                                                                                                                                                                                                                (satX cr11 sx1 (caTrans ca (p1Eq k ca cr1 sxyr eCr1) (caTrans ca (lSymXY1 r) (useComp ca rsymX (lSx r) e11))) (hsymX r11 ex))
                                                                                                                                                                                                                                                                (satY cr12 sy1 (caTrans ca (p2Eq k s ca cr1 sxyr eCr1) (caTrans ca (lSymXY2 r) (useComp ca rsymY (lSy r) e12))) (hsymY r12 ey))
                                                                                                                                                                                                                                                                (satF cr21 resF (caTrans ca (p1Eq k ca cr2 wnr eCr2) (caTrans ca (lW1 r) eRF)) (hRelF r21 r11 rz rf ex ez))
                                                                                                                                                                                                                                                                (satG cr22 resG (caTrans ca (p2Eq k s ca cr2 wnr eCr2) (caTrans ca (lW2 r) eRG)) (hRelG r22 r12 rz rg ey ez))
                                                                                                                                                )
                                                                                                                                                rtr
                                                                                                                                                ( \r1 r2 (MkRTPbEq ex1 ey1 rf1 rg1) (MkRTPbEq ex2 ey2 _ _) -> case kiComb k s ca of
                                                                                                                                                    Reveal ki Refl -> case caApply ca r1 k of
                                                                                                                                                        Reveal r11 Refl -> case caApply ca r1 ki of
                                                                                                                                                            Reveal r12 Refl -> case caApply ca r11 k of
                                                                                                                                                                Reveal r111 Refl -> case caApply ca r11 ki of
                                                                                                                                                                    Reveal r112 Refl -> case caApply ca r12 k of
                                                                                                                                                                        Reveal r121 Refl -> case caApply ca r12 ki of
                                                                                                                                                                            Reveal r122 Refl -> case caApply ca r2 k of
                                                                                                                                                                                Reveal r21 Refl -> case caApply ca r21 k of
                                                                                                                                                                                    Reveal r211 Refl -> case caApply ca r21 ki of
                                                                                                                                                                                        Reveal r212 Refl -> case caApply ca rtrX r111 of
                                                                                                                                                                                            Reveal tx1 Refl -> case caApply ca tx1 r211 of
                                                                                                                                                                                                Reveal resX Refl -> case caApply ca rtrY r112 of
                                                                                                                                                                                                    Reveal ty1 Refl -> case caApply ca ty1 r212 of
                                                                                                                                                                                                        Reveal resY Refl -> case apply2 ca rtr r1 r2 of
                                                                                                                                                                                                            Reveal cr Refl -> case caApply ca cr k of
                                                                                                                                                                                                                Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                                                                                                                    Reveal cr2 Refl -> case caApply ca cr1 k of
                                                                                                                                                                                                                        Reveal cr11 Refl -> case caApply ca cr1 ki of
                                                                                                                                                                                                                            Reveal cr12 Refl -> case caApply ca cr2 k of
                                                                                                                                                                                                                                Reveal cr21 Refl -> case caApply ca cr2 ki of
                                                                                                                                                                                                                                    Reveal cr22 Refl -> case apply2 ca trXY r1 r2 of
                                                                                                                                                                                                                                        Reveal trxyv Refl -> case apply2 ca b1 r1 r2 of
                                                                                                                                                                                                                                            Reveal b1v Refl ->
                                                                                                                                                                                                                                                let e111 = caTrans ca (useB2 ca p11 (lB11 r1 r2) (lb1 r1 r2)) (caTrans ca (useComp ca pFst (lP11 r1) (lFst r1)) (lFst r11))
                                                                                                                                                                                                                                                    e211 = caTrans ca (useB2 ca p11 (lB21 r1 r2) (lb2 r1 r2)) (caTrans ca (useComp ca pFst (lP11 r2) (lFst r2)) (lFst r21))
                                                                                                                                                                                                                                                    e112 = caTrans ca (useB2 ca p12 (lB12 r1 r2) (lb1 r1 r2)) (caTrans ca (useComp ca pSnd (lP12 r1) (lFst r1)) (lSnd r11))
                                                                                                                                                                                                                                                    e212 = caTrans ca (useB2 ca p12 (lB22 r1 r2) (lb2 r1 r2)) (caTrans ca (useComp ca pSnd (lP12 r2) (lFst r2)) (lSnd r21))
                                                                                                                                                                                                                                                    eX = useS2 ca b21 r1 r2 tx1 (lTxC r1 r2) (useB2 ca rtrX (lTxA r1 r2) e111) e211
                                                                                                                                                                                                                                                    eY = useS2 ca b22 r1 r2 ty1 (lTyC r1 r2) (useB2 ca rtrY (lTyA r1 r2) e112) e212
                                                                                                                                                                                                                                                    eCr1 = lTr1 r1 r2
                                                                                                                                                                                                                                                    eCr2 = caTrans ca (lTr2 r1 r2) (caTrans ca (lBs1 r1 r2) (useP2Of k s ca b1v r1 (lSnd b1v) (lb1 r1 r2)))
                                                                                                                                                                                                                                                 in MkRTPbEq
                                                                                                                                                                                                                                                        (satX cr11 resX (caTrans ca (p1Eq k ca cr1 trxyv eCr1) (caTrans ca (lTrXY1 r1 r2) eX)) (htrX r111 r211 ex1 ex2))
                                                                                                                                                                                                                                                        (satY cr12 resY (caTrans ca (p2Eq k s ca cr1 trxyv eCr1) (caTrans ca (lTrXY2 r1 r2) eY)) (htrY r112 r212 ey1 ey2))
                                                                                                                                                                                                                                                        (satF cr21 r121 (p1Eq k ca cr2 r12 eCr2) rf1)
                                                                                                                                                                                                                                                        (satG cr22 r122 (p2Eq k s ca cr2 r12 eCr2) rg1)
                                                                                                                                                )

-- | First pullback projection @p1 : Pb(F, G) -> X@.
rtPbP1Mor ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> a -> Type)
        (z :: Type)
        (eqZ :: z -> z -> a -> Type)
        (relF :: x -> z -> a -> Type)
        (relG :: y -> z -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTMor a app eqv x eqX z eqZ relF ->
    RTMor a app eqv y eqY z eqZ relG ->
    RTMor a app eqv (RTPair x y) (RTPbEq a app k s x y z eqX eqY relF relG) x eqX (RTPbP1Rel a app k s x y z eqX eqY relF relG)
rtPbP1Mor
    k
    s
    ca
    morF@(MkRTMor setX@(MkRTSet satX rsymX hsymX rtrX htrX) _ satF _ _ rSRF hSRF rRelF hRelF _ _ _ _)
    morG@(MkRTMor setY@(MkRTSet satY _ _ _ _) _ satG _ _ _ _ rRelG hRelG _ _ _ _) =
        case mkPairOps k s ca of
            po@(MkPairOps ic lawI pFst lFst pSnd lSnd _ _ _) ->
                let pbObj = rtPbObj k s ca morF morG
                 in case rtExL s ca setX of
                        MkRTExL exLX hExLX -> case rtExR k s ca setX of
                            MkRTExR exRX hExRX -> case rtExR k s ca setY of
                                MkRTExR exRY hExRY -> case mkCompC k s ca pFst pFst of
                                    MkCompC p11 lP11 -> case mkCompC k s ca pSnd pFst of
                                        MkCompC p12 lP12 -> case mkCompC k s ca exLX p11 of
                                            MkCompC sl11 lSl11 -> case mkFork1C k s ca po sl11 p12 of
                                                MkFork1C sl1 lSL11 lSL12 -> case mkFork1C k s ca po sl1 pSnd of
                                                    MkFork1C rStrictL lSL1 lSL2 -> case mkCompC k s ca exRX p11 of
                                                        MkCompC rStrictR lStrictR ->
                                                            -- rRel rf rx ry:
                                                            --   x_eq = trans (sym (p11 rx)) (trans (p11 rf) ry)
                                                            --   y_eq = exRY (p12 rx)
                                                            --   f' = rRelF (p21 rf) (p11 rx) (rSRF (p21 rf))
                                                            --   g' = rRelG (p22 rf) (p12 rx) (rSRF (p21 rf))
                                                            case mkCompC k s ca pFst pSnd of
                                                                MkCompC p21 lP21 -> case mkCompC k s ca pSnd pSnd of
                                                                    MkCompC p22 lP22 -> case mkArg31C k s ca of
                                                                        MkArg31C a1 l1 -> case mkArg32C k ca of
                                                                            MkArg32C a2 l2 -> case mkArg33C k s ca of
                                                                                MkArg33C a3 l3 -> case mkB3C k s ca p11 a1 of
                                                                                    MkB3C pf11 lPf11 -> case mkB3C k s ca p21 a1 of
                                                                                        MkB3C pf21 lPf21 -> case mkB3C k s ca p22 a1 of
                                                                                            MkB3C pf22 lPf22 -> case mkB3C k s ca p11 a2 of
                                                                                                MkB3C px11 lPx11 -> case mkB3C k s ca p12 a2 of
                                                                                                    MkB3C px12 lPx12 -> case mkB3C k s ca rsymX px11 of
                                                                                                        MkB3C sx2 lSx2 -> case mkB3C k s ca rtrX sx2 of
                                                                                                            MkB3C trA lTrA -> case mkB3C k s ca rtrX pf11 of
                                                                                                                MkB3C trB lTrB -> case mkS3C k s ca trB a3 of
                                                                                                                    MkS3C trC lTrC -> case mkS3C k s ca trA trC of
                                                                                                                        MkS3C xNew lXNew -> case mkB3C k s ca exRY px12 of
                                                                                                                            MkB3C yNew lYNew -> case mkFork3C k s ca po xNew yNew of
                                                                                                                                MkFork3C xyNew lXY1 lXY2 -> case mkB3C k s ca rSRF pf21 of
                                                                                                                                    MkB3C ezC lEzC -> case mkB3C k s ca rRelF pf21 of
                                                                                                                                        MkB3C rfA lRfA -> case mkS3C k s ca rfA px11 of
                                                                                                                                            MkS3C rfB lRfB -> case mkS3C k s ca rfB ezC of
                                                                                                                                                MkS3C fNew lFNew -> case mkB3C k s ca rRelG pf22 of
                                                                                                                                                    MkB3C rgA lRgA -> case mkS3C k s ca rgA px12 of
                                                                                                                                                        MkS3C rgB lRgB -> case mkS3C k s ca rgB ezC of
                                                                                                                                                            MkS3C gNew lGNew -> case mkFork3C k s ca po fNew gNew of
                                                                                                                                                                MkFork3C witNew lW1 lW2 -> case mkFork3C k s ca po xyNew witNew of
                                                                                                                                                                    MkFork3C rRel lRel1 lRel2 ->
                                                                                                                                                                        case mkArg21C k ca of
                                                                                                                                                                            MkArg21C b1 lb1 -> case mkArg22C k s ca of
                                                                                                                                                                                MkArg22C b2 lb2 -> case mkB2C k s ca p11 b1 of
                                                                                                                                                                                    MkB2C b11 lB11 -> case mkB2C k s ca p11 b2 of
                                                                                                                                                                                        MkB2C b21 lB21 -> case mkB2C k s ca rsymX b11 of
                                                                                                                                                                                            MkB2C s1 lS1 -> case mkB2C k s ca rtrX s1 of
                                                                                                                                                                                                MkB2C t1 lT1 -> case mkS2C k s ca t1 b21 of
                                                                                                                                                                                                    MkS2C rSv lSv ->
                                                                                                                                                                                                        MkRTMor
                                                                                                                                                                                                            pbObj
                                                                                                                                                                                                            setX
                                                                                                                                                                                                            ( \r1 r2 e12 (MkRTPbP1Rel ex ey rf rg) -> case kiComb k s ca of
                                                                                                                                                                                                                Reveal ki Refl -> case caApply ca r1 k of
                                                                                                                                                                                                                    Reveal r11 Refl -> case caApply ca r2 k of
                                                                                                                                                                                                                        Reveal r21 Refl -> case caApply ca r1 ki of
                                                                                                                                                                                                                            Reveal r12 Refl -> case caApply ca r2 ki of
                                                                                                                                                                                                                                Reveal r22 Refl -> case caApply ca r11 k of
                                                                                                                                                                                                                                    Reveal r111 Refl -> case caApply ca r21 k of
                                                                                                                                                                                                                                        Reveal r211 Refl -> case caApply ca r11 ki of
                                                                                                                                                                                                                                            Reveal r112 Refl -> case caApply ca r21 ki of
                                                                                                                                                                                                                                                Reveal r212 Refl -> case caApply ca r12 k of
                                                                                                                                                                                                                                                    Reveal r121 Refl -> case caApply ca r22 k of
                                                                                                                                                                                                                                                        Reveal r221 Refl -> case caApply ca r12 ki of
                                                                                                                                                                                                                                                            Reveal r122 Refl -> case caApply ca r22 ki of
                                                                                                                                                                                                                                                                Reveal r222 Refl ->
                                                                                                                                                                                                                                                                    let e1 = p1Eq k ca r1 r2 e12
                                                                                                                                                                                                                                                                        e2 = p2Eq k s ca r1 r2 e12
                                                                                                                                                                                                                                                                     in MkRTPbP1Rel
                                                                                                                                                                                                                                                                            (satX r111 r211 (p1Eq k ca r11 r21 e1) ex)
                                                                                                                                                                                                                                                                            (satY r112 r212 (p2Eq k s ca r11 r21 e1) ey)
                                                                                                                                                                                                                                                                            (satF r121 r221 (p1Eq k ca r12 r22 e2) rf)
                                                                                                                                                                                                                                                                            (satG r122 r222 (p2Eq k s ca r12 r22 e2) rg)
                                                                                                                                                                                                            )
                                                                                                                                                                                                            rStrictL
                                                                                                                                                                                                            ( \r (MkRTPbP1Rel ex ey rf rg) -> case kiComb k s ca of
                                                                                                                                                                                                                Reveal ki Refl -> case caApply ca r k of
                                                                                                                                                                                                                    Reveal r1 Refl -> case caApply ca r ki of
                                                                                                                                                                                                                        Reveal r2 Refl -> case caApply ca r1 k of
                                                                                                                                                                                                                            Reveal r11 Refl -> case caApply ca r1 ki of
                                                                                                                                                                                                                                Reveal r12 Refl -> case caApply ca r2 k of
                                                                                                                                                                                                                                    Reveal r21 Refl -> case caApply ca r2 ki of
                                                                                                                                                                                                                                        Reveal r22 Refl -> case caApply ca exLX r11 of
                                                                                                                                                                                                                                            Reveal exl Refl -> case caApply ca sl1 r of
                                                                                                                                                                                                                                                Reveal sl1r Refl -> case caApply ca rStrictL r of
                                                                                                                                                                                                                                                    Reveal cr Refl -> case caApply ca cr k of
                                                                                                                                                                                                                                                        Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                                                                                                                                                            Reveal cr2 Refl -> case caApply ca cr1 k of
                                                                                                                                                                                                                                                                Reveal cr11 Refl -> case caApply ca cr1 ki of
                                                                                                                                                                                                                                                                    Reveal cr12 Refl -> case caApply ca cr2 k of
                                                                                                                                                                                                                                                                        Reveal cr21 Refl -> case caApply ca cr2 ki of
                                                                                                                                                                                                                                                                            Reveal cr22 Refl ->
                                                                                                                                                                                                                                                                                let e11 = caTrans ca (useComp ca pFst (lP11 r) (lFst r)) (lFst r1)
                                                                                                                                                                                                                                                                                    e12 = caTrans ca (useComp ca pSnd (lP12 r) (lFst r)) (lSnd r1)
                                                                                                                                                                                                                                                                                    eCr1 = lSL1 r
                                                                                                                                                                                                                                                                                    eCr2 = caTrans ca (lSL2 r) (lSnd r)
                                                                                                                                                                                                                                                                                 in MkRTPbEq
                                                                                                                                                                                                                                                                                        (satX cr11 exl (caTrans ca (p1Eq k ca cr1 sl1r eCr1) (caTrans ca (lSL11 r) (useComp ca exLX (lSl11 r) e11))) (hExLX r11 ex))
                                                                                                                                                                                                                                                                                        (satY cr12 r12 (caTrans ca (p2Eq k s ca cr1 sl1r eCr1) (caTrans ca (lSL12 r) e12)) ey)
                                                                                                                                                                                                                                                                                        (satF cr21 r21 (p1Eq k ca cr2 r2 eCr2) rf)
                                                                                                                                                                                                                                                                                        (satG cr22 r22 (p2Eq k s ca cr2 r2 eCr2) rg)
                                                                                                                                                                                                            )
                                                                                                                                                                                                            rStrictR
                                                                                                                                                                                                            ( \r (MkRTPbP1Rel ex _ _ _) -> case caApply ca r k of
                                                                                                                                                                                                                Reveal r1 Refl -> case caApply ca r1 k of
                                                                                                                                                                                                                    Reveal r11 Refl -> case caApply ca exRX r11 of
                                                                                                                                                                                                                        Reveal res Refl -> case caApply ca rStrictR r of
                                                                                                                                                                                                                            Reveal cr Refl ->
                                                                                                                                                                                                                                let e11 = caTrans ca (useComp ca pFst (lP11 r) (lFst r)) (lFst r1)
                                                                                                                                                                                                                                 in satX cr res (useComp ca exRX (lStrictR r) e11) (hExRX r11 ex)
                                                                                                                                                                                                            )
                                                                                                                                                                                                            rRel
                                                                                                                                                                                                            ( \rf rx ry (MkRTPbP1Rel ex0 _ f0 g0) (MkRTPbEq ex12 ey12 _ _) exV ->
                                                                                                                                                                                                                case kiComb k s ca of
                                                                                                                                                                                                                    Reveal ki Refl -> case caApply ca rf k of
                                                                                                                                                                                                                        Reveal rf1 Refl -> case caApply ca rf ki of
                                                                                                                                                                                                                            Reveal rf2 Refl -> case caApply ca rf1 k of
                                                                                                                                                                                                                                Reveal rf11 Refl -> case caApply ca rf2 k of
                                                                                                                                                                                                                                    Reveal rf21 Refl -> case caApply ca rf2 ki of
                                                                                                                                                                                                                                        Reveal rf22 Refl -> case caApply ca rx k of
                                                                                                                                                                                                                                            Reveal rx1 Refl -> case caApply ca rx1 k of
                                                                                                                                                                                                                                                Reveal rx11 Refl -> case caApply ca rx1 ki of
                                                                                                                                                                                                                                                    Reveal rx12 Refl -> case caApply ca rsymX rx11 of
                                                                                                                                                                                                                                                        Reveal srx Refl -> case caApply ca rtrX srx of
                                                                                                                                                                                                                                                            Reveal trs Refl -> case caApply ca rtrX rf11 of
                                                                                                                                                                                                                                                                Reveal trf Refl -> case caApply ca trf ry of
                                                                                                                                                                                                                                                                    Reveal t0v Refl -> case caApply ca trs t0v of
                                                                                                                                                                                                                                                                        Reveal resX Refl -> case caApply ca exRY rx12 of
                                                                                                                                                                                                                                                                            Reveal resY Refl -> case caApply ca rSRF rf21 of
                                                                                                                                                                                                                                                                                Reveal ezv Refl -> case caApply ca rRelF rf21 of
                                                                                                                                                                                                                                                                                    Reveal rfA1 Refl -> case caApply ca rfA1 rx11 of
                                                                                                                                                                                                                                                                                        Reveal rfB1 Refl -> case caApply ca rfB1 ezv of
                                                                                                                                                                                                                                                                                            Reveal resF Refl -> case caApply ca rRelG rf22 of
                                                                                                                                                                                                                                                                                                Reveal rgA1 Refl -> case caApply ca rgA1 rx12 of
                                                                                                                                                                                                                                                                                                    Reveal rgB1 Refl -> case caApply ca rgB1 ezv of
                                                                                                                                                                                                                                                                                                        Reveal resG Refl -> case apply2 ca rRel rf rx of
                                                                                                                                                                                                                                                                                                            Reveal r12 Refl -> case caApply ca r12 ry of
                                                                                                                                                                                                                                                                                                                Reveal cr Refl -> case caApply ca cr k of
                                                                                                                                                                                                                                                                                                                    Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                                                                                                                                                                                                                        Reveal cr2 Refl -> case caApply ca cr1 k of
                                                                                                                                                                                                                                                                                                                            Reveal cr11 Refl -> case caApply ca cr1 ki of
                                                                                                                                                                                                                                                                                                                                Reveal cr12 Refl -> case caApply ca cr2 k of
                                                                                                                                                                                                                                                                                                                                    Reveal cr21 Refl -> case caApply ca cr2 ki of
                                                                                                                                                                                                                                                                                                                                        Reveal cr22 Refl -> case apply2 ca xyNew rf rx of
                                                                                                                                                                                                                                                                                                                                            Reveal xy12 Refl -> case caApply ca xy12 ry of
                                                                                                                                                                                                                                                                                                                                                Reveal xyv Refl -> case apply2 ca witNew rf rx of
                                                                                                                                                                                                                                                                                                                                                    Reveal w12 Refl -> case caApply ca w12 ry of
                                                                                                                                                                                                                                                                                                                                                        Reveal wv Refl ->
                                                                                                                                                                                                                                                                                                                                                            let ePf11 = caTrans ca (useB3 ca p11 (lPf11 rf rx ry) (l1 rf rx ry)) (caTrans ca (useComp ca pFst (lP11 rf) (lFst rf)) (lFst rf1))
                                                                                                                                                                                                                                                                                                                                                                ePf21 = caTrans ca (useB3 ca p21 (lPf21 rf rx ry) (l1 rf rx ry)) (caTrans ca (useComp ca pFst (lP21 rf) (lSnd rf)) (lFst rf2))
                                                                                                                                                                                                                                                                                                                                                                ePf22 = caTrans ca (useB3 ca p22 (lPf22 rf rx ry) (l1 rf rx ry)) (caTrans ca (useComp ca pSnd (lP22 rf) (lSnd rf)) (lSnd rf2))
                                                                                                                                                                                                                                                                                                                                                                ePx11 = caTrans ca (useB3 ca p11 (lPx11 rf rx ry) (l2 rf rx ry)) (caTrans ca (useComp ca pFst (lP11 rx) (lFst rx)) (lFst rx1))
                                                                                                                                                                                                                                                                                                                                                                ePx12 = caTrans ca (useB3 ca p12 (lPx12 rf rx ry) (l2 rf rx ry)) (caTrans ca (useComp ca pSnd (lP12 rx) (lFst rx)) (lSnd rx1))
                                                                                                                                                                                                                                                                                                                                                                eX = useS3 ca trC rf rx ry trs (lXNew rf rx ry) (useB3 ca rtrX (lTrA rf rx ry) (useB3 ca rsymX (lSx2 rf rx ry) ePx11)) (useS3 ca a3 rf rx ry trf (lTrC rf rx ry) (useB3 ca rtrX (lTrB rf rx ry) ePf11) (l3 rf rx ry))
                                                                                                                                                                                                                                                                                                                                                                eY = useB3 ca exRY (lYNew rf rx ry) ePx12
                                                                                                                                                                                                                                                                                                                                                                eEz = useB3 ca rSRF (lEzC rf rx ry) ePf21
                                                                                                                                                                                                                                                                                                                                                                eF = useS3 ca ezC rf rx ry rfB1 (lFNew rf rx ry) (useS3 ca px11 rf rx ry rfA1 (lRfB rf rx ry) (useB3 ca rRelF (lRfA rf rx ry) ePf21) ePx11) eEz
                                                                                                                                                                                                                                                                                                                                                                eG = useS3 ca ezC rf rx ry rgB1 (lGNew rf rx ry) (useS3 ca px12 rf rx ry rgA1 (lRgB rf rx ry) (useB3 ca rRelG (lRgA rf rx ry) ePf22) ePx12) eEz
                                                                                                                                                                                                                                                                                                                                                                eCr1 = lRel1 rf rx ry
                                                                                                                                                                                                                                                                                                                                                                eCr2 = lRel2 rf rx ry
                                                                                                                                                                                                                                                                                                                                                                ez = hSRF rf21 f0
                                                                                                                                                                                                                                                                                                                                                             in MkRTPbP1Rel
                                                                                                                                                                                                                                                                                                                                                                    (satX cr11 resX (caTrans ca (p1Eq k ca cr1 xyv eCr1) (caTrans ca (lXY1 rf rx ry) eX)) (htrX srx t0v (hsymX rx11 ex12) (htrX rf11 ry ex0 exV)))
                                                                                                                                                                                                                                                                                                                                                                    (satY cr12 resY (caTrans ca (p2Eq k s ca cr1 xyv eCr1) (caTrans ca (lXY2 rf rx ry) eY)) (hExRY rx12 ey12))
                                                                                                                                                                                                                                                                                                                                                                    (satF cr21 resF (caTrans ca (p1Eq k ca cr2 wv eCr2) (caTrans ca (lW1 rf rx ry) eF)) (hRelF rf21 rx11 ezv f0 ex12 ez))
                                                                                                                                                                                                                                                                                                                                                                    (satG cr22 resG (caTrans ca (p2Eq k s ca cr2 wv eCr2) (caTrans ca (lW2 rf rx ry) eG)) (hRelG rf22 rx12 ezv g0 ey12 ez))
                                                                                                                                                                                                            )
                                                                                                                                                                                                            rSv
                                                                                                                                                                                                            ( \r1 r2 (MkRTPbP1Rel ex1 _ _ _) (MkRTPbP1Rel ex2 _ _ _) ->
                                                                                                                                                                                                                case caApply ca r1 k of
                                                                                                                                                                                                                    Reveal r11 Refl -> case caApply ca r11 k of
                                                                                                                                                                                                                        Reveal r111 Refl -> case caApply ca r2 k of
                                                                                                                                                                                                                            Reveal r21 Refl -> case caApply ca r21 k of
                                                                                                                                                                                                                                Reveal r211 Refl -> case caApply ca rsymX r111 of
                                                                                                                                                                                                                                    Reveal s11 Refl -> case caApply ca rtrX s11 of
                                                                                                                                                                                                                                        Reveal ts1 Refl -> case caApply ca ts1 r211 of
                                                                                                                                                                                                                                            Reveal res Refl -> case apply2 ca rSv r1 r2 of
                                                                                                                                                                                                                                                Reveal cr Refl ->
                                                                                                                                                                                                                                                    let e111 = caTrans ca (useB2 ca p11 (lB11 r1 r2) (lb1 r1 r2)) (caTrans ca (useComp ca pFst (lP11 r1) (lFst r1)) (lFst r11))
                                                                                                                                                                                                                                                        e211 = caTrans ca (useB2 ca p11 (lB21 r1 r2) (lb2 r1 r2)) (caTrans ca (useComp ca pFst (lP11 r2) (lFst r2)) (lFst r21))
                                                                                                                                                                                                                                                        eAll = useS2 ca b21 r1 r2 ts1 (lSv r1 r2) (useB2 ca rtrX (lT1 r1 r2) (useB2 ca rsymX (lS1 r1 r2) e111)) e211
                                                                                                                                                                                                                                                     in satX cr res eAll (htrX s11 r211 (hsymX r111 ex1) ex2)
                                                                                                                                                                                                            )
                                                                                                                                                                                                            ic
                                                                                                                                                                                                            ( \rx (MkRTPbEq ex ey rf rg) -> case kiComb k s ca of
                                                                                                                                                                                                                Reveal ki Refl -> case caApply ca ic rx of
                                                                                                                                                                                                                    Reveal cr Refl -> case caApply ca cr k of
                                                                                                                                                                                                                        Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                                                                                                                            Reveal cr2 Refl -> case caApply ca cr1 k of
                                                                                                                                                                                                                                Reveal cr11 Refl -> case caApply ca cr1 ki of
                                                                                                                                                                                                                                    Reveal cr12 Refl -> case caApply ca cr2 k of
                                                                                                                                                                                                                                        Reveal cr21 Refl -> case caApply ca cr2 ki of
                                                                                                                                                                                                                                            Reveal cr22 Refl -> case caApply ca rx k of
                                                                                                                                                                                                                                                Reveal rx1 Refl -> case caApply ca rx ki of
                                                                                                                                                                                                                                                    Reveal rx2 Refl -> case caApply ca rx1 k of
                                                                                                                                                                                                                                                        Reveal rx11 Refl -> case caApply ca rx1 ki of
                                                                                                                                                                                                                                                            Reveal rx12 Refl -> case caApply ca rx2 k of
                                                                                                                                                                                                                                                                Reveal rx21 Refl -> case caApply ca rx2 ki of
                                                                                                                                                                                                                                                                    Reveal rx22 Refl ->
                                                                                                                                                                                                                                                                        let e1 = p1Eq k ca cr rx (lawI rx)
                                                                                                                                                                                                                                                                            e2 = p2Eq k s ca cr rx (lawI rx)
                                                                                                                                                                                                                                                                         in MkSomeRel
                                                                                                                                                                                                                                                                                ( MkRTPbP1Rel
                                                                                                                                                                                                                                                                                    (satX cr11 rx11 (p1Eq k ca cr1 rx1 e1) ex)
                                                                                                                                                                                                                                                                                    (satY cr12 rx12 (p2Eq k s ca cr1 rx1 e1) ey)
                                                                                                                                                                                                                                                                                    (satF cr21 rx21 (p1Eq k ca cr2 rx2 e2) rf)
                                                                                                                                                                                                                                                                                    (satG cr22 rx22 (p2Eq k s ca cr2 rx2 e2) rg)
                                                                                                                                                                                                                                                                                )
                                                                                                                                                                                                            )

-- | Second pullback projection @p2 : Pb(F, G) -> Y@.
rtPbP2Mor ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> a -> Type)
        (z :: Type)
        (eqZ :: z -> z -> a -> Type)
        (relF :: x -> z -> a -> Type)
        (relG :: y -> z -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTMor a app eqv x eqX z eqZ relF ->
    RTMor a app eqv y eqY z eqZ relG ->
    RTMor a app eqv (RTPair x y) (RTPbEq a app k s x y z eqX eqY relF relG) y eqY (RTPbP2Rel a app k s x y z eqX eqY relF relG)
rtPbP2Mor
    k
    s
    ca
    morF@(MkRTMor setX@(MkRTSet satX _ _ _ _) _ satF _ _ rSRF hSRF rRelF hRelF _ _ _ _)
    morG@(MkRTMor setY@(MkRTSet satY rsymY hsymY rtrY htrY) _ satG _ _ _ _ rRelG hRelG _ _ _ _) =
        case mkPairOps k s ca of
            po@(MkPairOps ic lawI pFst lFst pSnd lSnd _ _ _) ->
                let pbObj = rtPbObj k s ca morF morG
                 in case rtExL s ca setY of
                        MkRTExL exLY hExLY -> case rtExR k s ca setX of
                            MkRTExR exRX hExRX -> case rtExR k s ca setY of
                                MkRTExR exRY hExRY -> case mkCompC k s ca pFst pFst of
                                    MkCompC p11 lP11 -> case mkCompC k s ca pSnd pFst of
                                        MkCompC p12 lP12 -> case mkCompC k s ca exLY p12 of
                                            MkCompC sl12 lSl12 -> case mkFork1C k s ca po p11 sl12 of
                                                MkFork1C sl1 lSL11 lSL12 -> case mkFork1C k s ca po sl1 pSnd of
                                                    MkFork1C rStrictL lSL1 lSL2 -> case mkCompC k s ca exRY p12 of
                                                        MkCompC rStrictR lStrictR ->
                                                            case mkCompC k s ca pFst pSnd of
                                                                MkCompC p21 lP21 -> case mkCompC k s ca pSnd pSnd of
                                                                    MkCompC p22 lP22 -> case mkArg31C k s ca of
                                                                        MkArg31C a1 l1 -> case mkArg32C k ca of
                                                                            MkArg32C a2 l2 -> case mkArg33C k s ca of
                                                                                MkArg33C a3 l3 -> case mkB3C k s ca p12 a1 of
                                                                                    MkB3C pf12 lPf12 -> case mkB3C k s ca p21 a1 of
                                                                                        MkB3C pf21 lPf21 -> case mkB3C k s ca p22 a1 of
                                                                                            MkB3C pf22 lPf22 -> case mkB3C k s ca p11 a2 of
                                                                                                MkB3C px11 lPx11 -> case mkB3C k s ca p12 a2 of
                                                                                                    MkB3C px12 lPx12 -> case mkB3C k s ca exRX px11 of
                                                                                                        MkB3C xNew lXNew -> case mkB3C k s ca rsymY px12 of
                                                                                                            MkB3C sy2 lSy2 -> case mkB3C k s ca rtrY sy2 of
                                                                                                                MkB3C trA lTrA -> case mkB3C k s ca rtrY pf12 of
                                                                                                                    MkB3C trB lTrB -> case mkS3C k s ca trB a3 of
                                                                                                                        MkS3C trC lTrC -> case mkS3C k s ca trA trC of
                                                                                                                            MkS3C yNew lYNew -> case mkFork3C k s ca po xNew yNew of
                                                                                                                                MkFork3C xyNew lXY1 lXY2 -> case mkB3C k s ca rSRF pf21 of
                                                                                                                                    MkB3C ezC lEzC -> case mkB3C k s ca rRelF pf21 of
                                                                                                                                        MkB3C rfA lRfA -> case mkS3C k s ca rfA px11 of
                                                                                                                                            MkS3C rfB lRfB -> case mkS3C k s ca rfB ezC of
                                                                                                                                                MkS3C fNew lFNew -> case mkB3C k s ca rRelG pf22 of
                                                                                                                                                    MkB3C rgA lRgA -> case mkS3C k s ca rgA px12 of
                                                                                                                                                        MkS3C rgB lRgB -> case mkS3C k s ca rgB ezC of
                                                                                                                                                            MkS3C gNew lGNew -> case mkFork3C k s ca po fNew gNew of
                                                                                                                                                                MkFork3C witNew lW1 lW2 -> case mkFork3C k s ca po xyNew witNew of
                                                                                                                                                                    MkFork3C rRel lRel1 lRel2 ->
                                                                                                                                                                        case mkArg21C k ca of
                                                                                                                                                                            MkArg21C b1 lb1 -> case mkArg22C k s ca of
                                                                                                                                                                                MkArg22C b2 lb2 -> case mkB2C k s ca p12 b1 of
                                                                                                                                                                                    MkB2C b12 lB12 -> case mkB2C k s ca p12 b2 of
                                                                                                                                                                                        MkB2C b22 lB22 -> case mkB2C k s ca rsymY b12 of
                                                                                                                                                                                            MkB2C s1 lS1 -> case mkB2C k s ca rtrY s1 of
                                                                                                                                                                                                MkB2C t1 lT1 -> case mkS2C k s ca t1 b22 of
                                                                                                                                                                                                    MkS2C rSv lSv ->
                                                                                                                                                                                                        MkRTMor
                                                                                                                                                                                                            pbObj
                                                                                                                                                                                                            setY
                                                                                                                                                                                                            ( \r1 r2 e12 (MkRTPbP2Rel ex ey rf rg) -> case kiComb k s ca of
                                                                                                                                                                                                                Reveal ki Refl -> case caApply ca r1 k of
                                                                                                                                                                                                                    Reveal r11 Refl -> case caApply ca r2 k of
                                                                                                                                                                                                                        Reveal r21 Refl -> case caApply ca r1 ki of
                                                                                                                                                                                                                            Reveal r12 Refl -> case caApply ca r2 ki of
                                                                                                                                                                                                                                Reveal r22 Refl -> case caApply ca r11 k of
                                                                                                                                                                                                                                    Reveal r111 Refl -> case caApply ca r21 k of
                                                                                                                                                                                                                                        Reveal r211 Refl -> case caApply ca r11 ki of
                                                                                                                                                                                                                                            Reveal r112 Refl -> case caApply ca r21 ki of
                                                                                                                                                                                                                                                Reveal r212 Refl -> case caApply ca r12 k of
                                                                                                                                                                                                                                                    Reveal r121 Refl -> case caApply ca r22 k of
                                                                                                                                                                                                                                                        Reveal r221 Refl -> case caApply ca r12 ki of
                                                                                                                                                                                                                                                            Reveal r122 Refl -> case caApply ca r22 ki of
                                                                                                                                                                                                                                                                Reveal r222 Refl ->
                                                                                                                                                                                                                                                                    let e1 = p1Eq k ca r1 r2 e12
                                                                                                                                                                                                                                                                        e2 = p2Eq k s ca r1 r2 e12
                                                                                                                                                                                                                                                                     in MkRTPbP2Rel
                                                                                                                                                                                                                                                                            (satX r111 r211 (p1Eq k ca r11 r21 e1) ex)
                                                                                                                                                                                                                                                                            (satY r112 r212 (p2Eq k s ca r11 r21 e1) ey)
                                                                                                                                                                                                                                                                            (satF r121 r221 (p1Eq k ca r12 r22 e2) rf)
                                                                                                                                                                                                                                                                            (satG r122 r222 (p2Eq k s ca r12 r22 e2) rg)
                                                                                                                                                                                                            )
                                                                                                                                                                                                            rStrictL
                                                                                                                                                                                                            ( \r (MkRTPbP2Rel ex ey rf rg) -> case kiComb k s ca of
                                                                                                                                                                                                                Reveal ki Refl -> case caApply ca r k of
                                                                                                                                                                                                                    Reveal r1 Refl -> case caApply ca r ki of
                                                                                                                                                                                                                        Reveal r2 Refl -> case caApply ca r1 k of
                                                                                                                                                                                                                            Reveal r11 Refl -> case caApply ca r1 ki of
                                                                                                                                                                                                                                Reveal r12 Refl -> case caApply ca r2 k of
                                                                                                                                                                                                                                    Reveal r21 Refl -> case caApply ca r2 ki of
                                                                                                                                                                                                                                        Reveal r22 Refl -> case caApply ca exLY r12 of
                                                                                                                                                                                                                                            Reveal eyl Refl -> case caApply ca sl1 r of
                                                                                                                                                                                                                                                Reveal sl1r Refl -> case caApply ca rStrictL r of
                                                                                                                                                                                                                                                    Reveal cr Refl -> case caApply ca cr k of
                                                                                                                                                                                                                                                        Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                                                                                                                                                            Reveal cr2 Refl -> case caApply ca cr1 k of
                                                                                                                                                                                                                                                                Reveal cr11 Refl -> case caApply ca cr1 ki of
                                                                                                                                                                                                                                                                    Reveal cr12 Refl -> case caApply ca cr2 k of
                                                                                                                                                                                                                                                                        Reveal cr21 Refl -> case caApply ca cr2 ki of
                                                                                                                                                                                                                                                                            Reveal cr22 Refl ->
                                                                                                                                                                                                                                                                                let e11 = caTrans ca (useComp ca pFst (lP11 r) (lFst r)) (lFst r1)
                                                                                                                                                                                                                                                                                    e12 = caTrans ca (useComp ca pSnd (lP12 r) (lFst r)) (lSnd r1)
                                                                                                                                                                                                                                                                                    eCr1 = lSL1 r
                                                                                                                                                                                                                                                                                    eCr2 = caTrans ca (lSL2 r) (lSnd r)
                                                                                                                                                                                                                                                                                 in MkRTPbEq
                                                                                                                                                                                                                                                                                        (satX cr11 r11 (caTrans ca (p1Eq k ca cr1 sl1r eCr1) (caTrans ca (lSL11 r) e11)) ex)
                                                                                                                                                                                                                                                                                        (satY cr12 eyl (caTrans ca (p2Eq k s ca cr1 sl1r eCr1) (caTrans ca (lSL12 r) (useComp ca exLY (lSl12 r) e12))) (hExLY r12 ey))
                                                                                                                                                                                                                                                                                        (satF cr21 r21 (p1Eq k ca cr2 r2 eCr2) rf)
                                                                                                                                                                                                                                                                                        (satG cr22 r22 (p2Eq k s ca cr2 r2 eCr2) rg)
                                                                                                                                                                                                            )
                                                                                                                                                                                                            rStrictR
                                                                                                                                                                                                            ( \r (MkRTPbP2Rel _ ey _ _) -> case kiComb k s ca of
                                                                                                                                                                                                                Reveal ki Refl -> case caApply ca r k of
                                                                                                                                                                                                                    Reveal r1 Refl -> case caApply ca r1 ki of
                                                                                                                                                                                                                        Reveal r12 Refl -> case caApply ca exRY r12 of
                                                                                                                                                                                                                            Reveal res Refl -> case caApply ca rStrictR r of
                                                                                                                                                                                                                                Reveal cr Refl ->
                                                                                                                                                                                                                                    let e12 = caTrans ca (useComp ca pSnd (lP12 r) (lFst r)) (lSnd r1)
                                                                                                                                                                                                                                     in satY cr res (useComp ca exRY (lStrictR r) e12) (hExRY r12 ey)
                                                                                                                                                                                                            )
                                                                                                                                                                                                            rRel
                                                                                                                                                                                                            ( \rf rx ry (MkRTPbP2Rel _ ey0 f0 g0) (MkRTPbEq ex12 ey12 _ _) eyW ->
                                                                                                                                                                                                                case kiComb k s ca of
                                                                                                                                                                                                                    Reveal ki Refl -> case caApply ca rf k of
                                                                                                                                                                                                                        Reveal rf1 Refl -> case caApply ca rf ki of
                                                                                                                                                                                                                            Reveal rf2 Refl -> case caApply ca rf1 ki of
                                                                                                                                                                                                                                Reveal rf12 Refl -> case caApply ca rf2 k of
                                                                                                                                                                                                                                    Reveal rf21 Refl -> case caApply ca rf2 ki of
                                                                                                                                                                                                                                        Reveal rf22 Refl -> case caApply ca rx k of
                                                                                                                                                                                                                                            Reveal rx1 Refl -> case caApply ca rx1 k of
                                                                                                                                                                                                                                                Reveal rx11 Refl -> case caApply ca rx1 ki of
                                                                                                                                                                                                                                                    Reveal rx12 Refl -> case caApply ca exRX rx11 of
                                                                                                                                                                                                                                                        Reveal resX Refl -> case caApply ca rsymY rx12 of
                                                                                                                                                                                                                                                            Reveal sry Refl -> case caApply ca rtrY sry of
                                                                                                                                                                                                                                                                Reveal trs Refl -> case caApply ca rtrY rf12 of
                                                                                                                                                                                                                                                                    Reveal trf Refl -> case caApply ca trf ry of
                                                                                                                                                                                                                                                                        Reveal t0w Refl -> case caApply ca trs t0w of
                                                                                                                                                                                                                                                                            Reveal resY Refl -> case caApply ca rSRF rf21 of
                                                                                                                                                                                                                                                                                Reveal ezv Refl -> case caApply ca rRelF rf21 of
                                                                                                                                                                                                                                                                                    Reveal rfA1 Refl -> case caApply ca rfA1 rx11 of
                                                                                                                                                                                                                                                                                        Reveal rfB1 Refl -> case caApply ca rfB1 ezv of
                                                                                                                                                                                                                                                                                            Reveal resF Refl -> case caApply ca rRelG rf22 of
                                                                                                                                                                                                                                                                                                Reveal rgA1 Refl -> case caApply ca rgA1 rx12 of
                                                                                                                                                                                                                                                                                                    Reveal rgB1 Refl -> case caApply ca rgB1 ezv of
                                                                                                                                                                                                                                                                                                        Reveal resG Refl -> case apply2 ca rRel rf rx of
                                                                                                                                                                                                                                                                                                            Reveal r12 Refl -> case caApply ca r12 ry of
                                                                                                                                                                                                                                                                                                                Reveal cr Refl -> case caApply ca cr k of
                                                                                                                                                                                                                                                                                                                    Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                                                                                                                                                                                                                        Reveal cr2 Refl -> case caApply ca cr1 k of
                                                                                                                                                                                                                                                                                                                            Reveal cr11 Refl -> case caApply ca cr1 ki of
                                                                                                                                                                                                                                                                                                                                Reveal cr12 Refl -> case caApply ca cr2 k of
                                                                                                                                                                                                                                                                                                                                    Reveal cr21 Refl -> case caApply ca cr2 ki of
                                                                                                                                                                                                                                                                                                                                        Reveal cr22 Refl -> case apply2 ca xyNew rf rx of
                                                                                                                                                                                                                                                                                                                                            Reveal xy12 Refl -> case caApply ca xy12 ry of
                                                                                                                                                                                                                                                                                                                                                Reveal xyv Refl -> case apply2 ca witNew rf rx of
                                                                                                                                                                                                                                                                                                                                                    Reveal w12 Refl -> case caApply ca w12 ry of
                                                                                                                                                                                                                                                                                                                                                        Reveal wv Refl ->
                                                                                                                                                                                                                                                                                                                                                            let ePf12 = caTrans ca (useB3 ca p12 (lPf12 rf rx ry) (l1 rf rx ry)) (caTrans ca (useComp ca pSnd (lP12 rf) (lFst rf)) (lSnd rf1))
                                                                                                                                                                                                                                                                                                                                                                ePf21 = caTrans ca (useB3 ca p21 (lPf21 rf rx ry) (l1 rf rx ry)) (caTrans ca (useComp ca pFst (lP21 rf) (lSnd rf)) (lFst rf2))
                                                                                                                                                                                                                                                                                                                                                                ePf22 = caTrans ca (useB3 ca p22 (lPf22 rf rx ry) (l1 rf rx ry)) (caTrans ca (useComp ca pSnd (lP22 rf) (lSnd rf)) (lSnd rf2))
                                                                                                                                                                                                                                                                                                                                                                ePx11 = caTrans ca (useB3 ca p11 (lPx11 rf rx ry) (l2 rf rx ry)) (caTrans ca (useComp ca pFst (lP11 rx) (lFst rx)) (lFst rx1))
                                                                                                                                                                                                                                                                                                                                                                ePx12 = caTrans ca (useB3 ca p12 (lPx12 rf rx ry) (l2 rf rx ry)) (caTrans ca (useComp ca pSnd (lP12 rx) (lFst rx)) (lSnd rx1))
                                                                                                                                                                                                                                                                                                                                                                eX = useB3 ca exRX (lXNew rf rx ry) ePx11
                                                                                                                                                                                                                                                                                                                                                                eY = useS3 ca trC rf rx ry trs (lYNew rf rx ry) (useB3 ca rtrY (lTrA rf rx ry) (useB3 ca rsymY (lSy2 rf rx ry) ePx12)) (useS3 ca a3 rf rx ry trf (lTrC rf rx ry) (useB3 ca rtrY (lTrB rf rx ry) ePf12) (l3 rf rx ry))
                                                                                                                                                                                                                                                                                                                                                                eEz = useB3 ca rSRF (lEzC rf rx ry) ePf21
                                                                                                                                                                                                                                                                                                                                                                eF = useS3 ca ezC rf rx ry rfB1 (lFNew rf rx ry) (useS3 ca px11 rf rx ry rfA1 (lRfB rf rx ry) (useB3 ca rRelF (lRfA rf rx ry) ePf21) ePx11) eEz
                                                                                                                                                                                                                                                                                                                                                                eG = useS3 ca ezC rf rx ry rgB1 (lGNew rf rx ry) (useS3 ca px12 rf rx ry rgA1 (lRgB rf rx ry) (useB3 ca rRelG (lRgA rf rx ry) ePf22) ePx12) eEz
                                                                                                                                                                                                                                                                                                                                                                eCr1 = lRel1 rf rx ry
                                                                                                                                                                                                                                                                                                                                                                eCr2 = lRel2 rf rx ry
                                                                                                                                                                                                                                                                                                                                                                ez = hSRF rf21 f0
                                                                                                                                                                                                                                                                                                                                                             in MkRTPbP2Rel
                                                                                                                                                                                                                                                                                                                                                                    (satX cr11 resX (caTrans ca (p1Eq k ca cr1 xyv eCr1) (caTrans ca (lXY1 rf rx ry) eX)) (hExRX rx11 ex12))
                                                                                                                                                                                                                                                                                                                                                                    (satY cr12 resY (caTrans ca (p2Eq k s ca cr1 xyv eCr1) (caTrans ca (lXY2 rf rx ry) eY)) (htrY sry t0w (hsymY rx12 ey12) (htrY rf12 ry ey0 eyW)))
                                                                                                                                                                                                                                                                                                                                                                    (satF cr21 resF (caTrans ca (p1Eq k ca cr2 wv eCr2) (caTrans ca (lW1 rf rx ry) eF)) (hRelF rf21 rx11 ezv f0 ex12 ez))
                                                                                                                                                                                                                                                                                                                                                                    (satG cr22 resG (caTrans ca (p2Eq k s ca cr2 wv eCr2) (caTrans ca (lW2 rf rx ry) eG)) (hRelG rf22 rx12 ezv g0 ey12 ez))
                                                                                                                                                                                                            )
                                                                                                                                                                                                            rSv
                                                                                                                                                                                                            ( \r1 r2 (MkRTPbP2Rel _ ey1 _ _) (MkRTPbP2Rel _ ey2 _ _) ->
                                                                                                                                                                                                                case kiComb k s ca of
                                                                                                                                                                                                                    Reveal ki Refl -> case caApply ca r1 k of
                                                                                                                                                                                                                        Reveal r11 Refl -> case caApply ca r11 ki of
                                                                                                                                                                                                                            Reveal r112 Refl -> case caApply ca r2 k of
                                                                                                                                                                                                                                Reveal r21 Refl -> case caApply ca r21 ki of
                                                                                                                                                                                                                                    Reveal r212 Refl -> case caApply ca rsymY r112 of
                                                                                                                                                                                                                                        Reveal s12 Refl -> case caApply ca rtrY s12 of
                                                                                                                                                                                                                                            Reveal ts1 Refl -> case caApply ca ts1 r212 of
                                                                                                                                                                                                                                                Reveal res Refl -> case apply2 ca rSv r1 r2 of
                                                                                                                                                                                                                                                    Reveal cr Refl ->
                                                                                                                                                                                                                                                        let e112 = caTrans ca (useB2 ca p12 (lB12 r1 r2) (lb1 r1 r2)) (caTrans ca (useComp ca pSnd (lP12 r1) (lFst r1)) (lSnd r11))
                                                                                                                                                                                                                                                            e212 = caTrans ca (useB2 ca p12 (lB22 r1 r2) (lb2 r1 r2)) (caTrans ca (useComp ca pSnd (lP12 r2) (lFst r2)) (lSnd r21))
                                                                                                                                                                                                                                                            eAll = useS2 ca b22 r1 r2 ts1 (lSv r1 r2) (useB2 ca rtrY (lT1 r1 r2) (useB2 ca rsymY (lS1 r1 r2) e112)) e212
                                                                                                                                                                                                                                                         in satY cr res eAll (htrY s12 r212 (hsymY r112 ey1) ey2)
                                                                                                                                                                                                            )
                                                                                                                                                                                                            ic
                                                                                                                                                                                                            ( \rx (MkRTPbEq ex ey rf rg) -> case kiComb k s ca of
                                                                                                                                                                                                                Reveal ki Refl -> case caApply ca ic rx of
                                                                                                                                                                                                                    Reveal cr Refl -> case caApply ca cr k of
                                                                                                                                                                                                                        Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                                                                                                                            Reveal cr2 Refl -> case caApply ca cr1 k of
                                                                                                                                                                                                                                Reveal cr11 Refl -> case caApply ca cr1 ki of
                                                                                                                                                                                                                                    Reveal cr12 Refl -> case caApply ca cr2 k of
                                                                                                                                                                                                                                        Reveal cr21 Refl -> case caApply ca cr2 ki of
                                                                                                                                                                                                                                            Reveal cr22 Refl -> case caApply ca rx k of
                                                                                                                                                                                                                                                Reveal rx1 Refl -> case caApply ca rx ki of
                                                                                                                                                                                                                                                    Reveal rx2 Refl -> case caApply ca rx1 k of
                                                                                                                                                                                                                                                        Reveal rx11 Refl -> case caApply ca rx1 ki of
                                                                                                                                                                                                                                                            Reveal rx12 Refl -> case caApply ca rx2 k of
                                                                                                                                                                                                                                                                Reveal rx21 Refl -> case caApply ca rx2 ki of
                                                                                                                                                                                                                                                                    Reveal rx22 Refl ->
                                                                                                                                                                                                                                                                        let e1 = p1Eq k ca cr rx (lawI rx)
                                                                                                                                                                                                                                                                            e2 = p2Eq k s ca cr rx (lawI rx)
                                                                                                                                                                                                                                                                         in MkSomeRel
                                                                                                                                                                                                                                                                                ( MkRTPbP2Rel
                                                                                                                                                                                                                                                                                    (satX cr11 rx11 (p1Eq k ca cr1 rx1 e1) ex)
                                                                                                                                                                                                                                                                                    (satY cr12 rx12 (p2Eq k s ca cr1 rx1 e1) ey)
                                                                                                                                                                                                                                                                                    (satF cr21 rx21 (p1Eq k ca cr2 rx2 e2) rf)
                                                                                                                                                                                                                                                                                    (satG cr22 rx22 (p2Eq k s ca cr2 rx2 e2) rg)
                                                                                                                                                                                                                                                                                )
                                                                                                                                                                                                            )

-- | Pullback commuting square: @F . p1 = G . p2@.
rtPbSquare ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> a -> Type)
        (z :: Type)
        (eqZ :: z -> z -> a -> Type)
        (relF :: x -> z -> a -> Type)
        (relG :: y -> z -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTMor a app eqv x eqX z eqZ relF ->
    RTMor a app eqv y eqY z eqZ relG ->
    RTMorEq
        a
        app
        (RTPair x y)
        z
        (RTComp a app k s (RTPair x y) x z (RTPbP1Rel a app k s x y z eqX eqY relF relG) relF)
        (RTComp a app k s (RTPair x y) y z (RTPbP2Rel a app k s x y z eqX eqY relF relG) relG)
rtPbSquare
    k
    s
    ca
    morF@(MkRTMor setX@(MkRTSet satX _ _ _ _) _ satF _ _ rSRF hSRF rRelF hRelF rSvF hSvF _ _)
    morG@(MkRTMor (MkRTSet satY _ _ _ _) _ satG _ _ _ _ rRelG hRelG _ _ _ _) =
        case mkPairOps k s ca of
            po@(MkPairOps _ _ pFst lFst pSnd lSnd _ _ _) ->
                let p1M = rtPbP1Mor k s ca morF morG
                    p2M = rtPbP2Mor k s ca morF morG
                    lhs = compRT k s ca p1M morF
                    rhs = compRT k s ca p2M morG
                 in case rtExL s ca setX of
                        MkRTExL exLX hExLX -> case mkCompC k s ca pFst pFst of
                            MkCompC r11C l11 -> case mkCompC k s ca pSnd pFst of
                                MkCompC r12C l12 -> case mkCompC k s ca pFst r11C of
                                    MkCompC p111 l111 -> case mkCompC k s ca pSnd r11C of
                                        MkCompC p112 l112 -> case mkCompC k s ca pFst r12C of
                                            MkCompC p121 l121 -> case mkCompC k s ca pSnd r12C of
                                                MkCompC p122 l122 -> case mkCompC k s ca exLX p111 of
                                                    MkCompC exlC lExl -> case mkFork1C k s ca po exlC p112 of
                                                        MkFork1C xyNew lXY1 lXY2 -> case mkFork1C k s ca po xyNew r12C of
                                                            MkFork1C p2New lP21 lP22 -> case mkCompC k s ca rSRF p121 of
                                                                MkCompC ez0 lEz0 -> case mkCompC k s ca rRelF p121 of
                                                                    MkCompC rfA lRfA -> case mkS1C s ca rfA p111 of
                                                                        MkS1C rfB lRfB -> case mkS1C s ca rfB ez0 of
                                                                            MkS1C rf2 lRf2 -> case mkCompC k s ca rSvF rf2 of
                                                                                MkCompC svA lSvA -> case mkS1C s ca svA pSnd of
                                                                                    MkS1C ez12 lEz12 -> case mkCompC k s ca rRelG p122 of
                                                                                        MkCompC rgA lRgA -> case mkS1C s ca rgA p112 of
                                                                                            MkS1C rgB lRgB -> case mkS1C s ca rgB ez12 of
                                                                                                MkS1C gNew lGNew -> case mkFork1C k s ca po p2New gNew of
                                                                                                    MkFork1C eLR lE1 lE2 ->
                                                                                                        rtMorEqFromLeft
                                                                                                            k
                                                                                                            s
                                                                                                            ca
                                                                                                            lhs
                                                                                                            rhs
                                                                                                            eLR
                                                                                                            ( \r (MkRTComp (MkRTPbP1Rel ex ey f0 g0) rf) ->
                                                                                                                case kiComb k s ca of
                                                                                                                    Reveal ki Refl -> case caApply ca r k of
                                                                                                                        Reveal r1 Refl -> case caApply ca r ki of
                                                                                                                            Reveal r2 Refl -> case caApply ca r1 k of
                                                                                                                                Reveal r11 Refl -> case caApply ca r1 ki of
                                                                                                                                    Reveal r12 Refl -> case caApply ca r11 k of
                                                                                                                                        Reveal r111 Refl -> case caApply ca r11 ki of
                                                                                                                                            Reveal r112 Refl -> case caApply ca r12 k of
                                                                                                                                                Reveal r121 Refl -> case caApply ca r12 ki of
                                                                                                                                                    Reveal r122 Refl -> case caApply ca exLX r111 of
                                                                                                                                                        Reveal exl Refl -> case caApply ca rSRF r121 of
                                                                                                                                                            Reveal ez0v Refl -> case caApply ca rRelF r121 of
                                                                                                                                                                Reveal rfA1 Refl -> case caApply ca rfA1 r111 of
                                                                                                                                                                    Reveal rfB1 Refl -> case caApply ca rfB1 ez0v of
                                                                                                                                                                        Reveal rf2v Refl -> case caApply ca rSvF rf2v of
                                                                                                                                                                            Reveal svA1 Refl -> case caApply ca svA1 r2 of
                                                                                                                                                                                Reveal ez12v Refl -> case caApply ca rRelG r122 of
                                                                                                                                                                                    Reveal rgA1 Refl -> case caApply ca rgA1 r112 of
                                                                                                                                                                                        Reveal rgB1 Refl -> case caApply ca rgB1 ez12v of
                                                                                                                                                                                            Reveal resG Refl -> case caApply ca eLR r of
                                                                                                                                                                                                Reveal cr Refl -> case caApply ca cr k of
                                                                                                                                                                                                    Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                                                                                                        Reveal cr2 Refl -> case caApply ca cr1 k of
                                                                                                                                                                                                            Reveal cr11 Refl -> case caApply ca cr1 ki of
                                                                                                                                                                                                                Reveal cr12 Refl -> case caApply ca cr11 k of
                                                                                                                                                                                                                    Reveal cr111 Refl -> case caApply ca cr11 ki of
                                                                                                                                                                                                                        Reveal cr112 Refl -> case caApply ca cr12 k of
                                                                                                                                                                                                                            Reveal cr121 Refl -> case caApply ca cr12 ki of
                                                                                                                                                                                                                                Reveal cr122 Refl -> case caApply ca r11C r of
                                                                                                                                                                                                                                    Reveal r11r Refl -> case caApply ca r12C r of
                                                                                                                                                                                                                                        Reveal r12r Refl -> case caApply ca p2New r of
                                                                                                                                                                                                                                            Reveal p2r Refl -> case caApply ca xyNew r of
                                                                                                                                                                                                                                                Reveal xyr Refl ->
                                                                                                                                                                                                                                                    let e11 = caTrans ca (useComp ca pFst (l11 r) (lFst r)) (lFst r1)
                                                                                                                                                                                                                                                        e12 = caTrans ca (useComp ca pSnd (l12 r) (lFst r)) (lSnd r1)
                                                                                                                                                                                                                                                        e111 = caTrans ca (l111 r) (useP1Of k ca r11r r11 (lFst r11r) e11)
                                                                                                                                                                                                                                                        e112 = caTrans ca (l112 r) (useP2Of k s ca r11r r11 (lSnd r11r) e11)
                                                                                                                                                                                                                                                        e121 = caTrans ca (l121 r) (useP1Of k ca r12r r12 (lFst r12r) e12)
                                                                                                                                                                                                                                                        e122 = caTrans ca (l122 r) (useP2Of k s ca r12r r12 (lSnd r12r) e12)
                                                                                                                                                                                                                                                        eCr1 = lE1 r
                                                                                                                                                                                                                                                        eCr11 = caTrans ca (p1Eq k ca cr1 p2r eCr1) (lP21 r)
                                                                                                                                                                                                                                                        eCr12 = caTrans ca (p2Eq k s ca cr1 p2r eCr1) (caTrans ca (lP22 r) e12)
                                                                                                                                                                                                                                                        eEz0 = useComp ca rSRF (lEz0 r) e121
                                                                                                                                                                                                                                                        eRf2 = useS1 ca ez0 r rfB1 (lRf2 r) (useS1 ca p111 r rfA1 (lRfB r) (useComp ca rRelF (lRfA r) e121) e111) eEz0
                                                                                                                                                                                                                                                        eEz12 = useS1 ca pSnd r svA1 (lEz12 r) (useComp ca rSvF (lSvA r) eRf2) (lSnd r)
                                                                                                                                                                                                                                                        eRG = useS1 ca ez12 r rgB1 (lGNew r) (useS1 ca p112 r rgA1 (lRgB r) (useComp ca rRelG (lRgA r) e122) e112) eEz12
                                                                                                                                                                                                                                                        rf2' = hRelF r121 r111 ez0v f0 ex (hSRF r121 f0)
                                                                                                                                                                                                                                                        ez' = hSvF rf2v r2 rf2' rf
                                                                                                                                                                                                                                                     in MkRTComp
                                                                                                                                                                                                                                                            ( MkRTPbP2Rel
                                                                                                                                                                                                                                                                (satX cr111 exl (caTrans ca (p1Eq k ca cr11 xyr eCr11) (caTrans ca (lXY1 r) (useComp ca exLX (lExl r) e111))) (hExLX r111 ex))
                                                                                                                                                                                                                                                                (satY cr112 r112 (caTrans ca (p2Eq k s ca cr11 xyr eCr11) (caTrans ca (lXY2 r) e112)) ey)
                                                                                                                                                                                                                                                                (satF cr121 r121 (p1Eq k ca cr12 r12 eCr12) f0)
                                                                                                                                                                                                                                                                (satG cr122 r122 (p2Eq k s ca cr12 r12 eCr12) g0)
                                                                                                                                                                                                                                                            )
                                                                                                                                                                                                                                                            (satG cr2 resG (caTrans ca (lE2 r) eRG) (hRelG r122 r112 ez12v g0 ey ez'))
                                                                                                            )

-- | Universal pullback factorization @factor A B : W -> Pb(F, G)@ using 'RTPairRel'.
rtPbFactorMor ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (w :: Type)
        (eqW :: w -> w -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> a -> Type)
        (z :: Type)
        (eqZ :: z -> z -> a -> Type)
        (relF :: x -> z -> a -> Type)
        (relG :: y -> z -> a -> Type)
        (relA :: w -> x -> a -> Type)
        (relB :: w -> y -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTMor a app eqv x eqX z eqZ relF ->
    RTMor a app eqv y eqY z eqZ relG ->
    RTMor a app eqv w eqW x eqX relA ->
    RTMor a app eqv w eqW y eqY relB ->
    RTMorEq a app w z (RTComp a app k s w x z relA relF) (RTComp a app k s w y z relB relG) ->
    RTMor a app eqv w eqW (RTPair x y) (RTPbEq a app k s x y z eqX eqY relF relG) (RTPairRel a app k s w x y relA relB)
rtPbFactorMor
    k
    s
    ca
    morF@(MkRTMor (MkRTSet satX _ _ _ _) _ satF _ _ _ _ _ _ _ _ rTotF hTotF)
    morG@(MkRTMor (MkRTSet satY _ _ _ _) _ satG _ _ rSRG hSRG rRelG hRelG _ _ _ _)
    morA@(MkRTMor setW _ satA _ _ rSRA hSRA _ _ _ _ _ _)
    morB@(MkRTMor _ _ _ _ _ _ _ _ _ rSvB hSvB _ _)
    (MkRTMorEq eSq hSq _ _) =
        case mkPairOps k s ca of
            po@(MkPairOps _ _ pFst lFst pSnd lSnd _ _ _) ->
                case rtPairMor k s ca morA morB of
                    pairM@(MkRTMor _ _ satP rSLP hSLP rSRP hSRP rRelP hRelP rSvP hSvP rTotP hTotP) ->
                        let pbObj = rtPbObj k s ca morF morG
                         in case mkCompC k s ca rSRA pFst of
                                MkCompC exC lExC -> case mkCompC k s ca rTotF exC of
                                    MkCompC rfC lRfC -> case mkFork1C k s ca po pFst rfC of
                                        MkFork1C pairAF lAF1 lAF2 -> case mkCompC k s ca eSq pairAF of
                                            MkCompC compC lCompC -> case mkCompC k s ca pFst compC of
                                                MkCompC rb'C lRb'C -> case mkCompC k s ca pSnd compC of
                                                    MkCompC rgC lRgC -> case mkCompC k s ca rSvB rb'C of
                                                        MkCompC svA lSvA -> case mkS1C s ca svA pSnd of
                                                            MkS1C ey'C lEy'C -> case mkCompC k s ca rSRG rgC of
                                                                MkCompC ezC lEzC -> case mkCompC k s ca rRelG rgC of
                                                                    MkCompC rgA lRgA -> case mkS1C s ca rgA ey'C of
                                                                        MkS1C rgB lRgB -> case mkS1C s ca rgB ezC of
                                                                            MkS1C rg'C lRg'C -> case mkFork1C k s ca po rfC rg'C of
                                                                                MkFork1C witC lW1 lW2 -> case mkFork1C k s ca po rSRP witC of
                                                                                    MkFork1C rStrictR lSR1 lSR2 ->
                                                                                        -- rRel rf rw rpb = rRelP rf rw (P1 rpb)
                                                                                        case mkArg31C k s ca of
                                                                                            MkArg31C a1 l1 -> case mkArg32C k ca of
                                                                                                MkArg32C a2 l2 -> case mkArg33C k s ca of
                                                                                                    MkArg33C a3 l3 -> case mkB3C k s ca pFst a3 of
                                                                                                        MkB3C pf3 lPf3 -> case mkB3C k s ca rRelP a1 of
                                                                                                            MkB3C rpA lRpA -> case mkS3C k s ca rpA a2 of
                                                                                                                MkS3C rpB lRpB -> case mkS3C k s ca rpB pf3 of
                                                                                                                    MkS3C rRel lRel ->
                                                                                                                        -- rSv r1 r2 = pair (rSvP r1 r2) (witC r1)
                                                                                                                        case mkArg21C k ca of
                                                                                                                            MkArg21C b1 lb1 -> case mkB2C k s ca witC b1 of
                                                                                                                                MkB2C w1C lW1C -> case mkFork2C k s ca po rSvP w1C of
                                                                                                                                    MkFork2C rSv lSv1 lSv2 ->
                                                                                                                                        let mkWit ::
                                                                                                                                                forall {u :: w} {p :: RTPair x y}.
                                                                                                                                                foreach (r :: a) ->
                                                                                                                                                RTPairRel a app k s w x y relA relB u p r ->
                                                                                                                                                RTPbEq a app k s x y z eqX eqY relF relG p p (app rStrictR r)
                                                                                                                                            mkWit r rp@(MkRTPairRel ra rb) =
                                                                                                                                                case hSRP r rp of
                                                                                                                                                    MkRTProdEq ex0 ey0 -> case kiComb k s ca of
                                                                                                                                                        Reveal ki Refl -> case caApply ca r k of
                                                                                                                                                            Reveal r1 Refl -> case caApply ca r ki of
                                                                                                                                                                Reveal r2 Refl -> case caApply ca rSRA r1 of
                                                                                                                                                                    Reveal rx Refl -> case hTotF rx (hSRA r1 ra) of
                                                                                                                                                                        MkSomeRel rf -> case caApply ca rTotF rx of
                                                                                                                                                                            Reveal rtf Refl -> case caApply ca pairAF r of
                                                                                                                                                                                Reveal paf Refl -> case caApply ca paf k of
                                                                                                                                                                                    Reveal paf1 Refl -> case caApply ca paf ki of
                                                                                                                                                                                        Reveal paf2 Refl ->
                                                                                                                                                                                            let ra1 = satA paf1 r1 (caTrans ca (lAF1 r) (lFst r)) ra
                                                                                                                                                                                                rf1 = satF paf2 rtf (caTrans ca (lAF2 r) (useComp ca rTotF (lRfC r) (useComp ca rSRA (lExC r) (lFst r)))) rf
                                                                                                                                                                                             in case hSq paf (MkRTComp ra1 rf1) of
                                                                                                                                                                                                    MkRTComp rb' rg -> case caApply ca eSq paf of
                                                                                                                                                                                                        Reveal epaf Refl -> case caApply ca epaf k of
                                                                                                                                                                                                            Reveal rb1' Refl -> case caApply ca epaf ki of
                                                                                                                                                                                                                Reveal rg1' Refl -> case caApply ca rSvB rb1' of
                                                                                                                                                                                                                    Reveal sv1 Refl -> case caApply ca sv1 r2 of
                                                                                                                                                                                                                        Reveal rey' Refl -> case caApply ca rSRG rg1' of
                                                                                                                                                                                                                            Reveal rez Refl -> case caApply ca rRelG rg1' of
                                                                                                                                                                                                                                Reveal rgA1 Refl -> case caApply ca rgA1 rey' of
                                                                                                                                                                                                                                    Reveal rgB1 Refl -> case caApply ca rgB1 rez of
                                                                                                                                                                                                                                        Reveal resG Refl -> case caApply ca rSRP r of
                                                                                                                                                                                                                                            Reveal srp Refl -> case caApply ca srp k of
                                                                                                                                                                                                                                                Reveal srp1 Refl -> case caApply ca srp ki of
                                                                                                                                                                                                                                                    Reveal srp2 Refl -> case caApply ca rStrictR r of
                                                                                                                                                                                                                                                        Reveal cr Refl -> case caApply ca cr k of
                                                                                                                                                                                                                                                            Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                                                                                                                                                                Reveal cr2 Refl -> case caApply ca cr1 k of
                                                                                                                                                                                                                                                                    Reveal cr11 Refl -> case caApply ca cr1 ki of
                                                                                                                                                                                                                                                                        Reveal cr12 Refl -> case caApply ca cr2 k of
                                                                                                                                                                                                                                                                            Reveal cr21 Refl -> case caApply ca cr2 ki of
                                                                                                                                                                                                                                                                                Reveal cr22 Refl -> case caApply ca witC r of
                                                                                                                                                                                                                                                                                    Reveal wr Refl -> case caApply ca compC r of
                                                                                                                                                                                                                                                                                        Reveal cmpr Refl ->
                                                                                                                                                                                                                                                                                            let eRf = useComp ca rTotF (lRfC r) (useComp ca rSRA (lExC r) (lFst r))
                                                                                                                                                                                                                                                                                                eComp = lCompC r
                                                                                                                                                                                                                                                                                                eRb' = caTrans ca (lRb'C r) (useP1Of k ca cmpr epaf (lFst cmpr) eComp)
                                                                                                                                                                                                                                                                                                eRg = caTrans ca (lRgC r) (useP2Of k s ca cmpr epaf (lSnd cmpr) eComp)
                                                                                                                                                                                                                                                                                                eEy' = useS1 ca pSnd r sv1 (lEy'C r) (useComp ca rSvB (lSvA r) eRb') (lSnd r)
                                                                                                                                                                                                                                                                                                eEz = useComp ca rSRG (lEzC r) eRg
                                                                                                                                                                                                                                                                                                eRg' = useS1 ca ezC r rgB1 (lRg'C r) (useS1 ca ey'C r rgA1 (lRgB r) (useComp ca rRelG (lRgA r) eRg) eEy') eEz
                                                                                                                                                                                                                                                                                                eCr1 = lSR1 r
                                                                                                                                                                                                                                                                                                eCr2 = lSR2 r
                                                                                                                                                                                                                                                                                                ey' = hSvB rb1' r2 rb' rb
                                                                                                                                                                                                                                                                                                ez = hSRG rg1' rg
                                                                                                                                                                                                                                                                                             in case (morA, morB, pairM) of
                                                                                                                                                                                                                                                                                                    _ ->
                                                                                                                                                                                                                                                                                                        MkRTPbEq
                                                                                                                                                                                                                                                                                                            (satX cr11 srp1 (p1Eq k ca cr1 srp eCr1) ex0)
                                                                                                                                                                                                                                                                                                            (satY cr12 srp2 (p2Eq k s ca cr1 srp eCr1) ey0)
                                                                                                                                                                                                                                                                                                            (satF cr21 rtf (caTrans ca (p1Eq k ca cr2 wr eCr2) (caTrans ca (lW1 r) eRf)) rf)
                                                                                                                                                                                                                                                                                                            (satG cr22 resG (caTrans ca (p2Eq k s ca cr2 wr eCr2) (caTrans ca (lW2 r) eRg')) (hRelG rg1' rey' rez rg ey' ez))
                                                                                                                                         in MkRTMor
                                                                                                                                                setW
                                                                                                                                                pbObj
                                                                                                                                                satP
                                                                                                                                                rSLP
                                                                                                                                                hSLP
                                                                                                                                                rStrictR
                                                                                                                                                mkWit
                                                                                                                                                rRel
                                                                                                                                                ( \rf rw rpb rp ew (MkRTPbEq ex ey _ _) ->
                                                                                                                                                    case caApply ca rpb k of
                                                                                                                                                        Reveal rpb1 Refl -> case caApply ca rRelP rf of
                                                                                                                                                            Reveal rp1 Refl -> case caApply ca rp1 rw of
                                                                                                                                                                Reveal rpw Refl -> case caApply ca rpw rpb1 of
                                                                                                                                                                    Reveal res Refl -> case apply2 ca rRel rf rw of
                                                                                                                                                                        Reveal r12 Refl -> case caApply ca r12 rpb of
                                                                                                                                                                            Reveal cr Refl -> case apply2 ca a3 rf rw of
                                                                                                                                                                                Reveal a32 Refl -> case caApply ca a32 rpb of
                                                                                                                                                                                    Reveal a3v Refl ->
                                                                                                                                                                                        let ePf3 = caTrans ca (lPf3 rf rw rpb) (useP1Of k ca a3v rpb (lFst a3v) (l3 rf rw rpb))
                                                                                                                                                                                            eAll = useS3 ca pf3 rf rw rpb rpw (lRel rf rw rpb) (useS3 ca a2 rf rw rpb rp1 (lRpB rf rw rpb) (useB3 ca rRelP (lRpA rf rw rpb) (l1 rf rw rpb)) (l2 rf rw rpb)) ePf3
                                                                                                                                                                                         in satP cr res eAll (hRelP rf rw rpb1 rp ew (MkRTProdEq ex ey))
                                                                                                                                                )
                                                                                                                                                rSv
                                                                                                                                                ( \r1 r2 rp1 rp2 -> case (hSvP r1 r2 rp1 rp2, mkWit r1 rp1) of
                                                                                                                                                    (MkRTProdEq ex12 ey12, MkRTPbEq _ _ rf1 rg1) -> case kiComb k s ca of
                                                                                                                                                        Reveal ki Refl -> case apply2 ca rSvP r1 r2 of
                                                                                                                                                            Reveal svp Refl -> case caApply ca svp k of
                                                                                                                                                                Reveal svp1 Refl -> case caApply ca svp ki of
                                                                                                                                                                    Reveal svp2 Refl -> case caApply ca rStrictR r1 of
                                                                                                                                                                        Reveal sr1 Refl -> case caApply ca sr1 ki of
                                                                                                                                                                            Reveal sr12 Refl -> case caApply ca sr12 k of
                                                                                                                                                                                Reveal sr121 Refl -> case caApply ca sr12 ki of
                                                                                                                                                                                    Reveal sr122 Refl -> case caApply ca witC r1 of
                                                                                                                                                                                        Reveal _ Refl -> case apply2 ca rSv r1 r2 of
                                                                                                                                                                                            Reveal cr Refl -> case caApply ca cr k of
                                                                                                                                                                                                Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                                                                                                    Reveal cr2 Refl -> case caApply ca cr1 k of
                                                                                                                                                                                                        Reveal cr11 Refl -> case caApply ca cr1 ki of
                                                                                                                                                                                                            Reveal cr12 Refl -> case caApply ca cr2 k of
                                                                                                                                                                                                                Reveal cr21 Refl -> case caApply ca cr2 ki of
                                                                                                                                                                                                                    Reveal cr22 Refl ->
                                                                                                                                                                                                                        let eCr1 = lSv1 r1 r2
                                                                                                                                                                                                                            eW = caTrans ca (lSv2 r1 r2) (useB2 ca witC (lW1C r1 r2) (lb1 r1 r2))
                                                                                                                                                                                                                            eW2 = caTrans ca eW (caSym ca sr12 (lSR2 r1))
                                                                                                                                                                                                                         in MkRTPbEq
                                                                                                                                                                                                                                (satX cr11 svp1 (p1Eq k ca cr1 svp eCr1) ex12)
                                                                                                                                                                                                                                (satY cr12 svp2 (p2Eq k s ca cr1 svp eCr1) ey12)
                                                                                                                                                                                                                                (satF cr21 sr121 (p1Eq k ca cr2 sr12 eW2) rf1)
                                                                                                                                                                                                                                (satG cr22 sr122 (p2Eq k s ca cr2 sr12 eW2) rg1)
                                                                                                                                                )
                                                                                                                                                rTotP
                                                                                                                                                hTotP

-- | First pullback beta law: @p1 . factor A B = A@.
rtPbBeta1 ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (w :: Type)
        (eqW :: w -> w -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> a -> Type)
        (z :: Type)
        (eqZ :: z -> z -> a -> Type)
        (relF :: x -> z -> a -> Type)
        (relG :: y -> z -> a -> Type)
        (relA :: w -> x -> a -> Type)
        (relB :: w -> y -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTMor a app eqv x eqX z eqZ relF ->
    RTMor a app eqv y eqY z eqZ relG ->
    RTMor a app eqv w eqW x eqX relA ->
    RTMor a app eqv w eqW y eqY relB ->
    RTMorEq a app w z (RTComp a app k s w x z relA relF) (RTComp a app k s w y z relB relG) ->
    RTMorEq a app w x (RTComp a app k s w (RTPair x y) x (RTPairRel a app k s w x y relA relB) (RTPbP1Rel a app k s x y z eqX eqY relF relG)) relA
rtPbBeta1 k s ca morF morG morA@(MkRTMor _ _ satA rSLA hSLA _ _ rRelA hRelA _ _ _ _) morB eqSq =
    case mkPairOps k s ca of
        po@(MkPairOps _ _ pFst lFst pSnd lSnd _ _ _) ->
            let lhs = compRT k s ca (rtPbFactorMor k s ca morF morG morA morB eqSq) (rtPbP1Mor k s ca morF morG)
             in case mkCompC k s ca pFst pFst of
                    MkCompC p11 lP11 -> case mkCompC k s ca pFst pSnd of
                        MkCompC p21 lP21 -> case mkCompC k s ca pFst p21 of
                            MkCompC p211 lP211 -> case mkCompC k s ca rSLA p11 of
                                MkCompC slC lSlC -> case mkCompC k s ca rRelA p11 of
                                    MkCompC r1C lR1C -> case mkS1C s ca r1C slC of
                                        MkS1C r2C lR2C -> case mkS1C s ca r2C p211 of
                                            MkS1C eLR lELR ->
                                                rtMorEqFromLeft
                                                    k
                                                    s
                                                    ca
                                                    lhs
                                                    morA
                                                    eLR
                                                    ( \r (MkRTComp (MkRTPairRel ra _) (MkRTPbP1Rel ex _ _ _)) ->
                                                        case kiComb k s ca of
                                                            Reveal ki Refl -> case caApply ca r k of
                                                                Reveal r1 Refl -> case caApply ca r ki of
                                                                    Reveal r2 Refl -> case caApply ca r1 k of
                                                                        Reveal r11 Refl -> case caApply ca r2 k of
                                                                            Reveal r21 Refl -> case caApply ca r21 k of
                                                                                Reveal r211 Refl -> case caApply ca rSLA r11 of
                                                                                    Reveal rw Refl -> case caApply ca rRelA r11 of
                                                                                        Reveal ra1 Refl -> case caApply ca ra1 rw of
                                                                                            Reveal raw Refl -> case caApply ca raw r211 of
                                                                                                Reveal res Refl -> case caApply ca eLR r of
                                                                                                    Reveal cr Refl -> case caApply ca p21 r of
                                                                                                        Reveal p21r Refl ->
                                                                                                            let e11 = caTrans ca (useComp ca pFst (lP11 r) (lFst r)) (lFst r1)
                                                                                                                e21 = caTrans ca (useComp ca pFst (lP21 r) (lSnd r)) (lFst r2)
                                                                                                                e211 = caTrans ca (lP211 r) (useP1Of k ca p21r r21 (lFst p21r) e21)
                                                                                                                eSl = useComp ca rSLA (lSlC r) e11
                                                                                                                eR1 = useComp ca rRelA (lR1C r) e11
                                                                                                                eR2 = useS1 ca slC r ra1 (lR2C r) eR1 eSl
                                                                                                                eAll = useS1 ca p211 r raw (lELR r) eR2 e211
                                                                                                             in case po of
                                                                                                                    _ -> satA cr res eAll (hRelA r11 rw r211 ra (hSLA r11 ra) ex)
                                                    )

-- | Second pullback beta law: @p2 . factor A B = B@.
rtPbBeta2 ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (w :: Type)
        (eqW :: w -> w -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> a -> Type)
        (z :: Type)
        (eqZ :: z -> z -> a -> Type)
        (relF :: x -> z -> a -> Type)
        (relG :: y -> z -> a -> Type)
        (relA :: w -> x -> a -> Type)
        (relB :: w -> y -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTMor a app eqv x eqX z eqZ relF ->
    RTMor a app eqv y eqY z eqZ relG ->
    RTMor a app eqv w eqW x eqX relA ->
    RTMor a app eqv w eqW y eqY relB ->
    RTMorEq a app w z (RTComp a app k s w x z relA relF) (RTComp a app k s w y z relB relG) ->
    RTMorEq a app w y (RTComp a app k s w (RTPair x y) y (RTPairRel a app k s w x y relA relB) (RTPbP2Rel a app k s x y z eqX eqY relF relG)) relB
rtPbBeta2 k s ca morF morG morA morB@(MkRTMor _ _ satB rSLB hSLB _ _ rRelB hRelB _ _ _ _) eqSq =
    case mkPairOps k s ca of
        po@(MkPairOps _ _ pFst lFst pSnd lSnd _ _ _) ->
            let lhs = compRT k s ca (rtPbFactorMor k s ca morF morG morA morB eqSq) (rtPbP2Mor k s ca morF morG)
             in case mkCompC k s ca pSnd pFst of
                    MkCompC p12 lP12 -> case mkCompC k s ca pFst pSnd of
                        MkCompC p21 lP21 -> case mkCompC k s ca pSnd p21 of
                            MkCompC p212 lP212 -> case mkCompC k s ca rSLB p12 of
                                MkCompC slC lSlC -> case mkCompC k s ca rRelB p12 of
                                    MkCompC r1C lR1C -> case mkS1C s ca r1C slC of
                                        MkS1C r2C lR2C -> case mkS1C s ca r2C p212 of
                                            MkS1C eLR lELR ->
                                                rtMorEqFromLeft
                                                    k
                                                    s
                                                    ca
                                                    lhs
                                                    morB
                                                    eLR
                                                    ( \r (MkRTComp (MkRTPairRel _ rb) (MkRTPbP2Rel _ ey _ _)) ->
                                                        case kiComb k s ca of
                                                            Reveal ki Refl -> case caApply ca r k of
                                                                Reveal r1 Refl -> case caApply ca r ki of
                                                                    Reveal r2 Refl -> case caApply ca r1 ki of
                                                                        Reveal r12 Refl -> case caApply ca r2 k of
                                                                            Reveal r21 Refl -> case caApply ca r21 ki of
                                                                                Reveal r212 Refl -> case caApply ca rSLB r12 of
                                                                                    Reveal rw Refl -> case caApply ca rRelB r12 of
                                                                                        Reveal rb1 Refl -> case caApply ca rb1 rw of
                                                                                            Reveal rbw Refl -> case caApply ca rbw r212 of
                                                                                                Reveal res Refl -> case caApply ca eLR r of
                                                                                                    Reveal cr Refl -> case caApply ca p21 r of
                                                                                                        Reveal p21r Refl ->
                                                                                                            let e12 = caTrans ca (useComp ca pSnd (lP12 r) (lFst r)) (lSnd r1)
                                                                                                                e21 = caTrans ca (useComp ca pFst (lP21 r) (lSnd r)) (lFst r2)
                                                                                                                e212 = caTrans ca (lP212 r) (useP2Of k s ca p21r r21 (lSnd p21r) e21)
                                                                                                                eSl = useComp ca rSLB (lSlC r) e12
                                                                                                                eR1 = useComp ca rRelB (lR1C r) e12
                                                                                                                eR2 = useS1 ca slC r rb1 (lR2C r) eR1 eSl
                                                                                                                eAll = useS1 ca p212 r rbw (lELR r) eR2 e212
                                                                                                             in case po of
                                                                                                                    _ -> satB cr res eAll (hRelB r12 rw r212 rb (hSLB r12 rb) ey)
                                                    )

-- | Pullback uniqueness: if @p1 . K = A@ and @p2 . K = B@, then @K = factor A B@.
rtPbUnique ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (w :: Type)
        (eqW :: w -> w -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> a -> Type)
        (z :: Type)
        (eqZ :: z -> z -> a -> Type)
        (relF :: x -> z -> a -> Type)
        (relG :: y -> z -> a -> Type)
        (relA :: w -> x -> a -> Type)
        (relB :: w -> y -> a -> Type)
        (relK :: w -> RTPair x y -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTMor a app eqv x eqX z eqZ relF ->
    RTMor a app eqv y eqY z eqZ relG ->
    RTMor a app eqv w eqW x eqX relA ->
    RTMor a app eqv w eqW y eqY relB ->
    RTMorEq a app w z (RTComp a app k s w x z relA relF) (RTComp a app k s w y z relB relG) ->
    RTMor a app eqv w eqW (RTPair x y) (RTPbEq a app k s x y z eqX eqY relF relG) relK ->
    RTMorEq a app w x (RTComp a app k s w (RTPair x y) x relK (RTPbP1Rel a app k s x y z eqX eqY relF relG)) relA ->
    RTMorEq a app w y (RTComp a app k s w (RTPair x y) y relK (RTPbP2Rel a app k s x y z eqX eqY relF relG)) relB ->
    RTMorEq a app w (RTPair x y) relK (RTPairRel a app k s w x y relA relB)
rtPbUnique
    k
    s
    ca
    morF@(MkRTMor (MkRTSet satX _ _ _ _) _ satF _ _ _ _ _ _ _ _ _ _)
    morG@(MkRTMor (MkRTSet satY _ _ _ _) _ satG _ _ _ _ _ _ _ _ _ _)
    morA@(MkRTMor _ _ satA _ _ _ _ _ _ _ _ _ _)
    morB@(MkRTMor _ _ satB _ _ _ _ _ _ _ _ _ _)
    eqSq
    morK@(MkRTMor _ _ satK _ _ rSRK hSRK _ _ _ _ _ _)
    (MkRTMorEq eA hA _ _)
    (MkRTMorEq eB hB _ _) =
        case mkPairOps k s ca of
            po@(MkPairOps ic lawI _ _ _ _ _ _ _) ->
                let facM = rtPbFactorMor k s ca morF morG morA morB eqSq
                 in case mkFork1C k s ca po ic rSRK of
                        MkFork1C pairK lK1 lK2 -> case mkCompC k s ca eA pairK of
                            MkCompC aC lAC -> case mkCompC k s ca eB pairK of
                                MkCompC bC lBC -> case mkFork1C k s ca po aC bC of
                                    MkFork1C eLR lE1 lE2 ->
                                        rtMorEqFromLeft
                                            k
                                            s
                                            ca
                                            morK
                                            facM
                                            eLR
                                            ( \r rk -> case hSRK r rk of
                                                MkRTPbEq ex ey rf rg -> case kiComb k s ca of
                                                    Reveal ki Refl -> case caApply ca rSRK r of
                                                        Reveal pbr Refl -> case caApply ca pbr k of
                                                            Reveal pbr1 Refl -> case caApply ca pbr ki of
                                                                Reveal pbr2 Refl -> case caApply ca pbr1 k of
                                                                    Reveal pbr11 Refl -> case caApply ca pbr1 ki of
                                                                        Reveal pbr12 Refl -> case caApply ca pbr2 k of
                                                                            Reveal pbr21 Refl -> case caApply ca pbr2 ki of
                                                                                Reveal pbr22 Refl -> case caApply ca pairK r of
                                                                                    Reveal pk Refl -> case caApply ca pk k of
                                                                                        Reveal pk1 Refl -> case caApply ca pk ki of
                                                                                            Reveal pk2 Refl -> case caApply ca pk2 k of
                                                                                                Reveal pk21 Refl -> case caApply ca pk2 ki of
                                                                                                    Reveal pk22 Refl -> case caApply ca pk21 k of
                                                                                                        Reveal pk211 Refl -> case caApply ca pk21 ki of
                                                                                                            Reveal pk212 Refl -> case caApply ca pk22 k of
                                                                                                                Reveal pk221 Refl -> case caApply ca pk22 ki of
                                                                                                                    Reveal pk222 Refl -> case caApply ca eA pk of
                                                                                                                        Reveal ra' Refl -> case caApply ca eB pk of
                                                                                                                            Reveal rb' Refl -> case caApply ca eLR r of
                                                                                                                                Reveal cr Refl -> case caApply ca cr k of
                                                                                                                                    Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                                        Reveal cr2 Refl ->
                                                                                                                                            let rk' = satK pk1 r (caTrans ca (lK1 r) (lawI r)) rk
                                                                                                                                                ePk2 = lK2 r
                                                                                                                                                e21 = p1Eq k ca pk2 pbr ePk2
                                                                                                                                                e22 = p2Eq k s ca pk2 pbr ePk2
                                                                                                                                                ex' = satX pk211 pbr11 (p1Eq k ca pk21 pbr1 e21) ex
                                                                                                                                                ey' = satY pk212 pbr12 (p2Eq k s ca pk21 pbr1 e21) ey
                                                                                                                                                rf' = satF pk221 pbr21 (p1Eq k ca pk22 pbr2 e22) rf
                                                                                                                                                rg' = satG pk222 pbr22 (p2Eq k s ca pk22 pbr2 e22) rg
                                                                                                                                             in MkRTPairRel
                                                                                                                                                    (satA cr1 ra' (caTrans ca (lE1 r) (lAC r)) (hA pk (MkRTComp rk' (MkRTPbP1Rel ex' ey' rf' rg'))))
                                                                                                                                                    (satB cr2 rb' (caTrans ca (lE2 r) (lBC r)) (hB pk (MkRTComp rk' (MkRTPbP2Rel ex' ey' rf' rg'))))
                                            )

-- ---------------------------------------------------------------------------
-- 8. Monomorphisms and constructive kernel-pair injectivity
-- ---------------------------------------------------------------------------

-- | Monomorphism witness in @RT(A)@.
type RTIsMono ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    (a -> a -> Type) ->
    a ->
    a ->
    forall (sTy :: Type) ->
    forall (x :: Type) ->
    (sTy -> sTy -> a -> Type) ->
    (x -> x -> a -> Type) ->
    (sTy -> x -> a -> Type) ->
    Type
data RTIsMono a app eqv k s sTy x eqS eqX relM where
    MkRTIsMono ::
        forall
            (a :: Type)
            {m :: Matchability}
            (app :: a %m -> a %m -> a)
            (eqv :: a -> a -> Type)
            (k :: a)
            (s :: a)
            (sTy :: Type)
            (x :: Type)
            (eqS :: sTy -> sTy -> a -> Type)
            (eqX :: x -> x -> a -> Type)
            (relM :: sTy -> x -> a -> Type).
        ( forall (z :: Type) (eqZ :: z -> z -> a -> Type) (relF :: z -> sTy -> a -> Type) (relG :: z -> sTy -> a -> Type).
          RTSet a app eqv z eqZ ->
          RTMor a app eqv z eqZ sTy eqS relF ->
          RTMor a app eqv z eqZ sTy eqS relG ->
          RTMorEq a app z x (RTComp a app k s z sTy x relF relM) (RTComp a app k s z sTy x relG relM) ->
          RTMorEq a app z sTy relF relG
        ) ->
        RTIsMono a app eqv k s sTy x eqS eqX relM

-- | Uniform tracked injectivity of a morphism @m : S -> X@.
type RTTrackedInj ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    forall (sTy :: Type) ->
    forall (x :: Type) ->
    (sTy -> sTy -> a -> Type) ->
    (sTy -> x -> a -> Type) ->
    Type
data RTTrackedInj a app sTy x eqS relM where
    MkRTTrackedInj ::
        forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (sTy :: Type) (x :: Type) (eqS :: sTy -> sTy -> a -> Type) (relM :: sTy -> x -> a -> Type).
        foreach (rinj :: a) ->
        (forall {s1 :: sTy} {s2 :: sTy} {v :: x}. foreach (r1 :: a) (r2 :: a) -> relM s1 v r1 -> relM s2 v r2 -> eqS s1 s2 (app (app rinj r1) r2)) ->
        RTTrackedInj a app sTy x eqS relM

{- | Every monomorphism in @RT(A)@ is uniformly tracked injective.
Constructed by applying 'RTIsMono' to the projections of the kernel pair @Pb(m, m)@.
-}
rtMonoToInj ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (sTy :: Type)
        (eqS :: sTy -> sTy -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> a -> Type)
        (relM :: sTy -> x -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTMor a app eqv sTy eqS x eqX relM ->
    RTIsMono a app eqv k s sTy x eqS eqX relM ->
    RTTrackedInj a app sTy x eqS relM
rtMonoToInj k s ca morM@(MkRTMor (MkRTSet satS rsymS hsymS _ _) _ satM rSLM hSLM _ _ _ _ _ _ _ _) (MkRTIsMono cancel) =
    case mkPairOps k s ca of
        po@(MkPairOps _ _ pFst lFst pSnd lSnd _ _ _) ->
            let kpObj = rtPbObj k s ca morM morM
                p1M = rtPbP1Mor k s ca morM morM
                p2M = rtPbP2Mor k s ca morM morM
                sq = rtPbSquare k s ca morM morM
             in case cancel kpObj p1M p2M sq of
                    MkRTMorEq eP hP _ _ ->
                        case mkArg21C k ca of
                            MkArg21C b1 lb1 -> case mkArg22C k s ca of
                                MkArg22C b2 lb2 -> case mkB2C k s ca rSLM b1 of
                                    MkB2C sl1 lSl1 -> case mkB2C k s ca rSLM b2 of
                                        MkB2C sl2 lSl2 -> case mkFork2C k s ca po sl1 sl2 of
                                            MkFork2C eq12 lEq1 lEq2 -> case mkFork2C k s ca po b1 b2 of
                                                MkFork2C m12 lM1 lM2 -> case mkFork2C k s ca po eq12 m12 of
                                                    MkFork2C p1Arg lArg1 lArg2 -> case mkB2C k s ca eP p1Arg of
                                                        MkB2C p2Res lP2Res -> case mkB2C k s ca pFst p2Res of
                                                            MkB2C p21 lP21 -> case mkB2C k s ca pSnd p21 of
                                                                MkB2C eq21 lEq21 -> case mkB2C k s ca rsymS eq21 of
                                                                    MkB2C rinj lRinj ->
                                                                        MkRTTrackedInj
                                                                            rinj
                                                                            ( \r1 r2 rm1 rm2 ->
                                                                                case kiComb k s ca of
                                                                                    Reveal ki Refl -> case caApply ca rSLM r1 of
                                                                                        Reveal es1 Refl -> case caApply ca rSLM r2 of
                                                                                            Reveal es2 Refl -> case apply2 ca eq12 r1 r2 of
                                                                                                Reveal eq12v Refl -> case apply2 ca m12 r1 r2 of
                                                                                                    Reveal m12v Refl -> case apply2 ca p1Arg r1 r2 of
                                                                                                        Reveal arg Refl -> case caApply ca arg k of
                                                                                                            Reveal arg1 Refl -> case caApply ca arg ki of
                                                                                                                Reveal arg2 Refl -> case caApply ca arg1 k of
                                                                                                                    Reveal arg11 Refl -> case caApply ca arg1 ki of
                                                                                                                        Reveal arg12 Refl -> case caApply ca arg2 k of
                                                                                                                            Reveal arg21 Refl -> case caApply ca arg2 ki of
                                                                                                                                Reveal arg22 Refl ->
                                                                                                                                    let eArg1 = lArg1 r1 r2
                                                                                                                                        eArg2 = lArg2 r1 r2
                                                                                                                                        p1Wit =
                                                                                                                                            MkRTPbP1Rel
                                                                                                                                                (satS arg11 es1 (caTrans ca (p1Eq k ca arg1 eq12v eArg1) (caTrans ca (lEq1 r1 r2) (useB2 ca rSLM (lSl1 r1 r2) (lb1 r1 r2)))) (hSLM r1 rm1))
                                                                                                                                                (satS arg12 es2 (caTrans ca (p2Eq k s ca arg1 eq12v eArg1) (caTrans ca (lEq2 r1 r2) (useB2 ca rSLM (lSl2 r1 r2) (lb2 r1 r2)))) (hSLM r2 rm2))
                                                                                                                                                (satM arg21 r1 (caTrans ca (p1Eq k ca arg2 m12v eArg2) (caTrans ca (lM1 r1 r2) (lb1 r1 r2))) rm1)
                                                                                                                                                (satM arg22 r2 (caTrans ca (p2Eq k s ca arg2 m12v eArg2) (caTrans ca (lM2 r1 r2) (lb2 r1 r2))) rm2)
                                                                                                                                     in case hP arg p1Wit of
                                                                                                                                            MkRTPbP2Rel _ eqS21 _ _ -> case caApply ca eP arg of
                                                                                                                                                Reveal epv Refl -> case caApply ca epv k of
                                                                                                                                                    Reveal epv1 Refl -> case caApply ca epv1 ki of
                                                                                                                                                        Reveal epv12 Refl -> case caApply ca rsymS epv12 of
                                                                                                                                                            Reveal res Refl -> case apply2 ca rinj r1 r2 of
                                                                                                                                                                Reveal cr Refl -> case apply2 ca p2Res r1 r2 of
                                                                                                                                                                    Reveal p2rv Refl -> case apply2 ca p21 r1 r2 of
                                                                                                                                                                        Reveal p21v Refl ->
                                                                                                                                                                            let eP2 = lP2Res r1 r2
                                                                                                                                                                                eP21 = caTrans ca (lP21 r1 r2) (useP1Of k ca p2rv epv (lFst p2rv) eP2)
                                                                                                                                                                                eEq21 = caTrans ca (lEq21 r1 r2) (useP2Of k s ca p21v epv1 (lSnd p21v) eP21)
                                                                                                                                                                                eAll = useB2 ca rsymS (lRinj r1 r2) eEq21
                                                                                                                                                                             in satS cr res eAll (hsymS epv12 eqS21)
                                                                            )

-- | Converse: uniform tracked injectivity implies 'RTIsMono'.
rtInjToMono ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (sTy :: Type)
        (eqS :: sTy -> sTy -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> a -> Type)
        (relM :: sTy -> x -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTMor a app eqv sTy eqS x eqX relM ->
    RTTrackedInj a app sTy x eqS relM ->
    RTIsMono a app eqv k s sTy x eqS eqX relM
rtInjToMono k s ca (MkRTMor (MkRTSet _ rsymS hsymS _ _) _ satM _ _ _ _ _ _ _ _ rTotM hTotM) (MkRTTrackedInj rinj hinj) =
    case mkPairOps k s ca of
        po@(MkPairOps ic lawI pFst lFst pSnd lSnd _ _ _) ->
            MkRTIsMono
                ( \_ morF@(MkRTMor _ _ satF _ _ rSRF hSRF _ _ _ _ _ _) morG@(MkRTMor _ _ satG rSLG hSLG _ _ rRelG hRelG _ _ _ _) (MkRTMorEq eFG hFG _ _) ->
                    case mkCompC k s ca rTotM rSRF of
                        MkCompC rmC lRmC -> case mkFork1C k s ca po ic rmC of
                            MkFork1C compArg lCA1 lCA2 -> case mkCompC k s ca eFG compArg of
                                MkCompC gComp lGC -> case mkCompC k s ca pFst gComp of
                                    MkCompC rgC lRgC -> case mkCompC k s ca pSnd gComp of
                                        MkCompC rm2C lRm2C -> case mkCompC k s ca rSLG rgC of
                                            MkCompC ezC lEzC -> case mkCompC k s ca rinj rm2C of
                                                MkCompC injA lInjA -> case mkS1C s ca injA rmC of
                                                    MkS1C eqS21 lEqS21 -> case mkCompC k s ca rRelG rgC of
                                                        MkCompC rgA lRgA -> case mkS1C s ca rgA ezC of
                                                            MkS1C rgB lRgB -> case mkS1C s ca rgB eqS21 of
                                                                MkS1C eLR lELR ->
                                                                    let _ = (rsymS, hsymS)
                                                                     in rtMorEqFromLeft
                                                                            k
                                                                            s
                                                                            ca
                                                                            morF
                                                                            morG
                                                                            eLR
                                                                            ( \r rf -> case kiComb k s ca of
                                                                                Reveal ki Refl -> case caApply ca rSRF r of
                                                                                    Reveal es1 Refl -> case hTotM es1 (hSRF r rf) of
                                                                                        MkSomeRel rm1 -> case caApply ca rTotM es1 of
                                                                                            Reveal rtm Refl -> case caApply ca compArg r of
                                                                                                Reveal carg Refl -> case caApply ca carg k of
                                                                                                    Reveal c1 Refl -> case caApply ca carg ki of
                                                                                                        Reveal c2 Refl ->
                                                                                                            let rf1 = satF c1 r (caTrans ca (lCA1 r) (lawI r)) rf
                                                                                                                rm1' = satM c2 rtm (caTrans ca (lCA2 r) (lRmC r)) rm1
                                                                                                             in case hFG carg (MkRTComp rf1 rm1') of
                                                                                                                    MkRTComp rg rm2 -> case caApply ca eFG carg of
                                                                                                                        Reveal ec Refl -> case caApply ca ec k of
                                                                                                                            Reveal ec1 Refl -> case caApply ca ec ki of
                                                                                                                                Reveal ec2 Refl -> case caApply ca rSLG ec1 of
                                                                                                                                    Reveal ezv Refl -> case caApply ca rinj ec2 of
                                                                                                                                        Reveal inja1 Refl -> case caApply ca inja1 rtm of
                                                                                                                                            Reveal es21 Refl -> case caApply ca rRelG ec1 of
                                                                                                                                                Reveal rgA1 Refl -> case caApply ca rgA1 ezv of
                                                                                                                                                    Reveal rgB1 Refl -> case caApply ca rgB1 es21 of
                                                                                                                                                        Reveal res Refl -> case caApply ca eLR r of
                                                                                                                                                            Reveal cr Refl -> case caApply ca gComp r of
                                                                                                                                                                Reveal gcr Refl ->
                                                                                                                                                                    let eGC = lGC r
                                                                                                                                                                        eRg = caTrans ca (lRgC r) (useP1Of k ca gcr ec (lFst gcr) eGC)
                                                                                                                                                                        eRm2 = caTrans ca (lRm2C r) (useP2Of k s ca gcr ec (lSnd gcr) eGC)
                                                                                                                                                                        eEz = useComp ca rSLG (lEzC r) eRg
                                                                                                                                                                        eEs21 = useS1 ca rmC r inja1 (lEqS21 r) (useComp ca rinj (lInjA r) eRm2) (lRmC r)
                                                                                                                                                                        eAll = useS1 ca eqS21 r rgB1 (lELR r) (useS1 ca ezC r rgA1 (lRgB r) (useComp ca rRelG (lRgA r) eRg) eEz) eEs21
                                                                                                                                                                     in satG cr res eAll (hRelG ec1 ezv es21 rg (hSLG ec1 rg) (hinj ec2 rtm rm2 rm1))
                                                                            )
                )

-- | Every equalizer inclusion @incl : Eq(F, G) -> X@ is a monomorphism.
rtEqInclIsMono ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> a -> Type)
        (relF :: x -> y -> a -> Type)
        (relG :: x -> y -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTMor a app eqv x eqX y eqY relF ->
    RTMor a app eqv x eqX y eqY relG ->
    RTIsMono a app eqv k s x x (RTEqObjEq a app k s x y eqX relF relG) eqX (RTEqObjEq a app k s x y eqX relF relG)
rtEqInclIsMono k s ca morF@(MkRTMor (MkRTSet satX rsymX hsymX rtrX htrX) _ satF _ _ _ _ _ _ _ _ _ _) morG@(MkRTMor _ _ satG _ _ _ _ _ _ _ _ _ _) =
    case mkPairOps k s ca of
        po@(MkPairOps _ _ pFst lFst pSnd lSnd _ _ _) ->
            let incl = rtEqInclMor k s ca morF morG
             in case mkArg21C k ca of
                    MkArg21C b1 lb1 -> case mkArg22C k s ca of
                        MkArg22C b2 lb2 -> case mkB2C k s ca pFst b1 of
                            MkB2C bf1 lBf1 -> case mkB2C k s ca pFst b2 of
                                MkB2C bf2 lBf2 -> case mkB2C k s ca pSnd b1 of
                                    MkB2C bs1 lBs1 -> case mkB2C k s ca rsymX bf2 of
                                        MkB2C s2 lS2 -> case mkB2C k s ca rtrX bf1 of
                                            MkB2C t1 lT1 -> case mkS2C k s ca t1 s2 of
                                                MkS2C ex12 lEx12 -> case mkFork2C k s ca po ex12 bs1 of
                                                    MkFork2C rinj lR1 lR2 ->
                                                        rtInjToMono
                                                            k
                                                            s
                                                            ca
                                                            incl
                                                            ( MkRTTrackedInj
                                                                rinj
                                                                ( \r1 r2 (MkRTEqObjEq ex1 rf1 rg1) (MkRTEqObjEq ex2 _ _) ->
                                                                    case kiComb k s ca of
                                                                        Reveal ki Refl -> case caApply ca r1 k of
                                                                            Reveal r11 Refl -> case caApply ca r1 ki of
                                                                                Reveal r12 Refl -> case caApply ca r12 k of
                                                                                    Reveal r121 Refl -> case caApply ca r12 ki of
                                                                                        Reveal r122 Refl -> case caApply ca r2 k of
                                                                                            Reveal r21 Refl -> case caApply ca rsymX r21 of
                                                                                                Reveal sr2 Refl -> case caApply ca rtrX r11 of
                                                                                                    Reveal tr1 Refl -> case caApply ca tr1 sr2 of
                                                                                                        Reveal resX Refl -> case apply2 ca rinj r1 r2 of
                                                                                                            Reveal cr Refl -> case caApply ca cr k of
                                                                                                                Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                    Reveal cr2 Refl -> case caApply ca cr2 k of
                                                                                                                        Reveal cr21 Refl -> case caApply ca cr2 ki of
                                                                                                                            Reveal cr22 Refl -> case apply2 ca b1 r1 r2 of
                                                                                                                                Reveal b1v Refl -> case apply2 ca b2 r1 r2 of
                                                                                                                                    Reveal b2v Refl ->
                                                                                                                                        let eF1 = caTrans ca (lBf1 r1 r2) (useP1Of k ca b1v r1 (lFst b1v) (lb1 r1 r2))
                                                                                                                                            eF2 = caTrans ca (lBf2 r1 r2) (useP1Of k ca b2v r2 (lFst b2v) (lb2 r1 r2))
                                                                                                                                            eS1 = caTrans ca (lBs1 r1 r2) (useP2Of k s ca b1v r1 (lSnd b1v) (lb1 r1 r2))
                                                                                                                                            eX = useS2 ca s2 r1 r2 tr1 (lEx12 r1 r2) (useB2 ca rtrX (lT1 r1 r2) eF1) (useB2 ca rsymX (lS2 r1 r2) eF2)
                                                                                                                                            eCr2 = caTrans ca (lR2 r1 r2) eS1
                                                                                                                                         in MkRTEqObjEq
                                                                                                                                                (satX cr1 resX (caTrans ca (lR1 r1 r2) eX) (htrX r11 sr2 ex1 (hsymX r21 ex2)))
                                                                                                                                                (satF cr21 r121 (p1Eq k ca cr2 r12 eCr2) rf1)
                                                                                                                                                (satG cr22 r122 (p2Eq k s ca cr2 r12 eCr2) rg1)
                                                                )
                                                            )

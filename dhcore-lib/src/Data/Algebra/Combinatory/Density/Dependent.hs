{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Wall -Werror -Werror=incomplete-patterns #-}

{- | Computational density of applicative morphisms via Johnstone's criterion
(Slice 14g, Part 2).

Includes:

  * Johnstone's density criterion ('DenseFiber', 'CompDenseBy', 'CompDense').
  * Closure under identity ('idCompDense') and composition ('compCompDense').
  * Density of every left adjoint applicative morphism ('adjunctionCompDense').
  * Concrete compiler instance: lowering from the MicroHs combinator term model
    to the @{S, K}@ algebra is computationally dense ('skLoweringDense').

See Note [Johnstone's computational density criterion].
-}
module Data.Algebra.Combinatory.Density.Dependent (
    -- * Johnstone's density criterion
    DenseFiber (..),
    CompDenseBy (..),
    CompDense,

    -- * Closure properties and adjunction criterion
    idCompDense,
    compCompDense,
    adjunctionCompDense,

    -- * Concrete compiler instance
    skLoweringDense,
) where

import Data.Algebra.Combinatory.Dependent (IsCombinatoryAlgebra (..))
import Data.Algebra.Combinatory.Lowering.Dependent (SKEq, skIsCombinatoryAlgebra, skLoweringAdjunction)
import Data.Algebra.Combinatory.Morphism.Dependent (
    AMLeBy (..),
    AMRealizer (..),
    ApplicativeMorphism (..),
    CombAdjunction (..),
    CompRel (..),
    Exists (..),
 )
import Data.Combinator.Dependent (CombTerm (..))
import Data.Kind (Type)
import Data.Type.Equality.Dependent (Inspect (..), Matchability, (:~:) (Refl))

{- Note [Johnstone's computational density criterion]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Hofstra and van Oosten (2003, "Ordered partial combinatory algebras") defined
computational density to characterize the applicative morphisms @gamma : A -> B@
whose induced functor @RT(gamma) : RT(A) -> RT(B)@ has a right adjoint and
therefore forms the inverse image of a geometric morphism @RT(B) -> RT(A)@.

Johnstone (2013, "Geometric morphisms of realizability toposes", TAC 27(14),
Lemma 2.5) simplified this condition. Faber and van Oosten (2014, "More on
geometric morphisms between realizability toposes", arXiv:1408.3984, section
1.3) state the criterion and its consequences:

  * Theorem 1.5: an applicative morphism @gamma : A -> B@ induces a geometric
    morphism @RT(B) -> RT(A)@ with inverse image @RT(gamma)@ if and only if
    @gamma@ is computationally dense.
  * Theorem 1.6 (Johnstone): @gamma : A -> B@ is computationally dense if and
    only if there exist an element @r@ in @B@ and a function @g : B -> A@ such
    that for every @u@ in @B@ and every @b'@ in @gamma(g(u))@, @r b' = u@.
  * Corollary 1.12: if @gamma@ has a right adjoint @delta@ in the preorder-
    enriched category of combinatory algebras (@gamma -| delta@), then @gamma@
    is computationally dense and the induced geometric morphism is regular.

Our combinatory algebras are total setoids (no definedness premises, equality
up to @eqB@). We represent Johnstone's witness without an existential inside a
matchability-polymorphic datatype (see Note [Existentials in applicative
morphisms] in "Data.Algebra.Combinatory.Morphism.Dependent"): 'DenseFiber'
indexes by the chosen @a0 :: a@, 'CompDenseBy' indexes by the decoder @r :: b@,
and 'CompDense' wraps 'CompDenseBy' in 'Exists'.

For a left adjoint @gamma -| delta@ ('CombAdjunction'), the counit
@delta ; gamma <= id_B@ supplies the decoder @r :: b@, and totality of @delta@
supplies a preimage @a0@ in @delta(u)@ for each @u :: b@ ('adjunctionCompDense').
Applying this to 'skLoweringAdjunction' proves 'skLoweringDense': lowering from
the MicroHs combinator term model to the @{S, K}@ algebra is computationally
dense. "Data.Realizability.Topos.Geometric.Dependent" turns any 'CompDense'
witness into a geometric morphism @RT(B) -> RT(A)@.
-}

-- ---------------------------------------------------------------------------
-- 1. Johnstone's density criterion
-- ---------------------------------------------------------------------------

{- | Fiber witness for Johnstone's density criterion at target element @u@:
every @b'@ in @gamma(a0)@ is decoded back to @u@ by @r@.
See Note [Johnstone's computational density criterion].
-}
type DenseFiber ::
    forall (a :: Type) (b :: Type) ->
    forall {n :: Matchability}.
    (b %n -> b %n -> b) ->
    (b -> b -> Type) ->
    (a -> b -> Type) ->
    b ->
    b ->
    a ->
    Type
data DenseFiber a b appB eqB gamma r u a0 where
    MkDenseFiber ::
        forall
            (a :: Type)
            (b :: Type)
            {n :: Matchability}
            (appB :: b %n -> b %n -> b)
            (eqB :: b -> b -> Type)
            (gamma :: a -> b -> Type)
            (r :: b)
            (u :: b)
            (a0 :: a).
        (foreach (b' :: b) -> gamma a0 b' -> eqB (appB r b') u) ->
        DenseFiber a b appB eqB gamma r u a0

{- | Johnstone's computational density witness indexed by its decoder @r :: b@:
every @u :: b@ has some preimage @a0 :: a@ in 'DenseFiber'.
See Note [Johnstone's computational density criterion].
-}
type CompDenseBy ::
    forall (a :: Type) (b :: Type) ->
    forall {n :: Matchability}.
    (b %n -> b %n -> b) ->
    (b -> b -> Type) ->
    (a -> b -> Type) ->
    b ->
    Type
data CompDenseBy a b appB eqB gamma r where
    MkCompDenseBy ::
        forall
            (a :: Type)
            (b :: Type)
            {n :: Matchability}
            (appB :: b %n -> b %n -> b)
            (eqB :: b -> b -> Type)
            (gamma :: a -> b -> Type)
            (r :: b).
        (foreach (u :: b) -> Exists (DenseFiber a b appB eqB gamma r u)) ->
        CompDenseBy a b appB eqB gamma r

{- | Computational density of an applicative morphism @gamma : A -> B@
(Johnstone's criterion, Faber and van Oosten arXiv:1408.3984, Theorem 1.6).
See Note [Johnstone's computational density criterion].
-}
type CompDense ::
    forall (a :: Type) (b :: Type) ->
    forall {n :: Matchability}.
    (b %n -> b %n -> b) ->
    (b -> b -> Type) ->
    (a -> b -> Type) ->
    Type
type CompDense a b appB eqB gamma = Exists (CompDenseBy a b appB eqB gamma)

-- ---------------------------------------------------------------------------
-- 2. Closure properties and adjunction criterion
-- ---------------------------------------------------------------------------

-- | The identity applicative morphism on @A@ is computationally dense (decoded by @I = S K K@).
idCompDense ::
    forall (a :: Type) {m :: Matchability} (appA :: a %m -> a %m -> a) (eqA :: a -> a -> Type).
    foreach (kA :: a) (sA :: a) ->
    IsCombinatoryAlgebra a appA kA sA eqA ->
    CompDense a a appA eqA eqA
idCompDense kA sA caA =
    case caApply caA sA kA of
        Reveal sk Refl -> case caApply caA sk kA of
            Reveal ic Refl ->
                MkExists
                    ic
                    ( MkCompDenseBy
                        ( \u ->
                            MkExists
                                u
                                ( MkDenseFiber
                                    ( \a' eua' ->
                                        caTrans
                                            caA
                                            (caTrans caA (caS caA kA kA a') (caK caA @(appA kA a') a'))
                                            (caSym caA u eua')
                                    )
                                )
                        )
                    )

-- | Composition of two computationally dense applicative morphisms is computationally dense.
compCompDense ::
    forall
        (a :: Type)
        (b :: Type)
        (c :: Type)
        {m :: Matchability}
        {n :: Matchability}
        (appB :: b %m -> b %m -> b)
        (kB :: b)
        (sB :: b)
        (eqB :: b -> b -> Type)
        (appC :: c %n -> c %n -> c)
        (eqC :: c -> c -> Type)
        (gamma :: a -> b -> Type)
        (delta :: b -> c -> Type).
    foreach (kC :: c) (sC :: c) ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    IsCombinatoryAlgebra c appC kC sC eqC ->
    ApplicativeMorphism b c appB eqB appC eqC delta ->
    CompDense a b appB eqB gamma ->
    CompDense b c appC eqC delta ->
    CompDense a c appC eqC (CompRel gamma delta)
compCompDense
    kC
    sC
    caB
    caC
    (MkApplicativeMorphism (MkExists rDel (MkAMRealizer runDel)) closedB _ totDel)
    (MkExists r1 (MkCompDenseBy pre1))
    (MkExists r2 (MkCompDenseBy pre2)) =
        case totDel r1 of
            MkExists cr1 dcr1 -> case caApply caC rDel cr1 of
                Reveal rDel1 Refl -> case caApply caC kC r2 of
                    Reveal kr2 Refl -> case caApply caC sC kr2 of
                        Reveal skr2 Refl -> case caApply caC skr2 rDel1 of
                            Reveal r12 Refl ->
                                MkExists
                                    r12
                                    ( MkCompDenseBy
                                        ( \w -> case pre2 w of
                                            MkExists b0 (MkDenseFiber h2) -> case pre1 b0 of
                                                MkExists a0 (MkDenseFiber h1) ->
                                                    MkExists
                                                        a0
                                                        ( MkDenseFiber
                                                            ( \c' (MkCompRel b' gab' db'c') ->
                                                                case caApply caB r1 b' of
                                                                    Reveal r1b' Refl -> case caApply caC rDel1 c' of
                                                                        Reveal mid Refl ->
                                                                            let eB = caTrans caC (caS caC kr2 rDel1 c') (caAppL caC mid (caK caC @c' r2))
                                                                                dMid = closedB r1b' b0 mid (h1 b' gab') (runDel r1 b' cr1 c' dcr1 db'c')
                                                                             in caTrans caC eB (h2 mid dMid)
                                                            )
                                                        )
                                        )
                                    )

{- | Every left adjoint applicative morphism @gamma -| delta@ satisfies
Johnstone's computational density criterion.
See Note [Johnstone's computational density criterion].
-}
adjunctionCompDense ::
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
        (delta :: b -> a -> Type).
    IsCombinatoryAlgebra b appB kB sB eqB ->
    CombAdjunction a b appA eqA appB eqB gamma delta ->
    CompDense a b appB eqB gamma
adjunctionCompDense caB (MkCombAdjunction _ (MkApplicativeMorphism _ _ _ totD) _ (MkExists r (MkAMLeBy counit))) =
    MkExists
        r
        ( MkCompDenseBy
            ( \u -> case totD u of
                MkExists a0 du ->
                    MkExists
                        a0
                        ( MkDenseFiber
                            ( \b' gab' ->
                                caSym caB u (counit u b' (MkCompRel a0 du gab'))
                            )
                        )
            )
        )

-- ---------------------------------------------------------------------------
-- 3. Concrete compiler instance: MicroHs -> {S, K} lowering
-- ---------------------------------------------------------------------------

{- | Lowering from the MicroHs combinator term model to the @{S, K}@ algebra is
computationally dense (via 'skLoweringAdjunction' and 'adjunctionCompDense').
See Note [Johnstone's computational density criterion].
-}
skLoweringDense :: CompDense CombTerm CombTerm CApp SKEq SKEq
skLoweringDense = adjunctionCompDense skIsCombinatoryAlgebra skLoweringAdjunction

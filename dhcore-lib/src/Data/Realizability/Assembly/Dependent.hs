{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns -Wall #-}

{- | General assemblies over any total combinatory algebra ('Assembly'), their
morphisms ('AsmMap', 'AsmMor'), setoid-enriched category laws, and finite
limits (terminal object, binary products, equalizers, and pullbacks).

See Note [Assemblies over a combinatory algebra] and
Note [Derived combinators in a combinatory algebra].
-}
module Data.Realizability.Assembly.Dependent (
    -- * Retained existential projection
    existsVal,

    -- * Derived combinators in any combinatory algebra
    apply2,
    iComb,
    iCombLaw,
    bComb,
    bCombLaw,
    bOpComb,
    bOpCombLaw,
    thrComb,
    thrCombLaw,
    pairComb,
    pairAppLaw,
    pairFstLaw,
    pairSndLaw,
    fstComb,
    fstCombLaw,
    sndComb,
    sndCombLaw,
    forkComb,
    forkAppLaw,
    forkFstLaw,
    forkSndLaw,
    pairOpComb,
    pairOpCombLaw,
    curryComb,
    curryCombLaw,
    evalComb,
    evalCombLaw,

    -- * Setoids and assemblies
    IsSetoid (..),
    discreteSetoid,
    Assembly (..),
    asmForwardSat,
    IndiscreteReal (..),
    indiscreteAssembly,
    SelfReal (..),
    selfAssembly,

    -- * Explicit tracked functions
    TrackedBy (..),
    AsmMap (..),
    AsmMapEq (..),
    IdFun,
    CompFun,
    asmMapEqRefl,
    asmMapEqSym,
    asmMapEqTrans,
    idAsmMap,
    compAsmMap,
    compAsmMapCong,
    asmMapIdLeft,
    asmMapIdRight,
    asmMapAssoc,

    -- * Relational-graph morphisms and category laws
    RelTrackedBy (..),
    AsmMor (..),
    AsmMorEq (..),
    FunGraph (..),
    funToAsmMor,
    asmMorEqRefl,
    asmMorEqSym,
    asmMorEqTrans,
    idAsmMor,
    compAsmMor,
    compAsmMorCong,
    asmMorIdLeft,
    asmMorIdRight,
    asmMorAssoc,

    -- * Terminal object
    AsmUnit (..),
    UnitEq (..),
    UnitReal (..),
    unitAssembly,
    BangGr (..),
    bangAsmMor,
    bangAsmUnique,

    -- * Binary products
    AsmPair (..),
    asmFst,
    asmSnd,
    ProdEq (..),
    ProdReal (..),
    prodAssembly,
    FstGr (..),
    SndGr (..),
    PairGr (..),
    fstAsmMor,
    sndAsmMor,
    pairAsmMor,
    prodBetaFst,
    prodBetaSnd,
    prodUnique,

    -- * Equalizers
    EqWitness (..),
    EqObj,
    EqEq (..),
    EqReal (..),
    eqAssembly,
    EqInclGr (..),
    EqFactorGr (..),
    eqInclAsmMor,
    eqForks,
    eqFactorAsmMor,
    eqBeta,
    eqUnique,

    -- * Pullbacks
    PbWitness (..),
    PbObj,
    PbEq (..),
    PbReal (..),
    pbAssembly,
    PbFstGr (..),
    PbSndGr (..),
    PbFactorGr (..),
    pbFstAsmMor,
    pbSndAsmMor,
    pbSquare,
    pbFactorAsmMor,
    pbBeta1,
    pbBeta2,
    pbUnique,
) where

import Data.Algebra.Combinatory.Dependent (IsCombinatoryAlgebra (..))
import Data.Algebra.Combinatory.Morphism.Dependent (CompRel (..), Exists (..))
import Data.Kind (Type)
import Data.Type.Equality.Dependent (Inspect (..), Matchability, U, sym, trans, (:~:) (Refl))

{- Note [Assemblies over a combinatory algebra]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
An assembly over a total combinatory algebra @(a, app, k, s, eqv)@ is a
carrier @x@ together with a setoid equivalence @eqX@ and a realizability
relation @rel :: x -> a -> Type@ (nLab, "assembly"; van Oosten,
"Realizability: an introduction to its categorical side", 2008, section 1.5):

  * Inhabitation ('asmInhabited'): each element @v :: x@ has a retained
    realizer @r :: a@ with @rel v r@.
  * Saturation ('asmSaturated'): each set of realizers is closed under the
    algebra equivalence @eqv@ (backward closure; forward closure follows from
    symmetry in 'asmForwardSat'). This matches Note [Combinatory algebra up
    to an equivalence] in "Data.Algebra.Combinatory.Dependent".
  * Equivalence respect ('asmRespectsEq'): equivalent carrier elements share
    the same realizers.

The carrier carries an explicit equivalence 'IsSetoid' rather than assuming
function extensionality or quotient types (PLAN.md, Slice 14 setoid rule;
Hofmann 1995; Altenkirch 1999). Discrete carriers such as @Nat@ use '(:~:)'
via 'discreteSetoid'.

We provide two interoperable morphism representations, both strictly positive
under the fork's totality checker:

  * 'AsmMap': an explicit Haskell function @f :: x %mf -> y@ with setoid
    congruence and an existential tracker ('Exists (TrackedBy ...)').
    'AsmMapEq' compares functions pointwise up to @eqY@ and ignores trackers.
    This directly generalizes 'TrackedNatMap' in
    "Data.Realizability.Assembly.Nat.Dependent".
  * 'AsmMor': a total, functional, @eqY@-closed relation @gr :: x -> y -> Type@
    with an existential tracker ('Exists (RelTrackedBy ...)'). 'AsmMorEq'
    compares related outputs up to @eqY@ and ignores trackers. Any 'AsmMap'
    with an evaluator embeds into 'AsmMor' via 'funToAsmMor'.

Using functional relations for 'AsmMor' follows the relation-parameter idiom of
Slice 14b ('ApplicativeMorphism') and Slice 14c ('Data.Category.Slice.Rel.*').
It keeps all finite limits (terminal object, binary products, equalizers, and
pullbacks) and modest-codomain exponentials completely free of open type
families, negative existentials, and source-table limits.

Every datatype in this module avoids matchability-polymorphic kinds on
constructors with retained existentials (Note [Existentials in applicative
morphisms] in "Data.Algebra.Combinatory.Morphism.Dependent") and uses 'Exists'
to retain trackers and witnesses.
-}

{- Note [Derived combinators in a combinatory algebra]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
All categorical constructions in @Asm(A)@ are tracked by standard @{S, K}@
combinators built purely from @k@, @s@, and 'caApply':

  * Identity: @I = S K K@, with @I x ~ x@.
  * Composition: @B f g = S (K f) g@, with @B f g x ~ f (g x)@, and the
    curried combinator @B_op = S (K S) K@ with @B_op f g x ~ f (g x)@.
  * Thrush: @T x = S I (K x)@, with @T x f ~ f x@.
  * Church pairing: @pair x y = S (S I (K x)) (K y)@, with @pair x y f ~ f x y@.
    Its projections select with @K@ and @K I@:
      - @fst = T K = S I (K K)@, so @fst (pair x y) ~ pair x y K ~ x@;
      - @snd = T (K I) = S I (K (K I))@, so @snd (pair x y) ~ pair x y (K I) ~ y@.
  * Product pairing of trackers @rf@ and @rg@:
    @fork rf rg = S (B S (B (S I) (B K rf))) (B K rg)@,
    so @fork rf rg z ~ pair (rf z) (rg z)@.
  * Pairing combinator @pairOp = S (B B_op (B S (B (S I) K))) (K K)@,
    so @pairOp x y ~ pair x y@.
  * Currying of a tracker @rg@: @curry rg = B (B_op rg) pairOp@,
    so @curry rg z x ~ rg (pair z x)@.
  * Evaluation of a pair of function and argument trackers:
    @eval = S fst snd@, so @eval p ~ (p K) (p (K I))@.

Because @app@ is an abstract type index, every term-level application goes
through 'caApply' and 'Inspect'.
-}

-- ---------------------------------------------------------------------------
-- Retained existential projection
-- ---------------------------------------------------------------------------

-- | Extract the retained witness from 'Exists'.
existsVal :: forall {b :: Type} {p :: b -> Type}. Exists p -> b
existsVal (MkExists y _) = y

-- ---------------------------------------------------------------------------
-- Derived combinators in any combinatory algebra
-- ---------------------------------------------------------------------------

-- | Evaluate @app (app x y) z@ with 'caApply'.
apply2 ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (k :: a) (s :: a) (eqv :: a -> a -> Type).
    IsCombinatoryAlgebra a app k s eqv ->
    foreach (x :: a) (y :: a) (z :: a) ->
    Inspect (app (app x y) z)
apply2 ca x y z = case caApply ca x y of
    Reveal xy Refl -> case caApply ca xy z of
        Reveal xyz Refl -> Reveal xyz Refl

-- | Build the identity combinator @I = S K K@.
iComb ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    Inspect (app (app s k) k)
iComb k s ca = apply2 ca s k k

-- | The identity law @S K K y ~ y@.
iCombLaw ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (s :: a) (eqv :: a -> a -> Type).
    foreach (k :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    foreach (y :: a) ->
    eqv (app (app (app s k) k) y) y
iCombLaw k ca y = caTrans ca (caS ca k k y) (caK ca @(app k y) y)

-- | Build the composition combinator @B f g = S (K f) g@.
bComb ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    foreach (f :: a) (g :: a) ->
    Inspect (app (app s (app k f)) g)
bComb k s ca f g = case caApply ca k f of
    Reveal kf Refl -> apply2 ca s kf g

-- | The composition law @S (K f) g z ~ f (g z)@.
bCombLaw ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (s :: a) (eqv :: a -> a -> Type).
    foreach (k :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    foreach (f :: a) (g :: a) (z :: a) ->
    eqv (app (app (app s (app k f)) g) z) (app f (app g z))
bCombLaw k ca f g z = case caApply ca k f of
    Reveal kf Refl -> case caApply ca g z of
        Reveal gz Refl -> caTrans ca (caS ca kf g z) (caAppL ca gz (caK ca @z f))

-- | Build the curried composition combinator @B_op = S (K S) K@.
bOpComb ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    Inspect (app (app s (app k s)) k)
bOpComb k s ca = bComb k s ca s k

-- | The curried composition law @B_op f g z ~ f (g z)@.
bOpCombLaw ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    foreach (f :: a) (g :: a) (z :: a) ->
    eqv (app (app (app (app (app s (app k s)) k) f) g) z) (app f (app g z))
bOpCombLaw k s ca f g z =
    caTrans
        ca
        (caAppL ca z (caAppL ca g (bCombLaw k ca s k f)))
        (bCombLaw k ca f g z)

-- | Build the thrush combinator @T x = S I (K x)@.
thrComb ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    foreach (x :: a) ->
    Inspect (app (app s (app (app s k) k)) (app k x))
thrComb k s ca x = case iComb k s ca of
    Reveal i Refl -> case caApply ca k x of
        Reveal kx Refl -> apply2 ca s i kx

-- | The thrush law @S I (K x) f ~ f x@.
thrCombLaw ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    foreach (x :: a) (f :: a) ->
    eqv (app (app (app s (app (app s k) k)) (app k x)) f) (app f x)
thrCombLaw k s ca x f = case iComb k s ca of
    Reveal i Refl -> case caApply ca k x of
        Reveal kx Refl -> case caApply ca kx f of
            Reveal kxf Refl ->
                caTrans
                    ca
                    (caS ca i kx f)
                    (caTrans ca (caAppL ca kxf (iCombLaw k ca f)) (caAppR ca f (caK ca @f x)))

-- | Build the Church pair @pair x y = S (S I (K x)) (K y)@.
pairComb ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    foreach (x :: a) (y :: a) ->
    Inspect (app (app s (app (app s (app (app s k) k)) (app k x))) (app k y))
pairComb k s ca x y = case thrComb k s ca x of
    Reveal tx Refl -> case caApply ca k y of
        Reveal ky Refl -> apply2 ca s tx ky

-- | Application law of 'pairComb': @pair x y f ~ f x y@.
pairAppLaw ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    foreach (x :: a) (y :: a) (f :: a) ->
    eqv (app (app (app s (app (app s (app (app s k) k)) (app k x))) (app k y)) f) (app (app f x) y)
pairAppLaw k s ca x y f = case thrComb k s ca x of
    Reveal tx Refl -> case caApply ca k y of
        Reveal ky Refl -> case caApply ca ky f of
            Reveal kyf Refl -> case caApply ca f x of
                Reveal fx Refl ->
                    caTrans
                        ca
                        (caS ca tx ky f)
                        (caTrans ca (caAppL ca kyf (thrCombLaw k s ca x f)) (caAppR ca fx (caK ca @f y)))

-- | First projection law of 'pairComb': @pair x y K ~ x@.
pairFstLaw ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    foreach (x :: a) (y :: a) ->
    eqv (app (app (app s (app (app s (app (app s k) k)) (app k x))) (app k y)) k) x
pairFstLaw k s ca x y = caTrans ca (pairAppLaw k s ca x y k) (caK ca @y x)

-- | Second projection law of 'pairComb': @pair x y (K I) ~ y@.
pairSndLaw ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    foreach (x :: a) (y :: a) ->
    eqv (app (app (app s (app (app s (app (app s k) k)) (app k x))) (app k y)) (app k (app (app s k) k))) y
pairSndLaw k s ca x y = case iComb k s ca of
    Reveal i Refl -> case caApply ca k i of
        Reveal ki Refl ->
            caTrans
                ca
                (pairAppLaw k s ca x y ki)
                (caTrans ca (caAppL ca y (caK ca @x i)) (iCombLaw k ca y))

-- | Build the first projection combinator @fst = S I (K K)@.
fstComb ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    Inspect (app (app s (app (app s k) k)) (app k k))
fstComb k s ca = thrComb k s ca k

-- | Law of 'fstComb': @fst r ~ r K@.
fstCombLaw ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    foreach (r :: a) ->
    eqv (app (app (app s (app (app s k) k)) (app k k)) r) (app r k)
fstCombLaw k s ca = thrCombLaw k s ca k

-- | Build the second projection combinator @snd = S I (K (K I))@.
sndComb ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    Inspect (app (app s (app (app s k) k)) (app k (app k (app (app s k) k))))
sndComb k s ca = case iComb k s ca of
    Reveal i Refl -> case caApply ca k i of
        Reveal ki Refl -> thrComb k s ca ki

-- | Law of 'sndComb': @snd r ~ r (K I)@.
sndCombLaw ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    foreach (r :: a) ->
    eqv (app (app (app s (app (app s k) k)) (app k (app k (app (app s k) k)))) r) (app r (app k (app (app s k) k)))
sndCombLaw k s ca = case iComb k s ca of
    Reveal i Refl -> case caApply ca k i of
        Reveal ki Refl -> thrCombLaw k s ca ki

-- | Build the product-pairing tracker @fork rf rg = S (B S (B (S I) (B K rf))) (B K rg)@.
forkComb ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    foreach (rf :: a) (rg :: a) ->
    Inspect
        ( app
            ( app
                s
                ( app
                    (app s (app k s))
                    ( app
                        (app s (app k (app s (app (app s k) k))))
                        (app (app s (app k k)) rf)
                    )
                )
            )
            (app (app s (app k k)) rg)
        )
forkComb k s ca rf rg = case iComb k s ca of
    Reveal i Refl -> case caApply ca s i of
        Reveal si Refl -> case bComb k s ca k rf of
            Reveal bkf Refl -> case bComb k s ca si bkf of
                Reveal bsi Refl -> case bComb k s ca s bsi of
                    Reveal bs Refl -> case bComb k s ca k rg of
                        Reveal bkg Refl -> apply2 ca s bs bkg

-- | Application law of 'forkComb': @fork rf rg rz ~ pair (rf rz) (rg rz)@.
forkAppLaw ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    foreach (rf :: a) (rg :: a) (rz :: a) ->
    eqv
        ( app
            ( app
                ( app
                    s
                    ( app
                        (app s (app k s))
                        ( app
                            (app s (app k (app s (app (app s k) k))))
                            (app (app s (app k k)) rf)
                        )
                    )
                )
                (app (app s (app k k)) rg)
            )
            rz
        )
        (app (app s (app (app s (app (app s k) k)) (app k (app rf rz)))) (app k (app rg rz)))
forkAppLaw k s ca rf rg rz = case iComb k s ca of
    Reveal i Refl -> case caApply ca s i of
        Reveal si Refl -> case bComb k s ca k rf of
            Reveal bkf Refl -> case bComb k s ca si bkf of
                Reveal bsi Refl -> case bComb k s ca s bsi of
                    Reveal bs Refl -> case bComb k s ca k rg of
                        Reveal bkg Refl -> case caApply ca bkg rz of
                            Reveal bkgz Refl -> case caApply ca rf rz of
                                Reveal rfz Refl -> case thrComb k s ca rfz of
                                    Reveal trfz Refl -> case caApply ca s trfz of
                                        Reveal strfz Refl ->
                                            let step1 =
                                                    caTrans
                                                        ca
                                                        (bCombLaw k ca s bsi rz)
                                                        ( caAppR
                                                            ca
                                                            s
                                                            ( caTrans
                                                                ca
                                                                (bCombLaw k ca si bkf rz)
                                                                (caAppR ca si (bCombLaw k ca k rf rz))
                                                            )
                                                        )
                                             in caTrans
                                                    ca
                                                    (caS ca bs bkg rz)
                                                    (caTrans ca (caAppL ca bkgz step1) (caAppR ca strfz (bCombLaw k ca k rg rz)))

-- | First projection law of 'forkComb': @fork rf rg rz K ~ rf rz@.
forkFstLaw ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    foreach (rf :: a) (rg :: a) (rz :: a) ->
    eqv
        ( app
            ( app
                ( app
                    ( app
                        s
                        ( app
                            (app s (app k s))
                            ( app
                                (app s (app k (app s (app (app s k) k))))
                                (app (app s (app k k)) rf)
                            )
                        )
                    )
                    (app (app s (app k k)) rg)
                )
                rz
            )
            k
        )
        (app rf rz)
forkFstLaw k s ca rf rg rz = case caApply ca rf rz of
    Reveal rfz Refl -> case caApply ca rg rz of
        Reveal rgz Refl ->
            caTrans ca (caAppL ca k (forkAppLaw k s ca rf rg rz)) (pairFstLaw k s ca rfz rgz)

-- | Second projection law of 'forkComb': @fork rf rg rz (K I) ~ rg rz@.
forkSndLaw ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    foreach (rf :: a) (rg :: a) (rz :: a) ->
    eqv
        ( app
            ( app
                ( app
                    ( app
                        s
                        ( app
                            (app s (app k s))
                            ( app
                                (app s (app k (app s (app (app s k) k))))
                                (app (app s (app k k)) rf)
                            )
                        )
                    )
                    (app (app s (app k k)) rg)
                )
                rz
            )
            (app k (app (app s k) k))
        )
        (app rg rz)
forkSndLaw k s ca rf rg rz = case iComb k s ca of
    Reveal i Refl -> case caApply ca k i of
        Reveal ki Refl -> case caApply ca rf rz of
            Reveal rfz Refl -> case caApply ca rg rz of
                Reveal rgz Refl ->
                    caTrans ca (caAppL ca ki (forkAppLaw k s ca rf rg rz)) (pairSndLaw k s ca rfz rgz)

-- | Build the binary pairing combinator @pairOp = S (B B_op (B S (B (S I) K))) (K K)@.
pairOpComb ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    Inspect
        ( app
            ( app
                s
                ( app
                    (app s (app k (app (app s (app k s)) k)))
                    ( app
                        (app s (app k s))
                        (app (app s (app k (app s (app (app s k) k)))) k)
                    )
                )
            )
            (app k k)
        )
pairOpComb k s ca = case iComb k s ca of
    Reveal i Refl -> case caApply ca s i of
        Reveal si Refl -> case bOpComb k s ca of
            Reveal bop Refl -> case bComb k s ca si k of
                Reveal p1 Refl -> case bComb k s ca s p1 of
                    Reveal p2 Refl -> case bComb k s ca bop p2 of
                        Reveal p3 Refl -> case caApply ca k k of
                            Reveal kk Refl -> apply2 ca s p3 kk

-- | Pairing combinator law: @pairOp x y ~ pair x y@.
pairOpCombLaw ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    foreach (x :: a) (y :: a) ->
    eqv
        ( app
            ( app
                ( app
                    ( app
                        s
                        ( app
                            (app s (app k (app (app s (app k s)) k)))
                            ( app
                                (app s (app k s))
                                (app (app s (app k (app s (app (app s k) k)))) k)
                            )
                        )
                    )
                    (app k k)
                )
                x
            )
            y
        )
        (app (app s (app (app s (app (app s k) k)) (app k x))) (app k y))
pairOpCombLaw k s ca x y = case iComb k s ca of
    Reveal i Refl -> case caApply ca s i of
        Reveal si Refl -> case bOpComb k s ca of
            Reveal bop Refl -> case bComb k s ca si k of
                Reveal p1 Refl -> case bComb k s ca s p1 of
                    Reveal p2 Refl -> case bComb k s ca bop p2 of
                        Reveal p3 Refl -> case caApply ca k k of
                            Reveal kk Refl -> case caApply ca kk x of
                                Reveal kkx Refl -> case caApply ca p2 x of
                                    Reveal p2x Refl -> case caApply ca bop p2x of
                                        Reveal bopp2x Refl -> case caApply ca k y of
                                            Reveal ky Refl ->
                                                let step1 =
                                                        caTrans
                                                            ca
                                                            (caS ca p3 kk x)
                                                            ( caTrans
                                                                ca
                                                                (caAppL ca kkx (bCombLaw k ca bop p2 x))
                                                                (caAppR ca bopp2x (caK ca @x k))
                                                            )
                                                    step2 =
                                                        caTrans
                                                            ca
                                                            (bOpCombLaw k s ca p2x k y)
                                                            ( caAppL
                                                                ca
                                                                ky
                                                                ( caTrans
                                                                    ca
                                                                    (bCombLaw k ca s p1 x)
                                                                    (caAppR ca s (bCombLaw k ca si k x))
                                                                )
                                                            )
                                                 in caTrans ca (caAppL ca y step1) step2

-- | Build the currying tracker @curry rg = B (B_op rg) pairOp@.
curryComb ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    foreach (rg :: a) ->
    Inspect
        ( app
            (app s (app k (app (app (app s (app k s)) k) rg)))
            ( app
                ( app
                    s
                    ( app
                        (app s (app k (app (app s (app k s)) k)))
                        ( app
                            (app s (app k s))
                            (app (app s (app k (app s (app (app s k) k)))) k)
                        )
                    )
                )
                (app k k)
            )
        )
curryComb k s ca rg = case bOpComb k s ca of
    Reveal bop Refl -> case caApply ca bop rg of
        Reveal boprg Refl -> case pairOpComb k s ca of
            Reveal pop Refl -> bComb k s ca boprg pop

-- | Currying tracker law: @curry rg rz rx ~ rg (pair rz rx)@.
curryCombLaw ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    foreach (rg :: a) (rz :: a) (rx :: a) ->
    eqv
        ( app
            ( app
                ( app
                    (app s (app k (app (app (app s (app k s)) k) rg)))
                    ( app
                        ( app
                            s
                            ( app
                                (app s (app k (app (app s (app k s)) k)))
                                ( app
                                    (app s (app k s))
                                    (app (app s (app k (app s (app (app s k) k)))) k)
                                )
                            )
                        )
                        (app k k)
                    )
                )
                rz
            )
            rx
        )
        (app rg (app (app s (app (app s (app (app s k) k)) (app k rz))) (app k rx)))
curryCombLaw k s ca rg rz rx = case bOpComb k s ca of
    Reveal bop Refl -> case caApply ca bop rg of
        Reveal boprg Refl -> case pairOpComb k s ca of
            Reveal pop Refl -> case caApply ca pop rz of
                Reveal popz Refl ->
                    caTrans
                        ca
                        (caAppL ca rx (bCombLaw k ca boprg pop rz))
                        ( caTrans
                            ca
                            (bOpCombLaw k s ca rg popz rx)
                            (caAppR ca rg (pairOpCombLaw k s ca rz rx))
                        )

-- | Build the evaluation tracker @eval = S fst snd@.
evalComb ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    Inspect
        ( app
            (app s (app (app s (app (app s k) k)) (app k k)))
            (app (app s (app (app s k) k)) (app k (app k (app (app s k) k))))
        )
evalComb k s ca = case fstComb k s ca of
    Reveal fc Refl -> case sndComb k s ca of
        Reveal sc Refl -> apply2 ca s fc sc

-- | Evaluation tracker law: @eval p ~ (p K) (p (K I))@.
evalCombLaw ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    foreach (p :: a) ->
    eqv
        ( app
            ( app
                (app s (app (app s (app (app s k) k)) (app k k)))
                (app (app s (app (app s k) k)) (app k (app k (app (app s k) k))))
            )
            p
        )
        (app (app p k) (app p (app k (app (app s k) k))))
evalCombLaw k s ca p = case fstComb k s ca of
    Reveal fc Refl -> case sndComb k s ca of
        Reveal sc Refl -> case caApply ca sc p of
            Reveal scp Refl -> case caApply ca p k of
                Reveal pk Refl ->
                    caTrans
                        ca
                        (caS ca fc sc p)
                        (caTrans ca (caAppL ca scp (fstCombLaw k s ca p)) (caAppR ca pk (sndCombLaw k s ca p)))

-- ---------------------------------------------------------------------------
-- Setoids and assemblies
-- ---------------------------------------------------------------------------

-- | Explicit setoid equivalence on a carrier type @x@.
type IsSetoid :: forall (x :: Type) -> (x -> x -> Type) -> Type
data IsSetoid x eqX where
    MkIsSetoid ::
        forall (x :: Type) (eqX :: x -> x -> Type).
        { setRefl :: foreach (v :: x) -> eqX v v
        , setSym :: foreach (v1 :: x) (v2 :: x) -> eqX v1 v2 -> eqX v2 v1
        , setTrans :: foreach (v1 :: x) (v2 :: x) (v3 :: x) -> eqX v1 v2 -> eqX v2 v3 -> eqX v1 v3
        } ->
        IsSetoid x eqX

-- | The discrete setoid on any type @x@ using propositional equality '(:~:)'.
discreteSetoid :: forall (x :: Type). IsSetoid x (:~:)
discreteSetoid =
    MkIsSetoid
        { setRefl = \_ -> Refl
        , setSym = \_ _ e -> sym e
        , setTrans = \_ _ _ e1 e2 -> trans e1 e2
        }

{- | An assembly over a combinatory algebra with equivalence @eqv@:
a setoid @(x, eqX)@ together with a realizability relation @rel@ that is
inhabited for every element, saturated under @eqv@, and respects @eqX@.
See Note [Assemblies over a combinatory algebra].
-}
type Assembly ::
    forall (a :: Type) ->
    (a -> a -> Type) ->
    forall (x :: Type) ->
    (x -> x -> Type) ->
    (x -> a -> Type) ->
    Type
data Assembly a eqv x eqX rel where
    MkAssembly ::
        forall (a :: Type) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (rel :: x -> a -> Type).
        { asmSetoid :: IsSetoid x eqX
        , asmInhabited :: foreach (v :: x) -> Exists (rel v)
        , asmSaturated ::
            forall {r :: a} {r' :: a}.
            foreach (v :: x) ->
            eqv r r' ->
            rel v r' ->
            rel v r
        , asmRespectsEq ::
            forall {r :: a}.
            foreach (v1 :: x) (v2 :: x) ->
            eqX v1 v2 ->
            rel v1 r ->
            rel v2 r
        } ->
        Assembly a eqv x eqX rel

-- | Forward saturation of an assembly relation along @eqv r r'@.
asmForwardSat ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (k :: a)
        (s :: a)
        (eqv :: a -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (rel :: x -> a -> Type)
        {r' :: a}.
    IsCombinatoryAlgebra a app k s eqv ->
    Assembly a eqv x eqX rel ->
    foreach (v :: x) (r :: a) ->
    eqv r r' ->
    rel v r ->
    rel v r'
asmForwardSat ca asm v r eq p = asmSaturated asm v (caSym ca r eq) p

-- | The indiscrete realizability relation: every element of @a@ realizes every element of @x@.
type IndiscreteReal :: forall (a :: Type) -> forall (x :: Type) -> x -> a -> Type
data IndiscreteReal a x v r where
    MkIndiscreteReal :: forall (a :: Type) (x :: Type) (v :: x) (r :: a). IndiscreteReal a x v r

-- | The indiscrete (codiscrete) assembly @∇X@ on any setoid @(x, eqX)@, using @k@ as witness.
indiscreteAssembly ::
    forall (a :: Type) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type).
    foreach (k :: a) ->
    IsSetoid x eqX ->
    Assembly a eqv x eqX (IndiscreteReal a x)
indiscreteAssembly k sx =
    MkAssembly
        { asmSetoid = sx
        , asmInhabited = \_ -> MkExists k MkIndiscreteReal
        , asmSaturated = \_ _ MkIndiscreteReal -> MkIndiscreteReal
        , asmRespectsEq = \_ _ _ MkIndiscreteReal -> MkIndiscreteReal
        }

-- | Realizability relation of a combinatory algebra on itself: @r@ realizes @x@ when @eqv r x@.
type SelfReal :: forall (a :: Type) -> (a -> a -> Type) -> a -> a -> Type
data SelfReal a eqv x r where
    MkSelfReal :: forall (a :: Type) (eqv :: a -> a -> Type) (x :: a) (r :: a). eqv r x -> SelfReal a eqv x r

-- | The combinatory algebra @(a, eqv)@ itself as a canonical assembly.
selfAssembly ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (k :: a) (s :: a) (eqv :: a -> a -> Type).
    IsCombinatoryAlgebra a app k s eqv ->
    Assembly a eqv a eqv (SelfReal a eqv)
selfAssembly ca =
    MkAssembly
        { asmSetoid =
            MkIsSetoid
                { setRefl = \x -> caRefl ca x
                , setSym = \x _ e -> caSym ca x e
                , setTrans = \_ _ _ e1 e2 -> caTrans ca e1 e2
                }
        , asmInhabited = \x -> MkExists x (MkSelfReal (caRefl ca x))
        , asmSaturated = \_ eq (MkSelfReal p) -> MkSelfReal (caTrans ca eq p)
        , asmRespectsEq = \_ _ eq (MkSelfReal p) -> MkSelfReal (caTrans ca p eq)
        }

-- ---------------------------------------------------------------------------
-- Explicit tracked functions (AsmMap)
-- ---------------------------------------------------------------------------

{- | The tracker law for an explicit function @f :: x %mf -> y@:
@r@ sends every realizer of @v@ to a realizer of @f v@.
-}
type TrackedBy ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    forall (x :: Type) ->
    (x -> a -> Type) ->
    forall (y :: Type) ->
    (y -> a -> Type) ->
    forall {mf :: Matchability}.
    (x %mf -> y) ->
    a ->
    Type
data TrackedBy a app x relX y relY f r where
    MkTrackedBy ::
        forall
            (a :: Type)
            {m :: Matchability}
            (app :: a %m -> a %m -> a)
            (x :: Type)
            (relX :: x -> a -> Type)
            (y :: Type)
            (relY :: y -> a -> Type)
            {mf :: Matchability}
            (f :: x %mf -> y)
            (r :: a).
        (foreach (v :: x) (rx :: a) -> relX v rx -> relY (f v) (app r rx)) ->
        TrackedBy a app x relX y relY f r

-- | An explicit function @f@ between assemblies, with setoid congruence and an existential tracker.
type AsmMap ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    forall (x :: Type) ->
    (x -> x -> Type) ->
    (x -> a -> Type) ->
    forall (y :: Type) ->
    (y -> y -> Type) ->
    (y -> a -> Type) ->
    forall {mf :: Matchability}.
    (x %mf -> y) ->
    Type
data AsmMap a app x eqX relX y eqY relY f where
    MkAsmMap ::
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
            {mf :: Matchability}
            (f :: x %mf -> y).
        (foreach (v1 :: x) (v2 :: x) -> eqX v1 v2 -> eqY (f v1) (f v2)) ->
        Exists (TrackedBy a app x relX y relY f) ->
        AsmMap a app x eqX relX y eqY relY f

{- | Equality of explicit assembly maps: compares the functions pointwise up to
@eqY@ and ignores the trackers.
-}
type AsmMapEq ::
    forall (x :: Type) ->
    forall (y :: Type) ->
    (y -> y -> Type) ->
    forall {mf :: Matchability} {mg :: Matchability}.
    (x %mf -> y) ->
    (x %mg -> y) ->
    Type
data AsmMapEq x y eqY f g where
    MkAsmMapEq ::
        forall
            (x :: Type)
            (y :: Type)
            (eqY :: y -> y -> Type)
            {mf :: Matchability}
            {mg :: Matchability}
            (f :: x %mf -> y)
            (g :: x %mg -> y).
        (foreach (v :: x) -> eqY (f v) (g v)) ->
        AsmMapEq x y eqY f g

-- | The type-level identity function on @x@.
type IdFun :: forall (x :: Type) -> x %U -> x
type IdFun x = \v -> v

-- | The type-level composition of @g@ after @f@.
type CompFun ::
    forall {x :: Type} {y :: Type} {z :: Type} {mf :: Matchability} {mg :: Matchability}.
    (y %mg -> z) ->
    (x %mf -> y) ->
    x %U ->
    z
type CompFun g f = \v -> g (f v)

-- | Reflexivity of 'AsmMapEq'.
asmMapEqRefl ::
    forall (x :: Type) (y :: Type) (eqY :: y -> y -> Type) {mf :: Matchability} (f :: x %mf -> y).
    IsSetoid y eqY ->
    (foreach (v :: x) -> Inspect (f v)) ->
    AsmMapEq x y eqY f f
asmMapEqRefl sy ev = MkAsmMapEq (\v -> case ev v of Reveal fv Refl -> setRefl sy fv)

-- | Symmetry of 'AsmMapEq'.
asmMapEqSym ::
    forall (x :: Type) (y :: Type) (eqY :: y -> y -> Type) {mf :: Matchability} {mg :: Matchability} (f :: x %mf -> y) (g :: x %mg -> y).
    IsSetoid y eqY ->
    (foreach (v :: x) -> Inspect (f v)) ->
    (foreach (v :: x) -> Inspect (g v)) ->
    AsmMapEq x y eqY f g ->
    AsmMapEq x y eqY g f
asmMapEqSym sy evF evG (MkAsmMapEq eq) =
    MkAsmMapEq
        ( \v -> case evF v of
            Reveal fv Refl -> case evG v of
                Reveal gv Refl -> setSym sy fv gv (eq v)
        )

-- | Transitivity of 'AsmMapEq'.
asmMapEqTrans ::
    forall
        (x :: Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        {mf :: Matchability}
        {mg :: Matchability}
        {mh :: Matchability}
        (f :: x %mf -> y)
        (g :: x %mg -> y)
        (h :: x %mh -> y).
    IsSetoid y eqY ->
    (foreach (v :: x) -> Inspect (f v)) ->
    (foreach (v :: x) -> Inspect (g v)) ->
    (foreach (v :: x) -> Inspect (h v)) ->
    AsmMapEq x y eqY f g ->
    AsmMapEq x y eqY g h ->
    AsmMapEq x y eqY f h
asmMapEqTrans sy evF evG evH (MkAsmMapEq eq1) (MkAsmMapEq eq2) =
    MkAsmMapEq
        ( \v -> case evF v of
            Reveal fv Refl -> case evG v of
                Reveal gv Refl -> case evH v of
                    Reveal hv Refl -> setTrans sy fv gv hv (eq1 v) (eq2 v)
        )

-- | The identity assembly map, tracked by @I = S K K@.
idAsmMap ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    Assembly a eqv x eqX relX ->
    AsmMap a app x eqX relX x eqX relX (IdFun x)
idAsmMap k s ca asmX = case iComb k s ca of
    Reveal i Refl ->
        MkAsmMap
            (\_ _ eq -> eq)
            (MkExists i (MkTrackedBy (\v rx rvx -> asmSaturated asmX v (iCombLaw k ca rx) rvx)))

-- | Compose two explicit assembly maps, tracked by @B rg rf = S (K rg) rf@.
compAsmMap ::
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
        {mf :: Matchability}
        {mg :: Matchability}
        (f :: x %mf -> y)
        (g :: y %mg -> z).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    Assembly a eqv z eqZ relZ ->
    (foreach (v :: x) -> Inspect (f v)) ->
    (foreach (w :: y) -> Inspect (g w)) ->
    AsmMap a app x eqX relX y eqY relY f ->
    AsmMap a app y eqY relY z eqZ relZ g ->
    AsmMap a app x eqX relX z eqZ relZ (CompFun g f)
compAsmMap k s ca asmZ evF evG (MkAsmMap congF (MkExists rf (MkTrackedBy runF))) (MkAsmMap congG (MkExists rg (MkTrackedBy runG))) =
    case bComb k s ca rg rf of
        Reveal compR Refl ->
            MkAsmMap
                ( \v1 v2 eq -> case evF v1 of
                    Reveal fv1 Refl -> case evF v2 of
                        Reveal fv2 Refl -> congG fv1 fv2 (congF v1 v2 eq)
                )
                ( MkExists
                    compR
                    ( MkTrackedBy
                        ( \v rx rvx -> case evF v of
                            Reveal fv Refl -> case evG fv of
                                Reveal gfv Refl -> case caApply ca rf rx of
                                    Reveal rfx Refl ->
                                        asmSaturated
                                            asmZ
                                            gfv
                                            (bCombLaw k ca rg rf rx)
                                            (runG fv rfx (runF v rx rvx))
                        )
                    )
                )

-- | Composition of explicit assembly maps respects 'AsmMapEq'.
compAsmMapCong ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (x :: Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (relY :: y -> a -> Type)
        (z :: Type)
        (eqZ :: z -> z -> Type)
        (relZ :: z -> a -> Type)
        {mf1 :: Matchability}
        {mf2 :: Matchability}
        {mg1 :: Matchability}
        {mg2 :: Matchability}
        (f1 :: x %mf1 -> y)
        (f2 :: x %mf2 -> y)
        (g1 :: y %mg1 -> z)
        (g2 :: y %mg2 -> z).
    IsSetoid z eqZ ->
    (foreach (v :: x) -> Inspect (f1 v)) ->
    (foreach (v :: x) -> Inspect (f2 v)) ->
    (foreach (w :: y) -> Inspect (g1 w)) ->
    (foreach (w :: y) -> Inspect (g2 w)) ->
    AsmMap a app y eqY relY z eqZ relZ g1 ->
    AsmMapEq x y eqY f1 f2 ->
    AsmMapEq y z eqZ g1 g2 ->
    AsmMapEq x z eqZ (CompFun g1 f1) (CompFun g2 f2)
compAsmMapCong sz evF1 evF2 evG1 evG2 (MkAsmMap congG1 _) (MkAsmMapEq eqF) (MkAsmMapEq eqG) =
    MkAsmMapEq
        ( \v -> case evF1 v of
            Reveal f1v Refl -> case evF2 v of
                Reveal f2v Refl -> case evG1 f1v of
                    Reveal g1f1v Refl -> case evG1 f2v of
                        Reveal g1f2v Refl -> case evG2 f2v of
                            Reveal g2f2v Refl ->
                                setTrans sz g1f1v g1f2v g2f2v (congG1 f1v f2v (eqF v)) (eqG f2v)
        )

-- | Left identity law of explicit assembly maps: @IdFun . f ~ f@.
asmMapIdLeft ::
    forall (x :: Type) (y :: Type) (eqY :: y -> y -> Type) {mf :: Matchability} (f :: x %mf -> y).
    IsSetoid y eqY ->
    (foreach (v :: x) -> Inspect (f v)) ->
    AsmMapEq x y eqY (CompFun (IdFun y) f) f
asmMapIdLeft sy evF = MkAsmMapEq (\v -> case evF v of Reveal fv Refl -> setRefl sy fv)

-- | Right identity law of explicit assembly maps: @f . IdFun ~ f@.
asmMapIdRight ::
    forall (x :: Type) (y :: Type) (eqY :: y -> y -> Type) {mf :: Matchability} (f :: x %mf -> y).
    IsSetoid y eqY ->
    (foreach (v :: x) -> Inspect (f v)) ->
    AsmMapEq x y eqY (CompFun f (IdFun x)) f
asmMapIdRight sy evF = MkAsmMapEq (\v -> case evF v of Reveal fv Refl -> setRefl sy fv)

-- | Associativity of composition of explicit assembly maps: @h . (g . f) ~ (h . g) . f@.
asmMapAssoc ::
    forall
        (x :: Type)
        (y :: Type)
        (z :: Type)
        (w :: Type)
        (eqW :: w -> w -> Type)
        {mf :: Matchability}
        {mg :: Matchability}
        {mh :: Matchability}
        (f :: x %mf -> y)
        (g :: y %mg -> z)
        (h :: z %mh -> w).
    IsSetoid w eqW ->
    (foreach (v :: x) -> Inspect (f v)) ->
    (foreach (u :: y) -> Inspect (g u)) ->
    (foreach (t :: z) -> Inspect (h t)) ->
    AsmMapEq x w eqW (CompFun h (CompFun g f)) (CompFun (CompFun h g) f)
asmMapAssoc sw evF evG evH =
    MkAsmMapEq
        ( \v -> case evF v of
            Reveal fv Refl -> case evG fv of
                Reveal gfv Refl -> case evH gfv of
                    Reveal hgfv Refl -> setRefl sw hgfv
        )

-- ---------------------------------------------------------------------------
-- Relational-graph morphisms (AsmMor) and category laws
-- ---------------------------------------------------------------------------

-- | The tracker law for a relational-graph morphism @gr :: x -> y -> Type@.
type RelTrackedBy ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    forall (x :: Type) ->
    (x -> a -> Type) ->
    forall (y :: Type) ->
    (y -> a -> Type) ->
    (x -> y -> Type) ->
    a ->
    Type
data RelTrackedBy a app x relX y relY gr r where
    MkRelTrackedBy ::
        forall
            (a :: Type)
            {m :: Matchability}
            (app :: a %m -> a %m -> a)
            (x :: Type)
            (relX :: x -> a -> Type)
            (y :: Type)
            (relY :: y -> a -> Type)
            (gr :: x -> y -> Type)
            (r :: a).
        (foreach (v :: x) (w :: y) (rx :: a) -> gr v w -> relX v rx -> relY w (app r rx)) ->
        RelTrackedBy a app x relX y relY gr r

{- | A morphism in @Asm(A)@ presented by its functional graph relation @gr@.
See Note [Assemblies over a combinatory algebra].
-}
type AsmMor ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    forall (x :: Type) ->
    (x -> x -> Type) ->
    (x -> a -> Type) ->
    forall (y :: Type) ->
    (y -> y -> Type) ->
    (y -> a -> Type) ->
    (x -> y -> Type) ->
    Type
data AsmMor a app x eqX relX y eqY relY gr where
    MkAsmMor ::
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
            (gr :: x -> y -> Type).
        { morTotal :: foreach (v :: x) -> Exists (gr v)
        , morFunc ::
            foreach (v1 :: x) (v2 :: x) (w1 :: y) (w2 :: y) ->
            eqX v1 v2 ->
            gr v1 w1 ->
            gr v2 w2 ->
            eqY w1 w2
        , morClosedY ::
            foreach (v :: x) (w1 :: y) (w2 :: y) ->
            eqY w1 w2 ->
            gr v w1 ->
            gr v w2
        , morTracked :: Exists (RelTrackedBy a app x relX y relY gr)
        } ->
        AsmMor a app x eqX relX y eqY relY gr

-- | Equality of assembly morphisms: compares outputs up to @eqY@ and ignores trackers.
type AsmMorEq ::
    forall (x :: Type) ->
    forall (y :: Type) ->
    (y -> y -> Type) ->
    (x -> y -> Type) ->
    (x -> y -> Type) ->
    Type
data AsmMorEq x y eqY gr1 gr2 where
    MkAsmMorEq ::
        forall (x :: Type) (y :: Type) (eqY :: y -> y -> Type) (gr1 :: x -> y -> Type) (gr2 :: x -> y -> Type).
        (foreach (v :: x) (w1 :: y) (w2 :: y) -> gr1 v w1 -> gr2 v w2 -> eqY w1 w2) ->
        AsmMorEq x y eqY gr1 gr2

-- | The functional graph of an explicit function @f :: x %mf -> y@ up to @eqY@.
type FunGraph ::
    forall (x :: Type) ->
    forall (y :: Type) ->
    (y -> y -> Type) ->
    forall {mf :: Matchability}.
    (x %mf -> y) ->
    x ->
    y ->
    Type
data FunGraph x y eqY f v w where
    MkFunGraph ::
        forall (x :: Type) (y :: Type) (eqY :: y -> y -> Type) {mf :: Matchability} (f :: x %mf -> y) (v :: x) (w :: y).
        eqY (f v) w ->
        FunGraph x y eqY f v w

-- | Embed any explicit 'AsmMap' with an evaluator into 'AsmMor'.
funToAsmMor ::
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
        {mf :: Matchability}
        (f :: x %mf -> y).
    Assembly a eqv y eqY relY ->
    (foreach (v :: x) -> Inspect (f v)) ->
    AsmMap a app x eqX relX y eqY relY f ->
    AsmMor a app x eqX relX y eqY relY (FunGraph x y eqY f)
funToAsmMor asmY evF (MkAsmMap congF (MkExists rf (MkTrackedBy runF))) =
    let sy = asmSetoid asmY
     in MkAsmMor
            { morTotal = \v -> case evF v of
                Reveal fv Refl -> MkExists fv (MkFunGraph (setRefl sy fv))
            , morFunc = \v1 v2 w1 w2 eqx (MkFunGraph e1) (MkFunGraph e2) -> case evF v1 of
                Reveal fv1 Refl -> case evF v2 of
                    Reveal fv2 Refl ->
                        setTrans
                            sy
                            w1
                            fv1
                            w2
                            (setSym sy fv1 w1 e1)
                            (setTrans sy fv1 fv2 w2 (congF v1 v2 eqx) e2)
            , morClosedY = \v w1 w2 eqy (MkFunGraph e1) -> case evF v of
                Reveal fv Refl -> MkFunGraph (setTrans sy fv w1 w2 e1 eqy)
            , morTracked =
                MkExists
                    rf
                    ( MkRelTrackedBy
                        ( \v w rx (MkFunGraph e) rvx -> case evF v of
                            Reveal fv Refl -> asmRespectsEq asmY fv w e (runF v rx rvx)
                        )
                    )
            }

-- | Reflexivity of 'AsmMorEq'.
asmMorEqRefl ::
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
        (gr :: x -> y -> Type).
    IsSetoid x eqX ->
    AsmMor a app x eqX relX y eqY relY gr ->
    AsmMorEq x y eqY gr gr
asmMorEqRefl sx mor = MkAsmMorEq (\v w1 w2 g1 g2 -> morFunc mor v v w1 w2 (setRefl sx v) g1 g2)

-- | Symmetry of 'AsmMorEq'.
asmMorEqSym ::
    forall (x :: Type) (y :: Type) (eqY :: y -> y -> Type) (gr1 :: x -> y -> Type) (gr2 :: x -> y -> Type).
    IsSetoid y eqY ->
    AsmMorEq x y eqY gr1 gr2 ->
    AsmMorEq x y eqY gr2 gr1
asmMorEqSym sy (MkAsmMorEq eq) = MkAsmMorEq (\v w2 w1 g2 g1 -> setSym sy w1 w2 (eq v w1 w2 g1 g2))

-- | Transitivity of 'AsmMorEq'.
asmMorEqTrans ::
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
        (gr1 :: x -> y -> Type)
        (gr2 :: x -> y -> Type)
        (gr3 :: x -> y -> Type).
    IsSetoid y eqY ->
    AsmMor a app x eqX relX y eqY relY gr2 ->
    AsmMorEq x y eqY gr1 gr2 ->
    AsmMorEq x y eqY gr2 gr3 ->
    AsmMorEq x y eqY gr1 gr3
asmMorEqTrans sy mor2 (MkAsmMorEq eq12) (MkAsmMorEq eq23) =
    MkAsmMorEq
        ( \v w1 w3 g1 g3 -> case morTotal mor2 v of
            MkExists w2 g2 -> setTrans sy w1 w2 w3 (eq12 v w1 w2 g1 g2) (eq23 v w2 w3 g2 g3)
        )

-- | Identity morphism in @Asm(A)@, with graph @eqX@ and tracker @I = S K K@.
idAsmMor ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    Assembly a eqv x eqX relX ->
    AsmMor a app x eqX relX x eqX relX eqX
idAsmMor k s ca asmX =
    let sx = asmSetoid asmX
     in case iComb k s ca of
            Reveal i Refl ->
                MkAsmMor
                    { morTotal = \v -> MkExists v (setRefl sx v)
                    , morFunc = \v1 v2 w1 w2 eq12 e1 e2 ->
                        setTrans sx w1 v1 w2 (setSym sx v1 w1 e1) (setTrans sx v1 v2 w2 eq12 e2)
                    , morClosedY = \v w1 w2 e12 ev1 -> setTrans sx v w1 w2 ev1 e12
                    , morTracked =
                        MkExists
                            i
                            ( MkRelTrackedBy
                                (\v w rx eq rvx -> asmSaturated asmX w (iCombLaw k ca rx) (asmRespectsEq asmX v w eq rvx))
                            )
                    }

-- | Composition of morphisms in @Asm(A)@ (diagrammatic order: @f@ then @g@), tracked by @B rg rf@.
compAsmMor ::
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
    Assembly a eqv z eqZ relZ ->
    AsmMor a app x eqX relX y eqY relY grF ->
    AsmMor a app y eqY relY z eqZ relZ grG ->
    AsmMor a app x eqX relX z eqZ relZ (CompRel grF grG)
compAsmMor k s ca asmZ morF morG =
    case morTracked morF of
        MkExists rf (MkRelTrackedBy runF) -> case morTracked morG of
            MkExists rg (MkRelTrackedBy runG) -> case bComb k s ca rg rf of
                Reveal compR Refl ->
                    MkAsmMor
                        { morTotal = \v -> case morTotal morF v of
                            MkExists w fw -> case morTotal morG w of
                                MkExists u gu -> MkExists u (MkCompRel w fw gu)
                        , morFunc = \v1 v2 u1 u2 eqx (MkCompRel w1 fw1 gu1) (MkCompRel w2 fw2 gu2) ->
                            morFunc morG w1 w2 u1 u2 (morFunc morF v1 v2 w1 w2 eqx fw1 fw2) gu1 gu2
                        , morClosedY = \_ u1 u2 equ (MkCompRel w fw gu1) ->
                            MkCompRel w fw (morClosedY morG w u1 u2 equ gu1)
                        , morTracked =
                            MkExists
                                compR
                                ( MkRelTrackedBy
                                    ( \v u rx (MkCompRel w fw gu) rvx -> case caApply ca rf rx of
                                        Reveal rfx Refl ->
                                            asmSaturated
                                                asmZ
                                                u
                                                (bCombLaw k ca rg rf rx)
                                                (runG w u rfx gu (runF v w rx fw rvx))
                                    )
                                )
                        }

-- | Congruence of composition with respect to 'AsmMorEq' (@∘-resp-≈@).
compAsmMorCong ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (x :: Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (relY :: y -> a -> Type)
        (z :: Type)
        (eqZ :: z -> z -> Type)
        (relZ :: z -> a -> Type)
        (grF1 :: x -> y -> Type)
        (grF2 :: x -> y -> Type)
        (grG1 :: y -> z -> Type)
        (grG2 :: y -> z -> Type).
    IsSetoid z eqZ ->
    AsmMor a app y eqY relY z eqZ relZ grG1 ->
    AsmMorEq x y eqY grF1 grF2 ->
    AsmMorEq y z eqZ grG1 grG2 ->
    AsmMorEq x z eqZ (CompRel grF1 grG1) (CompRel grF2 grG2)
compAsmMorCong sz morG1 (MkAsmMorEq eqF) (MkAsmMorEq eqG) =
    MkAsmMorEq
        ( \v u1 u2 (MkCompRel w1 fw1 gu1) (MkCompRel w2 fw2 gu2) ->
            case morTotal morG1 w2 of
                MkExists u12 gu12 ->
                    setTrans
                        sz
                        u1
                        u12
                        u2
                        (morFunc morG1 w1 w2 u1 u12 (eqF v w1 w2 fw1 fw2) gu1 gu12)
                        (eqG w2 u12 u2 gu12 gu2)
        )

-- | Left identity law in diagrammatic order (@f ; id ~ f@).
asmMorIdLeft ::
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
    AsmMorEq x y eqY (CompRel grF eqY) grF
asmMorIdLeft sx sy morF =
    MkAsmMorEq
        ( \v w1 w2 (MkCompRel w0 fw0 eq01) fw2 ->
            setTrans sy w1 w0 w2 (setSym sy w0 w1 eq01) (morFunc morF v v w0 w2 (setRefl sx v) fw0 fw2)
        )

-- | Right identity law in diagrammatic order (@id ; f ~ f@).
asmMorIdRight ::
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
    AsmMor a app x eqX relX y eqY relY grF ->
    AsmMorEq x y eqY (CompRel eqX grF) grF
asmMorIdRight sx morF =
    MkAsmMorEq
        ( \v w1 w2 (MkCompRel v0 eqv0 fv0) fv ->
            morFunc morF v0 v w1 w2 (setSym sx v v0 eqv0) fv0 fv
        )

-- | Associativity of composition (@(f ; g) ; h ~ f ; (g ; h)@).
asmMorAssoc ::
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
        (z :: Type)
        (eqZ :: z -> z -> Type)
        (relZ :: z -> a -> Type)
        (w :: Type)
        (eqW :: w -> w -> Type)
        (relW :: w -> a -> Type)
        (grF :: x -> y -> Type)
        (grG :: y -> z -> Type)
        (grH :: z -> w -> Type).
    IsSetoid x eqX ->
    AsmMor a app x eqX relX y eqY relY grF ->
    AsmMor a app y eqY relY z eqZ relZ grG ->
    AsmMor a app z eqZ relZ w eqW relW grH ->
    AsmMorEq x w eqW (CompRel (CompRel grF grG) grH) (CompRel grF (CompRel grG grH))
asmMorAssoc sx morF morG morH =
    MkAsmMorEq
        ( \v u1 u2 (MkCompRel z1 (MkCompRel y1 fy1 gz1) hu1) (MkCompRel y2 fy2 (MkCompRel z2 gz2 hu2)) ->
            morFunc
                morH
                z1
                z2
                u1
                u2
                (morFunc morG y1 y2 z1 z2 (morFunc morF v v y1 y2 (setRefl sx v) fy1 fy2) gz1 gz2)
                hu1
                hu2
        )

-- ---------------------------------------------------------------------------
-- Terminal object
-- ---------------------------------------------------------------------------

-- | Carrier of the terminal assembly @1@.
type AsmUnit :: Type
data AsmUnit = MkAsmUnit

-- | Trivial setoid equivalence on 'AsmUnit'.
type UnitEq :: AsmUnit -> AsmUnit -> Type
data UnitEq u1 u2 where
    MkUnitEq :: forall (u1 :: AsmUnit) (u2 :: AsmUnit). UnitEq u1 u2

-- | Realizability relation of the terminal assembly: every algebra element realizes 'MkAsmUnit'.
type UnitReal :: forall (a :: Type) -> AsmUnit -> a -> Type
data UnitReal a u r where
    MkUnitReal :: forall (a :: Type) (u :: AsmUnit) (r :: a). UnitReal a u r

-- | The terminal assembly @1@ over any combinatory algebra.
unitAssembly ::
    forall (a :: Type) (eqv :: a -> a -> Type).
    foreach (k :: a) ->
    Assembly a eqv AsmUnit UnitEq (UnitReal a)
unitAssembly k =
    MkAssembly
        { asmSetoid =
            MkIsSetoid
                { setRefl = \_ -> MkUnitEq
                , setSym = \_ _ MkUnitEq -> MkUnitEq
                , setTrans = \_ _ _ MkUnitEq MkUnitEq -> MkUnitEq
                }
        , asmInhabited = \_ -> MkExists k MkUnitReal
        , asmSaturated = \_ _ MkUnitReal -> MkUnitReal
        , asmRespectsEq = \_ _ _ MkUnitReal -> MkUnitReal
        }

-- | Graph of the unique morphism into the terminal assembly.
type BangGr :: forall (x :: Type) -> x -> AsmUnit -> Type
data BangGr x v u where
    MkBangGr :: forall (x :: Type) (v :: x) (u :: AsmUnit). BangGr x v u

-- | The unique morphism @X -> 1@, tracked by @I = S K K@.
bangAsmMor ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmMor a app x eqX relX AsmUnit UnitEq (UnitReal a) (BangGr x)
bangAsmMor k s ca = case iComb k s ca of
    Reveal i Refl ->
        MkAsmMor
            { morTotal = \_ -> MkExists MkAsmUnit MkBangGr
            , morFunc = \_ _ _ _ _ _ _ -> MkUnitEq
            , morClosedY = \_ _ _ _ _ -> MkBangGr
            , morTracked = MkExists i (MkRelTrackedBy (\_ _ _ _ _ -> MkUnitReal))
            }

-- | Uniqueness of morphisms into the terminal assembly: any two morphisms @X -> 1@ are equal.
bangAsmUnique ::
    forall (x :: Type) (gr1 :: x -> AsmUnit -> Type) (gr2 :: x -> AsmUnit -> Type).
    AsmMorEq x AsmUnit UnitEq gr1 gr2
bangAsmUnique = MkAsmMorEq (\_ _ _ _ _ -> MkUnitEq)

-- ---------------------------------------------------------------------------
-- Binary products
-- ---------------------------------------------------------------------------

-- | Carrier of the binary product assembly @X × Y@.
type AsmPair :: Type -> Type -> Type
data AsmPair x y = MkAsmPair x y

-- | First component of 'AsmPair'.
asmFst :: forall {x :: Type} {y :: Type}. AsmPair x y -> x
asmFst (MkAsmPair vx _) = vx

-- | Second component of 'AsmPair'.
asmSnd :: forall {x :: Type} {y :: Type}. AsmPair x y -> y
asmSnd (MkAsmPair _ vy) = vy

-- | Componentwise setoid equivalence on 'AsmPair'.
type ProdEq :: forall {x :: Type} {y :: Type}. (x -> x -> Type) -> (y -> y -> Type) -> AsmPair x y -> AsmPair x y -> Type
data ProdEq eqX eqY p1 p2 where
    MkProdEq ::
        forall {x :: Type} {y :: Type} (eqX :: x -> x -> Type) (eqY :: y -> y -> Type) (x1 :: x) (y1 :: y) (x2 :: x) (y2 :: y).
        eqX x1 x2 ->
        eqY y1 y2 ->
        ProdEq eqX eqY (MkAsmPair x1 y1) (MkAsmPair x2 y2)

{- | Realizability relation of the binary product assembly:
@r@ realizes @(vx, vy)@ when @r K@ realizes @vx@ and @r (K I)@ realizes @vy@.
-}
type ProdReal ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    a ->
    a ->
    forall (x :: Type) ->
    (x -> a -> Type) ->
    forall (y :: Type) ->
    (y -> a -> Type) ->
    AsmPair x y ->
    a ->
    Type
data ProdReal a app k s x relX y relY p r where
    MkProdReal ::
        forall
            (a :: Type)
            {m :: Matchability}
            (app :: a %m -> a %m -> a)
            (k :: a)
            (s :: a)
            (x :: Type)
            (relX :: x -> a -> Type)
            (y :: Type)
            (relY :: y -> a -> Type)
            (vx :: x)
            (vy :: y)
            (r :: a).
        relX vx (app r k) ->
        relY vy (app r (app k (app (app s k) k))) ->
        ProdReal a app k s x relX y relY (MkAsmPair vx vy) r

-- | Reflexivity of 'ProdEq'.
prodSetRefl ::
    forall (x :: Type) (eqX :: x -> x -> Type) (y :: Type) (eqY :: y -> y -> Type).
    IsSetoid x eqX ->
    IsSetoid y eqY ->
    foreach (p :: AsmPair x y) ->
    ProdEq eqX eqY p p
prodSetRefl sx sy (MkAsmPair vx vy) = MkProdEq (setRefl sx vx) (setRefl sy vy)

-- | Inhabitation of 'ProdReal'.
prodInhabited ::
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
    foreach (p :: AsmPair x y) ->
    Exists (ProdReal a app k s x relX y relY p)
prodInhabited k s ca asmX asmY (MkAsmPair vx vy) =
    case asmInhabited asmX vx of
        MkExists rx rvx -> case asmInhabited asmY vy of
            MkExists ry rvy -> case pairComb k s ca rx ry of
                Reveal pr Refl ->
                    MkExists
                        pr
                        ( MkProdReal
                            (asmSaturated asmX vx (pairFstLaw k s ca rx ry) rvx)
                            (asmSaturated asmY vy (pairSndLaw k s ca rx ry) rvy)
                        )

-- | The binary product assembly @X × Y@.
prodAssembly ::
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
    Assembly a eqv (AsmPair x y) (ProdEq eqX eqY) (ProdReal a app k s x relX y relY)
prodAssembly k s ca asmX asmY =
    let sx = asmSetoid asmX
        sy = asmSetoid asmY
     in MkAssembly
            { asmSetoid =
                MkIsSetoid
                    { setRefl = prodSetRefl sx sy
                    , setSym = \p1 p2 ep -> case p1 of
                        MkAsmPair x1 y1 -> case p2 of
                            MkAsmPair x2 y2 -> case ep of
                                MkProdEq ex ey -> MkProdEq (setSym sx x1 x2 ex) (setSym sy y1 y2 ey)
                    , setTrans = \p1 p2 p3 ep1 ep2 -> case p1 of
                        MkAsmPair x1 y1 -> case p2 of
                            MkAsmPair x2 y2 -> case p3 of
                                MkAsmPair x3 y3 -> case ep1 of
                                    MkProdEq ex1 ey1 -> case ep2 of
                                        MkProdEq ex2 ey2 -> MkProdEq (setTrans sx x1 x2 x3 ex1 ex2) (setTrans sy y1 y2 y3 ey1 ey2)
                    }
            , asmInhabited = prodInhabited k s ca asmX asmY
            , asmSaturated = \p eq pr -> case p of
                MkAsmPair vx vy -> case pr of
                    MkProdReal px py -> case iComb k s ca of
                        Reveal i Refl -> case caApply ca k i of
                            Reveal ki Refl ->
                                MkProdReal
                                    (asmSaturated asmX vx (caAppL ca k eq) px)
                                    (asmSaturated asmY vy (caAppL ca ki eq) py)
            , asmRespectsEq = \p1 p2 ep pr -> case p1 of
                MkAsmPair x1 y1 -> case p2 of
                    MkAsmPair x2 y2 -> case ep of
                        MkProdEq ex ey -> case pr of
                            MkProdReal px py ->
                                MkProdReal (asmRespectsEq asmX x1 x2 ex px) (asmRespectsEq asmY y1 y2 ey py)
            }

-- | Graph of the first product projection @fst : X × Y -> X@.
type FstGr :: forall (x :: Type) (y :: Type) -> (x -> x -> Type) -> AsmPair x y -> x -> Type
data FstGr x y eqX p vx where
    MkFstGr :: forall (x :: Type) (y :: Type) (eqX :: x -> x -> Type) (vx :: x) (vy :: y) (vx' :: x). eqX vx vx' -> FstGr x y eqX (MkAsmPair vx vy) vx'

-- | Graph of the second product projection @snd : X × Y -> Y@.
type SndGr :: forall (x :: Type) (y :: Type) -> (y -> y -> Type) -> AsmPair x y -> y -> Type
data SndGr x y eqY p vy where
    MkSndGr :: forall (x :: Type) (y :: Type) (eqY :: y -> y -> Type) (vx :: x) (vy :: y) (vy' :: y). eqY vy vy' -> SndGr x y eqY (MkAsmPair vx vy) vy'

-- | Graph of the pairing morphism @<f, g> : Z -> X × Y@.
type PairGr ::
    forall (z :: Type) (x :: Type) (y :: Type) ->
    (z -> x -> Type) ->
    (z -> y -> Type) ->
    z ->
    AsmPair x y ->
    Type
data PairGr z x y grF grG vz p where
    MkPairGr ::
        forall (z :: Type) (x :: Type) (y :: Type) (grF :: z -> x -> Type) (grG :: z -> y -> Type) (vz :: z) (vx :: x) (vy :: y).
        grF vz vx ->
        grG vz vy ->
        PairGr z x y grF grG vz (MkAsmPair vx vy)

-- | Totality of the first product projection graph.
fstMorTotal ::
    forall (x :: Type) (y :: Type) (eqX :: x -> x -> Type).
    IsSetoid x eqX ->
    foreach (p :: AsmPair x y) ->
    Exists (FstGr x y eqX p)
fstMorTotal sx (MkAsmPair vx _) = MkExists vx (MkFstGr (setRefl sx vx))

-- | Totality of the second product projection graph.
sndMorTotal ::
    forall (x :: Type) (y :: Type) (eqY :: y -> y -> Type).
    IsSetoid y eqY ->
    foreach (p :: AsmPair x y) ->
    Exists (SndGr x y eqY p)
sndMorTotal sy (MkAsmPair _ vy) = MkExists vy (MkSndGr (setRefl sy vy))

-- | First product projection @fst : X × Y -> X@, tracked by @fstComb = S I (K K)@.
fstAsmMor ::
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
    AsmMor a app (AsmPair x y) (ProdEq eqX eqY) (ProdReal a app k s x relX y relY) x eqX relX (FstGr x y eqX)
fstAsmMor k s ca asmX =
    let sx = asmSetoid asmX
     in case fstComb k s ca of
            Reveal fc Refl ->
                MkAsmMor
                    { morTotal = fstMorTotal sx
                    , morFunc = \p1 p2 w1 w2 ep f1 f2 -> case p1 of
                        MkAsmPair x1 _ -> case p2 of
                            MkAsmPair x2 _ -> case ep of
                                MkProdEq ex _ -> case f1 of
                                    MkFstGr e1 -> case f2 of
                                        MkFstGr e2 -> setTrans sx w1 x1 w2 (setSym sx x1 w1 e1) (setTrans sx x1 x2 w2 ex e2)
                    , morClosedY = \p0 w1 w2 eqw f1 -> case p0 of
                        MkAsmPair x0 _ -> case f1 of
                            MkFstGr e1 -> MkFstGr (setTrans sx x0 w1 w2 e1 eqw)
                    , morTracked =
                        MkExists
                            fc
                            ( MkRelTrackedBy
                                ( \p0 w r f0 pr -> case p0 of
                                    MkAsmPair x0 _ -> case f0 of
                                        MkFstGr e -> case pr of
                                            MkProdReal px _ ->
                                                asmSaturated asmX w (fstCombLaw k s ca r) (asmRespectsEq asmX x0 w e px)
                                )
                            )
                    }

-- | Second product projection @snd : X × Y -> Y@, tracked by @sndComb = S I (K (K I))@.
sndAsmMor ::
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
    Assembly a eqv y eqY relY ->
    AsmMor a app (AsmPair x y) (ProdEq eqX eqY) (ProdReal a app k s x relX y relY) y eqY relY (SndGr x y eqY)
sndAsmMor k s ca asmY =
    let sy = asmSetoid asmY
     in case sndComb k s ca of
            Reveal sc Refl ->
                MkAsmMor
                    { morTotal = sndMorTotal sy
                    , morFunc = \p1 p2 w1 w2 ep f1 f2 -> case p1 of
                        MkAsmPair _ y1 -> case p2 of
                            MkAsmPair _ y2 -> case ep of
                                MkProdEq _ ey -> case f1 of
                                    MkSndGr e1 -> case f2 of
                                        MkSndGr e2 -> setTrans sy w1 y1 w2 (setSym sy y1 w1 e1) (setTrans sy y1 y2 w2 ey e2)
                    , morClosedY = \p0 w1 w2 eqw f1 -> case p0 of
                        MkAsmPair _ y0 -> case f1 of
                            MkSndGr e1 -> MkSndGr (setTrans sy y0 w1 w2 e1 eqw)
                    , morTracked =
                        MkExists
                            sc
                            ( MkRelTrackedBy
                                ( \p0 w r f0 pr -> case p0 of
                                    MkAsmPair _ y0 -> case f0 of
                                        MkSndGr e -> case pr of
                                            MkProdReal _ py ->
                                                asmSaturated asmY w (sndCombLaw k s ca r) (asmRespectsEq asmY y0 w e py)
                                )
                            )
                    }

-- | Pairing morphism @<f, g> : Z -> X × Y@, tracked by 'forkComb'.
pairAsmMor ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (z :: Type)
        (eqZ :: z -> z -> Type)
        (relZ :: z -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (relY :: y -> a -> Type)
        (grF :: z -> x -> Type)
        (grG :: z -> y -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    Assembly a eqv x eqX relX ->
    Assembly a eqv y eqY relY ->
    AsmMor a app z eqZ relZ x eqX relX grF ->
    AsmMor a app z eqZ relZ y eqY relY grG ->
    AsmMor
        a
        app
        z
        eqZ
        relZ
        (AsmPair x y)
        (ProdEq eqX eqY)
        (ProdReal a app k s x relX y relY)
        (PairGr z x y grF grG)
pairAsmMor k s ca asmX asmY morF morG =
    case morTracked morF of
        MkExists rf (MkRelTrackedBy runF) -> case morTracked morG of
            MkExists rg (MkRelTrackedBy runG) -> case forkComb k s ca rf rg of
                Reveal fk Refl ->
                    MkAsmMor
                        { morTotal = \vz -> case morTotal morF vz of
                            MkExists vx fx -> case morTotal morG vz of
                                MkExists vy gy -> MkExists (MkAsmPair vx vy) (MkPairGr fx gy)
                        , morFunc = \z1 z2 p1 p2 eqz g1 g2 -> case p1 of
                            MkAsmPair x1 y1 -> case p2 of
                                MkAsmPair x2 y2 -> case g1 of
                                    MkPairGr fx1 gy1 -> case g2 of
                                        MkPairGr fx2 gy2 ->
                                            MkProdEq (morFunc morF z1 z2 x1 x2 eqz fx1 fx2) (morFunc morG z1 z2 y1 y2 eqz gy1 gy2)
                        , morClosedY = \vz p1 p2 ep g1 -> case p1 of
                            MkAsmPair x1 y1 -> case p2 of
                                MkAsmPair x2 y2 -> case ep of
                                    MkProdEq ex ey -> case g1 of
                                        MkPairGr fx1 gy1 ->
                                            MkPairGr (morClosedY morF vz x1 x2 ex fx1) (morClosedY morG vz y1 y2 ey gy1)
                        , morTracked =
                            MkExists
                                fk
                                ( MkRelTrackedBy
                                    ( \vz p rz gp rvz -> case p of
                                        MkAsmPair vx vy -> case gp of
                                            MkPairGr fx gy ->
                                                MkProdReal
                                                    (asmSaturated asmX vx (forkFstLaw k s ca rf rg rz) (runF vz vx rz fx rvz))
                                                    (asmSaturated asmY vy (forkSndLaw k s ca rf rg rz) (runG vz vy rz gy rvz))
                                    )
                                )
                        }

-- | First beta law of binary products: @<f, g> ; fst ~ f@.
prodBetaFst ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (z :: Type)
        (eqZ :: z -> z -> Type)
        (relZ :: z -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type)
        (y :: Type)
        (grF :: z -> x -> Type)
        (grG :: z -> y -> Type).
    IsSetoid z eqZ ->
    IsSetoid x eqX ->
    AsmMor a app z eqZ relZ x eqX relX grF ->
    AsmMorEq z x eqX (CompRel (PairGr z x y grF grG) (FstGr x y eqX)) grF
prodBetaFst sz sx morF =
    MkAsmMorEq
        ( \vz w1 w2 (MkCompRel (MkAsmPair x0 _) (MkPairGr fx0 _) (MkFstGr eq01)) fw2 ->
            setTrans sx w1 x0 w2 (setSym sx x0 w1 eq01) (morFunc morF vz vz x0 w2 (setRefl sz vz) fx0 fw2)
        )

-- | Second beta law of binary products: @<f, g> ; snd ~ g@.
prodBetaSnd ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (z :: Type)
        (eqZ :: z -> z -> Type)
        (relZ :: z -> a -> Type)
        (x :: Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (relY :: y -> a -> Type)
        (grF :: z -> x -> Type)
        (grG :: z -> y -> Type).
    IsSetoid z eqZ ->
    IsSetoid y eqY ->
    AsmMor a app z eqZ relZ y eqY relY grG ->
    AsmMorEq z y eqY (CompRel (PairGr z x y grF grG) (SndGr x y eqY)) grG
prodBetaSnd sz sy morG =
    MkAsmMorEq
        ( \vz w1 w2 (MkCompRel (MkAsmPair _ y0) (MkPairGr _ gy0) (MkSndGr eq01)) gw2 ->
            setTrans sy w1 y0 w2 (setSym sy y0 w1 eq01) (morFunc morG vz vz y0 w2 (setRefl sz vz) gy0 gw2)
        )

-- | Uniqueness of product pairing: if @h ; fst ~ f@ and @h ; snd ~ g@, then @h ~ <f, g>@.
prodUnique ::
    forall
        (z :: Type)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (grF :: z -> x -> Type)
        (grG :: z -> y -> Type)
        (grH :: z -> AsmPair x y -> Type).
    IsSetoid x eqX ->
    IsSetoid y eqY ->
    AsmMorEq z x eqX (CompRel grH (FstGr x y eqX)) grF ->
    AsmMorEq z y eqY (CompRel grH (SndGr x y eqY)) grG ->
    AsmMorEq z (AsmPair x y) (ProdEq eqX eqY) grH (PairGr z x y grF grG)
prodUnique sx sy (MkAsmMorEq eq1) (MkAsmMorEq eq2) =
    MkAsmMorEq
        ( \vz p1 p2 hp pg -> case p1 of
            MkAsmPair x1 y1 -> case p2 of
                MkAsmPair x2 y2 -> case pg of
                    MkPairGr fx2 gy2 ->
                        MkProdEq
                            (eq1 vz x1 x2 (MkCompRel (MkAsmPair x1 y1) hp (MkFstGr (setRefl sx x1))) fx2)
                            (eq2 vz y1 y2 (MkCompRel (MkAsmPair x1 y1) hp (MkSndGr (setRefl sy y1))) gy2)
        )

-- ---------------------------------------------------------------------------
-- Equalizers
-- ---------------------------------------------------------------------------

-- | Witness that two parallel morphisms @grF, grG : X -> Y@ agree on @v :: x@.
type EqWitness ::
    forall (x :: Type) (y :: Type) ->
    (y -> y -> Type) ->
    (x -> y -> Type) ->
    (x -> y -> Type) ->
    x ->
    Type
data EqWitness x y eqY grF grG v where
    MkEqWitness ::
        forall (x :: Type) (y :: Type) (eqY :: y -> y -> Type) (grF :: x -> y -> Type) (grG :: x -> y -> Type) (v :: x).
        foreach (w1 :: y) (w2 :: y) ->
        grF v w1 ->
        grG v w2 ->
        eqY w1 w2 ->
        EqWitness x y eqY grF grG v

-- | Carrier of the equalizer @Eq(f, g)@.
type EqObj x y eqY grF grG = Exists (EqWitness x y eqY grF grG)

-- | Setoid equivalence on 'EqObj': compares underlying elements of @X@, ignoring equalizer witnesses.
type EqEq ::
    forall (x :: Type) (y :: Type) ->
    (x -> x -> Type) ->
    forall (eqY :: y -> y -> Type) (grF :: x -> y -> Type) (grG :: x -> y -> Type) ->
    EqObj x y eqY grF grG ->
    EqObj x y eqY grF grG ->
    Type
data EqEq x y eqX eqY grF grG e1 e2 where
    MkEqEq ::
        forall
            (x :: Type)
            (y :: Type)
            (eqX :: x -> x -> Type)
            (eqY :: y -> y -> Type)
            (grF :: x -> y -> Type)
            (grG :: x -> y -> Type)
            (v1 :: x)
            (w1 :: EqWitness x y eqY grF grG v1)
            (v2 :: x)
            (w2 :: EqWitness x y eqY grF grG v2).
        eqX v1 v2 ->
        EqEq x y eqX eqY grF grG (MkExists v1 w1) (MkExists v2 w2)

-- | Realizability relation on 'EqObj': inherited directly from @X@.
type EqReal ::
    forall (a :: Type) (x :: Type) (y :: Type) ->
    (x -> a -> Type) ->
    forall (eqY :: y -> y -> Type) (grF :: x -> y -> Type) (grG :: x -> y -> Type) ->
    EqObj x y eqY grF grG ->
    a ->
    Type
data EqReal a x y relX eqY grF grG e r where
    MkEqReal ::
        forall
            (a :: Type)
            (x :: Type)
            (y :: Type)
            (relX :: x -> a -> Type)
            (eqY :: y -> y -> Type)
            (grF :: x -> y -> Type)
            (grG :: x -> y -> Type)
            (v :: x)
            (w :: EqWitness x y eqY grF grG v)
            (r :: a).
        relX v r ->
        EqReal a x y relX eqY grF grG (MkExists v w) r

-- | Reflexivity of 'EqEq'.
eqSetRefl ::
    forall (x :: Type) (y :: Type) (eqX :: x -> x -> Type) (eqY :: y -> y -> Type) (grF :: x -> y -> Type) (grG :: x -> y -> Type).
    IsSetoid x eqX ->
    foreach (e :: EqObj x y eqY grF grG) ->
    EqEq x y eqX eqY grF grG e e
eqSetRefl sx (MkExists v _) = MkEqEq (setRefl sx v)

-- | Inhabitation of 'EqReal'.
eqInhabited ::
    forall
        (a :: Type)
        (eqv :: a -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (grF :: x -> y -> Type)
        (grG :: x -> y -> Type).
    Assembly a eqv x eqX relX ->
    foreach (e :: EqObj x y eqY grF grG) ->
    Exists (EqReal a x y relX eqY grF grG e)
eqInhabited asmX (MkExists v _) = case asmInhabited asmX v of
    MkExists r rvx -> MkExists r (MkEqReal rvx)

-- | The equalizer assembly @Eq(f, g)@.
eqAssembly ::
    forall
        (a :: Type)
        (eqv :: a -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (grF :: x -> y -> Type)
        (grG :: x -> y -> Type).
    Assembly a eqv x eqX relX ->
    Assembly a eqv (EqObj x y eqY grF grG) (EqEq x y eqX eqY grF grG) (EqReal a x y relX eqY grF grG)
eqAssembly asmX =
    let sx = asmSetoid asmX
     in MkAssembly
            { asmSetoid =
                MkIsSetoid
                    { setRefl = eqSetRefl sx
                    , setSym = \e1 e2 eq -> case e1 of
                        MkExists v1 _ -> case e2 of
                            MkExists v2 _ -> case eq of
                                MkEqEq ex -> MkEqEq (setSym sx v1 v2 ex)
                    , setTrans = \e1 e2 e3 eq1 eq2 -> case e1 of
                        MkExists v1 _ -> case e2 of
                            MkExists v2 _ -> case e3 of
                                MkExists v3 _ -> case eq1 of
                                    MkEqEq ex1 -> case eq2 of
                                        MkEqEq ex2 -> MkEqEq (setTrans sx v1 v2 v3 ex1 ex2)
                    }
            , asmInhabited = eqInhabited asmX
            , asmSaturated = \e eq er -> case e of
                MkExists v _ -> case er of
                    MkEqReal rvx -> MkEqReal (asmSaturated asmX v eq rvx)
            , asmRespectsEq = \e1 e2 eq er -> case e1 of
                MkExists v1 _ -> case e2 of
                    MkExists v2 _ -> case eq of
                        MkEqEq ex -> case er of
                            MkEqReal rv1 -> MkEqReal (asmRespectsEq asmX v1 v2 ex rv1)
            }

-- | Graph of the equalizer inclusion @eqIncl : Eq(f, g) -> X@.
type EqInclGr ::
    forall (x :: Type) (y :: Type) ->
    (x -> x -> Type) ->
    forall (eqY :: y -> y -> Type) (grF :: x -> y -> Type) (grG :: x -> y -> Type) ->
    EqObj x y eqY grF grG ->
    x ->
    Type
data EqInclGr x y eqX eqY grF grG e v where
    MkEqInclGr ::
        forall
            (x :: Type)
            (y :: Type)
            (eqX :: x -> x -> Type)
            (eqY :: y -> y -> Type)
            (grF :: x -> y -> Type)
            (grG :: x -> y -> Type)
            (v0 :: x)
            (w :: EqWitness x y eqY grF grG v0)
            (v :: x).
        eqX v0 v ->
        EqInclGr x y eqX eqY grF grG (MkExists v0 w) v

-- | Graph of the mediating morphism @eqFactor : Z -> Eq(f, g)@ for @h : Z -> X@.
type EqFactorGr ::
    forall (z :: Type) (x :: Type) (y :: Type) ->
    forall (eqY :: y -> y -> Type) (grF :: x -> y -> Type) (grG :: x -> y -> Type) ->
    (z -> x -> Type) ->
    z ->
    EqObj x y eqY grF grG ->
    Type
data EqFactorGr z x y eqY grF grG grH vz e where
    MkEqFactorGr ::
        forall
            (z :: Type)
            (x :: Type)
            (y :: Type)
            (eqY :: y -> y -> Type)
            (grF :: x -> y -> Type)
            (grG :: x -> y -> Type)
            (grH :: z -> x -> Type)
            (vz :: z)
            (v :: x)
            (w :: EqWitness x y eqY grF grG v).
        grH vz v ->
        EqFactorGr z x y eqY grF grG grH vz (MkExists v w)

-- | Totality of the equalizer inclusion graph.
eqInclMorTotal ::
    forall (x :: Type) (y :: Type) (eqX :: x -> x -> Type) (eqY :: y -> y -> Type) (grF :: x -> y -> Type) (grG :: x -> y -> Type).
    IsSetoid x eqX ->
    foreach (e :: EqObj x y eqY grF grG) ->
    Exists (EqInclGr x y eqX eqY grF grG e)
eqInclMorTotal sx (MkExists v _) = MkExists v (MkEqInclGr (setRefl sx v))

-- | The equalizer inclusion @eqIncl : Eq(f, g) -> X@, tracked by @I = S K K@.
eqInclAsmMor ::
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
        (grF :: x -> y -> Type)
        (grG :: x -> y -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    Assembly a eqv x eqX relX ->
    AsmMor
        a
        app
        (EqObj x y eqY grF grG)
        (EqEq x y eqX eqY grF grG)
        (EqReal a x y relX eqY grF grG)
        x
        eqX
        relX
        (EqInclGr x y eqX eqY grF grG)
eqInclAsmMor k s ca asmX =
    let sx = asmSetoid asmX
     in case iComb k s ca of
            Reveal i Refl ->
                MkAsmMor
                    { morTotal = eqInclMorTotal sx
                    , morFunc = \e1 e2 u1 u2 eq g1 g2 -> case e1 of
                        MkExists v1 _ -> case e2 of
                            MkExists v2 _ -> case eq of
                                MkEqEq eq12 -> case g1 of
                                    MkEqInclGr i1 -> case g2 of
                                        MkEqInclGr i2 -> setTrans sx u1 v1 u2 (setSym sx v1 u1 i1) (setTrans sx v1 v2 u2 eq12 i2)
                    , morClosedY = \e0 u1 u2 equ g1 -> case e0 of
                        MkExists v0 _ -> case g1 of
                            MkEqInclGr i1 -> MkEqInclGr (setTrans sx v0 u1 u2 i1 equ)
                    , morTracked =
                        MkExists
                            i
                            ( MkRelTrackedBy
                                ( \e0 u rx g0 er -> case e0 of
                                    MkExists v0 _ -> case g0 of
                                        MkEqInclGr e -> case er of
                                            MkEqReal rv0 ->
                                                asmSaturated asmX u (iCombLaw k ca rx) (asmRespectsEq asmX v0 u e rv0)
                                )
                            )
                    }

-- | The equalizer inclusion equalizes @f@ and @g@: @eqIncl ; f ~ eqIncl ; g@.
eqForks ::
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
        (grF :: x -> y -> Type)
        (grG :: x -> y -> Type).
    IsSetoid x eqX ->
    IsSetoid y eqY ->
    AsmMor a app x eqX relX y eqY relY grF ->
    AsmMor a app x eqX relX y eqY relY grG ->
    AsmMorEq (EqObj x y eqY grF grG) y eqY (CompRel (EqInclGr x y eqX eqY grF grG) grF) (CompRel (EqInclGr x y eqX eqY grF grG) grG)
eqForks sx sy morF morG =
    MkAsmMorEq
        ( \e0 w1 w2 c1 c2 -> case e0 of
            MkExists v0 wit -> case wit of
                MkEqWitness wf wg fwf gwg eqfg -> case c1 of
                    MkCompRel v1 i1 fv1 -> case i1 of
                        MkEqInclGr e1 -> case c2 of
                            MkCompRel v2 i2 gv2 -> case i2 of
                                MkEqInclGr e2 ->
                                    let eF = morFunc morF v1 v0 w1 wf (setSym sx v0 v1 e1) fv1 fwf
                                        eG = morFunc morG v0 v2 wg w2 e2 gwg gv2
                                     in setTrans sy w1 wf w2 eF (setTrans sy wf wg w2 eqfg eG)
        )

-- | Pack a mediating equalizer witness into an existential 'EqFactorGr' value.
mkEqFactorExists ::
    forall
        (z :: Type)
        (x :: Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (grF :: x -> y -> Type)
        (grG :: x -> y -> Type)
        (grH :: z -> x -> Type)
        (vz :: z).
    foreach (vx :: x) (wit :: EqWitness x y eqY grF grG vx) ->
    grH vz vx ->
    Exists (EqFactorGr z x y eqY grF grG grH vz)
mkEqFactorExists vx wit hvx = MkExists (MkExists vx wit) (MkEqFactorGr hvx)

-- | Mediating morphism into the equalizer @Eq(f, g)@, keeping the tracker of @h@.
eqFactorAsmMor ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (z :: Type)
        (eqZ :: z -> z -> Type)
        (relZ :: z -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (relY :: y -> a -> Type)
        (grF :: x -> y -> Type)
        (grG :: x -> y -> Type)
        (grH :: z -> x -> Type).
    AsmMor a app x eqX relX y eqY relY grF ->
    AsmMor a app x eqX relX y eqY relY grG ->
    AsmMor a app z eqZ relZ x eqX relX grH ->
    AsmMorEq z y eqY (CompRel grH grF) (CompRel grH grG) ->
    AsmMor
        a
        app
        z
        eqZ
        relZ
        (EqObj x y eqY grF grG)
        (EqEq x y eqX eqY grF grG)
        (EqReal a x y relX eqY grF grG)
        (EqFactorGr z x y eqY grF grG grH)
eqFactorAsmMor morF morG morH (MkAsmMorEq eqFH) =
    case morTracked morH of
        MkExists rh (MkRelTrackedBy runH) ->
            MkAsmMor
                { morTotal = \vz -> case morTotal morH vz of
                    MkExists vx hvx -> case morTotal morF vx of
                        MkExists wf fwx -> case morTotal morG vx of
                            MkExists wg gwx ->
                                mkEqFactorExists
                                    vx
                                    (MkEqWitness wf wg fwx gwx (eqFH vz wf wg (MkCompRel vx hvx fwx) (MkCompRel vx hvx gwx)))
                                    hvx
                , morFunc = \z1 z2 e1 e2 eqz g1 g2 -> case e1 of
                    MkExists v1 _ -> case e2 of
                        MkExists v2 _ -> case g1 of
                            MkEqFactorGr h1 -> case g2 of
                                MkEqFactorGr h2 -> MkEqEq (morFunc morH z1 z2 v1 v2 eqz h1 h2)
                , morClosedY = \vz e1 e2 eq g1 -> case e1 of
                    MkExists v1 _ -> case e2 of
                        MkExists v2 _ -> case eq of
                            MkEqEq ex -> case g1 of
                                MkEqFactorGr h1 -> MkEqFactorGr (morClosedY morH vz v1 v2 ex h1)
                , morTracked =
                    MkExists
                        rh
                        ( MkRelTrackedBy
                            ( \vz e rz g rvz -> case e of
                                MkExists vx _ -> case g of
                                    MkEqFactorGr hvx -> MkEqReal (runH vz vx rz hvx rvz)
                            )
                        )
                }

-- | Beta law of equalizers: @eqFactor h ; eqIncl ~ h@.
eqBeta ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (z :: Type)
        (eqZ :: z -> z -> Type)
        (relZ :: z -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (grF :: x -> y -> Type)
        (grG :: x -> y -> Type)
        (grH :: z -> x -> Type).
    IsSetoid z eqZ ->
    IsSetoid x eqX ->
    AsmMor a app z eqZ relZ x eqX relX grH ->
    AsmMorEq z x eqX (CompRel (EqFactorGr z x y eqY grF grG grH) (EqInclGr x y eqX eqY grF grG)) grH
eqBeta sz sx morH =
    MkAsmMorEq
        ( \vz w1 w2 (MkCompRel (MkExists v0 _) (MkEqFactorGr hv0) (MkEqInclGr e01)) hw2 ->
            setTrans sx w1 v0 w2 (setSym sx v0 w1 e01) (morFunc morH vz vz v0 w2 (setRefl sz vz) hv0 hw2)
        )

-- | Uniqueness of equalizer factorization: if @u ; eqIncl ~ h@, then @u ~ eqFactor h@.
eqUnique ::
    forall
        (z :: Type)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (grF :: x -> y -> Type)
        (grG :: x -> y -> Type)
        (grH :: z -> x -> Type)
        (grU :: z -> EqObj x y eqY grF grG -> Type).
    IsSetoid x eqX ->
    AsmMorEq z x eqX (CompRel grU (EqInclGr x y eqX eqY grF grG)) grH ->
    AsmMorEq z (EqObj x y eqY grF grG) (EqEq x y eqX eqY grF grG) grU (EqFactorGr z x y eqY grF grG grH)
eqUnique sx (MkAsmMorEq eqUH) =
    MkAsmMorEq
        ( \vz (MkExists v1 w1) (MkExists v2 _) u1 (MkEqFactorGr h2) ->
            MkEqEq (eqUH vz v1 v2 (MkCompRel (MkExists v1 w1) u1 (MkEqInclGr (setRefl sx v1))) h2)
        )

-- ---------------------------------------------------------------------------
-- Pullbacks
-- ---------------------------------------------------------------------------

-- | Witness that @f :: X -> Z@ and @g :: Y -> Z@ agree on the pair @(vx, vy)@.
type PbWitness ::
    forall (x :: Type) (y :: Type) (z :: Type) ->
    (z -> z -> Type) ->
    (x -> z -> Type) ->
    (y -> z -> Type) ->
    AsmPair x y ->
    Type
data PbWitness x y z eqZ grF grG p where
    MkPbWitness ::
        forall (x :: Type) (y :: Type) (z :: Type) (eqZ :: z -> z -> Type) (grF :: x -> z -> Type) (grG :: y -> z -> Type) (vx :: x) (vy :: y).
        foreach (w1 :: z) (w2 :: z) ->
        grF vx w1 ->
        grG vy w2 ->
        eqZ w1 w2 ->
        PbWitness x y z eqZ grF grG (MkAsmPair vx vy)

-- | Carrier of the pullback @Pb(f, g)@.
type PbObj x y z eqZ grF grG = Exists (PbWitness x y z eqZ grF grG)

-- | Setoid equivalence on 'PbObj': componentwise equality on @X × Y@, ignoring pullback witnesses.
type PbEq ::
    forall (x :: Type) (y :: Type) (z :: Type) ->
    (x -> x -> Type) ->
    (y -> y -> Type) ->
    forall (eqZ :: z -> z -> Type) (grF :: x -> z -> Type) (grG :: y -> z -> Type) ->
    PbObj x y z eqZ grF grG ->
    PbObj x y z eqZ grF grG ->
    Type
data PbEq x y z eqX eqY eqZ grF grG p1 p2 where
    MkPbEq ::
        forall
            (x :: Type)
            (y :: Type)
            (z :: Type)
            (eqX :: x -> x -> Type)
            (eqY :: y -> y -> Type)
            (eqZ :: z -> z -> Type)
            (grF :: x -> z -> Type)
            (grG :: y -> z -> Type)
            (p1 :: AsmPair x y)
            (w1 :: PbWitness x y z eqZ grF grG p1)
            (p2 :: AsmPair x y)
            (w2 :: PbWitness x y z eqZ grF grG p2).
        ProdEq eqX eqY p1 p2 ->
        PbEq x y z eqX eqY eqZ grF grG (MkExists p1 w1) (MkExists p2 w2)

-- | Realizability relation on 'PbObj': inherited from @X × Y@.
type PbReal ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    a ->
    a ->
    forall (x :: Type) (y :: Type) (z :: Type) ->
    (x -> a -> Type) ->
    (y -> a -> Type) ->
    forall (eqZ :: z -> z -> Type) (grF :: x -> z -> Type) (grG :: y -> z -> Type) ->
    PbObj x y z eqZ grF grG ->
    a ->
    Type
data PbReal a app k s x y z relX relY eqZ grF grG pb r where
    MkPbReal ::
        forall
            (a :: Type)
            {m :: Matchability}
            (app :: a %m -> a %m -> a)
            (k :: a)
            (s :: a)
            (x :: Type)
            (y :: Type)
            (z :: Type)
            (relX :: x -> a -> Type)
            (relY :: y -> a -> Type)
            (eqZ :: z -> z -> Type)
            (grF :: x -> z -> Type)
            (grG :: y -> z -> Type)
            (p :: AsmPair x y)
            (w :: PbWitness x y z eqZ grF grG p)
            (r :: a).
        ProdReal a app k s x relX y relY p r ->
        PbReal a app k s x y z relX relY eqZ grF grG (MkExists p w) r

-- | Reflexivity of 'PbEq'.
pbSetRefl ::
    forall
        (x :: Type)
        (y :: Type)
        (z :: Type)
        (eqX :: x -> x -> Type)
        (eqY :: y -> y -> Type)
        (eqZ :: z -> z -> Type)
        (grF :: x -> z -> Type)
        (grG :: y -> z -> Type).
    IsSetoid (AsmPair x y) (ProdEq eqX eqY) ->
    foreach (pb :: PbObj x y z eqZ grF grG) ->
    PbEq x y z eqX eqY eqZ grF grG pb pb
pbSetRefl sp (MkExists p _) = MkPbEq (setRefl sp p)

-- | Inhabitation of 'PbReal'.
pbInhabited ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (k :: a)
        (s :: a)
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
    Assembly a eqv (AsmPair x y) (ProdEq eqX eqY) (ProdReal a app k s x relX y relY) ->
    foreach (pb :: PbObj x y z eqZ grF grG) ->
    Exists (PbReal a app k s x y z relX relY eqZ grF grG pb)
pbInhabited prodAsm (MkExists p _) = case asmInhabited prodAsm p of
    MkExists r rp -> MkExists r (MkPbReal rp)

-- | The pullback assembly @Pb(f, g)@.
pbAssembly ::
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
    Assembly a eqv x eqX relX ->
    Assembly a eqv y eqY relY ->
    Assembly a eqv (PbObj x y z eqZ grF grG) (PbEq x y z eqX eqY eqZ grF grG) (PbReal a app k s x y z relX relY eqZ grF grG)
pbAssembly k s ca asmX asmY =
    let prodAsm = prodAssembly k s ca asmX asmY
        sp = asmSetoid prodAsm
     in MkAssembly
            { asmSetoid =
                MkIsSetoid
                    { setRefl = pbSetRefl sp
                    , setSym = \pb1 pb2 eq -> case pb1 of
                        MkExists p1 _ -> case pb2 of
                            MkExists p2 _ -> case eq of
                                MkPbEq ep -> MkPbEq (setSym sp p1 p2 ep)
                    , setTrans = \pb1 pb2 pb3 eq1 eq2 -> case pb1 of
                        MkExists p1 _ -> case pb2 of
                            MkExists p2 _ -> case pb3 of
                                MkExists p3 _ -> case eq1 of
                                    MkPbEq e1 -> case eq2 of
                                        MkPbEq e2 -> MkPbEq (setTrans sp p1 p2 p3 e1 e2)
                    }
            , asmInhabited = pbInhabited prodAsm
            , asmSaturated = \pb eq pr -> case pb of
                MkExists p _ -> case pr of
                    MkPbReal rp -> MkPbReal (asmSaturated prodAsm p eq rp)
            , asmRespectsEq = \pb1 pb2 eq pr -> case pb1 of
                MkExists p1 _ -> case pb2 of
                    MkExists p2 _ -> case eq of
                        MkPbEq ep -> case pr of
                            MkPbReal rp1 -> MkPbReal (asmRespectsEq prodAsm p1 p2 ep rp1)
            }

-- | Graph of the first pullback projection @pbFst : Pb(f, g) -> X@.
type PbFstGr ::
    forall (x :: Type) (y :: Type) (z :: Type) ->
    (x -> x -> Type) ->
    forall (eqZ :: z -> z -> Type) (grF :: x -> z -> Type) (grG :: y -> z -> Type) ->
    PbObj x y z eqZ grF grG ->
    x ->
    Type
data PbFstGr x y z eqX eqZ grF grG pb vx where
    MkPbFstGr ::
        forall
            (x :: Type)
            (y :: Type)
            (z :: Type)
            (eqX :: x -> x -> Type)
            (eqZ :: z -> z -> Type)
            (grF :: x -> z -> Type)
            (grG :: y -> z -> Type)
            (vx0 :: x)
            (vy0 :: y)
            (w :: PbWitness x y z eqZ grF grG (MkAsmPair vx0 vy0))
            (vx :: x).
        eqX vx0 vx ->
        PbFstGr x y z eqX eqZ grF grG (MkExists (MkAsmPair vx0 vy0) w) vx

-- | Graph of the second pullback projection @pbSnd : Pb(f, g) -> Y@.
type PbSndGr ::
    forall (x :: Type) (y :: Type) (z :: Type) ->
    (y -> y -> Type) ->
    forall (eqZ :: z -> z -> Type) (grF :: x -> z -> Type) (grG :: y -> z -> Type) ->
    PbObj x y z eqZ grF grG ->
    y ->
    Type
data PbSndGr x y z eqY eqZ grF grG pb vy where
    MkPbSndGr ::
        forall
            (x :: Type)
            (y :: Type)
            (z :: Type)
            (eqY :: y -> y -> Type)
            (eqZ :: z -> z -> Type)
            (grF :: x -> z -> Type)
            (grG :: y -> z -> Type)
            (vx0 :: x)
            (vy0 :: y)
            (w :: PbWitness x y z eqZ grF grG (MkAsmPair vx0 vy0))
            (vy :: y).
        eqY vy0 vy ->
        PbSndGr x y z eqY eqZ grF grG (MkExists (MkAsmPair vx0 vy0) w) vy

-- | Graph of the pullback mediating morphism @pbFactor : U -> Pb(f, g)@.
type PbFactorGr ::
    forall (u :: Type) (x :: Type) (y :: Type) (z :: Type) ->
    forall (eqZ :: z -> z -> Type) (grF :: x -> z -> Type) (grG :: y -> z -> Type) ->
    (u -> x -> Type) ->
    (u -> y -> Type) ->
    u ->
    PbObj x y z eqZ grF grG ->
    Type
data PbFactorGr u x y z eqZ grF grG gr1 gr2 vu pb where
    MkPbFactorGr ::
        forall
            (u :: Type)
            (x :: Type)
            (y :: Type)
            (z :: Type)
            (eqZ :: z -> z -> Type)
            (grF :: x -> z -> Type)
            (grG :: y -> z -> Type)
            (gr1 :: u -> x -> Type)
            (gr2 :: u -> y -> Type)
            (vu :: u)
            (vx :: x)
            (vy :: y)
            (w :: PbWitness x y z eqZ grF grG (MkAsmPair vx vy)).
        gr1 vu vx ->
        gr2 vu vy ->
        PbFactorGr u x y z eqZ grF grG gr1 gr2 vu (MkExists (MkAsmPair vx vy) w)

-- | Helper for totality of 'PbFstGr' on the unpacked pair.
pbFstMorTotalPair ::
    forall (x :: Type) (y :: Type) (z :: Type) (eqX :: x -> x -> Type) (eqZ :: z -> z -> Type) (grF :: x -> z -> Type) (grG :: y -> z -> Type).
    IsSetoid x eqX ->
    foreach (p :: AsmPair x y) (w :: PbWitness x y z eqZ grF grG p) ->
    Exists (PbFstGr x y z eqX eqZ grF grG (MkExists p w))
pbFstMorTotalPair sx (MkAsmPair vx _) _ = MkExists vx (MkPbFstGr (setRefl sx vx))

-- | Totality of the first pullback projection graph.
pbFstMorTotal ::
    forall (x :: Type) (y :: Type) (z :: Type) (eqX :: x -> x -> Type) (eqZ :: z -> z -> Type) (grF :: x -> z -> Type) (grG :: y -> z -> Type).
    IsSetoid x eqX ->
    foreach (pb :: PbObj x y z eqZ grF grG) ->
    Exists (PbFstGr x y z eqX eqZ grF grG pb)
pbFstMorTotal sx (MkExists p w) = pbFstMorTotalPair sx p w

-- | Helper for totality of 'PbSndGr' on the unpacked pair.
pbSndMorTotalPair ::
    forall (x :: Type) (y :: Type) (z :: Type) (eqY :: y -> y -> Type) (eqZ :: z -> z -> Type) (grF :: x -> z -> Type) (grG :: y -> z -> Type).
    IsSetoid y eqY ->
    foreach (p :: AsmPair x y) (w :: PbWitness x y z eqZ grF grG p) ->
    Exists (PbSndGr x y z eqY eqZ grF grG (MkExists p w))
pbSndMorTotalPair sy (MkAsmPair _ vy) _ = MkExists vy (MkPbSndGr (setRefl sy vy))

-- | Totality of the second pullback projection graph.
pbSndMorTotal ::
    forall (x :: Type) (y :: Type) (z :: Type) (eqY :: y -> y -> Type) (eqZ :: z -> z -> Type) (grF :: x -> z -> Type) (grG :: y -> z -> Type).
    IsSetoid y eqY ->
    foreach (pb :: PbObj x y z eqZ grF grG) ->
    Exists (PbSndGr x y z eqY eqZ grF grG pb)
pbSndMorTotal sy (MkExists p w) = pbSndMorTotalPair sy p w

-- | First pullback projection @pbFst : Pb(f, g) -> X@, tracked by 'fstComb'.
pbFstAsmMor ::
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
    Assembly a eqv x eqX relX ->
    AsmMor
        a
        app
        (PbObj x y z eqZ grF grG)
        (PbEq x y z eqX eqY eqZ grF grG)
        (PbReal a app k s x y z relX relY eqZ grF grG)
        x
        eqX
        relX
        (PbFstGr x y z eqX eqZ grF grG)
pbFstAsmMor k s ca asmX =
    let sx = asmSetoid asmX
     in case fstComb k s ca of
            Reveal fc Refl ->
                MkAsmMor
                    { morTotal = pbFstMorTotal sx
                    , morFunc = \pb1 pb2 w1 w2 eq f1 f2 -> case pb1 of
                        MkExists p1 _ -> case p1 of
                            MkAsmPair x1 _ -> case pb2 of
                                MkExists p2 _ -> case p2 of
                                    MkAsmPair x2 _ -> case eq of
                                        MkPbEq ep -> case ep of
                                            MkProdEq ex _ -> case f1 of
                                                MkPbFstGr e1 -> case f2 of
                                                    MkPbFstGr e2 -> setTrans sx w1 x1 w2 (setSym sx x1 w1 e1) (setTrans sx x1 x2 w2 ex e2)
                    , morClosedY = \pb0 w1 w2 eqw f1 -> case pb0 of
                        MkExists p0 _ -> case p0 of
                            MkAsmPair x0 _ -> case f1 of
                                MkPbFstGr e1 -> MkPbFstGr (setTrans sx x0 w1 w2 e1 eqw)
                    , morTracked =
                        MkExists
                            fc
                            ( MkRelTrackedBy
                                ( \pb0 w r f0 pr -> case pb0 of
                                    MkExists p0 _ -> case p0 of
                                        MkAsmPair x0 _ -> case f0 of
                                            MkPbFstGr e -> case pr of
                                                MkPbReal pr0 -> case pr0 of
                                                    MkProdReal px _ ->
                                                        asmSaturated asmX w (fstCombLaw k s ca r) (asmRespectsEq asmX x0 w e px)
                                )
                            )
                    }

-- | Second pullback projection @pbSnd : Pb(f, g) -> Y@, tracked by 'sndComb'.
pbSndAsmMor ::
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
    Assembly a eqv y eqY relY ->
    AsmMor
        a
        app
        (PbObj x y z eqZ grF grG)
        (PbEq x y z eqX eqY eqZ grF grG)
        (PbReal a app k s x y z relX relY eqZ grF grG)
        y
        eqY
        relY
        (PbSndGr x y z eqY eqZ grF grG)
pbSndAsmMor k s ca asmY =
    let sy = asmSetoid asmY
     in case sndComb k s ca of
            Reveal sc Refl ->
                MkAsmMor
                    { morTotal = pbSndMorTotal sy
                    , morFunc = \pb1 pb2 w1 w2 eq f1 f2 -> case pb1 of
                        MkExists p1 _ -> case p1 of
                            MkAsmPair _ y1 -> case pb2 of
                                MkExists p2 _ -> case p2 of
                                    MkAsmPair _ y2 -> case eq of
                                        MkPbEq ep -> case ep of
                                            MkProdEq _ ey -> case f1 of
                                                MkPbSndGr e1 -> case f2 of
                                                    MkPbSndGr e2 -> setTrans sy w1 y1 w2 (setSym sy y1 w1 e1) (setTrans sy y1 y2 w2 ey e2)
                    , morClosedY = \pb0 w1 w2 eqw f1 -> case pb0 of
                        MkExists p0 _ -> case p0 of
                            MkAsmPair _ y0 -> case f1 of
                                MkPbSndGr e1 -> MkPbSndGr (setTrans sy y0 w1 w2 e1 eqw)
                    , morTracked =
                        MkExists
                            sc
                            ( MkRelTrackedBy
                                ( \pb0 w r f0 pr -> case pb0 of
                                    MkExists p0 _ -> case p0 of
                                        MkAsmPair _ y0 -> case f0 of
                                            MkPbSndGr e -> case pr of
                                                MkPbReal pr0 -> case pr0 of
                                                    MkProdReal _ py ->
                                                        asmSaturated asmY w (sndCombLaw k s ca r) (asmRespectsEq asmY y0 w e py)
                                )
                            )
                    }

-- | The pullback square commutes: @pbFst ; f ~ pbSnd ; g@.
pbSquare ::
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
        (z :: Type)
        (eqZ :: z -> z -> Type)
        (relZ :: z -> a -> Type)
        (grF :: x -> z -> Type)
        (grG :: y -> z -> Type).
    IsSetoid x eqX ->
    IsSetoid z eqZ ->
    AsmMor a app x eqX relX z eqZ relZ grF ->
    AsmMor a app y eqY relY z eqZ relZ grG ->
    AsmMorEq
        (PbObj x y z eqZ grF grG)
        z
        eqZ
        (CompRel (PbFstGr x y z eqX eqZ grF grG) grF)
        (CompRel (PbSndGr x y z eqY eqZ grF grG) grG)
pbSquare sx sz morF morG =
    MkAsmMorEq
        ( \pb0 w1 w2 c1 c2 -> case pb0 of
            MkExists p0 wit -> case p0 of
                MkAsmPair x0 y0 -> case wit of
                    MkPbWitness wf wg fwf gwg eqfg -> case c1 of
                        MkCompRel x1 p1 fx1 -> case p1 of
                            MkPbFstGr ex -> case c2 of
                                MkCompRel y1 p2 gy1 -> case p2 of
                                    MkPbSndGr ey ->
                                        let eF = morFunc morF x1 x0 w1 wf (setSym sx x0 x1 ex) fx1 fwf
                                            eG = morFunc morG y0 y1 wg w2 ey gwg gy1
                                         in setTrans sz w1 wf w2 eF (setTrans sz wf wg w2 eqfg eG)
        )

-- | Pack a mediating pullback witness into an existential 'PbFactorGr' value.
mkPbFactorExists ::
    forall
        (u :: Type)
        (x :: Type)
        (y :: Type)
        (z :: Type)
        (eqZ :: z -> z -> Type)
        (grF :: x -> z -> Type)
        (grG :: y -> z -> Type)
        (gr1 :: u -> x -> Type)
        (gr2 :: u -> y -> Type)
        (vu :: u).
    foreach (vx :: x) (vy :: y) (wit :: PbWitness x y z eqZ grF grG (MkAsmPair vx vy)) ->
    gr1 vu vx ->
    gr2 vu vy ->
    Exists (PbFactorGr u x y z eqZ grF grG gr1 gr2 vu)
mkPbFactorExists vx vy wit h1 h2 = MkExists (MkExists (MkAsmPair vx vy) wit) (MkPbFactorGr h1 h2)

-- | Pullback mediating morphism @pbFactor : U -> Pb(f, g)@, tracked by 'forkComb'.
pbFactorAsmMor ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (u :: Type)
        (eqU :: u -> u -> Type)
        (relU :: u -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (relY :: y -> a -> Type)
        (z :: Type)
        (eqZ :: z -> z -> Type)
        (relZ :: z -> a -> Type)
        (grF :: x -> z -> Type)
        (grG :: y -> z -> Type)
        (gr1 :: u -> x -> Type)
        (gr2 :: u -> y -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    Assembly a eqv x eqX relX ->
    Assembly a eqv y eqY relY ->
    AsmMor a app x eqX relX z eqZ relZ grF ->
    AsmMor a app y eqY relY z eqZ relZ grG ->
    AsmMor a app u eqU relU x eqX relX gr1 ->
    AsmMor a app u eqU relU y eqY relY gr2 ->
    AsmMorEq u z eqZ (CompRel gr1 grF) (CompRel gr2 grG) ->
    AsmMor
        a
        app
        u
        eqU
        relU
        (PbObj x y z eqZ grF grG)
        (PbEq x y z eqX eqY eqZ grF grG)
        (PbReal a app k s x y z relX relY eqZ grF grG)
        (PbFactorGr u x y z eqZ grF grG gr1 gr2)
pbFactorAsmMor k s ca asmX asmY morF morG mor1 mor2 (MkAsmMorEq eqCone) =
    case morTracked mor1 of
        MkExists r1 (MkRelTrackedBy run1) -> case morTracked mor2 of
            MkExists r2 (MkRelTrackedBy run2) -> case forkComb k s ca r1 r2 of
                Reveal fk Refl ->
                    MkAsmMor
                        { morTotal = \vu -> case morTotal mor1 vu of
                            MkExists vx h1 -> case morTotal mor2 vu of
                                MkExists vy h2 -> case morTotal morF vx of
                                    MkExists wf fwf -> case morTotal morG vy of
                                        MkExists wg gwg ->
                                            mkPbFactorExists
                                                vx
                                                vy
                                                (MkPbWitness wf wg fwf gwg (eqCone vu wf wg (MkCompRel vx h1 fwf) (MkCompRel vy h2 gwg)))
                                                h1
                                                h2
                        , morFunc = \u1 u2 pb1 pb2 equ g1 g2 -> case pb1 of
                            MkExists p1 _ -> case p1 of
                                MkAsmPair x1 y1 -> case pb2 of
                                    MkExists p2 _ -> case p2 of
                                        MkAsmPair x2 y2 -> case g1 of
                                            MkPbFactorGr a1 b1 -> case g2 of
                                                MkPbFactorGr a2 b2 ->
                                                    MkPbEq (MkProdEq (morFunc mor1 u1 u2 x1 x2 equ a1 a2) (morFunc mor2 u1 u2 y1 y2 equ b1 b2))
                        , morClosedY = \vu pb1 pb2 eq g1 -> case pb1 of
                            MkExists p1 _ -> case p1 of
                                MkAsmPair x1 y1 -> case pb2 of
                                    MkExists p2 _ -> case p2 of
                                        MkAsmPair x2 y2 -> case eq of
                                            MkPbEq ep -> case ep of
                                                MkProdEq ex ey -> case g1 of
                                                    MkPbFactorGr a1 b1 ->
                                                        MkPbFactorGr (morClosedY mor1 vu x1 x2 ex a1) (morClosedY mor2 vu y1 y2 ey b1)
                        , morTracked =
                            MkExists
                                fk
                                ( MkRelTrackedBy
                                    ( \vu pb ru g rvu -> case pb of
                                        MkExists p _ -> case p of
                                            MkAsmPair vx vy -> case g of
                                                MkPbFactorGr a1 b1 ->
                                                    MkPbReal
                                                        ( MkProdReal
                                                            (asmSaturated asmX vx (forkFstLaw k s ca r1 r2 ru) (run1 vu vx ru a1 rvu))
                                                            (asmSaturated asmY vy (forkSndLaw k s ca r1 r2 ru) (run2 vu vy ru b1 rvu))
                                                        )
                                    )
                                )
                        }

-- | First beta law of pullbacks: @pbFactor h1 h2 ; pbFst ~ h1@.
pbBeta1 ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (u :: Type)
        (eqU :: u -> u -> Type)
        (relU :: u -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type)
        (y :: Type)
        (z :: Type)
        (eqZ :: z -> z -> Type)
        (grF :: x -> z -> Type)
        (grG :: y -> z -> Type)
        (gr1 :: u -> x -> Type)
        (gr2 :: u -> y -> Type).
    IsSetoid u eqU ->
    IsSetoid x eqX ->
    AsmMor a app u eqU relU x eqX relX gr1 ->
    AsmMorEq u x eqX (CompRel (PbFactorGr u x y z eqZ grF grG gr1 gr2) (PbFstGr x y z eqX eqZ grF grG)) gr1
pbBeta1 su sx mor1 =
    MkAsmMorEq
        ( \vu w1 w2 c hw2 -> case c of
            MkCompRel pb f0 p0 -> case pb of
                MkExists pr _ -> case pr of
                    MkAsmPair x0 _ -> case f0 of
                        MkPbFactorGr h1 _ -> case p0 of
                            MkPbFstGr e01 ->
                                setTrans sx w1 x0 w2 (setSym sx x0 w1 e01) (morFunc mor1 vu vu x0 w2 (setRefl su vu) h1 hw2)
        )

-- | Second beta law of pullbacks: @pbFactor h1 h2 ; pbSnd ~ h2@.
pbBeta2 ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (u :: Type)
        (eqU :: u -> u -> Type)
        (relU :: u -> a -> Type)
        (x :: Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (relY :: y -> a -> Type)
        (z :: Type)
        (eqZ :: z -> z -> Type)
        (grF :: x -> z -> Type)
        (grG :: y -> z -> Type)
        (gr1 :: u -> x -> Type)
        (gr2 :: u -> y -> Type).
    IsSetoid u eqU ->
    IsSetoid y eqY ->
    AsmMor a app u eqU relU y eqY relY gr2 ->
    AsmMorEq u y eqY (CompRel (PbFactorGr u x y z eqZ grF grG gr1 gr2) (PbSndGr x y z eqY eqZ grF grG)) gr2
pbBeta2 su sy mor2 =
    MkAsmMorEq
        ( \vu w1 w2 c hw2 -> case c of
            MkCompRel pb f0 p0 -> case pb of
                MkExists pr _ -> case pr of
                    MkAsmPair _ y0 -> case f0 of
                        MkPbFactorGr _ h2 -> case p0 of
                            MkPbSndGr e01 ->
                                setTrans sy w1 y0 w2 (setSym sy y0 w1 e01) (morFunc mor2 vu vu y0 w2 (setRefl su vu) h2 hw2)
        )

-- | Helper for 'pbUnique' after unpacking the first pullback witness and pair.
pbUniquePair ::
    forall
        (u :: Type)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (z :: Type)
        (eqZ :: z -> z -> Type)
        (grF :: x -> z -> Type)
        (grG :: y -> z -> Type)
        (gr1 :: u -> x -> Type)
        (gr2 :: u -> y -> Type)
        (grH :: u -> PbObj x y z eqZ grF grG -> Type).
    IsSetoid x eqX ->
    IsSetoid y eqY ->
    AsmMorEq u x eqX (CompRel grH (PbFstGr x y z eqX eqZ grF grG)) gr1 ->
    AsmMorEq u y eqY (CompRel grH (PbSndGr x y z eqY eqZ grF grG)) gr2 ->
    foreach
        (vu :: u)
        (p1 :: AsmPair x y)
        (w1 :: PbWitness x y z eqZ grF grG p1)
        (pb2 :: PbObj x y z eqZ grF grG) ->
    grH vu (MkExists p1 w1) ->
    PbFactorGr u x y z eqZ grF grG gr1 gr2 vu pb2 ->
    PbEq x y z eqX eqY eqZ grF grG (MkExists p1 w1) pb2
pbUniquePair sx sy (MkAsmMorEq eq1) (MkAsmMorEq eq2) vu (MkAsmPair x1 y1) w1 pb2 hu f2 =
    case f2 of
        MkPbFactorGr a2 b2 ->
            case pb2 of
                MkExists p2 _ -> case p2 of
                    MkAsmPair x2 y2 ->
                        MkPbEq
                            ( MkProdEq
                                (eq1 vu x1 x2 (MkCompRel (MkExists (MkAsmPair x1 y1) w1) hu (MkPbFstGr (setRefl sx x1))) a2)
                                (eq2 vu y1 y2 (MkCompRel (MkExists (MkAsmPair x1 y1) w1) hu (MkPbSndGr (setRefl sy y1))) b2)
                            )

-- | Helper for 'pbUnique' unpacking the first pullback witness.
pbUniqueStep ::
    forall
        (u :: Type)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (z :: Type)
        (eqZ :: z -> z -> Type)
        (grF :: x -> z -> Type)
        (grG :: y -> z -> Type)
        (gr1 :: u -> x -> Type)
        (gr2 :: u -> y -> Type)
        (grH :: u -> PbObj x y z eqZ grF grG -> Type).
    IsSetoid x eqX ->
    IsSetoid y eqY ->
    AsmMorEq u x eqX (CompRel grH (PbFstGr x y z eqX eqZ grF grG)) gr1 ->
    AsmMorEq u y eqY (CompRel grH (PbSndGr x y z eqY eqZ grF grG)) gr2 ->
    foreach (vu :: u) (pb1 :: PbObj x y z eqZ grF grG) (pb2 :: PbObj x y z eqZ grF grG) ->
    grH vu pb1 ->
    PbFactorGr u x y z eqZ grF grG gr1 gr2 vu pb2 ->
    PbEq x y z eqX eqY eqZ grF grG pb1 pb2
pbUniqueStep sx sy eq1 eq2 vu (MkExists p1 w1) pb2 hu f2 =
    pbUniquePair sx sy eq1 eq2 vu p1 w1 pb2 hu f2

-- | Uniqueness of pullback factorization: if @h ; pbFst ~ h1@ and @h ; pbSnd ~ h2@, then @h ~ pbFactor h1 h2@.
pbUnique ::
    forall
        (u :: Type)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (z :: Type)
        (eqZ :: z -> z -> Type)
        (grF :: x -> z -> Type)
        (grG :: y -> z -> Type)
        (gr1 :: u -> x -> Type)
        (gr2 :: u -> y -> Type)
        (grH :: u -> PbObj x y z eqZ grF grG -> Type).
    IsSetoid x eqX ->
    IsSetoid y eqY ->
    AsmMorEq u x eqX (CompRel grH (PbFstGr x y z eqX eqZ grF grG)) gr1 ->
    AsmMorEq u y eqY (CompRel grH (PbSndGr x y z eqY eqZ grF grG)) gr2 ->
    AsmMorEq u (PbObj x y z eqZ grF grG) (PbEq x y z eqX eqY eqZ grF grG) grH (PbFactorGr u x y z eqZ grF grG gr1 gr2)
pbUnique sx sy eq1 eq2 = MkAsmMorEq (pbUniqueStep sx sy eq1 eq2)

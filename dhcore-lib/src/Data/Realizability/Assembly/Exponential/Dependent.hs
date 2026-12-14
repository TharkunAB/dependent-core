{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Exponentials in @Asm(A)@ and @Mod(A)@:

  * General assembly of explicit maps 'ExpAsm' for arbitrary assemblies @X@
    and @Y@.
  * Unrestricted Cartesian closed structure ('ModExp', 'evalModExpMor',
    'curryModExpMor', 'modExpBeta', 'modExpEta') for any assembly @X@ and
    any modest set @Y@, proving that @Mod(A)@ is a Cartesian closed category
    and an exponential ideal in @Asm(A)@.

See Note [Exponentials of assemblies and modest sets] and
Note [Upstreaming to dependent-math] in "Data.Algebra.Combinatory.Dependent".
-}
module Data.Realizability.Assembly.Exponential.Dependent (
    -- * Functorial product of morphisms (f × g)
    ProdMapGr (..),
    prodMapAsmMor,

    -- * Lifting relations over Exists
    LiftExistsEq (..),
    LiftExistsReal (..),

    -- * General assembly of explicit maps
    AsmMapBody (..),
    AsmHom,
    AsmHomEq,
    ExpReal,
    expAssembly,
    expAsmIsModest,

    -- * Exponentials with modest codomain (CCC structure and exponential ideal)
    TracksAt (..),
    TracksSomeFun (..),
    ModExp,
    ModExpRelEq (..),
    ModExpEq,
    ModExpTracked (..),
    ModExpReal,
    modExpAssembly,
    modExpIsModest,

    -- * Evaluation, currying, beta, and eta laws
    ModEvalBody (..),
    LiftModEvalGr (..),
    ModEvalGr,
    evalModExpMor,
    ModCurryBody (..),
    LiftModCurryGr (..),
    ModCurryGr,
    curryModExpMor,
    modExpBeta,
    modExpEta,
) where

import Data.Algebra.Combinatory.Dependent (IsCombinatoryAlgebra (..))
import Data.Algebra.Combinatory.Morphism.Dependent (CompRel (..), Exists (..))
import Data.Kind (Type)
import Data.Realizability.Assembly.Dependent (
    AsmMap (..),
    AsmMapEq (..),
    AsmMor (..),
    AsmMorEq (..),
    AsmPair (..),
    Assembly (..),
    IsSetoid (..),
    ProdEq (..),
    ProdReal (..),
    RelTrackedBy (..),
    TrackedBy (..),
    bComb,
    bCombLaw,
    curryComb,
    curryCombLaw,
    evalComb,
    evalCombLaw,
    forkComb,
    forkFstLaw,
    forkSndLaw,
    fstComb,
    fstCombLaw,
    iComb,
    pairComb,
    pairFstLaw,
    pairSndLaw,
    sndComb,
    sndCombLaw,
 )
import Data.Realizability.Assembly.Modest.Dependent (IsModest (..))
import Data.Type.Equality.Dependent (Inspect (..), Matchability, U, (:~:) (Refl))

{- Note [Exponentials of assemblies and modest sets]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
This module provides two complementary constructions of function-space
assemblies over a total combinatory algebra @A@:

  1. 'AsmHom' ('expAssembly'): for arbitrary assemblies @X@ and @Y@, an
     element of @AsmHom X Y@ is a retained Haskell function @f :: x -> y@
     paired with its 'AsmMap' proof, equated pointwise up to @eqY@ and
     realized by any tracker of @f@. This yields an assembly for every pair
     @(X, Y)@, and a modest set whenever @Y@ is modest ('expAsmIsModest').
     General currying into 'AsmHom' for non-modest @Y@ requires closing
     over an arbitrary parameter domain @z@; because GHC forbids unapplied
     closures as retained indices and rejects existentially quantified
     negative domains in strictly positive datatypes, unrestricted currying
     uses the modest-codomain representation below.

  2. 'ModExp' ('modExpAssembly'): whenever the codomain @Y@ is modest, a
     realizer @r :: a@ determines a unique setoid map @X -> Y@ up to @eqY@.
     We represent an element of @Y^X@ by its realizer @r :: a@ together with
     a proof 'TracksSomeFun' that for each @v :: x@ some @w :: y@ is tracked
     by @r@ on all realizers of @v@.

     * Two elements @(r1, _)@ and @(r2, _)@ are equal ('ModExpEq') when
       their outputs on every realized @v :: x@ agree up to @eqY@.
     * A realizer @r@ realizes @(r0, _)@ ('ModExpReal') when @r@ tracks the
       same outputs covariantly: @relX v rx@ and @relY w (app r0 rx)@ imply
       @relY w (app r rx)@. Covariant phrasing makes backward saturation
       ('asmSaturated') hold directly without symmetry on erased realizers.
     * Evaluation 'evalModExpMor' is tracked by 'evalComb' (@S fst snd@).
     * Currying 'curryModExpMor' is tracked by 'curryComb' (@B (B rg) pairOp@).
     * 'modExpBeta' and 'modExpEta' prove the universal property of the
       exponential for every assembly @Z@, every assembly @X@, and every
       modest set @Y@. In particular, @Mod(A)@ is a Cartesian closed
       category and forms an exponential ideal inside @Asm(A)@.

To preserve strict positivity, every relation indexed by an 'Exists' value
splits into a parameter-polymorphic body (with no existential fields) and a
lifting GADT ('LiftExistsEq', 'LiftExistsReal', 'LiftModEvalGr',
'LiftModCurryGr') that never applies a type-level function variable to an
existential variable.
-}

-- ---------------------------------------------------------------------------
-- Functorial product of morphisms (f × g)
-- ---------------------------------------------------------------------------

-- | Graph of the product morphism @f × g : X1 × X2 -> Y1 × Y2@.
type ProdMapGr ::
    forall (x1 :: Type) (y1 :: Type) (x2 :: Type) (y2 :: Type) ->
    (x1 -> y1 -> Type) ->
    (x2 -> y2 -> Type) ->
    AsmPair x1 x2 ->
    AsmPair y1 y2 ->
    Type
data ProdMapGr x1 y1 x2 y2 gr1 gr2 p q where
    MkProdMapGr ::
        forall
            (x1 :: Type)
            (y1 :: Type)
            (x2 :: Type)
            (y2 :: Type)
            (gr1 :: x1 -> y1 -> Type)
            (gr2 :: x2 -> y2 -> Type)
            (vx1 :: x1)
            (vx2 :: x2)
            (vy1 :: y1)
            (vy2 :: y2).
        gr1 vx1 vy1 ->
        gr2 vx2 vy2 ->
        ProdMapGr x1 y1 x2 y2 gr1 gr2 (MkAsmPair vx1 vx2) (MkAsmPair vy1 vy2)

-- | Totality helper for 'ProdMapGr'.
prodMapMorTotal ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (x1 :: Type)
        (eqX1 :: x1 -> x1 -> Type)
        (relX1 :: x1 -> a -> Type)
        (y1 :: Type)
        (eqY1 :: y1 -> y1 -> Type)
        (relY1 :: y1 -> a -> Type)
        (x2 :: Type)
        (eqX2 :: x2 -> x2 -> Type)
        (relX2 :: x2 -> a -> Type)
        (y2 :: Type)
        (eqY2 :: y2 -> y2 -> Type)
        (relY2 :: y2 -> a -> Type)
        (gr1 :: x1 -> y1 -> Type)
        (gr2 :: x2 -> y2 -> Type).
    AsmMor a app x1 eqX1 relX1 y1 eqY1 relY1 gr1 ->
    AsmMor a app x2 eqX2 relX2 y2 eqY2 relY2 gr2 ->
    foreach (p :: AsmPair x1 x2) ->
    Exists (ProdMapGr x1 y1 x2 y2 gr1 gr2 p)
prodMapMorTotal mor1 mor2 (MkAsmPair vx1 vx2) =
    case morTotal mor1 vx1 of
        MkExists vy1 g1 -> case morTotal mor2 vx2 of
            MkExists vy2 g2 -> MkExists (MkAsmPair vy1 vy2) (MkProdMapGr g1 g2)

-- | Functionality helper for 'prodMapAsmMor'.
prodMapMorFunc ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (x1 :: Type)
        (eqX1 :: x1 -> x1 -> Type)
        (relX1 :: x1 -> a -> Type)
        (y1 :: Type)
        (eqY1 :: y1 -> y1 -> Type)
        (relY1 :: y1 -> a -> Type)
        (x2 :: Type)
        (eqX2 :: x2 -> x2 -> Type)
        (relX2 :: x2 -> a -> Type)
        (y2 :: Type)
        (eqY2 :: y2 -> y2 -> Type)
        (relY2 :: y2 -> a -> Type)
        (gr1 :: x1 -> y1 -> Type)
        (gr2 :: x2 -> y2 -> Type).
    AsmMor a app x1 eqX1 relX1 y1 eqY1 relY1 gr1 ->
    AsmMor a app x2 eqX2 relX2 y2 eqY2 relY2 gr2 ->
    foreach (p1 :: AsmPair x1 x2) (p2 :: AsmPair x1 x2) (q1 :: AsmPair y1 y2) (q2 :: AsmPair y1 y2) ->
    ProdEq eqX1 eqX2 p1 p2 ->
    ProdMapGr x1 y1 x2 y2 gr1 gr2 p1 q1 ->
    ProdMapGr x1 y1 x2 y2 gr1 gr2 p2 q2 ->
    ProdEq eqY1 eqY2 q1 q2
prodMapMorFunc mor1 mor2 (MkAsmPair a1 a2) (MkAsmPair b1 b2) (MkAsmPair c1 c2) (MkAsmPair d1 d2) ep g1 g2 =
    case ep of
        MkProdEq e1 e2 -> case g1 of
            MkProdMapGr h11 h12 -> case g2 of
                MkProdMapGr h21 h22 ->
                    MkProdEq (morFunc mor1 a1 b1 c1 d1 e1 h11 h21) (morFunc mor2 a2 b2 c2 d2 e2 h12 h22)

-- | Closure helper for 'prodMapAsmMor'.
prodMapMorClosedY ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (x1 :: Type)
        (eqX1 :: x1 -> x1 -> Type)
        (relX1 :: x1 -> a -> Type)
        (y1 :: Type)
        (eqY1 :: y1 -> y1 -> Type)
        (relY1 :: y1 -> a -> Type)
        (x2 :: Type)
        (eqX2 :: x2 -> x2 -> Type)
        (relX2 :: x2 -> a -> Type)
        (y2 :: Type)
        (eqY2 :: y2 -> y2 -> Type)
        (relY2 :: y2 -> a -> Type)
        (gr1 :: x1 -> y1 -> Type)
        (gr2 :: x2 -> y2 -> Type).
    AsmMor a app x1 eqX1 relX1 y1 eqY1 relY1 gr1 ->
    AsmMor a app x2 eqX2 relX2 y2 eqY2 relY2 gr2 ->
    foreach (p :: AsmPair x1 x2) (q1 :: AsmPair y1 y2) (q2 :: AsmPair y1 y2) ->
    ProdEq eqY1 eqY2 q1 q2 ->
    ProdMapGr x1 y1 x2 y2 gr1 gr2 p q1 ->
    ProdMapGr x1 y1 x2 y2 gr1 gr2 p q2
prodMapMorClosedY mor1 mor2 (MkAsmPair a1 a2) (MkAsmPair c1 c2) (MkAsmPair d1 d2) eq g1 =
    case eq of
        MkProdEq e1 e2 -> case g1 of
            MkProdMapGr h1 h2 ->
                MkProdMapGr (morClosedY mor1 a1 c1 d1 e1 h1) (morClosedY mor2 a2 c2 d2 e2 h2)

-- | Tracking helper for 'prodMapAsmMor'.
prodMapMorTracked ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (x1 :: Type)
        (relX1 :: x1 -> a -> Type)
        (y1 :: Type)
        (eqY1 :: y1 -> y1 -> Type)
        (relY1 :: y1 -> a -> Type)
        (x2 :: Type)
        (relX2 :: x2 -> a -> Type)
        (y2 :: Type)
        (eqY2 :: y2 -> y2 -> Type)
        (relY2 :: y2 -> a -> Type)
        (gr1 :: x1 -> y1 -> Type)
        (gr2 :: x2 -> y2 -> Type).
    foreach (k :: a) (s :: a) (r1 :: a) (r2 :: a) (fk :: a) ->
    (foreach (rp :: a) -> eqv (app (app fk rp) k) (app r1 (app rp k))) ->
    (foreach (rp :: a) -> eqv (app (app fk rp) (app k (app (app s k) k))) (app r2 (app rp (app k (app (app s k) k))))) ->
    IsCombinatoryAlgebra a app k s eqv ->
    Assembly a eqv y1 eqY1 relY1 ->
    Assembly a eqv y2 eqY2 relY2 ->
    RelTrackedBy a app x1 relX1 y1 relY1 gr1 r1 ->
    RelTrackedBy a app x2 relX2 y2 relY2 gr2 r2 ->
    foreach (p :: AsmPair x1 x2) (q :: AsmPair y1 y2) (rp :: a) ->
    ProdMapGr x1 y1 x2 y2 gr1 gr2 p q ->
    ProdReal a app k s x1 relX1 x2 relX2 p rp ->
    ProdReal a app k s y1 relY1 y2 relY2 q (app fk rp)
prodMapMorTracked k s _ _ _ law1 law2 ca asmY1 asmY2 (MkRelTrackedBy run1) (MkRelTrackedBy run2) (MkAsmPair a1 a2) (MkAsmPair c1 c2) rp g pr =
    case g of
        MkProdMapGr h1 h2 -> case pr of
            MkProdReal pa1 pa2 -> case caApply ca rp k of
                Reveal rpk Refl -> case iComb k s ca of
                    Reveal i Refl -> case caApply ca k i of
                        Reveal ki Refl -> case caApply ca rp ki of
                            Reveal rpki Refl ->
                                MkProdReal
                                    (asmSaturated asmY1 c1 (law1 rp) (run1 a1 c1 rpk h1 pa1))
                                    (asmSaturated asmY2 c2 (law2 rp) (run2 a2 c2 rpki h2 pa2))

-- | Product of two morphisms @f × g : X1 × X2 -> Y1 × Y2@, tracked by @fork (B r1 fst) (B r2 snd)@.
prodMapAsmMor ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (x1 :: Type)
        (eqX1 :: x1 -> x1 -> Type)
        (relX1 :: x1 -> a -> Type)
        (y1 :: Type)
        (eqY1 :: y1 -> y1 -> Type)
        (relY1 :: y1 -> a -> Type)
        (x2 :: Type)
        (eqX2 :: x2 -> x2 -> Type)
        (relX2 :: x2 -> a -> Type)
        (y2 :: Type)
        (eqY2 :: y2 -> y2 -> Type)
        (relY2 :: y2 -> a -> Type)
        (gr1 :: x1 -> y1 -> Type)
        (gr2 :: x2 -> y2 -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    Assembly a eqv y1 eqY1 relY1 ->
    Assembly a eqv y2 eqY2 relY2 ->
    AsmMor a app x1 eqX1 relX1 y1 eqY1 relY1 gr1 ->
    AsmMor a app x2 eqX2 relX2 y2 eqY2 relY2 gr2 ->
    AsmMor
        a
        app
        (AsmPair x1 x2)
        (ProdEq eqX1 eqX2)
        (ProdReal a app k s x1 relX1 x2 relX2)
        (AsmPair y1 y2)
        (ProdEq eqY1 eqY2)
        (ProdReal a app k s y1 relY1 y2 relY2)
        (ProdMapGr x1 y1 x2 y2 gr1 gr2)
prodMapAsmMor k s ca asmY1 asmY2 mor1 mor2 =
    case morTracked mor1 of
        MkExists r1 tr1 -> case morTracked mor2 of
            MkExists r2 tr2 -> case fstComb k s ca of
                Reveal fc Refl -> case sndComb k s ca of
                    Reveal sc Refl -> case bComb k s ca r1 fc of
                        Reveal bf Refl -> case bComb k s ca r2 sc of
                            Reveal bs Refl -> case forkComb k s ca bf bs of
                                Reveal fk Refl ->
                                    MkAsmMor
                                        { morTotal = prodMapMorTotal mor1 mor2
                                        , morFunc = prodMapMorFunc mor1 mor2
                                        , morClosedY = prodMapMorClosedY mor1 mor2
                                        , morTracked =
                                            MkExists
                                                fk
                                                ( MkRelTrackedBy
                                                    ( prodMapMorTracked
                                                        k
                                                        s
                                                        r1
                                                        r2
                                                        fk
                                                        (\rp -> caTrans ca (forkFstLaw k s ca bf bs rp) (caTrans ca (bCombLaw k ca r1 fc rp) (caAppR ca r1 (fstCombLaw k s ca rp))))
                                                        (\rp -> caTrans ca (forkSndLaw k s ca bf bs rp) (caTrans ca (bCombLaw k ca r2 sc rp) (caAppR ca r2 (sndCombLaw k s ca rp))))
                                                        ca
                                                        asmY1
                                                        asmY2
                                                        tr1
                                                        tr2
                                                    )
                                                )
                                        }

-- ---------------------------------------------------------------------------
-- Lifting relations over Exists
-- ---------------------------------------------------------------------------

-- | Lift a binary relation on @b@ to @Exists pred@.
type LiftExistsEq ::
    forall (b :: Type) ->
    forall (pred :: b -> Type) ->
    (b -> b -> Type) ->
    Exists pred ->
    Exists pred ->
    Type
data LiftExistsEq b pred rel e1 e2 where
    MkLiftExistsEq ::
        forall (b :: Type) (pred :: b -> Type) (rel :: b -> b -> Type) (v1 :: b) (w1 :: pred v1) (v2 :: b) (w2 :: pred v2).
        rel v1 v2 ->
        LiftExistsEq b pred rel (MkExists v1 w1) (MkExists v2 w2)

-- | Lift a realizability relation @b -> a -> Type@ to @Exists pred -> a -> Type@.
type LiftExistsReal ::
    forall (a :: Type) (b :: Type) ->
    forall (pred :: b -> Type) ->
    (b -> a -> Type) ->
    Exists pred ->
    a ->
    Type
data LiftExistsReal a b pred rel e r where
    MkLiftExistsReal ::
        forall (a :: Type) (b :: Type) (pred :: b -> Type) (rel :: b -> a -> Type) (v :: b) (w :: pred v) (r :: a).
        rel v r ->
        LiftExistsReal a b pred rel (MkExists v w) r

-- ---------------------------------------------------------------------------
-- General assembly of explicit maps (ExpAsm)
-- ---------------------------------------------------------------------------

-- | Wrapper around 'AsmMap' with matchable index @f :: x -> y@ for 'Exists'.
type AsmMapBody ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    forall (x :: Type) ->
    (x -> x -> Type) ->
    (x -> a -> Type) ->
    forall (y :: Type) ->
    (y -> y -> Type) ->
    (y -> a -> Type) ->
    (x %U -> y) ->
    Type
data AsmMapBody a app x eqX relX y eqY relY f where
    MkAsmMapBody ::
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
            (f :: x %U -> y).
        (foreach (v :: x) -> Inspect (f v)) ->
        AsmMap a app x eqX relX y eqY relY f ->
        AsmMapBody a app x eqX relX y eqY relY f

-- | Carrier of the general assembly of explicit maps @AsmHom X Y@.
type AsmHom a app x eqX relX y eqY relY = Exists (AsmMapBody a app x eqX relX y eqY relY)

-- | Pointwise setoid equality on 'AsmHom'.
type AsmHomEq a app x eqX relX y eqY relY =
    LiftExistsEq (x %U -> y) (AsmMapBody a app x eqX relX y eqY relY) (AsmMapEq x y eqY)

-- | Realizability relation on 'AsmHom': @r@ realizes @f@ when @r@ tracks @f@.
type ExpReal a app x eqX relX y eqY relY =
    LiftExistsReal a (x %U -> y) (AsmMapBody a app x eqX relX y eqY relY) (TrackedBy a app x relX y relY)

-- | Reflexivity helper for 'AsmHomEq'.
expSetRefl ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (relY :: y -> a -> Type).
    IsSetoid y eqY ->
    foreach (h :: AsmHom a app x eqX relX y eqY relY) ->
    AsmHomEq a app x eqX relX y eqY relY h h
expSetRefl sy (MkExists _ b) = case b of
    MkAsmMapBody ev _ ->
        MkLiftExistsEq (MkAsmMapEq (\v -> case ev v of Reveal fv Refl -> setRefl sy fv))

-- | Inhabitation helper for 'ExpReal'.
expInhabited ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (relY :: y -> a -> Type).
    foreach (h :: AsmHom a app x eqX relX y eqY relY) ->
    Exists (ExpReal a app x eqX relX y eqY relY h)
expInhabited (MkExists _ b) = case b of
    MkAsmMapBody _ (MkAsmMap _ (MkExists r tr)) -> MkExists r (MkLiftExistsReal tr)

-- | General assembly of explicit maps @AsmHom X Y@ for arbitrary assemblies @X@ and @Y@.
expAssembly ::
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
    Assembly
        a
        eqv
        (AsmHom a app x eqX relX y eqY relY)
        (AsmHomEq a app x eqX relX y eqY relY)
        (ExpReal a app x eqX relX y eqY relY)
expAssembly _ _ ca asmY =
    let sy = asmSetoid asmY
     in MkAssembly
            { asmSetoid =
                MkIsSetoid
                    { setRefl = expSetRefl sy
                    , setSym = \h1 h2 eq -> case h1 of
                        MkExists _ b1 -> case b1 of
                            MkAsmMapBody ev1 _ -> case h2 of
                                MkExists _ b2 -> case b2 of
                                    MkAsmMapBody ev2 _ -> case eq of
                                        MkLiftExistsEq (MkAsmMapEq run) ->
                                            MkLiftExistsEq
                                                ( MkAsmMapEq
                                                    ( \v -> case ev1 v of
                                                        Reveal f1v Refl -> case ev2 v of
                                                            Reveal f2v Refl -> setSym sy f1v f2v (run v)
                                                    )
                                                )
                    , setTrans = \h1 h2 h3 eq1 eq2 -> case h1 of
                        MkExists _ b1 -> case b1 of
                            MkAsmMapBody ev1 _ -> case h2 of
                                MkExists _ b2 -> case b2 of
                                    MkAsmMapBody ev2 _ -> case h3 of
                                        MkExists _ b3 -> case b3 of
                                            MkAsmMapBody ev3 _ -> case eq1 of
                                                MkLiftExistsEq (MkAsmMapEq run1) -> case eq2 of
                                                    MkLiftExistsEq (MkAsmMapEq run2) ->
                                                        MkLiftExistsEq
                                                            ( MkAsmMapEq
                                                                ( \v -> case ev1 v of
                                                                    Reveal f1v Refl -> case ev2 v of
                                                                        Reveal f2v Refl -> case ev3 v of
                                                                            Reveal f3v Refl -> setTrans sy f1v f2v f3v (run1 v) (run2 v)
                                                                )
                                                            )
                    }
            , asmInhabited = expInhabited
            , asmSaturated = \h eq er -> case h of
                MkExists _ b -> case b of
                    MkAsmMapBody ev _ -> case er of
                        MkLiftExistsReal (MkTrackedBy run) ->
                            MkLiftExistsReal
                                ( MkTrackedBy
                                    ( \v rx rvx -> case ev v of
                                        Reveal fv Refl -> asmSaturated asmY fv (caAppL ca rx eq) (run v rx rvx)
                                    )
                                )
            , asmRespectsEq = \h1 h2 eq er -> case h1 of
                MkExists _ b1 -> case b1 of
                    MkAsmMapBody ev1 _ -> case h2 of
                        MkExists _ b2 -> case b2 of
                            MkAsmMapBody ev2 _ -> case eq of
                                MkLiftExistsEq (MkAsmMapEq eqf) -> case er of
                                    MkLiftExistsReal (MkTrackedBy run) ->
                                        MkLiftExistsReal
                                            ( MkTrackedBy
                                                ( \v rx rvx -> case ev1 v of
                                                    Reveal f1v Refl -> case ev2 v of
                                                        Reveal f2v Refl -> asmRespectsEq asmY f1v f2v (eqf v) (run v rx rvx)
                                                )
                                            )
            }

-- | If @Y@ is modest, then 'AsmHom' @X Y@ is modest for any assembly @X@.
expAsmIsModest ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (k :: a)
        (s :: a)
        (eqv :: a -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (relY :: y -> a -> Type).
    IsCombinatoryAlgebra a app k s eqv ->
    Assembly a eqv x eqX relX ->
    IsModest a y eqY relY ->
    IsModest
        a
        (AsmHom a app x eqX relX y eqY relY)
        (AsmHomEq a app x eqX relX y eqY relY)
        (ExpReal a app x eqX relX y eqY relY)
expAsmIsModest ca asmX (MkIsModest modY) =
    MkIsModest
        ( \h1 h2 r er1 er2 -> case h1 of
            MkExists _ b1 -> case b1 of
                MkAsmMapBody ev1 _ -> case h2 of
                    MkExists _ b2 -> case b2 of
                        MkAsmMapBody ev2 _ -> case er1 of
                            MkLiftExistsReal (MkTrackedBy run1) -> case er2 of
                                MkLiftExistsReal (MkTrackedBy run2) ->
                                    MkLiftExistsEq
                                        ( MkAsmMapEq
                                            ( \v -> case asmInhabited asmX v of
                                                MkExists rx rvx -> case ev1 v of
                                                    Reveal f1v Refl -> case ev2 v of
                                                        Reveal f2v Refl -> case caApply ca r rx of
                                                            Reveal rrx Refl -> modY f1v f2v rrx (run1 v rx rvx) (run2 v rx rvx)
                                            )
                                        )
        )

-- ---------------------------------------------------------------------------
-- Unrestricted exponentials with modest codomain (ModExp)
-- ---------------------------------------------------------------------------

-- | Witness that realizer @r@ maps every realizer of @v :: x@ to a realizer of one @w :: y@.
type TracksAt ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    forall (x :: Type) ->
    (x -> a -> Type) ->
    forall (y :: Type) ->
    (y -> a -> Type) ->
    a ->
    x ->
    Type
data TracksAt a app x relX y relY r v where
    MkTracksAt ::
        forall
            (a :: Type)
            {m :: Matchability}
            (app :: a %m -> a %m -> a)
            (x :: Type)
            (relX :: x -> a -> Type)
            (y :: Type)
            (relY :: y -> a -> Type)
            (r :: a)
            (v :: x).
        foreach (w :: y) ->
        (foreach (rx :: a) -> relX v rx -> relY w (app r rx)) ->
        TracksAt a app x relX y relY r v

-- | Witness that @r :: a@ tracks some total map @X -> Y@.
type TracksSomeFun ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    forall (x :: Type) ->
    (x -> a -> Type) ->
    forall (y :: Type) ->
    (y -> a -> Type) ->
    a ->
    Type
data TracksSomeFun a app x relX y relY r where
    MkTracksSomeFun ::
        forall
            (a :: Type)
            {m :: Matchability}
            (app :: a %m -> a %m -> a)
            (x :: Type)
            (relX :: x -> a -> Type)
            (y :: Type)
            (relY :: y -> a -> Type)
            (r :: a).
        (foreach (v :: x) -> TracksAt a app x relX y relY r v) ->
        TracksSomeFun a app x relX y relY r

{- | Carrier of the exponential @Y^X@ when @Y@ is modest:
a realizer @r :: a@ together with a proof that @r@ tracks some map @X -> Y@.
See Note [Exponentials of assemblies and modest sets].
-}
type ModExp a app x relX y relY = Exists (TracksSomeFun a app x relX y relY)

-- | Extensional equivalence of two function realizers @r1@ and @r2@ on @X -> Y@.
type ModExpRelEq ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    forall (x :: Type) ->
    (x -> a -> Type) ->
    forall (y :: Type) ->
    (y -> y -> Type) ->
    (y -> a -> Type) ->
    a ->
    a ->
    Type
data ModExpRelEq a app x relX y eqY relY r1 r2 where
    MkModExpRelEq ::
        forall
            (a :: Type)
            {m :: Matchability}
            (app :: a %m -> a %m -> a)
            (x :: Type)
            (relX :: x -> a -> Type)
            (y :: Type)
            (eqY :: y -> y -> Type)
            (relY :: y -> a -> Type)
            (r1 :: a)
            (r2 :: a).
        ( foreach (v :: x) (rx :: a) (w1 :: y) (w2 :: y) ->
          relX v rx ->
          relY w1 (app r1 rx) ->
          relY w2 (app r2 rx) ->
          eqY w1 w2
        ) ->
        ModExpRelEq a app x relX y eqY relY r1 r2

-- | Setoid equivalence on 'ModExp'.
type ModExpEq a app x relX y eqY relY =
    LiftExistsEq a (TracksSomeFun a app x relX y relY) (ModExpRelEq a app x relX y eqY relY)

-- | Covariant tracking relation: @r@ realizes the map represented by @r0@.
type ModExpTracked ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    forall (x :: Type) ->
    (x -> a -> Type) ->
    forall (y :: Type) ->
    (y -> a -> Type) ->
    a ->
    a ->
    Type
data ModExpTracked a app x relX y relY r0 r where
    MkModExpTracked ::
        forall
            (a :: Type)
            {m :: Matchability}
            (app :: a %m -> a %m -> a)
            (x :: Type)
            (relX :: x -> a -> Type)
            (y :: Type)
            (relY :: y -> a -> Type)
            (r0 :: a)
            (r :: a).
        ( foreach (v :: x) (rx :: a) (w :: y) ->
          relX v rx ->
          relY w (app r0 rx) ->
          relY w (app r rx)
        ) ->
        ModExpTracked a app x relX y relY r0 r

-- | Realizability relation on 'ModExp'.
type ModExpReal a app x relX y relY =
    LiftExistsReal a a (TracksSomeFun a app x relX y relY) (ModExpTracked a app x relX y relY)

-- | Reflexivity helper for 'ModExpEq'.
modExpSetRefl ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (k :: a)
        (s :: a)
        (eqv :: a -> a -> Type)
        (x :: Type)
        (relX :: x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (relY :: y -> a -> Type).
    IsCombinatoryAlgebra a app k s eqv ->
    IsModest a y eqY relY ->
    foreach (e :: ModExp a app x relX y relY) ->
    ModExpEq a app x relX y eqY relY e e
modExpSetRefl ca (MkIsModest modY) (MkExists r0 _) =
    MkLiftExistsEq
        ( MkModExpRelEq
            ( \_ rx w1 w2 _ p1 p2 -> case caApply ca r0 rx of
                Reveal r0x Refl -> modY w1 w2 r0x p1 p2
            )
        )

-- | Inhabitation helper for 'ModExpReal'.
modExpInhabited ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (x :: Type)
        (relX :: x -> a -> Type)
        (y :: Type)
        (relY :: y -> a -> Type).
    foreach (e :: ModExp a app x relX y relY) ->
    Exists (ModExpReal a app x relX y relY e)
modExpInhabited (MkExists r0 _) =
    MkExists r0 (MkLiftExistsReal (MkModExpTracked (\_ _ _ _ p -> p)))

-- | Symmetry helper for 'ModExpEq'.
modExpSetSym ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (x :: Type)
        (relX :: x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (relY :: y -> a -> Type).
    IsSetoid y eqY ->
    foreach (e1 :: ModExp a app x relX y relY) (e2 :: ModExp a app x relX y relY) ->
    ModExpEq a app x relX y eqY relY e1 e2 ->
    ModExpEq a app x relX y eqY relY e2 e1
modExpSetSym sy (MkExists _ _) (MkExists _ _) eq = case eq of
    MkLiftExistsEq (MkModExpRelEq h) ->
        MkLiftExistsEq (MkModExpRelEq (\v rx w2 w1 rvx p2 p1 -> setSym sy w1 w2 (h v rx w1 w2 rvx p1 p2)))

-- | Transitivity helper for 'ModExpEq'.
modExpSetTrans ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (x :: Type)
        (relX :: x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (relY :: y -> a -> Type).
    IsSetoid y eqY ->
    foreach (e1 :: ModExp a app x relX y relY) (e2 :: ModExp a app x relX y relY) (e3 :: ModExp a app x relX y relY) ->
    ModExpEq a app x relX y eqY relY e1 e2 ->
    ModExpEq a app x relX y eqY relY e2 e3 ->
    ModExpEq a app x relX y eqY relY e1 e3
modExpSetTrans sy (MkExists _ _) (MkExists _ t2) (MkExists _ _) eq1 eq2 =
    case t2 of
        MkTracksSomeFun run2 -> case eq1 of
            MkLiftExistsEq (MkModExpRelEq h12) -> case eq2 of
                MkLiftExistsEq (MkModExpRelEq h23) ->
                    MkLiftExistsEq
                        ( MkModExpRelEq
                            ( \v rx w1 w3 rvx p1 p3 -> case run2 v of
                                MkTracksAt w2 track2 ->
                                    let p2 = track2 rx rvx
                                     in setTrans sy w1 w2 w3 (h12 v rx w1 w2 rvx p1 p2) (h23 v rx w2 w3 rvx p2 p3)
                            )
                        )

-- | Saturation helper for 'ModExpReal'.
modExpSaturated ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (k :: a)
        (s :: a)
        (eqv :: a -> a -> Type)
        (x :: Type)
        (relX :: x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (relY :: y -> a -> Type)
        {r :: a}
        {r' :: a}.
    IsCombinatoryAlgebra a app k s eqv ->
    Assembly a eqv y eqY relY ->
    foreach (e :: ModExp a app x relX y relY) ->
    eqv r r' ->
    ModExpReal a app x relX y relY e r' ->
    ModExpReal a app x relX y relY e r
modExpSaturated ca asmY (MkExists _ _) eq er = case er of
    MkLiftExistsReal (MkModExpTracked h) ->
        MkLiftExistsReal
            ( MkModExpTracked
                (\v rx w rvx p0 -> asmSaturated asmY w (caAppL ca rx eq) (h v rx w rvx p0))
            )

-- | Equivalence-respect helper for 'ModExpReal'.
modExpRespectsEq ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (x :: Type)
        (relX :: x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (relY :: y -> a -> Type)
        {r :: a}.
    Assembly a eqv y eqY relY ->
    foreach (e1 :: ModExp a app x relX y relY) (e2 :: ModExp a app x relX y relY) ->
    ModExpEq a app x relX y eqY relY e1 e2 ->
    ModExpReal a app x relX y relY e1 r ->
    ModExpReal a app x relX y relY e2 r
modExpRespectsEq asmY (MkExists _ t1) (MkExists _ _) eq er =
    case t1 of
        MkTracksSomeFun run1 -> case eq of
            MkLiftExistsEq (MkModExpRelEq eq12) -> case er of
                MkLiftExistsReal (MkModExpTracked h1) ->
                    MkLiftExistsReal
                        ( MkModExpTracked
                            ( \v rx w2 rvx p2 -> case run1 v of
                                MkTracksAt w1 track1 ->
                                    let p1 = track1 rx rvx
                                     in asmRespectsEq asmY w1 w2 (eq12 v rx w1 w2 rvx p1 p2) (h1 v rx w1 rvx p1)
                            )
                        )

-- | The exponential assembly @Y^X@ for any assembly @X@ and any modest set @Y@.
modExpAssembly ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (k :: a)
        (s :: a)
        (eqv :: a -> a -> Type)
        (x :: Type)
        (relX :: x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (relY :: y -> a -> Type).
    IsCombinatoryAlgebra a app k s eqv ->
    Assembly a eqv y eqY relY ->
    IsModest a y eqY relY ->
    Assembly
        a
        eqv
        (ModExp a app x relX y relY)
        (ModExpEq a app x relX y eqY relY)
        (ModExpReal a app x relX y relY)
modExpAssembly ca asmY modY =
    let sy = asmSetoid asmY
     in MkAssembly
            { asmSetoid =
                MkIsSetoid
                    { setRefl = modExpSetRefl ca modY
                    , setSym = modExpSetSym sy
                    , setTrans = modExpSetTrans sy
                    }
            , asmInhabited = modExpInhabited
            , asmSaturated = modExpSaturated ca asmY
            , asmRespectsEq = modExpRespectsEq asmY
            }

-- | Modesty helper for 'modExpIsModest'.
modExpModestStep ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (k :: a)
        (s :: a)
        (eqv :: a -> a -> Type)
        (x :: Type)
        (relX :: x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (relY :: y -> a -> Type).
    IsCombinatoryAlgebra a app k s eqv ->
    IsModest a y eqY relY ->
    foreach (e1 :: ModExp a app x relX y relY) (e2 :: ModExp a app x relX y relY) (r :: a) ->
    ModExpReal a app x relX y relY e1 r ->
    ModExpReal a app x relX y relY e2 r ->
    ModExpEq a app x relX y eqY relY e1 e2
modExpModestStep ca (MkIsModest modY) (MkExists _ _) (MkExists _ _) r er1 er2 =
    case er1 of
        MkLiftExistsReal (MkModExpTracked h1) -> case er2 of
            MkLiftExistsReal (MkModExpTracked h2) ->
                MkLiftExistsEq
                    ( MkModExpRelEq
                        ( \v rx w1 w2 rvx p1 p2 -> case caApply ca r rx of
                            Reveal rrx Refl -> modY w1 w2 rrx (h1 v rx w1 rvx p1) (h2 v rx w2 rvx p2)
                        )
                    )

{- | @Mod(A)@ is an exponential ideal in @Asm(A)@: whenever @Y@ is modest,
@Y^X@ is modest for every assembly @X@ (modest or not).
-}
modExpIsModest ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (k :: a)
        (s :: a)
        (eqv :: a -> a -> Type)
        (x :: Type)
        (relX :: x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (relY :: y -> a -> Type).
    IsCombinatoryAlgebra a app k s eqv ->
    IsModest a y eqY relY ->
    IsModest
        a
        (ModExp a app x relX y relY)
        (ModExpEq a app x relX y eqY relY)
        (ModExpReal a app x relX y relY)
modExpIsModest ca modY = MkIsModest (modExpModestStep ca modY)

-- ---------------------------------------------------------------------------
-- Evaluation, currying, beta, and eta laws for ModExp
-- ---------------------------------------------------------------------------

-- | Body of the evaluation graph: @r0@ tracks @vy@ at input @vx@.
type ModEvalBody ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    forall (x :: Type) ->
    (x -> a -> Type) ->
    forall (y :: Type) ->
    (y -> a -> Type) ->
    a ->
    x ->
    y ->
    Type
data ModEvalBody a app x relX y relY r0 vx vy where
    MkModEvalBody ::
        forall
            (a :: Type)
            {m :: Matchability}
            (app :: a %m -> a %m -> a)
            (x :: Type)
            (relX :: x -> a -> Type)
            (y :: Type)
            (relY :: y -> a -> Type)
            (r0 :: a)
            (vx :: x)
            (vy :: y).
        (foreach (rx :: a) -> relX vx rx -> relY vy (app r0 rx)) ->
        ModEvalBody a app x relX y relY r0 vx vy

-- | Lift an evaluation body on @(r0, vx, vy)@ to @Exists pred × X -> Y@.
type LiftModEvalGr ::
    forall (a :: Type) (x :: Type) (y :: Type) ->
    forall (pred :: a -> Type) ->
    (a -> x -> y -> Type) ->
    AsmPair (Exists pred) x ->
    y ->
    Type
data LiftModEvalGr a x y pred body p vy where
    MkLiftModEvalGr ::
        forall
            (a :: Type)
            (x :: Type)
            (y :: Type)
            (pred :: a -> Type)
            (body :: a -> x -> y -> Type)
            (r0 :: a)
            (t0 :: pred r0)
            (vx :: x)
            (vy :: y).
        body r0 vx vy ->
        LiftModEvalGr a x y pred body (MkAsmPair (MkExists r0 t0) vx) vy

-- | Graph of the evaluation morphism @eval : Y^X × X -> Y@.
type ModEvalGr a app x relX y relY =
    LiftModEvalGr a x y (TracksSomeFun a app x relX y relY) (ModEvalBody a app x relX y relY)

-- | Helper for totality of 'ModEvalGr' after unpacking the pair.
evalMorTotalExp ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (x :: Type)
        (relX :: x -> a -> Type)
        (y :: Type)
        (relY :: y -> a -> Type).
    foreach (e :: ModExp a app x relX y relY) (vx :: x) ->
    Exists (ModEvalGr a app x relX y relY (MkAsmPair e vx))
evalMorTotalExp (MkExists _ t0) vx = case t0 of
    MkTracksSomeFun run -> case run vx of
        MkTracksAt vy track -> MkExists vy (MkLiftModEvalGr (MkModEvalBody track))

-- | Totality helper for 'ModEvalGr'.
evalMorTotal ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (x :: Type)
        (relX :: x -> a -> Type)
        (y :: Type)
        (relY :: y -> a -> Type).
    foreach (p :: AsmPair (ModExp a app x relX y relY) x) ->
    Exists (ModEvalGr a app x relX y relY p)
evalMorTotal (MkAsmPair e vx) = evalMorTotalExp e vx

-- | Functionality helper for 'evalModExpMor'.
evalMorFunc ::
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
    Assembly a eqv x eqX relX ->
    foreach
        (p1 :: AsmPair (ModExp a app x relX y relY) x)
        (p2 :: AsmPair (ModExp a app x relX y relY) x)
        (w1 :: y)
        (w2 :: y) ->
    ProdEq (ModExpEq a app x relX y eqY relY) eqX p1 p2 ->
    ModEvalGr a app x relX y relY p1 w1 ->
    ModEvalGr a app x relX y relY p2 w2 ->
    eqY w1 w2
evalMorFunc asmX p1 p2 w1 w2 ep g1 g2 =
    case ep of
        MkProdEq eqe eqx -> case g1 of
            MkLiftModEvalGr (MkModEvalBody b1) -> case g2 of
                MkLiftModEvalGr (MkModEvalBody b2) -> case eqe of
                    MkLiftExistsEq (MkModExpRelEq h) -> case p1 of
                        MkAsmPair _ x1 -> case p2 of
                            MkAsmPair _ x2 -> case asmInhabited asmX x1 of
                                MkExists rx rvx1 ->
                                    let rvx2 = asmRespectsEq asmX x1 x2 eqx rvx1
                                     in h x1 rx w1 w2 rvx1 (b1 rx rvx1) (b2 rx rvx2)

-- | Closure helper for 'evalModExpMor'.
evalMorClosedY ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (x :: Type)
        (relX :: x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (relY :: y -> a -> Type).
    Assembly a eqv y eqY relY ->
    foreach (p :: AsmPair (ModExp a app x relX y relY) x) (w1 :: y) (w2 :: y) ->
    eqY w1 w2 ->
    ModEvalGr a app x relX y relY p w1 ->
    ModEvalGr a app x relX y relY p w2
evalMorClosedY asmY _ w1 w2 eqy g1 =
    case g1 of
        MkLiftModEvalGr (MkModEvalBody b1) ->
            MkLiftModEvalGr (MkModEvalBody (\rx rvx -> asmRespectsEq asmY w1 w2 eqy (b1 rx rvx)))

-- | Tracking helper for 'evalModExpMor'.
evalMorTracked ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (x :: Type)
        (relX :: x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (relY :: y -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    Assembly a eqv y eqY relY ->
    foreach (p :: AsmPair (ModExp a app x relX y relY) x) (vy :: y) (rp :: a) ->
    ModEvalGr a app x relX y relY p vy ->
    ProdReal a app k s (ModExp a app x relX y relY) (ModExpReal a app x relX y relY) x relX p rp ->
    relY vy (app (app (app s (app (app s (app (app s k) k)) (app k k))) (app (app s (app (app s k) k)) (app k (app k (app (app s k) k))))) rp)
evalMorTracked k s ca asmY p vy rp g pr =
    case p of
        MkAsmPair _ vx -> case g of
            MkLiftModEvalGr (MkModEvalBody b) -> case pr of
                MkProdReal pe px -> case pe of
                    MkLiftExistsReal (MkModExpTracked h) -> case iComb k s ca of
                        Reveal i Refl -> case caApply ca k i of
                            Reveal ki Refl -> case caApply ca rp ki of
                                Reveal rpki Refl ->
                                    asmSaturated asmY vy (evalCombLaw k s ca rp) (h vx rpki vy px (b rpki px))

-- | Evaluation morphism @eval : Y^X × X -> Y@, tracked by 'evalComb'.
evalModExpMor ::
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
    AsmMor
        a
        app
        (AsmPair (ModExp a app x relX y relY) x)
        (ProdEq (ModExpEq a app x relX y eqY relY) eqX)
        (ProdReal a app k s (ModExp a app x relX y relY) (ModExpReal a app x relX y relY) x relX)
        y
        eqY
        relY
        (ModEvalGr a app x relX y relY)
evalModExpMor k s ca asmX asmY =
    case evalComb k s ca of
        Reveal ev Refl ->
            MkAsmMor
                { morTotal = evalMorTotal
                , morFunc = evalMorFunc asmX
                , morClosedY = evalMorClosedY asmY
                , morTracked = MkExists ev (MkRelTrackedBy (evalMorTracked k s ca asmY))
                }

-- | Body of the curried graph: @r0@ tracks @vx -> g(vz, vx)@.
type ModCurryBody ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    forall (z :: Type) (x :: Type) (y :: Type) ->
    (x -> a -> Type) ->
    (y -> a -> Type) ->
    (AsmPair z x -> y -> Type) ->
    z ->
    a ->
    Type
data ModCurryBody a app z x y relX relY grG vz r0 where
    MkModCurryBody ::
        forall
            (a :: Type)
            {m :: Matchability}
            (app :: a %m -> a %m -> a)
            (z :: Type)
            (x :: Type)
            (y :: Type)
            (relX :: x -> a -> Type)
            (relY :: y -> a -> Type)
            (grG :: AsmPair z x -> y -> Type)
            (vz :: z)
            (r0 :: a).
        ( foreach (vx :: x) (vy :: y) (rx :: a) ->
          grG (MkAsmPair vz vx) vy ->
          relX vx rx ->
          relY vy (app r0 rx)
        ) ->
        ModCurryBody a app z x y relX relY grG vz r0

-- | Lift a currying body on @(vz, r0)@ to @Z -> Exists pred@.
type LiftModCurryGr ::
    forall (a :: Type) (z :: Type) ->
    forall (pred :: a -> Type) ->
    (z -> a -> Type) ->
    z ->
    Exists pred ->
    Type
data LiftModCurryGr a z pred body vz e where
    MkLiftModCurryGr ::
        forall (a :: Type) (z :: Type) (pred :: a -> Type) (body :: z -> a -> Type) (vz :: z) (r0 :: a) (t0 :: pred r0).
        body vz r0 ->
        LiftModCurryGr a z pred body vz (MkExists r0 t0)

-- | Graph of the curried morphism @curry(g) : Z -> Y^X@.
type ModCurryGr a app z x y relX relY grG =
    LiftModCurryGr a z (TracksSomeFun a app x relX y relY) (ModCurryBody a app z x y relX relY grG)

-- | Helper packing a curried exponential witness into an existential 'ModCurryGr' value.
mkModCurryExists ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (z :: Type)
        (x :: Type)
        (y :: Type)
        (relX :: x -> a -> Type)
        (relY :: y -> a -> Type)
        (grG :: AsmPair z x -> y -> Type)
        (vz :: z).
    foreach (r0 :: a) (t0 :: TracksSomeFun a app x relX y relY r0) ->
    ModCurryBody a app z x y relX relY grG vz r0 ->
    Exists (ModCurryGr a app z x y relX relY grG vz)
mkModCurryExists r0 t0 b = MkExists (MkExists r0 t0) (MkLiftModCurryGr b)

-- | Functionality helper for 'curryModExpMor'.
curryMorFunc ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (k :: a)
        (s :: a)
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
        (grG :: AsmPair z x -> y -> Type).
    IsCombinatoryAlgebra a app k s eqv ->
    IsSetoid x eqX ->
    IsSetoid y eqY ->
    IsModest a y eqY relY ->
    AsmMor a app (AsmPair z x) (ProdEq eqZ eqX) (ProdReal a app k s z relZ x relX) y eqY relY grG ->
    foreach (z1 :: z) (z2 :: z) (e1 :: ModExp a app x relX y relY) (e2 :: ModExp a app x relX y relY) ->
    eqZ z1 z2 ->
    ModCurryGr a app z x y relX relY grG z1 e1 ->
    ModCurryGr a app z x y relX relY grG z2 e2 ->
    ModExpEq a app x relX y eqY relY e1 e2
curryMorFunc ca sx sy (MkIsModest modY) morG z1 z2 (MkExists r1 _) (MkExists r2 _) eqz g1 g2 =
    case g1 of
        MkLiftModCurryGr (MkModCurryBody b1) -> case g2 of
            MkLiftModCurryGr (MkModCurryBody b2) ->
                MkLiftExistsEq
                    ( MkModExpRelEq
                        ( \vx rx w1 w2 rvx p1 p2 -> case morTotal morG (MkAsmPair z1 vx) of
                            MkExists wy1 gy1 -> case morTotal morG (MkAsmPair z2 vx) of
                                MkExists wy2 gy2 -> case caApply ca r1 rx of
                                    Reveal r1x Refl -> case caApply ca r2 rx of
                                        Reveal r2x Refl ->
                                            let eq1 = modY w1 wy1 r1x p1 (b1 vx wy1 rx gy1 rvx)
                                                eq12 = morFunc morG (MkAsmPair z1 vx) (MkAsmPair z2 vx) wy1 wy2 (MkProdEq eqz (setRefl sx vx)) gy1 gy2
                                                eq2 = modY wy2 w2 r2x (b2 vx wy2 rx gy2 rvx) p2
                                             in setTrans sy w1 wy1 w2 eq1 (setTrans sy wy1 wy2 w2 eq12 eq2)
                        )
                    )

-- | Closure helper for 'curryModExpMor'.
curryMorClosedY ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (z :: Type)
        (x :: Type)
        (relX :: x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (relY :: y -> a -> Type)
        (grG :: AsmPair z x -> y -> Type).
    Assembly a eqv y eqY relY ->
    foreach (vz :: z) (e1 :: ModExp a app x relX y relY) (e2 :: ModExp a app x relX y relY) ->
    ModExpEq a app x relX y eqY relY e1 e2 ->
    ModCurryGr a app z x y relX relY grG vz e1 ->
    ModCurryGr a app z x y relX relY grG vz e2
curryMorClosedY asmY _ (MkExists _ _) (MkExists _ t2) eqe g1 =
    let sy = asmSetoid asmY
     in case t2 of
            MkTracksSomeFun run2 -> case eqe of
                MkLiftExistsEq (MkModExpRelEq h12) -> case g1 of
                    MkLiftModCurryGr (MkModCurryBody b1) ->
                        MkLiftModCurryGr
                            ( MkModCurryBody
                                ( \vx vy rx gxy rvx -> case run2 vx of
                                    MkTracksAt w2 track2 ->
                                        let p1 = b1 vx vy rx gxy rvx
                                            p2 = track2 rx rvx
                                         in asmRespectsEq asmY w2 vy (setSym sy vy w2 (h12 vx rx vy w2 rvx p1 p2)) p2
                                )
                            )

-- | Tracking helper for 'curryModExpMor'.
curryMorTracked ::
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
        (grG :: AsmPair z x -> y -> Type).
    foreach (k :: a) (s :: a) (rg :: a) (crg :: a) ->
    ( foreach (rz :: a) (rx :: a) ->
      eqv
        (app (app crg rz) rx)
        (app rg (app (app s (app (app s (app (app s k) k)) (app k rz))) (app k rx)))
    ) ->
    IsCombinatoryAlgebra a app k s eqv ->
    Assembly a eqv z eqZ relZ ->
    Assembly a eqv x eqX relX ->
    Assembly a eqv y eqY relY ->
    IsModest a y eqY relY ->
    AsmMor a app (AsmPair z x) (ProdEq eqZ eqX) (ProdReal a app k s z relZ x relX) y eqY relY grG ->
    RelTrackedBy a app (AsmPair z x) (ProdReal a app k s z relZ x relX) y relY grG rg ->
    foreach (vz :: z) (e :: ModExp a app x relX y relY) (rz :: a) ->
    ModCurryGr a app z x y relX relY grG vz e ->
    relZ vz rz ->
    ModExpReal a app x relX y relY e (app crg rz)
curryMorTracked k s _ _ lawCurry ca asmZ asmX asmY (MkIsModest modY) morG (MkRelTrackedBy runG) vz (MkExists r0 _) rz g rvz =
    case g of
        MkLiftModCurryGr (MkModCurryBody b0) ->
            MkLiftExistsReal
                ( MkModExpTracked
                    ( \vx rx w rvx p0 -> case morTotal morG (MkAsmPair vz vx) of
                        MkExists wy gxy -> case caApply ca r0 rx of
                            Reveal r0x Refl -> case pairComb k s ca rz rx of
                                Reveal pr Refl ->
                                    let eqw = modY wy w r0x (b0 vx wy rx gxy rvx) p0
                                        pReal =
                                            MkProdReal
                                                (asmSaturated asmZ vz (pairFstLaw k s ca rz rx) rvz)
                                                (asmSaturated asmX vx (pairSndLaw k s ca rz rx) rvx)
                                        rw =
                                            asmSaturated
                                                asmY
                                                wy
                                                (lawCurry rz rx)
                                                (runG (MkAsmPair vz vx) wy pr gxy pReal)
                                     in asmRespectsEq asmY wy w eqw rw
                    )
                )

-- | Currying morphism @curry(g) : Z -> Y^X@ for any @g : Z × X -> Y@ with modest @Y@, tracked by 'curryComb'.
curryModExpMor ::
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
        (grG :: AsmPair z x -> y -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    Assembly a eqv z eqZ relZ ->
    Assembly a eqv x eqX relX ->
    Assembly a eqv y eqY relY ->
    IsModest a y eqY relY ->
    AsmMor
        a
        app
        (AsmPair z x)
        (ProdEq eqZ eqX)
        (ProdReal a app k s z relZ x relX)
        y
        eqY
        relY
        grG ->
    AsmMor
        a
        app
        z
        eqZ
        relZ
        (ModExp a app x relX y relY)
        (ModExpEq a app x relX y eqY relY)
        (ModExpReal a app x relX y relY)
        (ModCurryGr a app z x y relX relY grG)
curryModExpMor k s ca asmZ asmX asmY (MkIsModest modY) morG =
    let sx = asmSetoid asmX
        sy = asmSetoid asmY
     in case morTracked morG of
            MkExists rg (MkRelTrackedBy runG) -> case curryComb k s ca rg of
                Reveal crg Refl ->
                    MkAsmMor
                        { morTotal = \vz -> case asmInhabited asmZ vz of
                            MkExists rz rvz -> case caApply ca crg rz of
                                Reveal crgz Refl ->
                                    let trackStep ::
                                            foreach (vx :: x) (vy :: y) (rx :: a) ->
                                            grG (MkAsmPair vz vx) vy ->
                                            relX vx rx ->
                                            relY vy (app crgz rx)
                                        trackStep vx vy rx gxy rvx = case pairComb k s ca rz rx of
                                            Reveal pr Refl ->
                                                let pReal =
                                                        MkProdReal
                                                            (asmSaturated asmZ vz (pairFstLaw k s ca rz rx) rvz)
                                                            (asmSaturated asmX vx (pairSndLaw k s ca rz rx) rvx)
                                                 in asmSaturated
                                                        asmY
                                                        vy
                                                        (curryCombLaw k s ca rg rz rx)
                                                        (runG (MkAsmPair vz vx) vy pr gxy pReal)
                                        t0 =
                                            MkTracksSomeFun
                                                ( \vx -> case morTotal morG (MkAsmPair vz vx) of
                                                    MkExists vy gxy -> MkTracksAt vy (\rx rvx -> trackStep vx vy rx gxy rvx)
                                                )
                                     in mkModCurryExists crgz t0 (MkModCurryBody trackStep)
                        , morFunc = curryMorFunc ca sx sy (MkIsModest modY) morG
                        , morClosedY = curryMorClosedY asmY
                        , morTracked =
                            MkExists
                                crg
                                ( MkRelTrackedBy
                                    (curryMorTracked k s rg crg (curryCombLaw k s ca rg) ca asmZ asmX asmY (MkIsModest modY) morG (MkRelTrackedBy runG))
                                )
                        }

-- | Beta law of exponentials: @(curry(g) × id_X) ; eval ~ g@.
modExpBeta ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (k :: a)
        (s :: a)
        (eqv :: a -> a -> Type)
        (z :: Type)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (relY :: y -> a -> Type)
        (grG :: AsmPair z x -> y -> Type).
    IsCombinatoryAlgebra a app k s eqv ->
    Assembly a eqv x eqX relX ->
    IsModest a y eqY relY ->
    AsmMorEq
        (AsmPair z x)
        y
        eqY
        (CompRel (ProdMapGr z (ModExp a app x relX y relY) x x (ModCurryGr a app z x y relX relY grG) eqX) (ModEvalGr a app x relX y relY))
        grG
modExpBeta ca asmX (MkIsModest modY) =
    MkAsmMorEq
        ( \p w1 w2 c gp -> case p of
            MkAsmPair _ vx -> case c of
                MkCompRel q m ev -> case q of
                    MkAsmPair e vx' -> case e of
                        MkExists r0 _ -> case m of
                            MkProdMapGr hc eqx -> case hc of
                                MkLiftModCurryGr (MkModCurryBody bc) -> case ev of
                                    MkLiftModEvalGr (MkModEvalBody bev) -> case asmInhabited asmX vx of
                                        MkExists rx rvx -> case caApply ca r0 rx of
                                            Reveal r0x Refl ->
                                                let rvx' = asmRespectsEq asmX vx vx' eqx rvx
                                                 in modY w1 w2 r0x (bev rx rvx') (bc vx w2 rx gp rvx)
        )

-- | Inner conclusion helper for 'modExpEta' after abstracting the evaluation comparison.
modExpEtaConclude ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (k :: a)
        (s :: a)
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
        (grG :: AsmPair z x -> y -> Type).
    IsCombinatoryAlgebra a app k s eqv ->
    IsSetoid y eqY ->
    IsModest a y eqY relY ->
    AsmMor a app (AsmPair z x) (ProdEq eqZ eqX) (ProdReal a app k s z relZ x relX) y eqY relY grG ->
    foreach (vz :: z) (e1 :: ModExp a app x relX y relY) (e2 :: ModExp a app x relX y relY) ->
    ( foreach (vx :: x) (wy1 :: y) (wg :: y) ->
      ModEvalGr a app x relX y relY (MkAsmPair e1 vx) wy1 ->
      grG (MkAsmPair vz vx) wg ->
      eqY wy1 wg
    ) ->
    ModCurryGr a app z x y relX relY grG vz e2 ->
    ModExpEq a app x relX y eqY relY e1 e2
modExpEtaConclude ca sy (MkIsModest modY) morG vz (MkExists r1 t1) (MkExists r2 _) eqEv gc =
    case t1 of
        MkTracksSomeFun run1 -> case gc of
            MkLiftModCurryGr (MkModCurryBody bc) ->
                MkLiftExistsEq
                    ( MkModExpRelEq
                        ( \vx rx w1 w2 rvx p1 p2 -> case run1 vx of
                            MkTracksAt wy1 track1 -> case morTotal morG (MkAsmPair vz vx) of
                                MkExists wg gwg -> case caApply ca r1 rx of
                                    Reveal r1x Refl -> case caApply ca r2 rx of
                                        Reveal r2x Refl ->
                                            let eq1 = modY w1 wy1 r1x p1 (track1 rx rvx)
                                                eq1g = eqEv vx wy1 wg (MkLiftModEvalGr (MkModEvalBody track1)) gwg
                                                eqg2 = modY wg w2 r2x (bc vx wg rx gwg rvx) p2
                                             in setTrans sy w1 wy1 w2 eq1 (setTrans sy wy1 wg w2 eq1g eqg2)
                        )
                    )

-- | Helper for 'modExpEta' keeping @e1@ as a bare variable while building the evaluation composite.
modExpEtaStep ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (k :: a)
        (s :: a)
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
        (grG :: AsmPair z x -> y -> Type)
        (grH :: z -> ModExp a app x relX y relY -> Type).
    IsCombinatoryAlgebra a app k s eqv ->
    IsSetoid x eqX ->
    IsSetoid y eqY ->
    IsModest a y eqY relY ->
    AsmMor a app (AsmPair z x) (ProdEq eqZ eqX) (ProdReal a app k s z relZ x relX) y eqY relY grG ->
    AsmMorEq
        (AsmPair z x)
        y
        eqY
        (CompRel (ProdMapGr z (ModExp a app x relX y relY) x x grH eqX) (ModEvalGr a app x relX y relY))
        grG ->
    foreach (vz :: z) (e1 :: ModExp a app x relX y relY) (e2 :: ModExp a app x relX y relY) ->
    grH vz e1 ->
    ModCurryGr a app z x y relX relY grG vz e2 ->
    ModExpEq a app x relX y eqY relY e1 e2
modExpEtaStep ca sx sy modY morG (MkAsmMorEq eqBeta) vz e1 e2 hu gc =
    modExpEtaConclude
        ca
        sy
        modY
        morG
        vz
        e1
        e2
        (\vx wy1 wg gev gwg -> eqBeta (MkAsmPair vz vx) wy1 wg (MkCompRel (MkAsmPair e1 vx) (MkProdMapGr hu (setRefl sx vx)) gev) gwg)
        gc

-- | Eta / uniqueness law of exponentials: if @(h × id_X) ; eval ~ g@, then @h ~ curry(g)@.
modExpEta ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (k :: a)
        (s :: a)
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
        (grG :: AsmPair z x -> y -> Type)
        (grH :: z -> ModExp a app x relX y relY -> Type).
    IsCombinatoryAlgebra a app k s eqv ->
    IsSetoid x eqX ->
    IsSetoid y eqY ->
    IsModest a y eqY relY ->
    AsmMor a app (AsmPair z x) (ProdEq eqZ eqX) (ProdReal a app k s z relZ x relX) y eqY relY grG ->
    AsmMorEq
        (AsmPair z x)
        y
        eqY
        (CompRel (ProdMapGr z (ModExp a app x relX y relY) x x grH eqX) (ModEvalGr a app x relX y relY))
        grG ->
    AsmMorEq z (ModExp a app x relX y relY) (ModExpEq a app x relX y eqY relY) grH (ModCurryGr a app z x y relX relY grG)
modExpEta ca sx sy modY morG eqBeta = MkAsmMorEq (modExpEtaStep ca sx sy modY morG eqBeta)

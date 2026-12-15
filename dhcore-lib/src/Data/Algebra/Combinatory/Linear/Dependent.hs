{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Substructural combinatory algebras — linear (@BCI@), affine (@BCK@),
relevant (@BCIW@), and full exponential linear combinatory algebras
(Abramsky, Haghverdi, and Scott, MSCS 2002) — up to an equivalence relation.

Provides:

  * Law records 'IsLinearCA' (@BCI@), 'IsAffineCA' (@BCK@, plus
    'mkAffineCAFromBCK' deriving @I = C K K@), 'IsRelevantCA' (@BCIW@), and
    'IsExpLinearCA' (linear combinatory algebra with exponential modality @!@).
  * Forgetful hierarchy from any 'IsCombinatoryAlgebra' to all four tiers
    ('caToLinearCA', 'caToAffineCA', 'caToRelevantCA', 'caToExpLinearCA').
  * Girard's Kleisli construction ('expLinearToCA', Abramsky–Haghverdi–Scott
    Proposition 2.4): every 'IsExpLinearCA' induces a full
    'IsCombinatoryAlgebra' under @x \@ y = x (!y)@.
  * Concrete term-model instances for substructural 'HTerm' tiers
    ('hTermBCILinearCA', 'hTermBCKAffineCA', 'hTermBCIWRelevantCA'), MicroHs
    'CombTerm' ('combTermLinearCA', 'combTermAffineCA', 'combTermRelevantCA'),
    and a genuine exponential term calculus ('LCATerm', 'lcaTermIsExpLinearCA',
    'lcaTermKleisliCA').

See Note [Substructural and exponential linear combinatory algebras] and
Note [Upstreaming to dependent-math] in "Data.Algebra.Combinatory.Dependent".
-}
module Data.Algebra.Combinatory.Linear.Dependent (
    -- * Substructural combinatory algebra law records
    IsLinearCA (..),
    IsAffineCA (..),
    IsRelevantCA (..),
    IsExpLinearCA (..),

    -- * Derived BCK identity constructor
    mkAffineCAFromBCK,

    -- * Forgetful hierarchy from standard combinatory algebras (SK -> BCI / BCK / BCIW / LCA)
    caToLinearCA,
    caToAffineCA,
    caToRelevantCA,
    caToExpLinearCA,

    -- * Girard Kleisli construction (LCA -> SK combinatory algebra)
    expLinearToCA,

    -- * Substructural HTerm term models (BCI, BCK, BCIW)
    AllowK (..),
    AllowW (..),
    HStep (..),
    HConv (..),
    hConvSym,
    hConvTrans,
    hConvAppL,
    hConvAppR,
    hTermBCILinearCA,
    hTermBCKAffineCA,
    hTermBCIWRelevantCA,

    -- * MicroHs CombTerm substructural instances
    combTermLinearCA,
    combTermAffineCA,
    combTermRelevantCA,

    -- * Syntactic exponential LCA term model and its Kleisli combinatory algebra
    LCATerm (..),
    LCAStep (..),
    LCAConv (..),
    lcaConvSym,
    lcaConvTrans,
    lcaConvAppL,
    lcaConvAppR,
    lcaConvBang,
    lcaTermIsExpLinearCA,
    lcaKleisliApp (..),
    lcaTermKleisliCA,
) where

import Data.Algebra.Combinatory.Dependent (IsCombinatoryAlgebra (..))
import Data.Algebra.Combinatory.Linear.Syntax.Dependent (LCATerm (..), lcaKleisliApp (..))
import Data.Combinator.Confluence.Dependent (
    CombConv (..),
    CombStep (..),
    combConvAppL,
    combConvAppR,
    combConvSym,
    combConvTrans,
 )
import Data.Combinator.Dependent (CombOp (..), CombTerm (..))
import Data.Kind (Type)
import Data.Logic.Hilbert.Dependent (HTerm (..), Tier (..))
import Data.Relation.Dependent (Reflexive, Transitive)
import Data.Type.Equality.Dependent (Inspect (..), Matchability, cong, sym, trans, (:~:) (Refl))

{- Note [Substructural and exponential linear combinatory algebras]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Following Abramsky, Haghverdi, and Scott, "Geometry of Interaction and linear
combinatory algebras" (MSCS 2002, Definition 2.1 and Proposition 2.4), and
matching "Data.Algebra.Combinatory.Dependent", every law record carries its
equivalence relation @eqv@ and 'Inspect'-certified evaluator(s):

  * 'IsLinearCA' (@BCI@): composition @B x y z = x (y z)@, exchange
    @C x y z = x z y@, and identity @I x = x@.
  * 'IsAffineCA' (@BCK@): extends @BCI@ with weakening @K x y = x@;
    'mkAffineCAFromBCK' derives @I = C K K@ from @B, C, K@ alone.
  * 'IsRelevantCA' (@BCIW@): extends @BCI@ with contraction @W x y = x y y@.
  * 'IsExpLinearCA': extends @BCI@ with a unary modality @!@ ('bang') and
    resource combinators @K x (!y) = x@, @W x (!y) = x (!y) (!y)@,
    @D (!x) = x@, @delta (!x) = !(!x)@, and @F (!x) (!y) = !(x y)@.

The four substructural Hilbert tiers are strictly separated by the resource
models in "Data.Logic.Hilbert.FiniteModels.Dependent" ('noBCIDerivK',
'noBCIDerivW', 'noBCKDerivW', 'noBCIWDerivK').

Under Girard's call-by-name Kleisli translation @x \@ y = x (!y)@, every
'IsExpLinearCA' induces a full 'IsCombinatoryAlgebra' ('expLinearToCA') with:

  * @K_! = B K D@ (so @K_! (!x) (!y) = K (D (!x)) (!y) = D (!x) = x@);
  * @S_! = B (B (B W) (B (C B (B (C B delta) F)) (B C (B B)))) D@
    (so @S_! (!x) (!y) (!z) = (x (!z)) (!(y (!z)))@).
-}

-- ---------------------------------------------------------------------------
-- Law records
-- ---------------------------------------------------------------------------

-- | Law record of a linear (@BCI@) combinatory algebra up to an equivalence @eqv@.
type IsLinearCA ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    a ->
    a ->
    a ->
    (a -> a -> Type) ->
    Type
data IsLinearCA a app b c i eqv where
    MkIsLinearCA ::
        forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (b :: a) (c :: a) (i :: a) (eqv :: a -> a -> Type).
        { lcaApply :: foreach (x :: a) (y :: a) -> Inspect (app x y)
        , lcaRefl :: Reflexive @a eqv
        , lcaSym :: forall {y :: a}. foreach (x :: a) -> eqv x y -> eqv y x
        , lcaTrans :: Transitive @a eqv
        , lcaAppL :: forall {f :: a} {f' :: a}. foreach (x :: a) -> eqv f f' -> eqv (app f x) (app f' x)
        , lcaAppR :: forall {x :: a} {x' :: a}. foreach (f :: a) -> eqv x x' -> eqv (app f x) (app f x')
        , lcaB :: foreach (x :: a) (y :: a) (z :: a) -> eqv (app (app (app b x) y) z) (app x (app y z))
        , lcaC :: foreach (x :: a) (y :: a) (z :: a) -> eqv (app (app (app c x) y) z) (app (app x z) y)
        , lcaI :: foreach (x :: a) -> eqv (app i x) x
        } ->
        IsLinearCA a app b c i eqv

-- | Law record of an affine (@BCK@) combinatory algebra up to an equivalence @eqv@.
type IsAffineCA ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    a ->
    a ->
    a ->
    a ->
    (a -> a -> Type) ->
    Type
data IsAffineCA a app b c i k eqv where
    MkIsAffineCA ::
        forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (b :: a) (c :: a) (i :: a) (k :: a) (eqv :: a -> a -> Type).
        { acaLinear :: IsLinearCA a app b c i eqv
        , acaK :: forall (y :: a). foreach (x :: a) -> eqv (app (app k x) y) x
        } ->
        IsAffineCA a app b c i k eqv

-- | Law record of a relevant (@BCIW@) combinatory algebra up to an equivalence @eqv@.
type IsRelevantCA ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    a ->
    a ->
    a ->
    a ->
    (a -> a -> Type) ->
    Type
data IsRelevantCA a app b c i w eqv where
    MkIsRelevantCA ::
        forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (b :: a) (c :: a) (i :: a) (w :: a) (eqv :: a -> a -> Type).
        { rcaLinear :: IsLinearCA a app b c i eqv
        , rcaW :: foreach (x :: a) (y :: a) -> eqv (app (app w x) y) (app (app x y) y)
        } ->
        IsRelevantCA a app b c i w eqv

-- | Law record of a linear combinatory algebra with exponential modality @!@ (Abramsky–Haghverdi–Scott 2002).
type IsExpLinearCA ::
    forall (a :: Type) ->
    forall {m :: Matchability} {mb :: Matchability}.
    (a %m -> a %m -> a) ->
    (a %mb -> a) ->
    a ->
    a ->
    a ->
    a ->
    a ->
    a ->
    a ->
    a ->
    (a -> a -> Type) ->
    Type
data IsExpLinearCA a app bang b c i k w d delta f eqv where
    MkIsExpLinearCA ::
        forall
            (a :: Type)
            {m :: Matchability}
            {mb :: Matchability}
            (app :: a %m -> a %m -> a)
            (bang :: a %mb -> a)
            (b :: a)
            (c :: a)
            (i :: a)
            (k :: a)
            (w :: a)
            (d :: a)
            (delta :: a)
            (f :: a)
            (eqv :: a -> a -> Type).
        { elcaLinear :: IsLinearCA a app b c i eqv
        , elcaBang :: foreach (x :: a) -> Inspect (bang x)
        , elcaBangCong :: forall {x :: a} {y :: a}. eqv x y -> eqv (bang x) (bang y)
        , elcaK :: forall (y :: a). foreach (x :: a) -> eqv (app (app k x) (bang y)) x
        , elcaW :: foreach (x :: a) (y :: a) -> eqv (app (app w x) (bang y)) (app (app x (bang y)) (bang y))
        , elcaD :: foreach (x :: a) -> eqv (app d (bang x)) x
        , elcaDelta :: foreach (x :: a) -> eqv (app delta (bang x)) (bang (bang x))
        , elcaF :: foreach (x :: a) (y :: a) -> eqv (app (app f (bang x)) (bang y)) (bang (app x y))
        } ->
        IsExpLinearCA a app bang b c i k w d delta f eqv

-- ---------------------------------------------------------------------------
-- Derived BCK identity: I = C K K
-- ---------------------------------------------------------------------------

-- | Construct an 'IsAffineCA' from @B@, @C@, and @K@ alone by deriving @I = C K K@.
mkAffineCAFromBCK ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (b :: a) (c :: a) (k :: a) ->
    (foreach (x :: a) (y :: a) -> Inspect (app x y)) ->
    Reflexive @a eqv ->
    (forall {y :: a}. foreach (x :: a) -> eqv x y -> eqv y x) ->
    Transitive @a eqv ->
    (forall {f :: a} {f' :: a}. foreach (x :: a) -> eqv f f' -> eqv (app f x) (app f' x)) ->
    (forall {x :: a} {x' :: a}. foreach (f :: a) -> eqv x x' -> eqv (app f x) (app f x')) ->
    (foreach (x :: a) (y :: a) (z :: a) -> eqv (app (app (app b x) y) z) (app x (app y z))) ->
    (foreach (x :: a) (y :: a) (z :: a) -> eqv (app (app (app c x) y) z) (app (app x z) y)) ->
    (forall (y :: a). foreach (x :: a) -> eqv (app (app k x) y) x) ->
    IsAffineCA a app b c (app (app c k) k) k eqv
mkAffineCAFromBCK _ _ k applyOp reflOp symOp transOp appLOp appROp bLaw cLaw kLaw =
    MkIsAffineCA
        { acaLinear =
            MkIsLinearCA
                { lcaApply = applyOp
                , lcaRefl = reflOp
                , lcaSym = symOp
                , lcaTrans = transOp
                , lcaAppL = appLOp
                , lcaAppR = appROp
                , lcaB = bLaw
                , lcaC = cLaw
                , lcaI = \x -> transOp (cLaw k k x) (kLaw @k x)
                }
        , acaK = kLaw
        }

-- ---------------------------------------------------------------------------
-- Forgetful hierarchy: IsCombinatoryAlgebra -> BCI, BCK, BCIW, trivial-! LCA
-- ---------------------------------------------------------------------------

-- | Every standard combinatory algebra yields a linear (@BCI@) combinatory algebra.
caToLinearCA ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    IsLinearCA
        a
        app
        (app (app s (app k s)) k)
        (app (app s (app (app (app (app s (app k s)) k) (app (app s (app k s)) k)) s)) (app k k))
        (app (app s k) k)
        eqv
caToLinearCA k s ca =
    case caApply ca k s of
        Reveal ks Refl -> case caApply ca s ks of
            Reveal sks Refl -> case caApply ca sks k of
                Reveal bVal Refl -> case caApply ca bVal bVal of
                    Reveal bb Refl -> case caApply ca bb s of
                        Reveal bbs Refl -> case caApply ca s bbs of
                            Reveal sbbs Refl -> case caApply ca k k of
                                Reveal kk Refl ->
                                    let bLaw ::
                                            foreach (x :: a) (y :: a) (z :: a) ->
                                            eqv (app (app (app bVal x) y) z) (app x (app y z))
                                        bLaw x y z =
                                            case caApply ca k x of
                                                Reveal kx Refl -> case caApply ca y z of
                                                    Reveal yz Refl ->
                                                        caTrans
                                                            ca
                                                            (caAppL ca z (caAppL ca y (caS ca ks k x)))
                                                            ( caTrans
                                                                ca
                                                                (caAppL ca z (caAppL ca y (caAppL ca kx (caK ca @x s))))
                                                                ( caTrans
                                                                    ca
                                                                    (caS ca kx y z)
                                                                    (caAppL ca yz (caK ca @z x))
                                                                )
                                                            )
                                        cLaw ::
                                            foreach (x :: a) (y :: a) (z :: a) ->
                                            eqv (app (app (app (app sbbs kk) x) y) z) (app (app x z) y)
                                        cLaw x y z =
                                            case caApply ca kk x of
                                                Reveal kkx Refl -> case caApply ca s x of
                                                    Reveal sx Refl -> case caApply ca bVal sx of
                                                        Reveal bsx Refl -> case caApply ca k y of
                                                            Reveal ky Refl -> case caApply ca x z of
                                                                Reveal xz Refl ->
                                                                    caTrans
                                                                        ca
                                                                        (caAppL ca z (caAppL ca y (caS ca bbs kk x)))
                                                                        ( caTrans
                                                                            ca
                                                                            (caAppL ca z (caAppL ca y (caAppL ca kkx (bLaw bVal s x))))
                                                                            ( caTrans
                                                                                ca
                                                                                (caAppL ca z (caAppL ca y (caAppR ca bsx (caK ca @x k))))
                                                                                ( caTrans
                                                                                    ca
                                                                                    (caAppL ca z (bLaw sx k y))
                                                                                    ( caTrans
                                                                                        ca
                                                                                        (caS ca x ky z)
                                                                                        (caAppR ca xz (caK ca @z y))
                                                                                    )
                                                                                )
                                                                            )
                                                                        )
                                        iLaw :: foreach (x :: a) -> eqv (app (app (app s k) k) x) x
                                        iLaw x =
                                            caTrans
                                                ca
                                                (caS ca k k x)
                                                (caK ca @(app k x) x)
                                     in MkIsLinearCA
                                            { lcaApply = caApply ca
                                            , lcaRefl = caRefl ca
                                            , lcaSym = caSym ca
                                            , lcaTrans = caTrans ca
                                            , lcaAppL = caAppL ca
                                            , lcaAppR = caAppR ca
                                            , lcaB = bLaw
                                            , lcaC = cLaw
                                            , lcaI = iLaw
                                            }

-- | Every standard combinatory algebra yields an affine (@BCK@) combinatory algebra.
caToAffineCA ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    IsAffineCA
        a
        app
        (app (app s (app k s)) k)
        (app (app s (app (app (app (app s (app k s)) k) (app (app s (app k s)) k)) s)) (app k k))
        (app (app s k) k)
        k
        eqv
caToAffineCA k s ca =
    MkIsAffineCA
        { acaLinear = caToLinearCA k s ca
        , acaK = caK ca
        }

-- | Every standard combinatory algebra yields a relevant (@BCIW@) combinatory algebra (@W = S S (K I)@).
caToRelevantCA ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    IsRelevantCA
        a
        app
        (app (app s (app k s)) k)
        (app (app s (app (app (app (app s (app k s)) k) (app (app s (app k s)) k)) s)) (app k k))
        (app (app s k) k)
        (app (app s s) (app k (app (app s k) k)))
        eqv
caToRelevantCA k s ca =
    let lin = caToLinearCA k s ca
     in case caApply ca s k of
            Reveal sk Refl -> case caApply ca sk k of
                Reveal iVal Refl -> case caApply ca k iVal of
                    Reveal ki Refl ->
                        let wLaw ::
                                foreach (x :: a) (y :: a) ->
                                eqv (app (app (app (app s s) ki) x) y) (app (app x y) y)
                            wLaw x y =
                                case caApply ca s x of
                                    Reveal sx Refl -> case caApply ca x y of
                                        Reveal xy Refl ->
                                            caTrans
                                                ca
                                                (caAppL ca y (caS ca s ki x))
                                                ( caTrans
                                                    ca
                                                    (caAppL ca y (caAppR ca sx (caK ca @x iVal)))
                                                    ( caTrans
                                                        ca
                                                        (caS ca x iVal y)
                                                        (caAppR ca xy (lcaI lin y))
                                                    )
                                                )
                         in MkIsRelevantCA
                                { rcaLinear = lin
                                , rcaW = wLaw
                                }

-- | Every standard combinatory algebra yields a trivial-modality 'IsExpLinearCA' (@!x = I x@, @D = delta = F = I@).
caToExpLinearCA ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    IsExpLinearCA
        a
        app
        (app (app (app s k) k))
        (app (app s (app k s)) k)
        (app (app s (app (app (app (app s (app k s)) k) (app (app s (app k s)) k)) s)) (app k k))
        (app (app s k) k)
        k
        (app (app s s) (app k (app (app s k) k)))
        (app (app s k) k)
        (app (app s k) k)
        (app (app s k) k)
        eqv
caToExpLinearCA k s ca =
    let rel = caToRelevantCA k s ca
        lin = rcaLinear rel
     in case caApply ca s k of
            Reveal sk Refl -> case caApply ca sk k of
                Reveal iVal Refl ->
                    MkIsExpLinearCA
                        { elcaLinear = lin
                        , elcaBang = \x -> caApply ca iVal x
                        , elcaBangCong = \p -> caAppR ca iVal p
                        , elcaK = \ @y x -> caK ca @(app iVal y) x
                        , elcaW = \x y -> case caApply ca iVal y of
                            Reveal iy Refl -> rcaW rel x iy
                        , elcaD = \x -> case caApply ca iVal x of
                            Reveal ix Refl -> caTrans ca (lcaI lin ix) (lcaI lin x)
                        , elcaDelta = \x -> case caApply ca iVal x of
                            Reveal ix Refl -> case caApply ca iVal ix of
                                Reveal iix Refl -> caRefl ca iix
                        , elcaF = \x y -> case caApply ca iVal x of
                            Reveal ix Refl -> case caApply ca iVal y of
                                Reveal iy Refl -> case caApply ca x y of
                                    Reveal xy Refl -> case caApply ca iVal xy of
                                        Reveal ixy Refl ->
                                            caTrans
                                                ca
                                                (caAppL ca iy (caTrans ca (lcaI lin ix) (lcaI lin x)))
                                                (caTrans ca (caAppR ca x (lcaI lin y)) (caSym ca ixy (lcaI lin xy)))
                        }

-- ---------------------------------------------------------------------------
-- Girard Kleisli construction (Abramsky-Haghverdi-Scott Proposition 2.4)
-- ---------------------------------------------------------------------------

-- | Cast an equivalence witness across propositional equalities on its endpoints.
eqvCast ::
    forall {a :: Type} {eqv :: a -> a -> Type} {x1 :: a} {x2 :: a} {y1 :: a} {y2 :: a}.
    x1 :~: x2 ->
    y1 :~: y2 ->
    eqv x1 y1 ->
    eqv x2 y2
eqvCast Refl Refl p = p

-- | Every exponential linear combinatory algebra with erased-right congruence induces a standard 'IsCombinatoryAlgebra' under @kApp x y = app x (bang y)@.
expLinearToCA ::
    forall
        (a :: Type)
        {m :: Matchability}
        {mb :: Matchability}
        {mk :: Matchability}
        (app :: a %m -> a %m -> a)
        (bang :: a %mb -> a)
        (kApp :: a %mk -> a %mk -> a)
        (i :: a)
        (eqv :: a -> a -> Type).
    foreach (b :: a) (c :: a) (k :: a) (w :: a) (d :: a) (delta :: a) (f :: a) ->
    IsExpLinearCA a app bang b c i k w d delta f eqv ->
    (forall (x :: a) (y :: a). kApp x y :~: app x (bang y)) ->
    (forall {u :: a} {u' :: a} {v :: a}. eqv u u' -> eqv (app u v) (app u' v)) ->
    IsCombinatoryAlgebra
        a
        kApp
        (app (app b k) d)
        ( app
            ( app
                b
                ( app
                    (app b (app b w))
                    ( app
                        (app b (app (app c b) (app (app b (app (app c b) delta)) f)))
                        (app (app b c) (app b b))
                    )
                )
            )
            d
        )
        eqv
expLinearToCA b c k w d delta f elca kAppEq appLErased =
    let lin = elcaLinear elca
     in case lcaApply lin b w of
            Reveal bw Refl -> case lcaApply lin b bw of
                Reveal bbw Refl -> case lcaApply lin c b of
                    Reveal cb Refl -> case lcaApply lin cb delta of
                        Reveal cbd Refl -> case lcaApply lin b cbd of
                            Reveal bcbd Refl -> case lcaApply lin bcbd f of
                                Reveal mTerm Refl -> case lcaApply lin cb mTerm of
                                    Reveal cbm Refl -> case lcaApply lin b cbm of
                                        Reveal bcbm Refl -> case lcaApply lin b c of
                                            Reveal bc Refl -> case lcaApply lin b b of
                                                Reveal bb Refl -> case lcaApply lin bc bb of
                                                    Reveal bcbb Refl -> case lcaApply lin bcbm bcbb of
                                                        Reveal rPart Refl -> case lcaApply lin bbw rPart of
                                                            Reveal core Refl ->
                                                                let kApply :: foreach (x :: a) (y :: a) -> Inspect (kApp x y)
                                                                    kApply x y =
                                                                        case kAppEq @x @y of
                                                                            Refl -> case elcaBang elca y of
                                                                                Reveal by Refl -> lcaApply lin x by

                                                                    kAppL ::
                                                                        forall {u :: a} {u' :: a}.
                                                                        foreach (y :: a) ->
                                                                        eqv u u' ->
                                                                        eqv (kApp u y) (kApp u' y)
                                                                    kAppL y eqU =
                                                                        eqvCast
                                                                            (sym (kAppEq @u @y))
                                                                            (sym (kAppEq @u' @y))
                                                                            (appLErased eqU)

                                                                    kAppR ::
                                                                        forall {y :: a} {y' :: a}.
                                                                        foreach (u :: a) ->
                                                                        eqv y y' ->
                                                                        eqv (kApp u y) (kApp u y')
                                                                    kAppR u eqY =
                                                                        eqvCast
                                                                            (sym (kAppEq @u @y))
                                                                            (sym (kAppEq @u @y'))
                                                                            (lcaAppR lin u (elcaBangCong elca eqY))

                                                                    kLaw :: forall (y :: a). foreach (x :: a) -> eqv (kApp (kApp (app (app b k) d) x) y) x
                                                                    kLaw x =
                                                                        case elcaBang elca x of
                                                                            Reveal bx Refl ->
                                                                                let lhsEq =
                                                                                        trans
                                                                                            (kAppEq @(kApp (app (app b k) d) x) @y)
                                                                                            (cong (\t -> app t (bang y)) (kAppEq @(app (app b k) d) @x))
                                                                                    coreEq =
                                                                                        lcaTrans
                                                                                            lin
                                                                                            (appLErased (lcaB lin k d bx))
                                                                                            ( lcaTrans
                                                                                                lin
                                                                                                (appLErased (lcaAppR lin k (elcaD elca x)))
                                                                                                (elcaK elca @y x)
                                                                                            )
                                                                                 in eqvCast (sym lhsEq) Refl coreEq

                                                                    sLaw ::
                                                                        foreach (x :: a) (y :: a) (z :: a) ->
                                                                        eqv
                                                                            (kApp (kApp (kApp (app (app b core) d) x) y) z)
                                                                            (kApp (kApp x z) (kApp y z))
                                                                    sLaw x y z =
                                                                        case elcaBang elca x of
                                                                            Reveal bx Refl -> case elcaBang elca y of
                                                                                Reveal by Refl -> case elcaBang elca z of
                                                                                    Reveal bz Refl -> case lcaApply lin x bz of
                                                                                        Reveal xbz Refl -> case lcaApply lin bb x of
                                                                                            Reveal bbx Refl -> case lcaApply lin c bbx of
                                                                                                Reveal cbbx Refl -> case lcaApply lin b cbbx of
                                                                                                    Reveal bcbbx Refl -> case lcaApply lin bcbbx mTerm of
                                                                                                        Reveal bcbbxm Refl -> case lcaApply lin f by of
                                                                                                            Reveal fby Refl -> case lcaApply lin b fby of
                                                                                                                Reveal bfby Refl -> case lcaApply lin bfby delta of
                                                                                                                    Reveal bfbyd Refl -> case lcaApply lin cbbx bfbyd of
                                                                                                                        Reveal inner Refl ->
                                                                                                                            let lhsEq =
                                                                                                                                    trans
                                                                                                                                        (kAppEq @(kApp (kApp (app (app b core) d) x) y) @z)
                                                                                                                                        ( cong
                                                                                                                                            (\t -> app t bz)
                                                                                                                                            ( trans
                                                                                                                                                (kAppEq @(kApp (app (app b core) d) x) @y)
                                                                                                                                                (cong (\t -> app t by) (kAppEq @(app (app b core) d) @x))
                                                                                                                                            )
                                                                                                                                        )
                                                                                                                                rhsEq =
                                                                                                                                    trans
                                                                                                                                        (kAppEq @(kApp x z) @(kApp y z))
                                                                                                                                        ( trans
                                                                                                                                            (cong (\t -> app t (bang (kApp y z))) (kAppEq @x @z))
                                                                                                                                            (cong (\t -> app xbz (bang t)) (kAppEq @y @z))
                                                                                                                                        )
                                                                                                                                step1 = lcaTrans lin (lcaB lin core d bx) (lcaAppR lin core (elcaD elca x))
                                                                                                                                step2 = lcaB lin bw rPart x
                                                                                                                                step3 = lcaAppR lin bw (lcaB lin cbm bcbb x)
                                                                                                                                step4 = lcaAppR lin bw (lcaAppR lin cbm (lcaB lin c bb x))
                                                                                                                                step5 = lcaAppR lin bw (lcaC lin b mTerm cbbx)
                                                                                                                                s1Eq =
                                                                                                                                    lcaTrans
                                                                                                                                        lin
                                                                                                                                        step1
                                                                                                                                        (lcaTrans lin step2 (lcaTrans lin step3 (lcaTrans lin step4 step5)))
                                                                                                                                mByEq =
                                                                                                                                    lcaTrans
                                                                                                                                        lin
                                                                                                                                        (lcaB lin cbd f by)
                                                                                                                                        (lcaC lin b delta fby)
                                                                                                                                s2Eq =
                                                                                                                                    lcaTrans
                                                                                                                                        lin
                                                                                                                                        (lcaAppL lin by s1Eq)
                                                                                                                                        ( lcaTrans
                                                                                                                                            lin
                                                                                                                                            (lcaB lin w bcbbxm by)
                                                                                                                                            ( lcaTrans
                                                                                                                                                lin
                                                                                                                                                (lcaAppR lin w (lcaB lin cbbx mTerm by))
                                                                                                                                                (lcaAppR lin w (lcaAppR lin cbbx mByEq))
                                                                                                                                            )
                                                                                                                                        )
                                                                                                                                tailEq =
                                                                                                                                    lcaTrans
                                                                                                                                        lin
                                                                                                                                        (lcaB lin fby delta bz)
                                                                                                                                        ( lcaTrans
                                                                                                                                            lin
                                                                                                                                            (lcaAppR lin fby (elcaDelta elca z))
                                                                                                                                            (elcaF elca y bz)
                                                                                                                                        )
                                                                                                                                s3Eq =
                                                                                                                                    lcaTrans
                                                                                                                                        lin
                                                                                                                                        (lcaAppL lin bz s2Eq)
                                                                                                                                        ( lcaTrans
                                                                                                                                            lin
                                                                                                                                            (elcaW elca inner z)
                                                                                                                                            ( lcaTrans
                                                                                                                                                lin
                                                                                                                                                (lcaAppL lin bz (lcaC lin bbx bfbyd bz))
                                                                                                                                                ( lcaTrans
                                                                                                                                                    lin
                                                                                                                                                    (lcaAppL lin bz (lcaAppL lin bfbyd (lcaB lin b x bz)))
                                                                                                                                                    ( lcaTrans
                                                                                                                                                        lin
                                                                                                                                                        (lcaB lin xbz bfbyd bz)
                                                                                                                                                        (lcaAppR lin xbz tailEq)
                                                                                                                                                    )
                                                                                                                                                )
                                                                                                                                            )
                                                                                                                                        )
                                                                                                                             in eqvCast (sym lhsEq) (sym rhsEq) s3Eq
                                                                 in MkIsCombinatoryAlgebra
                                                                        { caApply = kApply
                                                                        , caRefl = lcaRefl lin
                                                                        , caSym = lcaSym lin
                                                                        , caTrans = lcaTrans lin
                                                                        , caAppL = kAppL
                                                                        , caAppR = kAppR
                                                                        , caK = kLaw
                                                                        , caS = sLaw
                                                                        }

-- ---------------------------------------------------------------------------
-- Concrete substructural term models on HTerm (BCI, BCK, BCIW)
-- ---------------------------------------------------------------------------

-- | Witness that a substructural tier admits the weakening rule @K@.
type AllowK :: Tier -> Type
data AllowK t where
    AllowKBCK :: AllowK TierBCK
    AllowKSK :: AllowK TierSK

-- | Witness that a substructural tier admits the contraction rule @W@.
type AllowW :: Tier -> Type
data AllowW t where
    AllowWBCIW :: AllowW TierBCIW
    AllowWSK :: AllowW TierSK

-- | One-step full reduction on 'HTerm' restricted to the rules of tier @t@.
type HStep :: Tier -> HTerm -> HTerm -> Type
data HStep t a b where
    HSB :: HStep t (HApp (HApp (HApp HB x) y) z) (HApp x (HApp y z))
    HSC :: HStep t (HApp (HApp (HApp HC x) y) z) (HApp (HApp x z) y)
    HSI :: HStep t (HApp HI x) x
    HSK :: AllowK t -> HStep t (HApp (HApp HK x) y) x
    HSW :: AllowW t -> HStep t (HApp (HApp HW x) y) (HApp (HApp x y) y)
    HSAppL :: HStep t f f' -> HStep t (HApp f x) (HApp f' x)
    HSAppR :: HStep t x x' -> HStep t (HApp f x) (HApp f x')

-- | Symmetric transitive convertibility closure of 'HStep' at tier @t@.
type HConv :: Tier -> HTerm -> HTerm -> Type
data HConv t a b where
    HCRefl :: HConv t a a
    HCFwd :: HStep t a mid -> HConv t mid b -> HConv t a b
    HCBwd :: HStep t mid a -> HConv t mid b -> HConv t a b

-- | Symmetry of 'HConv'.
hConvSym :: forall {t :: Tier} {x :: HTerm} {y :: HTerm}. HConv t x y -> HConv t y x
hConvSym c = go c HCRefl
  where
    go :: forall {a :: HTerm} {b :: HTerm} {d :: HTerm}. HConv t a b -> HConv t a d -> HConv t b d
    go HCRefl acc = acc
    go (HCFwd st rest) acc = go rest (HCBwd st acc)
    go (HCBwd st rest) acc = go rest (HCFwd st acc)

-- | Transitivity of 'HConv'.
hConvTrans :: forall {t :: Tier} {a :: HTerm} {b :: HTerm} {c :: HTerm}. HConv t a b -> HConv t b c -> HConv t a c
hConvTrans HCRefl q = q
hConvTrans (HCFwd st rest) q = HCFwd st (hConvTrans rest q)
hConvTrans (HCBwd st rest) q = HCBwd st (hConvTrans rest q)

-- | Left application congruence for 'HConv'.
hConvAppL :: forall {t :: Tier} {f :: HTerm} {f' :: HTerm} {x :: HTerm}. HConv t f f' -> HConv t (HApp f x) (HApp f' x)
hConvAppL HCRefl = HCRefl
hConvAppL (HCFwd st rest) = HCFwd (HSAppL st) (hConvAppL rest)
hConvAppL (HCBwd st rest) = HCBwd (HSAppL st) (hConvAppL rest)

-- | Right application congruence for 'HConv'.
hConvAppR :: forall {t :: Tier} {f :: HTerm} {x :: HTerm} {x' :: HTerm}. HConv t x x' -> HConv t (HApp f x) (HApp f x')
hConvAppR HCRefl = HCRefl
hConvAppR (HCFwd st rest) = HCFwd (HSAppR st) (hConvAppR rest)
hConvAppR (HCBwd st rest) = HCBwd (HSAppR st) (hConvAppR rest)

hTermLinearAt :: forall (t :: Tier). IsLinearCA HTerm HApp HB HC HI (HConv t)
hTermLinearAt =
    MkIsLinearCA
        { lcaApply = \x y -> Reveal (HApp x y) Refl
        , lcaRefl = \_ -> HCRefl
        , lcaSym = \_ -> hConvSym
        , lcaTrans = hConvTrans
        , lcaAppL = \_ -> hConvAppL
        , lcaAppR = \_ -> hConvAppR
        , lcaB = \_ _ _ -> HCFwd HSB HCRefl
        , lcaC = \_ _ _ -> HCFwd HSC HCRefl
        , lcaI = \_ -> HCFwd HSI HCRefl
        }

-- | Genuine linear (@BCI@) term model on 'HTerm' (only @B@, @C@, @I@ reduction rules).
hTermBCILinearCA :: IsLinearCA HTerm HApp HB HC HI (HConv TierBCI)
hTermBCILinearCA = hTermLinearAt @TierBCI

-- | Genuine affine (@BCK@) term model on 'HTerm' (@B@, @C@, @I@, @K@ reduction rules).
hTermBCKAffineCA :: IsAffineCA HTerm HApp HB HC HI HK (HConv TierBCK)
hTermBCKAffineCA =
    MkIsAffineCA
        { acaLinear = hTermLinearAt @TierBCK
        , acaK = \_ -> HCFwd (HSK AllowKBCK) HCRefl
        }

-- | Genuine relevant (@BCIW@) term model on 'HTerm' (@B@, @C@, @I@, @W@ reduction rules).
hTermBCIWRelevantCA :: IsRelevantCA HTerm HApp HB HC HI HW (HConv TierBCIW)
hTermBCIWRelevantCA =
    MkIsRelevantCA
        { rcaLinear = hTermLinearAt @TierBCIW
        , rcaW = \_ _ -> HCFwd (HSW AllowWBCIW) HCRefl
        }

-- ---------------------------------------------------------------------------
-- Concrete MicroHs CombTerm substructural instances
-- ---------------------------------------------------------------------------

-- | The MicroHs combinator term model as a linear (@BCI@) combinatory algebra.
combTermLinearCA :: IsLinearCA CombTerm CApp (CComb CB) (CComb CC) (CComb CI) CombConv
combTermLinearCA =
    MkIsLinearCA
        { lcaApply = \x y -> Reveal (CApp x y) Refl
        , lcaRefl = \_ -> CCRefl
        , lcaSym = combConvSym
        , lcaTrans = combConvTrans
        , lcaAppL = combConvAppL
        , lcaAppR = combConvAppR
        , lcaB = \x y z -> CCFwd (CApp x (CApp y z)) CStepB CCRefl
        , lcaC = \x y z -> CCFwd (CApp (CApp x z) y) CStepC CCRefl
        , lcaI = \x -> CCFwd x CStepI CCRefl
        }

-- | The MicroHs combinator term model as an affine (@BCK@) combinatory algebra.
combTermAffineCA :: IsAffineCA CombTerm CApp (CComb CB) (CComb CC) (CComb CI) (CComb CK) CombConv
combTermAffineCA =
    MkIsAffineCA
        { acaLinear = combTermLinearCA
        , acaK = \x -> CCFwd x CStepK CCRefl
        }

-- | The MicroHs combinator term model as a relevant (@BCIW@) combinatory algebra (@W = S S (K I)@).
combTermRelevantCA ::
    IsRelevantCA
        CombTerm
        CApp
        (CComb CB)
        (CComb CC)
        (CComb CI)
        (CApp (CApp (CComb CS) (CComb CS)) (CApp (CComb CK) (CComb CI)))
        CombConv
combTermRelevantCA =
    MkIsRelevantCA
        { rcaLinear = combTermLinearCA
        , rcaW = \x y ->
            combConvTrans
                (combConvAppL y (CCFwd (CApp (CApp (CComb CS) x) (CApp (CApp (CComb CK) (CComb CI)) x)) CStepS CCRefl))
                ( combConvTrans
                    (combConvAppL y (combConvAppR (CApp (CComb CS) x) (CCFwd (CComb CI) CStepK CCRefl)))
                    ( combConvTrans
                        (CCFwd (CApp (CApp x y) (CApp (CComb CI) y)) CStepS CCRefl)
                        (combConvAppR (CApp x y) (CCFwd y CStepI CCRefl))
                    )
                )
        }

-- ---------------------------------------------------------------------------
-- Genuine syntactic exponential LCA term model and Kleisli combinatory algebra
-- ---------------------------------------------------------------------------

-- | One-step reduction for 'LCATerm'.
type LCAStep :: LCATerm -> LCATerm -> Type
data LCAStep a b where
    LSB :: LCAStep (LApp (LApp (LApp LB x) y) z) (LApp x (LApp y z))
    LSC :: LCAStep (LApp (LApp (LApp LC x) y) z) (LApp (LApp x z) y)
    LSI :: LCAStep (LApp LI x) x
    LSK :: LCAStep (LApp (LApp LK x) (LBang y)) x
    LSW :: LCAStep (LApp (LApp LW x) (LBang y)) (LApp (LApp x (LBang y)) (LBang y))
    LSD :: LCAStep (LApp LD (LBang x)) x
    LSDelta :: LCAStep (LApp LDelta (LBang x)) (LBang (LBang x))
    LSF :: LCAStep (LApp (LApp LF (LBang x)) (LBang y)) (LBang (LApp x y))
    LSAppL :: LCAStep f f' -> LCAStep (LApp f x) (LApp f' x)
    LSAppR :: LCAStep x x' -> LCAStep (LApp f x) (LApp f x')
    LSBang :: LCAStep x x' -> LCAStep (LBang x) (LBang x')

-- | Symmetric transitive convertibility closure of 'LCAStep'.
type LCAConv :: LCATerm -> LCATerm -> Type
data LCAConv a b where
    LCRefl :: LCAConv a a
    LCFwd :: LCAStep a mid -> LCAConv mid b -> LCAConv a b
    LCBwd :: LCAStep mid a -> LCAConv mid b -> LCAConv a b

-- | Symmetry of 'LCAConv'.
lcaConvSym :: forall {x :: LCATerm} {y :: LCATerm}. LCAConv x y -> LCAConv y x
lcaConvSym c = go c LCRefl
  where
    go :: forall {a :: LCATerm} {b :: LCATerm} {d :: LCATerm}. LCAConv a b -> LCAConv a d -> LCAConv b d
    go LCRefl acc = acc
    go (LCFwd st rest) acc = go rest (LCBwd st acc)
    go (LCBwd st rest) acc = go rest (LCFwd st acc)

-- | Transitivity of 'LCAConv'.
lcaConvTrans :: forall {a :: LCATerm} {b :: LCATerm} {c :: LCATerm}. LCAConv a b -> LCAConv b c -> LCAConv a c
lcaConvTrans LCRefl q = q
lcaConvTrans (LCFwd st rest) q = LCFwd st (lcaConvTrans rest q)
lcaConvTrans (LCBwd st rest) q = LCBwd st (lcaConvTrans rest q)

-- | Left application congruence for 'LCAConv'.
lcaConvAppL :: forall {f :: LCATerm} {f' :: LCATerm} {x :: LCATerm}. LCAConv f f' -> LCAConv (LApp f x) (LApp f' x)
lcaConvAppL LCRefl = LCRefl
lcaConvAppL (LCFwd st rest) = LCFwd (LSAppL st) (lcaConvAppL rest)
lcaConvAppL (LCBwd st rest) = LCBwd (LSAppL st) (lcaConvAppL rest)

-- | Right application congruence for 'LCAConv'.
lcaConvAppR :: forall {f :: LCATerm} {x :: LCATerm} {x' :: LCATerm}. LCAConv x x' -> LCAConv (LApp f x) (LApp f x')
lcaConvAppR LCRefl = LCRefl
lcaConvAppR (LCFwd st rest) = LCFwd (LSAppR st) (lcaConvAppR rest)
lcaConvAppR (LCBwd st rest) = LCBwd (LSAppR st) (lcaConvAppR rest)

-- | Modality congruence for 'LCAConv'.
lcaConvBang :: forall {x :: LCATerm} {y :: LCATerm}. LCAConv x y -> LCAConv (LBang x) (LBang y)
lcaConvBang LCRefl = LCRefl
lcaConvBang (LCFwd st rest) = LCFwd (LSBang st) (lcaConvBang rest)
lcaConvBang (LCBwd st rest) = LCBwd (LSBang st) (lcaConvBang rest)

-- | The syntactic exponential term model as a verified 'IsExpLinearCA'.
lcaTermIsExpLinearCA :: IsExpLinearCA LCATerm LApp LBang LB LC LI LK LW LD LDelta LF LCAConv
lcaTermIsExpLinearCA =
    MkIsExpLinearCA
        { elcaLinear =
            MkIsLinearCA
                { lcaApply = \x y -> Reveal (LApp x y) Refl
                , lcaRefl = \_ -> LCRefl
                , lcaSym = \_ -> lcaConvSym
                , lcaTrans = lcaConvTrans
                , lcaAppL = \_ -> lcaConvAppL
                , lcaAppR = \_ -> lcaConvAppR
                , lcaB = \_ _ _ -> LCFwd LSB LCRefl
                , lcaC = \_ _ _ -> LCFwd LSC LCRefl
                , lcaI = \_ -> LCFwd LSI LCRefl
                }
        , elcaBang = \x -> Reveal (LBang x) Refl
        , elcaBangCong = lcaConvBang
        , elcaK = \_ -> LCFwd LSK LCRefl
        , elcaW = \_ _ -> LCFwd LSW LCRefl
        , elcaD = \_ -> LCFwd LSD LCRefl
        , elcaDelta = \_ -> LCFwd LSDelta LCRefl
        , elcaF = \_ _ -> LCFwd LSF LCRefl
        }

-- | The standard 'IsCombinatoryAlgebra' induced on 'LCATerm' by 'expLinearToCA'.
lcaTermKleisliCA ::
    IsCombinatoryAlgebra
        LCATerm
        lcaKleisliApp
        (LApp (LApp LB LK) LD)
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
        LCAConv
lcaTermKleisliCA =
    expLinearToCA
        LB
        LC
        LK
        LW
        LD
        LDelta
        LF
        lcaTermIsExpLinearCA
        Refl
        lcaConvAppL

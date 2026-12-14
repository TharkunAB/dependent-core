{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Category with Families (CwF) structure on assemblies over any total
combinatory algebra ('IsCombinatoryAlgebra'):

  * Contexts are assemblies ('Assembly') and substitutions are tracked
    morphisms ('AsmMor').
  * Types over a context @Gamma@ are fiberwise assemblies ('AsmFam'),
    closed under substitution along any morphism ('subFam').
  * Terms are tracked sections ('AsmSec'), closed under substitution
    ('subSec') with identity and composition laws ('subSecId', 'subSecComp').
  * Context comprehension (@Gamma . T@) provides projection ('extProjMor'),
    generic variable ('extVarSec'), substitution extension ('extSubMor'),
    and beta/eta laws ('extBetaP', 'extBetaQ', 'extUnique').
  * Function types over modest codomains ('ModExp') and polymorphic PER
    families ('IntersectPER') lift directly into the CwF.

See Note [CwF structure of assemblies] and
Note [Upstreaming to dependent-math] in "Data.Algebra.Combinatory.Dependent".
-}
module Data.Realizability.Assembly.CwF.Dependent (
    -- * Fiberwise assemblies (types in a context)
    AsmFam (..),
    ConstFamEq (..),
    ConstFamReal (..),
    constFam,
    SubFamEq (..),
    SubFamReal (..),
    subFam,

    -- * Tracked sections (terms in a context) and substitution
    SecTrackedBy (..),
    AsmSec (..),
    AsmSecEq (..),
    morToConstSec,
    constSecToMor,
    subSec,
    subSecId,
    subSecComp,

    -- * Context comprehension (Gamma . T)
    ExtEq (..),
    ExtReal (..),
    extAssembly,
    ExtProjGr (..),
    extProjMor,
    ExtVarGr (..),
    extVarSec,
    ExtSubGr (..),
    extSubMor,
    extBetaP,
    extBetaQ,
    extUnique,

    -- * Modest arrow types and PER families in the CwF
    modArrFam,
    modLamSec,
    modAppSec,
    perFam,
) where

import Data.Algebra.Combinatory.Dependent (IsCombinatoryAlgebra (..))
import Data.Algebra.Combinatory.Morphism.Dependent (CompRel (..), Exists (..))
import Data.Kind (Type)
import Data.Realizability.Assembly.Dependent (
    AsmMor (..),
    AsmMorEq (..),
    AsmPair (..),
    Assembly (..),
    IsSetoid (..),
    PairGr,
    ProdEq (..),
    ProdReal (..),
    RelTrackedBy (..),
    bComb,
    bCombLaw,
    compAsmMor,
    forkComb,
    forkFstLaw,
    forkSndLaw,
    fstComb,
    fstCombLaw,
    iComb,
    pairAsmMor,
    pairComb,
    pairFstLaw,
    pairSndLaw,
    sndComb,
    sndCombLaw,
 )
import Data.Realizability.Assembly.Exponential.Dependent (
    ModCurryGr,
    ModEvalGr,
    ModExp,
    ModExpEq,
    ModExpReal,
    curryModExpMor,
    evalModExpMor,
    modExpAssembly,
 )
import Data.Realizability.Assembly.Modest.Dependent (
    IsModest,
    IsPER,
    PERDom,
    PERDomEq,
    PERDomReal,
    perDomAssembly,
 )
import Data.Type.Equality.Dependent (Inspect (..), Matchability, (:~:) (Refl))

{- Note [CwF structure of assemblies]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A Category with Families (Dybjer, 1996) interprets contexts as objects of a
base category, substitutions as morphisms, types over a context @Gamma@ as
elements of a presheaf @Ty(Gamma)@, and terms of type @T@ in @Gamma@ as
elements of @Tm(Gamma, T)@, together with context comprehension @Gamma . T@.

In @Asm(A)@ over a total combinatory algebra @(A, app, k, s, eqv)@:

  * A type family 'AsmFam' over a context assembly @(gam, eqG, relG)@ keeps
    a carrier type @x@ and equips each @g :: gam@ with a fiber assembly
    @(x, eqX g, relX g)@ whose equivalence and realizability relations
    respect @eqG@.
  * Reindexing ('subFam') along a substitution @morS : Delta -> Gamma@
    defines @SubFamEq d v1 v2@ and @SubFamReal d v r@ by quantifying over
    @g@ related to @d@ by @grS@. Functionality of @morS@ and @eqG@-invariance
    of the family make the reindexed fiber inhabited, saturated, and
    equivalence-respecting without extra choice assumptions.
  * A section 'AsmSec' is a functional relation @grT :: gam -> x -> Type@
    tracked by some @r :: a@ into the fiber @relX g@. Section substitution
    ('subSec') composes graphs via 'CompRel' and tracks the result with
    'bComb'. Because composition of functional graphs is strictly associative
    up to setoid equality, 'subSecId' and 'subSecComp' hold directly.
  * Context comprehension @Gamma . T@ ('extAssembly') carries @AsmPair gam x@
    with Church-pair realizers 'ExtReal', projection 'extProjMor' tracked by
    'fstComb', generic variable 'extVarSec' tracked by 'sndComb', and
    substitution extension 'extSubMor' tracked by 'forkComb'.

Every datatype in this module has strictly positive occurrences only (no
existential of function kind and no function-kind parameter applied to an
existential), so all bindings are total under the fork's totality checker.
-}

-- ---------------------------------------------------------------------------
-- Fiberwise assemblies (types in a context)
-- ---------------------------------------------------------------------------

{- | A family of assemblies indexed by a context assembly @(gam, eqG)@.
See Note [CwF structure of assemblies].
-}
type AsmFam ::
    forall (a :: Type) ->
    (a -> a -> Type) ->
    forall (gam :: Type) ->
    (gam -> gam -> Type) ->
    forall (x :: Type) ->
    (gam -> x -> x -> Type) ->
    (gam -> x -> a -> Type) ->
    Type
data AsmFam a eqv gam eqG x eqX relX where
    MkAsmFam ::
        forall
            (a :: Type)
            (eqv :: a -> a -> Type)
            (gam :: Type)
            (eqG :: gam -> gam -> Type)
            (x :: Type)
            (eqX :: gam -> x -> x -> Type)
            (relX :: gam -> x -> a -> Type).
        { famFiber :: foreach (g :: gam) -> Assembly a eqv x (eqX g) (relX g)
        , famEqRespectsG ::
            foreach (g1 :: gam) (g2 :: gam) (v1 :: x) (v2 :: x) ->
            eqG g1 g2 ->
            eqX g1 v1 v2 ->
            eqX g2 v1 v2
        , famRealRespectsG ::
            forall {r :: a}.
            foreach (g1 :: gam) (g2 :: gam) (v :: x) ->
            eqG g1 g2 ->
            relX g1 v r ->
            relX g2 v r
        } ->
        AsmFam a eqv gam eqG x eqX relX

-- | Constant family equivalence ignoring the context index @g@.
type ConstFamEq :: forall (gam :: Type) (x :: Type) -> (x -> x -> Type) -> gam -> x -> x -> Type
data ConstFamEq gam x eqX g v1 v2 where
    MkConstFamEq ::
        forall (gam :: Type) (x :: Type) (eqX :: x -> x -> Type) (g :: gam) (v1 :: x) (v2 :: x).
        eqX v1 v2 ->
        ConstFamEq gam x eqX g v1 v2

-- | Constant family realizability ignoring the context index @g@.
type ConstFamReal :: forall (a :: Type) (gam :: Type) (x :: Type) -> (x -> a -> Type) -> gam -> x -> a -> Type
data ConstFamReal a gam x relX g v r where
    MkConstFamReal ::
        forall (a :: Type) (gam :: Type) (x :: Type) (relX :: x -> a -> Type) (g :: gam) (v :: x) (r :: a).
        relX v r ->
        ConstFamReal a gam x relX g v r

-- | Lift a closed assembly @X@ to a constant type family over any context @Gamma@.
constFam ::
    forall
        (a :: Type)
        (eqv :: a -> a -> Type)
        (gam :: Type)
        (eqG :: gam -> gam -> Type)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type).
    Assembly a eqv x eqX relX ->
    AsmFam a eqv gam eqG x (ConstFamEq gam x eqX) (ConstFamReal a gam x relX)
constFam asmX =
    let sx = asmSetoid asmX
     in MkAsmFam
            { famFiber = \_ ->
                MkAssembly
                    { asmSetoid =
                        MkIsSetoid
                            { setRefl = \v -> MkConstFamEq (setRefl sx v)
                            , setSym = \v1 v2 (MkConstFamEq e) -> MkConstFamEq (setSym sx v1 v2 e)
                            , setTrans = \v1 v2 v3 (MkConstFamEq e1) (MkConstFamEq e2) -> MkConstFamEq (setTrans sx v1 v2 v3 e1 e2)
                            }
                    , asmInhabited = \v -> case asmInhabited asmX v of
                        MkExists r rv -> MkExists r (MkConstFamReal rv)
                    , asmSaturated = \v eq (MkConstFamReal rv) -> MkConstFamReal (asmSaturated asmX v eq rv)
                    , asmRespectsEq = \v1 v2 (MkConstFamEq e) (MkConstFamReal rv) -> MkConstFamReal (asmRespectsEq asmX v1 v2 e rv)
                    }
            , famEqRespectsG = \_ _ _ _ _ (MkConstFamEq e) -> MkConstFamEq e
            , famRealRespectsG = \_ _ _ _ (MkConstFamReal rv) -> MkConstFamReal rv
            }

-- | Reindexed fiber equivalence @T[sigma]@ along a substitution graph @grS :: del -> gam -> Type@.
type SubFamEq ::
    forall (del :: Type) (gam :: Type) (x :: Type) ->
    (del -> gam -> Type) ->
    (gam -> x -> x -> Type) ->
    del ->
    x ->
    x ->
    Type
data SubFamEq del gam x grS eqX d v1 v2 where
    MkSubFamEq ::
        forall (del :: Type) (gam :: Type) (x :: Type) (grS :: del -> gam -> Type) (eqX :: gam -> x -> x -> Type) (d :: del) (v1 :: x) (v2 :: x).
        (foreach (g :: gam) -> grS d g -> eqX g v1 v2) ->
        SubFamEq del gam x grS eqX d v1 v2

-- | Reindexed fiber realizability @T[sigma]@ along a substitution graph @grS :: del -> gam -> Type@.
type SubFamReal ::
    forall (a :: Type) (del :: Type) (gam :: Type) (x :: Type) ->
    (del -> gam -> Type) ->
    (gam -> x -> a -> Type) ->
    del ->
    x ->
    a ->
    Type
data SubFamReal a del gam x grS relX d v r where
    MkSubFamReal ::
        forall (a :: Type) (del :: Type) (gam :: Type) (x :: Type) (grS :: del -> gam -> Type) (relX :: gam -> x -> a -> Type) (d :: del) (v :: x) (r :: a).
        (foreach (g :: gam) -> grS d g -> relX g v r) ->
        SubFamReal a del gam x grS relX d v r

-- | Reindex a type family @T@ over @Gamma@ along a substitution @morS : Delta -> Gamma@.
subFam ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (del :: Type)
        (eqD :: del -> del -> Type)
        (relD :: del -> a -> Type)
        (gam :: Type)
        (eqG :: gam -> gam -> Type)
        (relG :: gam -> a -> Type)
        (grS :: del -> gam -> Type)
        (x :: Type)
        (eqX :: gam -> x -> x -> Type)
        (relX :: gam -> x -> a -> Type).
    IsSetoid del eqD ->
    AsmMor a app del eqD relD gam eqG relG grS ->
    AsmFam a eqv gam eqG x eqX relX ->
    AsmFam a eqv del eqD x (SubFamEq del gam x grS eqX) (SubFamReal a del gam x grS relX)
subFam sd morS fam =
    MkAsmFam
        { famFiber = \d ->
            MkAssembly
                { asmSetoid =
                    MkIsSetoid
                        { setRefl = \v -> MkSubFamEq (\g _ -> setRefl (asmSetoid (famFiber fam g)) v)
                        , setSym = \v1 v2 (MkSubFamEq e) -> MkSubFamEq (\g sg -> setSym (asmSetoid (famFiber fam g)) v1 v2 (e g sg))
                        , setTrans = \v1 v2 v3 (MkSubFamEq e1) (MkSubFamEq e2) ->
                            MkSubFamEq (\g sg -> setTrans (asmSetoid (famFiber fam g)) v1 v2 v3 (e1 g sg) (e2 g sg))
                        }
                , asmInhabited = \v -> case morTotal morS d of
                    MkExists g0 sg0 -> case asmInhabited (famFiber fam g0) v of
                        MkExists r rv0 ->
                            MkExists
                                r
                                ( MkSubFamReal
                                    (\g sg -> famRealRespectsG fam g0 g v (morFunc morS d d g0 g (setRefl sd d) sg0 sg) rv0)
                                )
                , asmSaturated = \v eq (MkSubFamReal rv) ->
                    MkSubFamReal (\g sg -> asmSaturated (famFiber fam g) v eq (rv g sg))
                , asmRespectsEq = \v1 v2 (MkSubFamEq e) (MkSubFamReal rv) ->
                    MkSubFamReal (\g sg -> asmRespectsEq (famFiber fam g) v1 v2 (e g sg) (rv g sg))
                }
        , famEqRespectsG = \d1 d2 v1 v2 eqd (MkSubFamEq e1) ->
            MkSubFamEq
                ( \g2 sg2 -> case morTotal morS d1 of
                    MkExists g1 sg1 -> famEqRespectsG fam g1 g2 v1 v2 (morFunc morS d1 d2 g1 g2 eqd sg1 sg2) (e1 g1 sg1)
                )
        , famRealRespectsG = \d1 d2 v eqd (MkSubFamReal r1) ->
            MkSubFamReal
                ( \g2 sg2 -> case morTotal morS d1 of
                    MkExists g1 sg1 -> famRealRespectsG fam g1 g2 v (morFunc morS d1 d2 g1 g2 eqd sg1 sg2) (r1 g1 sg1)
                )
        }

-- ---------------------------------------------------------------------------
-- Tracked sections (terms in a context) and substitution
-- ---------------------------------------------------------------------------

-- | Tracking law for a section @grT :: gam -> x -> Type@ of a fiberwise assembly.
type SecTrackedBy ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    forall (gam :: Type) ->
    (gam -> a -> Type) ->
    forall (x :: Type) ->
    (gam -> x -> a -> Type) ->
    (gam -> x -> Type) ->
    a ->
    Type
data SecTrackedBy a app gam relG x relX grT r where
    MkSecTrackedBy ::
        forall
            (a :: Type)
            {m :: Matchability}
            (app :: a %m -> a %m -> a)
            (gam :: Type)
            (relG :: gam -> a -> Type)
            (x :: Type)
            (relX :: gam -> x -> a -> Type)
            (grT :: gam -> x -> Type)
            (r :: a).
        (foreach (g :: gam) (v :: x) (rg :: a) -> grT g v -> relG g rg -> relX g v (app r rg)) ->
        SecTrackedBy a app gam relG x relX grT r

{- | A tracked section @t : Gamma |- T@ of a type family 'AsmFam'.
See Note [CwF structure of assemblies].
-}
type AsmSec ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    forall (gam :: Type) ->
    (gam -> gam -> Type) ->
    (gam -> a -> Type) ->
    forall (x :: Type) ->
    (gam -> x -> x -> Type) ->
    (gam -> x -> a -> Type) ->
    (gam -> x -> Type) ->
    Type
data AsmSec a app gam eqG relG x eqX relX grT where
    MkAsmSec ::
        forall
            (a :: Type)
            {m :: Matchability}
            (app :: a %m -> a %m -> a)
            (gam :: Type)
            (eqG :: gam -> gam -> Type)
            (relG :: gam -> a -> Type)
            (x :: Type)
            (eqX :: gam -> x -> x -> Type)
            (relX :: gam -> x -> a -> Type)
            (grT :: gam -> x -> Type).
        { secTotal :: foreach (g :: gam) -> Exists (grT g)
        , secFunc ::
            foreach (g1 :: gam) (g2 :: gam) (v1 :: x) (v2 :: x) ->
            eqG g1 g2 ->
            grT g1 v1 ->
            grT g2 v2 ->
            eqX g1 v1 v2
        , secClosedY ::
            foreach (g :: gam) (v1 :: x) (v2 :: x) ->
            eqX g v1 v2 ->
            grT g v1 ->
            grT g v2
        , secTracked :: Exists (SecTrackedBy a app gam relG x relX grT)
        } ->
        AsmSec a app gam eqG relG x eqX relX grT

-- | Equality of tracked sections in the same family: compares values fiberwise and ignores trackers.
type AsmSecEq ::
    forall (gam :: Type) (x :: Type) ->
    (gam -> x -> x -> Type) ->
    (gam -> x -> Type) ->
    (gam -> x -> Type) ->
    Type
data AsmSecEq gam x eqX gr1 gr2 where
    MkAsmSecEq ::
        forall (gam :: Type) (x :: Type) (eqX :: gam -> x -> x -> Type) (gr1 :: gam -> x -> Type) (gr2 :: gam -> x -> Type).
        (foreach (g :: gam) (v1 :: x) (v2 :: x) -> gr1 g v1 -> gr2 g v2 -> eqX g v1 v2) ->
        AsmSecEq gam x eqX gr1 gr2

-- | View any assembly morphism @Gamma -> X@ as a section of the constant family @constFam X@.
morToConstSec ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (gam :: Type)
        (eqG :: gam -> gam -> Type)
        (relG :: gam -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type)
        (grT :: gam -> x -> Type).
    AsmMor a app gam eqG relG x eqX relX grT ->
    AsmSec a app gam eqG relG x (ConstFamEq gam x eqX) (ConstFamReal a gam x relX) grT
morToConstSec mor =
    case morTracked mor of
        MkExists r (MkRelTrackedBy run) ->
            MkAsmSec
                { secTotal = morTotal mor
                , secFunc = \g1 g2 v1 v2 eqg t1 t2 -> MkConstFamEq (morFunc mor g1 g2 v1 v2 eqg t1 t2)
                , secClosedY = \g v1 v2 (MkConstFamEq eqx) t1 -> morClosedY mor g v1 v2 eqx t1
                , secTracked = MkExists r (MkSecTrackedBy (\g v rg t rgv -> MkConstFamReal (run g v rg t rgv)))
                }

-- | View any section of the constant family @constFam X@ as an assembly morphism @Gamma -> X@.
constSecToMor ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (gam :: Type)
        (eqG :: gam -> gam -> Type)
        (relG :: gam -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type)
        (grT :: gam -> x -> Type).
    AsmSec a app gam eqG relG x (ConstFamEq gam x eqX) (ConstFamReal a gam x relX) grT ->
    AsmMor a app gam eqG relG x eqX relX grT
constSecToMor sec =
    case secTracked sec of
        MkExists r (MkSecTrackedBy run) ->
            MkAsmMor
                { morTotal = secTotal sec
                , morFunc = \g1 g2 v1 v2 eqg t1 t2 -> case secFunc sec g1 g2 v1 v2 eqg t1 t2 of
                    MkConstFamEq e -> e
                , morClosedY = \g v1 v2 eqx t1 -> secClosedY sec g v1 v2 (MkConstFamEq eqx) t1
                , morTracked =
                    MkExists
                        r
                        ( MkRelTrackedBy
                            ( \g v rg t rgv -> case run g v rg t rgv of
                                MkConstFamReal rv -> rv
                            )
                        )
                }

-- | Substitute a section @t : Gamma |- T@ along a substitution @morS : Delta -> Gamma@, tracked by 'bComb'.
subSec ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (del :: Type)
        (eqD :: del -> del -> Type)
        (relD :: del -> a -> Type)
        (gam :: Type)
        (eqG :: gam -> gam -> Type)
        (relG :: gam -> a -> Type)
        (grS :: del -> gam -> Type)
        (x :: Type)
        (eqX :: gam -> x -> x -> Type)
        (relX :: gam -> x -> a -> Type)
        (grT :: gam -> x -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    IsSetoid del eqD ->
    AsmFam a eqv gam eqG x eqX relX ->
    AsmMor a app del eqD relD gam eqG relG grS ->
    AsmSec a app gam eqG relG x eqX relX grT ->
    AsmSec
        a
        app
        del
        eqD
        relD
        x
        (SubFamEq del gam x grS eqX)
        (SubFamReal a del gam x grS relX)
        (CompRel grS grT)
subSec k s ca sd fam morS secT =
    case morTracked morS of
        MkExists rs (MkRelTrackedBy runS) -> case secTracked secT of
            MkExists rt (MkSecTrackedBy runT) -> case bComb k s ca rt rs of
                Reveal btr Refl ->
                    MkAsmSec
                        { secTotal = \d -> case morTotal morS d of
                            MkExists g hs -> case secTotal secT g of
                                MkExists v ht -> MkExists v (MkCompRel g hs ht)
                        , secFunc = \d1 d2 v1 v2 eqd c1 c2 -> case c1 of
                            MkCompRel g1 hs1 ht1 -> case c2 of
                                MkCompRel g2 hs2 ht2 ->
                                    MkSubFamEq
                                        ( \g0 hs0 ->
                                            let eqg12 = morFunc morS d1 d2 g1 g2 eqd hs1 hs2
                                                eq10 = morFunc morS d1 d1 g1 g0 (setRefl sd d1) hs1 hs0
                                             in famEqRespectsG fam g1 g0 v1 v2 eq10 (secFunc secT g1 g2 v1 v2 eqg12 ht1 ht2)
                                        )
                        , secClosedY = \_ v1 v2 eqv12 c1 -> case eqv12 of
                            MkSubFamEq fEq -> case c1 of
                                MkCompRel g1 hs1 ht1 ->
                                    MkCompRel g1 hs1 (secClosedY secT g1 v1 v2 (fEq g1 hs1) ht1)
                        , secTracked =
                            MkExists
                                btr
                                ( MkSecTrackedBy
                                    ( \d v rd c1 rvd -> case c1 of
                                        MkCompRel g1 hs1 ht1 ->
                                            MkSubFamReal
                                                ( \g0 hs0 -> case caApply ca rs rd of
                                                    Reveal rsrd Refl ->
                                                        let rv1 = asmSaturated (famFiber fam g1) v (bCombLaw k ca rt rs rd) (runT g1 v rsrd ht1 (runS d g1 rd hs1 rvd))
                                                            eq10 = morFunc morS d d g1 g0 (setRefl sd d) hs1 hs0
                                                         in famRealRespectsG fam g1 g0 v eq10 rv1
                                                )
                                    )
                                )
                        }

-- | Identity law of section substitution: @t[id] ~ t@ fiberwise.
subSecId ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (gam :: Type)
        (eqG :: gam -> gam -> Type)
        (relG :: gam -> a -> Type)
        (x :: Type)
        (eqX :: gam -> x -> x -> Type)
        (relX :: gam -> x -> a -> Type)
        (grT :: gam -> x -> Type).
    IsSetoid gam eqG ->
    AsmFam a eqv gam eqG x eqX relX ->
    AsmSec a app gam eqG relG x eqX relX grT ->
    AsmSecEq gam x eqX (CompRel eqG grT) grT
subSecId sg fam secT =
    MkAsmSecEq
        ( \g v1 v2 c1 ht2 -> case c1 of
            MkCompRel g1 eq1 ht1 ->
                famEqRespectsG fam g1 g v1 v2 (setSym sg g g1 eq1) (secFunc secT g1 g v1 v2 (setSym sg g g1 eq1) ht1 ht2)
        )

-- | Helper step for 'subSecComp'.
subSecCompStep ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (theta :: Type)
        (eqTh :: theta -> theta -> Type)
        (relTh :: theta -> a -> Type)
        (del :: Type)
        (eqD :: del -> del -> Type)
        (relD :: del -> a -> Type)
        (gam :: Type)
        (eqG :: gam -> gam -> Type)
        (relG :: gam -> a -> Type)
        (x :: Type)
        (eqX :: gam -> x -> x -> Type)
        (relX :: gam -> x -> a -> Type)
        (grSig :: theta -> del -> Type)
        (grTau :: del -> gam -> Type)
        (grT :: gam -> x -> Type).
    IsSetoid theta eqTh ->
    AsmFam a eqv gam eqG x eqX relX ->
    AsmMor a app theta eqTh relTh del eqD relD grSig ->
    AsmMor a app del eqD relD gam eqG relG grTau ->
    AsmSec a app gam eqG relG x eqX relX grT ->
    foreach (th :: theta) (v1 :: x) (v2 :: x) ->
    CompRel (CompRel grSig grTau) grT th v1 ->
    CompRel grSig (CompRel grTau grT) th v2 ->
    SubFamEq theta gam x (CompRel grSig grTau) eqX th v1 v2
subSecCompStep sth fam morSig morTau secT th v1 v2 (MkCompRel g1 c1 hv1) (MkCompRel d2 s2 c2) =
    case c1 of
        MkCompRel d1 s1 t1 -> case c2 of
            MkCompRel g2 t2 hv2 ->
                MkSubFamEq
                    ( \g0 c0 -> case c0 of
                        MkCompRel d0 s0 t0 ->
                            let eqd12 = morFunc morSig th th d1 d2 (setRefl sth th) s1 s2
                                eqg12 = morFunc morTau d1 d2 g1 g2 eqd12 t1 t2
                                eqd10 = morFunc morSig th th d1 d0 (setRefl sth th) s1 s0
                                eqg10 = morFunc morTau d1 d0 g1 g0 eqd10 t1 t0
                             in famEqRespectsG fam g1 g0 v1 v2 eqg10 (secFunc secT g1 g2 v1 v2 eqg12 hv1 hv2)
                    )

-- | Composition law of section substitution: @t[sigma ; tau] ~ (t[tau])[sigma]@ fiberwise.
subSecComp ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (theta :: Type)
        (eqTh :: theta -> theta -> Type)
        (relTh :: theta -> a -> Type)
        (del :: Type)
        (eqD :: del -> del -> Type)
        (relD :: del -> a -> Type)
        (gam :: Type)
        (eqG :: gam -> gam -> Type)
        (relG :: gam -> a -> Type)
        (x :: Type)
        (eqX :: gam -> x -> x -> Type)
        (relX :: gam -> x -> a -> Type)
        (grSig :: theta -> del -> Type)
        (grTau :: del -> gam -> Type)
        (grT :: gam -> x -> Type).
    IsSetoid theta eqTh ->
    AsmFam a eqv gam eqG x eqX relX ->
    AsmMor a app theta eqTh relTh del eqD relD grSig ->
    AsmMor a app del eqD relD gam eqG relG grTau ->
    AsmSec a app gam eqG relG x eqX relX grT ->
    AsmSecEq
        theta
        x
        (SubFamEq theta gam x (CompRel grSig grTau) eqX)
        (CompRel (CompRel grSig grTau) grT)
        (CompRel grSig (CompRel grTau grT))
subSecComp sth fam morSig morTau secT =
    MkAsmSecEq (subSecCompStep sth fam morSig morTau secT)

-- ---------------------------------------------------------------------------
-- Context comprehension (Gamma . T)
-- ---------------------------------------------------------------------------

-- | Setoid equivalence on the extended context @Gamma . T@.
type ExtEq ::
    forall (gam :: Type) (x :: Type) ->
    (gam -> gam -> Type) ->
    (gam -> x -> x -> Type) ->
    AsmPair gam x ->
    AsmPair gam x ->
    Type
data ExtEq gam x eqG eqX p1 p2 where
    MkExtEq ::
        forall (gam :: Type) (x :: Type) (eqG :: gam -> gam -> Type) (eqX :: gam -> x -> x -> Type) (g1 :: gam) (v1 :: x) (g2 :: gam) (v2 :: x).
        eqG g1 g2 ->
        eqX g1 v1 v2 ->
        ExtEq gam x eqG eqX (MkAsmPair g1 v1) (MkAsmPair g2 v2)

-- | Realizability relation on the extended context @Gamma . T@ via Church pairs.
type ExtReal ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    a ->
    a ->
    forall (gam :: Type) ->
    (gam -> a -> Type) ->
    forall (x :: Type) ->
    (gam -> x -> a -> Type) ->
    AsmPair gam x ->
    a ->
    Type
data ExtReal a app k s gam relG x relX p r where
    MkExtReal ::
        forall
            (a :: Type)
            {m :: Matchability}
            (app :: a %m -> a %m -> a)
            (k :: a)
            (s :: a)
            (gam :: Type)
            (relG :: gam -> a -> Type)
            (x :: Type)
            (relX :: gam -> x -> a -> Type)
            (g :: gam)
            (v :: x)
            (r :: a).
        relG g (app r k) ->
        relX g v (app r (app k (app (app s k) k))) ->
        ExtReal a app k s gam relG x relX (MkAsmPair g v) r

-- | Reflexivity helper for 'ExtEq'.
extSetRefl ::
    forall (a :: Type) (eqv :: a -> a -> Type) (gam :: Type) (eqG :: gam -> gam -> Type) (x :: Type) (eqX :: gam -> x -> x -> Type) (relX :: gam -> x -> a -> Type).
    IsSetoid gam eqG ->
    AsmFam a eqv gam eqG x eqX relX ->
    foreach (p :: AsmPair gam x) ->
    ExtEq gam x eqG eqX p p
extSetRefl sg fam (MkAsmPair g v) = MkExtEq (setRefl sg g) (setRefl (asmSetoid (famFiber fam g)) v)

-- | Inhabitation helper for 'ExtReal'.
extInhabited ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (gam :: Type)
        (eqG :: gam -> gam -> Type)
        (relG :: gam -> a -> Type)
        (x :: Type)
        (eqX :: gam -> x -> x -> Type)
        (relX :: gam -> x -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    Assembly a eqv gam eqG relG ->
    AsmFam a eqv gam eqG x eqX relX ->
    foreach (p :: AsmPair gam x) ->
    Exists (ExtReal a app k s gam relG x relX p)
extInhabited k s ca asmG fam (MkAsmPair g v) =
    case asmInhabited asmG g of
        MkExists rg rvg -> case asmInhabited (famFiber fam g) v of
            MkExists rx rvx -> case pairComb k s ca rg rx of
                Reveal pr Refl ->
                    MkExists
                        pr
                        ( MkExtReal
                            (asmSaturated asmG g (pairFstLaw k s ca rg rx) rvg)
                            (asmSaturated (famFiber fam g) v (pairSndLaw k s ca rg rx) rvx)
                        )

-- | Symmetry helper for 'ExtEq'.
extSetSym ::
    forall (a :: Type) (eqv :: a -> a -> Type) (gam :: Type) (eqG :: gam -> gam -> Type) (x :: Type) (eqX :: gam -> x -> x -> Type) (relX :: gam -> x -> a -> Type).
    IsSetoid gam eqG ->
    AsmFam a eqv gam eqG x eqX relX ->
    foreach (p1 :: AsmPair gam x) (p2 :: AsmPair gam x) ->
    ExtEq gam x eqG eqX p1 p2 ->
    ExtEq gam x eqG eqX p2 p1
extSetSym sg fam (MkAsmPair g1 v1) (MkAsmPair g2 v2) (MkExtEq eg ev) =
    MkExtEq (setSym sg g1 g2 eg) (setSym (asmSetoid (famFiber fam g2)) v1 v2 (famEqRespectsG fam g1 g2 v1 v2 eg ev))

-- | Transitivity helper for 'ExtEq'.
extSetTrans ::
    forall (a :: Type) (eqv :: a -> a -> Type) (gam :: Type) (eqG :: gam -> gam -> Type) (x :: Type) (eqX :: gam -> x -> x -> Type) (relX :: gam -> x -> a -> Type).
    IsSetoid gam eqG ->
    AsmFam a eqv gam eqG x eqX relX ->
    foreach (p1 :: AsmPair gam x) (p2 :: AsmPair gam x) (p3 :: AsmPair gam x) ->
    ExtEq gam x eqG eqX p1 p2 ->
    ExtEq gam x eqG eqX p2 p3 ->
    ExtEq gam x eqG eqX p1 p3
extSetTrans sg fam (MkAsmPair g1 v1) (MkAsmPair g2 v2) (MkAsmPair g3 v3) (MkExtEq eg1 ev1) (MkExtEq eg2 ev2) =
    let ev2' = famEqRespectsG fam g2 g1 v2 v3 (setSym sg g1 g2 eg1) ev2
     in MkExtEq (setTrans sg g1 g2 g3 eg1 eg2) (setTrans (asmSetoid (famFiber fam g1)) v1 v2 v3 ev1 ev2')

-- | Saturation helper for 'ExtReal'.
extSaturated ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (gam :: Type)
        (eqG :: gam -> gam -> Type)
        (relG :: gam -> a -> Type)
        (x :: Type)
        (eqX :: gam -> x -> x -> Type)
        (relX :: gam -> x -> a -> Type)
        {r1 :: a}
        {r2 :: a}.
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    Assembly a eqv gam eqG relG ->
    AsmFam a eqv gam eqG x eqX relX ->
    foreach (p :: AsmPair gam x) ->
    eqv r1 r2 ->
    ExtReal a app k s gam relG x relX p r2 ->
    ExtReal a app k s gam relG x relX p r1
extSaturated k s ca asmG fam (MkAsmPair g v) eq (MkExtReal pg pv) =
    case iComb k s ca of
        Reveal i Refl -> case caApply ca k i of
            Reveal ki Refl ->
                MkExtReal
                    (asmSaturated asmG g (caAppL ca k eq) pg)
                    (asmSaturated (famFiber fam g) v (caAppL ca ki eq) pv)

-- | Equivalence respect helper for 'ExtReal'.
extRespectsEq ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (k :: a)
        (s :: a)
        (gam :: Type)
        (eqG :: gam -> gam -> Type)
        (relG :: gam -> a -> Type)
        (x :: Type)
        (eqX :: gam -> x -> x -> Type)
        (relX :: gam -> x -> a -> Type)
        {r :: a}.
    Assembly a eqv gam eqG relG ->
    AsmFam a eqv gam eqG x eqX relX ->
    foreach (p1 :: AsmPair gam x) (p2 :: AsmPair gam x) ->
    ExtEq gam x eqG eqX p1 p2 ->
    ExtReal a app k s gam relG x relX p1 r ->
    ExtReal a app k s gam relG x relX p2 r
extRespectsEq asmG fam (MkAsmPair g1 v1) (MkAsmPair g2 v2) (MkExtEq eg ev) (MkExtReal pg pv) =
    MkExtReal
        (asmRespectsEq asmG g1 g2 eg pg)
        (famRealRespectsG fam g1 g2 v2 eg (asmRespectsEq (famFiber fam g1) v1 v2 ev pv))

-- | The context comprehension assembly @Gamma . T@.
extAssembly ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (gam :: Type)
        (eqG :: gam -> gam -> Type)
        (relG :: gam -> a -> Type)
        (x :: Type)
        (eqX :: gam -> x -> x -> Type)
        (relX :: gam -> x -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    Assembly a eqv gam eqG relG ->
    AsmFam a eqv gam eqG x eqX relX ->
    Assembly a eqv (AsmPair gam x) (ExtEq gam x eqG eqX) (ExtReal a app k s gam relG x relX)
extAssembly k s ca asmG fam =
    let sg = asmSetoid asmG
     in MkAssembly
            { asmSetoid =
                MkIsSetoid
                    { setRefl = extSetRefl sg fam
                    , setSym = extSetSym sg fam
                    , setTrans = extSetTrans sg fam
                    }
            , asmInhabited = extInhabited k s ca asmG fam
            , asmSaturated = extSaturated k s ca asmG fam
            , asmRespectsEq = extRespectsEq asmG fam
            }

-- | Graph of the comprehension projection @p : Gamma . T -> Gamma@.
type ExtProjGr :: forall (gam :: Type) (x :: Type) -> (gam -> gam -> Type) -> AsmPair gam x -> gam -> Type
data ExtProjGr gam x eqG p g where
    MkExtProjGr ::
        forall (gam :: Type) (x :: Type) (eqG :: gam -> gam -> Type) (g0 :: gam) (v0 :: x) (g :: gam).
        eqG g0 g ->
        ExtProjGr gam x eqG (MkAsmPair g0 v0) g

-- | Totality helper for 'ExtProjGr'.
extProjMorTotal ::
    forall (gam :: Type) (x :: Type) (eqG :: gam -> gam -> Type).
    IsSetoid gam eqG ->
    foreach (p :: AsmPair gam x) ->
    Exists (ExtProjGr gam x eqG p)
extProjMorTotal sg (MkAsmPair g _) = MkExists g (MkExtProjGr (setRefl sg g))

-- | Functionality helper for 'extProjMor'.
extProjMorFunc ::
    forall (gam :: Type) (x :: Type) (eqG :: gam -> gam -> Type) (eqX :: gam -> x -> x -> Type).
    IsSetoid gam eqG ->
    foreach (p1 :: AsmPair gam x) (p2 :: AsmPair gam x) (g1 :: gam) (g2 :: gam) ->
    ExtEq gam x eqG eqX p1 p2 ->
    ExtProjGr gam x eqG p1 g1 ->
    ExtProjGr gam x eqG p2 g2 ->
    eqG g1 g2
extProjMorFunc sg (MkAsmPair a1 _) (MkAsmPair a2 _) g1 g2 (MkExtEq ega _) (MkExtProjGr e1) (MkExtProjGr e2) =
    setTrans sg g1 a1 g2 (setSym sg a1 g1 e1) (setTrans sg a1 a2 g2 ega e2)

-- | Codomain-closure helper for 'extProjMor'.
extProjMorClosedY ::
    forall (gam :: Type) (x :: Type) (eqG :: gam -> gam -> Type).
    IsSetoid gam eqG ->
    foreach (p0 :: AsmPair gam x) (g1 :: gam) (g2 :: gam) ->
    eqG g1 g2 ->
    ExtProjGr gam x eqG p0 g1 ->
    ExtProjGr gam x eqG p0 g2
extProjMorClosedY sg (MkAsmPair a0 _) g1 g2 eqg (MkExtProjGr e1) =
    MkExtProjGr (setTrans sg a0 g1 g2 e1 eqg)

-- | Tracking helper for 'extProjMor'.
extProjMorTrack ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (gam :: Type)
        (eqG :: gam -> gam -> Type)
        (relG :: gam -> a -> Type)
        (x :: Type)
        (relX :: gam -> x -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    Assembly a eqv gam eqG relG ->
    foreach (p0 :: AsmPair gam x) (g :: gam) (r :: a) ->
    ExtProjGr gam x eqG p0 g ->
    ExtReal a app k s gam relG x relX p0 r ->
    relG g (app (app (app s (app (app s k) k)) (app k k)) r)
extProjMorTrack k s ca asmG (MkAsmPair a0 _) g r (MkExtProjGr e) (MkExtReal pg _) =
    asmSaturated asmG g (fstCombLaw k s ca r) (asmRespectsEq asmG a0 g e pg)

-- | Context comprehension projection @p : Gamma . T -> Gamma@, tracked by 'fstComb'.
extProjMor ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (gam :: Type)
        (eqG :: gam -> gam -> Type)
        (relG :: gam -> a -> Type)
        (x :: Type)
        (eqX :: gam -> x -> x -> Type)
        (relX :: gam -> x -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    Assembly a eqv gam eqG relG ->
    AsmMor a app (AsmPair gam x) (ExtEq gam x eqG eqX) (ExtReal a app k s gam relG x relX) gam eqG relG (ExtProjGr gam x eqG)
extProjMor k s ca asmG =
    let sg = asmSetoid asmG
     in case fstComb k s ca of
            Reveal fc Refl ->
                MkAsmMor
                    { morTotal = extProjMorTotal sg
                    , morFunc = extProjMorFunc sg
                    , morClosedY = extProjMorClosedY sg
                    , morTracked =
                        MkExists
                            fc
                            (MkRelTrackedBy (extProjMorTrack k s ca asmG))
                    }

-- | Graph of the generic variable section @q : Gamma . T |- T[p]@.
type ExtVarGr :: forall (gam :: Type) (x :: Type) -> (gam -> x -> x -> Type) -> AsmPair gam x -> x -> Type
data ExtVarGr gam x eqX p v where
    MkExtVarGr ::
        forall (gam :: Type) (x :: Type) (eqX :: gam -> x -> x -> Type) (g0 :: gam) (v0 :: x) (v :: x).
        eqX g0 v0 v ->
        ExtVarGr gam x eqX (MkAsmPair g0 v0) v

-- | Totality helper for 'ExtVarGr'.
extVarSecTotal ::
    forall (a :: Type) (eqv :: a -> a -> Type) (gam :: Type) (eqG :: gam -> gam -> Type) (x :: Type) (eqX :: gam -> x -> x -> Type) (relX :: gam -> x -> a -> Type).
    AsmFam a eqv gam eqG x eqX relX ->
    foreach (p :: AsmPair gam x) ->
    Exists (ExtVarGr gam x eqX p)
extVarSecTotal fam (MkAsmPair g v) = MkExists v (MkExtVarGr (setRefl (asmSetoid (famFiber fam g)) v))

-- | Functionality helper for 'extVarSec'.
extVarSecFunc ::
    forall (a :: Type) (eqv :: a -> a -> Type) (gam :: Type) (eqG :: gam -> gam -> Type) (x :: Type) (eqX :: gam -> x -> x -> Type) (relX :: gam -> x -> a -> Type).
    IsSetoid gam eqG ->
    AsmFam a eqv gam eqG x eqX relX ->
    foreach (p1 :: AsmPair gam x) (p2 :: AsmPair gam x) (w1 :: x) (w2 :: x) ->
    ExtEq gam x eqG eqX p1 p2 ->
    ExtVarGr gam x eqX p1 w1 ->
    ExtVarGr gam x eqX p2 w2 ->
    SubFamEq (AsmPair gam x) gam x (ExtProjGr gam x eqG) eqX p1 w1 w2
extVarSecFunc sg fam (MkAsmPair g1 v1) (MkAsmPair g2 v2) w1 w2 (MkExtEq eg ev) (MkExtVarGr e1) (MkExtVarGr e2) =
    let sf1 = asmSetoid (famFiber fam g1)
        e2' = famEqRespectsG fam g2 g1 v2 w2 (setSym sg g1 g2 eg) e2
        ew = setTrans sf1 w1 v1 w2 (setSym sf1 v1 w1 e1) (setTrans sf1 v1 v2 w2 ev e2')
     in MkSubFamEq (\g0 (MkExtProjGr eg10) -> famEqRespectsG fam g1 g0 w1 w2 eg10 ew)

-- | Codomain-closure helper for 'extVarSec'.
extVarSecClosedY ::
    forall (a :: Type) (eqv :: a -> a -> Type) (gam :: Type) (eqG :: gam -> gam -> Type) (x :: Type) (eqX :: gam -> x -> x -> Type) (relX :: gam -> x -> a -> Type).
    IsSetoid gam eqG ->
    AsmFam a eqv gam eqG x eqX relX ->
    foreach (p0 :: AsmPair gam x) (w1 :: x) (w2 :: x) ->
    SubFamEq (AsmPair gam x) gam x (ExtProjGr gam x eqG) eqX p0 w1 w2 ->
    ExtVarGr gam x eqX p0 w1 ->
    ExtVarGr gam x eqX p0 w2
extVarSecClosedY sg fam (MkAsmPair g0 v0) w1 w2 (MkSubFamEq ew) (MkExtVarGr e1) =
    let sf0 = asmSetoid (famFiber fam g0)
     in MkExtVarGr (setTrans sf0 v0 w1 w2 e1 (ew g0 (MkExtProjGr (setRefl sg g0))))

-- | Tracking helper for 'extVarSec'.
extVarSecTrack ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (gam :: Type)
        (eqG :: gam -> gam -> Type)
        (relG :: gam -> a -> Type)
        (x :: Type)
        (eqX :: gam -> x -> x -> Type)
        (relX :: gam -> x -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmFam a eqv gam eqG x eqX relX ->
    foreach (p0 :: AsmPair gam x) (w :: x) (r :: a) ->
    ExtVarGr gam x eqX p0 w ->
    ExtReal a app k s gam relG x relX p0 r ->
    SubFamReal a (AsmPair gam x) gam x (ExtProjGr gam x eqG) relX p0 w (app (app (app s (app (app s k) k)) (app k (app k (app (app s k) k)))) r)
extVarSecTrack k s ca fam (MkAsmPair g0 v0) w r (MkExtVarGr ev) (MkExtReal _ pv) =
    let rw = asmSaturated (famFiber fam g0) w (sndCombLaw k s ca r) (asmRespectsEq (famFiber fam g0) v0 w ev pv)
     in MkSubFamReal (\g1 (MkExtProjGr eg01) -> famRealRespectsG fam g0 g1 w eg01 rw)

-- | Generic variable section @q : Gamma . T |- T[p]@, tracked by 'sndComb'.
extVarSec ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (gam :: Type)
        (eqG :: gam -> gam -> Type)
        (relG :: gam -> a -> Type)
        (x :: Type)
        (eqX :: gam -> x -> x -> Type)
        (relX :: gam -> x -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    IsSetoid gam eqG ->
    AsmFam a eqv gam eqG x eqX relX ->
    AsmSec
        a
        app
        (AsmPair gam x)
        (ExtEq gam x eqG eqX)
        (ExtReal a app k s gam relG x relX)
        x
        (SubFamEq (AsmPair gam x) gam x (ExtProjGr gam x eqG) eqX)
        (SubFamReal a (AsmPair gam x) gam x (ExtProjGr gam x eqG) relX)
        (ExtVarGr gam x eqX)
extVarSec k s ca sg fam =
    case sndComb k s ca of
        Reveal sc Refl ->
            MkAsmSec
                { secTotal = extVarSecTotal fam
                , secFunc = extVarSecFunc sg fam
                , secClosedY = extVarSecClosedY sg fam
                , secTracked =
                    MkExists
                        sc
                        (MkSecTrackedBy (extVarSecTrack k s ca fam))
                }

-- | Graph of substitution extension @<sigma, t> : Delta -> Gamma . T@.
type ExtSubGr ::
    forall (del :: Type) (gam :: Type) (x :: Type) ->
    (del -> gam -> Type) ->
    (del -> x -> Type) ->
    del ->
    AsmPair gam x ->
    Type
data ExtSubGr del gam x grS grT d p where
    MkExtSubGr ::
        forall (del :: Type) (gam :: Type) (x :: Type) (grS :: del -> gam -> Type) (grT :: del -> x -> Type) (d :: del) (g :: gam) (v :: x).
        grS d g ->
        grT d v ->
        ExtSubGr del gam x grS grT d (MkAsmPair g v)

-- | Functionality helper for 'extSubMor'.
extSubMorFunc ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (del :: Type)
        (eqD :: del -> del -> Type)
        (relD :: del -> a -> Type)
        (gam :: Type)
        (eqG :: gam -> gam -> Type)
        (relG :: gam -> a -> Type)
        (x :: Type)
        (eqX :: gam -> x -> x -> Type)
        (relX :: gam -> x -> a -> Type)
        (grS :: del -> gam -> Type)
        (grT :: del -> x -> Type).
    AsmMor a app del eqD relD gam eqG relG grS ->
    AsmSec a app del eqD relD x (SubFamEq del gam x grS eqX) (SubFamReal a del gam x grS relX) grT ->
    foreach (d1 :: del) (d2 :: del) (p1 :: AsmPair gam x) (p2 :: AsmPair gam x) ->
    eqD d1 d2 ->
    ExtSubGr del gam x grS grT d1 p1 ->
    ExtSubGr del gam x grS grT d2 p2 ->
    ExtEq gam x eqG eqX p1 p2
extSubMorFunc morS secT d1 d2 (MkAsmPair a1 v1) (MkAsmPair a2 v2) eqd (MkExtSubGr s1 t1) (MkExtSubGr s2 t2) =
    case secFunc secT d1 d2 v1 v2 eqd t1 t2 of
        MkSubFamEq eqv12 -> MkExtEq (morFunc morS d1 d2 a1 a2 eqd s1 s2) (eqv12 a1 s1)

-- | Codomain-closure helper for 'extSubMor'.
extSubMorClosedY ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (del :: Type)
        (eqD :: del -> del -> Type)
        (relD :: del -> a -> Type)
        (gam :: Type)
        (eqG :: gam -> gam -> Type)
        (relG :: gam -> a -> Type)
        (x :: Type)
        (eqX :: gam -> x -> x -> Type)
        (relX :: gam -> x -> a -> Type)
        (grS :: del -> gam -> Type)
        (grT :: del -> x -> Type).
    IsSetoid del eqD ->
    AsmFam a eqv gam eqG x eqX relX ->
    AsmMor a app del eqD relD gam eqG relG grS ->
    AsmSec a app del eqD relD x (SubFamEq del gam x grS eqX) (SubFamReal a del gam x grS relX) grT ->
    foreach (d :: del) (p1 :: AsmPair gam x) (p2 :: AsmPair gam x) ->
    ExtEq gam x eqG eqX p1 p2 ->
    ExtSubGr del gam x grS grT d p1 ->
    ExtSubGr del gam x grS grT d p2
extSubMorClosedY sd fam morS secT d (MkAsmPair a1 v1) (MkAsmPair a2 v2) (MkExtEq ega ev) (MkExtSubGr s1 t1) =
    let s2 = morClosedY morS d a1 a2 ega s1
        eqSub = MkSubFamEq (\g0 hs0 -> famEqRespectsG fam a1 g0 v1 v2 (morFunc morS d d a1 g0 (setRefl sd d) s1 hs0) ev)
     in MkExtSubGr s2 (secClosedY secT d v1 v2 eqSub t1)

-- | Tracking helper for 'extSubMor'.
extSubMorTrack ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (del :: Type)
        (relD :: del -> a -> Type)
        (gam :: Type)
        (eqG :: gam -> gam -> Type)
        (relG :: gam -> a -> Type)
        (x :: Type)
        (eqX :: gam -> x -> x -> Type)
        (relX :: gam -> x -> a -> Type)
        (grS :: del -> gam -> Type)
        (grT :: del -> x -> Type).
    foreach (k :: a) (s :: a) (rs :: a) (rt :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    Assembly a eqv gam eqG relG ->
    AsmFam a eqv gam eqG x eqX relX ->
    RelTrackedBy a app del relD gam relG grS rs ->
    SecTrackedBy a app del relD x (SubFamReal a del gam x grS relX) grT rt ->
    foreach (d :: del) (p :: AsmPair gam x) (rd :: a) ->
    ExtSubGr del gam x grS grT d p ->
    relD d rd ->
    ExtReal
        a
        app
        k
        s
        gam
        relG
        x
        relX
        p
        ( app
            ( app
                ( app
                    s
                    ( app
                        (app s (app k s))
                        ( app
                            (app s (app k (app s (app (app s k) k))))
                            (app (app s (app k k)) rs)
                        )
                    )
                )
                (app (app s (app k k)) rt)
            )
            rd
        )
extSubMorTrack k s rs rt ca asmG fam (MkRelTrackedBy runS) (MkSecTrackedBy runT) d (MkAsmPair g v) rd (MkExtSubGr hs ht) rvd =
    case runT d v rd ht rvd of
        MkSubFamReal rv ->
            MkExtReal
                (asmSaturated asmG g (forkFstLaw k s ca rs rt rd) (runS d g rd hs rvd))
                (asmSaturated (famFiber fam g) v (forkSndLaw k s ca rs rt rd) (rv g hs))

-- | Substitution extension @<sigma, t> : Delta -> Gamma . T@, tracked by 'forkComb'.
extSubMor ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (del :: Type)
        (eqD :: del -> del -> Type)
        (relD :: del -> a -> Type)
        (gam :: Type)
        (eqG :: gam -> gam -> Type)
        (relG :: gam -> a -> Type)
        (x :: Type)
        (eqX :: gam -> x -> x -> Type)
        (relX :: gam -> x -> a -> Type)
        (grS :: del -> gam -> Type)
        (grT :: del -> x -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    IsSetoid del eqD ->
    Assembly a eqv gam eqG relG ->
    AsmFam a eqv gam eqG x eqX relX ->
    AsmMor a app del eqD relD gam eqG relG grS ->
    AsmSec a app del eqD relD x (SubFamEq del gam x grS eqX) (SubFamReal a del gam x grS relX) grT ->
    AsmMor
        a
        app
        del
        eqD
        relD
        (AsmPair gam x)
        (ExtEq gam x eqG eqX)
        (ExtReal a app k s gam relG x relX)
        (ExtSubGr del gam x grS grT)
extSubMor k s ca sd asmG fam morS secT =
    case morTracked morS of
        MkExists rs trS -> case secTracked secT of
            MkExists rt trT -> case forkComb k s ca rs rt of
                Reveal fk Refl ->
                    MkAsmMor
                        { morTotal = \d -> case morTotal morS d of
                            MkExists g hs -> case secTotal secT d of
                                MkExists v ht -> MkExists (MkAsmPair g v) (MkExtSubGr hs ht)
                        , morFunc = extSubMorFunc morS secT
                        , morClosedY = extSubMorClosedY sd fam morS secT
                        , morTracked =
                            MkExists
                                fk
                                (MkRelTrackedBy (extSubMorTrack k s rs rt ca asmG fam trS trT))
                        }

-- | Helper step for 'extBetaP'.
extBetaPStep ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (del :: Type)
        (eqD :: del -> del -> Type)
        (relD :: del -> a -> Type)
        (gam :: Type)
        (eqG :: gam -> gam -> Type)
        (relG :: gam -> a -> Type)
        (x :: Type)
        (grS :: del -> gam -> Type)
        (grT :: del -> x -> Type).
    IsSetoid del eqD ->
    IsSetoid gam eqG ->
    AsmMor a app del eqD relD gam eqG relG grS ->
    foreach (d :: del) (g1 :: gam) (g2 :: gam) ->
    CompRel (ExtSubGr del gam x grS grT) (ExtProjGr gam x eqG) d g1 ->
    grS d g2 ->
    eqG g1 g2
extBetaPStep sd sg morS d g1 g2 (MkCompRel p0 c1 c2) hs2 =
    extBetaPPair sd sg morS d p0 g1 g2 c1 c2 hs2

-- | Pair-unwrapping helper for 'extBetaPStep'.
extBetaPPair ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (del :: Type)
        (eqD :: del -> del -> Type)
        (relD :: del -> a -> Type)
        (gam :: Type)
        (eqG :: gam -> gam -> Type)
        (relG :: gam -> a -> Type)
        (x :: Type)
        (grS :: del -> gam -> Type)
        (grT :: del -> x -> Type).
    IsSetoid del eqD ->
    IsSetoid gam eqG ->
    AsmMor a app del eqD relD gam eqG relG grS ->
    foreach (d :: del) (p0 :: AsmPair gam x) (g1 :: gam) (g2 :: gam) ->
    ExtSubGr del gam x grS grT d p0 ->
    ExtProjGr gam x eqG p0 g1 ->
    grS d g2 ->
    eqG g1 g2
extBetaPPair sd sg morS d (MkAsmPair g0 _) g1 g2 (MkExtSubGr hs0 _) (MkExtProjGr eg01) hs2 =
    setTrans sg g1 g0 g2 (setSym sg g0 g1 eg01) (morFunc morS d d g0 g2 (setRefl sd d) hs0 hs2)

-- | First comprehension beta law: @<sigma, t> ; p ~ sigma@.
extBetaP ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (del :: Type)
        (eqD :: del -> del -> Type)
        (relD :: del -> a -> Type)
        (gam :: Type)
        (eqG :: gam -> gam -> Type)
        (relG :: gam -> a -> Type)
        (x :: Type)
        (grS :: del -> gam -> Type)
        (grT :: del -> x -> Type).
    IsSetoid del eqD ->
    IsSetoid gam eqG ->
    AsmMor a app del eqD relD gam eqG relG grS ->
    AsmMorEq del gam eqG (CompRel (ExtSubGr del gam x grS grT) (ExtProjGr gam x eqG)) grS
extBetaP sd sg morS = MkAsmMorEq (extBetaPStep sd sg morS)

-- | Helper step for 'extBetaQ'.
extBetaQStep ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (del :: Type)
        (eqD :: del -> del -> Type)
        (relD :: del -> a -> Type)
        (gam :: Type)
        (eqG :: gam -> gam -> Type)
        (relG :: gam -> a -> Type)
        (x :: Type)
        (eqX :: gam -> x -> x -> Type)
        (relX :: gam -> x -> a -> Type)
        (grS :: del -> gam -> Type)
        (grT :: del -> x -> Type).
    IsSetoid del eqD ->
    AsmFam a eqv gam eqG x eqX relX ->
    AsmMor a app del eqD relD gam eqG relG grS ->
    AsmSec a app del eqD relD x (SubFamEq del gam x grS eqX) (SubFamReal a del gam x grS relX) grT ->
    foreach (d :: del) (v1 :: x) (v2 :: x) ->
    CompRel (ExtSubGr del gam x grS grT) (ExtVarGr gam x eqX) d v1 ->
    grT d v2 ->
    SubFamEq del gam x grS eqX d v1 v2
extBetaQStep sd fam morS secT d v1 v2 (MkCompRel p0 c1 c2) ht2 =
    extBetaQPair sd fam morS secT d p0 v1 v2 c1 c2 ht2

-- | Pair-unwrapping helper for 'extBetaQStep'.
extBetaQPair ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (del :: Type)
        (eqD :: del -> del -> Type)
        (relD :: del -> a -> Type)
        (gam :: Type)
        (eqG :: gam -> gam -> Type)
        (relG :: gam -> a -> Type)
        (x :: Type)
        (eqX :: gam -> x -> x -> Type)
        (relX :: gam -> x -> a -> Type)
        (grS :: del -> gam -> Type)
        (grT :: del -> x -> Type).
    IsSetoid del eqD ->
    AsmFam a eqv gam eqG x eqX relX ->
    AsmMor a app del eqD relD gam eqG relG grS ->
    AsmSec a app del eqD relD x (SubFamEq del gam x grS eqX) (SubFamReal a del gam x grS relX) grT ->
    foreach (d :: del) (p0 :: AsmPair gam x) (v1 :: x) (v2 :: x) ->
    ExtSubGr del gam x grS grT d p0 ->
    ExtVarGr gam x eqX p0 v1 ->
    grT d v2 ->
    SubFamEq del gam x grS eqX d v1 v2
extBetaQPair sd fam morS secT d (MkAsmPair g0 v0) v1 v2 (MkExtSubGr hs0 ht0) (MkExtVarGr ev01) ht2 =
    MkSubFamEq
        ( \g' hs' ->
            let sf0 = asmSetoid (famFiber fam g0)
             in case secFunc secT d d v0 v2 (setRefl sd d) ht0 ht2 of
                    MkSubFamEq eq02 ->
                        let ev12 = setTrans sf0 v1 v0 v2 (setSym sf0 v0 v1 ev01) (eq02 g0 hs0)
                         in famEqRespectsG fam g0 g' v1 v2 (morFunc morS d d g0 g' (setRefl sd d) hs0 hs') ev12
        )

-- | Second comprehension beta law: @q[<sigma, t>] ~ t@.
extBetaQ ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (del :: Type)
        (eqD :: del -> del -> Type)
        (relD :: del -> a -> Type)
        (gam :: Type)
        (eqG :: gam -> gam -> Type)
        (relG :: gam -> a -> Type)
        (x :: Type)
        (eqX :: gam -> x -> x -> Type)
        (relX :: gam -> x -> a -> Type)
        (grS :: del -> gam -> Type)
        (grT :: del -> x -> Type).
    IsSetoid del eqD ->
    AsmFam a eqv gam eqG x eqX relX ->
    AsmMor a app del eqD relD gam eqG relG grS ->
    AsmSec a app del eqD relD x (SubFamEq del gam x grS eqX) (SubFamReal a del gam x grS relX) grT ->
    AsmSecEq del x (SubFamEq del gam x grS eqX) (CompRel (ExtSubGr del gam x grS grT) (ExtVarGr gam x eqX)) grT
extBetaQ sd fam morS secT = MkAsmSecEq (extBetaQStep sd fam morS secT)

-- | Helper step for 'extUnique'.
extUniqueStep ::
    forall
        (a :: Type)
        (eqv :: a -> a -> Type)
        (del :: Type)
        (gam :: Type)
        (eqG :: gam -> gam -> Type)
        (x :: Type)
        (eqX :: gam -> x -> x -> Type)
        (relX :: gam -> x -> a -> Type)
        (grS :: del -> gam -> Type)
        (grT :: del -> x -> Type)
        (grH :: del -> AsmPair gam x -> Type).
    IsSetoid gam eqG ->
    AsmFam a eqv gam eqG x eqX relX ->
    AsmMorEq del gam eqG (CompRel grH (ExtProjGr gam x eqG)) grS ->
    AsmSecEq del x (SubFamEq del gam x grS eqX) (CompRel grH (ExtVarGr gam x eqX)) grT ->
    foreach (d :: del) (p1 :: AsmPair gam x) (p2 :: AsmPair gam x) ->
    grH d p1 ->
    ExtSubGr del gam x grS grT d p2 ->
    ExtEq gam x eqG eqX p1 p2
extUniqueStep sg fam (MkAsmMorEq eqP) (MkAsmSecEq eqQ) d (MkAsmPair g1 v1) (MkAsmPair g2' v2) hh (MkExtSubGr hs2 ht2) =
    let eg = eqP d g1 g2' (MkCompRel (MkAsmPair g1 v1) hh (MkExtProjGr (setRefl sg g1))) hs2
     in case eqQ d v1 v2 (MkCompRel (MkAsmPair g1 v1) hh (MkExtVarGr (setRefl (asmSetoid (famFiber fam g1)) v1))) ht2 of
            MkSubFamEq evSub ->
                MkExtEq eg (famEqRespectsG fam g2' g1 v1 v2 (setSym sg g1 g2' eg) (evSub g2' hs2))

-- | Uniqueness (eta) law of context comprehension: if @h ; p ~ sigma@ and @q[h] ~ t@, then @h ~ <sigma, t>@.
extUnique ::
    forall
        (a :: Type)
        (eqv :: a -> a -> Type)
        (del :: Type)
        (gam :: Type)
        (eqG :: gam -> gam -> Type)
        (x :: Type)
        (eqX :: gam -> x -> x -> Type)
        (relX :: gam -> x -> a -> Type)
        (grS :: del -> gam -> Type)
        (grT :: del -> x -> Type)
        (grH :: del -> AsmPair gam x -> Type).
    IsSetoid gam eqG ->
    AsmFam a eqv gam eqG x eqX relX ->
    AsmMorEq del gam eqG (CompRel grH (ExtProjGr gam x eqG)) grS ->
    AsmSecEq del x (SubFamEq del gam x grS eqX) (CompRel grH (ExtVarGr gam x eqX)) grT ->
    AsmMorEq del (AsmPair gam x) (ExtEq gam x eqG eqX) grH (ExtSubGr del gam x grS grT)
extUnique sg fam eqP eqQ = MkAsmMorEq (extUniqueStep sg fam eqP eqQ)

-- ---------------------------------------------------------------------------
-- Modest arrow types and PER families in the CwF
-- ---------------------------------------------------------------------------

-- | Constant arrow family @A => B@ over @Gamma@ for any assembly @A@ and modest set @B@.
modArrFam ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (k :: a)
        (s :: a)
        (eqv :: a -> a -> Type)
        (gam :: Type)
        (eqG :: gam -> gam -> Type)
        (x :: Type)
        (relX :: x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (relY :: y -> a -> Type).
    IsCombinatoryAlgebra a app k s eqv ->
    Assembly a eqv y eqY relY ->
    IsModest a y eqY relY ->
    AsmFam
        a
        eqv
        gam
        eqG
        (ModExp a app x relX y relY)
        (ConstFamEq gam (ModExp a app x relX y relY) (ModExpEq a app x relX y eqY relY))
        (ConstFamReal a gam (ModExp a app x relX y relY) (ModExpReal a app x relX y relY))
modArrFam ca asmY modY = constFam (modExpAssembly ca asmY modY)

-- | Lambda abstraction in the CwF of modest assemblies: @(Gamma × X -> Y) -> (Gamma |- X => Y)@.
modLamSec ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (gam :: Type)
        (eqG :: gam -> gam -> Type)
        (relG :: gam -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (relY :: y -> a -> Type)
        (grG :: AsmPair gam x -> y -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    Assembly a eqv gam eqG relG ->
    Assembly a eqv x eqX relX ->
    Assembly a eqv y eqY relY ->
    IsModest a y eqY relY ->
    AsmMor a app (AsmPair gam x) (ProdEq eqG eqX) (ProdReal a app k s gam relG x relX) y eqY relY grG ->
    AsmSec
        a
        app
        gam
        eqG
        relG
        (ModExp a app x relX y relY)
        (ConstFamEq gam (ModExp a app x relX y relY) (ModExpEq a app x relX y eqY relY))
        (ConstFamReal a gam (ModExp a app x relX y relY) (ModExpReal a app x relX y relY))
        (ModCurryGr a app gam x y relX relY grG)
modLamSec k s ca asmG asmX asmY modY morG =
    morToConstSec (curryModExpMor k s ca asmG asmX asmY modY morG)

-- | Application in the CwF of modest assemblies: @(Gamma |- X => Y) -> (Gamma |- X) -> (Gamma |- Y)@.
modAppSec ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (gam :: Type)
        (eqG :: gam -> gam -> Type)
        (relG :: gam -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (relY :: y -> a -> Type)
        (grF :: gam -> ModExp a app x relX y relY -> Type)
        (grU :: gam -> x -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    Assembly a eqv x eqX relX ->
    Assembly a eqv y eqY relY ->
    IsModest a y eqY relY ->
    AsmSec
        a
        app
        gam
        eqG
        relG
        (ModExp a app x relX y relY)
        (ConstFamEq gam (ModExp a app x relX y relY) (ModExpEq a app x relX y eqY relY))
        (ConstFamReal a gam (ModExp a app x relX y relY) (ModExpReal a app x relX y relY))
        grF ->
    AsmSec
        a
        app
        gam
        eqG
        relG
        x
        (ConstFamEq gam x eqX)
        (ConstFamReal a gam x relX)
        grU ->
    AsmSec
        a
        app
        gam
        eqG
        relG
        y
        (ConstFamEq gam y eqY)
        (ConstFamReal a gam y relY)
        (CompRel (PairGr gam (ModExp a app x relX y relY) x grF grU) (ModEvalGr a app x relX y relY))
modAppSec k s ca asmX asmY modY secF secU =
    let mExpAsm = modExpAssembly ca asmY modY
        paired = pairAsmMor k s ca mExpAsm asmX (constSecToMor secF) (constSecToMor secU)
        evMor = evalModExpMor k s ca asmX asmY
     in morToConstSec (compAsmMor k s ca asmY paired evMor)

-- | Lift any saturated PER (including impredicative 'Data.Realizability.Assembly.Modest.Dependent.IntersectPER') into a constant CwF type family.
perFam ::
    forall (a :: Type) (eqv :: a -> a -> Type) (gam :: Type) (eqG :: gam -> gam -> Type) (per :: a -> a -> Type).
    IsPER a eqv per ->
    AsmFam
        a
        eqv
        gam
        eqG
        (PERDom a per)
        (ConstFamEq gam (PERDom a per) (PERDomEq a per))
        (ConstFamReal a gam (PERDom a per) (PERDomReal a per))
perFam p = constFam (perDomAssembly p)

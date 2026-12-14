{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Wall -Werror -Werror=incomplete-patterns #-}

{- | From regular locally cartesian closed categories to first-order subobject
hyperdoctrines, and from elementary topoi @E = Set[P]@ to their subobject
triposes @Sub_E@ with the categorical equivalence @E[Sub_E] ~= E@:

  * General construction ('regularLCCCHyperdoctrine') mapping any
    'RegularLCCC' to a first-order 'Hyperdoctrine', deriving binary meets
    @p /\ q = exists_p(p*(q))@, Heyting implication @p => q = Pi_p(p*(q))@,
    Frobenius reciprocity, reindexing preservation of implication, and
    universal Beck-Chevalley directly from @exists_f -| f* -| Pi_f@ and
    existential Beck-Chevalley.
  * Concrete instantiation ('natLCCCHyperdoctrine') consuming 'natLCCC' from
    "Data.Category.Slice.Rel.Nat.LCCC.Dependent" via generic 'SliceAdj'
    transpose combinators ('sliceAdjFwd', 'sliceAdjBwd').
  * Subobject classification in @Set[P]@ ('TriSubObj', 'triSubPullbackMono',
    'triSubToChi', 'triChiToSub'), the subobject tripos @Sub_E@ classified by
    @true : 1 -> Omega@ ('toposSubTripos', 'toposSubTopos', 'toposSubLCCC'),
    and the full equivalence of categories @E[Sub_E] ~= E@ ('subEquivFObj',
    'subEquivFMor', 'subEquivGObj', 'subEquivGMor', 'subEquivUnit',
    'subEquivCounit').

See Note [From regular LCCCs to subobject hyperdoctrines and triposes] and
Note [Subobject tripos Sub_E and equivalence E[Sub_E] ~= E].
-}
module Data.Category.Tripos.FromLCCC.Dependent (
    -- * Slice adjunction transpose combinators
    sliceAdjFwd,
    sliceAdjBwd,

    -- * General regular LCCC to first-order subobject hyperdoctrine
    SliceObjOk (..),
    SliceUnpacked (..),
    SliceSubPb (..),
    SliceMeetR (..),
    SliceImpR (..),
    RegularLCCC (..),
    regularLCCCMeet,
    regularLCCCMeetSpec,
    regularLCCCImp,
    regularLCCCImpSpec,
    regularLCCCExComp,
    regularLCCCFrobenius,
    regularLCCCReidxMeet,
    regularLCCCReidxImp,
    regularLCCCBCForall,
    regularLCCCHyperdoctrine,

    -- * Concrete SliceLCCC instance: natLCCC -> natLCCCHyperdoctrine
    NatPbRel (..),
    NatHomOk (..),
    NatSHom (..),
    NatMax,
    natMaxSpec,
    natMaxLeftLE,
    natMaxRightLE,
    natMaxLub,
    minNatComm,
    natRegularLCCC,
    natLCCCHyperdoctrine,

    -- * Subobject classification in Set[P]
    TriSubObj (..),
    TriSubLe (..),
    SomeTriSubLe,
    triSubLeRefl,
    triSubLeTrans,
    triSubPullbackMono,
    triSubToChi,
    triChiToSub,
    triSubLeImpliesImg,

    -- * Subobject tripos Sub_E of an elementary topos E = Set[P]
    TrueGraphRel (..),
    trueGraphSetFun,
    SubClassEnt (..),
    subTruePullbackEquiv,
    subEntToBase,
    baseToSubEnt,
    toposSubTripos,
    toposSubPowerCarrier,
    toposSubTopos,
    toposSubLCCC,

    -- * Categorical equivalence E[Sub_E] ~= E
    TriCatIso (..),
    subEquivFObj,
    subEquivFMor,
    subEquivFId,
    subEquivFComp,
    subEquivFPreservesEq,
    subEquivFReflectsEq,
    subEquivGObj,
    subEquivGMor,
    subEquivGId,
    subEquivGComp,
    subEquivGPreservesEq,
    subEquivGReflectsEq,
    subEquivUnit,
    subEquivUnitNat,
    subEquivCounit,
    subEquivCounitNat,
) where

import Data.Category.Adjunction.Dependent (NatLECat (..))
import Data.Category.Dependent (PreorderMor (..))
import Data.Category.Limits.Dependent (leMinGlb)
import Data.Category.Slice.Rel.Adjunction.Dependent (SliceAdj (..))
import Data.Category.Slice.Rel.Composite.Dependent (CatComp (..), TriComp (..), sliceComp)
import Data.Category.Slice.Rel.Dependent (SHom (..), SObj (..))
import Data.Category.Slice.Rel.Functor.Dependent (SImage (..), SliceFunctor (..))
import Data.Category.Slice.Rel.Identity.Dependent (sliceId)
import Data.Category.Slice.Rel.LCCC.Dependent (SliceLCCC (..))
import Data.Category.Slice.Rel.Nat.Graph.Dependent (NatComp (..), NatIdRel (..), NatTri (..), PiRel (..), PullRel (..), SigmaRel (..))
import Data.Category.Slice.Rel.Nat.LCCC.Dependent (natLCCC)
import Data.Category.Slice.Rel.Nat.Pullback.Dependent (
    minLeftSpec,
    minNatSpec,
    minRightSpec,
    natCompSpec,
    natIdSpec,
    natLEProofSpec,
    natPbFstSpec,
    natPbSndSpec,
 )
import Data.Category.Tripos.Dependent
import Data.Category.Tripos.LCCC.Dependent (TriposLCCC, triposToLCCC)
import Data.Category.Tripos.Topos.Dependent
import Data.Kind (Type)
import Data.Nat.Dependent (LE (..), Nat (..), minNat (..))
import Data.Nat.Dependent.Properties (leTrans)
import Data.Nat.Order.Dependent (Dich (..), dich, leAntisym, leLtTrans, leRefl, ltIrrefl)
import Data.Type.Equality.Dependent (Inspect (..), (:~:) (Refl))
import Data.Void (absurd)

{- Note [From regular LCCCs to subobject hyperdoctrines and triposes]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
This module records the exact mathematical boundary between regular locally
cartesian closed categories (LCCCs), first-order hyperdoctrines, and triposes
(Jacobs 1999, sections 1.9 and 4.4; Pitts 2002 "Tripos Theory in Retrospect",
section 2.1; Johnstone "Sketches of an Elephant", A1.3-A1.5):

  1. Any regular LCCC with finite joins and bottom in each subobject fiber
     induces a first-order subobject 'Hyperdoctrine' @Sub : C^op -> HA@:
       * Reindexing @f*@ is pullback along @f@.
       * Existential quantification @exists_f@ is image factorization of
         @Sigma_f@ (equal to @Sigma_f@ in thin categories such as 'NatLECat').
       * Universal quantification @forall_f@ is directly @Pi_f@ restricted to
         monomorphisms, because right adjoints preserve monomorphisms.
       * Binary meet @s1 /\ s2@ is derived as @exists_{p1}(p1*(s2))@
         ('SliceMeetR').
       * Heyting implication @s1 => s2@ is derived directly from the LCCC
         right adjoint as @Pi_{p1}(p1*(s2))@ ('SliceImpR').
       * Frobenius reciprocity follows from existential Beck-Chevalley along
         the pullback of a subobject ('regularLCCCFrobenius').
       * Reindexing preservation of implication follows from Frobenius
         reciprocity ('regularLCCCReidxImp').
       * Universal Beck-Chevalley follows from symmetric existential
         Beck-Chevalley and the adjunctions @exists -| (-)* -| Pi@
         ('regularLCCCBCForall').

  2. A regular LCCC alone need not possess a subobject classifier @Omega@
     (generic predicate), so it gives a first-order 'Hyperdoctrine' rather
     than a 'Tripos'. For example, 'natLCCC' over 'NatLECat' yields
     'natLCCCHyperdoctrine' directly through 'regularLCCCHyperdoctrine'.

  3. Adding a subobject classifier @true : 1 -> Omega@ (an elementary topos
     @E@) upgrades the subobject logic to a 'Tripos' @Sub_E@ whose generic
     predicate classifies all subobjects via @true : 1 -> Omega@, and the
     tripos-to-topos construction recovers @E[Sub_E] ~= E@.
-}

{- Note [Subobject tripos Sub_E and equivalence E[Sub_E] ~= E]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
For any elementary topos @E = Set[P]@ ('TriposTopos') with subobject classifier
@Omega@ ('TriOmegaSpec') and truth morphism @true : 1 -> Omega@ ('triTrueMor',
relation @relTrue@):

  * Subobjects @m : S >-> X@ ('TriSubObj') pull back to monomorphisms along
    arbitrary morphisms ('triSubPullbackMono') and correspond to characteristic
    morphisms @chi_m : X -> Omega@ ('triSubToChi', 'triChiToSub',
    'triChiPullback', 'triChiUnique').
  * The subobject tripos @Sub_E@ ('toposSubTripos') takes @Omega@ (carrier
    @prop@) as its truth-value object and defines entailment 'SubClassEnt' on
    @I@-indexed predicates @phi, psi : I -> Omega@ by pulling back
    @true : 1 -> Omega@ along @<*, phi>@ and @<*, psi>@ ('TrueGraphRel').
  * Because @snd . <*, phi> = chi_phi@ and @relTrue = snd*(tr)@, pullback along
    @true@ recovers @phi@ up to bi-entailment ('subTruePullbackEquiv'). This
    lifts the entire 'Tripos' and 'HasPowerCarrier' structure to @Sub_E@
    ('toposSubTripos', 'toposSubPowerCarrier', 'toposSubTopos',
    'toposSubLCCC').
  * The tripos-to-topos category @E[Sub_E] = Set[Sub_E]@ is canonically
    equivalent to @E = Set[P]@ via explicit functors @F : E -> E[Sub_E]@ and
    @G : E[Sub_E] -> E@ with natural unit and counit isomorphisms
    ('subEquivUnit', 'subEquivCounit').
-}

-- ---------------------------------------------------------------------------
-- 1. Slice adjunction transpose combinators and RegularLCCC interface
-- ---------------------------------------------------------------------------

-- | Forward transpose of any 'SliceAdj' @L -| R@: @SHom (L s) t -> SHom s (R t)@.
sliceAdjFwd ::
    forall
        {obj :: Type}
        {hom :: obj -> obj -> Type}
        {x :: obj}
        {y :: obj}
        {triX :: forall (a :: obj) (b :: obj). hom a x -> hom b x -> hom a b -> Type}
        {triY :: forall (a :: obj) (b :: obj). hom a y -> hom b y -> hom a b -> Type}
        {cr :: forall (a :: obj) (b :: obj) (c :: obj). hom b c -> hom a b -> hom a c -> Type}
        {lR :: SObj hom y -> SObj hom x -> Type}
        {rR :: SObj hom x -> SObj hom y -> Type}
        {ls :: SObj hom x}
        {rt :: SObj hom y}.
    CatComp hom cr ->
    TriComp hom y triY cr ->
    SliceAdj hom x y triX triY lR rR ->
    foreach (s :: SObj hom y) ->
    foreach (lsRet :: SObj hom x) ->
    foreach (t :: SObj hom x) ->
    ls :~: lsRet ->
    lR s ls ->
    rR t rt ->
    SHom hom x triX ls t ->
    SHom hom y triY s rt
sliceAdjFwd cc tcY (MkSliceAdj _ (MkSliceFunctor rObj rHom) unit _) s lsRet t Refl lS rT h =
    case rObj lsRet of
        MkSImage rLs ->
            sliceComp cc tcY (rHom lsRet t rLs rT h) (unit s lS rLs)

-- | Backward transpose of any 'SliceAdj' @L -| R@: @SHom s (R t) -> SHom (L s) t@.
sliceAdjBwd ::
    forall
        {obj :: Type}
        {hom :: obj -> obj -> Type}
        {x :: obj}
        {y :: obj}
        {triX :: forall (a :: obj) (b :: obj). hom a x -> hom b x -> hom a b -> Type}
        {triY :: forall (a :: obj) (b :: obj). hom a y -> hom b y -> hom a b -> Type}
        {cr :: forall (a :: obj) (b :: obj) (c :: obj). hom b c -> hom a b -> hom a c -> Type}
        {lR :: SObj hom y -> SObj hom x -> Type}
        {rR :: SObj hom x -> SObj hom y -> Type}
        {ls :: SObj hom x}
        {rt :: SObj hom y}.
    CatComp hom cr ->
    TriComp hom x triX cr ->
    SliceAdj hom x y triX triY lR rR ->
    foreach (s :: SObj hom y) ->
    foreach (t :: SObj hom x) ->
    foreach (rtRet :: SObj hom y) ->
    rt :~: rtRet ->
    lR s ls ->
    rR t rt ->
    SHom hom y triY s rt ->
    SHom hom x triX ls t
sliceAdjBwd cc tcX (MkSliceAdj (MkSliceFunctor lObj lHom) _ _ counit) s t rtRet Refl lS rT k =
    case lObj rtRet of
        MkSImage lRt ->
            sliceComp cc tcX (counit t rT lRt) (lHom s rtRet lS lRt k)

-- | Retained domain and arrow witness for a slice object @MkSObj ea ep@.
type SliceObjOk :: forall {obj :: Type}. forall (hom :: obj -> obj -> Type) -> forall (x :: obj) -> SObj hom x -> Type
data SliceObjOk hom x s where
    MkSliceObjOk ::
        forall {obj :: Type} {hom :: obj -> obj -> Type} {x :: obj} {a :: obj} {p :: hom a x} {ea :: Inspect a} {ep :: Inspect p}.
        Inspect a ->
        Inspect p ->
        SliceObjOk hom x (MkSObj ea ep)

-- | Unpacked domain object and arrow witnesses of a slice object @s :: SObj hom x@.
type SliceUnpacked ::
    forall {obj :: Type}.
    (obj -> Type) ->
    forall (hom :: obj -> obj -> Type) ->
    (forall {a :: obj} {b :: obj}. hom a b -> Type) ->
    forall (x :: obj) ->
    SObj hom x ->
    Type
data SliceUnpacked okObj hom okHom x s where
    MkSliceUnpacked ::
        forall
            {obj :: Type}
            {okObj :: obj -> Type}
            {hom :: obj -> obj -> Type}
            {okHom :: forall {a :: obj} {b :: obj}. hom a b -> Type}
            {x :: obj}
            {a :: obj}
            {p :: hom a x}
            {ea :: Inspect a}
            {ep :: Inspect p}.
        okObj a ->
        okHom p ->
        SliceUnpacked okObj hom okHom x (MkSObj ea ep)

{- | Pullback square witness for pulling a subobject @a = (d, p)@ over @y@
back along @f : x -> y@ to @p1 = (q, m1)@ over @x@, together with the
commuting composite arrows @p . p2@ and @f . m1@ and their reindexing agreement.
-}
type SliceSubPb ::
    forall {obj :: Type}.
    (obj -> Type) ->
    forall (hom :: obj -> obj -> Type) ->
    (forall {a :: obj} {b :: obj}. hom a b -> Type) ->
    (forall {a :: obj} {b :: obj} {c :: obj}. hom b c -> hom a b -> hom a c -> Type) ->
    (forall {a :: obj} {b :: obj} {c :: obj} {p :: obj}. hom a c -> hom b c -> hom p a -> hom p b -> Type) ->
    (forall (x :: obj) -> SObj hom x -> Type) ->
    (forall (x :: obj) -> SObj hom x -> SObj hom x -> Type) ->
    (forall {x :: obj} {y :: obj}. hom x y -> SObj hom y -> SObj hom x -> Type) ->
    forall {x :: obj} {y :: obj} {d :: obj} {q :: obj}.
    hom x y ->
    hom d y ->
    hom q x ->
    hom q d ->
    hom q y ->
    hom q y ->
    Type
data SliceSubPb okObj hom okHom compR pbR okSub ent pullR f p m1 p2 h1 h2 where
    MkSliceSubPb ::
        forall
            {obj :: Type}
            {okObj :: obj -> Type}
            {hom :: obj -> obj -> Type}
            {okHom :: forall {a :: obj} {b :: obj}. hom a b -> Type}
            {compR :: forall {a :: obj} {b :: obj} {c :: obj}. hom b c -> hom a b -> hom a c -> Type}
            {pbR :: forall {a :: obj} {b :: obj} {c :: obj} {p :: obj}. hom a c -> hom b c -> hom p a -> hom p b -> Type}
            {okSub :: forall (x :: obj) -> SObj hom x -> Type}
            {ent :: forall (x :: obj) -> SObj hom x -> SObj hom x -> Type}
            {pullR :: forall {x :: obj} {y :: obj}. hom x y -> SObj hom y -> SObj hom x -> Type}
            {x :: obj}
            {y :: obj}
            {d :: obj}
            {q :: obj}
            {f :: hom x y}
            {p :: hom d y}
            {m1 :: hom q x}
            {p2 :: hom q d}
            {h1 :: hom q y}
            {h2 :: hom q y}.
        okObj q ->
        okHom p2 ->
        okHom h1 ->
        okHom h2 ->
        pbR f p m1 p2 ->
        compR p p2 h1 ->
        compR f m1 h2 ->
        ( forall {phi :: SObj hom y} {u1 :: SObj hom q} {u2 :: SObj hom q}.
          okSub y phi ->
          pullR h1 phi u1 ->
          pullR h2 phi u2 ->
          PreEquiv (ent q) u1 u2
        ) ->
        SliceSubPb okObj hom okHom compR pbR okSub ent pullR f p m1 p2 h1 h2

-- | Derived binary meet relation on subobjects (strictly positive, zero existentials).
type SliceMeetR ::
    forall {obj :: Type}.
    forall (hom :: obj -> obj -> Type) ->
    (forall (x :: obj) -> SObj hom x -> Type) ->
    (forall (x :: obj) -> SObj hom x -> SObj hom x -> Type) ->
    forall (x :: obj) ->
    SObj hom x ->
    SObj hom x ->
    SObj hom x ->
    Type
data SliceMeetR hom okSub ent x s1 s2 m where
    MkSliceMeetR ::
        forall
            {obj :: Type}
            {hom :: obj -> obj -> Type}
            {okSub :: forall (x :: obj) -> SObj hom x -> Type}
            {ent :: forall (x :: obj) -> SObj hom x -> SObj hom x -> Type}
            {x :: obj}
            {s1 :: SObj hom x}
            {s2 :: SObj hom x}
            {m :: SObj hom x}.
        okSub x m ->
        IsMeet (okSub x) (ent x) s1 s2 m ->
        SliceMeetR hom okSub ent x s1 s2 m

-- | Derived Heyting implication relation on subobjects (strictly positive, zero existentials).
type SliceImpR ::
    forall {obj :: Type}.
    forall (hom :: obj -> obj -> Type) ->
    (forall (x :: obj) -> SObj hom x -> Type) ->
    (forall (x :: obj) -> SObj hom x -> SObj hom x -> Type) ->
    forall (x :: obj) ->
    SObj hom x ->
    SObj hom x ->
    SObj hom x ->
    Type
data SliceImpR hom okSub ent x s1 s2 h where
    MkSliceImpR ::
        forall
            {obj :: Type}
            {hom :: obj -> obj -> Type}
            {okSub :: forall (x :: obj) -> SObj hom x -> Type}
            {ent :: forall (x :: obj) -> SObj hom x -> SObj hom x -> Type}
            {x :: obj}
            {s1 :: SObj hom x}
            {s2 :: SObj hom x}
            {h :: SObj hom x}.
        IsImp (okSub x) (ent x) (SliceMeetR hom okSub ent x) s1 s2 h ->
        SliceImpR hom okSub ent x s1 s2 h

{- | A regular locally cartesian closed category with finite subobject joins
and bottom. Binary meets, Heyting implication, Frobenius reciprocity,
reindexing preservation of implication, and universal Beck-Chevalley are not
assumed here; 'regularLCCCHyperdoctrine' derives all of them.

See Note [From regular LCCCs to subobject hyperdoctrines and triposes].
-}
type RegularLCCC ::
    forall {obj :: Type}.
    (obj -> Type) ->
    forall (hom :: obj -> obj -> Type) ->
    (forall {a :: obj} {b :: obj}. hom a b -> Type) ->
    (forall {a :: obj} {b :: obj} {c :: obj}. hom b c -> hom a b -> hom a c -> Type) ->
    (forall {a :: obj}. hom a a -> Type) ->
    (forall {a :: obj} {b :: obj} {c :: obj} {p :: obj}. hom a c -> hom b c -> hom p a -> hom p b -> Type) ->
    (forall (x :: obj) -> SObj hom x -> Type) ->
    (forall (x :: obj) -> SObj hom x -> SObj hom x -> Type) ->
    (forall {x :: obj} {y :: obj}. hom x y -> SObj hom y -> SObj hom x -> Type) ->
    (forall {x :: obj} {y :: obj}. hom x y -> SObj hom x -> SObj hom y -> Type) ->
    (forall {x :: obj} {y :: obj}. hom x y -> SObj hom x -> SObj hom y -> Type) ->
    Type
data RegularLCCC okObj hom okHom compR idR pbR okSub ent pullR exR piR where
    MkRegularLCCC ::
        forall
            {obj :: Type}
            (okObj :: obj -> Type)
            (hom :: obj -> obj -> Type)
            (okHom :: forall {a :: obj} {b :: obj}. hom a b -> Type)
            (compR :: forall {a :: obj} {b :: obj} {c :: obj}. hom b c -> hom a b -> hom a c -> Type)
            (idR :: forall {a :: obj}. hom a a -> Type)
            (pbR :: forall {a :: obj} {b :: obj} {c :: obj} {p :: obj}. hom a c -> hom b c -> hom p a -> hom p b -> Type)
            (okSub :: forall (x :: obj) -> SObj hom x -> Type)
            (ent :: forall (x :: obj) -> SObj hom x -> SObj hom x -> Type)
            (pullR :: forall {x :: obj} {y :: obj}. hom x y -> SObj hom y -> SObj hom x -> Type)
            (exR :: forall {x :: obj} {y :: obj}. hom x y -> SObj hom x -> SObj hom y -> Type)
            (piR :: forall {x :: obj} {y :: obj}. hom x y -> SObj hom x -> SObj hom y -> Type).
        { rlSubUnpack :: forall {x :: obj} {s :: SObj hom x}. okSub x s -> SliceUnpacked okObj hom okHom x s
        , rlRefl :: forall {x :: obj} {s :: SObj hom x}. okObj x -> okSub x s -> ent x s s
        , rlTrans :: forall {x :: obj} {s :: SObj hom x} {t :: SObj hom x} {u :: SObj hom x}. okObj x -> ent x s t -> ent x t u -> ent x s u
        , rlTop :: forall {x :: obj}. okObj x -> SomeTop (okSub x) (ent x)
        , rlBot :: forall {x :: obj}. okObj x -> SomeBot (okSub x) (ent x)
        , rlJoin :: forall {x :: obj} {s1 :: SObj hom x} {s2 :: SObj hom x}. okObj x -> okSub x s1 -> okSub x s2 -> SomeJoin (okSub x) (ent x) s1 s2
        , rlPullTot ::
            forall {x :: obj} {y :: obj} {f :: hom x y} {phi :: SObj hom y}.
            okObj x ->
            okObj y ->
            okHom f ->
            okSub y phi ->
            SomeCatPred (okSub x) (pullR f) phi
        , rlPullOk ::
            forall {x :: obj} {y :: obj} {f :: hom x y} {phi :: SObj hom y} {psi :: SObj hom x}.
            okObj x ->
            okObj y ->
            okHom f ->
            okSub y phi ->
            pullR f phi psi ->
            okSub x psi
        , rlPullMono ::
            forall {x :: obj} {y :: obj} {f :: hom x y} {phi1 :: SObj hom y} {phi2 :: SObj hom y} {psi1 :: SObj hom x} {psi2 :: SObj hom x}.
            okObj x ->
            okObj y ->
            okHom f ->
            okSub y phi1 ->
            okSub y phi2 ->
            pullR f phi1 psi1 ->
            pullR f phi2 psi2 ->
            ent y phi1 phi2 ->
            ent x psi1 psi2
        , rlPullId ::
            forall {x :: obj} {idX :: hom x x} {phi :: SObj hom x} {psi :: SObj hom x}.
            okObj x ->
            okHom idX ->
            okSub x phi ->
            idR idX ->
            pullR idX phi psi ->
            PreEquiv (ent x) psi phi
        , rlPullComp ::
            forall {x :: obj} {y :: obj} {z :: obj} {f :: hom x y} {g :: hom y z} {gf :: hom x z} {phi :: SObj hom z} {phiY :: SObj hom y} {psi1 :: SObj hom x} {psi2 :: SObj hom x}.
            okObj x ->
            okObj y ->
            okObj z ->
            okHom f ->
            okHom g ->
            okHom gf ->
            okSub z phi ->
            compR g f gf ->
            pullR g phi phiY ->
            pullR f phiY psi1 ->
            pullR gf phi psi2 ->
            PreEquiv (ent x) psi2 psi1
        , rlExTot ::
            forall {x :: obj} {y :: obj} {f :: hom x y} {phi :: SObj hom x}.
            okObj x ->
            okObj y ->
            okHom f ->
            okSub x phi ->
            SomeCatPred (okSub y) (exR f) phi
        , rlExOk ::
            forall {x :: obj} {y :: obj} {f :: hom x y} {phi :: SObj hom x} {exPhi :: SObj hom y}.
            okObj x ->
            okObj y ->
            okHom f ->
            okSub x phi ->
            exR f phi exPhi ->
            okSub y exPhi
        , rlExAdjFwd ::
            forall {x :: obj} {y :: obj} {f :: hom x y} {phi :: SObj hom x} {exPhi :: SObj hom y} {psi :: SObj hom y} {fPsi :: SObj hom x}.
            okObj x ->
            okObj y ->
            okHom f ->
            okSub x phi ->
            okSub y psi ->
            exR f phi exPhi ->
            pullR f psi fPsi ->
            ent y exPhi psi ->
            ent x phi fPsi
        , rlExAdjBwd ::
            forall {x :: obj} {y :: obj} {f :: hom x y} {phi :: SObj hom x} {exPhi :: SObj hom y} {psi :: SObj hom y} {fPsi :: SObj hom x}.
            okObj x ->
            okObj y ->
            okHom f ->
            okSub x phi ->
            okSub y psi ->
            exR f phi exPhi ->
            pullR f psi fPsi ->
            ent x phi fPsi ->
            ent y exPhi psi
        , rlPiTot ::
            forall {x :: obj} {y :: obj} {f :: hom x y} {phi :: SObj hom x}.
            okObj x ->
            okObj y ->
            okHom f ->
            okSub x phi ->
            SomeCatPred (okSub y) (piR f) phi
        , rlPiOk ::
            forall {x :: obj} {y :: obj} {f :: hom x y} {phi :: SObj hom x} {allPhi :: SObj hom y}.
            okObj x ->
            okObj y ->
            okHom f ->
            okSub x phi ->
            piR f phi allPhi ->
            okSub y allPhi
        , rlPiAdjFwd ::
            forall {x :: obj} {y :: obj} {f :: hom x y} {phi :: SObj hom x} {allPhi :: SObj hom y} {psi :: SObj hom y} {fPsi :: SObj hom x}.
            okObj x ->
            okObj y ->
            okHom f ->
            okSub x phi ->
            okSub y psi ->
            piR f phi allPhi ->
            pullR f psi fPsi ->
            ent y psi allPhi ->
            ent x fPsi phi
        , rlPiAdjBwd ::
            forall {x :: obj} {y :: obj} {f :: hom x y} {phi :: SObj hom x} {allPhi :: SObj hom y} {psi :: SObj hom y} {fPsi :: SObj hom x}.
            okObj x ->
            okObj y ->
            okHom f ->
            okSub x phi ->
            okSub y psi ->
            piR f phi allPhi ->
            pullR f psi fPsi ->
            ent x fPsi phi ->
            ent y psi allPhi
        , rlExTopLe ::
            forall {x :: obj} {a :: obj} {p :: hom a x} {ea :: Inspect a} {ep :: Inspect p} {t :: SObj hom a} {e :: SObj hom x}.
            okObj x ->
            okSub x (MkSObj ea ep) ->
            okSub a t ->
            IsTop (okSub a) (ent a) t ->
            exR p t e ->
            ent x e (MkSObj ea ep)
        , rlMonoFactor ::
            forall {x :: obj} {a :: obj} {p :: hom a x} {ea :: Inspect a} {ep :: Inspect p} {z :: SObj hom x} {u :: SObj hom a} {e :: SObj hom x}.
            okObj x ->
            okSub x (MkSObj ea ep) ->
            okSub x z ->
            ent x z (MkSObj ea ep) ->
            pullR p z u ->
            exR p u e ->
            ent x z e
        , rlSubPullback ::
            forall {x :: obj} {y :: obj} {d :: obj} {q :: obj} {f :: hom x y} {p :: hom d y} {ea :: Inspect d} {ep :: Inspect p} {m1 :: hom q x} {eq :: Inspect q} {em1 :: Inspect m1} {ans :: Type}.
            okObj x ->
            okObj y ->
            okHom f ->
            okSub y (MkSObj ea ep) ->
            okSub x (MkSObj eq em1) ->
            pullR f (MkSObj ea ep) (MkSObj eq em1) ->
            ( forall (p2 :: hom q d) (h1 :: hom q y) (h2 :: hom q y).
              SliceSubPb okObj hom okHom compR pbR okSub ent pullR f p m1 p2 h1 h2 ->
              ans
            ) ->
            ans
        , rlPbSym ::
            forall {a :: obj} {b :: obj} {c :: obj} {p :: obj} {f :: hom a c} {g :: hom b c} {p1 :: hom p a} {p2 :: hom p b}.
            okObj a ->
            okObj b ->
            okObj c ->
            okObj p ->
            pbR f g p1 p2 ->
            pbR g f p2 p1
        , rlBCExists ::
            forall {a :: obj} {b :: obj} {c :: obj} {p :: obj} {f :: hom a c} {g :: hom b c} {p1 :: hom p a} {p2 :: hom p b} {phi :: SObj hom a} {p1Phi :: SObj hom p} {exLhs :: SObj hom b} {exF :: SObj hom c} {gExF :: SObj hom b}.
            okObj a ->
            okObj b ->
            okObj c ->
            okObj p ->
            okHom f ->
            okHom g ->
            okHom p1 ->
            okHom p2 ->
            okSub a phi ->
            pbR f g p1 p2 ->
            pullR p1 phi p1Phi ->
            exR p2 p1Phi exLhs ->
            exR f phi exF ->
            pullR g exF gExF ->
            PreEquiv (ent b) exLhs gExF
        } ->
        RegularLCCC okObj hom okHom compR idR pbR okSub ent pullR exR piR

-- ---------------------------------------------------------------------------
-- 2. Deriving a first-order Hyperdoctrine from any RegularLCCC
-- ---------------------------------------------------------------------------

-- | Monotonicity of @exists_f@ derived from @exists_f -| f*@.
rlExMono ::
    forall
        {obj :: Type}
        {okObj :: obj -> Type}
        {hom :: obj -> obj -> Type}
        {okHom :: forall {a :: obj} {b :: obj}. hom a b -> Type}
        {compR :: forall {a :: obj} {b :: obj} {c :: obj}. hom b c -> hom a b -> hom a c -> Type}
        {idR :: forall {a :: obj}. hom a a -> Type}
        {pbR :: forall {a :: obj} {b :: obj} {c :: obj} {p :: obj}. hom a c -> hom b c -> hom p a -> hom p b -> Type}
        {okSub :: forall (x :: obj) -> SObj hom x -> Type}
        {ent :: forall (x :: obj) -> SObj hom x -> SObj hom x -> Type}
        {pullR :: forall {x :: obj} {y :: obj}. hom x y -> SObj hom y -> SObj hom x -> Type}
        {exR :: forall {x :: obj} {y :: obj}. hom x y -> SObj hom x -> SObj hom y -> Type}
        {piR :: forall {x :: obj} {y :: obj}. hom x y -> SObj hom x -> SObj hom y -> Type}
        {x :: obj}
        {y :: obj}
        {f :: hom x y}
        {a :: SObj hom x}
        {b :: SObj hom x}
        {ea :: SObj hom y}
        {eb :: SObj hom y}.
    RegularLCCC okObj hom okHom compR idR pbR okSub ent pullR exR piR ->
    okObj x ->
    okObj y ->
    okHom f ->
    okSub x a ->
    okSub x b ->
    okSub y eb ->
    exR f a ea ->
    exR f b eb ->
    ent x a b ->
    ent y ea eb
rlExMono rl ox oy of' oa ob oeb rA rB ab =
    case rlPullTot rl ox oy of' oeb of
        MkSomeCatPred _ rPb ->
            let unitB = rlExAdjFwd rl ox oy of' ob oeb rB rPb (rlRefl rl oy oeb)
             in rlExAdjBwd rl ox oy of' oa oeb rA rPb (rlTrans rl ox ab unitB)

-- | Universal property of derived binary meets @s1 /\ s2 = exists_{p1}(p1*(s2))@.
regularLCCCMeetSpec ::
    forall
        {obj :: Type}
        {hom :: obj -> obj -> Type}
        {okSub :: forall (x :: obj) -> SObj hom x -> Type}
        {ent :: forall (x :: obj) -> SObj hom x -> SObj hom x -> Type}
        {x :: obj}
        {s1 :: SObj hom x}
        {s2 :: SObj hom x}
        {m :: SObj hom x}.
    SliceMeetR hom okSub ent x s1 s2 m ->
    IsMeet (okSub x) (ent x) s1 s2 m
regularLCCCMeetSpec (MkSliceMeetR _ isM) = isM

-- | Constructive universal property witness for @exists_{p1}(p1*(s2))@.
regularLCCCMeetFromEx ::
    forall
        {obj :: Type}
        {okObj :: obj -> Type}
        {hom :: obj -> obj -> Type}
        {okHom :: forall {a :: obj} {b :: obj}. hom a b -> Type}
        {compR :: forall {a :: obj} {b :: obj} {c :: obj}. hom b c -> hom a b -> hom a c -> Type}
        {idR :: forall {a :: obj}. hom a a -> Type}
        {pbR :: forall {a :: obj} {b :: obj} {c :: obj} {p :: obj}. hom a c -> hom b c -> hom p a -> hom p b -> Type}
        {okSub :: forall (x :: obj) -> SObj hom x -> Type}
        {ent :: forall (x :: obj) -> SObj hom x -> SObj hom x -> Type}
        {pullR :: forall {x :: obj} {y :: obj}. hom x y -> SObj hom y -> SObj hom x -> Type}
        {exR :: forall {x :: obj} {y :: obj}. hom x y -> SObj hom x -> SObj hom y -> Type}
        {piR :: forall {x :: obj} {y :: obj}. hom x y -> SObj hom x -> SObj hom y -> Type}
        {x :: obj}
        {a :: obj}
        {p :: hom a x}
        {ea :: Inspect a}
        {ep :: Inspect p}
        {s2 :: SObj hom x}
        {u :: SObj hom a}
        {m :: SObj hom x}.
    RegularLCCC okObj hom okHom compR idR pbR okSub ent pullR exR piR ->
    okObj x ->
    okObj a ->
    okHom p ->
    okSub x (MkSObj ea ep) ->
    okSub x s2 ->
    okSub a u ->
    okSub x m ->
    pullR p s2 u ->
    exR p u m ->
    IsMeet (okSub x) (ent x) (MkSObj ea ep) s2 m
regularLCCCMeetFromEx rl ox oa op os1 os2 ou om rPull rEx =
    MkIsMeet
        { meetProjL =
            case rlTop rl oa of
                MkSomeTop ot isTopA ->
                    case rlExTot rl oa ox op ot of
                        MkSomeCatPred oet rExTop ->
                            let uToTop = case isTopA of MkIsTop fTop -> fTop ou
                             in rlTrans rl ox (rlExMono rl oa ox op ou ot oet rEx rExTop uToTop) (rlExTopLe rl ox os1 ot isTopA rExTop)
        , meetProjR = rlExAdjBwd rl oa ox op ou os2 rEx rPull (rlRefl rl oa ou)
        , meetUniv = \oz zToS1 zToS2 ->
            case rlPullTot rl oa ox op oz of
                MkSomeCatPred ouz rPullZ ->
                    case rlExTot rl oa ox op ouz of
                        MkSomeCatPred _ rExZ ->
                            let zToExZ = rlMonoFactor rl ox os1 oz zToS1 rPullZ rExZ
                                uzToU = rlPullMono rl oa ox op oz os2 rPullZ rPull zToS2
                                exZToM = rlExMono rl oa ox op ouz ou om rExZ rEx uzToU
                             in rlTrans rl ox zToExZ exZToM
        }

-- | Existence of derived binary meets @s1 /\ s2 = exists_{p1}(p1*(s2))@.
regularLCCCMeet ::
    forall
        {obj :: Type}
        {okObj :: obj -> Type}
        {hom :: obj -> obj -> Type}
        {okHom :: forall {a :: obj} {b :: obj}. hom a b -> Type}
        {compR :: forall {a :: obj} {b :: obj} {c :: obj}. hom b c -> hom a b -> hom a c -> Type}
        {idR :: forall {a :: obj}. hom a a -> Type}
        {pbR :: forall {a :: obj} {b :: obj} {c :: obj} {p :: obj}. hom a c -> hom b c -> hom p a -> hom p b -> Type}
        {okSub :: forall (x :: obj) -> SObj hom x -> Type}
        {ent :: forall (x :: obj) -> SObj hom x -> SObj hom x -> Type}
        {pullR :: forall {x :: obj} {y :: obj}. hom x y -> SObj hom y -> SObj hom x -> Type}
        {exR :: forall {x :: obj} {y :: obj}. hom x y -> SObj hom x -> SObj hom y -> Type}
        {piR :: forall {x :: obj} {y :: obj}. hom x y -> SObj hom x -> SObj hom y -> Type}
        {x :: obj}
        (s1 :: SObj hom x)
        (s2 :: SObj hom x).
    RegularLCCC okObj hom okHom compR idR pbR okSub ent pullR exR piR ->
    okObj x ->
    okSub x s1 ->
    okSub x s2 ->
    SomeMeet (okSub x) (ent x) (SliceMeetR hom okSub ent x) s1 s2
regularLCCCMeet rl ox os1 os2 =
    case rlSubUnpack rl os1 of
        MkSliceUnpacked oa op ->
            case rlPullTot rl oa ox op os2 of
                MkSomeCatPred ou rPull ->
                    case rlExTot rl oa ox op ou of
                        MkSomeCatPred om rEx ->
                            let isM = regularLCCCMeetFromEx rl ox oa op os1 os2 ou om rPull rEx
                             in MkSomeMeet om (MkSliceMeetR om isM) isM

-- | Universal property of derived Heyting implication @s1 => s2 = Pi_{p1}(p1*(s2))@.
regularLCCCImpSpec ::
    forall
        {obj :: Type}
        {hom :: obj -> obj -> Type}
        {okSub :: forall (x :: obj) -> SObj hom x -> Type}
        {ent :: forall (x :: obj) -> SObj hom x -> SObj hom x -> Type}
        {x :: obj}
        {s1 :: SObj hom x}
        {s2 :: SObj hom x}
        {h :: SObj hom x}.
    SliceImpR hom okSub ent x s1 s2 h ->
    IsImp (okSub x) (ent x) (SliceMeetR hom okSub ent x) s1 s2 h
regularLCCCImpSpec (MkSliceImpR isH) = isH

-- | Existence of derived Heyting implication @s1 => s2 = Pi_{p1}(p1*(s2))@.
regularLCCCImp ::
    forall
        {obj :: Type}
        {okObj :: obj -> Type}
        {hom :: obj -> obj -> Type}
        {okHom :: forall {a :: obj} {b :: obj}. hom a b -> Type}
        {compR :: forall {a :: obj} {b :: obj} {c :: obj}. hom b c -> hom a b -> hom a c -> Type}
        {idR :: forall {a :: obj}. hom a a -> Type}
        {pbR :: forall {a :: obj} {b :: obj} {c :: obj} {p :: obj}. hom a c -> hom b c -> hom p a -> hom p b -> Type}
        {okSub :: forall (x :: obj) -> SObj hom x -> Type}
        {ent :: forall (x :: obj) -> SObj hom x -> SObj hom x -> Type}
        {pullR :: forall {x :: obj} {y :: obj}. hom x y -> SObj hom y -> SObj hom x -> Type}
        {exR :: forall {x :: obj} {y :: obj}. hom x y -> SObj hom x -> SObj hom y -> Type}
        {piR :: forall {x :: obj} {y :: obj}. hom x y -> SObj hom x -> SObj hom y -> Type}
        {x :: obj}
        (s1 :: SObj hom x)
        (s2 :: SObj hom x).
    RegularLCCC okObj hom okHom compR idR pbR okSub ent pullR exR piR ->
    okObj x ->
    okSub x s1 ->
    okSub x s2 ->
    SomeImp (okSub x) (SliceImpR hom okSub ent x) s1 s2
regularLCCCImp rl ox os1 os2 =
    case rlSubUnpack rl os1 of
        MkSliceUnpacked oa op ->
            case rlPullTot rl oa ox op os2 of
                MkSomeCatPred ou rPull ->
                    case rlPiTot rl oa ox op ou of
                        MkSomeCatPred oh rPi ->
                            let isH =
                                    MkIsImp
                                        { impElim = \oz zToH zToS1 ->
                                            case rlPullTot rl oa ox op oz of
                                                MkSomeCatPred ouz rPullZ ->
                                                    case rlExTot rl oa ox op ouz of
                                                        MkSomeCatPred _ rExZ ->
                                                            let zToExZ = rlMonoFactor rl ox os1 oz zToS1 rPullZ rExZ
                                                                uzToU = rlPiAdjFwd rl oa ox op ou oz rPi rPullZ zToH
                                                                exZToS2 = rlExAdjBwd rl oa ox op ouz os2 rExZ rPull uzToU
                                                             in rlTrans rl ox zToExZ exZToS2
                                        , impIntro = \oz _ mrM mToS2 ->
                                            let isMeetM = regularLCCCMeetSpec mrM
                                             in case rlPullTot rl oa ox op oz of
                                                    MkSomeCatPred ouz rPullZ ->
                                                        case rlExTot rl oa ox op ouz of
                                                            MkSomeCatPred oexZ rExZ ->
                                                                let isMeetSym = regularLCCCMeetFromEx rl ox oa op os1 oz ouz oexZ rPullZ rExZ
                                                                    exZToM = meetUniv isMeetM oexZ (meetProjR isMeetSym) (meetProjL isMeetSym)
                                                                    exZToS2 = rlTrans rl ox exZToM mToS2
                                                                    uzToU = rlExAdjFwd rl oa ox op ouz os2 rExZ rPull exZToS2
                                                                 in rlPiAdjBwd rl oa ox op ou oz rPi rPullZ uzToU
                                        }
                             in MkSomeImp oh (MkSliceImpR isH)

-- | Composition of existentials: @exists_g (exists_f a) <=> exists_{g . f} a@.
regularLCCCExComp ::
    forall
        {obj :: Type}
        {okObj :: obj -> Type}
        {hom :: obj -> obj -> Type}
        {okHom :: forall {a :: obj} {b :: obj}. hom a b -> Type}
        {compR :: forall {a :: obj} {b :: obj} {c :: obj}. hom b c -> hom a b -> hom a c -> Type}
        {idR :: forall {a :: obj}. hom a a -> Type}
        {pbR :: forall {a :: obj} {b :: obj} {c :: obj} {p :: obj}. hom a c -> hom b c -> hom p a -> hom p b -> Type}
        {okSub :: forall (x :: obj) -> SObj hom x -> Type}
        {ent :: forall (x :: obj) -> SObj hom x -> SObj hom x -> Type}
        {pullR :: forall {x :: obj} {y :: obj}. hom x y -> SObj hom y -> SObj hom x -> Type}
        {exR :: forall {x :: obj} {y :: obj}. hom x y -> SObj hom x -> SObj hom y -> Type}
        {piR :: forall {x :: obj} {y :: obj}. hom x y -> SObj hom x -> SObj hom y -> Type}
        {x :: obj}
        {y :: obj}
        {z :: obj}
        {f :: hom x y}
        {g :: hom y z}
        {gf :: hom x z}
        {phi :: SObj hom x}
        {exF :: SObj hom y}
        {exGF1 :: SObj hom z}
        {exGF2 :: SObj hom z}.
    RegularLCCC okObj hom okHom compR idR pbR okSub ent pullR exR piR ->
    okObj x ->
    okObj y ->
    okObj z ->
    okHom f ->
    okHom g ->
    okHom gf ->
    okSub x phi ->
    compR g f gf ->
    exR f phi exF ->
    exR g exF exGF1 ->
    exR gf phi exGF2 ->
    PreEquiv (ent z) exGF1 exGF2
regularLCCCExComp rl ox oy oz of' og ogf oPhi cGF rExF rExG rExGF =
    let oExF = rlExOk rl ox oy of' oPhi rExF
        oExGF1 = rlExOk rl oy oz og oExF rExG
        oExGF2 = rlExOk rl ox oz ogf oPhi rExGF
     in case (rlPullTot rl oy oz og oExGF2, rlPullTot rl ox oz ogf oExGF2, rlPullTot rl oy oz og oExGF1, rlPullTot rl ox oz ogf oExGF1) of
            (MkSomeCatPred oG2 rG2, MkSomeCatPred _ rGF2, MkSomeCatPred oG1 rG1, MkSomeCatPred _ rGF1) ->
                case (rlPullTot rl ox oy of' oG2, rlPullTot rl ox oy of' oG1) of
                    (MkSomeCatPred _ rFG2, MkSomeCatPred _ rFG1) ->
                        let fwd =
                                let aToGF2 = rlExAdjFwd rl ox oz ogf oPhi oExGF2 rExGF rGF2 (rlRefl rl oz oExGF2)
                                    aToFG2 = rlTrans rl ox aToGF2 (preFwd (rlPullComp rl ox oy oz of' og ogf oExGF2 cGF rG2 rFG2 rGF2))
                                    exFToG2 = rlExAdjBwd rl ox oy of' oPhi oG2 rExF rFG2 aToFG2
                                 in rlExAdjBwd rl oy oz og oExF oExGF2 rExG rG2 exFToG2
                            bwd =
                                let exFToG1 = rlExAdjFwd rl oy oz og oExF oExGF1 rExG rG1 (rlRefl rl oz oExGF1)
                                    aToFG1 = rlExAdjFwd rl ox oy of' oPhi oG1 rExF rFG1 exFToG1
                                    aToGF1 = rlTrans rl ox aToFG1 (preBwd (rlPullComp rl ox oy oz of' og ogf oExGF1 cGF rG1 rFG1 rGF1))
                                 in rlExAdjBwd rl ox oz ogf oPhi oExGF1 rExGF rGF1 aToGF1
                         in MkPreEquiv fwd bwd

-- | Frobenius reciprocity @exists_f(f*(a) /\ b) <=> a /\ exists_f(b)@ derived from existential Beck-Chevalley.
regularLCCCFrobenius ::
    forall
        {obj :: Type}
        {okObj :: obj -> Type}
        {hom :: obj -> obj -> Type}
        {okHom :: forall {a :: obj} {b :: obj}. hom a b -> Type}
        {compR :: forall {a :: obj} {b :: obj} {c :: obj}. hom b c -> hom a b -> hom a c -> Type}
        {idR :: forall {a :: obj}. hom a a -> Type}
        {pbR :: forall {a :: obj} {b :: obj} {c :: obj} {p :: obj}. hom a c -> hom b c -> hom p a -> hom p b -> Type}
        {okSub :: forall (x :: obj) -> SObj hom x -> Type}
        {ent :: forall (x :: obj) -> SObj hom x -> SObj hom x -> Type}
        {pullR :: forall {x :: obj} {y :: obj}. hom x y -> SObj hom y -> SObj hom x -> Type}
        {exR :: forall {x :: obj} {y :: obj}. hom x y -> SObj hom x -> SObj hom y -> Type}
        {piR :: forall {x :: obj} {y :: obj}. hom x y -> SObj hom x -> SObj hom y -> Type}
        {x :: obj}
        {y :: obj}
        {f :: hom x y}
        {a :: SObj hom y}
        {b :: SObj hom x}
        {fa :: SObj hom x}
        {mL :: SObj hom x}
        {exL :: SObj hom y}
        {exB :: SObj hom y}
        {mR :: SObj hom y}.
    RegularLCCC okObj hom okHom compR idR pbR okSub ent pullR exR piR ->
    okObj x ->
    okObj y ->
    okHom f ->
    okSub y a ->
    okSub x b ->
    pullR f a fa ->
    SliceMeetR hom okSub ent x fa b mL ->
    exR f mL exL ->
    exR f b exB ->
    SliceMeetR hom okSub ent y a exB mR ->
    PreEquiv (ent y) exL mR
regularLCCCFrobenius rl ox oy of' oa ob rFA (MkSliceMeetR omL isMeetL) rExL rExB (MkSliceMeetR omR isMeetR) =
    let ofa = rlPullOk rl ox oy of' oa rFA
        oExL = rlExOk rl ox oy of' omL rExL
        oExB = rlExOk rl ox oy of' ob rExB
        fwd =
            let exLToA = rlExAdjBwd rl ox oy of' omL oa rExL rFA (meetProjL isMeetL)
                exLToExB = rlExMono rl ox oy of' omL ob oExB rExL rExB (meetProjR isMeetL)
             in meetUniv isMeetR oExL exLToA exLToExB
        bwd =
            case (rlSubUnpack rl oa, rlSubUnpack rl ofa) of
                (MkSliceUnpacked od op, MkSliceUnpacked oq' om1) ->
                    case (rlPullTot rl oq' ox om1 ob, rlPullTot rl od oy op oExB) of
                        (MkSomeCatPred ouL rPullB, MkSomeCatPred ouR rPullExB) ->
                            case (rlExTot rl oq' ox om1 ouL, rlExTot rl od oy op ouR) of
                                (MkSomeCatPred omL0 rExML0, MkSomeCatPred omR0 rExMR0) ->
                                    case rlExTot rl ox oy of' omL0 of
                                        MkSomeCatPred _ rExL0 ->
                                            let isMeetL0 = regularLCCCMeetFromEx rl ox oq' om1 ofa ob ouL omL0 rPullB rExML0
                                                isMeetR0 = regularLCCCMeetFromEx rl oy od op oa oExB ouR omR0 rPullExB rExMR0
                                                mRToMR0 = meetUniv isMeetR0 omR (meetProjL isMeetR) (meetProjR isMeetR)
                                                mL0ToML = meetUniv isMeetL omL0 (meetProjL isMeetL0) (meetProjR isMeetL0)
                                                exL0ToExL = rlExMono rl ox oy of' omL0 omL oExL rExL0 rExL mL0ToML
                                             in rlSubPullback rl ox oy of' oa ofa rFA $ \(MkSliceSubPb oq op2 oh1 oh2 pbFP cH1 cH2 hEq) ->
                                                    case (rlExTot rl oq od op2 ouL, rlExTot rl oq oy oh1 ouL, rlExTot rl oq oy oh2 ouL) of
                                                        (MkSomeCatPred oExP2 rExP2, MkSomeCatPred _ rExH1, MkSomeCatPred oExH2 rExH2) ->
                                                            case (rlExTot rl od oy op oExP2, rlPullTot rl oq oy oh1 oExH2, rlPullTot rl oq oy oh2 oExH2) of
                                                                (MkSomeCatPred oExPExP2 rExPExP2, MkSomeCatPred _ rH1ExH2, MkSomeCatPred _ rH2ExH2) ->
                                                                    let bcEq = rlBCExists rl ox od oy oq of' op om1 op2 ob pbFP rPullB rExP2 rExB rPullExB
                                                                        mR0ToExPExP2 = rlExMono rl od oy op ouR oExP2 oExPExP2 rExMR0 rExPExP2 (preBwd bcEq)
                                                                        exPToH1 = preFwd (regularLCCCExComp rl oq od oy op2 op oh1 ouL cH1 rExP2 rExPExP2 rExH1)
                                                                        uToH2 = rlExAdjFwd rl oq oy oh2 ouL oExH2 rExH2 rH2ExH2 (rlRefl rl oy oExH2)
                                                                        uToH1 = rlTrans rl oq uToH2 (preBwd (hEq oExH2 rH1ExH2 rH2ExH2))
                                                                        exH1ToH2 = rlExAdjBwd rl oq oy oh1 ouL oExH2 rExH1 rH1ExH2 uToH1
                                                                        exH2ToExL0 = preBwd (regularLCCCExComp rl oq ox oy om1 of' oh2 ouL cH2 rExML0 rExL0 rExH2)
                                                                     in rlTrans rl oy mRToMR0 (rlTrans rl oy mR0ToExPExP2 (rlTrans rl oy exPToH1 (rlTrans rl oy exH1ToH2 (rlTrans rl oy exH2ToExL0 exL0ToExL))))
     in MkPreEquiv fwd bwd

-- | Pullback @f*@ preserves derived binary meets: @f*(a /\ b) <=> f*(a) /\ f*(b)@.
regularLCCCReidxMeet ::
    forall
        {obj :: Type}
        {okObj :: obj -> Type}
        {hom :: obj -> obj -> Type}
        {okHom :: forall {a :: obj} {b :: obj}. hom a b -> Type}
        {compR :: forall {a :: obj} {b :: obj} {c :: obj}. hom b c -> hom a b -> hom a c -> Type}
        {idR :: forall {a :: obj}. hom a a -> Type}
        {pbR :: forall {a :: obj} {b :: obj} {c :: obj} {p :: obj}. hom a c -> hom b c -> hom p a -> hom p b -> Type}
        {okSub :: forall (x :: obj) -> SObj hom x -> Type}
        {ent :: forall (x :: obj) -> SObj hom x -> SObj hom x -> Type}
        {pullR :: forall {x :: obj} {y :: obj}. hom x y -> SObj hom y -> SObj hom x -> Type}
        {exR :: forall {x :: obj} {y :: obj}. hom x y -> SObj hom x -> SObj hom y -> Type}
        {piR :: forall {x :: obj} {y :: obj}. hom x y -> SObj hom x -> SObj hom y -> Type}
        {x :: obj}
        {y :: obj}
        {f :: hom x y}
        {a :: SObj hom y}
        {b :: SObj hom y}
        {m :: SObj hom y}
        {fa :: SObj hom x}
        {fb :: SObj hom x}
        {fm :: SObj hom x}
        {m' :: SObj hom x}.
    RegularLCCC okObj hom okHom compR idR pbR okSub ent pullR exR piR ->
    okObj x ->
    okObj y ->
    okHom f ->
    okSub y a ->
    okSub y b ->
    okSub y m ->
    IsMeet (okSub y) (ent y) a b m ->
    pullR f a fa ->
    pullR f b fb ->
    pullR f m fm ->
    IsMeet (okSub x) (ent x) fa fb m' ->
    okSub x m' ->
    PreEquiv (ent x) fm m'
regularLCCCReidxMeet rl ox oy of' oa ob om isM rA rB rM isM' om' =
    let ofm = rlPullOk rl ox oy of' om rM
        fwd =
            meetUniv
                isM'
                ofm
                (rlPullMono rl ox oy of' om oa rM rA (meetProjL isM))
                (rlPullMono rl ox oy of' om ob rM rB (meetProjR isM))
        bwd =
            case rlExTot rl ox oy of' om' of
                MkSomeCatPred oExM' rExM' ->
                    let exToA = rlExAdjBwd rl ox oy of' om' oa rExM' rA (meetProjL isM')
                        exToB = rlExAdjBwd rl ox oy of' om' ob rExM' rB (meetProjR isM')
                        exToM = meetUniv isM oExM' exToA exToB
                     in rlExAdjFwd rl ox oy of' om' om rExM' rM exToM
     in MkPreEquiv fwd bwd

-- | Pullback @f*@ preserves Heyting implication, derived from Frobenius reciprocity.
regularLCCCReidxImp ::
    forall
        {obj :: Type}
        {okObj :: obj -> Type}
        {hom :: obj -> obj -> Type}
        {okHom :: forall {a :: obj} {b :: obj}. hom a b -> Type}
        {compR :: forall {a :: obj} {b :: obj} {c :: obj}. hom b c -> hom a b -> hom a c -> Type}
        {idR :: forall {a :: obj}. hom a a -> Type}
        {pbR :: forall {a :: obj} {b :: obj} {c :: obj} {p :: obj}. hom a c -> hom b c -> hom p a -> hom p b -> Type}
        {okSub :: forall (x :: obj) -> SObj hom x -> Type}
        {ent :: forall (x :: obj) -> SObj hom x -> SObj hom x -> Type}
        {pullR :: forall {x :: obj} {y :: obj}. hom x y -> SObj hom y -> SObj hom x -> Type}
        {exR :: forall {x :: obj} {y :: obj}. hom x y -> SObj hom x -> SObj hom y -> Type}
        {piR :: forall {x :: obj} {y :: obj}. hom x y -> SObj hom x -> SObj hom y -> Type}
        {x :: obj}
        {y :: obj}
        {f :: hom x y}
        {p :: SObj hom y}
        {q :: SObj hom y}
        {h :: SObj hom y}
        {fp :: SObj hom x}
        {fq :: SObj hom x}
        {fh :: SObj hom x}.
    RegularLCCC okObj hom okHom compR idR pbR okSub ent pullR exR piR ->
    okObj x ->
    okObj y ->
    okHom f ->
    okSub y p ->
    okSub y q ->
    okSub y h ->
    IsImp (okSub y) (ent y) (SliceMeetR hom okSub ent y) p q h ->
    pullR f p fp ->
    pullR f q fq ->
    pullR f h fh ->
    IsImp (okSub x) (ent x) (SliceMeetR hom okSub ent x) fp fq fh
regularLCCCReidxImp rl ox oy of' op oq oh isImpY rP rQ rH =
    let ofp = rlPullOk rl ox oy of' op rP
        ofh = rlPullOk rl ox oy of' oh rH
     in MkIsImp
            { impElim = \oz zToFH zToFP ->
                case regularLCCCMeet rl oy oh op of
                    MkSomeMeet oMHP _ isMHP ->
                        case rlPullTot rl ox oy of' oMHP of
                            MkSomeCatPred _ rFMHP ->
                                case regularLCCCMeet rl ox ofh ofp of
                                    MkSomeMeet oMFHP _ isMFHP ->
                                        let zToMFHP = meetUniv isMFHP oz zToFH zToFP
                                            mfhpToFMHP = preBwd (regularLCCCReidxMeet rl ox oy of' oh op oMHP isMHP rH rP rFMHP isMFHP oMFHP)
                                            mhpToQ = impElim isImpY oMHP (meetProjL isMHP) (meetProjR isMHP)
                                            fmhpToFQ = rlPullMono rl ox oy of' oMHP oq rFMHP rQ mhpToQ
                                         in rlTrans rl ox zToMFHP (rlTrans rl ox mfhpToFMHP fmhpToFQ)
            , impIntro = \oz _ mrM mToFQ ->
                let isMeetM = regularLCCCMeetSpec mrM
                 in case rlExTot rl ox oy of' oz of
                        MkSomeCatPred oExZ rExZ ->
                            case (regularLCCCMeet rl ox ofp oz, regularLCCCMeet rl oy op oExZ, regularLCCCMeet rl oy oExZ op) of
                                (MkSomeMeet oMFrob mrFrob isMFrob, MkSomeMeet _ mrPFrob isMPFrob, MkSomeMeet oMExZP mrExZP isMExZP) ->
                                    case rlExTot rl ox oy of' oMFrob of
                                        MkSomeCatPred _ rExFrob ->
                                            let mFrobToM = meetUniv isMeetM oMFrob (meetProjR isMFrob) (meetProjL isMFrob)
                                                exFrobToQ = rlExAdjBwd rl ox oy of' oMFrob oq rExFrob rQ (rlTrans rl ox mFrobToM mToFQ)
                                                frobBwd = preBwd (regularLCCCFrobenius rl ox oy of' op oz rP mrFrob rExFrob rExZ mrPFrob)
                                                symM = meetUniv isMPFrob oMExZP (meetProjR isMExZP) (meetProjL isMExZP)
                                                mExZPToQ = rlTrans rl oy symM (rlTrans rl oy frobBwd exFrobToQ)
                                                exZToH = impIntro isImpY oExZ oMExZP mrExZP mExZPToQ
                                             in rlExAdjFwd rl ox oy of' oz oh rExZ rH exZToH
            }

-- | Universal Beck-Chevalley derived from symmetric existential Beck-Chevalley and @exists -| (-)* -| Pi@.
regularLCCCBCForall ::
    forall
        {obj :: Type}
        {okObj :: obj -> Type}
        {hom :: obj -> obj -> Type}
        {okHom :: forall {a :: obj} {b :: obj}. hom a b -> Type}
        {compR :: forall {a :: obj} {b :: obj} {c :: obj}. hom b c -> hom a b -> hom a c -> Type}
        {idR :: forall {a :: obj}. hom a a -> Type}
        {pbR :: forall {a :: obj} {b :: obj} {c :: obj} {p :: obj}. hom a c -> hom b c -> hom p a -> hom p b -> Type}
        {okSub :: forall (x :: obj) -> SObj hom x -> Type}
        {ent :: forall (x :: obj) -> SObj hom x -> SObj hom x -> Type}
        {pullR :: forall {x :: obj} {y :: obj}. hom x y -> SObj hom y -> SObj hom x -> Type}
        {exR :: forall {x :: obj} {y :: obj}. hom x y -> SObj hom x -> SObj hom y -> Type}
        {piR :: forall {x :: obj} {y :: obj}. hom x y -> SObj hom x -> SObj hom y -> Type}
        {a :: obj}
        {b :: obj}
        {c :: obj}
        {p :: obj}
        {f :: hom a c}
        {g :: hom b c}
        {p1 :: hom p a}
        {p2 :: hom p b}
        {phi :: SObj hom a}
        {p1Phi :: SObj hom p}
        {allRhs :: SObj hom b}
        {allF :: SObj hom c}
        {gAllF :: SObj hom b}.
    RegularLCCC okObj hom okHom compR idR pbR okSub ent pullR exR piR ->
    okObj a ->
    okObj b ->
    okObj c ->
    okObj p ->
    okHom f ->
    okHom g ->
    okHom p1 ->
    okHom p2 ->
    okSub a phi ->
    pbR f g p1 p2 ->
    pullR p1 phi p1Phi ->
    piR p2 p1Phi allRhs ->
    piR f phi allF ->
    pullR g allF gAllF ->
    PreEquiv (ent b) gAllF allRhs
regularLCCCBCForall rl oa ob oc op of' og op1 op2 oPhi pb rP1 rAll2 rAllF rGAll =
    let oP1Phi = rlPullOk rl op oa op1 oPhi rP1
        oAllRhs = rlPiOk rl op ob op2 oP1Phi rAll2
        oAllF = rlPiOk rl oa oc of' oPhi rAllF
        oGAllF = rlPullOk rl ob oc og oAllF rGAll
        pbSwap = rlPbSym rl oa ob oc op pb
        fwd =
            case (rlPullTot rl op ob op2 oGAllF, rlExTot rl ob oc og oGAllF) of
                (MkSomeCatPred oP2G rP2G, MkSomeCatPred oExG rExG) ->
                    case (rlExTot rl op oa op1 oP2G, rlPullTot rl oa oc of' oExG) of
                        (MkSomeCatPred _ rExP1, MkSomeCatPred _ rFExG) ->
                            let exGToAllF = rlExAdjBwd rl ob oc og oGAllF oAllF rExG rGAll (rlRefl rl ob oGAllF)
                                fExGToPhi = rlPiAdjFwd rl oa oc of' oPhi oExG rAllF rFExG exGToAllF
                                bcEq = rlBCExists rl ob oa oc op og of' op2 op1 oGAllF pbSwap rP2G rExP1 rExG rFExG
                                exP1ToPhi = rlTrans rl oa (preFwd bcEq) fExGToPhi
                                p2GToP1Phi = rlExAdjFwd rl op oa op1 oP2G oPhi rExP1 rP1 exP1ToPhi
                             in rlPiAdjBwd rl op ob op2 oP1Phi oGAllF rAll2 rP2G p2GToP1Phi
        bwd =
            case (rlPullTot rl op ob op2 oAllRhs, rlExTot rl ob oc og oAllRhs) of
                (MkSomeCatPred oP2A rP2A, MkSomeCatPred oExA rExA) ->
                    case (rlExTot rl op oa op1 oP2A, rlPullTot rl oa oc of' oExA) of
                        (MkSomeCatPred _ rExP1, MkSomeCatPred _ rFExA) ->
                            let p2AToP1Phi = rlPiAdjFwd rl op ob op2 oP1Phi oAllRhs rAll2 rP2A (rlRefl rl ob oAllRhs)
                                exP1ToPhi = rlExAdjBwd rl op oa op1 oP2A oPhi rExP1 rP1 p2AToP1Phi
                                bcEq = rlBCExists rl ob oa oc op og of' op2 op1 oAllRhs pbSwap rP2A rExP1 rExA rFExA
                                fExAToPhi = rlTrans rl oa (preBwd bcEq) exP1ToPhi
                                exAToAllF = rlPiAdjBwd rl oa oc of' oPhi oExA rAllF rFExA fExAToPhi
                             in rlExAdjFwd rl ob oc og oAllRhs oAllF rExA rGAll exAToAllF
     in MkPreEquiv fwd bwd

-- | Every 'RegularLCCC' induces a complete first-order subobject 'Hyperdoctrine'.
regularLCCCHyperdoctrine ::
    forall
        {obj :: Type}
        {okObj :: obj -> Type}
        {hom :: obj -> obj -> Type}
        {okHom :: forall {a :: obj} {b :: obj}. hom a b -> Type}
        {compR :: forall {a :: obj} {b :: obj} {c :: obj}. hom b c -> hom a b -> hom a c -> Type}
        {idR :: forall {a :: obj}. hom a a -> Type}
        {pbR :: forall {a :: obj} {b :: obj} {c :: obj} {p :: obj}. hom a c -> hom b c -> hom p a -> hom p b -> Type}
        {okSub :: forall (x :: obj) -> SObj hom x -> Type}
        {ent :: forall (x :: obj) -> SObj hom x -> SObj hom x -> Type}
        {pullR :: forall {x :: obj} {y :: obj}. hom x y -> SObj hom y -> SObj hom x -> Type}
        {exR :: forall {x :: obj} {y :: obj}. hom x y -> SObj hom x -> SObj hom y -> Type}
        {piR :: forall {x :: obj} {y :: obj}. hom x y -> SObj hom x -> SObj hom y -> Type}.
    RegularLCCC okObj hom okHom compR idR pbR okSub ent pullR exR piR ->
    Hyperdoctrine
        okObj
        hom
        okHom
        compR
        idR
        pbR
        (SObj hom)
        okSub
        ent
        (SliceMeetR hom okSub ent)
        (SliceImpR hom okSub ent)
        pullR
        exR
        piR
regularLCCCHyperdoctrine rl =
    MkHyperdoctrine
        { hdFiber = \ox ->
            MkHeytingPreorder
                { hpRefl = rlRefl rl ox
                , hpTrans = rlTrans rl ox
                , hpTop = rlTop rl ox
                , hpBot = rlBot rl ox
                , hpMeet = \os1 os2 -> regularLCCCMeet rl ox os1 os2
                , hpMeetSpec = regularLCCCMeetSpec
                , hpJoin = \os1 os2 -> rlJoin rl ox os1 os2
                , hpImp = \os1 os2 -> regularLCCCImp rl ox os1 os2
                , hpImpSpec = regularLCCCImpSpec
                }
        , hdReidxTot = rlPullTot rl
        , hdReidxMono = rlPullMono rl
        , hdReidxId = rlPullId rl
        , hdReidxComp = rlPullComp rl
        , hdReidxPreservesImp = regularLCCCReidxImp rl
        , hdExistsTot = rlExTot rl
        , hdExistsAdjFwd = rlExAdjFwd rl
        , hdExistsAdjBwd = rlExAdjBwd rl
        , hdForallTot = rlPiTot rl
        , hdForallAdjFwd = rlPiAdjFwd rl
        , hdForallAdjBwd = rlPiAdjBwd rl
        , hdBeckChevalleyExists = rlBCExists rl
        , hdBeckChevalleyForall = regularLCCCBCForall rl
        }

-- ---------------------------------------------------------------------------
-- 3. Concrete SliceLCCC instance: natLCCC -> natLCCCHyperdoctrine
-- ---------------------------------------------------------------------------

-- | Pullback square in 'NatLECat': @p@ is a pullback of @f : a -> c@ and @g : b -> c@ when @minNat a b <= p@.
type NatPbRel :: forall {a :: Nat} {b :: Nat} {c :: Nat} {p :: Nat}. NatLECat a c -> NatLECat b c -> NatLECat p a -> NatLECat p b -> Type
data NatPbRel f g p1 p2 where
    MkNatPbRel ::
        forall {a :: Nat} {b :: Nat} {c :: Nat} {p :: Nat} {f :: NatLECat a c} {g :: NatLECat b c} {p1 :: NatLECat p a} {p2 :: NatLECat p b}.
        LE (minNat a b) p ->
        NatPbRel f g p1 p2

-- | Type-level maximum of two natural numbers.
type NatMax :: Nat -> Nat -> Nat
type family NatMax m n where
    NatMax Zero n = n
    NatMax (Succ m) Zero = Succ m
    NatMax (Succ m) (Succ n) = Succ (NatMax m n)

-- | Retained specification for 'NatMax'.
natMaxSpec :: foreach (m :: Nat) -> foreach (n :: Nat) -> Inspect (NatMax m n)
natMaxSpec Zero n = Reveal n Refl
natMaxSpec (Succ m) Zero = Reveal (Succ m) Refl
natMaxSpec (Succ m) (Succ n) = case natMaxSpec m n of
    Reveal r Refl -> Reveal (Succ r) Refl

-- | Left injection @m <= NatMax m n@.
natMaxLeftLE :: foreach (m :: Nat) -> foreach (n :: Nat) -> LE m (NatMax m n)
natMaxLeftLE Zero _ = LEZero
natMaxLeftLE (Succ m) Zero = leRefl (Succ m)
natMaxLeftLE (Succ m) (Succ n) = LESucc (natMaxLeftLE m n)

-- | Right injection @n <= NatMax m n@.
natMaxRightLE :: foreach (m :: Nat) -> foreach (n :: Nat) -> LE n (NatMax m n)
natMaxRightLE Zero n = leRefl n
natMaxRightLE (Succ _) Zero = LEZero
natMaxRightLE (Succ m) (Succ n) = LESucc (natMaxRightLE m n)

-- | Least upper bound property: @m <= z@ and @n <= z@ imply @NatMax m n <= z@.
natMaxLub ::
    forall {z :: Nat}.
    foreach (m :: Nat) ->
    foreach (n :: Nat) ->
    LE m z ->
    LE n z ->
    LE (NatMax m n) z
natMaxLub Zero _ _ nz = nz
natMaxLub (Succ _) Zero mz _ = mz
natMaxLub (Succ m) (Succ n) (LESucc mz) (LESucc nz) = LESucc (natMaxLub m n mz nz)

-- | Commutativity of 'minNat'.
minNatComm :: foreach (m :: Nat) -> foreach (n :: Nat) -> minNat m n :~: minNat n m
minNatComm Zero Zero = Refl
minNatComm Zero (Succ _) = Refl
minNatComm (Succ _) Zero = Refl
minNatComm (Succ m) (Succ n) = case minNatComm m n of Refl -> Refl

-- | Build a slice morphism in 'NatLECat' from a retained @LE@ proof.
natSHomFromLE ::
    forall {x :: Nat}.
    foreach (a :: Nat) ->
    foreach (b :: Nat) ->
    forall
        {p :: NatLECat a x}
        {q :: NatLECat b x}
        {ea :: Inspect a}
        {ep :: Inspect p}
        {eb :: Inspect b}
        {eq :: Inspect q}.
    foreach (ab :: LE a b) ->
    SHom NatLECat x (NatTri x) (MkSObj ea ep) (MkSObj eb eq)
natSHomFromLE a b ab = MkSHom (Reveal (MkNatLECat a b (PreStep ab)) Refl) MkNatTri

-- | Extract a @LE@ proof from any slice morphism in 'NatLECat'.
natLEFromSHom ::
    forall {x :: Nat} {a :: Nat} {b :: Nat} {p :: NatLECat a x} {q :: NatLECat b x} {ea :: Inspect a} {ep :: Inspect p} {eb :: Inspect b} {eq :: Inspect q}.
    SHom NatLECat x (NatTri x) (MkSObj ea ep) (MkSObj eb eq) ->
    LE a b
natLEFromSHom (MkSHom (Reveal m Refl) _) = case natLEProofSpec m of
    Reveal pf Refl -> pf

-- | Recast the 'Inspect' indices of a 'NatLECat' slice morphism.
recastNatSHom ::
    forall
        {x :: Nat}
        {a :: Nat}
        {b :: Nat}
        {p :: NatLECat a x}
        {q :: NatLECat b x}
        {ea1 :: Inspect a}
        {ep1 :: Inspect p}
        {eb1 :: Inspect b}
        {eq1 :: Inspect q}
        {ea2 :: Inspect a}
        {ep2 :: Inspect p}
        {eb2 :: Inspect b}
        {eq2 :: Inspect q}.
    SHom NatLECat x (NatTri x) (MkSObj ea1 ep1) (MkSObj eb1 eq1) ->
    SHom NatLECat x (NatTri x) (MkSObj ea2 ep2) (MkSObj eb2 eq2)
recastNatSHom (MkSHom em MkNatTri) = MkSHom em MkNatTri

-- | Retained morphism witness for 'NatLECat', matching the @okHom@ kind of 'Hyperdoctrine'.
type NatHomOk :: forall {a :: Nat} {b :: Nat}. NatLECat a b -> Type
data NatHomOk f where
    MkNatHomOk :: forall {a :: Nat} {b :: Nat} {f :: NatLECat a b}. Inspect f -> NatHomOk f

-- | Slice morphism wrapper for 'NatLECat', usable unapplied as a 'Hyperdoctrine' entailment parameter.
type NatSHom :: forall (n :: Nat) -> SObj NatLECat n -> SObj NatLECat n -> Type
data NatSHom n s t where
    MkNatSHom :: forall {n :: Nat} {s :: SObj NatLECat n} {t :: SObj NatLECat n}. SHom NatLECat n (NatTri n) s t -> NatSHom n s t

-- | Concrete 'RegularLCCC' instance built directly from 'natLCCC'.
natRegularLCCC ::
    RegularLCCC
        Inspect
        NatLECat
        NatHomOk
        NatComp
        NatIdRel
        NatPbRel
        (SliceObjOk NatLECat)
        NatSHom
        PullRel
        SigmaRel
        PiRel
natRegularLCCC =
    case natLCCC of
        MkSliceLCCC compC idC triC triI sigAdj piAdj ->
            MkRegularLCCC
                { rlSubUnpack = \(MkSliceObjOk ea ep) -> MkSliceUnpacked ea (MkNatHomOk ep)
                , rlRefl = \_ (MkSliceObjOk (Reveal a Refl) (Reveal p Refl)) ->
                    MkNatSHom (recastNatSHom (sliceId idC triI a p))
                , rlTrans = \_ (MkNatSHom h1) (MkNatSHom h2) -> MkNatSHom (sliceComp compC triC h2 h1)
                , rlTop = \(Reveal x Refl) ->
                    case natIdSpec x of
                        eid@(Reveal _ Refl) ->
                            MkSomeTop
                                (MkSliceObjOk (Reveal x Refl) eid)
                                (MkIsTop (\(MkSliceObjOk (Reveal a Refl) (Reveal p Refl)) -> case natLEProofSpec p of Reveal ax Refl -> MkNatSHom (natSHomFromLE a x ax)))
                , rlBot = \(Reveal x Refl) ->
                    let zArrow = MkNatLECat Zero x (PreStep LEZero)
                     in MkSomeBot
                            (MkSliceObjOk (Reveal Zero Refl) (Reveal zArrow Refl))
                            (MkIsBot (\(MkSliceObjOk (Reveal a Refl) _) -> MkNatSHom (natSHomFromLE Zero a LEZero)))
                , rlJoin = \(Reveal x Refl) (MkSliceObjOk (Reveal a Refl) (Reveal p Refl)) (MkSliceObjOk (Reveal b Refl) (Reveal q Refl)) ->
                    case (natMaxSpec a b, natLEProofSpec p, natLEProofSpec q) of
                        (Reveal m Refl, Reveal ax Refl, Reveal bx Refl) ->
                            case natMaxLub a b ax bx of
                                mx ->
                                    let jArrow = MkNatLECat m x (PreStep mx)
                                     in MkSomeJoin
                                            (MkSliceObjOk (Reveal m Refl) (Reveal jArrow Refl))
                                            ( MkIsJoin
                                                { joinInjL = case natMaxLeftLE a b of am -> MkNatSHom (natSHomFromLE a m am)
                                                , joinInjR = case natMaxRightLE a b of bm -> MkNatSHom (natSHomFromLE b m bm)
                                                , joinUniv = \(MkSliceObjOk (Reveal z Refl) _) (MkNatSHom az) (MkNatSHom bz) ->
                                                    case natMaxLub a b (natLEFromSHom az) (natLEFromSHom bz) of
                                                        mz -> MkNatSHom (natSHomFromLE m z mz)
                                                }
                                            )
                , rlPullTot = \(Reveal x Refl) _ (MkNatHomOk (Reveal f Refl)) (MkSliceObjOk (Reveal b Refl) (Reveal q Refl)) ->
                    case (minNatSpec x b, natPbFstSpec f q) of
                        (em@(Reveal _ Refl), epf@(Reveal _ Refl)) ->
                            MkSomeCatPred (MkSliceObjOk em epf) MkPullRel
                , rlPullOk = \(Reveal x Refl) _ (MkNatHomOk (Reveal f Refl)) (MkSliceObjOk (Reveal b Refl) (Reveal q Refl)) MkPullRel ->
                    case (minNatSpec x b, natPbFstSpec f q) of
                        (em@(Reveal _ Refl), epf@(Reveal _ Refl)) ->
                            MkSliceObjOk em epf
                , rlPullMono = \_ _ (MkNatHomOk (Reveal f Refl)) (MkSliceObjOk ea1@(Reveal _ Refl) ep1@(Reveal _ Refl)) (MkSliceObjOk ea2@(Reveal _ Refl) ep2@(Reveal _ Refl)) MkPullRel MkPullRel (MkNatSHom h) ->
                    case sigAdj f of
                        MkSliceAdj _ (MkSliceFunctor _ pullHom) _ _ ->
                            MkNatSHom (recastNatSHom (pullHom (MkSObj ea1 ep1) (MkSObj ea2 ep2) MkPullRel MkPullRel (recastNatSHom h)))
                , rlPullId = \(Reveal x Refl) _ (MkSliceObjOk (Reveal d Refl) (Reveal p Refl)) MkNatIdRel MkPullRel ->
                    case (minNatSpec x d, natLEProofSpec p) of
                        (Reveal xd Refl, Reveal dx Refl) ->
                            MkPreEquiv
                                (case minRightSpec x d of Reveal xdLeD Refl -> MkNatSHom (natSHomFromLE xd d xdLeD))
                                (case leMinGlb dx (leRefl d) of dLeXd -> MkNatSHom (natSHomFromLE d xd dLeXd))
                , rlPullComp = \(Reveal x Refl) (Reveal y Refl) _ (MkNatHomOk (Reveal f Refl)) _ _ (MkSliceObjOk (Reveal d Refl) _) MkNatComp MkPullRel MkPullRel MkPullRel ->
                    case (minNatSpec x d, minNatSpec y d, natLEProofSpec f) of
                        (Reveal xd Refl, Reveal yd Refl, Reveal xy Refl) ->
                            case minNatSpec x yd of
                                Reveal xyd Refl ->
                                    let fwd =
                                            case (minLeftSpec x d, minRightSpec x d) of
                                                (Reveal xdX Refl, Reveal xdD Refl) ->
                                                    case leTrans xdX xy of
                                                        xdY ->
                                                            case leMinGlb xdY xdD of
                                                                xdYd ->
                                                                    case leMinGlb xdX xdYd of
                                                                        r -> MkNatSHom (natSHomFromLE xd xyd r)
                                        bwd =
                                            case (minLeftSpec x yd, minRightSpec x yd, minRightSpec y d) of
                                                (Reveal xydX Refl, Reveal xydYd Refl, Reveal ydD Refl) ->
                                                    case leTrans xydYd ydD of
                                                        xydD ->
                                                            case leMinGlb xydX xydD of
                                                                r -> MkNatSHom (natSHomFromLE xyd xd r)
                                     in MkPreEquiv fwd bwd
                , rlExTot = \_ _ (MkNatHomOk (Reveal f Refl)) (MkSliceObjOk ea@(Reveal _ Refl) (Reveal p Refl)) ->
                    case natCompSpec f p of
                        efp@(Reveal _ Refl) ->
                            MkSomeCatPred (MkSliceObjOk ea efp) MkSigmaRel
                , rlExOk = \_ _ (MkNatHomOk (Reveal f Refl)) (MkSliceObjOk ea@(Reveal _ Refl) (Reveal p Refl)) MkSigmaRel ->
                    case natCompSpec f p of
                        efp@(Reveal _ Refl) ->
                            MkSliceObjOk ea efp
                , rlExAdjFwd = \_ _ (MkNatHomOk (Reveal f Refl)) (MkSliceObjOk ea@(Reveal _ Refl) ep@(Reveal p Refl)) (MkSliceObjOk eb@(Reveal _ Refl) eq@(Reveal _ Refl)) MkSigmaRel MkPullRel (MkNatSHom h) ->
                    case natCompSpec f p of
                        efp ->
                            case sigAdj f of
                                MkSliceAdj _ (MkSliceFunctor _ pullHom) unit _ ->
                                    MkNatSHom
                                        ( recastNatSHom
                                            ( sliceComp
                                                compC
                                                triC
                                                (pullHom (MkSObj ea efp) (MkSObj eb eq) MkPullRel MkPullRel (recastNatSHom h))
                                                (unit (MkSObj ea ep) MkSigmaRel MkPullRel)
                                            )
                                        )
                , rlExAdjBwd = \_ _ (MkNatHomOk (Reveal f Refl)) _ (MkSliceObjOk eb@(Reveal _ Refl) eq@(Reveal _ Refl)) MkSigmaRel MkPullRel (MkNatSHom (MkSHom em' _)) ->
                    case sigAdj f of
                        MkSliceAdj _ _ _ counit ->
                            MkNatSHom
                                ( recastNatSHom
                                    ( sliceComp
                                        compC
                                        triC
                                        (counit (MkSObj eb eq) MkPullRel MkSigmaRel)
                                        (MkSHom em' MkNatTri)
                                    )
                                )
                , rlPiTot = \_ (Reveal y Refl) (MkNatHomOk (Reveal f Refl)) (MkSliceObjOk ea@(Reveal _ Refl) ep@(Reveal p Refl)) ->
                    case piAdj f of
                        MkSliceAdj _ (MkSliceFunctor piObj _) _ _ ->
                            case piObj (MkSObj ea ep) of
                                MkSImage (MkPiTop eqAY) ->
                                    case natIdSpec y of
                                        eid@(Reveal _ Refl) ->
                                            MkSomeCatPred (MkSliceObjOk (Reveal y Refl) eid) (MkPiTop eqAY)
                                MkSImage (MkPiBelow ltAY) ->
                                    case natCompSpec f p of
                                        efp@(Reveal _ Refl) ->
                                            MkSomeCatPred (MkSliceObjOk ea efp) (MkPiBelow ltAY)
                , rlPiOk = \_ (Reveal y Refl) (MkNatHomOk (Reveal f Refl)) (MkSliceObjOk ea@(Reveal _ Refl) (Reveal p Refl)) rPi ->
                    case rPi of
                        MkPiTop _ ->
                            case natIdSpec y of
                                eid@(Reveal _ Refl) -> MkSliceObjOk (Reveal y Refl) eid
                        MkPiBelow _ ->
                            case natCompSpec f p of
                                efp@(Reveal _ Refl) -> MkSliceObjOk ea efp
                , rlPiAdjFwd = \_ _ (MkNatHomOk (Reveal f Refl)) (MkSliceObjOk ea@(Reveal _ Refl) ep@(Reveal p Refl)) (MkSliceObjOk eb@(Reveal _ Refl) eq@(Reveal q Refl)) rPi MkPullRel (MkNatSHom h) ->
                    case piAdj f of
                        MkSliceAdj (MkSliceFunctor _ pullHom) _ _ counit ->
                            case rPi of
                                MkPiTop eqAY ->
                                    case eqAY of
                                        Refl -> MkNatSHom (recastNatSHom (MkSHom (natPbFstSpec f q) MkNatTri))
                                MkPiBelow ltAY ->
                                    case natCompSpec f p of
                                        efp ->
                                            MkNatSHom
                                                ( recastNatSHom
                                                    ( sliceComp
                                                        compC
                                                        triC
                                                        (counit (MkSObj ea ep) (MkPiBelow ltAY) MkPullRel)
                                                        (pullHom (MkSObj eb eq) (MkSObj ea efp) MkPullRel MkPullRel (recastNatSHom h))
                                                    )
                                                )
                , rlPiAdjBwd = \(Reveal x Refl) (Reveal y Refl) (MkNatHomOk (Reveal f Refl)) _ (MkSliceObjOk eb@(Reveal b Refl) eq@(Reveal q Refl)) rPi MkPullRel (MkNatSHom k) ->
                    case (minNatSpec x b, natPbFstSpec f q, piAdj f) of
                        (Reveal m Refl, Reveal pf Refl, MkSliceAdj _ _ unit _) ->
                            case dich x m of
                                DichLe xm ->
                                    case minLeftSpec x b of
                                        Reveal mx Refl ->
                                            let eqM = leAntisym mx xm
                                             in case rPi of
                                                    MkPiTop _ ->
                                                        MkNatSHom
                                                            ( recastNatSHom
                                                                ( sliceComp
                                                                    compC
                                                                    triC
                                                                    (MkSHom (natIdSpec y) MkNatTri)
                                                                    (unit (MkSObj eb eq) MkPullRel (MkPiTop eqM))
                                                                )
                                                            )
                                                    MkPiBelow ltAY ->
                                                        case eqM of
                                                            Refl -> absurd (ltIrrefl (leLtTrans (natLEFromSHom k) ltAY))
                                DichGt ltM ->
                                    case rPi of
                                        MkPiTop _ ->
                                            MkNatSHom
                                                ( recastNatSHom
                                                    ( sliceComp
                                                        compC
                                                        triC
                                                        (MkSHom (natCompSpec f pf) MkNatTri)
                                                        (unit (MkSObj eb eq) MkPullRel (MkPiBelow ltM))
                                                    )
                                                )
                                        MkPiBelow _ ->
                                            case k of
                                                MkSHom em' _ ->
                                                    MkNatSHom
                                                        ( recastNatSHom
                                                            ( sliceComp
                                                                compC
                                                                triC
                                                                (MkSHom em' MkNatTri)
                                                                (unit (MkSObj eb eq) MkPullRel (MkPiBelow ltM))
                                                            )
                                                        )
                , rlExTopLe = \_ (MkSliceObjOk (Reveal a Refl) _) (MkSliceObjOk (Reveal a' Refl) (Reveal p' Refl)) _ MkSigmaRel ->
                    case natLEProofSpec p' of
                        Reveal a'LeA Refl -> MkNatSHom (natSHomFromLE a' a a'LeA)
                , rlMonoFactor = \_ (MkSliceObjOk (Reveal a Refl) _) (MkSliceObjOk (Reveal z Refl) _) (MkNatSHom zToA) MkPullRel MkSigmaRel ->
                    case (minNatSpec a z, natLEFromSHom zToA) of
                        (Reveal az Refl, za) ->
                            case leMinGlb za (leRefl z) of
                                r -> MkNatSHom (natSHomFromLE z az r)
                , rlSubPullback = \(Reveal x Refl) _ (MkNatHomOk (Reveal f Refl)) (MkSliceObjOk (Reveal d Refl) (Reveal p Refl)) (MkSliceObjOk _ (Reveal m1 Refl)) MkPullRel k ->
                    case (minNatSpec x d, natPbSndSpec f p) of
                        (Reveal q Refl, Reveal p2 Refl) ->
                            case (natCompSpec p p2, natCompSpec f m1) of
                                (eh1, eh2) ->
                                    k
                                        ( MkSliceSubPb
                                            (Reveal q Refl)
                                            (MkNatHomOk (Reveal p2 Refl))
                                            (MkNatHomOk eh1)
                                            (MkNatHomOk eh2)
                                            (MkNatPbRel (leRefl q))
                                            MkNatComp
                                            MkNatComp
                                            ( \(MkSliceObjOk (Reveal b Refl) _) MkPullRel MkPullRel ->
                                                case minNatSpec q b of
                                                    Reveal qb Refl ->
                                                        case leRefl qb of
                                                            r -> MkPreEquiv (MkNatSHom (natSHomFromLE qb qb r)) (MkNatSHom (natSHomFromLE qb qb r))
                                            )
                                        )
                , rlPbSym = \(Reveal a Refl) (Reveal b Refl) _ _ (MkNatPbRel abLeP) ->
                    case minNatComm b a of
                        Refl -> MkNatPbRel abLeP
                , rlBCExists = \(Reveal _ Refl) (Reveal b Refl) _ (Reveal p Refl) _ _ _ (MkNatHomOk (Reveal p2 Refl)) (MkSliceObjOk (Reveal d Refl) (Reveal phi Refl)) (MkNatPbRel abLeP) MkPullRel MkSigmaRel MkSigmaRel MkPullRel ->
                    case (minNatSpec p d, minNatSpec b d, natLEProofSpec p2, natLEProofSpec phi) of
                        (Reveal pd Refl, Reveal bd Refl, Reveal pb' Refl, Reveal da Refl) ->
                            let fwd =
                                    case (minLeftSpec p d, minRightSpec p d) of
                                        (Reveal pdP Refl, Reveal pdD Refl) ->
                                            case leTrans pdP pb' of
                                                pdB ->
                                                    case leMinGlb pdB pdD of
                                                        r -> MkNatSHom (natSHomFromLE pd bd r)
                                bwd =
                                    case (minLeftSpec b d, minRightSpec b d) of
                                        (Reveal bdB Refl, Reveal bdD Refl) ->
                                            case leTrans bdD da of
                                                bdA ->
                                                    case leMinGlb bdA bdB of
                                                        bdAB ->
                                                            case leTrans bdAB abLeP of
                                                                bdP ->
                                                                    case leMinGlb bdP bdD of
                                                                        r -> MkNatSHom (natSHomFromLE bd pd r)
                             in MkPreEquiv fwd bwd
                }

-- | First-order subobject 'Hyperdoctrine' of 'NatLECat', derived directly from 'natLCCC'.
natLCCCHyperdoctrine ::
    Hyperdoctrine
        Inspect
        NatLECat
        NatHomOk
        NatComp
        NatIdRel
        NatPbRel
        (SObj NatLECat)
        (SliceObjOk NatLECat)
        NatSHom
        (SliceMeetR NatLECat (SliceObjOk NatLECat) NatSHom)
        (SliceImpR NatLECat (SliceObjOk NatLECat) NatSHom)
        PullRel
        SigmaRel
        PiRel
natLCCCHyperdoctrine = regularLCCCHyperdoctrine natRegularLCCC

-- ---------------------------------------------------------------------------
-- 4. Subobject classification in an elementary topos E = Set[P]
-- ---------------------------------------------------------------------------

-- | A subobject @m : S >-> X@ in @Set[P]@: a morphism paired with a proof that it is monic.
type TriSubObj ::
    forall (prop :: Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type) ->
    forall (s :: Type) ->
    (s -> Type) ->
    TPred prop (TriPair s s) ->
    forall (x :: Type) ->
    (x -> Type) ->
    TPred prop (TriPair x x) ->
    TPred prop (TriPair s x) ->
    Type
data TriSubObj prop ent meetR reidxR exR s okS eqS x okX eqX relM where
    MkTriSubObj ::
        forall
            {prop :: Type}
            {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
            {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
            {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
            {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
            {s :: Type}
            {okS :: s -> Type}
            {eqS :: TPred prop (TriPair s s)}
            {x :: Type}
            {okX :: x -> Type}
            {eqX :: TPred prop (TriPair x x)}
            {relM :: TPred prop (TriPair s x)}.
        { tsoMor :: TriMor prop ent meetR reidxR exR s okS eqS x okX eqX relM
        , tsoMono :: TriIsMono prop ent meetR reidxR exR s okS eqS x okX eqX relM
        } ->
        TriSubObj prop ent meetR reidxR exR s okS eqS x okX eqX relM

-- | Subobject inclusion order @m1 <= m2@ over @X@: a factoring morphism @relH : S1 -> S2@ with @m2 . relH = m1@.
type TriSubLe ::
    forall (prop :: Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type) ->
    forall (s1 :: Type) ->
    (s1 -> Type) ->
    TPred prop (TriPair s1 s1) ->
    forall (s2 :: Type) ->
    (s2 -> Type) ->
    TPred prop (TriPair s2 s2) ->
    forall (x :: Type) ->
    (x -> Type) ->
    TPred prop (TriPair x x) ->
    TPred prop (TriPair s1 x) ->
    TPred prop (TriPair s2 x) ->
    TPred prop (TriPair s1 s2) ->
    Type
data TriSubLe prop ent meetR reidxR exR s1 okS1 eqS1 s2 okS2 eqS2 x okX eqX relM1 relM2 relH where
    MkTriSubLe ::
        forall
            {prop :: Type}
            {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
            {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
            {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
            {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
            {s1 :: Type}
            {okS1 :: s1 -> Type}
            {eqS1 :: TPred prop (TriPair s1 s1)}
            {s2 :: Type}
            {okS2 :: s2 -> Type}
            {eqS2 :: TPred prop (TriPair s2 s2)}
            {x :: Type}
            {okX :: x -> Type}
            {eqX :: TPred prop (TriPair x x)}
            {relM1 :: TPred prop (TriPair s1 x)}
            {relM2 :: TPred prop (TriPair s2 x)}
            {relH :: TPred prop (TriPair s1 s2)}.
        TriMor prop ent meetR reidxR exR s1 okS1 eqS1 s2 okS2 eqS2 relH ->
        ( forall
            {c12 :: TPred prop (TriTriple s1 s2 x)}
            {c23 :: TPred prop (TriTriple s1 s2 x)}
            {cm :: TPred prop (TriTriple s1 s2 x)}
            {m2h :: TPred prop (TriPair s1 x)}.
          TriCompSpec prop meetR reidxR exR s1 s2 x okS1 okS2 okX relH relM2 c12 c23 cm m2h ->
          TriMorEq prop ent s1 okS1 x okX m2h relM1
        ) ->
        TriSubLe prop ent meetR reidxR exR s1 okS1 eqS1 s2 okS2 eqS2 x okX eqX relM1 relM2 relH

-- | Existential package of a subobject inclusion witness @m1 <= m2@.
type SomeTriSubLe ::
    forall (prop :: Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type) ->
    forall (s1 :: Type) ->
    (s1 -> Type) ->
    TPred prop (TriPair s1 s1) ->
    forall (s2 :: Type) ->
    (s2 -> Type) ->
    TPred prop (TriPair s2 s2) ->
    forall (x :: Type) ->
    (x -> Type) ->
    TPred prop (TriPair x x) ->
    TPred prop (TriPair s1 x) ->
    TPred prop (TriPair s2 x) ->
    Type
type SomeTriSubLe prop ent meetR reidxR exR s1 okS1 eqS1 s2 okS2 eqS2 x okX eqX relM1 relM2 =
    Some1 (TPred prop (TriPair s1 s2)) (TriSubLe prop ent meetR reidxR exR s1 okS1 eqS1 s2 okS2 eqS2 x okX eqX relM1 relM2)

-- | Reflexivity of the subobject order @m <= m@.
triSubLeRefl ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {s :: Type}
        {okS :: s -> Type}
        {eqS :: TPred prop (TriPair s s)}
        {x :: Type}
        {okX :: x -> Type}
        {eqX :: TPred prop (TriPair x x)}
        {relM :: TPred prop (TriPair s x)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriSubObj prop ent meetR reidxR exR s okS eqS x okX eqX relM ->
    TriSubLe prop ent meetR reidxR exR s okS eqS s okS eqS x okX eqX relM relM eqS
triSubLeRefl tp (MkTriSubObj morM _) =
    MkTriSubLe (idTriMor tp (tmDom morM)) (\sp -> triIdRight tp morM sp)

-- | Transitivity of the subobject order: @m1 <= m2@ and @m2 <= m3@ imply @m1 <= m3@.
triSubLeTrans ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {s1 :: Type}
        {okS1 :: s1 -> Type}
        {eqS1 :: TPred prop (TriPair s1 s1)}
        {s2 :: Type}
        {okS2 :: s2 -> Type}
        {eqS2 :: TPred prop (TriPair s2 s2)}
        {s3 :: Type}
        {okS3 :: s3 -> Type}
        {eqS3 :: TPred prop (TriPair s3 s3)}
        {x :: Type}
        {okX :: x -> Type}
        {eqX :: TPred prop (TriPair x x)}
        {relM1 :: TPred prop (TriPair s1 x)}
        {relM2 :: TPred prop (TriPair s2 x)}
        {relM3 :: TPred prop (TriPair s3 x)}
        {relH1 :: TPred prop (TriPair s1 s2)}
        {relH2 :: TPred prop (TriPair s2 s3)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMor prop ent meetR reidxR exR s3 okS3 eqS3 x okX eqX relM3 ->
    TriSubLe prop ent meetR reidxR exR s1 okS1 eqS1 s2 okS2 eqS2 x okX eqX relM1 relM2 relH1 ->
    TriSubLe prop ent meetR reidxR exR s2 okS2 eqS2 s3 okS3 eqS3 x okX eqX relM2 relM3 relH2 ->
    SomeTriSubLe prop ent meetR reidxR exR s1 okS1 eqS1 s3 okS3 eqS3 x okX eqX relM1 relM3
triSubLeTrans tp morM3 (MkTriSubLe morH1 comm1) (MkTriSubLe morH2 comm2) =
    case triCompTot tp @s1 @s2 @s3 @okS1 @okS2 @okS3 @relH1 @relH2 of
        MkSome4 spH21 ->
            let morH21 = compTriMor tp morH2 morH1 spH21
             in MkSome1 $
                    MkTriSubLe morH21 $ \spM3H21 ->
                        case triCompTot tp @s2 @s3 @x @okS2 @okS3 @okX @relH2 @relM3 of
                            MkSome4 @_ @_ @_ @m3h2 spM3H2 ->
                                case triCompTot tp @s1 @s2 @x @okS1 @okS2 @okX @relH1 @m3h2 of
                                    MkSome4 spL ->
                                        case triCompTot tp @s1 @s2 @x @okS1 @okS2 @okX @relH1 @relM2 of
                                            MkSome4 spM2H1 ->
                                                let eqAssoc = triAssoc tp morH1 morH2 morM3 spH21 spM3H2 spL spM3H21
                                                    eqCong = triCompCong tp spL spM2H1 (triMorEqRefl tp) (comm2 spM3H2)
                                                 in triMorEqTrans tp (triMorEqSym eqAssoc) (triMorEqTrans tp eqCong (comm1 spM2H1))

-- | Pullback of a monomorphism @m : S >-> X@ along any @f : W -> X@ is a monomorphism @p1 : W x_X S >-> W@.
triSubPullbackMono ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {w :: Type}
        {okW :: w -> Type}
        {eqW :: TPred prop (TriPair w w)}
        {s :: Type}
        {okS :: s -> Type}
        {eqS :: TPred prop (TriPair s s)}
        {x :: Type}
        {okX :: x -> Type}
        {eqX :: TPred prop (TriPair x x)}
        {relF :: TPred prop (TriPair w x)}
        {relM :: TPred prop (TriPair s x)}
        {eW :: TPred prop (TriPair (TriPair w s) (TriPair w s))}
        {eS :: TPred prop (TriPair (TriPair w s) (TriPair w s))}
        {eqWS :: TPred prop (TriPair (TriPair w s) (TriPair w s))}
        {fx :: TPred prop (TriPair (TriPair w s) w)}
        {fy :: TPred prop (TriPair (TriPair w s) w)}
        {relFst :: TPred prop (TriPair (TriPair w s) w)}
        {sx :: TPred prop (TriPair (TriPair w s) s)}
        {sy :: TPred prop (TriPair (TriPair w s) s)}
        {relSnd :: TPred prop (TriPair (TriPair w s) s)}
        {ff12 :: TPred prop (TriTriple (TriPair w s) w x)}
        {ff23 :: TPred prop (TriTriple (TriPair w s) w x)}
        {ffm :: TPred prop (TriTriple (TriPair w s) w x)}
        {fFst :: TPred prop (TriPair (TriPair w s) x)}
        {ms12 :: TPred prop (TriTriple (TriPair w s) s x)}
        {ms23 :: TPred prop (TriTriple (TriPair w s) s x)}
        {msm :: TPred prop (TriTriple (TriPair w s) s x)}
        {mSnd :: TPred prop (TriPair (TriPair w s) x)}
        {fmMeet :: TPred prop (TriPair (TriPair w s) x)}
        {exEq :: TPred prop (TriPair w s)}
        {eqDom :: TPred prop (TriPair (TriPair w s) (TriPair w s))}
        {eqPb :: TPred prop (TriPair (TriPair w s) (TriPair w s))}
        {p1a :: TPred prop (TriTriple (TriPair w s) (TriPair w s) w)}
        {p1b :: TPred prop (TriTriple (TriPair w s) (TriPair w s) w)}
        {p1m :: TPred prop (TriTriple (TriPair w s) (TriPair w s) w)}
        {p1 :: TPred prop (TriPair (TriPair w s) w)}
        {p2a :: TPred prop (TriTriple (TriPair w s) (TriPair w s) s)}
        {p2b :: TPred prop (TriTriple (TriPair w s) (TriPair w s) s)}
        {p2m :: TPred prop (TriTriple (TriPair w s) (TriPair w s) s)}
        {p2 :: TPred prop (TriPair (TriPair w s) s)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMor prop ent meetR reidxR exR w okW eqW x okX eqX relF ->
    TriSubObj prop ent meetR reidxR exR s okS eqS x okX eqX relM ->
    TriProdEqSpec prop meetR reidxR w s okW okS eqW eqS eW eS eqWS ->
    TriFstSpec prop meetR reidxR w s okW okS eqW eqS fx fy relFst ->
    TriSndSpec prop meetR reidxR w s okW okS eqW eqS sx sy relSnd ->
    TriCompSpec prop meetR reidxR exR (TriPair w s) w x (PairOk w s okW okS) okW okX relFst relF ff12 ff23 ffm fFst ->
    TriCompSpec prop meetR reidxR exR (TriPair w s) s x (PairOk w s okW okS) okS okX relSnd relM ms12 ms23 msm mSnd ->
    TriEqObjSpec prop meetR reidxR exR (TriPair w s) x (PairOk w s okW okS) okX eqWS fFst mSnd fmMeet exEq eqDom eqPb ->
    TriCompSpec prop meetR reidxR exR (TriPair w s) (TriPair w s) w (PairOk w s okW okS) (PairOk w s okW okS) okW eqPb relFst p1a p1b p1m p1 ->
    TriCompSpec prop meetR reidxR exR (TriPair w s) (TriPair w s) s (PairOk w s okW okS) (PairOk w s okW okS) okS eqPb relSnd p2a p2b p2m p2 ->
    TriSubObj prop ent meetR reidxR exR (TriPair w s) (PairOk w s okW okS) eqPb w okW eqW p1
triSubPullbackMono tp morF (MkTriSubObj morM (MkTriIsMono monoM)) prodSp fstSp sndSp spFFst spMSnd eqSp spP1 spP2 =
    let morP1 = triPbP1Mor tp morF morM prodSp fstSp sndSp spFFst spMSnd eqSp spP1
        morP2 = triPbP2Mor tp morF morM prodSp fstSp sndSp spFFst spMSnd eqSp spP2
     in MkTriSubObj morP1 $ MkTriIsMono $ \morU morV spP1U spP1V eqP1UV ->
            case (triCompTot tp @(TriPair w s) @w @x @(PairOk w s okW okS) @okW @okX @p1 @relF, triCompTot tp @(TriPair w s) @s @x @(PairOk w s okW okS) @okS @okX @p2 @relM) of
                (MkSome4 @_ @_ @_ @fp1 spFP1, MkSome4 @_ @_ @_ @mp2 spMP2) ->
                    case (triCompTot tp @_ @(TriPair w s) @s @_ @(PairOk w s okW okS) @okS @_ @p2, triCompTot tp @_ @(TriPair w s) @s @_ @(PairOk w s okW okS) @okS @_ @p2) of
                        (MkSome4 @_ @_ @_ @p2u spP2U, MkSome4 @_ @_ @_ @p2v spP2V) ->
                            case (triCompTot tp @_ @w @x @_ @okW @okX @_ @relF, triCompTot tp @_ @w @x @_ @okW @okX @_ @relF, triCompTot tp @_ @s @x @_ @okS @okX @p2u @relM, triCompTot tp @_ @s @x @_ @okS @okX @p2v @relM) of
                                (MkSome4 spFP1U, MkSome4 spFP1V, MkSome4 spMP2U, MkSome4 spMP2V) ->
                                    case (triCompTot tp @_ @(TriPair w s) @x @_ @(PairOk w s okW okS) @okX @_ @fp1, triCompTot tp @_ @(TriPair w s) @x @_ @(PairOk w s okW okS) @okX @_ @mp2, triCompTot tp @_ @(TriPair w s) @x @_ @(PairOk w s okW okS) @okX @_ @fp1, triCompTot tp @_ @(TriPair w s) @x @_ @(PairOk w s okW okS) @okX @_ @mp2) of
                                        (MkSome4 spFP1_U, MkSome4 spMP2_U, MkSome4 spFP1_V, MkSome4 spMP2_V) ->
                                            let sq = triPbSquare tp morF morM prodSp fstSp sndSp spFFst spMSnd eqSp spP1 spP2 spFP1 spMP2
                                                morP1U = compTriMor tp morP1 morU spP1U
                                                morP2U = compTriMor tp morP2 morU spP2U
                                                morP2V = compTriMor tp morP2 morV spP2V
                                                eq1 = triMorEqSym (triAssoc tp morU morP2 morM spP2U spMP2 spMP2_U spMP2U)
                                                eq2 = triCompCong tp spMP2_U spFP1_U (triMorEqRefl tp) (triMorEqSym sq)
                                                eq3 = triAssoc tp morU morP1 morF spP1U spFP1 spFP1_U spFP1U
                                                eq4 = triCompCong tp spFP1U spFP1V eqP1UV (triMorEqRefl tp)
                                                eq5 = triMorEqSym (triAssoc tp morV morP1 morF spP1V spFP1 spFP1_V spFP1V)
                                                eq6 = triCompCong tp spFP1_V spMP2_V (triMorEqRefl tp) sq
                                                eq7 = triAssoc tp morV morP2 morM spP2V spMP2 spMP2_V spMP2V
                                                eqMP2UV = triMorEqTrans tp eq1 (triMorEqTrans tp eq2 (triMorEqTrans tp eq3 (triMorEqTrans tp eq4 (triMorEqTrans tp eq5 (triMorEqTrans tp eq6 eq7)))))
                                                eqP2UV = monoM morP2U morP2V spMP2U spMP2V eqMP2UV
                                                eqConeU = triMorEqTrans tp (triMorEqSym (triAssoc tp morU morP1 morF spP1U spFP1 spFP1_U spFP1U)) (triMorEqTrans tp (triCompCong tp spFP1_U spMP2_U (triMorEqRefl tp) sq) (triAssoc tp morU morP2 morM spP2U spMP2 spMP2_U spMP2U))
                                             in case triPairMorTot tp @_ @w @s @_ @okW @okS @_ @p2u of
                                                    MkSome3 pairSp ->
                                                        let eqUP = triPbUnique tp morF morM prodSp fstSp sndSp spFFst spMSnd eqSp spP1 spP2 morP1U morP2U pairSp spFP1U spMP2U eqConeU morU spP1U spP2U (triMorEqRefl tp) (triMorEqRefl tp)
                                                            eqVP = triPbUnique tp morF morM prodSp fstSp sndSp spFFst spMSnd eqSp spP1 spP2 morP1U morP2U pairSp spFP1U spMP2U eqConeU morV spP1V spP2V (triMorEqSym eqP1UV) (triMorEqSym eqP2UV)
                                                         in triMorEqTrans tp eqUP (triMorEqSym eqVP)

-- | Classify a subobject @m : S >-> X@ in @Set[P]@ by its characteristic morphism @chi_m : X -> Omega@.
triSubToChi ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {s :: Type}
        {okS :: s -> Type}
        {eqS :: TPred prop (TriPair s s)}
        {x :: Type}
        {okX :: x -> Type}
        {eqX :: TPred prop (TriPair x x)}
        {relM :: TPred prop (TriPair s x)}
        {tr1 :: TPred prop (TriPair prop prop)}
        {tr2 :: TPred prop (TriPair prop prop)}
        {imp12 :: TPred prop (TriPair prop prop)}
        {imp21 :: TPred prop (TriPair prop prop)}
        {eqOm :: TPred prop (TriPair prop prop)}
        {imgM :: TPred prop x}
        {eqXX :: TPred prop (TriPair x prop)}
        {img1 :: TPred prop (TriPair x prop)}
        {trC2 :: TPred prop (TriPair x prop)}
        {impC12 :: TPred prop (TriPair x prop)}
        {impC21 :: TPred prop (TriPair x prop)}
        {iffChi :: TPred prop (TriPair x prop)}
        {relChi :: TPred prop (TriPair x prop)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriOmegaSpec prop meetR impR reidxR tr tr1 tr2 imp12 imp21 eqOm ->
    TriSubObj prop ent meetR reidxR exR s okS eqS x okX eqX relM ->
    TriChiSpec prop meetR impR reidxR exR tr s x okS okX eqX relM imgM eqXX img1 trC2 impC12 impC21 iffChi relChi ->
    TriMor prop ent meetR reidxR exR x okX eqX prop (AllOk prop) eqOm relChi
triSubToChi tp omSp (MkTriSubObj morM _) chiSp = triChiMor tp omSp morM chiSp

-- | Recover a subobject @Eq(chi, true . !_X) >-> X@ from any characteristic morphism @chi : X -> Omega@.
triChiToSub ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {eqUnit :: TPred prop (TriPair TriUnit TriUnit)}
        {tr1 :: TPred prop (TriPair prop prop)}
        {tr2 :: TPred prop (TriPair prop prop)}
        {imp12 :: TPred prop (TriPair prop prop)}
        {imp21 :: TPred prop (TriPair prop prop)}
        {eqOm :: TPred prop (TriPair prop prop)}
        {relTrue :: TPred prop (TriPair TriUnit prop)}
        {x :: Type}
        {okX :: x -> Type}
        {eqX :: TPred prop (TriPair x x)}
        {relChi :: TPred prop (TriPair x prop)}
        {bangX :: TPred prop (TriPair x TriUnit)}
        {tb12 :: TPred prop (TriTriple x TriUnit prop)}
        {tb23 :: TPred prop (TriTriple x TriUnit prop)}
        {tbm :: TPred prop (TriTriple x TriUnit prop)}
        {relTrueBang :: TPred prop (TriPair x prop)}
        {fgMeet :: TPred prop (TriPair x prop)}
        {exEq :: TPred prop x}
        {eqDom :: TPred prop (TriPair x x)}
        {eqSub :: TPred prop (TriPair x x)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    IsTop (AllOk (TPred prop (TriPair TriUnit TriUnit))) (ent (TriPair TriUnit TriUnit) (PairOk TriUnit TriUnit (AllOk TriUnit) (AllOk TriUnit))) eqUnit ->
    TriOmegaSpec prop meetR impR reidxR tr tr1 tr2 imp12 imp21 eqOm ->
    reidxR (TriPair TriUnit prop) prop (PairOk TriUnit prop (AllOk TriUnit) (AllOk prop)) (AllOk prop) (SndRel TriUnit prop) tr relTrue ->
    TriMor prop ent meetR reidxR exR x okX eqX prop (AllOk prop) eqOm relChi ->
    reidxR (TriPair x TriUnit) (TriPair x x) (PairOk x TriUnit okX (AllOk TriUnit)) (PairOk x x okX okX) (DiagFstRel x TriUnit) eqX bangX ->
    TriCompSpec prop meetR reidxR exR x TriUnit prop okX (AllOk TriUnit) (AllOk prop) bangX relTrue tb12 tb23 tbm relTrueBang ->
    TriEqObjSpec prop meetR reidxR exR x prop okX (AllOk prop) eqX relChi relTrueBang fgMeet exEq eqDom eqSub ->
    TriSubObj prop ent meetR reidxR exR x okX eqSub x okX eqX eqSub
triChiToSub tp isTopUnit omSp rTrue morChi rBang spTrueBang eqSp =
    let morTrue = triTrueMor tp isTopUnit omSp rTrue
        morBang = triBangMor tp (tmDom morChi) isTopUnit rBang
        morTB = compTriMor tp morTrue morBang spTrueBang
     in MkTriSubObj
            (triEqInclMor tp morChi morTB eqSp)
            (triEqInclIsMono tp morChi morTB eqSp)

-- | Subobject inclusion @m1 <= m2@ implies internal image entailment @img(m1) |- img(m2)@.
triSubLeImpliesImg ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {s1 :: Type}
        {okS1 :: s1 -> Type}
        {eqS1 :: TPred prop (TriPair s1 s1)}
        {s2 :: Type}
        {okS2 :: s2 -> Type}
        {eqS2 :: TPred prop (TriPair s2 s2)}
        {x :: Type}
        {okX :: x -> Type}
        {eqX :: TPred prop (TriPair x x)}
        {relM1 :: TPred prop (TriPair s1 x)}
        {relM2 :: TPred prop (TriPair s2 x)}
        {relH :: TPred prop (TriPair s1 s2)}
        {img1 :: TPred prop x}
        {img2 :: TPred prop x}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriSubLe prop ent meetR reidxR exR s1 okS1 eqS1 s2 okS2 eqS2 x okX eqX relM1 relM2 relH ->
    exR (TriPair s1 x) x (PairOk s1 x okS1 okX) okX (SndRel s1 x) relM1 img1 ->
    exR (TriPair s2 x) x (PairOk s2 x okS2 okX) okX (SndRel s2 x) relM2 img2 ->
    ent x okX img1 img2
triSubLeImpliesImg tp (MkTriSubLe _ comm) eImg1 eImg2 =
    let snd1 = sndSetFun @s1 @x @okS1 @okX
        snd2 = sndSetFun @s2 @x @okS2 @okX
        p13 = proj13SetFun @s1 @s2 @x @okS1 @okS2 @okX
        p23 = proj23SetFun @s1 @s2 @x @okS1 @okS2 @okX
        hp1 = trFiber tp @(TriPair s1 x) @(PairOk s1 x okS1 okX)
        hpT = trFiber tp @(TriTriple s1 s2 x) @(TripleOk s1 s2 x okS1 okS2 okX)
     in case triCompTot tp @s1 @s2 @x @okS1 @okS2 @okX @relH @relM2 of
            MkSome4 sp@(MkTriCompSpec _ _ mrC eC) ->
                case (trReidxTot tp @(TriPair s1 x) @x @(PairOk s1 x okS1 okX) @okX @(SndRel s1 x) @img2 snd1, trReidxTot tp @(TriPair s2 x) @x @(PairOk s2 x okS2 okX) @okX @(SndRel s2 x) @img2 snd2) of
                    (MkSomeTriposPred @s1Img2 rS1Img2, MkSomeTriposPred @s2Img2 rS2Img2) ->
                        case (trReidxTot tp @(TriTriple s1 s2 x) @(TriPair s1 x) @(TripleOk s1 s2 x okS1 okS2 okX) @(PairOk s1 x okS1 okX) @(Proj13Rel s1 s2 x) @s1Img2 p13, trReidxTot tp @(TriTriple s1 s2 x) @(TriPair s2 x) @(TripleOk s1 s2 x okS1 okS2 okX) @(PairOk s2 x okS2 okX) @(Proj23Rel s1 s2 x) @s2Img2 p23) of
                            (MkSomeTriposPred rP13Img, MkSomeTriposPred rP23Img) ->
                                let m2ToImg2 = trExistsAdjFwd tp snd2 eImg2 rS2Img2 (hpRefl (trFiber tp @x @okX) (allOk @img2))
                                    stepT = hpTrans hpT (triMeetR tp mrC) (hpTrans hpT (trReidxMono tp p23 (case sp of MkTriCompSpec _ r23 _ _ -> r23) rP23Img m2ToImg2) (preFwd (triReidxSquare tp p23 snd2 p13 snd1 (MkSetFunExtEq (\_ (MkTriCompRel MkProj23Rel MkSndRel) -> MkTriCompRel MkProj13Rel MkSndRel) (\_ (MkTriCompRel MkProj13Rel MkSndRel) -> MkTriCompRel MkProj23Rel MkSndRel)) rS2Img2 rP23Img rS1Img2 rP13Img)))
                                    m1ToS1Img = hpTrans hp1 (preBwd (comm sp)) (trExistsAdjBwd tp p13 eC rP13Img stepT)
                                 in trExistsAdjBwd tp snd1 eImg1 rS1Img2 (hpTrans hp1 m1ToS1Img (hpRefl hp1 (allOk @s1Img2)))

-- ---------------------------------------------------------------------------
-- 5. Subobject tripos Sub_E of an elementary topos E = Set[P]
-- ---------------------------------------------------------------------------

-- | Graph relation of @x |-> (MkTriUnit, phi x)@ pulling back @true : 1 -> Omega@ along @phi : I -> Omega@.
type TrueGraphRel :: forall (i :: Type) (prop :: Type) -> TPred prop i -> i -> TriPair TriUnit prop -> Type
data TrueGraphRel i prop phi x u where
    MkTrueGraphRel ::
        forall {i :: Type} {prop :: Type} {phi :: TPred prop i} {x :: i}.
        TrueGraphRel i prop phi x (MkTriPair MkTriUnit (phi x))

-- | Total 'SetFun' for @x |-> (MkTriUnit, phi x)@.
trueGraphSetFun ::
    forall (i :: Type) (prop :: Type) (okI :: i -> Type) (phi :: TPred prop i).
    SetFun i (TriPair TriUnit prop) okI (PairOk TriUnit prop (AllOk TriUnit) (AllOk prop)) (TrueGraphRel i prop phi)
trueGraphSetFun =
    MkSetFun
        (\_ -> MkSomeRelOut (MkPairOk MkAllOk MkAllOk) MkTrueGraphRel)
        (\_ MkTrueGraphRel MkTrueGraphRel -> Refl)
        (\_ MkTrueGraphRel -> MkPairOk MkAllOk MkAllOk)

{- | Subobject-classifier entailment for @Sub_E@: @phi |-_{Sub_E} psi@ holds
when pulling back the topos truth morphism @true : 1 -> Omega@ (@relTrue@)
along @<*, phi>@ entails pulling back @true@ along @<*, psi>@.

See Note [Subobject tripos Sub_E and equivalence E[Sub_E] ~= E].
-}
type SubClassEnt ::
    forall {prop :: Type}.
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type) ->
    TPred prop (TriPair TriUnit prop) ->
    forall (i :: Type) ->
    (i -> Type) ->
    TPred prop i ->
    TPred prop i ->
    Type
data SubClassEnt ent reidxR relTrue i okI phi psi where
    MkSubClassEnt ::
        forall
            {prop :: Type}
            {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
            {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
            {relTrue :: TPred prop (TriPair TriUnit prop)}
            {i :: Type}
            {okI :: i -> Type}
            {phi :: TPred prop i}
            {psi :: TPred prop i}.
        ( forall (pPhi :: TPred prop i) (pPsi :: TPred prop i).
          reidxR i (TriPair TriUnit prop) okI (PairOk TriUnit prop (AllOk TriUnit) (AllOk prop)) (TrueGraphRel i prop phi) relTrue pPhi ->
          reidxR i (TriPair TriUnit prop) okI (PairOk TriUnit prop (AllOk TriUnit) (AllOk prop)) (TrueGraphRel i prop psi) relTrue pPsi ->
          ent i okI pPhi pPsi
        ) ->
        SubClassEnt ent reidxR relTrue i okI phi psi

-- | Pulling back @true : 1 -> Omega@ along @<*, phi>@ recovers @phi@ up to bi-entailment.
subTruePullbackEquiv ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {relTrue :: TPred prop (TriPair TriUnit prop)}
        {i :: Type}
        {okI :: i -> Type}
        {phi :: TPred prop i}
        {pPhi :: TPred prop i}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    reidxR (TriPair TriUnit prop) prop (PairOk TriUnit prop (AllOk TriUnit) (AllOk prop)) (AllOk prop) (SndRel TriUnit prop) tr relTrue ->
    reidxR i (TriPair TriUnit prop) okI (PairOk TriUnit prop (AllOk TriUnit) (AllOk prop)) (TrueGraphRel i prop phi) relTrue pPhi ->
    PreEquiv (ent i okI) pPhi phi
subTruePullbackEquiv tp rTrue rGraph =
    let hpI = trFiber tp @i @okI
        tg = trueGraphSetFun @i @prop @okI @phi
        sndUP = sndSetFun @TriUnit @prop @(AllOk TriUnit) @(AllOk prop)
        chiF = chiSetFun @prop @i @okI @phi
     in case trReidxTot tp @i @prop @okI @(AllOk prop) @(ChiRel prop i phi) @tr chiF of
            MkSomeTriposPred rChi ->
                let eqComp =
                        triReidxCompExt
                            tp
                            tg
                            sndUP
                            chiF
                            (MkSetFunExtEq (\_ MkChiRel -> MkTriCompRel MkTrueGraphRel MkSndRel) (\_ (MkTriCompRel MkTrueGraphRel MkSndRel) -> MkChiRel))
                            rTrue
                            rGraph
                            rChi
                 in preEquivTrans hpI (preEquivSym eqComp) (trGeneric tp rChi)

-- | Convert a @Sub_E@ entailment back to base entailment in @P@.
subEntToBase ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {relTrue :: TPred prop (TriPair TriUnit prop)}
        {i :: Type}
        {okI :: i -> Type}
        {phi :: TPred prop i}
        {psi :: TPred prop i}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    reidxR (TriPair TriUnit prop) prop (PairOk TriUnit prop (AllOk TriUnit) (AllOk prop)) (AllOk prop) (SndRel TriUnit prop) tr relTrue ->
    SubClassEnt ent reidxR relTrue i okI phi psi ->
    ent i okI phi psi
subEntToBase tp rTrue (MkSubClassEnt f) =
    let hpI = trFiber tp @i @okI
        tgPhi = trueGraphSetFun @i @prop @okI @phi
        tgPsi = trueGraphSetFun @i @prop @okI @psi
     in case (trReidxTot tp @i @(TriPair TriUnit prop) @okI @(PairOk TriUnit prop (AllOk TriUnit) (AllOk prop)) @(TrueGraphRel i prop phi) @relTrue tgPhi, trReidxTot tp @i @(TriPair TriUnit prop) @okI @(PairOk TriUnit prop (AllOk TriUnit) (AllOk prop)) @(TrueGraphRel i prop psi) @relTrue tgPsi) of
            (MkSomeTriposPred rPhi, MkSomeTriposPred rPsi) ->
                let eqPhi = subTruePullbackEquiv tp rTrue rPhi
                    eqPsi = subTruePullbackEquiv tp rTrue rPsi
                 in hpTrans hpI (preBwd eqPhi) (hpTrans hpI (f rPhi rPsi) (preFwd eqPsi))

-- | Lift a base entailment in @P@ to a @Sub_E@ entailment via pullback of @true : 1 -> Omega@.
baseToSubEnt ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {relTrue :: TPred prop (TriPair TriUnit prop)}
        {i :: Type}
        {okI :: i -> Type}
        {phi :: TPred prop i}
        {psi :: TPred prop i}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    reidxR (TriPair TriUnit prop) prop (PairOk TriUnit prop (AllOk TriUnit) (AllOk prop)) (AllOk prop) (SndRel TriUnit prop) tr relTrue ->
    ent i okI phi psi ->
    SubClassEnt ent reidxR relTrue i okI phi psi
baseToSubEnt tp rTrue e =
    let hpI = trFiber tp @i @okI
     in MkSubClassEnt $ \rPhi rPsi ->
            let eqPhi = subTruePullbackEquiv tp rTrue rPhi
                eqPsi = subTruePullbackEquiv tp rTrue rPsi
             in hpTrans hpI (preFwd eqPhi) (hpTrans hpI e (preBwd eqPsi))

-- | Lift a 'PreEquiv' from @P@ to @Sub_E@.
baseToSubEquiv ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {relTrue :: TPred prop (TriPair TriUnit prop)}
        {i :: Type}
        {okI :: i -> Type}
        {phi :: TPred prop i}
        {psi :: TPred prop i}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    reidxR (TriPair TriUnit prop) prop (PairOk TriUnit prop (AllOk TriUnit) (AllOk prop)) (AllOk prop) (SndRel TriUnit prop) tr relTrue ->
    PreEquiv (ent i okI) phi psi ->
    PreEquiv (SubClassEnt ent reidxR relTrue i okI) phi psi
baseToSubEquiv tp rTrue (MkPreEquiv fwd bwd) =
    MkPreEquiv (baseToSubEnt tp rTrue fwd) (baseToSubEnt tp rTrue bwd)

-- | Lift an 'IsImp' witness between @P@ and @Sub_E@.
baseToSubIsImp ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {relTrue :: TPred prop (TriPair TriUnit prop)}
        {i :: Type}
        {okI :: i -> Type}
        {p :: TPred prop i}
        {q :: TPred prop i}
        {h :: TPred prop i}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    reidxR (TriPair TriUnit prop) prop (PairOk TriUnit prop (AllOk TriUnit) (AllOk prop)) (AllOk prop) (SndRel TriUnit prop) tr relTrue ->
    IsImp (AllOk (TPred prop i)) (ent i okI) (meetR i okI) p q h ->
    IsImp (AllOk (TPred prop i)) (SubClassEnt ent reidxR relTrue i okI) (meetR i okI) p q h
baseToSubIsImp tp rTrue (MkIsImp elim intro) =
    MkIsImp
        (\oz zH zP -> baseToSubEnt tp rTrue (elim oz (subEntToBase tp rTrue zH) (subEntToBase tp rTrue zP)))
        (\oz om mr mQ -> baseToSubEnt tp rTrue (intro oz om mr (subEntToBase tp rTrue mQ)))

-- | Lower an 'IsImp' witness from @Sub_E@ back to @P@.
subToBaseIsImp ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {relTrue :: TPred prop (TriPair TriUnit prop)}
        {i :: Type}
        {okI :: i -> Type}
        {p :: TPred prop i}
        {q :: TPred prop i}
        {h :: TPred prop i}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    reidxR (TriPair TriUnit prop) prop (PairOk TriUnit prop (AllOk TriUnit) (AllOk prop)) (AllOk prop) (SndRel TriUnit prop) tr relTrue ->
    IsImp (AllOk (TPred prop i)) (SubClassEnt ent reidxR relTrue i okI) (meetR i okI) p q h ->
    IsImp (AllOk (TPred prop i)) (ent i okI) (meetR i okI) p q h
subToBaseIsImp tp rTrue (MkIsImp elim intro) =
    MkIsImp
        (\oz zH zP -> subEntToBase tp rTrue (elim oz (baseToSubEnt tp rTrue zH) (baseToSubEnt tp rTrue zP)))
        (\oz om mr mQ -> subEntToBase tp rTrue (intro oz om mr (baseToSubEnt tp rTrue mQ)))

{- | The subobject tripos @Sub_E@ of any elementary topos @E = Set[P]@ ('TriposTopos'),
with entailment classified by @true : 1 -> Omega@ (@relTrue@).
-}
toposSubTripos ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {curryR :: forall (x :: Type) (z :: Type) -> TPred prop (TriPair x z) -> z -> TPred prop x -> Type}
        {relTrue :: TPred prop (TriPair TriUnit prop)}.
    TriposTopos prop ent meetR impR reidxR exR allR tr curryR ->
    reidxR (TriPair TriUnit prop) prop (PairOk TriUnit prop (AllOk TriUnit) (AllOk prop)) (AllOk prop) (SndRel TriUnit prop) tr relTrue ->
    Tripos prop (SubClassEnt ent reidxR relTrue) meetR impR reidxR exR allR tr
toposSubTripos topos rTrue =
    let tp = ttTripos topos
     in MkTripos
            { trFiber =
                MkHeytingPreorder
                    { hpRefl = \ox -> baseToSubEnt tp rTrue (hpRefl (trFiber tp) ox)
                    , hpTrans = \e1 e2 -> baseToSubEnt tp rTrue (hpTrans (trFiber tp) (subEntToBase tp rTrue e1) (subEntToBase tp rTrue e2))
                    , hpTop = case hpTop (trFiber tp) of
                        MkSomeTop ot (MkIsTop fTop) ->
                            MkSomeTop ot (MkIsTop (\oz -> baseToSubEnt tp rTrue (fTop oz)))
                    , hpBot = case hpBot (trFiber tp) of
                        MkSomeBot ob (MkIsBot fBot) ->
                            MkSomeBot ob (MkIsBot (\oz -> baseToSubEnt tp rTrue (fBot oz)))
                    , hpMeet = \ox oy -> case hpMeet (trFiber tp) ox oy of
                        MkSomeMeet om mr (MkIsMeet pl pr u) ->
                            MkSomeMeet om mr (MkIsMeet (baseToSubEnt tp rTrue pl) (baseToSubEnt tp rTrue pr) (\oz zx zy -> baseToSubEnt tp rTrue (u oz (subEntToBase tp rTrue zx) (subEntToBase tp rTrue zy))))
                    , hpMeetSpec = \mr -> case hpMeetSpec (trFiber tp) mr of
                        MkIsMeet pl pr u ->
                            MkIsMeet (baseToSubEnt tp rTrue pl) (baseToSubEnt tp rTrue pr) (\oz zx zy -> baseToSubEnt tp rTrue (u oz (subEntToBase tp rTrue zx) (subEntToBase tp rTrue zy)))
                    , hpJoin = \ox oy -> case hpJoin (trFiber tp) ox oy of
                        MkSomeJoin oj (MkIsJoin il ir u) ->
                            MkSomeJoin oj (MkIsJoin (baseToSubEnt tp rTrue il) (baseToSubEnt tp rTrue ir) (\oz xz yz -> baseToSubEnt tp rTrue (u oz (subEntToBase tp rTrue xz) (subEntToBase tp rTrue yz))))
                    , hpImp = hpImp (trFiber tp)
                    , hpImpSpec = \ir -> baseToSubIsImp tp rTrue (hpImpSpec (trFiber tp) ir)
                    }
            , trReidxTot = trReidxTot tp
            , trReidxMono = \sf r1 r2 e -> baseToSubEnt tp rTrue (trReidxMono tp sf r1 r2 (subEntToBase tp rTrue e))
            , trReidxId = \r -> baseToSubEquiv tp rTrue (trReidxId tp r)
            , trReidxComp = \g f rG rF rGF -> baseToSubEquiv tp rTrue (trReidxComp tp g f rG rF rGF)
            , trReidxPreservesImp = \sf isImp rP rQ rH ->
                baseToSubIsImp tp rTrue (trReidxPreservesImp tp sf (subToBaseIsImp tp rTrue isImp) rP rQ rH)
            , trExistsTot = trExistsTot tp
            , trExistsAdjFwd = \sf e r h -> baseToSubEnt tp rTrue (trExistsAdjFwd tp sf e r (subEntToBase tp rTrue h))
            , trExistsAdjBwd = \sf e r k -> baseToSubEnt tp rTrue (trExistsAdjBwd tp sf e r (subEntToBase tp rTrue k))
            , trForallTot = trForallTot tp
            , trForallAdjFwd = \sf a r h -> baseToSubEnt tp rTrue (trForallAdjFwd tp sf a r (subEntToBase tp rTrue h))
            , trForallAdjBwd = \sf a r k -> baseToSubEnt tp rTrue (trForallAdjBwd tp sf a r (subEntToBase tp rTrue k))
            , trBCExists = \pb r1 e2 eF rG -> baseToSubEquiv tp rTrue (trBCExists tp pb r1 e2 eF rG)
            , trBCForall = \pb r1 a2 aF rG -> baseToSubEquiv tp rTrue (trBCForall tp pb r1 a2 aF rG)
            , trGeneric = \rChi -> baseToSubEquiv tp rTrue (trGeneric tp rChi)
            }

-- | Lift 'HasPowerCarrier' from @E = Set[P]@ to its subobject tripos @Sub_E@.
toposSubPowerCarrier ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {curryR :: forall (x :: Type) (z :: Type) -> TPred prop (TriPair x z) -> z -> TPred prop x -> Type}
        {relTrue :: TPred prop (TriPair TriUnit prop)}.
    TriposTopos prop ent meetR impR reidxR exR allR tr curryR ->
    reidxR (TriPair TriUnit prop) prop (PairOk TriUnit prop (AllOk TriUnit) (AllOk prop)) (AllOk prop) (SndRel TriUnit prop) tr relTrue ->
    HasPowerCarrier prop (SubClassEnt ent reidxR relTrue) meetR impR reidxR exR allR tr curryR
toposSubPowerCarrier topos rTrue =
    let tp = ttTripos topos
        pc = ttPowerCarrier topos
     in MkHasPowerCarrier
            { pcCurryFun = pcCurryFun pc
            , pcBeta = \rEv rLhs ->
                baseToSubEquiv tp rTrue (pcBeta pc rEv rLhs)
            }

-- | Elementary topos @E[Sub_E] = Set[Sub_E]@ built from the subobject tripos @Sub_E@.
toposSubTopos ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {curryR :: forall (x :: Type) (z :: Type) -> TPred prop (TriPair x z) -> z -> TPred prop x -> Type}
        {relTrue :: TPred prop (TriPair TriUnit prop)}.
    TriposTopos prop ent meetR impR reidxR exR allR tr curryR ->
    reidxR (TriPair TriUnit prop) prop (PairOk TriUnit prop (AllOk TriUnit) (AllOk prop)) (AllOk prop) (SndRel TriUnit prop) tr relTrue ->
    TriposTopos prop (SubClassEnt ent reidxR relTrue) meetR impR reidxR exR allR tr curryR
toposSubTopos topos rTrue =
    triposToTopos (toposSubTripos topos rTrue) (toposSubPowerCarrier topos rTrue)

-- | Locally cartesian closed structure on @E[Sub_E] = Set[Sub_E]@.
toposSubLCCC ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {curryR :: forall (x :: Type) (z :: Type) -> TPred prop (TriPair x z) -> z -> TPred prop x -> Type}
        {relTrue :: TPred prop (TriPair TriUnit prop)}.
    TriposTopos prop ent meetR impR reidxR exR allR tr curryR ->
    reidxR (TriPair TriUnit prop) prop (PairOk TriUnit prop (AllOk TriUnit) (AllOk prop)) (AllOk prop) (SndRel TriUnit prop) tr relTrue ->
    TriposLCCC prop (SubClassEnt ent reidxR relTrue) meetR impR reidxR exR allR tr curryR
toposSubLCCC topos rTrue =
    triposToLCCC (toposSubTripos topos rTrue) (toposSubPowerCarrier topos rTrue)

-- ---------------------------------------------------------------------------
-- 6. Categorical equivalence E[Sub_E] ~= E
-- ---------------------------------------------------------------------------

-- | Isomorphism between two objects @(X, eqX)@ and @(Y, eqY)@ in @Set[P]@.
type TriCatIso ::
    forall (prop :: Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type) ->
    forall (x :: Type) ->
    (x -> Type) ->
    TPred prop (TriPair x x) ->
    forall (y :: Type) ->
    (y -> Type) ->
    TPred prop (TriPair y y) ->
    TPred prop (TriPair x y) ->
    TPred prop (TriPair y x) ->
    Type
data TriCatIso prop ent meetR reidxR exR x okX eqX y okY eqY relF relG where
    MkTriCatIso ::
        forall
            {prop :: Type}
            {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
            {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
            {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
            {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
            {x :: Type}
            {okX :: x -> Type}
            {eqX :: TPred prop (TriPair x x)}
            {y :: Type}
            {okY :: y -> Type}
            {eqY :: TPred prop (TriPair y y)}
            {relF :: TPred prop (TriPair x y)}
            {relG :: TPred prop (TriPair y x)}.
        { tciFwd :: TriMor prop ent meetR reidxR exR x okX eqX y okY eqY relF
        , tciBwd :: TriMor prop ent meetR reidxR exR y okY eqY x okX eqX relG
        , tciLeft ::
            forall
                {c12 :: TPred prop (TriTriple x y x)}
                {c23 :: TPred prop (TriTriple x y x)}
                {cm :: TPred prop (TriTriple x y x)}
                {gf :: TPred prop (TriPair x x)}.
            TriCompSpec prop meetR reidxR exR x y x okX okY okX relF relG c12 c23 cm gf ->
            TriMorEq prop ent x okX x okX gf eqX
        , tciRight ::
            forall
                {c12 :: TPred prop (TriTriple y x y)}
                {c23 :: TPred prop (TriTriple y x y)}
                {cm :: TPred prop (TriTriple y x y)}
                {fg :: TPred prop (TriPair y y)}.
            TriCompSpec prop meetR reidxR exR y x y okY okX okY relG relF c12 c23 cm fg ->
            TriMorEq prop ent y okY y okY fg eqY
        } ->
        TriCatIso prop ent meetR reidxR exR x okX eqX y okY eqY relF relG

-- | Functor @F : E -> E[Sub_E]@ on objects.
subEquivFObj ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {relTrue :: TPred prop (TriPair TriUnit prop)}
        {x :: Type}
        {okX :: x -> Type}
        {eqX :: TPred prop (TriPair x x)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    reidxR (TriPair TriUnit prop) prop (PairOk TriUnit prop (AllOk TriUnit) (AllOk prop)) (AllOk prop) (SndRel TriUnit prop) tr relTrue ->
    TriObj prop ent meetR reidxR x okX eqX ->
    TriObj prop (SubClassEnt ent reidxR relTrue) meetR reidxR x okX eqX
subEquivFObj tp rTrue (MkTriObj sym trns) =
    MkTriObj
        (\rSw -> baseToSubEnt tp rTrue (sym rSw))
        (\r12 r23 r13 mr -> baseToSubEnt tp rTrue (trns r12 r23 r13 mr))

-- | Functor @F : E -> E[Sub_E]@ on morphisms.
subEquivFMor ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {relTrue :: TPred prop (TriPair TriUnit prop)}
        {x :: Type}
        {okX :: x -> Type}
        {eqX :: TPred prop (TriPair x x)}
        {y :: Type}
        {okY :: y -> Type}
        {eqY :: TPred prop (TriPair y y)}
        {relF :: TPred prop (TriPair x y)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    reidxR (TriPair TriUnit prop) prop (PairOk TriUnit prop (AllOk TriUnit) (AllOk prop)) (AllOk prop) (SndRel TriUnit prop) tr relTrue ->
    TriMor prop ent meetR reidxR exR x okX eqX y okY eqY relF ->
    TriMor prop (SubClassEnt ent reidxR relTrue) meetR reidxR exR x okX eqX y okY eqY relF
subEquivFMor tp rTrue (MkTriMor dom cod stL stR exL exR' sv tot) =
    MkTriMor
        (subEquivFObj tp rTrue dom)
        (subEquivFObj tp rTrue cod)
        (\r -> baseToSubEnt tp rTrue (stL r))
        (\r -> baseToSubEnt tp rTrue (stR r))
        (\r1 r2 r3 mr -> baseToSubEnt tp rTrue (exL r1 r2 r3 mr))
        (\r1 r2 r3 mr -> baseToSubEnt tp rTrue (exR' r1 r2 r3 mr))
        (\r1 r2 r3 mr -> baseToSubEnt tp rTrue (sv r1 r2 r3 mr))
        (\r e -> baseToSubEnt tp rTrue (tot r e))

-- | @F@ preserves identities.
subEquivFId ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {relTrue :: TPred prop (TriPair TriUnit prop)}
        {x :: Type}
        {okX :: x -> Type}
        {eqX :: TPred prop (TriPair x x)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    reidxR (TriPair TriUnit prop) prop (PairOk TriUnit prop (AllOk TriUnit) (AllOk prop)) (AllOk prop) (SndRel TriUnit prop) tr relTrue ->
    TriMorEq prop (SubClassEnt ent reidxR relTrue) x okX x okX eqX eqX
subEquivFId tp rTrue =
    baseToSubEquiv tp rTrue (triMorEqRefl tp)

-- | @F@ preserves composition.
subEquivFComp ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {relTrue :: TPred prop (TriPair TriUnit prop)}
        {x :: Type}
        {okX :: x -> Type}
        {y :: Type}
        {okY :: y -> Type}
        {z :: Type}
        {okZ :: z -> Type}
        {relF :: TPred prop (TriPair x y)}
        {relG :: TPred prop (TriPair y z)}
        {a12 :: TPred prop (TriTriple x y z)}
        {a23 :: TPred prop (TriTriple x y z)}
        {am :: TPred prop (TriTriple x y z)}
        {gf1 :: TPred prop (TriPair x z)}
        {b12 :: TPred prop (TriTriple x y z)}
        {b23 :: TPred prop (TriTriple x y z)}
        {bm :: TPred prop (TriTriple x y z)}
        {gf2 :: TPred prop (TriPair x z)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    reidxR (TriPair TriUnit prop) prop (PairOk TriUnit prop (AllOk TriUnit) (AllOk prop)) (AllOk prop) (SndRel TriUnit prop) tr relTrue ->
    TriCompSpec prop meetR reidxR exR x y z okX okY okZ relF relG a12 a23 am gf1 ->
    TriCompSpec prop meetR reidxR exR x y z okX okY okZ relF relG b12 b23 bm gf2 ->
    TriMorEq prop (SubClassEnt ent reidxR relTrue) x okX z okZ gf1 gf2
subEquivFComp tp rTrue sp1 sp2 =
    baseToSubEquiv tp rTrue (triCompCong tp sp1 sp2 (triMorEqRefl tp) (triMorEqRefl tp))

-- | @F@ preserves morphism equality.
subEquivFPreservesEq ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {relTrue :: TPred prop (TriPair TriUnit prop)}
        {x :: Type}
        {okX :: x -> Type}
        {y :: Type}
        {okY :: y -> Type}
        {relF :: TPred prop (TriPair x y)}
        {relG :: TPred prop (TriPair x y)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    reidxR (TriPair TriUnit prop) prop (PairOk TriUnit prop (AllOk TriUnit) (AllOk prop)) (AllOk prop) (SndRel TriUnit prop) tr relTrue ->
    TriMorEq prop ent x okX y okY relF relG ->
    TriMorEq prop (SubClassEnt ent reidxR relTrue) x okX y okY relF relG
subEquivFPreservesEq = baseToSubEquiv

-- | @F@ reflects morphism equality (faithfulness).
subEquivFReflectsEq ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {relTrue :: TPred prop (TriPair TriUnit prop)}
        {x :: Type}
        {okX :: x -> Type}
        {y :: Type}
        {okY :: y -> Type}
        {relF :: TPred prop (TriPair x y)}
        {relG :: TPred prop (TriPair x y)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    reidxR (TriPair TriUnit prop) prop (PairOk TriUnit prop (AllOk TriUnit) (AllOk prop)) (AllOk prop) (SndRel TriUnit prop) tr relTrue ->
    TriMorEq prop (SubClassEnt ent reidxR relTrue) x okX y okY relF relG ->
    TriMorEq prop ent x okX y okY relF relG
subEquivFReflectsEq tp rTrue (MkPreEquiv fwd bwd) =
    MkPreEquiv (subEntToBase tp rTrue fwd) (subEntToBase tp rTrue bwd)

-- | Functor @G : E[Sub_E] -> E@ on objects.
subEquivGObj ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {relTrue :: TPred prop (TriPair TriUnit prop)}
        {x :: Type}
        {okX :: x -> Type}
        {eqX :: TPred prop (TriPair x x)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    reidxR (TriPair TriUnit prop) prop (PairOk TriUnit prop (AllOk TriUnit) (AllOk prop)) (AllOk prop) (SndRel TriUnit prop) tr relTrue ->
    TriObj prop (SubClassEnt ent reidxR relTrue) meetR reidxR x okX eqX ->
    TriObj prop ent meetR reidxR x okX eqX
subEquivGObj tp rTrue (MkTriObj sym trns) =
    MkTriObj
        (\rSw -> subEntToBase tp rTrue (sym rSw))
        (\r12 r23 r13 mr -> subEntToBase tp rTrue (trns r12 r23 r13 mr))

-- | Functor @G : E[Sub_E] -> E@ on morphisms.
subEquivGMor ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {relTrue :: TPred prop (TriPair TriUnit prop)}
        {x :: Type}
        {okX :: x -> Type}
        {eqX :: TPred prop (TriPair x x)}
        {y :: Type}
        {okY :: y -> Type}
        {eqY :: TPred prop (TriPair y y)}
        {relF :: TPred prop (TriPair x y)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    reidxR (TriPair TriUnit prop) prop (PairOk TriUnit prop (AllOk TriUnit) (AllOk prop)) (AllOk prop) (SndRel TriUnit prop) tr relTrue ->
    TriMor prop (SubClassEnt ent reidxR relTrue) meetR reidxR exR x okX eqX y okY eqY relF ->
    TriMor prop ent meetR reidxR exR x okX eqX y okY eqY relF
subEquivGMor tp rTrue (MkTriMor dom cod stL stR exL exR' sv tot) =
    MkTriMor
        (subEquivGObj tp rTrue dom)
        (subEquivGObj tp rTrue cod)
        (\r -> subEntToBase tp rTrue (stL r))
        (\r -> subEntToBase tp rTrue (stR r))
        (\r1 r2 r3 mr -> subEntToBase tp rTrue (exL r1 r2 r3 mr))
        (\r1 r2 r3 mr -> subEntToBase tp rTrue (exR' r1 r2 r3 mr))
        (\r1 r2 r3 mr -> subEntToBase tp rTrue (sv r1 r2 r3 mr))
        (\r e -> subEntToBase tp rTrue (tot r e))

-- | @G@ preserves identities.
subEquivGId ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {x :: Type}
        {okX :: x -> Type}
        {eqX :: TPred prop (TriPair x x)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMorEq prop ent x okX x okX eqX eqX
subEquivGId tp = triMorEqRefl tp

-- | @G@ preserves composition.
subEquivGComp ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {x :: Type}
        {okX :: x -> Type}
        {y :: Type}
        {okY :: y -> Type}
        {z :: Type}
        {okZ :: z -> Type}
        {relF :: TPred prop (TriPair x y)}
        {relG :: TPred prop (TriPair y z)}
        {a12 :: TPred prop (TriTriple x y z)}
        {a23 :: TPred prop (TriTriple x y z)}
        {am :: TPred prop (TriTriple x y z)}
        {gf1 :: TPred prop (TriPair x z)}
        {b12 :: TPred prop (TriTriple x y z)}
        {b23 :: TPred prop (TriTriple x y z)}
        {bm :: TPred prop (TriTriple x y z)}
        {gf2 :: TPred prop (TriPair x z)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriCompSpec prop meetR reidxR exR x y z okX okY okZ relF relG a12 a23 am gf1 ->
    TriCompSpec prop meetR reidxR exR x y z okX okY okZ relF relG b12 b23 bm gf2 ->
    TriMorEq prop ent x okX z okZ gf1 gf2
subEquivGComp tp sp1 sp2 =
    triCompCong tp sp1 sp2 (triMorEqRefl tp) (triMorEqRefl tp)

-- | @G@ preserves morphism equality.
subEquivGPreservesEq ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {relTrue :: TPred prop (TriPair TriUnit prop)}
        {x :: Type}
        {okX :: x -> Type}
        {y :: Type}
        {okY :: y -> Type}
        {relF :: TPred prop (TriPair x y)}
        {relG :: TPred prop (TriPair x y)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    reidxR (TriPair TriUnit prop) prop (PairOk TriUnit prop (AllOk TriUnit) (AllOk prop)) (AllOk prop) (SndRel TriUnit prop) tr relTrue ->
    TriMorEq prop (SubClassEnt ent reidxR relTrue) x okX y okY relF relG ->
    TriMorEq prop ent x okX y okY relF relG
subEquivGPreservesEq = subEquivFReflectsEq

-- | @G@ reflects morphism equality (faithfulness).
subEquivGReflectsEq ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {relTrue :: TPred prop (TriPair TriUnit prop)}
        {x :: Type}
        {okX :: x -> Type}
        {y :: Type}
        {okY :: y -> Type}
        {relF :: TPred prop (TriPair x y)}
        {relG :: TPred prop (TriPair x y)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    reidxR (TriPair TriUnit prop) prop (PairOk TriUnit prop (AllOk TriUnit) (AllOk prop)) (AllOk prop) (SndRel TriUnit prop) tr relTrue ->
    TriMorEq prop ent x okX y okY relF relG ->
    TriMorEq prop (SubClassEnt ent reidxR relTrue) x okX y okY relF relG
subEquivGReflectsEq = baseToSubEquiv

-- | Unit isomorphism @G(F(X)) ~= X@ in @E = Set[P]@.
subEquivUnit ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {relTrue :: TPred prop (TriPair TriUnit prop)}
        {x :: Type}
        {okX :: x -> Type}
        {eqX :: TPred prop (TriPair x x)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    reidxR (TriPair TriUnit prop) prop (PairOk TriUnit prop (AllOk TriUnit) (AllOk prop)) (AllOk prop) (SndRel TriUnit prop) tr relTrue ->
    TriObj prop ent meetR reidxR x okX eqX ->
    TriCatIso prop ent meetR reidxR exR x okX eqX x okX eqX eqX eqX
subEquivUnit tp rTrue objX =
    let objGF = subEquivGObj tp rTrue (subEquivFObj tp rTrue objX)
        morId = idTriMor tp objX
        morFwd =
            MkTriMor
                { tmDom = objGF
                , tmCod = objX
                , tmStrictL = tmStrictL morId
                , tmStrictR = tmStrictR morId
                , tmExtL = tmExtL morId
                , tmExtR = tmExtR morId
                , tmSingleVal = tmSingleVal morId
                , tmTotal = tmTotal morId
                }
        morBwd =
            MkTriMor
                { tmDom = objX
                , tmCod = objGF
                , tmStrictL = tmStrictL morId
                , tmStrictR = tmStrictR morId
                , tmExtL = tmExtL morId
                , tmExtR = tmExtR morId
                , tmSingleVal = tmSingleVal morId
                , tmTotal = tmTotal morId
                }
     in MkTriCatIso
            { tciFwd = morFwd
            , tciBwd = morBwd
            , tciLeft = \sp -> triIdLeft tp morFwd sp
            , tciRight = \sp -> triIdLeft tp morBwd sp
            }

-- | Naturality of the unit isomorphism @eta : G . F => Id_E@.
subEquivUnitNat ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {x :: Type}
        {okX :: x -> Type}
        {eqX :: TPred prop (TriPair x x)}
        {y :: Type}
        {okY :: y -> Type}
        {eqY :: TPred prop (TriPair y y)}
        {relF :: TPred prop (TriPair x y)}
        {l12 :: TPred prop (TriTriple x y y)}
        {l23 :: TPred prop (TriTriple x y y)}
        {lm :: TPred prop (TriTriple x y y)}
        {lhs :: TPred prop (TriPair x y)}
        {r12 :: TPred prop (TriTriple x x y)}
        {r23 :: TPred prop (TriTriple x x y)}
        {rm :: TPred prop (TriTriple x x y)}
        {rhs :: TPred prop (TriPair x y)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMor prop ent meetR reidxR exR x okX eqX y okY eqY relF ->
    TriCompSpec prop meetR reidxR exR x y y okX okY okY relF eqY l12 l23 lm lhs ->
    TriCompSpec prop meetR reidxR exR x x y okX okX okY eqX relF r12 r23 rm rhs ->
    TriMorEq prop ent x okX y okY lhs rhs
subEquivUnitNat tp morF spL spR =
    triMorEqTrans tp (triIdLeft tp morF spL) (triMorEqSym (triIdRight tp morF spR))

-- | Counit isomorphism @F(G(Y)) ~= Y@ in @E[Sub_E] = Set[Sub_E]@.
subEquivCounit ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {curryR :: forall (x :: Type) (z :: Type) -> TPred prop (TriPair x z) -> z -> TPred prop x -> Type}
        {relTrue :: TPred prop (TriPair TriUnit prop)}
        {y :: Type}
        {okY :: y -> Type}
        {eqY :: TPred prop (TriPair y y)}.
    TriposTopos prop ent meetR impR reidxR exR allR tr curryR ->
    reidxR (TriPair TriUnit prop) prop (PairOk TriUnit prop (AllOk TriUnit) (AllOk prop)) (AllOk prop) (SndRel TriUnit prop) tr relTrue ->
    TriObj prop (SubClassEnt ent reidxR relTrue) meetR reidxR y okY eqY ->
    TriCatIso prop (SubClassEnt ent reidxR relTrue) meetR reidxR exR y okY eqY y okY eqY eqY eqY
subEquivCounit topos rTrue objY =
    let tp = ttTripos topos
        subTp = toposSubTripos topos rTrue
        objFG = subEquivFObj tp rTrue (subEquivGObj tp rTrue objY)
        morId = idTriMor subTp objY
        morFwd =
            MkTriMor
                { tmDom = objFG
                , tmCod = objY
                , tmStrictL = tmStrictL morId
                , tmStrictR = tmStrictR morId
                , tmExtL = tmExtL morId
                , tmExtR = tmExtR morId
                , tmSingleVal = tmSingleVal morId
                , tmTotal = tmTotal morId
                }
        morBwd =
            MkTriMor
                { tmDom = objY
                , tmCod = objFG
                , tmStrictL = tmStrictL morId
                , tmStrictR = tmStrictR morId
                , tmExtL = tmExtL morId
                , tmExtR = tmExtR morId
                , tmSingleVal = tmSingleVal morId
                , tmTotal = tmTotal morId
                }
     in MkTriCatIso
            { tciFwd = morFwd
            , tciBwd = morBwd
            , tciLeft = \sp -> triIdLeft subTp morFwd sp
            , tciRight = \sp -> triIdLeft subTp morBwd sp
            }

-- | Naturality of the counit isomorphism @eps : F . G => Id_{E[Sub_E]}@.
subEquivCounitNat ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {curryR :: forall (x :: Type) (z :: Type) -> TPred prop (TriPair x z) -> z -> TPred prop x -> Type}
        {relTrue :: TPred prop (TriPair TriUnit prop)}
        {x :: Type}
        {okX :: x -> Type}
        {eqX :: TPred prop (TriPair x x)}
        {y :: Type}
        {okY :: y -> Type}
        {eqY :: TPred prop (TriPair y y)}
        {relF :: TPred prop (TriPair x y)}
        {l12 :: TPred prop (TriTriple x y y)}
        {l23 :: TPred prop (TriTriple x y y)}
        {lm :: TPred prop (TriTriple x y y)}
        {lhs :: TPred prop (TriPair x y)}
        {r12 :: TPred prop (TriTriple x x y)}
        {r23 :: TPred prop (TriTriple x x y)}
        {rm :: TPred prop (TriTriple x x y)}
        {rhs :: TPred prop (TriPair x y)}.
    TriposTopos prop ent meetR impR reidxR exR allR tr curryR ->
    reidxR (TriPair TriUnit prop) prop (PairOk TriUnit prop (AllOk TriUnit) (AllOk prop)) (AllOk prop) (SndRel TriUnit prop) tr relTrue ->
    TriMor prop (SubClassEnt ent reidxR relTrue) meetR reidxR exR x okX eqX y okY eqY relF ->
    TriCompSpec prop meetR reidxR exR x y y okX okY okY relF eqY l12 l23 lm lhs ->
    TriCompSpec prop meetR reidxR exR x x y okX okX okY eqX relF r12 r23 rm rhs ->
    TriMorEq prop (SubClassEnt ent reidxR relTrue) x okX y okY lhs rhs
subEquivCounitNat topos rTrue morF spL spR =
    let subTp = toposSubTripos topos rTrue
     in triMorEqTrans subTp (triIdLeft subTp morF spL) (triMorEqSym (triIdRight subTp morF spR))

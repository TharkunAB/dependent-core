{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Wall -Werror -Werror=incomplete-patterns #-}

{- | Locally cartesian closed structure of the category of assemblies @Asm(A)@
over any total combinatory algebra ('IsCombinatoryAlgebra'):

  * Erased-carrier assemblies ('AsmSet', 'AsmSetMor', 'AsmSetMorEq') with
    full faithful embedding from retained-carrier 'Assembly'
    ('assemblyToAsmSet', 'asmMorToSetMor') and embedding into @RT(A)@
    ('asmSetToRTObj').
  * Slice categories @Asm(A) / I@ ('AsmSliceObj', 'AsmSliceMor',
    'AsmSliceMorEq', 'AsmSliceIso') and category laws.
  * Pullback / reindexing functor @f* : Asm(A) / J -> Asm(A) / I@ along any
    tracked map @f : I -> J@ ('asmPbObj', 'asmReidxObj', 'asmReidxMor',
    'asmReidxId', 'asmReidxComp', 'asmReidxCong').
  * Left adjoint @Sigma_f -| f*@ ('asmSigmaObj', 'asmSigmaMor',
    'asmSigmaUnit', 'asmSigmaCounit', 'asmSigmaTranspose', naturality,
    beta/eta, and triangle identities).
  * Right adjoint @f* -| Pi_f@ for arbitrary assemblies ('asmPiObj',
    'asmPiMor', 'asmPiEval', 'asmPiLam', 'asmPiBeta', 'asmPiEta',
    'asmPiLamCong', 'asmPiUnit', naturality, and triangle identities).
  * Beck-Chevalley isomorphisms on pullback squares for both @Sigma@
    ('asmBeckChevalleySigma') and @Pi@ ('asmBeckChevalleyPi').
  * Packaged LCCC record ('AsmSliceAdj', 'AsmLCCC', 'asmIsLCCC') aligned
    with "Data.Category.Slice.Rel.LCCC.Dependent".

See Note [Locally cartesian closed structure of Asm(A)] and
Note [Relation to SliceLCCC].
-}
module Data.Realizability.Assembly.LCCC.Dependent (
    -- * Erased-carrier assemblies and morphisms
    SomeAsmVal (..),
    SomeEq (..),
    AsmSecRel,
    AsmSet (..),
    AsmSetMor (..),
    asmSetMorDom,
    asmSetMorCod,
    AsmSetMorEq (..),
    asmSetMorEqRefl,
    asmSetMorEqSym,
    asmSetMorEqTrans,
    AsmSetIso (..),
    AsmCompGr (..),
    idAsmSetMor,
    compAsmSetMor,
    asmSetIdLeft,
    asmSetIdRight,
    asmSetAssoc,
    asmSetCompCong,

    -- * Bridges from Assembly and to RT(A)
    AsmBridgeEq (..),
    AsmBridgeReal (..),
    AsmBridgeGr (..),
    assemblyToAsmSet,
    asmMorToSetMor,
    AsmSetToRTEq (..),
    asmSetToRTObj,

    -- * Slice category Asm(A) / I
    AsmSliceObj (..),
    AsmSliceMor (..),
    AsmSliceMorEq (..),
    asmSliceEqRefl,
    asmSliceEqSym,
    asmSliceEqTrans,
    idAsmSliceMor,
    compAsmSliceMor,
    asmSliceIdLeft,
    asmSliceIdRight,
    asmSliceAssoc,
    asmSliceCompCong,
    AsmSliceIso (..),

    -- * Pullbacks and reindexing functor f*
    AsmPbEq (..),
    AsmPbReal (..),
    asmPbSet,
    AsmPbFstGr (..),
    AsmPbSndGr (..),
    AsmPbFactorGr (..),
    asmPbFstMor,
    asmPbSndMor,
    asmPbSquare,
    asmPbFactorMor,
    asmPbBeta1,
    asmPbBeta2,
    asmPbUnique,
    asmReidxObj,
    AsmReidxMorGr (..),
    asmReidxMor,
    asmReidxId,
    asmReidxComp,
    asmReidxCong,

    -- * Left adjoint Sigma_f -| f*
    asmSigmaObj,
    asmSigmaMor,
    asmSigmaId,
    asmSigmaComp,
    asmSigmaCong,
    AsmSigmaUnitGr (..),
    asmSigmaUnit,
    asmSigmaCounit,
    AsmSigmaTrGr (..),
    asmSigmaTranspose,
    asmSigmaAdjBeta,
    asmSigmaAdjEta,
    asmSigmaUnitNat,
    asmSigmaCounitNat,
    asmSigmaTriangle1,
    asmSigmaTriangle2,

    -- * Right adjoint f* -| Pi_f (dependent product)
    AsmPiEq (..),
    asmPiEqRefl,
    asmPiEqSym,
    asmPiEqTrans,
    AsmPiReal (..),
    asmPiSet,
    AsmPiProjGr (..),
    asmPiProjMor,
    asmPiObj,
    AsmPiEvalGr (..),
    asmPiEval,
    PiLamSec (..),
    AsmPiLamGr (..),
    asmPiLam,
    asmPiBeta,
    asmPiEta,
    asmPiLamCong,
    asmPiMor,
    asmPiId,
    asmPiComp,
    asmPiCong,
    asmPiUnit,
    asmPiUnitNat,
    asmPiCounitNat,
    asmPiTriangle1,
    asmPiTriangle2,

    -- * Beck-Chevalley on pullback squares
    BCSigmaFwdGr (..),
    BCSigmaBwdGr (..),
    asmBeckChevalleySigma,
    BCPiFwdSec (..),
    BCPiFwdGr (..),
    BCPiBwdSec (..),
    BCPiBwdGr (..),
    asmBeckChevalleyPi,

    -- * Packaged LCCC record
    AsmSliceAdj (..),
    AsmLCCC (..),
    asmIsLCCC,
) where

import Data.Algebra.Combinatory.Dependent (IsCombinatoryAlgebra (..))
import Data.Algebra.Combinatory.Morphism.Dependent (Exists (..))
import Data.Kind (Type)
import Data.Realizability.Assembly.Dependent (
    AsmMor (..),
    Assembly (..),
    IsSetoid (..),
    RelTrackedBy (..),
    apply2,
 )
import Data.Realizability.Topos.Limits.Dependent (
    Arg21C (..),
    Arg22C (..),
    B2C (..),
    CompC (..),
    Fork1C (..),
    IdC (..),
    P1,
    P2,
    PairFst,
    PairOps (..),
    PairSnd,
    RTPair (..),
    RTSet (..),
    S1C (..),
    S2C (..),
    kiComb,
    mkArg21C,
    mkArg22C,
    mkB2C,
    mkCompC,
    mkFork1C,
    mkIdC,
    mkPairOps,
    mkS1C,
    mkS2C,
    p1Eq,
    p2Eq,
    useB2,
    useComp,
    useP1Of,
    useP2Of,
    useS1,
    useS2,
 )
import Data.Type.Equality.Dependent (Inspect (..), Matchability (Matchable), (:~:) (Refl))

{- Note [Locally cartesian closed structure of Asm(A)]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The category of assemblies @Asm(A)@ over a combinatory algebra @A@ is locally
cartesian closed (van Oosten, "Realizability: an introduction to its
categorical side", 2008, section 1.5; Carboni, Freyd, and Scedrov, 1988).
For every morphism @f : I -> J@, pullback @f* : Asm(A)/J -> Asm(A)/I@ has both
a left adjoint @Sigma_f@ (composition with @f@) and a right adjoint @Pi_f@
(dependent product of fiberwise tracked sections).

In "Data.Realizability.Assembly.Dependent", 'Assembly' quantifies over retained
carrier elements (@foreach (v :: x)@). That representation supports all finite
limits and modest-codomain exponentials ('ModExp'), but cannot form @Pi_f(E)@
for an arbitrary non-modest assembly @E@ because currying an arbitrary domain
@D@ would require reducing a polymorphic closure inside a retained type index.

To obtain the unrestricted LCCC structure of @Asm(A)@ constructively and with
strict positivity:

  1. 'AsmSet' uses erased carrier elements (@forall {v :: x}@) and retained
     realizers (@foreach (r :: a)@). Every 'Assembly' embeds directly via
     'assemblyToAsmSet', and every 'AsmMor' embeds faithfully via
     'asmMorToSetMor'. Every 'AsmSet' also embeds into @RT(A)@ via
     'asmSetToRTObj'.
  2. All morphism axioms ('asmMorTotal', 'asmMorFunc', 'asmMorClosed',
     'AsmSetMorEq') quantify over realized elements (@relX v r@). This makes
     @AsmSet@ equivalent to standard assemblies (whose carriers are the sets
     of realized points) while allowing higher-order type-level carriers such
     as @AsmSecRel i e = i %Matchable -> e %Matchable -> Type@.
  3. The dependent product @Pi_f(p : E -> I)@ has carrier
     @RTPair j (AsmSecRel i e)@. Its equivalence 'AsmPiEq' is bi-inclusion up
     to @eqE@ on realized fiber points (reflexive, symmetric, and transitive
     without extra totality side-conditions). Its realizability 'AsmPiReal'
     pairs a realizer of the base point @j0@ with a combinator tracking a
     total, functional section over @f^(-1)(j0)@.
  4. Evaluation 'asmPiEval' is tracked by @S (B snd fst) snd@. Currying
     'asmPiLam' binds the section as the named GADT 'PiLamSec' and tracks it
     with @fork rq (B2 rh pairOp)@. Because 'AsmSetMorEq' compares morphisms
     extensionally and ignores trackers, all category, adjunction, and
     Beck-Chevalley laws follow directly from the underlying setoid graphs.
-}

{- Note [Relation to SliceLCCC]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
"Data.Category.Slice.Rel.LCCC.Dependent" defines 'SliceLCCC' over a single
object kind @obj :: Type@ and arrow family @hom :: obj -> obj -> Type@. As
recorded in Note [Setoids wait for the record] in that module, categories whose
objects carry their own carrier type, setoid equivalence, and realizability
relation cannot pack those function-kinded fields into a single existential
@obj :: Type@ under the fork's strict positivity rule.

'AsmLCCC' mirrors the exact structure of 'SliceLCCC' (slice category laws,
reindexing @f*@, @Sigma_f -| f*@, and @f* -| Pi_f@) with explicit carrier and
relation parameters, and additionally includes full functoriality, triangle
identities, naturality, and Beck-Chevalley isomorphisms for both @Sigma@ and
@Pi@.
-}

-- ---------------------------------------------------------------------------
-- 1. Erased-carrier assemblies, morphisms, and bridges
-- ---------------------------------------------------------------------------

-- | Erased existential witness over a carrier @x@.
type SomeAsmVal :: forall (x :: Type) -> (x -> Type) -> Type
data SomeAsmVal x p where
    MkSomeAsmVal ::
        forall (x :: Type) (p :: x -> Type) {v :: x}.
        p v ->
        SomeAsmVal x p

-- | Existential match up to a setoid equivalence @eqX@.
type SomeEq :: forall (x :: Type) -> (x -> x -> Type) -> (x -> Type) -> x -> Type
data SomeEq x eqX p v where
    MkSomeEq ::
        forall (x :: Type) (eqX :: x -> x -> Type) (p :: x -> Type) {v :: x} {w :: x}.
        p w ->
        eqX v w ->
        SomeEq x eqX p v

-- | Construct 'SomeAsmVal' for a pair carrier @RTPair x y@.
mkSomePairVal ::
    forall (x :: Type) (y :: Type) (p :: RTPair x y -> Type) {v1 :: x} {v2 :: y}.
    p (MkRTPair v1 v2) ->
    SomeAsmVal (RTPair x y) p
mkSomePairVal = MkSomeAsmVal

-- | Construct 'SomeAsmVal' for a left-nested pair carrier @RTPair (RTPair x y) z@.
mkSomePairValL ::
    forall (x :: Type) (y :: Type) (z :: Type) (p :: RTPair (RTPair x y) z -> Type) {v1 :: x} {v2 :: y} {v3 :: z}.
    p (MkRTPair (MkRTPair v1 v2) v3) ->
    SomeAsmVal (RTPair (RTPair x y) z) p
mkSomePairValL = MkSomeAsmVal

-- | Construct 'SomeAsmVal' for a right-nested pair carrier @RTPair x (RTPair y z)@.
mkSomePairValR ::
    forall (x :: Type) (y :: Type) (z :: Type) (p :: RTPair x (RTPair y z) -> Type) {v1 :: x} {v2 :: y} {v3 :: z}.
    p (MkRTPair v1 (MkRTPair v2 v3)) ->
    SomeAsmVal (RTPair x (RTPair y z)) p
mkSomePairValR = MkSomeAsmVal

-- | Construct 'SomeEq' for a right-nested pair carrier @RTPair x (RTPair y z)@.
mkSomePairEqR ::
    forall (x :: Type) (y :: Type) (z :: Type) (eqP :: RTPair x (RTPair y z) -> RTPair x (RTPair y z) -> Type) (p :: RTPair x (RTPair y z) -> Type) {v :: RTPair x (RTPair y z)} {w1 :: x} {w2 :: y} {w3 :: z}.
    p (MkRTPair w1 (MkRTPair w2 w3)) ->
    eqP v (MkRTPair w1 (MkRTPair w2 w3)) ->
    SomeEq (RTPair x (RTPair y z)) eqP p v
mkSomePairEqR = MkSomeEq

-- | Construct 'AsmCompGr' through an explicit pair intermediate @MkRTPair u1 u2@.
mkCompPair ::
    forall (x :: Type) (y1 :: Type) (y2 :: Type) (z :: Type) (gr1 :: x -> RTPair y1 y2 -> Type) (gr2 :: RTPair y1 y2 -> z -> Type) {v :: x} {u1 :: y1} {u2 :: y2} {w :: z}.
    gr1 v (MkRTPair u1 u2) ->
    gr2 (MkRTPair u1 u2) w ->
    AsmCompGr x (RTPair y1 y2) z gr1 gr2 v w
mkCompPair = MkAsmCompGr

-- | Matchable type-level section relation used as the fiber carrier of @Pi_f@.
type AsmSecRel :: Type -> Type -> Type
type AsmSecRel i e = i %Matchable -> e %Matchable -> Type

{- | Assembly @(x, eqX, relX)@ with erased carrier elements and retained
realizers.
See Note [Locally cartesian closed structure of Asm(A)].
-}
type AsmSet ::
    forall (a :: Type) ->
    (a -> a -> Type) ->
    forall (x :: Type) ->
    (x -> x -> Type) ->
    (x -> a -> Type) ->
    Type
data AsmSet a eqv x eqX relX where
    MkAsmSet ::
        forall (a :: Type) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type).
        { asmSetRefl :: forall {v :: x}. eqX v v
        , asmSetSym :: forall {v1 :: x} {v2 :: x}. eqX v1 v2 -> eqX v2 v1
        , asmSetTrans :: forall {v1 :: x} {v2 :: x} {v3 :: x}. eqX v1 v2 -> eqX v2 v3 -> eqX v1 v3
        , asmSetSat ::
            forall {v :: x}.
            foreach (r1 :: a) (r2 :: a) ->
            eqv r1 r2 ->
            relX v r2 ->
            relX v r1
        , asmSetResp ::
            forall {v1 :: x} {v2 :: x}.
            foreach (r :: a) ->
            eqX v1 v2 ->
            relX v1 r ->
            relX v2 r
        } ->
        AsmSet a eqv x eqX relX

-- | Tracked morphism in @Asm(A)@ between 'AsmSet' objects.
type AsmSetMor ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    (a -> a -> Type) ->
    forall (x :: Type) ->
    (x -> x -> Type) ->
    (x -> a -> Type) ->
    forall (y :: Type) ->
    (y -> y -> Type) ->
    (y -> a -> Type) ->
    (x -> y -> Type) ->
    Type
data AsmSetMor a app eqv x eqX relX y eqY relY gr where
    MkAsmSetMor ::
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
            (gr :: x -> y -> Type).
        AsmSet a eqv x eqX relX ->
        AsmSet a eqv y eqY relY ->
        (forall {v :: x}. foreach (r :: a) -> relX v r -> SomeAsmVal y (gr v)) ->
        ( forall {v1 :: x} {v2 :: x} {w1 :: y} {w2 :: y}.
          foreach (r1 :: a) (r2 :: a) ->
          relX v1 r1 ->
          relX v2 r2 ->
          eqX v1 v2 ->
          gr v1 w1 ->
          gr v2 w2 ->
          eqY w1 w2
        ) ->
        ( forall {v1 :: x} {v2 :: x} {w1 :: y} {w2 :: y}.
          foreach (r1 :: a) ->
          relX v1 r1 ->
          eqX v1 v2 ->
          eqY w1 w2 ->
          gr v1 w1 ->
          gr v2 w2
        ) ->
        foreach (t :: a) ->
        (forall {v :: x} {w :: y}. foreach (r :: a) -> relX v r -> gr v w -> relY w (app t r)) ->
        AsmSetMor a app eqv x eqX relX y eqY relY gr

-- | Domain of an 'AsmSetMor'.
asmSetMorDom ::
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
        (gr :: x -> y -> Type).
    AsmSetMor a app eqv x eqX relX y eqY relY gr ->
    AsmSet a eqv x eqX relX
asmSetMorDom (MkAsmSetMor dom _ _ _ _ _ _) = dom

-- | Codomain of an 'AsmSetMor'.
asmSetMorCod ::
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
        (gr :: x -> y -> Type).
    AsmSetMor a app eqv x eqX relX y eqY relY gr ->
    AsmSet a eqv y eqY relY
asmSetMorCod (MkAsmSetMor _ cod _ _ _ _ _) = cod

-- | Extensional equality of 'AsmSetMor' morphisms on all realized inputs.
type AsmSetMorEq ::
    forall (a :: Type) ->
    forall (x :: Type) ->
    (x -> a -> Type) ->
    forall (y :: Type) ->
    (y -> y -> Type) ->
    (x -> y -> Type) ->
    (x -> y -> Type) ->
    Type
data AsmSetMorEq a x relX y eqY gr1 gr2 where
    MkAsmSetMorEq ::
        forall
            (a :: Type)
            (x :: Type)
            (relX :: x -> a -> Type)
            (y :: Type)
            (eqY :: y -> y -> Type)
            (gr1 :: x -> y -> Type)
            (gr2 :: x -> y -> Type).
        ( forall {v :: x} {w1 :: y} {w2 :: y}.
          foreach (r :: a) ->
          relX v r ->
          gr1 v w1 ->
          gr2 v w2 ->
          eqY w1 w2
        ) ->
        AsmSetMorEq a x relX y eqY gr1 gr2

-- | Reflexivity of 'AsmSetMorEq'.
asmSetMorEqRefl ::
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
        (gr :: x -> y -> Type).
    AsmSetMor a app eqv x eqX relX y eqY relY gr ->
    AsmSetMorEq a x relX y eqY gr gr
asmSetMorEqRefl (MkAsmSetMor dom _ _ hFunc _ _ _) =
    MkAsmSetMorEq (\r rx g1 g2 -> hFunc r r rx rx (asmSetRefl dom) g1 g2)

-- | Symmetry of 'AsmSetMorEq'.
asmSetMorEqSym ::
    forall
        (a :: Type)
        (eqv :: a -> a -> Type)
        (x :: Type)
        (relX :: x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (relY :: y -> a -> Type)
        (gr1 :: x -> y -> Type)
        (gr2 :: x -> y -> Type).
    AsmSet a eqv y eqY relY ->
    AsmSetMorEq a x relX y eqY gr1 gr2 ->
    AsmSetMorEq a x relX y eqY gr2 gr1
asmSetMorEqSym cod (MkAsmSetMorEq h) =
    MkAsmSetMorEq (\r rx g2 g1 -> asmSetSym cod (h r rx g1 g2))

-- | Transitivity of 'AsmSetMorEq'.
asmSetMorEqTrans ::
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
        (gr1 :: x -> y -> Type)
        (gr2 :: x -> y -> Type)
        (gr3 :: x -> y -> Type).
    AsmSetMor a app eqv x eqX relX y eqY relY gr2 ->
    AsmSetMorEq a x relX y eqY gr1 gr2 ->
    AsmSetMorEq a x relX y eqY gr2 gr3 ->
    AsmSetMorEq a x relX y eqY gr1 gr3
asmSetMorEqTrans (MkAsmSetMor _ cod hTot2 _ _ _ _) (MkAsmSetMorEq h12) (MkAsmSetMorEq h23) =
    MkAsmSetMorEq
        ( \r rx g1 g3 -> case hTot2 r rx of
            MkSomeAsmVal g2 -> asmSetTrans cod (h12 r rx g1 g2) (h23 r rx g2 g3)
        )

-- | Composite graph of two 'AsmSetMor' morphisms.
type AsmCompGr ::
    forall (x :: Type) (y :: Type) (z :: Type) ->
    (x -> y -> Type) ->
    (y -> z -> Type) ->
    x ->
    z ->
    Type
data AsmCompGr x y z gr1 gr2 v w where
    MkAsmCompGr ::
        forall (x :: Type) (y :: Type) (z :: Type) (gr1 :: x -> y -> Type) (gr2 :: y -> z -> Type) {v :: x} {u :: y} {w :: z}.
        gr1 v u ->
        gr2 u w ->
        AsmCompGr x y z gr1 gr2 v w

-- | Isomorphism between two 'AsmSet' objects.
type AsmSetIso ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    (a -> a -> Type) ->
    forall (x :: Type) ->
    (x -> x -> Type) ->
    (x -> a -> Type) ->
    forall (y :: Type) ->
    (y -> y -> Type) ->
    (y -> a -> Type) ->
    (x -> y -> Type) ->
    (y -> x -> Type) ->
    Type
data AsmSetIso a app eqv x eqX relX y eqY relY grTo grFrom where
    MkAsmSetIso ::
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
            (grTo :: x -> y -> Type)
            (grFrom :: y -> x -> Type).
        AsmSetMor a app eqv x eqX relX y eqY relY grTo ->
        AsmSetMor a app eqv y eqY relY x eqX relX grFrom ->
        AsmSetMorEq a x relX x eqX (AsmCompGr x y x grTo grFrom) eqX ->
        AsmSetMorEq a y relY y eqY (AsmCompGr y x y grFrom grTo) eqY ->
        AsmSetIso a app eqv x eqX relX y eqY relY grTo grFrom

-- | Identity morphism on an 'AsmSet'.
idAsmSetMor ::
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
    AsmSet a eqv x eqX relX ->
    AsmSetMor a app eqv x eqX relX x eqX relX eqX
idAsmSetMor k s ca setX = case mkIdC k s ca of
    MkIdC ic lawI ->
        MkAsmSetMor
            setX
            setX
            (\_ _ -> MkSomeAsmVal (asmSetRefl setX))
            (\_ _ _ _ ex e1 e2 -> asmSetTrans setX (asmSetSym setX e1) (asmSetTrans setX ex e2))
            (\_ _ ex12 ey12 e1 -> asmSetTrans setX (asmSetSym setX ex12) (asmSetTrans setX e1 ey12))
            ic
            ( \r rx eqW -> case caApply ca ic r of
                Reveal ir Refl -> asmSetResp setX ir eqW (asmSetSat setX ir r (lawI r) rx)
            )

-- | Composition of two 'AsmSetMor' morphisms (@morF ; morG@).
compAsmSetMor ::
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
        (gr1 :: x -> y -> Type)
        (gr2 :: y -> z -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv x eqX relX y eqY relY gr1 ->
    AsmSetMor a app eqv y eqY relY z eqZ relZ gr2 ->
    AsmSetMor a app eqv x eqX relX z eqZ relZ (AsmCompGr x y z gr1 gr2)
compAsmSetMor k s ca mor1 mor2 = case mor1 of
    MkAsmSetMor setX setY hTot1 hFunc1 hCl1 t1 hTr1 -> case mor2 of
        MkAsmSetMor _ setZ hTot2 hFunc2 hCl2 t2 hTr2 -> case mkCompC k s ca t2 t1 of
            MkCompC tc lawC ->
                MkAsmSetMor
                    setX
                    setZ
                    ( \r rx -> case hTot1 r rx of
                        MkSomeAsmVal g1 -> case caApply ca t1 r of
                            Reveal r1 Refl -> case hTot2 r1 (hTr1 r rx g1) of
                                MkSomeAsmVal g2 -> MkSomeAsmVal (MkAsmCompGr g1 g2)
                    )
                    ( \r1 r2 rx1 rx2 ex (MkAsmCompGr f1 g1) (MkAsmCompGr f2 g2) ->
                        case caApply ca t1 r1 of
                            Reveal ry1 Refl -> case caApply ca t1 r2 of
                                Reveal ry2 Refl ->
                                    let eu = hFunc1 r1 r2 rx1 rx2 ex f1 f2
                                     in hFunc2 ry1 ry2 (hTr1 r1 rx1 f1) (hTr1 r2 rx2 f2) eu g1 g2
                    )
                    ( \r1 rx1 ex ez (MkAsmCompGr f1 g1) ->
                        case caApply ca t1 r1 of
                            Reveal ry1 Refl ->
                                MkAsmCompGr
                                    (hCl1 r1 rx1 ex (asmSetRefl setY) f1)
                                    (hCl2 ry1 (hTr1 r1 rx1 f1) (asmSetRefl setY) ez g1)
                    )
                    tc
                    ( \r rx (MkAsmCompGr f1 g1) -> case caApply ca t1 r of
                        Reveal ry Refl -> case caApply ca t2 ry of
                            Reveal rz Refl -> case caApply ca tc r of
                                Reveal cr Refl -> asmSetSat setZ cr rz (lawC r) (hTr2 ry (hTr1 r rx f1) g1)
                    )

-- | Left identity: @id ; f = f@.
asmSetIdLeft ::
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
        (gr :: x -> y -> Type).
    AsmSetMor a app eqv x eqX relX y eqY relY gr ->
    AsmSetMorEq a x relX y eqY (AsmCompGr x x y eqX gr) gr
asmSetIdLeft (MkAsmSetMor setX _ _ hFunc _ _ _) =
    MkAsmSetMorEq (\r rx (MkAsmCompGr ex g1) g2 -> hFunc r r (asmSetResp setX r ex rx) rx (asmSetSym setX ex) g1 g2)

-- | Right identity: @f ; id = f@.
asmSetIdRight ::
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
        (gr :: x -> y -> Type).
    AsmSetMor a app eqv x eqX relX y eqY relY gr ->
    AsmSetMorEq a x relX y eqY (AsmCompGr x y y gr eqY) gr
asmSetIdRight (MkAsmSetMor setX setY _ hFunc _ _ _) =
    MkAsmSetMorEq (\r rx (MkAsmCompGr g1 ey) g2 -> asmSetTrans setY (asmSetSym setY ey) (hFunc r r rx rx (asmSetRefl setX) g1 g2))

-- | Associativity of composition: @(f ; g) ; h = f ; (g ; h)@.
asmSetAssoc ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (w :: Type)
        (eqW :: w -> w -> Type)
        (relW :: w -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (relY :: y -> a -> Type)
        (z :: Type)
        (eqZ :: z -> z -> Type)
        (relZ :: z -> a -> Type)
        (gr1 :: w -> x -> Type)
        (gr2 :: x -> y -> Type)
        (gr3 :: y -> z -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv w eqW relW x eqX relX gr1 ->
    AsmSetMor a app eqv x eqX relX y eqY relY gr2 ->
    AsmSetMor a app eqv y eqY relY z eqZ relZ gr3 ->
    AsmSetMorEq a w relW z eqZ (AsmCompGr w y z (AsmCompGr w x y gr1 gr2) gr3) (AsmCompGr w x z gr1 (AsmCompGr x y z gr2 gr3))
asmSetAssoc _ _ ca mor1 mor2 mor3 = case mor1 of
    MkAsmSetMor setW _ _ hFunc1 _ t1 hTr1 -> case mor2 of
        MkAsmSetMor _ _ _ hFunc2 _ t2 hTr2 -> case mor3 of
            MkAsmSetMor _ _ _ hFunc3 _ _ _ ->
                MkAsmSetMorEq
                    ( \r rw (MkAsmCompGr (MkAsmCompGr f1 g1) h1) (MkAsmCompGr f2 (MkAsmCompGr g2 h2)) ->
                        case caApply ca t1 r of
                            Reveal rx Refl -> case caApply ca t2 rx of
                                Reveal ry Refl ->
                                    let ex = hFunc1 r r rw rw (asmSetRefl setW) f1 f2
                                        ey = hFunc2 rx rx (hTr1 r rw f1) (hTr1 r rw f2) ex g1 g2
                                     in hFunc3 ry ry (hTr2 rx (hTr1 r rw f1) g1) (hTr2 rx (hTr1 r rw f2) g2) ey h1 h2
                    )

-- | Congruence of composition: @f1 = f2@ and @g1 = g2@ imply @f1 ; g1 = f2 ; g2@.
asmSetCompCong ::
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
        (grF1 :: x -> y -> Type)
        (grF2 :: x -> y -> Type)
        (grG1 :: y -> z -> Type)
        (grG2 :: y -> z -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv x eqX relX y eqY relY grF1 ->
    AsmSetMor a app eqv x eqX relX y eqY relY grF2 ->
    AsmSetMor a app eqv y eqY relY z eqZ relZ grG1 ->
    AsmSetMor a app eqv y eqY relY z eqZ relZ grG2 ->
    AsmSetMorEq a x relX y eqY grF1 grF2 ->
    AsmSetMorEq a y relY z eqZ grG1 grG2 ->
    AsmSetMorEq a x relX z eqZ (AsmCompGr x y z grF1 grG1) (AsmCompGr x y z grF2 grG2)
asmSetCompCong _ _ ca morF1 morF2 morG1 morG2 (MkAsmSetMorEq eqF) (MkAsmSetMorEq eqG) =
    case morF1 of
        MkAsmSetMor _ _ _ _ _ tf1 hTrF1 -> case morF2 of
            MkAsmSetMor _ _ _ _ _ tf2 hTrF2 -> case morG1 of
                MkAsmSetMor _ setZ _ _ _ _ _ -> case morG2 of
                    MkAsmSetMor _ _ hTotG2 _ _ _ _ ->
                        MkAsmSetMorEq
                            ( \r rx (MkAsmCompGr f1 g1) (MkAsmCompGr f2 g2) ->
                                case caApply ca tf1 r of
                                    Reveal ry1 Refl -> case caApply ca tf2 r of
                                        Reveal ry2 Refl ->
                                            let r1 = hTrF1 r rx f1
                                                r2 = hTrF2 r rx f2
                                                ey = eqF r rx f1 f2
                                             in case hTotG2 ry1 r1 of
                                                    MkSomeAsmVal g2' ->
                                                        let ez1 = eqG ry1 r1 g1 g2'
                                                            ez2 = case morG2 of
                                                                MkAsmSetMor _ _ _ hFuncG2 _ _ _ -> hFuncG2 ry1 ry2 r1 r2 ey g2' g2
                                                         in asmSetTrans setZ ez1 ez2
                            )

-- | Erased-carrier setoid equivalence bridging any retained-carrier 'IsSetoid'.
type AsmBridgeEq :: forall (x :: Type) -> (x -> x -> Type) -> x -> x -> Type
data AsmBridgeEq x eqX v1 v2 where
    MkAsmBridgeRefl ::
        forall (x :: Type) (eqX :: x -> x -> Type) {v :: x}.
        AsmBridgeEq x eqX v v
    MkAsmBridgeEq ::
        forall (x :: Type) (eqX :: x -> x -> Type) {v1 :: x} {v2 :: x}.
        Inspect v1 ->
        Inspect v2 ->
        eqX v1 v2 ->
        AsmBridgeEq x eqX v1 v2

-- | Realizability relation bridging a retained-carrier 'Assembly' into 'AsmSet'.
type AsmBridgeReal :: forall (a :: Type) (x :: Type) -> (x -> a -> Type) -> x -> a -> Type
data AsmBridgeReal a x relX v r where
    MkAsmBridgeReal ::
        forall (a :: Type) (x :: Type) (relX :: x -> a -> Type) {v :: x} {r :: a}.
        Inspect v ->
        relX v r ->
        AsmBridgeReal a x relX v r

-- | Graph relation bridging a retained-carrier 'AsmMor' into 'AsmSetMor'.
type AsmBridgeGr :: forall (x :: Type) (y :: Type) -> (x -> y -> Type) -> x -> y -> Type
data AsmBridgeGr x y gr v w where
    MkAsmBridgeGr ::
        forall (x :: Type) (y :: Type) (gr :: x -> y -> Type) {v :: x} {w :: y}.
        Inspect v ->
        Inspect w ->
        gr v w ->
        AsmBridgeGr x y gr v w

-- | Embed any retained-carrier 'Assembly' into 'AsmSet'.
assemblyToAsmSet ::
    forall (a :: Type) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type).
    Assembly a eqv x eqX relX ->
    AsmSet a eqv x (AsmBridgeEq x eqX) (AsmBridgeReal a x relX)
assemblyToAsmSet asmX =
    let sX = asmSetoid asmX
     in MkAsmSet
            { asmSetRefl = MkAsmBridgeRefl
            , asmSetSym = \e -> case e of
                MkAsmBridgeRefl -> MkAsmBridgeRefl
                MkAsmBridgeEq (Reveal v1 Refl) (Reveal v2 Refl) e12 ->
                    MkAsmBridgeEq (Reveal v2 Refl) (Reveal v1 Refl) (setSym sX v1 v2 e12)
            , asmSetTrans = \e12 e23 -> case e12 of
                MkAsmBridgeRefl -> e23
                MkAsmBridgeEq (Reveal v1 Refl) (Reveal v2 Refl) h12 -> case e23 of
                    MkAsmBridgeRefl -> MkAsmBridgeEq (Reveal v1 Refl) (Reveal v2 Refl) h12
                    MkAsmBridgeEq _ (Reveal v3 Refl) h23 ->
                        MkAsmBridgeEq (Reveal v1 Refl) (Reveal v3 Refl) (setTrans sX v1 v2 v3 h12 h23)
            , asmSetSat = \_ _ eq12 (MkAsmBridgeReal (Reveal v Refl) rel2) ->
                MkAsmBridgeReal (Reveal v Refl) (asmSaturated asmX v eq12 rel2)
            , asmSetResp = \_ eq12 (MkAsmBridgeReal (Reveal v1 Refl) rel1) -> case eq12 of
                MkAsmBridgeRefl -> MkAsmBridgeReal (Reveal v1 Refl) rel1
                MkAsmBridgeEq _ (Reveal v2 Refl) e12 ->
                    MkAsmBridgeReal (Reveal v2 Refl) (asmRespectsEq asmX v1 v2 e12 rel1)
            }

-- | Embed any retained-carrier 'AsmMor' into 'AsmSetMor'.
asmMorToSetMor ::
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
        (gr :: x -> y -> Type).
    AsmMor a app x eqX relX y eqY relY gr ->
    Assembly a eqv x eqX relX ->
    Assembly a eqv y eqY relY ->
    AsmSetMor a app eqv x (AsmBridgeEq x eqX) (AsmBridgeReal a x relX) y (AsmBridgeEq y eqY) (AsmBridgeReal a y relY) (AsmBridgeGr x y gr)
asmMorToSetMor mor asmX asmY =
    let setX = assemblyToAsmSet asmX
        setY = assemblyToAsmSet asmY
        sX = asmSetoid asmX
        sY = asmSetoid asmY
     in case morTracked mor of
            MkExists t (MkRelTrackedBy hTr) ->
                MkAsmSetMor
                    setX
                    setY
                    ( \_ (MkAsmBridgeReal (Reveal v Refl) _) -> case morTotal mor v of
                        MkExists w g -> MkSomeAsmVal (MkAsmBridgeGr (Reveal v Refl) (Reveal w Refl) g)
                    )
                    ( \_ _ _ _ ex (MkAsmBridgeGr (Reveal v1 Refl) (Reveal w1 Refl) g1) (MkAsmBridgeGr (Reveal v2 Refl) (Reveal w2 Refl) g2) ->
                        let ev = case ex of
                                MkAsmBridgeRefl -> setRefl sX v1
                                MkAsmBridgeEq _ _ e12 -> e12
                         in MkAsmBridgeEq (Reveal w1 Refl) (Reveal w2 Refl) (morFunc mor v1 v2 w1 w2 ev g1 g2)
                    )
                    ( \_ _ ex ey (MkAsmBridgeGr (Reveal v1 Refl) (Reveal w1 Refl) g1) ->
                        case ex of
                            MkAsmBridgeRefl -> case ey of
                                MkAsmBridgeRefl -> MkAsmBridgeGr (Reveal v1 Refl) (Reveal w1 Refl) g1
                                MkAsmBridgeEq _ (Reveal w2 Refl) ew ->
                                    MkAsmBridgeGr (Reveal v1 Refl) (Reveal w2 Refl) (morClosedY mor v1 w1 w2 ew g1)
                            MkAsmBridgeEq _ (Reveal v2 Refl) ev -> case morTotal mor v2 of
                                MkExists w2' g2' ->
                                    let ew12' = morFunc mor v1 v2 w1 w2' ev g1 g2'
                                     in case ey of
                                            MkAsmBridgeRefl ->
                                                MkAsmBridgeGr (Reveal v2 Refl) (Reveal w1 Refl) (morClosedY mor v2 w2' w1 (setSym sY w1 w2' ew12') g2')
                                            MkAsmBridgeEq _ (Reveal w2 Refl) ew ->
                                                MkAsmBridgeGr (Reveal v2 Refl) (Reveal w2 Refl) (morClosedY mor v2 w2' w2 (setTrans sY w2' w1 w2 (setSym sY w1 w2' ew12') ew) g2')
                    )
                    t
                    ( \r (MkAsmBridgeReal (Reveal v Refl) rx) (MkAsmBridgeGr _ (Reveal w Refl) g) ->
                        MkAsmBridgeReal (Reveal w Refl) (hTr v w r g rx)
                    )

-- | Partial equivalence relation embedding an 'AsmSet' into @RT(A)@.
type AsmSetToRTEq ::
    forall (a :: Type) (x :: Type) ->
    (x -> x -> Type) ->
    (x -> a -> Type) ->
    x ->
    x ->
    a ->
    Type
data AsmSetToRTEq a x eqX relX v1 v2 r where
    MkAsmSetToRTEq ::
        forall (a :: Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) {v1 :: x} {v2 :: x} {r :: a}.
        eqX v1 v2 ->
        relX v1 r ->
        AsmSetToRTEq a x eqX relX v1 v2 r

-- | Embed any 'AsmSet' directly into @RT(A)@ without requiring runtime 'Inspect'.
asmSetToRTObj ::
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
    AsmSet a eqv x eqX relX ->
    RTSet a app eqv x (AsmSetToRTEq a x eqX relX)
asmSetToRTObj k s ca setX = case mkIdC k s ca of
    MkIdC ic lawI ->
        MkRTSet
            (\r1 r2 e12 (MkAsmSetToRTEq eq12 rx) -> MkAsmSetToRTEq eq12 (asmSetSat setX r1 r2 e12 rx))
            ic
            ( \r (MkAsmSetToRTEq eq12 rx) -> case caApply ca ic r of
                Reveal ir Refl -> MkAsmSetToRTEq (asmSetSym setX eq12) (asmSetResp setX ir eq12 (asmSetSat setX ir r (lawI r) rx))
            )
            k
            ( \r1 r2 (MkAsmSetToRTEq e12 rx1) (MkAsmSetToRTEq e23 _) -> case apply2 ca k r1 r2 of
                Reveal kr Refl -> MkAsmSetToRTEq (asmSetTrans setX e12 e23) (asmSetSat setX kr r1 (caK ca @r2 r1) rx1)
            )

-- ---------------------------------------------------------------------------
-- 2. Slice category Asm(A) / I
-- ---------------------------------------------------------------------------

-- | Object of the slice category @Asm(A) / I@: a morphism @p : X -> I@.
type AsmSliceObj ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    (a -> a -> Type) ->
    forall (i :: Type) ->
    (i -> i -> Type) ->
    (i -> a -> Type) ->
    forall (x :: Type) ->
    (x -> x -> Type) ->
    (x -> a -> Type) ->
    (x -> i -> Type) ->
    Type
data AsmSliceObj a app eqv i eqI relI x eqX relX grP where
    MkAsmSliceObj ::
        forall
            (a :: Type)
            {m :: Matchability}
            (app :: a %m -> a %m -> a)
            (eqv :: a -> a -> Type)
            (i :: Type)
            (eqI :: i -> i -> Type)
            (relI :: i -> a -> Type)
            (x :: Type)
            (eqX :: x -> x -> Type)
            (relX :: x -> a -> Type)
            (grP :: x -> i -> Type).
        {sliceProj :: AsmSetMor a app eqv x eqX relX i eqI relI grP} ->
        AsmSliceObj a app eqv i eqI relI x eqX relX grP

-- | Morphism in @Asm(A) / I@ from @p : X -> I@ to @q : Y -> I@: @m : X -> Y@ with @m ; q = p@.
type AsmSliceMor ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    (a -> a -> Type) ->
    forall (i :: Type) ->
    (i -> i -> Type) ->
    (i -> a -> Type) ->
    forall (x :: Type) ->
    (x -> x -> Type) ->
    (x -> a -> Type) ->
    (x -> i -> Type) ->
    forall (y :: Type) ->
    (y -> y -> Type) ->
    (y -> a -> Type) ->
    (y -> i -> Type) ->
    (x -> y -> Type) ->
    Type
data AsmSliceMor a app eqv i eqI relI x eqX relX grP y eqY relY grQ grM where
    MkAsmSliceMor ::
        forall
            (a :: Type)
            {m :: Matchability}
            (app :: a %m -> a %m -> a)
            (eqv :: a -> a -> Type)
            (i :: Type)
            (eqI :: i -> i -> Type)
            (relI :: i -> a -> Type)
            (x :: Type)
            (eqX :: x -> x -> Type)
            (relX :: x -> a -> Type)
            (grP :: x -> i -> Type)
            (y :: Type)
            (eqY :: y -> y -> Type)
            (relY :: y -> a -> Type)
            (grQ :: y -> i -> Type)
            (grM :: x -> y -> Type).
        { sliceDom :: AsmSliceObj a app eqv i eqI relI x eqX relX grP
        , sliceCod :: AsmSliceObj a app eqv i eqI relI y eqY relY grQ
        , sliceMor :: AsmSetMor a app eqv x eqX relX y eqY relY grM
        , sliceTri :: AsmSetMorEq a x relX i eqI (AsmCompGr x y i grM grQ) grP
        } ->
        AsmSliceMor a app eqv i eqI relI x eqX relX grP y eqY relY grQ grM

-- | Equality of slice morphisms in @Asm(A) / I@.
type AsmSliceMorEq ::
    forall (a :: Type) ->
    forall (x :: Type) ->
    (x -> a -> Type) ->
    forall (y :: Type) ->
    (y -> y -> Type) ->
    (x -> y -> Type) ->
    (x -> y -> Type) ->
    Type
data AsmSliceMorEq a x relX y eqY gr1 gr2 where
    MkAsmSliceMorEq ::
        forall (a :: Type) (x :: Type) (relX :: x -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (gr1 :: x -> y -> Type) (gr2 :: x -> y -> Type).
        AsmSetMorEq a x relX y eqY gr1 gr2 ->
        AsmSliceMorEq a x relX y eqY gr1 gr2

-- | Reflexivity of 'AsmSliceMorEq'.
asmSliceEqRefl ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (i :: Type)
        (eqI :: i -> i -> Type)
        (relI :: i -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type)
        (grP :: x -> i -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (relY :: y -> a -> Type)
        (grQ :: y -> i -> Type)
        (grM :: x -> y -> Type).
    AsmSliceMor a app eqv i eqI relI x eqX relX grP y eqY relY grQ grM ->
    AsmSliceMorEq a x relX y eqY grM grM
asmSliceEqRefl slM = MkAsmSliceMorEq (asmSetMorEqRefl (sliceMor slM))

-- | Symmetry of 'AsmSliceMorEq'.
asmSliceEqSym ::
    forall (a :: Type) (eqv :: a -> a -> Type) (x :: Type) (relX :: x -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> a -> Type) (gr1 :: x -> y -> Type) (gr2 :: x -> y -> Type).
    AsmSet a eqv y eqY relY ->
    AsmSliceMorEq a x relX y eqY gr1 gr2 ->
    AsmSliceMorEq a x relX y eqY gr2 gr1
asmSliceEqSym setY (MkAsmSliceMorEq e) = MkAsmSliceMorEq (asmSetMorEqSym setY e)

-- | Transitivity of 'AsmSliceMorEq'.
asmSliceEqTrans ::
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
        (gr1 :: x -> y -> Type)
        (gr2 :: x -> y -> Type)
        (gr3 :: x -> y -> Type).
    AsmSetMor a app eqv x eqX relX y eqY relY gr2 ->
    AsmSliceMorEq a x relX y eqY gr1 gr2 ->
    AsmSliceMorEq a x relX y eqY gr2 gr3 ->
    AsmSliceMorEq a x relX y eqY gr1 gr3
asmSliceEqTrans mor2 (MkAsmSliceMorEq e12) (MkAsmSliceMorEq e23) =
    MkAsmSliceMorEq (asmSetMorEqTrans mor2 e12 e23)

-- | Identity morphism in @Asm(A) / I@.
idAsmSliceMor ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (i :: Type)
        (eqI :: i -> i -> Type)
        (relI :: i -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type)
        (grP :: x -> i -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSliceObj a app eqv i eqI relI x eqX relX grP ->
    AsmSliceMor a app eqv i eqI relI x eqX relX grP x eqX relX grP eqX
idAsmSliceMor k s ca slP@(MkAsmSliceObj morP) =
    MkAsmSliceMor
        slP
        slP
        (idAsmSetMor k s ca (asmSetMorDom morP))
        (asmSetIdLeft morP)

-- | Composition of slice morphisms in @Asm(A) / I@.
compAsmSliceMor ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (i :: Type)
        (eqI :: i -> i -> Type)
        (relI :: i -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type)
        (grP :: x -> i -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (relY :: y -> a -> Type)
        (grQ :: y -> i -> Type)
        (z :: Type)
        (eqZ :: z -> z -> Type)
        (relZ :: z -> a -> Type)
        (grR :: z -> i -> Type)
        (gr1 :: x -> y -> Type)
        (gr2 :: y -> z -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSliceMor a app eqv i eqI relI x eqX relX grP y eqY relY grQ gr1 ->
    AsmSliceMor a app eqv i eqI relI y eqY relY grQ z eqZ relZ grR gr2 ->
    AsmSliceMor a app eqv i eqI relI x eqX relX grP z eqZ relZ grR (AsmCompGr x y z gr1 gr2)
compAsmSliceMor k s ca (MkAsmSliceMor slP slQ m1 tri1) (MkAsmSliceMor _ slR m2 tri2) =
    let morQ = sliceProj slQ
        morR = sliceProj slR
        m12 = compAsmSetMor k s ca m1 m2
        eqAssoc = asmSetAssoc k s ca m1 m2 morR
        eqMid = asmSetCompCong k s ca m1 m1 (compAsmSetMor k s ca m2 morR) morQ (asmSetMorEqRefl m1) tri2
        tri12 = asmSetMorEqTrans (compAsmSetMor k s ca m1 morQ) (asmSetMorEqTrans (compAsmSetMor k s ca m1 (compAsmSetMor k s ca m2 morR)) eqAssoc eqMid) tri1
     in MkAsmSliceMor slP slR m12 tri12

-- | Slice left identity: @id ; m = m@.
asmSliceIdLeft ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (i :: Type)
        (eqI :: i -> i -> Type)
        (relI :: i -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type)
        (grP :: x -> i -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (relY :: y -> a -> Type)
        (grQ :: y -> i -> Type)
        (grM :: x -> y -> Type).
    AsmSliceMor a app eqv i eqI relI x eqX relX grP y eqY relY grQ grM ->
    AsmSliceMorEq a x relX y eqY (AsmCompGr x x y eqX grM) grM
asmSliceIdLeft slM = MkAsmSliceMorEq (asmSetIdLeft (sliceMor slM))

-- | Slice right identity: @m ; id = m@.
asmSliceIdRight ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (i :: Type)
        (eqI :: i -> i -> Type)
        (relI :: i -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type)
        (grP :: x -> i -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (relY :: y -> a -> Type)
        (grQ :: y -> i -> Type)
        (grM :: x -> y -> Type).
    AsmSliceMor a app eqv i eqI relI x eqX relX grP y eqY relY grQ grM ->
    AsmSliceMorEq a x relX y eqY (AsmCompGr x y y grM eqY) grM
asmSliceIdRight slM = MkAsmSliceMorEq (asmSetIdRight (sliceMor slM))

-- | Slice associativity.
asmSliceAssoc ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (i :: Type)
        (eqI :: i -> i -> Type)
        (relI :: i -> a -> Type)
        (w :: Type)
        (eqW :: w -> w -> Type)
        (relW :: w -> a -> Type)
        (grP :: w -> i -> Type)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type)
        (grQ :: x -> i -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (relY :: y -> a -> Type)
        (grR :: y -> i -> Type)
        (z :: Type)
        (eqZ :: z -> z -> Type)
        (relZ :: z -> a -> Type)
        (grS :: z -> i -> Type)
        (gr1 :: w -> x -> Type)
        (gr2 :: x -> y -> Type)
        (gr3 :: y -> z -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSliceMor a app eqv i eqI relI w eqW relW grP x eqX relX grQ gr1 ->
    AsmSliceMor a app eqv i eqI relI x eqX relX grQ y eqY relY grR gr2 ->
    AsmSliceMor a app eqv i eqI relI y eqY relY grR z eqZ relZ grS gr3 ->
    AsmSliceMorEq a w relW z eqZ (AsmCompGr w y z (AsmCompGr w x y gr1 gr2) gr3) (AsmCompGr w x z gr1 (AsmCompGr x y z gr2 gr3))
asmSliceAssoc k s ca m1 m2 m3 = MkAsmSliceMorEq (asmSetAssoc k s ca (sliceMor m1) (sliceMor m2) (sliceMor m3))

-- | Slice composition congruence.
asmSliceCompCong ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (i :: Type)
        (eqI :: i -> i -> Type)
        (relI :: i -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type)
        (grP :: x -> i -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (relY :: y -> a -> Type)
        (grQ :: y -> i -> Type)
        (z :: Type)
        (eqZ :: z -> z -> Type)
        (relZ :: z -> a -> Type)
        (grR :: z -> i -> Type)
        (grF1 :: x -> y -> Type)
        (grF2 :: x -> y -> Type)
        (grG1 :: y -> z -> Type)
        (grG2 :: y -> z -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSliceMor a app eqv i eqI relI x eqX relX grP y eqY relY grQ grF1 ->
    AsmSliceMor a app eqv i eqI relI x eqX relX grP y eqY relY grQ grF2 ->
    AsmSliceMor a app eqv i eqI relI y eqY relY grQ z eqZ relZ grR grG1 ->
    AsmSliceMor a app eqv i eqI relI y eqY relY grQ z eqZ relZ grR grG2 ->
    AsmSliceMorEq a x relX y eqY grF1 grF2 ->
    AsmSliceMorEq a y relY z eqZ grG1 grG2 ->
    AsmSliceMorEq a x relX z eqZ (AsmCompGr x y z grF1 grG1) (AsmCompGr x y z grF2 grG2)
asmSliceCompCong k s ca f1 f2 g1 g2 (MkAsmSliceMorEq ef) (MkAsmSliceMorEq eg) =
    MkAsmSliceMorEq (asmSetCompCong k s ca (sliceMor f1) (sliceMor f2) (sliceMor g1) (sliceMor g2) ef eg)

-- | Isomorphism in the slice category @Asm(A) / I@.
type AsmSliceIso ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    (a -> a -> Type) ->
    forall (i :: Type) ->
    (i -> i -> Type) ->
    (i -> a -> Type) ->
    forall (x :: Type) ->
    (x -> x -> Type) ->
    (x -> a -> Type) ->
    (x -> i -> Type) ->
    forall (y :: Type) ->
    (y -> y -> Type) ->
    (y -> a -> Type) ->
    (y -> i -> Type) ->
    (x -> y -> Type) ->
    (y -> x -> Type) ->
    Type
data AsmSliceIso a app eqv i eqI relI x eqX relX grP y eqY relY grQ grTo grFrom where
    MkAsmSliceIso ::
        forall
            (a :: Type)
            {m :: Matchability}
            (app :: a %m -> a %m -> a)
            (eqv :: a -> a -> Type)
            (i :: Type)
            (eqI :: i -> i -> Type)
            (relI :: i -> a -> Type)
            (x :: Type)
            (eqX :: x -> x -> Type)
            (relX :: x -> a -> Type)
            (grP :: x -> i -> Type)
            (y :: Type)
            (eqY :: y -> y -> Type)
            (relY :: y -> a -> Type)
            (grQ :: y -> i -> Type)
            (grTo :: x -> y -> Type)
            (grFrom :: y -> x -> Type).
        AsmSliceMor a app eqv i eqI relI x eqX relX grP y eqY relY grQ grTo ->
        AsmSliceMor a app eqv i eqI relI y eqY relY grQ x eqX relX grP grFrom ->
        AsmSliceMorEq a x relX x eqX (AsmCompGr x y x grTo grFrom) eqX ->
        AsmSliceMorEq a y relY y eqY (AsmCompGr y x y grFrom grTo) eqY ->
        AsmSliceIso a app eqv i eqI relI x eqX relX grP y eqY relY grQ grTo grFrom

-- ---------------------------------------------------------------------------
-- 3. Pullbacks and reindexing functor f* : Asm(A)/J -> Asm(A)/I
-- ---------------------------------------------------------------------------

-- | Setoid equivalence on the pullback carrier @RTPair d i@.
type AsmPbEq ::
    forall (d :: Type) (i :: Type) ->
    (d -> d -> Type) ->
    (i -> i -> Type) ->
    RTPair d i ->
    RTPair d i ->
    Type
data AsmPbEq d i eqD eqI p1 p2 where
    MkAsmPbEq ::
        forall (d :: Type) (i :: Type) (eqD :: d -> d -> Type) (eqI :: i -> i -> Type) {p1 :: RTPair d i} {p2 :: RTPair d i}.
        eqD (PairFst p1) (PairFst p2) ->
        eqI (PairSnd p1) (PairSnd p2) ->
        AsmPbEq d i eqD eqI p1 p2

-- | Realizability on the canonical pullback @D x_J I@ along @q : D -> J@ and @f : I -> J@.
type AsmPbReal ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    a ->
    a ->
    forall (d :: Type) ->
    (d -> a -> Type) ->
    forall (i :: Type) ->
    (i -> a -> Type) ->
    forall (j :: Type) ->
    (d -> j -> Type) ->
    (i -> j -> Type) ->
    RTPair d i ->
    a ->
    Type
data AsmPbReal a app k s d relD i relI j grQ grF p r where
    MkAsmPbReal ::
        forall
            (a :: Type)
            {m :: Matchability}
            (app :: a %m -> a %m -> a)
            (k :: a)
            (s :: a)
            (d :: Type)
            (relD :: d -> a -> Type)
            (i :: Type)
            (relI :: i -> a -> Type)
            (j :: Type)
            (grQ :: d -> j -> Type)
            (grF :: i -> j -> Type)
            {p :: RTPair d i}
            {vj :: j}
            {r :: a}.
        relD (PairFst p) (P1 app k r) ->
        relI (PairSnd p) (P2 app k s r) ->
        grQ (PairFst p) vj ->
        grF (PairSnd p) vj ->
        AsmPbReal a app k s d relD i relI j grQ grF p r

-- | Canonical pullback assembly @D x_J I@.
asmPbSet ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (d :: Type)
        (eqD :: d -> d -> Type)
        (relD :: d -> a -> Type)
        (i :: Type)
        (eqI :: i -> i -> Type)
        (relI :: i -> a -> Type)
        (j :: Type)
        (eqJ :: j -> j -> Type)
        (relJ :: j -> a -> Type)
        (grQ :: d -> j -> Type)
        (grF :: i -> j -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv d eqD relD j eqJ relJ grQ ->
    AsmSetMor a app eqv i eqI relI j eqJ relJ grF ->
    AsmSet a eqv (RTPair d i) (AsmPbEq d i eqD eqI) (AsmPbReal a app k s d relD i relI j grQ grF)
asmPbSet k s ca morQ morF = case morQ of
    MkAsmSetMor setD setJ _ _ hClQ _ _ -> case morF of
        MkAsmSetMor setI _ _ _ hClF _ _ ->
            MkAsmSet
                { asmSetRefl = MkAsmPbEq (asmSetRefl setD) (asmSetRefl setI)
                , asmSetSym = \(MkAsmPbEq ed ei) -> MkAsmPbEq (asmSetSym setD ed) (asmSetSym setI ei)
                , asmSetTrans = \(MkAsmPbEq ed1 ei1) (MkAsmPbEq ed2 ei2) ->
                    MkAsmPbEq (asmSetTrans setD ed1 ed2) (asmSetTrans setI ei1 ei2)
                , asmSetSat = \r1 r2 e12 (MkAsmPbReal rd ri dq fv) ->
                    case kiComb k s ca of
                        Reveal ki Refl -> case caApply ca r1 k of
                            Reveal r11 Refl -> case caApply ca r2 k of
                                Reveal r21 Refl -> case caApply ca r1 ki of
                                    Reveal r12 Refl -> case caApply ca r2 ki of
                                        Reveal r22 Refl ->
                                            MkAsmPbReal
                                                (asmSetSat setD r11 r21 (p1Eq k ca r1 r2 e12) rd)
                                                (asmSetSat setI r12 r22 (p2Eq k s ca r1 r2 e12) ri)
                                                dq
                                                fv
                , asmSetResp = \r (MkAsmPbEq ed ei) (MkAsmPbReal rd ri dq fv) ->
                    case kiComb k s ca of
                        Reveal ki Refl -> case caApply ca r k of
                            Reveal r1 Refl -> case caApply ca r ki of
                                Reveal r2 Refl ->
                                    MkAsmPbReal
                                        (asmSetResp setD r1 ed rd)
                                        (asmSetResp setI r2 ei ri)
                                        (hClQ r1 rd ed (asmSetRefl setJ) dq)
                                        (hClF r2 ri ei (asmSetRefl setJ) fv)
                }

-- | Graph of the first pullback projection @p1 : D x_J I -> D@.
type AsmPbFstGr :: forall (d :: Type) (i :: Type) -> (d -> d -> Type) -> RTPair d i -> d -> Type
data AsmPbFstGr d i eqD p vd' where
    MkAsmPbFstGr ::
        forall (d :: Type) (i :: Type) (eqD :: d -> d -> Type) {p :: RTPair d i} {vd' :: d}.
        eqD (PairFst p) vd' ->
        AsmPbFstGr d i eqD p vd'

-- | Graph of the second pullback projection @p2 : D x_J I -> I@.
type AsmPbSndGr :: forall (d :: Type) (i :: Type) -> (i -> i -> Type) -> RTPair d i -> i -> Type
data AsmPbSndGr d i eqI p vi' where
    MkAsmPbSndGr ::
        forall (d :: Type) (i :: Type) (eqI :: i -> i -> Type) {p :: RTPair d i} {vi' :: i}.
        eqI (PairSnd p) vi' ->
        AsmPbSndGr d i eqI p vi'

-- | First pullback projection @p1 : D x_J I -> D@.
asmPbFstMor ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (d :: Type)
        (eqD :: d -> d -> Type)
        (relD :: d -> a -> Type)
        (i :: Type)
        (eqI :: i -> i -> Type)
        (relI :: i -> a -> Type)
        (j :: Type)
        (eqJ :: j -> j -> Type)
        (relJ :: j -> a -> Type)
        (grQ :: d -> j -> Type)
        (grF :: i -> j -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv d eqD relD j eqJ relJ grQ ->
    AsmSetMor a app eqv i eqI relI j eqJ relJ grF ->
    AsmSetMor
        a
        app
        eqv
        (RTPair d i)
        (AsmPbEq d i eqD eqI)
        (AsmPbReal a app k s d relD i relI j grQ grF)
        d
        eqD
        relD
        (AsmPbFstGr d i eqD)
asmPbFstMor k s ca morQ morF =
    let setD = asmSetMorDom morQ
        pb = asmPbSet k s ca morQ morF
     in case mkPairOps k s ca of
            MkPairOps _ _ pFst lFst _ _ _ _ _ ->
                MkAsmSetMor
                    pb
                    setD
                    (\_ (MkAsmPbReal _ _ _ _) -> MkSomeAsmVal (MkAsmPbFstGr (asmSetRefl setD)))
                    (\_ _ _ _ (MkAsmPbEq ed _) (MkAsmPbFstGr e1) (MkAsmPbFstGr e2) -> asmSetTrans setD (asmSetSym setD e1) (asmSetTrans setD ed e2))
                    (\_ _ (MkAsmPbEq ed _) ey (MkAsmPbFstGr e1) -> MkAsmPbFstGr (asmSetTrans setD (asmSetSym setD ed) (asmSetTrans setD e1 ey)))
                    pFst
                    ( \r (MkAsmPbReal rd _ _ _) (MkAsmPbFstGr ed) -> case caApply ca r k of
                        Reveal r1 Refl -> case caApply ca pFst r of
                            Reveal cr Refl -> asmSetResp setD cr ed (asmSetSat setD cr r1 (lFst r) rd)
                    )

-- | Second pullback projection @p2 : D x_J I -> I@.
asmPbSndMor ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (d :: Type)
        (eqD :: d -> d -> Type)
        (relD :: d -> a -> Type)
        (i :: Type)
        (eqI :: i -> i -> Type)
        (relI :: i -> a -> Type)
        (j :: Type)
        (eqJ :: j -> j -> Type)
        (relJ :: j -> a -> Type)
        (grQ :: d -> j -> Type)
        (grF :: i -> j -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv d eqD relD j eqJ relJ grQ ->
    AsmSetMor a app eqv i eqI relI j eqJ relJ grF ->
    AsmSetMor
        a
        app
        eqv
        (RTPair d i)
        (AsmPbEq d i eqD eqI)
        (AsmPbReal a app k s d relD i relI j grQ grF)
        i
        eqI
        relI
        (AsmPbSndGr d i eqI)
asmPbSndMor k s ca morQ morF =
    let setI = asmSetMorDom morF
        pb = asmPbSet k s ca morQ morF
     in case mkPairOps k s ca of
            MkPairOps _ _ _ _ pSnd lSnd _ _ _ ->
                MkAsmSetMor
                    pb
                    setI
                    (\_ (MkAsmPbReal _ _ _ _) -> MkSomeAsmVal (MkAsmPbSndGr (asmSetRefl setI)))
                    (\_ _ _ _ (MkAsmPbEq _ ei) (MkAsmPbSndGr e1) (MkAsmPbSndGr e2) -> asmSetTrans setI (asmSetSym setI e1) (asmSetTrans setI ei e2))
                    (\_ _ (MkAsmPbEq _ ei) ey (MkAsmPbSndGr e1) -> MkAsmPbSndGr (asmSetTrans setI (asmSetSym setI ei) (asmSetTrans setI e1 ey)))
                    pSnd
                    ( \r (MkAsmPbReal _ ri _ _) (MkAsmPbSndGr ei) -> case kiComb k s ca of
                        Reveal ki Refl -> case caApply ca r ki of
                            Reveal r2 Refl -> case caApply ca pSnd r of
                                Reveal cr Refl -> asmSetResp setI cr ei (asmSetSat setI cr r2 (lSnd r) ri)
                    )

-- | Commuting pullback square: @p1 ; q = p2 ; f@.
asmPbSquare ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (d :: Type)
        (eqD :: d -> d -> Type)
        (relD :: d -> a -> Type)
        (i :: Type)
        (eqI :: i -> i -> Type)
        (relI :: i -> a -> Type)
        (j :: Type)
        (eqJ :: j -> j -> Type)
        (relJ :: j -> a -> Type)
        (grQ :: d -> j -> Type)
        (grF :: i -> j -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv d eqD relD j eqJ relJ grQ ->
    AsmSetMor a app eqv i eqI relI j eqJ relJ grF ->
    AsmSetMorEq
        a
        (RTPair d i)
        (AsmPbReal a app k s d relD i relI j grQ grF)
        j
        eqJ
        (AsmCompGr (RTPair d i) d j (AsmPbFstGr d i eqD) grQ)
        (AsmCompGr (RTPair d i) i j (AsmPbSndGr d i eqI) grF)
asmPbSquare k s ca morQ morF = case morQ of
    MkAsmSetMor setD setJ _ hFuncQ _ _ _ -> case morF of
        MkAsmSetMor setI _ _ hFuncF _ _ _ ->
            MkAsmSetMorEq
                ( \r (MkAsmPbReal rd ri dq fv) (MkAsmCompGr (MkAsmPbFstGr ed) dq') (MkAsmCompGr (MkAsmPbSndGr ei) fv') ->
                    case kiComb k s ca of
                        Reveal ki Refl -> case caApply ca r k of
                            Reveal r1 Refl -> case caApply ca r ki of
                                Reveal r2 Refl ->
                                    let e1 = hFuncQ r1 r1 (asmSetResp setD r1 ed rd) rd (asmSetSym setD ed) dq' dq
                                        e2 = hFuncF r2 r2 ri (asmSetResp setI r2 ei ri) ei fv fv'
                                     in asmSetTrans setJ e1 e2
                )

-- | Graph of the universal pullback mediator @<u, v> : Z -> D x_J I@.
type AsmPbFactorGr ::
    forall (z :: Type) (d :: Type) (i :: Type) ->
    (z -> d -> Type) ->
    (z -> i -> Type) ->
    z ->
    RTPair d i ->
    Type
data AsmPbFactorGr z d i grU grV vz p where
    MkAsmPbFactorGr ::
        forall (z :: Type) (d :: Type) (i :: Type) (grU :: z -> d -> Type) (grV :: z -> i -> Type) {vz :: z} {p :: RTPair d i}.
        grU vz (PairFst p) ->
        grV vz (PairSnd p) ->
        AsmPbFactorGr z d i grU grV vz p

-- | Universal pullback factoring morphism @<u, v> : Z -> D x_J I@.
asmPbFactorMor ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (z :: Type)
        (eqZ :: z -> z -> Type)
        (relZ :: z -> a -> Type)
        (d :: Type)
        (eqD :: d -> d -> Type)
        (relD :: d -> a -> Type)
        (i :: Type)
        (eqI :: i -> i -> Type)
        (relI :: i -> a -> Type)
        (j :: Type)
        (eqJ :: j -> j -> Type)
        (relJ :: j -> a -> Type)
        (grQ :: d -> j -> Type)
        (grF :: i -> j -> Type)
        (grU :: z -> d -> Type)
        (grV :: z -> i -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv d eqD relD j eqJ relJ grQ ->
    AsmSetMor a app eqv i eqI relI j eqJ relJ grF ->
    AsmSetMor a app eqv z eqZ relZ d eqD relD grU ->
    AsmSetMor a app eqv z eqZ relZ i eqI relI grV ->
    AsmSetMorEq a z relZ j eqJ (AsmCompGr z d j grU grQ) (AsmCompGr z i j grV grF) ->
    AsmSetMor
        a
        app
        eqv
        z
        eqZ
        relZ
        (RTPair d i)
        (AsmPbEq d i eqD eqI)
        (AsmPbReal a app k s d relD i relI j grQ grF)
        (AsmPbFactorGr z d i grU grV)
asmPbFactorMor k s ca morQ morF morU morV (MkAsmSetMorEq eqSq) =
    let pb = asmPbSet k s ca morQ morF
     in case morQ of
            MkAsmSetMor setD _ hTotQ _ _ _ _ -> case morF of
                MkAsmSetMor setI _ hTotF _ hClF _ _ -> case morU of
                    MkAsmSetMor setZ _ hTotU hFuncU hClU tu hTrU -> case morV of
                        MkAsmSetMor _ _ hTotV hFuncV hClV tv hTrV -> case mkPairOps k s ca of
                            po -> case mkFork1C k s ca po tu tv of
                                MkFork1C fc lF1 lF2 ->
                                    MkAsmSetMor
                                        setZ
                                        pb
                                        ( \r rz -> case hTotU r rz of
                                            MkSomeAsmVal gu -> case hTotV r rz of
                                                MkSomeAsmVal gv -> mkSomePairVal (MkAsmPbFactorGr gu gv)
                                        )
                                        ( \r1 r2 rz1 rz2 ez (MkAsmPbFactorGr u1 v1) (MkAsmPbFactorGr u2 v2) ->
                                            MkAsmPbEq (hFuncU r1 r2 rz1 rz2 ez u1 u2) (hFuncV r1 r2 rz1 rz2 ez v1 v2)
                                        )
                                        ( \r1 rz1 ez (MkAsmPbEq ed ei) (MkAsmPbFactorGr u1 v1) ->
                                            MkAsmPbFactorGr (hClU r1 rz1 ez ed u1) (hClV r1 rz1 ez ei v1)
                                        )
                                        fc
                                        ( \r rz (MkAsmPbFactorGr gu gv) -> case kiComb k s ca of
                                            Reveal ki Refl -> case caApply ca tu r of
                                                Reveal ru Refl -> case caApply ca tv r of
                                                    Reveal rv Refl -> case caApply ca fc r of
                                                        Reveal cr Refl -> case caApply ca cr k of
                                                            Reveal cr1 Refl -> case caApply ca cr ki of
                                                                Reveal cr2 Refl ->
                                                                    let rd = hTrU r rz gu
                                                                        ri = hTrV r rz gv
                                                                     in case hTotQ ru rd of
                                                                            MkSomeAsmVal dq -> case hTotF rv ri of
                                                                                MkSomeAsmVal fv ->
                                                                                    let ej = eqSq r rz (MkAsmCompGr gu dq) (MkAsmCompGr gv fv)
                                                                                        fv' = hClF rv ri (asmSetRefl setI) (asmSetSym (asmSetMorCod morQ) ej) fv
                                                                                     in MkAsmPbReal
                                                                                            (asmSetSat setD cr1 ru (lF1 r) rd)
                                                                                            (asmSetSat setI cr2 rv (lF2 r) ri)
                                                                                            dq
                                                                                            fv'
                                        )

-- | First beta law of the pullback mediator: @<u, v> ; p1 = u@.
asmPbBeta1 ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (z :: Type)
        (eqZ :: z -> z -> Type)
        (relZ :: z -> a -> Type)
        (d :: Type)
        (eqD :: d -> d -> Type)
        (relD :: d -> a -> Type)
        (i :: Type)
        (grU :: z -> d -> Type)
        (grV :: z -> i -> Type).
    AsmSetMor a app eqv z eqZ relZ d eqD relD grU ->
    AsmSetMorEq a z relZ d eqD (AsmCompGr z (RTPair d i) d (AsmPbFactorGr z d i grU grV) (AsmPbFstGr d i eqD)) grU
asmPbBeta1 (MkAsmSetMor setZ setD _ hFuncU _ _ _) =
    MkAsmSetMorEq
        ( \r rz (MkAsmCompGr (MkAsmPbFactorGr u1 _) (MkAsmPbFstGr ed)) u2 ->
            asmSetTrans setD (asmSetSym setD ed) (hFuncU r r rz rz (asmSetRefl setZ) u1 u2)
        )

-- | Second beta law of the pullback mediator: @<u, v> ; p2 = v@.
asmPbBeta2 ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (z :: Type)
        (eqZ :: z -> z -> Type)
        (relZ :: z -> a -> Type)
        (d :: Type)
        (i :: Type)
        (eqI :: i -> i -> Type)
        (relI :: i -> a -> Type)
        (grU :: z -> d -> Type)
        (grV :: z -> i -> Type).
    AsmSetMor a app eqv z eqZ relZ i eqI relI grV ->
    AsmSetMorEq a z relZ i eqI (AsmCompGr z (RTPair d i) i (AsmPbFactorGr z d i grU grV) (AsmPbSndGr d i eqI)) grV
asmPbBeta2 (MkAsmSetMor setZ setI _ hFuncV _ _ _) =
    MkAsmSetMorEq
        ( \r rz (MkAsmCompGr (MkAsmPbFactorGr _ v1) (MkAsmPbSndGr ei)) v2 ->
            asmSetTrans setI (asmSetSym setI ei) (hFuncV r r rz rz (asmSetRefl setZ) v1 v2)
        )

-- | Uniqueness of the pullback mediator: @h ; p1 = u@ and @h ; p2 = v@ imply @h = <u, v>@.
asmPbUnique ::
    forall
        (a :: Type)
        (eqv :: a -> a -> Type)
        (z :: Type)
        (relZ :: z -> a -> Type)
        (d :: Type)
        (eqD :: d -> d -> Type)
        (relD :: d -> a -> Type)
        (i :: Type)
        (eqI :: i -> i -> Type)
        (relI :: i -> a -> Type)
        (grU :: z -> d -> Type)
        (grV :: z -> i -> Type)
        (grH :: z -> RTPair d i -> Type).
    AsmSet a eqv d eqD relD ->
    AsmSet a eqv i eqI relI ->
    AsmSetMorEq a z relZ d eqD (AsmCompGr z (RTPair d i) d grH (AsmPbFstGr d i eqD)) grU ->
    AsmSetMorEq a z relZ i eqI (AsmCompGr z (RTPair d i) i grH (AsmPbSndGr d i eqI)) grV ->
    AsmSetMorEq a z relZ (RTPair d i) (AsmPbEq d i eqD eqI) grH (AsmPbFactorGr z d i grU grV)
asmPbUnique setD setI (MkAsmSetMorEq eq1) (MkAsmSetMorEq eq2) =
    MkAsmSetMorEq
        ( \r rz gh (MkAsmPbFactorGr gu gv) ->
            case gh of
                _ ->
                    -- Use identity projection witnesses from the pair in gh
                    MkAsmPbEq
                        (eq1 r rz (MkAsmCompGr gh (MkAsmPbFstGr (asmSetRefl setD))) gu)
                        (eq2 r rz (MkAsmCompGr gh (MkAsmPbSndGr (asmSetRefl setI))) gv)
        )

-- | Reindexing on objects: @f*(q : D -> J) = (p2 : D x_J I -> I)@ in @Asm(A) / I@.
asmReidxObj ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (i :: Type)
        (eqI :: i -> i -> Type)
        (relI :: i -> a -> Type)
        (j :: Type)
        (eqJ :: j -> j -> Type)
        (relJ :: j -> a -> Type)
        (d :: Type)
        (eqD :: d -> d -> Type)
        (relD :: d -> a -> Type)
        (grF :: i -> j -> Type)
        (grQ :: d -> j -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv i eqI relI j eqJ relJ grF ->
    AsmSliceObj a app eqv j eqJ relJ d eqD relD grQ ->
    AsmSliceObj a app eqv i eqI relI (RTPair d i) (AsmPbEq d i eqD eqI) (AsmPbReal a app k s d relD i relI j grQ grF) (AsmPbSndGr d i eqI)
asmReidxObj k s ca morF (MkAsmSliceObj morQ) =
    MkAsmSliceObj (asmPbSndMor k s ca morQ morF)

-- | Graph of the reindexed slice morphism @f*(m) : f*(D1) -> f*(D2)@ over @I@.
type AsmReidxMorGr ::
    forall (d1 :: Type) (d2 :: Type) (i :: Type) ->
    (d1 -> d2 -> Type) ->
    (i -> i -> Type) ->
    RTPair d1 i ->
    RTPair d2 i ->
    Type
data AsmReidxMorGr d1 d2 i grM eqI p1 p2 where
    MkAsmReidxMorGr ::
        forall (d1 :: Type) (d2 :: Type) (i :: Type) (grM :: d1 -> d2 -> Type) (eqI :: i -> i -> Type) {p1 :: RTPair d1 i} {p2 :: RTPair d2 i}.
        grM (PairFst p1) (PairFst p2) ->
        eqI (PairSnd p1) (PairSnd p2) ->
        AsmReidxMorGr d1 d2 i grM eqI p1 p2

-- | Reindexing on slice morphisms: @f*(m : D1 -> D2) : f*(D1) -> f*(D2)@ in @Asm(A) / I@.
asmReidxMor ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (i :: Type)
        (eqI :: i -> i -> Type)
        (relI :: i -> a -> Type)
        (j :: Type)
        (eqJ :: j -> j -> Type)
        (relJ :: j -> a -> Type)
        (d1 :: Type)
        (eqD1 :: d1 -> d1 -> Type)
        (relD1 :: d1 -> a -> Type)
        (grQ1 :: d1 -> j -> Type)
        (d2 :: Type)
        (eqD2 :: d2 -> d2 -> Type)
        (relD2 :: d2 -> a -> Type)
        (grQ2 :: d2 -> j -> Type)
        (grF :: i -> j -> Type)
        (grM :: d1 -> d2 -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv i eqI relI j eqJ relJ grF ->
    AsmSliceMor a app eqv j eqJ relJ d1 eqD1 relD1 grQ1 d2 eqD2 relD2 grQ2 grM ->
    AsmSliceMor
        a
        app
        eqv
        i
        eqI
        relI
        (RTPair d1 i)
        (AsmPbEq d1 i eqD1 eqI)
        (AsmPbReal a app k s d1 relD1 i relI j grQ1 grF)
        (AsmPbSndGr d1 i eqI)
        (RTPair d2 i)
        (AsmPbEq d2 i eqD2 eqI)
        (AsmPbReal a app k s d2 relD2 i relI j grQ2 grF)
        (AsmPbSndGr d2 i eqI)
        (AsmReidxMorGr d1 d2 i grM eqI)
asmReidxMor k s ca morF (MkAsmSliceMor slQ1@(MkAsmSliceObj morQ1) slQ2@(MkAsmSliceObj morQ2) morM (MkAsmSetMorEq triM)) =
    let setI = asmSetMorDom morF
        setJ = asmSetMorCod morF
        pb1 = asmPbSet k s ca morQ1 morF
        pb2 = asmPbSet k s ca morQ2 morF
     in case morM of
            MkAsmSetMor _ setD2 hTotM hFuncM hClM tm hTrM -> case morQ2 of
                MkAsmSetMor _ _ hTotQ2 _ hClQ2 _ _ -> case mkPairOps k s ca of
                    po@(MkPairOps _ _ pFst lFst pSnd lSnd _ _ _) -> case mkCompC k s ca tm pFst of
                        MkCompC t1 lT1 -> case mkFork1C k s ca po t1 pSnd of
                            MkFork1C fc lF1 lF2 ->
                                let morRe =
                                        MkAsmSetMor
                                            pb1
                                            pb2
                                            ( \r (MkAsmPbReal rd1 _ _ _) -> case caApply ca r k of
                                                Reveal r1 Refl -> case hTotM r1 rd1 of
                                                    MkSomeAsmVal gm -> mkSomePairVal (MkAsmReidxMorGr gm (asmSetRefl setI))
                                            )
                                            ( \r1 r2 (MkAsmPbReal rd1 _ _ _) (MkAsmPbReal rd2 _ _ _) (MkAsmPbEq ed ei) (MkAsmReidxMorGr m1 ei1) (MkAsmReidxMorGr m2 ei2) ->
                                                case caApply ca r1 k of
                                                    Reveal r11 Refl -> case caApply ca r2 k of
                                                        Reveal r21 Refl ->
                                                            MkAsmPbEq
                                                                (hFuncM r11 r21 rd1 rd2 ed m1 m2)
                                                                (asmSetTrans setI (asmSetSym setI ei1) (asmSetTrans setI ei ei2))
                                            )
                                            ( \r1 (MkAsmPbReal rd1 _ _ _) (MkAsmPbEq ed ei) (MkAsmPbEq ed' ei') (MkAsmReidxMorGr m1 ei1) ->
                                                case caApply ca r1 k of
                                                    Reveal r11 Refl ->
                                                        MkAsmReidxMorGr
                                                            (hClM r11 rd1 ed ed' m1)
                                                            (asmSetTrans setI (asmSetSym setI ei) (asmSetTrans setI ei1 ei'))
                                            )
                                            fc
                                            ( \r (MkAsmPbReal rd1 ri dq1 fv) (MkAsmReidxMorGr gm ei) ->
                                                case kiComb k s ca of
                                                    Reveal ki Refl -> case caApply ca r k of
                                                        Reveal r1 Refl -> case caApply ca r ki of
                                                            Reveal r2 Refl -> case caApply ca tm r1 of
                                                                Reveal rm Refl -> case caApply ca fc r of
                                                                    Reveal cr Refl -> case caApply ca cr k of
                                                                        Reveal cr1 Refl -> case caApply ca cr ki of
                                                                            Reveal cr2 Refl ->
                                                                                let rd2 = hTrM r1 rd1 gm
                                                                                    e1 = caTrans ca (lF1 r) (useComp ca tm (lT1 r) (lFst r))
                                                                                    e2 = caTrans ca (lF2 r) (lSnd r)
                                                                                 in case hTotQ2 rm rd2 of
                                                                                        MkSomeAsmVal dq2 ->
                                                                                            let ej = triM r1 rd1 (MkAsmCompGr gm dq2) dq1
                                                                                                dq2' = hClQ2 rm rd2 (asmSetRefl setD2) ej dq2
                                                                                                fv' = case morF of
                                                                                                    MkAsmSetMor _ _ _ _ hClF _ _ -> hClF r2 ri ei (asmSetRefl setJ) fv
                                                                                             in MkAsmPbReal
                                                                                                    (asmSetSat setD2 cr1 rm e1 rd2)
                                                                                                    (asmSetResp setI cr2 ei (asmSetSat setI cr2 r2 e2 ri))
                                                                                                    dq2'
                                                                                                    fv'
                                            )
                                    triRe =
                                        MkAsmSetMorEq
                                            ( \_ _ (MkAsmCompGr (MkAsmReidxMorGr _ ei1) (MkAsmPbSndGr ei2)) (MkAsmPbSndGr ei3) ->
                                                asmSetTrans setI (asmSetSym setI ei2) (asmSetTrans setI (asmSetSym setI ei1) ei3)
                                            )
                                 in MkAsmSliceMor (asmReidxObj k s ca morF slQ1) (asmReidxObj k s ca morF slQ2) morRe triRe

-- | Functoriality of @f*@ on identities: @f*(id) = id@.
asmReidxId ::
    forall
        (a :: Type)
        (eqv :: a -> a -> Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (k :: a)
        (s :: a)
        (i :: Type)
        (eqI :: i -> i -> Type)
        (relI :: i -> a -> Type)
        (j :: Type)
        (d :: Type)
        (eqD :: d -> d -> Type)
        (relD :: d -> a -> Type)
        (grQ :: d -> j -> Type)
        (grF :: i -> j -> Type).
    AsmSet a eqv d eqD relD ->
    AsmSet a eqv i eqI relI ->
    AsmSliceMorEq
        a
        (RTPair d i)
        (AsmPbReal a app k s d relD i relI j grQ grF)
        (RTPair d i)
        (AsmPbEq d i eqD eqI)
        (AsmReidxMorGr d d i eqD eqI)
        (AsmPbEq d i eqD eqI)
asmReidxId setD setI =
    MkAsmSliceMorEq
        ( MkAsmSetMorEq
            ( \_ _ (MkAsmReidxMorGr ed1 ei1) (MkAsmPbEq ed2 ei2) ->
                MkAsmPbEq (asmSetTrans setD (asmSetSym setD ed1) ed2) (asmSetTrans setI (asmSetSym setI ei1) ei2)
            )
        )

-- | Functoriality of @f*@ on composition: @f*(m1 ; m2) = f*(m1) ; f*(m2)@.
asmReidxComp ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (i :: Type)
        (eqI :: i -> i -> Type)
        (relI :: i -> a -> Type)
        (j :: Type)
        (eqJ :: j -> j -> Type)
        (relJ :: j -> a -> Type)
        (d1 :: Type)
        (eqD1 :: d1 -> d1 -> Type)
        (relD1 :: d1 -> a -> Type)
        (grQ1 :: d1 -> j -> Type)
        (d2 :: Type)
        (eqD2 :: d2 -> d2 -> Type)
        (relD2 :: d2 -> a -> Type)
        (grQ2 :: d2 -> j -> Type)
        (d3 :: Type)
        (eqD3 :: d3 -> d3 -> Type)
        (relD3 :: d3 -> a -> Type)
        (grQ3 :: d3 -> j -> Type)
        (grF :: i -> j -> Type)
        (gr1 :: d1 -> d2 -> Type)
        (gr2 :: d2 -> d3 -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv i eqI relI j eqJ relJ grF ->
    AsmSliceMor a app eqv j eqJ relJ d1 eqD1 relD1 grQ1 d2 eqD2 relD2 grQ2 gr1 ->
    AsmSliceMor a app eqv j eqJ relJ d2 eqD2 relD2 grQ2 d3 eqD3 relD3 grQ3 gr2 ->
    AsmSliceMorEq
        a
        (RTPair d1 i)
        (AsmPbReal a app k s d1 relD1 i relI j grQ1 grF)
        (RTPair d3 i)
        (AsmPbEq d3 i eqD3 eqI)
        (AsmReidxMorGr d1 d3 i (AsmCompGr d1 d2 d3 gr1 gr2) eqI)
        (AsmCompGr (RTPair d1 i) (RTPair d2 i) (RTPair d3 i) (AsmReidxMorGr d1 d2 i gr1 eqI) (AsmReidxMorGr d2 d3 i gr2 eqI))
asmReidxComp k _ ca morF sl1 sl2 =
    let setI = asmSetMorDom morF
     in case sliceMor sl1 of
            MkAsmSetMor setD1 _ _ hFunc1 _ t1 hTr1 -> case sliceMor sl2 of
                MkAsmSetMor _ _ _ hFunc2 _ _ _ ->
                    MkAsmSliceMorEq
                        ( MkAsmSetMorEq
                            ( \r (MkAsmPbReal rd1 _ _ _) (MkAsmReidxMorGr (MkAsmCompGr f1 g1) ei1) (MkAsmCompGr (MkAsmReidxMorGr f2 ei2a) (MkAsmReidxMorGr g2 ei2b)) ->
                                case caApply ca r k of
                                    Reveal r1 Refl -> case caApply ca t1 r1 of
                                        Reveal rt1 Refl ->
                                            let ed2 = hFunc1 r1 r1 rd1 rd1 (asmSetRefl setD1) f1 f2
                                                ed3 = hFunc2 rt1 rt1 (hTr1 r1 rd1 f1) (hTr1 r1 rd1 f2) ed2 g1 g2
                                                ei = asmSetTrans setI (asmSetSym setI ei1) (asmSetTrans setI ei2a ei2b)
                                             in MkAsmPbEq ed3 ei
                            )
                        )

-- | Congruence of @f*@: @m1 = m2@ implies @f*(m1) = f*(m2)@.
asmReidxCong ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (i :: Type)
        (eqI :: i -> i -> Type)
        (relI :: i -> a -> Type)
        (j :: Type)
        (d1 :: Type)
        (relD1 :: d1 -> a -> Type)
        (grQ1 :: d1 -> j -> Type)
        (d2 :: Type)
        (eqD2 :: d2 -> d2 -> Type)
        (grF :: i -> j -> Type)
        (gr1 :: d1 -> d2 -> Type)
        (gr2 :: d1 -> d2 -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSet a eqv i eqI relI ->
    AsmSliceMorEq a d1 relD1 d2 eqD2 gr1 gr2 ->
    AsmSliceMorEq
        a
        (RTPair d1 i)
        (AsmPbReal a app k s d1 relD1 i relI j grQ1 grF)
        (RTPair d2 i)
        (AsmPbEq d2 i eqD2 eqI)
        (AsmReidxMorGr d1 d2 i gr1 eqI)
        (AsmReidxMorGr d1 d2 i gr2 eqI)
asmReidxCong k _ ca setI (MkAsmSliceMorEq (MkAsmSetMorEq eqM)) =
    MkAsmSliceMorEq
        ( MkAsmSetMorEq
            ( \r (MkAsmPbReal rd1 _ _ _) (MkAsmReidxMorGr m1 ei1) (MkAsmReidxMorGr m2 ei2) ->
                case caApply ca r k of
                    Reveal r1 Refl ->
                        MkAsmPbEq (eqM r1 rd1 m1 m2) (asmSetTrans setI (asmSetSym setI ei1) ei2)
            )
        )

-- ---------------------------------------------------------------------------
-- 4. Left adjoint Sigma_f -| f*
-- ---------------------------------------------------------------------------

-- | Left adjoint @Sigma_f@ on objects: @Sigma_f(p : E -> I) = (p ; f : E -> J)@.
asmSigmaObj ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (i :: Type)
        (eqI :: i -> i -> Type)
        (relI :: i -> a -> Type)
        (j :: Type)
        (eqJ :: j -> j -> Type)
        (relJ :: j -> a -> Type)
        (e :: Type)
        (eqE :: e -> e -> Type)
        (relE :: e -> a -> Type)
        (grF :: i -> j -> Type)
        (grP :: e -> i -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv i eqI relI j eqJ relJ grF ->
    AsmSliceObj a app eqv i eqI relI e eqE relE grP ->
    AsmSliceObj a app eqv j eqJ relJ e eqE relE (AsmCompGr e i j grP grF)
asmSigmaObj k s ca morF (MkAsmSliceObj morP) =
    MkAsmSliceObj (compAsmSetMor k s ca morP morF)

-- | Left adjoint @Sigma_f@ on morphisms: same underlying morphism over @J@.
asmSigmaMor ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (i :: Type)
        (eqI :: i -> i -> Type)
        (relI :: i -> a -> Type)
        (j :: Type)
        (eqJ :: j -> j -> Type)
        (relJ :: j -> a -> Type)
        (e1 :: Type)
        (eqE1 :: e1 -> e1 -> Type)
        (relE1 :: e1 -> a -> Type)
        (grP1 :: e1 -> i -> Type)
        (e2 :: Type)
        (eqE2 :: e2 -> e2 -> Type)
        (relE2 :: e2 -> a -> Type)
        (grP2 :: e2 -> i -> Type)
        (grF :: i -> j -> Type)
        (grM :: e1 -> e2 -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv i eqI relI j eqJ relJ grF ->
    AsmSliceMor a app eqv i eqI relI e1 eqE1 relE1 grP1 e2 eqE2 relE2 grP2 grM ->
    AsmSliceMor a app eqv j eqJ relJ e1 eqE1 relE1 (AsmCompGr e1 i j grP1 grF) e2 eqE2 relE2 (AsmCompGr e2 i j grP2 grF) grM
asmSigmaMor k s ca morF (MkAsmSliceMor slP1 slP2 morM triM) =
    let morP2 = sliceProj slP2
        eqAssoc = asmSetMorEqSym (asmSetMorCod morF) (asmSetAssoc k s ca morM morP2 morF)
        eqStep = asmSetCompCong k s ca (compAsmSetMor k s ca morM morP2) (sliceProj slP1) morF morF triM (asmSetMorEqRefl morF)
     in MkAsmSliceMor
            (asmSigmaObj k s ca morF slP1)
            (asmSigmaObj k s ca morF slP2)
            morM
            (asmSetMorEqTrans (compAsmSetMor k s ca (compAsmSetMor k s ca morM morP2) morF) eqAssoc eqStep)

-- | Functoriality of @Sigma_f@ on identities.
asmSigmaId ::
    forall (a :: Type) (eqv :: a -> a -> Type) (e :: Type) (eqE :: e -> e -> Type) (relE :: e -> a -> Type).
    AsmSet a eqv e eqE relE ->
    AsmSliceMorEq a e relE e eqE eqE eqE
asmSigmaId setE = MkAsmSliceMorEq (MkAsmSetMorEq (\_ _ e1 e2 -> asmSetTrans setE (asmSetSym setE e1) e2))

-- | Functoriality of @Sigma_f@ on composition.
asmSigmaComp ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (e1 :: Type)
        (eqE1 :: e1 -> e1 -> Type)
        (relE1 :: e1 -> a -> Type)
        (e2 :: Type)
        (eqE2 :: e2 -> e2 -> Type)
        (relE2 :: e2 -> a -> Type)
        (e3 :: Type)
        (eqE3 :: e3 -> e3 -> Type)
        (relE3 :: e3 -> a -> Type)
        (gr1 :: e1 -> e2 -> Type)
        (gr2 :: e2 -> e3 -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv e1 eqE1 relE1 e2 eqE2 relE2 gr1 ->
    AsmSetMor a app eqv e2 eqE2 relE2 e3 eqE3 relE3 gr2 ->
    AsmSliceMorEq a e1 relE1 e3 eqE3 (AsmCompGr e1 e2 e3 gr1 gr2) (AsmCompGr e1 e2 e3 gr1 gr2)
asmSigmaComp k s ca m1 m2 = MkAsmSliceMorEq (asmSetMorEqRefl (compAsmSetMor k s ca m1 m2))

-- | Congruence of @Sigma_f@.
asmSigmaCong ::
    forall (a :: Type) (e1 :: Type) (relE1 :: e1 -> a -> Type) (e2 :: Type) (eqE2 :: e2 -> e2 -> Type) (gr1 :: e1 -> e2 -> Type) (gr2 :: e1 -> e2 -> Type).
    AsmSliceMorEq a e1 relE1 e2 eqE2 gr1 gr2 ->
    AsmSliceMorEq a e1 relE1 e2 eqE2 gr1 gr2
asmSigmaCong eqM = eqM

-- | Graph of the unit @eta_E : E -> f*(Sigma_f(E))@ over @I@: @e |-> (e, p(e))@.
type AsmSigmaUnitGr ::
    forall (e :: Type) (i :: Type) ->
    (e -> e -> Type) ->
    (e -> i -> Type) ->
    e ->
    RTPair e i ->
    Type
data AsmSigmaUnitGr e i eqE grP ve p where
    MkAsmSigmaUnitGr ::
        forall (e :: Type) (i :: Type) (eqE :: e -> e -> Type) (grP :: e -> i -> Type) {ve :: e} {p :: RTPair e i}.
        eqE ve (PairFst p) ->
        grP ve (PairSnd p) ->
        AsmSigmaUnitGr e i eqE grP ve p

-- | Unit @eta_E : E -> f*(Sigma_f(E))@ of @Sigma_f -| f*@.
asmSigmaUnit ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (i :: Type)
        (eqI :: i -> i -> Type)
        (relI :: i -> a -> Type)
        (j :: Type)
        (eqJ :: j -> j -> Type)
        (relJ :: j -> a -> Type)
        (e :: Type)
        (eqE :: e -> e -> Type)
        (relE :: e -> a -> Type)
        (grF :: i -> j -> Type)
        (grP :: e -> i -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv i eqI relI j eqJ relJ grF ->
    AsmSliceObj a app eqv i eqI relI e eqE relE grP ->
    AsmSliceMor
        a
        app
        eqv
        i
        eqI
        relI
        e
        eqE
        relE
        grP
        (RTPair e i)
        (AsmPbEq e i eqE eqI)
        (AsmPbReal a app k s e relE i relI j (AsmCompGr e i j grP grF) grF)
        (AsmPbSndGr e i eqI)
        (AsmSigmaUnitGr e i eqE grP)
asmSigmaUnit k s ca morF slP@(MkAsmSliceObj morP) =
    let sigP = asmSigmaObj k s ca morF slP
        pbP = asmReidxObj k s ca morF sigP
     in case morP of
            MkAsmSetMor setE setI hTotP hFuncP hClP tp hTrP -> case morF of
                MkAsmSetMor _ _ hTotF _ _ _ _ -> case mkPairOps k s ca of
                    po@(MkPairOps ic lawI _ _ _ _ _ _ _) -> case mkFork1C k s ca po ic tp of
                        MkFork1C fc lF1 lF2 ->
                            let morU =
                                    MkAsmSetMor
                                        setE
                                        (asmSetMorDom (sliceProj pbP))
                                        ( \r re -> case hTotP r re of
                                            MkSomeAsmVal gp -> mkSomePairVal (MkAsmSigmaUnitGr (asmSetRefl setE) gp)
                                        )
                                        ( \r1 r2 re1 re2 ee (MkAsmSigmaUnitGr e1 gp1) (MkAsmSigmaUnitGr e2 gp2) ->
                                            MkAsmPbEq (asmSetTrans setE (asmSetSym setE e1) (asmSetTrans setE ee e2)) (hFuncP r1 r2 re1 re2 ee gp1 gp2)
                                        )
                                        ( \r1 re1 ee (MkAsmPbEq ee' ei') (MkAsmSigmaUnitGr e1 gp1) ->
                                            MkAsmSigmaUnitGr
                                                (asmSetTrans setE (asmSetSym setE ee) (asmSetTrans setE e1 ee'))
                                                (hClP r1 re1 ee ei' gp1)
                                        )
                                        fc
                                        ( \r re (MkAsmSigmaUnitGr ee gp) -> case kiComb k s ca of
                                            Reveal ki Refl -> case caApply ca tp r of
                                                Reveal rp Refl -> case caApply ca fc r of
                                                    Reveal cr Refl -> case caApply ca cr k of
                                                        Reveal cr1 Refl -> case caApply ca cr ki of
                                                            Reveal cr2 Refl ->
                                                                let ri = hTrP r re gp
                                                                 in case hTotF rp ri of
                                                                        MkSomeAsmVal fv ->
                                                                            MkAsmPbReal
                                                                                (asmSetResp setE cr1 ee (asmSetSat setE cr1 r (caTrans ca (lF1 r) (lawI r)) re))
                                                                                (asmSetSat setI cr2 rp (lF2 r) ri)
                                                                                (MkAsmCompGr (hClP r re ee (asmSetRefl setI) gp) fv)
                                                                                fv
                                        )
                                triU =
                                    MkAsmSetMorEq
                                        ( \r re (MkAsmCompGr (MkAsmSigmaUnitGr _ gp1) (MkAsmPbSndGr ei)) gp2 ->
                                            asmSetTrans setI (asmSetSym setI ei) (hFuncP r r re re (asmSetRefl setE) gp1 gp2)
                                        )
                             in MkAsmSliceMor slP pbP morU triU

-- | Counit @eps_D : Sigma_f(f*(D)) -> D@ of @Sigma_f -| f*@ (= @p1@).
asmSigmaCounit ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (i :: Type)
        (eqI :: i -> i -> Type)
        (relI :: i -> a -> Type)
        (j :: Type)
        (eqJ :: j -> j -> Type)
        (relJ :: j -> a -> Type)
        (d :: Type)
        (eqD :: d -> d -> Type)
        (relD :: d -> a -> Type)
        (grF :: i -> j -> Type)
        (grQ :: d -> j -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv i eqI relI j eqJ relJ grF ->
    AsmSliceObj a app eqv j eqJ relJ d eqD relD grQ ->
    AsmSliceMor
        a
        app
        eqv
        j
        eqJ
        relJ
        (RTPair d i)
        (AsmPbEq d i eqD eqI)
        (AsmPbReal a app k s d relD i relI j grQ grF)
        (AsmCompGr (RTPair d i) i j (AsmPbSndGr d i eqI) grF)
        d
        eqD
        relD
        grQ
        (AsmPbFstGr d i eqD)
asmSigmaCounit k s ca morF slQ@(MkAsmSliceObj morQ) =
    MkAsmSliceMor
        (asmSigmaObj k s ca morF (asmReidxObj k s ca morF slQ))
        slQ
        (asmPbFstMor k s ca morQ morF)
        (asmPbSquare k s ca morQ morF)

-- | Graph of the @Sigma_f -| f*@ transpose @m^# : E -> f*(D)@ for @m : Sigma_f(E) -> D@.
type AsmSigmaTrGr ::
    forall (e :: Type) (d :: Type) (i :: Type) ->
    (e -> d -> Type) ->
    (e -> i -> Type) ->
    e ->
    RTPair d i ->
    Type
data AsmSigmaTrGr e d i grM grP ve p where
    MkAsmSigmaTrGr ::
        forall (e :: Type) (d :: Type) (i :: Type) (grM :: e -> d -> Type) (grP :: e -> i -> Type) {ve :: e} {p :: RTPair d i}.
        grM ve (PairFst p) ->
        grP ve (PairSnd p) ->
        AsmSigmaTrGr e d i grM grP ve p

-- | Transpose @m^# : E -> f*(D)@ of @m : Sigma_f(E) -> D@ along @Sigma_f -| f*@.
asmSigmaTranspose ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (i :: Type)
        (eqI :: i -> i -> Type)
        (relI :: i -> a -> Type)
        (j :: Type)
        (eqJ :: j -> j -> Type)
        (relJ :: j -> a -> Type)
        (e :: Type)
        (eqE :: e -> e -> Type)
        (relE :: e -> a -> Type)
        (grP :: e -> i -> Type)
        (d :: Type)
        (eqD :: d -> d -> Type)
        (relD :: d -> a -> Type)
        (grQ :: d -> j -> Type)
        (grF :: i -> j -> Type)
        (grM :: e -> d -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv i eqI relI j eqJ relJ grF ->
    AsmSliceObj a app eqv i eqI relI e eqE relE grP ->
    AsmSliceMor a app eqv j eqJ relJ e eqE relE (AsmCompGr e i j grP grF) d eqD relD grQ grM ->
    AsmSliceMor
        a
        app
        eqv
        i
        eqI
        relI
        e
        eqE
        relE
        grP
        (RTPair d i)
        (AsmPbEq d i eqD eqI)
        (AsmPbReal a app k s d relD i relI j grQ grF)
        (AsmPbSndGr d i eqI)
        (AsmSigmaTrGr e d i grM grP)
asmSigmaTranspose k s ca morF slP@(MkAsmSliceObj morP) (MkAsmSliceMor _ slQ@(MkAsmSliceObj morQ) morM (MkAsmSetMorEq triM)) =
    let pbQ = asmReidxObj k s ca morF slQ
     in case morP of
            MkAsmSetMor setE setI hTotP hFuncP hClP tp hTrP -> case morM of
                MkAsmSetMor _ setD hTotM hFuncM hClM tm hTrM -> case morQ of
                    MkAsmSetMor _ _ hTotQ _ hClQ _ _ -> case morF of
                        MkAsmSetMor _ _ hTotF _ _ _ _ -> case mkPairOps k s ca of
                            po -> case mkFork1C k s ca po tm tp of
                                MkFork1C fc lF1 lF2 ->
                                    let morTr =
                                            MkAsmSetMor
                                                setE
                                                (asmSetMorDom (sliceProj pbQ))
                                                ( \r re -> case hTotM r re of
                                                    MkSomeAsmVal gm -> case hTotP r re of
                                                        MkSomeAsmVal gp -> mkSomePairVal (MkAsmSigmaTrGr gm gp)
                                                )
                                                ( \r1 r2 re1 re2 ee (MkAsmSigmaTrGr m1 p1) (MkAsmSigmaTrGr m2 p2) ->
                                                    MkAsmPbEq (hFuncM r1 r2 re1 re2 ee m1 m2) (hFuncP r1 r2 re1 re2 ee p1 p2)
                                                )
                                                ( \r1 re1 ee (MkAsmPbEq ed ei) (MkAsmSigmaTrGr m1 p1) ->
                                                    MkAsmSigmaTrGr (hClM r1 re1 ee ed m1) (hClP r1 re1 ee ei p1)
                                                )
                                                fc
                                                ( \r re (MkAsmSigmaTrGr gm gp) -> case kiComb k s ca of
                                                    Reveal ki Refl -> case caApply ca tm r of
                                                        Reveal rm Refl -> case caApply ca tp r of
                                                            Reveal rp Refl -> case caApply ca fc r of
                                                                Reveal cr Refl -> case caApply ca cr k of
                                                                    Reveal cr1 Refl -> case caApply ca cr ki of
                                                                        Reveal cr2 Refl ->
                                                                            let rd = hTrM r re gm
                                                                                ri = hTrP r re gp
                                                                             in case hTotQ rm rd of
                                                                                    MkSomeAsmVal dq -> case hTotF rp ri of
                                                                                        MkSomeAsmVal fv ->
                                                                                            let ej = triM r re (MkAsmCompGr gm dq) (MkAsmCompGr gp fv)
                                                                                                dq' = hClQ rm rd (asmSetRefl setD) ej dq
                                                                                             in MkAsmPbReal
                                                                                                    (asmSetSat setD cr1 rm (lF1 r) rd)
                                                                                                    (asmSetSat setI cr2 rp (lF2 r) ri)
                                                                                                    dq'
                                                                                                    fv
                                                )
                                        triTr =
                                            MkAsmSetMorEq
                                                ( \r re (MkAsmCompGr (MkAsmSigmaTrGr _ gp1) (MkAsmPbSndGr ei)) gp2 ->
                                                    asmSetTrans setI (asmSetSym setI ei) (hFuncP r r re re (asmSetRefl setE) gp1 gp2)
                                                )
                                     in MkAsmSliceMor slP pbQ morTr triTr

-- | Adjunction beta law for @Sigma_f -| f*@: @Sigma_f(m^#) ; eps_D = m@.
asmSigmaAdjBeta ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (i :: Type)
        (e :: Type)
        (eqE :: e -> e -> Type)
        (relE :: e -> a -> Type)
        (grP :: e -> i -> Type)
        (d :: Type)
        (eqD :: d -> d -> Type)
        (relD :: d -> a -> Type)
        (grM :: e -> d -> Type).
    AsmSetMor a app eqv e eqE relE d eqD relD grM ->
    AsmSliceMorEq a e relE d eqD (AsmCompGr e (RTPair d i) d (AsmSigmaTrGr e d i grM grP) (AsmPbFstGr d i eqD)) grM
asmSigmaAdjBeta (MkAsmSetMor setE setD _ hFuncM _ _ _) =
    MkAsmSliceMorEq
        ( MkAsmSetMorEq
            ( \r re (MkAsmCompGr (MkAsmSigmaTrGr m1 _) (MkAsmPbFstGr ed)) m2 ->
                asmSetTrans setD (asmSetSym setD ed) (hFuncM r r re re (asmSetRefl setE) m1 m2)
            )
        )

-- | Adjunction eta law for @Sigma_f -| f*@: @(Sigma_f(h) ; eps_D)^# = h@.
asmSigmaAdjEta ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (k :: a)
        (s :: a)
        (i :: Type)
        (eqI :: i -> i -> Type)
        (relI :: i -> a -> Type)
        (j :: Type)
        (e :: Type)
        (eqE :: e -> e -> Type)
        (relE :: e -> a -> Type)
        (grP :: e -> i -> Type)
        (d :: Type)
        (eqD :: d -> d -> Type)
        (relD :: d -> a -> Type)
        (grQ :: d -> j -> Type)
        (grF :: i -> j -> Type)
        (grH :: e -> RTPair d i -> Type).
    AsmSliceMor
        a
        app
        eqv
        i
        eqI
        relI
        e
        eqE
        relE
        grP
        (RTPair d i)
        (AsmPbEq d i eqD eqI)
        (AsmPbReal a app k s d relD i relI j grQ grF)
        (AsmPbSndGr d i eqI)
        grH ->
    AsmSet a eqv d eqD relD ->
    AsmSet a eqv i eqI relI ->
    AsmSliceMorEq
        a
        e
        relE
        (RTPair d i)
        (AsmPbEq d i eqD eqI)
        (AsmSigmaTrGr e d i (AsmCompGr e (RTPair d i) d grH (AsmPbFstGr d i eqD)) grP)
        grH
asmSigmaAdjEta (MkAsmSliceMor _ _ (MkAsmSetMor setE _ _ hFuncH _ _ _) (MkAsmSetMorEq triH)) setD setI =
    MkAsmSliceMorEq
        ( MkAsmSetMorEq
            ( \r re (MkAsmSigmaTrGr (MkAsmCompGr h1 (MkAsmPbFstGr ed1)) gp1) h2 ->
                case hFuncH r r re re (asmSetRefl setE) h1 h2 of
                    MkAsmPbEq ed12 _ ->
                        let ei = triH r re (MkAsmCompGr h2 (MkAsmPbSndGr (asmSetRefl setI))) gp1
                         in MkAsmPbEq (asmSetTrans setD (asmSetSym setD ed1) ed12) (asmSetSym setI ei)
            )
        )

-- | Naturality of unit @eta@ for @Sigma_f -| f*@: @m ; eta_E2 = eta_E1 ; f*(Sigma_f(m))@.
asmSigmaUnitNat ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (i :: Type)
        (eqI :: i -> i -> Type)
        (relI :: i -> a -> Type)
        (e1 :: Type)
        (eqE1 :: e1 -> e1 -> Type)
        (relE1 :: e1 -> a -> Type)
        (grP1 :: e1 -> i -> Type)
        (e2 :: Type)
        (eqE2 :: e2 -> e2 -> Type)
        (relE2 :: e2 -> a -> Type)
        (grP2 :: e2 -> i -> Type)
        (grM :: e1 -> e2 -> Type).
    AsmSliceMor a app eqv i eqI relI e1 eqE1 relE1 grP1 e2 eqE2 relE2 grP2 grM ->
    AsmSliceMorEq
        a
        e1
        relE1
        (RTPair e2 i)
        (AsmPbEq e2 i eqE2 eqI)
        (AsmCompGr e1 e2 (RTPair e2 i) grM (AsmSigmaUnitGr e2 i eqE2 grP2))
        (AsmCompGr e1 (RTPair e1 i) (RTPair e2 i) (AsmSigmaUnitGr e1 i eqE1 grP1) (AsmReidxMorGr e1 e2 i grM eqI))
asmSigmaUnitNat (MkAsmSliceMor (MkAsmSliceObj (MkAsmSetMor _ setI _ _ _ _ _)) _ (MkAsmSetMor setE1 setE2 _ hFuncM _ _ _) (MkAsmSetMorEq triM)) =
    MkAsmSliceMorEq
        ( MkAsmSetMorEq
            ( \r re1 (MkAsmCompGr m1 (MkAsmSigmaUnitGr ee2 gp2)) (MkAsmCompGr (MkAsmSigmaUnitGr ee1 gp1) (MkAsmReidxMorGr m2 ei)) ->
                let em = hFuncM r r re1 (asmSetResp setE1 r ee1 re1) ee1 m1 m2
                    eEnd = asmSetTrans setE2 (asmSetSym setE2 ee2) em
                    eiEnd = asmSetTrans setI (triM r re1 (MkAsmCompGr m1 gp2) gp1) ei
                 in MkAsmPbEq eEnd eiEnd
            )
        )

-- | Naturality of counit @eps@ for @Sigma_f -| f*@: @Sigma_f(f*(m)) ; eps_D2 = eps_D1 ; m@.
asmSigmaCounitNat ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (i :: Type)
        (eqI :: i -> i -> Type)
        (relI :: i -> a -> Type)
        (j :: Type)
        (d1 :: Type)
        (eqD1 :: d1 -> d1 -> Type)
        (relD1 :: d1 -> a -> Type)
        (grQ1 :: d1 -> j -> Type)
        (d2 :: Type)
        (eqD2 :: d2 -> d2 -> Type)
        (relD2 :: d2 -> a -> Type)
        (grF :: i -> j -> Type)
        (grM :: d1 -> d2 -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv d1 eqD1 relD1 d2 eqD2 relD2 grM ->
    AsmSliceMorEq
        a
        (RTPair d1 i)
        (AsmPbReal a app k s d1 relD1 i relI j grQ1 grF)
        d2
        eqD2
        (AsmCompGr (RTPair d1 i) (RTPair d2 i) d2 (AsmReidxMorGr d1 d2 i grM eqI) (AsmPbFstGr d2 i eqD2))
        (AsmCompGr (RTPair d1 i) d1 d2 (AsmPbFstGr d1 i eqD1) grM)
asmSigmaCounitNat k _ ca (MkAsmSetMor setD1 setD2 _ hFuncM _ _ _) =
    MkAsmSliceMorEq
        ( MkAsmSetMorEq
            ( \r (MkAsmPbReal rd1 _ _ _) (MkAsmCompGr (MkAsmReidxMorGr m1 _) (MkAsmPbFstGr ed2)) (MkAsmCompGr (MkAsmPbFstGr ed1) m2) ->
                case caApply ca r k of
                    Reveal r1 Refl ->
                        asmSetTrans setD2 (asmSetSym setD2 ed2) (hFuncM r1 r1 rd1 (asmSetResp setD1 r1 ed1 rd1) ed1 m1 m2)
            )
        )

-- | First triangle identity for @Sigma_f -| f*@: @Sigma_f(eta_E) ; eps_(Sigma_f(E)) = id_(Sigma_f(E))@.
asmSigmaTriangle1 ::
    forall (a :: Type) (eqv :: a -> a -> Type) (e :: Type) (eqE :: e -> e -> Type) (relE :: e -> a -> Type) (i :: Type) (grP :: e -> i -> Type).
    AsmSet a eqv e eqE relE ->
    AsmSliceMorEq a e relE e eqE (AsmCompGr e (RTPair e i) e (AsmSigmaUnitGr e i eqE grP) (AsmPbFstGr e i eqE)) eqE
asmSigmaTriangle1 setE =
    MkAsmSliceMorEq
        ( MkAsmSetMorEq
            ( \_ _ (MkAsmCompGr (MkAsmSigmaUnitGr e1 _) (MkAsmPbFstGr e2)) e3 ->
                asmSetTrans setE (asmSetSym setE e2) (asmSetTrans setE (asmSetSym setE e1) e3)
            )
        )

-- | Second triangle identity for @Sigma_f -| f*@: @eta_(f*(D)) ; f*(eps_D) = id_(f*(D))@.
asmSigmaTriangle2 ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (k :: a)
        (s :: a)
        (i :: Type)
        (eqI :: i -> i -> Type)
        (relI :: i -> a -> Type)
        (j :: Type)
        (d :: Type)
        (eqD :: d -> d -> Type)
        (relD :: d -> a -> Type)
        (grQ :: d -> j -> Type)
        (grF :: i -> j -> Type).
    AsmSet a eqv d eqD relD ->
    AsmSet a eqv i eqI relI ->
    AsmSliceMorEq
        a
        (RTPair d i)
        (AsmPbReal a app k s d relD i relI j grQ grF)
        (RTPair d i)
        (AsmPbEq d i eqD eqI)
        ( AsmCompGr
            (RTPair d i)
            (RTPair (RTPair d i) i)
            (RTPair d i)
            (AsmSigmaUnitGr (RTPair d i) i (AsmPbEq d i eqD eqI) (AsmPbSndGr d i eqI))
            (AsmReidxMorGr (RTPair d i) d i (AsmPbFstGr d i eqD) eqI)
        )
        (AsmPbEq d i eqD eqI)
asmSigmaTriangle2 setD setI =
    MkAsmSliceMorEq
        ( MkAsmSetMorEq
            ( \_ _ (MkAsmCompGr (MkAsmSigmaUnitGr (MkAsmPbEq ed1 _) (MkAsmPbSndGr ei1)) (MkAsmReidxMorGr (MkAsmPbFstGr ed2) ei2)) (MkAsmPbEq ed3 ei3) ->
                MkAsmPbEq
                    (asmSetTrans setD (asmSetSym setD ed2) (asmSetTrans setD (asmSetSym setD ed1) ed3))
                    (asmSetTrans setI (asmSetSym setI ei2) (asmSetTrans setI (asmSetSym setI ei1) ei3))
            )
        )

-- ---------------------------------------------------------------------------
-- 5. Right adjoint f* -| Pi_f (dependent product in Asm(A))
-- ---------------------------------------------------------------------------

-- | Setoid equivalence on @Pi_f(E)@: bi-inclusion up to @eqE@ on realized fiber elements.
type AsmPiEq ::
    forall (a :: Type) ->
    forall (i :: Type) ->
    (i -> a -> Type) ->
    forall (j :: Type) ->
    (j -> j -> Type) ->
    forall (e :: Type) ->
    (e -> e -> Type) ->
    (i -> j -> Type) ->
    RTPair j (AsmSecRel i e) ->
    RTPair j (AsmSecRel i e) ->
    Type
data AsmPiEq a i relI j eqJ e eqE grF s1 s2 where
    MkAsmPiEq ::
        forall
            (a :: Type)
            (i :: Type)
            (relI :: i -> a -> Type)
            (j :: Type)
            (eqJ :: j -> j -> Type)
            (e :: Type)
            (eqE :: e -> e -> Type)
            (grF :: i -> j -> Type)
            {s1 :: RTPair j (AsmSecRel i e)}
            {s2 :: RTPair j (AsmSecRel i e)}.
        eqJ (PairFst s1) (PairFst s2) ->
        (forall {vi :: i} {w1 :: e}. foreach (ri :: a) -> relI vi ri -> grF vi (PairFst s1) -> PairSnd s1 vi w1 -> SomeEq e eqE (PairSnd s2 vi) w1) ->
        (forall {vi :: i} {w2 :: e}. foreach (ri :: a) -> relI vi ri -> grF vi (PairFst s2) -> PairSnd s2 vi w2 -> SomeEq e eqE (PairSnd s1 vi) w2) ->
        AsmPiEq a i relI j eqJ e eqE grF s1 s2

-- | Reflexivity of 'AsmPiEq'.
asmPiEqRefl ::
    forall (a :: Type) (eqv :: a -> a -> Type) (i :: Type) (relI :: i -> a -> Type) (j :: Type) (eqJ :: j -> j -> Type) (relJ :: j -> a -> Type) (e :: Type) (eqE :: e -> e -> Type) (relE :: e -> a -> Type) (grF :: i -> j -> Type) {s :: RTPair j (AsmSecRel i e)}.
    AsmSet a eqv j eqJ relJ ->
    AsmSet a eqv e eqE relE ->
    AsmPiEq a i relI j eqJ e eqE grF s s
asmPiEqRefl setJ setE =
    MkAsmPiEq
        (asmSetRefl setJ)
        (\_ _ _ s1 -> MkSomeEq s1 (asmSetRefl setE))
        (\_ _ _ s2 -> MkSomeEq s2 (asmSetRefl setE))

-- | Symmetry of 'AsmPiEq'.
asmPiEqSym ::
    forall (a :: Type) (eqv :: a -> a -> Type) (i :: Type) (relI :: i -> a -> Type) (j :: Type) (eqJ :: j -> j -> Type) (relJ :: j -> a -> Type) (e :: Type) (eqE :: e -> e -> Type) (grF :: i -> j -> Type) {s1 :: RTPair j (AsmSecRel i e)} {s2 :: RTPair j (AsmSecRel i e)}.
    AsmSet a eqv j eqJ relJ ->
    AsmPiEq a i relI j eqJ e eqE grF s1 s2 ->
    AsmPiEq a i relI j eqJ e eqE grF s2 s1
asmPiEqSym setJ (MkAsmPiEq ej fwd bwd) =
    MkAsmPiEq (asmSetSym setJ ej) bwd fwd

-- | Transitivity of 'AsmPiEq'.
asmPiEqTrans ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (i :: Type)
        (eqI :: i -> i -> Type)
        (relI :: i -> a -> Type)
        (j :: Type)
        (eqJ :: j -> j -> Type)
        (relJ :: j -> a -> Type)
        (e :: Type)
        (eqE :: e -> e -> Type)
        (relE :: e -> a -> Type)
        (grF :: i -> j -> Type)
        {s1 :: RTPair j (AsmSecRel i e)}
        {s2 :: RTPair j (AsmSecRel i e)}
        {s3 :: RTPair j (AsmSecRel i e)}.
    AsmSetMor a app eqv i eqI relI j eqJ relJ grF ->
    AsmSet a eqv e eqE relE ->
    AsmPiEq a i relI j eqJ e eqE grF s1 s2 ->
    AsmPiEq a i relI j eqJ e eqE grF s2 s3 ->
    AsmPiEq a i relI j eqJ e eqE grF s1 s3
asmPiEqTrans (MkAsmSetMor setI setJ _ _ hClF _ _) setE (MkAsmPiEq ej12 fwd12 bwd12) (MkAsmPiEq ej23 fwd23 bwd23) =
    MkAsmPiEq
        (asmSetTrans setJ ej12 ej23)
        ( \ri rvi fv1 sw1 -> case fwd12 ri rvi fv1 sw1 of
            MkSomeEq sw2 ew12 ->
                let fv2 = hClF ri rvi (asmSetRefl setI) ej12 fv1
                 in case fwd23 ri rvi fv2 sw2 of
                        MkSomeEq sw3 ew23 -> MkSomeEq sw3 (asmSetTrans setE ew12 ew23)
        )
        ( \ri rvi fv3 sw3 -> case bwd23 ri rvi fv3 sw3 of
            MkSomeEq sw2 ew32 ->
                let fv2 = hClF ri rvi (asmSetRefl setI) (asmSetSym setJ ej23) fv3
                 in case bwd12 ri rvi fv2 sw2 of
                        MkSomeEq sw1 ew21 -> MkSomeEq sw1 (asmSetTrans setE ew32 ew21)
        )

-- | Realizability on @Pi_f(p : E -> I)@: pair of base realizer @P1 r@ and section tracker @P2 r@.
type AsmPiReal ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    a ->
    a ->
    forall (i :: Type) ->
    (i -> i -> Type) ->
    (i -> a -> Type) ->
    forall (j :: Type) ->
    (j -> a -> Type) ->
    forall (e :: Type) ->
    (e -> e -> Type) ->
    (e -> a -> Type) ->
    (i -> j -> Type) ->
    (e -> i -> Type) ->
    RTPair j (AsmSecRel i e) ->
    a ->
    Type
data AsmPiReal a app k s i eqI relI j relJ e eqE relE grF grP pt r where
    MkAsmPiReal ::
        forall
            (a :: Type)
            {m :: Matchability}
            (app :: a %m -> a %m -> a)
            (k :: a)
            (s :: a)
            (i :: Type)
            (eqI :: i -> i -> Type)
            (relI :: i -> a -> Type)
            (j :: Type)
            (relJ :: j -> a -> Type)
            (e :: Type)
            (eqE :: e -> e -> Type)
            (relE :: e -> a -> Type)
            (grF :: i -> j -> Type)
            (grP :: e -> i -> Type)
            {pt :: RTPair j (AsmSecRel i e)}
            {r :: a}.
        relJ (PairFst pt) (P1 app k r) ->
        (forall {vi :: i}. foreach (ri :: a) -> relI vi ri -> grF vi (PairFst pt) -> SomeAsmVal e (PairSnd pt vi)) ->
        (forall {vi :: i} {ve :: e}. foreach (ri :: a) -> relI vi ri -> grF vi (PairFst pt) -> PairSnd pt vi ve -> grP ve vi) ->
        ( forall {v1 :: i} {v2 :: i} {w1 :: e} {w2 :: e}.
          foreach (ri1 :: a) (ri2 :: a) ->
          relI v1 ri1 ->
          relI v2 ri2 ->
          grF v1 (PairFst pt) ->
          eqI v1 v2 ->
          PairSnd pt v1 w1 ->
          PairSnd pt v2 w2 ->
          eqE w1 w2
        ) ->
        (forall {vi :: i} {ve :: e}. foreach (ri :: a) -> relI vi ri -> grF vi (PairFst pt) -> PairSnd pt vi ve -> relE ve (app (P2 app k s r) ri)) ->
        AsmPiReal a app k s i eqI relI j relJ e eqE relE grF grP pt r

-- | Dependent product assembly @Pi_f(p : E -> I)@.
asmPiSet ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (i :: Type)
        (eqI :: i -> i -> Type)
        (relI :: i -> a -> Type)
        (j :: Type)
        (eqJ :: j -> j -> Type)
        (relJ :: j -> a -> Type)
        (e :: Type)
        (eqE :: e -> e -> Type)
        (relE :: e -> a -> Type)
        (grF :: i -> j -> Type)
        (grP :: e -> i -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv i eqI relI j eqJ relJ grF ->
    AsmSetMor a app eqv e eqE relE i eqI relI grP ->
    AsmSet a eqv (RTPair j (AsmSecRel i e)) (AsmPiEq a i relI j eqJ e eqE grF) (AsmPiReal a app k s i eqI relI j relJ e eqE relE grF grP)
asmPiSet k s ca morF morP = case morF of
    MkAsmSetMor setI setJ _ _ hClF _ _ -> case morP of
        MkAsmSetMor setE _ _ _ hClP _ _ ->
            MkAsmSet
                { asmSetRefl = asmPiEqRefl setJ setE
                , asmSetSym = asmPiEqSym setJ
                , asmSetTrans = asmPiEqTrans morF setE
                , asmSetSat = \r1 r2 e12 (MkAsmPiReal rj hTot hSec hFunc hTr) ->
                    case kiComb k s ca of
                        Reveal ki Refl -> case caApply ca r1 k of
                            Reveal r11 Refl -> case caApply ca r2 k of
                                Reveal r21 Refl -> case caApply ca r1 ki of
                                    Reveal r12 Refl -> case caApply ca r2 ki of
                                        Reveal r22 Refl ->
                                            MkAsmPiReal
                                                (asmSetSat setJ r11 r21 (p1Eq k ca r1 r2 e12) rj)
                                                hTot
                                                hSec
                                                hFunc
                                                ( \ri rvi fv sw -> case caApply ca r12 ri of
                                                    Reveal a1 Refl -> case caApply ca r22 ri of
                                                        Reveal a2 Refl -> asmSetSat setE a1 a2 (caAppL ca ri (p2Eq k s ca r1 r2 e12)) (hTr ri rvi fv sw)
                                                )
                , asmSetResp = \r (MkAsmPiEq ej fwd bwd) (MkAsmPiReal rj hTot hSec hFunc hTr) ->
                    case kiComb k s ca of
                        Reveal ki Refl -> case caApply ca r k of
                            Reveal r1 Refl -> case caApply ca r ki of
                                Reveal r2 Refl ->
                                    MkAsmPiReal
                                        (asmSetResp setJ r1 ej rj)
                                        ( \ri rvi fv2 ->
                                            let fv1 = hClF ri rvi (asmSetRefl setI) (asmSetSym setJ ej) fv2
                                             in case hTot ri rvi fv1 of
                                                    MkSomeAsmVal sw1 -> case fwd ri rvi fv1 sw1 of
                                                        MkSomeEq sw2 _ -> MkSomeAsmVal sw2
                                        )
                                        ( \ri rvi fv2 sw2 -> case bwd ri rvi fv2 sw2 of
                                            MkSomeEq sw1 ew21 ->
                                                let fv1 = hClF ri rvi (asmSetRefl setI) (asmSetSym setJ ej) fv2
                                                 in case caApply ca r2 ri of
                                                        Reveal re1 Refl ->
                                                            hClP re1 (hTr ri rvi fv1 sw1) (asmSetSym setE ew21) (asmSetRefl setI) (hSec ri rvi fv1 sw1)
                                        )
                                        ( \ri1 ri2 rv1 rv2 fv21 ei sw21 sw22 ->
                                            let fv22 = hClF ri1 rv1 ei (asmSetRefl setJ) fv21
                                                fv11 = hClF ri1 rv1 (asmSetRefl setI) (asmSetSym setJ ej) fv21
                                             in case bwd ri1 rv1 fv21 sw21 of
                                                    MkSomeEq sw11 ew1 -> case bwd ri2 rv2 fv22 sw22 of
                                                        MkSomeEq sw12 ew2 ->
                                                            asmSetTrans setE ew1 (asmSetTrans setE (hFunc ri1 ri2 rv1 rv2 fv11 ei sw11 sw12) (asmSetSym setE ew2))
                                        )
                                        ( \ri rvi fv2 sw2 -> case bwd ri rvi fv2 sw2 of
                                            MkSomeEq sw1 ew21 ->
                                                let fv1 = hClF ri rvi (asmSetRefl setI) (asmSetSym setJ ej) fv2
                                                 in case caApply ca r2 ri of
                                                        Reveal re1 Refl -> asmSetResp setE re1 (asmSetSym setE ew21) (hTr ri rvi fv1 sw1)
                                        )
                }

-- | Graph of the structure projection @piProj : Pi_f(E) -> J@.
type AsmPiProjGr :: forall (j :: Type) (i :: Type) (e :: Type) -> (j -> j -> Type) -> RTPair j (AsmSecRel i e) -> j -> Type
data AsmPiProjGr j i e eqJ pt vj' where
    MkAsmPiProjGr ::
        forall (j :: Type) (i :: Type) (e :: Type) (eqJ :: j -> j -> Type) {pt :: RTPair j (AsmSecRel i e)} {vj' :: j}.
        eqJ (PairFst pt) vj' ->
        AsmPiProjGr j i e eqJ pt vj'

-- | Structure projection @piProj : Pi_f(E) -> J@.
asmPiProjMor ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (i :: Type)
        (eqI :: i -> i -> Type)
        (relI :: i -> a -> Type)
        (j :: Type)
        (eqJ :: j -> j -> Type)
        (relJ :: j -> a -> Type)
        (e :: Type)
        (eqE :: e -> e -> Type)
        (relE :: e -> a -> Type)
        (grF :: i -> j -> Type)
        (grP :: e -> i -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv i eqI relI j eqJ relJ grF ->
    AsmSetMor a app eqv e eqE relE i eqI relI grP ->
    AsmSetMor
        a
        app
        eqv
        (RTPair j (AsmSecRel i e))
        (AsmPiEq a i relI j eqJ e eqE grF)
        (AsmPiReal a app k s i eqI relI j relJ e eqE relE grF grP)
        j
        eqJ
        relJ
        (AsmPiProjGr j i e eqJ)
asmPiProjMor k s ca morF morP =
    let setJ = asmSetMorCod morF
        piS = asmPiSet k s ca morF morP
     in case mkPairOps k s ca of
            MkPairOps _ _ pFst lFst _ _ _ _ _ ->
                MkAsmSetMor
                    piS
                    setJ
                    (\_ (MkAsmPiReal _ _ _ _ _) -> MkSomeAsmVal (MkAsmPiProjGr (asmSetRefl setJ)))
                    (\_ _ _ _ (MkAsmPiEq ej _ _) (MkAsmPiProjGr e1) (MkAsmPiProjGr e2) -> asmSetTrans setJ (asmSetSym setJ e1) (asmSetTrans setJ ej e2))
                    (\_ _ (MkAsmPiEq ej _ _) ej' (MkAsmPiProjGr e1) -> MkAsmPiProjGr (asmSetTrans setJ (asmSetSym setJ ej) (asmSetTrans setJ e1 ej')))
                    pFst
                    ( \r (MkAsmPiReal rj _ _ _ _) (MkAsmPiProjGr ej) -> case caApply ca r k of
                        Reveal r1 Refl -> case caApply ca pFst r of
                            Reveal cr Refl -> asmSetResp setJ cr ej (asmSetSat setJ cr r1 (lFst r) rj)
                    )

-- | Dependent product object @Pi_f(E)@ in @Asm(A) / J@.
asmPiObj ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (i :: Type)
        (eqI :: i -> i -> Type)
        (relI :: i -> a -> Type)
        (j :: Type)
        (eqJ :: j -> j -> Type)
        (relJ :: j -> a -> Type)
        (e :: Type)
        (eqE :: e -> e -> Type)
        (relE :: e -> a -> Type)
        (grF :: i -> j -> Type)
        (grP :: e -> i -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv i eqI relI j eqJ relJ grF ->
    AsmSliceObj a app eqv i eqI relI e eqE relE grP ->
    AsmSliceObj
        a
        app
        eqv
        j
        eqJ
        relJ
        (RTPair j (AsmSecRel i e))
        (AsmPiEq a i relI j eqJ e eqE grF)
        (AsmPiReal a app k s i eqI relI j relJ e eqE relE grF grP)
        (AsmPiProjGr j i e eqJ)
asmPiObj k s ca morF (MkAsmSliceObj morP) =
    MkAsmSliceObj (asmPiProjMor k s ca morF morP)

-- | Graph of the evaluation counit @ev_E : f*(Pi_f(E)) -> E@ over @I@.
type AsmPiEvalGr ::
    forall (i :: Type) (j :: Type) (e :: Type) ->
    (e -> e -> Type) ->
    RTPair (RTPair j (AsmSecRel i e)) i ->
    e ->
    Type
data AsmPiEvalGr i j e eqE pt ve where
    MkAsmPiEvalGr ::
        forall (i :: Type) (j :: Type) (e :: Type) (eqE :: e -> e -> Type) {pt :: RTPair (RTPair j (AsmSecRel i e)) i} {ve :: e}.
        SomeEq e eqE (PairSnd (PairFst pt) (PairSnd pt)) ve ->
        AsmPiEvalGr i j e eqE pt ve

-- | Evaluation counit @ev_E : f*(Pi_f(E)) -> E@ of @f* -| Pi_f@.
asmPiEval ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (i :: Type)
        (eqI :: i -> i -> Type)
        (relI :: i -> a -> Type)
        (j :: Type)
        (eqJ :: j -> j -> Type)
        (relJ :: j -> a -> Type)
        (e :: Type)
        (eqE :: e -> e -> Type)
        (relE :: e -> a -> Type)
        (grF :: i -> j -> Type)
        (grP :: e -> i -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv i eqI relI j eqJ relJ grF ->
    AsmSliceObj a app eqv i eqI relI e eqE relE grP ->
    AsmSliceMor
        a
        app
        eqv
        i
        eqI
        relI
        (RTPair (RTPair j (AsmSecRel i e)) i)
        (AsmPbEq (RTPair j (AsmSecRel i e)) i (AsmPiEq a i relI j eqJ e eqE grF) eqI)
        (AsmPbReal a app k s (RTPair j (AsmSecRel i e)) (AsmPiReal a app k s i eqI relI j relJ e eqE relE grF grP) i relI j (AsmPiProjGr j i e eqJ) grF)
        (AsmPbSndGr (RTPair j (AsmSecRel i e)) i eqI)
        e
        eqE
        relE
        grP
        (AsmPiEvalGr i j e eqE)
asmPiEval k s ca morF slP@(MkAsmSliceObj morP) =
    let piObj = asmPiObj k s ca morF slP
        pbPi = asmReidxObj k s ca morF piObj
        pbSet = asmSetMorDom (sliceProj pbPi)
        piS = asmPiSet k s ca morF morP
     in case morF of
            MkAsmSetMor setI setJ _ _ hClF _ _ -> case morP of
                MkAsmSetMor setE _ _ _ _ _ _ -> case mkPairOps k s ca of
                    MkPairOps _ _ pFst lFst pSnd lSnd _ _ _ -> case mkCompC k s ca pSnd pFst of
                        MkCompC sF lSF -> case mkS1C s ca sF pSnd of
                            MkS1C evC lEv ->
                                let morEv =
                                        MkAsmSetMor
                                            pbSet
                                            setE
                                            ( \r (MkAsmPbReal (MkAsmPiReal _ hTot _ _ _) ri (MkAsmPiProjGr ej) fv) ->
                                                case kiComb k s ca of
                                                    Reveal ki Refl -> case caApply ca r ki of
                                                        Reveal r2 Refl ->
                                                            let fv' = hClF r2 ri (asmSetRefl setI) (asmSetSym setJ ej) fv
                                                             in case hTot r2 ri fv' of
                                                                    MkSomeAsmVal sw -> MkSomeAsmVal (MkAsmPiEvalGr (MkSomeEq sw (asmSetRefl setE)))
                                            )
                                            ( \r1 r2 (MkAsmPbReal (MkAsmPiReal _ _ _ hFunc1 _) ri1 (MkAsmPiProjGr ej1) fv1) (MkAsmPbReal _ ri2 (MkAsmPiProjGr ej2) fv2) (MkAsmPbEq (MkAsmPiEq _ _ bwd) ei) (MkAsmPiEvalGr (MkSomeEq sw1 ew1)) (MkAsmPiEvalGr (MkSomeEq sw2 ew2)) ->
                                                case kiComb k s ca of
                                                    Reveal ki Refl -> case caApply ca r1 ki of
                                                        Reveal r12 Refl -> case caApply ca r2 ki of
                                                            Reveal r22 Refl ->
                                                                let fv1' = hClF r12 ri1 (asmSetRefl setI) (asmSetSym setJ ej1) fv1
                                                                    fv2' = hClF r22 ri2 (asmSetRefl setI) (asmSetSym setJ ej2) fv2
                                                                 in case bwd r22 ri2 fv2' sw2 of
                                                                        MkSomeEq sw1' ew21 ->
                                                                            asmSetTrans
                                                                                setE
                                                                                ew1
                                                                                (asmSetTrans setE (hFunc1 r12 r22 ri1 ri2 fv1' ei sw1 sw1') (asmSetTrans setE (asmSetSym setE ew21) (asmSetSym setE ew2)))
                                            )
                                            ( \r1 (MkAsmPbReal rPi1 ri1 (MkAsmPiProjGr ej1) fv1) (MkAsmPbEq eqPi@(MkAsmPiEq ej12 fwd _) ei) ew12 (MkAsmPiEvalGr (MkSomeEq sw1 ew1)) ->
                                                case kiComb k s ca of
                                                    Reveal ki Refl -> case caApply ca r1 k of
                                                        Reveal r11 Refl -> case caApply ca r1 ki of
                                                            Reveal r12 Refl ->
                                                                let fv1' = hClF r12 ri1 (asmSetRefl setI) (asmSetSym setJ ej1) fv1
                                                                    fv2' = hClF r12 ri1 ei ej12 fv1'
                                                                    ri2 = asmSetResp setI r12 ei ri1
                                                                 in case fwd r12 ri1 fv1' sw1 of
                                                                        MkSomeEq sw2a ewA ->
                                                                            case asmSetResp piS r11 eqPi rPi1 of
                                                                                MkAsmPiReal _ hTot2 _ hFunc2 _ ->
                                                                                    case hTot2 r12 ri2 fv2' of
                                                                                        MkSomeAsmVal sw2b ->
                                                                                            let fv2a = hClF r12 ri1 (asmSetRefl setI) ej12 fv1'
                                                                                                ewAB = hFunc2 r12 r12 ri1 ri2 fv2a ei sw2a sw2b
                                                                                             in MkAsmPiEvalGr
                                                                                                    (MkSomeEq sw2b (asmSetTrans setE (asmSetSym setE ew12) (asmSetTrans setE ew1 (asmSetTrans setE ewA ewAB))))
                                            )
                                            evC
                                            ( \r (MkAsmPbReal (MkAsmPiReal _ _ _ _ hTr) ri (MkAsmPiProjGr ej) fv) (MkAsmPiEvalGr (MkSomeEq sw ew)) ->
                                                case kiComb k s ca of
                                                    Reveal ki Refl -> case caApply ca r k of
                                                        Reveal r1 Refl -> case caApply ca r ki of
                                                            Reveal r2 Refl -> case caApply ca r1 ki of
                                                                Reveal u Refl -> case caApply ca u r2 of
                                                                    Reveal ur2 Refl -> case caApply ca evC r of
                                                                        Reveal cr Refl ->
                                                                            let fv' = hClF r2 ri (asmSetRefl setI) (asmSetSym setJ ej) fv
                                                                                eSF = caTrans ca (useComp ca pSnd (lSF r) (lFst r)) (lSnd r1)
                                                                                eAll = useS1 ca pSnd r u (lEv r) eSF (lSnd r)
                                                                             in asmSetResp setE cr (asmSetSym setE ew) (asmSetSat setE cr ur2 eAll (hTr r2 ri fv' sw))
                                            )
                                    triEv =
                                        MkAsmSetMorEq
                                            ( \r (MkAsmPbReal (MkAsmPiReal _ _ hSec _ hTr) ri (MkAsmPiProjGr ej) fv) (MkAsmCompGr (MkAsmPiEvalGr (MkSomeEq sw ew)) gp) (MkAsmPbSndGr ei) ->
                                                case kiComb k s ca of
                                                    Reveal ki Refl -> case caApply ca r k of
                                                        Reveal r1 Refl -> case caApply ca r ki of
                                                            Reveal r2 Refl -> case caApply ca r1 ki of
                                                                Reveal u Refl -> case caApply ca u r2 of
                                                                    Reveal ur2 Refl ->
                                                                        let fv' = hClF r2 ri (asmSetRefl setI) (asmSetSym setJ ej) fv
                                                                            gp0 = hSec r2 ri fv' sw
                                                                            re0 = hTr r2 ri fv' sw
                                                                         in case morP of
                                                                                MkAsmSetMor _ _ _ hFuncP _ _ _ ->
                                                                                    asmSetTrans setI (hFuncP ur2 ur2 (asmSetResp setE ur2 (asmSetSym setE ew) re0) re0 ew gp gp0) ei
                                            )
                                 in MkAsmSliceMor pbPi slP morEv triEv

-- | Named fiberwise section relation produced by currying @h : f*(D) -> E@.
type PiLamSec ::
    forall (d :: Type) (i :: Type) (e :: Type) ->
    (RTPair d i -> e -> Type) ->
    d ->
    AsmSecRel i e
data PiLamSec d i e grH vd vi ve where
    MkPiLamSec ::
        forall (d :: Type) (i :: Type) (e :: Type) (grH :: RTPair d i -> e -> Type) {vd :: d} {vi :: i} {ve :: e}.
        grH (MkRTPair vd vi) ve ->
        PiLamSec d i e grH vd vi ve

-- | Graph of the @f* -| Pi_f@ transpose @lam(h) : D -> Pi_f(E)@ over @J@.
type AsmPiLamGr ::
    forall (a :: Type) ->
    forall (d :: Type) (i :: Type) ->
    (i -> a -> Type) ->
    forall (j :: Type) ->
    (j -> j -> Type) ->
    forall (e :: Type) ->
    (e -> e -> Type) ->
    (d -> j -> Type) ->
    (i -> j -> Type) ->
    (RTPair d i -> e -> Type) ->
    d ->
    RTPair j (AsmSecRel i e) ->
    Type
data AsmPiLamGr a d i relI j eqJ e eqE grQ grF grH vd pt where
    MkAsmPiLamGr ::
        forall
            (a :: Type)
            (d :: Type)
            (i :: Type)
            (relI :: i -> a -> Type)
            (j :: Type)
            (eqJ :: j -> j -> Type)
            (e :: Type)
            (eqE :: e -> e -> Type)
            (grQ :: d -> j -> Type)
            (grF :: i -> j -> Type)
            (grH :: RTPair d i -> e -> Type)
            {vd :: d}
            {pt :: RTPair j (AsmSecRel i e)}.
        grQ vd (PairFst pt) ->
        AsmPiEq a i relI j eqJ e eqE grF (MkRTPair (PairFst pt) (PiLamSec d i e grH vd)) pt ->
        AsmPiLamGr a d i relI j eqJ e eqE grQ grF grH vd pt

-- | Adjunction transpose @lam(h) : D -> Pi_f(E)@ for any slice morphism @h : f*(D) -> E@.
asmPiLam ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (i :: Type)
        (eqI :: i -> i -> Type)
        (relI :: i -> a -> Type)
        (j :: Type)
        (eqJ :: j -> j -> Type)
        (relJ :: j -> a -> Type)
        (d :: Type)
        (eqD :: d -> d -> Type)
        (relD :: d -> a -> Type)
        (grQ :: d -> j -> Type)
        (e :: Type)
        (eqE :: e -> e -> Type)
        (relE :: e -> a -> Type)
        (grP :: e -> i -> Type)
        (grF :: i -> j -> Type)
        (grH :: RTPair d i -> e -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv i eqI relI j eqJ relJ grF ->
    AsmSliceObj a app eqv j eqJ relJ d eqD relD grQ ->
    AsmSliceObj a app eqv i eqI relI e eqE relE grP ->
    AsmSliceMor
        a
        app
        eqv
        i
        eqI
        relI
        (RTPair d i)
        (AsmPbEq d i eqD eqI)
        (AsmPbReal a app k s d relD i relI j grQ grF)
        (AsmPbSndGr d i eqI)
        e
        eqE
        relE
        grP
        grH ->
    AsmSliceMor
        a
        app
        eqv
        j
        eqJ
        relJ
        d
        eqD
        relD
        grQ
        (RTPair j (AsmSecRel i e))
        (AsmPiEq a i relI j eqJ e eqE grF)
        (AsmPiReal a app k s i eqI relI j relJ e eqE relE grF grP)
        (AsmPiProjGr j i e eqJ)
        (AsmPiLamGr a d i relI j eqJ e eqE grQ grF grH)
asmPiLam k s ca morF slQ@(MkAsmSliceObj morQ) slP@(MkAsmSliceObj morP) (MkAsmSliceMor _ _ morH (MkAsmSetMorEq triH)) =
    let piObj = asmPiObj k s ca morF slP
        piS = asmPiSet k s ca morF morP
     in case morF of
            MkAsmSetMor setI setJ _ _ hClF _ _ -> case morQ of
                MkAsmSetMor setD _ hTotQ hFuncQ hClQ tq hTrQ -> case morP of
                    MkAsmSetMor setE _ hTotP _ hClP _ _ -> case morH of
                        MkAsmSetMor _ _ hTotH hFuncH _ th hTrH -> case mkPairOps k s ca of
                            po@(MkPairOps _ _ _ _ _ _ pp p1L p2L) -> case mkB2C k s ca th pp of
                                MkB2C cLam lCLam -> case mkFork1C k s ca po tq cLam of
                                    MkFork1C tLam lF1 lF2 ->
                                        let mkPairReal ::
                                                forall {vd :: d} {vi :: i} {vj :: j}.
                                                foreach (rd :: a) (ri :: a) ->
                                                relD vd rd ->
                                                relI vi ri ->
                                                grQ vd vj ->
                                                grF vi vj ->
                                                AsmPbReal a app k s d relD i relI j grQ grF (MkRTPair vd vi) (app (app pp rd) ri)
                                            mkPairReal rd ri rvd rvi dq fv =
                                                case kiComb k s ca of
                                                    Reveal ki Refl -> case apply2 ca pp rd ri of
                                                        Reveal pdr Refl -> case caApply ca pdr k of
                                                            Reveal pdr1 Refl -> case caApply ca pdr ki of
                                                                Reveal pdr2 Refl ->
                                                                    MkAsmPbReal
                                                                        (asmSetSat setD pdr1 rd (p1L rd ri) rvd)
                                                                        (asmSetSat setI pdr2 ri (p2L rd ri) rvi)
                                                                        dq
                                                                        fv
                                            morLam =
                                                MkAsmSetMor
                                                    setD
                                                    piS
                                                    ( \rd rvd -> case hTotQ rd rvd of
                                                        MkSomeAsmVal dq -> mkSomePairVal (MkAsmPiLamGr dq (asmPiEqRefl setJ setE))
                                                    )
                                                    ( \rd1 rd2 rvd1 rvd2 ed (MkAsmPiLamGr dq1 eq1) (MkAsmPiLamGr dq2 eq2) ->
                                                        let ej = hFuncQ rd1 rd2 rvd1 rvd2 ed dq1 dq2
                                                            eqMid =
                                                                MkAsmPiEq
                                                                    ej
                                                                    ( \ri rvi fv1 (MkPiLamSec h1) ->
                                                                        let fv2 = hClF ri rvi (asmSetRefl setI) ej fv1
                                                                            rpb1 = mkPairReal rd1 ri rvd1 rvi dq1 fv1
                                                                            rpb2 = mkPairReal rd2 ri rvd2 rvi dq2 fv2
                                                                         in case apply2 ca pp rd1 ri of
                                                                                Reveal p1 Refl -> case apply2 ca pp rd2 ri of
                                                                                    Reveal p2 Refl -> case hTotH p2 rpb2 of
                                                                                        MkSomeAsmVal h2 ->
                                                                                            MkSomeEq (MkPiLamSec h2) (hFuncH p1 p2 rpb1 rpb2 (MkAsmPbEq ed (asmSetRefl setI)) h1 h2)
                                                                    )
                                                                    ( \ri rvi fv2 (MkPiLamSec h2) ->
                                                                        let fv1 = hClF ri rvi (asmSetRefl setI) (asmSetSym setJ ej) fv2
                                                                            rpb1 = mkPairReal rd1 ri rvd1 rvi dq1 fv1
                                                                            rpb2 = mkPairReal rd2 ri rvd2 rvi dq2 fv2
                                                                         in case apply2 ca pp rd1 ri of
                                                                                Reveal p1 Refl -> case apply2 ca pp rd2 ri of
                                                                                    Reveal p2 Refl -> case hTotH p1 rpb1 of
                                                                                        MkSomeAsmVal h1 ->
                                                                                            MkSomeEq (MkPiLamSec h1) (hFuncH p2 p1 rpb2 rpb1 (MkAsmPbEq (asmSetSym setD ed) (asmSetRefl setI)) h2 h1)
                                                                    )
                                                         in asmPiEqTrans morF setE (asmPiEqSym setJ eq1) (asmPiEqTrans morF setE eqMid eq2)
                                                    )
                                                    ( \rd1 rvd1 ed eqPi@(MkAsmPiEq ej12 _ _) (MkAsmPiLamGr dq1 eq1) ->
                                                        let dq2 = hClQ rd1 rvd1 ed ej12 dq1
                                                            eqSec =
                                                                MkAsmPiEq
                                                                    (asmSetSym setJ ej12)
                                                                    ( \ri rvi fv2 (MkPiLamSec h2) ->
                                                                        let fv1 = hClF ri rvi (asmSetRefl setI) (asmSetSym setJ ej12) fv2
                                                                            rpb1 = mkPairReal rd1 ri rvd1 rvi dq1 fv1
                                                                            rpb2 = mkPairReal rd1 ri (asmSetResp setD rd1 ed rvd1) rvi dq2 fv2
                                                                         in case apply2 ca pp rd1 ri of
                                                                                Reveal p1 Refl -> case hTotH p1 rpb1 of
                                                                                    MkSomeAsmVal h1 ->
                                                                                        MkSomeEq (MkPiLamSec h1) (hFuncH p1 p1 rpb2 rpb1 (MkAsmPbEq (asmSetSym setD ed) (asmSetRefl setI)) h2 h1)
                                                                    )
                                                                    ( \ri rvi fv1 (MkPiLamSec h1) ->
                                                                        let fv2 = hClF ri rvi (asmSetRefl setI) ej12 fv1
                                                                            rpb1 = mkPairReal rd1 ri rvd1 rvi dq1 fv1
                                                                            rpb2 = mkPairReal rd1 ri (asmSetResp setD rd1 ed rvd1) rvi dq2 fv2
                                                                         in case apply2 ca pp rd1 ri of
                                                                                Reveal p1 Refl -> case hTotH p1 rpb2 of
                                                                                    MkSomeAsmVal h2 ->
                                                                                        MkSomeEq (MkPiLamSec h2) (hFuncH p1 p1 rpb1 rpb2 (MkAsmPbEq ed (asmSetRefl setI)) h1 h2)
                                                                    )
                                                         in MkAsmPiLamGr dq2 (asmPiEqTrans morF setE eqSec (asmPiEqTrans morF setE eq1 eqPi))
                                                    )
                                                    tLam
                                                    ( \rd rvd (MkAsmPiLamGr dq eqPi) -> case kiComb k s ca of
                                                        Reveal ki Refl -> case caApply ca tq rd of
                                                            Reveal rjq Refl -> case caApply ca tLam rd of
                                                                Reveal cr Refl -> case caApply ca cr k of
                                                                    Reveal cr1 Refl -> case caApply ca cr ki of
                                                                        Reveal cr2 Refl ->
                                                                            let rPiSelf =
                                                                                    MkAsmPiReal
                                                                                        (asmSetSat setJ cr1 rjq (lF1 rd) (hTrQ rd rvd dq))
                                                                                        ( \ri rvi fv ->
                                                                                            let rpb = mkPairReal rd ri rvd rvi dq fv
                                                                                             in case apply2 ca pp rd ri of
                                                                                                    Reveal pdr Refl -> case hTotH pdr rpb of
                                                                                                        MkSomeAsmVal hw -> MkSomeAsmVal (MkPiLamSec hw)
                                                                                        )
                                                                                        ( \ri rvi fv (MkPiLamSec hw) ->
                                                                                            let rpb = mkPairReal rd ri rvd rvi dq fv
                                                                                             in case apply2 ca pp rd ri of
                                                                                                    Reveal pdr Refl -> case caApply ca th pdr of
                                                                                                        Reveal reh Refl ->
                                                                                                            let rve = hTrH pdr rpb hw
                                                                                                             in case hTotP reh rve of
                                                                                                                    MkSomeAsmVal gp ->
                                                                                                                        let ei = triH pdr rpb (MkAsmCompGr hw gp) (MkAsmPbSndGr (asmSetRefl setI))
                                                                                                                         in hClP reh rve (asmSetRefl setE) ei gp
                                                                                        )
                                                                                        ( \ri1 ri2 rv1 rv2 fv1 ei (MkPiLamSec h1) (MkPiLamSec h2) ->
                                                                                            let fv2 = hClF ri1 rv1 ei (asmSetRefl setJ) fv1
                                                                                                rpb1 = mkPairReal rd ri1 rvd rv1 dq fv1
                                                                                                rpb2 = mkPairReal rd ri2 rvd rv2 dq fv2
                                                                                             in case apply2 ca pp rd ri1 of
                                                                                                    Reveal p1 Refl -> case apply2 ca pp rd ri2 of
                                                                                                        Reveal p2 Refl ->
                                                                                                            hFuncH p1 p2 rpb1 rpb2 (MkAsmPbEq (asmSetRefl setD) ei) h1 h2
                                                                                        )
                                                                                        ( \ri rvi fv (MkPiLamSec hw) ->
                                                                                            let rpb = mkPairReal rd ri rvd rvi dq fv
                                                                                             in case apply2 ca pp rd ri of
                                                                                                    Reveal pdr Refl -> case caApply ca th pdr of
                                                                                                        Reveal reh Refl -> case caApply ca cr2 ri of
                                                                                                            Reveal u2 Refl ->
                                                                                                                let eAll = caTrans ca (caAppL ca ri (lF2 rd)) (lCLam rd ri)
                                                                                                                 in asmSetSat setE u2 reh eAll (hTrH pdr rpb hw)
                                                                                        )
                                                                             in asmSetResp piS cr eqPi rPiSelf
                                                    )
                                            triLam =
                                                MkAsmSetMorEq
                                                    ( \rd rvd (MkAsmCompGr (MkAsmPiLamGr dq1 (MkAsmPiEq ej1 _ _)) (MkAsmPiProjGr ej2)) dq2 ->
                                                        asmSetTrans setJ (asmSetSym setJ ej2) (asmSetTrans setJ (asmSetSym setJ ej1) (hFuncQ rd rd rvd rvd (asmSetRefl setD) dq1 dq2))
                                                    )
                                         in MkAsmSliceMor slQ piObj morLam triLam

-- | Adjunction beta law for @f* -| Pi_f@: @f*(lam(h)) ; ev_E = h@.
asmPiBeta ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (i :: Type)
        (eqI :: i -> i -> Type)
        (relI :: i -> a -> Type)
        (j :: Type)
        (eqJ :: j -> j -> Type)
        (relJ :: j -> a -> Type)
        (d :: Type)
        (eqD :: d -> d -> Type)
        (relD :: d -> a -> Type)
        (grQ :: d -> j -> Type)
        (e :: Type)
        (eqE :: e -> e -> Type)
        (relE :: e -> a -> Type)
        (grP :: e -> i -> Type)
        (grF :: i -> j -> Type)
        (grH :: RTPair d i -> e -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv i eqI relI j eqJ relJ grF ->
    AsmSetMor a app eqv d eqD relD j eqJ relJ grQ ->
    AsmSliceMor
        a
        app
        eqv
        i
        eqI
        relI
        (RTPair d i)
        (AsmPbEq d i eqD eqI)
        (AsmPbReal a app k s d relD i relI j grQ grF)
        (AsmPbSndGr d i eqI)
        e
        eqE
        relE
        grP
        grH ->
    AsmSliceMorEq
        a
        (RTPair d i)
        (AsmPbReal a app k s d relD i relI j grQ grF)
        e
        eqE
        ( AsmCompGr
            (RTPair d i)
            (RTPair (RTPair j (AsmSecRel i e)) i)
            e
            (AsmReidxMorGr d (RTPair j (AsmSecRel i e)) i (AsmPiLamGr a d i relI j eqJ e eqE grQ grF grH) eqI)
            (AsmPiEvalGr i j e eqE)
        )
        grH
asmPiBeta k s ca morF morQ (MkAsmSliceMor _ _ (MkAsmSetMor pbSet setE _ hFuncH _ _ _) _) =
    case morF of
        MkAsmSetMor setI setJ _ _ hClF _ _ -> case morQ of
            MkAsmSetMor setD _ _ hFuncQ _ _ _ ->
                MkAsmSliceMorEq
                    ( MkAsmSetMorEq
                        ( \r rpb@(MkAsmPbReal rvd rvi dq0 fv0) (MkAsmCompGr (MkAsmReidxMorGr (MkAsmPiLamGr dq1 (MkAsmPiEq ej1 _ bwd1)) ei) (MkAsmPiEvalGr (MkSomeEq sw ew1))) h2 ->
                            case kiComb k s ca of
                                Reveal ki Refl -> case caApply ca r k of
                                    Reveal r1 Refl -> case caApply ca r ki of
                                        Reveal r2 Refl ->
                                            let ej01 = hFuncQ r1 r1 rvd rvd (asmSetRefl setD) dq0 dq1
                                                fv2 = hClF r2 rvi ei (asmSetTrans setJ ej01 ej1) fv0
                                                rvi' = asmSetResp setI r2 ei rvi
                                             in case bwd1 r2 rvi' fv2 sw of
                                                    MkSomeEq (MkPiLamSec h1) ew0 ->
                                                        let rpb' = asmSetResp pbSet r (MkAsmPbEq (asmSetRefl setD) ei) rpb
                                                            ew12 = hFuncH r r rpb' rpb (MkAsmPbEq (asmSetRefl setD) (asmSetSym setI ei)) h1 h2
                                                         in asmSetTrans setE ew1 (asmSetTrans setE ew0 ew12)
                        )
                    )

-- | Adjunction eta law for @f* -| Pi_f@: @lam(f*(g) ; ev_E) = g@.
asmPiEta ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (i :: Type)
        (eqI :: i -> i -> Type)
        (relI :: i -> a -> Type)
        (j :: Type)
        (eqJ :: j -> j -> Type)
        (relJ :: j -> a -> Type)
        (d :: Type)
        (eqD :: d -> d -> Type)
        (relD :: d -> a -> Type)
        (grQ :: d -> j -> Type)
        (e :: Type)
        (eqE :: e -> e -> Type)
        (relE :: e -> a -> Type)
        (grP :: e -> i -> Type)
        (grF :: i -> j -> Type)
        (grG :: d -> RTPair j (AsmSecRel i e) -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv i eqI relI j eqJ relJ grF ->
    AsmSetMor a app eqv e eqE relE i eqI relI grP ->
    AsmSliceMor
        a
        app
        eqv
        j
        eqJ
        relJ
        d
        eqD
        relD
        grQ
        (RTPair j (AsmSecRel i e))
        (AsmPiEq a i relI j eqJ e eqE grF)
        (AsmPiReal a app k s i eqI relI j relJ e eqE relE grF grP)
        (AsmPiProjGr j i e eqJ)
        grG ->
    AsmSliceMorEq
        a
        d
        relD
        (RTPair j (AsmSecRel i e))
        (AsmPiEq a i relI j eqJ e eqE grF)
        ( AsmPiLamGr
            a
            d
            i
            relI
            j
            eqJ
            e
            eqE
            grQ
            grF
            ( AsmCompGr
                (RTPair d i)
                (RTPair (RTPair j (AsmSecRel i e)) i)
                e
                (AsmReidxMorGr d (RTPair j (AsmSecRel i e)) i grG eqI)
                (AsmPiEvalGr i j e eqE)
            )
        )
        grG
asmPiEta _ _ ca morF morP (MkAsmSliceMor _ _ (MkAsmSetMor setD _ _ hFuncG _ tg hTrG) (MkAsmSetMorEq triG)) =
    case morF of
        MkAsmSetMor setI setJ _ _ hClF _ _ -> case morP of
            MkAsmSetMor setE _ _ _ _ _ _ ->
                MkAsmSliceMorEq
                    ( MkAsmSetMorEq
                        ( \rd rvd (MkAsmPiLamGr dq eq1) g2 ->
                            case caApply ca tg rd of
                                Reveal _ Refl ->
                                    case hTrG rd rvd g2 of
                                        MkAsmPiReal _ hTot2 _ hFunc2 _ ->
                                            let ej = triG rd rvd (MkAsmCompGr g2 (MkAsmPiProjGr (asmSetRefl setJ))) dq
                                                eqBase =
                                                    MkAsmPiEq
                                                        (asmSetSym setJ ej)
                                                        ( \ri rvi fv1 (MkPiLamSec (MkAsmCompGr (MkAsmReidxMorGr g1 ei) (MkAsmPiEvalGr (MkSomeEq sw1 ew1)))) ->
                                                            case hFuncG rd rd rvd rvd (asmSetRefl setD) g1 g2 of
                                                                MkAsmPiEq _ fwd12 _ ->
                                                                    let fv2 = hClF ri rvi (asmSetRefl setI) (asmSetSym setJ ej) fv1
                                                                        ej1 = triG rd rvd (MkAsmCompGr g1 (MkAsmPiProjGr (asmSetRefl setJ))) dq
                                                                        fv1' = hClF ri rvi ei (asmSetSym setJ ej1) fv1
                                                                        rvi' = asmSetResp setI ri ei rvi
                                                                     in case fwd12 ri rvi' fv1' sw1 of
                                                                            MkSomeEq sw2a ewA ->
                                                                                case hTot2 ri rvi fv2 of
                                                                                    MkSomeAsmVal sw2b ->
                                                                                        let ewBA = hFunc2 ri ri rvi' rvi (hClF ri rvi ei (asmSetSym setJ ej) fv1) (asmSetSym setI ei) sw2a sw2b
                                                                                         in MkSomeEq sw2b (asmSetTrans setE ew1 (asmSetTrans setE ewA ewBA))
                                                        )
                                                        ( \_ _ _ sw2 ->
                                                            MkSomeEq
                                                                (MkPiLamSec (mkCompPair (MkAsmReidxMorGr g2 (asmSetRefl setI)) (MkAsmPiEvalGr (MkSomeEq sw2 (asmSetRefl setE)))))
                                                                (asmSetRefl setE)
                                                        )
                                             in asmPiEqTrans morF setE (asmPiEqSym setJ eq1) eqBase
                        )
                    )

-- | Congruence of @lam@: @h1 = h2@ implies @lam(h1) = lam(h2)@.
asmPiLamCong ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (i :: Type)
        (eqI :: i -> i -> Type)
        (relI :: i -> a -> Type)
        (j :: Type)
        (eqJ :: j -> j -> Type)
        (relJ :: j -> a -> Type)
        (d :: Type)
        (eqD :: d -> d -> Type)
        (relD :: d -> a -> Type)
        (grQ :: d -> j -> Type)
        (e :: Type)
        (eqE :: e -> e -> Type)
        (relE :: e -> a -> Type)
        (grP :: e -> i -> Type)
        (grF :: i -> j -> Type)
        (grH1 :: RTPair d i -> e -> Type)
        (grH2 :: RTPair d i -> e -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv i eqI relI j eqJ relJ grF ->
    AsmSetMor a app eqv d eqD relD j eqJ relJ grQ ->
    AsmSliceMor a app eqv i eqI relI (RTPair d i) (AsmPbEq d i eqD eqI) (AsmPbReal a app k s d relD i relI j grQ grF) (AsmPbSndGr d i eqI) e eqE relE grP grH1 ->
    AsmSliceMor a app eqv i eqI relI (RTPair d i) (AsmPbEq d i eqD eqI) (AsmPbReal a app k s d relD i relI j grQ grF) (AsmPbSndGr d i eqI) e eqE relE grP grH2 ->
    AsmSliceMorEq a (RTPair d i) (AsmPbReal a app k s d relD i relI j grQ grF) e eqE grH1 grH2 ->
    AsmSliceMorEq
        a
        d
        relD
        (RTPair j (AsmSecRel i e))
        (AsmPiEq a i relI j eqJ e eqE grF)
        (AsmPiLamGr a d i relI j eqJ e eqE grQ grF grH1)
        (AsmPiLamGr a d i relI j eqJ e eqE grQ grF grH2)
asmPiLamCong k s ca morF morQ (MkAsmSliceMor _ _ (MkAsmSetMor _ setE hTot1 _ _ _ _) _) (MkAsmSliceMor _ _ (MkAsmSetMor _ _ hTot2 _ _ _ _) _) (MkAsmSliceMorEq (MkAsmSetMorEq eqH)) =
    case morF of
        MkAsmSetMor setI setJ _ _ hClF _ _ -> case morQ of
            MkAsmSetMor setD _ _ hFuncQ _ _ _ -> case mkPairOps k s ca of
                MkPairOps _ _ _ _ _ _ pp p1L p2L ->
                    let mkPairReal ::
                            forall {vd :: d} {vi :: i} {vj :: j}.
                            foreach (rd :: a) (ri :: a) ->
                            relD vd rd ->
                            relI vi ri ->
                            grQ vd vj ->
                            grF vi vj ->
                            AsmPbReal a app k s d relD i relI j grQ grF (MkRTPair vd vi) (app (app pp rd) ri)
                        mkPairReal rd ri rvd rvi dq fv =
                            case kiComb k s ca of
                                Reveal ki Refl -> case apply2 ca pp rd ri of
                                    Reveal pdr Refl -> case caApply ca pdr k of
                                        Reveal pdr1 Refl -> case caApply ca pdr ki of
                                            Reveal pdr2 Refl ->
                                                MkAsmPbReal
                                                    (asmSetSat setD pdr1 rd (p1L rd ri) rvd)
                                                    (asmSetSat setI pdr2 ri (p2L rd ri) rvi)
                                                    dq
                                                    fv
                     in MkAsmSliceMorEq
                            ( MkAsmSetMorEq
                                ( \rd rvd (MkAsmPiLamGr dq1 eq1) (MkAsmPiLamGr dq2 eq2) ->
                                    let ej = hFuncQ rd rd rvd rvd (asmSetRefl setD) dq1 dq2
                                        eqMid =
                                            MkAsmPiEq
                                                ej
                                                ( \ri rvi fv1 (MkPiLamSec h1) ->
                                                    let rpb = mkPairReal rd ri rvd rvi dq1 fv1
                                                     in case apply2 ca pp rd ri of
                                                            Reveal pdr Refl -> case hTot2 pdr rpb of
                                                                MkSomeAsmVal h2 -> MkSomeEq (MkPiLamSec h2) (eqH pdr rpb h1 h2)
                                                )
                                                ( \ri rvi fv2 (MkPiLamSec h2) ->
                                                    let fv1 = hClF ri rvi (asmSetRefl setI) (asmSetSym setJ ej) fv2
                                                        rpb = mkPairReal rd ri rvd rvi dq1 fv1
                                                     in case apply2 ca pp rd ri of
                                                            Reveal pdr Refl -> case hTot1 pdr rpb of
                                                                MkSomeAsmVal h1 -> MkSomeEq (MkPiLamSec h1) (asmSetSym setE (eqH pdr rpb h1 h2))
                                                )
                                     in asmPiEqTrans morF setE (asmPiEqSym setJ eq1) (asmPiEqTrans morF setE eqMid eq2)
                                )
                            )

-- | Dependent product on morphisms: @Pi_f(m : E1 -> E2) = lam(ev_E1 ; m)@.
asmPiMor ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (i :: Type)
        (eqI :: i -> i -> Type)
        (relI :: i -> a -> Type)
        (j :: Type)
        (eqJ :: j -> j -> Type)
        (relJ :: j -> a -> Type)
        (e1 :: Type)
        (eqE1 :: e1 -> e1 -> Type)
        (relE1 :: e1 -> a -> Type)
        (grP1 :: e1 -> i -> Type)
        (e2 :: Type)
        (eqE2 :: e2 -> e2 -> Type)
        (relE2 :: e2 -> a -> Type)
        (grP2 :: e2 -> i -> Type)
        (grF :: i -> j -> Type)
        (grM :: e1 -> e2 -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv i eqI relI j eqJ relJ grF ->
    AsmSliceMor a app eqv i eqI relI e1 eqE1 relE1 grP1 e2 eqE2 relE2 grP2 grM ->
    AsmSliceMor
        a
        app
        eqv
        j
        eqJ
        relJ
        (RTPair j (AsmSecRel i e1))
        (AsmPiEq a i relI j eqJ e1 eqE1 grF)
        (AsmPiReal a app k s i eqI relI j relJ e1 eqE1 relE1 grF grP1)
        (AsmPiProjGr j i e1 eqJ)
        (RTPair j (AsmSecRel i e2))
        (AsmPiEq a i relI j eqJ e2 eqE2 grF)
        (AsmPiReal a app k s i eqI relI j relJ e2 eqE2 relE2 grF grP2)
        (AsmPiProjGr j i e2 eqJ)
        ( AsmPiLamGr
            a
            (RTPair j (AsmSecRel i e1))
            i
            relI
            j
            eqJ
            e2
            eqE2
            (AsmPiProjGr j i e1 eqJ)
            grF
            (AsmCompGr (RTPair (RTPair j (AsmSecRel i e1)) i) e1 e2 (AsmPiEvalGr i j e1 eqE1) grM)
        )
asmPiMor k s ca morF slM =
    let slP1 = sliceDom slM
        slP2 = sliceCod slM
        pi1 = asmPiObj k s ca morF slP1
        ev1 = asmPiEval k s ca morF slP1
     in asmPiLam k s ca morF pi1 slP2 (compAsmSliceMor k s ca ev1 slM)

-- | Functoriality of @Pi_f@ on identities: @Pi_f(id_E) = id_(Pi_f(E))@.
asmPiId ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (i :: Type)
        (eqI :: i -> i -> Type)
        (relI :: i -> a -> Type)
        (j :: Type)
        (eqJ :: j -> j -> Type)
        (relJ :: j -> a -> Type)
        (e :: Type)
        (eqE :: e -> e -> Type)
        (relE :: e -> a -> Type)
        (grF :: i -> j -> Type)
        (grP :: e -> i -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv i eqI relI j eqJ relJ grF ->
    AsmSliceObj a app eqv i eqI relI e eqE relE grP ->
    AsmSliceMorEq
        a
        (RTPair j (AsmSecRel i e))
        (AsmPiReal a app k s i eqI relI j relJ e eqE relE grF grP)
        (RTPair j (AsmSecRel i e))
        (AsmPiEq a i relI j eqJ e eqE grF)
        ( AsmPiLamGr
            a
            (RTPair j (AsmSecRel i e))
            i
            relI
            j
            eqJ
            e
            eqE
            (AsmPiProjGr j i e eqJ)
            grF
            (AsmCompGr (RTPair (RTPair j (AsmSecRel i e)) i) e e (AsmPiEvalGr i j e eqE) eqE)
        )
        (AsmPiEq a i relI j eqJ e eqE grF)
asmPiId k s ca morF slP@(MkAsmSliceObj morP) =
    let piObj = asmPiObj k s ca morF slP
        idPi = idAsmSliceMor k s ca piObj
        ev = asmPiEval k s ca morF slP
        lhs = compAsmSliceMor k s ca ev (idAsmSliceMor k s ca slP)
        rhs = compAsmSliceMor k s ca (asmReidxMor k s ca morF idPi) ev
        pbPi = asmReidxObj k s ca morF piObj
        eq1 = asmSliceIdRight ev
        eq2 = asmSliceEqSym (asmSetMorDom morP) (asmSliceIdLeft ev)
        eq3 = asmSliceCompCong k s ca (idAsmSliceMor k s ca pbPi) (asmReidxMor k s ca morF idPi) ev ev (asmSliceEqSym (asmSetMorDom (sliceProj pbPi)) (asmReidxId (asmSetMorDom (sliceProj piObj)) (asmSetMorDom morF))) (asmSliceEqRefl ev)
        eqLR = asmSliceEqTrans (sliceMor ev) eq1 (asmSliceEqTrans (sliceMor (compAsmSliceMor k s ca (idAsmSliceMor k s ca pbPi) ev)) eq2 eq3)
     in asmSliceEqTrans
            (sliceMor (asmPiLam k s ca morF piObj slP rhs))
            (asmPiLamCong k s ca morF (sliceProj piObj) lhs rhs eqLR)
            (asmPiEta k s ca morF morP idPi)

-- | Functoriality of @Pi_f@ on composition: @Pi_f(m1 ; m2) = Pi_f(m1) ; Pi_f(m2)@.
asmPiComp ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (i :: Type)
        (eqI :: i -> i -> Type)
        (relI :: i -> a -> Type)
        (j :: Type)
        (eqJ :: j -> j -> Type)
        (relJ :: j -> a -> Type)
        (e1 :: Type)
        (eqE1 :: e1 -> e1 -> Type)
        (relE1 :: e1 -> a -> Type)
        (grP1 :: e1 -> i -> Type)
        (e2 :: Type)
        (eqE2 :: e2 -> e2 -> Type)
        (relE2 :: e2 -> a -> Type)
        (grP2 :: e2 -> i -> Type)
        (e3 :: Type)
        (eqE3 :: e3 -> e3 -> Type)
        (relE3 :: e3 -> a -> Type)
        (grP3 :: e3 -> i -> Type)
        (grF :: i -> j -> Type)
        (gr1 :: e1 -> e2 -> Type)
        (gr2 :: e2 -> e3 -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv i eqI relI j eqJ relJ grF ->
    AsmSliceMor a app eqv i eqI relI e1 eqE1 relE1 grP1 e2 eqE2 relE2 grP2 gr1 ->
    AsmSliceMor a app eqv i eqI relI e2 eqE2 relE2 grP2 e3 eqE3 relE3 grP3 gr2 ->
    AsmSliceMorEq
        a
        (RTPair j (AsmSecRel i e1))
        (AsmPiReal a app k s i eqI relI j relJ e1 eqE1 relE1 grF grP1)
        (RTPair j (AsmSecRel i e3))
        (AsmPiEq a i relI j eqJ e3 eqE3 grF)
        ( AsmPiLamGr
            a
            (RTPair j (AsmSecRel i e1))
            i
            relI
            j
            eqJ
            e3
            eqE3
            (AsmPiProjGr j i e1 eqJ)
            grF
            (AsmCompGr (RTPair (RTPair j (AsmSecRel i e1)) i) e1 e3 (AsmPiEvalGr i j e1 eqE1) (AsmCompGr e1 e2 e3 gr1 gr2))
        )
        ( AsmCompGr
            (RTPair j (AsmSecRel i e1))
            (RTPair j (AsmSecRel i e2))
            (RTPair j (AsmSecRel i e3))
            ( AsmPiLamGr
                a
                (RTPair j (AsmSecRel i e1))
                i
                relI
                j
                eqJ
                e2
                eqE2
                (AsmPiProjGr j i e1 eqJ)
                grF
                (AsmCompGr (RTPair (RTPair j (AsmSecRel i e1)) i) e1 e2 (AsmPiEvalGr i j e1 eqE1) gr1)
            )
            ( AsmPiLamGr
                a
                (RTPair j (AsmSecRel i e2))
                i
                relI
                j
                eqJ
                e3
                eqE3
                (AsmPiProjGr j i e2 eqJ)
                grF
                (AsmCompGr (RTPair (RTPair j (AsmSecRel i e2)) i) e2 e3 (AsmPiEvalGr i j e2 eqE2) gr2)
            )
        )
asmPiComp k s ca morF sl1 sl2 =
    let slP1 = sliceDom sl1
        slP2 = sliceCod sl1
        slP3 = sliceCod sl2
        setE3 = asmSetMorDom (sliceProj slP3)
        pi1 = asmPiObj k s ca morF slP1
        pi2 = asmPiObj k s ca morF slP2
        ev1 = asmPiEval k s ca morF slP1
        ev2 = asmPiEval k s ca morF slP2
        ev3 = asmPiEval k s ca morF slP3
        piM1 = asmPiMor k s ca morF sl1
        piM2 = asmPiMor k s ca morF sl2
        piM12 = compAsmSliceMor k s ca piM1 piM2
        m1 = compAsmSliceMor k s ca ev1 (compAsmSliceMor k s ca sl1 sl2)
        m2 = compAsmSliceMor k s ca (compAsmSliceMor k s ca ev1 sl1) sl2
        m3 = compAsmSliceMor k s ca (compAsmSliceMor k s ca (asmReidxMor k s ca morF piM1) ev2) sl2
        m4 = compAsmSliceMor k s ca (asmReidxMor k s ca morF piM1) (compAsmSliceMor k s ca ev2 sl2)
        m5 = compAsmSliceMor k s ca (asmReidxMor k s ca morF piM1) (compAsmSliceMor k s ca (asmReidxMor k s ca morF piM2) ev3)
        m6 = compAsmSliceMor k s ca (compAsmSliceMor k s ca (asmReidxMor k s ca morF piM1) (asmReidxMor k s ca morF piM2)) ev3
        m7 = compAsmSliceMor k s ca (asmReidxMor k s ca morF piM12) ev3
        e12 = asmSliceEqSym setE3 (asmSliceAssoc k s ca ev1 sl1 sl2)
        e23 = asmSliceCompCong k s ca (compAsmSliceMor k s ca ev1 sl1) (compAsmSliceMor k s ca (asmReidxMor k s ca morF piM1) ev2) sl2 sl2 (asmSliceEqSym (asmSetMorDom (sliceProj slP2)) (asmPiBeta k s ca morF (sliceProj pi1) (compAsmSliceMor k s ca ev1 sl1))) (asmSliceEqRefl sl2)
        e34 = asmSliceAssoc k s ca (asmReidxMor k s ca morF piM1) ev2 sl2
        e45 = asmSliceCompCong k s ca (asmReidxMor k s ca morF piM1) (asmReidxMor k s ca morF piM1) (compAsmSliceMor k s ca ev2 sl2) (compAsmSliceMor k s ca (asmReidxMor k s ca morF piM2) ev3) (asmSliceEqRefl (asmReidxMor k s ca morF piM1)) (asmSliceEqSym setE3 (asmPiBeta k s ca morF (sliceProj pi2) (compAsmSliceMor k s ca ev2 sl2)))
        e56 = asmSliceEqSym setE3 (asmSliceAssoc k s ca (asmReidxMor k s ca morF piM1) (asmReidxMor k s ca morF piM2) ev3)
        e67 = asmSliceCompCong k s ca (compAsmSliceMor k s ca (asmReidxMor k s ca morF piM1) (asmReidxMor k s ca morF piM2)) (asmReidxMor k s ca morF piM12) ev3 ev3 (asmSliceEqSym (asmSetMorDom (sliceProj (asmReidxObj k s ca morF (asmPiObj k s ca morF slP3)))) (asmReidxComp k s ca morF piM1 piM2)) (asmSliceEqRefl ev3)
        eq17 =
            asmSliceEqTrans
                (sliceMor m2)
                e12
                ( asmSliceEqTrans
                    (sliceMor m3)
                    e23
                    ( asmSliceEqTrans
                        (sliceMor m4)
                        e34
                        ( asmSliceEqTrans
                            (sliceMor m5)
                            e45
                            (asmSliceEqTrans (sliceMor m6) e56 e67)
                        )
                    )
                )
     in asmSliceEqTrans
            (sliceMor (asmPiLam k s ca morF pi1 slP3 m7))
            (asmPiLamCong k s ca morF (sliceProj pi1) m1 m7 eq17)
            (asmPiEta k s ca morF (sliceProj slP3) piM12)

-- | Congruence of @Pi_f@ on slice morphisms.
asmPiCong ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (i :: Type)
        (eqI :: i -> i -> Type)
        (relI :: i -> a -> Type)
        (j :: Type)
        (eqJ :: j -> j -> Type)
        (relJ :: j -> a -> Type)
        (e1 :: Type)
        (eqE1 :: e1 -> e1 -> Type)
        (relE1 :: e1 -> a -> Type)
        (grP1 :: e1 -> i -> Type)
        (e2 :: Type)
        (eqE2 :: e2 -> e2 -> Type)
        (relE2 :: e2 -> a -> Type)
        (grP2 :: e2 -> i -> Type)
        (grF :: i -> j -> Type)
        (gr1 :: e1 -> e2 -> Type)
        (gr2 :: e1 -> e2 -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv i eqI relI j eqJ relJ grF ->
    AsmSliceMor a app eqv i eqI relI e1 eqE1 relE1 grP1 e2 eqE2 relE2 grP2 gr1 ->
    AsmSliceMor a app eqv i eqI relI e1 eqE1 relE1 grP1 e2 eqE2 relE2 grP2 gr2 ->
    AsmSliceMorEq a e1 relE1 e2 eqE2 gr1 gr2 ->
    AsmSliceMorEq
        a
        (RTPair j (AsmSecRel i e1))
        (AsmPiReal a app k s i eqI relI j relJ e1 eqE1 relE1 grF grP1)
        (RTPair j (AsmSecRel i e2))
        (AsmPiEq a i relI j eqJ e2 eqE2 grF)
        ( AsmPiLamGr
            a
            (RTPair j (AsmSecRel i e1))
            i
            relI
            j
            eqJ
            e2
            eqE2
            (AsmPiProjGr j i e1 eqJ)
            grF
            (AsmCompGr (RTPair (RTPair j (AsmSecRel i e1)) i) e1 e2 (AsmPiEvalGr i j e1 eqE1) gr1)
        )
        ( AsmPiLamGr
            a
            (RTPair j (AsmSecRel i e1))
            i
            relI
            j
            eqJ
            e2
            eqE2
            (AsmPiProjGr j i e1 eqJ)
            grF
            (AsmCompGr (RTPair (RTPair j (AsmSecRel i e1)) i) e1 e2 (AsmPiEvalGr i j e1 eqE1) gr2)
        )
asmPiCong k s ca morF sl1 sl2 eq12 =
    let slP1 = sliceDom sl1
        pi1 = asmPiObj k s ca morF slP1
        ev1 = asmPiEval k s ca morF slP1
     in asmPiLamCong
            k
            s
            ca
            morF
            (sliceProj pi1)
            (compAsmSliceMor k s ca ev1 sl1)
            (compAsmSliceMor k s ca ev1 sl2)
            (asmSliceCompCong k s ca ev1 ev1 sl1 sl2 (asmSliceEqRefl ev1) eq12)

-- | Unit @eta_D : D -> Pi_f(f*(D))@ of @f* -| Pi_f@.
asmPiUnit ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (i :: Type)
        (eqI :: i -> i -> Type)
        (relI :: i -> a -> Type)
        (j :: Type)
        (eqJ :: j -> j -> Type)
        (relJ :: j -> a -> Type)
        (d :: Type)
        (eqD :: d -> d -> Type)
        (relD :: d -> a -> Type)
        (grF :: i -> j -> Type)
        (grQ :: d -> j -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv i eqI relI j eqJ relJ grF ->
    AsmSliceObj a app eqv j eqJ relJ d eqD relD grQ ->
    AsmSliceMor
        a
        app
        eqv
        j
        eqJ
        relJ
        d
        eqD
        relD
        grQ
        (RTPair j (AsmSecRel i (RTPair d i)))
        (AsmPiEq a i relI j eqJ (RTPair d i) (AsmPbEq d i eqD eqI) grF)
        (AsmPiReal a app k s i eqI relI j relJ (RTPair d i) (AsmPbEq d i eqD eqI) (AsmPbReal a app k s d relD i relI j grQ grF) grF (AsmPbSndGr d i eqI))
        (AsmPiProjGr j i (RTPair d i) eqJ)
        (AsmPiLamGr a d i relI j eqJ (RTPair d i) (AsmPbEq d i eqD eqI) grQ grF (AsmPbEq d i eqD eqI))
asmPiUnit k s ca morF slQ =
    let pbQ = asmReidxObj k s ca morF slQ
     in asmPiLam k s ca morF slQ pbQ (idAsmSliceMor k s ca pbQ)

-- | Naturality of @eta@ for @f* -| Pi_f@: @m ; eta_D2 = eta_D1 ; Pi_f(f*(m))@.
asmPiUnitNat ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (i :: Type)
        (eqI :: i -> i -> Type)
        (relI :: i -> a -> Type)
        (j :: Type)
        (eqJ :: j -> j -> Type)
        (relJ :: j -> a -> Type)
        (d1 :: Type)
        (eqD1 :: d1 -> d1 -> Type)
        (relD1 :: d1 -> a -> Type)
        (grQ1 :: d1 -> j -> Type)
        (d2 :: Type)
        (eqD2 :: d2 -> d2 -> Type)
        (relD2 :: d2 -> a -> Type)
        (grQ2 :: d2 -> j -> Type)
        (grF :: i -> j -> Type)
        (grM :: d1 -> d2 -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv i eqI relI j eqJ relJ grF ->
    AsmSliceMor a app eqv j eqJ relJ d1 eqD1 relD1 grQ1 d2 eqD2 relD2 grQ2 grM ->
    AsmSliceMorEq
        a
        d1
        relD1
        (RTPair j (AsmSecRel i (RTPair d2 i)))
        (AsmPiEq a i relI j eqJ (RTPair d2 i) (AsmPbEq d2 i eqD2 eqI) grF)
        (AsmCompGr d1 d2 (RTPair j (AsmSecRel i (RTPair d2 i))) grM (AsmPiLamGr a d2 i relI j eqJ (RTPair d2 i) (AsmPbEq d2 i eqD2 eqI) grQ2 grF (AsmPbEq d2 i eqD2 eqI)))
        ( AsmCompGr
            d1
            (RTPair j (AsmSecRel i (RTPair d1 i)))
            (RTPair j (AsmSecRel i (RTPair d2 i)))
            (AsmPiLamGr a d1 i relI j eqJ (RTPair d1 i) (AsmPbEq d1 i eqD1 eqI) grQ1 grF (AsmPbEq d1 i eqD1 eqI))
            ( AsmPiLamGr
                a
                (RTPair j (AsmSecRel i (RTPair d1 i)))
                i
                relI
                j
                eqJ
                (RTPair d2 i)
                (AsmPbEq d2 i eqD2 eqI)
                (AsmPiProjGr j i (RTPair d1 i) eqJ)
                grF
                (AsmCompGr (RTPair (RTPair j (AsmSecRel i (RTPair d1 i))) i) (RTPair d1 i) (RTPair d2 i) (AsmPiEvalGr i j (RTPair d1 i) (AsmPbEq d1 i eqD1 eqI)) (AsmReidxMorGr d1 d2 i grM eqI))
            )
        )
asmPiUnitNat k s ca morF slM =
    let slQ1 = sliceDom slM
        slQ2 = sliceCod slM
        pb1 = asmReidxObj k s ca morF slQ1
        pb2 = asmReidxObj k s ca morF slQ2
        setPb2 = asmSetMorDom (sliceProj pb2)
        eta1 = asmPiUnit k s ca morF slQ1
        eta2 = asmPiUnit k s ca morF slQ2
        reM = asmReidxMor k s ca morF slM
        piReM = asmPiMor k s ca morF reM
        lhs = compAsmSliceMor k s ca slM eta2
        rhs = compAsmSliceMor k s ca eta1 piReM
        ev1 = asmPiEval k s ca morF pb1
        ev2 = asmPiEval k s ca morF pb2
        -- Show f*(lhs) ; ev2 = reM = f*(rhs) ; ev2, then apply asmPiEta on both sides.
        l1 = compAsmSliceMor k s ca (asmReidxMor k s ca morF lhs) ev2
        l2 = compAsmSliceMor k s ca (compAsmSliceMor k s ca reM (asmReidxMor k s ca morF eta2)) ev2
        l3 = compAsmSliceMor k s ca reM (compAsmSliceMor k s ca (asmReidxMor k s ca morF eta2) ev2)
        l4 = compAsmSliceMor k s ca reM (idAsmSliceMor k s ca pb2)
        el12 = asmSliceCompCong k s ca (asmReidxMor k s ca morF lhs) (compAsmSliceMor k s ca reM (asmReidxMor k s ca morF eta2)) ev2 ev2 (asmReidxComp k s ca morF slM eta2) (asmSliceEqRefl ev2)
        el23 = asmSliceAssoc k s ca reM (asmReidxMor k s ca morF eta2) ev2
        el34 = asmSliceCompCong k s ca reM reM (compAsmSliceMor k s ca (asmReidxMor k s ca morF eta2) ev2) (idAsmSliceMor k s ca pb2) (asmSliceEqRefl reM) (asmPiBeta k s ca morF (sliceProj slQ2) (idAsmSliceMor k s ca pb2))
        el45 = asmSliceIdRight reM
        eqLToRe = asmSliceEqTrans (sliceMor l2) el12 (asmSliceEqTrans (sliceMor l3) el23 (asmSliceEqTrans (sliceMor l4) el34 el45))
        r1 = compAsmSliceMor k s ca (asmReidxMor k s ca morF rhs) ev2
        r2 = compAsmSliceMor k s ca (compAsmSliceMor k s ca (asmReidxMor k s ca morF eta1) (asmReidxMor k s ca morF piReM)) ev2
        r3 = compAsmSliceMor k s ca (asmReidxMor k s ca morF eta1) (compAsmSliceMor k s ca (asmReidxMor k s ca morF piReM) ev2)
        r4 = compAsmSliceMor k s ca (asmReidxMor k s ca morF eta1) (compAsmSliceMor k s ca ev1 reM)
        r5 = compAsmSliceMor k s ca (compAsmSliceMor k s ca (asmReidxMor k s ca morF eta1) ev1) reM
        r6 = compAsmSliceMor k s ca (idAsmSliceMor k s ca pb1) reM
        er12 = asmSliceCompCong k s ca (asmReidxMor k s ca morF rhs) (compAsmSliceMor k s ca (asmReidxMor k s ca morF eta1) (asmReidxMor k s ca morF piReM)) ev2 ev2 (asmReidxComp k s ca morF eta1 piReM) (asmSliceEqRefl ev2)
        er23 = asmSliceAssoc k s ca (asmReidxMor k s ca morF eta1) (asmReidxMor k s ca morF piReM) ev2
        er34 = asmSliceCompCong k s ca (asmReidxMor k s ca morF eta1) (asmReidxMor k s ca morF eta1) (compAsmSliceMor k s ca (asmReidxMor k s ca morF piReM) ev2) (compAsmSliceMor k s ca ev1 reM) (asmSliceEqRefl (asmReidxMor k s ca morF eta1)) (asmPiBeta k s ca morF (sliceProj (asmPiObj k s ca morF pb1)) (compAsmSliceMor k s ca ev1 reM))
        er45 = asmSliceEqSym setPb2 (asmSliceAssoc k s ca (asmReidxMor k s ca morF eta1) ev1 reM)
        er56 = asmSliceCompCong k s ca (compAsmSliceMor k s ca (asmReidxMor k s ca morF eta1) ev1) (idAsmSliceMor k s ca pb1) reM reM (asmPiBeta k s ca morF (sliceProj slQ1) (idAsmSliceMor k s ca pb1)) (asmSliceEqRefl reM)
        er67 = asmSliceIdLeft reM
        eqRToRe = asmSliceEqTrans (sliceMor r2) er12 (asmSliceEqTrans (sliceMor r3) er23 (asmSliceEqTrans (sliceMor r4) er34 (asmSliceEqTrans (sliceMor r5) er45 (asmSliceEqTrans (sliceMor r6) er56 er67))))
        eqLR = asmSliceEqTrans (sliceMor reM) eqLToRe (asmSliceEqSym setPb2 eqRToRe)
     in asmSliceEqTrans
            (sliceMor (asmPiLam k s ca morF slQ1 pb2 l1))
            (asmSliceEqSym (asmPiSet k s ca morF (sliceProj pb2)) (asmPiEta k s ca morF (sliceProj pb2) lhs))
            ( asmSliceEqTrans
                (sliceMor (asmPiLam k s ca morF slQ1 pb2 r1))
                (asmPiLamCong k s ca morF (sliceProj slQ1) l1 r1 eqLR)
                (asmPiEta k s ca morF (sliceProj pb2) rhs)
            )

-- | Naturality of @ev@ for @f* -| Pi_f@: @f*(Pi_f(m)) ; ev_E2 = ev_E1 ; m@.
asmPiCounitNat ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (i :: Type)
        (eqI :: i -> i -> Type)
        (relI :: i -> a -> Type)
        (j :: Type)
        (eqJ :: j -> j -> Type)
        (relJ :: j -> a -> Type)
        (e1 :: Type)
        (eqE1 :: e1 -> e1 -> Type)
        (relE1 :: e1 -> a -> Type)
        (grP1 :: e1 -> i -> Type)
        (e2 :: Type)
        (eqE2 :: e2 -> e2 -> Type)
        (relE2 :: e2 -> a -> Type)
        (grP2 :: e2 -> i -> Type)
        (grF :: i -> j -> Type)
        (grM :: e1 -> e2 -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv i eqI relI j eqJ relJ grF ->
    AsmSliceMor a app eqv i eqI relI e1 eqE1 relE1 grP1 e2 eqE2 relE2 grP2 grM ->
    AsmSliceMorEq
        a
        (RTPair (RTPair j (AsmSecRel i e1)) i)
        (AsmPbReal a app k s (RTPair j (AsmSecRel i e1)) (AsmPiReal a app k s i eqI relI j relJ e1 eqE1 relE1 grF grP1) i relI j (AsmPiProjGr j i e1 eqJ) grF)
        e2
        eqE2
        ( AsmCompGr
            (RTPair (RTPair j (AsmSecRel i e1)) i)
            (RTPair (RTPair j (AsmSecRel i e2)) i)
            e2
            ( AsmReidxMorGr
                (RTPair j (AsmSecRel i e1))
                (RTPair j (AsmSecRel i e2))
                i
                ( AsmPiLamGr
                    a
                    (RTPair j (AsmSecRel i e1))
                    i
                    relI
                    j
                    eqJ
                    e2
                    eqE2
                    (AsmPiProjGr j i e1 eqJ)
                    grF
                    (AsmCompGr (RTPair (RTPair j (AsmSecRel i e1)) i) e1 e2 (AsmPiEvalGr i j e1 eqE1) grM)
                )
                eqI
            )
            (AsmPiEvalGr i j e2 eqE2)
        )
        (AsmCompGr (RTPair (RTPair j (AsmSecRel i e1)) i) e1 e2 (AsmPiEvalGr i j e1 eqE1) grM)
asmPiCounitNat k s ca morF slM =
    let slP1 = sliceDom slM
        pi1 = asmPiObj k s ca morF slP1
        ev1 = asmPiEval k s ca morF slP1
     in asmPiBeta k s ca morF (sliceProj pi1) (compAsmSliceMor k s ca ev1 slM)

-- | First triangle identity for @f* -| Pi_f@: @f*(eta_D) ; ev_(f*(D)) = id_(f*(D))@.
asmPiTriangle1 ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (i :: Type)
        (eqI :: i -> i -> Type)
        (relI :: i -> a -> Type)
        (j :: Type)
        (eqJ :: j -> j -> Type)
        (relJ :: j -> a -> Type)
        (d :: Type)
        (eqD :: d -> d -> Type)
        (relD :: d -> a -> Type)
        (grF :: i -> j -> Type)
        (grQ :: d -> j -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv i eqI relI j eqJ relJ grF ->
    AsmSliceObj a app eqv j eqJ relJ d eqD relD grQ ->
    AsmSliceMorEq
        a
        (RTPair d i)
        (AsmPbReal a app k s d relD i relI j grQ grF)
        (RTPair d i)
        (AsmPbEq d i eqD eqI)
        ( AsmCompGr
            (RTPair d i)
            (RTPair (RTPair j (AsmSecRel i (RTPair d i))) i)
            (RTPair d i)
            (AsmReidxMorGr d (RTPair j (AsmSecRel i (RTPair d i))) i (AsmPiLamGr a d i relI j eqJ (RTPair d i) (AsmPbEq d i eqD eqI) grQ grF (AsmPbEq d i eqD eqI)) eqI)
            (AsmPiEvalGr i j (RTPair d i) (AsmPbEq d i eqD eqI))
        )
        (AsmPbEq d i eqD eqI)
asmPiTriangle1 k s ca morF slQ =
    let pbQ = asmReidxObj k s ca morF slQ
     in asmPiBeta k s ca morF (sliceProj slQ) (idAsmSliceMor k s ca pbQ)

-- | Second triangle identity for @f* -| Pi_f@: @eta_(Pi_f(E)) ; Pi_f(ev_E) = id_(Pi_f(E))@.
asmPiTriangle2 ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (i :: Type)
        (eqI :: i -> i -> Type)
        (relI :: i -> a -> Type)
        (j :: Type)
        (eqJ :: j -> j -> Type)
        (relJ :: j -> a -> Type)
        (e :: Type)
        (eqE :: e -> e -> Type)
        (relE :: e -> a -> Type)
        (grF :: i -> j -> Type)
        (grP :: e -> i -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv i eqI relI j eqJ relJ grF ->
    AsmSliceObj a app eqv i eqI relI e eqE relE grP ->
    AsmSliceMorEq
        a
        (RTPair j (AsmSecRel i e))
        (AsmPiReal a app k s i eqI relI j relJ e eqE relE grF grP)
        (RTPair j (AsmSecRel i e))
        (AsmPiEq a i relI j eqJ e eqE grF)
        ( AsmCompGr
            (RTPair j (AsmSecRel i e))
            (RTPair j (AsmSecRel i (RTPair (RTPair j (AsmSecRel i e)) i)))
            (RTPair j (AsmSecRel i e))
            ( AsmPiLamGr
                a
                (RTPair j (AsmSecRel i e))
                i
                relI
                j
                eqJ
                (RTPair (RTPair j (AsmSecRel i e)) i)
                (AsmPbEq (RTPair j (AsmSecRel i e)) i (AsmPiEq a i relI j eqJ e eqE grF) eqI)
                (AsmPiProjGr j i e eqJ)
                grF
                (AsmPbEq (RTPair j (AsmSecRel i e)) i (AsmPiEq a i relI j eqJ e eqE grF) eqI)
            )
            ( AsmPiLamGr
                a
                (RTPair j (AsmSecRel i (RTPair (RTPair j (AsmSecRel i e)) i)))
                i
                relI
                j
                eqJ
                e
                eqE
                (AsmPiProjGr j i (RTPair (RTPair j (AsmSecRel i e)) i) eqJ)
                grF
                ( AsmCompGr
                    (RTPair (RTPair j (AsmSecRel i (RTPair (RTPair j (AsmSecRel i e)) i))) i)
                    (RTPair (RTPair j (AsmSecRel i e)) i)
                    e
                    (AsmPiEvalGr i j (RTPair (RTPair j (AsmSecRel i e)) i) (AsmPbEq (RTPair j (AsmSecRel i e)) i (AsmPiEq a i relI j eqJ e eqE grF) eqI))
                    (AsmPiEvalGr i j e eqE)
                )
            )
        )
        (AsmPiEq a i relI j eqJ e eqE grF)
asmPiTriangle2 k s ca morF slP@(MkAsmSliceObj morP) =
    let piObj = asmPiObj k s ca morF slP
        pbPi = asmReidxObj k s ca morF piObj
        etaPi = asmPiUnit k s ca morF piObj
        evE = asmPiEval k s ca morF slP
        evPb = asmPiEval k s ca morF pbPi
        piEv = asmPiMor k s ca morF evE
        lhs = compAsmSliceMor k s ca etaPi piEv
        idPi = idAsmSliceMor k s ca piObj
        setE = asmSetMorDom morP
        m1 = compAsmSliceMor k s ca (asmReidxMor k s ca morF lhs) evE
        m2 = compAsmSliceMor k s ca (compAsmSliceMor k s ca (asmReidxMor k s ca morF etaPi) (asmReidxMor k s ca morF piEv)) evE
        m3 = compAsmSliceMor k s ca (asmReidxMor k s ca morF etaPi) (compAsmSliceMor k s ca (asmReidxMor k s ca morF piEv) evE)
        m4 = compAsmSliceMor k s ca (asmReidxMor k s ca morF etaPi) (compAsmSliceMor k s ca evPb evE)
        m5 = compAsmSliceMor k s ca (compAsmSliceMor k s ca (asmReidxMor k s ca morF etaPi) evPb) evE
        m6 = compAsmSliceMor k s ca (idAsmSliceMor k s ca pbPi) evE
        m7 = compAsmSliceMor k s ca (asmReidxMor k s ca morF idPi) evE
        e12 = asmSliceCompCong k s ca (asmReidxMor k s ca morF lhs) (compAsmSliceMor k s ca (asmReidxMor k s ca morF etaPi) (asmReidxMor k s ca morF piEv)) evE evE (asmReidxComp k s ca morF etaPi piEv) (asmSliceEqRefl evE)
        e23 = asmSliceAssoc k s ca (asmReidxMor k s ca morF etaPi) (asmReidxMor k s ca morF piEv) evE
        e34 = asmSliceCompCong k s ca (asmReidxMor k s ca morF etaPi) (asmReidxMor k s ca morF etaPi) (compAsmSliceMor k s ca (asmReidxMor k s ca morF piEv) evE) (compAsmSliceMor k s ca evPb evE) (asmSliceEqRefl (asmReidxMor k s ca morF etaPi)) (asmPiBeta k s ca morF (sliceProj (asmPiObj k s ca morF pbPi)) (compAsmSliceMor k s ca evPb evE))
        e45 = asmSliceEqSym setE (asmSliceAssoc k s ca (asmReidxMor k s ca morF etaPi) evPb evE)
        e56 = asmSliceCompCong k s ca (compAsmSliceMor k s ca (asmReidxMor k s ca morF etaPi) evPb) (idAsmSliceMor k s ca pbPi) evE evE (asmPiTriangle1 k s ca morF piObj) (asmSliceEqRefl evE)
        e67 = asmSliceCompCong k s ca (idAsmSliceMor k s ca pbPi) (asmReidxMor k s ca morF idPi) evE evE (asmSliceEqSym (asmSetMorDom (sliceProj pbPi)) (asmReidxId (asmSetMorDom (sliceProj piObj)) (asmSetMorDom morF))) (asmSliceEqRefl evE)
        eq17 =
            asmSliceEqTrans
                (sliceMor m2)
                e12
                ( asmSliceEqTrans
                    (sliceMor m3)
                    e23
                    ( asmSliceEqTrans
                        (sliceMor m4)
                        e34
                        ( asmSliceEqTrans
                            (sliceMor m5)
                            e45
                            (asmSliceEqTrans (sliceMor m6) e56 e67)
                        )
                    )
                )
     in asmSliceEqTrans
            (sliceMor (asmPiLam k s ca morF piObj slP m1))
            (asmSliceEqSym (asmPiSet k s ca morF morP) (asmPiEta k s ca morF morP lhs))
            ( asmSliceEqTrans
                (sliceMor (asmPiLam k s ca morF piObj slP m7))
                (asmPiLamCong k s ca morF (sliceProj piObj) m1 m7 eq17)
                (asmPiEta k s ca morF morP idPi)
            )

-- ---------------------------------------------------------------------------
-- 6. Beck-Chevalley on pullback squares
-- ---------------------------------------------------------------------------

-- | Forward graph for Sigma Beck-Chevalley: @Sigma_p (q*(E)) -> g*(Sigma_f(E))@ over @J@.
type BCSigmaFwdGr ::
    forall (e :: Type) (i :: Type) (j :: Type) ->
    (e -> e -> Type) ->
    (j -> j -> Type) ->
    RTPair e (RTPair i j) ->
    RTPair e j ->
    Type
data BCSigmaFwdGr e i j eqE eqJ x y where
    MkBCSigmaFwdGr ::
        forall (e :: Type) (i :: Type) (j :: Type) (eqE :: e -> e -> Type) (eqJ :: j -> j -> Type) {x :: RTPair e (RTPair i j)} {y :: RTPair e j}.
        eqE (PairFst x) (PairFst y) ->
        eqJ (PairSnd (PairSnd x)) (PairSnd y) ->
        BCSigmaFwdGr e i j eqE eqJ x y

-- | Backward graph for Sigma Beck-Chevalley: @g*(Sigma_f(E)) -> Sigma_p (q*(E))@ over @J@.
type BCSigmaBwdGr ::
    forall (e :: Type) (i :: Type) (j :: Type) ->
    (e -> e -> Type) ->
    (e -> i -> Type) ->
    (j -> j -> Type) ->
    RTPair e j ->
    RTPair e (RTPair i j) ->
    Type
data BCSigmaBwdGr e i j eqE grP eqJ x y where
    MkBCSigmaBwdGr ::
        forall (e :: Type) (i :: Type) (j :: Type) (eqE :: e -> e -> Type) (grP :: e -> i -> Type) (eqJ :: j -> j -> Type) {x :: RTPair e j} {y :: RTPair e (RTPair i j)}.
        eqE (PairFst x) (PairFst y) ->
        grP (PairFst x) (PairFst (PairSnd y)) ->
        eqJ (PairSnd x) (PairSnd (PairSnd y)) ->
        BCSigmaBwdGr e i j eqE grP eqJ x y

{- | Beck-Chevalley isomorphism for @Sigma@ on the canonical pullback @P = I x_K J@
of @f : I -> K@ and @g : J -> K@ with @q = p1 : P -> I@ and @p = p2 : P -> J@:
@Sigma_p (q*(E)) =~= g*(Sigma_f(E))@ in @Asm(A) / J@.
-}
asmBeckChevalleySigma ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (i :: Type)
        (eqI :: i -> i -> Type)
        (relI :: i -> a -> Type)
        (j :: Type)
        (eqJ :: j -> j -> Type)
        (relJ :: j -> a -> Type)
        (kc :: Type)
        (eqK :: kc -> kc -> Type)
        (relK :: kc -> a -> Type)
        (e :: Type)
        (eqE :: e -> e -> Type)
        (relE :: e -> a -> Type)
        (grF :: i -> kc -> Type)
        (grG :: j -> kc -> Type)
        (grP :: e -> i -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv i eqI relI kc eqK relK grF ->
    AsmSetMor a app eqv j eqJ relJ kc eqK relK grG ->
    AsmSliceObj a app eqv i eqI relI e eqE relE grP ->
    AsmSliceIso
        a
        app
        eqv
        j
        eqJ
        relJ
        (RTPair e (RTPair i j))
        (AsmPbEq e (RTPair i j) eqE (AsmPbEq i j eqI eqJ))
        (AsmPbReal a app k s e relE (RTPair i j) (AsmPbReal a app k s i relI j relJ kc grF grG) i grP (AsmPbFstGr i j eqI))
        (AsmCompGr (RTPair e (RTPair i j)) (RTPair i j) j (AsmPbSndGr e (RTPair i j) (AsmPbEq i j eqI eqJ)) (AsmPbSndGr i j eqJ))
        (RTPair e j)
        (AsmPbEq e j eqE eqJ)
        (AsmPbReal a app k s e relE j relJ kc (AsmCompGr e i kc grP grF) grG)
        (AsmPbSndGr e j eqJ)
        (BCSigmaFwdGr e i j eqE eqJ)
        (BCSigmaBwdGr e i j eqE grP eqJ)
asmBeckChevalleySigma k s ca morF morG slE@(MkAsmSliceObj morP) =
    let morQ = asmPbFstMor k s ca morF morG
        morPp = asmPbSndMor k s ca morF morG
        lhsObj = asmSigmaObj k s ca morPp (asmReidxObj k s ca morQ slE)
        rhsObj = asmReidxObj k s ca morG (asmSigmaObj k s ca morF slE)
        lhsSet = asmSetMorDom (sliceProj lhsObj)
        rhsSet = asmSetMorDom (sliceProj rhsObj)
     in case morF of
            MkAsmSetMor setI setK _ _ hClF _ _ -> case morG of
                MkAsmSetMor setJ _ _ _ hClG _ _ -> case morP of
                    MkAsmSetMor setE _ hTotP hFuncP hClP tp hTrP -> case mkPairOps k s ca of
                        po@(MkPairOps _ _ pFst lFst pSnd lSnd _ _ _) ->
                            -- Forward tracker: <<re, <ri, rj>> |-> <re, rj> = fork pFst (pSnd . pSnd)
                            case mkCompC k s ca pSnd pSnd of
                                MkCompC p22 lP22 -> case mkFork1C k s ca po pFst p22 of
                                    MkFork1C tFwd lFwd1 lFwd2 ->
                                        -- Backward tracker: <re, rj> |-> <re, <tp re, rj>> = fork pFst (fork (tp . pFst) pSnd)
                                        case mkCompC k s ca tp pFst of
                                            MkCompC tp1 lTp1 -> case mkFork1C k s ca po tp1 pSnd of
                                                MkFork1C innerB lIn1 lIn2 -> case mkFork1C k s ca po pFst innerB of
                                                    MkFork1C tBwd lBwd1 lBwd2 ->
                                                        let morFwd =
                                                                MkAsmSetMor
                                                                    lhsSet
                                                                    rhsSet
                                                                    (\_ (MkAsmPbReal _ (MkAsmPbReal _ _ _ _) _ _) -> mkSomePairVal (MkBCSigmaFwdGr (asmSetRefl setE) (asmSetRefl setJ)))
                                                                    (\_ _ _ _ (MkAsmPbEq ee (MkAsmPbEq _ ej)) (MkBCSigmaFwdGr e1 j1) (MkBCSigmaFwdGr e2 j2) -> MkAsmPbEq (asmSetTrans setE (asmSetSym setE e1) (asmSetTrans setE ee e2)) (asmSetTrans setJ (asmSetSym setJ j1) (asmSetTrans setJ ej j2)))
                                                                    (\_ _ (MkAsmPbEq ee (MkAsmPbEq _ ej)) (MkAsmPbEq ee' ej') (MkBCSigmaFwdGr e1 j1) -> MkBCSigmaFwdGr (asmSetTrans setE (asmSetSym setE ee) (asmSetTrans setE e1 ee')) (asmSetTrans setJ (asmSetSym setJ ej) (asmSetTrans setJ j1 ej')))
                                                                    tFwd
                                                                    ( \r (MkAsmPbReal rve (MkAsmPbReal rvi rvj fv gv) gp (MkAsmPbFstGr ei)) (MkBCSigmaFwdGr ee ej) ->
                                                                        case kiComb k s ca of
                                                                            Reveal ki Refl -> case caApply ca r k of
                                                                                Reveal r1 Refl -> case caApply ca r ki of
                                                                                    Reveal r2 Refl -> case caApply ca r2 k of
                                                                                        Reveal r21 Refl -> case caApply ca r2 ki of
                                                                                            Reveal r22 Refl -> case caApply ca tFwd r of
                                                                                                Reveal cr Refl -> case caApply ca cr k of
                                                                                                    Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                        Reveal cr2 Refl ->
                                                                                                            let e1 = caTrans ca (lFwd1 r) (lFst r)
                                                                                                                e2 = caTrans ca (lFwd2 r) (caTrans ca (useComp ca pSnd (lP22 r) (lSnd r)) (lSnd r2))
                                                                                                                gp' = hClP r1 rve ee (asmSetSym setI ei) gp
                                                                                                                fv' = hClF r21 rvi (asmSetRefl setI) (asmSetRefl setK) fv
                                                                                                                gv' = hClG r22 rvj ej (asmSetRefl setK) gv
                                                                                                             in MkAsmPbReal
                                                                                                                    (asmSetResp setE cr1 ee (asmSetSat setE cr1 r1 e1 rve))
                                                                                                                    (asmSetResp setJ cr2 ej (asmSetSat setJ cr2 r22 e2 rvj))
                                                                                                                    (MkAsmCompGr gp' fv')
                                                                                                                    gv'
                                                                    )
                                                            triFwd =
                                                                MkAsmSetMorEq
                                                                    ( \_ _ (MkAsmCompGr (MkBCSigmaFwdGr _ ej1) (MkAsmPbSndGr ej2)) (MkAsmCompGr (MkAsmPbSndGr (MkAsmPbEq _ ej3)) (MkAsmPbSndGr ej4)) ->
                                                                        asmSetTrans setJ (asmSetSym setJ ej2) (asmSetTrans setJ (asmSetSym setJ ej1) (asmSetTrans setJ ej3 ej4))
                                                                    )
                                                            morBwd =
                                                                MkAsmSetMor
                                                                    rhsSet
                                                                    lhsSet
                                                                    ( \r (MkAsmPbReal rve _ _ _) -> case caApply ca r k of
                                                                        Reveal r1 Refl -> case hTotP r1 rve of
                                                                            MkSomeAsmVal gp -> mkSomePairValR (MkBCSigmaBwdGr (asmSetRefl setE) gp (asmSetRefl setJ))
                                                                    )
                                                                    ( \r1 r2 (MkAsmPbReal rve1 _ _ _) (MkAsmPbReal rve2 _ _ _) (MkAsmPbEq ee ej) (MkBCSigmaBwdGr e1 p1 j1) (MkBCSigmaBwdGr e2 p2 j2) ->
                                                                        case caApply ca r1 k of
                                                                            Reveal r11 Refl -> case caApply ca r2 k of
                                                                                Reveal r21 Refl ->
                                                                                    MkAsmPbEq
                                                                                        (asmSetTrans setE (asmSetSym setE e1) (asmSetTrans setE ee e2))
                                                                                        (MkAsmPbEq (hFuncP r11 r21 rve1 rve2 ee p1 p2) (asmSetTrans setJ (asmSetSym setJ j1) (asmSetTrans setJ ej j2)))
                                                                    )
                                                                    ( \r1 (MkAsmPbReal rve1 _ _ _) (MkAsmPbEq ee ej) (MkAsmPbEq ee' (MkAsmPbEq ei' ej')) (MkBCSigmaBwdGr e1 p1 j1) ->
                                                                        case caApply ca r1 k of
                                                                            Reveal r11 Refl ->
                                                                                MkBCSigmaBwdGr
                                                                                    (asmSetTrans setE (asmSetSym setE ee) (asmSetTrans setE e1 ee'))
                                                                                    (hClP r11 rve1 ee ei' p1)
                                                                                    (asmSetTrans setJ (asmSetSym setJ ej) (asmSetTrans setJ j1 ej'))
                                                                    )
                                                                    tBwd
                                                                    ( \r (MkAsmPbReal rve rvj (MkAsmCompGr gp0 fv0) gv0) (MkBCSigmaBwdGr ee gp ej) ->
                                                                        case kiComb k s ca of
                                                                            Reveal ki Refl -> case caApply ca r k of
                                                                                Reveal r1 Refl -> case caApply ca r ki of
                                                                                    Reveal r2 Refl -> case caApply ca tp r1 of
                                                                                        Reveal rpi Refl -> case caApply ca innerB r of
                                                                                            Reveal inr Refl -> case caApply ca tBwd r of
                                                                                                Reveal cr Refl -> case caApply ca cr k of
                                                                                                    Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                        Reveal cr2 Refl -> case caApply ca cr2 k of
                                                                                                            Reveal cr21 Refl -> case caApply ca cr2 ki of
                                                                                                                Reveal cr22 Refl ->
                                                                                                                    let e1 = caTrans ca (lBwd1 r) (lFst r)
                                                                                                                        eIn = lBwd2 r
                                                                                                                        e21 = caTrans ca (p1Eq k ca cr2 inr eIn) (caTrans ca (lIn1 r) (useComp ca tp (lTp1 r) (lFst r)))
                                                                                                                        e22 = caTrans ca (p2Eq k s ca cr2 inr eIn) (caTrans ca (lIn2 r) (lSnd r))
                                                                                                                        rvi = hTrP r1 rve gp
                                                                                                                        ei0 = hFuncP r1 r1 rve rve (asmSetRefl setE) gp0 gp
                                                                                                                        rvi0 = hTrP r1 rve gp0
                                                                                                                        fv = hClF rpi rvi0 ei0 (asmSetRefl setK) fv0
                                                                                                                        gv = hClG r2 rvj ej (asmSetRefl setK) gv0
                                                                                                                        gp' = hClP r1 rve ee (asmSetRefl setI) gp
                                                                                                                     in MkAsmPbReal
                                                                                                                            (asmSetResp setE cr1 ee (asmSetSat setE cr1 r1 e1 rve))
                                                                                                                            (MkAsmPbReal (asmSetSat setI cr21 rpi e21 rvi) (asmSetResp setJ cr22 ej (asmSetSat setJ cr22 r2 e22 rvj)) fv gv)
                                                                                                                            gp'
                                                                                                                            (MkAsmPbFstGr (asmSetRefl setI))
                                                                    )
                                                            triBwd =
                                                                MkAsmSetMorEq
                                                                    ( \_ _ (MkAsmCompGr (MkBCSigmaBwdGr _ _ ej1) (MkAsmCompGr (MkAsmPbSndGr (MkAsmPbEq _ ej2)) (MkAsmPbSndGr ej3))) (MkAsmPbSndGr ej4) ->
                                                                        asmSetTrans setJ (asmSetSym setJ ej3) (asmSetTrans setJ (asmSetSym setJ ej2) (asmSetTrans setJ (asmSetSym setJ ej1) ej4))
                                                                    )
                                                            slFwd = MkAsmSliceMor lhsObj rhsObj morFwd triFwd
                                                            slBwd = MkAsmSliceMor rhsObj lhsObj morBwd triBwd
                                                         in MkAsmSliceIso
                                                                slFwd
                                                                slBwd
                                                                ( MkAsmSliceMorEq
                                                                    ( MkAsmSetMorEq
                                                                        ( \r (MkAsmPbReal rve _ gp0 (MkAsmPbFstGr ei0)) (MkAsmCompGr (MkBCSigmaFwdGr e1 j1) (MkBCSigmaBwdGr e2 gp2 j2)) (MkAsmPbEq e3 (MkAsmPbEq i3 j3)) ->
                                                                            case caApply ca r k of
                                                                                Reveal r1 Refl ->
                                                                                    let ee' = asmSetTrans setE (asmSetSym setE e2) (asmSetTrans setE (asmSetSym setE e1) e3)
                                                                                        ei' = asmSetTrans setI (hFuncP r1 r1 (asmSetResp setE r1 e1 rve) rve (asmSetSym setE e1) gp2 gp0) (asmSetTrans setI (asmSetSym setI ei0) i3)
                                                                                        ej' = asmSetTrans setJ (asmSetSym setJ j2) (asmSetTrans setJ (asmSetSym setJ j1) j3)
                                                                                     in MkAsmPbEq ee' (MkAsmPbEq ei' ej')
                                                                        )
                                                                    )
                                                                )
                                                                ( MkAsmSliceMorEq
                                                                    ( MkAsmSetMorEq
                                                                        ( \_ _ (MkAsmCompGr (MkBCSigmaBwdGr e1 _ j1) (MkBCSigmaFwdGr e2 j2)) (MkAsmPbEq e3 j3) ->
                                                                            MkAsmPbEq
                                                                                (asmSetTrans setE (asmSetSym setE e2) (asmSetTrans setE (asmSetSym setE e1) e3))
                                                                                (asmSetTrans setJ (asmSetSym setJ j2) (asmSetTrans setJ (asmSetSym setJ j1) j3))
                                                                        )
                                                                    )
                                                                )

-- | Section relation for forward Pi Beck-Chevalley: @g*(Pi_f(E)) -> Pi_p(q*(E))@.
type BCPiFwdSec ::
    forall (i :: Type) (j :: Type) (e :: Type) ->
    (i -> i -> Type) ->
    (j -> j -> Type) ->
    AsmSecRel i e ->
    AsmSecRel (RTPair i j) (RTPair e (RTPair i j))
data BCPiFwdSec i j e eqI eqJ sec pt w where
    MkBCPiFwdSec ::
        forall (i :: Type) (j :: Type) (e :: Type) (eqI :: i -> i -> Type) (eqJ :: j -> j -> Type) (sec :: AsmSecRel i e) {pt :: RTPair i j} {w :: RTPair e (RTPair i j)}.
        sec (PairFst pt) (PairFst w) ->
        eqI (PairFst pt) (PairFst (PairSnd w)) ->
        eqJ (PairSnd pt) (PairSnd (PairSnd w)) ->
        BCPiFwdSec i j e eqI eqJ sec pt w

-- | Construct 'BCPiFwdSec' at an explicit right-nested pair target.
mkBCPiFwdSec ::
    forall (i :: Type) (j :: Type) (e :: Type) (eqI :: i -> i -> Type) (eqJ :: j -> j -> Type) (sec :: AsmSecRel i e) {pt :: RTPair i j} {ve :: e} {vi' :: i} {vj' :: j}.
    sec (PairFst pt) ve ->
    eqI (PairFst pt) vi' ->
    eqJ (PairSnd pt) vj' ->
    BCPiFwdSec i j e eqI eqJ sec pt (MkRTPair ve (MkRTPair vi' vj'))
mkBCPiFwdSec = MkBCPiFwdSec

-- | Forward graph for Pi Beck-Chevalley: @g*(Pi_f(E)) -> Pi_p(q*(E))@ over @J@.
type BCPiFwdGr ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    forall (i :: Type) (j :: Type) (kc :: Type) (e :: Type) ->
    (i -> i -> Type) ->
    (i -> a -> Type) ->
    (j -> j -> Type) ->
    (j -> a -> Type) ->
    (e -> e -> Type) ->
    (i -> kc -> Type) ->
    (j -> kc -> Type) ->
    (a %m -> a %m -> a) ->
    a ->
    a ->
    RTPair (RTPair kc (AsmSecRel i e)) j ->
    RTPair j (AsmSecRel (RTPair i j) (RTPair e (RTPair i j))) ->
    Type
data BCPiFwdGr a i j kc e eqI relI eqJ relJ eqE grF grG app k s x y where
    MkBCPiFwdGr ::
        forall
            (a :: Type)
            {m :: Matchability}
            (i :: Type)
            (j :: Type)
            (kc :: Type)
            (e :: Type)
            (eqI :: i -> i -> Type)
            (relI :: i -> a -> Type)
            (eqJ :: j -> j -> Type)
            (relJ :: j -> a -> Type)
            (eqE :: e -> e -> Type)
            (grF :: i -> kc -> Type)
            (grG :: j -> kc -> Type)
            (app :: a %m -> a %m -> a)
            (k :: a)
            (s :: a)
            {x :: RTPair (RTPair kc (AsmSecRel i e)) j}
            {pt :: RTPair j (AsmSecRel (RTPair i j) (RTPair e (RTPair i j)))}.
        AsmPiEq
            a
            (RTPair i j)
            (AsmPbReal a app k s i relI j relJ kc grF grG)
            j
            eqJ
            (RTPair e (RTPair i j))
            (AsmPbEq e (RTPair i j) eqE (AsmPbEq i j eqI eqJ))
            (AsmPbSndGr i j eqJ)
            (MkRTPair (PairSnd x) (BCPiFwdSec i j e eqI eqJ (PairSnd (PairFst x))))
            pt ->
        BCPiFwdGr a i j kc e eqI relI eqJ relJ eqE grF grG app k s x pt

-- | Witness that the first projection of an 'RTPair' equals @v@ (zero existentials).
type FstIs :: forall (x :: Type) (y :: Type) -> x -> RTPair x y -> Type
data FstIs x y v p where
    MkFstIs ::
        forall (x :: Type) (y :: Type) {v :: x} {p :: RTPair x y}.
        PairFst p :~: v ->
        FstIs x y v p

-- | Existential pairing two predicates over a carrier @x@.
type SomeMatch :: forall (x :: Type) -> (x -> Type) -> (x -> Type) -> Type
data SomeMatch x p q where
    MkSomeMatch ::
        forall (x :: Type) (p :: x -> Type) (q :: x -> Type) {w :: x}.
        p w ->
        q w ->
        SomeMatch x p q

-- | Section relation for backward Pi Beck-Chevalley: @Pi_p(q*(E)) -> g*(Pi_f(E))@.
type BCPiBwdSec ::
    forall (i :: Type) (j :: Type) (e :: Type) ->
    j ->
    AsmSecRel (RTPair i j) (RTPair e (RTPair i j)) ->
    AsmSecRel i e
data BCPiBwdSec i j e vj sec' vi ve where
    MkBCPiBwdSec ::
        forall (i :: Type) (j :: Type) (e :: Type) (vj :: j) (sec' :: AsmSecRel (RTPair i j) (RTPair e (RTPair i j))) {vi :: i} {ve :: e}.
        SomeMatch (RTPair e (RTPair i j)) (sec' (MkRTPair vi vj)) (FstIs e (RTPair i j) ve) ->
        BCPiBwdSec i j e vj sec' vi ve

-- | Backward graph for Pi Beck-Chevalley: @Pi_p(q*(E)) -> g*(Pi_f(E))@ over @J@.
type BCPiBwdGr ::
    forall (a :: Type) ->
    forall (i :: Type) (j :: Type) (kc :: Type) (e :: Type) ->
    (i -> a -> Type) ->
    (j -> j -> Type) ->
    (kc -> kc -> Type) ->
    (e -> e -> Type) ->
    (i -> kc -> Type) ->
    (j -> kc -> Type) ->
    RTPair j (AsmSecRel (RTPair i j) (RTPair e (RTPair i j))) ->
    RTPair (RTPair kc (AsmSecRel i e)) j ->
    Type
data BCPiBwdGr a i j kc e relI eqJ eqK eqE grF grG x y where
    MkBCPiBwdGr ::
        forall
            (a :: Type)
            (i :: Type)
            (j :: Type)
            (kc :: Type)
            (e :: Type)
            (relI :: i -> a -> Type)
            (eqJ :: j -> j -> Type)
            (eqK :: kc -> kc -> Type)
            (eqE :: e -> e -> Type)
            (grF :: i -> kc -> Type)
            (grG :: j -> kc -> Type)
            {x :: RTPair j (AsmSecRel (RTPair i j) (RTPair e (RTPair i j)))}
            {y :: RTPair (RTPair kc (AsmSecRel i e)) j}.
        grG (PairFst x) (PairFst (PairFst y)) ->
        AsmPiEq a i relI kc eqK e eqE grF (MkRTPair (PairFst (PairFst y)) (BCPiBwdSec i j e (PairFst x) (PairSnd x))) (PairFst y) ->
        eqJ (PairFst x) (PairSnd y) ->
        BCPiBwdGr a i j kc e relI eqJ eqK eqE grF grG x y

{- | Beck-Chevalley isomorphism for @Pi@ on the canonical pullback @P = I x_K J@
of @f : I -> K@ and @g : J -> K@ with @q = p1 : P -> I@ and @p = p2 : P -> J@:
@g*(Pi_f(E)) =~= Pi_p(q*(E))@ in @Asm(A) / J@.
-}
asmBeckChevalleyPi ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (i :: Type)
        (eqI :: i -> i -> Type)
        (relI :: i -> a -> Type)
        (j :: Type)
        (eqJ :: j -> j -> Type)
        (relJ :: j -> a -> Type)
        (kc :: Type)
        (eqK :: kc -> kc -> Type)
        (relK :: kc -> a -> Type)
        (e :: Type)
        (eqE :: e -> e -> Type)
        (relE :: e -> a -> Type)
        (grF :: i -> kc -> Type)
        (grG :: j -> kc -> Type)
        (grP :: e -> i -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv i eqI relI kc eqK relK grF ->
    AsmSetMor a app eqv j eqJ relJ kc eqK relK grG ->
    AsmSliceObj a app eqv i eqI relI e eqE relE grP ->
    AsmSliceIso
        a
        app
        eqv
        j
        eqJ
        relJ
        (RTPair (RTPair kc (AsmSecRel i e)) j)
        (AsmPbEq (RTPair kc (AsmSecRel i e)) j (AsmPiEq a i relI kc eqK e eqE grF) eqJ)
        (AsmPbReal a app k s (RTPair kc (AsmSecRel i e)) (AsmPiReal a app k s i eqI relI kc relK e eqE relE grF grP) j relJ kc (AsmPiProjGr kc i e eqK) grG)
        (AsmPbSndGr (RTPair kc (AsmSecRel i e)) j eqJ)
        (RTPair j (AsmSecRel (RTPair i j) (RTPair e (RTPair i j))))
        (AsmPiEq a (RTPair i j) (AsmPbReal a app k s i relI j relJ kc grF grG) j eqJ (RTPair e (RTPair i j)) (AsmPbEq e (RTPair i j) eqE (AsmPbEq i j eqI eqJ)) (AsmPbSndGr i j eqJ))
        ( AsmPiReal
            a
            app
            k
            s
            (RTPair i j)
            (AsmPbEq i j eqI eqJ)
            (AsmPbReal a app k s i relI j relJ kc grF grG)
            j
            relJ
            (RTPair e (RTPair i j))
            (AsmPbEq e (RTPair i j) eqE (AsmPbEq i j eqI eqJ))
            (AsmPbReal a app k s e relE (RTPair i j) (AsmPbReal a app k s i relI j relJ kc grF grG) i grP (AsmPbFstGr i j eqI))
            (AsmPbSndGr i j eqJ)
            (AsmPbSndGr e (RTPair i j) (AsmPbEq i j eqI eqJ))
        )
        (AsmPiProjGr j (RTPair i j) (RTPair e (RTPair i j)) eqJ)
        (BCPiFwdGr a i j kc e eqI relI eqJ relJ eqE grF grG app k s)
        (BCPiBwdGr a i j kc e relI eqJ eqK eqE grF grG)
asmBeckChevalleyPi k s ca morF morG slE@(MkAsmSliceObj morP) =
    let morQ = asmPbFstMor k s ca morF morG
        morPp = asmPbSndMor k s ca morF morG
        piF = asmPiObj k s ca morF slE
        lhsObj = asmReidxObj k s ca morG piF
        qE = asmReidxObj k s ca morQ slE
        rhsObj = asmPiObj k s ca morPp qE
        lhsSet = asmSetMorDom (sliceProj lhsObj)
        rhsSet = asmSetMorDom (sliceProj rhsObj)
        setQE = asmSetMorDom (sliceProj qE)
        piFSet = asmPiSet k s ca morF morP
     in case morF of
            MkAsmSetMor setI setK _ _ hClF _ _ -> case morG of
                MkAsmSetMor setJ _ hTotG hFuncG hClG tg hTrG -> case morP of
                    MkAsmSetMor setE _ _ _ _ _ _ -> case mkPairOps k s ca of
                        po@(MkPairOps _ _ pFst lFst pSnd lSnd pp p1L p2L) ->
                            -- Forward tracker: r = <<rk, u>, rj> |-> <rj, \rp -> <u (P1 rp), rp>>
                            case mkArg21C k ca of
                                MkArg21C a21 l21 -> case mkArg22C k s ca of
                                    MkArg22C a22 l22 -> case mkB2C k s ca pFst a21 of
                                        MkB2C f1 lF1 -> case mkB2C k s ca pSnd f1 of
                                            MkB2C u2 lU2 -> case mkB2C k s ca pFst a22 of
                                                MkB2C rp1 lRp1 -> case mkS2C k s ca u2 rp1 of
                                                    MkS2C urp1 lUrp1 -> case mkB2C k s ca pp urp1 of
                                                        MkB2C ppU lPpU -> case mkS2C k s ca ppU a22 of
                                                            MkS2C secFwdC lSecFwd -> case mkFork1C k s ca po pSnd secFwdC of
                                                                MkFork1C tFwd lFwd1 lFwd2 ->
                                                                    -- Backward tracker: r = <rj, v> |-> <<tg rj, \ri -> P1 (v (pp ri rj))>, rj>
                                                                    case mkB2C k s ca pSnd a21 of
                                                                        MkB2C v2 lV2 -> case mkB2C k s ca pFst a21 of
                                                                            MkB2C rj2 lRj2 -> case mkB2C k s ca pp a22 of
                                                                                MkB2C ppRi lPpRi -> case mkS2C k s ca ppRi rj2 of
                                                                                    MkS2C pairArg lPairArg -> case mkS2C k s ca v2 pairArg of
                                                                                        MkS2C vPair lVPair -> case mkB2C k s ca pFst vPair of
                                                                                            MkB2C secBwdC lSecBwd -> case mkCompC k s ca tg pFst of
                                                                                                MkCompC tg1 lTg1 -> case mkFork1C k s ca po tg1 secBwdC of
                                                                                                    MkFork1C piBwdC lPiB1 lPiB2 -> case mkFork1C k s ca po piBwdC pFst of
                                                                                                        MkFork1C tBwd lBwd1 lBwd2 ->
                                                                                                            let mkPbReal ::
                                                                                                                    forall {vi :: i} {vj :: j} {vk :: kc}.
                                                                                                                    foreach (ri :: a) (rj :: a) ->
                                                                                                                    relI vi ri ->
                                                                                                                    relJ vj rj ->
                                                                                                                    grF vi vk ->
                                                                                                                    grG vj vk ->
                                                                                                                    AsmPbReal a app k s i relI j relJ kc grF grG (MkRTPair vi vj) (app (app pp ri) rj)
                                                                                                                mkPbReal ri rj rvi rvj fv gv =
                                                                                                                    case kiComb k s ca of
                                                                                                                        Reveal ki Refl -> case apply2 ca pp ri rj of
                                                                                                                            Reveal pr Refl -> case caApply ca pr k of
                                                                                                                                Reveal pr1 Refl -> case caApply ca pr ki of
                                                                                                                                    Reveal pr2 Refl ->
                                                                                                                                        MkAsmPbReal
                                                                                                                                            (asmSetSat setI pr1 ri (p1L ri rj) rvi)
                                                                                                                                            (asmSetSat setJ pr2 rj (p2L ri rj) rvj)
                                                                                                                                            fv
                                                                                                                                            gv
                                                                                                             in MkAsmSliceIso
                                                                                                                    ( MkAsmSliceMor
                                                                                                                        lhsObj
                                                                                                                        rhsObj
                                                                                                                        ( MkAsmSetMor
                                                                                                                            lhsSet
                                                                                                                            rhsSet
                                                                                                                            (\_ (MkAsmPbReal _ _ _ _) -> MkSomeAsmVal (MkBCPiFwdGr (asmPiEqRefl setJ setQE)))
                                                                                                                            ( \r1 r2 (MkAsmPbReal _ rvj1 (MkAsmPiProjGr ej1) gv1) (MkAsmPbReal _ rvj2 (MkAsmPiProjGr ej2) gv2) (MkAsmPbEq (MkAsmPiEq _ fwd12 bwd12) ej) (MkBCPiFwdGr eq1) (MkBCPiFwdGr eq2) ->
                                                                                                                                case kiComb k s ca of
                                                                                                                                    Reveal ki Refl -> case caApply ca r1 ki of
                                                                                                                                        Reveal r12 Refl -> case caApply ca r2 ki of
                                                                                                                                            Reveal r22 Refl ->
                                                                                                                                                let eqMid =
                                                                                                                                                        MkAsmPiEq
                                                                                                                                                            ej
                                                                                                                                                            ( \rp (MkAsmPbReal rvi rvj fv gv) (MkAsmPbSndGr ejp) (MkBCPiFwdSec sw1 ei1 ej1') ->
                                                                                                                                                                case caApply ca rp k of
                                                                                                                                                                    Reveal rp1v Refl -> case caApply ca rp ki of
                                                                                                                                                                        Reveal rp2v Refl ->
                                                                                                                                                                            let ekA = hFuncG rp2v r12 rvj rvj1 ejp gv gv1
                                                                                                                                                                                fv1 = hClF rp1v rvi (asmSetRefl setI) (asmSetTrans setK ekA (asmSetSym setK ej1)) fv
                                                                                                                                                                             in case fwd12 rp1v rvi fv1 sw1 of
                                                                                                                                                                                    MkSomeEq sw2 ew12 ->
                                                                                                                                                                                        mkSomePairEqR (MkBCPiFwdSec sw2 ei1 ej1') (MkAsmPbEq ew12 (MkAsmPbEq (asmSetRefl setI) (asmSetRefl setJ)))
                                                                                                                                                            )
                                                                                                                                                            ( \rp (MkAsmPbReal rvi rvj fv gv) (MkAsmPbSndGr ejp) (MkBCPiFwdSec sw2 ei2 ej2') ->
                                                                                                                                                                case caApply ca rp k of
                                                                                                                                                                    Reveal rp1v Refl -> case caApply ca rp ki of
                                                                                                                                                                        Reveal rp2v Refl ->
                                                                                                                                                                            let ekB = hFuncG rp2v r22 rvj rvj2 ejp gv gv2
                                                                                                                                                                                fv2 = hClF rp1v rvi (asmSetRefl setI) (asmSetTrans setK ekB (asmSetSym setK ej2)) fv
                                                                                                                                                                             in case bwd12 rp1v rvi fv2 sw2 of
                                                                                                                                                                                    MkSomeEq sw1 ew21 ->
                                                                                                                                                                                        mkSomePairEqR (MkBCPiFwdSec sw1 ei2 ej2') (MkAsmPbEq ew21 (MkAsmPbEq (asmSetRefl setI) (asmSetRefl setJ)))
                                                                                                                                                            )
                                                                                                                                                 in asmPiEqTrans morPp setQE (asmPiEqSym setJ eq1) (asmPiEqTrans morPp setQE eqMid eq2)
                                                                                                                            )
                                                                                                                            ( \r1 (MkAsmPbReal _ rvj1 (MkAsmPiProjGr ej1) gv1) (MkAsmPbEq (MkAsmPiEq ek12 fwd12 bwd12) ej) eqPi (MkBCPiFwdGr eq1) ->
                                                                                                                                case kiComb k s ca of
                                                                                                                                    Reveal ki Refl -> case caApply ca r1 ki of
                                                                                                                                        Reveal r12 Refl ->
                                                                                                                                            let eqSec =
                                                                                                                                                    MkAsmPiEq
                                                                                                                                                        (asmSetSym setJ ej)
                                                                                                                                                        ( \rp (MkAsmPbReal rvi rvj fv gv) (MkAsmPbSndGr ejp) (MkBCPiFwdSec sw2 ei2 ej2') ->
                                                                                                                                                            case caApply ca rp k of
                                                                                                                                                                Reveal rp1v Refl -> case caApply ca rp ki of
                                                                                                                                                                    Reveal rp2v Refl ->
                                                                                                                                                                        let ekA = hFuncG rp2v r12 rvj rvj1 (asmSetTrans setJ ejp (asmSetSym setJ ej)) gv gv1
                                                                                                                                                                            fv2 = hClF rp1v rvi (asmSetRefl setI) (asmSetTrans setK ekA (asmSetTrans setK (asmSetSym setK ej1) ek12)) fv
                                                                                                                                                                         in case bwd12 rp1v rvi fv2 sw2 of
                                                                                                                                                                                MkSomeEq sw1 ew21 ->
                                                                                                                                                                                    mkSomePairEqR (MkBCPiFwdSec sw1 ei2 ej2') (MkAsmPbEq ew21 (MkAsmPbEq (asmSetRefl setI) (asmSetRefl setJ)))
                                                                                                                                                        )
                                                                                                                                                        ( \rp (MkAsmPbReal rvi rvj fv gv) (MkAsmPbSndGr ejp) (MkBCPiFwdSec sw1 ei1 ej1') ->
                                                                                                                                                            case caApply ca rp k of
                                                                                                                                                                Reveal rp1v Refl -> case caApply ca rp ki of
                                                                                                                                                                    Reveal rp2v Refl ->
                                                                                                                                                                        let ekA = hFuncG rp2v r12 rvj rvj1 ejp gv gv1
                                                                                                                                                                            fv1 = hClF rp1v rvi (asmSetRefl setI) (asmSetTrans setK ekA (asmSetSym setK ej1)) fv
                                                                                                                                                                         in case fwd12 rp1v rvi fv1 sw1 of
                                                                                                                                                                                MkSomeEq sw2 ew12 ->
                                                                                                                                                                                    mkSomePairEqR (MkBCPiFwdSec sw2 ei1 ej1') (MkAsmPbEq ew12 (MkAsmPbEq (asmSetRefl setI) (asmSetRefl setJ)))
                                                                                                                                                        )
                                                                                                                                             in MkBCPiFwdGr (asmPiEqTrans morPp setQE eqSec (asmPiEqTrans morPp setQE eq1 eqPi))
                                                                                                                            )
                                                                                                                            tFwd
                                                                                                                            ( \r (MkAsmPbReal (MkAsmPiReal _ hTot hSec hFunc hTr) rvj0 (MkAsmPiProjGr ej0) gv0) (MkBCPiFwdGr eqPi) ->
                                                                                                                                case kiComb k s ca of
                                                                                                                                    Reveal ki Refl -> case caApply ca r k of
                                                                                                                                        Reveal r1 Refl -> case caApply ca r ki of
                                                                                                                                            Reveal r2 Refl -> case caApply ca r1 ki of
                                                                                                                                                Reveal u Refl -> case caApply ca tFwd r of
                                                                                                                                                    Reveal cr Refl -> case caApply ca cr k of
                                                                                                                                                        Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                                                            Reveal cr2 Refl ->
                                                                                                                                                                let rSelf =
                                                                                                                                                                        MkAsmPiReal
                                                                                                                                                                            (asmSetSat setJ cr1 r2 (caTrans ca (lFwd1 r) (lSnd r)) rvj0)
                                                                                                                                                                            ( \rp (MkAsmPbReal rvi rvj fv gv) (MkAsmPbSndGr ejp) ->
                                                                                                                                                                                case caApply ca rp k of
                                                                                                                                                                                    Reveal rp1v Refl -> case caApply ca rp ki of
                                                                                                                                                                                        Reveal rp2v Refl ->
                                                                                                                                                                                            let ekA = hFuncG rp2v r2 rvj rvj0 ejp gv gv0
                                                                                                                                                                                                fv1 = hClF rp1v rvi (asmSetRefl setI) (asmSetTrans setK ekA (asmSetSym setK ej0)) fv
                                                                                                                                                                                             in case hTot rp1v rvi fv1 of
                                                                                                                                                                                                    MkSomeAsmVal sw -> mkSomePairValR (MkBCPiFwdSec sw (asmSetRefl setI) (asmSetRefl setJ))
                                                                                                                                                                            )
                                                                                                                                                                            (\_ _ _ (MkBCPiFwdSec _ ei' ej') -> MkAsmPbSndGr (MkAsmPbEq (asmSetSym setI ei') (asmSetSym setJ ej')))
                                                                                                                                                                            ( \rp1v rp2v (MkAsmPbReal rvi1 rvj1 fv1 gv1) (MkAsmPbReal rvi2 _ _ _) (MkAsmPbSndGr ejp) (MkAsmPbEq ei12 ej12) (MkBCPiFwdSec sw1 ei1 ej1') (MkBCPiFwdSec sw2 ei2 ej2') ->
                                                                                                                                                                                case caApply ca rp1v k of
                                                                                                                                                                                    Reveal rp11 Refl -> case caApply ca rp1v ki of
                                                                                                                                                                                        Reveal rp12 Refl -> case caApply ca rp2v k of
                                                                                                                                                                                            Reveal rp21 Refl ->
                                                                                                                                                                                                let ekA = hFuncG rp12 r2 rvj1 rvj0 ejp gv1 gv0
                                                                                                                                                                                                    fv1' = hClF rp11 rvi1 (asmSetRefl setI) (asmSetTrans setK ekA (asmSetSym setK ej0)) fv1
                                                                                                                                                                                                 in MkAsmPbEq
                                                                                                                                                                                                        (hFunc rp11 rp21 rvi1 rvi2 fv1' ei12 sw1 sw2)
                                                                                                                                                                                                        (MkAsmPbEq (asmSetTrans setI (asmSetSym setI ei1) (asmSetTrans setI ei12 ei2)) (asmSetTrans setJ (asmSetSym setJ ej1') (asmSetTrans setJ ej12 ej2')))
                                                                                                                                                                            )
                                                                                                                                                                            ( \rp rpb@(MkAsmPbReal rvi rvj fv gv) (MkAsmPbSndGr ejp) (MkBCPiFwdSec sw ei' ej') ->
                                                                                                                                                                                case caApply ca rp k of
                                                                                                                                                                                    Reveal rp1v Refl -> case caApply ca rp ki of
                                                                                                                                                                                        Reveal rp2v Refl -> case caApply ca u rp1v of
                                                                                                                                                                                            Reveal urp Refl -> case apply2 ca pp urp rp of
                                                                                                                                                                                                Reveal pRes Refl -> case caApply ca cr2 rp of
                                                                                                                                                                                                    Reveal cr2rp Refl -> case caApply ca cr2rp k of
                                                                                                                                                                                                        Reveal out1 Refl -> case caApply ca cr2rp ki of
                                                                                                                                                                                                            Reveal out2 Refl -> case apply2 ca ppU r rp of
                                                                                                                                                                                                                Reveal _ Refl -> case apply2 ca a21 r rp of
                                                                                                                                                                                                                    Reveal a1v Refl -> case apply2 ca a22 r rp of
                                                                                                                                                                                                                        Reveal a2v Refl -> case apply2 ca f1 r rp of
                                                                                                                                                                                                                            Reveal f1v Refl ->
                                                                                                                                                                                                                                let ekA = hFuncG rp2v r2 rvj rvj0 ejp gv gv0
                                                                                                                                                                                                                                    fv1 = hClF rp1v rvi (asmSetRefl setI) (asmSetTrans setK ekA (asmSetSym setK ej0)) fv
                                                                                                                                                                                                                                    eF1 = caTrans ca (lF1 r rp) (useP1Of k ca a1v r (lFst a1v) (l21 r rp))
                                                                                                                                                                                                                                    eU2 = caTrans ca (lU2 r rp) (useP2Of k s ca f1v r1 (lSnd f1v) eF1)
                                                                                                                                                                                                                                    eRp1 = caTrans ca (lRp1 r rp) (useP1Of k ca a2v rp (lFst a2v) (l22 r rp))
                                                                                                                                                                                                                                    eUrp = useS2 ca rp1 r rp u (lUrp1 r rp) eU2 eRp1
                                                                                                                                                                                                                                    ePpU = useB2 ca pp (lPpU r rp) eUrp
                                                                                                                                                                                                                                    eSec = case caApply ca pp urp of
                                                                                                                                                                                                                                        Reveal ppu' Refl -> useS2 ca a22 r rp ppu' (lSecFwd r rp) ePpU (l22 r rp)
                                                                                                                                                                                                                                    eCr2 = caTrans ca (caAppL ca rp (lFwd2 r)) eSec
                                                                                                                                                                                                                                    eOut1 = caTrans ca (p1Eq k ca cr2rp pRes eCr2) (p1L urp rp)
                                                                                                                                                                                                                                    eOut2 = caTrans ca (p2Eq k s ca cr2rp pRes eCr2) (p2L urp rp)
                                                                                                                                                                                                                                 in MkAsmPbReal
                                                                                                                                                                                                                                        (asmSetSat setE out1 urp eOut1 (hTr rp1v rvi fv1 sw))
                                                                                                                                                                                                                                        (asmSetResp (asmPbSet k s ca morF morG) out2 (MkAsmPbEq ei' ej') (asmSetSat (asmPbSet k s ca morF morG) out2 rp eOut2 rpb))
                                                                                                                                                                                                                                        (hSec rp1v rvi fv1 sw)
                                                                                                                                                                                                                                        (MkAsmPbFstGr (asmSetSym setI ei'))
                                                                                                                                                                            )
                                                                                                                                                                 in asmSetResp rhsSet cr eqPi rSelf
                                                                                                                            )
                                                                                                                        )
                                                                                                                        ( MkAsmSetMorEq
                                                                                                                            ( \_ _ (MkAsmCompGr (MkBCPiFwdGr (MkAsmPiEq ej1 _ _)) (MkAsmPiProjGr ej2)) (MkAsmPbSndGr ej3) ->
                                                                                                                                asmSetTrans setJ (asmSetSym setJ ej2) (asmSetTrans setJ (asmSetSym setJ ej1) ej3)
                                                                                                                            )
                                                                                                                        )
                                                                                                                    )
                                                                                                                    ( MkAsmSliceMor
                                                                                                                        rhsObj
                                                                                                                        lhsObj
                                                                                                                        ( MkAsmSetMor
                                                                                                                            rhsSet
                                                                                                                            lhsSet
                                                                                                                            ( \r (MkAsmPiReal rvj _ _ _ _) -> case caApply ca r k of
                                                                                                                                Reveal r1 Refl -> case hTotG r1 rvj of
                                                                                                                                    MkSomeAsmVal gv -> mkSomePairValL (MkBCPiBwdGr gv (asmPiEqRefl setK setE) (asmSetRefl setJ))
                                                                                                                            )
                                                                                                                            ( \r1 r2 (MkAsmPiReal rvj1 hTot1 _ hFunc1 _) (MkAsmPiReal rvj2 hTot2 _ hFunc2 _) (MkAsmPiEq ej fwd bwd) (MkBCPiBwdGr gv1 eq1 ej1) (MkBCPiBwdGr gv2 eq2 ej2) ->
                                                                                                                                case caApply ca r1 k of
                                                                                                                                    Reveal r11 Refl -> case caApply ca r2 k of
                                                                                                                                        Reveal r21 Refl ->
                                                                                                                                            let ek = hFuncG r11 r21 rvj1 rvj2 ej gv1 gv2
                                                                                                                                                eqMid =
                                                                                                                                                    MkAsmPiEq
                                                                                                                                                        ek
                                                                                                                                                        ( \ri rvi fv1 (MkBCPiBwdSec (MkSomeMatch sw1 (MkFstIs Refl))) ->
                                                                                                                                                            let fv2 = hClF ri rvi (asmSetRefl setI) ek fv1
                                                                                                                                                                rpb1 = mkPbReal ri r11 rvi rvj1 fv1 gv1
                                                                                                                                                                rpb2 = mkPbReal ri r21 rvi rvj2 fv2 gv2
                                                                                                                                                             in case apply2 ca pp ri r11 of
                                                                                                                                                                    Reveal p1 Refl -> case apply2 ca pp ri r21 of
                                                                                                                                                                        Reveal p2 Refl -> case fwd p1 rpb1 (MkAsmPbSndGr (asmSetRefl setJ)) sw1 of
                                                                                                                                                                            MkSomeEq sw2a (MkAsmPbEq ew1 _) -> case hTot2 p2 rpb2 (MkAsmPbSndGr (asmSetRefl setJ)) of
                                                                                                                                                                                MkSomeAsmVal sw2b -> case hFunc2 p1 p2 rpb1 rpb2 (MkAsmPbSndGr ej) (MkAsmPbEq (asmSetRefl setI) ej) sw2a sw2b of
                                                                                                                                                                                    MkAsmPbEq ew2 _ -> MkSomeEq (MkBCPiBwdSec (MkSomeMatch sw2b (MkFstIs Refl))) (asmSetTrans setE ew1 ew2)
                                                                                                                                                        )
                                                                                                                                                        ( \ri rvi fv2 (MkBCPiBwdSec (MkSomeMatch sw2 (MkFstIs Refl))) ->
                                                                                                                                                            let fv1 = hClF ri rvi (asmSetRefl setI) (asmSetSym setK ek) fv2
                                                                                                                                                                rpb1 = mkPbReal ri r11 rvi rvj1 fv1 gv1
                                                                                                                                                                rpb2 = mkPbReal ri r21 rvi rvj2 fv2 gv2
                                                                                                                                                             in case apply2 ca pp ri r11 of
                                                                                                                                                                    Reveal p1 Refl -> case apply2 ca pp ri r21 of
                                                                                                                                                                        Reveal p2 Refl -> case bwd p2 rpb2 (MkAsmPbSndGr (asmSetRefl setJ)) sw2 of
                                                                                                                                                                            MkSomeEq sw1a (MkAsmPbEq ew1 _) -> case hTot1 p1 rpb1 (MkAsmPbSndGr (asmSetRefl setJ)) of
                                                                                                                                                                                MkSomeAsmVal sw1b -> case hFunc1 p2 p1 rpb2 rpb1 (MkAsmPbSndGr (asmSetSym setJ ej)) (MkAsmPbEq (asmSetRefl setI) (asmSetSym setJ ej)) sw1a sw1b of
                                                                                                                                                                                    MkAsmPbEq ew2 _ -> MkSomeEq (MkBCPiBwdSec (MkSomeMatch sw1b (MkFstIs Refl))) (asmSetTrans setE ew1 ew2)
                                                                                                                                                        )
                                                                                                                                             in MkAsmPbEq
                                                                                                                                                    (asmPiEqTrans morF setE (asmPiEqSym setK eq1) (asmPiEqTrans morF setE eqMid eq2))
                                                                                                                                                    (asmSetTrans setJ (asmSetSym setJ ej1) (asmSetTrans setJ ej ej2))
                                                                                                                            )
                                                                                                                            ( \r1 rPi1@(MkAsmPiReal rvj1 hTot1 _ hFunc1 _) eq12@(MkAsmPiEq ej fwd bwd) (MkAsmPbEq eqPt@(MkAsmPiEq ek12 _ _) ej') (MkBCPiBwdGr gv1 eq1 ej1) ->
                                                                                                                                case caApply ca r1 k of
                                                                                                                                    Reveal r11 Refl ->
                                                                                                                                        let gv2 = hClG r11 rvj1 ej ek12 gv1
                                                                                                                                            rvj2 = asmSetResp setJ r11 ej rvj1
                                                                                                                                         in case asmSetResp rhsSet r1 eq12 rPi1 of
                                                                                                                                                MkAsmPiReal _ hTot2 _ hFunc2 _ ->
                                                                                                                                                    let eqSec =
                                                                                                                                                            MkAsmPiEq
                                                                                                                                                                (asmSetSym setK ek12)
                                                                                                                                                                ( \ri rvi fv2 (MkBCPiBwdSec (MkSomeMatch sw2 (MkFstIs Refl))) ->
                                                                                                                                                                    let fv1 = hClF ri rvi (asmSetRefl setI) (asmSetSym setK ek12) fv2
                                                                                                                                                                        rpb1 = mkPbReal ri r11 rvi rvj1 fv1 gv1
                                                                                                                                                                        rpb2 = mkPbReal ri r11 rvi rvj2 fv2 gv2
                                                                                                                                                                     in case apply2 ca pp ri r11 of
                                                                                                                                                                            Reveal p1 Refl -> case bwd p1 rpb2 (MkAsmPbSndGr (asmSetRefl setJ)) sw2 of
                                                                                                                                                                                MkSomeEq sw1a (MkAsmPbEq ew1 _) -> case hTot1 p1 rpb1 (MkAsmPbSndGr (asmSetRefl setJ)) of
                                                                                                                                                                                    MkSomeAsmVal sw1b -> case hFunc1 p1 p1 rpb2 rpb1 (MkAsmPbSndGr (asmSetSym setJ ej)) (MkAsmPbEq (asmSetRefl setI) (asmSetSym setJ ej)) sw1a sw1b of
                                                                                                                                                                                        MkAsmPbEq ew2 _ -> MkSomeEq (MkBCPiBwdSec (MkSomeMatch sw1b (MkFstIs Refl))) (asmSetTrans setE ew1 ew2)
                                                                                                                                                                )
                                                                                                                                                                ( \ri rvi fv1 (MkBCPiBwdSec (MkSomeMatch sw1 (MkFstIs Refl))) ->
                                                                                                                                                                    let fv2 = hClF ri rvi (asmSetRefl setI) ek12 fv1
                                                                                                                                                                        rpb1 = mkPbReal ri r11 rvi rvj1 fv1 gv1
                                                                                                                                                                        rpb2 = mkPbReal ri r11 rvi rvj2 fv2 gv2
                                                                                                                                                                     in case apply2 ca pp ri r11 of
                                                                                                                                                                            Reveal p1 Refl -> case fwd p1 rpb1 (MkAsmPbSndGr (asmSetRefl setJ)) sw1 of
                                                                                                                                                                                MkSomeEq sw2a (MkAsmPbEq ew1 _) -> case hTot2 p1 rpb2 (MkAsmPbSndGr (asmSetRefl setJ)) of
                                                                                                                                                                                    MkSomeAsmVal sw2b -> case hFunc2 p1 p1 rpb1 rpb2 (MkAsmPbSndGr ej) (MkAsmPbEq (asmSetRefl setI) ej) sw2a sw2b of
                                                                                                                                                                                        MkAsmPbEq ew2 _ -> MkSomeEq (MkBCPiBwdSec (MkSomeMatch sw2b (MkFstIs Refl))) (asmSetTrans setE ew1 ew2)
                                                                                                                                                                )
                                                                                                                                                     in MkBCPiBwdGr
                                                                                                                                                            gv2
                                                                                                                                                            (asmPiEqTrans morF setE eqSec (asmPiEqTrans morF setE eq1 eqPt))
                                                                                                                                                            (asmSetTrans setJ (asmSetSym setJ ej) (asmSetTrans setJ ej1 ej'))
                                                                                                                            )
                                                                                                                            tBwd
                                                                                                                            ( \r (MkAsmPiReal rvj hTot hSec hFunc hTr) (MkBCPiBwdGr gv eqPt ej') ->
                                                                                                                                case kiComb k s ca of
                                                                                                                                    Reveal ki Refl -> case caApply ca r k of
                                                                                                                                        Reveal r1 Refl -> case caApply ca r ki of
                                                                                                                                            Reveal v Refl -> case caApply ca tg r1 of
                                                                                                                                                Reveal tgr1 Refl -> case caApply ca piBwdC r of
                                                                                                                                                    Reveal pbr Refl -> case caApply ca tBwd r of
                                                                                                                                                        Reveal cr Refl -> case caApply ca cr k of
                                                                                                                                                            Reveal cr1 Refl -> case caApply ca cr ki of
                                                                                                                                                                Reveal cr2 Refl -> case caApply ca cr1 k of
                                                                                                                                                                    Reveal cr11 Refl -> case caApply ca cr1 ki of
                                                                                                                                                                        Reveal cr12 Refl ->
                                                                                                                                                                            let eCr1 = lBwd1 r
                                                                                                                                                                                eCr11 = caTrans ca (p1Eq k ca cr1 pbr eCr1) (caTrans ca (lPiB1 r) (useComp ca tg (lTg1 r) (lFst r)))
                                                                                                                                                                                eCr12 = caTrans ca (p2Eq k s ca cr1 pbr eCr1) (lPiB2 r)
                                                                                                                                                                                eCr2 = caTrans ca (lBwd2 r) (lFst r)
                                                                                                                                                                                rPiSelf =
                                                                                                                                                                                    MkAsmPiReal
                                                                                                                                                                                        (asmSetSat setK cr11 tgr1 eCr11 (hTrG r1 rvj gv))
                                                                                                                                                                                        ( \ri rvi fv ->
                                                                                                                                                                                            let rpb = mkPbReal ri r1 rvi rvj fv gv
                                                                                                                                                                                             in case apply2 ca pp ri r1 of
                                                                                                                                                                                                    Reveal pr Refl -> case hTot pr rpb (MkAsmPbSndGr (asmSetRefl setJ)) of
                                                                                                                                                                                                        MkSomeAsmVal sw -> MkSomeAsmVal (MkBCPiBwdSec (MkSomeMatch sw (MkFstIs Refl)))
                                                                                                                                                                                        )
                                                                                                                                                                                        ( \ri rvi fv (MkBCPiBwdSec (MkSomeMatch sw (MkFstIs Refl))) ->
                                                                                                                                                                                            let rpb = mkPbReal ri r1 rvi rvj fv gv
                                                                                                                                                                                             in case apply2 ca pp ri r1 of
                                                                                                                                                                                                    Reveal pr Refl -> case caApply ca v pr of
                                                                                                                                                                                                        Reveal vpr Refl -> case caApply ca vpr k of
                                                                                                                                                                                                            Reveal vpr1 Refl -> case hTr pr rpb (MkAsmPbSndGr (asmSetRefl setJ)) sw of
                                                                                                                                                                                                                MkAsmPbReal rve _ gp (MkAsmPbFstGr eiA) ->
                                                                                                                                                                                                                    case hSec pr rpb (MkAsmPbSndGr (asmSetRefl setJ)) sw of
                                                                                                                                                                                                                        MkAsmPbSndGr (MkAsmPbEq eiB _) ->
                                                                                                                                                                                                                            case morP of
                                                                                                                                                                                                                                MkAsmSetMor _ _ _ _ hClP _ _ ->
                                                                                                                                                                                                                                    hClP vpr1 rve (asmSetRefl setE) (asmSetTrans setI (asmSetSym setI eiA) eiB) gp
                                                                                                                                                                                        )
                                                                                                                                                                                        ( \ri1 ri2 rv1 rv2 fv1 ei (MkBCPiBwdSec (MkSomeMatch sw1 (MkFstIs Refl))) (MkBCPiBwdSec (MkSomeMatch sw2 (MkFstIs Refl))) ->
                                                                                                                                                                                            let fv2 = hClF ri1 rv1 ei (asmSetRefl setK) fv1
                                                                                                                                                                                                rpb1 = mkPbReal ri1 r1 rv1 rvj fv1 gv
                                                                                                                                                                                                rpb2 = mkPbReal ri2 r1 rv2 rvj fv2 gv
                                                                                                                                                                                             in case apply2 ca pp ri1 r1 of
                                                                                                                                                                                                    Reveal pr1 Refl -> case apply2 ca pp ri2 r1 of
                                                                                                                                                                                                        Reveal pr2 Refl ->
                                                                                                                                                                                                            case hFunc pr1 pr2 rpb1 rpb2 (MkAsmPbSndGr (asmSetRefl setJ)) (MkAsmPbEq ei (asmSetRefl setJ)) sw1 sw2 of
                                                                                                                                                                                                                MkAsmPbEq ew _ -> ew
                                                                                                                                                                                        )
                                                                                                                                                                                        ( \ri rvi fv (MkBCPiBwdSec (MkSomeMatch sw (MkFstIs Refl))) ->
                                                                                                                                                                                            let rpb = mkPbReal ri r1 rvi rvj fv gv
                                                                                                                                                                                             in case apply2 ca pp ri r1 of
                                                                                                                                                                                                    Reveal pr Refl -> case caApply ca v pr of
                                                                                                                                                                                                        Reveal vpr Refl -> case caApply ca vpr k of
                                                                                                                                                                                                            Reveal vpr1 Refl -> case caApply ca cr12 ri of
                                                                                                                                                                                                                Reveal outE Refl -> case apply2 ca a21 r ri of
                                                                                                                                                                                                                    Reveal a1v Refl -> case apply2 ca vPair r ri of
                                                                                                                                                                                                                        Reveal vpv Refl -> case caApply ca pp ri of
                                                                                                                                                                                                                            Reveal ppri Refl ->
                                                                                                                                                                                                                                let eV2 = caTrans ca (lV2 r ri) (useP2Of k s ca a1v r (lSnd a1v) (l21 r ri))
                                                                                                                                                                                                                                    eRj2 = caTrans ca (lRj2 r ri) (useP1Of k ca a1v r (lFst a1v) (l21 r ri))
                                                                                                                                                                                                                                    ePair = useS2 ca rj2 r ri ppri (lPairArg r ri) (useB2 ca pp (lPpRi r ri) (l22 r ri)) eRj2
                                                                                                                                                                                                                                    eVP = useS2 ca pairArg r ri v (lVPair r ri) eV2 ePair
                                                                                                                                                                                                                                    eSec = caTrans ca (lSecBwd r ri) (useP1Of k ca vpv vpr (lFst vpv) eVP)
                                                                                                                                                                                                                                    eAll = caTrans ca (caAppL ca ri eCr12) eSec
                                                                                                                                                                                                                                 in case hTr pr rpb (MkAsmPbSndGr (asmSetRefl setJ)) sw of
                                                                                                                                                                                                                                        MkAsmPbReal rve _ _ _ -> asmSetSat setE outE vpr1 eAll rve
                                                                                                                                                                                        )
                                                                                                                                                                                gv' = hClG r1 rvj ej' (asmSetRefl setK) gv
                                                                                                                                                                             in MkAsmPbReal
                                                                                                                                                                                    (asmSetResp piFSet cr1 eqPt rPiSelf)
                                                                                                                                                                                    (asmSetResp setJ cr2 ej' (asmSetSat setJ cr2 r1 eCr2 rvj))
                                                                                                                                                                                    (MkAsmPiProjGr (case eqPt of MkAsmPiEq ek _ _ -> asmSetSym setK ek))
                                                                                                                                                                                    gv'
                                                                                                                            )
                                                                                                                        )
                                                                                                                        ( MkAsmSetMorEq
                                                                                                                            ( \_ _ (MkAsmCompGr (MkBCPiBwdGr _ _ ej1) (MkAsmPbSndGr ej2)) (MkAsmPiProjGr ej3) ->
                                                                                                                                asmSetTrans setJ (asmSetSym setJ ej2) (asmSetTrans setJ (asmSetSym setJ ej1) ej3)
                                                                                                                            )
                                                                                                                        )
                                                                                                                    )
                                                                                                                    ( MkAsmSliceMorEq
                                                                                                                        ( MkAsmSetMorEq
                                                                                                                            ( \r (MkAsmPbReal _ rvj0 (MkAsmPiProjGr ek0) gv0) (MkAsmCompGr (MkBCPiFwdGr (MkAsmPiEq ejF fwdF bwdF)) (MkBCPiBwdGr gv1 eqB ejB)) (MkAsmPbEq eqPi3 ej3) ->
                                                                                                                                case kiComb k s ca of
                                                                                                                                    Reveal ki Refl -> case caApply ca r ki of
                                                                                                                                        Reveal r2 Refl ->
                                                                                                                                            let ek01 = hFuncG r2 r2 rvj0 (asmSetResp setJ r2 ejF rvj0) ejF gv0 gv1
                                                                                                                                                ekMid = asmSetTrans setK ek0 ek01
                                                                                                                                                rvj1 = asmSetResp setJ r2 ejF rvj0
                                                                                                                                                eqMid =
                                                                                                                                                    MkAsmPiEq
                                                                                                                                                        ekMid
                                                                                                                                                        ( \ri rvi fv0 sw0 ->
                                                                                                                                                            let fv1 = hClF ri rvi (asmSetRefl setI) ekMid fv0
                                                                                                                                                                rpb1 = mkPbReal ri r2 rvi rvj1 fv1 gv1
                                                                                                                                                             in case apply2 ca pp ri r2 of
                                                                                                                                                                    Reveal pr Refl -> case fwdF pr rpb1 (MkAsmPbSndGr (asmSetSym setJ ejF)) (mkBCPiFwdSec sw0 (asmSetRefl setI) (asmSetRefl setJ)) of
                                                                                                                                                                        MkSomeEq swB1 (MkAsmPbEq ew1' _) -> MkSomeEq (MkBCPiBwdSec (MkSomeMatch swB1 (MkFstIs Refl))) ew1'
                                                                                                                                                        )
                                                                                                                                                        ( \ri rvi fv1 (MkBCPiBwdSec (MkSomeMatch swB (MkFstIs Refl))) ->
                                                                                                                                                            let rpb1 = mkPbReal ri r2 rvi rvj1 fv1 gv1
                                                                                                                                                             in case apply2 ca pp ri r2 of
                                                                                                                                                                    Reveal pr Refl -> case bwdF pr rpb1 (MkAsmPbSndGr (asmSetRefl setJ)) swB of
                                                                                                                                                                        MkSomeEq (MkBCPiFwdSec sw0 _ _) (MkAsmPbEq ew _) -> MkSomeEq sw0 ew
                                                                                                                                                        )
                                                                                                                                             in MkAsmPbEq
                                                                                                                                                    (asmPiEqTrans morF setE (asmPiEqSym setK eqB) (asmPiEqTrans morF setE (asmPiEqSym setK eqMid) eqPi3))
                                                                                                                                                    (asmSetTrans setJ (asmSetSym setJ ejB) (asmSetTrans setJ (asmSetSym setJ ejF) ej3))
                                                                                                                            )
                                                                                                                        )
                                                                                                                    )
                                                                                                                    ( MkAsmSliceMorEq
                                                                                                                        ( MkAsmSetMorEq
                                                                                                                            ( \r (MkAsmPiReal rvj0 hTot0 hSec0 hFunc0 _) (MkAsmCompGr (MkBCPiBwdGr gv0 (MkAsmPiEq ekB fwdB bwdB) ejB) (MkBCPiFwdGr eqF)) eqPi3 ->
                                                                                                                                case caApply ca r k of
                                                                                                                                    Reveal r1 Refl ->
                                                                                                                                        let eqMid =
                                                                                                                                                MkAsmPiEq
                                                                                                                                                    ejB
                                                                                                                                                    ( \rp rpb@(MkAsmPbReal rvi rvj fv gv) (MkAsmPbSndGr ejp) sw0 ->
                                                                                                                                                        case kiComb k s ca of
                                                                                                                                                            Reveal ki Refl -> case caApply ca rp k of
                                                                                                                                                                Reveal rp1v Refl -> case caApply ca rp ki of
                                                                                                                                                                    Reveal rp2v Refl ->
                                                                                                                                                                        let ekA = hFuncG rp2v r1 rvj rvj0 ejp gv gv0
                                                                                                                                                                            fv0 = hClF rp1v rvi (asmSetRefl setI) ekA fv
                                                                                                                                                                            rpb0 = mkPbReal rp1v r1 rvi rvj0 fv0 gv0
                                                                                                                                                                         in case apply2 ca pp rp1v r1 of
                                                                                                                                                                                Reveal pr0 Refl -> case hTot0 pr0 rpb0 (MkAsmPbSndGr (asmSetRefl setJ)) of
                                                                                                                                                                                    MkSomeAsmVal sw0' ->
                                                                                                                                                                                        case hFunc0 rp pr0 rpb rpb0 (MkAsmPbSndGr ejp) (MkAsmPbEq (asmSetRefl setI) ejp) sw0 sw0' of
                                                                                                                                                                                            MkAsmPbEq ew1 _ ->
                                                                                                                                                                                                case hSec0 rp rpb (MkAsmPbSndGr ejp) sw0 of
                                                                                                                                                                                                    MkAsmPbSndGr (MkAsmPbEq eiS ejS) ->
                                                                                                                                                                                                        case fwdB rp1v rvi fv0 (MkBCPiBwdSec (MkSomeMatch sw0' (MkFstIs Refl))) of
                                                                                                                                                                                                            MkSomeEq swF ew2 ->
                                                                                                                                                                                                                mkSomePairEqR
                                                                                                                                                                                                                    (MkBCPiFwdSec swF (asmSetSym setI eiS) (asmSetSym setJ ejS))
                                                                                                                                                                                                                    (MkAsmPbEq (asmSetTrans setE ew1 ew2) (MkAsmPbEq (asmSetRefl setI) (asmSetRefl setJ)))
                                                                                                                                                    )
                                                                                                                                                    ( \rp rpb@(MkAsmPbReal rvi rvj fv gv) (MkAsmPbSndGr ejp) (MkBCPiFwdSec swF eiF ejF) ->
                                                                                                                                                        case kiComb k s ca of
                                                                                                                                                            Reveal ki Refl -> case caApply ca rp k of
                                                                                                                                                                Reveal rp1v Refl -> case caApply ca rp ki of
                                                                                                                                                                    Reveal rp2v Refl ->
                                                                                                                                                                        let ejp0 = asmSetTrans setJ ejp (asmSetSym setJ ejB)
                                                                                                                                                                            ekA = hFuncG rp2v r1 rvj rvj0 ejp0 gv gv0
                                                                                                                                                                            fv1 = hClF rp1v rvi (asmSetRefl setI) (asmSetTrans setK ekA ekB) fv
                                                                                                                                                                            rpb0 = mkPbReal rp1v r1 rvi rvj0 (hClF rp1v rvi (asmSetRefl setI) ekA fv) gv0
                                                                                                                                                                         in case bwdB rp1v rvi fv1 swF of
                                                                                                                                                                                MkSomeEq (MkBCPiBwdSec (MkSomeMatch sw0' (MkFstIs Refl))) ew1 ->
                                                                                                                                                                                    case apply2 ca pp rp1v r1 of
                                                                                                                                                                                        Reveal pr0 Refl -> case hTot0 rp rpb (MkAsmPbSndGr ejp0) of
                                                                                                                                                                                            MkSomeAsmVal sw0 ->
                                                                                                                                                                                                case hFunc0 pr0 rp rpb0 rpb (MkAsmPbSndGr (asmSetRefl setJ)) (MkAsmPbEq (asmSetRefl setI) (asmSetSym setJ ejp0)) sw0' sw0 of
                                                                                                                                                                                                    MkAsmPbEq ew2 _ ->
                                                                                                                                                                                                        case hSec0 rp rpb (MkAsmPbSndGr ejp0) sw0 of
                                                                                                                                                                                                            MkAsmPbSndGr (MkAsmPbEq eiS ejS) ->
                                                                                                                                                                                                                MkSomeEq
                                                                                                                                                                                                                    sw0
                                                                                                                                                                                                                    (MkAsmPbEq (asmSetTrans setE ew1 ew2) (MkAsmPbEq (asmSetTrans setI (asmSetSym setI eiF) (asmSetSym setI eiS)) (asmSetTrans setJ (asmSetSym setJ ejF) (asmSetSym setJ ejS))))
                                                                                                                                                    )
                                                                                                                                         in asmPiEqTrans morPp setQE (asmPiEqSym setJ eqF) (asmPiEqTrans morPp setQE (asmPiEqSym setJ eqMid) eqPi3)
                                                                                                                            )
                                                                                                                        )
                                                                                                                    )

-- ---------------------------------------------------------------------------
-- 7. Packaged LCCC record (aligned with Data.Category.Slice.Rel.LCCC.Dependent)
-- ---------------------------------------------------------------------------

{- | Slice adjunction witness @L -| R@ between @Asm(A) / I@ and @Asm(A) / J@,
mirroring @SliceAdj@ in "Data.Category.Slice.Rel.Adjunction.Dependent" and
adding the beta, eta, and triangle identities.
-}
type AsmSliceAdj ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    a ->
    a ->
    (a -> a -> Type) ->
    forall (i :: Type) ->
    (i -> i -> Type) ->
    (i -> a -> Type) ->
    forall (j :: Type) ->
    (j -> j -> Type) ->
    (j -> a -> Type) ->
    (i -> j -> Type) ->
    Type
data AsmSliceAdj a app k s eqv i eqI relI j eqJ relJ grF where
    MkAsmSliceAdj ::
        forall
            (a :: Type)
            {m :: Matchability}
            (app :: a %m -> a %m -> a)
            (k :: a)
            (s :: a)
            (eqv :: a -> a -> Type)
            (i :: Type)
            (eqI :: i -> i -> Type)
            (relI :: i -> a -> Type)
            (j :: Type)
            (eqJ :: j -> j -> Type)
            (relJ :: j -> a -> Type)
            (grF :: i -> j -> Type).
        -- | The base arrow @f : I -> J@.
        AsmSetMor a app eqv i eqI relI j eqJ relJ grF ->
        -- | @Sigma_f@ object map.
        ( forall (e :: Type) (eqE :: e -> e -> Type) (relE :: e -> a -> Type) (grP :: e -> i -> Type).
          AsmSliceObj a app eqv i eqI relI e eqE relE grP ->
          AsmSliceObj a app eqv j eqJ relJ e eqE relE (AsmCompGr e i j grP grF)
        ) ->
        -- | @f*@ object map.
        ( forall (d :: Type) (eqD :: d -> d -> Type) (relD :: d -> a -> Type) (grQ :: d -> j -> Type).
          AsmSliceObj a app eqv j eqJ relJ d eqD relD grQ ->
          AsmSliceObj a app eqv i eqI relI (RTPair d i) (AsmPbEq d i eqD eqI) (AsmPbReal a app k s d relD i relI j grQ grF) (AsmPbSndGr d i eqI)
        ) ->
        -- | @Pi_f@ object map.
        ( forall (e :: Type) (eqE :: e -> e -> Type) (relE :: e -> a -> Type) (grP :: e -> i -> Type).
          AsmSliceObj a app eqv i eqI relI e eqE relE grP ->
          AsmSliceObj a app eqv j eqJ relJ (RTPair j (AsmSecRel i e)) (AsmPiEq a i relI j eqJ e eqE grF) (AsmPiReal a app k s i eqI relI j relJ e eqE relE grF grP) (AsmPiProjGr j i e eqJ)
        ) ->
        AsmSliceAdj a app k s eqv i eqI relI j eqJ relJ grF

{- | Locally cartesian closed structure record for @Asm(A)@ over a total
combinatory algebra @(a, app, k, s, eqv)@.
See Note [Locally cartesian closed structure of Asm(A)] and
Note [Relation to SliceLCCC].
-}
type AsmLCCC ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    a ->
    a ->
    (a -> a -> Type) ->
    Type
data AsmLCCC a app k s eqv where
    MkAsmLCCC ::
        forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (k :: a) (s :: a) (eqv :: a -> a -> Type).
        -- | Slice identities.
        ( forall (i :: Type) (eqI :: i -> i -> Type) (relI :: i -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (grP :: x -> i -> Type).
          AsmSliceObj a app eqv i eqI relI x eqX relX grP ->
          AsmSliceMor a app eqv i eqI relI x eqX relX grP x eqX relX grP eqX
        ) ->
        -- | Slice composition.
        ( forall (i :: Type) (eqI :: i -> i -> Type) (relI :: i -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (grP :: x -> i -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> a -> Type) (grQ :: y -> i -> Type) (z :: Type) (eqZ :: z -> z -> Type) (relZ :: z -> a -> Type) (grR :: z -> i -> Type) (gr1 :: x -> y -> Type) (gr2 :: y -> z -> Type).
          AsmSliceMor a app eqv i eqI relI x eqX relX grP y eqY relY grQ gr1 ->
          AsmSliceMor a app eqv i eqI relI y eqY relY grQ z eqZ relZ grR gr2 ->
          AsmSliceMor a app eqv i eqI relI x eqX relX grP z eqZ relZ grR (AsmCompGr x y z gr1 gr2)
        ) ->
        -- | Reindexing @f*@ on objects.
        ( forall (i :: Type) (eqI :: i -> i -> Type) (relI :: i -> a -> Type) (j :: Type) (eqJ :: j -> j -> Type) (relJ :: j -> a -> Type) (d :: Type) (eqD :: d -> d -> Type) (relD :: d -> a -> Type) (grF :: i -> j -> Type) (grQ :: d -> j -> Type).
          AsmSetMor a app eqv i eqI relI j eqJ relJ grF ->
          AsmSliceObj a app eqv j eqJ relJ d eqD relD grQ ->
          AsmSliceObj a app eqv i eqI relI (RTPair d i) (AsmPbEq d i eqD eqI) (AsmPbReal a app k s d relD i relI j grQ grF) (AsmPbSndGr d i eqI)
        ) ->
        -- | Left adjoint @Sigma_f@ on objects.
        ( forall (i :: Type) (eqI :: i -> i -> Type) (relI :: i -> a -> Type) (j :: Type) (eqJ :: j -> j -> Type) (relJ :: j -> a -> Type) (e :: Type) (eqE :: e -> e -> Type) (relE :: e -> a -> Type) (grF :: i -> j -> Type) (grP :: e -> i -> Type).
          AsmSetMor a app eqv i eqI relI j eqJ relJ grF ->
          AsmSliceObj a app eqv i eqI relI e eqE relE grP ->
          AsmSliceObj a app eqv j eqJ relJ e eqE relE (AsmCompGr e i j grP grF)
        ) ->
        -- | Right adjoint @Pi_f@ on objects.
        ( forall (i :: Type) (eqI :: i -> i -> Type) (relI :: i -> a -> Type) (j :: Type) (eqJ :: j -> j -> Type) (relJ :: j -> a -> Type) (e :: Type) (eqE :: e -> e -> Type) (relE :: e -> a -> Type) (grF :: i -> j -> Type) (grP :: e -> i -> Type).
          AsmSetMor a app eqv i eqI relI j eqJ relJ grF ->
          AsmSliceObj a app eqv i eqI relI e eqE relE grP ->
          AsmSliceObj a app eqv j eqJ relJ (RTPair j (AsmSecRel i e)) (AsmPiEq a i relI j eqJ e eqE grF) (AsmPiReal a app k s i eqI relI j relJ e eqE relE grF grP) (AsmPiProjGr j i e eqJ)
        ) ->
        -- | @Sigma_f -| f*@ unit.
        ( forall (i :: Type) (eqI :: i -> i -> Type) (relI :: i -> a -> Type) (j :: Type) (eqJ :: j -> j -> Type) (relJ :: j -> a -> Type) (e :: Type) (eqE :: e -> e -> Type) (relE :: e -> a -> Type) (grF :: i -> j -> Type) (grP :: e -> i -> Type).
          AsmSetMor a app eqv i eqI relI j eqJ relJ grF ->
          AsmSliceObj a app eqv i eqI relI e eqE relE grP ->
          AsmSliceMor a app eqv i eqI relI e eqE relE grP (RTPair e i) (AsmPbEq e i eqE eqI) (AsmPbReal a app k s e relE i relI j (AsmCompGr e i j grP grF) grF) (AsmPbSndGr e i eqI) (AsmSigmaUnitGr e i eqE grP)
        ) ->
        -- | @Sigma_f -| f*@ counit.
        ( forall (i :: Type) (eqI :: i -> i -> Type) (relI :: i -> a -> Type) (j :: Type) (eqJ :: j -> j -> Type) (relJ :: j -> a -> Type) (d :: Type) (eqD :: d -> d -> Type) (relD :: d -> a -> Type) (grF :: i -> j -> Type) (grQ :: d -> j -> Type).
          AsmSetMor a app eqv i eqI relI j eqJ relJ grF ->
          AsmSliceObj a app eqv j eqJ relJ d eqD relD grQ ->
          AsmSliceMor a app eqv j eqJ relJ (RTPair d i) (AsmPbEq d i eqD eqI) (AsmPbReal a app k s d relD i relI j grQ grF) (AsmCompGr (RTPair d i) i j (AsmPbSndGr d i eqI) grF) d eqD relD grQ (AsmPbFstGr d i eqD)
        ) ->
        -- | @f* -| Pi_f@ unit.
        ( forall (i :: Type) (eqI :: i -> i -> Type) (relI :: i -> a -> Type) (j :: Type) (eqJ :: j -> j -> Type) (relJ :: j -> a -> Type) (d :: Type) (eqD :: d -> d -> Type) (relD :: d -> a -> Type) (grF :: i -> j -> Type) (grQ :: d -> j -> Type).
          AsmSetMor a app eqv i eqI relI j eqJ relJ grF ->
          AsmSliceObj a app eqv j eqJ relJ d eqD relD grQ ->
          AsmSliceMor
            a
            app
            eqv
            j
            eqJ
            relJ
            d
            eqD
            relD
            grQ
            (RTPair j (AsmSecRel i (RTPair d i)))
            (AsmPiEq a i relI j eqJ (RTPair d i) (AsmPbEq d i eqD eqI) grF)
            (AsmPiReal a app k s i eqI relI j relJ (RTPair d i) (AsmPbEq d i eqD eqI) (AsmPbReal a app k s d relD i relI j grQ grF) grF (AsmPbSndGr d i eqI))
            (AsmPiProjGr j i (RTPair d i) eqJ)
            (AsmPiLamGr a d i relI j eqJ (RTPair d i) (AsmPbEq d i eqD eqI) grQ grF (AsmPbEq d i eqD eqI))
        ) ->
        -- | @f* -| Pi_f@ counit (@ev@).
        ( forall (i :: Type) (eqI :: i -> i -> Type) (relI :: i -> a -> Type) (j :: Type) (eqJ :: j -> j -> Type) (relJ :: j -> a -> Type) (e :: Type) (eqE :: e -> e -> Type) (relE :: e -> a -> Type) (grF :: i -> j -> Type) (grP :: e -> i -> Type).
          AsmSetMor a app eqv i eqI relI j eqJ relJ grF ->
          AsmSliceObj a app eqv i eqI relI e eqE relE grP ->
          AsmSliceMor
            a
            app
            eqv
            i
            eqI
            relI
            (RTPair (RTPair j (AsmSecRel i e)) i)
            (AsmPbEq (RTPair j (AsmSecRel i e)) i (AsmPiEq a i relI j eqJ e eqE grF) eqI)
            (AsmPbReal a app k s (RTPair j (AsmSecRel i e)) (AsmPiReal a app k s i eqI relI j relJ e eqE relE grF grP) i relI j (AsmPiProjGr j i e eqJ) grF)
            (AsmPbSndGr (RTPair j (AsmSecRel i e)) i eqI)
            e
            eqE
            relE
            grP
            (AsmPiEvalGr i j e eqE)
        ) ->
        -- | @f* -| Pi_f@ transpose (@lam@).
        ( forall (i :: Type) (eqI :: i -> i -> Type) (relI :: i -> a -> Type) (j :: Type) (eqJ :: j -> j -> Type) (relJ :: j -> a -> Type) (d :: Type) (eqD :: d -> d -> Type) (relD :: d -> a -> Type) (grQ :: d -> j -> Type) (e :: Type) (eqE :: e -> e -> Type) (relE :: e -> a -> Type) (grP :: e -> i -> Type) (grF :: i -> j -> Type) (grH :: RTPair d i -> e -> Type).
          AsmSetMor a app eqv i eqI relI j eqJ relJ grF ->
          AsmSliceObj a app eqv j eqJ relJ d eqD relD grQ ->
          AsmSliceObj a app eqv i eqI relI e eqE relE grP ->
          AsmSliceMor a app eqv i eqI relI (RTPair d i) (AsmPbEq d i eqD eqI) (AsmPbReal a app k s d relD i relI j grQ grF) (AsmPbSndGr d i eqI) e eqE relE grP grH ->
          AsmSliceMor a app eqv j eqJ relJ d eqD relD grQ (RTPair j (AsmSecRel i e)) (AsmPiEq a i relI j eqJ e eqE grF) (AsmPiReal a app k s i eqI relI j relJ e eqE relE grF grP) (AsmPiProjGr j i e eqJ) (AsmPiLamGr a d i relI j eqJ e eqE grQ grF grH)
        ) ->
        -- | Sigma Beck-Chevalley on canonical pullbacks.
        ( forall (i :: Type) (eqI :: i -> i -> Type) (relI :: i -> a -> Type) (j :: Type) (eqJ :: j -> j -> Type) (relJ :: j -> a -> Type) (kc :: Type) (eqK :: kc -> kc -> Type) (relK :: kc -> a -> Type) (e :: Type) (eqE :: e -> e -> Type) (relE :: e -> a -> Type) (grF :: i -> kc -> Type) (grG :: j -> kc -> Type) (grP :: e -> i -> Type).
          AsmSetMor a app eqv i eqI relI kc eqK relK grF ->
          AsmSetMor a app eqv j eqJ relJ kc eqK relK grG ->
          AsmSliceObj a app eqv i eqI relI e eqE relE grP ->
          AsmSliceIso
            a
            app
            eqv
            j
            eqJ
            relJ
            (RTPair e (RTPair i j))
            (AsmPbEq e (RTPair i j) eqE (AsmPbEq i j eqI eqJ))
            (AsmPbReal a app k s e relE (RTPair i j) (AsmPbReal a app k s i relI j relJ kc grF grG) i grP (AsmPbFstGr i j eqI))
            (AsmCompGr (RTPair e (RTPair i j)) (RTPair i j) j (AsmPbSndGr e (RTPair i j) (AsmPbEq i j eqI eqJ)) (AsmPbSndGr i j eqJ))
            (RTPair e j)
            (AsmPbEq e j eqE eqJ)
            (AsmPbReal a app k s e relE j relJ kc (AsmCompGr e i kc grP grF) grG)
            (AsmPbSndGr e j eqJ)
            (BCSigmaFwdGr e i j eqE eqJ)
            (BCSigmaBwdGr e i j eqE grP eqJ)
        ) ->
        -- | Pi Beck-Chevalley on canonical pullbacks.
        ( forall (i :: Type) (eqI :: i -> i -> Type) (relI :: i -> a -> Type) (j :: Type) (eqJ :: j -> j -> Type) (relJ :: j -> a -> Type) (kc :: Type) (eqK :: kc -> kc -> Type) (relK :: kc -> a -> Type) (e :: Type) (eqE :: e -> e -> Type) (relE :: e -> a -> Type) (grF :: i -> kc -> Type) (grG :: j -> kc -> Type) (grP :: e -> i -> Type).
          AsmSetMor a app eqv i eqI relI kc eqK relK grF ->
          AsmSetMor a app eqv j eqJ relJ kc eqK relK grG ->
          AsmSliceObj a app eqv i eqI relI e eqE relE grP ->
          AsmSliceIso
            a
            app
            eqv
            j
            eqJ
            relJ
            (RTPair (RTPair kc (AsmSecRel i e)) j)
            (AsmPbEq (RTPair kc (AsmSecRel i e)) j (AsmPiEq a i relI kc eqK e eqE grF) eqJ)
            (AsmPbReal a app k s (RTPair kc (AsmSecRel i e)) (AsmPiReal a app k s i eqI relI kc relK e eqE relE grF grP) j relJ kc (AsmPiProjGr kc i e eqK) grG)
            (AsmPbSndGr (RTPair kc (AsmSecRel i e)) j eqJ)
            (RTPair j (AsmSecRel (RTPair i j) (RTPair e (RTPair i j))))
            (AsmPiEq a (RTPair i j) (AsmPbReal a app k s i relI j relJ kc grF grG) j eqJ (RTPair e (RTPair i j)) (AsmPbEq e (RTPair i j) eqE (AsmPbEq i j eqI eqJ)) (AsmPbSndGr i j eqJ))
            ( AsmPiReal
                a
                app
                k
                s
                (RTPair i j)
                (AsmPbEq i j eqI eqJ)
                (AsmPbReal a app k s i relI j relJ kc grF grG)
                j
                relJ
                (RTPair e (RTPair i j))
                (AsmPbEq e (RTPair i j) eqE (AsmPbEq i j eqI eqJ))
                (AsmPbReal a app k s e relE (RTPair i j) (AsmPbReal a app k s i relI j relJ kc grF grG) i grP (AsmPbFstGr i j eqI))
                (AsmPbSndGr i j eqJ)
                (AsmPbSndGr e (RTPair i j) (AsmPbEq i j eqI eqJ))
            )
            (AsmPiProjGr j (RTPair i j) (RTPair e (RTPair i j)) eqJ)
            (BCPiFwdGr a i j kc e eqI relI eqJ relJ eqE grF grG app k s)
            (BCPiBwdGr a i j kc e relI eqJ eqK eqE grF grG)
        ) ->
        AsmLCCC a app k s eqv

-- | Every total combinatory algebra @A@ makes @Asm(A)@ locally cartesian closed.
asmIsLCCC ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmLCCC a app k s eqv
asmIsLCCC k s ca =
    MkAsmLCCC
        (idAsmSliceMor k s ca)
        (compAsmSliceMor k s ca)
        (asmReidxObj k s ca)
        (asmSigmaObj k s ca)
        (asmPiObj k s ca)
        (asmSigmaUnit k s ca)
        (asmSigmaCounit k s ca)
        (asmPiUnit k s ca)
        (asmPiEval k s ca)
        (asmPiLam k s ca)
        (asmBeckChevalleySigma k s ca)
        (asmBeckChevalleyPi k s ca)

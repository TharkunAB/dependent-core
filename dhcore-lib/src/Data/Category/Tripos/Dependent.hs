{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Wall -Werror -Werror=incomplete-patterns #-}

{- | Constructive Heyting prealgebras ('HeytingPreorder'), general categorical
first-order hyperdoctrines ('Hyperdoctrine'), Set-based triposes ('Tripos'),
generic intuitionistic and hyperdoctrine theorems, and the localic / Kripke
tripos family ('localicTripos') over any preorder, including the constructive
@Set@ tripos ('setPropTripos'), the 3-valued Sierpinski tripos
('sierpinskiTripos'), the discrete Boolean tripos ('boolTripos'), and the
infinite @Nat@-chain tripos ('natChainTripos').

See Note [Relation-indexed hyperdoctrines and triposes],
Note [Domain-witnessed Set functions and pullbacks], and
Note [Localic triposes over preorders].
-}
module Data.Category.Tripos.Dependent (
    -- * Heyting prealgebras and intuitionistic logic
    PreEquiv (..),
    IsTop (..),
    SomeTop (..),
    IsBot (..),
    SomeBot (..),
    IsMeet (..),
    SomeMeet (..),
    IsJoin (..),
    SomeJoin (..),
    IsImp (..),
    SomeImp (..),
    HeytingPreorder (..),
    preEquivRefl,
    preEquivSym,
    preEquivTrans,
    topUnique,
    botUnique,
    meetUnique,
    joinUnique,
    impUnique,
    meetSym,
    meetMono,
    joinSym,
    joinMono,
    impContraL,
    impCovR,
    hpModusPonens,
    hpDoubleNegIntro,
    hpContrapositive,
    hpTripleNeg,
    hpNonContradiction,
    hpDeMorganOr,
    hpDeMorganAndWeak,
    hpMeetDistributesOverJoin,

    -- * Domain-witnessed Set as a relational finite-limit category
    TriUnit (..),
    UnitOk (..),
    TriPair (..),
    PairOk (..),
    AllOk (..),
    allOk,
    SomeRelOut (..),
    SetFun (..),
    IdRel (..),
    idSetFun,
    TriCompRel (..),
    compSetFun,
    BangRel (..),
    bangSetFun,
    FstRel (..),
    fstSetFun,
    SndRel (..),
    sndSetFun,
    PairRel (..),
    pairSetFun,
    DiagRel (..),
    diagSetFun,
    SwapRel (..),
    swapSetFun,
    TPred,
    ChiRel (..),
    chiSetFun,
    EvalPredRel (..),
    evalPredSetFun,
    SomePbWitness (..),
    SetPullback (..),
    PbOk (..),
    canonicalSetPullback,

    -- * General categorical first-order hyperdoctrines
    SomeCatPred (..),
    Hyperdoctrine (..),
    hdReidxUnique,
    hdExistsUnique,
    hdForallUnique,
    hdReidxPreservesTop,
    hdReidxPreservesBot,
    hdReidxPreservesMeet,
    hdReidxPreservesJoin,
    hdFrobeniusFromImp,

    -- * Set-based triposes and derived theorems
    SomeTriposPred (..),
    Tripos (..),
    triposReidxUnique,
    triposExistsUnique,
    triposForallUnique,
    triposReidxPreservesTop,
    triposReidxPreservesBot,
    triposReidxPreservesMeet,
    triposReidxPreservesJoin,
    triposFrobenius,
    triposExistsMono,
    triposForallMono,

    -- * Localic / Kripke triposes over preorders
    IsPreorder (..),
    LocProp,
    SatDown (..),
    satDownIntro,
    satDownMono,
    LocEnt (..),
    LocTop (..),
    LocBot,
    LocMeet (..),
    LocMeetGraph (..),
    LocJoin (..),
    LocImp (..),
    LocImpGraph (..),
    LocReidx (..),
    LocReidxGraph (..),
    LocExists (..),
    LocExistsGraph (..),
    LocForall (..),
    LocForallGraph (..),
    LocTr (..),
    localicHeytingPreorder,
    localicTripos,

    -- * Concrete localic tripos instances
    UnitLE (..),
    unitPreorder,
    setPropTripos,
    BoolLE (..),
    boolOrderPreorder,
    sierpinskiTripos,
    SierpMid (..),
    sierpinskiNotBoolean,
    discretePreorder,
    boolTripos,
    NatLE (..),
    natLEPreorder,
    natChainTripos,
) where

import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality.Dependent (Matchability (Matchable), (:~:) (Refl))
import Data.Void (Void)
import Prelude (Bool (..))

{- Note [Relation-indexed hyperdoctrines and triposes]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A first-order hyperdoctrine (Lawvere 1969; Pitts 2002 "Tripos Theory in
Retrospect", section 2.1; Jacobs 1999) assigns to each base object @X@ a
Heyting prealgebra @P(X)@, to each arrow @f : X -> Y@ a Heyting-preserving
reindexing map @f* : P(Y) -> P(X)@ with left and right adjoints
@exists_f -| f* -| forall_f@ satisfying Beck-Chevalley along pullbacks and
Frobenius reciprocity. A tripos (Hyland, Johnstone, and Pitts 1980; van Oosten
2008, section 2.2) is a Set-based first-order hyperdoctrine with a generic
predicate @tr@ on @Prop@ classifying every predicate @phi@ via
@chi_phi*(tr) <=> phi@.

Under the compiler's totality checker, open type families inside generic
datatypes, existentials of function kind, and nested negative datatypes in
existential packs fail strict positivity (see Note [Slices as a positivity
workaround] in "Data.Category.Slice.Rel.Dependent" and
Note [Local topos record vs dependent-math ElementaryTopos] in
"Data.Realizability.Topos.Dependent"). Therefore:

  * 'HeytingPreorder' specifies @top@, @bot@, @meet@, @join@, and @imp@ via
    non-recursive universal-property witnesses ('IsTop', 'IsBot', 'IsMeet',
    'IsJoin', 'IsImp'), parameterized by a domain witness @ok :: p -> Type@
    and a first-order meet graph relation @meetR :: p -> p -> p -> Type@.
    Keeping @impIntro@ first-order in @meetR@ keeps 'SomeImp' strictly
    positive. Using 'AllOk' supports erased type-level predicates
    (@TPred prop i@), while using @Inspect@ or a subobject witness supports
    retained slice objects from @SliceLCCC@.
  * 'Hyperdoctrine' takes base composition, identities, pullbacks, meet
    graphs, reindexing, and quantifiers as relation parameters, with object,
    morphism, and predicate domain witnesses (@okObj@, @okHom@, @okPred@) so
    both erased triposes and retained regular LCCCs instantiate the same
    interface.
  * 'Tripos' specializes the base to domain-witnessed 'SetFun' morphisms,
    indexes predicates directly as @TPred prop i = i %Matchable -> prop@, and
    exposes the generic predicate @tr :: TPred prop prop@ as a type parameter
    rather than an existential of function kind.
-}

{- Note [Domain-witnessed Set functions and pullbacks]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
In a tripos over @Set@, carriers include higher-order types such as @Prop@ and
@TPred prop x@, whose elements remain erased (@forall {x :: i}@) so proofs
never inspect types at runtime. To construct projections ('FstRel', 'SndRel'),
swaps ('SwapRel'), evaluation maps ('EvalPredRel'), and general pullbacks
('PbOk', 'canonicalSetPullback') on erased carriers without surjective-pairing
axioms or closed type-family reductions, each @Set@ object carries a domain
witness @ok :: i -> Type@:

  * Arbitrary types use 'AllOk' (always inhabited, no inspection).
  * Products @TriPair a b@ use 'PairOk', whose match reveals @MkTriPair u v@
    for erased @u@ and @v@.
  * Pullbacks of @f : (a, okA) -> (c, okC)@ and @g : (b, okB) -> (c, okC)@ use
    carrier @TriPair a b@ with domain witness 'PbOk', yielding projections
    'FstRel' and 'SndRel' and a direct pullback square.
-}

{- Note [Localic triposes over preorders]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
For any preorder @(w, leW)@, downward-closed subsets of @w@ form a complete
Heyting algebra (the Alexandrov frame). Representing elements of @LocProp w@ as
arbitrary @w %Matchable -> Type@ families and saturating downward via 'SatDown'
avoids manual monotonicity proofs on each atomic predicate while keeping all
Heyting connectives, quantifiers, Beck-Chevalley, and the generic predicate
'LocTr' constructive and strictly positive.

Specializing @(w, leW)@ yields:

  * @TriUnit@ ('setPropTripos'): the constructive @Set@ tripos.
  * @(Bool, BoolLE)@ ('sierpinskiTripos'): the 3-element Sierpinski Heyting
    algebra where double-negation elimination fails ('sierpinskiNotBoolean').
  * @(Bool, (:~:))@ ('boolTripos'): the 4-element Boolean tripos.
  * @(Nat, NatLE)@ ('natChainTripos'): the infinite @Nat@-chain Heyting tripos.
-}

-- ---------------------------------------------------------------------------
-- 1. Heyting prealgebras and intuitionistic logic
-- ---------------------------------------------------------------------------

-- | Bi-entailment (equivalence) in a preorder @ent@.
type PreEquiv :: forall {p :: Type}. (p -> p -> Type) -> p -> p -> Type
data PreEquiv ent x y where
    MkPreEquiv ::
        forall {p :: Type} {ent :: p -> p -> Type} {x :: p} {y :: p}.
        { preFwd :: ent x y
        , preBwd :: ent y x
        } ->
        PreEquiv ent x y

-- | Witness that @t@ is a top element in @(p, ok, ent)@.
type IsTop :: forall {p :: Type}. (p -> Type) -> (p -> p -> Type) -> p -> Type
data IsTop ok ent t where
    MkIsTop ::
        forall {p :: Type} {ok :: p -> Type} {ent :: p -> p -> Type} {t :: p}.
        (forall (z :: p). ok z -> ent z t) ->
        IsTop ok ent t

-- | Existential package of a top element in @(p, ok, ent)@.
type SomeTop :: forall {p :: Type}. (p -> Type) -> (p -> p -> Type) -> Type
data SomeTop ok ent where
    MkSomeTop ::
        forall {p :: Type} {ok :: p -> Type} {ent :: p -> p -> Type} (t :: p).
        ok t ->
        IsTop ok ent t ->
        SomeTop ok ent

-- | Witness that @b@ is a bottom element in @(p, ok, ent)@.
type IsBot :: forall {p :: Type}. (p -> Type) -> (p -> p -> Type) -> p -> Type
data IsBot ok ent b where
    MkIsBot ::
        forall {p :: Type} {ok :: p -> Type} {ent :: p -> p -> Type} {b :: p}.
        (forall (z :: p). ok z -> ent b z) ->
        IsBot ok ent b

-- | Existential package of a bottom element in @(p, ok, ent)@.
type SomeBot :: forall {p :: Type}. (p -> Type) -> (p -> p -> Type) -> Type
data SomeBot ok ent where
    MkSomeBot ::
        forall {p :: Type} {ok :: p -> Type} {ent :: p -> p -> Type} (b :: p).
        ok b ->
        IsBot ok ent b ->
        SomeBot ok ent

-- | Witness that @m@ is a binary meet of @x@ and @y@ in @(p, ok, ent)@.
type IsMeet :: forall {p :: Type}. (p -> Type) -> (p -> p -> Type) -> p -> p -> p -> Type
data IsMeet ok ent x y m where
    MkIsMeet ::
        forall {p :: Type} {ok :: p -> Type} {ent :: p -> p -> Type} {x :: p} {y :: p} {m :: p}.
        { meetProjL :: ent m x
        , meetProjR :: ent m y
        , meetUniv :: forall (z :: p). ok z -> ent z x -> ent z y -> ent z m
        } ->
        IsMeet ok ent x y m

-- | Existential package of a binary meet of @x@ and @y@ with its meet-graph witness.
type SomeMeet :: forall {p :: Type}. (p -> Type) -> (p -> p -> Type) -> (p -> p -> p -> Type) -> p -> p -> Type
data SomeMeet ok ent meetR x y where
    MkSomeMeet ::
        forall {p :: Type} {ok :: p -> Type} {ent :: p -> p -> Type} {meetR :: p -> p -> p -> Type} {x :: p} {y :: p} (m :: p).
        ok m ->
        meetR x y m ->
        IsMeet ok ent x y m ->
        SomeMeet ok ent meetR x y

-- | Witness that @j@ is a binary join of @x@ and @y@ in @(p, ok, ent)@.
type IsJoin :: forall {p :: Type}. (p -> Type) -> (p -> p -> Type) -> p -> p -> p -> Type
data IsJoin ok ent x y j where
    MkIsJoin ::
        forall {p :: Type} {ok :: p -> Type} {ent :: p -> p -> Type} {x :: p} {y :: p} {j :: p}.
        { joinInjL :: ent x j
        , joinInjR :: ent y j
        , joinUniv :: forall (z :: p). ok z -> ent x z -> ent y z -> ent j z
        } ->
        IsJoin ok ent x y j

-- | Existential package of a binary join of @x@ and @y@.
type SomeJoin :: forall {p :: Type}. (p -> Type) -> (p -> p -> Type) -> p -> p -> Type
data SomeJoin ok ent x y where
    MkSomeJoin ::
        forall {p :: Type} {ok :: p -> Type} {ent :: p -> p -> Type} {x :: p} {y :: p} (j :: p).
        ok j ->
        IsJoin ok ent x y j ->
        SomeJoin ok ent x y

{- | Witness that @h@ is the Heyting implication @x => y@ in @(p, ok, ent, meetR)@.
First-order in @meetR@ so 'SomeImp' is strictly positive.
-}
type IsImp :: forall {p :: Type}. (p -> Type) -> (p -> p -> Type) -> (p -> p -> p -> Type) -> p -> p -> p -> Type
data IsImp ok ent meetR x y h where
    MkIsImp ::
        forall {p :: Type} {ok :: p -> Type} {ent :: p -> p -> Type} {meetR :: p -> p -> p -> Type} {x :: p} {y :: p} {h :: p}.
        { impElim :: forall {z :: p}. ok z -> ent z h -> ent z x -> ent z y
        , impIntro :: forall (z :: p) {m :: p}. ok z -> ok m -> meetR z x m -> ent m y -> ent z h
        } ->
        IsImp ok ent meetR x y h

-- | Existential package of the Heyting implication @x => y@ via its graph relation @impR@.
type SomeImp :: forall {p :: Type}. (p -> Type) -> (p -> p -> p -> Type) -> p -> p -> Type
data SomeImp ok impR x y where
    MkSomeImp ::
        forall {p :: Type} {ok :: p -> Type} {impR :: p -> p -> p -> Type} {x :: p} {y :: p} (h :: p).
        ok h ->
        impR x y h ->
        SomeImp ok impR x y

-- | A constructive Heyting prealgebra @(p, ok, ent, meetR, impR)@ with no open type families.
type HeytingPreorder ::
    forall (p :: Type) ->
    (p -> Type) ->
    (p -> p -> Type) ->
    (p -> p -> p -> Type) ->
    (p -> p -> p -> Type) ->
    Type
data HeytingPreorder p ok ent meetR impR where
    MkHeytingPreorder ::
        forall (p :: Type) (ok :: p -> Type) (ent :: p -> p -> Type) (meetR :: p -> p -> p -> Type) (impR :: p -> p -> p -> Type).
        { hpRefl :: forall {x :: p}. ok x -> ent x x
        , hpTrans :: forall {x :: p} {y :: p} {z :: p}. ent x y -> ent y z -> ent x z
        , hpTop :: SomeTop ok ent
        , hpBot :: SomeBot ok ent
        , hpMeet :: forall (x :: p) (y :: p). ok x -> ok y -> SomeMeet ok ent meetR x y
        , hpMeetSpec :: forall {x :: p} {y :: p} {m :: p}. meetR x y m -> IsMeet ok ent x y m
        , hpJoin :: forall (x :: p) (y :: p). ok x -> ok y -> SomeJoin ok ent x y
        , hpImp :: forall (x :: p) (y :: p). ok x -> ok y -> SomeImp ok impR x y
        , hpImpSpec :: forall {x :: p} {y :: p} {h :: p}. impR x y h -> IsImp ok ent meetR x y h
        } ->
        HeytingPreorder p ok ent meetR impR

-- | Reflexivity of bi-entailment.
preEquivRefl ::
    forall {p :: Type} {ok :: p -> Type} {ent :: p -> p -> Type} {meetR :: p -> p -> p -> Type} {impR :: p -> p -> p -> Type} {x :: p}.
    HeytingPreorder p ok ent meetR impR ->
    ok x ->
    PreEquiv ent x x
preEquivRefl hp ox = MkPreEquiv (hpRefl hp ox) (hpRefl hp ox)

-- | Symmetry of bi-entailment.
preEquivSym ::
    forall {p :: Type} {ent :: p -> p -> Type} {x :: p} {y :: p}.
    PreEquiv ent x y ->
    PreEquiv ent y x
preEquivSym (MkPreEquiv fwd bwd) = MkPreEquiv bwd fwd

-- | Transitivity of bi-entailment.
preEquivTrans ::
    forall {p :: Type} {ok :: p -> Type} {ent :: p -> p -> Type} {meetR :: p -> p -> p -> Type} {impR :: p -> p -> p -> Type} {x :: p} {y :: p} {z :: p}.
    HeytingPreorder p ok ent meetR impR ->
    PreEquiv ent x y ->
    PreEquiv ent y z ->
    PreEquiv ent x z
preEquivTrans hp (MkPreEquiv f1 b1) (MkPreEquiv f2 b2) =
    MkPreEquiv (hpTrans hp f1 f2) (hpTrans hp b2 b1)

-- | Any two top elements are bi-entailing.
topUnique ::
    forall {p :: Type} {ok :: p -> Type} {ent :: p -> p -> Type} {t1 :: p} {t2 :: p}.
    ok t1 ->
    ok t2 ->
    IsTop ok ent t1 ->
    IsTop ok ent t2 ->
    PreEquiv ent t1 t2
topUnique ot1 ot2 (MkIsTop u1) (MkIsTop u2) = MkPreEquiv (u2 ot1) (u1 ot2)

-- | Any two bottom elements are bi-entailing.
botUnique ::
    forall {p :: Type} {ok :: p -> Type} {ent :: p -> p -> Type} {b1 :: p} {b2 :: p}.
    ok b1 ->
    ok b2 ->
    IsBot ok ent b1 ->
    IsBot ok ent b2 ->
    PreEquiv ent b1 b2
botUnique ob1 ob2 (MkIsBot u1) (MkIsBot u2) = MkPreEquiv (u1 ob2) (u2 ob1)

-- | Any two meets of the same pair are bi-entailing.
meetUnique ::
    forall {p :: Type} {ok :: p -> Type} {ent :: p -> p -> Type} {x :: p} {y :: p} {m1 :: p} {m2 :: p}.
    ok m1 ->
    ok m2 ->
    IsMeet ok ent x y m1 ->
    IsMeet ok ent x y m2 ->
    PreEquiv ent m1 m2
meetUnique om1 om2 (MkIsMeet l1 r1 u1) (MkIsMeet l2 r2 u2) =
    MkPreEquiv (u2 om1 l1 r1) (u1 om2 l2 r2)

-- | Any two joins of the same pair are bi-entailing.
joinUnique ::
    forall {p :: Type} {ok :: p -> Type} {ent :: p -> p -> Type} {x :: p} {y :: p} {j1 :: p} {j2 :: p}.
    ok j1 ->
    ok j2 ->
    IsJoin ok ent x y j1 ->
    IsJoin ok ent x y j2 ->
    PreEquiv ent j1 j2
joinUnique oj1 oj2 (MkIsJoin l1 r1 u1) (MkIsJoin l2 r2 u2) =
    MkPreEquiv (u1 oj2 l2 r2) (u2 oj1 l1 r1)

-- | Any two Heyting implications of the same pair are bi-entailing.
impUnique ::
    forall {p :: Type} {ok :: p -> Type} {ent :: p -> p -> Type} {meetR :: p -> p -> p -> Type} {impR :: p -> p -> p -> Type} {x :: p} {y :: p} {h1 :: p} {h2 :: p}.
    HeytingPreorder p ok ent meetR impR ->
    ok x ->
    ok h1 ->
    ok h2 ->
    IsImp ok ent meetR x y h1 ->
    IsImp ok ent meetR x y h2 ->
    PreEquiv ent h1 h2
impUnique hp ox oh1 oh2 (MkIsImp e1 i1) (MkIsImp e2 i2) =
    case (hpMeet hp oh1 ox, hpMeet hp oh2 ox) of
        (MkSomeMeet om1 mr1 (MkIsMeet l1 r1 _), MkSomeMeet om2 mr2 (MkIsMeet l2 r2 _)) ->
            MkPreEquiv (i2 oh1 om1 mr1 (e1 om1 l1 r1)) (i1 oh2 om2 mr2 (e2 om2 l2 r2))

-- | Symmetry of binary meets.
meetSym ::
    forall {p :: Type} {ok :: p -> Type} {ent :: p -> p -> Type} {x :: p} {y :: p} {m1 :: p} {m2 :: p}.
    ok m1 ->
    ok m2 ->
    IsMeet ok ent x y m1 ->
    IsMeet ok ent y x m2 ->
    PreEquiv ent m1 m2
meetSym om1 om2 (MkIsMeet l1 r1 u1) (MkIsMeet l2 r2 u2) =
    MkPreEquiv (u2 om1 r1 l1) (u1 om2 r2 l2)

-- | Monotonicity of binary meets.
meetMono ::
    forall {p :: Type} {ok :: p -> Type} {ent :: p -> p -> Type} {meetR :: p -> p -> p -> Type} {impR :: p -> p -> p -> Type} {x1 :: p} {x2 :: p} {y1 :: p} {y2 :: p} {m1 :: p} {m2 :: p}.
    HeytingPreorder p ok ent meetR impR ->
    ok m1 ->
    ent x1 x2 ->
    ent y1 y2 ->
    IsMeet ok ent x1 y1 m1 ->
    IsMeet ok ent x2 y2 m2 ->
    ent m1 m2
meetMono hp om1 ex ey (MkIsMeet l1 r1 _) (MkIsMeet _ _ u2) =
    u2 om1 (hpTrans hp l1 ex) (hpTrans hp r1 ey)

-- | Symmetry of binary joins.
joinSym ::
    forall {p :: Type} {ok :: p -> Type} {ent :: p -> p -> Type} {x :: p} {y :: p} {j1 :: p} {j2 :: p}.
    ok j1 ->
    ok j2 ->
    IsJoin ok ent x y j1 ->
    IsJoin ok ent y x j2 ->
    PreEquiv ent j1 j2
joinSym oj1 oj2 (MkIsJoin l1 r1 u1) (MkIsJoin l2 r2 u2) =
    MkPreEquiv (u1 oj2 r2 l2) (u2 oj1 r1 l1)

-- | Monotonicity of binary joins.
joinMono ::
    forall {p :: Type} {ok :: p -> Type} {ent :: p -> p -> Type} {meetR :: p -> p -> p -> Type} {impR :: p -> p -> p -> Type} {x1 :: p} {x2 :: p} {y1 :: p} {y2 :: p} {j1 :: p} {j2 :: p}.
    HeytingPreorder p ok ent meetR impR ->
    ok j2 ->
    ent x1 x2 ->
    ent y1 y2 ->
    IsJoin ok ent x1 y1 j1 ->
    IsJoin ok ent x2 y2 j2 ->
    ent j1 j2
joinMono hp oj2 ex ey (MkIsJoin _ _ u1) (MkIsJoin l2 r2 _) =
    u1 oj2 (hpTrans hp ex l2) (hpTrans hp ey r2)

-- | Contravariance of Heyting implication in its antecedent.
impContraL ::
    forall {p :: Type} {ok :: p -> Type} {ent :: p -> p -> Type} {meetR :: p -> p -> p -> Type} {impR :: p -> p -> p -> Type} {x1 :: p} {x2 :: p} {y :: p} {h1 :: p} {h2 :: p}.
    HeytingPreorder p ok ent meetR impR ->
    ok x1 ->
    ok h2 ->
    ent x1 x2 ->
    IsImp ok ent meetR x2 y h2 ->
    IsImp ok ent meetR x1 y h1 ->
    ent h2 h1
impContraL hp ox1 oh2 ex (MkIsImp e2 _) (MkIsImp _ i1) =
    case hpMeet hp oh2 ox1 of
        MkSomeMeet om1 mr1 (MkIsMeet ml1 mr1' _) ->
            i1 oh2 om1 mr1 (e2 om1 ml1 (hpTrans hp mr1' ex))

-- | Covariance of Heyting implication in its consequent.
impCovR ::
    forall {p :: Type} {ok :: p -> Type} {ent :: p -> p -> Type} {meetR :: p -> p -> p -> Type} {impR :: p -> p -> p -> Type} {x :: p} {y1 :: p} {y2 :: p} {h1 :: p} {h2 :: p}.
    HeytingPreorder p ok ent meetR impR ->
    ok x ->
    ok h1 ->
    ent y1 y2 ->
    IsImp ok ent meetR x y1 h1 ->
    IsImp ok ent meetR x y2 h2 ->
    ent h1 h2
impCovR hp ox oh1 ey (MkIsImp e1 _) (MkIsImp _ i2) =
    case hpMeet hp oh1 ox of
        MkSomeMeet om1 mr1 (MkIsMeet ml1 mr1' _) ->
            i2 oh1 om1 mr1 (hpTrans hp (e1 om1 ml1 mr1') ey)

-- | Intuitionistic modus ponens: @(x => y) /\ x <= y@.
hpModusPonens ::
    forall {p :: Type} {ok :: p -> Type} {ent :: p -> p -> Type} {meetR :: p -> p -> p -> Type} {x :: p} {y :: p} {h :: p} {m :: p}.
    ok m ->
    IsImp ok ent meetR x y h ->
    IsMeet ok ent h x m ->
    ent m y
hpModusPonens om (MkIsImp e _) (MkIsMeet ml mr _) = e om ml mr

-- | Double-negation introduction: @x <= (x => bot) => bot@.
hpDoubleNegIntro ::
    forall {p :: Type} {ok :: p -> Type} {ent :: p -> p -> Type} {meetR :: p -> p -> p -> Type} {impR :: p -> p -> p -> Type} {b :: p} {x :: p} {nx :: p} {nnx :: p}.
    HeytingPreorder p ok ent meetR impR ->
    ok x ->
    ok nx ->
    IsImp ok ent meetR x b nx ->
    IsImp ok ent meetR nx b nnx ->
    ent x nnx
hpDoubleNegIntro hp ox onx (MkIsImp eNx _) (MkIsImp _ iNnx) =
    case hpMeet hp ox onx of
        MkSomeMeet om1 mr1 (MkIsMeet ml1 mr1' _) ->
            iNnx ox om1 mr1 (eNx om1 mr1' ml1)

-- | Contrapositive: @(x <= y) -> ((y => bot) <= (x => bot))@.
hpContrapositive ::
    forall {p :: Type} {ok :: p -> Type} {ent :: p -> p -> Type} {meetR :: p -> p -> p -> Type} {impR :: p -> p -> p -> Type} {b :: p} {x :: p} {y :: p} {nx :: p} {ny :: p}.
    HeytingPreorder p ok ent meetR impR ->
    ok x ->
    ok ny ->
    ent x y ->
    IsImp ok ent meetR y b ny ->
    IsImp ok ent meetR x b nx ->
    ent ny nx
hpContrapositive = impContraL

-- | Triple-negation collapse: @~~~x <=> ~x@.
hpTripleNeg ::
    forall {p :: Type} {ok :: p -> Type} {ent :: p -> p -> Type} {meetR :: p -> p -> p -> Type} {impR :: p -> p -> p -> Type} {b :: p} {x :: p} {nx :: p} {nnx :: p} {nnnx :: p}.
    HeytingPreorder p ok ent meetR impR ->
    ok x ->
    ok nx ->
    ok nnx ->
    ok nnnx ->
    IsImp ok ent meetR x b nx ->
    IsImp ok ent meetR nx b nnx ->
    IsImp ok ent meetR nnx b nnnx ->
    PreEquiv ent nnnx nx
hpTripleNeg hp ox onx onnx onnnx isNx isNnx isNnnx =
    MkPreEquiv
        (hpContrapositive hp ox onnnx (hpDoubleNegIntro hp ox onx isNx isNnx) isNnnx isNx)
        (hpDoubleNegIntro hp onx onnx isNnx isNnnx)

-- | Non-contradiction: @x /\ (x => bot) <= bot@.
hpNonContradiction ::
    forall {p :: Type} {ok :: p -> Type} {ent :: p -> p -> Type} {meetR :: p -> p -> p -> Type} {b :: p} {x :: p} {nx :: p} {m :: p}.
    ok m ->
    IsImp ok ent meetR x b nx ->
    IsMeet ok ent x nx m ->
    ent m b
hpNonContradiction om (MkIsImp eNx _) (MkIsMeet ml mr _) = eNx om mr ml

-- | Intuitionistic De Morgan law for disjunction: @~(x \/ y) <=> (~x /\ ~y)@.
hpDeMorganOr ::
    forall {p :: Type} {ok :: p -> Type} {ent :: p -> p -> Type} {meetR :: p -> p -> p -> Type} {impR :: p -> p -> p -> Type} {b :: p} {x :: p} {y :: p} {j :: p} {nj :: p} {nx :: p} {ny :: p} {m :: p}.
    HeytingPreorder p ok ent meetR impR ->
    ok b ->
    ok x ->
    ok y ->
    ok j ->
    ok nj ->
    ok m ->
    IsJoin ok ent x y j ->
    IsImp ok ent meetR j b nj ->
    IsImp ok ent meetR x b nx ->
    IsImp ok ent meetR y b ny ->
    IsMeet ok ent nx ny m ->
    PreEquiv ent nj m
hpDeMorganOr hp ob ox oy oj onj om (MkIsJoin jl jr ju) isNj@(MkIsImp _ iNj) isNx@(MkIsImp eNx _) isNy@(MkIsImp eNy _) (MkIsMeet ml mr mu) =
    MkPreEquiv
        (mu onj (hpContrapositive hp ox onj jl isNj isNx) (hpContrapositive hp oy onj jr isNj isNy))
        ( case (hpMeet hp om oj, hpImp hp om ob) of
            (MkSomeMeet omMJ mrMJ (MkIsMeet mL mR _), MkSomeImp oImpMB rImpMB) ->
                case hpImpSpec hp rImpMB of
                    MkIsImp eMB iMB ->
                        let fromX = case hpMeet hp ox om of
                                MkSomeMeet omXM mrXM (MkIsMeet xl xr _) ->
                                    iMB ox omXM mrXM (eNx omXM (hpTrans hp xr ml) xl)
                            fromY = case hpMeet hp oy om of
                                MkSomeMeet omYM mrYM (MkIsMeet yl yr _) ->
                                    iMB oy omYM mrYM (eNy omYM (hpTrans hp yr mr) yl)
                            jToImp = ju oImpMB fromX fromY
                         in iNj om omMJ mrMJ (eMB omMJ (hpTrans hp mR jToImp) mL)
        )

-- | Constructive De Morgan implication for conjunction: @(~x \/ ~y) <= ~(x /\ y)@.
hpDeMorganAndWeak ::
    forall {p :: Type} {ok :: p -> Type} {ent :: p -> p -> Type} {meetR :: p -> p -> p -> Type} {impR :: p -> p -> p -> Type} {b :: p} {x :: p} {y :: p} {m :: p} {nm :: p} {nx :: p} {ny :: p} {j :: p}.
    HeytingPreorder p ok ent meetR impR ->
    ok m ->
    ok nm ->
    ok nx ->
    ok ny ->
    IsMeet ok ent x y m ->
    IsImp ok ent meetR m b nm ->
    IsImp ok ent meetR x b nx ->
    IsImp ok ent meetR y b ny ->
    IsJoin ok ent nx ny j ->
    ent j nm
hpDeMorganAndWeak hp om onm onx ony (MkIsMeet ml mr _) isNm isNx isNy (MkIsJoin _ _ ju) =
    ju onm (hpContrapositive hp om onx ml isNx isNm) (hpContrapositive hp om ony mr isNy isNm)

-- | Distributivity in every Heyting prealgebra: @x /\ (y \/ z) <=> (x /\ y) \/ (x /\ z)@.
hpMeetDistributesOverJoin ::
    forall {p :: Type} {ok :: p -> Type} {ent :: p -> p -> Type} {meetR :: p -> p -> p -> Type} {impR :: p -> p -> p -> Type} {x :: p} {y :: p} {z :: p} {jYZ :: p} {mLhs :: p} {mXY :: p} {mXZ :: p} {jRhs :: p}.
    HeytingPreorder p ok ent meetR impR ->
    ok x ->
    ok y ->
    ok z ->
    ok mLhs ->
    ok mXY ->
    ok mXZ ->
    ok jRhs ->
    IsJoin ok ent y z jYZ ->
    IsMeet ok ent x jYZ mLhs ->
    IsMeet ok ent x y mXY ->
    IsMeet ok ent x z mXZ ->
    IsJoin ok ent mXY mXZ jRhs ->
    PreEquiv ent mLhs jRhs
hpMeetDistributesOverJoin hp ox oy oz omLhs omXY omXZ ojRhs (MkIsJoin jlYZ jrYZ juYZ) (MkIsMeet mlLhs mrLhs muLhs) (MkIsMeet mlXY mrXY muXY) (MkIsMeet mlXZ mrXZ muXZ) (MkIsJoin jlRhs jrRhs juRhs) =
    MkPreEquiv
        ( case hpImp hp ox ojRhs of
            MkSomeImp oImp rImp ->
                case hpImpSpec hp rImp of
                    MkIsImp eImp iImp ->
                        let yToImp = case hpMeet hp oy ox of
                                MkSomeMeet omYX mrYX (MkIsMeet yL yR _) ->
                                    iImp oy omYX mrYX (hpTrans hp (muXY omYX yR yL) jlRhs)
                            zToImp = case hpMeet hp oz ox of
                                MkSomeMeet omZX mrZX (MkIsMeet zL zR _) ->
                                    iImp oz omZX mrZX (hpTrans hp (muXZ omZX zR zL) jrRhs)
                            jToImp = juYZ oImp yToImp zToImp
                         in eImp omLhs (hpTrans hp mrLhs jToImp) mlLhs
        )
        ( juRhs
            omLhs
            (muLhs omXY mlXY (hpTrans hp mrXY jlYZ))
            (muLhs omXZ mlXZ (hpTrans hp mrXZ jrYZ))
        )

-- ---------------------------------------------------------------------------
-- 2. Domain-witnessed Set as a relational finite-limit category
-- ---------------------------------------------------------------------------

-- | Unit carrier for the terminal Set object.
data TriUnit = MkTriUnit

-- | Canonical domain witness for 'TriUnit'.
data UnitOk (u :: TriUnit) where
    MkUnitOk :: UnitOk MkTriUnit

-- | Pair carrier for binary products and pullbacks in @Set@.
data TriPair (a :: Type) (b :: Type) where
    MkTriPair :: forall (a :: Type) (b :: Type). a -> b -> TriPair a b

-- | Product domain witness revealing both erased components of a 'TriPair'.
data PairOk (a :: Type) (b :: Type) (okA :: a -> Type) (okB :: b -> Type) (p :: TriPair a b) where
    MkPairOk ::
        forall {a :: Type} {b :: Type} {okA :: a -> Type} {okB :: b -> Type} {u :: a} {v :: b}.
        okA u ->
        okB v ->
        PairOk a b okA okB (MkTriPair u v)

-- | Universal domain witness for any carrier type (including higher-order types).
data AllOk (x :: Type) (v :: x) where
    MkAllOk :: forall {x :: Type} {v :: x}. AllOk x v

-- | Explicitly indexed constructor for 'AllOk'.
allOk :: forall {x :: Type} (v :: x). AllOk x v
allOk = MkAllOk

-- | Existential output witness for a domain-witnessed functional relation.
type SomeRelOut ::
    forall (i :: Type) (j :: Type) ->
    (j -> Type) ->
    (i -> j -> Type) ->
    i ->
    Type
data SomeRelOut i j okJ rel x where
    MkSomeRelOut ::
        forall {i :: Type} {j :: Type} {okJ :: j -> Type} {rel :: i -> j -> Type} {x :: i} {y :: j}.
        okJ y ->
        rel x y ->
        SomeRelOut i j okJ rel x

-- | A total functional relation between domain-witnessed @Set@ objects.
type SetFun ::
    forall (i :: Type) (j :: Type) ->
    (i -> Type) ->
    (j -> Type) ->
    (i -> j -> Type) ->
    Type
data SetFun i j okI okJ rel where
    MkSetFun ::
        forall (i :: Type) (j :: Type) (okI :: i -> Type) (okJ :: j -> Type) (rel :: i -> j -> Type).
        { sfTotal :: forall {x :: i}. okI x -> SomeRelOut i j okJ rel x
        , sfFun :: forall {x :: i} {y1 :: j} {y2 :: j}. okI x -> rel x y1 -> rel x y2 -> y1 :~: y2
        , sfCodOk :: forall {x :: i} {y :: j}. okI x -> rel x y -> okJ y
        } ->
        SetFun i j okI okJ rel

-- | Identity relation on @i@.
data IdRel (i :: Type) (x :: i) (y :: i) where
    MkIdRel :: forall {i :: Type} {x :: i}. IdRel i x x

-- | Identity 'SetFun'.
idSetFun :: forall (i :: Type) (okI :: i -> Type). SetFun i i okI okI (IdRel i)
idSetFun =
    MkSetFun
        { sfTotal = \ox -> MkSomeRelOut ox MkIdRel
        , sfFun = \_ MkIdRel MkIdRel -> Refl
        , sfCodOk = \ox MkIdRel -> ox
        }

-- | Relational composition @g . f@ in @Set@.
data TriCompRel (i :: Type) (j :: Type) (k :: Type) (g :: j -> k -> Type) (f :: i -> j -> Type) (x :: i) (z :: k) where
    MkTriCompRel ::
        forall {i :: Type} {j :: Type} {k :: Type} {g :: j -> k -> Type} {f :: i -> j -> Type} {x :: i} {y :: j} {z :: k}.
        f x y ->
        g y z ->
        TriCompRel i j k g f x z

-- | Composition of 'SetFun' morphisms.
compSetFun ::
    forall (i :: Type) (j :: Type) (k :: Type) (okI :: i -> Type) (okJ :: j -> Type) (okK :: k -> Type) (g :: j -> k -> Type) (f :: i -> j -> Type).
    SetFun j k okJ okK g ->
    SetFun i j okI okJ f ->
    SetFun i k okI okK (TriCompRel i j k g f)
compSetFun fg ff =
    MkSetFun
        { sfTotal = \ox -> case sfTotal ff ox of
            MkSomeRelOut oy fxy -> case sfTotal fg oy of
                MkSomeRelOut oz gyz -> MkSomeRelOut oz (MkTriCompRel fxy gyz)
        , sfFun = \ox (MkTriCompRel fxy1 gyz1) (MkTriCompRel fxy2 gyz2) ->
            case sfFun ff ox fxy1 fxy2 of
                Refl -> sfFun fg (sfCodOk ff ox fxy1) gyz1 gyz2
        , sfCodOk = \ox (MkTriCompRel fxy gyz) -> sfCodOk fg (sfCodOk ff ox fxy) gyz
        }

-- | Terminal map relation @! : i -> 1@.
data BangRel (i :: Type) (x :: i) (u :: TriUnit) where
    MkBangRel :: forall {i :: Type} {x :: i}. BangRel i x MkTriUnit

-- | Terminal 'SetFun'.
bangSetFun :: forall (i :: Type) (okI :: i -> Type). SetFun i TriUnit okI UnitOk (BangRel i)
bangSetFun =
    MkSetFun
        { sfTotal = \_ -> MkSomeRelOut MkUnitOk MkBangRel
        , sfFun = \_ MkBangRel MkBangRel -> Refl
        , sfCodOk = \_ MkBangRel -> MkUnitOk
        }

-- | First projection relation @pi_1 : a x b -> a@.
data FstRel (a :: Type) (b :: Type) (p :: TriPair a b) (u :: a) where
    MkFstRel :: forall {a :: Type} {b :: Type} {u :: a} {v :: b}. FstRel a b (MkTriPair u v) u

-- | First projection 'SetFun'.
fstSetFun ::
    forall (a :: Type) (b :: Type) (okA :: a -> Type) (okB :: b -> Type).
    SetFun (TriPair a b) a (PairOk a b okA okB) okA (FstRel a b)
fstSetFun =
    MkSetFun
        { sfTotal = \(MkPairOk oa _) -> MkSomeRelOut oa MkFstRel
        , sfFun = \_ MkFstRel MkFstRel -> Refl
        , sfCodOk = \(MkPairOk oa _) MkFstRel -> oa
        }

-- | Second projection relation @pi_2 : a x b -> b@.
data SndRel (a :: Type) (b :: Type) (p :: TriPair a b) (v :: b) where
    MkSndRel :: forall {a :: Type} {b :: Type} {u :: a} {v :: b}. SndRel a b (MkTriPair u v) v

-- | Second projection 'SetFun'.
sndSetFun ::
    forall (a :: Type) (b :: Type) (okA :: a -> Type) (okB :: b -> Type).
    SetFun (TriPair a b) b (PairOk a b okA okB) okB (SndRel a b)
sndSetFun =
    MkSetFun
        { sfTotal = \(MkPairOk _ ob) -> MkSomeRelOut ob MkSndRel
        , sfFun = \_ MkSndRel MkSndRel -> Refl
        , sfCodOk = \(MkPairOk _ ob) MkSndRel -> ob
        }

-- | Pairing relation @<f, g> : z -> a x b@.
data PairRel (z :: Type) (a :: Type) (b :: Type) (f :: z -> a -> Type) (g :: z -> b -> Type) (w :: z) (p :: TriPair a b) where
    MkPairRel ::
        forall {z :: Type} {a :: Type} {b :: Type} {f :: z -> a -> Type} {g :: z -> b -> Type} {w :: z} {u :: a} {v :: b}.
        f w u ->
        g w v ->
        PairRel z a b f g w (MkTriPair u v)

-- | Pairing of two 'SetFun' morphisms.
pairSetFun ::
    forall (z :: Type) (a :: Type) (b :: Type) (okZ :: z -> Type) (okA :: a -> Type) (okB :: b -> Type) (f :: z -> a -> Type) (g :: z -> b -> Type).
    SetFun z a okZ okA f ->
    SetFun z b okZ okB g ->
    SetFun z (TriPair a b) okZ (PairOk a b okA okB) (PairRel z a b f g)
pairSetFun ff fg =
    MkSetFun
        { sfTotal = \oz -> case (sfTotal ff oz, sfTotal fg oz) of
            (MkSomeRelOut oa fzu, MkSomeRelOut ob gzv) ->
                MkSomeRelOut (MkPairOk oa ob) (MkPairRel fzu gzv)
        , sfFun = \oz (MkPairRel f1 g1) (MkPairRel f2 g2) ->
            case (sfFun ff oz f1 f2, sfFun fg oz g1 g2) of
                (Refl, Refl) -> Refl
        , sfCodOk = \oz (MkPairRel fzu gzv) -> MkPairOk (sfCodOk ff oz fzu) (sfCodOk fg oz gzv)
        }

-- | Diagonal relation @Delta : a -> a x a@.
data DiagRel (a :: Type) (u :: a) (p :: TriPair a a) where
    MkDiagRel :: forall {a :: Type} {u :: a}. DiagRel a u (MkTriPair u u)

-- | Diagonal 'SetFun'.
diagSetFun ::
    forall (a :: Type) (okA :: a -> Type).
    SetFun a (TriPair a a) okA (PairOk a a okA okA) (DiagRel a)
diagSetFun =
    MkSetFun
        { sfTotal = \oa -> MkSomeRelOut (MkPairOk oa oa) MkDiagRel
        , sfFun = \_ MkDiagRel MkDiagRel -> Refl
        , sfCodOk = \oa MkDiagRel -> MkPairOk oa oa
        }

-- | Swap relation @swap : a x b -> b x a@.
data SwapRel (a :: Type) (b :: Type) (p :: TriPair a b) (q :: TriPair b a) where
    MkSwapRel :: forall {a :: Type} {b :: Type} {u :: a} {v :: b}. SwapRel a b (MkTriPair u v) (MkTriPair v u)

-- | Swap 'SetFun'.
swapSetFun ::
    forall (a :: Type) (b :: Type) (okA :: a -> Type) (okB :: b -> Type).
    SetFun (TriPair a b) (TriPair b a) (PairOk a b okA okB) (PairOk b a okB okA) (SwapRel a b)
swapSetFun =
    MkSetFun
        { sfTotal = \(MkPairOk oa ob) -> MkSomeRelOut (MkPairOk ob oa) MkSwapRel
        , sfFun = \_ MkSwapRel MkSwapRel -> Refl
        , sfCodOk = \(MkPairOk oa ob) MkSwapRel -> MkPairOk ob oa
        }

-- | A tripos predicate over index type @i@ valued in truth-value carrier @prop@.
type TPred :: Type -> Type -> Type
type TPred prop i = i %Matchable -> prop

-- | Classifying relation @chi_phi : i -> prop@ of a predicate @phi :: TPred prop i@.
data ChiRel (prop :: Type) (i :: Type) (phi :: TPred prop i) (x :: i) (v :: prop) where
    MkChiRel :: forall {prop :: Type} {i :: Type} {phi :: TPred prop i} {x :: i}. ChiRel prop i phi x (phi x)

-- | Classifying 'SetFun' for any predicate @phi :: TPred prop i@.
chiSetFun ::
    forall (prop :: Type) (i :: Type) (okI :: i -> Type) (phi :: TPred prop i).
    SetFun i prop okI (AllOk prop) (ChiRel prop i phi)
chiSetFun =
    MkSetFun
        { sfTotal = \_ -> MkSomeRelOut MkAllOk MkChiRel
        , sfFun = \_ MkChiRel MkChiRel -> Refl
        , sfCodOk = \_ MkChiRel -> MkAllOk
        }

-- | Evaluation relation @eval : x * TPred prop x -> prop@ for power objects.
data EvalPredRel (prop :: Type) (x :: Type) (p :: TriPair x (TPred prop x)) (v :: prop) where
    MkEvalPredRel ::
        forall {prop :: Type} {x :: Type} {u :: x} {phi :: TPred prop x}.
        EvalPredRel prop x (MkTriPair u phi) (phi u)

-- | Evaluation 'SetFun' for power objects.
evalPredSetFun ::
    forall (prop :: Type) (x :: Type) (okX :: x -> Type).
    SetFun (TriPair x (TPred prop x)) prop (PairOk x (TPred prop x) okX (AllOk (TPred prop x))) (AllOk prop) (EvalPredRel prop x)
evalPredSetFun =
    MkSetFun
        { sfTotal = \(MkPairOk _ MkAllOk) -> MkSomeRelOut MkAllOk MkEvalPredRel
        , sfFun = \_ MkEvalPredRel MkEvalPredRel -> Refl
        , sfCodOk = \_ MkEvalPredRel -> MkAllOk
        }

-- | Witness of a pullback element mapping to @u :: a@ and @v :: b@.
type SomePbWitness ::
    forall (p :: Type) (a :: Type) (b :: Type) ->
    (p -> Type) ->
    (p -> a -> Type) ->
    (p -> b -> Type) ->
    a ->
    b ->
    Type
data SomePbWitness p a b okP p1 p2 u v where
    MkSomePbWitness ::
        forall {p :: Type} {a :: Type} {b :: Type} {okP :: p -> Type} {p1 :: p -> a -> Type} {p2 :: p -> b -> Type} {u :: a} {v :: b} {x :: p}.
        okP x ->
        p1 x u ->
        p2 x v ->
        SomePbWitness p a b okP p1 p2 u v

{- | Pullback square in @Set@:
@f . p1 = g . p2@ with fiberwise completeness ('spFill').
-}
type SetPullback ::
    forall (a :: Type) (b :: Type) (c :: Type) (p :: Type) ->
    (a -> Type) ->
    (b -> Type) ->
    (c -> Type) ->
    (p -> Type) ->
    (a -> c -> Type) ->
    (b -> c -> Type) ->
    (p -> a -> Type) ->
    (p -> b -> Type) ->
    Type
data SetPullback a b c p okA okB okC okP f g p1 p2 where
    MkSetPullback ::
        forall
            (a :: Type)
            (b :: Type)
            (c :: Type)
            (p :: Type)
            (okA :: a -> Type)
            (okB :: b -> Type)
            (okC :: c -> Type)
            (okP :: p -> Type)
            (f :: a -> c -> Type)
            (g :: b -> c -> Type)
            (p1 :: p -> a -> Type)
            (p2 :: p -> b -> Type).
        { spF :: SetFun a c okA okC f
        , spG :: SetFun b c okB okC g
        , spP1 :: SetFun p a okP okA p1
        , spP2 :: SetFun p b okP okB p2
        , spComm ::
            forall {x :: p} {u :: a} {v :: b} {w1 :: c} {w2 :: c}.
            okP x ->
            p1 x u ->
            p2 x v ->
            f u w1 ->
            g v w2 ->
            w1 :~: w2
        , spFill ::
            forall {u :: a} {v :: b} {w :: c}.
            okA u ->
            okB v ->
            f u w ->
            g v w ->
            SomePbWitness p a b okP p1 p2 u v
        } ->
        SetPullback a b c p okA okB okC okP f g p1 p2

-- | Canonical pullback domain witness on @TriPair a b@.
data PbOk (a :: Type) (b :: Type) (c :: Type) (okA :: a -> Type) (okB :: b -> Type) (f :: a -> c -> Type) (g :: b -> c -> Type) (p :: TriPair a b) where
    MkPbOk ::
        forall {a :: Type} {b :: Type} {c :: Type} {okA :: a -> Type} {okB :: b -> Type} {f :: a -> c -> Type} {g :: b -> c -> Type} {u :: a} {v :: b} {w :: c}.
        okA u ->
        okB v ->
        f u w ->
        g v w ->
        PbOk a b c okA okB f g (MkTriPair u v)

-- | Construct the canonical pullback square of any two 'SetFun' morphisms.
canonicalSetPullback ::
    forall (a :: Type) (b :: Type) (c :: Type) (okA :: a -> Type) (okB :: b -> Type) (okC :: c -> Type) (f :: a -> c -> Type) (g :: b -> c -> Type).
    SetFun a c okA okC f ->
    SetFun b c okB okC g ->
    SetPullback a b c (TriPair a b) okA okB okC (PbOk a b c okA okB f g) f g (FstRel a b) (SndRel a b)
canonicalSetPullback ff fg =
    MkSetPullback
        { spF = ff
        , spG = fg
        , spP1 =
            MkSetFun
                { sfTotal = \(MkPbOk oa _ _ _) -> MkSomeRelOut oa MkFstRel
                , sfFun = \_ MkFstRel MkFstRel -> Refl
                , sfCodOk = \(MkPbOk oa _ _ _) MkFstRel -> oa
                }
        , spP2 =
            MkSetFun
                { sfTotal = \(MkPbOk _ ob _ _) -> MkSomeRelOut ob MkSndRel
                , sfFun = \_ MkSndRel MkSndRel -> Refl
                , sfCodOk = \(MkPbOk _ ob _ _) MkSndRel -> ob
                }
        , spComm = \(MkPbOk oa ob fuw gvw) MkFstRel MkSndRel fuw1 gvw2 ->
            case (sfFun ff oa fuw1 fuw, sfFun fg ob gvw2 gvw) of
                (Refl, Refl) -> Refl
        , spFill = \oa ob fuw gvw -> MkSomePbWitness (MkPbOk oa ob fuw gvw) MkFstRel MkSndRel
        }

-- ---------------------------------------------------------------------------
-- 3. General categorical first-order hyperdoctrines
-- ---------------------------------------------------------------------------

-- | Existential image predicate with domain witness under a relation @rel :: p1 -> p2 -> Type@.
type SomeCatPred :: forall {p1 :: Type} {p2 :: Type}. (p2 -> Type) -> (p1 -> p2 -> Type) -> p1 -> Type
data SomeCatPred ok2 rel x where
    MkSomeCatPred ::
        forall {p1 :: Type} {p2 :: Type} {ok2 :: p2 -> Type} {rel :: p1 -> p2 -> Type} {x :: p1} (y :: p2).
        ok2 y ->
        rel x y ->
        SomeCatPred ok2 rel x

{- | A general first-order hyperdoctrine over any relation-specified category
@(obj, okObj, hom, okHom, compR, idR, pbR)@.

See Note [Relation-indexed hyperdoctrines and triposes].
-}
type Hyperdoctrine ::
    forall {obj :: Type}.
    (obj -> Type) ->
    forall (hom :: obj -> obj -> Type) ->
    (forall {a :: obj} {b :: obj}. hom a b -> Type) ->
    (forall {a :: obj} {b :: obj} {c :: obj}. hom b c -> hom a b -> hom a c -> Type) ->
    (forall {a :: obj}. hom a a -> Type) ->
    (forall {a :: obj} {b :: obj} {c :: obj} {p :: obj}. hom a c -> hom b c -> hom p a -> hom p b -> Type) ->
    forall (pred :: obj -> Type) ->
    (forall (x :: obj) -> pred x -> Type) ->
    (forall (x :: obj) -> pred x -> pred x -> Type) ->
    (forall (x :: obj) -> pred x -> pred x -> pred x -> Type) ->
    (forall (x :: obj) -> pred x -> pred x -> pred x -> Type) ->
    (forall {x :: obj} {y :: obj}. hom x y -> pred y -> pred x -> Type) ->
    (forall {x :: obj} {y :: obj}. hom x y -> pred x -> pred y -> Type) ->
    (forall {x :: obj} {y :: obj}. hom x y -> pred x -> pred y -> Type) ->
    Type
data Hyperdoctrine okObj hom okHom compR idR pbR pred okPred ent meetR impR reidxR exR allR where
    MkHyperdoctrine ::
        forall
            {obj :: Type}
            (okObj :: obj -> Type)
            (hom :: obj -> obj -> Type)
            (okHom :: forall {a :: obj} {b :: obj}. hom a b -> Type)
            (compR :: forall {a :: obj} {b :: obj} {c :: obj}. hom b c -> hom a b -> hom a c -> Type)
            (idR :: forall {a :: obj}. hom a a -> Type)
            (pbR :: forall {a :: obj} {b :: obj} {c :: obj} {p :: obj}. hom a c -> hom b c -> hom p a -> hom p b -> Type)
            (pred :: obj -> Type)
            (okPred :: forall (x :: obj) -> pred x -> Type)
            (ent :: forall (x :: obj) -> pred x -> pred x -> Type)
            (meetR :: forall (x :: obj) -> pred x -> pred x -> pred x -> Type)
            (impR :: forall (x :: obj) -> pred x -> pred x -> pred x -> Type)
            (reidxR :: forall {x :: obj} {y :: obj}. hom x y -> pred y -> pred x -> Type)
            (exR :: forall {x :: obj} {y :: obj}. hom x y -> pred x -> pred y -> Type)
            (allR :: forall {x :: obj} {y :: obj}. hom x y -> pred x -> pred y -> Type).
        { hdFiber :: forall {x :: obj}. okObj x -> HeytingPreorder (pred x) (okPred x) (ent x) (meetR x) (impR x)
        , hdReidxTot ::
            forall {x :: obj} {y :: obj} {f :: hom x y} {phi :: pred y}.
            okObj x ->
            okObj y ->
            okHom f ->
            okPred y phi ->
            SomeCatPred (okPred x) (reidxR f) phi
        , hdReidxMono ::
            forall {x :: obj} {y :: obj} {f :: hom x y} {phi1 :: pred y} {phi2 :: pred y} {psi1 :: pred x} {psi2 :: pred x}.
            okObj x ->
            okObj y ->
            okHom f ->
            okPred y phi1 ->
            okPred y phi2 ->
            reidxR f phi1 psi1 ->
            reidxR f phi2 psi2 ->
            ent y phi1 phi2 ->
            ent x psi1 psi2
        , hdReidxId ::
            forall {x :: obj} {idX :: hom x x} {phi :: pred x} {psi :: pred x}.
            okObj x ->
            okHom idX ->
            okPred x phi ->
            idR idX ->
            reidxR idX phi psi ->
            PreEquiv (ent x) psi phi
        , hdReidxComp ::
            forall {x :: obj} {y :: obj} {z :: obj} {f :: hom x y} {g :: hom y z} {gf :: hom x z} {phi :: pred z} {phiY :: pred y} {psi1 :: pred x} {psi2 :: pred x}.
            okObj x ->
            okObj y ->
            okObj z ->
            okHom f ->
            okHom g ->
            okHom gf ->
            okPred z phi ->
            compR g f gf ->
            reidxR g phi phiY ->
            reidxR f phiY psi1 ->
            reidxR gf phi psi2 ->
            PreEquiv (ent x) psi2 psi1
        , hdReidxPreservesImp ::
            forall {x :: obj} {y :: obj} {f :: hom x y} {p :: pred y} {q :: pred y} {h :: pred y} {fp :: pred x} {fq :: pred x} {fh :: pred x}.
            okObj x ->
            okObj y ->
            okHom f ->
            okPred y p ->
            okPred y q ->
            okPred y h ->
            IsImp (okPred y) (ent y) (meetR y) p q h ->
            reidxR f p fp ->
            reidxR f q fq ->
            reidxR f h fh ->
            IsImp (okPred x) (ent x) (meetR x) fp fq fh
        , hdExistsTot ::
            forall {x :: obj} {y :: obj} {f :: hom x y} {phi :: pred x}.
            okObj x ->
            okObj y ->
            okHom f ->
            okPred x phi ->
            SomeCatPred (okPred y) (exR f) phi
        , hdExistsAdjFwd ::
            forall {x :: obj} {y :: obj} {f :: hom x y} {phi :: pred x} {exPhi :: pred y} {psi :: pred y} {fPsi :: pred x}.
            okObj x ->
            okObj y ->
            okHom f ->
            okPred x phi ->
            okPred y psi ->
            exR f phi exPhi ->
            reidxR f psi fPsi ->
            ent y exPhi psi ->
            ent x phi fPsi
        , hdExistsAdjBwd ::
            forall {x :: obj} {y :: obj} {f :: hom x y} {phi :: pred x} {exPhi :: pred y} {psi :: pred y} {fPsi :: pred x}.
            okObj x ->
            okObj y ->
            okHom f ->
            okPred x phi ->
            okPred y psi ->
            exR f phi exPhi ->
            reidxR f psi fPsi ->
            ent x phi fPsi ->
            ent y exPhi psi
        , hdForallTot ::
            forall {x :: obj} {y :: obj} {f :: hom x y} {phi :: pred x}.
            okObj x ->
            okObj y ->
            okHom f ->
            okPred x phi ->
            SomeCatPred (okPred y) (allR f) phi
        , hdForallAdjFwd ::
            forall {x :: obj} {y :: obj} {f :: hom x y} {phi :: pred x} {allPhi :: pred y} {psi :: pred y} {fPsi :: pred x}.
            okObj x ->
            okObj y ->
            okHom f ->
            okPred x phi ->
            okPred y psi ->
            allR f phi allPhi ->
            reidxR f psi fPsi ->
            ent y psi allPhi ->
            ent x fPsi phi
        , hdForallAdjBwd ::
            forall {x :: obj} {y :: obj} {f :: hom x y} {phi :: pred x} {allPhi :: pred y} {psi :: pred y} {fPsi :: pred x}.
            okObj x ->
            okObj y ->
            okHom f ->
            okPred x phi ->
            okPred y psi ->
            allR f phi allPhi ->
            reidxR f psi fPsi ->
            ent x fPsi phi ->
            ent y psi allPhi
        , hdBeckChevalleyExists ::
            forall {a :: obj} {b :: obj} {c :: obj} {p :: obj} {f :: hom a c} {g :: hom b c} {p1 :: hom p a} {p2 :: hom p b} {phi :: pred a} {p1Phi :: pred p} {exLhs :: pred b} {exF :: pred c} {gExF :: pred b}.
            okObj a ->
            okObj b ->
            okObj c ->
            okObj p ->
            okHom f ->
            okHom g ->
            okHom p1 ->
            okHom p2 ->
            okPred a phi ->
            pbR f g p1 p2 ->
            reidxR p1 phi p1Phi ->
            exR p2 p1Phi exLhs ->
            exR f phi exF ->
            reidxR g exF gExF ->
            PreEquiv (ent b) exLhs gExF
        , hdBeckChevalleyForall ::
            forall {a :: obj} {b :: obj} {c :: obj} {p :: obj} {f :: hom a c} {g :: hom b c} {p1 :: hom p a} {p2 :: hom p b} {phi :: pred a} {p1Phi :: pred p} {allRhs :: pred b} {allF :: pred c} {gAllF :: pred b}.
            okObj a ->
            okObj b ->
            okObj c ->
            okObj p ->
            okHom f ->
            okHom g ->
            okHom p1 ->
            okHom p2 ->
            okPred a phi ->
            pbR f g p1 p2 ->
            reidxR p1 phi p1Phi ->
            allR p2 p1Phi allRhs ->
            allR f phi allF ->
            reidxR g allF gAllF ->
            PreEquiv (ent b) gAllF allRhs
        } ->
        Hyperdoctrine okObj hom okHom compR idR pbR pred okPred ent meetR impR reidxR exR allR

-- | Reindexing in a 'Hyperdoctrine' is unique up to bi-entailment.
hdReidxUnique ::
    forall
        {obj :: Type}
        {okObj :: obj -> Type}
        {hom :: obj -> obj -> Type}
        {okHom :: forall {a :: obj} {b :: obj}. hom a b -> Type}
        {compR :: forall {a :: obj} {b :: obj} {c :: obj}. hom b c -> hom a b -> hom a c -> Type}
        {idR :: forall {a :: obj}. hom a a -> Type}
        {pbR :: forall {a :: obj} {b :: obj} {c :: obj} {p :: obj}. hom a c -> hom b c -> hom p a -> hom p b -> Type}
        {pred :: obj -> Type}
        {okPred :: forall (x :: obj) -> pred x -> Type}
        {ent :: forall (x :: obj) -> pred x -> pred x -> Type}
        {meetR :: forall (x :: obj) -> pred x -> pred x -> pred x -> Type}
        {impR :: forall (x :: obj) -> pred x -> pred x -> pred x -> Type}
        {reidxR :: forall {x :: obj} {y :: obj}. hom x y -> pred y -> pred x -> Type}
        {exR :: forall {x :: obj} {y :: obj}. hom x y -> pred x -> pred y -> Type}
        {allR :: forall {x :: obj} {y :: obj}. hom x y -> pred x -> pred y -> Type}
        {x :: obj}
        {y :: obj}
        {f :: hom x y}
        {phi :: pred y}
        {psi1 :: pred x}
        {psi2 :: pred x}.
    Hyperdoctrine okObj hom okHom compR idR pbR pred okPred ent meetR impR reidxR exR allR ->
    okObj x ->
    okObj y ->
    okHom f ->
    okPred y phi ->
    reidxR f phi psi1 ->
    reidxR f phi psi2 ->
    PreEquiv (ent x) psi1 psi2
hdReidxUnique hd ox oy of' oPhi r1 r2 =
    let hpY = hdFiber hd oy
     in MkPreEquiv
            (hdReidxMono hd ox oy of' oPhi oPhi r1 r2 (hpRefl hpY oPhi))
            (hdReidxMono hd ox oy of' oPhi oPhi r2 r1 (hpRefl hpY oPhi))

-- | Existential quantification in a 'Hyperdoctrine' is unique up to bi-entailment.
hdExistsUnique ::
    forall
        {obj :: Type}
        {okObj :: obj -> Type}
        {hom :: obj -> obj -> Type}
        {okHom :: forall {a :: obj} {b :: obj}. hom a b -> Type}
        {compR :: forall {a :: obj} {b :: obj} {c :: obj}. hom b c -> hom a b -> hom a c -> Type}
        {idR :: forall {a :: obj}. hom a a -> Type}
        {pbR :: forall {a :: obj} {b :: obj} {c :: obj} {p :: obj}. hom a c -> hom b c -> hom p a -> hom p b -> Type}
        {pred :: obj -> Type}
        {okPred :: forall (x :: obj) -> pred x -> Type}
        {ent :: forall (x :: obj) -> pred x -> pred x -> Type}
        {meetR :: forall (x :: obj) -> pred x -> pred x -> pred x -> Type}
        {impR :: forall (x :: obj) -> pred x -> pred x -> pred x -> Type}
        {reidxR :: forall {x :: obj} {y :: obj}. hom x y -> pred y -> pred x -> Type}
        {exR :: forall {x :: obj} {y :: obj}. hom x y -> pred x -> pred y -> Type}
        {allR :: forall {x :: obj} {y :: obj}. hom x y -> pred x -> pred y -> Type}
        {x :: obj}
        {y :: obj}
        {f :: hom x y}
        {phi :: pred x}
        {e1 :: pred y}
        {e2 :: pred y}.
    Hyperdoctrine okObj hom okHom compR idR pbR pred okPred ent meetR impR reidxR exR allR ->
    okObj x ->
    okObj y ->
    okHom f ->
    okPred x phi ->
    okPred y e1 ->
    okPred y e2 ->
    exR f phi e1 ->
    exR f phi e2 ->
    PreEquiv (ent y) e1 e2
hdExistsUnique hd ox oy of' oPhi oe1 oe2 e1 e2 =
    let hpY = hdFiber hd oy
     in case (hdReidxTot hd ox oy of' oe1, hdReidxTot hd ox oy of' oe2) of
            (MkSomeCatPred _ r1, MkSomeCatPred _ r2) ->
                MkPreEquiv
                    (hdExistsAdjBwd hd ox oy of' oPhi oe2 e1 r2 (hdExistsAdjFwd hd ox oy of' oPhi oe2 e2 r2 (hpRefl hpY oe2)))
                    (hdExistsAdjBwd hd ox oy of' oPhi oe1 e2 r1 (hdExistsAdjFwd hd ox oy of' oPhi oe1 e1 r1 (hpRefl hpY oe1)))

-- | Universal quantification in a 'Hyperdoctrine' is unique up to bi-entailment.
hdForallUnique ::
    forall
        {obj :: Type}
        {okObj :: obj -> Type}
        {hom :: obj -> obj -> Type}
        {okHom :: forall {a :: obj} {b :: obj}. hom a b -> Type}
        {compR :: forall {a :: obj} {b :: obj} {c :: obj}. hom b c -> hom a b -> hom a c -> Type}
        {idR :: forall {a :: obj}. hom a a -> Type}
        {pbR :: forall {a :: obj} {b :: obj} {c :: obj} {p :: obj}. hom a c -> hom b c -> hom p a -> hom p b -> Type}
        {pred :: obj -> Type}
        {okPred :: forall (x :: obj) -> pred x -> Type}
        {ent :: forall (x :: obj) -> pred x -> pred x -> Type}
        {meetR :: forall (x :: obj) -> pred x -> pred x -> pred x -> Type}
        {impR :: forall (x :: obj) -> pred x -> pred x -> pred x -> Type}
        {reidxR :: forall {x :: obj} {y :: obj}. hom x y -> pred y -> pred x -> Type}
        {exR :: forall {x :: obj} {y :: obj}. hom x y -> pred x -> pred y -> Type}
        {allR :: forall {x :: obj} {y :: obj}. hom x y -> pred x -> pred y -> Type}
        {x :: obj}
        {y :: obj}
        {f :: hom x y}
        {phi :: pred x}
        {a1 :: pred y}
        {a2 :: pred y}.
    Hyperdoctrine okObj hom okHom compR idR pbR pred okPred ent meetR impR reidxR exR allR ->
    okObj x ->
    okObj y ->
    okHom f ->
    okPred x phi ->
    okPred y a1 ->
    okPred y a2 ->
    allR f phi a1 ->
    allR f phi a2 ->
    PreEquiv (ent y) a1 a2
hdForallUnique hd ox oy of' oPhi oa1 oa2 a1 a2 =
    let hpY = hdFiber hd oy
     in case (hdReidxTot hd ox oy of' oa1, hdReidxTot hd ox oy of' oa2) of
            (MkSomeCatPred _ r1, MkSomeCatPred _ r2) ->
                MkPreEquiv
                    (hdForallAdjBwd hd ox oy of' oPhi oa1 a2 r1 (hdForallAdjFwd hd ox oy of' oPhi oa1 a1 r1 (hpRefl hpY oa1)))
                    (hdForallAdjBwd hd ox oy of' oPhi oa2 a1 r2 (hdForallAdjFwd hd ox oy of' oPhi oa2 a2 r2 (hpRefl hpY oa2)))

-- | Reindexing in a 'Hyperdoctrine' preserves top elements.
hdReidxPreservesTop ::
    forall
        {obj :: Type}
        {okObj :: obj -> Type}
        {hom :: obj -> obj -> Type}
        {okHom :: forall {a :: obj} {b :: obj}. hom a b -> Type}
        {compR :: forall {a :: obj} {b :: obj} {c :: obj}. hom b c -> hom a b -> hom a c -> Type}
        {idR :: forall {a :: obj}. hom a a -> Type}
        {pbR :: forall {a :: obj} {b :: obj} {c :: obj} {p :: obj}. hom a c -> hom b c -> hom p a -> hom p b -> Type}
        {pred :: obj -> Type}
        {okPred :: forall (x :: obj) -> pred x -> Type}
        {ent :: forall (x :: obj) -> pred x -> pred x -> Type}
        {meetR :: forall (x :: obj) -> pred x -> pred x -> pred x -> Type}
        {impR :: forall (x :: obj) -> pred x -> pred x -> pred x -> Type}
        {reidxR :: forall {x :: obj} {y :: obj}. hom x y -> pred y -> pred x -> Type}
        {exR :: forall {x :: obj} {y :: obj}. hom x y -> pred x -> pred y -> Type}
        {allR :: forall {x :: obj} {y :: obj}. hom x y -> pred x -> pred y -> Type}
        {x :: obj}
        {y :: obj}
        {f :: hom x y}
        {t :: pred y}
        {ft :: pred x}.
    Hyperdoctrine okObj hom okHom compR idR pbR pred okPred ent meetR impR reidxR exR allR ->
    okObj x ->
    okObj y ->
    okHom f ->
    okPred y t ->
    IsTop (okPred y) (ent y) t ->
    reidxR f t ft ->
    IsTop (okPred x) (ent x) ft
hdReidxPreservesTop hd ox oy of' ot (MkIsTop uT) rT =
    MkIsTop
        ( \oz -> case hdExistsTot hd ox oy of' oz of
            MkSomeCatPred oExZ eZ -> hdExistsAdjFwd hd ox oy of' oz ot eZ rT (uT oExZ)
        )

-- | Reindexing in a 'Hyperdoctrine' preserves bottom elements.
hdReidxPreservesBot ::
    forall
        {obj :: Type}
        {okObj :: obj -> Type}
        {hom :: obj -> obj -> Type}
        {okHom :: forall {a :: obj} {b :: obj}. hom a b -> Type}
        {compR :: forall {a :: obj} {b :: obj} {c :: obj}. hom b c -> hom a b -> hom a c -> Type}
        {idR :: forall {a :: obj}. hom a a -> Type}
        {pbR :: forall {a :: obj} {b :: obj} {c :: obj} {p :: obj}. hom a c -> hom b c -> hom p a -> hom p b -> Type}
        {pred :: obj -> Type}
        {okPred :: forall (x :: obj) -> pred x -> Type}
        {ent :: forall (x :: obj) -> pred x -> pred x -> Type}
        {meetR :: forall (x :: obj) -> pred x -> pred x -> pred x -> Type}
        {impR :: forall (x :: obj) -> pred x -> pred x -> pred x -> Type}
        {reidxR :: forall {x :: obj} {y :: obj}. hom x y -> pred y -> pred x -> Type}
        {exR :: forall {x :: obj} {y :: obj}. hom x y -> pred x -> pred y -> Type}
        {allR :: forall {x :: obj} {y :: obj}. hom x y -> pred x -> pred y -> Type}
        {x :: obj}
        {y :: obj}
        {f :: hom x y}
        {b :: pred y}
        {fb :: pred x}.
    Hyperdoctrine okObj hom okHom compR idR pbR pred okPred ent meetR impR reidxR exR allR ->
    okObj x ->
    okObj y ->
    okHom f ->
    okPred y b ->
    IsBot (okPred y) (ent y) b ->
    reidxR f b fb ->
    IsBot (okPred x) (ent x) fb
hdReidxPreservesBot hd ox oy of' ob (MkIsBot uB) rB =
    MkIsBot
        ( \oz -> case hdForallTot hd ox oy of' oz of
            MkSomeCatPred oAllZ aZ -> hdForallAdjFwd hd ox oy of' oz ob aZ rB (uB oAllZ)
        )

-- | Reindexing in a 'Hyperdoctrine' preserves binary meets.
hdReidxPreservesMeet ::
    forall
        {obj :: Type}
        {okObj :: obj -> Type}
        {hom :: obj -> obj -> Type}
        {okHom :: forall {a :: obj} {b :: obj}. hom a b -> Type}
        {compR :: forall {a :: obj} {b :: obj} {c :: obj}. hom b c -> hom a b -> hom a c -> Type}
        {idR :: forall {a :: obj}. hom a a -> Type}
        {pbR :: forall {a :: obj} {b :: obj} {c :: obj} {p :: obj}. hom a c -> hom b c -> hom p a -> hom p b -> Type}
        {pred :: obj -> Type}
        {okPred :: forall (x :: obj) -> pred x -> Type}
        {ent :: forall (x :: obj) -> pred x -> pred x -> Type}
        {meetR :: forall (x :: obj) -> pred x -> pred x -> pred x -> Type}
        {impR :: forall (x :: obj) -> pred x -> pred x -> pred x -> Type}
        {reidxR :: forall {x :: obj} {y :: obj}. hom x y -> pred y -> pred x -> Type}
        {exR :: forall {x :: obj} {y :: obj}. hom x y -> pred x -> pred y -> Type}
        {allR :: forall {x :: obj} {y :: obj}. hom x y -> pred x -> pred y -> Type}
        {x :: obj}
        {y :: obj}
        {f :: hom x y}
        {p :: pred y}
        {q :: pred y}
        {m :: pred y}
        {fp :: pred x}
        {fq :: pred x}
        {fm :: pred x}.
    Hyperdoctrine okObj hom okHom compR idR pbR pred okPred ent meetR impR reidxR exR allR ->
    okObj x ->
    okObj y ->
    okHom f ->
    okPred y p ->
    okPred y q ->
    okPred y m ->
    IsMeet (okPred y) (ent y) p q m ->
    reidxR f p fp ->
    reidxR f q fq ->
    reidxR f m fm ->
    IsMeet (okPred x) (ent x) fp fq fm
hdReidxPreservesMeet hd ox oy of' op oq om (MkIsMeet ml mr mu) rP rQ rM =
    MkIsMeet
        (hdReidxMono hd ox oy of' om op rM rP ml)
        (hdReidxMono hd ox oy of' om oq rM rQ mr)
        ( \oz zp zq -> case hdExistsTot hd ox oy of' oz of
            MkSomeCatPred oExZ eZ ->
                hdExistsAdjFwd
                    hd
                    ox
                    oy
                    of'
                    oz
                    om
                    eZ
                    rM
                    (mu oExZ (hdExistsAdjBwd hd ox oy of' oz op eZ rP zp) (hdExistsAdjBwd hd ox oy of' oz oq eZ rQ zq))
        )

-- | Reindexing in a 'Hyperdoctrine' preserves binary joins.
hdReidxPreservesJoin ::
    forall
        {obj :: Type}
        {okObj :: obj -> Type}
        {hom :: obj -> obj -> Type}
        {okHom :: forall {a :: obj} {b :: obj}. hom a b -> Type}
        {compR :: forall {a :: obj} {b :: obj} {c :: obj}. hom b c -> hom a b -> hom a c -> Type}
        {idR :: forall {a :: obj}. hom a a -> Type}
        {pbR :: forall {a :: obj} {b :: obj} {c :: obj} {p :: obj}. hom a c -> hom b c -> hom p a -> hom p b -> Type}
        {pred :: obj -> Type}
        {okPred :: forall (x :: obj) -> pred x -> Type}
        {ent :: forall (x :: obj) -> pred x -> pred x -> Type}
        {meetR :: forall (x :: obj) -> pred x -> pred x -> pred x -> Type}
        {impR :: forall (x :: obj) -> pred x -> pred x -> pred x -> Type}
        {reidxR :: forall {x :: obj} {y :: obj}. hom x y -> pred y -> pred x -> Type}
        {exR :: forall {x :: obj} {y :: obj}. hom x y -> pred x -> pred y -> Type}
        {allR :: forall {x :: obj} {y :: obj}. hom x y -> pred x -> pred y -> Type}
        {x :: obj}
        {y :: obj}
        {f :: hom x y}
        {p :: pred y}
        {q :: pred y}
        {jn :: pred y}
        {fp :: pred x}
        {fq :: pred x}
        {fjn :: pred x}.
    Hyperdoctrine okObj hom okHom compR idR pbR pred okPred ent meetR impR reidxR exR allR ->
    okObj x ->
    okObj y ->
    okHom f ->
    okPred y p ->
    okPred y q ->
    okPred y jn ->
    IsJoin (okPred y) (ent y) p q jn ->
    reidxR f p fp ->
    reidxR f q fq ->
    reidxR f jn fjn ->
    IsJoin (okPred x) (ent x) fp fq fjn
hdReidxPreservesJoin hd ox oy of' op oq oj (MkIsJoin jl jr ju) rP rQ rJ =
    MkIsJoin
        (hdReidxMono hd ox oy of' op oj rP rJ jl)
        (hdReidxMono hd ox oy of' oq oj rQ rJ jr)
        ( \oz pz qz -> case hdForallTot hd ox oy of' oz of
            MkSomeCatPred oAllZ aZ ->
                hdForallAdjFwd
                    hd
                    ox
                    oy
                    of'
                    oz
                    oj
                    aZ
                    rJ
                    (ju oAllZ (hdForallAdjBwd hd ox oy of' oz op aZ rP pz) (hdForallAdjBwd hd ox oy of' oz oq aZ rQ qz))
        )

{- | Frobenius reciprocity holds automatically in any 'Hyperdoctrine':
@exists_f (f* psi /\ phi) <=> psi /\ exists_f phi@.
-}
hdFrobeniusFromImp ::
    forall
        {obj :: Type}
        {okObj :: obj -> Type}
        {hom :: obj -> obj -> Type}
        {okHom :: forall {a :: obj} {b :: obj}. hom a b -> Type}
        {compR :: forall {a :: obj} {b :: obj} {c :: obj}. hom b c -> hom a b -> hom a c -> Type}
        {idR :: forall {a :: obj}. hom a a -> Type}
        {pbR :: forall {a :: obj} {b :: obj} {c :: obj} {p :: obj}. hom a c -> hom b c -> hom p a -> hom p b -> Type}
        {pred :: obj -> Type}
        {okPred :: forall (x :: obj) -> pred x -> Type}
        {ent :: forall (x :: obj) -> pred x -> pred x -> Type}
        {meetR :: forall (x :: obj) -> pred x -> pred x -> pred x -> Type}
        {impR :: forall (x :: obj) -> pred x -> pred x -> pred x -> Type}
        {reidxR :: forall {x :: obj} {y :: obj}. hom x y -> pred y -> pred x -> Type}
        {exR :: forall {x :: obj} {y :: obj}. hom x y -> pred x -> pred y -> Type}
        {allR :: forall {x :: obj} {y :: obj}. hom x y -> pred x -> pred y -> Type}
        {x :: obj}
        {y :: obj}
        {f :: hom x y}
        {psi :: pred y}
        {phi :: pred x}
        {fPsi :: pred x}
        {mLhs :: pred x}
        {lhs :: pred y}
        {exPhi :: pred y}
        {rhs :: pred y}.
    Hyperdoctrine okObj hom okHom compR idR pbR pred okPred ent meetR impR reidxR exR allR ->
    okObj x ->
    okObj y ->
    okHom f ->
    okPred y psi ->
    okPred x phi ->
    okPred x fPsi ->
    okPred x mLhs ->
    okPred y lhs ->
    okPred y exPhi ->
    okPred y rhs ->
    reidxR f psi fPsi ->
    IsMeet (okPred x) (ent x) fPsi phi mLhs ->
    exR f mLhs lhs ->
    exR f phi exPhi ->
    IsMeet (okPred y) (ent y) psi exPhi rhs ->
    PreEquiv (ent y) lhs rhs
hdFrobeniusFromImp hd ox oy of' oPsi oPhi oFPsi omLhs oLhs oExPhi oRhs rPsi (MkIsMeet mlLhs mrLhs muLhs) eLhs ePhi (MkIsMeet mlRhs mrRhs muRhs) =
    let hpX = hdFiber hd ox
        hpY = hdFiber hd oy
        fwdL = hdExistsAdjBwd hd ox oy of' omLhs oPsi eLhs rPsi mlLhs
        fwdR = case hdReidxTot hd ox oy of' oExPhi of
            MkSomeCatPred _ rExPhi ->
                hdExistsAdjBwd hd ox oy of' omLhs oExPhi eLhs rExPhi (hpTrans hpX mrLhs (hdExistsAdjFwd hd ox oy of' oPhi oExPhi ePhi rExPhi (hpRefl hpY oExPhi)))
        fwd = muRhs oLhs fwdL fwdR
        bwd = case hdReidxTot hd ox oy of' oLhs of
            MkSomeCatPred _ rLhs ->
                case hpImp hpY oPsi oLhs of
                    MkSomeImp oImp rImpRel ->
                        case hpImpSpec hpY rImpRel of
                            isImp@(MkIsImp eImp _) ->
                                case hdReidxTot hd ox oy of' oImp of
                                    MkSomeCatPred _ rImp ->
                                        let isFImp = hdReidxPreservesImp hd ox oy of' oPsi oLhs oImp isImp rPsi rLhs rImp
                                            phiToFImp = case hpMeet hpX oPhi oFPsi of
                                                MkSomeMeet omPhiFPsi mrPhiFPsi (MkIsMeet phiL fPsiR _) ->
                                                    case isFImp of
                                                        MkIsImp _ iFImp ->
                                                            iFImp
                                                                oPhi
                                                                omPhiFPsi
                                                                mrPhiFPsi
                                                                (hpTrans hpX (muLhs omPhiFPsi fPsiR phiL) (hdExistsAdjFwd hd ox oy of' omLhs oLhs eLhs rLhs (hpRefl hpY oLhs)))
                                            exPhiToImp = hdExistsAdjBwd hd ox oy of' oPhi oImp ePhi rImp phiToFImp
                                         in eImp oRhs (hpTrans hpY mrRhs exPhiToImp) mlRhs
     in MkPreEquiv fwd bwd

-- ---------------------------------------------------------------------------
-- 4. Set-based triposes and derived theorems
-- ---------------------------------------------------------------------------

-- | Erased image predicate for a 'Tripos' relation.
type SomeTriposPred :: forall {p1 :: Type} {p2 :: Type}. (p1 -> p2 -> Type) -> p1 -> Type
data SomeTriposPred rel x where
    MkSomeTriposPred ::
        forall {p1 :: Type} {p2 :: Type} {rel :: p1 -> p2 -> Type} {x :: p1} (y :: p2).
        rel x y ->
        SomeTriposPred rel x

{- | A Set-based tripos (Hyland, Johnstone, and Pitts 1980; Pitts 2002):
a first-order hyperdoctrine over domain-witnessed 'SetFun' morphisms with a
generic predicate @tr :: TPred prop prop@ classifying all predicates.
-}
type Tripos ::
    forall (prop :: Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type) ->
    TPred prop prop ->
    Type
data Tripos prop ent meetR impR reidxR exR allR tr where
    MkTripos ::
        forall
            (prop :: Type)
            (ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type)
            (meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type)
            (impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type)
            (reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type)
            (exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type)
            (allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type)
            (tr :: TPred prop prop).
        { trFiber :: forall (i :: Type) (okI :: i -> Type). HeytingPreorder (TPred prop i) (AllOk (TPred prop i)) (ent i okI) (meetR i okI) (impR i okI)
        , trReidxTot ::
            forall (i :: Type) (j :: Type) (okI :: i -> Type) (okJ :: j -> Type) (f :: i -> j -> Type) (phi :: TPred prop j).
            SetFun i j okI okJ f ->
            SomeTriposPred (reidxR i j okI okJ f) phi
        , trReidxMono ::
            forall {i :: Type} {j :: Type} {okI :: i -> Type} {okJ :: j -> Type} {f :: i -> j -> Type} {phi1 :: TPred prop j} {phi2 :: TPred prop j} {psi1 :: TPred prop i} {psi2 :: TPred prop i}.
            SetFun i j okI okJ f ->
            reidxR i j okI okJ f phi1 psi1 ->
            reidxR i j okI okJ f phi2 psi2 ->
            ent j okJ phi1 phi2 ->
            ent i okI psi1 psi2
        , trReidxId ::
            forall {i :: Type} {okI :: i -> Type} {phi :: TPred prop i} {psi :: TPred prop i}.
            reidxR i i okI okI (IdRel i) phi psi ->
            PreEquiv (ent i okI) psi phi
        , trReidxComp ::
            forall {i :: Type} {j :: Type} {k :: Type} {okI :: i -> Type} {okJ :: j -> Type} {okK :: k -> Type} {f :: i -> j -> Type} {g :: j -> k -> Type} {phi :: TPred prop k} {phiJ :: TPred prop j} {psi1 :: TPred prop i} {psi2 :: TPred prop i}.
            SetFun j k okJ okK g ->
            SetFun i j okI okJ f ->
            reidxR j k okJ okK g phi phiJ ->
            reidxR i j okI okJ f phiJ psi1 ->
            reidxR i k okI okK (TriCompRel i j k g f) phi psi2 ->
            PreEquiv (ent i okI) psi2 psi1
        , trReidxPreservesImp ::
            forall {i :: Type} {j :: Type} {okI :: i -> Type} {okJ :: j -> Type} {f :: i -> j -> Type} {p :: TPred prop j} {q :: TPred prop j} {h :: TPred prop j} {fp :: TPred prop i} {fq :: TPred prop i} {fh :: TPred prop i}.
            SetFun i j okI okJ f ->
            IsImp (AllOk (TPred prop j)) (ent j okJ) (meetR j okJ) p q h ->
            reidxR i j okI okJ f p fp ->
            reidxR i j okI okJ f q fq ->
            reidxR i j okI okJ f h fh ->
            IsImp (AllOk (TPred prop i)) (ent i okI) (meetR i okI) fp fq fh
        , trExistsTot ::
            forall (i :: Type) (j :: Type) (okI :: i -> Type) (okJ :: j -> Type) (f :: i -> j -> Type) (phi :: TPred prop i).
            SetFun i j okI okJ f ->
            SomeTriposPred (exR i j okI okJ f) phi
        , trExistsAdjFwd ::
            forall {i :: Type} {j :: Type} {okI :: i -> Type} {okJ :: j -> Type} {f :: i -> j -> Type} {phi :: TPred prop i} {exPhi :: TPred prop j} {psi :: TPred prop j} {fPsi :: TPred prop i}.
            SetFun i j okI okJ f ->
            exR i j okI okJ f phi exPhi ->
            reidxR i j okI okJ f psi fPsi ->
            ent j okJ exPhi psi ->
            ent i okI phi fPsi
        , trExistsAdjBwd ::
            forall {i :: Type} {j :: Type} {okI :: i -> Type} {okJ :: j -> Type} {f :: i -> j -> Type} {phi :: TPred prop i} {exPhi :: TPred prop j} {psi :: TPred prop j} {fPsi :: TPred prop i}.
            SetFun i j okI okJ f ->
            exR i j okI okJ f phi exPhi ->
            reidxR i j okI okJ f psi fPsi ->
            ent i okI phi fPsi ->
            ent j okJ exPhi psi
        , trForallTot ::
            forall (i :: Type) (j :: Type) (okI :: i -> Type) (okJ :: j -> Type) (f :: i -> j -> Type) (phi :: TPred prop i).
            SetFun i j okI okJ f ->
            SomeTriposPred (allR i j okI okJ f) phi
        , trForallAdjFwd ::
            forall {i :: Type} {j :: Type} {okI :: i -> Type} {okJ :: j -> Type} {f :: i -> j -> Type} {phi :: TPred prop i} {allPhi :: TPred prop j} {psi :: TPred prop j} {fPsi :: TPred prop i}.
            SetFun i j okI okJ f ->
            allR i j okI okJ f phi allPhi ->
            reidxR i j okI okJ f psi fPsi ->
            ent j okJ psi allPhi ->
            ent i okI fPsi phi
        , trForallAdjBwd ::
            forall {i :: Type} {j :: Type} {okI :: i -> Type} {okJ :: j -> Type} {f :: i -> j -> Type} {phi :: TPred prop i} {allPhi :: TPred prop j} {psi :: TPred prop j} {fPsi :: TPred prop i}.
            SetFun i j okI okJ f ->
            allR i j okI okJ f phi allPhi ->
            reidxR i j okI okJ f psi fPsi ->
            ent i okI fPsi phi ->
            ent j okJ psi allPhi
        , trBCExists ::
            forall {a :: Type} {b :: Type} {c :: Type} {p :: Type} {okA :: a -> Type} {okB :: b -> Type} {okC :: c -> Type} {okP :: p -> Type} {f :: a -> c -> Type} {g :: b -> c -> Type} {p1 :: p -> a -> Type} {p2 :: p -> b -> Type} {phi :: TPred prop a} {p1Phi :: TPred prop p} {exLhs :: TPred prop b} {exF :: TPred prop c} {gExF :: TPred prop b}.
            SetPullback a b c p okA okB okC okP f g p1 p2 ->
            reidxR p a okP okA p1 phi p1Phi ->
            exR p b okP okB p2 p1Phi exLhs ->
            exR a c okA okC f phi exF ->
            reidxR b c okB okC g exF gExF ->
            PreEquiv (ent b okB) exLhs gExF
        , trBCForall ::
            forall {a :: Type} {b :: Type} {c :: Type} {p :: Type} {okA :: a -> Type} {okB :: b -> Type} {okC :: c -> Type} {okP :: p -> Type} {f :: a -> c -> Type} {g :: b -> c -> Type} {p1 :: p -> a -> Type} {p2 :: p -> b -> Type} {phi :: TPred prop a} {p1Phi :: TPred prop p} {allRhs :: TPred prop b} {allF :: TPred prop c} {gAllF :: TPred prop b}.
            SetPullback a b c p okA okB okC okP f g p1 p2 ->
            reidxR p a okP okA p1 phi p1Phi ->
            allR p b okP okB p2 p1Phi allRhs ->
            allR a c okA okC f phi allF ->
            reidxR b c okB okC g allF gAllF ->
            PreEquiv (ent b okB) gAllF allRhs
        , trGeneric ::
            forall {i :: Type} {okI :: i -> Type} {phi :: TPred prop i} {phi' :: TPred prop i}.
            reidxR i prop okI (AllOk prop) (ChiRel prop i phi) tr phi' ->
            PreEquiv (ent i okI) phi' phi
        } ->
        Tripos prop ent meetR impR reidxR exR allR tr

-- | Reindexing is unique up to bi-entailment.
triposReidxUnique ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {i :: Type}
        {j :: Type}
        {okI :: i -> Type}
        {okJ :: j -> Type}
        {f :: i -> j -> Type}
        {phi :: TPred prop j}
        {psi1 :: TPred prop i}
        {psi2 :: TPred prop i}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    SetFun i j okI okJ f ->
    reidxR i j okI okJ f phi psi1 ->
    reidxR i j okI okJ f phi psi2 ->
    PreEquiv (ent i okI) psi1 psi2
triposReidxUnique tp sf r1 r2 =
    let hpJ = trFiber tp @j @okJ
     in MkPreEquiv (trReidxMono tp sf r1 r2 (hpRefl hpJ MkAllOk)) (trReidxMono tp sf r2 r1 (hpRefl hpJ MkAllOk))

-- | Existential quantification is unique up to bi-entailment.
triposExistsUnique ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {i :: Type}
        {j :: Type}
        {okI :: i -> Type}
        {okJ :: j -> Type}
        {f :: i -> j -> Type}
        {phi :: TPred prop i}
        {e1 :: TPred prop j}
        {e2 :: TPred prop j}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    SetFun i j okI okJ f ->
    exR i j okI okJ f phi e1 ->
    exR i j okI okJ f phi e2 ->
    PreEquiv (ent j okJ) e1 e2
triposExistsUnique tp sf e1 e2 =
    let hpJ = trFiber tp @j @okJ
     in case (trReidxTot tp @i @j @okI @okJ @f @e1 sf, trReidxTot tp @i @j @okI @okJ @f @e2 sf) of
            (MkSomeTriposPred r1, MkSomeTriposPred r2) ->
                MkPreEquiv
                    (trExistsAdjBwd tp sf e1 r2 (trExistsAdjFwd tp sf e2 r2 (hpRefl hpJ MkAllOk)))
                    (trExistsAdjBwd tp sf e2 r1 (trExistsAdjFwd tp sf e1 r1 (hpRefl hpJ MkAllOk)))

-- | Universal quantification is unique up to bi-entailment.
triposForallUnique ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {i :: Type}
        {j :: Type}
        {okI :: i -> Type}
        {okJ :: j -> Type}
        {f :: i -> j -> Type}
        {phi :: TPred prop i}
        {a1 :: TPred prop j}
        {a2 :: TPred prop j}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    SetFun i j okI okJ f ->
    allR i j okI okJ f phi a1 ->
    allR i j okI okJ f phi a2 ->
    PreEquiv (ent j okJ) a1 a2
triposForallUnique tp sf a1 a2 =
    let hpJ = trFiber tp @j @okJ
     in case (trReidxTot tp @i @j @okI @okJ @f @a1 sf, trReidxTot tp @i @j @okI @okJ @f @a2 sf) of
            (MkSomeTriposPred r1, MkSomeTriposPred r2) ->
                MkPreEquiv
                    (trForallAdjBwd tp sf a2 r1 (trForallAdjFwd tp sf a1 r1 (hpRefl hpJ MkAllOk)))
                    (trForallAdjBwd tp sf a1 r2 (trForallAdjFwd tp sf a2 r2 (hpRefl hpJ MkAllOk)))

-- | Reindexing preserves top elements (since @f*@ is a right adjoint to @exists_f@).
triposReidxPreservesTop ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {i :: Type}
        {j :: Type}
        {okI :: i -> Type}
        {okJ :: j -> Type}
        {f :: i -> j -> Type}
        {t :: TPred prop j}
        {ft :: TPred prop i}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    SetFun i j okI okJ f ->
    IsTop (AllOk (TPred prop j)) (ent j okJ) t ->
    reidxR i j okI okJ f t ft ->
    IsTop (AllOk (TPred prop i)) (ent i okI) ft
triposReidxPreservesTop tp sf (MkIsTop uT) rT =
    MkIsTop
        ( \ @z _ -> case trExistsTot tp @i @j @okI @okJ @f @z sf of
            MkSomeTriposPred eZ -> trExistsAdjFwd tp sf eZ rT (uT MkAllOk)
        )

-- | Reindexing preserves bottom elements (since @f*@ is a left adjoint to @forall_f@).
triposReidxPreservesBot ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {i :: Type}
        {j :: Type}
        {okI :: i -> Type}
        {okJ :: j -> Type}
        {f :: i -> j -> Type}
        {b :: TPred prop j}
        {fb :: TPred prop i}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    SetFun i j okI okJ f ->
    IsBot (AllOk (TPred prop j)) (ent j okJ) b ->
    reidxR i j okI okJ f b fb ->
    IsBot (AllOk (TPred prop i)) (ent i okI) fb
triposReidxPreservesBot tp sf (MkIsBot uB) rB =
    MkIsBot
        ( \ @z _ -> case trForallTot tp @i @j @okI @okJ @f @z sf of
            MkSomeTriposPred aZ -> trForallAdjFwd tp sf aZ rB (uB MkAllOk)
        )

-- | Reindexing preserves binary meets (since @f*@ is a right adjoint to @exists_f@).
triposReidxPreservesMeet ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {i :: Type}
        {j :: Type}
        {okI :: i -> Type}
        {okJ :: j -> Type}
        {f :: i -> j -> Type}
        {p :: TPred prop j}
        {q :: TPred prop j}
        {m :: TPred prop j}
        {fp :: TPred prop i}
        {fq :: TPred prop i}
        {fm :: TPred prop i}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    SetFun i j okI okJ f ->
    IsMeet (AllOk (TPred prop j)) (ent j okJ) p q m ->
    reidxR i j okI okJ f p fp ->
    reidxR i j okI okJ f q fq ->
    reidxR i j okI okJ f m fm ->
    IsMeet (AllOk (TPred prop i)) (ent i okI) fp fq fm
triposReidxPreservesMeet tp sf (MkIsMeet ml mr mu) rP rQ rM =
    MkIsMeet
        (trReidxMono tp sf rM rP ml)
        (trReidxMono tp sf rM rQ mr)
        ( \ @z _ zp zq -> case trExistsTot tp @i @j @okI @okJ @f @z sf of
            MkSomeTriposPred eZ ->
                trExistsAdjFwd tp sf eZ rM (mu MkAllOk (trExistsAdjBwd tp sf eZ rP zp) (trExistsAdjBwd tp sf eZ rQ zq))
        )

-- | Reindexing preserves binary joins (since @f*@ is a left adjoint to @forall_f@).
triposReidxPreservesJoin ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {i :: Type}
        {j :: Type}
        {okI :: i -> Type}
        {okJ :: j -> Type}
        {f :: i -> j -> Type}
        {p :: TPred prop j}
        {q :: TPred prop j}
        {jn :: TPred prop j}
        {fp :: TPred prop i}
        {fq :: TPred prop i}
        {fjn :: TPred prop i}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    SetFun i j okI okJ f ->
    IsJoin (AllOk (TPred prop j)) (ent j okJ) p q jn ->
    reidxR i j okI okJ f p fp ->
    reidxR i j okI okJ f q fq ->
    reidxR i j okI okJ f jn fjn ->
    IsJoin (AllOk (TPred prop i)) (ent i okI) fp fq fjn
triposReidxPreservesJoin tp sf (MkIsJoin jl jr ju) rP rQ rJ =
    MkIsJoin
        (trReidxMono tp sf rP rJ jl)
        (trReidxMono tp sf rQ rJ jr)
        ( \ @z _ pz qz -> case trForallTot tp @i @j @okI @okJ @f @z sf of
            MkSomeTriposPred aZ ->
                trForallAdjFwd tp sf aZ rJ (ju MkAllOk (trForallAdjBwd tp sf aZ rP pz) (trForallAdjBwd tp sf aZ rQ qz))
        )

-- | Frobenius reciprocity derived in every 'Tripos': @exists_f (f* psi /\ phi) <=> psi /\ exists_f phi@.
triposFrobenius ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {i :: Type}
        {j :: Type}
        {okI :: i -> Type}
        {okJ :: j -> Type}
        {f :: i -> j -> Type}
        {psi :: TPred prop j}
        {phi :: TPred prop i}
        {fPsi :: TPred prop i}
        {mLhs :: TPred prop i}
        {lhs :: TPred prop j}
        {exPhi :: TPred prop j}
        {rhs :: TPred prop j}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    SetFun i j okI okJ f ->
    reidxR i j okI okJ f psi fPsi ->
    IsMeet (AllOk (TPred prop i)) (ent i okI) fPsi phi mLhs ->
    exR i j okI okJ f mLhs lhs ->
    exR i j okI okJ f phi exPhi ->
    IsMeet (AllOk (TPred prop j)) (ent j okJ) psi exPhi rhs ->
    PreEquiv (ent j okJ) lhs rhs
triposFrobenius tp sf rPsi (MkIsMeet mlLhs mrLhs muLhs) eLhs ePhi (MkIsMeet mlRhs mrRhs muRhs) =
    let hpI = trFiber tp @i @okI
        hpJ = trFiber tp @j @okJ
        fwdL = trExistsAdjBwd tp sf eLhs rPsi mlLhs
        fwdR = case trReidxTot tp @i @j @okI @okJ @f @exPhi sf of
            MkSomeTriposPred rExPhi ->
                trExistsAdjBwd tp sf eLhs rExPhi (hpTrans hpI mrLhs (trExistsAdjFwd tp sf ePhi rExPhi (hpRefl hpJ MkAllOk)))
        fwd = muRhs MkAllOk fwdL fwdR
        bwd = case trReidxTot tp @i @j @okI @okJ @f @lhs sf of
            MkSomeTriposPred rLhs ->
                case hpImp hpJ (allOk @psi) (allOk @lhs) of
                    MkSomeImp @impPsiLhs _ rImpRel ->
                        case hpImpSpec hpJ rImpRel of
                            isImp@(MkIsImp eImp _) ->
                                case trReidxTot tp @i @j @okI @okJ @f @impPsiLhs sf of
                                    MkSomeTriposPred rImp ->
                                        let isFImp = trReidxPreservesImp tp sf isImp rPsi rLhs rImp
                                            phiToFImp = case hpMeet hpI (allOk @phi) (allOk @fPsi) of
                                                MkSomeMeet _ mrPhiFPsi (MkIsMeet phiL fPsiR _) ->
                                                    case isFImp of
                                                        MkIsImp _ iFImp ->
                                                            iFImp
                                                                MkAllOk
                                                                MkAllOk
                                                                mrPhiFPsi
                                                                (hpTrans hpI (muLhs MkAllOk fPsiR phiL) (trExistsAdjFwd tp sf eLhs rLhs (hpRefl hpJ MkAllOk)))
                                            exPhiToImp = trExistsAdjBwd tp sf ePhi rImp phiToFImp
                                         in eImp MkAllOk (hpTrans hpJ mrRhs exPhiToImp) mlRhs
     in MkPreEquiv fwd bwd

-- | Existential quantification is monotone in every 'Tripos'.
triposExistsMono ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {i :: Type}
        {j :: Type}
        {okI :: i -> Type}
        {okJ :: j -> Type}
        {f :: i -> j -> Type}
        {p1 :: TPred prop i}
        {p2 :: TPred prop i}
        {e1 :: TPred prop j}
        {e2 :: TPred prop j}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    SetFun i j okI okJ f ->
    exR i j okI okJ f p1 e1 ->
    exR i j okI okJ f p2 e2 ->
    ent i okI p1 p2 ->
    ent j okJ e1 e2
triposExistsMono tp sf e1 e2 p12 =
    let hpI = trFiber tp @i @okI
        hpJ = trFiber tp @j @okJ
     in case trReidxTot tp @i @j @okI @okJ @f @e2 sf of
            MkSomeTriposPred rE2 ->
                trExistsAdjBwd tp sf e1 rE2 (hpTrans hpI p12 (trExistsAdjFwd tp sf e2 rE2 (hpRefl hpJ MkAllOk)))

-- | Universal quantification is monotone in every 'Tripos'.
triposForallMono ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {i :: Type}
        {j :: Type}
        {okI :: i -> Type}
        {okJ :: j -> Type}
        {f :: i -> j -> Type}
        {p1 :: TPred prop i}
        {p2 :: TPred prop i}
        {a1 :: TPred prop j}
        {a2 :: TPred prop j}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    SetFun i j okI okJ f ->
    allR i j okI okJ f p1 a1 ->
    allR i j okI okJ f p2 a2 ->
    ent i okI p1 p2 ->
    ent j okJ a1 a2
triposForallMono tp sf a1 a2 p12 =
    let hpI = trFiber tp @i @okI
        hpJ = trFiber tp @j @okJ
     in case trReidxTot tp @i @j @okI @okJ @f @a1 sf of
            MkSomeTriposPred rA1 ->
                trForallAdjBwd tp sf a2 rA1 (hpTrans hpI (trForallAdjFwd tp sf a1 rA1 (hpRefl hpJ MkAllOk)) p12)

-- ---------------------------------------------------------------------------
-- 5. Localic / Kripke triposes over any preorder
-- ---------------------------------------------------------------------------

-- | Preorder laws on @(w, leW)@.
type IsPreorder :: forall (w :: Type) -> (w -> w -> Type) -> Type
data IsPreorder w leW where
    MkIsPreorder ::
        forall (w :: Type) (leW :: w -> w -> Type).
        { poRefl :: forall {u :: w}. leW u u
        , poTrans :: forall {u :: w} {v :: w} {z :: w}. leW u v -> leW v z -> leW u z
        } ->
        IsPreorder w leW

-- | Truth-value carrier of the localic tripos over preorder @w@.
type LocProp :: Type -> Type
type LocProp w = w %Matchable -> Type

-- | Downward saturation of a predicate @p :: LocProp w@ under @leW@.
data SatDown (w :: Type) (leW :: w -> w -> Type) (p :: w -> Type) (u :: w) where
    MkSatDown ::
        forall {w :: Type} {leW :: w -> w -> Type} {p :: w -> Type} {u :: w} {v :: w}.
        leW u v ->
        p v ->
        SatDown w leW p u

-- | Introduce a downward-saturated witness directly using reflexivity.
satDownIntro ::
    forall {w :: Type} {leW :: w -> w -> Type} {p :: w -> Type} {u :: w}.
    IsPreorder w leW ->
    p u ->
    SatDown w leW p u
satDownIntro po = MkSatDown (poRefl po)

-- | Downward monotonicity of 'SatDown'.
satDownMono ::
    forall {w :: Type} {leW :: w -> w -> Type} {p :: w -> Type} {u :: w} {v :: w}.
    IsPreorder w leW ->
    leW u v ->
    SatDown w leW p v ->
    SatDown w leW p u
satDownMono po leUV (MkSatDown leVZ pz) = MkSatDown (poTrans po leUV leVZ) pz

-- | Entailment in the localic tripos over @(w, leW)@.
type LocEnt ::
    forall (w :: Type) ->
    (w -> w -> Type) ->
    forall (i :: Type) ->
    (i -> Type) ->
    TPred (LocProp w) i ->
    TPred (LocProp w) i ->
    Type
data LocEnt w leW i okI phi psi where
    MkLocEnt ::
        forall (w :: Type) (leW :: w -> w -> Type) (i :: Type) (okI :: i -> Type) (phi :: TPred (LocProp w) i) (psi :: TPred (LocProp w) i).
        (forall {x :: i} {u :: w}. okI x -> SatDown w leW (phi x) u -> SatDown w leW (psi x) u) ->
        LocEnt w leW i okI phi psi

-- | Localic top predicate.
data LocTop (w :: Type) (i :: Type) (x :: i) (u :: w) where
    MkLocTop :: forall {w :: Type} {i :: Type} {x :: i} {u :: w}. LocTop w i x u

-- | Localic bottom predicate (uninhabited).
data LocBot (w :: Type) (i :: Type) (x :: i) (u :: w)

-- | Localic binary meet predicate.
data LocMeet (w :: Type) (leW :: w -> w -> Type) (i :: Type) (phi :: TPred (LocProp w) i) (psi :: TPred (LocProp w) i) (x :: i) (u :: w) where
    MkLocMeet ::
        forall {w :: Type} {leW :: w -> w -> Type} {i :: Type} {phi :: TPred (LocProp w) i} {psi :: TPred (LocProp w) i} {x :: i} {u :: w}.
        SatDown w leW (phi x) u ->
        SatDown w leW (psi x) u ->
        LocMeet w leW i phi psi x u

-- | Graph relation of localic binary meet.
type LocMeetGraph ::
    forall (w :: Type) ->
    (w -> w -> Type) ->
    forall (i :: Type) ->
    (i -> Type) ->
    TPred (LocProp w) i ->
    TPred (LocProp w) i ->
    TPred (LocProp w) i ->
    Type
data LocMeetGraph w leW i okI phi psi m where
    MkLocMeetGraph ::
        forall (w :: Type) (leW :: w -> w -> Type) (i :: Type) (okI :: i -> Type) (phi :: TPred (LocProp w) i) (psi :: TPred (LocProp w) i).
        LocMeetGraph w leW i okI phi psi (LocMeet w leW i phi psi)

-- | Localic binary join predicate.
data LocJoin (w :: Type) (leW :: w -> w -> Type) (i :: Type) (phi :: TPred (LocProp w) i) (psi :: TPred (LocProp w) i) (x :: i) (u :: w) where
    MkLocJoinL ::
        forall {w :: Type} {leW :: w -> w -> Type} {i :: Type} {phi :: TPred (LocProp w) i} {psi :: TPred (LocProp w) i} {x :: i} {u :: w}.
        SatDown w leW (phi x) u ->
        LocJoin w leW i phi psi x u
    MkLocJoinR ::
        forall {w :: Type} {leW :: w -> w -> Type} {i :: Type} {phi :: TPred (LocProp w) i} {psi :: TPred (LocProp w) i} {x :: i} {u :: w}.
        SatDown w leW (psi x) u ->
        LocJoin w leW i phi psi x u

-- | Localic Heyting implication predicate (Kripke downward implication).
data LocImp (w :: Type) (leW :: w -> w -> Type) (i :: Type) (phi :: TPred (LocProp w) i) (psi :: TPred (LocProp w) i) (x :: i) (u :: w) where
    MkLocImp ::
        forall {w :: Type} {leW :: w -> w -> Type} {i :: Type} {phi :: TPred (LocProp w) i} {psi :: TPred (LocProp w) i} {x :: i} {u :: w}.
        (forall {v :: w}. leW v u -> SatDown w leW (phi x) v -> SatDown w leW (psi x) v) ->
        LocImp w leW i phi psi x u

-- | Graph relation of localic Heyting implication.
type LocImpGraph ::
    forall (w :: Type) ->
    (w -> w -> Type) ->
    forall (i :: Type) ->
    (i -> Type) ->
    TPred (LocProp w) i ->
    TPred (LocProp w) i ->
    TPred (LocProp w) i ->
    Type
data LocImpGraph w leW i okI phi psi h where
    MkLocImpGraph ::
        forall (w :: Type) (leW :: w -> w -> Type) (i :: Type) (okI :: i -> Type) (phi :: TPred (LocProp w) i) (psi :: TPred (LocProp w) i).
        LocImpGraph w leW i okI phi psi (LocImp w leW i phi psi)

-- | Localic reindexing predicate @f* phi@.
data LocReidx (w :: Type) (leW :: w -> w -> Type) (i :: Type) (j :: Type) (f :: i -> j -> Type) (phi :: TPred (LocProp w) j) (x :: i) (u :: w) where
    MkLocReidx ::
        forall {w :: Type} {leW :: w -> w -> Type} {i :: Type} {j :: Type} {f :: i -> j -> Type} {phi :: TPred (LocProp w) j} {x :: i} {y :: j} {u :: w}.
        f x y ->
        SatDown w leW (phi y) u ->
        LocReidx w leW i j f phi x u

-- | Graph relation of localic reindexing.
type LocReidxGraph ::
    forall (w :: Type) ->
    (w -> w -> Type) ->
    forall (i :: Type) (j :: Type) ->
    (i -> Type) ->
    (j -> Type) ->
    (i -> j -> Type) ->
    TPred (LocProp w) j ->
    TPred (LocProp w) i ->
    Type
data LocReidxGraph w leW i j okI okJ f phi psi where
    MkLocReidxGraph ::
        forall (w :: Type) (leW :: w -> w -> Type) (i :: Type) (j :: Type) (okI :: i -> Type) (okJ :: j -> Type) (f :: i -> j -> Type) (phi :: TPred (LocProp w) j).
        LocReidxGraph w leW i j okI okJ f phi (LocReidx w leW i j f phi)

-- | Localic existential quantifier @exists_f phi@.
data LocExists (w :: Type) (leW :: w -> w -> Type) (i :: Type) (j :: Type) (okI :: i -> Type) (f :: i -> j -> Type) (phi :: TPred (LocProp w) i) (y :: j) (u :: w) where
    MkLocExists ::
        forall {w :: Type} {leW :: w -> w -> Type} {i :: Type} {j :: Type} {okI :: i -> Type} {f :: i -> j -> Type} {phi :: TPred (LocProp w) i} {x :: i} {y :: j} {u :: w}.
        okI x ->
        f x y ->
        SatDown w leW (phi x) u ->
        LocExists w leW i j okI f phi y u

-- | Graph relation of localic existential quantification.
type LocExistsGraph ::
    forall (w :: Type) ->
    (w -> w -> Type) ->
    forall (i :: Type) (j :: Type) ->
    (i -> Type) ->
    (j -> Type) ->
    (i -> j -> Type) ->
    TPred (LocProp w) i ->
    TPred (LocProp w) j ->
    Type
data LocExistsGraph w leW i j okI okJ f phi psi where
    MkLocExistsGraph ::
        forall (w :: Type) (leW :: w -> w -> Type) (i :: Type) (j :: Type) (okI :: i -> Type) (okJ :: j -> Type) (f :: i -> j -> Type) (phi :: TPred (LocProp w) i).
        LocExistsGraph w leW i j okI okJ f phi (LocExists w leW i j okI f phi)

-- | Localic universal quantifier @forall_f phi@.
data LocForall (w :: Type) (leW :: w -> w -> Type) (i :: Type) (j :: Type) (okI :: i -> Type) (f :: i -> j -> Type) (phi :: TPred (LocProp w) i) (y :: j) (u :: w) where
    MkLocForall ::
        forall {w :: Type} {leW :: w -> w -> Type} {i :: Type} {j :: Type} {okI :: i -> Type} {f :: i -> j -> Type} {phi :: TPred (LocProp w) i} {y :: j} {u :: w}.
        (forall {x :: i} {v :: w}. leW v u -> okI x -> f x y -> SatDown w leW (phi x) v) ->
        LocForall w leW i j okI f phi y u

-- | Graph relation of localic universal quantification.
type LocForallGraph ::
    forall (w :: Type) ->
    (w -> w -> Type) ->
    forall (i :: Type) (j :: Type) ->
    (i -> Type) ->
    (j -> Type) ->
    (i -> j -> Type) ->
    TPred (LocProp w) i ->
    TPred (LocProp w) j ->
    Type
data LocForallGraph w leW i j okI okJ f phi psi where
    MkLocForallGraph ::
        forall (w :: Type) (leW :: w -> w -> Type) (i :: Type) (j :: Type) (okI :: i -> Type) (okJ :: j -> Type) (f :: i -> j -> Type) (phi :: TPred (LocProp w) i).
        LocForallGraph w leW i j okI okJ f phi (LocForall w leW i j okI f phi)

-- | Generic predicate @tr@ on @LocProp w@.
data LocTr (w :: Type) (p :: LocProp w) (u :: w) where
    MkLocTr :: forall {w :: Type} {p :: LocProp w} {u :: w}. p u -> LocTr w p u

-- | Construct the fiber Heyting prealgebra of the localic tripos over @(w, leW)@.
localicHeytingPreorder ::
    forall (w :: Type) (leW :: w -> w -> Type) (i :: Type) (okI :: i -> Type).
    IsPreorder w leW ->
    HeytingPreorder (TPred (LocProp w) i) (AllOk (TPred (LocProp w) i)) (LocEnt w leW i okI) (LocMeetGraph w leW i okI) (LocImpGraph w leW i okI)
localicHeytingPreorder po =
    MkHeytingPreorder
        { hpRefl = \_ -> MkLocEnt (\_ h -> h)
        , hpTrans = \(MkLocEnt f) (MkLocEnt g) -> MkLocEnt (\ox h -> g ox (f ox h))
        , hpTop = MkSomeTop @(LocTop w i) MkAllOk (MkIsTop (\_ -> MkLocEnt (\_ _ -> satDownIntro po MkLocTop)))
        , hpBot = MkSomeBot @(LocBot w i) MkAllOk (MkIsBot (\_ -> MkLocEnt (\_ (MkSatDown _ b) -> case b of {})))
        , hpMeet = \ @p @q _ _ ->
            MkSomeMeet @(LocMeet w leW i p q)
                MkAllOk
                (MkLocMeetGraph @w @leW @i @okI @p @q)
                ( MkIsMeet
                    (MkLocEnt (\_ (MkSatDown leUV (MkLocMeet hp _)) -> satDownMono po leUV hp))
                    (MkLocEnt (\_ (MkSatDown leUV (MkLocMeet _ hq)) -> satDownMono po leUV hq))
                    ( \_ (MkLocEnt zp) (MkLocEnt zq) ->
                        MkLocEnt (\ox hz -> satDownIntro po (MkLocMeet (zp ox hz) (zq ox hz)))
                    )
                )
        , hpMeetSpec = \MkLocMeetGraph ->
            MkIsMeet
                (MkLocEnt (\_ (MkSatDown leUV (MkLocMeet hp _)) -> satDownMono po leUV hp))
                (MkLocEnt (\_ (MkSatDown leUV (MkLocMeet _ hq)) -> satDownMono po leUV hq))
                ( \_ (MkLocEnt zp) (MkLocEnt zq) ->
                    MkLocEnt (\ox hz -> satDownIntro po (MkLocMeet (zp ox hz) (zq ox hz)))
                )
        , hpJoin = \ @p @q _ _ ->
            MkSomeJoin @(LocJoin w leW i p q)
                MkAllOk
                ( MkIsJoin
                    (MkLocEnt (\_ hp -> satDownIntro po (MkLocJoinL hp)))
                    (MkLocEnt (\_ hq -> satDownIntro po (MkLocJoinR hq)))
                    ( \_ (MkLocEnt pz) (MkLocEnt qz) ->
                        MkLocEnt
                            ( \ox (MkSatDown leUV hj) -> case hj of
                                MkLocJoinL hp -> satDownMono po leUV (pz ox hp)
                                MkLocJoinR hq -> satDownMono po leUV (qz ox hq)
                            )
                    )
                )
        , hpImp = \ @p @q _ _ ->
            MkSomeImp @(LocImp w leW i p q) MkAllOk (MkLocImpGraph @w @leW @i @okI @p @q)
        , hpImpSpec = \MkLocImpGraph ->
            MkIsImp
                ( \_ (MkLocEnt zh) (MkLocEnt zp) ->
                    MkLocEnt
                        ( \ox hz -> case zh ox hz of
                            MkSatDown leUV (MkLocImp f) -> f leUV (zp ox hz)
                        )
                )
                ( \_ _ MkLocMeetGraph (MkLocEnt mq) ->
                    MkLocEnt
                        ( \ox hz ->
                            satDownIntro
                                po
                                ( MkLocImp
                                    ( \leVU hp ->
                                        mq ox (satDownIntro po (MkLocMeet (satDownMono po leVU hz) hp))
                                    )
                                )
                        )
                )
        }

-- | Construct the localic / Kripke tripos over any preorder @(w, leW)@.
localicTripos ::
    forall (w :: Type) (leW :: w -> w -> Type).
    IsPreorder w leW ->
    Tripos (LocProp w) (LocEnt w leW) (LocMeetGraph w leW) (LocImpGraph w leW) (LocReidxGraph w leW) (LocExistsGraph w leW) (LocForallGraph w leW) (LocTr w)
localicTripos po =
    MkTripos
        { trFiber = \ @i @okI -> localicHeytingPreorder @w @leW @i @okI po
        , trReidxTot = \ @i @j @okI @okJ @f @phi _ -> MkSomeTriposPred (MkLocReidxGraph @w @leW @i @j @okI @okJ @f @phi)
        , trReidxMono = \sf MkLocReidxGraph MkLocReidxGraph (MkLocEnt h) ->
            MkLocEnt
                ( \ox (MkSatDown leUV (MkLocReidx fxy py)) ->
                    satDownIntro po (MkLocReidx fxy (satDownMono po leUV (h (sfCodOk sf ox fxy) py)))
                )
        , trReidxId = \MkLocReidxGraph ->
            MkPreEquiv
                (MkLocEnt (\_ (MkSatDown leUV (MkLocReidx MkIdRel px)) -> satDownMono po leUV px))
                (MkLocEnt (\_ px -> satDownIntro po (MkLocReidx MkIdRel px)))
        , trReidxComp = \_ _ MkLocReidxGraph MkLocReidxGraph MkLocReidxGraph ->
            MkPreEquiv
                ( MkLocEnt
                    ( \_ (MkSatDown leUV (MkLocReidx (MkTriCompRel fxy gyz) pz)) ->
                        satDownIntro po (MkLocReidx fxy (satDownIntro po (MkLocReidx gyz (satDownMono po leUV pz))))
                    )
                )
                ( MkLocEnt
                    ( \_ (MkSatDown leUV (MkLocReidx fxy (MkSatDown leVW (MkLocReidx gyz pz)))) ->
                        satDownIntro po (MkLocReidx (MkTriCompRel fxy gyz) (satDownMono po (poTrans po leUV leVW) pz))
                    )
                )
        , trReidxPreservesImp = \sf (MkIsImp eImp iImp) (MkLocReidxGraph @_ @_ @i @j @okI @okJ @f @p) MkLocReidxGraph (MkLocReidxGraph @_ @_ @_ @_ @_ @_ @_ @h) ->
            MkIsImp
                ( \_ (MkLocEnt zh) (MkLocEnt zp) ->
                    MkLocEnt
                        ( \ox hz -> case (zh ox hz, zp ox hz) of
                            (MkSatDown le1 (MkLocReidx fxy1 hy), MkSatDown le2 (MkLocReidx fxy2 py)) ->
                                case sfFun sf ox fxy1 fxy2 of
                                    Refl ->
                                        case eImp
                                            MkAllOk
                                            (MkLocEnt (\_ (MkSatDown leA (MkLocMeet h1 _)) -> satDownMono po leA h1) :: LocEnt w leW j okJ (LocMeet w leW j h p) h)
                                            (MkLocEnt (\_ (MkSatDown leA (MkLocMeet _ h2)) -> satDownMono po leA h2)) of
                                            MkLocEnt ej ->
                                                satDownIntro
                                                    po
                                                    ( MkLocReidx
                                                        fxy1
                                                        (ej (sfCodOk sf ox fxy1) (satDownIntro po (MkLocMeet (satDownMono po le1 hy) (satDownMono po le2 py))))
                                                    )
                        )
                )
                ( \ @z _ _ MkLocMeetGraph (MkLocEnt mq) ->
                    case iImp
                        @(LocExists w leW i j okI f z)
                        MkAllOk
                        MkAllOk
                        (MkLocMeetGraph @w @leW @j @okJ @(LocExists w leW i j okI f z) @p)
                        ( MkLocEnt
                            ( \_ (MkSatDown leA (MkLocMeet (MkSatDown le1 (MkLocExists ox' fx'y' hz')) hp')) ->
                                case mq ox' (satDownIntro po (MkLocMeet (satDownMono po (poTrans po leA le1) hz') (satDownIntro po (MkLocReidx fx'y' (satDownMono po leA hp'))))) of
                                    MkSatDown le2 (MkLocReidx fx'y'' qy'') ->
                                        case sfFun sf ox' fx'y' fx'y'' of
                                            Refl -> satDownMono po le2 qy''
                            )
                        ) of
                        MkLocEnt toH ->
                            MkLocEnt
                                ( \ox hz -> case sfTotal sf ox of
                                    MkSomeRelOut oy fxy ->
                                        satDownIntro po (MkLocReidx fxy (toH oy (satDownIntro po (MkLocExists ox fxy hz))))
                                )
                )
        , trExistsTot = \ @i @j @okI @okJ @f @phi _ -> MkSomeTriposPred (MkLocExistsGraph @w @leW @i @j @okI @okJ @f @phi)
        , trExistsAdjFwd = \sf MkLocExistsGraph MkLocReidxGraph (MkLocEnt h) ->
            MkLocEnt
                ( \ox px -> case sfTotal sf ox of
                    MkSomeRelOut oy fxy ->
                        satDownIntro po (MkLocReidx fxy (h oy (satDownIntro po (MkLocExists ox fxy px))))
                )
        , trExistsAdjBwd = \sf MkLocExistsGraph MkLocReidxGraph (MkLocEnt h) ->
            MkLocEnt
                ( \_ (MkSatDown leUV (MkLocExists ox fxy px)) ->
                    case h ox px of
                        MkSatDown leVW (MkLocReidx fxy' py) ->
                            case sfFun sf ox fxy fxy' of
                                Refl -> satDownMono po (poTrans po leUV leVW) py
                )
        , trForallTot = \ @i @j @okI @okJ @f @phi _ -> MkSomeTriposPred (MkLocForallGraph @w @leW @i @j @okI @okJ @f @phi)
        , trForallAdjFwd = \sf MkLocForallGraph MkLocReidxGraph (MkLocEnt h) ->
            MkLocEnt
                ( \ox (MkSatDown leUV (MkLocReidx fxy py)) ->
                    case h (sfCodOk sf ox fxy) py of
                        MkSatDown leVW (MkLocForall k) -> k (poTrans po leUV leVW) ox fxy
                )
        , trForallAdjBwd = \_ MkLocForallGraph MkLocReidxGraph (MkLocEnt h) ->
            MkLocEnt
                ( \_ py ->
                    satDownIntro
                        po
                        (MkLocForall (\leVU ox fxy -> h ox (satDownIntro po (MkLocReidx fxy (satDownMono po leVU py)))))
                )
        , trBCExists = \pb MkLocReidxGraph MkLocExistsGraph MkLocExistsGraph MkLocReidxGraph ->
            MkPreEquiv
                ( MkLocEnt
                    ( \ob (MkSatDown leUV (MkLocExists op p2pb (MkSatDown leVW (MkLocReidx p1pa pa)))) ->
                        let oa = sfCodOk (spP1 pb) op p1pa
                         in case (sfTotal (spF pb) oa, sfTotal (spG pb) ob) of
                                (MkSomeRelOut _ fac, MkSomeRelOut _ gbc) ->
                                    case spComm pb op p1pa p2pb fac gbc of
                                        Refl ->
                                            satDownIntro
                                                po
                                                (MkLocReidx gbc (satDownIntro po (MkLocExists oa fac (satDownMono po (poTrans po leUV leVW) pa))))
                    )
                )
                ( MkLocEnt
                    ( \ob (MkSatDown leUV (MkLocReidx gbc (MkSatDown leVW (MkLocExists oa fac pa)))) ->
                        case spFill pb oa ob fac gbc of
                            MkSomePbWitness op p1pa p2pb ->
                                satDownIntro
                                    po
                                    (MkLocExists op p2pb (satDownIntro po (MkLocReidx p1pa (satDownMono po (poTrans po leUV leVW) pa))))
                    )
                )
        , trBCForall = \pb MkLocReidxGraph MkLocForallGraph MkLocForallGraph MkLocReidxGraph ->
            MkPreEquiv
                ( MkLocEnt
                    ( \_ (MkSatDown leUV (MkLocReidx gbc (MkSatDown leVW (MkLocForall k)))) ->
                        satDownIntro
                            po
                            ( MkLocForall
                                ( \leZU op p2pb ->
                                    case sfTotal (spP1 pb) op of
                                        MkSomeRelOut oa p1pa ->
                                            case sfTotal (spF pb) oa of
                                                MkSomeRelOut _ fac ->
                                                    case spComm pb op p1pa p2pb fac gbc of
                                                        Refl ->
                                                            satDownIntro
                                                                po
                                                                (MkLocReidx p1pa (k (poTrans po leZU (poTrans po leUV leVW)) oa fac))
                                )
                            )
                    )
                )
                ( MkLocEnt
                    ( \ob (MkSatDown leUV (MkLocForall k)) ->
                        case sfTotal (spG pb) ob of
                            MkSomeRelOut _ gbc ->
                                satDownIntro
                                    po
                                    ( MkLocReidx
                                        gbc
                                        ( satDownIntro
                                            po
                                            ( MkLocForall
                                                ( \leZU oa fac ->
                                                    case spFill pb oa ob fac gbc of
                                                        MkSomePbWitness op p1pa p2pb ->
                                                            case k (poTrans po leZU leUV) op p2pb of
                                                                MkSatDown leRet (MkLocReidx p1pa' pa') ->
                                                                    case sfFun (spP1 pb) op p1pa p1pa' of
                                                                        Refl -> satDownMono po leRet pa'
                                                )
                                            )
                                        )
                                    )
                    )
                )
        , trGeneric = \MkLocReidxGraph ->
            MkPreEquiv
                (MkLocEnt (\_ (MkSatDown leUV (MkLocReidx MkChiRel (MkSatDown leVW (MkLocTr px)))) -> MkSatDown (poTrans po leUV leVW) px))
                (MkLocEnt (\_ (MkSatDown leUV px) -> satDownIntro po (MkLocReidx MkChiRel (MkSatDown leUV (MkLocTr px)))))
        }

-- ---------------------------------------------------------------------------
-- 6. Concrete localic tripos instances
-- ---------------------------------------------------------------------------

-- | Trivial preorder on 'TriUnit'.
data UnitLE (u :: TriUnit) (v :: TriUnit) where
    MkUnitLE :: forall {u :: TriUnit} {v :: TriUnit}. UnitLE u v

-- | Preorder witness for 'TriUnit'.
unitPreorder :: IsPreorder TriUnit UnitLE
unitPreorder = MkIsPreorder MkUnitLE (\_ _ -> MkUnitLE)

-- | The constructive @Set@ tripos (localic tripos over 'TriUnit').
setPropTripos :: Tripos (LocProp TriUnit) (LocEnt TriUnit UnitLE) (LocMeetGraph TriUnit UnitLE) (LocImpGraph TriUnit UnitLE) (LocReidxGraph TriUnit UnitLE) (LocExistsGraph TriUnit UnitLE) (LocForallGraph TriUnit UnitLE) (LocTr TriUnit)
setPropTripos = localicTripos unitPreorder

-- | Order @False <= True@ on 'Bool' (3-element Sierpinski Heyting algebra).
data BoolLE (b1 :: Bool) (b2 :: Bool) where
    BoolLERefl :: forall {b :: Bool}. BoolLE b b
    BoolLEBottom :: forall {b :: Bool}. BoolLE False b

-- | Preorder witness for @(Bool, BoolLE)@.
boolOrderPreorder :: IsPreorder Bool BoolLE
boolOrderPreorder =
    MkIsPreorder
        BoolLERefl
        ( \e1 e2 -> case (e1, e2) of
            (BoolLERefl, e) -> e
            (e, BoolLERefl) -> e
            (BoolLEBottom, _) -> BoolLEBottom
        )

-- | The 3-valued Sierpinski Heyting tripos (genuinely non-Boolean).
sierpinskiTripos :: Tripos (LocProp Bool) (LocEnt Bool BoolLE) (LocMeetGraph Bool BoolLE) (LocImpGraph Bool BoolLE) (LocReidxGraph Bool BoolLE) (LocExistsGraph Bool BoolLE) (LocForallGraph Bool BoolLE) (LocTr Bool)
sierpinskiTripos = localicTripos boolOrderPreorder

-- | Middle truth value @{False}@ in the Sierpinski tripos.
data SierpMid (u :: TriUnit) (b :: Bool) where
    MkSierpMid :: forall {u :: TriUnit}. SierpMid u False

{- | The Sierpinski tripos is genuinely intuitionistic: double-negation
elimination fails for 'SierpMid' (@~~SierpMid <= SierpMid@ is uninhabited).
-}
sierpinskiNotBoolean ::
    LocEnt
        Bool
        BoolLE
        TriUnit
        UnitOk
        (LocImp Bool BoolLE TriUnit (LocImp Bool BoolLE TriUnit SierpMid (LocBot Bool TriUnit)) (LocBot Bool TriUnit))
        SierpMid ->
    Void
sierpinskiNotBoolean (MkLocEnt h) =
    let nnAtTrue :: SatDown Bool BoolLE (LocImp Bool BoolLE TriUnit (LocImp Bool BoolLE TriUnit SierpMid (LocBot Bool TriUnit)) (LocBot Bool TriUnit) MkTriUnit) True
        nnAtTrue =
            satDownIntro
                boolOrderPreorder
                ( MkLocImp
                    ( \_ (MkSatDown _ (MkLocImp negH)) ->
                        case negH BoolLEBottom (satDownIntro boolOrderPreorder MkSierpMid) of
                            MkSatDown _ b -> case b of {}
                    )
                )
     in case h MkUnitOk nnAtTrue of
            MkSatDown leTM MkSierpMid -> case leTM of {}

-- | Discrete preorder on any type @w@ via '(:~:)'.
discretePreorder :: forall (w :: Type). IsPreorder w (:~:)
discretePreorder = MkIsPreorder Refl (\Refl Refl -> Refl)

-- | The 4-element Boolean tripos over @(Bool, (:~:))@.
boolTripos :: Tripos (LocProp Bool) (LocEnt Bool (:~:)) (LocMeetGraph Bool (:~:)) (LocImpGraph Bool (:~:)) (LocReidxGraph Bool (:~:)) (LocExistsGraph Bool (:~:)) (LocForallGraph Bool (:~:)) (LocTr Bool)
boolTripos = localicTripos (discretePreorder @Bool)

-- | Standard ordering @n <= m@ on 'Nat' with erased reflexivity.
data NatLE (n :: Nat) (m :: Nat) where
    NatLERefl :: forall {n :: Nat}. NatLE n n
    NatLEZero :: forall {m :: Nat}. NatLE Zero m
    NatLESucc :: forall {n :: Nat} {m :: Nat}. NatLE n m -> NatLE (Succ n) (Succ m)

-- | Preorder witness for @(Nat, NatLE)@.
natLEPreorder :: IsPreorder Nat NatLE
natLEPreorder = MkIsPreorder NatLERefl natLETrans
  where
    natLETrans :: forall {a :: Nat} {b :: Nat} {c :: Nat}. NatLE a b -> NatLE b c -> NatLE a c
    natLETrans NatLERefl e = e
    natLETrans e NatLERefl = e
    natLETrans NatLEZero _ = NatLEZero
    natLETrans (NatLESucc e1) (NatLESucc e2) = NatLESucc (natLETrans e1 e2)

-- | The infinite @Nat@-chain localic Heyting tripos.
natChainTripos :: Tripos (LocProp Nat) (LocEnt Nat NatLE) (LocMeetGraph Nat NatLE) (LocImpGraph Nat NatLE) (LocReidxGraph Nat NatLE) (LocExistsGraph Nat NatLE) (LocForallGraph Nat NatLE) (LocTr Nat)
natChainTripos = localicTripos natLEPreorder

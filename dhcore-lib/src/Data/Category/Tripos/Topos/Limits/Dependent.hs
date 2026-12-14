{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Wall -Werror -Werror=incomplete-patterns #-}

{- | The general Tripos-to-Topos category @Set[P]@ over any 'Tripos':
tuple carriers and internal-logic combinators, partial equivalence relation
objects ('TriObj'), functional-relation morphisms ('TriMor'), the one-direction
morphism equality lemma ('triMorEqFromLeft'), identity, relational composition,
category laws ('triIdLeft', 'triIdRight', 'triAssoc', 'triCompCong'), finite
limits (terminal object, binary products, equalizers, pullbacks), and
monomorphisms.

See Note [Tripos-to-topos category Set[P]] and
Note [Extensional equality of SetFun via Beck-Chevalley].
-}
module Data.Category.Tripos.Topos.Limits.Dependent (
    -- * Tuple carriers, projections, and pullbacks in Set
    TriTriple (..),
    TripleOk (..),
    Proj12Rel (..),
    proj12SetFun,
    Proj23Rel (..),
    proj23SetFun,
    Proj13Rel (..),
    proj13SetFun,
    Proj21Rel (..),
    proj21SetFun,
    Proj32Rel (..),
    proj32SetFun,
    Swap23Rel (..),
    swap23SetFun,
    Swap12Rel (..),
    swap12SetFun,
    DiagFstRel (..),
    diagFstSetFun,
    DiagSndRel (..),
    diagSndSetFun,
    PairDupLRel (..),
    pairDupLSetFun,
    PairDupRRel (..),
    pairDupRSetFun,
    TriQuad (..),
    QuadOk (..),
    Q12Rel (..),
    q12SetFun,
    Q23Rel (..),
    q23SetFun,
    Q34Rel (..),
    q34SetFun,
    Q14Rel (..),
    q14SetFun,
    Q123Rel (..),
    q123SetFun,
    Q234Rel (..),
    q234SetFun,
    Q124Rel (..),
    q124SetFun,
    Q134Rel (..),
    q134SetFun,
    fstFstPullback,
    quadPbRight,
    quadPbLeft,

    -- * Internal-logic combinators on any Tripos
    SetFunExtEq (..),
    triExistsIdEq,
    triForallIdEq,
    triReidxExtEq,
    triExistsExtEq,
    triForallExtEq,
    triReidxCompExt,
    triReidxSquare,
    triExistsCompExt,
    triForallCompExt,
    triReidxMeetEq,
    triMeetL,
    triMeetR,
    triMeetIntro,
    triMeetCong,
    triMeetAssoc,

    -- * Existential packages
    Some1 (..),
    Some2 (..),
    Some3 (..),
    Some4 (..),

    -- * Objects, morphisms, and category laws of Set[P]
    TriObj (..),
    toStrictL,
    toStrictR,
    TriMor (..),
    TriMorEq,
    triMorEqRefl,
    triMorEqSym,
    triMorEqTrans,
    triMorEqFromLeft,
    idTriMor,
    TriCompSpec (..),
    SomeTriComp,
    triCompTot,
    compTriMor,
    triCompCong,
    triIdLeft,
    triIdRight,
    triAssoc,

    -- * Finite limits: terminal object
    TriUnit (..),
    UnitSecRel (..),
    unitSecSetFun,
    triEntReidxTop,
    triTermObj,
    triBangTot,
    triBangMor,
    triBangUnique,

    -- * Finite limits: binary products
    PPFstRel (..),
    ppFstSetFun,
    PPSndRel (..),
    ppSndSetFun,
    TripPairFstRel (..),
    tripPairFstSetFun,
    TripPairSndRel (..),
    tripPairSndSetFun,
    TriProdEqSpec (..),
    SomeTriProdEq,
    triProdObjTot,
    triProdObj,
    PFstXRel (..),
    pFstXSetFun,
    PFstYRel (..),
    pFstYSetFun,
    TriFstSpec (..),
    SomeTriFst,
    triFstTot,
    triFstMor,
    PSndXRel (..),
    pSndXSetFun,
    PSndYRel (..),
    pSndYSetFun,
    TriSndSpec (..),
    SomeTriSnd,
    triSndTot,
    triSndMor,
    PairFRel (..),
    pairFSetFun,
    PairGRel (..),
    pairGSetFun,
    TriPairMorSpec (..),
    SomeTriPairMor,
    triPairMorTot,
    triPairMor,
    triProdBeta1,
    triProdBeta2,
    triProdUnique,

    -- * Finite limits: equalizers
    TriEqObjSpec (..),
    SomeTriEqObj,
    triEqObjTot,
    triEqObj,
    triEqInclMor,
    triEqForks,
    triEqFactorMor,
    triEqBeta,
    triEqUnique,

    -- * Finite limits: pullbacks
    triPbObj,
    triPbP1Mor,
    triPbP2Mor,
    triPbSquare,
    triPbFactorMor,
    triPbBeta1,
    triPbBeta2,
    triPbUnique,
    withTriPb,

    -- * Monomorphisms and constructive injectivity
    TriIsMono (..),
    TriIsInj,
    triEqInclIsMono,
    triInjToMono,
    triMonoToInj,
) where

import Data.Category.Tripos.Dependent
import Data.Kind (Type)
import Data.Type.Equality.Dependent ((:~:) (Refl))

{- Note [Tripos-to-topos category Set[P]]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Given any 'Tripos' @P@ (Hyland, Johnstone, and Pitts 1980; Pitts 2002,
section 2.3; van Oosten 2008, section 2.3), the topos @Set[P]@ has:

  * Objects ('TriObj'): domain-witnessed carriers @(x, okX)@ equipped with a
    @P@-valued partial equivalence relation @eqX :: TPred prop (TriPair x x)@
    satisfying symmetry ('toSym') and transitivity ('toTrans').
  * Morphisms ('TriMor'): functional relations @relF :: TPred prop (TriPair x y)@
    that are strict ('tmStrictL', 'tmStrictR'), extensional ('tmExtL',
    'tmExtR'), single-valued ('tmSingleVal'), and total ('tmTotal').
  * Morphism equality ('TriMorEq'): bi-entailment in @P(X x Y)@. By
    'triMorEqFromLeft' (van Oosten Proposition 2.1.2), one entailment
    @relF |- relG@ between valid functional relations implies @relG |- relF@.
  * Composition ('TriCompSpec'): @exists_{pi13} (pi12* f /\ pi23* g)@ over
    'TriTriple'. Because 'SomeTriComp' holds only the first-order graph
    'TriCompSpec' with no arrow fields mentioning its existential predicate,
    it is strictly positive; 'compTriMor' separately proves 'TriMor' validity.
  * Associativity ('triAssoc') follows from Beck-Chevalley ('trBCExists') and
    Frobenius reciprocity ('triposFrobenius') on the two canonical 'TriQuad'
    pullback squares ('quadPbRight', 'quadPbLeft').
-}

{- Note [Extensional equality of SetFun via Beck-Chevalley]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
In an abstract 'Tripos', two 'SetFun' relations @f, g : (i, okI) -> (j, okJ)@
that are extensionally equivalent ('SetFunExtEq') can have distinct GADT
representations (for example, @Proj12Rel . Q123Rel@ versus @Q12Rel@).

Constructing the pullback square @(id_j, g; f, id_i)@ (whose commuting and
filling laws follow directly from 'SetFunExtEq') and applying 'trBCExists'
yields @f* phi <=> g* phi@ ('triReidxExtEq') in every 'Tripos', and hence
@exists_f phi <=> exists_g phi@ and @forall_f phi <=> forall_g phi@ by
uniqueness of adjoints. Combining this with 'trReidxComp' gives one-step
composite reindexing ('triReidxCompExt') for any commuting triangle in @Set@.
-}

-- ---------------------------------------------------------------------------
-- 1. Tuple carriers, projections, and pullbacks in Set
-- ---------------------------------------------------------------------------

-- | 3-tuple carrier in @Set@.
data TriTriple (a :: Type) (b :: Type) (c :: Type) where
    MkTriTriple :: forall (a :: Type) (b :: Type) (c :: Type). a -> b -> c -> TriTriple a b c

-- | Domain witness for 'TriTriple'.
data TripleOk (a :: Type) (b :: Type) (c :: Type) (okA :: a -> Type) (okB :: b -> Type) (okC :: c -> Type) (t :: TriTriple a b c) where
    MkTripleOk ::
        forall {a :: Type} {b :: Type} {c :: Type} {okA :: a -> Type} {okB :: b -> Type} {okC :: c -> Type} {u :: a} {v :: b} {w :: c}.
        okA u ->
        okB v ->
        okC w ->
        TripleOk a b c okA okB okC (MkTriTriple u v w)

-- | Projection @(u, v, w) |-> (u, v)@.
data Proj12Rel (a :: Type) (b :: Type) (c :: Type) (t :: TriTriple a b c) (p :: TriPair a b) where
    MkProj12Rel :: forall {a :: Type} {b :: Type} {c :: Type} {u :: a} {v :: b} {w :: c}. Proj12Rel a b c (MkTriTriple u v w) (MkTriPair u v)

-- | 'SetFun' for 'Proj12Rel'.
proj12SetFun ::
    forall (a :: Type) (b :: Type) (c :: Type) (okA :: a -> Type) (okB :: b -> Type) (okC :: c -> Type).
    SetFun (TriTriple a b c) (TriPair a b) (TripleOk a b c okA okB okC) (PairOk a b okA okB) (Proj12Rel a b c)
proj12SetFun =
    MkSetFun
        { sfTotal = \(MkTripleOk oa ob _) -> MkSomeRelOut (MkPairOk oa ob) MkProj12Rel
        , sfFun = \_ MkProj12Rel MkProj12Rel -> Refl
        , sfCodOk = \(MkTripleOk oa ob _) MkProj12Rel -> MkPairOk oa ob
        }

-- | Projection @(u, v, w) |-> (v, w)@.
data Proj23Rel (a :: Type) (b :: Type) (c :: Type) (t :: TriTriple a b c) (p :: TriPair b c) where
    MkProj23Rel :: forall {a :: Type} {b :: Type} {c :: Type} {u :: a} {v :: b} {w :: c}. Proj23Rel a b c (MkTriTriple u v w) (MkTriPair v w)

-- | 'SetFun' for 'Proj23Rel'.
proj23SetFun ::
    forall (a :: Type) (b :: Type) (c :: Type) (okA :: a -> Type) (okB :: b -> Type) (okC :: c -> Type).
    SetFun (TriTriple a b c) (TriPair b c) (TripleOk a b c okA okB okC) (PairOk b c okB okC) (Proj23Rel a b c)
proj23SetFun =
    MkSetFun
        { sfTotal = \(MkTripleOk _ ob oc) -> MkSomeRelOut (MkPairOk ob oc) MkProj23Rel
        , sfFun = \_ MkProj23Rel MkProj23Rel -> Refl
        , sfCodOk = \(MkTripleOk _ ob oc) MkProj23Rel -> MkPairOk ob oc
        }

-- | Projection @(u, v, w) |-> (u, w)@.
data Proj13Rel (a :: Type) (b :: Type) (c :: Type) (t :: TriTriple a b c) (p :: TriPair a c) where
    MkProj13Rel :: forall {a :: Type} {b :: Type} {c :: Type} {u :: a} {v :: b} {w :: c}. Proj13Rel a b c (MkTriTriple u v w) (MkTriPair u w)

-- | 'SetFun' for 'Proj13Rel'.
proj13SetFun ::
    forall (a :: Type) (b :: Type) (c :: Type) (okA :: a -> Type) (okB :: b -> Type) (okC :: c -> Type).
    SetFun (TriTriple a b c) (TriPair a c) (TripleOk a b c okA okB okC) (PairOk a c okA okC) (Proj13Rel a b c)
proj13SetFun =
    MkSetFun
        { sfTotal = \(MkTripleOk oa _ oc) -> MkSomeRelOut (MkPairOk oa oc) MkProj13Rel
        , sfFun = \_ MkProj13Rel MkProj13Rel -> Refl
        , sfCodOk = \(MkTripleOk oa _ oc) MkProj13Rel -> MkPairOk oa oc
        }

-- | Projection @(u, v, w) |-> (v, u)@.
data Proj21Rel (a :: Type) (b :: Type) (c :: Type) (t :: TriTriple a b c) (p :: TriPair b a) where
    MkProj21Rel :: forall {a :: Type} {b :: Type} {c :: Type} {u :: a} {v :: b} {w :: c}. Proj21Rel a b c (MkTriTriple u v w) (MkTriPair v u)

-- | 'SetFun' for 'Proj21Rel'.
proj21SetFun ::
    forall (a :: Type) (b :: Type) (c :: Type) (okA :: a -> Type) (okB :: b -> Type) (okC :: c -> Type).
    SetFun (TriTriple a b c) (TriPair b a) (TripleOk a b c okA okB okC) (PairOk b a okB okA) (Proj21Rel a b c)
proj21SetFun =
    MkSetFun
        { sfTotal = \(MkTripleOk oa ob _) -> MkSomeRelOut (MkPairOk ob oa) MkProj21Rel
        , sfFun = \_ MkProj21Rel MkProj21Rel -> Refl
        , sfCodOk = \(MkTripleOk oa ob _) MkProj21Rel -> MkPairOk ob oa
        }

-- | Projection @(u, v, w) |-> (w, v)@.
data Proj32Rel (a :: Type) (b :: Type) (c :: Type) (t :: TriTriple a b c) (p :: TriPair c b) where
    MkProj32Rel :: forall {a :: Type} {b :: Type} {c :: Type} {u :: a} {v :: b} {w :: c}. Proj32Rel a b c (MkTriTriple u v w) (MkTriPair w v)

-- | 'SetFun' for 'Proj32Rel'.
proj32SetFun ::
    forall (a :: Type) (b :: Type) (c :: Type) (okA :: a -> Type) (okB :: b -> Type) (okC :: c -> Type).
    SetFun (TriTriple a b c) (TriPair c b) (TripleOk a b c okA okB okC) (PairOk c b okC okB) (Proj32Rel a b c)
proj32SetFun =
    MkSetFun
        { sfTotal = \(MkTripleOk _ ob oc) -> MkSomeRelOut (MkPairOk oc ob) MkProj32Rel
        , sfFun = \_ MkProj32Rel MkProj32Rel -> Refl
        , sfCodOk = \(MkTripleOk _ ob oc) MkProj32Rel -> MkPairOk oc ob
        }

-- | Swap of the second and third components: @(u, v, w) |-> (u, w, v)@.
data Swap23Rel (a :: Type) (b :: Type) (c :: Type) (t1 :: TriTriple a b c) (t2 :: TriTriple a c b) where
    MkSwap23Rel :: forall {a :: Type} {b :: Type} {c :: Type} {u :: a} {v :: b} {w :: c}. Swap23Rel a b c (MkTriTriple u v w) (MkTriTriple u w v)

-- | 'SetFun' for 'Swap23Rel'.
swap23SetFun ::
    forall (a :: Type) (b :: Type) (c :: Type) (okA :: a -> Type) (okB :: b -> Type) (okC :: c -> Type).
    SetFun (TriTriple a b c) (TriTriple a c b) (TripleOk a b c okA okB okC) (TripleOk a c b okA okC okB) (Swap23Rel a b c)
swap23SetFun =
    MkSetFun
        { sfTotal = \(MkTripleOk oa ob oc) -> MkSomeRelOut (MkTripleOk oa oc ob) MkSwap23Rel
        , sfFun = \_ MkSwap23Rel MkSwap23Rel -> Refl
        , sfCodOk = \(MkTripleOk oa ob oc) MkSwap23Rel -> MkTripleOk oa oc ob
        }

-- | Swap of the first and second components of a triple: @(u, v, w) |-> (v, u, w)@.
data Swap12Rel (a :: Type) (b :: Type) (c :: Type) (t1 :: TriTriple a b c) (t2 :: TriTriple b a c) where
    MkSwap12Rel :: forall {a :: Type} {b :: Type} {c :: Type} {u :: a} {v :: b} {w :: c}. Swap12Rel a b c (MkTriTriple u v w) (MkTriTriple v u w)

-- | 'SetFun' for 'Swap12Rel'.
swap12SetFun ::
    forall (a :: Type) (b :: Type) (c :: Type) (okA :: a -> Type) (okB :: b -> Type) (okC :: c -> Type).
    SetFun (TriTriple a b c) (TriTriple b a c) (TripleOk a b c okA okB okC) (TripleOk b a c okB okA okC) (Swap12Rel a b c)
swap12SetFun =
    MkSetFun
        { sfTotal = \(MkTripleOk oa ob oc) -> MkSomeRelOut (MkTripleOk ob oa oc) MkSwap12Rel
        , sfFun = \_ MkSwap12Rel MkSwap12Rel -> Refl
        , sfCodOk = \(MkTripleOk oa ob oc) MkSwap12Rel -> MkTripleOk ob oa oc
        }

-- | First-component diagonal @(u, v) |-> (u, u)@.
data DiagFstRel (a :: Type) (b :: Type) (p :: TriPair a b) (q :: TriPair a a) where
    MkDiagFstRel :: forall {a :: Type} {b :: Type} {u :: a} {v :: b}. DiagFstRel a b (MkTriPair u v) (MkTriPair u u)

-- | 'SetFun' for 'DiagFstRel'.
diagFstSetFun ::
    forall (a :: Type) (b :: Type) (okA :: a -> Type) (okB :: b -> Type).
    SetFun (TriPair a b) (TriPair a a) (PairOk a b okA okB) (PairOk a a okA okA) (DiagFstRel a b)
diagFstSetFun =
    MkSetFun
        { sfTotal = \(MkPairOk oa _) -> MkSomeRelOut (MkPairOk oa oa) MkDiagFstRel
        , sfFun = \_ MkDiagFstRel MkDiagFstRel -> Refl
        , sfCodOk = \(MkPairOk oa _) MkDiagFstRel -> MkPairOk oa oa
        }

-- | Second-component diagonal @(u, v) |-> (v, v)@.
data DiagSndRel (a :: Type) (b :: Type) (p :: TriPair a b) (q :: TriPair b b) where
    MkDiagSndRel :: forall {a :: Type} {b :: Type} {u :: a} {v :: b}. DiagSndRel a b (MkTriPair u v) (MkTriPair v v)

-- | 'SetFun' for 'DiagSndRel'.
diagSndSetFun ::
    forall (a :: Type) (b :: Type) (okA :: a -> Type) (okB :: b -> Type).
    SetFun (TriPair a b) (TriPair b b) (PairOk a b okA okB) (PairOk b b okB okB) (DiagSndRel a b)
diagSndSetFun =
    MkSetFun
        { sfTotal = \(MkPairOk _ ob) -> MkSomeRelOut (MkPairOk ob ob) MkDiagSndRel
        , sfFun = \_ MkDiagSndRel MkDiagSndRel -> Refl
        , sfCodOk = \(MkPairOk _ ob) MkDiagSndRel -> MkPairOk ob ob
        }

-- | Duplicate the first component to the right: @(u, v) |-> (u, v, u)@.
data PairDupLRel (a :: Type) (b :: Type) (p :: TriPair a b) (t :: TriTriple a b a) where
    MkPairDupLRel :: forall {a :: Type} {b :: Type} {u :: a} {v :: b}. PairDupLRel a b (MkTriPair u v) (MkTriTriple u v u)

-- | 'SetFun' for 'PairDupLRel'.
pairDupLSetFun ::
    forall (a :: Type) (b :: Type) (okA :: a -> Type) (okB :: b -> Type).
    SetFun (TriPair a b) (TriTriple a b a) (PairOk a b okA okB) (TripleOk a b a okA okB okA) (PairDupLRel a b)
pairDupLSetFun =
    MkSetFun
        { sfTotal = \(MkPairOk oa ob) -> MkSomeRelOut (MkTripleOk oa ob oa) MkPairDupLRel
        , sfFun = \_ MkPairDupLRel MkPairDupLRel -> Refl
        , sfCodOk = \(MkPairOk oa ob) MkPairDupLRel -> MkTripleOk oa ob oa
        }

-- | Duplicate the second component to the left: @(u, v) |-> (v, u, v)@.
data PairDupRRel (a :: Type) (b :: Type) (p :: TriPair a b) (t :: TriTriple b a b) where
    MkPairDupRRel :: forall {a :: Type} {b :: Type} {u :: a} {v :: b}. PairDupRRel a b (MkTriPair u v) (MkTriTriple v u v)

-- | 'SetFun' for 'PairDupRRel'.
pairDupRSetFun ::
    forall (a :: Type) (b :: Type) (okA :: a -> Type) (okB :: b -> Type).
    SetFun (TriPair a b) (TriTriple b a b) (PairOk a b okA okB) (TripleOk b a b okB okA okB) (PairDupRRel a b)
pairDupRSetFun =
    MkSetFun
        { sfTotal = \(MkPairOk oa ob) -> MkSomeRelOut (MkTripleOk ob oa ob) MkPairDupRRel
        , sfFun = \_ MkPairDupRRel MkPairDupRRel -> Refl
        , sfCodOk = \(MkPairOk oa ob) MkPairDupRRel -> MkTripleOk ob oa ob
        }

-- | 4-tuple carrier in @Set@ for associativity and extensionality pullbacks.
data TriQuad (a :: Type) (b :: Type) (c :: Type) (d :: Type) where
    MkTriQuad :: forall (a :: Type) (b :: Type) (c :: Type) (d :: Type). a -> b -> c -> d -> TriQuad a b c d

-- | Domain witness for 'TriQuad'.
data QuadOk (a :: Type) (b :: Type) (c :: Type) (d :: Type) (okA :: a -> Type) (okB :: b -> Type) (okC :: c -> Type) (okD :: d -> Type) (q :: TriQuad a b c d) where
    MkQuadOk ::
        forall {a :: Type} {b :: Type} {c :: Type} {d :: Type} {okA :: a -> Type} {okB :: b -> Type} {okC :: c -> Type} {okD :: d -> Type} {u :: a} {v :: b} {w :: c} {z :: d}.
        okA u ->
        okB v ->
        okC w ->
        okD z ->
        QuadOk a b c d okA okB okC okD (MkTriQuad u v w z)

-- | Projection @(u, v, w, z) |-> (u, v)@.
data Q12Rel (a :: Type) (b :: Type) (c :: Type) (d :: Type) (q :: TriQuad a b c d) (p :: TriPair a b) where
    MkQ12Rel :: forall {a :: Type} {b :: Type} {c :: Type} {d :: Type} {u :: a} {v :: b} {w :: c} {z :: d}. Q12Rel a b c d (MkTriQuad u v w z) (MkTriPair u v)

-- | 'SetFun' for 'Q12Rel'.
q12SetFun ::
    forall (a :: Type) (b :: Type) (c :: Type) (d :: Type) (okA :: a -> Type) (okB :: b -> Type) (okC :: c -> Type) (okD :: d -> Type).
    SetFun (TriQuad a b c d) (TriPair a b) (QuadOk a b c d okA okB okC okD) (PairOk a b okA okB) (Q12Rel a b c d)
q12SetFun =
    MkSetFun
        { sfTotal = \(MkQuadOk oa ob _ _) -> MkSomeRelOut (MkPairOk oa ob) MkQ12Rel
        , sfFun = \_ MkQ12Rel MkQ12Rel -> Refl
        , sfCodOk = \(MkQuadOk oa ob _ _) MkQ12Rel -> MkPairOk oa ob
        }

-- | Projection @(u, v, w, z) |-> (v, w)@.
data Q23Rel (a :: Type) (b :: Type) (c :: Type) (d :: Type) (q :: TriQuad a b c d) (p :: TriPair b c) where
    MkQ23Rel :: forall {a :: Type} {b :: Type} {c :: Type} {d :: Type} {u :: a} {v :: b} {w :: c} {z :: d}. Q23Rel a b c d (MkTriQuad u v w z) (MkTriPair v w)

-- | 'SetFun' for 'Q23Rel'.
q23SetFun ::
    forall (a :: Type) (b :: Type) (c :: Type) (d :: Type) (okA :: a -> Type) (okB :: b -> Type) (okC :: c -> Type) (okD :: d -> Type).
    SetFun (TriQuad a b c d) (TriPair b c) (QuadOk a b c d okA okB okC okD) (PairOk b c okB okC) (Q23Rel a b c d)
q23SetFun =
    MkSetFun
        { sfTotal = \(MkQuadOk _ ob oc _) -> MkSomeRelOut (MkPairOk ob oc) MkQ23Rel
        , sfFun = \_ MkQ23Rel MkQ23Rel -> Refl
        , sfCodOk = \(MkQuadOk _ ob oc _) MkQ23Rel -> MkPairOk ob oc
        }

-- | Projection @(u, v, w, z) |-> (w, z)@.
data Q34Rel (a :: Type) (b :: Type) (c :: Type) (d :: Type) (q :: TriQuad a b c d) (p :: TriPair c d) where
    MkQ34Rel :: forall {a :: Type} {b :: Type} {c :: Type} {d :: Type} {u :: a} {v :: b} {w :: c} {z :: d}. Q34Rel a b c d (MkTriQuad u v w z) (MkTriPair w z)

-- | 'SetFun' for 'Q34Rel'.
q34SetFun ::
    forall (a :: Type) (b :: Type) (c :: Type) (d :: Type) (okA :: a -> Type) (okB :: b -> Type) (okC :: c -> Type) (okD :: d -> Type).
    SetFun (TriQuad a b c d) (TriPair c d) (QuadOk a b c d okA okB okC okD) (PairOk c d okC okD) (Q34Rel a b c d)
q34SetFun =
    MkSetFun
        { sfTotal = \(MkQuadOk _ _ oc od) -> MkSomeRelOut (MkPairOk oc od) MkQ34Rel
        , sfFun = \_ MkQ34Rel MkQ34Rel -> Refl
        , sfCodOk = \(MkQuadOk _ _ oc od) MkQ34Rel -> MkPairOk oc od
        }

-- | Projection @(u, v, w, z) |-> (u, z)@.
data Q14Rel (a :: Type) (b :: Type) (c :: Type) (d :: Type) (q :: TriQuad a b c d) (p :: TriPair a d) where
    MkQ14Rel :: forall {a :: Type} {b :: Type} {c :: Type} {d :: Type} {u :: a} {v :: b} {w :: c} {z :: d}. Q14Rel a b c d (MkTriQuad u v w z) (MkTriPair u z)

-- | 'SetFun' for 'Q14Rel'.
q14SetFun ::
    forall (a :: Type) (b :: Type) (c :: Type) (d :: Type) (okA :: a -> Type) (okB :: b -> Type) (okC :: c -> Type) (okD :: d -> Type).
    SetFun (TriQuad a b c d) (TriPair a d) (QuadOk a b c d okA okB okC okD) (PairOk a d okA okD) (Q14Rel a b c d)
q14SetFun =
    MkSetFun
        { sfTotal = \(MkQuadOk oa _ _ od) -> MkSomeRelOut (MkPairOk oa od) MkQ14Rel
        , sfFun = \_ MkQ14Rel MkQ14Rel -> Refl
        , sfCodOk = \(MkQuadOk oa _ _ od) MkQ14Rel -> MkPairOk oa od
        }

-- | Projection @(u, v, w, z) |-> (u, v, w)@.
data Q123Rel (a :: Type) (b :: Type) (c :: Type) (d :: Type) (q :: TriQuad a b c d) (t :: TriTriple a b c) where
    MkQ123Rel :: forall {a :: Type} {b :: Type} {c :: Type} {d :: Type} {u :: a} {v :: b} {w :: c} {z :: d}. Q123Rel a b c d (MkTriQuad u v w z) (MkTriTriple u v w)

-- | 'SetFun' for 'Q123Rel'.
q123SetFun ::
    forall (a :: Type) (b :: Type) (c :: Type) (d :: Type) (okA :: a -> Type) (okB :: b -> Type) (okC :: c -> Type) (okD :: d -> Type).
    SetFun (TriQuad a b c d) (TriTriple a b c) (QuadOk a b c d okA okB okC okD) (TripleOk a b c okA okB okC) (Q123Rel a b c d)
q123SetFun =
    MkSetFun
        { sfTotal = \(MkQuadOk oa ob oc _) -> MkSomeRelOut (MkTripleOk oa ob oc) MkQ123Rel
        , sfFun = \_ MkQ123Rel MkQ123Rel -> Refl
        , sfCodOk = \(MkQuadOk oa ob oc _) MkQ123Rel -> MkTripleOk oa ob oc
        }

-- | Projection @(u, v, w, z) |-> (v, w, z)@.
data Q234Rel (a :: Type) (b :: Type) (c :: Type) (d :: Type) (q :: TriQuad a b c d) (t :: TriTriple b c d) where
    MkQ234Rel :: forall {a :: Type} {b :: Type} {c :: Type} {d :: Type} {u :: a} {v :: b} {w :: c} {z :: d}. Q234Rel a b c d (MkTriQuad u v w z) (MkTriTriple v w z)

-- | 'SetFun' for 'Q234Rel'.
q234SetFun ::
    forall (a :: Type) (b :: Type) (c :: Type) (d :: Type) (okA :: a -> Type) (okB :: b -> Type) (okC :: c -> Type) (okD :: d -> Type).
    SetFun (TriQuad a b c d) (TriTriple b c d) (QuadOk a b c d okA okB okC okD) (TripleOk b c d okB okC okD) (Q234Rel a b c d)
q234SetFun =
    MkSetFun
        { sfTotal = \(MkQuadOk _ ob oc od) -> MkSomeRelOut (MkTripleOk ob oc od) MkQ234Rel
        , sfFun = \_ MkQ234Rel MkQ234Rel -> Refl
        , sfCodOk = \(MkQuadOk _ ob oc od) MkQ234Rel -> MkTripleOk ob oc od
        }

-- | Projection @(u, v, w, z) |-> (u, v, z)@.
data Q124Rel (a :: Type) (b :: Type) (c :: Type) (d :: Type) (q :: TriQuad a b c d) (t :: TriTriple a b d) where
    MkQ124Rel :: forall {a :: Type} {b :: Type} {c :: Type} {d :: Type} {u :: a} {v :: b} {w :: c} {z :: d}. Q124Rel a b c d (MkTriQuad u v w z) (MkTriTriple u v z)

-- | 'SetFun' for 'Q124Rel'.
q124SetFun ::
    forall (a :: Type) (b :: Type) (c :: Type) (d :: Type) (okA :: a -> Type) (okB :: b -> Type) (okC :: c -> Type) (okD :: d -> Type).
    SetFun (TriQuad a b c d) (TriTriple a b d) (QuadOk a b c d okA okB okC okD) (TripleOk a b d okA okB okD) (Q124Rel a b c d)
q124SetFun =
    MkSetFun
        { sfTotal = \(MkQuadOk oa ob _ od) -> MkSomeRelOut (MkTripleOk oa ob od) MkQ124Rel
        , sfFun = \_ MkQ124Rel MkQ124Rel -> Refl
        , sfCodOk = \(MkQuadOk oa ob _ od) MkQ124Rel -> MkTripleOk oa ob od
        }

-- | Projection @(u, v, w, z) |-> (u, w, z)@.
data Q134Rel (a :: Type) (b :: Type) (c :: Type) (d :: Type) (q :: TriQuad a b c d) (t :: TriTriple a c d) where
    MkQ134Rel :: forall {a :: Type} {b :: Type} {c :: Type} {d :: Type} {u :: a} {v :: b} {w :: c} {z :: d}. Q134Rel a b c d (MkTriQuad u v w z) (MkTriTriple u w z)

-- | 'SetFun' for 'Q134Rel'.
q134SetFun ::
    forall (a :: Type) (b :: Type) (c :: Type) (d :: Type) (okA :: a -> Type) (okB :: b -> Type) (okC :: c -> Type) (okD :: d -> Type).
    SetFun (TriQuad a b c d) (TriTriple a c d) (QuadOk a b c d okA okB okC okD) (TripleOk a c d okA okC okD) (Q134Rel a b c d)
q134SetFun =
    MkSetFun
        { sfTotal = \(MkQuadOk oa _ oc od) -> MkSomeRelOut (MkTripleOk oa oc od) MkQ134Rel
        , sfFun = \_ MkQ134Rel MkQ134Rel -> Refl
        , sfCodOk = \(MkQuadOk oa _ oc od) MkQ134Rel -> MkTripleOk oa oc od
        }

-- | Pullback square of @Fst : X x Y -> X@ along @Fst : X x Z -> X@ via 'TriTriple'.
fstFstPullback ::
    forall (x :: Type) (y :: Type) (z :: Type) (okX :: x -> Type) (okY :: y -> Type) (okZ :: z -> Type).
    SetPullback
        (TriPair x y)
        (TriPair x z)
        x
        (TriTriple x z y)
        (PairOk x y okX okY)
        (PairOk x z okX okZ)
        okX
        (TripleOk x z y okX okZ okY)
        (FstRel x y)
        (FstRel x z)
        (Proj13Rel x z y)
        (Proj12Rel x z y)
fstFstPullback =
    MkSetPullback
        { spF = fstSetFun
        , spG = fstSetFun
        , spP1 = proj13SetFun
        , spP2 = proj12SetFun
        , spComm = \_ MkProj13Rel MkProj12Rel MkFstRel MkFstRel -> Refl
        , spFill = \(MkPairOk ox oy) (MkPairOk _ oz) MkFstRel MkFstRel ->
            MkSomePbWitness (MkTripleOk ox oz oy) MkProj13Rel MkProj12Rel
        }

-- | Right associativity pullback square: @Proj13 : Y x Z x W -> Y x W@ along @Proj23 : X x Y x W -> Y x W@.
quadPbRight ::
    forall (x :: Type) (y :: Type) (z :: Type) (w :: Type) (okX :: x -> Type) (okY :: y -> Type) (okZ :: z -> Type) (okW :: w -> Type).
    SetPullback
        (TriTriple y z w)
        (TriTriple x y w)
        (TriPair y w)
        (TriQuad x y z w)
        (TripleOk y z w okY okZ okW)
        (TripleOk x y w okX okY okW)
        (PairOk y w okY okW)
        (QuadOk x y z w okX okY okZ okW)
        (Proj13Rel y z w)
        (Proj23Rel x y w)
        (Q234Rel x y z w)
        (Q124Rel x y z w)
quadPbRight =
    MkSetPullback
        { spF = proj13SetFun
        , spG = proj23SetFun
        , spP1 = q234SetFun
        , spP2 = q124SetFun
        , spComm = \_ MkQ234Rel MkQ124Rel MkProj13Rel MkProj23Rel -> Refl
        , spFill = \(MkTripleOk oy oz ow) (MkTripleOk ox _ _) MkProj13Rel MkProj23Rel ->
            MkSomePbWitness (MkQuadOk ox oy oz ow) MkQ234Rel MkQ124Rel
        }

-- | Left associativity pullback square: @Proj13 : X x Y x Z -> X x Z@ along @Proj12 : X x Z x W -> X x Z@.
quadPbLeft ::
    forall (x :: Type) (y :: Type) (z :: Type) (w :: Type) (okX :: x -> Type) (okY :: y -> Type) (okZ :: z -> Type) (okW :: w -> Type).
    SetPullback
        (TriTriple x y z)
        (TriTriple x z w)
        (TriPair x z)
        (TriQuad x y z w)
        (TripleOk x y z okX okY okZ)
        (TripleOk x z w okX okZ okW)
        (PairOk x z okX okZ)
        (QuadOk x y z w okX okY okZ okW)
        (Proj13Rel x y z)
        (Proj12Rel x z w)
        (Q123Rel x y z w)
        (Q134Rel x y z w)
quadPbLeft =
    MkSetPullback
        { spF = proj13SetFun
        , spG = proj12SetFun
        , spP1 = q123SetFun
        , spP2 = q134SetFun
        , spComm = \_ MkQ123Rel MkQ134Rel MkProj13Rel MkProj12Rel -> Refl
        , spFill = \(MkTripleOk ox oy oz) (MkTripleOk _ _ ow) MkProj13Rel MkProj12Rel ->
            MkSomePbWitness (MkQuadOk ox oy oz ow) MkQ123Rel MkQ134Rel
        }

-- ---------------------------------------------------------------------------
-- 2. Internal-logic combinators on any Tripos
-- ---------------------------------------------------------------------------

-- | Extensional equivalence of two 'SetFun' relations @f, g : (i, okI) -> (j, okJ)@.
type SetFunExtEq ::
    forall (i :: Type) (j :: Type) ->
    (i -> Type) ->
    (i -> j -> Type) ->
    (i -> j -> Type) ->
    Type
data SetFunExtEq i j okI f g where
    MkSetFunExtEq ::
        forall (i :: Type) (j :: Type) (okI :: i -> Type) (f :: i -> j -> Type) (g :: i -> j -> Type).
        { sfExtFwd :: forall {x :: i} {y :: j}. okI x -> f x y -> g x y
        , sfExtBwd :: forall {x :: i} {y :: j}. okI x -> g x y -> f x y
        } ->
        SetFunExtEq i j okI f g

-- | @exists_id phi <=> phi@ in any 'Tripos'.
triExistsIdEq ::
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
        {okI :: i -> Type}
        {phi :: TPred prop i}
        {exPhi :: TPred prop i}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    exR i i okI okI (IdRel i) phi exPhi ->
    PreEquiv (ent i okI) exPhi phi
triExistsIdEq tp eId =
    let hp = trFiber tp @i @okI
        idF = idSetFun @i @okI
     in case (trReidxTot tp @i @i @okI @okI @(IdRel i) @phi idF, trReidxTot tp @i @i @okI @okI @(IdRel i) @exPhi idF) of
            (MkSomeTriposPred rPhi, MkSomeTriposPred rEx) ->
                MkPreEquiv
                    (trExistsAdjBwd tp idF eId rPhi (preBwd (trReidxId tp rPhi)))
                    (hpTrans hp (trExistsAdjFwd tp idF eId rEx (hpRefl hp MkAllOk)) (preFwd (trReidxId tp rEx)))

-- | @forall_id phi <=> phi@ in any 'Tripos'.
triForallIdEq ::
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
        {okI :: i -> Type}
        {phi :: TPred prop i}
        {allPhi :: TPred prop i}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    allR i i okI okI (IdRel i) phi allPhi ->
    PreEquiv (ent i okI) allPhi phi
triForallIdEq tp aId =
    let hp = trFiber tp @i @okI
        idF = idSetFun @i @okI
     in case (trReidxTot tp @i @i @okI @okI @(IdRel i) @phi idF, trReidxTot tp @i @i @okI @okI @(IdRel i) @allPhi idF) of
            (MkSomeTriposPred rPhi, MkSomeTriposPred rAll) ->
                MkPreEquiv
                    (hpTrans hp (preBwd (trReidxId tp rAll)) (trForallAdjFwd tp idF aId rAll (hpRefl hp MkAllOk)))
                    (trForallAdjBwd tp idF aId rPhi (preFwd (trReidxId tp rPhi)))

{- | Extensionally equal 'SetFun' morphisms induce bi-entailing reindexings
in any 'Tripos'. See Note [Extensional equality of SetFun via Beck-Chevalley].
-}
triReidxExtEq ::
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
        {g :: i -> j -> Type}
        {phi :: TPred prop j}
        {fPhi :: TPred prop i}
        {gPhi :: TPred prop i}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    SetFun i j okI okJ f ->
    SetFun i j okI okJ g ->
    SetFunExtEq i j okI f g ->
    reidxR i j okI okJ f phi fPhi ->
    reidxR i j okI okJ g phi gPhi ->
    PreEquiv (ent i okI) fPhi gPhi
triReidxExtEq tp sf sg ext rF rG =
    let hpI = trFiber tp @i @okI
        idI = idSetFun @i @okI
        idJ = idSetFun @j @okJ
        pb :: SetPullback j i j i okJ okI okJ okI (IdRel j) g f (IdRel i)
        pb =
            MkSetPullback
                { spF = idJ
                , spG = sg
                , spP1 = sf
                , spP2 = idI
                , spComm = \oi fiu MkIdRel MkIdRel giw -> sfFun sf oi fiu (sfExtBwd ext oi giw)
                , spFill = \_ oi MkIdRel giv -> MkSomePbWitness oi (sfExtBwd ext oi giv) MkIdRel
                }
     in case (trExistsTot tp @i @i @okI @okI @(IdRel i) @fPhi idI, trExistsTot tp @j @j @okJ @okJ @(IdRel j) @phi idJ) of
            (MkSomeTriposPred eLhs, MkSomeTriposPred @exPhiJ eJ) ->
                case trReidxTot tp @i @j @okI @okJ @g @exPhiJ sg of
                    MkSomeTriposPred rGEx ->
                        let bc = trBCExists tp pb rF eLhs eJ rGEx
                            lhsEq = triExistsIdEq tp eLhs
                            exJEq = triExistsIdEq tp eJ
                            rhsEq =
                                MkPreEquiv
                                    (trReidxMono tp sg rGEx rG (preFwd exJEq))
                                    (trReidxMono tp sg rG rGEx (preBwd exJEq))
                         in preEquivTrans hpI (preEquivSym lhsEq) (preEquivTrans hpI bc rhsEq)

-- | Extensionally equal 'SetFun' morphisms induce bi-entailing existentials.
triExistsExtEq ::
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
        {g :: i -> j -> Type}
        {phi :: TPred prop i}
        {ef :: TPred prop j}
        {eg :: TPred prop j}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    SetFun i j okI okJ f ->
    SetFun i j okI okJ g ->
    SetFunExtEq i j okI f g ->
    exR i j okI okJ f phi ef ->
    exR i j okI okJ g phi eg ->
    PreEquiv (ent j okJ) ef eg
triExistsExtEq tp sf sg ext eF eG =
    let hpI = trFiber tp @i @okI
        hpJ = trFiber tp @j @okJ
     in case (trReidxTot tp @i @j @okI @okJ @f @eg sf, trReidxTot tp @i @j @okI @okJ @g @eg sg, trReidxTot tp @i @j @okI @okJ @f @ef sf, trReidxTot tp @i @j @okI @okJ @g @ef sg) of
            (MkSomeTriposPred rFeg, MkSomeTriposPred rGeg, MkSomeTriposPred rFef, MkSomeTriposPred rGef) ->
                MkPreEquiv
                    (trExistsAdjBwd tp sf eF rFeg (hpTrans hpI (trExistsAdjFwd tp sg eG rGeg (hpRefl hpJ MkAllOk)) (preBwd (triReidxExtEq tp sf sg ext rFeg rGeg))))
                    (trExistsAdjBwd tp sg eG rGef (hpTrans hpI (trExistsAdjFwd tp sf eF rFef (hpRefl hpJ MkAllOk)) (preFwd (triReidxExtEq tp sf sg ext rFef rGef))))

-- | Extensionally equal 'SetFun' morphisms induce bi-entailing universals.
triForallExtEq ::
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
        {g :: i -> j -> Type}
        {phi :: TPred prop i}
        {af :: TPred prop j}
        {ag :: TPred prop j}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    SetFun i j okI okJ f ->
    SetFun i j okI okJ g ->
    SetFunExtEq i j okI f g ->
    allR i j okI okJ f phi af ->
    allR i j okI okJ g phi ag ->
    PreEquiv (ent j okJ) af ag
triForallExtEq tp sf sg ext aF aG =
    let hpI = trFiber tp @i @okI
        hpJ = trFiber tp @j @okJ
     in case (trReidxTot tp @i @j @okI @okJ @f @af sf, trReidxTot tp @i @j @okI @okJ @g @af sg, trReidxTot tp @i @j @okI @okJ @f @ag sf, trReidxTot tp @i @j @okI @okJ @g @ag sg) of
            (MkSomeTriposPred rFaf, MkSomeTriposPred rGaf, MkSomeTriposPred rFag, MkSomeTriposPred rGag) ->
                MkPreEquiv
                    (trForallAdjBwd tp sg aG rGaf (hpTrans hpI (preBwd (triReidxExtEq tp sf sg ext rFaf rGaf)) (trForallAdjFwd tp sf aF rFaf (hpRefl hpJ MkAllOk))))
                    (trForallAdjBwd tp sf aF rFag (hpTrans hpI (preFwd (triReidxExtEq tp sf sg ext rFag rGag)) (trForallAdjFwd tp sg aG rGag (hpRefl hpJ MkAllOk))))

-- | Composite reindexing along any triangle @h = g . f@ in @Set@.
triReidxCompExt ::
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
        {k :: Type}
        {okI :: i -> Type}
        {okJ :: j -> Type}
        {okK :: k -> Type}
        {f :: i -> j -> Type}
        {g :: j -> k -> Type}
        {h :: i -> k -> Type}
        {phi :: TPred prop k}
        {gPhi :: TPred prop j}
        {fgPhi :: TPred prop i}
        {hPhi :: TPred prop i}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    SetFun i j okI okJ f ->
    SetFun j k okJ okK g ->
    SetFun i k okI okK h ->
    SetFunExtEq i k okI h (TriCompRel i j k g f) ->
    reidxR j k okJ okK g phi gPhi ->
    reidxR i j okI okJ f gPhi fgPhi ->
    reidxR i k okI okK h phi hPhi ->
    PreEquiv (ent i okI) hPhi fgPhi
triReidxCompExt tp sf sg sh ext rG rF rH =
    let hpI = trFiber tp @i @okI
        gf = compSetFun sg sf
     in case trReidxTot tp @i @k @okI @okK @(TriCompRel i j k g f) @phi gf of
            MkSomeTriposPred rGF ->
                preEquivTrans hpI (triReidxExtEq tp sh gf ext rH rGF) (trReidxComp tp sg sf rG rF rGF)

-- | Composite existential along any triangle @h = g . f@ in @Set@: @exists_h phi <=> exists_g (exists_f phi)@.
triExistsCompExt ::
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
        {k :: Type}
        {okI :: i -> Type}
        {okJ :: j -> Type}
        {okK :: k -> Type}
        {f :: i -> j -> Type}
        {g :: j -> k -> Type}
        {h :: i -> k -> Type}
        {phi :: TPred prop i}
        {ef :: TPred prop j}
        {gef :: TPred prop k}
        {eh :: TPred prop k}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    SetFun i j okI okJ f ->
    SetFun j k okJ okK g ->
    SetFun i k okI okK h ->
    SetFunExtEq i k okI h (TriCompRel i j k g f) ->
    exR i j okI okJ f phi ef ->
    exR j k okJ okK g ef gef ->
    exR i k okI okK h phi eh ->
    PreEquiv (ent k okK) eh gef
triExistsCompExt tp sf sg sh ext eF eG eH =
    let hpI = trFiber tp @i @okI
        hpK = trFiber tp @k @okK
        fwd = case (trReidxTot tp @j @k @okJ @okK @g @gef sg, trReidxTot tp @i @k @okI @okK @h @gef sh) of
            (MkSomeTriposPred @gGef rG, MkSomeTriposPred rH) ->
                case trReidxTot tp @i @j @okI @okJ @f @gGef sf of
                    MkSomeTriposPred rFG ->
                        let step1 = trExistsAdjFwd tp sf eF rFG (trExistsAdjFwd tp sg eG rG (hpRefl hpK MkAllOk))
                         in trExistsAdjBwd tp sh eH rH (hpTrans hpI step1 (preBwd (triReidxCompExt tp sf sg sh ext rG rFG rH)))
        bwd = case (trReidxTot tp @j @k @okJ @okK @g @eh sg, trReidxTot tp @i @k @okI @okK @h @eh sh) of
            (MkSomeTriposPred @gEh rG, MkSomeTriposPred rH) ->
                case trReidxTot tp @i @j @okI @okJ @f @gEh sf of
                    MkSomeTriposPred rFG ->
                        let step1 = hpTrans hpI (trExistsAdjFwd tp sh eH rH (hpRefl hpK MkAllOk)) (preFwd (triReidxCompExt tp sf sg sh ext rG rFG rH))
                         in trExistsAdjBwd tp sg eG rG (trExistsAdjBwd tp sf eF rFG step1)
     in MkPreEquiv fwd bwd

-- | Composite universal along any triangle @h = g . f@ in @Set@: @forall_h phi <=> forall_g (forall_f phi)@.
triForallCompExt ::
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
        {k :: Type}
        {okI :: i -> Type}
        {okJ :: j -> Type}
        {okK :: k -> Type}
        {f :: i -> j -> Type}
        {g :: j -> k -> Type}
        {h :: i -> k -> Type}
        {phi :: TPred prop i}
        {af :: TPred prop j}
        {gaf :: TPred prop k}
        {ah :: TPred prop k}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    SetFun i j okI okJ f ->
    SetFun j k okJ okK g ->
    SetFun i k okI okK h ->
    SetFunExtEq i k okI h (TriCompRel i j k g f) ->
    allR i j okI okJ f phi af ->
    allR j k okJ okK g af gaf ->
    allR i k okI okK h phi ah ->
    PreEquiv (ent k okK) ah gaf
triForallCompExt tp sf sg sh ext aF aG aH =
    let hpI = trFiber tp @i @okI
        hpK = trFiber tp @k @okK
        fwd = case (trReidxTot tp @j @k @okJ @okK @g @ah sg, trReidxTot tp @i @k @okI @okK @h @ah sh) of
            (MkSomeTriposPred @gAh rG, MkSomeTriposPred rH) ->
                case trReidxTot tp @i @j @okI @okJ @f @gAh sf of
                    MkSomeTriposPred rFG ->
                        let step1 = hpTrans hpI (preBwd (triReidxCompExt tp sf sg sh ext rG rFG rH)) (trForallAdjFwd tp sh aH rH (hpRefl hpK MkAllOk))
                         in trForallAdjBwd tp sg aG rG (trForallAdjBwd tp sf aF rFG step1)
        bwd = case (trReidxTot tp @j @k @okJ @okK @g @gaf sg, trReidxTot tp @i @k @okI @okK @h @gaf sh) of
            (MkSomeTriposPred @gGaf rG, MkSomeTriposPred rH) ->
                case trReidxTot tp @i @j @okI @okJ @f @gGaf sf of
                    MkSomeTriposPred rFG ->
                        let step1 = trForallAdjFwd tp sf aF rFG (trForallAdjFwd tp sg aG rG (hpRefl hpK MkAllOk))
                         in trForallAdjBwd tp sh aH rH (hpTrans hpI (preFwd (triReidxCompExt tp sf sg sh ext rG rFG rH)) step1)
     in MkPreEquiv fwd bwd

-- | Reindexing preserves binary meets up to bi-entailment: @f*(p /\ q) <=> f* p /\ f* q@.
triReidxMeetEq ::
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
        {mJ :: TPred prop j}
        {fp :: TPred prop i}
        {fq :: TPred prop i}
        {fmJ :: TPred prop i}
        {mI :: TPred prop i}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    SetFun i j okI okJ f ->
    meetR j okJ p q mJ ->
    reidxR i j okI okJ f p fp ->
    reidxR i j okI okJ f q fq ->
    reidxR i j okI okJ f mJ fmJ ->
    meetR i okI fp fq mI ->
    PreEquiv (ent i okI) fmJ mI
triReidxMeetEq tp sf mrJ rP rQ rMJ mrI =
    let isMJ = hpMeetSpec (trFiber tp @j @okJ) mrJ
        isFM = triposReidxPreservesMeet tp sf isMJ rP rQ rMJ
        isMI = hpMeetSpec (trFiber tp @i @okI) mrI
     in meetUnique MkAllOk MkAllOk isFM isMI

-- | Left projection from a meet-graph witness.
triMeetL ::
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
        {okI :: i -> Type}
        {p :: TPred prop i}
        {q :: TPred prop i}
        {m :: TPred prop i}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    meetR i okI p q m ->
    ent i okI m p
triMeetL tp mr = meetProjL (hpMeetSpec (trFiber tp @i @okI) mr)

-- | Right projection from a meet-graph witness.
triMeetR ::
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
        {okI :: i -> Type}
        {p :: TPred prop i}
        {q :: TPred prop i}
        {m :: TPred prop i}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    meetR i okI p q m ->
    ent i okI m q
triMeetR tp mr = meetProjR (hpMeetSpec (trFiber tp @i @okI) mr)

-- | Meet introduction from a meet-graph witness.
triMeetIntro ::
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
        {okI :: i -> Type}
        {z :: TPred prop i}
        {p :: TPred prop i}
        {q :: TPred prop i}
        {m :: TPred prop i}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    meetR i okI p q m ->
    ent i okI z p ->
    ent i okI z q ->
    ent i okI z m
triMeetIntro tp mr zp zq = meetUniv (hpMeetSpec (trFiber tp @i @okI) mr) MkAllOk zp zq

-- | Congruence / monotonicity for meet-graph witnesses.
triMeetCong ::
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
        {okI :: i -> Type}
        {p1 :: TPred prop i}
        {p2 :: TPred prop i}
        {q1 :: TPred prop i}
        {q2 :: TPred prop i}
        {m1 :: TPred prop i}
        {m2 :: TPred prop i}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    meetR i okI p1 q1 m1 ->
    meetR i okI p2 q2 m2 ->
    ent i okI p1 p2 ->
    ent i okI q1 q2 ->
    ent i okI m1 m2
triMeetCong tp mr1 mr2 ep eq' =
    let hp = trFiber tp @i @okI
     in meetMono hp MkAllOk ep eq' (hpMeetSpec hp mr1) (hpMeetSpec hp mr2)

-- | Associativity of binary meets: @(p /\ q) /\ r <=> p /\ (q /\ r)@.
triMeetAssoc ::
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
        {okI :: i -> Type}
        {p :: TPred prop i}
        {q :: TPred prop i}
        {r :: TPred prop i}
        {pq :: TPred prop i}
        {qr :: TPred prop i}
        {lhs :: TPred prop i}
        {rhs :: TPred prop i}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    meetR i okI p q pq ->
    meetR i okI pq r lhs ->
    meetR i okI q r qr ->
    meetR i okI p qr rhs ->
    PreEquiv (ent i okI) lhs rhs
triMeetAssoc tp mPQ mLhs mQR mRhs =
    let hp = trFiber tp @i @okI
        l1 = triMeetL tp mLhs
        l2 = triMeetR tp mLhs
        r1 = triMeetL tp mRhs
        r2 = triMeetR tp mRhs
        fwd =
            triMeetIntro
                tp
                mRhs
                (hpTrans hp l1 (triMeetL tp mPQ))
                (triMeetIntro tp mQR (hpTrans hp l1 (triMeetR tp mPQ)) l2)
        bwd =
            triMeetIntro
                tp
                mLhs
                (triMeetIntro tp mPQ r1 (hpTrans hp r2 (triMeetL tp mQR)))
                (hpTrans hp r2 (triMeetR tp mQR))
     in MkPreEquiv fwd bwd

-- ---------------------------------------------------------------------------
-- 3. Objects, morphisms, and category laws of Set[P]
-- ---------------------------------------------------------------------------

-- | An object @(x, okX, eqX)@ of the tripos-to-topos @Set[P]@.
type TriObj ::
    forall (prop :: Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type) ->
    forall (x :: Type) ->
    (x -> Type) ->
    TPred prop (TriPair x x) ->
    Type
data TriObj prop ent meetR reidxR x okX eqX where
    MkTriObj ::
        forall
            (prop :: Type)
            (ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type)
            (meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type)
            (reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type)
            (x :: Type)
            (okX :: x -> Type)
            (eqX :: TPred prop (TriPair x x)).
        { toSym ::
            forall (eqSwap :: TPred prop (TriPair x x)).
            reidxR (TriPair x x) (TriPair x x) (PairOk x x okX okX) (PairOk x x okX okX) (SwapRel x x) eqX eqSwap ->
            ent (TriPair x x) (PairOk x x okX okX) eqX eqSwap
        , toTrans ::
            forall (e12 :: TPred prop (TriTriple x x x)) (e23 :: TPred prop (TriTriple x x x)) (e13 :: TPred prop (TriTriple x x x)) (m1223 :: TPred prop (TriTriple x x x)).
            reidxR (TriTriple x x x) (TriPair x x) (TripleOk x x x okX okX okX) (PairOk x x okX okX) (Proj12Rel x x x) eqX e12 ->
            reidxR (TriTriple x x x) (TriPair x x) (TripleOk x x x okX okX okX) (PairOk x x okX okX) (Proj23Rel x x x) eqX e23 ->
            reidxR (TriTriple x x x) (TriPair x x) (TripleOk x x x okX okX okX) (PairOk x x okX okX) (Proj13Rel x x x) eqX e13 ->
            meetR (TriTriple x x x) (TripleOk x x x okX okX okX) e12 e23 m1223 ->
            ent (TriTriple x x x) (TripleOk x x x okX okX okX) m1223 e13
        } ->
        TriObj prop ent meetR reidxR x okX eqX

-- | Left strictness of a partial equivalence relation: @eqX(x, y) |- eqX(x, x)@.
toStrictL ::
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
        {eqXX :: TPred prop (TriPair x x)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriObj prop ent meetR reidxR x okX eqX ->
    reidxR (TriPair x x) (TriPair x x) (PairOk x x okX okX) (PairOk x x okX okX) (DiagFstRel x x) eqX eqXX ->
    ent (TriPair x x) (PairOk x x okX okX) eqX eqXX
toStrictL tp objX rDiagFst =
    let hpPair = trFiber tp @(TriPair x x) @(PairOk x x okX okX)
        hpTrip = trFiber tp @(TriTriple x x x) @(TripleOk x x x okX okX okX)
        dupL = pairDupLSetFun @x @x @okX @okX
        p12 = proj12SetFun @x @x @x @okX @okX @okX
        p23 = proj23SetFun @x @x @x @okX @okX @okX
        p13 = proj13SetFun @x @x @x @okX @okX @okX
        sw = swapSetFun @x @x @okX @okX
        idP = idSetFun @(TriPair x x) @(PairOk x x okX okX)
        df = diagFstSetFun @x @x @okX @okX
        extId :: SetFunExtEq (TriPair x x) (TriPair x x) (PairOk x x okX okX) (IdRel (TriPair x x)) (TriCompRel (TriPair x x) (TriTriple x x x) (TriPair x x) (Proj12Rel x x x) (PairDupLRel x x))
        extId = MkSetFunExtEq (\(MkPairOk _ _) MkIdRel -> MkTriCompRel MkPairDupLRel MkProj12Rel) (\_ (MkTriCompRel MkPairDupLRel MkProj12Rel) -> MkIdRel)
        extSw :: SetFunExtEq (TriPair x x) (TriPair x x) (PairOk x x okX okX) (SwapRel x x) (TriCompRel (TriPair x x) (TriTriple x x x) (TriPair x x) (Proj23Rel x x x) (PairDupLRel x x))
        extSw = MkSetFunExtEq (\(MkPairOk _ _) MkSwapRel -> MkTriCompRel MkPairDupLRel MkProj23Rel) (\_ (MkTriCompRel MkPairDupLRel MkProj23Rel) -> MkSwapRel)
        extDf :: SetFunExtEq (TriPair x x) (TriPair x x) (PairOk x x okX okX) (DiagFstRel x x) (TriCompRel (TriPair x x) (TriTriple x x x) (TriPair x x) (Proj13Rel x x x) (PairDupLRel x x))
        extDf = MkSetFunExtEq (\(MkPairOk _ _) MkDiagFstRel -> MkTriCompRel MkPairDupLRel MkProj13Rel) (\_ (MkTriCompRel MkPairDupLRel MkProj13Rel) -> MkDiagFstRel)
     in case (trReidxTot tp @(TriTriple x x x) @(TriPair x x) @(TripleOk x x x okX okX okX) @(PairOk x x okX okX) @(Proj12Rel x x x) @eqX p12, trReidxTot tp @(TriTriple x x x) @(TriPair x x) @(TripleOk x x x okX okX okX) @(PairOk x x okX okX) @(Proj23Rel x x x) @eqX p23, trReidxTot tp @(TriTriple x x x) @(TriPair x x) @(TripleOk x x x okX okX okX) @(PairOk x x okX okX) @(Proj13Rel x x x) @eqX p13, trReidxTot tp @(TriPair x x) @(TriPair x x) @(PairOk x x okX okX) @(PairOk x x okX okX) @(SwapRel x x) @eqX sw, trReidxTot tp @(TriPair x x) @(TriPair x x) @(PairOk x x okX okX) @(PairOk x x okX okX) @(IdRel (TriPair x x)) @eqX idP) of
            (MkSomeTriposPred @e12 r12, MkSomeTriposPred @e23 r23, MkSomeTriposPred @e13 r13, MkSomeTriposPred rSw, MkSomeTriposPred rId) ->
                case hpMeet hpTrip (allOk @e12) (allOk @e23) of
                    MkSomeMeet @m1223 _ mr1223 _ ->
                        case (trReidxTot tp @(TriPair x x) @(TriTriple x x x) @(PairOk x x okX okX) @(TripleOk x x x okX okX okX) @(PairDupLRel x x) @e12 dupL, trReidxTot tp @(TriPair x x) @(TriTriple x x x) @(PairOk x x okX okX) @(TripleOk x x x okX okX okX) @(PairDupLRel x x) @e23 dupL, trReidxTot tp @(TriPair x x) @(TriTriple x x x) @(PairOk x x okX okX) @(TripleOk x x x okX okX okX) @(PairDupLRel x x) @e13 dupL, trReidxTot tp @(TriPair x x) @(TriTriple x x x) @(PairOk x x okX okX) @(TripleOk x x x okX okX okX) @(PairDupLRel x x) @m1223 dupL) of
                            (MkSomeTriposPred @d12 rd12, MkSomeTriposPred @d23 rd23, MkSomeTriposPred rd13, MkSomeTriposPred rdM) ->
                                case hpMeet hpPair (allOk @d12) (allOk @d23) of
                                    MkSomeMeet _ mrD _ ->
                                        let toD12 = hpTrans hpPair (preBwd (trReidxId tp rId)) (preFwd (triReidxCompExt tp dupL p12 idP extId r12 rd12 rId))
                                            toD23 = hpTrans hpPair (toSym objX rSw) (preFwd (triReidxCompExt tp dupL p23 sw extSw r23 rd23 rSw))
                                            toDM = hpTrans hpPair (triMeetIntro tp mrD toD12 toD23) (preBwd (triReidxMeetEq tp dupL mr1223 rd12 rd23 rdM mrD))
                                            toD13 = trReidxMono tp dupL rdM rd13 (toTrans objX r12 r23 r13 mr1223)
                                            toDf = preBwd (triReidxCompExt tp dupL p13 df extDf r13 rd13 rDiagFst)
                                         in hpTrans hpPair toDM (hpTrans hpPair toD13 toDf)

-- | Right strictness of a partial equivalence relation: @eqX(x, y) |- eqX(y, y)@.
toStrictR ::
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
        {eqYY :: TPred prop (TriPair x x)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriObj prop ent meetR reidxR x okX eqX ->
    reidxR (TriPair x x) (TriPair x x) (PairOk x x okX okX) (PairOk x x okX okX) (DiagSndRel x x) eqX eqYY ->
    ent (TriPair x x) (PairOk x x okX okX) eqX eqYY
toStrictR tp objX rDiagSnd =
    let hpPair = trFiber tp @(TriPair x x) @(PairOk x x okX okX)
        sw = swapSetFun @x @x @okX @okX
        df = diagFstSetFun @x @x @okX @okX
        ds = diagSndSetFun @x @x @okX @okX
        extDs :: SetFunExtEq (TriPair x x) (TriPair x x) (PairOk x x okX okX) (DiagSndRel x x) (TriCompRel (TriPair x x) (TriPair x x) (TriPair x x) (DiagFstRel x x) (SwapRel x x))
        extDs = MkSetFunExtEq (\(MkPairOk _ _) MkDiagSndRel -> MkTriCompRel MkSwapRel MkDiagFstRel) (\_ (MkTriCompRel MkSwapRel MkDiagFstRel) -> MkDiagSndRel)
     in case (trReidxTot tp @(TriPair x x) @(TriPair x x) @(PairOk x x okX okX) @(PairOk x x okX okX) @(SwapRel x x) @eqX sw, trReidxTot tp @(TriPair x x) @(TriPair x x) @(PairOk x x okX okX) @(PairOk x x okX okX) @(DiagFstRel x x) @eqX df) of
            (MkSomeTriposPred rSw, MkSomeTriposPred @eqXX rDf) ->
                case trReidxTot tp @(TriPair x x) @(TriPair x x) @(PairOk x x okX okX) @(PairOk x x okX okX) @(SwapRel x x) @eqXX sw of
                    MkSomeTriposPred rSwDf ->
                        hpTrans
                            hpPair
                            (toSym objX rSw)
                            (hpTrans hpPair (trReidxMono tp sw rSw rSwDf (toStrictL tp objX rDf)) (preBwd (triReidxCompExt tp sw df ds extDs rDf rSwDf rDiagSnd)))

-- | Functional relation morphism in @Set[P]@ from @(x, okX, eqX)@ to @(y, okY, eqY)@.
type TriMor ::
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
    Type
data TriMor prop ent meetR reidxR exR x okX eqX y okY eqY relF where
    MkTriMor ::
        forall
            (prop :: Type)
            (ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type)
            (meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type)
            (reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type)
            (exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type)
            (x :: Type)
            (okX :: x -> Type)
            (eqX :: TPred prop (TriPair x x))
            (y :: Type)
            (okY :: y -> Type)
            (eqY :: TPred prop (TriPair y y))
            (relF :: TPred prop (TriPair x y)).
        { tmDom :: TriObj prop ent meetR reidxR x okX eqX
        , tmCod :: TriObj prop ent meetR reidxR y okY eqY
        , tmStrictL ::
            forall (eqXX :: TPred prop (TriPair x y)).
            reidxR (TriPair x y) (TriPair x x) (PairOk x y okX okY) (PairOk x x okX okX) (DiagFstRel x y) eqX eqXX ->
            ent (TriPair x y) (PairOk x y okX okY) relF eqXX
        , tmStrictR ::
            forall (eqYY :: TPred prop (TriPair x y)).
            reidxR (TriPair x y) (TriPair y y) (PairOk x y okX okY) (PairOk y y okY okY) (DiagSndRel x y) eqY eqYY ->
            ent (TriPair x y) (PairOk x y okX okY) relF eqYY
        , tmExtL ::
            forall (ex12 :: TPred prop (TriTriple x x y)) (f13 :: TPred prop (TriTriple x x y)) (f23 :: TPred prop (TriTriple x x y)) (m1 :: TPred prop (TriTriple x x y)).
            reidxR (TriTriple x x y) (TriPair x x) (TripleOk x x y okX okX okY) (PairOk x x okX okX) (Proj12Rel x x y) eqX ex12 ->
            reidxR (TriTriple x x y) (TriPair x y) (TripleOk x x y okX okX okY) (PairOk x y okX okY) (Proj13Rel x x y) relF f13 ->
            reidxR (TriTriple x x y) (TriPair x y) (TripleOk x x y okX okX okY) (PairOk x y okX okY) (Proj23Rel x x y) relF f23 ->
            meetR (TriTriple x x y) (TripleOk x x y okX okX okY) ex12 f13 m1 ->
            ent (TriTriple x x y) (TripleOk x x y okX okX okY) m1 f23
        , tmExtR ::
            forall (f12 :: TPred prop (TriTriple x y y)) (ey23 :: TPred prop (TriTriple x y y)) (f13 :: TPred prop (TriTriple x y y)) (m1 :: TPred prop (TriTriple x y y)).
            reidxR (TriTriple x y y) (TriPair x y) (TripleOk x y y okX okY okY) (PairOk x y okX okY) (Proj12Rel x y y) relF f12 ->
            reidxR (TriTriple x y y) (TriPair y y) (TripleOk x y y okX okY okY) (PairOk y y okY okY) (Proj23Rel x y y) eqY ey23 ->
            reidxR (TriTriple x y y) (TriPair x y) (TripleOk x y y okX okY okY) (PairOk x y okX okY) (Proj13Rel x y y) relF f13 ->
            meetR (TriTriple x y y) (TripleOk x y y okX okY okY) f12 ey23 m1 ->
            ent (TriTriple x y y) (TripleOk x y y okX okY okY) m1 f13
        , tmSingleVal ::
            forall (f12 :: TPred prop (TriTriple x y y)) (f13 :: TPred prop (TriTriple x y y)) (ey23 :: TPred prop (TriTriple x y y)) (m1 :: TPred prop (TriTriple x y y)).
            reidxR (TriTriple x y y) (TriPair x y) (TripleOk x y y okX okY okY) (PairOk x y okX okY) (Proj12Rel x y y) relF f12 ->
            reidxR (TriTriple x y y) (TriPair x y) (TripleOk x y y okX okY okY) (PairOk x y okX okY) (Proj13Rel x y y) relF f13 ->
            reidxR (TriTriple x y y) (TriPair y y) (TripleOk x y y okX okY okY) (PairOk y y okY okY) (Proj23Rel x y y) eqY ey23 ->
            meetR (TriTriple x y y) (TripleOk x y y okX okY okY) f12 f13 m1 ->
            ent (TriTriple x y y) (TripleOk x y y okX okY okY) m1 ey23
        , tmTotal ::
            forall (eqXX :: TPred prop x) (exF :: TPred prop x).
            reidxR x (TriPair x x) okX (PairOk x x okX okX) (DiagRel x) eqX eqXX ->
            exR (TriPair x y) x (PairOk x y okX okY) okX (FstRel x y) relF exF ->
            ent x okX eqXX exF
        } ->
        TriMor prop ent meetR reidxR exR x okX eqX y okY eqY relF

-- | Equality of morphisms in @Set[P]@: bi-entailment of their functional relations.
type TriMorEq ::
    forall (prop :: Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type) ->
    forall (x :: Type) ->
    (x -> Type) ->
    forall (y :: Type) ->
    (y -> Type) ->
    TPred prop (TriPair x y) ->
    TPred prop (TriPair x y) ->
    Type
type TriMorEq prop ent x okX y okY relF relG =
    PreEquiv (ent (TriPair x y) (PairOk x y okX okY)) relF relG

-- | Reflexivity of morphism equality in @Set[P]@.
triMorEqRefl ::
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
        {relF :: TPred prop (TriPair x y)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMorEq prop ent x okX y okY relF relF
triMorEqRefl tp = preEquivRefl (trFiber tp @(TriPair x y) @(PairOk x y okX okY)) MkAllOk

-- | Symmetry of morphism equality in @Set[P]@.
triMorEqSym ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {x :: Type}
        {okX :: x -> Type}
        {y :: Type}
        {okY :: y -> Type}
        {relF :: TPred prop (TriPair x y)}
        {relG :: TPred prop (TriPair x y)}.
    TriMorEq prop ent x okX y okY relF relG ->
    TriMorEq prop ent x okX y okY relG relF
triMorEqSym = preEquivSym

-- | Transitivity of morphism equality in @Set[P]@.
triMorEqTrans ::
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
        {relF :: TPred prop (TriPair x y)}
        {relG :: TPred prop (TriPair x y)}
        {relH :: TPred prop (TriPair x y)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMorEq prop ent x okX y okY relF relG ->
    TriMorEq prop ent x okX y okY relG relH ->
    TriMorEq prop ent x okX y okY relF relH
triMorEqTrans tp = preEquivTrans (trFiber tp @(TriPair x y) @(PairOk x y okX okY))

{- | Fundamental one-direction equality lemma for @Set[P]@ (van Oosten
Proposition 2.1.2): if @relF@ and @relG@ are valid functional relations and
@relF |- relG@, then @relG |- relF@.
-}
triMorEqFromLeft ::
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
        {relG :: TPred prop (TriPair x y)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMor prop ent meetR reidxR exR x okX eqX y okY eqY relF ->
    TriMor prop ent meetR reidxR exR x okX eqX y okY eqY relG ->
    ent (TriPair x y) (PairOk x y okX okY) relF relG ->
    TriMorEq prop ent x okX y okY relF relG
triMorEqFromLeft tp morF morG fg =
    let hpXY = trFiber tp @(TriPair x y) @(PairOk x y okX okY)
        hpXYY = trFiber tp @(TriTriple x y y) @(TripleOk x y y okX okY okY)
        fstXY = fstSetFun @x @y @okX @okY
        diagX = diagSetFun @x @okX
        diagFstXY = diagFstSetFun @x @y @okX @okY
        p12 = proj12SetFun @x @y @y @okX @okY @okY
        p13 = proj13SetFun @x @y @y @okX @okY @okY
        p23 = proj23SetFun @x @y @y @okX @okY @okY
        sw23 = swap23SetFun @x @y @y @okX @okY @okY
        swY = swapSetFun @y @y @okY @okY
        pb = fstFstPullback @x @y @y @okX @okY @okY
        extDiagFst :: SetFunExtEq (TriPair x y) (TriPair x x) (PairOk x y okX okY) (DiagFstRel x y) (TriCompRel (TriPair x y) x (TriPair x x) (DiagRel x) (FstRel x y))
        extDiagFst = MkSetFunExtEq (\(MkPairOk _ _) MkDiagFstRel -> MkTriCompRel MkFstRel MkDiagRel) (\_ (MkTriCompRel MkFstRel MkDiagRel) -> MkDiagFstRel)
        extP12Sw :: SetFunExtEq (TriTriple x y y) (TriPair x y) (TripleOk x y y okX okY okY) (Proj13Rel x y y) (TriCompRel (TriTriple x y y) (TriTriple x y y) (TriPair x y) (Proj12Rel x y y) (Swap23Rel x y y))
        extP12Sw = MkSetFunExtEq (\(MkTripleOk _ _ _) MkProj13Rel -> MkTriCompRel MkSwap23Rel MkProj12Rel) (\_ (MkTriCompRel MkSwap23Rel MkProj12Rel) -> MkProj13Rel)
        extP13Sw :: SetFunExtEq (TriTriple x y y) (TriPair x y) (TripleOk x y y okX okY okY) (Proj12Rel x y y) (TriCompRel (TriTriple x y y) (TriTriple x y y) (TriPair x y) (Proj13Rel x y y) (Swap23Rel x y y))
        extP13Sw = MkSetFunExtEq (\(MkTripleOk _ _ _) MkProj12Rel -> MkTriCompRel MkSwap23Rel MkProj13Rel) (\_ (MkTriCompRel MkSwap23Rel MkProj13Rel) -> MkProj12Rel)
        extP23Sw :: SetFunExtEq (TriTriple x y y) (TriPair y y) (TripleOk x y y okX okY okY) (Proj23Rel x y y) (TriCompRel (TriTriple x y y) (TriPair y y) (TriPair y y) (SwapRel y y) (Proj32Rel x y y))
        extP23Sw = MkSetFunExtEq (\(MkTripleOk _ _ _) MkProj23Rel -> MkTriCompRel MkProj32Rel MkSwapRel) (\_ (MkTriCompRel MkProj32Rel MkSwapRel) -> MkProj23Rel)
        extP32Sw :: SetFunExtEq (TriTriple x y y) (TriPair y y) (TripleOk x y y okX okY okY) (Proj32Rel x y y) (TriCompRel (TriTriple x y y) (TriTriple x y y) (TriPair y y) (Proj23Rel x y y) (Swap23Rel x y y))
        extP32Sw = MkSetFunExtEq (\(MkTripleOk _ _ _) MkProj32Rel -> MkTriCompRel MkSwap23Rel MkProj23Rel) (\_ (MkTriCompRel MkSwap23Rel MkProj23Rel) -> MkProj32Rel)
        p32 = proj32SetFun @x @y @y @okX @okY @okY
        bwd =
            case (trReidxTot tp @(TriPair x y) @(TriPair x x) @(PairOk x y okX okY) @(PairOk x x okX okX) @(DiagFstRel x y) @eqX diagFstXY, trReidxTot tp @x @(TriPair x x) @okX @(PairOk x x okX okX) @(DiagRel x) @eqX diagX, trExistsTot tp @(TriPair x y) @x @(PairOk x y okX okY) @okX @(FstRel x y) @relF fstXY) of
                (MkSomeTriposPred rDf, MkSomeTriposPred @eqXX rDiagX, MkSomeTriposPred @exF eF) ->
                    case (trReidxTot tp @(TriPair x y) @x @(PairOk x y okX okY) @okX @(FstRel x y) @eqXX fstXY, trReidxTot tp @(TriPair x y) @x @(PairOk x y okX okY) @okX @(FstRel x y) @exF fstXY) of
                        (MkSomeTriposPred rFstEqXX, MkSomeTriposPred rFstExF) ->
                            case (trReidxTot tp @(TriTriple x y y) @(TriPair x y) @(TripleOk x y y okX okY okY) @(PairOk x y okX okY) @(Proj12Rel x y y) @relG p12, trReidxTot tp @(TriTriple x y y) @(TriPair x y) @(TripleOk x y y okX okY okY) @(PairOk x y okX okY) @(Proj13Rel x y y) @relF p13, trReidxTot tp @(TriTriple x y y) @(TriPair x y) @(TripleOk x y y okX okY okY) @(PairOk x y okX okY) @(Proj13Rel x y y) @relG p13, trReidxTot tp @(TriTriple x y y) @(TriPair x y) @(TripleOk x y y okX okY okY) @(PairOk x y okX okY) @(Proj12Rel x y y) @relF p12) of
                                (MkSomeTriposPred @g12 rG12, MkSomeTriposPred @f13 rF13, MkSomeTriposPred @g13 rG13, MkSomeTriposPred @f12 rF12) ->
                                    case (trExistsTot tp @(TriTriple x y y) @(TriPair x y) @(TripleOk x y y okX okY okY) @(PairOk x y okX okY) @(Proj12Rel x y y) @f13 p12, hpMeet hpXYY (allOk @g12) (allOk @f13)) of
                                        (MkSomeTriposPred @exP12F13 eP12F13, MkSomeMeet @mGF _ mrGF isMGF) ->
                                            case (trExistsTot tp @(TriTriple x y y) @(TriPair x y) @(TripleOk x y y okX okY okY) @(PairOk x y okX okY) @(Proj12Rel x y y) @mGF p12, hpMeet hpXY (allOk @relG) (allOk @exP12F13)) of
                                                (MkSomeTriposPred eMGF, MkSomeMeet _ mrGEx isMGEx) ->
                                                    let gToExP12 =
                                                            hpTrans
                                                                hpXY
                                                                (tmStrictL morG rDf)
                                                                ( hpTrans
                                                                    hpXY
                                                                    (preFwd (triReidxCompExt tp fstXY diagX diagFstXY extDiagFst rDiagX rFstEqXX rDf))
                                                                    ( hpTrans
                                                                        hpXY
                                                                        (trReidxMono tp fstXY rFstEqXX rFstExF (tmTotal morF rDiagX eF))
                                                                        (preBwd (trBCExists tp pb rF13 eP12F13 eF rFstExF))
                                                                    )
                                                                )
                                                        gToFrob =
                                                            hpTrans
                                                                hpXY
                                                                (triMeetIntro tp mrGEx (hpRefl hpXY MkAllOk) gToExP12)
                                                                (preBwd (triposFrobenius tp p12 rG12 isMGF eMGF eP12F13 isMGEx))
                                                        body =
                                                            case (trReidxTot tp @(TriTriple x y y) @(TriPair y y) @(TripleOk x y y okX okY okY) @(PairOk y y okY okY) @(Proj23Rel x y y) @eqY p23, trReidxTot tp @(TriTriple x y y) @(TriPair y y) @(TripleOk x y y okX okY okY) @(PairOk y y okY okY) @(Proj32Rel x y y) @eqY p32, trReidxTot tp @(TriPair y y) @(TriPair y y) @(PairOk y y okY okY) @(PairOk y y okY okY) @(SwapRel y y) @eqY swY) of
                                                                (MkSomeTriposPred @ey23 rEy23, MkSomeTriposPred rEy32, MkSomeTriposPred @eqYSw rEqYSw) ->
                                                                    case (hpMeet hpXYY (allOk @g12) (allOk @g13), hpMeet hpXYY (allOk @f12) (allOk @ey23)) of
                                                                        (MkSomeMeet _ mrGG _, MkSomeMeet @mFEy _ mrFEy _) ->
                                                                            case (trReidxTot tp @(TriTriple x y y) @(TriTriple x y y) @(TripleOk x y y okX okY okY) @(TripleOk x y y okX okY okY) @(Swap23Rel x y y) @f12 sw23, trReidxTot tp @(TriTriple x y y) @(TriTriple x y y) @(TripleOk x y y okX okY okY) @(TripleOk x y y okX okY okY) @(Swap23Rel x y y) @ey23 sw23, trReidxTot tp @(TriTriple x y y) @(TriTriple x y y) @(TripleOk x y y okX okY okY) @(TripleOk x y y okX okY okY) @(Swap23Rel x y y) @f13 sw23, trReidxTot tp @(TriTriple x y y) @(TriTriple x y y) @(TripleOk x y y okX okY okY) @(TripleOk x y y okX okY okY) @(Swap23Rel x y y) @mFEy sw23, trReidxTot tp @(TriTriple x y y) @(TriPair y y) @(TripleOk x y y okX okY okY) @(PairOk y y okY okY) @(Proj32Rel x y y) @eqYSw p32) of
                                                                                (MkSomeTriposPred @sf12 rSf12, MkSomeTriposPred @sey23 rSey23, MkSomeTriposPred rSf13, MkSomeTriposPred rSmFEy, MkSomeTriposPred rP32Sw) ->
                                                                                    case hpMeet hpXYY (allOk @sf12) (allOk @sey23) of
                                                                                        MkSomeMeet _ mrSwFEy _ ->
                                                                                            let toGG = triMeetCong tp mrGF mrGG (hpRefl hpXYY MkAllOk) (trReidxMono tp p13 rF13 rG13 fg)
                                                                                                toEy23 = hpTrans hpXYY toGG (tmSingleVal morG rG12 rG13 rEy23 mrGG)
                                                                                                toEy32 =
                                                                                                    case (trReidxTot tp @(TriPair y y) @(TriPair y y) @(PairOk y y okY okY) @(PairOk y y okY okY) @(IdRel (TriPair y y)) @eqY (idSetFun @(TriPair y y) @(PairOk y y okY okY)), trReidxTot tp @(TriPair y y) @(TriPair y y) @(PairOk y y okY okY) @(PairOk y y okY okY) @(SwapRel y y) @eqYSw swY) of
                                                                                                        (MkSomeTriposPred rIdY, MkSomeTriposPred rSwId) ->
                                                                                                            let hpYY = trFiber tp @(TriPair y y) @(PairOk y y okY okY)
                                                                                                                idYY = idSetFun @(TriPair y y) @(PairOk y y okY okY)
                                                                                                                extSwSw :: SetFunExtEq (TriPair y y) (TriPair y y) (PairOk y y okY okY) (IdRel (TriPair y y)) (TriCompRel (TriPair y y) (TriPair y y) (TriPair y y) (SwapRel y y) (SwapRel y y))
                                                                                                                extSwSw = MkSetFunExtEq (\(MkPairOk _ _) MkIdRel -> MkTriCompRel MkSwapRel MkSwapRel) (\_ (MkTriCompRel MkSwapRel MkSwapRel) -> MkIdRel)
                                                                                                                symInv = hpTrans hpYY (trReidxMono tp swY rEqYSw rSwId (toSym (tmCod morG) rEqYSw)) (hpTrans hpYY (preBwd (triReidxCompExt tp swY swY idYY extSwSw rEqYSw rSwId rIdY)) (preFwd (trReidxId tp rIdY)))
                                                                                                             in hpTrans
                                                                                                                    hpXYY
                                                                                                                    toEy23
                                                                                                                    (hpTrans hpXYY (preFwd (triReidxCompExt tp p32 swY p23 extP23Sw rEqYSw rP32Sw rEy23)) (trReidxMono tp p32 rP32Sw rEy32 symInv))
                                                                                                toSf12 = hpTrans hpXYY (triMeetR tp mrGF) (preFwd (triReidxCompExt tp sw23 p12 p13 extP12Sw rF12 rSf12 rF13))
                                                                                                toSey23 = hpTrans hpXYY toEy32 (preFwd (triReidxCompExt tp sw23 p23 p32 extP32Sw rEy23 rSey23 rEy32))
                                                                                                toSwM = hpTrans hpXYY (triMeetIntro tp mrSwFEy toSf12 toSey23) (preBwd (triReidxMeetEq tp sw23 mrFEy rSf12 rSey23 rSmFEy mrSwFEy))
                                                                                                toSf13 = trReidxMono tp sw23 rSmFEy rSf13 (tmExtR morF rF12 rEy23 rF13 mrFEy)
                                                                                             in hpTrans hpXYY toSwM (hpTrans hpXYY toSf13 (preBwd (triReidxCompExt tp sw23 p13 p12 extP13Sw rF13 rSf13 rF12)))
                                                     in hpTrans hpXY gToFrob (trExistsAdjBwd tp p12 eMGF rF12 body)
     in MkPreEquiv fg bwd

-- | Identity morphism on any object of @Set[P]@ (given by @eqX@ itself).
idTriMor ::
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
    TriObj prop ent meetR reidxR x okX eqX ->
    TriMor prop ent meetR reidxR exR x okX eqX x okX eqX eqX
idTriMor tp objX =
    let hpX = trFiber tp @x @okX
        hpXXX = trFiber tp @(TriTriple x x x) @(TripleOk x x x okX okX okX)
        p12 = proj12SetFun @x @x @x @okX @okX @okX
        p23 = proj23SetFun @x @x @x @okX @okX @okX
        p13 = proj13SetFun @x @x @x @okX @okX @okX
        p21 = proj21SetFun @x @x @x @okX @okX @okX
        swap12 = swap12SetFun @x @x @x @okX @okX @okX
        swX = swapSetFun @x @x @okX @okX
        diagX = diagSetFun @x @okX
        fstXX = fstSetFun @x @x @okX @okX
        idX = idSetFun @x @okX
        extP21 :: SetFunExtEq (TriTriple x x x) (TriPair x x) (TripleOk x x x okX okX okX) (Proj21Rel x x x) (TriCompRel (TriTriple x x x) (TriPair x x) (TriPair x x) (SwapRel x x) (Proj12Rel x x x))
        extP21 = MkSetFunExtEq (\(MkTripleOk _ _ _) MkProj21Rel -> MkTriCompRel MkProj12Rel MkSwapRel) (\_ (MkTriCompRel MkProj12Rel MkSwapRel) -> MkProj21Rel)
        extS12 :: SetFunExtEq (TriTriple x x x) (TriPair x x) (TripleOk x x x okX okX okX) (Proj21Rel x x x) (TriCompRel (TriTriple x x x) (TriTriple x x x) (TriPair x x) (Proj12Rel x x x) (Swap12Rel x x x))
        extS12 = MkSetFunExtEq (\(MkTripleOk _ _ _) MkProj21Rel -> MkTriCompRel MkSwap12Rel MkProj12Rel) (\_ (MkTriCompRel MkSwap12Rel MkProj12Rel) -> MkProj21Rel)
        extS23 :: SetFunExtEq (TriTriple x x x) (TriPair x x) (TripleOk x x x okX okX okX) (Proj13Rel x x x) (TriCompRel (TriTriple x x x) (TriTriple x x x) (TriPair x x) (Proj23Rel x x x) (Swap12Rel x x x))
        extS23 = MkSetFunExtEq (\(MkTripleOk _ _ _) MkProj13Rel -> MkTriCompRel MkSwap12Rel MkProj23Rel) (\_ (MkTriCompRel MkSwap12Rel MkProj23Rel) -> MkProj13Rel)
        extS13 :: SetFunExtEq (TriTriple x x x) (TriPair x x) (TripleOk x x x okX okX okX) (Proj23Rel x x x) (TriCompRel (TriTriple x x x) (TriTriple x x x) (TriPair x x) (Proj13Rel x x x) (Swap12Rel x x x))
        extS13 = MkSetFunExtEq (\(MkTripleOk _ _ _) MkProj23Rel -> MkTriCompRel MkSwap12Rel MkProj13Rel) (\_ (MkTriCompRel MkSwap12Rel MkProj13Rel) -> MkProj23Rel)
        extFstDiag :: SetFunExtEq x x okX (IdRel x) (TriCompRel x (TriPair x x) x (FstRel x x) (DiagRel x))
        extFstDiag = MkSetFunExtEq (\_ MkIdRel -> MkTriCompRel MkDiagRel MkFstRel) (\_ (MkTriCompRel MkDiagRel MkFstRel) -> MkIdRel)
        symTrans12 ::
            forall (e12 :: TPred prop (TriTriple x x x)) (e13 :: TPred prop (TriTriple x x x)) (e23 :: TPred prop (TriTriple x x x)) (m1 :: TPred prop (TriTriple x x x)).
            reidxR (TriTriple x x x) (TriPair x x) (TripleOk x x x okX okX okX) (PairOk x x okX okX) (Proj12Rel x x x) eqX e12 ->
            reidxR (TriTriple x x x) (TriPair x x) (TripleOk x x x okX okX okX) (PairOk x x okX okX) (Proj13Rel x x x) eqX e13 ->
            reidxR (TriTriple x x x) (TriPair x x) (TripleOk x x x okX okX okX) (PairOk x x okX okX) (Proj23Rel x x x) eqX e23 ->
            meetR (TriTriple x x x) (TripleOk x x x okX okX okX) e12 e13 m1 ->
            ent (TriTriple x x x) (TripleOk x x x okX okX okX) m1 e23
        symTrans12 r12 r13 r23 mr1 =
            case (trReidxTot tp @(TriPair x x) @(TriPair x x) @(PairOk x x okX okX) @(PairOk x x okX okX) @(SwapRel x x) @eqX swX, trReidxTot tp @(TriTriple x x x) @(TriPair x x) @(TripleOk x x x okX okX okX) @(PairOk x x okX okX) @(Proj21Rel x x x) @eqX p21) of
                (MkSomeTriposPred @eqSw rSw, MkSomeTriposPred r21) ->
                    case trReidxTot tp @(TriTriple x x x) @(TriPair x x) @(TripleOk x x x okX okX okX) @(PairOk x x okX okX) @(Proj12Rel x x x) @eqSw p12 of
                        MkSomeTriposPred rP12Sw ->
                            let toE21 = hpTrans hpXXX (trReidxMono tp p12 r12 rP12Sw (toSym objX rSw)) (preBwd (triReidxCompExt tp p12 swX p21 extP21 rSw rP12Sw r21))
                             in case (trReidxTot tp @(TriTriple x x x) @(TriPair x x) @(TripleOk x x x okX okX okX) @(PairOk x x okX okX) @(Proj12Rel x x x) @eqX p12, trReidxTot tp @(TriTriple x x x) @(TriPair x x) @(TripleOk x x x okX okX okX) @(PairOk x x okX okX) @(Proj23Rel x x x) @eqX p23, trReidxTot tp @(TriTriple x x x) @(TriPair x x) @(TripleOk x x x okX okX okX) @(PairOk x x okX okX) @(Proj13Rel x x x) @eqX p13) of
                                    (MkSomeTriposPred @b12 rb12, MkSomeTriposPred @b23 rb23, MkSomeTriposPred @b13 rb13) ->
                                        case hpMeet hpXXX (allOk @b12) (allOk @b23) of
                                            MkSomeMeet @bm _ mrbm _ ->
                                                case (trReidxTot tp @(TriTriple x x x) @(TriTriple x x x) @(TripleOk x x x okX okX okX) @(TripleOk x x x okX okX okX) @(Swap12Rel x x x) @b12 swap12, trReidxTot tp @(TriTriple x x x) @(TriTriple x x x) @(TripleOk x x x okX okX okX) @(TripleOk x x x okX okX okX) @(Swap12Rel x x x) @b23 swap12, trReidxTot tp @(TriTriple x x x) @(TriTriple x x x) @(TripleOk x x x okX okX okX) @(TripleOk x x x okX okX okX) @(Swap12Rel x x x) @b13 swap12, trReidxTot tp @(TriTriple x x x) @(TriTriple x x x) @(TripleOk x x x okX okX okX) @(TripleOk x x x okX okX okX) @(Swap12Rel x x x) @bm swap12) of
                                                    (MkSomeTriposPred @sb12 rsb12, MkSomeTriposPred @sb23 rsb23, MkSomeTriposPred rsb13, MkSomeTriposPred rsbm) ->
                                                        case hpMeet hpXXX (allOk @sb12) (allOk @sb23) of
                                                            MkSomeMeet _ mrsb _ ->
                                                                let c1 = hpTrans hpXXX (triMeetL tp mr1) (hpTrans hpXXX toE21 (preFwd (triReidxCompExt tp swap12 p12 p21 extS12 rb12 rsb12 r21)))
                                                                    c2 = hpTrans hpXXX (triMeetR tp mr1) (preFwd (triReidxCompExt tp swap12 p23 p13 extS23 rb23 rsb23 r13))
                                                                    toSM = hpTrans hpXXX (triMeetIntro tp mrsb c1 c2) (preBwd (triReidxMeetEq tp swap12 mrbm rsb12 rsb23 rsbm mrsb))
                                                                    toSB13 = trReidxMono tp swap12 rsbm rsb13 (toTrans objX rb12 rb23 rb13 mrbm)
                                                                 in hpTrans hpXXX toSM (hpTrans hpXXX toSB13 (preBwd (triReidxCompExt tp swap12 p13 p23 extS13 rb13 rsb13 r23)))
     in MkTriMor
            { tmDom = objX
            , tmCod = objX
            , tmStrictL = toStrictL tp objX
            , tmStrictR = toStrictR tp objX
            , tmExtL = symTrans12
            , tmExtR = toTrans objX
            , tmSingleVal = symTrans12
            , tmTotal = \ @_ @exF rDiag rExF ->
                case (trReidxTot tp @(TriPair x x) @x @(PairOk x x okX okX) @okX @(FstRel x x) @exF fstXX, trReidxTot tp @x @x @okX @okX @(IdRel x) @exF idX) of
                    (MkSomeTriposPred @fstExF rFstExF, MkSomeTriposPred rIdExF) ->
                        case trReidxTot tp @x @(TriPair x x) @okX @(PairOk x x okX okX) @(DiagRel x) @fstExF diagX of
                            MkSomeTriposPred rDiagFstEx ->
                                let step1 = trReidxMono tp diagX rDiag rDiagFstEx (trExistsAdjFwd tp fstXX rExF rFstExF (hpRefl hpX MkAllOk))
                                    step2 = preBwd (triReidxCompExt tp diagX fstXX idX extFstDiag rFstExF rDiagFstEx rIdExF)
                                 in hpTrans hpX step1 (hpTrans hpX step2 (preFwd (trReidxId tp rIdExF)))
            }

-- | Strictly positive 1-ary existential package over a plain type kind.
data Some1 (p1 :: Type) (c :: p1 -> Type) where
    MkSome1 :: forall {p1 :: Type} {c :: p1 -> Type} (x1 :: p1). c x1 -> Some1 p1 c

-- | Strictly positive 2-ary existential package over plain type kinds.
data Some2 (p1 :: Type) (p2 :: Type) (c :: p1 -> p2 -> Type) where
    MkSome2 :: forall {p1 :: Type} {p2 :: Type} {c :: p1 -> p2 -> Type} (x1 :: p1) (x2 :: p2). c x1 x2 -> Some2 p1 p2 c

-- | Strictly positive 3-ary existential package over plain type kinds.
data Some3 (p1 :: Type) (p2 :: Type) (p3 :: Type) (c :: p1 -> p2 -> p3 -> Type) where
    MkSome3 ::
        forall {p1 :: Type} {p2 :: Type} {p3 :: Type} {c :: p1 -> p2 -> p3 -> Type} (x1 :: p1) (x2 :: p2) (x3 :: p3).
        c x1 x2 x3 ->
        Some3 p1 p2 p3 c

-- | Strictly positive 4-ary existential package over plain type kinds.
data Some4 (p1 :: Type) (p2 :: Type) (p3 :: Type) (p4 :: Type) (c :: p1 -> p2 -> p3 -> p4 -> Type) where
    MkSome4 ::
        forall {p1 :: Type} {p2 :: Type} {p3 :: Type} {p4 :: Type} {c :: p1 -> p2 -> p3 -> p4 -> Type} (x1 :: p1) (x2 :: p2) (x3 :: p3) (x4 :: p4).
        c x1 x2 x3 x4 ->
        Some4 p1 p2 p3 p4 c

-- | First-order specification of relational composition @g . f@ in @Set[P]@.
type TriCompSpec ::
    forall (prop :: Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type) ->
    forall (x :: Type) (y :: Type) (z :: Type) ->
    (x -> Type) ->
    (y -> Type) ->
    (z -> Type) ->
    TPred prop (TriPair x y) ->
    TPred prop (TriPair y z) ->
    TPred prop (TriTriple x y z) ->
    TPred prop (TriTriple x y z) ->
    TPred prop (TriTriple x y z) ->
    TPred prop (TriPair x z) ->
    Type
data TriCompSpec prop meetR reidxR exR x y z okX okY okZ relF relG f12 g23 fg relGF where
    MkTriCompSpec ::
        forall
            {prop :: Type}
            {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
            {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
            {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
            {x :: Type}
            {y :: Type}
            {z :: Type}
            {okX :: x -> Type}
            {okY :: y -> Type}
            {okZ :: z -> Type}
            {relF :: TPred prop (TriPair x y)}
            {relG :: TPred prop (TriPair y z)}
            {f12 :: TPred prop (TriTriple x y z)}
            {g23 :: TPred prop (TriTriple x y z)}
            {fg :: TPred prop (TriTriple x y z)}
            {relGF :: TPred prop (TriPair x z)}.
        reidxR (TriTriple x y z) (TriPair x y) (TripleOk x y z okX okY okZ) (PairOk x y okX okY) (Proj12Rel x y z) relF f12 ->
        reidxR (TriTriple x y z) (TriPair y z) (TripleOk x y z okX okY okZ) (PairOk y z okY okZ) (Proj23Rel x y z) relG g23 ->
        meetR (TriTriple x y z) (TripleOk x y z okX okY okZ) f12 g23 fg ->
        exR (TriTriple x y z) (TriPair x z) (TripleOk x y z okX okY okZ) (PairOk x z okX okZ) (Proj13Rel x y z) fg relGF ->
        TriCompSpec prop meetR reidxR exR x y z okX okY okZ relF relG f12 g23 fg relGF

-- | Strictly positive existential package of a composite relation @g . f@.
type SomeTriComp ::
    forall (prop :: Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type) ->
    forall (x :: Type) (y :: Type) (z :: Type) ->
    (x -> Type) ->
    (y -> Type) ->
    (z -> Type) ->
    TPred prop (TriPair x y) ->
    TPred prop (TriPair y z) ->
    Type
type SomeTriComp prop meetR reidxR exR x y z okX okY okZ relF relG =
    Some4
        (TPred prop (TriTriple x y z))
        (TPred prop (TriTriple x y z))
        (TPred prop (TriTriple x y z))
        (TPred prop (TriPair x z))
        (TriCompSpec prop meetR reidxR exR x y z okX okY okZ relF relG)

-- | Every composable pair of relations in @Set[P]@ has a composite predicate.
triCompTot ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    forall
        (x :: Type)
        (y :: Type)
        (z :: Type)
        (okX :: x -> Type)
        (okY :: y -> Type)
        (okZ :: z -> Type)
        (relF :: TPred prop (TriPair x y))
        (relG :: TPred prop (TriPair y z)).
    SomeTriComp prop meetR reidxR exR x y z okX okY okZ relF relG
triCompTot tp @x @y @z @okX @okY @okZ @relF @relG =
    let p12 = proj12SetFun @x @y @z @okX @okY @okZ
        p23 = proj23SetFun @x @y @z @okX @okY @okZ
        p13 = proj13SetFun @x @y @z @okX @okY @okZ
        hp = trFiber tp @(TriTriple x y z) @(TripleOk x y z okX okY okZ)
     in case (trReidxTot tp @(TriTriple x y z) @(TriPair x y) @(TripleOk x y z okX okY okZ) @(PairOk x y okX okY) @(Proj12Rel x y z) @relF p12, trReidxTot tp @(TriTriple x y z) @(TriPair y z) @(TripleOk x y z okX okY okZ) @(PairOk y z okY okZ) @(Proj23Rel x y z) @relG p23) of
            (MkSomeTriposPred @f12 r12, MkSomeTriposPred @g23 r23) ->
                case hpMeet hp (allOk @f12) (allOk @g23) of
                    MkSomeMeet @fg _ mrFG _ ->
                        case trExistsTot tp @(TriTriple x y z) @(TriPair x z) @(TripleOk x y z okX okY okZ) @(PairOk x z okX okZ) @(Proj13Rel x y z) @fg p13 of
                            MkSomeTriposPred e13 ->
                                MkSome4 (MkTriCompSpec r12 r23 mrFG e13)

-- | Congruence of relational composition with respect to bi-entailment.
triCompCong ::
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
        {y :: Type}
        {z :: Type}
        {okX :: x -> Type}
        {okY :: y -> Type}
        {okZ :: z -> Type}
        {f1 :: TPred prop (TriPair x y)}
        {f2 :: TPred prop (TriPair x y)}
        {g1 :: TPred prop (TriPair y z)}
        {g2 :: TPred prop (TriPair y z)}
        {f12a :: TPred prop (TriTriple x y z)}
        {g23a :: TPred prop (TriTriple x y z)}
        {fga :: TPred prop (TriTriple x y z)}
        {gf1 :: TPred prop (TriPair x z)}
        {f12b :: TPred prop (TriTriple x y z)}
        {g23b :: TPred prop (TriTriple x y z)}
        {fgb :: TPred prop (TriTriple x y z)}
        {gf2 :: TPred prop (TriPair x z)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriCompSpec prop meetR reidxR exR x y z okX okY okZ f1 g1 f12a g23a fga gf1 ->
    TriCompSpec prop meetR reidxR exR x y z okX okY okZ f2 g2 f12b g23b fgb gf2 ->
    TriMorEq prop ent x okX y okY f1 f2 ->
    TriMorEq prop ent y okY z okZ g1 g2 ->
    TriMorEq prop ent x okX z okZ gf1 gf2
triCompCong tp (MkTriCompSpec r12a r23a mra ea) (MkTriCompSpec r12b r23b mrb eb) (MkPreEquiv ff fb) (MkPreEquiv gf gb) =
    let p12 = proj12SetFun @x @y @z @okX @okY @okZ
        p23 = proj23SetFun @x @y @z @okX @okY @okZ
        p13 = proj13SetFun @x @y @z @okX @okY @okZ
     in MkPreEquiv
            (triposExistsMono tp p13 ea eb (triMeetCong tp mra mrb (trReidxMono tp p12 r12a r12b ff) (trReidxMono tp p23 r23a r23b gf)))
            (triposExistsMono tp p13 eb ea (triMeetCong tp mrb mra (trReidxMono tp p12 r12b r12a fb) (trReidxMono tp p23 r23b r23a gb)))

-- | Composite of two valid functional relations in @Set[P]@ is a valid functional relation.
compTriMor ::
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
        {z :: Type}
        {okZ :: z -> Type}
        {eqZ :: TPred prop (TriPair z z)}
        {relF :: TPred prop (TriPair x y)}
        {relG :: TPred prop (TriPair y z)}
        {f12 :: TPred prop (TriTriple x y z)}
        {g23 :: TPred prop (TriTriple x y z)}
        {fg :: TPred prop (TriTriple x y z)}
        {relGF :: TPred prop (TriPair x z)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMor prop ent meetR reidxR exR y okY eqY z okZ eqZ relG ->
    TriMor prop ent meetR reidxR exR x okX eqX y okY eqY relF ->
    TriCompSpec prop meetR reidxR exR x y z okX okY okZ relF relG f12 g23 fg relGF ->
    TriMor prop ent meetR reidxR exR x okX eqX z okZ eqZ relGF
compTriMor tp morG morF (MkTriCompSpec r12 r23 mrFG e13) =
    let p12 = proj12SetFun @x @y @z @okX @okY @okZ
        p23 = proj23SetFun @x @y @z @okX @okY @okZ
        p13 = proj13SetFun @x @y @z @okX @okY @okZ
        hpXYZ = trFiber tp @(TriTriple x y z) @(TripleOk x y z okX okY okZ)
        hpX = trFiber tp @x @okX
        hpXY = trFiber tp @(TriPair x y) @(PairOk x y okX okY)
        dfXY = diagFstSetFun @x @y @okX @okY
        dfXZ = diagFstSetFun @x @z @okX @okZ
        dsYZ = diagSndSetFun @y @z @okY @okZ
        dsXZ = diagSndSetFun @x @z @okX @okZ
        extDf :: SetFunExtEq (TriTriple x y z) (TriPair x x) (TripleOk x y z okX okY okZ) (TriCompRel (TriTriple x y z) (TriPair x y) (TriPair x x) (DiagFstRel x y) (Proj12Rel x y z)) (TriCompRel (TriTriple x y z) (TriPair x z) (TriPair x x) (DiagFstRel x z) (Proj13Rel x y z))
        extDf = MkSetFunExtEq (\_ (MkTriCompRel MkProj12Rel MkDiagFstRel) -> MkTriCompRel MkProj13Rel MkDiagFstRel) (\_ (MkTriCompRel MkProj13Rel MkDiagFstRel) -> MkTriCompRel MkProj12Rel MkDiagFstRel)
        extDs :: SetFunExtEq (TriTriple x y z) (TriPair z z) (TripleOk x y z okX okY okZ) (TriCompRel (TriTriple x y z) (TriPair y z) (TriPair z z) (DiagSndRel y z) (Proj23Rel x y z)) (TriCompRel (TriTriple x y z) (TriPair x z) (TriPair z z) (DiagSndRel x z) (Proj13Rel x y z))
        extDs = MkSetFunExtEq (\_ (MkTriCompRel MkProj23Rel MkDiagSndRel) -> MkTriCompRel MkProj13Rel MkDiagSndRel) (\_ (MkTriCompRel MkProj13Rel MkDiagSndRel) -> MkTriCompRel MkProj23Rel MkDiagSndRel)
     in MkTriMor
            { tmDom = tmDom morF
            , tmCod = tmCod morG
            , tmStrictL = \ @eqXX_XZ rDfXZ ->
                case (trReidxTot tp @(TriPair x y) @(TriPair x x) @(PairOk x y okX okY) @(PairOk x x okX okX) @(DiagFstRel x y) @eqX dfXY, trReidxTot tp @(TriTriple x y z) @(TriPair x z) @(TripleOk x y z okX okY okZ) @(PairOk x z okX okZ) @(Proj13Rel x y z) @eqXX_XZ p13) of
                    (MkSomeTriposPred @eqXX_XY rDfXY, MkSomeTriposPred rP13DfXZ) ->
                        case (trReidxTot tp @(TriTriple x y z) @(TriPair x y) @(TripleOk x y z okX okY okZ) @(PairOk x y okX okY) @(Proj12Rel x y z) @eqXX_XY p12, trReidxTot tp @(TriTriple x y z) @(TriPair x x) @(TripleOk x y z okX okY okZ) @(PairOk x x okX okX) @(TriCompRel (TriTriple x y z) (TriPair x y) (TriPair x x) (DiagFstRel x y) (Proj12Rel x y z)) @eqX (compSetFun dfXY p12), trReidxTot tp @(TriTriple x y z) @(TriPair x x) @(TripleOk x y z okX okY okZ) @(PairOk x x okX okX) @(TriCompRel (TriTriple x y z) (TriPair x z) (TriPair x x) (DiagFstRel x z) (Proj13Rel x y z)) @eqX (compSetFun dfXZ p13)) of
                            (MkSomeTriposPred rP12DfXY, MkSomeTriposPred rC1, MkSomeTriposPred rC2) ->
                                let step1 = hpTrans hpXYZ (triMeetL tp mrFG) (trReidxMono tp p12 r12 rP12DfXY (tmStrictL morF rDfXY))
                                    step2 = hpTrans hpXYZ (preBwd (trReidxComp tp dfXY p12 rDfXY rP12DfXY rC1)) (hpTrans hpXYZ (preFwd (triReidxExtEq tp (compSetFun dfXY p12) (compSetFun dfXZ p13) extDf rC1 rC2)) (preFwd (trReidxComp tp dfXZ p13 rDfXZ rP13DfXZ rC2)))
                                 in trExistsAdjBwd tp p13 e13 rP13DfXZ (hpTrans hpXYZ step1 step2)
            , tmStrictR = \ @eqZZ_XZ rDsXZ ->
                case (trReidxTot tp @(TriPair y z) @(TriPair z z) @(PairOk y z okY okZ) @(PairOk z z okZ okZ) @(DiagSndRel y z) @eqZ dsYZ, trReidxTot tp @(TriTriple x y z) @(TriPair x z) @(TripleOk x y z okX okY okZ) @(PairOk x z okX okZ) @(Proj13Rel x y z) @eqZZ_XZ p13) of
                    (MkSomeTriposPred @eqZZ_YZ rDsYZ, MkSomeTriposPred rP13DsXZ) ->
                        case (trReidxTot tp @(TriTriple x y z) @(TriPair y z) @(TripleOk x y z okX okY okZ) @(PairOk y z okY okZ) @(Proj23Rel x y z) @eqZZ_YZ p23, trReidxTot tp @(TriTriple x y z) @(TriPair z z) @(TripleOk x y z okX okY okZ) @(PairOk z z okZ okZ) @(TriCompRel (TriTriple x y z) (TriPair y z) (TriPair z z) (DiagSndRel y z) (Proj23Rel x y z)) @eqZ (compSetFun dsYZ p23), trReidxTot tp @(TriTriple x y z) @(TriPair z z) @(TripleOk x y z okX okY okZ) @(PairOk z z okZ okZ) @(TriCompRel (TriTriple x y z) (TriPair x z) (TriPair z z) (DiagSndRel x z) (Proj13Rel x y z)) @eqZ (compSetFun dsXZ p13)) of
                            (MkSomeTriposPred rP23DsYZ, MkSomeTriposPred rC1, MkSomeTriposPred rC2) ->
                                let step1 = hpTrans hpXYZ (triMeetR tp mrFG) (trReidxMono tp p23 r23 rP23DsYZ (tmStrictR morG rDsYZ))
                                    step2 = hpTrans hpXYZ (preBwd (trReidxComp tp dsYZ p23 rDsYZ rP23DsYZ rC1)) (hpTrans hpXYZ (preFwd (triReidxExtEq tp (compSetFun dsYZ p23) (compSetFun dsXZ p13) extDs rC1 rC2)) (preFwd (trReidxComp tp dsXZ p13 rDsXZ rP13DsXZ rC2)))
                                 in trExistsAdjBwd tp p13 e13 rP13DsXZ (hpTrans hpXYZ step1 step2)
            , tmExtL = \ @ex12 @_ @gf23 @_ rEx12 rGF13 rGF23 mr1 ->
                -- Over TriTriple x x z (x1, x2, z): pull back Proj13 : X x Y x Z -> X x Z along Proj13 : X x X x Z -> X x Z via TriQuad x x y z!
                let hpXXZ = trFiber tp @(TriTriple x x z) @(TripleOk x x z okX okX okZ)
                    hpXXYZ = trFiber tp @(TriQuad x x y z) @(QuadOk x x y z okX okX okY okZ)
                    q124 = q124SetFun @x @x @y @z @okX @okX @okY @okZ
                    q134 = q134SetFun @x @x @y @z @okX @okX @okY @okZ
                    q234 = q234SetFun @x @x @y @z @okX @okX @okY @okZ
                    q123 = q123SetFun @x @x @y @z @okX @okX @okY @okZ
                    q12 = q12SetFun @x @x @y @z @okX @okX @okY @okZ
                    q13 =
                        MkSetFun
                            { sfTotal = \(MkQuadOk oa _ oc _) -> MkSomeRelOut (MkPairOk oa oc) MkQ13Rel
                            , sfFun = \_ MkQ13Rel MkQ13Rel -> Refl
                            , sfCodOk = \(MkQuadOk oa _ oc _) MkQ13Rel -> MkPairOk oa oc
                            } ::
                            SetFun (TriQuad x x y z) (TriPair x y) (QuadOk x x y z okX okX okY okZ) (PairOk x y okX okY) (Q13Rel x x y z)
                    q23 = q23SetFun @x @x @y @z @okX @okX @okY @okZ
                    q34 = q34SetFun @x @x @y @z @okX @okX @okY @okZ
                    p13XXZ = proj13SetFun @x @x @z @okX @okX @okZ
                    p23XXZ = proj23SetFun @x @x @z @okX @okX @okZ
                    p12XXZ = proj12SetFun @x @x @z @okX @okX @okZ
                    p12XXY = proj12SetFun @x @x @y @okX @okX @okY
                    p13XXY = proj13SetFun @x @x @y @okX @okX @okY
                    p23XXY = proj23SetFun @x @x @y @okX @okX @okY
                    pbExtL :: SetPullback (TriTriple x y z) (TriTriple x x z) (TriPair x z) (TriQuad x x y z) (TripleOk x y z okX okY okZ) (TripleOk x x z okX okX okZ) (PairOk x z okX okZ) (QuadOk x x y z okX okX okY okZ) (Proj13Rel x y z) (Proj13Rel x x z) (Q134Rel x x y z) (Q124Rel x x y z)
                    pbExtL =
                        MkSetPullback
                            { spF = p13
                            , spG = p13XXZ
                            , spP1 = q134
                            , spP2 = q124
                            , spComm = \_ MkQ134Rel MkQ124Rel MkProj13Rel MkProj13Rel -> Refl
                            , spFill = \(MkTripleOk ox1 oy oz) (MkTripleOk _ ox2 _) MkProj13Rel MkProj13Rel ->
                                MkSomePbWitness (MkQuadOk ox1 ox2 oy oz) MkQ134Rel MkQ124Rel
                            }
                 in case (trReidxTot tp @(TriQuad x x y z) @(TriTriple x y z) @(QuadOk x x y z okX okX okY okZ) @(TripleOk x y z okX okY okZ) @(Q134Rel x x y z) @fg q134, trReidxTot tp @(TriQuad x x y z) @(TriTriple x x z) @(QuadOk x x y z okX okX okY okZ) @(TripleOk x x z okX okX okZ) @(Q124Rel x x y z) @ex12 q124, trReidxTot tp @(TriQuad x x y z) @(TriTriple x x z) @(QuadOk x x y z okX okX okY okZ) @(TripleOk x x z okX okX okZ) @(Q124Rel x x y z) @gf23 q124) of
                        (MkSomeTriposPred @q134FG rQ134FG, MkSomeTriposPred @q124Ex12 rQ124Ex12, MkSomeTriposPred rQ124GF23) ->
                            case (trExistsTot tp @(TriQuad x x y z) @(TriTriple x x z) @(QuadOk x x y z okX okX okY okZ) @(TripleOk x x z okX okX okZ) @(Q124Rel x x y z) @q134FG q124, hpMeet hpXXYZ (allOk @q124Ex12) (allOk @q134FG)) of
                                (MkSomeTriposPred @exQ124 eQ124, MkSomeMeet @mQ _ mrQ isMQ) ->
                                    case (trExistsTot tp @(TriQuad x x y z) @(TriTriple x x z) @(QuadOk x x y z okX okX okY okZ) @(TripleOk x x z okX okX okZ) @(Q124Rel x x y z) @mQ q124, hpMeet hpXXZ (allOk @ex12) (allOk @exQ124)) of
                                        (MkSomeTriposPred eMQ, MkSomeMeet _ mrExQ isMExQ) ->
                                            let toFrob =
                                                    hpTrans
                                                        hpXXZ
                                                        (triMeetCong tp mr1 mrExQ (hpRefl hpXXZ MkAllOk) (preBwd (trBCExists tp pbExtL rQ134FG eQ124 e13 rGF13)))
                                                        (preBwd (triposFrobenius tp q124 rQ124Ex12 isMQ eMQ eQ124 isMExQ))
                                                body =
                                                    case (trReidxTot tp @(TriQuad x x y z) @(TriPair x x) @(QuadOk x x y z okX okX okY okZ) @(PairOk x x okX okX) @(Q12Rel x x y z) @eqX q12, trReidxTot tp @(TriQuad x x y z) @(TriPair x y) @(QuadOk x x y z okX okX okY okZ) @(PairOk x y okX okY) @(Q13Rel x x y z) @relF q13, trReidxTot tp @(TriQuad x x y z) @(TriPair x y) @(QuadOk x x y z okX okX okY okZ) @(PairOk x y okX okY) @(Q23Rel x x y z) @relF q23, trReidxTot tp @(TriQuad x x y z) @(TriPair y z) @(QuadOk x x y z okX okX okY okZ) @(PairOk y z okY okZ) @(Q34Rel x x y z) @relG q34, trReidxTot tp @(TriQuad x x y z) @(TriTriple x y z) @(QuadOk x x y z okX okX okY okZ) @(TripleOk x y z okX okY okZ) @(Q234Rel x x y z) @fg q234) of
                                                        (MkSomeTriposPred rQEx12, MkSomeTriposPred rQF13, MkSomeTriposPred rQF23, MkSomeTriposPred rQG34, MkSomeTriposPred rQ234FG) ->
                                                            case (trReidxTot tp @(TriQuad x x y z) @(TriTriple x y z) @(QuadOk x x y z okX okX okY okZ) @(TripleOk x y z okX okY okZ) @(Q134Rel x x y z) @f12 q134, trReidxTot tp @(TriQuad x x y z) @(TriTriple x y z) @(QuadOk x x y z okX okX okY okZ) @(TripleOk x y z okX okY okZ) @(Q134Rel x x y z) @g23 q134, trReidxTot tp @(TriQuad x x y z) @(TriTriple x y z) @(QuadOk x x y z okX okX okY okZ) @(TripleOk x y z okX okY okZ) @(Q234Rel x x y z) @f12 q234, trReidxTot tp @(TriQuad x x y z) @(TriTriple x y z) @(QuadOk x x y z okX okX okY okZ) @(TripleOk x y z okX okY okZ) @(Q234Rel x x y z) @g23 q234, trReidxTot tp @(TriTriple x x y) @(TriPair x x) @(TripleOk x x y okX okX okY) @(PairOk x x okX okX) @(Proj12Rel x x y) @eqX p12XXY, trReidxTot tp @(TriTriple x x y) @(TriPair x y) @(TripleOk x x y okX okX okY) @(PairOk x y okX okY) @(Proj13Rel x x y) @relF p13XXY, trReidxTot tp @(TriTriple x x y) @(TriPair x y) @(TripleOk x x y okX okX okY) @(PairOk x y okX okY) @(Proj23Rel x x y) @relF p23XXY) of
                                                                (MkSomeTriposPred @q134F12 rQ134F12, MkSomeTriposPred @q134G23 rQ134G23, MkSomeTriposPred @q234F12 rQ234F12, MkSomeTriposPred @q234G23 rQ234G23, MkSomeTriposPred @tEx12 rTEx12, MkSomeTriposPred @tF13 rTF13, MkSomeTriposPred @tF23 rTF23) ->
                                                                    case (hpMeet hpXXYZ (allOk @q134F12) (allOk @q134G23), hpMeet hpXXYZ (allOk @q234F12) (allOk @q234G23), hpMeet (trFiber tp @(TriTriple x x y) @(TripleOk x x y okX okX okY)) (allOk @tEx12) (allOk @tF13)) of
                                                                        (MkSomeMeet _ mr134 _, MkSomeMeet _ mr234 _, MkSomeMeet @tm _ mrTM _) ->
                                                                            case (trReidxTot tp @(TriQuad x x y z) @(TriTriple x x y) @(QuadOk x x y z okX okX okY okZ) @(TripleOk x x y okX okX okY) @(Q123Rel x x y z) @tEx12 q123, trReidxTot tp @(TriQuad x x y z) @(TriTriple x x y) @(QuadOk x x y z okX okX okY okZ) @(TripleOk x x y okX okX okY) @(Q123Rel x x y z) @tF13 q123, trReidxTot tp @(TriQuad x x y z) @(TriTriple x x y) @(QuadOk x x y z okX okX okY okZ) @(TripleOk x x y okX okX okY) @(Q123Rel x x y z) @tF23 q123, trReidxTot tp @(TriQuad x x y z) @(TriTriple x x y) @(QuadOk x x y z okX okX okY okZ) @(TripleOk x x y okX okX okY) @(Q123Rel x x y z) @tm q123, trReidxTot tp @(TriTriple x y z) @(TriPair x z) @(TripleOk x y z okX okY okZ) @(PairOk x z okX okZ) @(Proj13Rel x y z) @relGF p13) of
                                                                                (MkSomeTriposPred @qtEx12 rQTEx12, MkSomeTriposPred @qtF13 rQTF13, MkSomeTriposPred rQTF23, MkSomeTriposPred rQTM, MkSomeTriposPred @p13GF rP13GF) ->
                                                                                    case (hpMeet hpXXYZ (allOk @qtEx12) (allOk @qtF13), trReidxTot tp @(TriQuad x x y z) @(TriTriple x y z) @(QuadOk x x y z okX okX okY okZ) @(TripleOk x y z okX okY okZ) @(Q234Rel x x y z) @p13GF q234, trReidxTot tp @(TriQuad x x y z) @(TriPair x z) @(QuadOk x x y z okX okX okY okZ) @(PairOk x z okX okZ) @(Q24Rel x x y z) @relGF q24) of
                                                                                        (MkSomeMeet _ mrQT _, MkSomeTriposPred rQ234P13GF, MkSomeTriposPred rQ24GF) ->
                                                                                            let getEx12 = hpTrans hpXXYZ (triMeetL tp mrQ) (preBwd (triReidxCompExt tp q124 p12XXZ q12 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ12Rel -> MkTriCompRel MkQ124Rel MkProj12Rel) (\_ (MkTriCompRel MkQ124Rel MkProj12Rel) -> MkQ12Rel)) rEx12 rQ124Ex12 rQEx12))
                                                                                                split134 = hpTrans hpXXYZ (triMeetR tp mrQ) (preFwd (triReidxMeetEq tp q134 mrFG rQ134F12 rQ134G23 rQ134FG mr134))
                                                                                                getF13 = hpTrans hpXXYZ split134 (hpTrans hpXXYZ (triMeetL tp mr134) (preBwd (triReidxCompExt tp q134 p12 q13 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ13Rel -> MkTriCompRel MkQ134Rel MkProj12Rel) (\_ (MkTriCompRel MkQ134Rel MkProj12Rel) -> MkQ13Rel)) r12 rQ134F12 rQF13)))
                                                                                                getG34 = hpTrans hpXXYZ split134 (hpTrans hpXXYZ (triMeetR tp mr134) (preBwd (triReidxCompExt tp q134 p23 q34 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ34Rel -> MkTriCompRel MkQ134Rel MkProj23Rel) (\_ (MkTriCompRel MkQ134Rel MkProj23Rel) -> MkQ34Rel)) r23 rQ134G23 rQG34)))
                                                                                                toQTEx = hpTrans hpXXYZ getEx12 (preFwd (triReidxCompExt tp q123 p12XXY q12 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ12Rel -> MkTriCompRel MkQ123Rel MkProj12Rel) (\_ (MkTriCompRel MkQ123Rel MkProj12Rel) -> MkQ12Rel)) rTEx12 rQTEx12 rQEx12))
                                                                                                toQTF13 = hpTrans hpXXYZ getF13 (preFwd (triReidxCompExt tp q123 p13XXY q13 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ13Rel -> MkTriCompRel MkQ123Rel MkProj13Rel) (\_ (MkTriCompRel MkQ123Rel MkProj13Rel) -> MkQ13Rel)) rTF13 rQTF13 rQF13))
                                                                                                toF23 = hpTrans hpXXYZ (hpTrans hpXXYZ (triMeetIntro tp mrQT toQTEx toQTF13) (preBwd (triReidxMeetEq tp q123 mrTM rQTEx12 rQTF13 rQTM mrQT))) (hpTrans hpXXYZ (trReidxMono tp q123 rQTM rQTF23 (tmExtL morF rTEx12 rTF13 rTF23 mrTM)) (preBwd (triReidxCompExt tp q123 p23XXY q23 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ23Rel -> MkTriCompRel MkQ123Rel MkProj23Rel) (\_ (MkTriCompRel MkQ123Rel MkProj23Rel) -> MkQ23Rel)) rTF23 rQTF23 rQF23)))
                                                                                                to234F12 = hpTrans hpXXYZ toF23 (preFwd (triReidxCompExt tp q234 p12 q23 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ23Rel -> MkTriCompRel MkQ234Rel MkProj12Rel) (\_ (MkTriCompRel MkQ234Rel MkProj12Rel) -> MkQ23Rel)) r12 rQ234F12 rQF23))
                                                                                                to234G23 = hpTrans hpXXYZ getG34 (preFwd (triReidxCompExt tp q234 p23 q34 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ34Rel -> MkTriCompRel MkQ234Rel MkProj23Rel) (\_ (MkTriCompRel MkQ234Rel MkProj23Rel) -> MkQ34Rel)) r23 rQ234G23 rQG34))
                                                                                                toQ234FG = hpTrans hpXXYZ (triMeetIntro tp mr234 to234F12 to234G23) (preBwd (triReidxMeetEq tp q234 mrFG rQ234F12 rQ234G23 rQ234FG mr234))
                                                                                                toQ24GF = hpTrans hpXXYZ toQ234FG (hpTrans hpXXYZ (trReidxMono tp q234 rQ234FG rQ234P13GF (trExistsAdjFwd tp p13 e13 rP13GF (hpRefl (trFiber tp @(TriPair x z) @(PairOk x z okX okZ)) MkAllOk))) (preBwd (triReidxCompExt tp q234 p13 q24 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ24Rel -> MkTriCompRel MkQ234Rel MkProj13Rel) (\_ (MkTriCompRel MkQ234Rel MkProj13Rel) -> MkQ24Rel)) rP13GF rQ234P13GF rQ24GF)))
                                                                                             in hpTrans hpXXYZ toQ24GF (preFwd (triReidxCompExt tp q124 p23XXZ q24 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ24Rel -> MkTriCompRel MkQ124Rel MkProj23Rel) (\_ (MkTriCompRel MkQ124Rel MkProj23Rel) -> MkQ24Rel)) rGF23 rQ124GF23 rQ24GF))
                                                                                  where
                                                                                    q24 :: SetFun (TriQuad x x y z) (TriPair x z) (QuadOk x x y z okX okX okY okZ) (PairOk x z okX okZ) (Q24Rel x x y z)
                                                                                    q24 =
                                                                                        MkSetFun
                                                                                            { sfTotal = \(MkQuadOk _ ob _ od) -> MkSomeRelOut (MkPairOk ob od) MkQ24Rel
                                                                                            , sfFun = \_ MkQ24Rel MkQ24Rel -> Refl
                                                                                            , sfCodOk = \(MkQuadOk _ ob _ od) MkQ24Rel -> MkPairOk ob od
                                                                                            }
                                             in hpTrans hpXXZ toFrob (trExistsAdjBwd tp q124 eMQ rQ124GF23 body)
            , tmExtR = \ @_ @ez23 @gf13 @_ rGF12 rEz23 rGF13 mr1 ->
                -- Dual to tmExtL on TriQuad x y z z (x, y, z1, z2)
                let hpXZZ = trFiber tp @(TriTriple x z z) @(TripleOk x z z okX okZ okZ)
                    hpXYZZ = trFiber tp @(TriQuad x y z z) @(QuadOk x y z z okX okY okZ okZ)
                    q123 = q123SetFun @x @y @z @z @okX @okY @okZ @okZ
                    q134 = q134SetFun @x @y @z @z @okX @okY @okZ @okZ
                    q234 = q234SetFun @x @y @z @z @okX @okY @okZ @okZ
                    q124 = q124SetFun @x @y @z @z @okX @okY @okZ @okZ
                    q12 = q12SetFun @x @y @z @z @okX @okY @okZ @okZ
                    q23 = q23SetFun @x @y @z @z @okX @okY @okZ @okZ
                    q34 = q34SetFun @x @y @z @z @okX @okY @okZ @okZ
                    q14 = q14SetFun @x @y @z @z @okX @okY @okZ @okZ
                    q24 :: SetFun (TriQuad x y z z) (TriPair y z) (QuadOk x y z z okX okY okZ okZ) (PairOk y z okY okZ) (Q24Rel x y z z)
                    q24 =
                        MkSetFun
                            { sfTotal = \(MkQuadOk _ ob _ od) -> MkSomeRelOut (MkPairOk ob od) MkQ24Rel
                            , sfFun = \_ MkQ24Rel MkQ24Rel -> Refl
                            , sfCodOk = \(MkQuadOk _ ob _ od) MkQ24Rel -> MkPairOk ob od
                            }
                    p12XZZ = proj12SetFun @x @z @z @okX @okZ @okZ
                    p23XZZ = proj23SetFun @x @z @z @okX @okZ @okZ
                    p13XZZ = proj13SetFun @x @z @z @okX @okZ @okZ
                    p12YZZ = proj12SetFun @y @z @z @okY @okZ @okZ
                    p23YZZ = proj23SetFun @y @z @z @okY @okZ @okZ
                    p13YZZ = proj13SetFun @y @z @z @okY @okZ @okZ
                    pbExtR :: SetPullback (TriTriple x y z) (TriTriple x z z) (TriPair x z) (TriQuad x y z z) (TripleOk x y z okX okY okZ) (TripleOk x z z okX okZ okZ) (PairOk x z okX okZ) (QuadOk x y z z okX okY okZ okZ) (Proj13Rel x y z) (Proj12Rel x z z) (Q123Rel x y z z) (Q134Rel x y z z)
                    pbExtR =
                        MkSetPullback
                            { spF = p13
                            , spG = p12XZZ
                            , spP1 = q123
                            , spP2 = q134
                            , spComm = \_ MkQ123Rel MkQ134Rel MkProj13Rel MkProj12Rel -> Refl
                            , spFill = \(MkTripleOk ox oy oz1) (MkTripleOk _ _ oz2) MkProj13Rel MkProj12Rel ->
                                MkSomePbWitness (MkQuadOk ox oy oz1 oz2) MkQ123Rel MkQ134Rel
                            }
                 in case (trReidxTot tp @(TriQuad x y z z) @(TriTriple x y z) @(QuadOk x y z z okX okY okZ okZ) @(TripleOk x y z okX okY okZ) @(Q123Rel x y z z) @fg q123, trReidxTot tp @(TriQuad x y z z) @(TriTriple x z z) @(QuadOk x y z z okX okY okZ okZ) @(TripleOk x z z okX okZ okZ) @(Q134Rel x y z z) @ez23 q134, trReidxTot tp @(TriQuad x y z z) @(TriTriple x z z) @(QuadOk x y z z okX okY okZ okZ) @(TripleOk x z z okX okZ okZ) @(Q134Rel x y z z) @gf13 q134) of
                        (MkSomeTriposPred @q123FG rQ123FG, MkSomeTriposPred @q134Ez23 rQ134Ez23, MkSomeTriposPred rQ134GF13) ->
                            case (trExistsTot tp @(TriQuad x y z z) @(TriTriple x z z) @(QuadOk x y z z okX okY okZ okZ) @(TripleOk x z z okX okZ okZ) @(Q134Rel x y z z) @q123FG q134, hpMeet hpXYZZ (allOk @q134Ez23) (allOk @q123FG)) of
                                (MkSomeTriposPred @exQ134 eQ134, MkSomeMeet @mQ _ mrQ isMQ) ->
                                    case (trExistsTot tp @(TriQuad x y z z) @(TriTriple x z z) @(QuadOk x y z z okX okY okZ okZ) @(TripleOk x z z okX okZ okZ) @(Q134Rel x y z z) @mQ q134, hpMeet hpXZZ (allOk @ez23) (allOk @exQ134)) of
                                        (MkSomeTriposPred eMQ, MkSomeMeet _ mrExQ isMExQ) ->
                                            let toFrob =
                                                    hpTrans
                                                        hpXZZ
                                                        (triMeetIntro tp mrExQ (triMeetR tp mr1) (hpTrans hpXZZ (triMeetL tp mr1) (preBwd (trBCExists tp pbExtR rQ123FG eQ134 e13 rGF12))))
                                                        (preBwd (triposFrobenius tp q134 rQ134Ez23 isMQ eMQ eQ134 isMExQ))
                                                body =
                                                    case (trReidxTot tp @(TriQuad x y z z) @(TriPair x y) @(QuadOk x y z z okX okY okZ okZ) @(PairOk x y okX okY) @(Q12Rel x y z z) @relF q12, trReidxTot tp @(TriQuad x y z z) @(TriPair y z) @(QuadOk x y z z okX okY okZ okZ) @(PairOk y z okY okZ) @(Q23Rel x y z z) @relG q23, trReidxTot tp @(TriQuad x y z z) @(TriPair z z) @(QuadOk x y z z okX okY okZ okZ) @(PairOk z z okZ okZ) @(Q34Rel x y z z) @eqZ q34, trReidxTot tp @(TriQuad x y z z) @(TriPair y z) @(QuadOk x y z z okX okY okZ okZ) @(PairOk y z okY okZ) @(Q24Rel x y z z) @relG q24, trReidxTot tp @(TriQuad x y z z) @(TriTriple x y z) @(QuadOk x y z z okX okY okZ okZ) @(TripleOk x y z okX okY okZ) @(Q124Rel x y z z) @fg q124) of
                                                        (MkSomeTriposPred rQF12, MkSomeTriposPred rQG23, MkSomeTriposPred rQEz34, MkSomeTriposPred rQG24, MkSomeTriposPred rQ124FG) ->
                                                            case (trReidxTot tp @(TriQuad x y z z) @(TriTriple x y z) @(QuadOk x y z z okX okY okZ okZ) @(TripleOk x y z okX okY okZ) @(Q123Rel x y z z) @f12 q123, trReidxTot tp @(TriQuad x y z z) @(TriTriple x y z) @(QuadOk x y z z okX okY okZ okZ) @(TripleOk x y z okX okY okZ) @(Q123Rel x y z z) @g23 q123, trReidxTot tp @(TriQuad x y z z) @(TriTriple x y z) @(QuadOk x y z z okX okY okZ okZ) @(TripleOk x y z okX okY okZ) @(Q124Rel x y z z) @f12 q124, trReidxTot tp @(TriQuad x y z z) @(TriTriple x y z) @(QuadOk x y z z okX okY okZ okZ) @(TripleOk x y z okX okY okZ) @(Q124Rel x y z z) @g23 q124, trReidxTot tp @(TriTriple y z z) @(TriPair y z) @(TripleOk y z z okY okZ okZ) @(PairOk y z okY okZ) @(Proj12Rel y z z) @relG p12YZZ, trReidxTot tp @(TriTriple y z z) @(TriPair z z) @(TripleOk y z z okY okZ okZ) @(PairOk z z okZ okZ) @(Proj23Rel y z z) @eqZ p23YZZ, trReidxTot tp @(TriTriple y z z) @(TriPair y z) @(TripleOk y z z okY okZ okZ) @(PairOk y z okY okZ) @(Proj13Rel y z z) @relG p13YZZ) of
                                                                (MkSomeTriposPred @q123F12 rQ123F12, MkSomeTriposPred @q123G23 rQ123G23, MkSomeTriposPred @q124F12 rQ124F12, MkSomeTriposPred @q124G23 rQ124G23, MkSomeTriposPred @tG12 rTG12, MkSomeTriposPred @tEz23 rTEz23, MkSomeTriposPred @tG13 rTG13) ->
                                                                    case (hpMeet hpXYZZ (allOk @q123F12) (allOk @q123G23), hpMeet hpXYZZ (allOk @q124F12) (allOk @q124G23), hpMeet (trFiber tp @(TriTriple y z z) @(TripleOk y z z okY okZ okZ)) (allOk @tG12) (allOk @tEz23)) of
                                                                        (MkSomeMeet _ mr123 _, MkSomeMeet _ mr124 _, MkSomeMeet @tm _ mrTM _) ->
                                                                            case (trReidxTot tp @(TriQuad x y z z) @(TriTriple y z z) @(QuadOk x y z z okX okY okZ okZ) @(TripleOk y z z okY okZ okZ) @(Q234Rel x y z z) @tG12 q234, trReidxTot tp @(TriQuad x y z z) @(TriTriple y z z) @(QuadOk x y z z okX okY okZ okZ) @(TripleOk y z z okY okZ okZ) @(Q234Rel x y z z) @tEz23 q234, trReidxTot tp @(TriQuad x y z z) @(TriTriple y z z) @(QuadOk x y z z okX okY okZ okZ) @(TripleOk y z z okY okZ okZ) @(Q234Rel x y z z) @tG13 q234, trReidxTot tp @(TriQuad x y z z) @(TriTriple y z z) @(QuadOk x y z z okX okY okZ okZ) @(TripleOk y z z okY okZ okZ) @(Q234Rel x y z z) @tm q234, trReidxTot tp @(TriTriple x y z) @(TriPair x z) @(TripleOk x y z okX okY okZ) @(PairOk x z okX okZ) @(Proj13Rel x y z) @relGF p13) of
                                                                                (MkSomeTriposPred @qtG12 rQTG12, MkSomeTriposPred @qtEz23 rQTEz23, MkSomeTriposPred rQTG13, MkSomeTriposPred rQTM, MkSomeTriposPred @p13GF rP13GF) ->
                                                                                    case (hpMeet hpXYZZ (allOk @qtG12) (allOk @qtEz23), trReidxTot tp @(TriQuad x y z z) @(TriTriple x y z) @(QuadOk x y z z okX okY okZ okZ) @(TripleOk x y z okX okY okZ) @(Q124Rel x y z z) @p13GF q124, trReidxTot tp @(TriQuad x y z z) @(TriPair x z) @(QuadOk x y z z okX okY okZ okZ) @(PairOk x z okX okZ) @(Q14Rel x y z z) @relGF q14) of
                                                                                        (MkSomeMeet _ mrQT _, MkSomeTriposPred rQ124P13GF, MkSomeTriposPred rQ14GF) ->
                                                                                            let getEz34 = hpTrans hpXYZZ (triMeetL tp mrQ) (preBwd (triReidxCompExt tp q134 p23XZZ q34 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ34Rel -> MkTriCompRel MkQ134Rel MkProj23Rel) (\_ (MkTriCompRel MkQ134Rel MkProj23Rel) -> MkQ34Rel)) rEz23 rQ134Ez23 rQEz34))
                                                                                                split123 = hpTrans hpXYZZ (triMeetR tp mrQ) (preFwd (triReidxMeetEq tp q123 mrFG rQ123F12 rQ123G23 rQ123FG mr123))
                                                                                                getF12 = hpTrans hpXYZZ split123 (hpTrans hpXYZZ (triMeetL tp mr123) (preBwd (triReidxCompExt tp q123 p12 q12 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ12Rel -> MkTriCompRel MkQ123Rel MkProj12Rel) (\_ (MkTriCompRel MkQ123Rel MkProj12Rel) -> MkQ12Rel)) r12 rQ123F12 rQF12)))
                                                                                                getG23 = hpTrans hpXYZZ split123 (hpTrans hpXYZZ (triMeetR tp mr123) (preBwd (triReidxCompExt tp q123 p23 q23 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ23Rel -> MkTriCompRel MkQ123Rel MkProj23Rel) (\_ (MkTriCompRel MkQ123Rel MkProj23Rel) -> MkQ23Rel)) r23 rQ123G23 rQG23)))
                                                                                                toQTG12 = hpTrans hpXYZZ getG23 (preFwd (triReidxCompExt tp q234 p12YZZ q23 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ23Rel -> MkTriCompRel MkQ234Rel MkProj12Rel) (\_ (MkTriCompRel MkQ234Rel MkProj12Rel) -> MkQ23Rel)) rTG12 rQTG12 rQG23))
                                                                                                toQTEz = hpTrans hpXYZZ getEz34 (preFwd (triReidxCompExt tp q234 p23YZZ q34 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ34Rel -> MkTriCompRel MkQ234Rel MkProj23Rel) (\_ (MkTriCompRel MkQ234Rel MkProj23Rel) -> MkQ34Rel)) rTEz23 rQTEz23 rQEz34))
                                                                                                toG24 = hpTrans hpXYZZ (hpTrans hpXYZZ (triMeetIntro tp mrQT toQTG12 toQTEz) (preBwd (triReidxMeetEq tp q234 mrTM rQTG12 rQTEz23 rQTM mrQT))) (hpTrans hpXYZZ (trReidxMono tp q234 rQTM rQTG13 (tmExtR morG rTG12 rTEz23 rTG13 mrTM)) (preBwd (triReidxCompExt tp q234 p13YZZ q24 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ24Rel -> MkTriCompRel MkQ234Rel MkProj13Rel) (\_ (MkTriCompRel MkQ234Rel MkProj13Rel) -> MkQ24Rel)) rTG13 rQTG13 rQG24)))
                                                                                                to124F12 = hpTrans hpXYZZ getF12 (preFwd (triReidxCompExt tp q124 p12 q12 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ12Rel -> MkTriCompRel MkQ124Rel MkProj12Rel) (\_ (MkTriCompRel MkQ124Rel MkProj12Rel) -> MkQ12Rel)) r12 rQ124F12 rQF12))
                                                                                                to124G23 = hpTrans hpXYZZ toG24 (preFwd (triReidxCompExt tp q124 p23 q24 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ24Rel -> MkTriCompRel MkQ124Rel MkProj23Rel) (\_ (MkTriCompRel MkQ124Rel MkProj23Rel) -> MkQ24Rel)) r23 rQ124G23 rQG24))
                                                                                                toQ124FG = hpTrans hpXYZZ (triMeetIntro tp mr124 to124F12 to124G23) (preBwd (triReidxMeetEq tp q124 mrFG rQ124F12 rQ124G23 rQ124FG mr124))
                                                                                                toQ14GF = hpTrans hpXYZZ toQ124FG (hpTrans hpXYZZ (trReidxMono tp q124 rQ124FG rQ124P13GF (trExistsAdjFwd tp p13 e13 rP13GF (hpRefl (trFiber tp @(TriPair x z) @(PairOk x z okX okZ)) MkAllOk))) (preBwd (triReidxCompExt tp q124 p13 q14 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ14Rel -> MkTriCompRel MkQ124Rel MkProj13Rel) (\_ (MkTriCompRel MkQ124Rel MkProj13Rel) -> MkQ14Rel)) rP13GF rQ124P13GF rQ14GF)))
                                                                                             in hpTrans hpXYZZ toQ14GF (preFwd (triReidxCompExt tp q134 p13XZZ q14 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ14Rel -> MkTriCompRel MkQ134Rel MkProj13Rel) (\_ (MkTriCompRel MkQ134Rel MkProj13Rel) -> MkQ14Rel)) rGF13 rQ134GF13 rQ14GF))
                                             in hpTrans hpXZZ toFrob (trExistsAdjBwd tp q134 eMQ rQ134GF13 body)
            , tmSingleVal = \ @_ @gf13 @ez23 @_ rGF12 rGF13 rEz23 mr1 ->
                -- Two existential witnesses y1 and y2: eliminate y1 over TriQuad x y z z, then y2 over TriPair (TriQuad x y z z) y.
                let hpXZZ = trFiber tp @(TriTriple x z z) @(TripleOk x z z okX okZ okZ)
                    hpXYZZ = trFiber tp @(TriQuad x y z z) @(QuadOk x y z z okX okY okZ okZ)
                    hp5 = trFiber tp @(TriPair (TriQuad x y z z) y) @(PairOk (TriQuad x y z z) y (QuadOk x y z z okX okY okZ okZ) okY)
                    q123 = q123SetFun @x @y @z @z @okX @okY @okZ @okZ
                    q134 = q134SetFun @x @y @z @z @okX @okY @okZ @okZ
                    p12XZZ = proj12SetFun @x @z @z @okX @okZ @okZ
                    p13XZZ = proj13SetFun @x @z @z @okX @okZ @okZ
                    p23XZZ = proj23SetFun @x @z @z @okX @okZ @okZ
                    pbA :: SetPullback (TriTriple x y z) (TriTriple x z z) (TriPair x z) (TriQuad x y z z) (TripleOk x y z okX okY okZ) (TripleOk x z z okX okZ okZ) (PairOk x z okX okZ) (QuadOk x y z z okX okY okZ okZ) (Proj13Rel x y z) (Proj12Rel x z z) (Q123Rel x y z z) (Q134Rel x y z z)
                    pbA =
                        MkSetPullback
                            { spF = p13
                            , spG = p12XZZ
                            , spP1 = q123
                            , spP2 = q134
                            , spComm = \_ MkQ123Rel MkQ134Rel MkProj13Rel MkProj12Rel -> Refl
                            , spFill = \(MkTripleOk ox oy oz1) (MkTripleOk _ _ oz2) MkProj13Rel MkProj12Rel ->
                                MkSomePbWitness (MkQuadOk ox oy oz1 oz2) MkQ123Rel MkQ134Rel
                            }
                    fst5 = fstSetFun @(TriQuad x y z z) @y @(QuadOk x y z z okX okY okZ okZ) @okY
                    p5xyz :: SetFun (TriPair (TriQuad x y z z) y) (TriTriple x y z) (PairOk (TriQuad x y z z) y (QuadOk x y z z okX okY okZ okZ) okY) (TripleOk x y z okX okY okZ) (Five154Rel x y z z)
                    p5xyz =
                        MkSetFun
                            { sfTotal = \(MkPairOk (MkQuadOk ox _ _ oz2) oy2) -> MkSomeRelOut (MkTripleOk ox oy2 oz2) MkFive154Rel
                            , sfFun = \_ MkFive154Rel MkFive154Rel -> Refl
                            , sfCodOk = \(MkPairOk (MkQuadOk ox _ _ oz2) oy2) MkFive154Rel -> MkTripleOk ox oy2 oz2
                            }
                    q14 = q14SetFun @x @y @z @z @okX @okY @okZ @okZ
                    pbB :: SetPullback (TriTriple x y z) (TriQuad x y z z) (TriPair x z) (TriPair (TriQuad x y z z) y) (TripleOk x y z okX okY okZ) (QuadOk x y z z okX okY okZ okZ) (PairOk x z okX okZ) (PairOk (TriQuad x y z z) y (QuadOk x y z z okX okY okZ okZ) okY) (Proj13Rel x y z) (Q14Rel x y z z) (Five154Rel x y z z) (FstRel (TriQuad x y z z) y)
                    pbB =
                        MkSetPullback
                            { spF = p13
                            , spG = q14
                            , spP1 = p5xyz
                            , spP2 = fst5
                            , spComm = \_ MkFive154Rel MkFstRel MkProj13Rel MkQ14Rel -> Refl
                            , spFill = \(MkTripleOk ox oy2 oz2) (MkQuadOk _ oy1 oz1 _) MkProj13Rel MkQ14Rel ->
                                MkSomePbWitness (MkPairOk (MkQuadOk ox oy1 oz1 oz2) oy2) MkFive154Rel MkFstRel
                            }
                 in case (trReidxTot tp @(TriQuad x y z z) @(TriTriple x y z) @(QuadOk x y z z okX okY okZ okZ) @(TripleOk x y z okX okY okZ) @(Q123Rel x y z z) @fg q123, trReidxTot tp @(TriQuad x y z z) @(TriTriple x z z) @(QuadOk x y z z okX okY okZ okZ) @(TripleOk x z z okX okZ okZ) @(Q134Rel x y z z) @gf13 q134, trReidxTot tp @(TriQuad x y z z) @(TriTriple x z z) @(QuadOk x y z z okX okY okZ okZ) @(TripleOk x z z okX okZ okZ) @(Q134Rel x y z z) @ez23 q134) of
                        (MkSomeTriposPred @q123FG rQ123FG, MkSomeTriposPred @q134GF13 rQ134GF13, MkSomeTriposPred @q134Ez rQ134Ez) ->
                            case (trExistsTot tp @(TriQuad x y z z) @(TriTriple x z z) @(QuadOk x y z z okX okY okZ okZ) @(TripleOk x z z okX okZ okZ) @(Q134Rel x y z z) @q123FG q134, hpMeet hpXYZZ (allOk @q134GF13) (allOk @q123FG)) of
                                (MkSomeTriposPred @exQ134 eQ134, MkSomeMeet @mQ _ mrQ isMQ) ->
                                    case (trExistsTot tp @(TriQuad x y z z) @(TriTriple x z z) @(QuadOk x y z z okX okY okZ okZ) @(TripleOk x z z okX okZ okZ) @(Q134Rel x y z z) @mQ q134, hpMeet hpXZZ (allOk @gf13) (allOk @exQ134)) of
                                        (MkSomeTriposPred eMQ, MkSomeMeet _ mrExQ isMExQ) ->
                                            let toFrobA =
                                                    hpTrans
                                                        hpXZZ
                                                        (triMeetIntro tp mrExQ (triMeetR tp mr1) (hpTrans hpXZZ (triMeetL tp mr1) (preBwd (trBCExists tp pbA rQ123FG eQ134 e13 rGF12))))
                                                        (preBwd (triposFrobenius tp q134 rQ134GF13 isMQ eMQ eQ134 isMExQ))
                                                stepA =
                                                    case (trReidxTot tp @(TriQuad x y z z) @(TriPair x z) @(QuadOk x y z z okX okY okZ okZ) @(PairOk x z okX okZ) @(Q14Rel x y z z) @relGF q14, trReidxTot tp @(TriPair (TriQuad x y z z) y) @(TriTriple x y z) @(PairOk (TriQuad x y z z) y (QuadOk x y z z okX okY okZ okZ) okY) @(TripleOk x y z okX okY okZ) @(Five154Rel x y z z) @fg p5xyz, trReidxTot tp @(TriPair (TriQuad x y z z) y) @(TriQuad x y z z) @(PairOk (TriQuad x y z z) y (QuadOk x y z z okX okY okZ okZ) okY) @(QuadOk x y z z okX okY okZ okZ) @(FstRel (TriQuad x y z z) y) @q123FG fst5, trReidxTot tp @(TriPair (TriQuad x y z z) y) @(TriQuad x y z z) @(PairOk (TriQuad x y z z) y (QuadOk x y z z okX okY okZ okZ) okY) @(QuadOk x y z z okX okY okZ okZ) @(FstRel (TriQuad x y z z) y) @q134Ez fst5) of
                                                        (MkSomeTriposPred rQ14GF, MkSomeTriposPred @p5FG rP5FG, MkSomeTriposPred @f5Q123 rF5Q123, MkSomeTriposPred rF5Ez) ->
                                                            case (trExistsTot tp @(TriPair (TriQuad x y z z) y) @(TriQuad x y z z) @(PairOk (TriQuad x y z z) y (QuadOk x y z z okX okY okZ okZ) okY) @(QuadOk x y z z okX okY okZ okZ) @(FstRel (TriQuad x y z z) y) @p5FG fst5, hpMeet hp5 (allOk @f5Q123) (allOk @p5FG)) of
                                                                (MkSomeTriposPred @ex5 e5, MkSomeMeet @m5 _ mr5 isM5) ->
                                                                    case (trExistsTot tp @(TriPair (TriQuad x y z z) y) @(TriQuad x y z z) @(PairOk (TriQuad x y z z) y (QuadOk x y z z okX okY okZ okZ) okY) @(QuadOk x y z z okX okY okZ okZ) @(FstRel (TriQuad x y z z) y) @m5 fst5, hpMeet hpXYZZ (allOk @q123FG) (allOk @ex5)) of
                                                                        (MkSomeTriposPred eM5, MkSomeMeet _ mrQEx5 isMQEx5) ->
                                                                            let toFrobB =
                                                                                    hpTrans
                                                                                        hpXYZZ
                                                                                        ( triMeetIntro
                                                                                            tp
                                                                                            mrQEx5
                                                                                            (triMeetR tp mrQ)
                                                                                            ( hpTrans
                                                                                                hpXYZZ
                                                                                                (triMeetL tp mrQ)
                                                                                                ( hpTrans
                                                                                                    hpXYZZ
                                                                                                    (preBwd (triReidxCompExt tp q134 p13XZZ q14 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ14Rel -> MkTriCompRel MkQ134Rel MkProj13Rel) (\_ (MkTriCompRel MkQ134Rel MkProj13Rel) -> MkQ14Rel)) rGF13 rQ134GF13 rQ14GF))
                                                                                                    (preBwd (trBCExists tp pbB rP5FG e5 e13 rQ14GF))
                                                                                                )
                                                                                            )
                                                                                        )
                                                                                        (preBwd (triposFrobenius tp fst5 rF5Q123 isM5 eM5 e5 isMQEx5))
                                                                                body5 =
                                                                                    let p5xy1 :: SetFun (TriPair (TriQuad x y z z) y) (TriPair x y) (PairOk (TriQuad x y z z) y (QuadOk x y z z okX okY okZ okZ) okY) (PairOk x y okX okY) (Five12Rel x y z z)
                                                                                        p5xy1 = MkSetFun (\(MkPairOk (MkQuadOk ox oy1 _ _) _) -> MkSomeRelOut (MkPairOk ox oy1) MkFive12Rel) (\_ MkFive12Rel MkFive12Rel -> Refl) (\(MkPairOk (MkQuadOk ox oy1 _ _) _) MkFive12Rel -> MkPairOk ox oy1)
                                                                                        p5xy2 :: SetFun (TriPair (TriQuad x y z z) y) (TriPair x y) (PairOk (TriQuad x y z z) y (QuadOk x y z z okX okY okZ okZ) okY) (PairOk x y okX okY) (Five15Rel x y z z)
                                                                                        p5xy2 = MkSetFun (\(MkPairOk (MkQuadOk ox _ _ _) oy2) -> MkSomeRelOut (MkPairOk ox oy2) MkFive15Rel) (\_ MkFive15Rel MkFive15Rel -> Refl) (\(MkPairOk (MkQuadOk ox _ _ _) oy2) MkFive15Rel -> MkPairOk ox oy2)
                                                                                        p5y1z1 :: SetFun (TriPair (TriQuad x y z z) y) (TriPair y z) (PairOk (TriQuad x y z z) y (QuadOk x y z z okX okY okZ okZ) okY) (PairOk y z okY okZ) (Five23Rel x y z z)
                                                                                        p5y1z1 = MkSetFun (\(MkPairOk (MkQuadOk _ oy1 oz1 _) _) -> MkSomeRelOut (MkPairOk oy1 oz1) MkFive23Rel) (\_ MkFive23Rel MkFive23Rel -> Refl) (\(MkPairOk (MkQuadOk _ oy1 oz1 _) _) MkFive23Rel -> MkPairOk oy1 oz1)
                                                                                        p5y2z2 :: SetFun (TriPair (TriQuad x y z z) y) (TriPair y z) (PairOk (TriQuad x y z z) y (QuadOk x y z z okX okY okZ okZ) okY) (PairOk y z okY okZ) (Five54Rel x y z z)
                                                                                        p5y2z2 = MkSetFun (\(MkPairOk (MkQuadOk _ _ _ oz2) oy2) -> MkSomeRelOut (MkPairOk oy2 oz2) MkFive54Rel) (\_ MkFive54Rel MkFive54Rel -> Refl) (\(MkPairOk (MkQuadOk _ _ _ oz2) oy2) MkFive54Rel -> MkPairOk oy2 oz2)
                                                                                        p5y2z1 :: SetFun (TriPair (TriQuad x y z z) y) (TriPair y z) (PairOk (TriQuad x y z z) y (QuadOk x y z z okX okY okZ okZ) okY) (PairOk y z okY okZ) (Five53Rel x y z z)
                                                                                        p5y2z1 = MkSetFun (\(MkPairOk (MkQuadOk _ _ oz1 _) oy2) -> MkSomeRelOut (MkPairOk oy2 oz1) MkFive53Rel) (\_ MkFive53Rel MkFive53Rel -> Refl) (\(MkPairOk (MkQuadOk _ _ oz1 _) oy2) MkFive53Rel -> MkPairOk oy2 oz1)
                                                                                        p5y1y2 :: SetFun (TriPair (TriQuad x y z z) y) (TriPair y y) (PairOk (TriQuad x y z z) y (QuadOk x y z z okX okY okZ okZ) okY) (PairOk y y okY okY) (Five25Rel x y z z)
                                                                                        p5y1y2 = MkSetFun (\(MkPairOk (MkQuadOk _ oy1 _ _) oy2) -> MkSomeRelOut (MkPairOk oy1 oy2) MkFive25Rel) (\_ MkFive25Rel MkFive25Rel -> Refl) (\(MkPairOk (MkQuadOk _ oy1 _ _) oy2) MkFive25Rel -> MkPairOk oy1 oy2)
                                                                                        p5z1z2 :: SetFun (TriPair (TriQuad x y z z) y) (TriPair z z) (PairOk (TriQuad x y z z) y (QuadOk x y z z okX okY okZ okZ) okY) (PairOk z z okZ okZ) (Five34Rel x y z z)
                                                                                        p5z1z2 = MkSetFun (\(MkPairOk (MkQuadOk _ _ oz1 oz2) _) -> MkSomeRelOut (MkPairOk oz1 oz2) MkFive34Rel) (\_ MkFive34Rel MkFive34Rel -> Refl) (\(MkPairOk (MkQuadOk _ _ oz1 oz2) _) MkFive34Rel -> MkPairOk oz1 oz2)
                                                                                        p5xy1y2 :: SetFun (TriPair (TriQuad x y z z) y) (TriTriple x y y) (PairOk (TriQuad x y z z) y (QuadOk x y z z okX okY okZ okZ) okY) (TripleOk x y y okX okY okY) (Five125Rel x y z z)
                                                                                        p5xy1y2 = MkSetFun (\(MkPairOk (MkQuadOk ox oy1 _ _) oy2) -> MkSomeRelOut (MkTripleOk ox oy1 oy2) MkFive125Rel) (\_ MkFive125Rel MkFive125Rel -> Refl) (\(MkPairOk (MkQuadOk ox oy1 _ _) oy2) MkFive125Rel -> MkTripleOk ox oy1 oy2)
                                                                                        p5y1y2z1 :: SetFun (TriPair (TriQuad x y z z) y) (TriTriple y y z) (PairOk (TriQuad x y z z) y (QuadOk x y z z okX okY okZ okZ) okY) (TripleOk y y z okY okY okZ) (Five253Rel x y z z)
                                                                                        p5y1y2z1 = MkSetFun (\(MkPairOk (MkQuadOk _ oy1 oz1 _) oy2) -> MkSomeRelOut (MkTripleOk oy1 oy2 oz1) MkFive253Rel) (\_ MkFive253Rel MkFive253Rel -> Refl) (\(MkPairOk (MkQuadOk _ oy1 oz1 _) oy2) MkFive253Rel -> MkTripleOk oy1 oy2 oz1)
                                                                                        p5y2z1z2 :: SetFun (TriPair (TriQuad x y z z) y) (TriTriple y z z) (PairOk (TriQuad x y z z) y (QuadOk x y z z okX okY okZ okZ) okY) (TripleOk y z z okY okZ okZ) (Five534Rel x y z z)
                                                                                        p5y2z1z2 = MkSetFun (\(MkPairOk (MkQuadOk _ _ oz1 oz2) oy2) -> MkSomeRelOut (MkTripleOk oy2 oz1 oz2) MkFive534Rel) (\_ MkFive534Rel MkFive534Rel -> Refl) (\(MkPairOk (MkQuadOk _ _ oz1 oz2) oy2) MkFive534Rel -> MkTripleOk oy2 oz1 oz2)
                                                                                        p5xy1z1 :: SetFun (TriPair (TriQuad x y z z) y) (TriTriple x y z) (PairOk (TriQuad x y z z) y (QuadOk x y z z okX okY okZ okZ) okY) (TripleOk x y z okX okY okZ) (Five123Rel x y z z)
                                                                                        p5xy1z1 = MkSetFun (\(MkPairOk (MkQuadOk ox oy1 oz1 _) _) -> MkSomeRelOut (MkTripleOk ox oy1 oz1) MkFive123Rel) (\_ MkFive123Rel MkFive123Rel -> Refl) (\(MkPairOk (MkQuadOk ox oy1 oz1 _) _) MkFive123Rel -> MkTripleOk ox oy1 oz1)
                                                                                        q34 = q34SetFun @x @y @z @z @okX @okY @okZ @okZ
                                                                                        p12XYY = proj12SetFun @x @y @y @okX @okY @okY
                                                                                        p13XYY = proj13SetFun @x @y @y @okX @okY @okY
                                                                                        p23XYY = proj23SetFun @x @y @y @okX @okY @okY
                                                                                        p12YYZ = proj12SetFun @y @y @z @okY @okY @okZ
                                                                                        p13YYZ = proj13SetFun @y @y @z @okY @okY @okZ
                                                                                        p23YYZ = proj23SetFun @y @y @z @okY @okY @okZ
                                                                                        p12YZZ = proj12SetFun @y @z @z @okY @okZ @okZ
                                                                                        p13YZZ = proj13SetFun @y @z @z @okY @okZ @okZ
                                                                                        p23YZZ = proj23SetFun @y @z @z @okY @okZ @okZ
                                                                                     in case (trReidxTot tp @(TriPair (TriQuad x y z z) y) @(TriTriple x y z) @(PairOk (TriQuad x y z z) y (QuadOk x y z z okX okY okZ okZ) okY) @(TripleOk x y z okX okY okZ) @(Five123Rel x y z z) @fg p5xy1z1, trReidxTot tp @(TriPair (TriQuad x y z z) y) @(TriTriple x y z) @(PairOk (TriQuad x y z z) y (QuadOk x y z z okX okY okZ okZ) okY) @(TripleOk x y z okX okY okZ) @(Five123Rel x y z z) @f12 p5xy1z1, trReidxTot tp @(TriPair (TriQuad x y z z) y) @(TriTriple x y z) @(PairOk (TriQuad x y z z) y (QuadOk x y z z okX okY okZ okZ) okY) @(TripleOk x y z okX okY okZ) @(Five123Rel x y z z) @g23 p5xy1z1, trReidxTot tp @(TriPair (TriQuad x y z z) y) @(TriTriple x y z) @(PairOk (TriQuad x y z z) y (QuadOk x y z z okX okY okZ okZ) okY) @(TripleOk x y z okX okY okZ) @(Five154Rel x y z z) @f12 p5xyz, trReidxTot tp @(TriPair (TriQuad x y z z) y) @(TriTriple x y z) @(PairOk (TriQuad x y z z) y (QuadOk x y z z okX okY okZ okZ) okY) @(TripleOk x y z okX okY okZ) @(Five154Rel x y z z) @g23 p5xyz) of
                                                                                            (MkSomeTriposPred r5A, MkSomeTriposPred @c12 r5Af, MkSomeTriposPred @c23 r5Ag, MkSomeTriposPred @d12 r5Bf, MkSomeTriposPred @d23 r5Bg) ->
                                                                                                case (hpMeet hp5 (allOk @c12) (allOk @c23), hpMeet hp5 (allOk @d12) (allOk @d23), trReidxTot tp @(TriPair (TriQuad x y z z) y) @(TriPair x y) @(PairOk (TriQuad x y z z) y (QuadOk x y z z okX okY okZ okZ) okY) @(PairOk x y okX okY) @(Five12Rel x y z z) @relF p5xy1, trReidxTot tp @(TriPair (TriQuad x y z z) y) @(TriPair x y) @(PairOk (TriQuad x y z z) y (QuadOk x y z z okX okY okZ okZ) okY) @(PairOk x y okX okY) @(Five15Rel x y z z) @relF p5xy2, trReidxTot tp @(TriPair (TriQuad x y z z) y) @(TriPair y z) @(PairOk (TriQuad x y z z) y (QuadOk x y z z okX okY okZ okZ) okY) @(PairOk y z okY okZ) @(Five23Rel x y z z) @relG p5y1z1, trReidxTot tp @(TriPair (TriQuad x y z z) y) @(TriPair y z) @(PairOk (TriQuad x y z z) y (QuadOk x y z z okX okY okZ okZ) okY) @(PairOk y z okY okZ) @(Five54Rel x y z z) @relG p5y2z2, trReidxTot tp @(TriPair (TriQuad x y z z) y) @(TriPair y z) @(PairOk (TriQuad x y z z) y (QuadOk x y z z okX okY okZ okZ) okY) @(PairOk y z okY okZ) @(Five53Rel x y z z) @relG p5y2z1, trReidxTot tp @(TriPair (TriQuad x y z z) y) @(TriPair y y) @(PairOk (TriQuad x y z z) y (QuadOk x y z z okX okY okZ okZ) okY) @(PairOk y y okY okY) @(Five25Rel x y z z) @eqY p5y1y2, trReidxTot tp @(TriPair (TriQuad x y z z) y) @(TriPair z z) @(PairOk (TriQuad x y z z) y (QuadOk x y z z okX okY okZ okZ) okY) @(PairOk z z okZ okZ) @(Five34Rel x y z z) @eqZ p5z1z2) of
                                                                                                    (MkSomeMeet _ mr5A _, MkSomeMeet _ mr5B _, MkSomeTriposPred r5xy1, MkSomeTriposPred r5xy2, MkSomeTriposPred r5y1z1, MkSomeTriposPred r5y2z2, MkSomeTriposPred r5y2z1, MkSomeTriposPred r5y1y2, MkSomeTriposPred r5z1z2) ->
                                                                                                        let getA = hpTrans hp5 (triMeetL tp mr5) (hpTrans hp5 (preBwd (triReidxCompExt tp fst5 q123 p5xy1z1 (MkSetFunExtEq (\(MkPairOk (MkQuadOk _ _ _ _) _) MkFive123Rel -> MkTriCompRel MkFstRel MkQ123Rel) (\_ (MkTriCompRel MkFstRel MkQ123Rel) -> MkFive123Rel)) rQ123FG rF5Q123 r5A)) (preFwd (triReidxMeetEq tp p5xy1z1 mrFG r5Af r5Ag r5A mr5A)))
                                                                                                            getB = hpTrans hp5 (triMeetR tp mr5) (preFwd (triReidxMeetEq tp p5xyz mrFG r5Bf r5Bg rP5FG mr5B))
                                                                                                            haveF1 = hpTrans hp5 getA (hpTrans hp5 (triMeetL tp mr5A) (preBwd (triReidxCompExt tp p5xy1z1 p12 p5xy1 (MkSetFunExtEq (\(MkPairOk (MkQuadOk _ _ _ _) _) MkFive12Rel -> MkTriCompRel MkFive123Rel MkProj12Rel) (\_ (MkTriCompRel MkFive123Rel MkProj12Rel) -> MkFive12Rel)) r12 r5Af r5xy1)))
                                                                                                            haveG1 = hpTrans hp5 getA (hpTrans hp5 (triMeetR tp mr5A) (preBwd (triReidxCompExt tp p5xy1z1 p23 p5y1z1 (MkSetFunExtEq (\(MkPairOk (MkQuadOk _ _ _ _) _) MkFive23Rel -> MkTriCompRel MkFive123Rel MkProj23Rel) (\_ (MkTriCompRel MkFive123Rel MkProj23Rel) -> MkFive23Rel)) r23 r5Ag r5y1z1)))
                                                                                                            haveF2 = hpTrans hp5 getB (hpTrans hp5 (triMeetL tp mr5B) (preBwd (triReidxCompExt tp p5xyz p12 p5xy2 (MkSetFunExtEq (\(MkPairOk (MkQuadOk _ _ _ _) _) MkFive15Rel -> MkTriCompRel MkFive154Rel MkProj12Rel) (\_ (MkTriCompRel MkFive154Rel MkProj12Rel) -> MkFive15Rel)) r12 r5Bf r5xy2)))
                                                                                                            haveG2 = hpTrans hp5 getB (hpTrans hp5 (triMeetR tp mr5B) (preBwd (triReidxCompExt tp p5xyz p23 p5y2z2 (MkSetFunExtEq (\(MkPairOk (MkQuadOk _ _ _ _) _) MkFive54Rel -> MkTriCompRel MkFive154Rel MkProj23Rel) (\_ (MkTriCompRel MkFive154Rel MkProj23Rel) -> MkFive54Rel)) r23 r5Bg r5y2z2)))
                                                                                                            haveEqY =
                                                                                                                case (trReidxTot tp @(TriTriple x y y) @(TriPair x y) @(TripleOk x y y okX okY okY) @(PairOk x y okX okY) @(Proj12Rel x y y) @relF p12XYY, trReidxTot tp @(TriTriple x y y) @(TriPair x y) @(TripleOk x y y okX okY okY) @(PairOk x y okX okY) @(Proj13Rel x y y) @relF p13XYY, trReidxTot tp @(TriTriple x y y) @(TriPair y y) @(TripleOk x y y okX okY okY) @(PairOk y y okY okY) @(Proj23Rel x y y) @eqY p23XYY) of
                                                                                                                    (MkSomeTriposPred @s12 rs12, MkSomeTriposPred @s13 rs13, MkSomeTriposPred @s23 rs23) ->
                                                                                                                        case hpMeet (trFiber tp @(TriTriple x y y) @(TripleOk x y y okX okY okY)) (allOk @s12) (allOk @s13) of
                                                                                                                            MkSomeMeet @sm _ mrsm _ ->
                                                                                                                                case (trReidxTot tp @(TriPair (TriQuad x y z z) y) @(TriTriple x y y) @(PairOk (TriQuad x y z z) y (QuadOk x y z z okX okY okZ okZ) okY) @(TripleOk x y y okX okY okY) @(Five125Rel x y z z) @s12 p5xy1y2, trReidxTot tp @(TriPair (TriQuad x y z z) y) @(TriTriple x y y) @(PairOk (TriQuad x y z z) y (QuadOk x y z z okX okY okZ okZ) okY) @(TripleOk x y y okX okY okY) @(Five125Rel x y z z) @s13 p5xy1y2, trReidxTot tp @(TriPair (TriQuad x y z z) y) @(TriTriple x y y) @(PairOk (TriQuad x y z z) y (QuadOk x y z z okX okY okZ okZ) okY) @(TripleOk x y y okX okY okY) @(Five125Rel x y z z) @s23 p5xy1y2, trReidxTot tp @(TriPair (TriQuad x y z z) y) @(TriTriple x y y) @(PairOk (TriQuad x y z z) y (QuadOk x y z z okX okY okZ okZ) okY) @(TripleOk x y y okX okY okY) @(Five125Rel x y z z) @sm p5xy1y2) of
                                                                                                                                    (MkSomeTriposPred @u12 ru12, MkSomeTriposPred @u13 ru13, MkSomeTriposPred ru23, MkSomeTriposPred rum) ->
                                                                                                                                        case hpMeet hp5 (allOk @u12) (allOk @u13) of
                                                                                                                                            MkSomeMeet _ mru _ ->
                                                                                                                                                hpTrans
                                                                                                                                                    hp5
                                                                                                                                                    (hpTrans hp5 (triMeetIntro tp mru (hpTrans hp5 haveF1 (preFwd (triReidxCompExt tp p5xy1y2 p12XYY p5xy1 (MkSetFunExtEq (\(MkPairOk (MkQuadOk _ _ _ _) _) MkFive12Rel -> MkTriCompRel MkFive125Rel MkProj12Rel) (\_ (MkTriCompRel MkFive125Rel MkProj12Rel) -> MkFive12Rel)) rs12 ru12 r5xy1))) (hpTrans hp5 haveF2 (preFwd (triReidxCompExt tp p5xy1y2 p13XYY p5xy2 (MkSetFunExtEq (\(MkPairOk (MkQuadOk _ _ _ _) _) MkFive15Rel -> MkTriCompRel MkFive125Rel MkProj13Rel) (\_ (MkTriCompRel MkFive125Rel MkProj13Rel) -> MkFive15Rel)) rs13 ru13 r5xy2)))) (preBwd (triReidxMeetEq tp p5xy1y2 mrsm ru12 ru13 rum mru)))
                                                                                                                                                    (hpTrans hp5 (trReidxMono tp p5xy1y2 rum ru23 (tmSingleVal morF rs12 rs13 rs23 mrsm)) (preBwd (triReidxCompExt tp p5xy1y2 p23XYY p5y1y2 (MkSetFunExtEq (\(MkPairOk (MkQuadOk _ _ _ _) _) MkFive25Rel -> MkTriCompRel MkFive125Rel MkProj23Rel) (\_ (MkTriCompRel MkFive125Rel MkProj23Rel) -> MkFive25Rel)) rs23 ru23 r5y1y2)))
                                                                                                            haveGy2z1 =
                                                                                                                case (trReidxTot tp @(TriTriple y y z) @(TriPair y y) @(TripleOk y y z okY okY okZ) @(PairOk y y okY okY) @(Proj12Rel y y z) @eqY p12YYZ, trReidxTot tp @(TriTriple y y z) @(TriPair y z) @(TripleOk y y z okY okY okZ) @(PairOk y z okY okZ) @(Proj13Rel y y z) @relG p13YYZ, trReidxTot tp @(TriTriple y y z) @(TriPair y z) @(TripleOk y y z okY okY okZ) @(PairOk y z okY okZ) @(Proj23Rel y y z) @relG p23YYZ) of
                                                                                                                    (MkSomeTriposPred @s12 rs12, MkSomeTriposPred @s13 rs13, MkSomeTriposPred @s23 rs23) ->
                                                                                                                        case hpMeet (trFiber tp @(TriTriple y y z) @(TripleOk y y z okY okY okZ)) (allOk @s12) (allOk @s13) of
                                                                                                                            MkSomeMeet @sm _ mrsm _ ->
                                                                                                                                case (trReidxTot tp @(TriPair (TriQuad x y z z) y) @(TriTriple y y z) @(PairOk (TriQuad x y z z) y (QuadOk x y z z okX okY okZ okZ) okY) @(TripleOk y y z okY okY okZ) @(Five253Rel x y z z) @s12 p5y1y2z1, trReidxTot tp @(TriPair (TriQuad x y z z) y) @(TriTriple y y z) @(PairOk (TriQuad x y z z) y (QuadOk x y z z okX okY okZ okZ) okY) @(TripleOk y y z okY okY okZ) @(Five253Rel x y z z) @s13 p5y1y2z1, trReidxTot tp @(TriPair (TriQuad x y z z) y) @(TriTriple y y z) @(PairOk (TriQuad x y z z) y (QuadOk x y z z okX okY okZ okZ) okY) @(TripleOk y y z okY okY okZ) @(Five253Rel x y z z) @s23 p5y1y2z1, trReidxTot tp @(TriPair (TriQuad x y z z) y) @(TriTriple y y z) @(PairOk (TriQuad x y z z) y (QuadOk x y z z okX okY okZ okZ) okY) @(TripleOk y y z okY okY okZ) @(Five253Rel x y z z) @sm p5y1y2z1) of
                                                                                                                                    (MkSomeTriposPred @u12 ru12, MkSomeTriposPred @u13 ru13, MkSomeTriposPred ru23, MkSomeTriposPred rum) ->
                                                                                                                                        case hpMeet hp5 (allOk @u12) (allOk @u13) of
                                                                                                                                            MkSomeMeet _ mru _ ->
                                                                                                                                                hpTrans
                                                                                                                                                    hp5
                                                                                                                                                    (hpTrans hp5 (triMeetIntro tp mru (hpTrans hp5 haveEqY (preFwd (triReidxCompExt tp p5y1y2z1 p12YYZ p5y1y2 (MkSetFunExtEq (\(MkPairOk (MkQuadOk _ _ _ _) _) MkFive25Rel -> MkTriCompRel MkFive253Rel MkProj12Rel) (\_ (MkTriCompRel MkFive253Rel MkProj12Rel) -> MkFive25Rel)) rs12 ru12 r5y1y2))) (hpTrans hp5 haveG1 (preFwd (triReidxCompExt tp p5y1y2z1 p13YYZ p5y1z1 (MkSetFunExtEq (\(MkPairOk (MkQuadOk _ _ _ _) _) MkFive23Rel -> MkTriCompRel MkFive253Rel MkProj13Rel) (\_ (MkTriCompRel MkFive253Rel MkProj13Rel) -> MkFive23Rel)) rs13 ru13 r5y1z1)))) (preBwd (triReidxMeetEq tp p5y1y2z1 mrsm ru12 ru13 rum mru)))
                                                                                                                                                    (hpTrans hp5 (trReidxMono tp p5y1y2z1 rum ru23 (tmExtL morG rs12 rs13 rs23 mrsm)) (preBwd (triReidxCompExt tp p5y1y2z1 p23YYZ p5y2z1 (MkSetFunExtEq (\(MkPairOk (MkQuadOk _ _ _ _) _) MkFive53Rel -> MkTriCompRel MkFive253Rel MkProj23Rel) (\_ (MkTriCompRel MkFive253Rel MkProj23Rel) -> MkFive53Rel)) rs23 ru23 r5y2z1)))
                                                                                                            haveEqZ =
                                                                                                                case (trReidxTot tp @(TriTriple y z z) @(TriPair y z) @(TripleOk y z z okY okZ okZ) @(PairOk y z okY okZ) @(Proj12Rel y z z) @relG p12YZZ, trReidxTot tp @(TriTriple y z z) @(TriPair y z) @(TripleOk y z z okY okZ okZ) @(PairOk y z okY okZ) @(Proj13Rel y z z) @relG p13YZZ, trReidxTot tp @(TriTriple y z z) @(TriPair z z) @(TripleOk y z z okY okZ okZ) @(PairOk z z okZ okZ) @(Proj23Rel y z z) @eqZ p23YZZ) of
                                                                                                                    (MkSomeTriposPred @s12 rs12, MkSomeTriposPred @s13 rs13, MkSomeTriposPred @s23 rs23) ->
                                                                                                                        case hpMeet (trFiber tp @(TriTriple y z z) @(TripleOk y z z okY okZ okZ)) (allOk @s12) (allOk @s13) of
                                                                                                                            MkSomeMeet @sm _ mrsm _ ->
                                                                                                                                case (trReidxTot tp @(TriPair (TriQuad x y z z) y) @(TriTriple y z z) @(PairOk (TriQuad x y z z) y (QuadOk x y z z okX okY okZ okZ) okY) @(TripleOk y z z okY okZ okZ) @(Five534Rel x y z z) @s12 p5y2z1z2, trReidxTot tp @(TriPair (TriQuad x y z z) y) @(TriTriple y z z) @(PairOk (TriQuad x y z z) y (QuadOk x y z z okX okY okZ okZ) okY) @(TripleOk y z z okY okZ okZ) @(Five534Rel x y z z) @s13 p5y2z1z2, trReidxTot tp @(TriPair (TriQuad x y z z) y) @(TriTriple y z z) @(PairOk (TriQuad x y z z) y (QuadOk x y z z okX okY okZ okZ) okY) @(TripleOk y z z okY okZ okZ) @(Five534Rel x y z z) @s23 p5y2z1z2, trReidxTot tp @(TriPair (TriQuad x y z z) y) @(TriTriple y z z) @(PairOk (TriQuad x y z z) y (QuadOk x y z z okX okY okZ okZ) okY) @(TripleOk y z z okY okZ okZ) @(Five534Rel x y z z) @sm p5y2z1z2) of
                                                                                                                                    (MkSomeTriposPred @u12 ru12, MkSomeTriposPred @u13 ru13, MkSomeTriposPred ru23, MkSomeTriposPred rum) ->
                                                                                                                                        case hpMeet hp5 (allOk @u12) (allOk @u13) of
                                                                                                                                            MkSomeMeet _ mru _ ->
                                                                                                                                                hpTrans
                                                                                                                                                    hp5
                                                                                                                                                    (hpTrans hp5 (triMeetIntro tp mru (hpTrans hp5 haveGy2z1 (preFwd (triReidxCompExt tp p5y2z1z2 p12YZZ p5y2z1 (MkSetFunExtEq (\(MkPairOk (MkQuadOk _ _ _ _) _) MkFive53Rel -> MkTriCompRel MkFive534Rel MkProj12Rel) (\_ (MkTriCompRel MkFive534Rel MkProj12Rel) -> MkFive53Rel)) rs12 ru12 r5y2z1))) (hpTrans hp5 haveG2 (preFwd (triReidxCompExt tp p5y2z1z2 p13YZZ p5y2z2 (MkSetFunExtEq (\(MkPairOk (MkQuadOk _ _ _ _) _) MkFive54Rel -> MkTriCompRel MkFive534Rel MkProj13Rel) (\_ (MkTriCompRel MkFive534Rel MkProj13Rel) -> MkFive54Rel)) rs13 ru13 r5y2z2)))) (preBwd (triReidxMeetEq tp p5y2z1z2 mrsm ru12 ru13 rum mru)))
                                                                                                                                                    (hpTrans hp5 (trReidxMono tp p5y2z1z2 rum ru23 (tmSingleVal morG rs12 rs13 rs23 mrsm)) (preBwd (triReidxCompExt tp p5y2z1z2 p23YZZ p5z1z2 (MkSetFunExtEq (\(MkPairOk (MkQuadOk _ _ _ _) _) MkFive34Rel -> MkTriCompRel MkFive534Rel MkProj23Rel) (\_ (MkTriCompRel MkFive534Rel MkProj23Rel) -> MkFive34Rel)) rs23 ru23 r5z1z2)))
                                                                                                         in case trReidxTot tp @(TriQuad x y z z) @(TriPair z z) @(QuadOk x y z z okX okY okZ okZ) @(PairOk z z okZ okZ) @(Q34Rel x y z z) @eqZ q34 of
                                                                                                                MkSomeTriposPred @qEz34 rQEz34 ->
                                                                                                                    case trReidxTot tp @(TriPair (TriQuad x y z z) y) @(TriQuad x y z z) @(PairOk (TriQuad x y z z) y (QuadOk x y z z okX okY okZ okZ) okY) @(QuadOk x y z z okX okY okZ okZ) @(FstRel (TriQuad x y z z) y) @qEz34 fst5 of
                                                                                                                        MkSomeTriposPred rF5QEz34 ->
                                                                                                                            hpTrans
                                                                                                                                hp5
                                                                                                                                haveEqZ
                                                                                                                                ( hpTrans
                                                                                                                                    hp5
                                                                                                                                    (preFwd (triReidxCompExt tp fst5 q34 p5z1z2 (MkSetFunExtEq (\(MkPairOk (MkQuadOk _ _ _ _) _) MkFive34Rel -> MkTriCompRel MkFstRel MkQ34Rel) (\_ (MkTriCompRel MkFstRel MkQ34Rel) -> MkFive34Rel)) rQEz34 rF5QEz34 r5z1z2))
                                                                                                                                    (trReidxMono tp fst5 rF5QEz34 rF5Ez (preFwd (triReidxCompExt tp q134 p23XZZ q34 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ34Rel -> MkTriCompRel MkQ134Rel MkProj23Rel) (\_ (MkTriCompRel MkQ134Rel MkProj23Rel) -> MkQ34Rel)) rEz23 rQ134Ez rQEz34)))
                                                                                                                                )
                                                                             in hpTrans hpXYZZ toFrobB (trExistsAdjBwd tp fst5 eM5 rF5Ez body5)
                                             in hpTrans hpXZZ toFrobA (trExistsAdjBwd tp q134 eMQ rQ134Ez stepA)
            , tmTotal = \rDiagX eFstGF ->
                let fstXY = fstSetFun @x @y @okX @okY
                    fstXZ = fstSetFun @x @z @okX @okZ
                    fstYZ = fstSetFun @y @z @okY @okZ
                    sndXY = sndSetFun @x @y @okX @okY
                    diagY = diagSetFun @y @okY
                    dsXY = diagSndSetFun @x @y @okX @okY
                    pbTot :: SetPullback (TriPair y z) (TriPair x y) y (TriTriple x y z) (PairOk y z okY okZ) (PairOk x y okX okY) okY (TripleOk x y z okX okY okZ) (FstRel y z) (SndRel x y) (Proj23Rel x y z) (Proj12Rel x y z)
                    pbTot =
                        MkSetPullback
                            { spF = fstYZ
                            , spG = sndXY
                            , spP1 = p23
                            , spP2 = p12
                            , spComm = \_ MkProj23Rel MkProj12Rel MkFstRel MkSndRel -> Refl
                            , spFill = \(MkPairOk oy oz) (MkPairOk ox _) MkFstRel MkSndRel -> MkSomePbWitness (MkTripleOk ox oy oz) MkProj23Rel MkProj12Rel
                            }
                    p1XYZ :: SetFun (TriTriple x y z) x (TripleOk x y z okX okY okZ) okX (Proj1Rel x y z)
                    p1XYZ = MkSetFun (\(MkTripleOk ox _ _) -> MkSomeRelOut ox MkProj1Rel) (\_ MkProj1Rel MkProj1Rel -> Refl) (\(MkTripleOk ox _ _) MkProj1Rel -> ox)
                 in case (trExistsTot tp @(TriPair x y) @x @(PairOk x y okX okY) @okX @(FstRel x y) @relF fstXY, trReidxTot tp @y @(TriPair y y) @okY @(PairOk y y okY okY) @(DiagRel y) @eqY diagY, trExistsTot tp @(TriPair y z) @y @(PairOk y z okY okZ) @okY @(FstRel y z) @relG fstYZ, trReidxTot tp @(TriPair x y) @(TriPair y y) @(PairOk x y okX okY) @(PairOk y y okY okY) @(DiagSndRel x y) @eqY dsXY) of
                        (MkSomeTriposPred eFstF, MkSomeTriposPred @eqYY rDiagY, MkSomeTriposPred @exG eFstG, MkSomeTriposPred rDsXY) ->
                            case (trReidxTot tp @(TriPair x y) @y @(PairOk x y okX okY) @okY @(SndRel x y) @eqYY sndXY, trReidxTot tp @(TriPair x y) @y @(PairOk x y okX okY) @okY @(SndRel x y) @exG sndXY, trExistsTot tp @(TriTriple x y z) @(TriPair x y) @(TripleOk x y z okX okY okZ) @(PairOk x y okX okY) @(Proj12Rel x y z) @g23 p12) of
                                (MkSomeTriposPred rSndEqYY, MkSomeTriposPred rSndExG, MkSomeTriposPred @exP12G23 eP12G23) ->
                                    case (hpMeet hpXY (allOk @relF) (allOk @exP12G23), trExistsTot tp @(TriTriple x y z) @(TriPair x y) @(TripleOk x y z okX okY okZ) @(PairOk x y okX okY) @(Proj12Rel x y z) @fg p12) of
                                        (MkSomeMeet _ mrFExG isMFExG, MkSomeTriposPred @exP12FG eP12FG) ->
                                            case (trExistsTot tp @(TriPair x y) @x @(PairOk x y okX okY) @okX @(FstRel x y) @exP12FG fstXY, trExistsTot tp @(TriTriple x y z) @x @(TripleOk x y z okX okY okZ) @okX @(Proj1Rel x y z) @fg p1XYZ) of
                                                (MkSomeTriposPred eFstExFG, MkSomeTriposPred eP1FG) ->
                                                    let fToExG =
                                                            hpTrans
                                                                hpXY
                                                                (tmStrictR morF rDsXY)
                                                                ( hpTrans
                                                                    hpXY
                                                                    (preFwd (triReidxCompExt tp sndXY diagY dsXY (MkSetFunExtEq (\(MkPairOk _ _) MkDiagSndRel -> MkTriCompRel MkSndRel MkDiagRel) (\_ (MkTriCompRel MkSndRel MkDiagRel) -> MkDiagSndRel)) rDiagY rSndEqYY rDsXY))
                                                                    ( hpTrans
                                                                        hpXY
                                                                        (trReidxMono tp sndXY rSndEqYY rSndExG (tmTotal morG rDiagY eFstG))
                                                                        (preBwd (trBCExists tp pbTot r23 eP12G23 eFstG rSndExG))
                                                                    )
                                                                )
                                                        fToExP12FG =
                                                            hpTrans
                                                                hpXY
                                                                (triMeetIntro tp mrFExG (hpRefl hpXY MkAllOk) fToExG)
                                                                (preBwd (triposFrobenius tp p12 r12 (hpMeetSpec hpXYZ mrFG) eP12FG eP12G23 isMFExG))
                                                        eq1 = triExistsCompExt tp p12 fstXY p1XYZ (MkSetFunExtEq (\(MkTripleOk _ _ _) MkProj1Rel -> MkTriCompRel MkProj12Rel MkFstRel) (\_ (MkTriCompRel MkProj12Rel MkFstRel) -> MkProj1Rel)) eP12FG eFstExFG eP1FG
                                                        eq2 = triExistsCompExt tp p13 fstXZ p1XYZ (MkSetFunExtEq (\(MkTripleOk _ _ _) MkProj1Rel -> MkTriCompRel MkProj13Rel MkFstRel) (\_ (MkTriCompRel MkProj13Rel MkFstRel) -> MkProj1Rel)) e13 eFstGF eP1FG
                                                     in hpTrans
                                                            hpX
                                                            (tmTotal morF rDiagX eFstF)
                                                            (hpTrans hpX (triposExistsMono tp fstXY eFstF eFstExFG fToExP12FG) (hpTrans hpX (preBwd eq1) (preFwd eq2)))
            }

-- | Auxiliary projections for 4-tuples and 5-tuples used inside 'compTriMor'.
data Q13Rel (a :: Type) (b :: Type) (c :: Type) (d :: Type) (q :: TriQuad a b c d) (p :: TriPair a c) where
    MkQ13Rel :: forall {a :: Type} {b :: Type} {c :: Type} {d :: Type} {u :: a} {v :: b} {w :: c} {z :: d}. Q13Rel a b c d (MkTriQuad u v w z) (MkTriPair u w)

data Q24Rel (a :: Type) (b :: Type) (c :: Type) (d :: Type) (q :: TriQuad a b c d) (p :: TriPair b d) where
    MkQ24Rel :: forall {a :: Type} {b :: Type} {c :: Type} {d :: Type} {u :: a} {v :: b} {w :: c} {z :: d}. Q24Rel a b c d (MkTriQuad u v w z) (MkTriPair v z)

data Proj1Rel (a :: Type) (b :: Type) (c :: Type) (t :: TriTriple a b c) (u :: a) where
    MkProj1Rel :: forall {a :: Type} {b :: Type} {c :: Type} {u :: a} {v :: b} {w :: c}. Proj1Rel a b c (MkTriTriple u v w) u

data Five154Rel (a :: Type) (b :: Type) (c :: Type) (d :: Type) (p :: TriPair (TriQuad a b c d) b) (t :: TriTriple a b d) where
    MkFive154Rel :: forall {a :: Type} {b :: Type} {c :: Type} {d :: Type} {x :: a} {y1 :: b} {z1 :: c} {z2 :: d} {y2 :: b}. Five154Rel a b c d (MkTriPair (MkTriQuad x y1 z1 z2) y2) (MkTriTriple x y2 z2)

data Five123Rel (a :: Type) (b :: Type) (c :: Type) (d :: Type) (p :: TriPair (TriQuad a b c d) b) (t :: TriTriple a b c) where
    MkFive123Rel :: forall {a :: Type} {b :: Type} {c :: Type} {d :: Type} {x :: a} {y1 :: b} {z1 :: c} {z2 :: d} {y2 :: b}. Five123Rel a b c d (MkTriPair (MkTriQuad x y1 z1 z2) y2) (MkTriTriple x y1 z1)

data Five12Rel (a :: Type) (b :: Type) (c :: Type) (d :: Type) (p :: TriPair (TriQuad a b c d) b) (q :: TriPair a b) where
    MkFive12Rel :: forall {a :: Type} {b :: Type} {c :: Type} {d :: Type} {x :: a} {y1 :: b} {z1 :: c} {z2 :: d} {y2 :: b}. Five12Rel a b c d (MkTriPair (MkTriQuad x y1 z1 z2) y2) (MkTriPair x y1)

data Five15Rel (a :: Type) (b :: Type) (c :: Type) (d :: Type) (p :: TriPair (TriQuad a b c d) b) (q :: TriPair a b) where
    MkFive15Rel :: forall {a :: Type} {b :: Type} {c :: Type} {d :: Type} {x :: a} {y1 :: b} {z1 :: c} {z2 :: d} {y2 :: b}. Five15Rel a b c d (MkTriPair (MkTriQuad x y1 z1 z2) y2) (MkTriPair x y2)

data Five23Rel (a :: Type) (b :: Type) (c :: Type) (d :: Type) (p :: TriPair (TriQuad a b c d) b) (q :: TriPair b c) where
    MkFive23Rel :: forall {a :: Type} {b :: Type} {c :: Type} {d :: Type} {x :: a} {y1 :: b} {z1 :: c} {z2 :: d} {y2 :: b}. Five23Rel a b c d (MkTriPair (MkTriQuad x y1 z1 z2) y2) (MkTriPair y1 z1)

data Five54Rel (a :: Type) (b :: Type) (c :: Type) (d :: Type) (p :: TriPair (TriQuad a b c d) b) (q :: TriPair b d) where
    MkFive54Rel :: forall {a :: Type} {b :: Type} {c :: Type} {d :: Type} {x :: a} {y1 :: b} {z1 :: c} {z2 :: d} {y2 :: b}. Five54Rel a b c d (MkTriPair (MkTriQuad x y1 z1 z2) y2) (MkTriPair y2 z2)

data Five53Rel (a :: Type) (b :: Type) (c :: Type) (d :: Type) (p :: TriPair (TriQuad a b c d) b) (q :: TriPair b c) where
    MkFive53Rel :: forall {a :: Type} {b :: Type} {c :: Type} {d :: Type} {x :: a} {y1 :: b} {z1 :: c} {z2 :: d} {y2 :: b}. Five53Rel a b c d (MkTriPair (MkTriQuad x y1 z1 z2) y2) (MkTriPair y2 z1)

data Five25Rel (a :: Type) (b :: Type) (c :: Type) (d :: Type) (p :: TriPair (TriQuad a b c d) b) (q :: TriPair b b) where
    MkFive25Rel :: forall {a :: Type} {b :: Type} {c :: Type} {d :: Type} {x :: a} {y1 :: b} {z1 :: c} {z2 :: d} {y2 :: b}. Five25Rel a b c d (MkTriPair (MkTriQuad x y1 z1 z2) y2) (MkTriPair y1 y2)

data Five34Rel (a :: Type) (b :: Type) (c :: Type) (d :: Type) (p :: TriPair (TriQuad a b c d) b) (q :: TriPair c d) where
    MkFive34Rel :: forall {a :: Type} {b :: Type} {c :: Type} {d :: Type} {x :: a} {y1 :: b} {z1 :: c} {z2 :: d} {y2 :: b}. Five34Rel a b c d (MkTriPair (MkTriQuad x y1 z1 z2) y2) (MkTriPair z1 z2)

data Five125Rel (a :: Type) (b :: Type) (c :: Type) (d :: Type) (p :: TriPair (TriQuad a b c d) b) (t :: TriTriple a b b) where
    MkFive125Rel :: forall {a :: Type} {b :: Type} {c :: Type} {d :: Type} {x :: a} {y1 :: b} {z1 :: c} {z2 :: d} {y2 :: b}. Five125Rel a b c d (MkTriPair (MkTriQuad x y1 z1 z2) y2) (MkTriTriple x y1 y2)

data Five253Rel (a :: Type) (b :: Type) (c :: Type) (d :: Type) (p :: TriPair (TriQuad a b c d) b) (t :: TriTriple b b c) where
    MkFive253Rel :: forall {a :: Type} {b :: Type} {c :: Type} {d :: Type} {x :: a} {y1 :: b} {z1 :: c} {z2 :: d} {y2 :: b}. Five253Rel a b c d (MkTriPair (MkTriQuad x y1 z1 z2) y2) (MkTriTriple y1 y2 z1)

data Five534Rel (a :: Type) (b :: Type) (c :: Type) (d :: Type) (p :: TriPair (TriQuad a b c d) b) (t :: TriTriple b c d) where
    MkFive534Rel :: forall {a :: Type} {b :: Type} {c :: Type} {d :: Type} {x :: a} {y1 :: b} {z1 :: c} {z2 :: d} {y2 :: b}. Five534Rel a b c d (MkTriPair (MkTriQuad x y1 z1 z2) y2) (MkTriTriple y2 z1 z2)

-- | Left identity law in @Set[P]@: @id_Y . f <=> f@.
triIdLeft ::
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
        {f12 :: TPred prop (TriTriple x y y)}
        {e23 :: TPred prop (TriTriple x y y)}
        {fg :: TPred prop (TriTriple x y y)}
        {relIdF :: TPred prop (TriPair x y)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMor prop ent meetR reidxR exR x okX eqX y okY eqY relF ->
    TriCompSpec prop meetR reidxR exR x y y okX okY okY relF eqY f12 e23 fg relIdF ->
    TriMorEq prop ent x okX y okY relIdF relF
triIdLeft tp morF spec@(MkTriCompSpec r12 r23 mrFG e13) =
    let p13 = proj13SetFun @x @y @y @okX @okY @okY
        compMor = compTriMor tp (idTriMor tp (tmCod morF)) morF spec
     in case trReidxTot tp @(TriTriple x y y) @(TriPair x y) @(TripleOk x y y okX okY okY) @(PairOk x y okX okY) @(Proj13Rel x y y) @relF p13 of
            MkSomeTriposPred rF13 ->
                triMorEqFromLeft tp compMor morF (trExistsAdjBwd tp p13 e13 rF13 (tmExtR morF r12 r23 rF13 mrFG))

-- | Right identity law in @Set[P]@: @f . id_X <=> f@.
triIdRight ::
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
        {eq12 :: TPred prop (TriTriple x x y)}
        {f23 :: TPred prop (TriTriple x x y)}
        {fg :: TPred prop (TriTriple x x y)}
        {relFId :: TPred prop (TriPair x y)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMor prop ent meetR reidxR exR x okX eqX y okY eqY relF ->
    TriCompSpec prop meetR reidxR exR x x y okX okX okY eqX relF eq12 f23 fg relFId ->
    TriMorEq prop ent x okX y okY relFId relF
triIdRight tp morF spec@(MkTriCompSpec r12 r23 mrFG e13) =
    let hpXXY = trFiber tp @(TriTriple x x y) @(TripleOk x x y okX okX okY)
        p12 = proj12SetFun @x @x @y @okX @okX @okY
        p13 = proj13SetFun @x @x @y @okX @okX @okY
        p23 = proj23SetFun @x @x @y @okX @okX @okY
        p21 = proj21SetFun @x @x @y @okX @okX @okY
        swX = swapSetFun @x @x @okX @okX
        swap12 = swap12SetFun @x @x @y @okX @okX @okY
        compMor = compTriMor tp morF (idTriMor tp (tmDom morF)) spec
     in case (trReidxTot tp @(TriPair x x) @(TriPair x x) @(PairOk x x okX okX) @(PairOk x x okX okX) @(SwapRel x x) @eqX swX, trReidxTot tp @(TriTriple x x y) @(TriPair x x) @(TripleOk x x y okX okX okY) @(PairOk x x okX okX) @(Proj21Rel x x y) @eqX p21, trReidxTot tp @(TriTriple x x y) @(TriPair x y) @(TripleOk x x y okX okX okY) @(PairOk x y okX okY) @(Proj13Rel x x y) @relF p13) of
            (MkSomeTriposPred @eqSw rSw, MkSomeTriposPred r21, MkSomeTriposPred @f13 rF13) ->
                case (trReidxTot tp @(TriTriple x x y) @(TriPair x x) @(TripleOk x x y okX okX okY) @(PairOk x x okX okX) @(Proj12Rel x x y) @eqSw p12, hpMeet hpXXY (allOk @eq12) (allOk @f13)) of
                    (MkSomeTriposPred rP12Sw, MkSomeMeet @mExt _ mrExt _) ->
                        case (trReidxTot tp @(TriTriple x x y) @(TriTriple x x y) @(TripleOk x x y okX okX okY) @(TripleOk x x y okX okX okY) @(Swap12Rel x x y) @eq12 swap12, trReidxTot tp @(TriTriple x x y) @(TriTriple x x y) @(TripleOk x x y okX okX okY) @(TripleOk x x y okX okX okY) @(Swap12Rel x x y) @f13 swap12, trReidxTot tp @(TriTriple x x y) @(TriTriple x x y) @(TripleOk x x y okX okX okY) @(TripleOk x x y okX okX okY) @(Swap12Rel x x y) @f23 swap12, trReidxTot tp @(TriTriple x x y) @(TriTriple x x y) @(TripleOk x x y okX okX okY) @(TripleOk x x y okX okX okY) @(Swap12Rel x x y) @mExt swap12) of
                            (MkSomeTriposPred @s12 rs12, MkSomeTriposPred @s13 rs13, MkSomeTriposPred rs23, MkSomeTriposPred rsM) ->
                                case hpMeet hpXXY (allOk @s12) (allOk @s13) of
                                    MkSomeMeet _ mrSM _ ->
                                        let to21 = hpTrans hpXXY (triMeetL tp mrFG) (hpTrans hpXXY (trReidxMono tp p12 r12 rP12Sw (toSym (tmDom morF) rSw)) (preBwd (triReidxCompExt tp p12 swX p21 (MkSetFunExtEq (\(MkTripleOk _ _ _) MkProj21Rel -> MkTriCompRel MkProj12Rel MkSwapRel) (\_ (MkTriCompRel MkProj12Rel MkSwapRel) -> MkProj21Rel)) rSw rP12Sw r21)))
                                            toS12 = hpTrans hpXXY to21 (preFwd (triReidxCompExt tp swap12 p12 p21 (MkSetFunExtEq (\(MkTripleOk _ _ _) MkProj21Rel -> MkTriCompRel MkSwap12Rel MkProj12Rel) (\_ (MkTriCompRel MkSwap12Rel MkProj12Rel) -> MkProj21Rel)) r12 rs12 r21))
                                            toS13 = hpTrans hpXXY (triMeetR tp mrFG) (preFwd (triReidxCompExt tp swap12 p13 p23 (MkSetFunExtEq (\(MkTripleOk _ _ _) MkProj23Rel -> MkTriCompRel MkSwap12Rel MkProj13Rel) (\_ (MkTriCompRel MkSwap12Rel MkProj13Rel) -> MkProj23Rel)) rF13 rs13 r23))
                                            body = hpTrans hpXXY (hpTrans hpXXY (triMeetIntro tp mrSM toS12 toS13) (preBwd (triReidxMeetEq tp swap12 mrExt rs12 rs13 rsM mrSM))) (hpTrans hpXXY (trReidxMono tp swap12 rsM rs23 (tmExtL morF r12 rF13 r23 mrExt)) (preBwd (triReidxCompExt tp swap12 p23 p13 (MkSetFunExtEq (\(MkTripleOk _ _ _) MkProj13Rel -> MkTriCompRel MkSwap12Rel MkProj23Rel) (\_ (MkTriCompRel MkSwap12Rel MkProj23Rel) -> MkProj13Rel)) r23 rs23 rF13)))
                                         in triMorEqFromLeft tp compMor morF (trExistsAdjBwd tp p13 e13 rF13 body)

{- | Associativity of composition in @Set[P]@: @(h . g) . f <=> h . (g . f)@.
Proved via Beck-Chevalley ('trBCExists') and Frobenius ('triposFrobenius')
on 'quadPbRight' and 'quadPbLeft'.
-}
triAssoc ::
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
        {z :: Type}
        {okZ :: z -> Type}
        {eqZ :: TPred prop (TriPair z z)}
        {w :: Type}
        {okW :: w -> Type}
        {eqW :: TPred prop (TriPair w w)}
        {f :: TPred prop (TriPair x y)}
        {g :: TPred prop (TriPair y z)}
        {h :: TPred prop (TriPair z w)}
        {f12 :: TPred prop (TriTriple x y z)}
        {g23 :: TPred prop (TriTriple x y z)}
        {mFG :: TPred prop (TriTriple x y z)}
        {gf :: TPred prop (TriPair x z)}
        {g12 :: TPred prop (TriTriple y z w)}
        {h23 :: TPred prop (TriTriple y z w)}
        {mGH :: TPred prop (TriTriple y z w)}
        {hg :: TPred prop (TriPair y w)}
        {l12 :: TPred prop (TriTriple x y w)}
        {l23 :: TPred prop (TriTriple x y w)}
        {mL :: TPred prop (TriTriple x y w)}
        {lhs :: TPred prop (TriPair x w)}
        {r12 :: TPred prop (TriTriple x z w)}
        {r23 :: TPred prop (TriTriple x z w)}
        {mR :: TPred prop (TriTriple x z w)}
        {rhs :: TPred prop (TriPair x w)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMor prop ent meetR reidxR exR x okX eqX y okY eqY f ->
    TriMor prop ent meetR reidxR exR y okY eqY z okZ eqZ g ->
    TriMor prop ent meetR reidxR exR z okZ eqZ w okW eqW h ->
    TriCompSpec prop meetR reidxR exR x y z okX okY okZ f g f12 g23 mFG gf ->
    TriCompSpec prop meetR reidxR exR y z w okY okZ okW g h g12 h23 mGH hg ->
    TriCompSpec prop meetR reidxR exR x y w okX okY okW f hg l12 l23 mL lhs ->
    TriCompSpec prop meetR reidxR exR x z w okX okZ okW gf h r12 r23 mR rhs ->
    TriMorEq prop ent x okX w okW lhs rhs
triAssoc tp morF morG morH spGF@(MkTriCompSpec rf12 rg23 mrfg eGF) spHG@(MkTriCompSpec rg12 rh23 mrgh eHG) spLhs@(MkTriCompSpec rl12 rl23 mrLhs eLhs) spRhs@(MkTriCompSpec rr12 rr23 mrRhs eRhs) =
    let hpXYW = trFiber tp @(TriTriple x y w) @(TripleOk x y w okX okY okW)
        hpXZW = trFiber tp @(TriTriple x z w) @(TripleOk x z w okX okZ okW)
        hpQ = trFiber tp @(TriQuad x y z w) @(QuadOk x y z w okX okY okZ okW)
        hpXW = trFiber tp @(TriPair x w) @(PairOk x w okX okW)
        q12 = q12SetFun @x @y @z @w @okX @okY @okZ @okW
        q23 = q23SetFun @x @y @z @w @okX @okY @okZ @okW
        q34 = q34SetFun @x @y @z @w @okX @okY @okZ @okW
        q14 = q14SetFun @x @y @z @w @okX @okY @okZ @okW
        q123 = q123SetFun @x @y @z @w @okX @okY @okZ @okW
        q234 = q234SetFun @x @y @z @w @okX @okY @okZ @okW
        q124 = q124SetFun @x @y @z @w @okX @okY @okZ @okW
        q134 = q134SetFun @x @y @z @w @okX @okY @okZ @okW
        p12XYW = proj12SetFun @x @y @w @okX @okY @okW
        p13XYW = proj13SetFun @x @y @w @okX @okY @okW
        p23XZW = proj23SetFun @x @z @w @okX @okZ @okW
        p13XZW = proj13SetFun @x @z @w @okX @okZ @okW
        p12XYZ = proj12SetFun @x @y @z @okX @okY @okZ
        p23XYZ = proj23SetFun @x @y @z @okX @okY @okZ
        p12YZW = proj12SetFun @y @z @w @okY @okZ @okW
        p23YZW = proj23SetFun @y @z @w @okY @okZ @okW
        pbR = quadPbRight @x @y @z @w @okX @okY @okZ @okW
        pbL = quadPbLeft @x @y @z @w @okX @okY @okZ @okW
        morLhs = compTriMor tp (compTriMor tp morH morG spHG) morF spLhs
        morRhs = compTriMor tp morH (compTriMor tp morG morF spGF) spRhs
     in case (trReidxTot tp @(TriQuad x y z w) @(TriPair x y) @(QuadOk x y z w okX okY okZ okW) @(PairOk x y okX okY) @(Q12Rel x y z w) @f q12, trReidxTot tp @(TriQuad x y z w) @(TriPair y z) @(QuadOk x y z w okX okY okZ okW) @(PairOk y z okY okZ) @(Q23Rel x y z w) @g q23, trReidxTot tp @(TriQuad x y z w) @(TriPair z w) @(QuadOk x y z w okX okY okZ okW) @(PairOk z w okZ okW) @(Q34Rel x y z w) @h q34) of
            (MkSomeTriposPred rQF, MkSomeTriposPred rQG, MkSomeTriposPred rQH) ->
                case (trReidxTot tp @(TriQuad x y z w) @(TriTriple y z w) @(QuadOk x y z w okX okY okZ okW) @(TripleOk y z w okY okZ okW) @(Q234Rel x y z w) @mGH q234, trReidxTot tp @(TriQuad x y z w) @(TriTriple x y w) @(QuadOk x y z w okX okY okZ okW) @(TripleOk x y w okX okY okW) @(Q124Rel x y z w) @l12 q124, trReidxTot tp @(TriQuad x y z w) @(TriTriple x y z) @(QuadOk x y z w okX okY okZ okW) @(TripleOk x y z okX okY okZ) @(Q123Rel x y z w) @mFG q123, trReidxTot tp @(TriQuad x y z w) @(TriTriple x z w) @(QuadOk x y z w okX okY okZ okW) @(TripleOk x z w okX okZ okW) @(Q134Rel x y z w) @r23 q134) of
                    (MkSomeTriposPred @q234GH rQ234GH, MkSomeTriposPred @q124F rQ124F, MkSomeTriposPred @q123FG rQ123FG, MkSomeTriposPred @q134H rQ134H) ->
                        case (trExistsTot tp @(TriQuad x y z w) @(TriTriple x y w) @(QuadOk x y z w okX okY okZ okW) @(TripleOk x y w okX okY okW) @(Q124Rel x y z w) @q234GH q124, hpMeet hpQ (allOk @q124F) (allOk @q234GH), trExistsTot tp @(TriQuad x y z w) @(TriTriple x z w) @(QuadOk x y z w okX okY okZ okW) @(TripleOk x z w okX okZ okW) @(Q134Rel x y z w) @q123FG q134, hpMeet hpQ (allOk @q134H) (allOk @q123FG)) of
                            (MkSomeTriposPred @exQ124 eQ124, MkSomeMeet @mQL _ mrQL isMQL, MkSomeTriposPred @exQ134 eQ134, MkSomeMeet @mQR _ mrQR isMQR) ->
                                case (trExistsTot tp @(TriQuad x y z w) @(TriTriple x y w) @(QuadOk x y z w okX okY okZ okW) @(TripleOk x y w okX okY okW) @(Q124Rel x y z w) @mQL q124, hpMeet hpXYW (allOk @l12) (allOk @exQ124), trExistsTot tp @(TriQuad x y z w) @(TriTriple x z w) @(QuadOk x y z w okX okY okZ okW) @(TripleOk x z w okX okZ okW) @(Q134Rel x y z w) @mQR q134, hpMeet hpXZW (allOk @r23) (allOk @exQ134)) of
                                    (MkSomeTriposPred @exMQL eMQL, MkSomeMeet _ mrXYW isMXYW, MkSomeTriposPred @exMQR eMQR, MkSomeMeet _ mrXZW isMXZW) ->
                                        case (trExistsTot tp @(TriTriple x y w) @(TriPair x w) @(TripleOk x y w okX okY okW) @(PairOk x w okX okW) @(Proj13Rel x y w) @exMQL p13XYW, trExistsTot tp @(TriQuad x y z w) @(TriPair x w) @(QuadOk x y z w okX okY okZ okW) @(PairOk x w okX okW) @(Q14Rel x y z w) @mQL q14, trExistsTot tp @(TriTriple x z w) @(TriPair x w) @(TripleOk x z w okX okZ okW) @(PairOk x w okX okW) @(Proj13Rel x z w) @exMQR p13XZW, trExistsTot tp @(TriQuad x y z w) @(TriPair x w) @(QuadOk x y z w okX okY okZ okW) @(PairOk x w okX okW) @(Q14Rel x y z w) @mQR q14) of
                                            (MkSomeTriposPred eP13ExMQL, MkSomeTriposPred eQ14L, MkSomeTriposPred eP13ExMQR, MkSomeTriposPred eQ14R) ->
                                                let lhsToQ =
                                                        let step1 = triMeetCong tp mrLhs mrXYW (hpRefl hpXYW MkAllOk) (preBwd (trBCExists tp pbR rQ234GH eQ124 eHG rl23))
                                                            step2 = preBwd (triposFrobenius tp q124 rQ124F isMQL eMQL eQ124 isMXYW)
                                                            eqComp = triExistsCompExt tp q124 p13XYW q14 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ14Rel -> MkTriCompRel MkQ124Rel MkProj13Rel) (\_ (MkTriCompRel MkQ124Rel MkProj13Rel) -> MkQ14Rel)) eMQL eP13ExMQL eQ14L
                                                         in hpTrans hpXW (triposExistsMono tp p13XYW eLhs eP13ExMQL (hpTrans hpXYW step1 step2)) (preBwd eqComp)
                                                    qToRhs =
                                                        let step1 = preFwd (triposFrobenius tp q134 rQ134H isMQR eMQR eQ134 isMXZW)
                                                            step2 = triMeetIntro tp mrRhs (hpTrans hpXZW (triMeetR tp mrXZW) (preFwd (trBCExists tp pbL rQ123FG eQ134 eGF rr12))) (triMeetL tp mrXZW)
                                                            eqComp = triExistsCompExt tp q134 p13XZW q14 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ14Rel -> MkTriCompRel MkQ134Rel MkProj13Rel) (\_ (MkTriCompRel MkQ134Rel MkProj13Rel) -> MkQ14Rel)) eMQR eP13ExMQR eQ14R
                                                         in hpTrans hpXW (preFwd eqComp) (triposExistsMono tp p13XZW eP13ExMQR eRhs (hpTrans hpXZW step1 step2))
                                                    mQLToMQR =
                                                        case (trReidxTot tp @(TriQuad x y z w) @(TriTriple y z w) @(QuadOk x y z w okX okY okZ okW) @(TripleOk y z w okY okZ okW) @(Q234Rel x y z w) @g12 q234, trReidxTot tp @(TriQuad x y z w) @(TriTriple y z w) @(QuadOk x y z w okX okY okZ okW) @(TripleOk y z w okY okZ okW) @(Q234Rel x y z w) @h23 q234, trReidxTot tp @(TriQuad x y z w) @(TriTriple x y z) @(QuadOk x y z w okX okY okZ okW) @(TripleOk x y z okX okY okZ) @(Q123Rel x y z w) @f12 q123, trReidxTot tp @(TriQuad x y z w) @(TriTriple x y z) @(QuadOk x y z w okX okY okZ okW) @(TripleOk x y z okX okY okZ) @(Q123Rel x y z w) @g23 q123) of
                                                            (MkSomeTriposPred @a1 ra1, MkSomeTriposPred @a2 ra2, MkSomeTriposPred @b1 rb1, MkSomeTriposPred @b2 rb2) ->
                                                                case (hpMeet hpQ (allOk @a1) (allOk @a2), hpMeet hpQ (allOk @b1) (allOk @b2)) of
                                                                    (MkSomeMeet _ mrA _, MkSomeMeet _ mrB _) ->
                                                                        let getF = hpTrans hpQ (triMeetL tp mrQL) (preBwd (triReidxCompExt tp q124 p12XYW q12 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ12Rel -> MkTriCompRel MkQ124Rel MkProj12Rel) (\_ (MkTriCompRel MkQ124Rel MkProj12Rel) -> MkQ12Rel)) rl12 rQ124F rQF))
                                                                            splitGH = hpTrans hpQ (triMeetR tp mrQL) (preFwd (triReidxMeetEq tp q234 mrgh ra1 ra2 rQ234GH mrA))
                                                                            getG = hpTrans hpQ splitGH (hpTrans hpQ (triMeetL tp mrA) (preBwd (triReidxCompExt tp q234 p12YZW q23 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ23Rel -> MkTriCompRel MkQ234Rel MkProj12Rel) (\_ (MkTriCompRel MkQ234Rel MkProj12Rel) -> MkQ23Rel)) rg12 ra1 rQG)))
                                                                            getH = hpTrans hpQ splitGH (hpTrans hpQ (triMeetR tp mrA) (preBwd (triReidxCompExt tp q234 p23YZW q34 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ34Rel -> MkTriCompRel MkQ234Rel MkProj23Rel) (\_ (MkTriCompRel MkQ234Rel MkProj23Rel) -> MkQ34Rel)) rh23 ra2 rQH)))
                                                                            toB1 = hpTrans hpQ getF (preFwd (triReidxCompExt tp q123 p12XYZ q12 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ12Rel -> MkTriCompRel MkQ123Rel MkProj12Rel) (\_ (MkTriCompRel MkQ123Rel MkProj12Rel) -> MkQ12Rel)) rf12 rb1 rQF))
                                                                            toB2 = hpTrans hpQ getG (preFwd (triReidxCompExt tp q123 p23XYZ q23 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ23Rel -> MkTriCompRel MkQ123Rel MkProj23Rel) (\_ (MkTriCompRel MkQ123Rel MkProj23Rel) -> MkQ23Rel)) rg23 rb2 rQG))
                                                                            to123FG = hpTrans hpQ (triMeetIntro tp mrB toB1 toB2) (preBwd (triReidxMeetEq tp q123 mrfg rb1 rb2 rQ123FG mrB))
                                                                            to134H = hpTrans hpQ getH (preFwd (triReidxCompExt tp q134 p23XZW q34 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ34Rel -> MkTriCompRel MkQ134Rel MkProj23Rel) (\_ (MkTriCompRel MkQ134Rel MkProj23Rel) -> MkQ34Rel)) rr23 rQ134H rQH))
                                                                         in triMeetIntro tp mrQR to134H to123FG
                                                 in triMorEqFromLeft tp morLhs morRhs (hpTrans hpXW lhsToQ (hpTrans hpXW (triposExistsMono tp q14 eQ14L eQ14R mQLToMQR) qToRhs))

-- ---------------------------------------------------------------------------
-- 4. Finite limits: terminal object
-- ---------------------------------------------------------------------------

-- | Section @v |-> (v, ())@ from @x@ into @TriPair x TriUnit@.
data UnitSecRel (x :: Type) (v :: x) (p :: TriPair x TriUnit) where
    MkUnitSecRel :: forall {x :: Type} {v :: x}. UnitSecRel x v (MkTriPair v MkTriUnit)

-- | 'SetFun' for 'UnitSecRel'.
unitSecSetFun ::
    forall (x :: Type) (okX :: x -> Type).
    SetFun x (TriPair x TriUnit) okX (PairOk x TriUnit okX (AllOk TriUnit)) (UnitSecRel x)
unitSecSetFun =
    MkSetFun
        { sfTotal = \ox -> MkSomeRelOut (MkPairOk ox MkAllOk) MkUnitSecRel
        , sfFun = \_ MkUnitSecRel MkUnitSecRel -> Refl
        , sfCodOk = \ox MkUnitSecRel -> MkPairOk ox MkAllOk
        }

-- | Any predicate entails the reindexing of a fiber top predicate.
triEntReidxTop ::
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
        {tJ :: TPred prop j}
        {ft :: TPred prop i}
        {phi :: TPred prop i}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    SetFun i j okI okJ f ->
    IsTop (AllOk (TPred prop j)) (ent j okJ) tJ ->
    reidxR i j okI okJ f tJ ft ->
    ent i okI phi ft
triEntReidxTop tp sf (MkIsTop topFn) rT =
    case trExistsTot tp @i @j @okI @okJ @f @phi sf of
        MkSomeTriposPred ePhi ->
            trExistsAdjFwd tp sf ePhi rT (topFn MkAllOk)

-- | Terminal object @(1, top)@ of @Set[P]@.
triTermObj ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {eq1 :: TPred prop (TriPair TriUnit TriUnit)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    IsTop (AllOk (TPred prop (TriPair TriUnit TriUnit))) (ent (TriPair TriUnit TriUnit) (PairOk TriUnit TriUnit (AllOk TriUnit) (AllOk TriUnit))) eq1 ->
    TriObj prop ent meetR reidxR TriUnit (AllOk TriUnit) eq1
triTermObj tp isTop =
    MkTriObj
        { toSym = \rSw -> triEntReidxTop tp (swapSetFun @TriUnit @TriUnit @(AllOk TriUnit) @(AllOk TriUnit)) isTop rSw
        , toTrans = \_ _ r13 _ ->
            triEntReidxTop tp (proj13SetFun @TriUnit @TriUnit @TriUnit @(AllOk TriUnit) @(AllOk TriUnit) @(AllOk TriUnit)) isTop r13
        }

-- | Build the terminal morphism predicate @!_X(x, ()) = eqX(x, x)@.
triBangTot ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    forall
        (x :: Type)
        (okX :: x -> Type)
        (eqX :: TPred prop (TriPair x x)).
    SomeTriposPred
        (reidxR (TriPair x TriUnit) (TriPair x x) (PairOk x TriUnit okX (AllOk TriUnit)) (PairOk x x okX okX) (DiagFstRel x TriUnit))
        eqX
triBangTot tp @x @okX @eqX =
    trReidxTot
        tp
        @(TriPair x TriUnit)
        @(TriPair x x)
        @(PairOk x TriUnit okX (AllOk TriUnit))
        @(PairOk x x okX okX)
        @(DiagFstRel x TriUnit)
        @eqX
        (diagFstSetFun @x @TriUnit @okX @(AllOk TriUnit))

-- | Terminal morphism @!_X : (X, eqX) -> (1, eq1)@ in @Set[P]@.
triBangMor ::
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
        {eq1 :: TPred prop (TriPair TriUnit TriUnit)}
        {bangRel :: TPred prop (TriPair x TriUnit)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriObj prop ent meetR reidxR x okX eqX ->
    IsTop (AllOk (TPred prop (TriPair TriUnit TriUnit))) (ent (TriPair TriUnit TriUnit) (PairOk TriUnit TriUnit (AllOk TriUnit) (AllOk TriUnit))) eq1 ->
    reidxR (TriPair x TriUnit) (TriPair x x) (PairOk x TriUnit okX (AllOk TriUnit)) (PairOk x x okX okX) (DiagFstRel x TriUnit) eqX bangRel ->
    TriMor prop ent meetR reidxR exR x okX eqX TriUnit (AllOk TriUnit) eq1 bangRel
triBangMor tp objX isTop rBang =
    let dfXU = diagFstSetFun @x @TriUnit @okX @(AllOk TriUnit)
        dsXU = diagSndSetFun @x @TriUnit @okX @(AllOk TriUnit)
        dsXX = diagSndSetFun @x @x @okX @okX
        p12XXU = proj12SetFun @x @x @TriUnit @okX @okX @(AllOk TriUnit)
        p23XXU = proj23SetFun @x @x @TriUnit @okX @okX @(AllOk TriUnit)
        p12XUU = proj12SetFun @x @TriUnit @TriUnit @okX @(AllOk TriUnit) @(AllOk TriUnit)
        p13XUU = proj13SetFun @x @TriUnit @TriUnit @okX @(AllOk TriUnit) @(AllOk TriUnit)
        p23XUU = proj23SetFun @x @TriUnit @TriUnit @okX @(AllOk TriUnit) @(AllOk TriUnit)
        fstXU = fstSetFun @x @TriUnit @okX @(AllOk TriUnit)
        secX = unitSecSetFun @x @okX
        diagX = diagSetFun @x @okX
        idX = idSetFun @x @okX
        hpXXU = trFiber tp @(TriTriple x x TriUnit) @(TripleOk x x TriUnit okX okX (AllOk TriUnit))
        hpXUU = trFiber tp @(TriTriple x TriUnit TriUnit) @(TripleOk x TriUnit TriUnit okX (AllOk TriUnit) (AllOk TriUnit))
        hpX = trFiber tp @x @okX
     in MkTriMor
            { tmDom = objX
            , tmCod = triTermObj tp isTop
            , tmStrictL = \rDf -> preFwd (triposReidxUnique tp dfXU rBang rDf)
            , tmStrictR = \rDs -> triEntReidxTop tp dsXU isTop rDs
            , tmExtL = \rEx12 _ rF23 mr1 ->
                case trReidxTot tp @(TriPair x x) @(TriPair x x) @(PairOk x x okX okX) @(PairOk x x okX okX) @(DiagSndRel x x) @eqX dsXX of
                    MkSomeTriposPred @eqYY rDsXX ->
                        case (trReidxTot tp @(TriTriple x x TriUnit) @(TriPair x x) @(TripleOk x x TriUnit okX okX (AllOk TriUnit)) @(PairOk x x okX okX) @(Proj12Rel x x TriUnit) @eqYY p12XXU, trReidxTot tp @(TriTriple x x TriUnit) @(TriPair x x) @(TripleOk x x TriUnit okX okX (AllOk TriUnit)) @(PairOk x x okX okX) @(TriCompRel (TriTriple x x TriUnit) (TriPair x x) (TriPair x x) (DiagSndRel x x) (Proj12Rel x x TriUnit)) @eqX (compSetFun dsXX p12XXU), trReidxTot tp @(TriTriple x x TriUnit) @(TriPair x x) @(TripleOk x x TriUnit okX okX (AllOk TriUnit)) @(PairOk x x okX okX) @(TriCompRel (TriTriple x x TriUnit) (TriPair x TriUnit) (TriPair x x) (DiagFstRel x TriUnit) (Proj23Rel x x TriUnit)) @eqX (compSetFun dfXU p23XXU)) of
                            (MkSomeTriposPred rP12Ds, MkSomeTriposPred rC1, MkSomeTriposPred rC2) ->
                                let extC :: SetFunExtEq (TriTriple x x TriUnit) (TriPair x x) (TripleOk x x TriUnit okX okX (AllOk TriUnit)) (TriCompRel (TriTriple x x TriUnit) (TriPair x x) (TriPair x x) (DiagSndRel x x) (Proj12Rel x x TriUnit)) (TriCompRel (TriTriple x x TriUnit) (TriPair x TriUnit) (TriPair x x) (DiagFstRel x TriUnit) (Proj23Rel x x TriUnit))
                                    extC = MkSetFunExtEq (\_ (MkTriCompRel MkProj12Rel MkDiagSndRel) -> MkTriCompRel MkProj23Rel MkDiagFstRel) (\_ (MkTriCompRel MkProj23Rel MkDiagFstRel) -> MkTriCompRel MkProj12Rel MkDiagSndRel)
                                 in hpTrans
                                        hpXXU
                                        (triMeetL tp mr1)
                                        ( hpTrans
                                            hpXXU
                                            (trReidxMono tp p12XXU rEx12 rP12Ds (toStrictR tp objX rDsXX))
                                            ( hpTrans
                                                hpXXU
                                                (preBwd (trReidxComp tp dsXX p12XXU rDsXX rP12Ds rC1))
                                                (hpTrans hpXXU (preFwd (triReidxExtEq tp (compSetFun dsXX p12XXU) (compSetFun dfXU p23XXU) extC rC1 rC2)) (preFwd (trReidxComp tp dfXU p23XXU rBang rF23 rC2)))
                                            )
                                        )
            , tmExtR = \rF12 _ rF13 mr1 ->
                case (trReidxTot tp @(TriTriple x TriUnit TriUnit) @(TriPair x x) @(TripleOk x TriUnit TriUnit okX (AllOk TriUnit) (AllOk TriUnit)) @(PairOk x x okX okX) @(TriCompRel (TriTriple x TriUnit TriUnit) (TriPair x TriUnit) (TriPair x x) (DiagFstRel x TriUnit) (Proj12Rel x TriUnit TriUnit)) @eqX (compSetFun dfXU p12XUU), trReidxTot tp @(TriTriple x TriUnit TriUnit) @(TriPair x x) @(TripleOk x TriUnit TriUnit okX (AllOk TriUnit) (AllOk TriUnit)) @(PairOk x x okX okX) @(TriCompRel (TriTriple x TriUnit TriUnit) (TriPair x TriUnit) (TriPair x x) (DiagFstRel x TriUnit) (Proj13Rel x TriUnit TriUnit)) @eqX (compSetFun dfXU p13XUU)) of
                    (MkSomeTriposPred rC1, MkSomeTriposPred rC2) ->
                        let extC :: SetFunExtEq (TriTriple x TriUnit TriUnit) (TriPair x x) (TripleOk x TriUnit TriUnit okX (AllOk TriUnit) (AllOk TriUnit)) (TriCompRel (TriTriple x TriUnit TriUnit) (TriPair x TriUnit) (TriPair x x) (DiagFstRel x TriUnit) (Proj12Rel x TriUnit TriUnit)) (TriCompRel (TriTriple x TriUnit TriUnit) (TriPair x TriUnit) (TriPair x x) (DiagFstRel x TriUnit) (Proj13Rel x TriUnit TriUnit))
                            extC = MkSetFunExtEq (\_ (MkTriCompRel MkProj12Rel MkDiagFstRel) -> MkTriCompRel MkProj13Rel MkDiagFstRel) (\_ (MkTriCompRel MkProj13Rel MkDiagFstRel) -> MkTriCompRel MkProj12Rel MkDiagFstRel)
                         in hpTrans
                                hpXUU
                                (triMeetL tp mr1)
                                (hpTrans hpXUU (preBwd (trReidxComp tp dfXU p12XUU rBang rF12 rC1)) (hpTrans hpXUU (preFwd (triReidxExtEq tp (compSetFun dfXU p12XUU) (compSetFun dfXU p13XUU) extC rC1 rC2)) (preFwd (trReidxComp tp dfXU p13XUU rBang rF13 rC2))))
            , tmSingleVal = \_ _ rE23 _ -> triEntReidxTop tp p23XUU isTop rE23
            , tmTotal = \ @_ @exF rDiag rExF ->
                case (trReidxTot tp @(TriPair x TriUnit) @x @(PairOk x TriUnit okX (AllOk TriUnit)) @okX @(FstRel x TriUnit) @exF fstXU, trReidxTot tp @x @(TriPair x TriUnit) @okX @(PairOk x TriUnit okX (AllOk TriUnit)) @(UnitSecRel x) @bangRel secX, trReidxTot tp @x @x @okX @okX @(IdRel x) @exF idX) of
                    (MkSomeTriposPred @fstEx rFstEx, MkSomeTriposPred rSecBang, MkSomeTriposPred rIdEx) ->
                        case trReidxTot tp @x @(TriPair x TriUnit) @okX @(PairOk x TriUnit okX (AllOk TriUnit)) @(UnitSecRel x) @fstEx secX of
                            MkSomeTriposPred rSecFstEx ->
                                let extDiag :: SetFunExtEq x (TriPair x x) okX (DiagRel x) (TriCompRel x (TriPair x TriUnit) (TriPair x x) (DiagFstRel x TriUnit) (UnitSecRel x))
                                    extDiag = MkSetFunExtEq (\_ MkDiagRel -> MkTriCompRel MkUnitSecRel MkDiagFstRel) (\_ (MkTriCompRel MkUnitSecRel MkDiagFstRel) -> MkDiagRel)
                                    extId :: SetFunExtEq x x okX (IdRel x) (TriCompRel x (TriPair x TriUnit) x (FstRel x TriUnit) (UnitSecRel x))
                                    extId = MkSetFunExtEq (\_ MkIdRel -> MkTriCompRel MkUnitSecRel MkFstRel) (\_ (MkTriCompRel MkUnitSecRel MkFstRel) -> MkIdRel)
                                 in hpTrans
                                        hpX
                                        (preFwd (triReidxCompExt tp secX dfXU diagX extDiag rBang rSecBang rDiag))
                                        ( hpTrans
                                            hpX
                                            (trReidxMono tp secX rSecBang rSecFstEx (trExistsAdjFwd tp fstXU rExF rFstEx (hpRefl hpX MkAllOk)))
                                            (hpTrans hpX (preBwd (triReidxCompExt tp secX fstXU idX extId rFstEx rSecFstEx rIdEx)) (preFwd (trReidxId tp rIdEx)))
                                        )
            }

-- | Uniqueness of morphisms into the terminal object @1@ in @Set[P]@.
triBangUnique ::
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
        {eq1 :: TPred prop (TriPair TriUnit TriUnit)}
        {relG :: TPred prop (TriPair x TriUnit)}
        {bangRel :: TPred prop (TriPair x TriUnit)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    IsTop (AllOk (TPred prop (TriPair TriUnit TriUnit))) (ent (TriPair TriUnit TriUnit) (PairOk TriUnit TriUnit (AllOk TriUnit) (AllOk TriUnit))) eq1 ->
    reidxR (TriPair x TriUnit) (TriPair x x) (PairOk x TriUnit okX (AllOk TriUnit)) (PairOk x x okX okX) (DiagFstRel x TriUnit) eqX bangRel ->
    TriMor prop ent meetR reidxR exR x okX eqX TriUnit (AllOk TriUnit) eq1 relG ->
    TriMorEq prop ent x okX TriUnit (AllOk TriUnit) relG bangRel
triBangUnique tp isTop rBang morG =
    triMorEqFromLeft tp morG (triBangMor tp (tmDom morG) isTop rBang) (tmStrictL morG rBang)

-- ---------------------------------------------------------------------------
-- 5. Finite limits: binary products
-- ---------------------------------------------------------------------------

-- | Projection @((x1, y1), (x2, y2)) |-> (x1, x2)@.
data PPFstRel (x :: Type) (y :: Type) (p :: TriPair (TriPair x y) (TriPair x y)) (q :: TriPair x x) where
    MkPPFstRel :: forall {x :: Type} {y :: Type} {x1 :: x} {y1 :: y} {x2 :: x} {y2 :: y}. PPFstRel x y (MkTriPair (MkTriPair x1 y1) (MkTriPair x2 y2)) (MkTriPair x1 x2)

-- | 'SetFun' for 'PPFstRel'.
ppFstSetFun ::
    forall (x :: Type) (y :: Type) (okX :: x -> Type) (okY :: y -> Type).
    SetFun (TriPair (TriPair x y) (TriPair x y)) (TriPair x x) (PairOk (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY)) (PairOk x x okX okX) (PPFstRel x y)
ppFstSetFun =
    MkSetFun
        (\(MkPairOk (MkPairOk ox1 _) (MkPairOk ox2 _)) -> MkSomeRelOut (MkPairOk ox1 ox2) MkPPFstRel)
        (\_ MkPPFstRel MkPPFstRel -> Refl)
        (\(MkPairOk (MkPairOk ox1 _) (MkPairOk ox2 _)) MkPPFstRel -> MkPairOk ox1 ox2)

-- | Projection @((x1, y1), (x2, y2)) |-> (y1, y2)@.
data PPSndRel (x :: Type) (y :: Type) (p :: TriPair (TriPair x y) (TriPair x y)) (q :: TriPair y y) where
    MkPPSndRel :: forall {x :: Type} {y :: Type} {x1 :: x} {y1 :: y} {x2 :: x} {y2 :: y}. PPSndRel x y (MkTriPair (MkTriPair x1 y1) (MkTriPair x2 y2)) (MkTriPair y1 y2)

-- | 'SetFun' for 'PPSndRel'.
ppSndSetFun ::
    forall (x :: Type) (y :: Type) (okX :: x -> Type) (okY :: y -> Type).
    SetFun (TriPair (TriPair x y) (TriPair x y)) (TriPair y y) (PairOk (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY)) (PairOk y y okY okY) (PPSndRel x y)
ppSndSetFun =
    MkSetFun
        (\(MkPairOk (MkPairOk _ oy1) (MkPairOk _ oy2)) -> MkSomeRelOut (MkPairOk oy1 oy2) MkPPSndRel)
        (\_ MkPPSndRel MkPPSndRel -> Refl)
        (\(MkPairOk (MkPairOk _ oy1) (MkPairOk _ oy2)) MkPPSndRel -> MkPairOk oy1 oy2)

-- | Projection @((x1, y1), (x2, y2), (x3, y3)) |-> (x1, x2, x3)@.
data TripPairFstRel (x :: Type) (y :: Type) (t :: TriTriple (TriPair x y) (TriPair x y) (TriPair x y)) (u :: TriTriple x x x) where
    MkTripPairFstRel ::
        forall {x :: Type} {y :: Type} {x1 :: x} {y1 :: y} {x2 :: x} {y2 :: y} {x3 :: x} {y3 :: y}.
        TripPairFstRel x y (MkTriTriple (MkTriPair x1 y1) (MkTriPair x2 y2) (MkTriPair x3 y3)) (MkTriTriple x1 x2 x3)

-- | 'SetFun' for 'TripPairFstRel'.
tripPairFstSetFun ::
    forall (x :: Type) (y :: Type) (okX :: x -> Type) (okY :: y -> Type).
    SetFun
        (TriTriple (TriPair x y) (TriPair x y) (TriPair x y))
        (TriTriple x x x)
        (TripleOk (TriPair x y) (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY) (PairOk x y okX okY))
        (TripleOk x x x okX okX okX)
        (TripPairFstRel x y)
tripPairFstSetFun =
    MkSetFun
        (\(MkTripleOk (MkPairOk ox1 _) (MkPairOk ox2 _) (MkPairOk ox3 _)) -> MkSomeRelOut (MkTripleOk ox1 ox2 ox3) MkTripPairFstRel)
        (\_ MkTripPairFstRel MkTripPairFstRel -> Refl)
        (\(MkTripleOk (MkPairOk ox1 _) (MkPairOk ox2 _) (MkPairOk ox3 _)) MkTripPairFstRel -> MkTripleOk ox1 ox2 ox3)

-- | Projection @((x1, y1), (x2, y2), (x3, y3)) |-> (y1, y2, y3)@.
data TripPairSndRel (x :: Type) (y :: Type) (t :: TriTriple (TriPair x y) (TriPair x y) (TriPair x y)) (u :: TriTriple y y y) where
    MkTripPairSndRel ::
        forall {x :: Type} {y :: Type} {x1 :: x} {y1 :: y} {x2 :: x} {y2 :: y} {x3 :: x} {y3 :: y}.
        TripPairSndRel x y (MkTriTriple (MkTriPair x1 y1) (MkTriPair x2 y2) (MkTriPair x3 y3)) (MkTriTriple y1 y2 y3)

-- | 'SetFun' for 'TripPairSndRel'.
tripPairSndSetFun ::
    forall (x :: Type) (y :: Type) (okX :: x -> Type) (okY :: y -> Type).
    SetFun
        (TriTriple (TriPair x y) (TriPair x y) (TriPair x y))
        (TriTriple y y y)
        (TripleOk (TriPair x y) (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY) (PairOk x y okX okY))
        (TripleOk y y y okY okY okY)
        (TripPairSndRel x y)
tripPairSndSetFun =
    MkSetFun
        (\(MkTripleOk (MkPairOk _ oy1) (MkPairOk _ oy2) (MkPairOk _ oy3)) -> MkSomeRelOut (MkTripleOk oy1 oy2 oy3) MkTripPairSndRel)
        (\_ MkTripPairSndRel MkTripPairSndRel -> Refl)
        (\(MkTripleOk (MkPairOk _ oy1) (MkPairOk _ oy2) (MkPairOk _ oy3)) MkTripPairSndRel -> MkTripleOk oy1 oy2 oy3)

-- | First-order specification of the product PER @eq_{X x Y}((x1, y1), (x2, y2)) = eqX(x1, x2) /\ eqY(y1, y2)@.
type TriProdEqSpec ::
    forall (prop :: Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type) ->
    forall (x :: Type) (y :: Type) ->
    (x -> Type) ->
    (y -> Type) ->
    TPred prop (TriPair x x) ->
    TPred prop (TriPair y y) ->
    TPred prop (TriPair (TriPair x y) (TriPair x y)) ->
    TPred prop (TriPair (TriPair x y) (TriPair x y)) ->
    TPred prop (TriPair (TriPair x y) (TriPair x y)) ->
    Type
data TriProdEqSpec prop meetR reidxR x y okX okY eqX eqY eX eY eqXY where
    MkTriProdEqSpec ::
        forall
            {prop :: Type}
            {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
            {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
            {x :: Type}
            {y :: Type}
            {okX :: x -> Type}
            {okY :: y -> Type}
            {eqX :: TPred prop (TriPair x x)}
            {eqY :: TPred prop (TriPair y y)}
            {eX :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
            {eY :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
            {eqXY :: TPred prop (TriPair (TriPair x y) (TriPair x y))}.
        reidxR (TriPair (TriPair x y) (TriPair x y)) (TriPair x x) (PairOk (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY)) (PairOk x x okX okX) (PPFstRel x y) eqX eX ->
        reidxR (TriPair (TriPair x y) (TriPair x y)) (TriPair y y) (PairOk (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY)) (PairOk y y okY okY) (PPSndRel x y) eqY eY ->
        meetR (TriPair (TriPair x y) (TriPair x y)) (PairOk (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY)) eX eY eqXY ->
        TriProdEqSpec prop meetR reidxR x y okX okY eqX eqY eX eY eqXY

-- | Strictly positive existential package of a product PER.
type SomeTriProdEq ::
    forall (prop :: Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type) ->
    forall (x :: Type) (y :: Type) ->
    (x -> Type) ->
    (y -> Type) ->
    TPred prop (TriPair x x) ->
    TPred prop (TriPair y y) ->
    Type
type SomeTriProdEq prop meetR reidxR x y okX okY eqX eqY =
    Some3
        (TPred prop (TriPair (TriPair x y) (TriPair x y)))
        (TPred prop (TriPair (TriPair x y) (TriPair x y)))
        (TPred prop (TriPair (TriPair x y) (TriPair x y)))
        (TriProdEqSpec prop meetR reidxR x y okX okY eqX eqY)

-- | Build a product PER specification in any 'Tripos'.
triProdObjTot ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    forall
        (x :: Type)
        (y :: Type)
        (okX :: x -> Type)
        (okY :: y -> Type)
        (eqX :: TPred prop (TriPair x x))
        (eqY :: TPred prop (TriPair y y)).
    SomeTriProdEq prop meetR reidxR x y okX okY eqX eqY
triProdObjTot tp @x @y @okX @okY @eqX @eqY =
    let hp = trFiber tp @(TriPair (TriPair x y) (TriPair x y)) @(PairOk (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY))
     in case (trReidxTot tp @(TriPair (TriPair x y) (TriPair x y)) @(TriPair x x) @(PairOk (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY)) @(PairOk x x okX okX) @(PPFstRel x y) @eqX (ppFstSetFun @x @y @okX @okY), trReidxTot tp @(TriPair (TriPair x y) (TriPair x y)) @(TriPair y y) @(PairOk (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY)) @(PairOk y y okY okY) @(PPSndRel x y) @eqY (ppSndSetFun @x @y @okX @okY)) of
            (MkSomeTriposPred @eX rX, MkSomeTriposPred @eY rY) ->
                case hpMeet hp (allOk @eX) (allOk @eY) of
                    MkSomeMeet _ mr _ -> MkSome3 (MkTriProdEqSpec rX rY mr)

-- | Square reindexing lemma: if @g1 . f1 = g2 . f2@ extensionally, then @f1* (g1* phi) <=> f2* (g2* phi)@.
triReidxSquare ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {a :: Type}
        {b :: Type}
        {c :: Type}
        {d :: Type}
        {okA :: a -> Type}
        {okB :: b -> Type}
        {okC :: c -> Type}
        {okD :: d -> Type}
        {f1 :: a -> b -> Type}
        {g1 :: b -> d -> Type}
        {f2 :: a -> c -> Type}
        {g2 :: c -> d -> Type}
        {phi :: TPred prop d}
        {p1 :: TPred prop b}
        {q1 :: TPred prop a}
        {p2 :: TPred prop c}
        {q2 :: TPred prop a}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    SetFun a b okA okB f1 ->
    SetFun b d okB okD g1 ->
    SetFun a c okA okC f2 ->
    SetFun c d okC okD g2 ->
    SetFunExtEq a d okA (TriCompRel a b d g1 f1) (TriCompRel a c d g2 f2) ->
    reidxR b d okB okD g1 phi p1 ->
    reidxR a b okA okB f1 p1 q1 ->
    reidxR c d okC okD g2 phi p2 ->
    reidxR a c okA okC f2 p2 q2 ->
    PreEquiv (ent a okA) q1 q2
triReidxSquare tp sf1 sg1 sf2 sg2 ext rG1 rF1 rG2 rF2 =
    let hpA = trFiber tp @a @okA
        c1 = compSetFun sg1 sf1
        c2 = compSetFun sg2 sf2
     in case (trReidxTot tp @a @d @okA @okD @(TriCompRel a b d g1 f1) @phi c1, trReidxTot tp @a @d @okA @okD @(TriCompRel a c d g2 f2) @phi c2) of
            (MkSomeTriposPred rC1, MkSomeTriposPred rC2) ->
                preEquivTrans
                    hpA
                    (preEquivSym (trReidxComp tp sg1 sf1 rG1 rF1 rC1))
                    (preEquivTrans hpA (triReidxExtEq tp c1 c2 ext rC1 rC2) (trReidxComp tp sg2 sf2 rG2 rF2 rC2))

-- | Binary product object @X x Y@ in @Set[P]@.
triProdObj ::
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
        {eX :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {eY :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {eqXY :: TPred prop (TriPair (TriPair x y) (TriPair x y))}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriObj prop ent meetR reidxR x okX eqX ->
    TriObj prop ent meetR reidxR y okY eqY ->
    TriProdEqSpec prop meetR reidxR x y okX okY eqX eqY eX eY eqXY ->
    TriObj prop ent meetR reidxR (TriPair x y) (PairOk x y okX okY) eqXY
triProdObj tp objX objY (MkTriProdEqSpec rX rY mrXY) =
    let hpPP = trFiber tp @(TriPair (TriPair x y) (TriPair x y)) @(PairOk (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY))
        hpPPP = trFiber tp @(TriTriple (TriPair x y) (TriPair x y) (TriPair x y)) @(TripleOk (TriPair x y) (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY) (PairOk x y okX okY))
        ppF = ppFstSetFun @x @y @okX @okY
        ppS = ppSndSetFun @x @y @okX @okY
        swPP = swapSetFun @(TriPair x y) @(TriPair x y) @(PairOk x y okX okY) @(PairOk x y okX okY)
        swX = swapSetFun @x @x @okX @okX
        swY = swapSetFun @y @y @okY @okY
        tF = tripPairFstSetFun @x @y @okX @okY
        tS = tripPairSndSetFun @x @y @okX @okY
        p12P = proj12SetFun @(TriPair x y) @(TriPair x y) @(TriPair x y) @(PairOk x y okX okY) @(PairOk x y okX okY) @(PairOk x y okX okY)
        p23P = proj23SetFun @(TriPair x y) @(TriPair x y) @(TriPair x y) @(PairOk x y okX okY) @(PairOk x y okX okY) @(PairOk x y okX okY)
        p13P = proj13SetFun @(TriPair x y) @(TriPair x y) @(TriPair x y) @(PairOk x y okX okY) @(PairOk x y okX okY) @(PairOk x y okX okY)
        p12X = proj12SetFun @x @x @x @okX @okX @okX
        p23X = proj23SetFun @x @x @x @okX @okX @okX
        p13X = proj13SetFun @x @x @x @okX @okX @okX
        p12Y = proj12SetFun @y @y @y @okY @okY @okY
        p23Y = proj23SetFun @y @y @y @okY @okY @okY
        p13Y = proj13SetFun @y @y @y @okY @okY @okY
     in MkTriObj
            { toSym = \rSw ->
                case (trReidxTot tp @(TriPair x x) @(TriPair x x) @(PairOk x x okX okX) @(PairOk x x okX okX) @(SwapRel x x) @eqX swX, trReidxTot tp @(TriPair y y) @(TriPair y y) @(PairOk y y okY okY) @(PairOk y y okY okY) @(SwapRel y y) @eqY swY, trReidxTot tp @(TriPair (TriPair x y) (TriPair x y)) @(TriPair (TriPair x y) (TriPair x y)) @(PairOk (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY)) @(PairOk (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY)) @(SwapRel (TriPair x y) (TriPair x y)) @eX swPP, trReidxTot tp @(TriPair (TriPair x y) (TriPair x y)) @(TriPair (TriPair x y) (TriPair x y)) @(PairOk (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY)) @(PairOk (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY)) @(SwapRel (TriPair x y) (TriPair x y)) @eY swPP) of
                    (MkSomeTriposPred @eqXSw rSwX, MkSomeTriposPred @eqYSw rSwY, MkSomeTriposPred @swEX rSwEX, MkSomeTriposPred @swEY rSwEY) ->
                        case (trReidxTot tp @(TriPair (TriPair x y) (TriPair x y)) @(TriPair x x) @(PairOk (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY)) @(PairOk x x okX okX) @(PPFstRel x y) @eqXSw ppF, trReidxTot tp @(TriPair (TriPair x y) (TriPair x y)) @(TriPair y y) @(PairOk (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY)) @(PairOk y y okY okY) @(PPSndRel x y) @eqYSw ppS, hpMeet hpPP (allOk @swEX) (allOk @swEY)) of
                            (MkSomeTriposPred rPPFSw, MkSomeTriposPred rPPSSw, MkSomeMeet _ mrSw _) ->
                                let extX :: SetFunExtEq (TriPair (TriPair x y) (TriPair x y)) (TriPair x x) (PairOk (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY)) (TriCompRel (TriPair (TriPair x y) (TriPair x y)) (TriPair x x) (TriPair x x) (SwapRel x x) (PPFstRel x y)) (TriCompRel (TriPair (TriPair x y) (TriPair x y)) (TriPair (TriPair x y) (TriPair x y)) (TriPair x x) (PPFstRel x y) (SwapRel (TriPair x y) (TriPair x y)))
                                    extX = MkSetFunExtEq (\_ (MkTriCompRel MkPPFstRel MkSwapRel) -> MkTriCompRel MkSwapRel MkPPFstRel) (\_ (MkTriCompRel MkSwapRel MkPPFstRel) -> MkTriCompRel MkPPFstRel MkSwapRel)
                                    extY :: SetFunExtEq (TriPair (TriPair x y) (TriPair x y)) (TriPair y y) (PairOk (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY)) (TriCompRel (TriPair (TriPair x y) (TriPair x y)) (TriPair y y) (TriPair y y) (SwapRel y y) (PPSndRel x y)) (TriCompRel (TriPair (TriPair x y) (TriPair x y)) (TriPair (TriPair x y) (TriPair x y)) (TriPair y y) (PPSndRel x y) (SwapRel (TriPair x y) (TriPair x y)))
                                    extY = MkSetFunExtEq (\_ (MkTriCompRel MkPPSndRel MkSwapRel) -> MkTriCompRel MkSwapRel MkPPSndRel) (\_ (MkTriCompRel MkSwapRel MkPPSndRel) -> MkTriCompRel MkPPSndRel MkSwapRel)
                                    toSwEX = hpTrans hpPP (triMeetL tp mrXY) (hpTrans hpPP (trReidxMono tp ppF rX rPPFSw (toSym objX rSwX)) (preFwd (triReidxSquare tp ppF swX swPP ppF extX rSwX rPPFSw rX rSwEX)))
                                    toSwEY = hpTrans hpPP (triMeetR tp mrXY) (hpTrans hpPP (trReidxMono tp ppS rY rPPSSw (toSym objY rSwY)) (preFwd (triReidxSquare tp ppS swY swPP ppS extY rSwY rPPSSw rY rSwEY)))
                                 in hpTrans hpPP (triMeetIntro tp mrSw toSwEX toSwEY) (preBwd (triReidxMeetEq tp swPP mrXY rSwEX rSwEY rSw mrSw))
            , toTrans = \r12 r23 r13 mr1223 ->
                case (trReidxTot tp @(TriTriple (TriPair x y) (TriPair x y) (TriPair x y)) @(TriPair (TriPair x y) (TriPair x y)) @(TripleOk (TriPair x y) (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY) (PairOk x y okX okY)) @(PairOk (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY)) @(Proj12Rel (TriPair x y) (TriPair x y) (TriPair x y)) @eX p12P, trReidxTot tp @(TriTriple (TriPair x y) (TriPair x y) (TriPair x y)) @(TriPair (TriPair x y) (TriPair x y)) @(TripleOk (TriPair x y) (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY) (PairOk x y okX okY)) @(PairOk (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY)) @(Proj12Rel (TriPair x y) (TriPair x y) (TriPair x y)) @eY p12P, trReidxTot tp @(TriTriple (TriPair x y) (TriPair x y) (TriPair x y)) @(TriPair (TriPair x y) (TriPair x y)) @(TripleOk (TriPair x y) (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY) (PairOk x y okX okY)) @(PairOk (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY)) @(Proj23Rel (TriPair x y) (TriPair x y) (TriPair x y)) @eX p23P, trReidxTot tp @(TriTriple (TriPair x y) (TriPair x y) (TriPair x y)) @(TriPair (TriPair x y) (TriPair x y)) @(TripleOk (TriPair x y) (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY) (PairOk x y okX okY)) @(PairOk (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY)) @(Proj23Rel (TriPair x y) (TriPair x y) (TriPair x y)) @eY p23P, trReidxTot tp @(TriTriple (TriPair x y) (TriPair x y) (TriPair x y)) @(TriPair (TriPair x y) (TriPair x y)) @(TripleOk (TriPair x y) (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY) (PairOk x y okX okY)) @(PairOk (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY)) @(Proj13Rel (TriPair x y) (TriPair x y) (TriPair x y)) @eX p13P, trReidxTot tp @(TriTriple (TriPair x y) (TriPair x y) (TriPair x y)) @(TriPair (TriPair x y) (TriPair x y)) @(TripleOk (TriPair x y) (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY) (PairOk x y okX okY)) @(PairOk (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY)) @(Proj13Rel (TriPair x y) (TriPair x y) (TriPair x y)) @eY p13P) of
                    (MkSomeTriposPred @a12X rA12X, MkSomeTriposPred @a12Y rA12Y, MkSomeTriposPred @a23X rA23X, MkSomeTriposPred @a23Y rA23Y, MkSomeTriposPred @a13X rA13X, MkSomeTriposPred @a13Y rA13Y) ->
                        case (hpMeet hpPPP (allOk @a12X) (allOk @a12Y), hpMeet hpPPP (allOk @a23X) (allOk @a23Y), hpMeet hpPPP (allOk @a13X) (allOk @a13Y)) of
                            (MkSomeMeet _ mrA12 _, MkSomeMeet _ mrA23 _, MkSomeMeet _ mrA13 _) ->
                                let transSideX =
                                        case (trReidxTot tp @(TriTriple x x x) @(TriPair x x) @(TripleOk x x x okX okX okX) @(PairOk x x okX okX) @(Proj12Rel x x x) @eqX p12X, trReidxTot tp @(TriTriple x x x) @(TriPair x x) @(TripleOk x x x okX okX okX) @(PairOk x x okX okX) @(Proj23Rel x x x) @eqX p23X, trReidxTot tp @(TriTriple x x x) @(TriPair x x) @(TripleOk x x x okX okX okX) @(PairOk x x okX okX) @(Proj13Rel x x x) @eqX p13X) of
                                            (MkSomeTriposPred @x12 rX12, MkSomeTriposPred @x23 rX23, MkSomeTriposPred @x13 rX13) ->
                                                case hpMeet (trFiber tp @(TriTriple x x x) @(TripleOk x x x okX okX okX)) (allOk @x12) (allOk @x23) of
                                                    MkSomeMeet @xm _ mrXM _ ->
                                                        case (trReidxTot tp @(TriTriple (TriPair x y) (TriPair x y) (TriPair x y)) @(TriTriple x x x) @(TripleOk (TriPair x y) (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY) (PairOk x y okX okY)) @(TripleOk x x x okX okX okX) @(TripPairFstRel x y) @x12 tF, trReidxTot tp @(TriTriple (TriPair x y) (TriPair x y) (TriPair x y)) @(TriTriple x x x) @(TripleOk (TriPair x y) (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY) (PairOk x y okX okY)) @(TripleOk x x x okX okX okX) @(TripPairFstRel x y) @x23 tF, trReidxTot tp @(TriTriple (TriPair x y) (TriPair x y) (TriPair x y)) @(TriTriple x x x) @(TripleOk (TriPair x y) (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY) (PairOk x y okX okY)) @(TripleOk x x x okX okX okX) @(TripPairFstRel x y) @x13 tF, trReidxTot tp @(TriTriple (TriPair x y) (TriPair x y) (TriPair x y)) @(TriTriple x x x) @(TripleOk (TriPair x y) (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY) (PairOk x y okX okY)) @(TripleOk x x x okX okX okX) @(TripPairFstRel x y) @xm tF) of
                                                            (MkSomeTriposPred @tx12 rTX12, MkSomeTriposPred @tx23 rTX23, MkSomeTriposPred rTX13, MkSomeTriposPred rTXM) ->
                                                                case hpMeet hpPPP (allOk @tx12) (allOk @tx23) of
                                                                    MkSomeMeet _ mrTX _ ->
                                                                        let get12 = hpTrans hpPPP (triMeetL tp mr1223) (hpTrans hpPPP (preFwd (triReidxMeetEq tp p12P mrXY rA12X rA12Y r12 mrA12)) (hpTrans hpPPP (triMeetL tp mrA12) (preFwd (triReidxSquare tp p12P ppF tF p12X (MkSetFunExtEq (\(MkTripleOk (MkPairOk _ _) (MkPairOk _ _) (MkPairOk _ _)) (MkTriCompRel MkProj12Rel MkPPFstRel) -> MkTriCompRel MkTripPairFstRel MkProj12Rel) (\_ (MkTriCompRel MkTripPairFstRel MkProj12Rel) -> MkTriCompRel MkProj12Rel MkPPFstRel)) rX rA12X rX12 rTX12))))
                                                                            get23 = hpTrans hpPPP (triMeetR tp mr1223) (hpTrans hpPPP (preFwd (triReidxMeetEq tp p23P mrXY rA23X rA23Y r23 mrA23)) (hpTrans hpPPP (triMeetL tp mrA23) (preFwd (triReidxSquare tp p23P ppF tF p23X (MkSetFunExtEq (\(MkTripleOk (MkPairOk _ _) (MkPairOk _ _) (MkPairOk _ _)) (MkTriCompRel MkProj23Rel MkPPFstRel) -> MkTriCompRel MkTripPairFstRel MkProj23Rel) (\_ (MkTriCompRel MkTripPairFstRel MkProj23Rel) -> MkTriCompRel MkProj23Rel MkPPFstRel)) rX rA23X rX23 rTX23))))
                                                                         in hpTrans hpPPP (hpTrans hpPPP (triMeetIntro tp mrTX get12 get23) (preBwd (triReidxMeetEq tp tF mrXM rTX12 rTX23 rTXM mrTX))) (hpTrans hpPPP (trReidxMono tp tF rTXM rTX13 (toTrans objX rX12 rX23 rX13 mrXM)) (preBwd (triReidxSquare tp p13P ppF tF p13X (MkSetFunExtEq (\(MkTripleOk (MkPairOk _ _) (MkPairOk _ _) (MkPairOk _ _)) (MkTriCompRel MkProj13Rel MkPPFstRel) -> MkTriCompRel MkTripPairFstRel MkProj13Rel) (\_ (MkTriCompRel MkTripPairFstRel MkProj13Rel) -> MkTriCompRel MkProj13Rel MkPPFstRel)) rX rA13X rX13 rTX13)))
                                    transSideY =
                                        case (trReidxTot tp @(TriTriple y y y) @(TriPair y y) @(TripleOk y y y okY okY okY) @(PairOk y y okY okY) @(Proj12Rel y y y) @eqY p12Y, trReidxTot tp @(TriTriple y y y) @(TriPair y y) @(TripleOk y y y okY okY okY) @(PairOk y y okY okY) @(Proj23Rel y y y) @eqY p23Y, trReidxTot tp @(TriTriple y y y) @(TriPair y y) @(TripleOk y y y okY okY okY) @(PairOk y y okY okY) @(Proj13Rel y y y) @eqY p13Y) of
                                            (MkSomeTriposPred @y12 rY12, MkSomeTriposPred @y23 rY23, MkSomeTriposPred @y13 rY13) ->
                                                case hpMeet (trFiber tp @(TriTriple y y y) @(TripleOk y y y okY okY okY)) (allOk @y12) (allOk @y23) of
                                                    MkSomeMeet @ym _ mrYM _ ->
                                                        case (trReidxTot tp @(TriTriple (TriPair x y) (TriPair x y) (TriPair x y)) @(TriTriple y y y) @(TripleOk (TriPair x y) (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY) (PairOk x y okX okY)) @(TripleOk y y y okY okY okY) @(TripPairSndRel x y) @y12 tS, trReidxTot tp @(TriTriple (TriPair x y) (TriPair x y) (TriPair x y)) @(TriTriple y y y) @(TripleOk (TriPair x y) (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY) (PairOk x y okX okY)) @(TripleOk y y y okY okY okY) @(TripPairSndRel x y) @y23 tS, trReidxTot tp @(TriTriple (TriPair x y) (TriPair x y) (TriPair x y)) @(TriTriple y y y) @(TripleOk (TriPair x y) (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY) (PairOk x y okX okY)) @(TripleOk y y y okY okY okY) @(TripPairSndRel x y) @y13 tS, trReidxTot tp @(TriTriple (TriPair x y) (TriPair x y) (TriPair x y)) @(TriTriple y y y) @(TripleOk (TriPair x y) (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY) (PairOk x y okX okY)) @(TripleOk y y y okY okY okY) @(TripPairSndRel x y) @ym tS) of
                                                            (MkSomeTriposPred @ty12 rTY12, MkSomeTriposPred @ty23 rTY23, MkSomeTriposPred rTY13, MkSomeTriposPred rTYM) ->
                                                                case hpMeet hpPPP (allOk @ty12) (allOk @ty23) of
                                                                    MkSomeMeet _ mrTY _ ->
                                                                        let get12 = hpTrans hpPPP (triMeetL tp mr1223) (hpTrans hpPPP (preFwd (triReidxMeetEq tp p12P mrXY rA12X rA12Y r12 mrA12)) (hpTrans hpPPP (triMeetR tp mrA12) (preFwd (triReidxSquare tp p12P ppS tS p12Y (MkSetFunExtEq (\(MkTripleOk (MkPairOk _ _) (MkPairOk _ _) (MkPairOk _ _)) (MkTriCompRel MkProj12Rel MkPPSndRel) -> MkTriCompRel MkTripPairSndRel MkProj12Rel) (\_ (MkTriCompRel MkTripPairSndRel MkProj12Rel) -> MkTriCompRel MkProj12Rel MkPPSndRel)) rY rA12Y rY12 rTY12))))
                                                                            get23 = hpTrans hpPPP (triMeetR tp mr1223) (hpTrans hpPPP (preFwd (triReidxMeetEq tp p23P mrXY rA23X rA23Y r23 mrA23)) (hpTrans hpPPP (triMeetR tp mrA23) (preFwd (triReidxSquare tp p23P ppS tS p23Y (MkSetFunExtEq (\(MkTripleOk (MkPairOk _ _) (MkPairOk _ _) (MkPairOk _ _)) (MkTriCompRel MkProj23Rel MkPPSndRel) -> MkTriCompRel MkTripPairSndRel MkProj23Rel) (\_ (MkTriCompRel MkTripPairSndRel MkProj23Rel) -> MkTriCompRel MkProj23Rel MkPPSndRel)) rY rA23Y rY23 rTY23))))
                                                                         in hpTrans hpPPP (hpTrans hpPPP (triMeetIntro tp mrTY get12 get23) (preBwd (triReidxMeetEq tp tS mrYM rTY12 rTY23 rTYM mrTY))) (hpTrans hpPPP (trReidxMono tp tS rTYM rTY13 (toTrans objY rY12 rY23 rY13 mrYM)) (preBwd (triReidxSquare tp p13P ppS tS p13Y (MkSetFunExtEq (\(MkTripleOk (MkPairOk _ _) (MkPairOk _ _) (MkPairOk _ _)) (MkTriCompRel MkProj13Rel MkPPSndRel) -> MkTriCompRel MkTripPairSndRel MkProj13Rel) (\_ (MkTriCompRel MkTripPairSndRel MkProj13Rel) -> MkTriCompRel MkProj13Rel MkPPSndRel)) rY rA13Y rY13 rTY13)))
                                 in hpTrans hpPPP (triMeetIntro tp mrA13 transSideX transSideY) (preBwd (triReidxMeetEq tp p13P mrXY rA13X rA13Y r13 mrA13))
            }

-- | Projection @((x1, y1), x2) |-> (x1, x2)@ for the first product projection.
data PFstXRel (x :: Type) (y :: Type) (p :: TriPair (TriPair x y) x) (q :: TriPair x x) where
    MkPFstXRel :: forall {x :: Type} {y :: Type} {x1 :: x} {y1 :: y} {x2 :: x}. PFstXRel x y (MkTriPair (MkTriPair x1 y1) x2) (MkTriPair x1 x2)

-- | 'SetFun' for 'PFstXRel'.
pFstXSetFun ::
    forall (x :: Type) (y :: Type) (okX :: x -> Type) (okY :: y -> Type).
    SetFun (TriPair (TriPair x y) x) (TriPair x x) (PairOk (TriPair x y) x (PairOk x y okX okY) okX) (PairOk x x okX okX) (PFstXRel x y)
pFstXSetFun =
    MkSetFun
        (\(MkPairOk (MkPairOk ox1 _) ox2) -> MkSomeRelOut (MkPairOk ox1 ox2) MkPFstXRel)
        (\_ MkPFstXRel MkPFstXRel -> Refl)
        (\(MkPairOk (MkPairOk ox1 _) ox2) MkPFstXRel -> MkPairOk ox1 ox2)

-- | Projection @((x1, y1), x2) |-> (y1, y1)@ for the first product projection.
data PFstYRel (x :: Type) (y :: Type) (p :: TriPair (TriPair x y) x) (q :: TriPair y y) where
    MkPFstYRel :: forall {x :: Type} {y :: Type} {x1 :: x} {y1 :: y} {x2 :: x}. PFstYRel x y (MkTriPair (MkTriPair x1 y1) x2) (MkTriPair y1 y1)

-- | 'SetFun' for 'PFstYRel'.
pFstYSetFun ::
    forall (x :: Type) (y :: Type) (okX :: x -> Type) (okY :: y -> Type).
    SetFun (TriPair (TriPair x y) x) (TriPair y y) (PairOk (TriPair x y) x (PairOk x y okX okY) okX) (PairOk y y okY okY) (PFstYRel x y)
pFstYSetFun =
    MkSetFun
        (\(MkPairOk (MkPairOk _ oy1) _) -> MkSomeRelOut (MkPairOk oy1 oy1) MkPFstYRel)
        (\_ MkPFstYRel MkPFstYRel -> Refl)
        (\(MkPairOk (MkPairOk _ oy1) _) MkPFstYRel -> MkPairOk oy1 oy1)

-- | Auxiliary maps for 'triFstMor'.
data PFstSecRel (x :: Type) (y :: Type) (p :: TriPair x y) (q :: TriPair (TriPair x y) x) where
    MkPFstSecRel :: forall {x :: Type} {y :: Type} {x1 :: x} {y1 :: y}. PFstSecRel x y (MkTriPair x1 y1) (MkTriPair (MkTriPair x1 y1) x1)

data PFstL3XRel (x :: Type) (y :: Type) (t :: TriTriple (TriPair x y) (TriPair x y) x) (u :: TriTriple x x x) where
    MkPFstL3XRel :: forall {x :: Type} {y :: Type} {x1 :: x} {y1 :: y} {x2 :: x} {y2 :: y} {x3 :: x}. PFstL3XRel x y (MkTriTriple (MkTriPair x1 y1) (MkTriPair x2 y2) x3) (MkTriTriple x1 x2 x3)

data PFstR3XRel (x :: Type) (y :: Type) (t :: TriTriple (TriPair x y) x x) (u :: TriTriple x x x) where
    MkPFstR3XRel :: forall {x :: Type} {y :: Type} {x1 :: x} {y1 :: y} {x2 :: x} {x3 :: x}. PFstR3XRel x y (MkTriTriple (MkTriPair x1 y1) x2 x3) (MkTriTriple x1 x2 x3)

-- | First-order specification of the first product projection @fst : X x Y -> X@.
type TriFstSpec ::
    forall (prop :: Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type) ->
    forall (x :: Type) (y :: Type) ->
    (x -> Type) ->
    (y -> Type) ->
    TPred prop (TriPair x x) ->
    TPred prop (TriPair y y) ->
    TPred prop (TriPair (TriPair x y) x) ->
    TPred prop (TriPair (TriPair x y) x) ->
    TPred prop (TriPair (TriPair x y) x) ->
    Type
data TriFstSpec prop meetR reidxR x y okX okY eqX eqY fx fy relFst where
    MkTriFstSpec ::
        forall
            {prop :: Type}
            {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
            {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
            {x :: Type}
            {y :: Type}
            {okX :: x -> Type}
            {okY :: y -> Type}
            {eqX :: TPred prop (TriPair x x)}
            {eqY :: TPred prop (TriPair y y)}
            {fx :: TPred prop (TriPair (TriPair x y) x)}
            {fy :: TPred prop (TriPair (TriPair x y) x)}
            {relFst :: TPred prop (TriPair (TriPair x y) x)}.
        reidxR (TriPair (TriPair x y) x) (TriPair x x) (PairOk (TriPair x y) x (PairOk x y okX okY) okX) (PairOk x x okX okX) (PFstXRel x y) eqX fx ->
        reidxR (TriPair (TriPair x y) x) (TriPair y y) (PairOk (TriPair x y) x (PairOk x y okX okY) okX) (PairOk y y okY okY) (PFstYRel x y) eqY fy ->
        meetR (TriPair (TriPair x y) x) (PairOk (TriPair x y) x (PairOk x y okX okY) okX) fx fy relFst ->
        TriFstSpec prop meetR reidxR x y okX okY eqX eqY fx fy relFst

-- | Strictly positive existential package for @fst : X x Y -> X@.
type SomeTriFst ::
    forall (prop :: Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type) ->
    forall (x :: Type) (y :: Type) ->
    (x -> Type) ->
    (y -> Type) ->
    TPred prop (TriPair x x) ->
    TPred prop (TriPair y y) ->
    Type
type SomeTriFst prop meetR reidxR x y okX okY eqX eqY =
    Some3
        (TPred prop (TriPair (TriPair x y) x))
        (TPred prop (TriPair (TriPair x y) x))
        (TPred prop (TriPair (TriPair x y) x))
        (TriFstSpec prop meetR reidxR x y okX okY eqX eqY)

-- | Build the first projection relation specification.
triFstTot ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    forall
        (x :: Type)
        (y :: Type)
        (okX :: x -> Type)
        (okY :: y -> Type)
        (eqX :: TPred prop (TriPair x x))
        (eqY :: TPred prop (TriPair y y)).
    SomeTriFst prop meetR reidxR x y okX okY eqX eqY
triFstTot tp @x @y @okX @okY @eqX @eqY =
    let hp = trFiber tp @(TriPair (TriPair x y) x) @(PairOk (TriPair x y) x (PairOk x y okX okY) okX)
     in case (trReidxTot tp @(TriPair (TriPair x y) x) @(TriPair x x) @(PairOk (TriPair x y) x (PairOk x y okX okY) okX) @(PairOk x x okX okX) @(PFstXRel x y) @eqX (pFstXSetFun @x @y @okX @okY), trReidxTot tp @(TriPair (TriPair x y) x) @(TriPair y y) @(PairOk (TriPair x y) x (PairOk x y okX okY) okX) @(PairOk y y okY okY) @(PFstYRel x y) @eqY (pFstYSetFun @x @y @okX @okY)) of
            (MkSomeTriposPred @fx rX, MkSomeTriposPred @fy rY) ->
                case hpMeet hp (allOk @fx) (allOk @fy) of
                    MkSomeMeet _ mr _ -> MkSome3 (MkTriFstSpec rX rY mr)

-- | First product projection morphism @fst : X x Y -> X@ in @Set[P]@.
triFstMor ::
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
        {eX :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {eY :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {eqXY :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {fx :: TPred prop (TriPair (TriPair x y) x)}
        {fy :: TPred prop (TriPair (TriPair x y) x)}
        {relFst :: TPred prop (TriPair (TriPair x y) x)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriObj prop ent meetR reidxR x okX eqX ->
    TriObj prop ent meetR reidxR y okY eqY ->
    TriProdEqSpec prop meetR reidxR x y okX okY eqX eqY eX eY eqXY ->
    TriFstSpec prop meetR reidxR x y okX okY eqX eqY fx fy relFst ->
    TriMor prop ent meetR reidxR exR (TriPair x y) (PairOk x y okX okY) eqXY x okX eqX relFst
triFstMor tp objX objY prodSp@(MkTriProdEqSpec rPX rPY mrXY) (MkTriFstSpec rFX rFY mrF) =
    let hpF = trFiber tp @(TriPair (TriPair x y) x) @(PairOk (TriPair x y) x (PairOk x y okX okY) okX)
        hpL = trFiber tp @(TriTriple (TriPair x y) (TriPair x y) x) @(TripleOk (TriPair x y) (TriPair x y) x (PairOk x y okX okY) (PairOk x y okX okY) okX)
        hpR = trFiber tp @(TriTriple (TriPair x y) x x) @(TripleOk (TriPair x y) x x (PairOk x y okX okY) okX okX)
        hpXY = trFiber tp @(TriPair x y) @(PairOk x y okX okY)
        pFX = pFstXSetFun @x @y @okX @okY
        pFY = pFstYSetFun @x @y @okX @okY
        ppF = ppFstSetFun @x @y @okX @okY
        ppS = ppSndSetFun @x @y @okX @okY
        dfXYX = diagFstSetFun @(TriPair x y) @x @(PairOk x y okX okY) @okX
        dsXYX = diagSndSetFun @(TriPair x y) @x @(PairOk x y okX okY) @okX
        dfXX = diagFstSetFun @x @x @okX @okX
        dsXX = diagSndSetFun @x @x @okX @okX
        dsYY = diagSndSetFun @y @y @okY @okY
        idMorX = idTriMor tp objX
        p12L = proj12SetFun @(TriPair x y) @(TriPair x y) @x @(PairOk x y okX okY) @(PairOk x y okX okY) @okX
        p13L = proj13SetFun @(TriPair x y) @(TriPair x y) @x @(PairOk x y okX okY) @(PairOk x y okX okY) @okX
        p23L = proj23SetFun @(TriPair x y) @(TriPair x y) @x @(PairOk x y okX okY) @(PairOk x y okX okY) @okX
        p12R = proj12SetFun @(TriPair x y) @x @x @(PairOk x y okX okY) @okX @okX
        p13R = proj13SetFun @(TriPair x y) @x @x @(PairOk x y okX okY) @okX @okX
        p23R = proj23SetFun @(TriPair x y) @x @x @(PairOk x y okX okY) @okX @okX
        p12X = proj12SetFun @x @x @x @okX @okX @okX
        p13X = proj13SetFun @x @x @x @okX @okX @okX
        p23X = proj23SetFun @x @x @x @okX @okX @okX
        l3x :: SetFun (TriTriple (TriPair x y) (TriPair x y) x) (TriTriple x x x) (TripleOk (TriPair x y) (TriPair x y) x (PairOk x y okX okY) (PairOk x y okX okY) okX) (TripleOk x x x okX okX okX) (PFstL3XRel x y)
        l3x = MkSetFun (\(MkTripleOk (MkPairOk ox1 _) (MkPairOk ox2 _) ox3) -> MkSomeRelOut (MkTripleOk ox1 ox2 ox3) MkPFstL3XRel) (\_ MkPFstL3XRel MkPFstL3XRel -> Refl) (\(MkTripleOk (MkPairOk ox1 _) (MkPairOk ox2 _) ox3) MkPFstL3XRel -> MkTripleOk ox1 ox2 ox3)
        r3x :: SetFun (TriTriple (TriPair x y) x x) (TriTriple x x x) (TripleOk (TriPair x y) x x (PairOk x y okX okY) okX okX) (TripleOk x x x okX okX okX) (PFstR3XRel x y)
        r3x = MkSetFun (\(MkTripleOk (MkPairOk ox1 _) ox2 ox3) -> MkSomeRelOut (MkTripleOk ox1 ox2 ox3) MkPFstR3XRel) (\_ MkPFstR3XRel MkPFstR3XRel -> Refl) (\(MkTripleOk (MkPairOk ox1 _) ox2 ox3) MkPFstR3XRel -> MkTripleOk ox1 ox2 ox3)
        secF :: SetFun (TriPair x y) (TriPair (TriPair x y) x) (PairOk x y okX okY) (PairOk (TriPair x y) x (PairOk x y okX okY) okX) (PFstSecRel x y)
        secF = MkSetFun (\(MkPairOk ox oy) -> MkSomeRelOut (MkPairOk (MkPairOk ox oy) ox) MkPFstSecRel) (\_ MkPFstSecRel MkPFstSecRel -> Refl) (\(MkPairOk ox oy) MkPFstSecRel -> MkPairOk (MkPairOk ox oy) ox)
        fstF = fstSetFun @(TriPair x y) @x @(PairOk x y okX okY) @okX
        diagXY = diagSetFun @(TriPair x y) @(PairOk x y okX okY)
        idXY = idSetFun @(TriPair x y) @(PairOk x y okX okY)
     in MkTriMor
            { tmDom = triProdObj tp objX objY prodSp
            , tmCod = objX
            , tmStrictL = \rDf ->
                case (trReidxTot tp @(TriPair x x) @(TriPair x x) @(PairOk x x okX okX) @(PairOk x x okX okX) @(DiagFstRel x x) @eqX dfXX, trReidxTot tp @(TriPair (TriPair x y) x) @(TriPair (TriPair x y) (TriPair x y)) @(PairOk (TriPair x y) x (PairOk x y okX okY) okX) @(PairOk (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY)) @(DiagFstRel (TriPair x y) x) @eX dfXYX, trReidxTot tp @(TriPair (TriPair x y) x) @(TriPair (TriPair x y) (TriPair x y)) @(PairOk (TriPair x y) x (PairOk x y okX okY) okX) @(PairOk (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY)) @(DiagFstRel (TriPair x y) x) @eY dfXYX) of
                    (MkSomeTriposPred @eqXX rDfXX, MkSomeTriposPred @dX rDX, MkSomeTriposPred @dY rDY) ->
                        case (trReidxTot tp @(TriPair (TriPair x y) x) @(TriPair x x) @(PairOk (TriPair x y) x (PairOk x y okX okY) okX) @(PairOk x x okX okX) @(PFstXRel x y) @eqXX pFX, hpMeet hpF (allOk @dX) (allOk @dY)) of
                            (MkSomeTriposPred rPFXDf, MkSomeMeet _ mrD _) ->
                                let toDX = hpTrans hpF (triMeetL tp mrF) (hpTrans hpF (trReidxMono tp pFX rFX rPFXDf (toStrictL tp objX rDfXX)) (preFwd (triReidxSquare tp pFX dfXX dfXYX ppF (MkSetFunExtEq (\_ (MkTriCompRel MkPFstXRel MkDiagFstRel) -> MkTriCompRel MkDiagFstRel MkPPFstRel) (\_ (MkTriCompRel MkDiagFstRel MkPPFstRel) -> MkTriCompRel MkPFstXRel MkDiagFstRel)) rDfXX rPFXDf rPX rDX)))
                                    toDY = hpTrans hpF (triMeetR tp mrF) (preFwd (triReidxCompExt tp dfXYX ppS pFY (MkSetFunExtEq (\(MkPairOk (MkPairOk _ _) _) MkPFstYRel -> MkTriCompRel MkDiagFstRel MkPPSndRel) (\_ (MkTriCompRel MkDiagFstRel MkPPSndRel) -> MkPFstYRel)) rPY rDY rFY))
                                 in hpTrans hpF (triMeetIntro tp mrD toDX toDY) (preBwd (triReidxMeetEq tp dfXYX mrXY rDX rDY rDf mrD))
            , tmStrictR = \rDs ->
                case trReidxTot tp @(TriPair x x) @(TriPair x x) @(PairOk x x okX okX) @(PairOk x x okX okX) @(DiagSndRel x x) @eqX dsXX of
                    MkSomeTriposPred @eqYY rDsXX ->
                        case trReidxTot tp @(TriPair (TriPair x y) x) @(TriPair x x) @(PairOk (TriPair x y) x (PairOk x y okX okY) okX) @(PairOk x x okX okX) @(PFstXRel x y) @eqYY pFX of
                            MkSomeTriposPred rPFXDs ->
                                hpTrans hpF (triMeetL tp mrF) (hpTrans hpF (trReidxMono tp pFX rFX rPFXDs (toStrictR tp objX rDsXX)) (preBwd (triReidxCompExt tp pFX dsXX dsXYX (MkSetFunExtEq (\(MkPairOk (MkPairOk _ _) _) MkDiagSndRel -> MkTriCompRel MkPFstXRel MkDiagSndRel) (\_ (MkTriCompRel MkPFstXRel MkDiagSndRel) -> MkDiagSndRel)) rDsXX rPFXDs rDs)))
            , tmExtL = \rEx12 rF13 rF23 mr1 ->
                case (trReidxTot tp @(TriTriple (TriPair x y) (TriPair x y) x) @(TriPair (TriPair x y) (TriPair x y)) @(TripleOk (TriPair x y) (TriPair x y) x (PairOk x y okX okY) (PairOk x y okX okY) okX) @(PairOk (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY)) @(Proj12Rel (TriPair x y) (TriPair x y) x) @eX p12L, trReidxTot tp @(TriTriple (TriPair x y) (TriPair x y) x) @(TriPair (TriPair x y) (TriPair x y)) @(TripleOk (TriPair x y) (TriPair x y) x (PairOk x y okX okY) (PairOk x y okX okY) okX) @(PairOk (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY)) @(Proj12Rel (TriPair x y) (TriPair x y) x) @eY p12L, trReidxTot tp @(TriTriple (TriPair x y) (TriPair x y) x) @(TriPair (TriPair x y) x) @(TripleOk (TriPair x y) (TriPair x y) x (PairOk x y okX okY) (PairOk x y okX okY) okX) @(PairOk (TriPair x y) x (PairOk x y okX okY) okX) @(Proj13Rel (TriPair x y) (TriPair x y) x) @fx p13L, trReidxTot tp @(TriTriple (TriPair x y) (TriPair x y) x) @(TriPair (TriPair x y) x) @(TripleOk (TriPair x y) (TriPair x y) x (PairOk x y okX okY) (PairOk x y okX okY) okX) @(PairOk (TriPair x y) x (PairOk x y okX okY) okX) @(Proj13Rel (TriPair x y) (TriPair x y) x) @fy p13L, trReidxTot tp @(TriTriple (TriPair x y) (TriPair x y) x) @(TriPair (TriPair x y) x) @(TripleOk (TriPair x y) (TriPair x y) x (PairOk x y okX okY) (PairOk x y okX okY) okX) @(PairOk (TriPair x y) x (PairOk x y okX okY) okX) @(Proj23Rel (TriPair x y) (TriPair x y) x) @fx p23L, trReidxTot tp @(TriTriple (TriPair x y) (TriPair x y) x) @(TriPair (TriPair x y) x) @(TripleOk (TriPair x y) (TriPair x y) x (PairOk x y okX okY) (PairOk x y okX okY) okX) @(PairOk (TriPair x y) x (PairOk x y okX okY) okX) @(Proj23Rel (TriPair x y) (TriPair x y) x) @fy p23L) of
                    (MkSomeTriposPred @a12X rA12X, MkSomeTriposPred @a12Y rA12Y, MkSomeTriposPred @a13X rA13X, MkSomeTriposPred @a13Y rA13Y, MkSomeTriposPred @a23X rA23X, MkSomeTriposPred @a23Y rA23Y) ->
                        case (hpMeet hpL (allOk @a12X) (allOk @a12Y), hpMeet hpL (allOk @a13X) (allOk @a13Y), hpMeet hpL (allOk @a23X) (allOk @a23Y)) of
                            (MkSomeMeet _ mrA12 _, MkSomeMeet _ mrA13 _, MkSomeMeet _ mrA23 _) ->
                                let sideX =
                                        case (trReidxTot tp @(TriTriple x x x) @(TriPair x x) @(TripleOk x x x okX okX okX) @(PairOk x x okX okX) @(Proj12Rel x x x) @eqX p12X, trReidxTot tp @(TriTriple x x x) @(TriPair x x) @(TripleOk x x x okX okX okX) @(PairOk x x okX okX) @(Proj13Rel x x x) @eqX p13X, trReidxTot tp @(TriTriple x x x) @(TriPair x x) @(TripleOk x x x okX okX okX) @(PairOk x x okX okX) @(Proj23Rel x x x) @eqX p23X) of
                                            (MkSomeTriposPred @x12 rX12, MkSomeTriposPred @x13 rX13, MkSomeTriposPred @x23 rX23) ->
                                                case hpMeet (trFiber tp @(TriTriple x x x) @(TripleOk x x x okX okX okX)) (allOk @x12) (allOk @x13) of
                                                    MkSomeMeet @xm _ mrXM _ ->
                                                        case (trReidxTot tp @(TriTriple (TriPair x y) (TriPair x y) x) @(TriTriple x x x) @(TripleOk (TriPair x y) (TriPair x y) x (PairOk x y okX okY) (PairOk x y okX okY) okX) @(TripleOk x x x okX okX okX) @(PFstL3XRel x y) @x12 l3x, trReidxTot tp @(TriTriple (TriPair x y) (TriPair x y) x) @(TriTriple x x x) @(TripleOk (TriPair x y) (TriPair x y) x (PairOk x y okX okY) (PairOk x y okX okY) okX) @(TripleOk x x x okX okX okX) @(PFstL3XRel x y) @x13 l3x, trReidxTot tp @(TriTriple (TriPair x y) (TriPair x y) x) @(TriTriple x x x) @(TripleOk (TriPair x y) (TriPair x y) x (PairOk x y okX okY) (PairOk x y okX okY) okX) @(TripleOk x x x okX okX okX) @(PFstL3XRel x y) @x23 l3x, trReidxTot tp @(TriTriple (TriPair x y) (TriPair x y) x) @(TriTriple x x x) @(TripleOk (TriPair x y) (TriPair x y) x (PairOk x y okX okY) (PairOk x y okX okY) okX) @(TripleOk x x x okX okX okX) @(PFstL3XRel x y) @xm l3x) of
                                                            (MkSomeTriposPred @lx12 rLX12, MkSomeTriposPred @lx13 rLX13, MkSomeTriposPred rLX23, MkSomeTriposPred rLXM) ->
                                                                case hpMeet hpL (allOk @lx12) (allOk @lx13) of
                                                                    MkSomeMeet _ mrLX _ ->
                                                                        let g1 = hpTrans hpL (triMeetL tp mr1) (hpTrans hpL (preFwd (triReidxMeetEq tp p12L mrXY rA12X rA12Y rEx12 mrA12)) (hpTrans hpL (triMeetL tp mrA12) (preFwd (triReidxSquare tp p12L ppF l3x p12X (MkSetFunExtEq (\(MkTripleOk (MkPairOk _ _) (MkPairOk _ _) _) (MkTriCompRel MkProj12Rel MkPPFstRel) -> MkTriCompRel MkPFstL3XRel MkProj12Rel) (\_ (MkTriCompRel MkPFstL3XRel MkProj12Rel) -> MkTriCompRel MkProj12Rel MkPPFstRel)) rPX rA12X rX12 rLX12))))
                                                                            g2 = hpTrans hpL (triMeetR tp mr1) (hpTrans hpL (preFwd (triReidxMeetEq tp p13L mrF rA13X rA13Y rF13 mrA13)) (hpTrans hpL (triMeetL tp mrA13) (preFwd (triReidxSquare tp p13L pFX l3x p13X (MkSetFunExtEq (\(MkTripleOk (MkPairOk _ _) (MkPairOk _ _) _) (MkTriCompRel MkProj13Rel MkPFstXRel) -> MkTriCompRel MkPFstL3XRel MkProj13Rel) (\_ (MkTriCompRel MkPFstL3XRel MkProj13Rel) -> MkTriCompRel MkProj13Rel MkPFstXRel)) rFX rA13X rX13 rLX13))))
                                                                         in hpTrans hpL (hpTrans hpL (triMeetIntro tp mrLX g1 g2) (preBwd (triReidxMeetEq tp l3x mrXM rLX12 rLX13 rLXM mrLX))) (hpTrans hpL (trReidxMono tp l3x rLXM rLX23 (tmExtL idMorX rX12 rX13 rX23 mrXM)) (preBwd (triReidxSquare tp p23L pFX l3x p23X (MkSetFunExtEq (\(MkTripleOk (MkPairOk _ _) (MkPairOk _ _) _) (MkTriCompRel MkProj23Rel MkPFstXRel) -> MkTriCompRel MkPFstL3XRel MkProj23Rel) (\_ (MkTriCompRel MkPFstL3XRel MkProj23Rel) -> MkTriCompRel MkProj23Rel MkPFstXRel)) rFX rA23X rX23 rLX23)))
                                    sideY =
                                        case trReidxTot tp @(TriPair y y) @(TriPair y y) @(PairOk y y okY okY) @(PairOk y y okY okY) @(DiagSndRel y y) @eqY dsYY of
                                            MkSomeTriposPred @eqY22 rDsYY ->
                                                case trReidxTot tp @(TriPair (TriPair x y) (TriPair x y)) @(TriPair y y) @(PairOk (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY)) @(PairOk y y okY okY) @(PPSndRel x y) @eqY22 ppS of
                                                    MkSomeTriposPred @eY22 rPPDsY ->
                                                        case trReidxTot tp @(TriTriple (TriPair x y) (TriPair x y) x) @(TriPair (TriPair x y) (TriPair x y)) @(TripleOk (TriPair x y) (TriPair x y) x (PairOk x y okX okY) (PairOk x y okX okY) okX) @(PairOk (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY)) @(Proj12Rel (TriPair x y) (TriPair x y) x) @eY22 p12L of
                                                            MkSomeTriposPred rP12EY22 ->
                                                                case trReidxTot tp @(TriPair (TriPair x y) (TriPair x y)) @(TriPair y y) @(PairOk (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY)) @(PairOk y y okY okY) @(TriCompRel (TriPair (TriPair x y) (TriPair x y)) (TriPair y y) (TriPair y y) (DiagSndRel y y) (PPSndRel x y)) @eqY (compSetFun dsYY ppS) of
                                                                    MkSomeTriposPred @cEY22 rCEY22 ->
                                                                        case trReidxTot tp @(TriTriple (TriPair x y) (TriPair x y) x) @(TriPair (TriPair x y) (TriPair x y)) @(TripleOk (TriPair x y) (TriPair x y) x (PairOk x y okX okY) (PairOk x y okX okY) okX) @(PairOk (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY)) @(Proj12Rel (TriPair x y) (TriPair x y) x) @cEY22 p12L of
                                                                            MkSomeTriposPred rP12C ->
                                                                                let step1 = hpTrans hpL (triMeetL tp mr1) (hpTrans hpL (preFwd (triReidxMeetEq tp p12L mrXY rA12X rA12Y rEx12 mrA12)) (hpTrans hpL (triMeetR tp mrA12) (trReidxMono tp p12L rA12Y rP12EY22 (trReidxMono tp ppS rPY rPPDsY (toStrictR tp objY rDsYY)))))
                                                                                    step2 = trReidxMono tp p12L rP12EY22 rP12C (preBwd (trReidxComp tp dsYY ppS rDsYY rPPDsY rCEY22))
                                                                                    step3 = preFwd (triReidxSquare tp p12L (compSetFun dsYY ppS) p23L pFY (MkSetFunExtEq (\(MkTripleOk (MkPairOk _ _) (MkPairOk _ _) _) (MkTriCompRel MkProj12Rel (MkTriCompRel MkPPSndRel MkDiagSndRel)) -> MkTriCompRel MkProj23Rel MkPFstYRel) (\(MkTripleOk (MkPairOk _ _) (MkPairOk _ _) _) (MkTriCompRel MkProj23Rel MkPFstYRel) -> MkTriCompRel MkProj12Rel (MkTriCompRel MkPPSndRel MkDiagSndRel))) rCEY22 rP12C rFY rA23Y)
                                                                                 in hpTrans hpL step1 (hpTrans hpL step2 step3)
                                 in hpTrans hpL (triMeetIntro tp mrA23 sideX sideY) (preBwd (triReidxMeetEq tp p23L mrF rA23X rA23Y rF23 mrA23))
            , tmExtR = \rF12 rE23 rF13 mr1 ->
                case (trReidxTot tp @(TriTriple (TriPair x y) x x) @(TriPair (TriPair x y) x) @(TripleOk (TriPair x y) x x (PairOk x y okX okY) okX okX) @(PairOk (TriPair x y) x (PairOk x y okX okY) okX) @(Proj12Rel (TriPair x y) x x) @fx p12R, trReidxTot tp @(TriTriple (TriPair x y) x x) @(TriPair (TriPair x y) x) @(TripleOk (TriPair x y) x x (PairOk x y okX okY) okX okX) @(PairOk (TriPair x y) x (PairOk x y okX okY) okX) @(Proj12Rel (TriPair x y) x x) @fy p12R, trReidxTot tp @(TriTriple (TriPair x y) x x) @(TriPair (TriPair x y) x) @(TripleOk (TriPair x y) x x (PairOk x y okX okY) okX okX) @(PairOk (TriPair x y) x (PairOk x y okX okY) okX) @(Proj13Rel (TriPair x y) x x) @fx p13R, trReidxTot tp @(TriTriple (TriPair x y) x x) @(TriPair (TriPair x y) x) @(TripleOk (TriPair x y) x x (PairOk x y okX okY) okX okX) @(PairOk (TriPair x y) x (PairOk x y okX okY) okX) @(Proj13Rel (TriPair x y) x x) @fy p13R) of
                    (MkSomeTriposPred @a12X rA12X, MkSomeTriposPred @a12Y rA12Y, MkSomeTriposPred @a13X rA13X, MkSomeTriposPred @a13Y rA13Y) ->
                        case (hpMeet hpR (allOk @a12X) (allOk @a12Y), hpMeet hpR (allOk @a13X) (allOk @a13Y)) of
                            (MkSomeMeet _ mrA12 _, MkSomeMeet _ mrA13 _) ->
                                let sideX =
                                        case (trReidxTot tp @(TriTriple x x x) @(TriPair x x) @(TripleOk x x x okX okX okX) @(PairOk x x okX okX) @(Proj12Rel x x x) @eqX p12X, trReidxTot tp @(TriTriple x x x) @(TriPair x x) @(TripleOk x x x okX okX okX) @(PairOk x x okX okX) @(Proj23Rel x x x) @eqX p23X, trReidxTot tp @(TriTriple x x x) @(TriPair x x) @(TripleOk x x x okX okX okX) @(PairOk x x okX okX) @(Proj13Rel x x x) @eqX p13X) of
                                            (MkSomeTriposPred @x12 rX12, MkSomeTriposPred @x23 rX23, MkSomeTriposPred @x13 rX13) ->
                                                case hpMeet (trFiber tp @(TriTriple x x x) @(TripleOk x x x okX okX okX)) (allOk @x12) (allOk @x23) of
                                                    MkSomeMeet @xm _ mrXM _ ->
                                                        case (trReidxTot tp @(TriTriple (TriPair x y) x x) @(TriTriple x x x) @(TripleOk (TriPair x y) x x (PairOk x y okX okY) okX okX) @(TripleOk x x x okX okX okX) @(PFstR3XRel x y) @x12 r3x, trReidxTot tp @(TriTriple (TriPair x y) x x) @(TriTriple x x x) @(TripleOk (TriPair x y) x x (PairOk x y okX okY) okX okX) @(TripleOk x x x okX okX okX) @(PFstR3XRel x y) @x23 r3x, trReidxTot tp @(TriTriple (TriPair x y) x x) @(TriTriple x x x) @(TripleOk (TriPair x y) x x (PairOk x y okX okY) okX okX) @(TripleOk x x x okX okX okX) @(PFstR3XRel x y) @x13 r3x, trReidxTot tp @(TriTriple (TriPair x y) x x) @(TriTriple x x x) @(TripleOk (TriPair x y) x x (PairOk x y okX okY) okX okX) @(TripleOk x x x okX okX okX) @(PFstR3XRel x y) @xm r3x) of
                                                            (MkSomeTriposPred @rx12 rRX12, MkSomeTriposPred @rx23 rRX23, MkSomeTriposPred rRX13, MkSomeTriposPred rRXM) ->
                                                                case hpMeet hpR (allOk @rx12) (allOk @rx23) of
                                                                    MkSomeMeet _ mrRX _ ->
                                                                        let g1 = hpTrans hpR (triMeetL tp mr1) (hpTrans hpR (preFwd (triReidxMeetEq tp p12R mrF rA12X rA12Y rF12 mrA12)) (hpTrans hpR (triMeetL tp mrA12) (preFwd (triReidxSquare tp p12R pFX r3x p12X (MkSetFunExtEq (\_ (MkTriCompRel MkProj12Rel MkPFstXRel) -> MkTriCompRel MkPFstR3XRel MkProj12Rel) (\_ (MkTriCompRel MkPFstR3XRel MkProj12Rel) -> MkTriCompRel MkProj12Rel MkPFstXRel)) rFX rA12X rX12 rRX12))))
                                                                            g2 = hpTrans hpR (triMeetR tp mr1) (preFwd (triReidxCompExt tp r3x p23X p23R (MkSetFunExtEq (\(MkTripleOk (MkPairOk _ _) _ _) MkProj23Rel -> MkTriCompRel MkPFstR3XRel MkProj23Rel) (\_ (MkTriCompRel MkPFstR3XRel MkProj23Rel) -> MkProj23Rel)) rX23 rRX23 rE23))
                                                                         in hpTrans hpR (hpTrans hpR (triMeetIntro tp mrRX g1 g2) (preBwd (triReidxMeetEq tp r3x mrXM rRX12 rRX23 rRXM mrRX))) (hpTrans hpR (trReidxMono tp r3x rRXM rRX13 (toTrans objX rX12 rX23 rX13 mrXM)) (preBwd (triReidxSquare tp p13R pFX r3x p13X (MkSetFunExtEq (\_ (MkTriCompRel MkProj13Rel MkPFstXRel) -> MkTriCompRel MkPFstR3XRel MkProj13Rel) (\_ (MkTriCompRel MkPFstR3XRel MkProj13Rel) -> MkTriCompRel MkProj13Rel MkPFstXRel)) rFX rA13X rX13 rRX13)))
                                    sideY = hpTrans hpR (triMeetL tp mr1) (hpTrans hpR (preFwd (triReidxMeetEq tp p12R mrF rA12X rA12Y rF12 mrA12)) (hpTrans hpR (triMeetR tp mrA12) (preFwd (triReidxSquare tp p12R pFY p13R pFY (MkSetFunExtEq (\_ (MkTriCompRel MkProj12Rel MkPFstYRel) -> MkTriCompRel MkProj13Rel MkPFstYRel) (\_ (MkTriCompRel MkProj13Rel MkPFstYRel) -> MkTriCompRel MkProj12Rel MkPFstYRel)) rFY rA12Y rFY rA13Y))))
                                 in hpTrans hpR (triMeetIntro tp mrA13 sideX sideY) (preBwd (triReidxMeetEq tp p13R mrF rA13X rA13Y rF13 mrA13))
            , tmSingleVal = \rF12 rF13 rE23 mr1 ->
                case (trReidxTot tp @(TriTriple (TriPair x y) x x) @(TriPair (TriPair x y) x) @(TripleOk (TriPair x y) x x (PairOk x y okX okY) okX okX) @(PairOk (TriPair x y) x (PairOk x y okX okY) okX) @(Proj12Rel (TriPair x y) x x) @fx p12R, trReidxTot tp @(TriTriple (TriPair x y) x x) @(TriPair (TriPair x y) x) @(TripleOk (TriPair x y) x x (PairOk x y okX okY) okX okX) @(PairOk (TriPair x y) x (PairOk x y okX okY) okX) @(Proj12Rel (TriPair x y) x x) @fy p12R, trReidxTot tp @(TriTriple (TriPair x y) x x) @(TriPair (TriPair x y) x) @(TripleOk (TriPair x y) x x (PairOk x y okX okY) okX okX) @(PairOk (TriPair x y) x (PairOk x y okX okY) okX) @(Proj13Rel (TriPair x y) x x) @fx p13R, trReidxTot tp @(TriTriple (TriPair x y) x x) @(TriPair (TriPair x y) x) @(TripleOk (TriPair x y) x x (PairOk x y okX okY) okX okX) @(PairOk (TriPair x y) x (PairOk x y okX okY) okX) @(Proj13Rel (TriPair x y) x x) @fy p13R) of
                    (MkSomeTriposPred @a12X rA12X, MkSomeTriposPred @a12Y rA12Y, MkSomeTriposPred @a13X rA13X, MkSomeTriposPred @a13Y rA13Y) ->
                        case (hpMeet hpR (allOk @a12X) (allOk @a12Y), hpMeet hpR (allOk @a13X) (allOk @a13Y), trReidxTot tp @(TriTriple x x x) @(TriPair x x) @(TripleOk x x x okX okX okX) @(PairOk x x okX okX) @(Proj12Rel x x x) @eqX p12X, trReidxTot tp @(TriTriple x x x) @(TriPair x x) @(TripleOk x x x okX okX okX) @(PairOk x x okX okX) @(Proj13Rel x x x) @eqX p13X, trReidxTot tp @(TriTriple x x x) @(TriPair x x) @(TripleOk x x x okX okX okX) @(PairOk x x okX okX) @(Proj23Rel x x x) @eqX p23X) of
                            (MkSomeMeet _ mrA12 _, MkSomeMeet _ mrA13 _, MkSomeTriposPred @x12 rX12, MkSomeTriposPred @x13 rX13, MkSomeTriposPred @x23 rX23) ->
                                case hpMeet (trFiber tp @(TriTriple x x x) @(TripleOk x x x okX okX okX)) (allOk @x12) (allOk @x13) of
                                    MkSomeMeet @xm _ mrXM _ ->
                                        case (trReidxTot tp @(TriTriple (TriPair x y) x x) @(TriTriple x x x) @(TripleOk (TriPair x y) x x (PairOk x y okX okY) okX okX) @(TripleOk x x x okX okX okX) @(PFstR3XRel x y) @x12 r3x, trReidxTot tp @(TriTriple (TriPair x y) x x) @(TriTriple x x x) @(TripleOk (TriPair x y) x x (PairOk x y okX okY) okX okX) @(TripleOk x x x okX okX okX) @(PFstR3XRel x y) @x13 r3x, trReidxTot tp @(TriTriple (TriPair x y) x x) @(TriTriple x x x) @(TripleOk (TriPair x y) x x (PairOk x y okX okY) okX okX) @(TripleOk x x x okX okX okX) @(PFstR3XRel x y) @x23 r3x, trReidxTot tp @(TriTriple (TriPair x y) x x) @(TriTriple x x x) @(TripleOk (TriPair x y) x x (PairOk x y okX okY) okX okX) @(TripleOk x x x okX okX okX) @(PFstR3XRel x y) @xm r3x) of
                                            (MkSomeTriposPred @rx12 rRX12, MkSomeTriposPred @rx13 rRX13, MkSomeTriposPred rRX23, MkSomeTriposPred rRXM) ->
                                                case hpMeet hpR (allOk @rx12) (allOk @rx13) of
                                                    MkSomeMeet _ mrRX _ ->
                                                        let g1 = hpTrans hpR (triMeetL tp mr1) (hpTrans hpR (preFwd (triReidxMeetEq tp p12R mrF rA12X rA12Y rF12 mrA12)) (hpTrans hpR (triMeetL tp mrA12) (preFwd (triReidxSquare tp p12R pFX r3x p12X (MkSetFunExtEq (\_ (MkTriCompRel MkProj12Rel MkPFstXRel) -> MkTriCompRel MkPFstR3XRel MkProj12Rel) (\_ (MkTriCompRel MkPFstR3XRel MkProj12Rel) -> MkTriCompRel MkProj12Rel MkPFstXRel)) rFX rA12X rX12 rRX12))))
                                                            g2 = hpTrans hpR (triMeetR tp mr1) (hpTrans hpR (preFwd (triReidxMeetEq tp p13R mrF rA13X rA13Y rF13 mrA13)) (hpTrans hpR (triMeetL tp mrA13) (preFwd (triReidxSquare tp p13R pFX r3x p13X (MkSetFunExtEq (\_ (MkTriCompRel MkProj13Rel MkPFstXRel) -> MkTriCompRel MkPFstR3XRel MkProj13Rel) (\_ (MkTriCompRel MkPFstR3XRel MkProj13Rel) -> MkTriCompRel MkProj13Rel MkPFstXRel)) rFX rA13X rX13 rRX13))))
                                                         in hpTrans hpR (hpTrans hpR (triMeetIntro tp mrRX g1 g2) (preBwd (triReidxMeetEq tp r3x mrXM rRX12 rRX13 rRXM mrRX))) (hpTrans hpR (trReidxMono tp r3x rRXM rRX23 (tmSingleVal idMorX rX12 rX13 rX23 mrXM)) (preBwd (triReidxCompExt tp r3x p23X p23R (MkSetFunExtEq (\(MkTripleOk (MkPairOk _ _) _ _) MkProj23Rel -> MkTriCompRel MkPFstR3XRel MkProj23Rel) (\_ (MkTriCompRel MkPFstR3XRel MkProj23Rel) -> MkProj23Rel)) rX23 rRX23 rE23)))
            , tmTotal = \ @_ @exF rDiag rExF ->
                case (trReidxTot tp @(TriPair x y) @(TriPair (TriPair x y) (TriPair x y)) @(PairOk x y okX okY) @(PairOk (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY)) @(DiagRel (TriPair x y)) @eX diagXY, trReidxTot tp @(TriPair x y) @(TriPair (TriPair x y) (TriPair x y)) @(PairOk x y okX okY) @(PairOk (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY)) @(DiagRel (TriPair x y)) @eY diagXY, trReidxTot tp @(TriPair x y) @(TriPair (TriPair x y) x) @(PairOk x y okX okY) @(PairOk (TriPair x y) x (PairOk x y okX okY) okX) @(PFstSecRel x y) @fx secF, trReidxTot tp @(TriPair x y) @(TriPair (TriPair x y) x) @(PairOk x y okX okY) @(PairOk (TriPair x y) x (PairOk x y okX okY) okX) @(PFstSecRel x y) @fy secF, trReidxTot tp @(TriPair x y) @(TriPair (TriPair x y) x) @(PairOk x y okX okY) @(PairOk (TriPair x y) x (PairOk x y okX okY) okX) @(PFstSecRel x y) @relFst secF) of
                    (MkSomeTriposPred @dx rDX, MkSomeTriposPred @dy rDY, MkSomeTriposPred @sx rSX, MkSomeTriposPred @sy rSY, MkSomeTriposPred rSF) ->
                        case (hpMeet hpXY (allOk @dx) (allOk @dy), hpMeet hpXY (allOk @sx) (allOk @sy), trReidxTot tp @(TriPair (TriPair x y) x) @(TriPair x y) @(PairOk (TriPair x y) x (PairOk x y okX okY) okX) @(PairOk x y okX okY) @(FstRel (TriPair x y) x) @exF fstF, trReidxTot tp @(TriPair x y) @(TriPair x y) @(PairOk x y okX okY) @(PairOk x y okX okY) @(IdRel (TriPair x y)) @exF idXY) of
                            (MkSomeMeet _ mrD _, MkSomeMeet _ mrS _, MkSomeTriposPred @fstEx rFstEx, MkSomeTriposPred rIdEx) ->
                                case trReidxTot tp @(TriPair x y) @(TriPair (TriPair x y) x) @(PairOk x y okX okY) @(PairOk (TriPair x y) x (PairOk x y okX okY) okX) @(PFstSecRel x y) @fstEx secF of
                                    MkSomeTriposPred rSecFstEx ->
                                        let splitD = preFwd (triReidxMeetEq tp diagXY mrXY rDX rDY rDiag mrD)
                                            toSX = hpTrans hpXY (triMeetL tp mrD) (preFwd (triReidxSquare tp diagXY ppF secF pFX (MkSetFunExtEq (\_ (MkTriCompRel MkDiagRel MkPPFstRel) -> MkTriCompRel MkPFstSecRel MkPFstXRel) (\_ (MkTriCompRel MkPFstSecRel MkPFstXRel) -> MkTriCompRel MkDiagRel MkPPFstRel)) rPX rDX rFX rSX))
                                            toSY = hpTrans hpXY (triMeetR tp mrD) (preFwd (triReidxSquare tp diagXY ppS secF pFY (MkSetFunExtEq (\_ (MkTriCompRel MkDiagRel MkPPSndRel) -> MkTriCompRel MkPFstSecRel MkPFstYRel) (\_ (MkTriCompRel MkPFstSecRel MkPFstYRel) -> MkTriCompRel MkDiagRel MkPPSndRel)) rPY rDY rFY rSY))
                                            toSecF = hpTrans hpXY splitD (hpTrans hpXY (triMeetIntro tp mrS toSX toSY) (preBwd (triReidxMeetEq tp secF mrF rSX rSY rSF mrS)))
                                            toEx = hpTrans hpXY (trReidxMono tp secF rSF rSecFstEx (trExistsAdjFwd tp fstF rExF rFstEx (hpRefl hpXY MkAllOk))) (hpTrans hpXY (preBwd (triReidxCompExt tp secF fstF idXY (MkSetFunExtEq (\(MkPairOk _ _) MkIdRel -> MkTriCompRel MkPFstSecRel MkFstRel) (\_ (MkTriCompRel MkPFstSecRel MkFstRel) -> MkIdRel)) rFstEx rSecFstEx rIdEx)) (preFwd (trReidxId tp rIdEx)))
                                         in hpTrans hpXY toSecF toEx
            }

-- | Projection @((x1, y1), y2) |-> (x1, x1)@ for the second product projection.
data PSndXRel (x :: Type) (y :: Type) (p :: TriPair (TriPair x y) y) (q :: TriPair x x) where
    MkPSndXRel :: forall {x :: Type} {y :: Type} {x1 :: x} {y1 :: y} {y2 :: y}. PSndXRel x y (MkTriPair (MkTriPair x1 y1) y2) (MkTriPair x1 x1)

-- | 'SetFun' for 'PSndXRel'.
pSndXSetFun ::
    forall (x :: Type) (y :: Type) (okX :: x -> Type) (okY :: y -> Type).
    SetFun (TriPair (TriPair x y) y) (TriPair x x) (PairOk (TriPair x y) y (PairOk x y okX okY) okY) (PairOk x x okX okX) (PSndXRel x y)
pSndXSetFun =
    MkSetFun
        (\(MkPairOk (MkPairOk ox1 _) _) -> MkSomeRelOut (MkPairOk ox1 ox1) MkPSndXRel)
        (\_ MkPSndXRel MkPSndXRel -> Refl)
        (\(MkPairOk (MkPairOk ox1 _) _) MkPSndXRel -> MkPairOk ox1 ox1)

-- | Projection @((x1, y1), y2) |-> (y1, y2)@ for the second product projection.
data PSndYRel (x :: Type) (y :: Type) (p :: TriPair (TriPair x y) y) (q :: TriPair y y) where
    MkPSndYRel :: forall {x :: Type} {y :: Type} {x1 :: x} {y1 :: y} {y2 :: y}. PSndYRel x y (MkTriPair (MkTriPair x1 y1) y2) (MkTriPair y1 y2)

-- | 'SetFun' for 'PSndYRel'.
pSndYSetFun ::
    forall (x :: Type) (y :: Type) (okX :: x -> Type) (okY :: y -> Type).
    SetFun (TriPair (TriPair x y) y) (TriPair y y) (PairOk (TriPair x y) y (PairOk x y okX okY) okY) (PairOk y y okY okY) (PSndYRel x y)
pSndYSetFun =
    MkSetFun
        (\(MkPairOk (MkPairOk _ oy1) oy2) -> MkSomeRelOut (MkPairOk oy1 oy2) MkPSndYRel)
        (\_ MkPSndYRel MkPSndYRel -> Refl)
        (\(MkPairOk (MkPairOk _ oy1) oy2) MkPSndYRel -> MkPairOk oy1 oy2)

-- | Auxiliary maps for 'triSndMor'.
data PSndSecRel (x :: Type) (y :: Type) (p :: TriPair x y) (q :: TriPair (TriPair x y) y) where
    MkPSndSecRel :: forall {x :: Type} {y :: Type} {x1 :: x} {y1 :: y}. PSndSecRel x y (MkTriPair x1 y1) (MkTriPair (MkTriPair x1 y1) y1)

data PSndL3YRel (x :: Type) (y :: Type) (t :: TriTriple (TriPair x y) (TriPair x y) y) (u :: TriTriple y y y) where
    MkPSndL3YRel :: forall {x :: Type} {y :: Type} {x1 :: x} {y1 :: y} {x2 :: x} {y2 :: y} {y3 :: y}. PSndL3YRel x y (MkTriTriple (MkTriPair x1 y1) (MkTriPair x2 y2) y3) (MkTriTriple y1 y2 y3)

data PSndR3YRel (x :: Type) (y :: Type) (t :: TriTriple (TriPair x y) y y) (u :: TriTriple y y y) where
    MkPSndR3YRel :: forall {x :: Type} {y :: Type} {x1 :: x} {y1 :: y} {y2 :: y} {y3 :: y}. PSndR3YRel x y (MkTriTriple (MkTriPair x1 y1) y2 y3) (MkTriTriple y1 y2 y3)

-- | First-order specification of the second product projection @snd : X x Y -> Y@.
type TriSndSpec ::
    forall (prop :: Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type) ->
    forall (x :: Type) (y :: Type) ->
    (x -> Type) ->
    (y -> Type) ->
    TPred prop (TriPair x x) ->
    TPred prop (TriPair y y) ->
    TPred prop (TriPair (TriPair x y) y) ->
    TPred prop (TriPair (TriPair x y) y) ->
    TPred prop (TriPair (TriPair x y) y) ->
    Type
data TriSndSpec prop meetR reidxR x y okX okY eqX eqY sx sy relSnd where
    MkTriSndSpec ::
        forall
            {prop :: Type}
            {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
            {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
            {x :: Type}
            {y :: Type}
            {okX :: x -> Type}
            {okY :: y -> Type}
            {eqX :: TPred prop (TriPair x x)}
            {eqY :: TPred prop (TriPair y y)}
            {sx :: TPred prop (TriPair (TriPair x y) y)}
            {sy :: TPred prop (TriPair (TriPair x y) y)}
            {relSnd :: TPred prop (TriPair (TriPair x y) y)}.
        reidxR (TriPair (TriPair x y) y) (TriPair x x) (PairOk (TriPair x y) y (PairOk x y okX okY) okY) (PairOk x x okX okX) (PSndXRel x y) eqX sx ->
        reidxR (TriPair (TriPair x y) y) (TriPair y y) (PairOk (TriPair x y) y (PairOk x y okX okY) okY) (PairOk y y okY okY) (PSndYRel x y) eqY sy ->
        meetR (TriPair (TriPair x y) y) (PairOk (TriPair x y) y (PairOk x y okX okY) okY) sx sy relSnd ->
        TriSndSpec prop meetR reidxR x y okX okY eqX eqY sx sy relSnd

-- | Strictly positive existential package for @snd : X x Y -> Y@.
type SomeTriSnd ::
    forall (prop :: Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type) ->
    forall (x :: Type) (y :: Type) ->
    (x -> Type) ->
    (y -> Type) ->
    TPred prop (TriPair x x) ->
    TPred prop (TriPair y y) ->
    Type
type SomeTriSnd prop meetR reidxR x y okX okY eqX eqY =
    Some3
        (TPred prop (TriPair (TriPair x y) y))
        (TPred prop (TriPair (TriPair x y) y))
        (TPred prop (TriPair (TriPair x y) y))
        (TriSndSpec prop meetR reidxR x y okX okY eqX eqY)

-- | Build the second projection relation specification.
triSndTot ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    forall
        (x :: Type)
        (y :: Type)
        (okX :: x -> Type)
        (okY :: y -> Type)
        (eqX :: TPred prop (TriPair x x))
        (eqY :: TPred prop (TriPair y y)).
    SomeTriSnd prop meetR reidxR x y okX okY eqX eqY
triSndTot tp @x @y @okX @okY @eqX @eqY =
    let hp = trFiber tp @(TriPair (TriPair x y) y) @(PairOk (TriPair x y) y (PairOk x y okX okY) okY)
     in case (trReidxTot tp @(TriPair (TriPair x y) y) @(TriPair x x) @(PairOk (TriPair x y) y (PairOk x y okX okY) okY) @(PairOk x x okX okX) @(PSndXRel x y) @eqX (pSndXSetFun @x @y @okX @okY), trReidxTot tp @(TriPair (TriPair x y) y) @(TriPair y y) @(PairOk (TriPair x y) y (PairOk x y okX okY) okY) @(PairOk y y okY okY) @(PSndYRel x y) @eqY (pSndYSetFun @x @y @okX @okY)) of
            (MkSomeTriposPred @sx rX, MkSomeTriposPred @sy rY) ->
                case hpMeet hp (allOk @sx) (allOk @sy) of
                    MkSomeMeet _ mr _ -> MkSome3 (MkTriSndSpec rX rY mr)

-- | Second product projection morphism @snd : X x Y -> Y@ in @Set[P]@.
triSndMor ::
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
        {eX :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {eY :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {eqXY :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {sx :: TPred prop (TriPair (TriPair x y) y)}
        {sy :: TPred prop (TriPair (TriPair x y) y)}
        {relSnd :: TPred prop (TriPair (TriPair x y) y)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriObj prop ent meetR reidxR x okX eqX ->
    TriObj prop ent meetR reidxR y okY eqY ->
    TriProdEqSpec prop meetR reidxR x y okX okY eqX eqY eX eY eqXY ->
    TriSndSpec prop meetR reidxR x y okX okY eqX eqY sx sy relSnd ->
    TriMor prop ent meetR reidxR exR (TriPair x y) (PairOk x y okX okY) eqXY y okY eqY relSnd
triSndMor tp objX objY prodSp@(MkTriProdEqSpec rPX rPY mrXY) (MkTriSndSpec rSX rSY mrS) =
    let hpS = trFiber tp @(TriPair (TriPair x y) y) @(PairOk (TriPair x y) y (PairOk x y okX okY) okY)
        hpL = trFiber tp @(TriTriple (TriPair x y) (TriPair x y) y) @(TripleOk (TriPair x y) (TriPair x y) y (PairOk x y okX okY) (PairOk x y okX okY) okY)
        hpR = trFiber tp @(TriTriple (TriPair x y) y y) @(TripleOk (TriPair x y) y y (PairOk x y okX okY) okY okY)
        hpXY = trFiber tp @(TriPair x y) @(PairOk x y okX okY)
        pSX = pSndXSetFun @x @y @okX @okY
        pSY = pSndYSetFun @x @y @okX @okY
        ppF = ppFstSetFun @x @y @okX @okY
        ppS = ppSndSetFun @x @y @okX @okY
        dfXYY = diagFstSetFun @(TriPair x y) @y @(PairOk x y okX okY) @okY
        dsXYY = diagSndSetFun @(TriPair x y) @y @(PairOk x y okX okY) @okY
        dfYY = diagFstSetFun @y @y @okY @okY
        dsYY = diagSndSetFun @y @y @okY @okY
        dsXX = diagSndSetFun @x @x @okX @okX
        idMorY = idTriMor tp objY
        p12L = proj12SetFun @(TriPair x y) @(TriPair x y) @y @(PairOk x y okX okY) @(PairOk x y okX okY) @okY
        p13L = proj13SetFun @(TriPair x y) @(TriPair x y) @y @(PairOk x y okX okY) @(PairOk x y okX okY) @okY
        p23L = proj23SetFun @(TriPair x y) @(TriPair x y) @y @(PairOk x y okX okY) @(PairOk x y okX okY) @okY
        p12R = proj12SetFun @(TriPair x y) @y @y @(PairOk x y okX okY) @okY @okY
        p13R = proj13SetFun @(TriPair x y) @y @y @(PairOk x y okX okY) @okY @okY
        p23R = proj23SetFun @(TriPair x y) @y @y @(PairOk x y okX okY) @okY @okY
        p12Y = proj12SetFun @y @y @y @okY @okY @okY
        p13Y = proj13SetFun @y @y @y @okY @okY @okY
        p23Y = proj23SetFun @y @y @y @okY @okY @okY
        l3y :: SetFun (TriTriple (TriPair x y) (TriPair x y) y) (TriTriple y y y) (TripleOk (TriPair x y) (TriPair x y) y (PairOk x y okX okY) (PairOk x y okX okY) okY) (TripleOk y y y okY okY okY) (PSndL3YRel x y)
        l3y = MkSetFun (\(MkTripleOk (MkPairOk _ oy1) (MkPairOk _ oy2) oy3) -> MkSomeRelOut (MkTripleOk oy1 oy2 oy3) MkPSndL3YRel) (\_ MkPSndL3YRel MkPSndL3YRel -> Refl) (\(MkTripleOk (MkPairOk _ oy1) (MkPairOk _ oy2) oy3) MkPSndL3YRel -> MkTripleOk oy1 oy2 oy3)
        r3y :: SetFun (TriTriple (TriPair x y) y y) (TriTriple y y y) (TripleOk (TriPair x y) y y (PairOk x y okX okY) okY okY) (TripleOk y y y okY okY okY) (PSndR3YRel x y)
        r3y = MkSetFun (\(MkTripleOk (MkPairOk _ oy1) oy2 oy3) -> MkSomeRelOut (MkTripleOk oy1 oy2 oy3) MkPSndR3YRel) (\_ MkPSndR3YRel MkPSndR3YRel -> Refl) (\(MkTripleOk (MkPairOk _ oy1) oy2 oy3) MkPSndR3YRel -> MkTripleOk oy1 oy2 oy3)
        secS :: SetFun (TriPair x y) (TriPair (TriPair x y) y) (PairOk x y okX okY) (PairOk (TriPair x y) y (PairOk x y okX okY) okY) (PSndSecRel x y)
        secS = MkSetFun (\(MkPairOk ox oy) -> MkSomeRelOut (MkPairOk (MkPairOk ox oy) oy) MkPSndSecRel) (\_ MkPSndSecRel MkPSndSecRel -> Refl) (\(MkPairOk ox oy) MkPSndSecRel -> MkPairOk (MkPairOk ox oy) oy)
        fstS = fstSetFun @(TriPair x y) @y @(PairOk x y okX okY) @okY
        diagXY = diagSetFun @(TriPair x y) @(PairOk x y okX okY)
        idXY = idSetFun @(TriPair x y) @(PairOk x y okX okY)
     in MkTriMor
            { tmDom = triProdObj tp objX objY prodSp
            , tmCod = objY
            , tmStrictL = \rDf ->
                case (trReidxTot tp @(TriPair y y) @(TriPair y y) @(PairOk y y okY okY) @(PairOk y y okY okY) @(DiagFstRel y y) @eqY dfYY, trReidxTot tp @(TriPair (TriPair x y) y) @(TriPair (TriPair x y) (TriPair x y)) @(PairOk (TriPair x y) y (PairOk x y okX okY) okY) @(PairOk (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY)) @(DiagFstRel (TriPair x y) y) @eX dfXYY, trReidxTot tp @(TriPair (TriPair x y) y) @(TriPair (TriPair x y) (TriPair x y)) @(PairOk (TriPair x y) y (PairOk x y okX okY) okY) @(PairOk (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY)) @(DiagFstRel (TriPair x y) y) @eY dfXYY) of
                    (MkSomeTriposPred @eqYY rDfYY, MkSomeTriposPred @dX rDX, MkSomeTriposPred @dY rDY) ->
                        case (trReidxTot tp @(TriPair (TriPair x y) y) @(TriPair y y) @(PairOk (TriPair x y) y (PairOk x y okX okY) okY) @(PairOk y y okY okY) @(PSndYRel x y) @eqYY pSY, hpMeet hpS (allOk @dX) (allOk @dY)) of
                            (MkSomeTriposPred rPSYDf, MkSomeMeet _ mrD _) ->
                                let toDX = hpTrans hpS (triMeetL tp mrS) (preFwd (triReidxCompExt tp dfXYY ppF pSX (MkSetFunExtEq (\(MkPairOk (MkPairOk _ _) _) MkPSndXRel -> MkTriCompRel MkDiagFstRel MkPPFstRel) (\_ (MkTriCompRel MkDiagFstRel MkPPFstRel) -> MkPSndXRel)) rPX rDX rSX))
                                    toDY = hpTrans hpS (triMeetR tp mrS) (hpTrans hpS (trReidxMono tp pSY rSY rPSYDf (toStrictL tp objY rDfYY)) (preFwd (triReidxSquare tp pSY dfYY dfXYY ppS (MkSetFunExtEq (\_ (MkTriCompRel MkPSndYRel MkDiagFstRel) -> MkTriCompRel MkDiagFstRel MkPPSndRel) (\_ (MkTriCompRel MkDiagFstRel MkPPSndRel) -> MkTriCompRel MkPSndYRel MkDiagFstRel)) rDfYY rPSYDf rPY rDY)))
                                 in hpTrans hpS (triMeetIntro tp mrD toDX toDY) (preBwd (triReidxMeetEq tp dfXYY mrXY rDX rDY rDf mrD))
            , tmStrictR = \rDs ->
                case trReidxTot tp @(TriPair y y) @(TriPair y y) @(PairOk y y okY okY) @(PairOk y y okY okY) @(DiagSndRel y y) @eqY dsYY of
                    MkSomeTriposPred @eqYY rDsYY ->
                        case trReidxTot tp @(TriPair (TriPair x y) y) @(TriPair y y) @(PairOk (TriPair x y) y (PairOk x y okX okY) okY) @(PairOk y y okY okY) @(PSndYRel x y) @eqYY pSY of
                            MkSomeTriposPred rPSYDs ->
                                hpTrans hpS (triMeetR tp mrS) (hpTrans hpS (trReidxMono tp pSY rSY rPSYDs (toStrictR tp objY rDsYY)) (preBwd (triReidxCompExt tp pSY dsYY dsXYY (MkSetFunExtEq (\(MkPairOk (MkPairOk _ _) _) MkDiagSndRel -> MkTriCompRel MkPSndYRel MkDiagSndRel) (\_ (MkTriCompRel MkPSndYRel MkDiagSndRel) -> MkDiagSndRel)) rDsYY rPSYDs rDs)))
            , tmExtL = \rEx12 rF13 rF23 mr1 ->
                case (trReidxTot tp @(TriTriple (TriPair x y) (TriPair x y) y) @(TriPair (TriPair x y) (TriPair x y)) @(TripleOk (TriPair x y) (TriPair x y) y (PairOk x y okX okY) (PairOk x y okX okY) okY) @(PairOk (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY)) @(Proj12Rel (TriPair x y) (TriPair x y) y) @eX p12L, trReidxTot tp @(TriTriple (TriPair x y) (TriPair x y) y) @(TriPair (TriPair x y) (TriPair x y)) @(TripleOk (TriPair x y) (TriPair x y) y (PairOk x y okX okY) (PairOk x y okX okY) okY) @(PairOk (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY)) @(Proj12Rel (TriPair x y) (TriPair x y) y) @eY p12L, trReidxTot tp @(TriTriple (TriPair x y) (TriPair x y) y) @(TriPair (TriPair x y) y) @(TripleOk (TriPair x y) (TriPair x y) y (PairOk x y okX okY) (PairOk x y okX okY) okY) @(PairOk (TriPair x y) y (PairOk x y okX okY) okY) @(Proj13Rel (TriPair x y) (TriPair x y) y) @sx p13L, trReidxTot tp @(TriTriple (TriPair x y) (TriPair x y) y) @(TriPair (TriPair x y) y) @(TripleOk (TriPair x y) (TriPair x y) y (PairOk x y okX okY) (PairOk x y okX okY) okY) @(PairOk (TriPair x y) y (PairOk x y okX okY) okY) @(Proj13Rel (TriPair x y) (TriPair x y) y) @sy p13L, trReidxTot tp @(TriTriple (TriPair x y) (TriPair x y) y) @(TriPair (TriPair x y) y) @(TripleOk (TriPair x y) (TriPair x y) y (PairOk x y okX okY) (PairOk x y okX okY) okY) @(PairOk (TriPair x y) y (PairOk x y okX okY) okY) @(Proj23Rel (TriPair x y) (TriPair x y) y) @sx p23L, trReidxTot tp @(TriTriple (TriPair x y) (TriPair x y) y) @(TriPair (TriPair x y) y) @(TripleOk (TriPair x y) (TriPair x y) y (PairOk x y okX okY) (PairOk x y okX okY) okY) @(PairOk (TriPair x y) y (PairOk x y okX okY) okY) @(Proj23Rel (TriPair x y) (TriPair x y) y) @sy p23L) of
                    (MkSomeTriposPred @a12X rA12X, MkSomeTriposPred @a12Y rA12Y, MkSomeTriposPred @a13X rA13X, MkSomeTriposPred @a13Y rA13Y, MkSomeTriposPred @a23X rA23X, MkSomeTriposPred @a23Y rA23Y) ->
                        case (hpMeet hpL (allOk @a12X) (allOk @a12Y), hpMeet hpL (allOk @a13X) (allOk @a13Y), hpMeet hpL (allOk @a23X) (allOk @a23Y)) of
                            (MkSomeMeet _ mrA12 _, MkSomeMeet _ mrA13 _, MkSomeMeet _ mrA23 _) ->
                                let sideX =
                                        case trReidxTot tp @(TriPair x x) @(TriPair x x) @(PairOk x x okX okX) @(PairOk x x okX okX) @(DiagSndRel x x) @eqX dsXX of
                                            MkSomeTriposPred @eqX22 rDsXX ->
                                                case trReidxTot tp @(TriPair (TriPair x y) (TriPair x y)) @(TriPair x x) @(PairOk (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY)) @(PairOk x x okX okX) @(PPFstRel x y) @eqX22 ppF of
                                                    MkSomeTriposPred @eX22 rPPDsX ->
                                                        case trReidxTot tp @(TriTriple (TriPair x y) (TriPair x y) y) @(TriPair (TriPair x y) (TriPair x y)) @(TripleOk (TriPair x y) (TriPair x y) y (PairOk x y okX okY) (PairOk x y okX okY) okY) @(PairOk (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY)) @(Proj12Rel (TriPair x y) (TriPair x y) y) @eX22 p12L of
                                                            MkSomeTriposPred rP12EX22 ->
                                                                case trReidxTot tp @(TriPair (TriPair x y) (TriPair x y)) @(TriPair x x) @(PairOk (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY)) @(PairOk x x okX okX) @(TriCompRel (TriPair (TriPair x y) (TriPair x y)) (TriPair x x) (TriPair x x) (DiagSndRel x x) (PPFstRel x y)) @eqX (compSetFun dsXX ppF) of
                                                                    MkSomeTriposPred @cEX22 rCEX22 ->
                                                                        case trReidxTot tp @(TriTriple (TriPair x y) (TriPair x y) y) @(TriPair (TriPair x y) (TriPair x y)) @(TripleOk (TriPair x y) (TriPair x y) y (PairOk x y okX okY) (PairOk x y okX okY) okY) @(PairOk (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY)) @(Proj12Rel (TriPair x y) (TriPair x y) y) @cEX22 p12L of
                                                                            MkSomeTriposPred rP12C ->
                                                                                let step1 = hpTrans hpL (triMeetL tp mr1) (hpTrans hpL (preFwd (triReidxMeetEq tp p12L mrXY rA12X rA12Y rEx12 mrA12)) (hpTrans hpL (triMeetL tp mrA12) (trReidxMono tp p12L rA12X rP12EX22 (trReidxMono tp ppF rPX rPPDsX (toStrictR tp objX rDsXX)))))
                                                                                    step2 = trReidxMono tp p12L rP12EX22 rP12C (preBwd (trReidxComp tp dsXX ppF rDsXX rPPDsX rCEX22))
                                                                                    step3 = preFwd (triReidxSquare tp p12L (compSetFun dsXX ppF) p23L pSX (MkSetFunExtEq (\(MkTripleOk (MkPairOk _ _) (MkPairOk _ _) _) (MkTriCompRel MkProj12Rel (MkTriCompRel MkPPFstRel MkDiagSndRel)) -> MkTriCompRel MkProj23Rel MkPSndXRel) (\(MkTripleOk (MkPairOk _ _) (MkPairOk _ _) _) (MkTriCompRel MkProj23Rel MkPSndXRel) -> MkTriCompRel MkProj12Rel (MkTriCompRel MkPPFstRel MkDiagSndRel))) rCEX22 rP12C rSX rA23X)
                                                                                 in hpTrans hpL step1 (hpTrans hpL step2 step3)
                                    sideY =
                                        case (trReidxTot tp @(TriTriple y y y) @(TriPair y y) @(TripleOk y y y okY okY okY) @(PairOk y y okY okY) @(Proj12Rel y y y) @eqY p12Y, trReidxTot tp @(TriTriple y y y) @(TriPair y y) @(TripleOk y y y okY okY okY) @(PairOk y y okY okY) @(Proj13Rel y y y) @eqY p13Y, trReidxTot tp @(TriTriple y y y) @(TriPair y y) @(TripleOk y y y okY okY okY) @(PairOk y y okY okY) @(Proj23Rel y y y) @eqY p23Y) of
                                            (MkSomeTriposPred @y12 rY12, MkSomeTriposPred @y13 rY13, MkSomeTriposPred @y23 rY23) ->
                                                case hpMeet (trFiber tp @(TriTriple y y y) @(TripleOk y y y okY okY okY)) (allOk @y12) (allOk @y13) of
                                                    MkSomeMeet @ym _ mrYM _ ->
                                                        case (trReidxTot tp @(TriTriple (TriPair x y) (TriPair x y) y) @(TriTriple y y y) @(TripleOk (TriPair x y) (TriPair x y) y (PairOk x y okX okY) (PairOk x y okX okY) okY) @(TripleOk y y y okY okY okY) @(PSndL3YRel x y) @y12 l3y, trReidxTot tp @(TriTriple (TriPair x y) (TriPair x y) y) @(TriTriple y y y) @(TripleOk (TriPair x y) (TriPair x y) y (PairOk x y okX okY) (PairOk x y okX okY) okY) @(TripleOk y y y okY okY okY) @(PSndL3YRel x y) @y13 l3y, trReidxTot tp @(TriTriple (TriPair x y) (TriPair x y) y) @(TriTriple y y y) @(TripleOk (TriPair x y) (TriPair x y) y (PairOk x y okX okY) (PairOk x y okX okY) okY) @(TripleOk y y y okY okY okY) @(PSndL3YRel x y) @y23 l3y, trReidxTot tp @(TriTriple (TriPair x y) (TriPair x y) y) @(TriTriple y y y) @(TripleOk (TriPair x y) (TriPair x y) y (PairOk x y okX okY) (PairOk x y okX okY) okY) @(TripleOk y y y okY okY okY) @(PSndL3YRel x y) @ym l3y) of
                                                            (MkSomeTriposPred @ly12 rLY12, MkSomeTriposPred @ly13 rLY13, MkSomeTriposPred rLY23, MkSomeTriposPred rLYM) ->
                                                                case hpMeet hpL (allOk @ly12) (allOk @ly13) of
                                                                    MkSomeMeet _ mrLY _ ->
                                                                        let g1 = hpTrans hpL (triMeetL tp mr1) (hpTrans hpL (preFwd (triReidxMeetEq tp p12L mrXY rA12X rA12Y rEx12 mrA12)) (hpTrans hpL (triMeetR tp mrA12) (preFwd (triReidxSquare tp p12L ppS l3y p12Y (MkSetFunExtEq (\(MkTripleOk (MkPairOk _ _) (MkPairOk _ _) _) (MkTriCompRel MkProj12Rel MkPPSndRel) -> MkTriCompRel MkPSndL3YRel MkProj12Rel) (\_ (MkTriCompRel MkPSndL3YRel MkProj12Rel) -> MkTriCompRel MkProj12Rel MkPPSndRel)) rPY rA12Y rY12 rLY12))))
                                                                            g2 = hpTrans hpL (triMeetR tp mr1) (hpTrans hpL (preFwd (triReidxMeetEq tp p13L mrS rA13X rA13Y rF13 mrA13)) (hpTrans hpL (triMeetR tp mrA13) (preFwd (triReidxSquare tp p13L pSY l3y p13Y (MkSetFunExtEq (\(MkTripleOk (MkPairOk _ _) (MkPairOk _ _) _) (MkTriCompRel MkProj13Rel MkPSndYRel) -> MkTriCompRel MkPSndL3YRel MkProj13Rel) (\_ (MkTriCompRel MkPSndL3YRel MkProj13Rel) -> MkTriCompRel MkProj13Rel MkPSndYRel)) rSY rA13Y rY13 rLY13))))
                                                                         in hpTrans hpL (hpTrans hpL (triMeetIntro tp mrLY g1 g2) (preBwd (triReidxMeetEq tp l3y mrYM rLY12 rLY13 rLYM mrLY))) (hpTrans hpL (trReidxMono tp l3y rLYM rLY23 (tmExtL idMorY rY12 rY13 rY23 mrYM)) (preBwd (triReidxSquare tp p23L pSY l3y p23Y (MkSetFunExtEq (\(MkTripleOk (MkPairOk _ _) (MkPairOk _ _) _) (MkTriCompRel MkProj23Rel MkPSndYRel) -> MkTriCompRel MkPSndL3YRel MkProj23Rel) (\_ (MkTriCompRel MkPSndL3YRel MkProj23Rel) -> MkTriCompRel MkProj23Rel MkPSndYRel)) rSY rA23Y rY23 rLY23)))
                                 in hpTrans hpL (triMeetIntro tp mrA23 sideX sideY) (preBwd (triReidxMeetEq tp p23L mrS rA23X rA23Y rF23 mrA23))
            , tmExtR = \rF12 rE23 rF13 mr1 ->
                case (trReidxTot tp @(TriTriple (TriPair x y) y y) @(TriPair (TriPair x y) y) @(TripleOk (TriPair x y) y y (PairOk x y okX okY) okY okY) @(PairOk (TriPair x y) y (PairOk x y okX okY) okY) @(Proj12Rel (TriPair x y) y y) @sx p12R, trReidxTot tp @(TriTriple (TriPair x y) y y) @(TriPair (TriPair x y) y) @(TripleOk (TriPair x y) y y (PairOk x y okX okY) okY okY) @(PairOk (TriPair x y) y (PairOk x y okX okY) okY) @(Proj12Rel (TriPair x y) y y) @sy p12R, trReidxTot tp @(TriTriple (TriPair x y) y y) @(TriPair (TriPair x y) y) @(TripleOk (TriPair x y) y y (PairOk x y okX okY) okY okY) @(PairOk (TriPair x y) y (PairOk x y okX okY) okY) @(Proj13Rel (TriPair x y) y y) @sx p13R, trReidxTot tp @(TriTriple (TriPair x y) y y) @(TriPair (TriPair x y) y) @(TripleOk (TriPair x y) y y (PairOk x y okX okY) okY okY) @(PairOk (TriPair x y) y (PairOk x y okX okY) okY) @(Proj13Rel (TriPair x y) y y) @sy p13R) of
                    (MkSomeTriposPred @a12X rA12X, MkSomeTriposPred @a12Y rA12Y, MkSomeTriposPred @a13X rA13X, MkSomeTriposPred @a13Y rA13Y) ->
                        case (hpMeet hpR (allOk @a12X) (allOk @a12Y), hpMeet hpR (allOk @a13X) (allOk @a13Y)) of
                            (MkSomeMeet _ mrA12 _, MkSomeMeet _ mrA13 _) ->
                                let sideX = hpTrans hpR (triMeetL tp mr1) (hpTrans hpR (preFwd (triReidxMeetEq tp p12R mrS rA12X rA12Y rF12 mrA12)) (hpTrans hpR (triMeetL tp mrA12) (preFwd (triReidxSquare tp p12R pSX p13R pSX (MkSetFunExtEq (\_ (MkTriCompRel MkProj12Rel MkPSndXRel) -> MkTriCompRel MkProj13Rel MkPSndXRel) (\_ (MkTriCompRel MkProj13Rel MkPSndXRel) -> MkTriCompRel MkProj12Rel MkPSndXRel)) rSX rA12X rSX rA13X))))
                                    sideY =
                                        case (trReidxTot tp @(TriTriple y y y) @(TriPair y y) @(TripleOk y y y okY okY okY) @(PairOk y y okY okY) @(Proj12Rel y y y) @eqY p12Y, trReidxTot tp @(TriTriple y y y) @(TriPair y y) @(TripleOk y y y okY okY okY) @(PairOk y y okY okY) @(Proj23Rel y y y) @eqY p23Y, trReidxTot tp @(TriTriple y y y) @(TriPair y y) @(TripleOk y y y okY okY okY) @(PairOk y y okY okY) @(Proj13Rel y y y) @eqY p13Y) of
                                            (MkSomeTriposPred @y12 rY12, MkSomeTriposPred @y23 rY23, MkSomeTriposPred @y13 rY13) ->
                                                case hpMeet (trFiber tp @(TriTriple y y y) @(TripleOk y y y okY okY okY)) (allOk @y12) (allOk @y23) of
                                                    MkSomeMeet @ym _ mrYM _ ->
                                                        case (trReidxTot tp @(TriTriple (TriPair x y) y y) @(TriTriple y y y) @(TripleOk (TriPair x y) y y (PairOk x y okX okY) okY okY) @(TripleOk y y y okY okY okY) @(PSndR3YRel x y) @y12 r3y, trReidxTot tp @(TriTriple (TriPair x y) y y) @(TriTriple y y y) @(TripleOk (TriPair x y) y y (PairOk x y okX okY) okY okY) @(TripleOk y y y okY okY okY) @(PSndR3YRel x y) @y23 r3y, trReidxTot tp @(TriTriple (TriPair x y) y y) @(TriTriple y y y) @(TripleOk (TriPair x y) y y (PairOk x y okX okY) okY okY) @(TripleOk y y y okY okY okY) @(PSndR3YRel x y) @y13 r3y, trReidxTot tp @(TriTriple (TriPair x y) y y) @(TriTriple y y y) @(TripleOk (TriPair x y) y y (PairOk x y okX okY) okY okY) @(TripleOk y y y okY okY okY) @(PSndR3YRel x y) @ym r3y) of
                                                            (MkSomeTriposPred @ry12 rRY12, MkSomeTriposPred @ry23 rRY23, MkSomeTriposPred rRY13, MkSomeTriposPred rRYM) ->
                                                                case hpMeet hpR (allOk @ry12) (allOk @ry23) of
                                                                    MkSomeMeet _ mrRY _ ->
                                                                        let g1 = hpTrans hpR (triMeetL tp mr1) (hpTrans hpR (preFwd (triReidxMeetEq tp p12R mrS rA12X rA12Y rF12 mrA12)) (hpTrans hpR (triMeetR tp mrA12) (preFwd (triReidxSquare tp p12R pSY r3y p12Y (MkSetFunExtEq (\_ (MkTriCompRel MkProj12Rel MkPSndYRel) -> MkTriCompRel MkPSndR3YRel MkProj12Rel) (\_ (MkTriCompRel MkPSndR3YRel MkProj12Rel) -> MkTriCompRel MkProj12Rel MkPSndYRel)) rSY rA12Y rY12 rRY12))))
                                                                            g2 = hpTrans hpR (triMeetR tp mr1) (preFwd (triReidxCompExt tp r3y p23Y p23R (MkSetFunExtEq (\(MkTripleOk (MkPairOk _ _) _ _) MkProj23Rel -> MkTriCompRel MkPSndR3YRel MkProj23Rel) (\_ (MkTriCompRel MkPSndR3YRel MkProj23Rel) -> MkProj23Rel)) rY23 rRY23 rE23))
                                                                         in hpTrans hpR (hpTrans hpR (triMeetIntro tp mrRY g1 g2) (preBwd (triReidxMeetEq tp r3y mrYM rRY12 rRY23 rRYM mrRY))) (hpTrans hpR (trReidxMono tp r3y rRYM rRY13 (toTrans objY rY12 rY23 rY13 mrYM)) (preBwd (triReidxSquare tp p13R pSY r3y p13Y (MkSetFunExtEq (\_ (MkTriCompRel MkProj13Rel MkPSndYRel) -> MkTriCompRel MkPSndR3YRel MkProj13Rel) (\_ (MkTriCompRel MkPSndR3YRel MkProj13Rel) -> MkTriCompRel MkProj13Rel MkPSndYRel)) rSY rA13Y rY13 rRY13)))
                                 in hpTrans hpR (triMeetIntro tp mrA13 sideX sideY) (preBwd (triReidxMeetEq tp p13R mrS rA13X rA13Y rF13 mrA13))
            , tmSingleVal = \rF12 rF13 rE23 mr1 ->
                case (trReidxTot tp @(TriTriple (TriPair x y) y y) @(TriPair (TriPair x y) y) @(TripleOk (TriPair x y) y y (PairOk x y okX okY) okY okY) @(PairOk (TriPair x y) y (PairOk x y okX okY) okY) @(Proj12Rel (TriPair x y) y y) @sx p12R, trReidxTot tp @(TriTriple (TriPair x y) y y) @(TriPair (TriPair x y) y) @(TripleOk (TriPair x y) y y (PairOk x y okX okY) okY okY) @(PairOk (TriPair x y) y (PairOk x y okX okY) okY) @(Proj12Rel (TriPair x y) y y) @sy p12R, trReidxTot tp @(TriTriple (TriPair x y) y y) @(TriPair (TriPair x y) y) @(TripleOk (TriPair x y) y y (PairOk x y okX okY) okY okY) @(PairOk (TriPair x y) y (PairOk x y okX okY) okY) @(Proj13Rel (TriPair x y) y y) @sx p13R, trReidxTot tp @(TriTriple (TriPair x y) y y) @(TriPair (TriPair x y) y) @(TripleOk (TriPair x y) y y (PairOk x y okX okY) okY okY) @(PairOk (TriPair x y) y (PairOk x y okX okY) okY) @(Proj13Rel (TriPair x y) y y) @sy p13R) of
                    (MkSomeTriposPred @a12X rA12X, MkSomeTriposPred @a12Y rA12Y, MkSomeTriposPred @a13X rA13X, MkSomeTriposPred @a13Y rA13Y) ->
                        case (hpMeet hpR (allOk @a12X) (allOk @a12Y), hpMeet hpR (allOk @a13X) (allOk @a13Y), trReidxTot tp @(TriTriple y y y) @(TriPair y y) @(TripleOk y y y okY okY okY) @(PairOk y y okY okY) @(Proj12Rel y y y) @eqY p12Y, trReidxTot tp @(TriTriple y y y) @(TriPair y y) @(TripleOk y y y okY okY okY) @(PairOk y y okY okY) @(Proj13Rel y y y) @eqY p13Y, trReidxTot tp @(TriTriple y y y) @(TriPair y y) @(TripleOk y y y okY okY okY) @(PairOk y y okY okY) @(Proj23Rel y y y) @eqY p23Y) of
                            (MkSomeMeet _ mrA12 _, MkSomeMeet _ mrA13 _, MkSomeTriposPred @y12 rY12, MkSomeTriposPred @y13 rY13, MkSomeTriposPred @y23 rY23) ->
                                case hpMeet (trFiber tp @(TriTriple y y y) @(TripleOk y y y okY okY okY)) (allOk @y12) (allOk @y13) of
                                    MkSomeMeet @ym _ mrYM _ ->
                                        case (trReidxTot tp @(TriTriple (TriPair x y) y y) @(TriTriple y y y) @(TripleOk (TriPair x y) y y (PairOk x y okX okY) okY okY) @(TripleOk y y y okY okY okY) @(PSndR3YRel x y) @y12 r3y, trReidxTot tp @(TriTriple (TriPair x y) y y) @(TriTriple y y y) @(TripleOk (TriPair x y) y y (PairOk x y okX okY) okY okY) @(TripleOk y y y okY okY okY) @(PSndR3YRel x y) @y13 r3y, trReidxTot tp @(TriTriple (TriPair x y) y y) @(TriTriple y y y) @(TripleOk (TriPair x y) y y (PairOk x y okX okY) okY okY) @(TripleOk y y y okY okY okY) @(PSndR3YRel x y) @y23 r3y, trReidxTot tp @(TriTriple (TriPair x y) y y) @(TriTriple y y y) @(TripleOk (TriPair x y) y y (PairOk x y okX okY) okY okY) @(TripleOk y y y okY okY okY) @(PSndR3YRel x y) @ym r3y) of
                                            (MkSomeTriposPred @ry12 rRY12, MkSomeTriposPred @ry13 rRY13, MkSomeTriposPred rRY23, MkSomeTriposPred rRYM) ->
                                                case hpMeet hpR (allOk @ry12) (allOk @ry13) of
                                                    MkSomeMeet _ mrRY _ ->
                                                        let g1 = hpTrans hpR (triMeetL tp mr1) (hpTrans hpR (preFwd (triReidxMeetEq tp p12R mrS rA12X rA12Y rF12 mrA12)) (hpTrans hpR (triMeetR tp mrA12) (preFwd (triReidxSquare tp p12R pSY r3y p12Y (MkSetFunExtEq (\_ (MkTriCompRel MkProj12Rel MkPSndYRel) -> MkTriCompRel MkPSndR3YRel MkProj12Rel) (\_ (MkTriCompRel MkPSndR3YRel MkProj12Rel) -> MkTriCompRel MkProj12Rel MkPSndYRel)) rSY rA12Y rY12 rRY12))))
                                                            g2 = hpTrans hpR (triMeetR tp mr1) (hpTrans hpR (preFwd (triReidxMeetEq tp p13R mrS rA13X rA13Y rF13 mrA13)) (hpTrans hpR (triMeetR tp mrA13) (preFwd (triReidxSquare tp p13R pSY r3y p13Y (MkSetFunExtEq (\_ (MkTriCompRel MkProj13Rel MkPSndYRel) -> MkTriCompRel MkPSndR3YRel MkProj13Rel) (\_ (MkTriCompRel MkPSndR3YRel MkProj13Rel) -> MkTriCompRel MkProj13Rel MkPSndYRel)) rSY rA13Y rY13 rRY13))))
                                                         in hpTrans hpR (hpTrans hpR (triMeetIntro tp mrRY g1 g2) (preBwd (triReidxMeetEq tp r3y mrYM rRY12 rRY13 rRYM mrRY))) (hpTrans hpR (trReidxMono tp r3y rRYM rRY23 (tmSingleVal idMorY rY12 rY13 rY23 mrYM)) (preBwd (triReidxCompExt tp r3y p23Y p23R (MkSetFunExtEq (\(MkTripleOk (MkPairOk _ _) _ _) MkProj23Rel -> MkTriCompRel MkPSndR3YRel MkProj23Rel) (\_ (MkTriCompRel MkPSndR3YRel MkProj23Rel) -> MkProj23Rel)) rY23 rRY23 rE23)))
            , tmTotal = \ @_ @exF rDiag rExF ->
                case (trReidxTot tp @(TriPair x y) @(TriPair (TriPair x y) (TriPair x y)) @(PairOk x y okX okY) @(PairOk (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY)) @(DiagRel (TriPair x y)) @eX diagXY, trReidxTot tp @(TriPair x y) @(TriPair (TriPair x y) (TriPair x y)) @(PairOk x y okX okY) @(PairOk (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY)) @(DiagRel (TriPair x y)) @eY diagXY, trReidxTot tp @(TriPair x y) @(TriPair (TriPair x y) y) @(PairOk x y okX okY) @(PairOk (TriPair x y) y (PairOk x y okX okY) okY) @(PSndSecRel x y) @sx secS, trReidxTot tp @(TriPair x y) @(TriPair (TriPair x y) y) @(PairOk x y okX okY) @(PairOk (TriPair x y) y (PairOk x y okX okY) okY) @(PSndSecRel x y) @sy secS, trReidxTot tp @(TriPair x y) @(TriPair (TriPair x y) y) @(PairOk x y okX okY) @(PairOk (TriPair x y) y (PairOk x y okX okY) okY) @(PSndSecRel x y) @relSnd secS) of
                    (MkSomeTriposPred @dx rDX, MkSomeTriposPred @dy rDY, MkSomeTriposPred @ux rUX, MkSomeTriposPred @uy rUY, MkSomeTriposPred rSF) ->
                        case (hpMeet hpXY (allOk @dx) (allOk @dy), hpMeet hpXY (allOk @ux) (allOk @uy), trReidxTot tp @(TriPair (TriPair x y) y) @(TriPair x y) @(PairOk (TriPair x y) y (PairOk x y okX okY) okY) @(PairOk x y okX okY) @(FstRel (TriPair x y) y) @exF fstS, trReidxTot tp @(TriPair x y) @(TriPair x y) @(PairOk x y okX okY) @(PairOk x y okX okY) @(IdRel (TriPair x y)) @exF idXY) of
                            (MkSomeMeet _ mrD _, MkSomeMeet _ mrU _, MkSomeTriposPred @fstEx rFstEx, MkSomeTriposPred rIdEx) ->
                                case trReidxTot tp @(TriPair x y) @(TriPair (TriPair x y) y) @(PairOk x y okX okY) @(PairOk (TriPair x y) y (PairOk x y okX okY) okY) @(PSndSecRel x y) @fstEx secS of
                                    MkSomeTriposPred rSecFstEx ->
                                        let splitD = preFwd (triReidxMeetEq tp diagXY mrXY rDX rDY rDiag mrD)
                                            toUX = hpTrans hpXY (triMeetL tp mrD) (preFwd (triReidxSquare tp diagXY ppF secS pSX (MkSetFunExtEq (\_ (MkTriCompRel MkDiagRel MkPPFstRel) -> MkTriCompRel MkPSndSecRel MkPSndXRel) (\_ (MkTriCompRel MkPSndSecRel MkPSndXRel) -> MkTriCompRel MkDiagRel MkPPFstRel)) rPX rDX rSX rUX))
                                            toUY = hpTrans hpXY (triMeetR tp mrD) (preFwd (triReidxSquare tp diagXY ppS secS pSY (MkSetFunExtEq (\_ (MkTriCompRel MkDiagRel MkPPSndRel) -> MkTriCompRel MkPSndSecRel MkPSndYRel) (\_ (MkTriCompRel MkPSndSecRel MkPSndYRel) -> MkTriCompRel MkDiagRel MkPPSndRel)) rPY rDY rSY rUY))
                                            toSecS = hpTrans hpXY splitD (hpTrans hpXY (triMeetIntro tp mrU toUX toUY) (preBwd (triReidxMeetEq tp secS mrS rUX rUY rSF mrU)))
                                            toEx = hpTrans hpXY (trReidxMono tp secS rSF rSecFstEx (trExistsAdjFwd tp fstS rExF rFstEx (hpRefl hpXY MkAllOk))) (hpTrans hpXY (preBwd (triReidxCompExt tp secS fstS idXY (MkSetFunExtEq (\(MkPairOk _ _) MkIdRel -> MkTriCompRel MkPSndSecRel MkFstRel) (\_ (MkTriCompRel MkPSndSecRel MkFstRel) -> MkIdRel)) rFstEx rSecFstEx rIdEx)) (preFwd (trReidxId tp rIdEx)))
                                         in hpTrans hpXY toSecS toEx
            }

-- | Projection @(w, (x, y)) |-> (w, x)@ for the pairing morphism @<f, g>@.
data PairFRel (w :: Type) (x :: Type) (y :: Type) (p :: TriPair w (TriPair x y)) (q :: TriPair w x) where
    MkPairFRel :: forall {w :: Type} {x :: Type} {y :: Type} {u :: w} {vx :: x} {vy :: y}. PairFRel w x y (MkTriPair u (MkTriPair vx vy)) (MkTriPair u vx)

-- | 'SetFun' for 'PairFRel'.
pairFSetFun ::
    forall (w :: Type) (x :: Type) (y :: Type) (okW :: w -> Type) (okX :: x -> Type) (okY :: y -> Type).
    SetFun (TriPair w (TriPair x y)) (TriPair w x) (PairOk w (TriPair x y) okW (PairOk x y okX okY)) (PairOk w x okW okX) (PairFRel w x y)
pairFSetFun =
    MkSetFun
        (\(MkPairOk ow (MkPairOk ox _)) -> MkSomeRelOut (MkPairOk ow ox) MkPairFRel)
        (\_ MkPairFRel MkPairFRel -> Refl)
        (\(MkPairOk ow (MkPairOk ox _)) MkPairFRel -> MkPairOk ow ox)

-- | Projection @(w, (x, y)) |-> (w, y)@ for the pairing morphism @<f, g>@.
data PairGRel (w :: Type) (x :: Type) (y :: Type) (p :: TriPair w (TriPair x y)) (q :: TriPair w y) where
    MkPairGRel :: forall {w :: Type} {x :: Type} {y :: Type} {u :: w} {vx :: x} {vy :: y}. PairGRel w x y (MkTriPair u (MkTriPair vx vy)) (MkTriPair u vy)

-- | 'SetFun' for 'PairGRel'.
pairGSetFun ::
    forall (w :: Type) (x :: Type) (y :: Type) (okW :: w -> Type) (okX :: x -> Type) (okY :: y -> Type).
    SetFun (TriPair w (TriPair x y)) (TriPair w y) (PairOk w (TriPair x y) okW (PairOk x y okX okY)) (PairOk w y okW okY) (PairGRel w x y)
pairGSetFun =
    MkSetFun
        (\(MkPairOk ow (MkPairOk _ oy)) -> MkSomeRelOut (MkPairOk ow oy) MkPairGRel)
        (\_ MkPairGRel MkPairGRel -> Refl)
        (\(MkPairOk ow (MkPairOk _ oy)) MkPairGRel -> MkPairOk ow oy)

-- | Auxiliary projections for 'triPairMor', 'triProdBeta1', 'triProdBeta2', and 'triProdUnique'.
data PairL3XRel (w :: Type) (x :: Type) (y :: Type) (t :: TriTriple w w (TriPair x y)) (u :: TriTriple w w x) where
    MkPairL3XRel :: forall {w :: Type} {x :: Type} {y :: Type} {w1 :: w} {w2 :: w} {vx :: x} {vy :: y}. PairL3XRel w x y (MkTriTriple w1 w2 (MkTriPair vx vy)) (MkTriTriple w1 w2 vx)

data PairL3YRel (w :: Type) (x :: Type) (y :: Type) (t :: TriTriple w w (TriPair x y)) (u :: TriTriple w w y) where
    MkPairL3YRel :: forall {w :: Type} {x :: Type} {y :: Type} {w1 :: w} {w2 :: w} {vx :: x} {vy :: y}. PairL3YRel w x y (MkTriTriple w1 w2 (MkTriPair vx vy)) (MkTriTriple w1 w2 vy)

data PairR3XRel (w :: Type) (x :: Type) (y :: Type) (t :: TriTriple w (TriPair x y) (TriPair x y)) (u :: TriTriple w x x) where
    MkPairR3XRel :: forall {w :: Type} {x :: Type} {y :: Type} {u :: w} {x1 :: x} {y1 :: y} {x2 :: x} {y2 :: y}. PairR3XRel w x y (MkTriTriple u (MkTriPair x1 y1) (MkTriPair x2 y2)) (MkTriTriple u x1 x2)

data PairR3YRel (w :: Type) (x :: Type) (y :: Type) (t :: TriTriple w (TriPair x y) (TriPair x y)) (u :: TriTriple w y y) where
    MkPairR3YRel :: forall {w :: Type} {x :: Type} {y :: Type} {u :: w} {x1 :: x} {y1 :: y} {x2 :: x} {y2 :: y}. PairR3YRel w x y (MkTriTriple u (MkTriPair x1 y1) (MkTriPair x2 y2)) (MkTriTriple u y1 y2)

data BetaFstXRel (w :: Type) (x :: Type) (y :: Type) (t :: TriTriple w (TriPair x y) x) (u :: TriTriple w x x) where
    MkBetaFstXRel :: forall {w :: Type} {x :: Type} {y :: Type} {u :: w} {x1 :: x} {y1 :: y} {x2 :: x}. BetaFstXRel w x y (MkTriTriple u (MkTriPair x1 y1) x2) (MkTriTriple u x1 x2)

data BetaSndYRel (w :: Type) (x :: Type) (y :: Type) (t :: TriTriple w (TriPair x y) y) (u :: TriTriple w y y) where
    MkBetaSndYRel :: forall {w :: Type} {x :: Type} {y :: Type} {u :: w} {x1 :: x} {y1 :: y} {y2 :: y}. BetaSndYRel w x y (MkTriTriple u (MkTriPair x1 y1) y2) (MkTriTriple u y1 y2)

data UniqFstSecRel (w :: Type) (x :: Type) (y :: Type) (p :: TriPair w (TriPair x y)) (t :: TriTriple w (TriPair x y) x) where
    MkUniqFstSecRel :: forall {w :: Type} {x :: Type} {y :: Type} {u :: w} {vx :: x} {vy :: y}. UniqFstSecRel w x y (MkTriPair u (MkTriPair vx vy)) (MkTriTriple u (MkTriPair vx vy) vx)

data UniqSndSecRel (w :: Type) (x :: Type) (y :: Type) (p :: TriPair w (TriPair x y)) (t :: TriTriple w (TriPair x y) y) where
    MkUniqSndSecRel :: forall {w :: Type} {x :: Type} {y :: Type} {u :: w} {vx :: x} {vy :: y}. UniqSndSecRel w x y (MkTriPair u (MkTriPair vx vy)) (MkTriTriple u (MkTriPair vx vy) vy)

data UniqFst23Rel (w :: Type) (x :: Type) (y :: Type) (p :: TriPair w (TriPair x y)) (q :: TriPair (TriPair x y) x) where
    MkUniqFst23Rel :: forall {w :: Type} {x :: Type} {y :: Type} {u :: w} {vx :: x} {vy :: y}. UniqFst23Rel w x y (MkTriPair u (MkTriPair vx vy)) (MkTriPair (MkTriPair vx vy) vx)

data UniqSnd23Rel (w :: Type) (x :: Type) (y :: Type) (p :: TriPair w (TriPair x y)) (q :: TriPair (TriPair x y) y) where
    MkUniqSnd23Rel :: forall {w :: Type} {x :: Type} {y :: Type} {u :: w} {vx :: x} {vy :: y}. UniqSnd23Rel w x y (MkTriPair u (MkTriPair vx vy)) (MkTriPair (MkTriPair vx vy) vy)

-- | First-order specification of the pairing morphism @<f, g> : W -> X x Y@.
type TriPairMorSpec ::
    forall (prop :: Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type) ->
    forall (w :: Type) (x :: Type) (y :: Type) ->
    (w -> Type) ->
    (x -> Type) ->
    (y -> Type) ->
    TPred prop (TriPair w x) ->
    TPred prop (TriPair w y) ->
    TPred prop (TriPair w (TriPair x y)) ->
    TPred prop (TriPair w (TriPair x y)) ->
    TPred prop (TriPair w (TriPair x y)) ->
    Type
data TriPairMorSpec prop meetR reidxR w x y okW okX okY relF relG pf pg relP where
    MkTriPairMorSpec ::
        forall
            {prop :: Type}
            {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
            {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
            {w :: Type}
            {x :: Type}
            {y :: Type}
            {okW :: w -> Type}
            {okX :: x -> Type}
            {okY :: y -> Type}
            {relF :: TPred prop (TriPair w x)}
            {relG :: TPred prop (TriPair w y)}
            {pf :: TPred prop (TriPair w (TriPair x y))}
            {pg :: TPred prop (TriPair w (TriPair x y))}
            {relP :: TPred prop (TriPair w (TriPair x y))}.
        reidxR (TriPair w (TriPair x y)) (TriPair w x) (PairOk w (TriPair x y) okW (PairOk x y okX okY)) (PairOk w x okW okX) (PairFRel w x y) relF pf ->
        reidxR (TriPair w (TriPair x y)) (TriPair w y) (PairOk w (TriPair x y) okW (PairOk x y okX okY)) (PairOk w y okW okY) (PairGRel w x y) relG pg ->
        meetR (TriPair w (TriPair x y)) (PairOk w (TriPair x y) okW (PairOk x y okX okY)) pf pg relP ->
        TriPairMorSpec prop meetR reidxR w x y okW okX okY relF relG pf pg relP

-- | Strictly positive existential package for @<f, g> : W -> X x Y@.
type SomeTriPairMor ::
    forall (prop :: Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type) ->
    forall (w :: Type) (x :: Type) (y :: Type) ->
    (w -> Type) ->
    (x -> Type) ->
    (y -> Type) ->
    TPred prop (TriPair w x) ->
    TPred prop (TriPair w y) ->
    Type
type SomeTriPairMor prop meetR reidxR w x y okW okX okY relF relG =
    Some3
        (TPred prop (TriPair w (TriPair x y)))
        (TPred prop (TriPair w (TriPair x y)))
        (TPred prop (TriPair w (TriPair x y)))
        (TriPairMorSpec prop meetR reidxR w x y okW okX okY relF relG)

-- | Build the pairing relation specification for @<f, g>@.
triPairMorTot ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    forall
        (w :: Type)
        (x :: Type)
        (y :: Type)
        (okW :: w -> Type)
        (okX :: x -> Type)
        (okY :: y -> Type)
        (relF :: TPred prop (TriPair w x))
        (relG :: TPred prop (TriPair w y)).
    SomeTriPairMor prop meetR reidxR w x y okW okX okY relF relG
triPairMorTot tp @w @x @y @okW @okX @okY @relF @relG =
    let hp = trFiber tp @(TriPair w (TriPair x y)) @(PairOk w (TriPair x y) okW (PairOk x y okX okY))
     in case (trReidxTot tp @(TriPair w (TriPair x y)) @(TriPair w x) @(PairOk w (TriPair x y) okW (PairOk x y okX okY)) @(PairOk w x okW okX) @(PairFRel w x y) @relF (pairFSetFun @w @x @y @okW @okX @okY), trReidxTot tp @(TriPair w (TriPair x y)) @(TriPair w y) @(PairOk w (TriPair x y) okW (PairOk x y okX okY)) @(PairOk w y okW okY) @(PairGRel w x y) @relG (pairGSetFun @w @x @y @okW @okX @okY)) of
            (MkSomeTriposPred @pf rF, MkSomeTriposPred @pg rG) ->
                case hpMeet hp (allOk @pf) (allOk @pg) of
                    MkSomeMeet _ mr _ -> MkSome3 (MkTriPairMorSpec rF rG mr)

-- | Pairing morphism @<f, g> : W -> X x Y@ in @Set[P]@.
triPairMor ::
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
        {x :: Type}
        {okX :: x -> Type}
        {eqX :: TPred prop (TriPair x x)}
        {y :: Type}
        {okY :: y -> Type}
        {eqY :: TPred prop (TriPair y y)}
        {eX :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {eY :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {eqXY :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {relF :: TPred prop (TriPair w x)}
        {relG :: TPred prop (TriPair w y)}
        {pf :: TPred prop (TriPair w (TriPair x y))}
        {pg :: TPred prop (TriPair w (TriPair x y))}
        {relP :: TPred prop (TriPair w (TriPair x y))}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMor prop ent meetR reidxR exR w okW eqW x okX eqX relF ->
    TriMor prop ent meetR reidxR exR w okW eqW y okY eqY relG ->
    TriProdEqSpec prop meetR reidxR x y okX okY eqX eqY eX eY eqXY ->
    TriPairMorSpec prop meetR reidxR w x y okW okX okY relF relG pf pg relP ->
    TriMor prop ent meetR reidxR exR w okW eqW (TriPair x y) (PairOk x y okX okY) eqXY relP
triPairMor tp morF morG prodSp@(MkTriProdEqSpec rPX rPY mrXY) (MkTriPairMorSpec rPF rPG mrP) =
    let hpP = trFiber tp @(TriPair w (TriPair x y)) @(PairOk w (TriPair x y) okW (PairOk x y okX okY))
        hpL = trFiber tp @(TriTriple w w (TriPair x y)) @(TripleOk w w (TriPair x y) okW okW (PairOk x y okX okY))
        hpR = trFiber tp @(TriTriple w (TriPair x y) (TriPair x y)) @(TripleOk w (TriPair x y) (TriPair x y) okW (PairOk x y okX okY) (PairOk x y okX okY))
        hpW = trFiber tp @w @okW
        hpWX = trFiber tp @(TriPair w x) @(PairOk w x okW okX)
        pF = pairFSetFun @w @x @y @okW @okX @okY
        pG = pairGSetFun @w @x @y @okW @okX @okY
        ppF = ppFstSetFun @x @y @okX @okY
        ppS = ppSndSetFun @x @y @okX @okY
        dfWP = diagFstSetFun @w @(TriPair x y) @okW @(PairOk x y okX okY)
        dsWP = diagSndSetFun @w @(TriPair x y) @okW @(PairOk x y okX okY)
        dfWX = diagFstSetFun @w @x @okW @okX
        dsWX = diagSndSetFun @w @x @okW @okX
        dsWY = diagSndSetFun @w @y @okW @okY
        p12L = proj12SetFun @w @w @(TriPair x y) @okW @okW @(PairOk x y okX okY)
        p13L = proj13SetFun @w @w @(TriPair x y) @okW @okW @(PairOk x y okX okY)
        p23L = proj23SetFun @w @w @(TriPair x y) @okW @okW @(PairOk x y okX okY)
        p12R = proj12SetFun @w @(TriPair x y) @(TriPair x y) @okW @(PairOk x y okX okY) @(PairOk x y okX okY)
        p13R = proj13SetFun @w @(TriPair x y) @(TriPair x y) @okW @(PairOk x y okX okY) @(PairOk x y okX okY)
        p23R = proj23SetFun @w @(TriPair x y) @(TriPair x y) @okW @(PairOk x y okX okY) @(PairOk x y okX okY)
        p12WWX = proj12SetFun @w @w @x @okW @okW @okX
        p13WWX = proj13SetFun @w @w @x @okW @okW @okX
        p23WWX = proj23SetFun @w @w @x @okW @okW @okX
        p12WWY = proj12SetFun @w @w @y @okW @okW @okY
        p13WWY = proj13SetFun @w @w @y @okW @okW @okY
        p23WWY = proj23SetFun @w @w @y @okW @okW @okY
        p12WXX = proj12SetFun @w @x @x @okW @okX @okX
        p13WXX = proj13SetFun @w @x @x @okW @okX @okX
        p23WXX = proj23SetFun @w @x @x @okW @okX @okX
        p12WYY = proj12SetFun @w @y @y @okW @okY @okY
        p13WYY = proj13SetFun @w @y @y @okW @okY @okY
        p23WYY = proj23SetFun @w @y @y @okW @okY @okY
        l3x :: SetFun (TriTriple w w (TriPair x y)) (TriTriple w w x) (TripleOk w w (TriPair x y) okW okW (PairOk x y okX okY)) (TripleOk w w x okW okW okX) (PairL3XRel w x y)
        l3x = MkSetFun (\(MkTripleOk ow1 ow2 (MkPairOk ox _)) -> MkSomeRelOut (MkTripleOk ow1 ow2 ox) MkPairL3XRel) (\_ MkPairL3XRel MkPairL3XRel -> Refl) (\(MkTripleOk ow1 ow2 (MkPairOk ox _)) MkPairL3XRel -> MkTripleOk ow1 ow2 ox)
        l3y :: SetFun (TriTriple w w (TriPair x y)) (TriTriple w w y) (TripleOk w w (TriPair x y) okW okW (PairOk x y okX okY)) (TripleOk w w y okW okW okY) (PairL3YRel w x y)
        l3y = MkSetFun (\(MkTripleOk ow1 ow2 (MkPairOk _ oy)) -> MkSomeRelOut (MkTripleOk ow1 ow2 oy) MkPairL3YRel) (\_ MkPairL3YRel MkPairL3YRel -> Refl) (\(MkTripleOk ow1 ow2 (MkPairOk _ oy)) MkPairL3YRel -> MkTripleOk ow1 ow2 oy)
        r3x :: SetFun (TriTriple w (TriPair x y) (TriPair x y)) (TriTriple w x x) (TripleOk w (TriPair x y) (TriPair x y) okW (PairOk x y okX okY) (PairOk x y okX okY)) (TripleOk w x x okW okX okX) (PairR3XRel w x y)
        r3x = MkSetFun (\(MkTripleOk ow (MkPairOk ox1 _) (MkPairOk ox2 _)) -> MkSomeRelOut (MkTripleOk ow ox1 ox2) MkPairR3XRel) (\_ MkPairR3XRel MkPairR3XRel -> Refl) (\(MkTripleOk ow (MkPairOk ox1 _) (MkPairOk ox2 _)) MkPairR3XRel -> MkTripleOk ow ox1 ox2)
        r3y :: SetFun (TriTriple w (TriPair x y) (TriPair x y)) (TriTriple w y y) (TripleOk w (TriPair x y) (TriPair x y) okW (PairOk x y okX okY) (PairOk x y okX okY)) (TripleOk w y y okW okY okY) (PairR3YRel w x y)
        r3y = MkSetFun (\(MkTripleOk ow (MkPairOk _ oy1) (MkPairOk _ oy2)) -> MkSomeRelOut (MkTripleOk ow oy1 oy2) MkPairR3YRel) (\_ MkPairR3YRel MkPairR3YRel -> Refl) (\(MkTripleOk ow (MkPairOk _ oy1) (MkPairOk _ oy2)) MkPairR3YRel -> MkTripleOk ow oy1 oy2)
        fstWX = fstSetFun @w @x @okW @okX
        fstWY = fstSetFun @w @y @okW @okY
        fstWP = fstSetFun @w @(TriPair x y) @okW @(PairOk x y okX okY)
     in MkTriMor
            { tmDom = tmDom morF
            , tmCod = triProdObj tp (tmCod morF) (tmCod morG) prodSp
            , tmStrictL = \rDf ->
                case trReidxTot tp @(TriPair w x) @(TriPair w w) @(PairOk w x okW okX) @(PairOk w w okW okW) @(DiagFstRel w x) @eqW dfWX of
                    MkSomeTriposPred @eqWW rDfWX ->
                        case trReidxTot tp @(TriPair w (TriPair x y)) @(TriPair w x) @(PairOk w (TriPair x y) okW (PairOk x y okX okY)) @(PairOk w x okW okX) @(PairFRel w x y) @eqWW pF of
                            MkSomeTriposPred rPFDf ->
                                hpTrans hpP (triMeetL tp mrP) (hpTrans hpP (trReidxMono tp pF rPF rPFDf (tmStrictL morF rDfWX)) (preBwd (triReidxCompExt tp pF dfWX dfWP (MkSetFunExtEq (\(MkPairOk _ (MkPairOk _ _)) MkDiagFstRel -> MkTriCompRel MkPairFRel MkDiagFstRel) (\_ (MkTriCompRel MkPairFRel MkDiagFstRel) -> MkDiagFstRel)) rDfWX rPFDf rDf)))
            , tmStrictR = \rDs ->
                case (trReidxTot tp @(TriPair w x) @(TriPair x x) @(PairOk w x okW okX) @(PairOk x x okX okX) @(DiagSndRel w x) @eqX dsWX, trReidxTot tp @(TriPair w y) @(TriPair y y) @(PairOk w y okW okY) @(PairOk y y okY okY) @(DiagSndRel w y) @eqY dsWY, trReidxTot tp @(TriPair w (TriPair x y)) @(TriPair (TriPair x y) (TriPair x y)) @(PairOk w (TriPair x y) okW (PairOk x y okX okY)) @(PairOk (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY)) @(DiagSndRel w (TriPair x y)) @eX dsWP, trReidxTot tp @(TriPair w (TriPair x y)) @(TriPair (TriPair x y) (TriPair x y)) @(PairOk w (TriPair x y) okW (PairOk x y okX okY)) @(PairOk (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY)) @(DiagSndRel w (TriPair x y)) @eY dsWP) of
                    (MkSomeTriposPred @eqXX rDsWX, MkSomeTriposPred @eqYY rDsWY, MkSomeTriposPred @dx rDX, MkSomeTriposPred @dy rDY) ->
                        case (trReidxTot tp @(TriPair w (TriPair x y)) @(TriPair w x) @(PairOk w (TriPair x y) okW (PairOk x y okX okY)) @(PairOk w x okW okX) @(PairFRel w x y) @eqXX pF, trReidxTot tp @(TriPair w (TriPair x y)) @(TriPair w y) @(PairOk w (TriPair x y) okW (PairOk x y okX okY)) @(PairOk w y okW okY) @(PairGRel w x y) @eqYY pG, hpMeet hpP (allOk @dx) (allOk @dy)) of
                            (MkSomeTriposPred rPFDs, MkSomeTriposPred rPGDs, MkSomeMeet _ mrD _) ->
                                let toX = hpTrans hpP (triMeetL tp mrP) (hpTrans hpP (trReidxMono tp pF rPF rPFDs (tmStrictR morF rDsWX)) (preFwd (triReidxSquare tp pF dsWX dsWP ppF (MkSetFunExtEq (\_ (MkTriCompRel MkPairFRel MkDiagSndRel) -> MkTriCompRel MkDiagSndRel MkPPFstRel) (\_ (MkTriCompRel MkDiagSndRel MkPPFstRel) -> MkTriCompRel MkPairFRel MkDiagSndRel)) rDsWX rPFDs rPX rDX)))
                                    toY = hpTrans hpP (triMeetR tp mrP) (hpTrans hpP (trReidxMono tp pG rPG rPGDs (tmStrictR morG rDsWY)) (preFwd (triReidxSquare tp pG dsWY dsWP ppS (MkSetFunExtEq (\_ (MkTriCompRel MkPairGRel MkDiagSndRel) -> MkTriCompRel MkDiagSndRel MkPPSndRel) (\_ (MkTriCompRel MkDiagSndRel MkPPSndRel) -> MkTriCompRel MkPairGRel MkDiagSndRel)) rDsWY rPGDs rPY rDY)))
                                 in hpTrans hpP (triMeetIntro tp mrD toX toY) (preBwd (triReidxMeetEq tp dsWP mrXY rDX rDY rDs mrD))
            , tmExtL = \rEx12 rP13 rP23 mr1 ->
                case (trReidxTot tp @(TriTriple w w (TriPair x y)) @(TriPair w (TriPair x y)) @(TripleOk w w (TriPair x y) okW okW (PairOk x y okX okY)) @(PairOk w (TriPair x y) okW (PairOk x y okX okY)) @(Proj13Rel w w (TriPair x y)) @pf p13L, trReidxTot tp @(TriTriple w w (TriPair x y)) @(TriPair w (TriPair x y)) @(TripleOk w w (TriPair x y) okW okW (PairOk x y okX okY)) @(PairOk w (TriPair x y) okW (PairOk x y okX okY)) @(Proj13Rel w w (TriPair x y)) @pg p13L, trReidxTot tp @(TriTriple w w (TriPair x y)) @(TriPair w (TriPair x y)) @(TripleOk w w (TriPair x y) okW okW (PairOk x y okX okY)) @(PairOk w (TriPair x y) okW (PairOk x y okX okY)) @(Proj23Rel w w (TriPair x y)) @pf p23L, trReidxTot tp @(TriTriple w w (TriPair x y)) @(TriPair w (TriPair x y)) @(TripleOk w w (TriPair x y) okW okW (PairOk x y okX okY)) @(PairOk w (TriPair x y) okW (PairOk x y okX okY)) @(Proj23Rel w w (TriPair x y)) @pg p23L) of
                    (MkSomeTriposPred @a13F rA13F, MkSomeTriposPred @a13G rA13G, MkSomeTriposPred @a23F rA23F, MkSomeTriposPred @a23G rA23G) ->
                        case (hpMeet hpL (allOk @a13F) (allOk @a13G), hpMeet hpL (allOk @a23F) (allOk @a23G)) of
                            (MkSomeMeet _ mrA13 _, MkSomeMeet _ mrA23 _) ->
                                let sideF =
                                        case (trReidxTot tp @(TriTriple w w x) @(TriPair w w) @(TripleOk w w x okW okW okX) @(PairOk w w okW okW) @(Proj12Rel w w x) @eqW p12WWX, trReidxTot tp @(TriTriple w w x) @(TriPair w x) @(TripleOk w w x okW okW okX) @(PairOk w x okW okX) @(Proj13Rel w w x) @relF p13WWX, trReidxTot tp @(TriTriple w w x) @(TriPair w x) @(TripleOk w w x okW okW okX) @(PairOk w x okW okX) @(Proj23Rel w w x) @relF p23WWX) of
                                            (MkSomeTriposPred @w12 rW12, MkSomeTriposPred @f13 rF13, MkSomeTriposPred @f23 rF23) ->
                                                case hpMeet (trFiber tp @(TriTriple w w x) @(TripleOk w w x okW okW okX)) (allOk @w12) (allOk @f13) of
                                                    MkSomeMeet @wm _ mrWM _ ->
                                                        case (trReidxTot tp @(TriTriple w w (TriPair x y)) @(TriTriple w w x) @(TripleOk w w (TriPair x y) okW okW (PairOk x y okX okY)) @(TripleOk w w x okW okW okX) @(PairL3XRel w x y) @w12 l3x, trReidxTot tp @(TriTriple w w (TriPair x y)) @(TriTriple w w x) @(TripleOk w w (TriPair x y) okW okW (PairOk x y okX okY)) @(TripleOk w w x okW okW okX) @(PairL3XRel w x y) @f13 l3x, trReidxTot tp @(TriTriple w w (TriPair x y)) @(TriTriple w w x) @(TripleOk w w (TriPair x y) okW okW (PairOk x y okX okY)) @(TripleOk w w x okW okW okX) @(PairL3XRel w x y) @f23 l3x, trReidxTot tp @(TriTriple w w (TriPair x y)) @(TriTriple w w x) @(TripleOk w w (TriPair x y) okW okW (PairOk x y okX okY)) @(TripleOk w w x okW okW okX) @(PairL3XRel w x y) @wm l3x) of
                                                            (MkSomeTriposPred @lw12 rLW12, MkSomeTriposPred @lf13 rLF13, MkSomeTriposPred rLF23, MkSomeTriposPred rLWM) ->
                                                                case hpMeet hpL (allOk @lw12) (allOk @lf13) of
                                                                    MkSomeMeet _ mrLW _ ->
                                                                        let g1 = hpTrans hpL (triMeetL tp mr1) (preFwd (triReidxCompExt tp l3x p12WWX p12L (MkSetFunExtEq (\(MkTripleOk _ _ (MkPairOk _ _)) MkProj12Rel -> MkTriCompRel MkPairL3XRel MkProj12Rel) (\_ (MkTriCompRel MkPairL3XRel MkProj12Rel) -> MkProj12Rel)) rW12 rLW12 rEx12))
                                                                            g2 = hpTrans hpL (triMeetR tp mr1) (hpTrans hpL (preFwd (triReidxMeetEq tp p13L mrP rA13F rA13G rP13 mrA13)) (hpTrans hpL (triMeetL tp mrA13) (preFwd (triReidxSquare tp p13L pF l3x p13WWX (MkSetFunExtEq (\_ (MkTriCompRel MkProj13Rel MkPairFRel) -> MkTriCompRel MkPairL3XRel MkProj13Rel) (\_ (MkTriCompRel MkPairL3XRel MkProj13Rel) -> MkTriCompRel MkProj13Rel MkPairFRel)) rPF rA13F rF13 rLF13))))
                                                                         in hpTrans hpL (hpTrans hpL (triMeetIntro tp mrLW g1 g2) (preBwd (triReidxMeetEq tp l3x mrWM rLW12 rLF13 rLWM mrLW))) (hpTrans hpL (trReidxMono tp l3x rLWM rLF23 (tmExtL morF rW12 rF13 rF23 mrWM)) (preBwd (triReidxSquare tp p23L pF l3x p23WWX (MkSetFunExtEq (\_ (MkTriCompRel MkProj23Rel MkPairFRel) -> MkTriCompRel MkPairL3XRel MkProj23Rel) (\_ (MkTriCompRel MkPairL3XRel MkProj23Rel) -> MkTriCompRel MkProj23Rel MkPairFRel)) rPF rA23F rF23 rLF23)))
                                    sideG =
                                        case (trReidxTot tp @(TriTriple w w y) @(TriPair w w) @(TripleOk w w y okW okW okY) @(PairOk w w okW okW) @(Proj12Rel w w y) @eqW p12WWY, trReidxTot tp @(TriTriple w w y) @(TriPair w y) @(TripleOk w w y okW okW okY) @(PairOk w y okW okY) @(Proj13Rel w w y) @relG p13WWY, trReidxTot tp @(TriTriple w w y) @(TriPair w y) @(TripleOk w w y okW okW okY) @(PairOk w y okW okY) @(Proj23Rel w w y) @relG p23WWY) of
                                            (MkSomeTriposPred @w12 rW12, MkSomeTriposPred @g13 rG13, MkSomeTriposPred @g23 rG23) ->
                                                case hpMeet (trFiber tp @(TriTriple w w y) @(TripleOk w w y okW okW okY)) (allOk @w12) (allOk @g13) of
                                                    MkSomeMeet @wm _ mrWM _ ->
                                                        case (trReidxTot tp @(TriTriple w w (TriPair x y)) @(TriTriple w w y) @(TripleOk w w (TriPair x y) okW okW (PairOk x y okX okY)) @(TripleOk w w y okW okW okY) @(PairL3YRel w x y) @w12 l3y, trReidxTot tp @(TriTriple w w (TriPair x y)) @(TriTriple w w y) @(TripleOk w w (TriPair x y) okW okW (PairOk x y okX okY)) @(TripleOk w w y okW okW okY) @(PairL3YRel w x y) @g13 l3y, trReidxTot tp @(TriTriple w w (TriPair x y)) @(TriTriple w w y) @(TripleOk w w (TriPair x y) okW okW (PairOk x y okX okY)) @(TripleOk w w y okW okW okY) @(PairL3YRel w x y) @g23 l3y, trReidxTot tp @(TriTriple w w (TriPair x y)) @(TriTriple w w y) @(TripleOk w w (TriPair x y) okW okW (PairOk x y okX okY)) @(TripleOk w w y okW okW okY) @(PairL3YRel w x y) @wm l3y) of
                                                            (MkSomeTriposPred @lw12 rLW12, MkSomeTriposPred @lg13 rLG13, MkSomeTriposPred rLG23, MkSomeTriposPred rLWM) ->
                                                                case hpMeet hpL (allOk @lw12) (allOk @lg13) of
                                                                    MkSomeMeet _ mrLW _ ->
                                                                        let g1 = hpTrans hpL (triMeetL tp mr1) (preFwd (triReidxCompExt tp l3y p12WWY p12L (MkSetFunExtEq (\(MkTripleOk _ _ (MkPairOk _ _)) MkProj12Rel -> MkTriCompRel MkPairL3YRel MkProj12Rel) (\_ (MkTriCompRel MkPairL3YRel MkProj12Rel) -> MkProj12Rel)) rW12 rLW12 rEx12))
                                                                            g2 = hpTrans hpL (triMeetR tp mr1) (hpTrans hpL (preFwd (triReidxMeetEq tp p13L mrP rA13F rA13G rP13 mrA13)) (hpTrans hpL (triMeetR tp mrA13) (preFwd (triReidxSquare tp p13L pG l3y p13WWY (MkSetFunExtEq (\_ (MkTriCompRel MkProj13Rel MkPairGRel) -> MkTriCompRel MkPairL3YRel MkProj13Rel) (\_ (MkTriCompRel MkPairL3YRel MkProj13Rel) -> MkTriCompRel MkProj13Rel MkPairGRel)) rPG rA13G rG13 rLG13))))
                                                                         in hpTrans hpL (hpTrans hpL (triMeetIntro tp mrLW g1 g2) (preBwd (triReidxMeetEq tp l3y mrWM rLW12 rLG13 rLWM mrLW))) (hpTrans hpL (trReidxMono tp l3y rLWM rLG23 (tmExtL morG rW12 rG13 rG23 mrWM)) (preBwd (triReidxSquare tp p23L pG l3y p23WWY (MkSetFunExtEq (\_ (MkTriCompRel MkProj23Rel MkPairGRel) -> MkTriCompRel MkPairL3YRel MkProj23Rel) (\_ (MkTriCompRel MkPairL3YRel MkProj23Rel) -> MkTriCompRel MkProj23Rel MkPairGRel)) rPG rA23G rG23 rLG23)))
                                 in hpTrans hpL (triMeetIntro tp mrA23 sideF sideG) (preBwd (triReidxMeetEq tp p23L mrP rA23F rA23G rP23 mrA23))
            , tmExtR = \rP12 rE23 rP13 mr1 ->
                case (trReidxTot tp @(TriTriple w (TriPair x y) (TriPair x y)) @(TriPair w (TriPair x y)) @(TripleOk w (TriPair x y) (TriPair x y) okW (PairOk x y okX okY) (PairOk x y okX okY)) @(PairOk w (TriPair x y) okW (PairOk x y okX okY)) @(Proj12Rel w (TriPair x y) (TriPair x y)) @pf p12R, trReidxTot tp @(TriTriple w (TriPair x y) (TriPair x y)) @(TriPair w (TriPair x y)) @(TripleOk w (TriPair x y) (TriPair x y) okW (PairOk x y okX okY) (PairOk x y okX okY)) @(PairOk w (TriPair x y) okW (PairOk x y okX okY)) @(Proj12Rel w (TriPair x y) (TriPair x y)) @pg p12R, trReidxTot tp @(TriTriple w (TriPair x y) (TriPair x y)) @(TriPair (TriPair x y) (TriPair x y)) @(TripleOk w (TriPair x y) (TriPair x y) okW (PairOk x y okX okY) (PairOk x y okX okY)) @(PairOk (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY)) @(Proj23Rel w (TriPair x y) (TriPair x y)) @eX p23R, trReidxTot tp @(TriTriple w (TriPair x y) (TriPair x y)) @(TriPair (TriPair x y) (TriPair x y)) @(TripleOk w (TriPair x y) (TriPair x y) okW (PairOk x y okX okY) (PairOk x y okX okY)) @(PairOk (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY)) @(Proj23Rel w (TriPair x y) (TriPair x y)) @eY p23R, trReidxTot tp @(TriTriple w (TriPair x y) (TriPair x y)) @(TriPair w (TriPair x y)) @(TripleOk w (TriPair x y) (TriPair x y) okW (PairOk x y okX okY) (PairOk x y okX okY)) @(PairOk w (TriPair x y) okW (PairOk x y okX okY)) @(Proj13Rel w (TriPair x y) (TriPair x y)) @pf p13R, trReidxTot tp @(TriTriple w (TriPair x y) (TriPair x y)) @(TriPair w (TriPair x y)) @(TripleOk w (TriPair x y) (TriPair x y) okW (PairOk x y okX okY) (PairOk x y okX okY)) @(PairOk w (TriPair x y) okW (PairOk x y okX okY)) @(Proj13Rel w (TriPair x y) (TriPair x y)) @pg p13R) of
                    (MkSomeTriposPred @a12F rA12F, MkSomeTriposPred @a12G rA12G, MkSomeTriposPred @a23X rA23X, MkSomeTriposPred @a23Y rA23Y, MkSomeTriposPred @a13F rA13F, MkSomeTriposPred @a13G rA13G) ->
                        case (hpMeet hpR (allOk @a12F) (allOk @a12G), hpMeet hpR (allOk @a23X) (allOk @a23Y), hpMeet hpR (allOk @a13F) (allOk @a13G)) of
                            (MkSomeMeet _ mrA12 _, MkSomeMeet _ mrA23 _, MkSomeMeet _ mrA13 _) ->
                                let sideF =
                                        case (trReidxTot tp @(TriTriple w x x) @(TriPair w x) @(TripleOk w x x okW okX okX) @(PairOk w x okW okX) @(Proj12Rel w x x) @relF p12WXX, trReidxTot tp @(TriTriple w x x) @(TriPair x x) @(TripleOk w x x okW okX okX) @(PairOk x x okX okX) @(Proj23Rel w x x) @eqX p23WXX, trReidxTot tp @(TriTriple w x x) @(TriPair w x) @(TripleOk w x x okW okX okX) @(PairOk w x okW okX) @(Proj13Rel w x x) @relF p13WXX) of
                                            (MkSomeTriposPred @f12 rF12, MkSomeTriposPred @x23 rX23, MkSomeTriposPred @f13 rF13) ->
                                                case hpMeet (trFiber tp @(TriTriple w x x) @(TripleOk w x x okW okX okX)) (allOk @f12) (allOk @x23) of
                                                    MkSomeMeet @fm _ mrFM _ ->
                                                        case (trReidxTot tp @(TriTriple w (TriPair x y) (TriPair x y)) @(TriTriple w x x) @(TripleOk w (TriPair x y) (TriPair x y) okW (PairOk x y okX okY) (PairOk x y okX okY)) @(TripleOk w x x okW okX okX) @(PairR3XRel w x y) @f12 r3x, trReidxTot tp @(TriTriple w (TriPair x y) (TriPair x y)) @(TriTriple w x x) @(TripleOk w (TriPair x y) (TriPair x y) okW (PairOk x y okX okY) (PairOk x y okX okY)) @(TripleOk w x x okW okX okX) @(PairR3XRel w x y) @x23 r3x, trReidxTot tp @(TriTriple w (TriPair x y) (TriPair x y)) @(TriTriple w x x) @(TripleOk w (TriPair x y) (TriPair x y) okW (PairOk x y okX okY) (PairOk x y okX okY)) @(TripleOk w x x okW okX okX) @(PairR3XRel w x y) @f13 r3x, trReidxTot tp @(TriTriple w (TriPair x y) (TriPair x y)) @(TriTriple w x x) @(TripleOk w (TriPair x y) (TriPair x y) okW (PairOk x y okX okY) (PairOk x y okX okY)) @(TripleOk w x x okW okX okX) @(PairR3XRel w x y) @fm r3x) of
                                                            (MkSomeTriposPred @rf12 rRF12, MkSomeTriposPred @rx23 rRX23, MkSomeTriposPred rRF13, MkSomeTriposPred rRFM) ->
                                                                case hpMeet hpR (allOk @rf12) (allOk @rx23) of
                                                                    MkSomeMeet _ mrRF _ ->
                                                                        let g1 = hpTrans hpR (triMeetL tp mr1) (hpTrans hpR (preFwd (triReidxMeetEq tp p12R mrP rA12F rA12G rP12 mrA12)) (hpTrans hpR (triMeetL tp mrA12) (preFwd (triReidxSquare tp p12R pF r3x p12WXX (MkSetFunExtEq (\(MkTripleOk _ (MkPairOk _ _) (MkPairOk _ _)) (MkTriCompRel MkProj12Rel MkPairFRel) -> MkTriCompRel MkPairR3XRel MkProj12Rel) (\_ (MkTriCompRel MkPairR3XRel MkProj12Rel) -> MkTriCompRel MkProj12Rel MkPairFRel)) rPF rA12F rF12 rRF12))))
                                                                            g2 = hpTrans hpR (triMeetR tp mr1) (hpTrans hpR (preFwd (triReidxMeetEq tp p23R mrXY rA23X rA23Y rE23 mrA23)) (hpTrans hpR (triMeetL tp mrA23) (preFwd (triReidxSquare tp p23R ppF r3x p23WXX (MkSetFunExtEq (\(MkTripleOk _ (MkPairOk _ _) (MkPairOk _ _)) (MkTriCompRel MkProj23Rel MkPPFstRel) -> MkTriCompRel MkPairR3XRel MkProj23Rel) (\_ (MkTriCompRel MkPairR3XRel MkProj23Rel) -> MkTriCompRel MkProj23Rel MkPPFstRel)) rPX rA23X rX23 rRX23))))
                                                                         in hpTrans hpR (hpTrans hpR (triMeetIntro tp mrRF g1 g2) (preBwd (triReidxMeetEq tp r3x mrFM rRF12 rRX23 rRFM mrRF))) (hpTrans hpR (trReidxMono tp r3x rRFM rRF13 (tmExtR morF rF12 rX23 rF13 mrFM)) (preBwd (triReidxSquare tp p13R pF r3x p13WXX (MkSetFunExtEq (\(MkTripleOk _ (MkPairOk _ _) (MkPairOk _ _)) (MkTriCompRel MkProj13Rel MkPairFRel) -> MkTriCompRel MkPairR3XRel MkProj13Rel) (\_ (MkTriCompRel MkPairR3XRel MkProj13Rel) -> MkTriCompRel MkProj13Rel MkPairFRel)) rPF rA13F rF13 rRF13)))
                                    sideG =
                                        case (trReidxTot tp @(TriTriple w y y) @(TriPair w y) @(TripleOk w y y okW okY okY) @(PairOk w y okW okY) @(Proj12Rel w y y) @relG p12WYY, trReidxTot tp @(TriTriple w y y) @(TriPair y y) @(TripleOk w y y okW okY okY) @(PairOk y y okY okY) @(Proj23Rel w y y) @eqY p23WYY, trReidxTot tp @(TriTriple w y y) @(TriPair w y) @(TripleOk w y y okW okY okY) @(PairOk w y okW okY) @(Proj13Rel w y y) @relG p13WYY) of
                                            (MkSomeTriposPred @g12 rG12, MkSomeTriposPred @y23 rY23, MkSomeTriposPred @g13 rG13) ->
                                                case hpMeet (trFiber tp @(TriTriple w y y) @(TripleOk w y y okW okY okY)) (allOk @g12) (allOk @y23) of
                                                    MkSomeMeet @gm _ mrGM _ ->
                                                        case (trReidxTot tp @(TriTriple w (TriPair x y) (TriPair x y)) @(TriTriple w y y) @(TripleOk w (TriPair x y) (TriPair x y) okW (PairOk x y okX okY) (PairOk x y okX okY)) @(TripleOk w y y okW okY okY) @(PairR3YRel w x y) @g12 r3y, trReidxTot tp @(TriTriple w (TriPair x y) (TriPair x y)) @(TriTriple w y y) @(TripleOk w (TriPair x y) (TriPair x y) okW (PairOk x y okX okY) (PairOk x y okX okY)) @(TripleOk w y y okW okY okY) @(PairR3YRel w x y) @y23 r3y, trReidxTot tp @(TriTriple w (TriPair x y) (TriPair x y)) @(TriTriple w y y) @(TripleOk w (TriPair x y) (TriPair x y) okW (PairOk x y okX okY) (PairOk x y okX okY)) @(TripleOk w y y okW okY okY) @(PairR3YRel w x y) @g13 r3y, trReidxTot tp @(TriTriple w (TriPair x y) (TriPair x y)) @(TriTriple w y y) @(TripleOk w (TriPair x y) (TriPair x y) okW (PairOk x y okX okY) (PairOk x y okX okY)) @(TripleOk w y y okW okY okY) @(PairR3YRel w x y) @gm r3y) of
                                                            (MkSomeTriposPred @rg12 rRG12, MkSomeTriposPred @ry23 rRY23, MkSomeTriposPred rRG13, MkSomeTriposPred rRGM) ->
                                                                case hpMeet hpR (allOk @rg12) (allOk @ry23) of
                                                                    MkSomeMeet _ mrRG _ ->
                                                                        let g1 = hpTrans hpR (triMeetL tp mr1) (hpTrans hpR (preFwd (triReidxMeetEq tp p12R mrP rA12F rA12G rP12 mrA12)) (hpTrans hpR (triMeetR tp mrA12) (preFwd (triReidxSquare tp p12R pG r3y p12WYY (MkSetFunExtEq (\(MkTripleOk _ (MkPairOk _ _) (MkPairOk _ _)) (MkTriCompRel MkProj12Rel MkPairGRel) -> MkTriCompRel MkPairR3YRel MkProj12Rel) (\_ (MkTriCompRel MkPairR3YRel MkProj12Rel) -> MkTriCompRel MkProj12Rel MkPairGRel)) rPG rA12G rG12 rRG12))))
                                                                            g2 = hpTrans hpR (triMeetR tp mr1) (hpTrans hpR (preFwd (triReidxMeetEq tp p23R mrXY rA23X rA23Y rE23 mrA23)) (hpTrans hpR (triMeetR tp mrA23) (preFwd (triReidxSquare tp p23R ppS r3y p23WYY (MkSetFunExtEq (\(MkTripleOk _ (MkPairOk _ _) (MkPairOk _ _)) (MkTriCompRel MkProj23Rel MkPPSndRel) -> MkTriCompRel MkPairR3YRel MkProj23Rel) (\_ (MkTriCompRel MkPairR3YRel MkProj23Rel) -> MkTriCompRel MkProj23Rel MkPPSndRel)) rPY rA23Y rY23 rRY23))))
                                                                         in hpTrans hpR (hpTrans hpR (triMeetIntro tp mrRG g1 g2) (preBwd (triReidxMeetEq tp r3y mrGM rRG12 rRY23 rRGM mrRG))) (hpTrans hpR (trReidxMono tp r3y rRGM rRG13 (tmExtR morG rG12 rY23 rG13 mrGM)) (preBwd (triReidxSquare tp p13R pG r3y p13WYY (MkSetFunExtEq (\(MkTripleOk _ (MkPairOk _ _) (MkPairOk _ _)) (MkTriCompRel MkProj13Rel MkPairGRel) -> MkTriCompRel MkPairR3YRel MkProj13Rel) (\_ (MkTriCompRel MkPairR3YRel MkProj13Rel) -> MkTriCompRel MkProj13Rel MkPairGRel)) rPG rA13G rG13 rRG13)))
                                 in hpTrans hpR (triMeetIntro tp mrA13 sideF sideG) (preBwd (triReidxMeetEq tp p13R mrP rA13F rA13G rP13 mrA13))
            , tmSingleVal = \rP12 rP13 rE23 mr1 ->
                case (trReidxTot tp @(TriTriple w (TriPair x y) (TriPair x y)) @(TriPair w (TriPair x y)) @(TripleOk w (TriPair x y) (TriPair x y) okW (PairOk x y okX okY) (PairOk x y okX okY)) @(PairOk w (TriPair x y) okW (PairOk x y okX okY)) @(Proj12Rel w (TriPair x y) (TriPair x y)) @pf p12R, trReidxTot tp @(TriTriple w (TriPair x y) (TriPair x y)) @(TriPair w (TriPair x y)) @(TripleOk w (TriPair x y) (TriPair x y) okW (PairOk x y okX okY) (PairOk x y okX okY)) @(PairOk w (TriPair x y) okW (PairOk x y okX okY)) @(Proj12Rel w (TriPair x y) (TriPair x y)) @pg p12R, trReidxTot tp @(TriTriple w (TriPair x y) (TriPair x y)) @(TriPair w (TriPair x y)) @(TripleOk w (TriPair x y) (TriPair x y) okW (PairOk x y okX okY) (PairOk x y okX okY)) @(PairOk w (TriPair x y) okW (PairOk x y okX okY)) @(Proj13Rel w (TriPair x y) (TriPair x y)) @pf p13R, trReidxTot tp @(TriTriple w (TriPair x y) (TriPair x y)) @(TriPair w (TriPair x y)) @(TripleOk w (TriPair x y) (TriPair x y) okW (PairOk x y okX okY) (PairOk x y okX okY)) @(PairOk w (TriPair x y) okW (PairOk x y okX okY)) @(Proj13Rel w (TriPair x y) (TriPair x y)) @pg p13R, trReidxTot tp @(TriTriple w (TriPair x y) (TriPair x y)) @(TriPair (TriPair x y) (TriPair x y)) @(TripleOk w (TriPair x y) (TriPair x y) okW (PairOk x y okX okY) (PairOk x y okX okY)) @(PairOk (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY)) @(Proj23Rel w (TriPair x y) (TriPair x y)) @eX p23R, trReidxTot tp @(TriTriple w (TriPair x y) (TriPair x y)) @(TriPair (TriPair x y) (TriPair x y)) @(TripleOk w (TriPair x y) (TriPair x y) okW (PairOk x y okX okY) (PairOk x y okX okY)) @(PairOk (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY)) @(Proj23Rel w (TriPair x y) (TriPair x y)) @eY p23R) of
                    (MkSomeTriposPred @a12F rA12F, MkSomeTriposPred @a12G rA12G, MkSomeTriposPred @a13F rA13F, MkSomeTriposPred @a13G rA13G, MkSomeTriposPred @a23X rA23X, MkSomeTriposPred @a23Y rA23Y) ->
                        case (hpMeet hpR (allOk @a12F) (allOk @a12G), hpMeet hpR (allOk @a13F) (allOk @a13G), hpMeet hpR (allOk @a23X) (allOk @a23Y)) of
                            (MkSomeMeet _ mrA12 _, MkSomeMeet _ mrA13 _, MkSomeMeet _ mrA23 _) ->
                                let sideX =
                                        case (trReidxTot tp @(TriTriple w x x) @(TriPair w x) @(TripleOk w x x okW okX okX) @(PairOk w x okW okX) @(Proj12Rel w x x) @relF p12WXX, trReidxTot tp @(TriTriple w x x) @(TriPair w x) @(TripleOk w x x okW okX okX) @(PairOk w x okW okX) @(Proj13Rel w x x) @relF p13WXX, trReidxTot tp @(TriTriple w x x) @(TriPair x x) @(TripleOk w x x okW okX okX) @(PairOk x x okX okX) @(Proj23Rel w x x) @eqX p23WXX) of
                                            (MkSomeTriposPred @f12 rF12, MkSomeTriposPred @f13 rF13, MkSomeTriposPred @x23 rX23) ->
                                                case hpMeet (trFiber tp @(TriTriple w x x) @(TripleOk w x x okW okX okX)) (allOk @f12) (allOk @f13) of
                                                    MkSomeMeet @fm _ mrFM _ ->
                                                        case (trReidxTot tp @(TriTriple w (TriPair x y) (TriPair x y)) @(TriTriple w x x) @(TripleOk w (TriPair x y) (TriPair x y) okW (PairOk x y okX okY) (PairOk x y okX okY)) @(TripleOk w x x okW okX okX) @(PairR3XRel w x y) @f12 r3x, trReidxTot tp @(TriTriple w (TriPair x y) (TriPair x y)) @(TriTriple w x x) @(TripleOk w (TriPair x y) (TriPair x y) okW (PairOk x y okX okY) (PairOk x y okX okY)) @(TripleOk w x x okW okX okX) @(PairR3XRel w x y) @f13 r3x, trReidxTot tp @(TriTriple w (TriPair x y) (TriPair x y)) @(TriTriple w x x) @(TripleOk w (TriPair x y) (TriPair x y) okW (PairOk x y okX okY) (PairOk x y okX okY)) @(TripleOk w x x okW okX okX) @(PairR3XRel w x y) @x23 r3x, trReidxTot tp @(TriTriple w (TriPair x y) (TriPair x y)) @(TriTriple w x x) @(TripleOk w (TriPair x y) (TriPair x y) okW (PairOk x y okX okY) (PairOk x y okX okY)) @(TripleOk w x x okW okX okX) @(PairR3XRel w x y) @fm r3x) of
                                                            (MkSomeTriposPred @rf12 rRF12, MkSomeTriposPred @rf13 rRF13, MkSomeTriposPred rRX23, MkSomeTriposPred rRFM) ->
                                                                case hpMeet hpR (allOk @rf12) (allOk @rf13) of
                                                                    MkSomeMeet _ mrRF _ ->
                                                                        let g1 = hpTrans hpR (triMeetL tp mr1) (hpTrans hpR (preFwd (triReidxMeetEq tp p12R mrP rA12F rA12G rP12 mrA12)) (hpTrans hpR (triMeetL tp mrA12) (preFwd (triReidxSquare tp p12R pF r3x p12WXX (MkSetFunExtEq (\(MkTripleOk _ (MkPairOk _ _) (MkPairOk _ _)) (MkTriCompRel MkProj12Rel MkPairFRel) -> MkTriCompRel MkPairR3XRel MkProj12Rel) (\_ (MkTriCompRel MkPairR3XRel MkProj12Rel) -> MkTriCompRel MkProj12Rel MkPairFRel)) rPF rA12F rF12 rRF12))))
                                                                            g2 = hpTrans hpR (triMeetR tp mr1) (hpTrans hpR (preFwd (triReidxMeetEq tp p13R mrP rA13F rA13G rP13 mrA13)) (hpTrans hpR (triMeetL tp mrA13) (preFwd (triReidxSquare tp p13R pF r3x p13WXX (MkSetFunExtEq (\(MkTripleOk _ (MkPairOk _ _) (MkPairOk _ _)) (MkTriCompRel MkProj13Rel MkPairFRel) -> MkTriCompRel MkPairR3XRel MkProj13Rel) (\_ (MkTriCompRel MkPairR3XRel MkProj13Rel) -> MkTriCompRel MkProj13Rel MkPairFRel)) rPF rA13F rF13 rRF13))))
                                                                         in hpTrans hpR (hpTrans hpR (triMeetIntro tp mrRF g1 g2) (preBwd (triReidxMeetEq tp r3x mrFM rRF12 rRF13 rRFM mrRF))) (hpTrans hpR (trReidxMono tp r3x rRFM rRX23 (tmSingleVal morF rF12 rF13 rX23 mrFM)) (preBwd (triReidxSquare tp p23R ppF r3x p23WXX (MkSetFunExtEq (\(MkTripleOk _ (MkPairOk _ _) (MkPairOk _ _)) (MkTriCompRel MkProj23Rel MkPPFstRel) -> MkTriCompRel MkPairR3XRel MkProj23Rel) (\_ (MkTriCompRel MkPairR3XRel MkProj23Rel) -> MkTriCompRel MkProj23Rel MkPPFstRel)) rPX rA23X rX23 rRX23)))
                                    sideY =
                                        case (trReidxTot tp @(TriTriple w y y) @(TriPair w y) @(TripleOk w y y okW okY okY) @(PairOk w y okW okY) @(Proj12Rel w y y) @relG p12WYY, trReidxTot tp @(TriTriple w y y) @(TriPair w y) @(TripleOk w y y okW okY okY) @(PairOk w y okW okY) @(Proj13Rel w y y) @relG p13WYY, trReidxTot tp @(TriTriple w y y) @(TriPair y y) @(TripleOk w y y okW okY okY) @(PairOk y y okY okY) @(Proj23Rel w y y) @eqY p23WYY) of
                                            (MkSomeTriposPred @g12 rG12, MkSomeTriposPred @g13 rG13, MkSomeTriposPred @y23 rY23) ->
                                                case hpMeet (trFiber tp @(TriTriple w y y) @(TripleOk w y y okW okY okY)) (allOk @g12) (allOk @g13) of
                                                    MkSomeMeet @gm _ mrGM _ ->
                                                        case (trReidxTot tp @(TriTriple w (TriPair x y) (TriPair x y)) @(TriTriple w y y) @(TripleOk w (TriPair x y) (TriPair x y) okW (PairOk x y okX okY) (PairOk x y okX okY)) @(TripleOk w y y okW okY okY) @(PairR3YRel w x y) @g12 r3y, trReidxTot tp @(TriTriple w (TriPair x y) (TriPair x y)) @(TriTriple w y y) @(TripleOk w (TriPair x y) (TriPair x y) okW (PairOk x y okX okY) (PairOk x y okX okY)) @(TripleOk w y y okW okY okY) @(PairR3YRel w x y) @g13 r3y, trReidxTot tp @(TriTriple w (TriPair x y) (TriPair x y)) @(TriTriple w y y) @(TripleOk w (TriPair x y) (TriPair x y) okW (PairOk x y okX okY) (PairOk x y okX okY)) @(TripleOk w y y okW okY okY) @(PairR3YRel w x y) @y23 r3y, trReidxTot tp @(TriTriple w (TriPair x y) (TriPair x y)) @(TriTriple w y y) @(TripleOk w (TriPair x y) (TriPair x y) okW (PairOk x y okX okY) (PairOk x y okX okY)) @(TripleOk w y y okW okY okY) @(PairR3YRel w x y) @gm r3y) of
                                                            (MkSomeTriposPred @rg12 rRG12, MkSomeTriposPred @rg13 rRG13, MkSomeTriposPred rRY23, MkSomeTriposPred rRGM) ->
                                                                case hpMeet hpR (allOk @rg12) (allOk @rg13) of
                                                                    MkSomeMeet _ mrRG _ ->
                                                                        let g1 = hpTrans hpR (triMeetL tp mr1) (hpTrans hpR (preFwd (triReidxMeetEq tp p12R mrP rA12F rA12G rP12 mrA12)) (hpTrans hpR (triMeetR tp mrA12) (preFwd (triReidxSquare tp p12R pG r3y p12WYY (MkSetFunExtEq (\(MkTripleOk _ (MkPairOk _ _) (MkPairOk _ _)) (MkTriCompRel MkProj12Rel MkPairGRel) -> MkTriCompRel MkPairR3YRel MkProj12Rel) (\_ (MkTriCompRel MkPairR3YRel MkProj12Rel) -> MkTriCompRel MkProj12Rel MkPairGRel)) rPG rA12G rG12 rRG12))))
                                                                            g2 = hpTrans hpR (triMeetR tp mr1) (hpTrans hpR (preFwd (triReidxMeetEq tp p13R mrP rA13F rA13G rP13 mrA13)) (hpTrans hpR (triMeetR tp mrA13) (preFwd (triReidxSquare tp p13R pG r3y p13WYY (MkSetFunExtEq (\(MkTripleOk _ (MkPairOk _ _) (MkPairOk _ _)) (MkTriCompRel MkProj13Rel MkPairGRel) -> MkTriCompRel MkPairR3YRel MkProj13Rel) (\_ (MkTriCompRel MkPairR3YRel MkProj13Rel) -> MkTriCompRel MkProj13Rel MkPairGRel)) rPG rA13G rG13 rRG13))))
                                                                         in hpTrans hpR (hpTrans hpR (triMeetIntro tp mrRG g1 g2) (preBwd (triReidxMeetEq tp r3y mrGM rRG12 rRG13 rRGM mrRG))) (hpTrans hpR (trReidxMono tp r3y rRGM rRY23 (tmSingleVal morG rG12 rG13 rY23 mrGM)) (preBwd (triReidxSquare tp p23R ppS r3y p23WYY (MkSetFunExtEq (\(MkTripleOk _ (MkPairOk _ _) (MkPairOk _ _)) (MkTriCompRel MkProj23Rel MkPPSndRel) -> MkTriCompRel MkPairR3YRel MkProj23Rel) (\_ (MkTriCompRel MkPairR3YRel MkProj23Rel) -> MkTriCompRel MkProj23Rel MkPPSndRel)) rPY rA23Y rY23 rRY23)))
                                 in hpTrans hpR (triMeetIntro tp mrA23 sideX sideY) (preBwd (triReidxMeetEq tp p23R mrXY rA23X rA23Y rE23 mrA23))
            , tmTotal = \rDiag rExP ->
                let pbFG :: SetPullback (TriPair w y) (TriPair w x) w (TriPair w (TriPair x y)) (PairOk w y okW okY) (PairOk w x okW okX) okW (PairOk w (TriPair x y) okW (PairOk x y okX okY)) (FstRel w y) (FstRel w x) (PairGRel w x y) (PairFRel w x y)
                    pbFG =
                        MkSetPullback
                            { spF = fstWY
                            , spG = fstWX
                            , spP1 = pG
                            , spP2 = pF
                            , spComm = \_ MkPairGRel MkPairFRel MkFstRel MkFstRel -> Refl
                            , spFill = \(MkPairOk ow oy) (MkPairOk _ ox) MkFstRel MkFstRel ->
                                MkSomePbWitness (MkPairOk ow (MkPairOk ox oy)) MkPairGRel MkPairFRel
                            }
                 in case (trExistsTot tp @(TriPair w x) @w @(PairOk w x okW okX) @okW @(FstRel w x) @relF fstWX, trExistsTot tp @(TriPair w y) @w @(PairOk w y okW okY) @okW @(FstRel w y) @relG fstWY) of
                        (MkSomeTriposPred @exF eF, MkSomeTriposPred @exG eG) ->
                            case (hpMeet hpW (allOk @exG) (allOk @exF), trReidxTot tp @(TriPair w x) @w @(PairOk w x okW okX) @okW @(FstRel w x) @exG fstWX, trExistsTot tp @(TriPair w (TriPair x y)) @(TriPair w x) @(PairOk w (TriPair x y) okW (PairOk x y okX okY)) @(PairOk w x okW okX) @(PairFRel w x y) @pg pF, trExistsTot tp @(TriPair w (TriPair x y)) @(TriPair w x) @(PairOk w (TriPair x y) okW (PairOk x y okX okY)) @(PairOk w x okW okX) @(PairFRel w x y) @relP pF) of
                                (MkSomeMeet _ mrExGF isMExGF, MkSomeTriposPred @fstExG rFstExG, MkSomeTriposPred @exPFG ePFG, MkSomeTriposPred @exPFP ePFP) ->
                                    case (hpMeet hpWX (allOk @fstExG) (allOk @relF), hpMeet hpWX (allOk @relF) (allOk @exPFG)) of
                                        (MkSomeMeet @mGFWX _ mrGFWX isMGFWX, MkSomeMeet _ mrFExPFG isMFExPFG) ->
                                            case (trExistsTot tp @(TriPair w x) @w @(PairOk w x okW okX) @okW @(FstRel w x) @mGFWX fstWX, trExistsTot tp @(TriPair w x) @w @(PairOk w x okW okX) @okW @(FstRel w x) @exPFP fstWX) of
                                                (MkSomeTriposPred eMGFWX, MkSomeTriposPred eFstExPFP) ->
                                                    let step1 = hpTrans hpW (triMeetIntro tp mrExGF (tmTotal morG rDiag eG) (tmTotal morF rDiag eF)) (preBwd (triposFrobenius tp fstWX rFstExG isMGFWX eMGFWX eF isMExGF))
                                                        inner = hpTrans hpWX (triMeetIntro tp mrFExPFG (triMeetR tp mrGFWX) (hpTrans hpWX (triMeetL tp mrGFWX) (preBwd (trBCExists tp pbFG rPG ePFG eG rFstExG)))) (preBwd (triposFrobenius tp pF rPF (hpMeetSpec hpP mrP) ePFP ePFG isMFExPFG))
                                                        eqC = triExistsCompExt tp pF fstWX fstWP (MkSetFunExtEq (\(MkPairOk _ (MkPairOk _ _)) MkFstRel -> MkTriCompRel MkPairFRel MkFstRel) (\_ (MkTriCompRel MkPairFRel MkFstRel) -> MkFstRel)) ePFP eFstExPFP rExP
                                                     in hpTrans hpW step1 (hpTrans hpW (triposExistsMono tp fstWX eMGFWX eFstExPFP inner) (preBwd eqC))
            }

-- | Product beta law 1: @fst . <f, g> <=> f@.
triProdBeta1 ::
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
        {x :: Type}
        {okX :: x -> Type}
        {eqX :: TPred prop (TriPair x x)}
        {y :: Type}
        {okY :: y -> Type}
        {eqY :: TPred prop (TriPair y y)}
        {eX :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {eY :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {eqXY :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {fx :: TPred prop (TriPair (TriPair x y) x)}
        {fy :: TPred prop (TriPair (TriPair x y) x)}
        {relFst :: TPred prop (TriPair (TriPair x y) x)}
        {relF :: TPred prop (TriPair w x)}
        {relG :: TPred prop (TriPair w y)}
        {pf :: TPred prop (TriPair w (TriPair x y))}
        {pg :: TPred prop (TriPair w (TriPair x y))}
        {relP :: TPred prop (TriPair w (TriPair x y))}
        {c12 :: TPred prop (TriTriple w (TriPair x y) x)}
        {c23 :: TPred prop (TriTriple w (TriPair x y) x)}
        {cm :: TPred prop (TriTriple w (TriPair x y) x)}
        {relComp :: TPred prop (TriPair w x)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMor prop ent meetR reidxR exR w okW eqW x okX eqX relF ->
    TriMor prop ent meetR reidxR exR w okW eqW y okY eqY relG ->
    TriProdEqSpec prop meetR reidxR x y okX okY eqX eqY eX eY eqXY ->
    TriFstSpec prop meetR reidxR x y okX okY eqX eqY fx fy relFst ->
    TriPairMorSpec prop meetR reidxR w x y okW okX okY relF relG pf pg relP ->
    TriCompSpec prop meetR reidxR exR w (TriPair x y) x okW (PairOk x y okX okY) okX relP relFst c12 c23 cm relComp ->
    TriMorEq prop ent w okW x okX relComp relF
triProdBeta1 tp morF morG prodSp fstSp@(MkTriFstSpec rFX _ mrF) pairSp@(MkTriPairMorSpec rPF _ mrP) compSp@(MkTriCompSpec r12 r23 mrC e13) =
    let hp3 = trFiber tp @(TriTriple w (TriPair x y) x) @(TripleOk w (TriPair x y) x okW (PairOk x y okX okY) okX)
        p12 = proj12SetFun @w @(TriPair x y) @x @okW @(PairOk x y okX okY) @okX
        p23 = proj23SetFun @w @(TriPair x y) @x @okW @(PairOk x y okX okY) @okX
        p13 = proj13SetFun @w @(TriPair x y) @x @okW @(PairOk x y okX okY) @okX
        pF = pairFSetFun @w @x @y @okW @okX @okY
        pFX = pFstXSetFun @x @y @okX @okY
        p12WXX = proj12SetFun @w @x @x @okW @okX @okX
        p23WXX = proj23SetFun @w @x @x @okW @okX @okX
        p13WXX = proj13SetFun @w @x @x @okW @okX @okX
        b3x :: SetFun (TriTriple w (TriPair x y) x) (TriTriple w x x) (TripleOk w (TriPair x y) x okW (PairOk x y okX okY) okX) (TripleOk w x x okW okX okX) (BetaFstXRel w x y)
        b3x = MkSetFun (\(MkTripleOk ow (MkPairOk ox1 _) ox2) -> MkSomeRelOut (MkTripleOk ow ox1 ox2) MkBetaFstXRel) (\_ MkBetaFstXRel MkBetaFstXRel -> Refl) (\(MkTripleOk ow (MkPairOk ox1 _) ox2) MkBetaFstXRel -> MkTripleOk ow ox1 ox2)
        compMor = compTriMor tp (triFstMor tp (tmCod morF) (tmCod morG) prodSp fstSp) (triPairMor tp morF morG prodSp pairSp) compSp
     in case (trReidxTot tp @(TriTriple w (TriPair x y) x) @(TriPair w x) @(TripleOk w (TriPair x y) x okW (PairOk x y okX okY) okX) @(PairOk w x okW okX) @(Proj13Rel w (TriPair x y) x) @relF p13, trReidxTot tp @(TriTriple w (TriPair x y) x) @(TriPair w (TriPair x y)) @(TripleOk w (TriPair x y) x okW (PairOk x y okX okY) okX) @(PairOk w (TriPair x y) okW (PairOk x y okX okY)) @(Proj12Rel w (TriPair x y) x) @pf p12, trReidxTot tp @(TriTriple w (TriPair x y) x) @(TriPair w (TriPair x y)) @(TripleOk w (TriPair x y) x okW (PairOk x y okX okY) okX) @(PairOk w (TriPair x y) okW (PairOk x y okX okY)) @(Proj12Rel w (TriPair x y) x) @pg p12, trReidxTot tp @(TriTriple w (TriPair x y) x) @(TriPair (TriPair x y) x) @(TripleOk w (TriPair x y) x okW (PairOk x y okX okY) okX) @(PairOk (TriPair x y) x (PairOk x y okX okY) okX) @(Proj23Rel w (TriPair x y) x) @fx p23, trReidxTot tp @(TriTriple w (TriPair x y) x) @(TriPair (TriPair x y) x) @(TripleOk w (TriPair x y) x okW (PairOk x y okX okY) okX) @(PairOk (TriPair x y) x (PairOk x y okX okY) okX) @(Proj23Rel w (TriPair x y) x) @fy p23) of
            (MkSomeTriposPred rF13, MkSomeTriposPred @a12F rA12F, MkSomeTriposPred @a12G rA12G, MkSomeTriposPred @a23X rA23X, MkSomeTriposPred @a23Y rA23Y) ->
                case (hpMeet hp3 (allOk @a12F) (allOk @a12G), hpMeet hp3 (allOk @a23X) (allOk @a23Y), trReidxTot tp @(TriTriple w x x) @(TriPair w x) @(TripleOk w x x okW okX okX) @(PairOk w x okW okX) @(Proj12Rel w x x) @relF p12WXX, trReidxTot tp @(TriTriple w x x) @(TriPair x x) @(TripleOk w x x okW okX okX) @(PairOk x x okX okX) @(Proj23Rel w x x) @eqX p23WXX, trReidxTot tp @(TriTriple w x x) @(TriPair w x) @(TripleOk w x x okW okX okX) @(PairOk w x okW okX) @(Proj13Rel w x x) @relF p13WXX) of
                    (MkSomeMeet _ mrA12 _, MkSomeMeet _ mrA23 _, MkSomeTriposPred @f12 rW12, MkSomeTriposPred @x23 rX23, MkSomeTriposPred @f13 rW13) ->
                        case hpMeet (trFiber tp @(TriTriple w x x) @(TripleOk w x x okW okX okX)) (allOk @f12) (allOk @x23) of
                            MkSomeMeet @wm _ mrWM _ ->
                                case (trReidxTot tp @(TriTriple w (TriPair x y) x) @(TriTriple w x x) @(TripleOk w (TriPair x y) x okW (PairOk x y okX okY) okX) @(TripleOk w x x okW okX okX) @(BetaFstXRel w x y) @f12 b3x, trReidxTot tp @(TriTriple w (TriPair x y) x) @(TriTriple w x x) @(TripleOk w (TriPair x y) x okW (PairOk x y okX okY) okX) @(TripleOk w x x okW okX okX) @(BetaFstXRel w x y) @x23 b3x, trReidxTot tp @(TriTriple w (TriPair x y) x) @(TriTriple w x x) @(TripleOk w (TriPair x y) x okW (PairOk x y okX okY) okX) @(TripleOk w x x okW okX okX) @(BetaFstXRel w x y) @f13 b3x, trReidxTot tp @(TriTriple w (TriPair x y) x) @(TriTriple w x x) @(TripleOk w (TriPair x y) x okW (PairOk x y okX okY) okX) @(TripleOk w x x okW okX okX) @(BetaFstXRel w x y) @wm b3x) of
                                    (MkSomeTriposPred @bf12 rBF12, MkSomeTriposPred @bx23 rBX23, MkSomeTriposPred rBF13, MkSomeTriposPred rBM) ->
                                        case hpMeet hp3 (allOk @bf12) (allOk @bx23) of
                                            MkSomeMeet _ mrB _ ->
                                                let g1 = hpTrans hp3 (triMeetL tp mrC) (hpTrans hp3 (preFwd (triReidxMeetEq tp p12 mrP rA12F rA12G r12 mrA12)) (hpTrans hp3 (triMeetL tp mrA12) (preFwd (triReidxSquare tp p12 pF b3x p12WXX (MkSetFunExtEq (\_ (MkTriCompRel MkProj12Rel MkPairFRel) -> MkTriCompRel MkBetaFstXRel MkProj12Rel) (\_ (MkTriCompRel MkBetaFstXRel MkProj12Rel) -> MkTriCompRel MkProj12Rel MkPairFRel)) rPF rA12F rW12 rBF12))))
                                                    g2 = hpTrans hp3 (triMeetR tp mrC) (hpTrans hp3 (preFwd (triReidxMeetEq tp p23 mrF rA23X rA23Y r23 mrA23)) (hpTrans hp3 (triMeetL tp mrA23) (preFwd (triReidxSquare tp p23 pFX b3x p23WXX (MkSetFunExtEq (\_ (MkTriCompRel MkProj23Rel MkPFstXRel) -> MkTriCompRel MkBetaFstXRel MkProj23Rel) (\_ (MkTriCompRel MkBetaFstXRel MkProj23Rel) -> MkTriCompRel MkProj23Rel MkPFstXRel)) rFX rA23X rX23 rBX23))))
                                                    body = hpTrans hp3 (hpTrans hp3 (triMeetIntro tp mrB g1 g2) (preBwd (triReidxMeetEq tp b3x mrWM rBF12 rBX23 rBM mrB))) (hpTrans hp3 (trReidxMono tp b3x rBM rBF13 (tmExtR morF rW12 rX23 rW13 mrWM)) (preBwd (triReidxCompExt tp b3x p13WXX p13 (MkSetFunExtEq (\(MkTripleOk _ (MkPairOk _ _) _) MkProj13Rel -> MkTriCompRel MkBetaFstXRel MkProj13Rel) (\_ (MkTriCompRel MkBetaFstXRel MkProj13Rel) -> MkProj13Rel)) rW13 rBF13 rF13)))
                                                 in triMorEqFromLeft tp compMor morF (trExistsAdjBwd tp p13 e13 rF13 body)

-- | Product beta law 2: @snd . <f, g> <=> g@.
triProdBeta2 ::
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
        {x :: Type}
        {okX :: x -> Type}
        {eqX :: TPred prop (TriPair x x)}
        {y :: Type}
        {okY :: y -> Type}
        {eqY :: TPred prop (TriPair y y)}
        {eX :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {eY :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {eqXY :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {sx :: TPred prop (TriPair (TriPair x y) y)}
        {sy :: TPred prop (TriPair (TriPair x y) y)}
        {relSnd :: TPred prop (TriPair (TriPair x y) y)}
        {relF :: TPred prop (TriPair w x)}
        {relG :: TPred prop (TriPair w y)}
        {pf :: TPred prop (TriPair w (TriPair x y))}
        {pg :: TPred prop (TriPair w (TriPair x y))}
        {relP :: TPred prop (TriPair w (TriPair x y))}
        {c12 :: TPred prop (TriTriple w (TriPair x y) y)}
        {c23 :: TPred prop (TriTriple w (TriPair x y) y)}
        {cm :: TPred prop (TriTriple w (TriPair x y) y)}
        {relComp :: TPred prop (TriPair w y)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMor prop ent meetR reidxR exR w okW eqW x okX eqX relF ->
    TriMor prop ent meetR reidxR exR w okW eqW y okY eqY relG ->
    TriProdEqSpec prop meetR reidxR x y okX okY eqX eqY eX eY eqXY ->
    TriSndSpec prop meetR reidxR x y okX okY eqX eqY sx sy relSnd ->
    TriPairMorSpec prop meetR reidxR w x y okW okX okY relF relG pf pg relP ->
    TriCompSpec prop meetR reidxR exR w (TriPair x y) y okW (PairOk x y okX okY) okY relP relSnd c12 c23 cm relComp ->
    TriMorEq prop ent w okW y okY relComp relG
triProdBeta2 tp morF morG prodSp sndSp@(MkTriSndSpec _ rSY mrS) pairSp@(MkTriPairMorSpec _ rPG mrP) compSp@(MkTriCompSpec r12 r23 mrC e13) =
    let hp3 = trFiber tp @(TriTriple w (TriPair x y) y) @(TripleOk w (TriPair x y) y okW (PairOk x y okX okY) okY)
        p12 = proj12SetFun @w @(TriPair x y) @y @okW @(PairOk x y okX okY) @okY
        p23 = proj23SetFun @w @(TriPair x y) @y @okW @(PairOk x y okX okY) @okY
        p13 = proj13SetFun @w @(TriPair x y) @y @okW @(PairOk x y okX okY) @okY
        pG = pairGSetFun @w @x @y @okW @okX @okY
        pSY = pSndYSetFun @x @y @okX @okY
        p12WYY = proj12SetFun @w @y @y @okW @okY @okY
        p23WYY = proj23SetFun @w @y @y @okW @okY @okY
        p13WYY = proj13SetFun @w @y @y @okW @okY @okY
        b3y :: SetFun (TriTriple w (TriPair x y) y) (TriTriple w y y) (TripleOk w (TriPair x y) y okW (PairOk x y okX okY) okY) (TripleOk w y y okW okY okY) (BetaSndYRel w x y)
        b3y = MkSetFun (\(MkTripleOk ow (MkPairOk _ oy1) oy2) -> MkSomeRelOut (MkTripleOk ow oy1 oy2) MkBetaSndYRel) (\_ MkBetaSndYRel MkBetaSndYRel -> Refl) (\(MkTripleOk ow (MkPairOk _ oy1) oy2) MkBetaSndYRel -> MkTripleOk ow oy1 oy2)
        compMor = compTriMor tp (triSndMor tp (tmCod morF) (tmCod morG) prodSp sndSp) (triPairMor tp morF morG prodSp pairSp) compSp
     in case (trReidxTot tp @(TriTriple w (TriPair x y) y) @(TriPair w y) @(TripleOk w (TriPair x y) y okW (PairOk x y okX okY) okY) @(PairOk w y okW okY) @(Proj13Rel w (TriPair x y) y) @relG p13, trReidxTot tp @(TriTriple w (TriPair x y) y) @(TriPair w (TriPair x y)) @(TripleOk w (TriPair x y) y okW (PairOk x y okX okY) okY) @(PairOk w (TriPair x y) okW (PairOk x y okX okY)) @(Proj12Rel w (TriPair x y) y) @pf p12, trReidxTot tp @(TriTriple w (TriPair x y) y) @(TriPair w (TriPair x y)) @(TripleOk w (TriPair x y) y okW (PairOk x y okX okY) okY) @(PairOk w (TriPair x y) okW (PairOk x y okX okY)) @(Proj12Rel w (TriPair x y) y) @pg p12, trReidxTot tp @(TriTriple w (TriPair x y) y) @(TriPair (TriPair x y) y) @(TripleOk w (TriPair x y) y okW (PairOk x y okX okY) okY) @(PairOk (TriPair x y) y (PairOk x y okX okY) okY) @(Proj23Rel w (TriPair x y) y) @sx p23, trReidxTot tp @(TriTriple w (TriPair x y) y) @(TriPair (TriPair x y) y) @(TripleOk w (TriPair x y) y okW (PairOk x y okX okY) okY) @(PairOk (TriPair x y) y (PairOk x y okX okY) okY) @(Proj23Rel w (TriPair x y) y) @sy p23) of
            (MkSomeTriposPred rG13, MkSomeTriposPred @a12F rA12F, MkSomeTriposPred @a12G rA12G, MkSomeTriposPred @a23X rA23X, MkSomeTriposPred @a23Y rA23Y) ->
                case (hpMeet hp3 (allOk @a12F) (allOk @a12G), hpMeet hp3 (allOk @a23X) (allOk @a23Y), trReidxTot tp @(TriTriple w y y) @(TriPair w y) @(TripleOk w y y okW okY okY) @(PairOk w y okW okY) @(Proj12Rel w y y) @relG p12WYY, trReidxTot tp @(TriTriple w y y) @(TriPair y y) @(TripleOk w y y okW okY okY) @(PairOk y y okY okY) @(Proj23Rel w y y) @eqY p23WYY, trReidxTot tp @(TriTriple w y y) @(TriPair w y) @(TripleOk w y y okW okY okY) @(PairOk w y okW okY) @(Proj13Rel w y y) @relG p13WYY) of
                    (MkSomeMeet _ mrA12 _, MkSomeMeet _ mrA23 _, MkSomeTriposPred @g12 rW12, MkSomeTriposPred @y23 rY23, MkSomeTriposPred @g13 rW13) ->
                        case hpMeet (trFiber tp @(TriTriple w y y) @(TripleOk w y y okW okY okY)) (allOk @g12) (allOk @y23) of
                            MkSomeMeet @wm _ mrWM _ ->
                                case (trReidxTot tp @(TriTriple w (TriPair x y) y) @(TriTriple w y y) @(TripleOk w (TriPair x y) y okW (PairOk x y okX okY) okY) @(TripleOk w y y okW okY okY) @(BetaSndYRel w x y) @g12 b3y, trReidxTot tp @(TriTriple w (TriPair x y) y) @(TriTriple w y y) @(TripleOk w (TriPair x y) y okW (PairOk x y okX okY) okY) @(TripleOk w y y okW okY okY) @(BetaSndYRel w x y) @y23 b3y, trReidxTot tp @(TriTriple w (TriPair x y) y) @(TriTriple w y y) @(TripleOk w (TriPair x y) y okW (PairOk x y okX okY) okY) @(TripleOk w y y okW okY okY) @(BetaSndYRel w x y) @g13 b3y, trReidxTot tp @(TriTriple w (TriPair x y) y) @(TriTriple w y y) @(TripleOk w (TriPair x y) y okW (PairOk x y okX okY) okY) @(TripleOk w y y okW okY okY) @(BetaSndYRel w x y) @wm b3y) of
                                    (MkSomeTriposPred @bg12 rBG12, MkSomeTriposPred @by23 rBY23, MkSomeTriposPred rBG13, MkSomeTriposPred rBM) ->
                                        case hpMeet hp3 (allOk @bg12) (allOk @by23) of
                                            MkSomeMeet _ mrB _ ->
                                                let g1 = hpTrans hp3 (triMeetL tp mrC) (hpTrans hp3 (preFwd (triReidxMeetEq tp p12 mrP rA12F rA12G r12 mrA12)) (hpTrans hp3 (triMeetR tp mrA12) (preFwd (triReidxSquare tp p12 pG b3y p12WYY (MkSetFunExtEq (\_ (MkTriCompRel MkProj12Rel MkPairGRel) -> MkTriCompRel MkBetaSndYRel MkProj12Rel) (\_ (MkTriCompRel MkBetaSndYRel MkProj12Rel) -> MkTriCompRel MkProj12Rel MkPairGRel)) rPG rA12G rW12 rBG12))))
                                                    g2 = hpTrans hp3 (triMeetR tp mrC) (hpTrans hp3 (preFwd (triReidxMeetEq tp p23 mrS rA23X rA23Y r23 mrA23)) (hpTrans hp3 (triMeetR tp mrA23) (preFwd (triReidxSquare tp p23 pSY b3y p23WYY (MkSetFunExtEq (\_ (MkTriCompRel MkProj23Rel MkPSndYRel) -> MkTriCompRel MkBetaSndYRel MkProj23Rel) (\_ (MkTriCompRel MkBetaSndYRel MkProj23Rel) -> MkTriCompRel MkProj23Rel MkPSndYRel)) rSY rA23Y rY23 rBY23))))
                                                    body = hpTrans hp3 (hpTrans hp3 (triMeetIntro tp mrB g1 g2) (preBwd (triReidxMeetEq tp b3y mrWM rBG12 rBY23 rBM mrB))) (hpTrans hp3 (trReidxMono tp b3y rBM rBG13 (tmExtR morG rW12 rY23 rW13 mrWM)) (preBwd (triReidxCompExt tp b3y p13WYY p13 (MkSetFunExtEq (\(MkTripleOk _ (MkPairOk _ _) _) MkProj13Rel -> MkTriCompRel MkBetaSndYRel MkProj13Rel) (\_ (MkTriCompRel MkBetaSndYRel MkProj13Rel) -> MkProj13Rel)) rW13 rBG13 rG13)))
                                                 in triMorEqFromLeft tp compMor morG (trExistsAdjBwd tp p13 e13 rG13 body)

-- | Product uniqueness law: if @fst . h <=> f@ and @snd . h <=> g@, then @h <=> <f, g>@.
triProdUnique ::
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
        {x :: Type}
        {okX :: x -> Type}
        {eqX :: TPred prop (TriPair x x)}
        {y :: Type}
        {okY :: y -> Type}
        {eqY :: TPred prop (TriPair y y)}
        {eX :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {eY :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {eqXY :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {fx :: TPred prop (TriPair (TriPair x y) x)}
        {fy :: TPred prop (TriPair (TriPair x y) x)}
        {relFst :: TPred prop (TriPair (TriPair x y) x)}
        {sx :: TPred prop (TriPair (TriPair x y) y)}
        {sy :: TPred prop (TriPair (TriPair x y) y)}
        {relSnd :: TPred prop (TriPair (TriPair x y) y)}
        {relF :: TPred prop (TriPair w x)}
        {relG :: TPred prop (TriPair w y)}
        {pf :: TPred prop (TriPair w (TriPair x y))}
        {pg :: TPred prop (TriPair w (TriPair x y))}
        {relP :: TPred prop (TriPair w (TriPair x y))}
        {relH :: TPred prop (TriPair w (TriPair x y))}
        {f12 :: TPred prop (TriTriple w (TriPair x y) x)}
        {f23 :: TPred prop (TriTriple w (TriPair x y) x)}
        {fm :: TPred prop (TriTriple w (TriPair x y) x)}
        {fstH :: TPred prop (TriPair w x)}
        {s12 :: TPred prop (TriTriple w (TriPair x y) y)}
        {s23 :: TPred prop (TriTriple w (TriPair x y) y)}
        {sm :: TPred prop (TriTriple w (TriPair x y) y)}
        {sndH :: TPred prop (TriPair w y)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMor prop ent meetR reidxR exR w okW eqW x okX eqX relF ->
    TriMor prop ent meetR reidxR exR w okW eqW y okY eqY relG ->
    TriProdEqSpec prop meetR reidxR x y okX okY eqX eqY eX eY eqXY ->
    TriFstSpec prop meetR reidxR x y okX okY eqX eqY fx fy relFst ->
    TriSndSpec prop meetR reidxR x y okX okY eqX eqY sx sy relSnd ->
    TriPairMorSpec prop meetR reidxR w x y okW okX okY relF relG pf pg relP ->
    TriMor prop ent meetR reidxR exR w okW eqW (TriPair x y) (PairOk x y okX okY) eqXY relH ->
    TriCompSpec prop meetR reidxR exR w (TriPair x y) x okW (PairOk x y okX okY) okX relH relFst f12 f23 fm fstH ->
    TriCompSpec prop meetR reidxR exR w (TriPair x y) y okW (PairOk x y okX okY) okY relH relSnd s12 s23 sm sndH ->
    TriMorEq prop ent w okW x okX fstH relF ->
    TriMorEq prop ent w okW y okY sndH relG ->
    TriMorEq prop ent w okW (TriPair x y) (PairOk x y okX okY) relH relP
triProdUnique tp morF morG prodSp@(MkTriProdEqSpec rPX rPY mrXY) (MkTriFstSpec rFX rFY mrF) (MkTriSndSpec rSX rSY mrS) pairSp@(MkTriPairMorSpec rPF rPG mrP) morH (MkTriCompSpec rH12F rF23 mrHF eHF) (MkTriCompSpec rH12S rS23 mrHS eHS) eq1 eq2 =
    let hpP = trFiber tp @(TriPair w (TriPair x y)) @(PairOk w (TriPair x y) okW (PairOk x y okX okY))
        hpWX = trFiber tp @(TriPair w x) @(PairOk w x okW okX)
        hpWY = trFiber tp @(TriPair w y) @(PairOk w y okW okY)
        dsWP = diagSndSetFun @w @(TriPair x y) @okW @(PairOk x y okX okY)
        pF = pairFSetFun @w @x @y @okW @okX @okY
        pG = pairGSetFun @w @x @y @okW @okX @okY
        ppF = ppFstSetFun @x @y @okX @okY
        ppS = ppSndSetFun @x @y @okX @okY
        pFX = pFstXSetFun @x @y @okX @okY
        pFY = pFstYSetFun @x @y @okX @okY
        pSX = pSndXSetFun @x @y @okX @okY
        pSY = pSndYSetFun @x @y @okX @okY
        idP = idSetFun @(TriPair w (TriPair x y)) @(PairOk w (TriPair x y) okW (PairOk x y okX okY))
        p12F = proj12SetFun @w @(TriPair x y) @x @okW @(PairOk x y okX okY) @okX
        p23F = proj23SetFun @w @(TriPair x y) @x @okW @(PairOk x y okX okY) @okX
        p13F = proj13SetFun @w @(TriPair x y) @x @okW @(PairOk x y okX okY) @okX
        p12S = proj12SetFun @w @(TriPair x y) @y @okW @(PairOk x y okX okY) @okY
        p23S = proj23SetFun @w @(TriPair x y) @y @okW @(PairOk x y okX okY) @okY
        p13S = proj13SetFun @w @(TriPair x y) @y @okW @(PairOk x y okX okY) @okY
        secF :: SetFun (TriPair w (TriPair x y)) (TriTriple w (TriPair x y) x) (PairOk w (TriPair x y) okW (PairOk x y okX okY)) (TripleOk w (TriPair x y) x okW (PairOk x y okX okY) okX) (UniqFstSecRel w x y)
        secF = MkSetFun (\(MkPairOk ow (MkPairOk ox oy)) -> MkSomeRelOut (MkTripleOk ow (MkPairOk ox oy) ox) MkUniqFstSecRel) (\_ MkUniqFstSecRel MkUniqFstSecRel -> Refl) (\(MkPairOk ow (MkPairOk ox oy)) MkUniqFstSecRel -> MkTripleOk ow (MkPairOk ox oy) ox)
        secF23 :: SetFun (TriPair w (TriPair x y)) (TriPair (TriPair x y) x) (PairOk w (TriPair x y) okW (PairOk x y okX okY)) (PairOk (TriPair x y) x (PairOk x y okX okY) okX) (UniqFst23Rel w x y)
        secF23 = MkSetFun (\(MkPairOk _ (MkPairOk ox oy)) -> MkSomeRelOut (MkPairOk (MkPairOk ox oy) ox) MkUniqFst23Rel) (\_ MkUniqFst23Rel MkUniqFst23Rel -> Refl) (\(MkPairOk _ (MkPairOk ox oy)) MkUniqFst23Rel -> MkPairOk (MkPairOk ox oy) ox)
        secS :: SetFun (TriPair w (TriPair x y)) (TriTriple w (TriPair x y) y) (PairOk w (TriPair x y) okW (PairOk x y okX okY)) (TripleOk w (TriPair x y) y okW (PairOk x y okX okY) okY) (UniqSndSecRel w x y)
        secS = MkSetFun (\(MkPairOk ow (MkPairOk ox oy)) -> MkSomeRelOut (MkTripleOk ow (MkPairOk ox oy) oy) MkUniqSndSecRel) (\_ MkUniqSndSecRel MkUniqSndSecRel -> Refl) (\(MkPairOk ow (MkPairOk ox oy)) MkUniqSndSecRel -> MkTripleOk ow (MkPairOk ox oy) oy)
        secS23 :: SetFun (TriPair w (TriPair x y)) (TriPair (TriPair x y) y) (PairOk w (TriPair x y) okW (PairOk x y okX okY)) (PairOk (TriPair x y) y (PairOk x y okX okY) okY) (UniqSnd23Rel w x y)
        secS23 = MkSetFun (\(MkPairOk _ (MkPairOk ox oy)) -> MkSomeRelOut (MkPairOk (MkPairOk ox oy) oy) MkUniqSnd23Rel) (\_ MkUniqSnd23Rel MkUniqSnd23Rel -> Refl) (\(MkPairOk _ (MkPairOk ox oy)) MkUniqSnd23Rel -> MkPairOk (MkPairOk ox oy) oy)
        pMor = triPairMor tp morF morG prodSp pairSp
     in case (trReidxTot tp @(TriPair w (TriPair x y)) @(TriPair (TriPair x y) (TriPair x y)) @(PairOk w (TriPair x y) okW (PairOk x y okX okY)) @(PairOk (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY)) @(DiagSndRel w (TriPair x y)) @eqXY dsWP, trReidxTot tp @(TriPair w (TriPair x y)) @(TriPair (TriPair x y) (TriPair x y)) @(PairOk w (TriPair x y) okW (PairOk x y okX okY)) @(PairOk (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY)) @(DiagSndRel w (TriPair x y)) @eX dsWP, trReidxTot tp @(TriPair w (TriPair x y)) @(TriPair (TriPair x y) (TriPair x y)) @(PairOk w (TriPair x y) okW (PairOk x y okX okY)) @(PairOk (TriPair x y) (TriPair x y) (PairOk x y okX okY) (PairOk x y okX okY)) @(DiagSndRel w (TriPair x y)) @eY dsWP, trReidxTot tp @(TriPair w (TriPair x y)) @(TriPair w (TriPair x y)) @(PairOk w (TriPair x y) okW (PairOk x y okX okY)) @(PairOk w (TriPair x y) okW (PairOk x y okX okY)) @(IdRel (TriPair w (TriPair x y))) @relH idP) of
            (MkSomeTriposPred rDsH, MkSomeTriposPred @dx rDX, MkSomeTriposPred @dy rDY, MkSomeTriposPred rIdH) ->
                case hpMeet hpP (allOk @dx) (allOk @dy) of
                    MkSomeMeet _ mrD _ ->
                        let getXY = hpTrans hpP (tmStrictR morH rDsH) (preFwd (triReidxMeetEq tp dsWP mrXY rDX rDY rDsH mrD))
                            toPF =
                                case (trReidxTot tp @(TriPair w (TriPair x y)) @(TriTriple w (TriPair x y) x) @(PairOk w (TriPair x y) okW (PairOk x y okX okY)) @(TripleOk w (TriPair x y) x okW (PairOk x y okX okY) okX) @(UniqFstSecRel w x y) @f12 secF, trReidxTot tp @(TriPair w (TriPair x y)) @(TriTriple w (TriPair x y) x) @(PairOk w (TriPair x y) okW (PairOk x y okX okY)) @(TripleOk w (TriPair x y) x okW (PairOk x y okX okY) okX) @(UniqFstSecRel w x y) @f23 secF, trReidxTot tp @(TriPair w (TriPair x y)) @(TriTriple w (TriPair x y) x) @(PairOk w (TriPair x y) okW (PairOk x y okX okY)) @(TripleOk w (TriPair x y) x okW (PairOk x y okX okY) okX) @(UniqFstSecRel w x y) @fm secF, trReidxTot tp @(TriTriple w (TriPair x y) x) @(TriPair w x) @(TripleOk w (TriPair x y) x okW (PairOk x y okX okY) okX) @(PairOk w x okW okX) @(Proj13Rel w (TriPair x y) x) @fstH p13F, trReidxTot tp @(TriPair w (TriPair x y)) @(TriPair w x) @(PairOk w (TriPair x y) okW (PairOk x y okX okY)) @(PairOk w x okW okX) @(PairFRel w x y) @fstH pF) of
                                    (MkSomeTriposPred @sf12 rSF12, MkSomeTriposPred @sf23 rSF23, MkSomeTriposPred rSFM, MkSomeTriposPred @p13FstH rP13FstH, MkSomeTriposPred rPFstH) ->
                                        case (hpMeet hpP (allOk @sf12) (allOk @sf23), trReidxTot tp @(TriPair w (TriPair x y)) @(TriTriple w (TriPair x y) x) @(PairOk w (TriPair x y) okW (PairOk x y okX okY)) @(TripleOk w (TriPair x y) x okW (PairOk x y okX okY) okX) @(UniqFstSecRel w x y) @p13FstH secF, trReidxTot tp @(TriPair w (TriPair x y)) @(TriPair (TriPair x y) x) @(PairOk w (TriPair x y) okW (PairOk x y okX okY)) @(PairOk (TriPair x y) x (PairOk x y okX okY) okX) @(UniqFst23Rel w x y) @fx secF23, trReidxTot tp @(TriPair w (TriPair x y)) @(TriPair (TriPair x y) x) @(PairOk w (TriPair x y) okW (PairOk x y okX okY)) @(PairOk (TriPair x y) x (PairOk x y okX okY) okX) @(UniqFst23Rel w x y) @fy secF23, trReidxTot tp @(TriPair w (TriPair x y)) @(TriPair (TriPair x y) x) @(PairOk w (TriPair x y) okW (PairOk x y okX okY)) @(PairOk (TriPair x y) x (PairOk x y okX okY) okX) @(UniqFst23Rel w x y) @relFst secF23) of
                                            (MkSomeMeet _ mrSF _, MkSomeTriposPred rSecP13, MkSomeTriposPred @uFX rUFX, MkSomeTriposPred @uFY rUFY, MkSomeTriposPred rUFst) ->
                                                case hpMeet hpP (allOk @uFX) (allOk @uFY) of
                                                    MkSomeMeet _ mrUF _ ->
                                                        let to12 = hpTrans hpP (preBwd (trReidxId tp rIdH)) (preFwd (triReidxCompExt tp secF p12F idP (MkSetFunExtEq (\(MkPairOk _ (MkPairOk _ _)) MkIdRel -> MkTriCompRel MkUniqFstSecRel MkProj12Rel) (\_ (MkTriCompRel MkUniqFstSecRel MkProj12Rel) -> MkIdRel)) rH12F rSF12 rIdH))
                                                            toUFX = hpTrans hpP getXY (hpTrans hpP (triMeetL tp mrD) (preFwd (triReidxSquare tp dsWP ppF secF23 pFX (MkSetFunExtEq (\_ (MkTriCompRel MkDiagSndRel MkPPFstRel) -> MkTriCompRel MkUniqFst23Rel MkPFstXRel) (\_ (MkTriCompRel MkUniqFst23Rel MkPFstXRel) -> MkTriCompRel MkDiagSndRel MkPPFstRel)) rPX rDX rFX rUFX)))
                                                            toUFY = hpTrans hpP getXY (hpTrans hpP (triMeetR tp mrD) (preFwd (triReidxSquare tp dsWP ppS secF23 pFY (MkSetFunExtEq (\_ (MkTriCompRel MkDiagSndRel MkPPSndRel) -> MkTriCompRel MkUniqFst23Rel MkPFstYRel) (\_ (MkTriCompRel MkUniqFst23Rel MkPFstYRel) -> MkTriCompRel MkDiagSndRel MkPPSndRel)) rPY rDY rFY rUFY)))
                                                            to23 = hpTrans hpP (hpTrans hpP (triMeetIntro tp mrUF toUFX toUFY) (preBwd (triReidxMeetEq tp secF23 mrF rUFX rUFY rUFst mrUF))) (preFwd (triReidxCompExt tp secF p23F secF23 (MkSetFunExtEq (\(MkPairOk _ (MkPairOk _ _)) MkUniqFst23Rel -> MkTriCompRel MkUniqFstSecRel MkProj23Rel) (\_ (MkTriCompRel MkUniqFstSecRel MkProj23Rel) -> MkUniqFst23Rel)) rF23 rSF23 rUFst))
                                                            toFM = hpTrans hpP (triMeetIntro tp mrSF to12 to23) (preBwd (triReidxMeetEq tp secF mrHF rSF12 rSF23 rSFM mrSF))
                                                            toP13 = trReidxMono tp secF rSFM rSecP13 (trExistsAdjFwd tp p13F eHF rP13FstH (hpRefl hpWX MkAllOk))
                                                            toFstH = preBwd (triReidxCompExt tp secF p13F pF (MkSetFunExtEq (\(MkPairOk _ (MkPairOk _ _)) MkPairFRel -> MkTriCompRel MkUniqFstSecRel MkProj13Rel) (\_ (MkTriCompRel MkUniqFstSecRel MkProj13Rel) -> MkPairFRel)) rP13FstH rSecP13 rPFstH)
                                                         in hpTrans hpP toFM (hpTrans hpP toP13 (hpTrans hpP toFstH (trReidxMono tp pF rPFstH rPF (preFwd eq1))))
                            toPG =
                                case (trReidxTot tp @(TriPair w (TriPair x y)) @(TriTriple w (TriPair x y) y) @(PairOk w (TriPair x y) okW (PairOk x y okX okY)) @(TripleOk w (TriPair x y) y okW (PairOk x y okX okY) okY) @(UniqSndSecRel w x y) @s12 secS, trReidxTot tp @(TriPair w (TriPair x y)) @(TriTriple w (TriPair x y) y) @(PairOk w (TriPair x y) okW (PairOk x y okX okY)) @(TripleOk w (TriPair x y) y okW (PairOk x y okX okY) okY) @(UniqSndSecRel w x y) @s23 secS, trReidxTot tp @(TriPair w (TriPair x y)) @(TriTriple w (TriPair x y) y) @(PairOk w (TriPair x y) okW (PairOk x y okX okY)) @(TripleOk w (TriPair x y) y okW (PairOk x y okX okY) okY) @(UniqSndSecRel w x y) @sm secS, trReidxTot tp @(TriTriple w (TriPair x y) y) @(TriPair w y) @(TripleOk w (TriPair x y) y okW (PairOk x y okX okY) okY) @(PairOk w y okW okY) @(Proj13Rel w (TriPair x y) y) @sndH p13S, trReidxTot tp @(TriPair w (TriPair x y)) @(TriPair w y) @(PairOk w (TriPair x y) okW (PairOk x y okX okY)) @(PairOk w y okW okY) @(PairGRel w x y) @sndH pG) of
                                    (MkSomeTriposPred @ss12 rSS12, MkSomeTriposPred @ss23 rSS23, MkSomeTriposPred rSSM, MkSomeTriposPred @p13SndH rP13SndH, MkSomeTriposPred rPSndH) ->
                                        case (hpMeet hpP (allOk @ss12) (allOk @ss23), trReidxTot tp @(TriPair w (TriPair x y)) @(TriTriple w (TriPair x y) y) @(PairOk w (TriPair x y) okW (PairOk x y okX okY)) @(TripleOk w (TriPair x y) y okW (PairOk x y okX okY) okY) @(UniqSndSecRel w x y) @p13SndH secS, trReidxTot tp @(TriPair w (TriPair x y)) @(TriPair (TriPair x y) y) @(PairOk w (TriPair x y) okW (PairOk x y okX okY)) @(PairOk (TriPair x y) y (PairOk x y okX okY) okY) @(UniqSnd23Rel w x y) @sx secS23, trReidxTot tp @(TriPair w (TriPair x y)) @(TriPair (TriPair x y) y) @(PairOk w (TriPair x y) okW (PairOk x y okX okY)) @(PairOk (TriPair x y) y (PairOk x y okX okY) okY) @(UniqSnd23Rel w x y) @sy secS23, trReidxTot tp @(TriPair w (TriPair x y)) @(TriPair (TriPair x y) y) @(PairOk w (TriPair x y) okW (PairOk x y okX okY)) @(PairOk (TriPair x y) y (PairOk x y okX okY) okY) @(UniqSnd23Rel w x y) @relSnd secS23) of
                                            (MkSomeMeet _ mrSS _, MkSomeTriposPred rSecP13, MkSomeTriposPred @uSX rUSX, MkSomeTriposPred @uSY rUSY, MkSomeTriposPred rUSnd) ->
                                                case hpMeet hpP (allOk @uSX) (allOk @uSY) of
                                                    MkSomeMeet _ mrUS _ ->
                                                        let to12 = hpTrans hpP (preBwd (trReidxId tp rIdH)) (preFwd (triReidxCompExt tp secS p12S idP (MkSetFunExtEq (\(MkPairOk _ (MkPairOk _ _)) MkIdRel -> MkTriCompRel MkUniqSndSecRel MkProj12Rel) (\_ (MkTriCompRel MkUniqSndSecRel MkProj12Rel) -> MkIdRel)) rH12S rSS12 rIdH))
                                                            toUSX = hpTrans hpP getXY (hpTrans hpP (triMeetL tp mrD) (preFwd (triReidxSquare tp dsWP ppF secS23 pSX (MkSetFunExtEq (\_ (MkTriCompRel MkDiagSndRel MkPPFstRel) -> MkTriCompRel MkUniqSnd23Rel MkPSndXRel) (\_ (MkTriCompRel MkUniqSnd23Rel MkPSndXRel) -> MkTriCompRel MkDiagSndRel MkPPFstRel)) rPX rDX rSX rUSX)))
                                                            toUSY = hpTrans hpP getXY (hpTrans hpP (triMeetR tp mrD) (preFwd (triReidxSquare tp dsWP ppS secS23 pSY (MkSetFunExtEq (\_ (MkTriCompRel MkDiagSndRel MkPPSndRel) -> MkTriCompRel MkUniqSnd23Rel MkPSndYRel) (\_ (MkTriCompRel MkUniqSnd23Rel MkPSndYRel) -> MkTriCompRel MkDiagSndRel MkPPSndRel)) rPY rDY rSY rUSY)))
                                                            to23 = hpTrans hpP (hpTrans hpP (triMeetIntro tp mrUS toUSX toUSY) (preBwd (triReidxMeetEq tp secS23 mrS rUSX rUSY rUSnd mrUS))) (preFwd (triReidxCompExt tp secS p23S secS23 (MkSetFunExtEq (\(MkPairOk _ (MkPairOk _ _)) MkUniqSnd23Rel -> MkTriCompRel MkUniqSndSecRel MkProj23Rel) (\_ (MkTriCompRel MkUniqSndSecRel MkProj23Rel) -> MkUniqSnd23Rel)) rS23 rSS23 rUSnd))
                                                            toSM = hpTrans hpP (triMeetIntro tp mrSS to12 to23) (preBwd (triReidxMeetEq tp secS mrHS rSS12 rSS23 rSSM mrSS))
                                                            toP13 = trReidxMono tp secS rSSM rSecP13 (trExistsAdjFwd tp p13S eHS rP13SndH (hpRefl hpWY MkAllOk))
                                                            toSndH = preBwd (triReidxCompExt tp secS p13S pG (MkSetFunExtEq (\(MkPairOk _ (MkPairOk _ _)) MkPairGRel -> MkTriCompRel MkUniqSndSecRel MkProj13Rel) (\_ (MkTriCompRel MkUniqSndSecRel MkProj13Rel) -> MkPairGRel)) rP13SndH rSecP13 rPSndH)
                                                         in hpTrans hpP toSM (hpTrans hpP toP13 (hpTrans hpP toSndH (trReidxMono tp pG rPSndH rPG (preFwd eq2))))
                         in triMorEqFromLeft tp morH pMor (triMeetIntro tp mrP toPF toPG)

-- ---------------------------------------------------------------------------
-- 6. Finite limits: equalizers
-- ---------------------------------------------------------------------------

-- | First-order specification of the equalizer PER @eqE(x1, x2) = eqX(x1, x2) /\ exists_y (f(x1, y) /\ g(x1, y))@.
type TriEqObjSpec ::
    forall (prop :: Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type) ->
    forall (x :: Type) (y :: Type) ->
    (x -> Type) ->
    (y -> Type) ->
    TPred prop (TriPair x x) ->
    TPred prop (TriPair x y) ->
    TPred prop (TriPair x y) ->
    TPred prop (TriPair x y) ->
    TPred prop x ->
    TPred prop (TriPair x x) ->
    TPred prop (TriPair x x) ->
    Type
data TriEqObjSpec prop meetR reidxR exR x y okX okY eqX relF relG fgMeet exEq eqDom eqE where
    MkTriEqObjSpec ::
        forall
            {prop :: Type}
            {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
            {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
            {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
            {x :: Type}
            {y :: Type}
            {okX :: x -> Type}
            {okY :: y -> Type}
            {eqX :: TPred prop (TriPair x x)}
            {relF :: TPred prop (TriPair x y)}
            {relG :: TPred prop (TriPair x y)}
            {fgMeet :: TPred prop (TriPair x y)}
            {exEq :: TPred prop x}
            {eqDom :: TPred prop (TriPair x x)}
            {eqE :: TPred prop (TriPair x x)}.
        meetR (TriPair x y) (PairOk x y okX okY) relF relG fgMeet ->
        exR (TriPair x y) x (PairOk x y okX okY) okX (FstRel x y) fgMeet exEq ->
        reidxR (TriPair x x) x (PairOk x x okX okX) okX (FstRel x x) exEq eqDom ->
        meetR (TriPair x x) (PairOk x x okX okX) eqX eqDom eqE ->
        TriEqObjSpec prop meetR reidxR exR x y okX okY eqX relF relG fgMeet exEq eqDom eqE

-- | Strictly positive existential package for an equalizer PER.
type SomeTriEqObj ::
    forall (prop :: Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type) ->
    forall (x :: Type) (y :: Type) ->
    (x -> Type) ->
    (y -> Type) ->
    TPred prop (TriPair x x) ->
    TPred prop (TriPair x y) ->
    TPred prop (TriPair x y) ->
    Type
type SomeTriEqObj prop meetR reidxR exR x y okX okY eqX relF relG =
    Some4
        (TPred prop (TriPair x y))
        (TPred prop x)
        (TPred prop (TriPair x x))
        (TPred prop (TriPair x x))
        (TriEqObjSpec prop meetR reidxR exR x y okX okY eqX relF relG)

-- | Build an equalizer PER specification for parallel morphisms @f, g : X -> Y@.
triEqObjTot ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    forall
        (x :: Type)
        (y :: Type)
        (okX :: x -> Type)
        (okY :: y -> Type)
        (eqX :: TPred prop (TriPair x x))
        (relF :: TPred prop (TriPair x y))
        (relG :: TPred prop (TriPair x y)).
    SomeTriEqObj prop meetR reidxR exR x y okX okY eqX relF relG
triEqObjTot tp @x @y @okX @okY @eqX @relF @relG =
    let hpXY = trFiber tp @(TriPair x y) @(PairOk x y okX okY)
        hpXX = trFiber tp @(TriPair x x) @(PairOk x x okX okX)
     in case hpMeet hpXY (allOk @relF) (allOk @relG) of
            MkSomeMeet @fgMeet _ mrFG _ ->
                case trExistsTot tp @(TriPair x y) @x @(PairOk x y okX okY) @okX @(FstRel x y) @fgMeet (fstSetFun @x @y @okX @okY) of
                    MkSomeTriposPred @exEq eEq ->
                        case trReidxTot tp @(TriPair x x) @x @(PairOk x x okX okX) @okX @(FstRel x x) @exEq (fstSetFun @x @x @okX @okX) of
                            MkSomeTriposPred @eqDom rDom ->
                                case hpMeet hpXX (allOk @eqX) (allOk @eqDom) of
                                    MkSomeMeet _ mrE _ -> MkSome4 (MkTriEqObjSpec mrFG eEq rDom mrE)

-- | Equalizer object @Eq(f, g)@ in @Set[P]@.
triEqObj ::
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
        {relG :: TPred prop (TriPair x y)}
        {fgMeet :: TPred prop (TriPair x y)}
        {exEq :: TPred prop x}
        {eqDom :: TPred prop (TriPair x x)}
        {eqE :: TPred prop (TriPair x x)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMor prop ent meetR reidxR exR x okX eqX y okY eqY relF ->
    TriMor prop ent meetR reidxR exR x okX eqX y okY eqY relG ->
    TriEqObjSpec prop meetR reidxR exR x y okX okY eqX relF relG fgMeet exEq eqDom eqE ->
    TriObj prop ent meetR reidxR x okX eqE
triEqObj tp morF morG (MkTriEqObjSpec mrFG eEq rDom mrE) =
    let objX = tmDom morF
        hpXX = trFiber tp @(TriPair x x) @(PairOk x x okX okX)
        hpXXY = trFiber tp @(TriTriple x x y) @(TripleOk x x y okX okX okY)
        hpXXX = trFiber tp @(TriTriple x x x) @(TripleOk x x x okX okX okX)
        hpX = trFiber tp @x @okX
        swX = swapSetFun @x @x @okX @okX
        fstXX = fstSetFun @x @x @okX @okX
        sndXX = sndSetFun @x @x @okX @okX
        fstXY = fstSetFun @x @y @okX @okY
        p12XXY = proj12SetFun @x @x @y @okX @okX @okY
        p13XXY = proj13SetFun @x @x @y @okX @okX @okY
        p23XXY = proj23SetFun @x @x @y @okX @okX @okY
        p12XXX = proj12SetFun @x @x @x @okX @okX @okX
        p23XXX = proj23SetFun @x @x @x @okX @okX @okX
        p13XXX = proj13SetFun @x @x @x @okX @okX @okX
        pbDom = fstFstPullback @x @y @x @okX @okY @okX
     in MkTriObj
            { toSym = \rSw ->
                case (trReidxTot tp @(TriPair x x) @(TriPair x x) @(PairOk x x okX okX) @(PairOk x x okX okX) @(SwapRel x x) @eqX swX, trReidxTot tp @(TriPair x x) @(TriPair x x) @(PairOk x x okX okX) @(PairOk x x okX okX) @(SwapRel x x) @eqDom swX, trReidxTot tp @(TriPair x x) @x @(PairOk x x okX okX) @okX @(SndRel x x) @exEq sndXX) of
                    (MkSomeTriposPred @swEqX rSwEqX, MkSomeTriposPred @swDom rSwDom, MkSomeTriposPred @sndEx rSndEx) ->
                        case (hpMeet hpXX (allOk @swEqX) (allOk @swDom), trReidxTot tp @(TriTriple x x y) @(TriPair x y) @(TripleOk x x y okX okX okY) @(PairOk x y okX okY) @(Proj13Rel x x y) @fgMeet p13XXY, trReidxTot tp @(TriTriple x x y) @(TriPair x x) @(TripleOk x x y okX okX okY) @(PairOk x x okX okX) @(Proj12Rel x x y) @eqX p12XXY, trReidxTot tp @(TriTriple x x y) @(TriPair x x) @(TripleOk x x y okX okX okY) @(PairOk x x okX okX) @(Proj12Rel x x y) @swDom p12XXY) of
                            (MkSomeMeet _ mrSw _, MkSomeTriposPred @p13FG rP13FG, MkSomeTriposPred @p12EqX rP12EqX, MkSomeTriposPred rP12SwDom) ->
                                case (trExistsTot tp @(TriTriple x x y) @(TriPair x x) @(TripleOk x x y okX okX okY) @(PairOk x x okX okX) @(Proj12Rel x x y) @p13FG p12XXY, hpMeet hpXXY (allOk @p12EqX) (allOk @p13FG)) of
                                    (MkSomeTriposPred @exP12 rExP12, MkSomeMeet @m3 _ mr3 isM3) ->
                                        case (trExistsTot tp @(TriTriple x x y) @(TriPair x x) @(TripleOk x x y okX okX okY) @(PairOk x x okX okX) @(Proj12Rel x x y) @m3 p12XXY, hpMeet hpXX (allOk @eqX) (allOk @exP12)) of
                                            (MkSomeTriposPred eM3, MkSomeMeet _ mrEqEx isMEqEx) ->
                                                let toFrob =
                                                        hpTrans
                                                            hpXX
                                                            (triMeetCong tp mrE mrEqEx (hpRefl hpXX MkAllOk) (preBwd (trBCExists tp pbDom rP13FG rExP12 eEq rDom)))
                                                            (preBwd (triposFrobenius tp p12XXY rP12EqX isM3 eM3 rExP12 isMEqEx))
                                                    body =
                                                        case (trReidxTot tp @(TriTriple x x y) @(TriPair x y) @(TripleOk x x y okX okX okY) @(PairOk x y okX okY) @(Proj13Rel x x y) @relF p13XXY, trReidxTot tp @(TriTriple x x y) @(TriPair x y) @(TripleOk x x y okX okX okY) @(PairOk x y okX okY) @(Proj13Rel x x y) @relG p13XXY, trReidxTot tp @(TriTriple x x y) @(TriPair x y) @(TripleOk x x y okX okX okY) @(PairOk x y okX okY) @(Proj23Rel x x y) @relF p23XXY, trReidxTot tp @(TriTriple x x y) @(TriPair x y) @(TripleOk x x y okX okX okY) @(PairOk x y okX okY) @(Proj23Rel x x y) @relG p23XXY, trReidxTot tp @(TriTriple x x y) @(TriPair x y) @(TripleOk x x y okX okX okY) @(PairOk x y okX okY) @(Proj23Rel x x y) @fgMeet p23XXY, trReidxTot tp @(TriPair x y) @x @(PairOk x y okX okY) @okX @(FstRel x y) @exEq fstXY) of
                                                            (MkSomeTriposPred @f13 rF13, MkSomeTriposPred @g13 rG13, MkSomeTriposPred @f23 rF23, MkSomeTriposPred @g23 rG23, MkSomeTriposPred rP23FG, MkSomeTriposPred @fstXYEx rFstXYEx) ->
                                                                case (hpMeet hpXXY (allOk @f13) (allOk @g13), hpMeet hpXXY (allOk @f23) (allOk @g23), hpMeet hpXXY (allOk @p12EqX) (allOk @f13), hpMeet hpXXY (allOk @p12EqX) (allOk @g13), trReidxTot tp @(TriTriple x x y) @(TriPair x y) @(TripleOk x x y okX okX okY) @(PairOk x y okX okY) @(Proj23Rel x x y) @fstXYEx p23XXY, trReidxTot tp @(TriTriple x x y) @(TriPair x x) @(TripleOk x x y okX okX okY) @(PairOk x x okX okX) @(Proj12Rel x x y) @eqDom p12XXY) of
                                                                    (MkSomeMeet _ mrFG13 _, MkSomeMeet _ mrFG23 _, MkSomeMeet _ mrEF _, MkSomeMeet _ mrEG _, MkSomeTriposPred rP23FstEx, MkSomeTriposPred _) ->
                                                                        let split13 = hpTrans hpXXY (triMeetR tp mr3) (preFwd (triReidxMeetEq tp p13XXY mrFG rF13 rG13 rP13FG mrFG13))
                                                                            toF23 = hpTrans hpXXY (triMeetIntro tp mrEF (triMeetL tp mr3) (hpTrans hpXXY split13 (triMeetL tp mrFG13))) (tmExtL morF rP12EqX rF13 rF23 mrEF)
                                                                            toG23 = hpTrans hpXXY (triMeetIntro tp mrEG (triMeetL tp mr3) (hpTrans hpXXY split13 (triMeetR tp mrFG13))) (tmExtL morG rP12EqX rG13 rG23 mrEG)
                                                                            toFG23 = hpTrans hpXXY (triMeetIntro tp mrFG23 toF23 toG23) (preBwd (triReidxMeetEq tp p23XXY mrFG rF23 rG23 rP23FG mrFG23))
                                                                            toSnd = hpTrans hpXXY toFG23 (trReidxMono tp p23XXY rP23FG rP23FstEx (trExistsAdjFwd tp fstXY eEq rFstXYEx (hpRefl hpX MkAllOk)))
                                                                         in case trReidxTot tp @(TriTriple x x y) @(TriPair x x) @(TripleOk x x y okX okX okY) @(PairOk x x okX okX) @(Proj12Rel x x y) @sndEx p12XXY of
                                                                                MkSomeTriposPred rP12Snd ->
                                                                                    hpTrans
                                                                                        hpXXY
                                                                                        toSnd
                                                                                        ( hpTrans
                                                                                            hpXXY
                                                                                            (preFwd (triReidxSquare tp p23XXY fstXY p12XXY sndXX (MkSetFunExtEq (\_ (MkTriCompRel MkProj23Rel MkFstRel) -> MkTriCompRel MkProj12Rel MkSndRel) (\_ (MkTriCompRel MkProj12Rel MkSndRel) -> MkTriCompRel MkProj23Rel MkFstRel)) rFstXYEx rP23FstEx rSndEx rP12Snd))
                                                                                            (trReidxMono tp p12XXY rP12Snd rP12SwDom (preFwd (triReidxCompExt tp swX fstXX sndXX (MkSetFunExtEq (\(MkPairOk _ _) MkSndRel -> MkTriCompRel MkSwapRel MkFstRel) (\_ (MkTriCompRel MkSwapRel MkFstRel) -> MkSndRel)) rDom rSwDom rSndEx)))
                                                                                        )
                                                    toSwEqX = hpTrans hpXX (triMeetL tp mrE) (toSym objX rSwEqX)
                                                    toSwDom = hpTrans hpXX toFrob (trExistsAdjBwd tp p12XXY eM3 rP12SwDom body)
                                                 in hpTrans hpXX (triMeetIntro tp mrSw toSwEqX toSwDom) (preBwd (triReidxMeetEq tp swX mrE rSwEqX rSwDom rSw mrSw))
            , toTrans = \r12 r23 r13 mr1223 ->
                case (trReidxTot tp @(TriTriple x x x) @(TriPair x x) @(TripleOk x x x okX okX okX) @(PairOk x x okX okX) @(Proj12Rel x x x) @eqX p12XXX, trReidxTot tp @(TriTriple x x x) @(TriPair x x) @(TripleOk x x x okX okX okX) @(PairOk x x okX okX) @(Proj12Rel x x x) @eqDom p12XXX, trReidxTot tp @(TriTriple x x x) @(TriPair x x) @(TripleOk x x x okX okX okX) @(PairOk x x okX okX) @(Proj23Rel x x x) @eqX p23XXX, trReidxTot tp @(TriTriple x x x) @(TriPair x x) @(TripleOk x x x okX okX okX) @(PairOk x x okX okX) @(Proj23Rel x x x) @eqDom p23XXX, trReidxTot tp @(TriTriple x x x) @(TriPair x x) @(TripleOk x x x okX okX okX) @(PairOk x x okX okX) @(Proj13Rel x x x) @eqX p13XXX, trReidxTot tp @(TriTriple x x x) @(TriPair x x) @(TripleOk x x x okX okX okX) @(PairOk x x okX okX) @(Proj13Rel x x x) @eqDom p13XXX) of
                    (MkSomeTriposPred @x12 rX12, MkSomeTriposPred @d12 rD12, MkSomeTriposPred @x23 rX23, MkSomeTriposPred @d23 rD23, MkSomeTriposPred @x13 rX13, MkSomeTriposPred @d13 rD13) ->
                        case (hpMeet hpXXX (allOk @x12) (allOk @d12), hpMeet hpXXX (allOk @x23) (allOk @d23), hpMeet hpXXX (allOk @x13) (allOk @d13), hpMeet hpXXX (allOk @x12) (allOk @x23)) of
                            (MkSomeMeet _ mr12 _, MkSomeMeet _ mr23 _, MkSomeMeet _ mr13 _, MkSomeMeet _ mrX1223 _) ->
                                let split12 = hpTrans hpXXX (triMeetL tp mr1223) (preFwd (triReidxMeetEq tp p12XXX mrE rX12 rD12 r12 mr12))
                                    split23 = hpTrans hpXXX (triMeetR tp mr1223) (preFwd (triReidxMeetEq tp p23XXX mrE rX23 rD23 r23 mr23))
                                    toX13 = hpTrans hpXXX (triMeetIntro tp mrX1223 (hpTrans hpXXX split12 (triMeetL tp mr12)) (hpTrans hpXXX split23 (triMeetL tp mr23))) (toTrans objX rX12 rX23 rX13 mrX1223)
                                    toD13 = hpTrans hpXXX split12 (hpTrans hpXXX (triMeetR tp mr12) (preFwd (triReidxSquare tp p12XXX fstXX p13XXX fstXX (MkSetFunExtEq (\_ (MkTriCompRel MkProj12Rel MkFstRel) -> MkTriCompRel MkProj13Rel MkFstRel) (\_ (MkTriCompRel MkProj13Rel MkFstRel) -> MkTriCompRel MkProj12Rel MkFstRel)) rDom rD12 rDom rD13)))
                                 in hpTrans hpXXX (triMeetIntro tp mr13 toX13 toD13) (preBwd (triReidxMeetEq tp p13XXX mrE rX13 rD13 r13 mr13))
            }

-- | Equalizer inclusion morphism @incl : Eq(f, g) -> X@ (given by @eqE@ itself).
triEqInclMor ::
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
        {relG :: TPred prop (TriPair x y)}
        {fgMeet :: TPred prop (TriPair x y)}
        {exEq :: TPred prop x}
        {eqDom :: TPred prop (TriPair x x)}
        {eqE :: TPred prop (TriPair x x)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMor prop ent meetR reidxR exR x okX eqX y okY eqY relF ->
    TriMor prop ent meetR reidxR exR x okX eqX y okY eqY relG ->
    TriEqObjSpec prop meetR reidxR exR x y okX okY eqX relF relG fgMeet exEq eqDom eqE ->
    TriMor prop ent meetR reidxR exR x okX eqE x okX eqX eqE
triEqInclMor tp morF morG eqSp@(MkTriEqObjSpec _ _ rDom mrE) =
    let objX = tmDom morF
        objE = triEqObj tp morF morG eqSp
        idE = idTriMor tp objE
        hpXX = trFiber tp @(TriPair x x) @(PairOk x x okX okX)
        hpXXX = trFiber tp @(TriTriple x x x) @(TripleOk x x x okX okX okX)
        fstXX = fstSetFun @x @x @okX @okX
        p12 = proj12SetFun @x @x @x @okX @okX @okX
        p23 = proj23SetFun @x @x @x @okX @okX @okX
        p13 = proj13SetFun @x @x @x @okX @okX @okX
     in MkTriMor
            { tmDom = objE
            , tmCod = objX
            , tmStrictL = tmStrictL idE
            , tmStrictR = \rDs -> hpTrans hpXX (triMeetL tp mrE) (toStrictR tp objX rDs)
            , tmExtL = tmExtL idE
            , tmExtR = \rE12 rX23 rE13 mr1 ->
                case (trReidxTot tp @(TriTriple x x x) @(TriPair x x) @(TripleOk x x x okX okX okX) @(PairOk x x okX okX) @(Proj12Rel x x x) @eqX p12, trReidxTot tp @(TriTriple x x x) @(TriPair x x) @(TripleOk x x x okX okX okX) @(PairOk x x okX okX) @(Proj12Rel x x x) @eqDom p12, trReidxTot tp @(TriTriple x x x) @(TriPair x x) @(TripleOk x x x okX okX okX) @(PairOk x x okX okX) @(Proj13Rel x x x) @eqX p13, trReidxTot tp @(TriTriple x x x) @(TriPair x x) @(TripleOk x x x okX okX okX) @(PairOk x x okX okX) @(Proj13Rel x x x) @eqDom p13) of
                    (MkSomeTriposPred @x12 rX12, MkSomeTriposPred @d12 rD12, MkSomeTriposPred @x13 rX13, MkSomeTriposPred @d13 rD13) ->
                        case (hpMeet hpXXX (allOk @x12) (allOk @d12), hpMeet hpXXX (allOk @x13) (allOk @d13), trReidxTot tp @(TriTriple x x x) @(TriPair x x) @(TripleOk x x x okX okX okX) @(PairOk x x okX okX) @(Proj23Rel x x x) @eqX p23) of
                            (MkSomeMeet _ mr12 _, MkSomeMeet _ mr13 _, MkSomeTriposPred @x23 rX23') ->
                                case hpMeet hpXXX (allOk @x12) (allOk @x23) of
                                    MkSomeMeet _ mrX _ ->
                                        let split12 = hpTrans hpXXX (triMeetL tp mr1) (preFwd (triReidxMeetEq tp p12 mrE rX12 rD12 rE12 mr12))
                                            toX13 = hpTrans hpXXX (triMeetIntro tp mrX (hpTrans hpXXX split12 (triMeetL tp mr12)) (hpTrans hpXXX (triMeetR tp mr1) (preFwd (triposReidxUnique tp p23 rX23 rX23')))) (toTrans objX rX12 rX23' rX13 mrX)
                                            toD13 = hpTrans hpXXX split12 (hpTrans hpXXX (triMeetR tp mr12) (preFwd (triReidxSquare tp p12 fstXX p13 fstXX (MkSetFunExtEq (\_ (MkTriCompRel MkProj12Rel MkFstRel) -> MkTriCompRel MkProj13Rel MkFstRel) (\_ (MkTriCompRel MkProj13Rel MkFstRel) -> MkTriCompRel MkProj12Rel MkFstRel)) rDom rD12 rDom rD13)))
                                         in hpTrans hpXXX (triMeetIntro tp mr13 toX13 toD13) (preBwd (triReidxMeetEq tp p13 mrE rX13 rD13 rE13 mr13))
            , tmSingleVal = \rE12 rE13 rX23 mr1 ->
                case trReidxTot tp @(TriTriple x x x) @(TriPair x x) @(TripleOk x x x okX okX okX) @(PairOk x x okX okX) @(Proj23Rel x x x) @eqE p23 of
                    MkSomeTriposPred rE23 ->
                        hpTrans hpXXX (tmSingleVal idE rE12 rE13 rE23 mr1) (trReidxMono tp p23 rE23 rX23 (triMeetL tp mrE))
            , tmTotal = tmTotal idE
            }

-- | Auxiliary projections for 'triEqForks', 'triEqFactorMor', and 'triEqUnique'.
data Q143Rel (a :: Type) (b :: Type) (c :: Type) (d :: Type) (q :: TriQuad a b c d) (t :: TriTriple a d c) where
    MkQ143Rel :: forall {a :: Type} {b :: Type} {c :: Type} {d :: Type} {u :: a} {v :: b} {w :: c} {z :: d}. Q143Rel a b c d (MkTriQuad u v w z) (MkTriTriple u z w)

data Q243Rel (a :: Type) (b :: Type) (c :: Type) (d :: Type) (q :: TriQuad a b c d) (t :: TriTriple b d c) where
    MkQ243Rel :: forall {a :: Type} {b :: Type} {c :: Type} {d :: Type} {u :: a} {v :: b} {w :: c} {z :: d}. Q243Rel a b c d (MkTriQuad u v w z) (MkTriTriple v z w)

data Q132Rel (a :: Type) (b :: Type) (c :: Type) (d :: Type) (q :: TriQuad a b c d) (t :: TriTriple a c b) where
    MkQ132Rel :: forall {a :: Type} {b :: Type} {c :: Type} {d :: Type} {u :: a} {v :: b} {w :: c} {z :: d}. Q132Rel a b c d (MkTriQuad u v w z) (MkTriTriple u w v)

data Q324Rel (a :: Type) (b :: Type) (c :: Type) (d :: Type) (q :: TriQuad a b c d) (t :: TriTriple c b d) where
    MkQ324Rel :: forall {a :: Type} {b :: Type} {c :: Type} {d :: Type} {u :: a} {v :: b} {w :: c} {z :: d}. Q324Rel a b c d (MkTriQuad u v w z) (MkTriTriple w v z)

data Q43Rel (a :: Type) (b :: Type) (c :: Type) (d :: Type) (q :: TriQuad a b c d) (p :: TriPair d c) where
    MkQ43Rel :: forall {a :: Type} {b :: Type} {c :: Type} {d :: Type} {u :: a} {v :: b} {w :: c} {z :: d}. Q43Rel a b c d (MkTriQuad u v w z) (MkTriPair z w)

data Q32Rel (a :: Type) (b :: Type) (c :: Type) (d :: Type) (q :: TriQuad a b c d) (p :: TriPair c b) where
    MkQ32Rel :: forall {a :: Type} {b :: Type} {c :: Type} {d :: Type} {u :: a} {v :: b} {w :: c} {z :: d}. Q32Rel a b c d (MkTriQuad u v w z) (MkTriPair w v)

-- | Equalizer fork law: @f . incl <=> g . incl@.
triEqForks ::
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
        {relG :: TPred prop (TriPair x y)}
        {fgMeet :: TPred prop (TriPair x y)}
        {exEq :: TPred prop x}
        {eqDom :: TPred prop (TriPair x x)}
        {eqE :: TPred prop (TriPair x x)}
        {f12 :: TPred prop (TriTriple x x y)}
        {f23 :: TPred prop (TriTriple x x y)}
        {fm :: TPred prop (TriTriple x x y)}
        {fi :: TPred prop (TriPair x y)}
        {g12 :: TPred prop (TriTriple x x y)}
        {g23 :: TPred prop (TriTriple x x y)}
        {gm :: TPred prop (TriTriple x x y)}
        {gi :: TPred prop (TriPair x y)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMor prop ent meetR reidxR exR x okX eqX y okY eqY relF ->
    TriMor prop ent meetR reidxR exR x okX eqX y okY eqY relG ->
    TriEqObjSpec prop meetR reidxR exR x y okX okY eqX relF relG fgMeet exEq eqDom eqE ->
    TriCompSpec prop meetR reidxR exR x x y okX okX okY eqE relF f12 f23 fm fi ->
    TriCompSpec prop meetR reidxR exR x x y okX okX okY eqE relG g12 g23 gm gi ->
    TriMorEq prop ent x okX y okY fi gi
triEqForks tp morF morG eqSp@(MkTriEqObjSpec mrFG eEq rDom mrE) spFI@(MkTriCompSpec rE12F rF23 mrFI eFI) spGI@(MkTriCompSpec rE12G rG23 mrGI eGI) =
    let inclMor = triEqInclMor tp morF morG eqSp
        compFI = compTriMor tp morF inclMor spFI
        compGI = compTriMor tp morG inclMor spGI
        hpXXY = trFiber tp @(TriTriple x x y) @(TripleOk x x y okX okX okY)
        hpQ = trFiber tp @(TriQuad x x y y) @(QuadOk x x y y okX okX okY okY)
        hpXY = trFiber tp @(TriPair x y) @(PairOk x y okX okY)
        fstXY = fstSetFun @x @y @okX @okY
        fstXX = fstSetFun @x @x @okX @okX
        p12 = proj12SetFun @x @x @y @okX @okX @okY
        p13 = proj13SetFun @x @x @y @okX @okX @okY
        p23 = proj23SetFun @x @x @y @okX @okX @okY
        p1 :: SetFun (TriTriple x x y) x (TripleOk x x y okX okX okY) okX (Proj1Rel x x y)
        p1 = MkSetFun (\(MkTripleOk ox _ _) -> MkSomeRelOut ox MkProj1Rel) (\_ MkProj1Rel MkProj1Rel -> Refl) (\(MkTripleOk ox _ _) MkProj1Rel -> ox)
        q12 = q12SetFun @x @x @y @y @okX @okX @okY @okY
        q14 = q14SetFun @x @x @y @y @okX @okX @okY @okY
        q23 = q23SetFun @x @x @y @y @okX @okX @okY @okY
        q123 = q123SetFun @x @x @y @y @okX @okX @okY @okY
        q124 = q124SetFun @x @x @y @y @okX @okX @okY @okY
        q13 :: SetFun (TriQuad x x y y) (TriPair x y) (QuadOk x x y y okX okX okY okY) (PairOk x y okX okY) (Q13Rel x x y y)
        q13 = MkSetFun (\(MkQuadOk ox _ oy _) -> MkSomeRelOut (MkPairOk ox oy) MkQ13Rel) (\_ MkQ13Rel MkQ13Rel -> Refl) (\(MkQuadOk ox _ oy _) MkQ13Rel -> MkPairOk ox oy)
        q24 :: SetFun (TriQuad x x y y) (TriPair x y) (QuadOk x x y y okX okX okY okY) (PairOk x y okX okY) (Q24Rel x x y y)
        q24 = MkSetFun (\(MkQuadOk _ ox2 _ oy2) -> MkSomeRelOut (MkPairOk ox2 oy2) MkQ24Rel) (\_ MkQ24Rel MkQ24Rel -> Refl) (\(MkQuadOk _ ox2 _ oy2) MkQ24Rel -> MkPairOk ox2 oy2)
        q43 :: SetFun (TriQuad x x y y) (TriPair y y) (QuadOk x x y y okX okX okY okY) (PairOk y y okY okY) (Q43Rel x x y y)
        q43 = MkSetFun (\(MkQuadOk _ _ oy1 oy2) -> MkSomeRelOut (MkPairOk oy2 oy1) MkQ43Rel) (\_ MkQ43Rel MkQ43Rel -> Refl) (\(MkQuadOk _ _ oy1 oy2) MkQ43Rel -> MkPairOk oy2 oy1)
        q243 :: SetFun (TriQuad x x y y) (TriTriple x y y) (QuadOk x x y y okX okX okY okY) (TripleOk x y y okX okY okY) (Q243Rel x x y y)
        q243 = MkSetFun (\(MkQuadOk _ ox2 oy1 oy2) -> MkSomeRelOut (MkTripleOk ox2 oy2 oy1) MkQ243Rel) (\_ MkQ243Rel MkQ243Rel -> Refl) (\(MkQuadOk _ ox2 oy1 oy2) MkQ243Rel -> MkTripleOk ox2 oy2 oy1)
        q143 :: SetFun (TriQuad x x y y) (TriTriple x y y) (QuadOk x x y y okX okX okY okY) (TripleOk x y y okX okY okY) (Q143Rel x x y y)
        q143 = MkSetFun (\(MkQuadOk ox1 _ oy1 oy2) -> MkSomeRelOut (MkTripleOk ox1 oy2 oy1) MkQ143Rel) (\_ MkQ143Rel MkQ143Rel -> Refl) (\(MkQuadOk ox1 _ oy1 oy2) MkQ143Rel -> MkTripleOk ox1 oy2 oy1)
        p12XYY = proj12SetFun @x @y @y @okX @okY @okY
        p13XYY = proj13SetFun @x @y @y @okX @okY @okY
        p23XYY = proj23SetFun @x @y @y @okX @okY @okY
        pbQ :: SetPullback (TriPair x y) (TriTriple x x y) x (TriQuad x x y y) (PairOk x y okX okY) (TripleOk x x y okX okX okY) okX (QuadOk x x y y okX okX okY okY) (FstRel x y) (Proj1Rel x x y) (Q14Rel x x y y) (Q123Rel x x y y)
        pbQ =
            MkSetPullback
                { spF = fstXY
                , spG = p1
                , spP1 = q14
                , spP2 = q123
                , spComm = \_ MkQ14Rel MkQ123Rel MkFstRel MkProj1Rel -> Refl
                , spFill = \(MkPairOk ox1 oy2) (MkTripleOk _ ox2 oy1) MkFstRel MkProj1Rel ->
                    MkSomePbWitness (MkQuadOk ox1 ox2 oy1 oy2) MkQ14Rel MkQ123Rel
                }
     in case (trReidxTot tp @(TriTriple x x y) @(TriPair x y) @(TripleOk x x y okX okX okY) @(PairOk x y okX okY) @(Proj13Rel x x y) @gi p13, trReidxTot tp @(TriTriple x x y) @(TriPair x x) @(TripleOk x x y okX okX okY) @(PairOk x x okX okX) @(Proj12Rel x x y) @eqX p12, trReidxTot tp @(TriTriple x x y) @(TriPair x x) @(TripleOk x x y okX okX okY) @(PairOk x x okX okX) @(Proj12Rel x x y) @eqDom p12, trReidxTot tp @(TriTriple x x y) @x @(TripleOk x x y okX okX okY) @okX @(Proj1Rel x x y) @exEq p1, trReidxTot tp @(TriQuad x x y y) @(TriPair x y) @(QuadOk x x y y okX okX okY okY) @(PairOk x y okX okY) @(Q14Rel x x y y) @fgMeet q14, trReidxTot tp @(TriQuad x x y y) @(TriTriple x x y) @(QuadOk x x y y okX okX okY okY) @(TripleOk x x y okX okX okY) @(Q123Rel x x y y) @fm q123) of
            (MkSomeTriposPred @p13GI rP13GI, MkSomeTriposPred @x12 rX12, MkSomeTriposPred @d12 rD12, MkSomeTriposPred rP1Ex, MkSomeTriposPred @q14FG rQ14FG, MkSomeTriposPred @q123FM rQ123FM) ->
                case (hpMeet hpXXY (allOk @x12) (allOk @d12), trExistsTot tp @(TriQuad x x y y) @(TriTriple x x y) @(QuadOk x x y y okX okX okY okY) @(TripleOk x x y okX okX okY) @(Q123Rel x x y y) @q14FG q123, hpMeet hpQ (allOk @q123FM) (allOk @q14FG), trReidxTot tp @(TriQuad x x y y) @(TriTriple x x y) @(QuadOk x x y y okX okX okY okY) @(TripleOk x x y okX okX okY) @(Q123Rel x x y y) @p13GI q123) of
                    (MkSomeMeet _ mrXD _, MkSomeTriposPred @exQ123 eQ123, MkSomeMeet @mQ _ mrQ isMQ, MkSomeTriposPred rQ123P13GI) ->
                        case (trExistsTot tp @(TriQuad x x y y) @(TriTriple x x y) @(QuadOk x x y y okX okX okY okY) @(TripleOk x x y okX okX okY) @(Q123Rel x x y y) @mQ q123, hpMeet hpXXY (allOk @fm) (allOk @exQ123)) of
                            (MkSomeTriposPred eMQ, MkSomeMeet _ mrFMEx isMFMEx) ->
                                let toExQ = hpTrans hpXXY (triMeetL tp mrFI) (hpTrans hpXXY (preFwd (triReidxMeetEq tp p12 mrE rX12 rD12 rE12F mrXD)) (hpTrans hpXXY (triMeetR tp mrXD) (hpTrans hpXXY (preBwd (triReidxCompExt tp p12 fstXX p1 (MkSetFunExtEq (\(MkTripleOk _ _ _) MkProj1Rel -> MkTriCompRel MkProj12Rel MkFstRel) (\_ (MkTriCompRel MkProj12Rel MkFstRel) -> MkProj1Rel)) rDom rD12 rP1Ex)) (preBwd (trBCExists tp pbQ rQ14FG eQ123 eEq rP1Ex)))))
                                    toFrob = hpTrans hpXXY (triMeetIntro tp mrFMEx (hpRefl hpXXY MkAllOk) toExQ) (preBwd (triposFrobenius tp q123 rQ123FM isMQ eMQ eQ123 isMFMEx))
                                    body =
                                        case (trReidxTot tp @(TriQuad x x y y) @(TriPair x y) @(QuadOk x x y y okX okX okY okY) @(PairOk x y okX okY) @(Q14Rel x x y y) @relF q14, trReidxTot tp @(TriQuad x x y y) @(TriPair x y) @(QuadOk x x y y okX okX okY okY) @(PairOk x y okX okY) @(Q14Rel x x y y) @relG q14, trReidxTot tp @(TriQuad x x y y) @(TriTriple x x y) @(QuadOk x x y y okX okX okY okY) @(TripleOk x x y okX okX okY) @(Q123Rel x x y y) @f12 q123, trReidxTot tp @(TriQuad x x y y) @(TriTriple x x y) @(QuadOk x x y y okX okX okY okY) @(TripleOk x x y okX okX okY) @(Q123Rel x x y y) @f23 q123, trReidxTot tp @(TriQuad x x y y) @(TriTriple x x y) @(QuadOk x x y y okX okX okY okY) @(TripleOk x x y okX okX okY) @(Q123Rel x x y y) @g12 q123, trReidxTot tp @(TriQuad x x y y) @(TriTriple x x y) @(QuadOk x x y y okX okX okY okY) @(TripleOk x x y okX okX okY) @(Q123Rel x x y y) @g23 q123, trReidxTot tp @(TriQuad x x y y) @(TriTriple x x y) @(QuadOk x x y y okX okX okY okY) @(TripleOk x x y okX okX okY) @(Q123Rel x x y y) @gm q123) of
                                            (MkSomeTriposPred @qf14 rQF14, MkSomeTriposPred @qg14 rQG14, MkSomeTriposPred @qe12 rQE12, MkSomeTriposPred @qf23 rQF23, MkSomeTriposPred @qge12 rQGE12, MkSomeTriposPred @qg23 rQG23, MkSomeTriposPred rQGM) ->
                                                case (hpMeet hpQ (allOk @qf14) (allOk @qg14), hpMeet hpQ (allOk @qe12) (allOk @qf23), hpMeet hpQ (allOk @qge12) (allOk @qg23), trReidxTot tp @(TriQuad x x y y) @(TriPair x x) @(QuadOk x x y y okX okX okY okY) @(PairOk x x okX okX) @(Q12Rel x x y y) @eqX q12, trReidxTot tp @(TriQuad x x y y) @(TriPair x y) @(QuadOk x x y y okX okX okY okY) @(PairOk x y okX okY) @(Q24Rel x x y y) @relF q24, trReidxTot tp @(TriQuad x x y y) @(TriPair x y) @(QuadOk x x y y okX okX okY okY) @(PairOk x y okX okY) @(Q23Rel x x y y) @relF q23, trReidxTot tp @(TriQuad x x y y) @(TriPair y y) @(QuadOk x x y y okX okX okY okY) @(PairOk y y okY okY) @(Q43Rel x x y y) @eqY q43, trReidxTot tp @(TriQuad x x y y) @(TriPair x y) @(QuadOk x x y y okX okX okY okY) @(PairOk x y okX okY) @(Q13Rel x x y y) @relG q13) of
                                                    (MkSomeMeet _ mrQFG14 _, MkSomeMeet _ mrQFM _, MkSomeMeet _ mrQGM _, MkSomeTriposPred rQEx12, MkSomeTriposPred rQF24, MkSomeTriposPred rQF23p, MkSomeTriposPred rQEy43, MkSomeTriposPred rQG13) ->
                                                        let splitFM = hpTrans hpQ (triMeetL tp mrQ) (preFwd (triReidxMeetEq tp q123 mrFI rQE12 rQF23 rQ123FM mrQFM))
                                                            splitFG = hpTrans hpQ (triMeetR tp mrQ) (preFwd (triReidxMeetEq tp q14 mrFG rQF14 rQG14 rQ14FG mrQFG14))
                                                            haveEqE12 = hpTrans hpQ splitFM (triMeetL tp mrQFM)
                                                            haveEx12 = case trReidxTot tp @(TriQuad x x y y) @(TriTriple x x y) @(QuadOk x x y y okX okX okY okY) @(TripleOk x x y okX okX okY) @(Q123Rel x x y y) @x12 q123 of
                                                                MkSomeTriposPred rQX12 ->
                                                                    hpTrans hpQ haveEqE12 (hpTrans hpQ (trReidxMono tp q123 rQE12 rQX12 (trReidxMono tp p12 rE12F rX12 (triMeetL tp mrE))) (preBwd (triReidxCompExt tp q123 p12 q12 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ12Rel -> MkTriCompRel MkQ123Rel MkProj12Rel) (\_ (MkTriCompRel MkQ123Rel MkProj12Rel) -> MkQ12Rel)) rX12 rQX12 rQEx12)))
                                                            haveF23 = hpTrans hpQ splitFM (hpTrans hpQ (triMeetR tp mrQFM) (preBwd (triReidxCompExt tp q123 p23 q23 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ23Rel -> MkTriCompRel MkQ123Rel MkProj23Rel) (\_ (MkTriCompRel MkQ123Rel MkProj23Rel) -> MkQ23Rel)) rF23 rQF23 rQF23p)))
                                                            haveF14 = hpTrans hpQ splitFG (triMeetL tp mrQFG14)
                                                            haveG14 = hpTrans hpQ splitFG (triMeetR tp mrQFG14)
                                                            -- 1. eqX(x1, x2) /\ f(x1, y') |- f(x2, y')
                                                            haveF24 =
                                                                case trReidxTot tp @(TriTriple x x y) @(TriPair x y) @(TripleOk x x y okX okX okY) @(PairOk x y okX okY) @(Proj13Rel x x y) @relF p13 of
                                                                    MkSomeTriposPred @f13t rF13t ->
                                                                        case hpMeet hpXXY (allOk @x12) (allOk @f13t) of
                                                                            MkSomeMeet @mt _ mrMT _ ->
                                                                                case (trReidxTot tp @(TriQuad x x y y) @(TriTriple x x y) @(QuadOk x x y y okX okX okY okY) @(TripleOk x x y okX okX okY) @(Q124Rel x x y y) @x12 q124, trReidxTot tp @(TriQuad x x y y) @(TriTriple x x y) @(QuadOk x x y y okX okX okY okY) @(TripleOk x x y okX okX okY) @(Q124Rel x x y y) @f13t q124, trReidxTot tp @(TriQuad x x y y) @(TriTriple x x y) @(QuadOk x x y y okX okX okY okY) @(TripleOk x x y okX okX okY) @(Q124Rel x x y y) @f23 q124, trReidxTot tp @(TriQuad x x y y) @(TriTriple x x y) @(QuadOk x x y y okX okX okY okY) @(TripleOk x x y okX okX okY) @(Q124Rel x x y y) @mt q124) of
                                                                                    (MkSomeTriposPred @u1 rU1, MkSomeTriposPred @u2 rU2, MkSomeTriposPred rU3, MkSomeTriposPred rUM) ->
                                                                                        case hpMeet hpQ (allOk @u1) (allOk @u2) of
                                                                                            MkSomeMeet _ mrU _ ->
                                                                                                hpTrans hpQ (hpTrans hpQ (triMeetIntro tp mrU (hpTrans hpQ haveEx12 (preFwd (triReidxCompExt tp q124 p12 q12 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ12Rel -> MkTriCompRel MkQ124Rel MkProj12Rel) (\_ (MkTriCompRel MkQ124Rel MkProj12Rel) -> MkQ12Rel)) rX12 rU1 rQEx12))) (hpTrans hpQ haveF14 (preFwd (triReidxCompExt tp q124 p13 q14 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ14Rel -> MkTriCompRel MkQ124Rel MkProj13Rel) (\_ (MkTriCompRel MkQ124Rel MkProj13Rel) -> MkQ14Rel)) rF13t rU2 rQF14)))) (preBwd (triReidxMeetEq tp q124 mrMT rU1 rU2 rUM mrU))) (hpTrans hpQ (trReidxMono tp q124 rUM rU3 (tmExtL morF rX12 rF13t rF23 mrMT)) (preBwd (triReidxCompExt tp q124 p23 q24 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ24Rel -> MkTriCompRel MkQ124Rel MkProj23Rel) (\_ (MkTriCompRel MkQ124Rel MkProj23Rel) -> MkQ24Rel)) rF23 rU3 rQF24)))
                                                            -- 2. f(x2, y') /\ f(x2, y) |- eqY(y', y)
                                                            haveEy43 =
                                                                case (trReidxTot tp @(TriTriple x y y) @(TriPair x y) @(TripleOk x y y okX okY okY) @(PairOk x y okX okY) @(Proj12Rel x y y) @relF p12XYY, trReidxTot tp @(TriTriple x y y) @(TriPair x y) @(TripleOk x y y okX okY okY) @(PairOk x y okX okY) @(Proj13Rel x y y) @relF p13XYY, trReidxTot tp @(TriTriple x y y) @(TriPair y y) @(TripleOk x y y okX okY okY) @(PairOk y y okY okY) @(Proj23Rel x y y) @eqY p23XYY) of
                                                                    (MkSomeTriposPred @s1 rS1, MkSomeTriposPred @s2 rS2, MkSomeTriposPred @s3 rS3) ->
                                                                        case hpMeet (trFiber tp @(TriTriple x y y) @(TripleOk x y y okX okY okY)) (allOk @s1) (allOk @s2) of
                                                                            MkSomeMeet @sm _ mrSM _ ->
                                                                                case (trReidxTot tp @(TriQuad x x y y) @(TriTriple x y y) @(QuadOk x x y y okX okX okY okY) @(TripleOk x y y okX okY okY) @(Q243Rel x x y y) @s1 q243, trReidxTot tp @(TriQuad x x y y) @(TriTriple x y y) @(QuadOk x x y y okX okX okY okY) @(TripleOk x y y okX okY okY) @(Q243Rel x x y y) @s2 q243, trReidxTot tp @(TriQuad x x y y) @(TriTriple x y y) @(QuadOk x x y y okX okX okY okY) @(TripleOk x y y okX okY okY) @(Q243Rel x x y y) @s3 q243, trReidxTot tp @(TriQuad x x y y) @(TriTriple x y y) @(QuadOk x x y y okX okX okY okY) @(TripleOk x y y okX okY okY) @(Q243Rel x x y y) @sm q243) of
                                                                                    (MkSomeTriposPred @u1 rU1, MkSomeTriposPred @u2 rU2, MkSomeTriposPred rU3, MkSomeTriposPred rUM) ->
                                                                                        case hpMeet hpQ (allOk @u1) (allOk @u2) of
                                                                                            MkSomeMeet _ mrU _ ->
                                                                                                hpTrans hpQ (hpTrans hpQ (triMeetIntro tp mrU (hpTrans hpQ haveF24 (preFwd (triReidxCompExt tp q243 p12XYY q24 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ24Rel -> MkTriCompRel MkQ243Rel MkProj12Rel) (\_ (MkTriCompRel MkQ243Rel MkProj12Rel) -> MkQ24Rel)) rS1 rU1 rQF24))) (hpTrans hpQ haveF23 (preFwd (triReidxCompExt tp q243 p13XYY q23 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ23Rel -> MkTriCompRel MkQ243Rel MkProj13Rel) (\_ (MkTriCompRel MkQ243Rel MkProj13Rel) -> MkQ23Rel)) rS2 rU2 rQF23p)))) (preBwd (triReidxMeetEq tp q243 mrSM rU1 rU2 rUM mrU))) (hpTrans hpQ (trReidxMono tp q243 rUM rU3 (tmSingleVal morF rS1 rS2 rS3 mrSM)) (preBwd (triReidxCompExt tp q243 p23XYY q43 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ43Rel -> MkTriCompRel MkQ243Rel MkProj23Rel) (\_ (MkTriCompRel MkQ243Rel MkProj23Rel) -> MkQ43Rel)) rS3 rU3 rQEy43)))
                                                            -- 3. g(x1, y') /\ eqY(y', y) |- g(x1, y)
                                                            haveG13 =
                                                                case (trReidxTot tp @(TriTriple x y y) @(TriPair x y) @(TripleOk x y y okX okY okY) @(PairOk x y okX okY) @(Proj12Rel x y y) @relG p12XYY, trReidxTot tp @(TriTriple x y y) @(TriPair y y) @(TripleOk x y y okX okY okY) @(PairOk y y okY okY) @(Proj23Rel x y y) @eqY p23XYY, trReidxTot tp @(TriTriple x y y) @(TriPair x y) @(TripleOk x y y okX okY okY) @(PairOk x y okX okY) @(Proj13Rel x y y) @relG p13XYY) of
                                                                    (MkSomeTriposPred @s1 rS1, MkSomeTriposPred @s2 rS2, MkSomeTriposPred @s3 rS3) ->
                                                                        case hpMeet (trFiber tp @(TriTriple x y y) @(TripleOk x y y okX okY okY)) (allOk @s1) (allOk @s2) of
                                                                            MkSomeMeet @sm _ mrSM _ ->
                                                                                case (trReidxTot tp @(TriQuad x x y y) @(TriTriple x y y) @(QuadOk x x y y okX okX okY okY) @(TripleOk x y y okX okY okY) @(Q143Rel x x y y) @s1 q143, trReidxTot tp @(TriQuad x x y y) @(TriTriple x y y) @(QuadOk x x y y okX okX okY okY) @(TripleOk x y y okX okY okY) @(Q143Rel x x y y) @s2 q143, trReidxTot tp @(TriQuad x x y y) @(TriTriple x y y) @(QuadOk x x y y okX okX okY okY) @(TripleOk x y y okX okY okY) @(Q143Rel x x y y) @s3 q143, trReidxTot tp @(TriQuad x x y y) @(TriTriple x y y) @(QuadOk x x y y okX okX okY okY) @(TripleOk x y y okX okY okY) @(Q143Rel x x y y) @sm q143) of
                                                                                    (MkSomeTriposPred @u1 rU1, MkSomeTriposPred @u2 rU2, MkSomeTriposPred rU3, MkSomeTriposPred rUM) ->
                                                                                        case hpMeet hpQ (allOk @u1) (allOk @u2) of
                                                                                            MkSomeMeet _ mrU _ ->
                                                                                                hpTrans hpQ (hpTrans hpQ (triMeetIntro tp mrU (hpTrans hpQ haveG14 (preFwd (triReidxCompExt tp q143 p12XYY q14 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ14Rel -> MkTriCompRel MkQ143Rel MkProj12Rel) (\_ (MkTriCompRel MkQ143Rel MkProj12Rel) -> MkQ14Rel)) rS1 rU1 rQG14))) (hpTrans hpQ haveEy43 (preFwd (triReidxCompExt tp q143 p23XYY q43 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ43Rel -> MkTriCompRel MkQ143Rel MkProj23Rel) (\_ (MkTriCompRel MkQ143Rel MkProj23Rel) -> MkQ43Rel)) rS2 rU2 rQEy43)))) (preBwd (triReidxMeetEq tp q143 mrSM rU1 rU2 rUM mrU))) (hpTrans hpQ (trReidxMono tp q143 rUM rU3 (tmExtR morG rS1 rS2 rS3 mrSM)) (preBwd (triReidxCompExt tp q143 p13XYY q13 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ13Rel -> MkTriCompRel MkQ143Rel MkProj13Rel) (\_ (MkTriCompRel MkQ143Rel MkProj13Rel) -> MkQ13Rel)) rS3 rU3 rQG13)))
                                                            -- 4. eqX(x1, x2) /\ g(x1, y) |- g(x2, y)
                                                            haveG23 =
                                                                case trReidxTot tp @(TriTriple x x y) @(TriPair x y) @(TripleOk x x y okX okX okY) @(PairOk x y okX okY) @(Proj13Rel x x y) @relG p13 of
                                                                    MkSomeTriposPred @g13t rG13t ->
                                                                        case hpMeet hpXXY (allOk @x12) (allOk @g13t) of
                                                                            MkSomeMeet @mt _ mrMT _ ->
                                                                                case (trReidxTot tp @(TriQuad x x y y) @(TriTriple x x y) @(QuadOk x x y y okX okX okY okY) @(TripleOk x x y okX okX okY) @(Q123Rel x x y y) @x12 q123, trReidxTot tp @(TriQuad x x y y) @(TriTriple x x y) @(QuadOk x x y y okX okX okY okY) @(TripleOk x x y okX okX okY) @(Q123Rel x x y y) @g13t q123, trReidxTot tp @(TriQuad x x y y) @(TriTriple x x y) @(QuadOk x x y y okX okX okY okY) @(TripleOk x x y okX okX okY) @(Q123Rel x x y y) @mt q123) of
                                                                                    (MkSomeTriposPred @u1 rU1, MkSomeTriposPred @u2 rU2, MkSomeTriposPred rUM) ->
                                                                                        case hpMeet hpQ (allOk @u1) (allOk @u2) of
                                                                                            MkSomeMeet _ mrU _ ->
                                                                                                hpTrans hpQ (hpTrans hpQ (triMeetIntro tp mrU (hpTrans hpQ haveEx12 (preFwd (triReidxCompExt tp q123 p12 q12 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ12Rel -> MkTriCompRel MkQ123Rel MkProj12Rel) (\_ (MkTriCompRel MkQ123Rel MkProj12Rel) -> MkQ12Rel)) rX12 rU1 rQEx12))) (hpTrans hpQ haveG13 (preFwd (triReidxCompExt tp q123 p13 q13 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ13Rel -> MkTriCompRel MkQ123Rel MkProj13Rel) (\_ (MkTriCompRel MkQ123Rel MkProj13Rel) -> MkQ13Rel)) rG13t rU2 rQG13)))) (preBwd (triReidxMeetEq tp q123 mrMT rU1 rU2 rUM mrU))) (trReidxMono tp q123 rUM rQG23 (tmExtL morG rX12 rG13t rG23 mrMT))
                                                            haveGE12 = hpTrans hpQ haveEqE12 (trReidxMono tp q123 rQE12 rQGE12 (preFwd (triposReidxUnique tp p12 rE12F rE12G)))
                                                            toQGM = hpTrans hpQ (triMeetIntro tp mrQGM haveGE12 haveG23) (preBwd (triReidxMeetEq tp q123 mrGI rQGE12 rQG23 rQGM mrQGM))
                                                         in hpTrans hpQ toQGM (trReidxMono tp q123 rQGM rQ123P13GI (trExistsAdjFwd tp p13 eGI rP13GI (hpRefl hpXY MkAllOk)))
                                 in triMorEqFromLeft tp compFI compGI (trExistsAdjBwd tp p13 eFI rP13GI (hpTrans hpXXY toFrob (trExistsAdjBwd tp q123 eMQ rQ123P13GI body)))

-- | Equalizer factoring morphism: any @h : W -> X@ with @f . h <=> g . h@ factors through @Eq(f, g)@ via the same relation @relH@.
triEqFactorMor ::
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
        {x :: Type}
        {okX :: x -> Type}
        {eqX :: TPred prop (TriPair x x)}
        {y :: Type}
        {okY :: y -> Type}
        {eqY :: TPred prop (TriPair y y)}
        {relF :: TPred prop (TriPair x y)}
        {relG :: TPred prop (TriPair x y)}
        {relH :: TPred prop (TriPair w x)}
        {fgMeet :: TPred prop (TriPair x y)}
        {exEq :: TPred prop x}
        {eqDom :: TPred prop (TriPair x x)}
        {eqE :: TPred prop (TriPair x x)}
        {f12 :: TPred prop (TriTriple w x y)}
        {f23 :: TPred prop (TriTriple w x y)}
        {fm :: TPred prop (TriTriple w x y)}
        {fh :: TPred prop (TriPair w y)}
        {g12 :: TPred prop (TriTriple w x y)}
        {g23 :: TPred prop (TriTriple w x y)}
        {gm :: TPred prop (TriTriple w x y)}
        {gh :: TPred prop (TriPair w y)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMor prop ent meetR reidxR exR x okX eqX y okY eqY relF ->
    TriMor prop ent meetR reidxR exR x okX eqX y okY eqY relG ->
    TriEqObjSpec prop meetR reidxR exR x y okX okY eqX relF relG fgMeet exEq eqDom eqE ->
    TriMor prop ent meetR reidxR exR w okW eqW x okX eqX relH ->
    TriCompSpec prop meetR reidxR exR w x y okW okX okY relH relF f12 f23 fm fh ->
    TriCompSpec prop meetR reidxR exR w x y okW okX okY relH relG g12 g23 gm gh ->
    TriMorEq prop ent w okW y okY fh gh ->
    TriMor prop ent meetR reidxR exR w okW eqW x okX eqE relH
triEqFactorMor tp morF morG eqSp@(MkTriEqObjSpec mrFG eEq rDom mrE) morH (MkTriCompSpec rH12F rF23 mrFH eFH) (MkTriCompSpec rH12G rG23 mrGH eGH) eqFGH =
    let objE = triEqObj tp morF morG eqSp
        hpWX = trFiber tp @(TriPair w x) @(PairOk w x okW okX)
        hpWXY = trFiber tp @(TriTriple w x y) @(TripleOk w x y okW okX okY)
        hpWXX = trFiber tp @(TriTriple w x x) @(TripleOk w x x okW okX okX)
        hpQ = trFiber tp @(TriQuad w x x y) @(QuadOk w x x y okW okX okX okY)
        hpWY = trFiber tp @(TriPair w y) @(PairOk w y okW okY)
        hpX = trFiber tp @x @okX
        dsWX = diagSndSetFun @w @x @okW @okX
        sndWX = sndSetFun @w @x @okW @okX
        fstXY = fstSetFun @x @y @okX @okY
        fstXX = fstSetFun @x @x @okX @okX
        diagX = diagSetFun @x @okX
        p12WXY = proj12SetFun @w @x @y @okW @okX @okY
        p13WXY = proj13SetFun @w @x @y @okW @okX @okY
        p23WXY = proj23SetFun @w @x @y @okW @okX @okY
        p12WXX = proj12SetFun @w @x @x @okW @okX @okX
        p13WXX = proj13SetFun @w @x @x @okW @okX @okX
        p23WXX = proj23SetFun @w @x @x @okW @okX @okX
        p12XXY = proj12SetFun @x @x @y @okX @okX @okY
        p13XXY = proj13SetFun @x @x @y @okX @okX @okY
        p23XXY = proj23SetFun @x @x @y @okX @okX @okY
        q12 = q12SetFun @w @x @x @y @okW @okX @okX @okY
        q13 :: SetFun (TriQuad w x x y) (TriPair w x) (QuadOk w x x y okW okX okX okY) (PairOk w x okW okX) (Q13Rel w x x y)
        q13 = MkSetFun (\(MkQuadOk ow _ ox2 _) -> MkSomeRelOut (MkPairOk ow ox2) MkQ13Rel) (\_ MkQ13Rel MkQ13Rel -> Refl) (\(MkQuadOk ow _ ox2 _) MkQ13Rel -> MkPairOk ow ox2)
        q24 :: SetFun (TriQuad w x x y) (TriPair x y) (QuadOk w x x y okW okX okX okY) (PairOk x y okX okY) (Q24Rel w x x y)
        q24 = MkSetFun (\(MkQuadOk _ ox1 _ oy) -> MkSomeRelOut (MkPairOk ox1 oy) MkQ24Rel) (\_ MkQ24Rel MkQ24Rel -> Refl) (\(MkQuadOk _ ox1 _ oy) MkQ24Rel -> MkPairOk ox1 oy)
        q34 = q34SetFun @w @x @x @y @okW @okX @okX @okY
        q32 :: SetFun (TriQuad w x x y) (TriPair x x) (QuadOk w x x y okW okX okX okY) (PairOk x x okX okX) (Q32Rel w x x y)
        q32 = MkSetFun (\(MkQuadOk _ ox1 ox2 _) -> MkSomeRelOut (MkPairOk ox2 ox1) MkQ32Rel) (\_ MkQ32Rel MkQ32Rel -> Refl) (\(MkQuadOk _ ox1 ox2 _) MkQ32Rel -> MkPairOk ox2 ox1)
        q124 = q124SetFun @w @x @x @y @okW @okX @okX @okY
        q134 = q134SetFun @w @x @x @y @okW @okX @okX @okY
        q132 :: SetFun (TriQuad w x x y) (TriTriple w x x) (QuadOk w x x y okW okX okX okY) (TripleOk w x x okW okX okX) (Q132Rel w x x y)
        q132 = MkSetFun (\(MkQuadOk ow ox1 ox2 _) -> MkSomeRelOut (MkTripleOk ow ox2 ox1) MkQ132Rel) (\_ MkQ132Rel MkQ132Rel -> Refl) (\(MkQuadOk ow ox1 ox2 _) MkQ132Rel -> MkTripleOk ow ox2 ox1)
        q324 :: SetFun (TriQuad w x x y) (TriTriple x x y) (QuadOk w x x y okW okX okX okY) (TripleOk x x y okX okX okY) (Q324Rel w x x y)
        q324 = MkSetFun (\(MkQuadOk _ ox1 ox2 oy) -> MkSomeRelOut (MkTripleOk ox2 ox1 oy) MkQ324Rel) (\_ MkQ324Rel MkQ324Rel -> Refl) (\(MkQuadOk _ ox1 ox2 oy) MkQ324Rel -> MkTripleOk ox2 ox1 oy)
        pbTot :: SetPullback (TriPair x y) (TriPair w x) x (TriTriple w x y) (PairOk x y okX okY) (PairOk w x okW okX) okX (TripleOk w x y okW okX okY) (FstRel x y) (SndRel w x) (Proj23Rel w x y) (Proj12Rel w x y)
        pbTot =
            MkSetPullback
                { spF = fstXY
                , spG = sndWX
                , spP1 = p23WXY
                , spP2 = p12WXY
                , spComm = \_ MkProj23Rel MkProj12Rel MkFstRel MkSndRel -> Refl
                , spFill = \(MkPairOk ox oy) (MkPairOk ow _) MkFstRel MkSndRel -> MkSomePbWitness (MkTripleOk ow ox oy) MkProj23Rel MkProj12Rel
                }
        pbGH :: SetPullback (TriTriple w x y) (TriTriple w x y) (TriPair w y) (TriQuad w x x y) (TripleOk w x y okW okX okY) (TripleOk w x y okW okX okY) (PairOk w y okW okY) (QuadOk w x x y okW okX okX okY) (Proj13Rel w x y) (Proj13Rel w x y) (Q134Rel w x x y) (Q124Rel w x x y)
        pbGH =
            MkSetPullback
                { spF = p13WXY
                , spG = p13WXY
                , spP1 = q134
                , spP2 = q124
                , spComm = \_ MkQ134Rel MkQ124Rel MkProj13Rel MkProj13Rel -> Refl
                , spFill = \(MkTripleOk ow ox2 oy) (MkTripleOk _ ox1 _) MkProj13Rel MkProj13Rel ->
                    MkSomePbWitness (MkQuadOk ow ox1 ox2 oy) MkQ134Rel MkQ124Rel
                }
        relHToSndExEq ::
            forall (sndEx :: TPred prop (TriPair w x)).
            reidxR (TriPair w x) x (PairOk w x okW okX) okX (SndRel w x) exEq sndEx ->
            ent (TriPair w x) (PairOk w x okW okX) relH sndEx
        relHToSndExEq rSndEx =
            case (trReidxTot tp @(TriPair w x) @(TriPair x x) @(PairOk w x okW okX) @(PairOk x x okX okX) @(DiagSndRel w x) @eqX dsWX, trReidxTot tp @x @(TriPair x x) @okX @(PairOk x x okX okX) @(DiagRel x) @eqX diagX, trExistsTot tp @(TriPair x y) @x @(PairOk x y okX okY) @okX @(FstRel x y) @relF fstXY) of
                (MkSomeTriposPred rDsX, MkSomeTriposPred @eqXX rDiagX, MkSomeTriposPred @exF eF) ->
                    case (trReidxTot tp @(TriPair w x) @x @(PairOk w x okW okX) @okX @(SndRel w x) @eqXX sndWX, trReidxTot tp @(TriPair w x) @x @(PairOk w x okW okX) @okX @(SndRel w x) @exF sndWX, trExistsTot tp @(TriTriple w x y) @(TriPair w x) @(TripleOk w x y okW okX okY) @(PairOk w x okW okX) @(Proj12Rel w x y) @f23 p12WXY, trExistsTot tp @(TriTriple w x y) @(TriPair w x) @(TripleOk w x y okW okX okY) @(PairOk w x okW okX) @(Proj12Rel w x y) @fm p12WXY, trReidxTot tp @(TriTriple w x y) @(TriPair w x) @(TripleOk w x y okW okX okY) @(PairOk w x okW okX) @(Proj12Rel w x y) @sndEx p12WXY) of
                        (MkSomeTriposPred rSndEqXX, MkSomeTriposPred rSndExF, MkSomeTriposPred @exP12F23 eP12F23, MkSomeTriposPred eP12FM, MkSomeTriposPred @p12SndEx rP12SndEx) ->
                            case hpMeet hpWX (allOk @relH) (allOk @exP12F23) of
                                MkSomeMeet _ mrHExF isMHExF ->
                                    let toExF = hpTrans hpWX (tmStrictR morH rDsX) (hpTrans hpWX (preFwd (triReidxCompExt tp sndWX diagX dsWX (MkSetFunExtEq (\(MkPairOk _ _) MkDiagSndRel -> MkTriCompRel MkSndRel MkDiagRel) (\_ (MkTriCompRel MkSndRel MkDiagRel) -> MkDiagSndRel)) rDiagX rSndEqXX rDsX)) (hpTrans hpWX (trReidxMono tp sndWX rSndEqXX rSndExF (tmTotal morF rDiagX eF)) (preBwd (trBCExists tp pbTot rF23 eP12F23 eF rSndExF))))
                                        toFrob1 = hpTrans hpWX (triMeetIntro tp mrHExF (hpRefl hpWX MkAllOk) toExF) (preBwd (triposFrobenius tp p12WXY rH12F (hpMeetSpec hpWXY mrFH) eP12FM eP12F23 isMHExF))
                                        stepWXY =
                                            case (trReidxTot tp @(TriTriple w x y) @(TriPair w y) @(TripleOk w x y okW okX okY) @(PairOk w y okW okY) @(Proj13Rel w x y) @fh p13WXY, trReidxTot tp @(TriTriple w x y) @(TriPair w y) @(TripleOk w x y okW okX okY) @(PairOk w y okW okY) @(Proj13Rel w x y) @gh p13WXY, trReidxTot tp @(TriQuad w x x y) @(TriTriple w x y) @(QuadOk w x x y okW okX okX okY) @(TripleOk w x y okW okX okY) @(Q134Rel w x x y) @gm q134, trReidxTot tp @(TriQuad w x x y) @(TriTriple w x y) @(QuadOk w x x y okW okX okX okY) @(TripleOk w x y okW okX okY) @(Q124Rel w x x y) @fm q124, trReidxTot tp @(TriQuad w x x y) @(TriTriple w x y) @(QuadOk w x x y okW okX okX okY) @(TripleOk w x y okW okX okY) @(Q124Rel w x x y) @p12SndEx q124) of
                                                (MkSomeTriposPred rP13FH, MkSomeTriposPred rP13GH, MkSomeTriposPred @q134GM rQ134GM, MkSomeTriposPred @q124FM rQ124FM, MkSomeTriposPred rQ124Snd) ->
                                                    case (trExistsTot tp @(TriQuad w x x y) @(TriTriple w x y) @(QuadOk w x x y okW okX okX okY) @(TripleOk w x y okW okX okY) @(Q124Rel w x x y) @q134GM q124, hpMeet hpQ (allOk @q124FM) (allOk @q134GM)) of
                                                        (MkSomeTriposPred @exQ124 eQ124, MkSomeMeet @mQ _ mrQ isMQ) ->
                                                            case (trExistsTot tp @(TriQuad w x x y) @(TriTriple w x y) @(QuadOk w x x y okW okX okX okY) @(TripleOk w x y okW okX okY) @(Q124Rel w x x y) @mQ q124, hpMeet hpWXY (allOk @fm) (allOk @exQ124)) of
                                                                (MkSomeTriposPred eMQ, MkSomeMeet _ mrFMExQ isMFMExQ) ->
                                                                    let toGH = hpTrans hpWXY (trExistsAdjFwd tp p13WXY eFH rP13FH (hpRefl hpWY MkAllOk)) (hpTrans hpWXY (trReidxMono tp p13WXY rP13FH rP13GH (preFwd eqFGH)) (preBwd (trBCExists tp pbGH rQ134GM eQ124 eGH rP13GH)))
                                                                        toFrob2 = hpTrans hpWXY (triMeetIntro tp mrFMExQ (hpRefl hpWXY MkAllOk) toGH) (preBwd (triposFrobenius tp q124 rQ124FM isMQ eMQ eQ124 isMFMExQ))
                                                                        bodyQ =
                                                                            case (trReidxTot tp @(TriQuad w x x y) @(TriTriple w x y) @(QuadOk w x x y okW okX okX okY) @(TripleOk w x y okW okX okY) @(Q124Rel w x x y) @f12 q124, trReidxTot tp @(TriQuad w x x y) @(TriTriple w x y) @(QuadOk w x x y okW okX okX okY) @(TripleOk w x y okW okX okY) @(Q124Rel w x x y) @f23 q124, trReidxTot tp @(TriQuad w x x y) @(TriTriple w x y) @(QuadOk w x x y okW okX okX okY) @(TripleOk w x y okW okX okY) @(Q134Rel w x x y) @g12 q134, trReidxTot tp @(TriQuad w x x y) @(TriTriple w x y) @(QuadOk w x x y okW okX okX okY) @(TripleOk w x y okW okX okY) @(Q134Rel w x x y) @g23 q134, trReidxTot tp @(TriQuad w x x y) @(TriPair w x) @(QuadOk w x x y okW okX okX okY) @(PairOk w x okW okX) @(Q12Rel w x x y) @relH q12, trReidxTot tp @(TriQuad w x x y) @(TriPair w x) @(QuadOk w x x y okW okX okX okY) @(PairOk w x okW okX) @(Q13Rel w x x y) @relH q13, trReidxTot tp @(TriQuad w x x y) @(TriPair x y) @(QuadOk w x x y okW okX okX okY) @(PairOk x y okX okY) @(Q24Rel w x x y) @relF q24, trReidxTot tp @(TriQuad w x x y) @(TriPair x y) @(QuadOk w x x y okW okX okX okY) @(PairOk x y okX okY) @(Q34Rel w x x y) @relG q34, trReidxTot tp @(TriQuad w x x y) @(TriPair x x) @(QuadOk w x x y okW okX okX okY) @(PairOk x x okX okX) @(Q32Rel w x x y) @eqX q32, trReidxTot tp @(TriQuad w x x y) @(TriPair x y) @(QuadOk w x x y okW okX okX okY) @(PairOk x y okX okY) @(Q24Rel w x x y) @relG q24, trReidxTot tp @(TriQuad w x x y) @(TriPair x y) @(QuadOk w x x y okW okX okX okY) @(PairOk x y okX okY) @(Q24Rel w x x y) @fgMeet q24, trReidxTot tp @(TriPair x y) @x @(PairOk x y okX okY) @okX @(FstRel x y) @exEq fstXY) of
                                                                                (MkSomeTriposPred @qf12 rQF12, MkSomeTriposPred @qf23 rQF23, MkSomeTriposPred @qg12 rQG12, MkSomeTriposPred @qg23 rQG23, MkSomeTriposPred rQH12, MkSomeTriposPred rQH13, MkSomeTriposPred @qF24 rQF24, MkSomeTriposPred rQG34, MkSomeTriposPred rQEx32, MkSomeTriposPred @qG24 rQG24, MkSomeTriposPred rQFG24, MkSomeTriposPred @fstXYEx rFstXYEx) ->
                                                                                    case (hpMeet hpQ (allOk @qf12) (allOk @qf23), hpMeet hpQ (allOk @qg12) (allOk @qg23), hpMeet hpQ (allOk @qF24) (allOk @qG24), trReidxTot tp @(TriQuad w x x y) @(TriPair x y) @(QuadOk w x x y okW okX okX okY) @(PairOk x y okX okY) @(Q24Rel w x x y) @fstXYEx q24, trReidxTot tp @(TriQuad w x x y) @(TriPair w x) @(QuadOk w x x y okW okX okX okY) @(PairOk w x okW okX) @(Q12Rel w x x y) @sndEx q12) of
                                                                                        (MkSomeMeet _ mrQFM _, MkSomeMeet _ mrQGM _, MkSomeMeet _ mrQFG24 _, MkSomeTriposPred rQ24FstEx, MkSomeTriposPred rQ12SndEx) ->
                                                                                            let spFM = hpTrans hpQ (triMeetL tp mrQ) (preFwd (triReidxMeetEq tp q124 mrFH rQF12 rQF23 rQ124FM mrQFM))
                                                                                                spGM = hpTrans hpQ (triMeetR tp mrQ) (preFwd (triReidxMeetEq tp q134 mrGH rQG12 rQG23 rQ134GM mrQGM))
                                                                                                haveH12 = hpTrans hpQ spFM (hpTrans hpQ (triMeetL tp mrQFM) (preBwd (triReidxCompExt tp q124 p12WXY q12 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ12Rel -> MkTriCompRel MkQ124Rel MkProj12Rel) (\_ (MkTriCompRel MkQ124Rel MkProj12Rel) -> MkQ12Rel)) rH12F rQF12 rQH12)))
                                                                                                haveF24 = hpTrans hpQ spFM (hpTrans hpQ (triMeetR tp mrQFM) (preBwd (triReidxCompExt tp q124 p23WXY q24 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ24Rel -> MkTriCompRel MkQ124Rel MkProj23Rel) (\_ (MkTriCompRel MkQ124Rel MkProj23Rel) -> MkQ24Rel)) rF23 rQF23 rQF24)))
                                                                                                haveH13 = hpTrans hpQ spGM (hpTrans hpQ (triMeetL tp mrQGM) (preBwd (triReidxCompExt tp q134 p12WXY q13 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ13Rel -> MkTriCompRel MkQ134Rel MkProj12Rel) (\_ (MkTriCompRel MkQ134Rel MkProj12Rel) -> MkQ13Rel)) rH12G rQG12 rQH13)))
                                                                                                haveG34 = hpTrans hpQ spGM (hpTrans hpQ (triMeetR tp mrQGM) (preBwd (triReidxCompExt tp q134 p23WXY q34 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ34Rel -> MkTriCompRel MkQ134Rel MkProj23Rel) (\_ (MkTriCompRel MkQ134Rel MkProj23Rel) -> MkQ34Rel)) rG23 rQG23 rQG34)))
                                                                                                haveEx32 =
                                                                                                    case (trReidxTot tp @(TriTriple w x x) @(TriPair w x) @(TripleOk w x x okW okX okX) @(PairOk w x okW okX) @(Proj12Rel w x x) @relH p12WXX, trReidxTot tp @(TriTriple w x x) @(TriPair w x) @(TripleOk w x x okW okX okX) @(PairOk w x okW okX) @(Proj13Rel w x x) @relH p13WXX, trReidxTot tp @(TriTriple w x x) @(TriPair x x) @(TripleOk w x x okW okX okX) @(PairOk x x okX okX) @(Proj23Rel w x x) @eqX p23WXX) of
                                                                                                        (MkSomeTriposPred @s1 rS1, MkSomeTriposPred @s2 rS2, MkSomeTriposPred @s3 rS3) ->
                                                                                                            case hpMeet hpWXX (allOk @s1) (allOk @s2) of
                                                                                                                MkSomeMeet @sm _ mrSM _ ->
                                                                                                                    case (trReidxTot tp @(TriQuad w x x y) @(TriTriple w x x) @(QuadOk w x x y okW okX okX okY) @(TripleOk w x x okW okX okX) @(Q132Rel w x x y) @s1 q132, trReidxTot tp @(TriQuad w x x y) @(TriTriple w x x) @(QuadOk w x x y okW okX okX okY) @(TripleOk w x x okW okX okX) @(Q132Rel w x x y) @s2 q132, trReidxTot tp @(TriQuad w x x y) @(TriTriple w x x) @(QuadOk w x x y okW okX okX okY) @(TripleOk w x x okW okX okX) @(Q132Rel w x x y) @s3 q132, trReidxTot tp @(TriQuad w x x y) @(TriTriple w x x) @(QuadOk w x x y okW okX okX okY) @(TripleOk w x x okW okX okX) @(Q132Rel w x x y) @sm q132) of
                                                                                                                        (MkSomeTriposPred @u1 rU1, MkSomeTriposPred @u2 rU2, MkSomeTriposPred rU3, MkSomeTriposPred rUM) ->
                                                                                                                            case hpMeet hpQ (allOk @u1) (allOk @u2) of
                                                                                                                                MkSomeMeet _ mrU _ ->
                                                                                                                                    hpTrans hpQ (hpTrans hpQ (triMeetIntro tp mrU (hpTrans hpQ haveH13 (preFwd (triReidxCompExt tp q132 p12WXX q13 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ13Rel -> MkTriCompRel MkQ132Rel MkProj12Rel) (\_ (MkTriCompRel MkQ132Rel MkProj12Rel) -> MkQ13Rel)) rS1 rU1 rQH13))) (hpTrans hpQ haveH12 (preFwd (triReidxCompExt tp q132 p13WXX q12 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ12Rel -> MkTriCompRel MkQ132Rel MkProj13Rel) (\_ (MkTriCompRel MkQ132Rel MkProj13Rel) -> MkQ12Rel)) rS2 rU2 rQH12)))) (preBwd (triReidxMeetEq tp q132 mrSM rU1 rU2 rUM mrU))) (hpTrans hpQ (trReidxMono tp q132 rUM rU3 (tmSingleVal morH rS1 rS2 rS3 mrSM)) (preBwd (triReidxCompExt tp q132 p23WXX q32 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ32Rel -> MkTriCompRel MkQ132Rel MkProj23Rel) (\_ (MkTriCompRel MkQ132Rel MkProj23Rel) -> MkQ32Rel)) rS3 rU3 rQEx32)))
                                                                                                haveG24 =
                                                                                                    case (trReidxTot tp @(TriTriple x x y) @(TriPair x x) @(TripleOk x x y okX okX okY) @(PairOk x x okX okX) @(Proj12Rel x x y) @eqX p12XXY, trReidxTot tp @(TriTriple x x y) @(TriPair x y) @(TripleOk x x y okX okX okY) @(PairOk x y okX okY) @(Proj13Rel x x y) @relG p13XXY, trReidxTot tp @(TriTriple x x y) @(TriPair x y) @(TripleOk x x y okX okX okY) @(PairOk x y okX okY) @(Proj23Rel x x y) @relG p23XXY) of
                                                                                                        (MkSomeTriposPred @s1 rS1, MkSomeTriposPred @s2 rS2, MkSomeTriposPred @s3 rS3) ->
                                                                                                            case hpMeet (trFiber tp @(TriTriple x x y) @(TripleOk x x y okX okX okY)) (allOk @s1) (allOk @s2) of
                                                                                                                MkSomeMeet @sm _ mrSM _ ->
                                                                                                                    case (trReidxTot tp @(TriQuad w x x y) @(TriTriple x x y) @(QuadOk w x x y okW okX okX okY) @(TripleOk x x y okX okX okY) @(Q324Rel w x x y) @s1 q324, trReidxTot tp @(TriQuad w x x y) @(TriTriple x x y) @(QuadOk w x x y okW okX okX okY) @(TripleOk x x y okX okX okY) @(Q324Rel w x x y) @s2 q324, trReidxTot tp @(TriQuad w x x y) @(TriTriple x x y) @(QuadOk w x x y okW okX okX okY) @(TripleOk x x y okX okX okY) @(Q324Rel w x x y) @s3 q324, trReidxTot tp @(TriQuad w x x y) @(TriTriple x x y) @(QuadOk w x x y okW okX okX okY) @(TripleOk x x y okX okX okY) @(Q324Rel w x x y) @sm q324) of
                                                                                                                        (MkSomeTriposPred @u1 rU1, MkSomeTriposPred @u2 rU2, MkSomeTriposPred rU3, MkSomeTriposPred rUM) ->
                                                                                                                            case hpMeet hpQ (allOk @u1) (allOk @u2) of
                                                                                                                                MkSomeMeet _ mrU _ ->
                                                                                                                                    hpTrans hpQ (hpTrans hpQ (triMeetIntro tp mrU (hpTrans hpQ haveEx32 (preFwd (triReidxCompExt tp q324 p12XXY q32 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ32Rel -> MkTriCompRel MkQ324Rel MkProj12Rel) (\_ (MkTriCompRel MkQ324Rel MkProj12Rel) -> MkQ32Rel)) rS1 rU1 rQEx32))) (hpTrans hpQ haveG34 (preFwd (triReidxCompExt tp q324 p13XXY q34 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ34Rel -> MkTriCompRel MkQ324Rel MkProj13Rel) (\_ (MkTriCompRel MkQ324Rel MkProj13Rel) -> MkQ34Rel)) rS2 rU2 rQG34)))) (preBwd (triReidxMeetEq tp q324 mrSM rU1 rU2 rUM mrU))) (hpTrans hpQ (trReidxMono tp q324 rUM rU3 (tmExtL morG rS1 rS2 rS3 mrSM)) (preBwd (triReidxCompExt tp q324 p23XXY q24 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ24Rel -> MkTriCompRel MkQ324Rel MkProj23Rel) (\_ (MkTriCompRel MkQ324Rel MkProj23Rel) -> MkQ24Rel)) rS3 rU3 rQG24)))
                                                                                                toFG24 = hpTrans hpQ (triMeetIntro tp mrQFG24 haveF24 haveG24) (preBwd (triReidxMeetEq tp q24 mrFG rQF24 rQG24 rQFG24 mrQFG24))
                                                                                                toSnd = hpTrans hpQ toFG24 (hpTrans hpQ (trReidxMono tp q24 rQFG24 rQ24FstEx (trExistsAdjFwd tp fstXY eEq rFstXYEx (hpRefl hpX MkAllOk))) (preFwd (triReidxSquare tp q24 fstXY q12 sndWX (MkSetFunExtEq (\_ (MkTriCompRel MkQ24Rel MkFstRel) -> MkTriCompRel MkQ12Rel MkSndRel) (\_ (MkTriCompRel MkQ12Rel MkSndRel) -> MkTriCompRel MkQ24Rel MkFstRel)) rFstXYEx rQ24FstEx rSndEx rQ12SndEx)))
                                                                                             in hpTrans hpQ toSnd (preFwd (triReidxCompExt tp q124 p12WXY q12 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ12Rel -> MkTriCompRel MkQ124Rel MkProj12Rel) (\_ (MkTriCompRel MkQ124Rel MkProj12Rel) -> MkQ12Rel)) rP12SndEx rQ124Snd rQ12SndEx))
                                                                     in hpTrans hpWXY toFrob2 (trExistsAdjBwd tp q124 eMQ rQ124Snd bodyQ)
                                     in hpTrans hpWX toFrob1 (trExistsAdjBwd tp p12WXY eP12FM rP12SndEx stepWXY)
     in MkTriMor
            { tmDom = tmDom morH
            , tmCod = objE
            , tmStrictL = tmStrictL morH
            , tmStrictR = \rDsE ->
                case (trReidxTot tp @(TriPair w x) @(TriPair x x) @(PairOk w x okW okX) @(PairOk x x okX okX) @(DiagSndRel w x) @eqX dsWX, trReidxTot tp @(TriPair w x) @(TriPair x x) @(PairOk w x okW okX) @(PairOk x x okX okX) @(DiagSndRel w x) @eqDom dsWX, trReidxTot tp @(TriPair w x) @x @(PairOk w x okW okX) @okX @(SndRel w x) @exEq sndWX) of
                    (MkSomeTriposPred @dx rDX, MkSomeTriposPred @dd rDD, MkSomeTriposPred rSndEx) ->
                        case hpMeet hpWX (allOk @dx) (allOk @dd) of
                            MkSomeMeet _ mrD _ ->
                                let toDD = hpTrans hpWX (relHToSndExEq rSndEx) (preFwd (triReidxCompExt tp dsWX fstXX sndWX (MkSetFunExtEq (\(MkPairOk _ _) MkSndRel -> MkTriCompRel MkDiagSndRel MkFstRel) (\_ (MkTriCompRel MkDiagSndRel MkFstRel) -> MkSndRel)) rDom rDD rSndEx))
                                 in hpTrans hpWX (triMeetIntro tp mrD (tmStrictR morH rDX) toDD) (preBwd (triReidxMeetEq tp dsWX mrE rDX rDD rDsE mrD))
            , tmExtL = tmExtL morH
            , tmExtR = \rH12 rE23 rH13 mr1 ->
                case (trReidxTot tp @(TriTriple w x x) @(TriPair x x) @(TripleOk w x x okW okX okX) @(PairOk x x okX okX) @(Proj23Rel w x x) @eqX p23WXX, trReidxTot tp @(TriTriple w x x) @(TriPair w x) @(TripleOk w x x okW okX okX) @(PairOk w x okW okX) @(Proj12Rel w x x) @relH p12WXX) of
                    (MkSomeTriposPred @x23 rX23, MkSomeTriposPred @h12' rH12') ->
                        case hpMeet hpWXX (allOk @h12') (allOk @x23) of
                            MkSomeMeet _ mrHX _ ->
                                hpTrans hpWXX (triMeetCong tp mr1 mrHX (preFwd (triposReidxUnique tp p12WXX rH12 rH12')) (trReidxMono tp p23WXX rE23 rX23 (triMeetL tp mrE))) (tmExtR morH rH12' rX23 rH13 mrHX)
            , tmSingleVal = \rH12 rH13 rE23 mr1 ->
                case (trReidxTot tp @(TriTriple w x x) @(TriPair x x) @(TripleOk w x x okW okX okX) @(PairOk x x okX okX) @(Proj23Rel w x x) @eqX p23WXX, trReidxTot tp @(TriTriple w x x) @(TriPair x x) @(TripleOk w x x okW okX okX) @(PairOk x x okX okX) @(Proj23Rel w x x) @eqDom p23WXX, trReidxTot tp @(TriPair w x) @x @(PairOk w x okW okX) @okX @(SndRel w x) @exEq sndWX) of
                    (MkSomeTriposPred @x23 rX23, MkSomeTriposPred @d23 rD23, MkSomeTriposPred @sndEx rSndEx) ->
                        case (hpMeet hpWXX (allOk @x23) (allOk @d23), trReidxTot tp @(TriTriple w x x) @(TriPair w x) @(TripleOk w x x okW okX okX) @(PairOk w x okW okX) @(Proj12Rel w x x) @sndEx p12WXX) of
                            (MkSomeMeet _ mrXD _, MkSomeTriposPred rP12Snd) ->
                                let toX23 = tmSingleVal morH rH12 rH13 rX23 mr1
                                    toD23 = hpTrans hpWXX (triMeetL tp mr1) (hpTrans hpWXX (trReidxMono tp p12WXX rH12 rP12Snd (relHToSndExEq rSndEx)) (preFwd (triReidxSquare tp p12WXX sndWX p23WXX fstXX (MkSetFunExtEq (\_ (MkTriCompRel MkProj12Rel MkSndRel) -> MkTriCompRel MkProj23Rel MkFstRel) (\_ (MkTriCompRel MkProj23Rel MkFstRel) -> MkTriCompRel MkProj12Rel MkSndRel)) rSndEx rP12Snd rDom rD23)))
                                 in hpTrans hpWXX (triMeetIntro tp mrXD toX23 toD23) (preBwd (triReidxMeetEq tp p23WXX mrE rX23 rD23 rE23 mrXD))
            , tmTotal = tmTotal morH
            }

-- | Equalizer beta law: @incl . h' <=> h@.
triEqBeta ::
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
        {x :: Type}
        {okX :: x -> Type}
        {eqX :: TPred prop (TriPair x x)}
        {y :: Type}
        {okY :: y -> Type}
        {eqY :: TPred prop (TriPair y y)}
        {relF :: TPred prop (TriPair x y)}
        {relG :: TPred prop (TriPair x y)}
        {relH :: TPred prop (TriPair w x)}
        {fgMeet :: TPred prop (TriPair x y)}
        {exEq :: TPred prop x}
        {eqDom :: TPred prop (TriPair x x)}
        {eqE :: TPred prop (TriPair x x)}
        {f12 :: TPred prop (TriTriple w x y)}
        {f23 :: TPred prop (TriTriple w x y)}
        {fm :: TPred prop (TriTriple w x y)}
        {fh :: TPred prop (TriPair w y)}
        {g12 :: TPred prop (TriTriple w x y)}
        {g23 :: TPred prop (TriTriple w x y)}
        {gm :: TPred prop (TriTriple w x y)}
        {gh :: TPred prop (TriPair w y)}
        {c12 :: TPred prop (TriTriple w x x)}
        {c23 :: TPred prop (TriTriple w x x)}
        {cm :: TPred prop (TriTriple w x x)}
        {ih :: TPred prop (TriPair w x)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMor prop ent meetR reidxR exR x okX eqX y okY eqY relF ->
    TriMor prop ent meetR reidxR exR x okX eqX y okY eqY relG ->
    TriEqObjSpec prop meetR reidxR exR x y okX okY eqX relF relG fgMeet exEq eqDom eqE ->
    TriMor prop ent meetR reidxR exR w okW eqW x okX eqX relH ->
    TriCompSpec prop meetR reidxR exR w x y okW okX okY relH relF f12 f23 fm fh ->
    TriCompSpec prop meetR reidxR exR w x y okW okX okY relH relG g12 g23 gm gh ->
    TriMorEq prop ent w okW y okY fh gh ->
    TriCompSpec prop meetR reidxR exR w x x okW okX okX relH eqE c12 c23 cm ih ->
    TriMorEq prop ent w okW x okX ih relH
triEqBeta tp morF morG eqSp@(MkTriEqObjSpec _ _ _ mrE) morH spFH spGH eqFGH spIH@(MkTriCompSpec rH12 rE23 mrIH eIH) =
    let hpWXX = trFiber tp @(TriTriple w x x) @(TripleOk w x x okW okX okX)
        p23 = proj23SetFun @w @x @x @okW @okX @okX
        p13 = proj13SetFun @w @x @x @okW @okX @okX
        facMor = triEqFactorMor tp morF morG eqSp morH spFH spGH eqFGH
        compMor = compTriMor tp (triEqInclMor tp morF morG eqSp) facMor spIH
     in case (trReidxTot tp @(TriTriple w x x) @(TriPair x x) @(TripleOk w x x okW okX okX) @(PairOk x x okX okX) @(Proj23Rel w x x) @eqX p23, trReidxTot tp @(TriTriple w x x) @(TriPair w x) @(TripleOk w x x okW okX okX) @(PairOk w x okW okX) @(Proj13Rel w x x) @relH p13) of
            (MkSomeTriposPred @x23 rX23, MkSomeTriposPred rH13) ->
                case hpMeet hpWXX (allOk @c12) (allOk @x23) of
                    MkSomeMeet _ mrHX _ ->
                        triMorEqFromLeft tp compMor morH (trExistsAdjBwd tp p13 eIH rH13 (hpTrans hpWXX (triMeetCong tp mrIH mrHX (hpRefl hpWXX MkAllOk) (trReidxMono tp p23 rE23 rX23 (triMeetL tp mrE))) (tmExtR morH rH12 rX23 rH13 mrHX)))

-- | Equalizer uniqueness law: if @incl . k <=> h@, then @k <=> h'@.
triEqUnique ::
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
        {x :: Type}
        {okX :: x -> Type}
        {eqX :: TPred prop (TriPair x x)}
        {y :: Type}
        {okY :: y -> Type}
        {eqY :: TPred prop (TriPair y y)}
        {relF :: TPred prop (TriPair x y)}
        {relG :: TPred prop (TriPair x y)}
        {relH :: TPred prop (TriPair w x)}
        {relK :: TPred prop (TriPair w x)}
        {fgMeet :: TPred prop (TriPair x y)}
        {exEq :: TPred prop x}
        {eqDom :: TPred prop (TriPair x x)}
        {eqE :: TPred prop (TriPair x x)}
        {f12 :: TPred prop (TriTriple w x y)}
        {f23 :: TPred prop (TriTriple w x y)}
        {fm :: TPred prop (TriTriple w x y)}
        {fh :: TPred prop (TriPair w y)}
        {g12 :: TPred prop (TriTriple w x y)}
        {g23 :: TPred prop (TriTriple w x y)}
        {gm :: TPred prop (TriTriple w x y)}
        {gh :: TPred prop (TriPair w y)}
        {c12 :: TPred prop (TriTriple w x x)}
        {c23 :: TPred prop (TriTriple w x x)}
        {cm :: TPred prop (TriTriple w x x)}
        {ik :: TPred prop (TriPair w x)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMor prop ent meetR reidxR exR x okX eqX y okY eqY relF ->
    TriMor prop ent meetR reidxR exR x okX eqX y okY eqY relG ->
    TriEqObjSpec prop meetR reidxR exR x y okX okY eqX relF relG fgMeet exEq eqDom eqE ->
    TriMor prop ent meetR reidxR exR w okW eqW x okX eqX relH ->
    TriCompSpec prop meetR reidxR exR w x y okW okX okY relH relF f12 f23 fm fh ->
    TriCompSpec prop meetR reidxR exR w x y okW okX okY relH relG g12 g23 gm gh ->
    TriMorEq prop ent w okW y okY fh gh ->
    TriMor prop ent meetR reidxR exR w okW eqW x okX eqE relK ->
    TriCompSpec prop meetR reidxR exR w x x okW okX okX relK eqE c12 c23 cm ik ->
    TriMorEq prop ent w okW x okX ik relH ->
    TriMorEq prop ent w okW x okX relK relH
triEqUnique tp morF morG eqSp morH spFH spGH eqFGH morK spIK eqIKH =
    let hpWX = trFiber tp @(TriPair w x) @(PairOk w x okW okX)
        facMor = triEqFactorMor tp morF morG eqSp morH spFH spGH eqFGH
        idEq = triIdLeft tp morK spIK
     in triMorEqFromLeft tp morK facMor (hpTrans hpWX (preBwd idEq) (preFwd eqIKH))

-- ---------------------------------------------------------------------------
-- 7. Finite limits: pullbacks (via products and equalizers)
-- ---------------------------------------------------------------------------

-- | Pullback object @X x_Z Y = Eq(f . fst, g . snd)@ in @Set[P]@.
triPbObj ::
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
        {z :: Type}
        {okZ :: z -> Type}
        {eqZ :: TPred prop (TriPair z z)}
        {relF :: TPred prop (TriPair x z)}
        {relG :: TPred prop (TriPair y z)}
        {eX :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {eY :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {eqXY :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {fx :: TPred prop (TriPair (TriPair x y) x)}
        {fy :: TPred prop (TriPair (TriPair x y) x)}
        {relFst :: TPred prop (TriPair (TriPair x y) x)}
        {sx :: TPred prop (TriPair (TriPair x y) y)}
        {sy :: TPred prop (TriPair (TriPair x y) y)}
        {relSnd :: TPred prop (TriPair (TriPair x y) y)}
        {ff12 :: TPred prop (TriTriple (TriPair x y) x z)}
        {ff23 :: TPred prop (TriTriple (TriPair x y) x z)}
        {ffm :: TPred prop (TriTriple (TriPair x y) x z)}
        {fFst :: TPred prop (TriPair (TriPair x y) z)}
        {gs12 :: TPred prop (TriTriple (TriPair x y) y z)}
        {gs23 :: TPred prop (TriTriple (TriPair x y) y z)}
        {gsm :: TPred prop (TriTriple (TriPair x y) y z)}
        {gSnd :: TPred prop (TriPair (TriPair x y) z)}
        {fgMeet :: TPred prop (TriPair (TriPair x y) z)}
        {exEq :: TPred prop (TriPair x y)}
        {eqDom :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {eqPb :: TPred prop (TriPair (TriPair x y) (TriPair x y))}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMor prop ent meetR reidxR exR x okX eqX z okZ eqZ relF ->
    TriMor prop ent meetR reidxR exR y okY eqY z okZ eqZ relG ->
    TriProdEqSpec prop meetR reidxR x y okX okY eqX eqY eX eY eqXY ->
    TriFstSpec prop meetR reidxR x y okX okY eqX eqY fx fy relFst ->
    TriSndSpec prop meetR reidxR x y okX okY eqX eqY sx sy relSnd ->
    TriCompSpec prop meetR reidxR exR (TriPair x y) x z (PairOk x y okX okY) okX okZ relFst relF ff12 ff23 ffm fFst ->
    TriCompSpec prop meetR reidxR exR (TriPair x y) y z (PairOk x y okX okY) okY okZ relSnd relG gs12 gs23 gsm gSnd ->
    TriEqObjSpec prop meetR reidxR exR (TriPair x y) z (PairOk x y okX okY) okZ eqXY fFst gSnd fgMeet exEq eqDom eqPb ->
    TriObj prop ent meetR reidxR (TriPair x y) (PairOk x y okX okY) eqPb
triPbObj tp morF morG prodSp fstSp sndSp spFFst spGSnd eqSp =
    let compFF = compTriMor tp morF (triFstMor tp (tmDom morF) (tmDom morG) prodSp fstSp) spFFst
        compGS = compTriMor tp morG (triSndMor tp (tmDom morF) (tmDom morG) prodSp sndSp) spGSnd
     in triEqObj tp compFF compGS eqSp

-- | First pullback projection @p1 = fst . incl : X x_Z Y -> X@.
triPbP1Mor ::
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
        {z :: Type}
        {okZ :: z -> Type}
        {eqZ :: TPred prop (TriPair z z)}
        {relF :: TPred prop (TriPair x z)}
        {relG :: TPred prop (TriPair y z)}
        {eX :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {eY :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {eqXY :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {fx :: TPred prop (TriPair (TriPair x y) x)}
        {fy :: TPred prop (TriPair (TriPair x y) x)}
        {relFst :: TPred prop (TriPair (TriPair x y) x)}
        {sx :: TPred prop (TriPair (TriPair x y) y)}
        {sy :: TPred prop (TriPair (TriPair x y) y)}
        {relSnd :: TPred prop (TriPair (TriPair x y) y)}
        {ff12 :: TPred prop (TriTriple (TriPair x y) x z)}
        {ff23 :: TPred prop (TriTriple (TriPair x y) x z)}
        {ffm :: TPred prop (TriTriple (TriPair x y) x z)}
        {fFst :: TPred prop (TriPair (TriPair x y) z)}
        {gs12 :: TPred prop (TriTriple (TriPair x y) y z)}
        {gs23 :: TPred prop (TriTriple (TriPair x y) y z)}
        {gsm :: TPred prop (TriTriple (TriPair x y) y z)}
        {gSnd :: TPred prop (TriPair (TriPair x y) z)}
        {fgMeet :: TPred prop (TriPair (TriPair x y) z)}
        {exEq :: TPred prop (TriPair x y)}
        {eqDom :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {eqPb :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {p1a :: TPred prop (TriTriple (TriPair x y) (TriPair x y) x)}
        {p1b :: TPred prop (TriTriple (TriPair x y) (TriPair x y) x)}
        {p1m :: TPred prop (TriTriple (TriPair x y) (TriPair x y) x)}
        {p1 :: TPred prop (TriPair (TriPair x y) x)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMor prop ent meetR reidxR exR x okX eqX z okZ eqZ relF ->
    TriMor prop ent meetR reidxR exR y okY eqY z okZ eqZ relG ->
    TriProdEqSpec prop meetR reidxR x y okX okY eqX eqY eX eY eqXY ->
    TriFstSpec prop meetR reidxR x y okX okY eqX eqY fx fy relFst ->
    TriSndSpec prop meetR reidxR x y okX okY eqX eqY sx sy relSnd ->
    TriCompSpec prop meetR reidxR exR (TriPair x y) x z (PairOk x y okX okY) okX okZ relFst relF ff12 ff23 ffm fFst ->
    TriCompSpec prop meetR reidxR exR (TriPair x y) y z (PairOk x y okX okY) okY okZ relSnd relG gs12 gs23 gsm gSnd ->
    TriEqObjSpec prop meetR reidxR exR (TriPair x y) z (PairOk x y okX okY) okZ eqXY fFst gSnd fgMeet exEq eqDom eqPb ->
    TriCompSpec prop meetR reidxR exR (TriPair x y) (TriPair x y) x (PairOk x y okX okY) (PairOk x y okX okY) okX eqPb relFst p1a p1b p1m p1 ->
    TriMor prop ent meetR reidxR exR (TriPair x y) (PairOk x y okX okY) eqPb x okX eqX p1
triPbP1Mor tp morF morG prodSp fstSp sndSp spFFst spGSnd eqSp spP1 =
    let fstM = triFstMor tp (tmDom morF) (tmDom morG) prodSp fstSp
        sndM = triSndMor tp (tmDom morF) (tmDom morG) prodSp sndSp
        inclM = triEqInclMor tp (compTriMor tp morF fstM spFFst) (compTriMor tp morG sndM spGSnd) eqSp
     in compTriMor tp fstM inclM spP1

-- | Second pullback projection @p2 = snd . incl : X x_Z Y -> Y@.
triPbP2Mor ::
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
        {z :: Type}
        {okZ :: z -> Type}
        {eqZ :: TPred prop (TriPair z z)}
        {relF :: TPred prop (TriPair x z)}
        {relG :: TPred prop (TriPair y z)}
        {eX :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {eY :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {eqXY :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {fx :: TPred prop (TriPair (TriPair x y) x)}
        {fy :: TPred prop (TriPair (TriPair x y) x)}
        {relFst :: TPred prop (TriPair (TriPair x y) x)}
        {sx :: TPred prop (TriPair (TriPair x y) y)}
        {sy :: TPred prop (TriPair (TriPair x y) y)}
        {relSnd :: TPred prop (TriPair (TriPair x y) y)}
        {ff12 :: TPred prop (TriTriple (TriPair x y) x z)}
        {ff23 :: TPred prop (TriTriple (TriPair x y) x z)}
        {ffm :: TPred prop (TriTriple (TriPair x y) x z)}
        {fFst :: TPred prop (TriPair (TriPair x y) z)}
        {gs12 :: TPred prop (TriTriple (TriPair x y) y z)}
        {gs23 :: TPred prop (TriTriple (TriPair x y) y z)}
        {gsm :: TPred prop (TriTriple (TriPair x y) y z)}
        {gSnd :: TPred prop (TriPair (TriPair x y) z)}
        {fgMeet :: TPred prop (TriPair (TriPair x y) z)}
        {exEq :: TPred prop (TriPair x y)}
        {eqDom :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {eqPb :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {p2a :: TPred prop (TriTriple (TriPair x y) (TriPair x y) y)}
        {p2b :: TPred prop (TriTriple (TriPair x y) (TriPair x y) y)}
        {p2m :: TPred prop (TriTriple (TriPair x y) (TriPair x y) y)}
        {p2 :: TPred prop (TriPair (TriPair x y) y)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMor prop ent meetR reidxR exR x okX eqX z okZ eqZ relF ->
    TriMor prop ent meetR reidxR exR y okY eqY z okZ eqZ relG ->
    TriProdEqSpec prop meetR reidxR x y okX okY eqX eqY eX eY eqXY ->
    TriFstSpec prop meetR reidxR x y okX okY eqX eqY fx fy relFst ->
    TriSndSpec prop meetR reidxR x y okX okY eqX eqY sx sy relSnd ->
    TriCompSpec prop meetR reidxR exR (TriPair x y) x z (PairOk x y okX okY) okX okZ relFst relF ff12 ff23 ffm fFst ->
    TriCompSpec prop meetR reidxR exR (TriPair x y) y z (PairOk x y okX okY) okY okZ relSnd relG gs12 gs23 gsm gSnd ->
    TriEqObjSpec prop meetR reidxR exR (TriPair x y) z (PairOk x y okX okY) okZ eqXY fFst gSnd fgMeet exEq eqDom eqPb ->
    TriCompSpec prop meetR reidxR exR (TriPair x y) (TriPair x y) y (PairOk x y okX okY) (PairOk x y okX okY) okY eqPb relSnd p2a p2b p2m p2 ->
    TriMor prop ent meetR reidxR exR (TriPair x y) (PairOk x y okX okY) eqPb y okY eqY p2
triPbP2Mor tp morF morG prodSp fstSp sndSp spFFst spGSnd eqSp spP2 =
    let fstM = triFstMor tp (tmDom morF) (tmDom morG) prodSp fstSp
        sndM = triSndMor tp (tmDom morF) (tmDom morG) prodSp sndSp
        inclM = triEqInclMor tp (compTriMor tp morF fstM spFFst) (compTriMor tp morG sndM spGSnd) eqSp
     in compTriMor tp sndM inclM spP2

-- | Pullback commuting square: @f . p1 <=> g . p2@.
triPbSquare ::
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
        {z :: Type}
        {okZ :: z -> Type}
        {eqZ :: TPred prop (TriPair z z)}
        {relF :: TPred prop (TriPair x z)}
        {relG :: TPred prop (TriPair y z)}
        {eX :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {eY :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {eqXY :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {fx :: TPred prop (TriPair (TriPair x y) x)}
        {fy :: TPred prop (TriPair (TriPair x y) x)}
        {relFst :: TPred prop (TriPair (TriPair x y) x)}
        {sx :: TPred prop (TriPair (TriPair x y) y)}
        {sy :: TPred prop (TriPair (TriPair x y) y)}
        {relSnd :: TPred prop (TriPair (TriPair x y) y)}
        {ff12 :: TPred prop (TriTriple (TriPair x y) x z)}
        {ff23 :: TPred prop (TriTriple (TriPair x y) x z)}
        {ffm :: TPred prop (TriTriple (TriPair x y) x z)}
        {fFst :: TPred prop (TriPair (TriPair x y) z)}
        {gs12 :: TPred prop (TriTriple (TriPair x y) y z)}
        {gs23 :: TPred prop (TriTriple (TriPair x y) y z)}
        {gsm :: TPred prop (TriTriple (TriPair x y) y z)}
        {gSnd :: TPred prop (TriPair (TriPair x y) z)}
        {fgMeet :: TPred prop (TriPair (TriPair x y) z)}
        {exEq :: TPred prop (TriPair x y)}
        {eqDom :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {eqPb :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {p1a :: TPred prop (TriTriple (TriPair x y) (TriPair x y) x)}
        {p1b :: TPred prop (TriTriple (TriPair x y) (TriPair x y) x)}
        {p1m :: TPred prop (TriTriple (TriPair x y) (TriPair x y) x)}
        {p1 :: TPred prop (TriPair (TriPair x y) x)}
        {p2a :: TPred prop (TriTriple (TriPair x y) (TriPair x y) y)}
        {p2b :: TPred prop (TriTriple (TriPair x y) (TriPair x y) y)}
        {p2m :: TPred prop (TriTriple (TriPair x y) (TriPair x y) y)}
        {p2 :: TPred prop (TriPair (TriPair x y) y)}
        {fp1a :: TPred prop (TriTriple (TriPair x y) x z)}
        {fp1b :: TPred prop (TriTriple (TriPair x y) x z)}
        {fp1m :: TPred prop (TriTriple (TriPair x y) x z)}
        {fp1 :: TPred prop (TriPair (TriPair x y) z)}
        {gp2a :: TPred prop (TriTriple (TriPair x y) y z)}
        {gp2b :: TPred prop (TriTriple (TriPair x y) y z)}
        {gp2m :: TPred prop (TriTriple (TriPair x y) y z)}
        {gp2 :: TPred prop (TriPair (TriPair x y) z)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMor prop ent meetR reidxR exR x okX eqX z okZ eqZ relF ->
    TriMor prop ent meetR reidxR exR y okY eqY z okZ eqZ relG ->
    TriProdEqSpec prop meetR reidxR x y okX okY eqX eqY eX eY eqXY ->
    TriFstSpec prop meetR reidxR x y okX okY eqX eqY fx fy relFst ->
    TriSndSpec prop meetR reidxR x y okX okY eqX eqY sx sy relSnd ->
    TriCompSpec prop meetR reidxR exR (TriPair x y) x z (PairOk x y okX okY) okX okZ relFst relF ff12 ff23 ffm fFst ->
    TriCompSpec prop meetR reidxR exR (TriPair x y) y z (PairOk x y okX okY) okY okZ relSnd relG gs12 gs23 gsm gSnd ->
    TriEqObjSpec prop meetR reidxR exR (TriPair x y) z (PairOk x y okX okY) okZ eqXY fFst gSnd fgMeet exEq eqDom eqPb ->
    TriCompSpec prop meetR reidxR exR (TriPair x y) (TriPair x y) x (PairOk x y okX okY) (PairOk x y okX okY) okX eqPb relFst p1a p1b p1m p1 ->
    TriCompSpec prop meetR reidxR exR (TriPair x y) (TriPair x y) y (PairOk x y okX okY) (PairOk x y okX okY) okY eqPb relSnd p2a p2b p2m p2 ->
    TriCompSpec prop meetR reidxR exR (TriPair x y) x z (PairOk x y okX okY) okX okZ p1 relF fp1a fp1b fp1m fp1 ->
    TriCompSpec prop meetR reidxR exR (TriPair x y) y z (PairOk x y okX okY) okY okZ p2 relG gp2a gp2b gp2m gp2 ->
    TriMorEq prop ent (TriPair x y) (PairOk x y okX okY) z okZ fp1 gp2
triPbSquare tp morF morG prodSp fstSp sndSp spFFst spGSnd eqSp spP1 spP2 spFP1 spGP2 =
    let fstM = triFstMor tp (tmDom morF) (tmDom morG) prodSp fstSp
        sndM = triSndMor tp (tmDom morF) (tmDom morG) prodSp sndSp
        compFF = compTriMor tp morF fstM spFFst
        compGS = compTriMor tp morG sndM spGSnd
        inclM = triEqInclMor tp compFF compGS eqSp
     in case (triCompTot tp @(TriPair x y) @(TriPair x y) @z @(PairOk x y okX okY) @(PairOk x y okX okY) @okZ @eqPb @fFst, triCompTot tp @(TriPair x y) @(TriPair x y) @z @(PairOk x y okX okY) @(PairOk x y okX okY) @okZ @eqPb @gSnd) of
            (MkSome4 spFFI, MkSome4 spGSI) ->
                let e1 = triMorEqSym (triAssoc tp inclM fstM morF spP1 spFFst spFFI spFP1)
                    e2 = triEqForks tp compFF compGS eqSp spFFI spGSI
                    e3 = triAssoc tp inclM sndM morG spP2 spGSnd spGSI spGP2
                 in triMorEqTrans tp e1 (triMorEqTrans tp e2 e3)

-- | Pullback factoring morphism @<a, b> : W -> X x_Z Y@ for a commuting cone @(a, b)@.
triPbFactorMor ::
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
        {x :: Type}
        {okX :: x -> Type}
        {eqX :: TPred prop (TriPair x x)}
        {y :: Type}
        {okY :: y -> Type}
        {eqY :: TPred prop (TriPair y y)}
        {z :: Type}
        {okZ :: z -> Type}
        {eqZ :: TPred prop (TriPair z z)}
        {relF :: TPred prop (TriPair x z)}
        {relG :: TPred prop (TriPair y z)}
        {relA :: TPred prop (TriPair w x)}
        {relB :: TPred prop (TriPair w y)}
        {eX :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {eY :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {eqXY :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {fx :: TPred prop (TriPair (TriPair x y) x)}
        {fy :: TPred prop (TriPair (TriPair x y) x)}
        {relFst :: TPred prop (TriPair (TriPair x y) x)}
        {sx :: TPred prop (TriPair (TriPair x y) y)}
        {sy :: TPred prop (TriPair (TriPair x y) y)}
        {relSnd :: TPred prop (TriPair (TriPair x y) y)}
        {ff12 :: TPred prop (TriTriple (TriPair x y) x z)}
        {ff23 :: TPred prop (TriTriple (TriPair x y) x z)}
        {ffm :: TPred prop (TriTriple (TriPair x y) x z)}
        {fFst :: TPred prop (TriPair (TriPair x y) z)}
        {gs12 :: TPred prop (TriTriple (TriPair x y) y z)}
        {gs23 :: TPred prop (TriTriple (TriPair x y) y z)}
        {gsm :: TPred prop (TriTriple (TriPair x y) y z)}
        {gSnd :: TPred prop (TriPair (TriPair x y) z)}
        {fgMeet :: TPred prop (TriPair (TriPair x y) z)}
        {exEq :: TPred prop (TriPair x y)}
        {eqDom :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {eqPb :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {pa :: TPred prop (TriPair w (TriPair x y))}
        {pb :: TPred prop (TriPair w (TriPair x y))}
        {relP :: TPred prop (TriPair w (TriPair x y))}
        {fa12 :: TPred prop (TriTriple w x z)}
        {fa23 :: TPred prop (TriTriple w x z)}
        {fam :: TPred prop (TriTriple w x z)}
        {fa :: TPred prop (TriPair w z)}
        {gb12 :: TPred prop (TriTriple w y z)}
        {gb23 :: TPred prop (TriTriple w y z)}
        {gbm :: TPred prop (TriTriple w y z)}
        {gb :: TPred prop (TriPair w z)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMor prop ent meetR reidxR exR x okX eqX z okZ eqZ relF ->
    TriMor prop ent meetR reidxR exR y okY eqY z okZ eqZ relG ->
    TriProdEqSpec prop meetR reidxR x y okX okY eqX eqY eX eY eqXY ->
    TriFstSpec prop meetR reidxR x y okX okY eqX eqY fx fy relFst ->
    TriSndSpec prop meetR reidxR x y okX okY eqX eqY sx sy relSnd ->
    TriCompSpec prop meetR reidxR exR (TriPair x y) x z (PairOk x y okX okY) okX okZ relFst relF ff12 ff23 ffm fFst ->
    TriCompSpec prop meetR reidxR exR (TriPair x y) y z (PairOk x y okX okY) okY okZ relSnd relG gs12 gs23 gsm gSnd ->
    TriEqObjSpec prop meetR reidxR exR (TriPair x y) z (PairOk x y okX okY) okZ eqXY fFst gSnd fgMeet exEq eqDom eqPb ->
    TriMor prop ent meetR reidxR exR w okW eqW x okX eqX relA ->
    TriMor prop ent meetR reidxR exR w okW eqW y okY eqY relB ->
    TriPairMorSpec prop meetR reidxR w x y okW okX okY relA relB pa pb relP ->
    TriCompSpec prop meetR reidxR exR w x z okW okX okZ relA relF fa12 fa23 fam fa ->
    TriCompSpec prop meetR reidxR exR w y z okW okY okZ relB relG gb12 gb23 gbm gb ->
    TriMorEq prop ent w okW z okZ fa gb ->
    TriMor prop ent meetR reidxR exR w okW eqW (TriPair x y) (PairOk x y okX okY) eqPb relP
triPbFactorMor tp morF morG prodSp fstSp sndSp spFFst spGSnd eqSp morA morB pairSp spFA spGB eqFAGB =
    let fstM = triFstMor tp (tmDom morF) (tmDom morG) prodSp fstSp
        sndM = triSndMor tp (tmDom morF) (tmDom morG) prodSp sndSp
        compFF = compTriMor tp morF fstM spFFst
        compGS = compTriMor tp morG sndM spGSnd
        pairM = triPairMor tp morA morB prodSp pairSp
     in case (triCompTot tp @w @(TriPair x y) @x @okW @(PairOk x y okX okY) @okX @relP @relFst, triCompTot tp @w @(TriPair x y) @y @okW @(PairOk x y okX okY) @okY @relP @relSnd, triCompTot tp @w @(TriPair x y) @z @okW @(PairOk x y okX okY) @okZ @relP @fFst, triCompTot tp @w @(TriPair x y) @z @okW @(PairOk x y okX okY) @okZ @relP @gSnd) of
            (MkSome4 @_ @_ @_ @fstP spFstP, MkSome4 @_ @_ @_ @sndP spSndP, MkSome4 spFFP, MkSome4 spGSP) ->
                case (triCompTot tp @w @x @z @okW @okX @okZ @fstP @relF, triCompTot tp @w @y @z @okW @okY @okZ @sndP @relG) of
                    (MkSome4 spFFstP, MkSome4 spGSndP) ->
                        let e1 = triAssoc tp pairM fstM morF spFstP spFFst spFFP spFFstP
                            e2 = triCompCong tp spFFstP spFA (triProdBeta1 tp morA morB prodSp fstSp pairSp spFstP) (triMorEqRefl tp)
                            e3 = triMorEqSym (triCompCong tp spGSndP spGB (triProdBeta2 tp morA morB prodSp sndSp pairSp spSndP) (triMorEqRefl tp))
                            e4 = triMorEqSym (triAssoc tp pairM sndM morG spSndP spGSnd spGSP spGSndP)
                            eqCone = triMorEqTrans tp e1 (triMorEqTrans tp e2 (triMorEqTrans tp eqFAGB (triMorEqTrans tp e3 e4)))
                         in triEqFactorMor tp compFF compGS eqSp pairM spFFP spGSP eqCone

-- | Pullback beta law 1: @p1 . <a, b> <=> a@.
triPbBeta1 ::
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
        {x :: Type}
        {okX :: x -> Type}
        {eqX :: TPred prop (TriPair x x)}
        {y :: Type}
        {okY :: y -> Type}
        {eqY :: TPred prop (TriPair y y)}
        {z :: Type}
        {okZ :: z -> Type}
        {eqZ :: TPred prop (TriPair z z)}
        {relF :: TPred prop (TriPair x z)}
        {relG :: TPred prop (TriPair y z)}
        {relA :: TPred prop (TriPair w x)}
        {relB :: TPred prop (TriPair w y)}
        {eX :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {eY :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {eqXY :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {fx :: TPred prop (TriPair (TriPair x y) x)}
        {fy :: TPred prop (TriPair (TriPair x y) x)}
        {relFst :: TPred prop (TriPair (TriPair x y) x)}
        {sx :: TPred prop (TriPair (TriPair x y) y)}
        {sy :: TPred prop (TriPair (TriPair x y) y)}
        {relSnd :: TPred prop (TriPair (TriPair x y) y)}
        {ff12 :: TPred prop (TriTriple (TriPair x y) x z)}
        {ff23 :: TPred prop (TriTriple (TriPair x y) x z)}
        {ffm :: TPred prop (TriTriple (TriPair x y) x z)}
        {fFst :: TPred prop (TriPair (TriPair x y) z)}
        {gs12 :: TPred prop (TriTriple (TriPair x y) y z)}
        {gs23 :: TPred prop (TriTriple (TriPair x y) y z)}
        {gsm :: TPred prop (TriTriple (TriPair x y) y z)}
        {gSnd :: TPred prop (TriPair (TriPair x y) z)}
        {fgMeet :: TPred prop (TriPair (TriPair x y) z)}
        {exEq :: TPred prop (TriPair x y)}
        {eqDom :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {eqPb :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {p1a :: TPred prop (TriTriple (TriPair x y) (TriPair x y) x)}
        {p1b :: TPred prop (TriTriple (TriPair x y) (TriPair x y) x)}
        {p1m :: TPred prop (TriTriple (TriPair x y) (TriPair x y) x)}
        {p1 :: TPred prop (TriPair (TriPair x y) x)}
        {pa :: TPred prop (TriPair w (TriPair x y))}
        {pb :: TPred prop (TriPair w (TriPair x y))}
        {relP :: TPred prop (TriPair w (TriPair x y))}
        {fa12 :: TPred prop (TriTriple w x z)}
        {fa23 :: TPred prop (TriTriple w x z)}
        {fam :: TPred prop (TriTriple w x z)}
        {fa :: TPred prop (TriPair w z)}
        {gb12 :: TPred prop (TriTriple w y z)}
        {gb23 :: TPred prop (TriTriple w y z)}
        {gbm :: TPred prop (TriTriple w y z)}
        {gb :: TPred prop (TriPair w z)}
        {c12 :: TPred prop (TriTriple w (TriPair x y) x)}
        {c23 :: TPred prop (TriTriple w (TriPair x y) x)}
        {cm :: TPred prop (TriTriple w (TriPair x y) x)}
        {p1u :: TPred prop (TriPair w x)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMor prop ent meetR reidxR exR x okX eqX z okZ eqZ relF ->
    TriMor prop ent meetR reidxR exR y okY eqY z okZ eqZ relG ->
    TriProdEqSpec prop meetR reidxR x y okX okY eqX eqY eX eY eqXY ->
    TriFstSpec prop meetR reidxR x y okX okY eqX eqY fx fy relFst ->
    TriSndSpec prop meetR reidxR x y okX okY eqX eqY sx sy relSnd ->
    TriCompSpec prop meetR reidxR exR (TriPair x y) x z (PairOk x y okX okY) okX okZ relFst relF ff12 ff23 ffm fFst ->
    TriCompSpec prop meetR reidxR exR (TriPair x y) y z (PairOk x y okX okY) okY okZ relSnd relG gs12 gs23 gsm gSnd ->
    TriEqObjSpec prop meetR reidxR exR (TriPair x y) z (PairOk x y okX okY) okZ eqXY fFst gSnd fgMeet exEq eqDom eqPb ->
    TriCompSpec prop meetR reidxR exR (TriPair x y) (TriPair x y) x (PairOk x y okX okY) (PairOk x y okX okY) okX eqPb relFst p1a p1b p1m p1 ->
    TriMor prop ent meetR reidxR exR w okW eqW x okX eqX relA ->
    TriMor prop ent meetR reidxR exR w okW eqW y okY eqY relB ->
    TriPairMorSpec prop meetR reidxR w x y okW okX okY relA relB pa pb relP ->
    TriCompSpec prop meetR reidxR exR w x z okW okX okZ relA relF fa12 fa23 fam fa ->
    TriCompSpec prop meetR reidxR exR w y z okW okY okZ relB relG gb12 gb23 gbm gb ->
    TriMorEq prop ent w okW z okZ fa gb ->
    TriCompSpec prop meetR reidxR exR w (TriPair x y) x okW (PairOk x y okX okY) okX relP p1 c12 c23 cm p1u ->
    TriMorEq prop ent w okW x okX p1u relA
triPbBeta1 tp morF morG prodSp fstSp sndSp spFFst spGSnd eqSp spP1 morA morB pairSp spFA spGB eqFAGB spP1U =
    let fstM = triFstMor tp (tmDom morF) (tmDom morG) prodSp fstSp
        sndM = triSndMor tp (tmDom morF) (tmDom morG) prodSp sndSp
        inclM = triEqInclMor tp (compTriMor tp morF fstM spFFst) (compTriMor tp morG sndM spGSnd) eqSp
        facM = triPbFactorMor tp morF morG prodSp fstSp sndSp spFFst spGSnd eqSp morA morB pairSp spFA spGB eqFAGB
     in case (triCompTot tp @w @(TriPair x y) @(TriPair x y) @okW @(PairOk x y okX okY) @(PairOk x y okX okY) @relP @eqPb, triCompTot tp @w @(TriPair x y) @x @okW @(PairOk x y okX okY) @okX @relP @relFst) of
            (MkSome4 @_ @_ @_ @iu spIU, MkSome4 spFstP) ->
                case triCompTot tp @w @(TriPair x y) @x @okW @(PairOk x y okX okY) @okX @iu @relFst of
                    MkSome4 spFstIU ->
                        let e1 = triAssoc tp facM inclM fstM spIU spP1 spP1U spFstIU
                            e2 = triCompCong tp spFstIU spFstP (triIdLeft tp facM spIU) (triMorEqRefl tp)
                            e3 = triProdBeta1 tp morA morB prodSp fstSp pairSp spFstP
                         in triMorEqTrans tp e1 (triMorEqTrans tp e2 e3)

-- | Pullback beta law 2: @p2 . <a, b> <=> b@.
triPbBeta2 ::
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
        {x :: Type}
        {okX :: x -> Type}
        {eqX :: TPred prop (TriPair x x)}
        {y :: Type}
        {okY :: y -> Type}
        {eqY :: TPred prop (TriPair y y)}
        {z :: Type}
        {okZ :: z -> Type}
        {eqZ :: TPred prop (TriPair z z)}
        {relF :: TPred prop (TriPair x z)}
        {relG :: TPred prop (TriPair y z)}
        {relA :: TPred prop (TriPair w x)}
        {relB :: TPred prop (TriPair w y)}
        {eX :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {eY :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {eqXY :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {fx :: TPred prop (TriPair (TriPair x y) x)}
        {fy :: TPred prop (TriPair (TriPair x y) x)}
        {relFst :: TPred prop (TriPair (TriPair x y) x)}
        {sx :: TPred prop (TriPair (TriPair x y) y)}
        {sy :: TPred prop (TriPair (TriPair x y) y)}
        {relSnd :: TPred prop (TriPair (TriPair x y) y)}
        {ff12 :: TPred prop (TriTriple (TriPair x y) x z)}
        {ff23 :: TPred prop (TriTriple (TriPair x y) x z)}
        {ffm :: TPred prop (TriTriple (TriPair x y) x z)}
        {fFst :: TPred prop (TriPair (TriPair x y) z)}
        {gs12 :: TPred prop (TriTriple (TriPair x y) y z)}
        {gs23 :: TPred prop (TriTriple (TriPair x y) y z)}
        {gsm :: TPred prop (TriTriple (TriPair x y) y z)}
        {gSnd :: TPred prop (TriPair (TriPair x y) z)}
        {fgMeet :: TPred prop (TriPair (TriPair x y) z)}
        {exEq :: TPred prop (TriPair x y)}
        {eqDom :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {eqPb :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {p2a :: TPred prop (TriTriple (TriPair x y) (TriPair x y) y)}
        {p2b :: TPred prop (TriTriple (TriPair x y) (TriPair x y) y)}
        {p2m :: TPred prop (TriTriple (TriPair x y) (TriPair x y) y)}
        {p2 :: TPred prop (TriPair (TriPair x y) y)}
        {pa :: TPred prop (TriPair w (TriPair x y))}
        {pb :: TPred prop (TriPair w (TriPair x y))}
        {relP :: TPred prop (TriPair w (TriPair x y))}
        {fa12 :: TPred prop (TriTriple w x z)}
        {fa23 :: TPred prop (TriTriple w x z)}
        {fam :: TPred prop (TriTriple w x z)}
        {fa :: TPred prop (TriPair w z)}
        {gb12 :: TPred prop (TriTriple w y z)}
        {gb23 :: TPred prop (TriTriple w y z)}
        {gbm :: TPred prop (TriTriple w y z)}
        {gb :: TPred prop (TriPair w z)}
        {c12 :: TPred prop (TriTriple w (TriPair x y) y)}
        {c23 :: TPred prop (TriTriple w (TriPair x y) y)}
        {cm :: TPred prop (TriTriple w (TriPair x y) y)}
        {p2u :: TPred prop (TriPair w y)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMor prop ent meetR reidxR exR x okX eqX z okZ eqZ relF ->
    TriMor prop ent meetR reidxR exR y okY eqY z okZ eqZ relG ->
    TriProdEqSpec prop meetR reidxR x y okX okY eqX eqY eX eY eqXY ->
    TriFstSpec prop meetR reidxR x y okX okY eqX eqY fx fy relFst ->
    TriSndSpec prop meetR reidxR x y okX okY eqX eqY sx sy relSnd ->
    TriCompSpec prop meetR reidxR exR (TriPair x y) x z (PairOk x y okX okY) okX okZ relFst relF ff12 ff23 ffm fFst ->
    TriCompSpec prop meetR reidxR exR (TriPair x y) y z (PairOk x y okX okY) okY okZ relSnd relG gs12 gs23 gsm gSnd ->
    TriEqObjSpec prop meetR reidxR exR (TriPair x y) z (PairOk x y okX okY) okZ eqXY fFst gSnd fgMeet exEq eqDom eqPb ->
    TriCompSpec prop meetR reidxR exR (TriPair x y) (TriPair x y) y (PairOk x y okX okY) (PairOk x y okX okY) okY eqPb relSnd p2a p2b p2m p2 ->
    TriMor prop ent meetR reidxR exR w okW eqW x okX eqX relA ->
    TriMor prop ent meetR reidxR exR w okW eqW y okY eqY relB ->
    TriPairMorSpec prop meetR reidxR w x y okW okX okY relA relB pa pb relP ->
    TriCompSpec prop meetR reidxR exR w x z okW okX okZ relA relF fa12 fa23 fam fa ->
    TriCompSpec prop meetR reidxR exR w y z okW okY okZ relB relG gb12 gb23 gbm gb ->
    TriMorEq prop ent w okW z okZ fa gb ->
    TriCompSpec prop meetR reidxR exR w (TriPair x y) y okW (PairOk x y okX okY) okY relP p2 c12 c23 cm p2u ->
    TriMorEq prop ent w okW y okY p2u relB
triPbBeta2 tp morF morG prodSp fstSp sndSp spFFst spGSnd eqSp spP2 morA morB pairSp spFA spGB eqFAGB spP2U =
    let fstM = triFstMor tp (tmDom morF) (tmDom morG) prodSp fstSp
        sndM = triSndMor tp (tmDom morF) (tmDom morG) prodSp sndSp
        inclM = triEqInclMor tp (compTriMor tp morF fstM spFFst) (compTriMor tp morG sndM spGSnd) eqSp
        facM = triPbFactorMor tp morF morG prodSp fstSp sndSp spFFst spGSnd eqSp morA morB pairSp spFA spGB eqFAGB
     in case (triCompTot tp @w @(TriPair x y) @(TriPair x y) @okW @(PairOk x y okX okY) @(PairOk x y okX okY) @relP @eqPb, triCompTot tp @w @(TriPair x y) @y @okW @(PairOk x y okX okY) @okY @relP @relSnd) of
            (MkSome4 @_ @_ @_ @iu spIU, MkSome4 spSndP) ->
                case triCompTot tp @w @(TriPair x y) @y @okW @(PairOk x y okX okY) @okY @iu @relSnd of
                    MkSome4 spSndIU ->
                        let e1 = triAssoc tp facM inclM sndM spIU spP2 spP2U spSndIU
                            e2 = triCompCong tp spSndIU spSndP (triIdLeft tp facM spIU) (triMorEqRefl tp)
                            e3 = triProdBeta2 tp morA morB prodSp sndSp pairSp spSndP
                         in triMorEqTrans tp e1 (triMorEqTrans tp e2 e3)

-- | Pullback uniqueness law: if @p1 . k <=> a@ and @p2 . k <=> b@, then @k <=> <a, b>@.
triPbUnique ::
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
        {x :: Type}
        {okX :: x -> Type}
        {eqX :: TPred prop (TriPair x x)}
        {y :: Type}
        {okY :: y -> Type}
        {eqY :: TPred prop (TriPair y y)}
        {z :: Type}
        {okZ :: z -> Type}
        {eqZ :: TPred prop (TriPair z z)}
        {relF :: TPred prop (TriPair x z)}
        {relG :: TPred prop (TriPair y z)}
        {relA :: TPred prop (TriPair w x)}
        {relB :: TPred prop (TriPair w y)}
        {relK :: TPred prop (TriPair w (TriPair x y))}
        {eX :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {eY :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {eqXY :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {fx :: TPred prop (TriPair (TriPair x y) x)}
        {fy :: TPred prop (TriPair (TriPair x y) x)}
        {relFst :: TPred prop (TriPair (TriPair x y) x)}
        {sx :: TPred prop (TriPair (TriPair x y) y)}
        {sy :: TPred prop (TriPair (TriPair x y) y)}
        {relSnd :: TPred prop (TriPair (TriPair x y) y)}
        {ff12 :: TPred prop (TriTriple (TriPair x y) x z)}
        {ff23 :: TPred prop (TriTriple (TriPair x y) x z)}
        {ffm :: TPred prop (TriTriple (TriPair x y) x z)}
        {fFst :: TPred prop (TriPair (TriPair x y) z)}
        {gs12 :: TPred prop (TriTriple (TriPair x y) y z)}
        {gs23 :: TPred prop (TriTriple (TriPair x y) y z)}
        {gsm :: TPred prop (TriTriple (TriPair x y) y z)}
        {gSnd :: TPred prop (TriPair (TriPair x y) z)}
        {fgMeet :: TPred prop (TriPair (TriPair x y) z)}
        {exEq :: TPred prop (TriPair x y)}
        {eqDom :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {eqPb :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {p1a :: TPred prop (TriTriple (TriPair x y) (TriPair x y) x)}
        {p1b :: TPred prop (TriTriple (TriPair x y) (TriPair x y) x)}
        {p1m :: TPred prop (TriTriple (TriPair x y) (TriPair x y) x)}
        {p1 :: TPred prop (TriPair (TriPair x y) x)}
        {p2a :: TPred prop (TriTriple (TriPair x y) (TriPair x y) y)}
        {p2b :: TPred prop (TriTriple (TriPair x y) (TriPair x y) y)}
        {p2m :: TPred prop (TriTriple (TriPair x y) (TriPair x y) y)}
        {p2 :: TPred prop (TriPair (TriPair x y) y)}
        {pa :: TPred prop (TriPair w (TriPair x y))}
        {pb :: TPred prop (TriPair w (TriPair x y))}
        {relP :: TPred prop (TriPair w (TriPair x y))}
        {fa12 :: TPred prop (TriTriple w x z)}
        {fa23 :: TPred prop (TriTriple w x z)}
        {fam :: TPred prop (TriTriple w x z)}
        {fa :: TPred prop (TriPair w z)}
        {gb12 :: TPred prop (TriTriple w y z)}
        {gb23 :: TPred prop (TriTriple w y z)}
        {gbm :: TPred prop (TriTriple w y z)}
        {gb :: TPred prop (TriPair w z)}
        {k1a :: TPred prop (TriTriple w (TriPair x y) x)}
        {k1b :: TPred prop (TriTriple w (TriPair x y) x)}
        {k1m :: TPred prop (TriTriple w (TriPair x y) x)}
        {p1k :: TPred prop (TriPair w x)}
        {k2a :: TPred prop (TriTriple w (TriPair x y) y)}
        {k2b :: TPred prop (TriTriple w (TriPair x y) y)}
        {k2m :: TPred prop (TriTriple w (TriPair x y) y)}
        {p2k :: TPred prop (TriPair w y)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMor prop ent meetR reidxR exR x okX eqX z okZ eqZ relF ->
    TriMor prop ent meetR reidxR exR y okY eqY z okZ eqZ relG ->
    TriProdEqSpec prop meetR reidxR x y okX okY eqX eqY eX eY eqXY ->
    TriFstSpec prop meetR reidxR x y okX okY eqX eqY fx fy relFst ->
    TriSndSpec prop meetR reidxR x y okX okY eqX eqY sx sy relSnd ->
    TriCompSpec prop meetR reidxR exR (TriPair x y) x z (PairOk x y okX okY) okX okZ relFst relF ff12 ff23 ffm fFst ->
    TriCompSpec prop meetR reidxR exR (TriPair x y) y z (PairOk x y okX okY) okY okZ relSnd relG gs12 gs23 gsm gSnd ->
    TriEqObjSpec prop meetR reidxR exR (TriPair x y) z (PairOk x y okX okY) okZ eqXY fFst gSnd fgMeet exEq eqDom eqPb ->
    TriCompSpec prop meetR reidxR exR (TriPair x y) (TriPair x y) x (PairOk x y okX okY) (PairOk x y okX okY) okX eqPb relFst p1a p1b p1m p1 ->
    TriCompSpec prop meetR reidxR exR (TriPair x y) (TriPair x y) y (PairOk x y okX okY) (PairOk x y okX okY) okY eqPb relSnd p2a p2b p2m p2 ->
    TriMor prop ent meetR reidxR exR w okW eqW x okX eqX relA ->
    TriMor prop ent meetR reidxR exR w okW eqW y okY eqY relB ->
    TriPairMorSpec prop meetR reidxR w x y okW okX okY relA relB pa pb relP ->
    TriCompSpec prop meetR reidxR exR w x z okW okX okZ relA relF fa12 fa23 fam fa ->
    TriCompSpec prop meetR reidxR exR w y z okW okY okZ relB relG gb12 gb23 gbm gb ->
    TriMorEq prop ent w okW z okZ fa gb ->
    TriMor prop ent meetR reidxR exR w okW eqW (TriPair x y) (PairOk x y okX okY) eqPb relK ->
    TriCompSpec prop meetR reidxR exR w (TriPair x y) x okW (PairOk x y okX okY) okX relK p1 k1a k1b k1m p1k ->
    TriCompSpec prop meetR reidxR exR w (TriPair x y) y okW (PairOk x y okX okY) okY relK p2 k2a k2b k2m p2k ->
    TriMorEq prop ent w okW x okX p1k relA ->
    TriMorEq prop ent w okW y okY p2k relB ->
    TriMorEq prop ent w okW (TriPair x y) (PairOk x y okX okY) relK relP
triPbUnique tp morF morG prodSp fstSp sndSp spFFst spGSnd eqSp spP1 spP2 morA morB pairSp _ _ _ morK spP1K spP2K eq1 eq2 =
    let fstM = triFstMor tp (tmDom morF) (tmDom morG) prodSp fstSp
        sndM = triSndMor tp (tmDom morF) (tmDom morG) prodSp sndSp
        inclM = triEqInclMor tp (compTriMor tp morF fstM spFFst) (compTriMor tp morG sndM spGSnd) eqSp
     in case triCompTot tp @w @(TriPair x y) @(TriPair x y) @okW @(PairOk x y okX okY) @(PairOk x y okX okY) @relK @eqPb of
            MkSome4 @_ @_ @_ @ik spIK ->
                let ikM = compTriMor tp inclM morK spIK
                 in case (triCompTot tp @w @(TriPair x y) @x @okW @(PairOk x y okX okY) @okX @ik @relFst, triCompTot tp @w @(TriPair x y) @y @okW @(PairOk x y okX okY) @okY @ik @relSnd) of
                        (MkSome4 spFstIK, MkSome4 spSndIK) ->
                            let eqFst = triMorEqTrans tp (triMorEqSym (triAssoc tp morK inclM fstM spIK spP1 spP1K spFstIK)) eq1
                                eqSnd = triMorEqTrans tp (triMorEqSym (triAssoc tp morK inclM sndM spIK spP2 spP2K spSndIK)) eq2
                                eqIKP = triProdUnique tp morA morB prodSp fstSp sndSp pairSp ikM spFstIK spSndIK eqFst eqSnd
                             in triMorEqTrans tp (triMorEqSym (triIdLeft tp morK spIK)) eqIKP

-- | Continuation-passing builder for pullbacks in @Set[P]@, avoiding deep existential unpacking.
withTriPb ::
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
        {z :: Type}
        {okZ :: z -> Type}
        {eqZ :: TPred prop (TriPair z z)}
        {relF :: TPred prop (TriPair x z)}
        {relG :: TPred prop (TriPair y z)}
        (r :: Type).
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMor prop ent meetR reidxR exR x okX eqX z okZ eqZ relF ->
    TriMor prop ent meetR reidxR exR y okY eqY z okZ eqZ relG ->
    ( forall
        (eX :: TPred prop (TriPair (TriPair x y) (TriPair x y)))
        (eY :: TPred prop (TriPair (TriPair x y) (TriPair x y)))
        (eqXY :: TPred prop (TriPair (TriPair x y) (TriPair x y)))
        (fx :: TPred prop (TriPair (TriPair x y) x))
        (fy :: TPred prop (TriPair (TriPair x y) x))
        (relFst :: TPred prop (TriPair (TriPair x y) x))
        (sx :: TPred prop (TriPair (TriPair x y) y))
        (sy :: TPred prop (TriPair (TriPair x y) y))
        (relSnd :: TPred prop (TriPair (TriPair x y) y))
        (ff12 :: TPred prop (TriTriple (TriPair x y) x z))
        (ff23 :: TPred prop (TriTriple (TriPair x y) x z))
        (ffm :: TPred prop (TriTriple (TriPair x y) x z))
        (fFst :: TPred prop (TriPair (TriPair x y) z))
        (gs12 :: TPred prop (TriTriple (TriPair x y) y z))
        (gs23 :: TPred prop (TriTriple (TriPair x y) y z))
        (gsm :: TPred prop (TriTriple (TriPair x y) y z))
        (gSnd :: TPred prop (TriPair (TriPair x y) z))
        (fgMeet :: TPred prop (TriPair (TriPair x y) z))
        (exEq :: TPred prop (TriPair x y))
        (eqDom :: TPred prop (TriPair (TriPair x y) (TriPair x y)))
        (eqPb :: TPred prop (TriPair (TriPair x y) (TriPair x y)))
        (p1a :: TPred prop (TriTriple (TriPair x y) (TriPair x y) x))
        (p1b :: TPred prop (TriTriple (TriPair x y) (TriPair x y) x))
        (p1m :: TPred prop (TriTriple (TriPair x y) (TriPair x y) x))
        (p1 :: TPred prop (TriPair (TriPair x y) x))
        (p2a :: TPred prop (TriTriple (TriPair x y) (TriPair x y) y))
        (p2b :: TPred prop (TriTriple (TriPair x y) (TriPair x y) y))
        (p2m :: TPred prop (TriTriple (TriPair x y) (TriPair x y) y))
        (p2 :: TPred prop (TriPair (TriPair x y) y)).
      TriProdEqSpec prop meetR reidxR x y okX okY eqX eqY eX eY eqXY ->
      TriFstSpec prop meetR reidxR x y okX okY eqX eqY fx fy relFst ->
      TriSndSpec prop meetR reidxR x y okX okY eqX eqY sx sy relSnd ->
      TriCompSpec prop meetR reidxR exR (TriPair x y) x z (PairOk x y okX okY) okX okZ relFst relF ff12 ff23 ffm fFst ->
      TriCompSpec prop meetR reidxR exR (TriPair x y) y z (PairOk x y okX okY) okY okZ relSnd relG gs12 gs23 gsm gSnd ->
      TriEqObjSpec prop meetR reidxR exR (TriPair x y) z (PairOk x y okX okY) okZ eqXY fFst gSnd fgMeet exEq eqDom eqPb ->
      TriCompSpec prop meetR reidxR exR (TriPair x y) (TriPair x y) x (PairOk x y okX okY) (PairOk x y okX okY) okX eqPb relFst p1a p1b p1m p1 ->
      TriCompSpec prop meetR reidxR exR (TriPair x y) (TriPair x y) y (PairOk x y okX okY) (PairOk x y okX okY) okY eqPb relSnd p2a p2b p2m p2 ->
      r
    ) ->
    r
withTriPb tp _ _ k =
    case (triProdObjTot tp @x @y @okX @okY @eqX @eqY, triFstTot tp @x @y @okX @okY @eqX @eqY, triSndTot tp @x @y @okX @okY @eqX @eqY) of
        (MkSome3 @_ @_ @eqXY prodSp, MkSome3 @_ @_ @relFst fstSp, MkSome3 @_ @_ @relSnd sndSp) ->
            case (triCompTot tp @(TriPair x y) @x @z @(PairOk x y okX okY) @okX @okZ @relFst @relF, triCompTot tp @(TriPair x y) @y @z @(PairOk x y okX okY) @okY @okZ @relSnd @relG) of
                (MkSome4 @_ @_ @_ @fFst spFFst, MkSome4 @_ @_ @_ @gSnd spGSnd) ->
                    case triEqObjTot tp @(TriPair x y) @z @(PairOk x y okX okY) @okZ @eqXY @fFst @gSnd of
                        MkSome4 @_ @_ @_ @eqPb eqSp ->
                            case (triCompTot tp @(TriPair x y) @(TriPair x y) @x @(PairOk x y okX okY) @(PairOk x y okX okY) @okX @eqPb @relFst, triCompTot tp @(TriPair x y) @(TriPair x y) @y @(PairOk x y okX okY) @(PairOk x y okX okY) @okY @eqPb @relSnd) of
                                (MkSome4 spP1, MkSome4 spP2) ->
                                    k prodSp fstSp sndSp spFFst spGSnd eqSp spP1 spP2

-- ---------------------------------------------------------------------------
-- 8. Monomorphisms and constructive injectivity
-- ---------------------------------------------------------------------------

-- | Monomorphism predicate in @Set[P]@: @m . u <=> m . v@ implies @u <=> v@.
type TriIsMono ::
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
data TriIsMono prop ent meetR reidxR exR s okS eqS x okX eqX relM where
    MkTriIsMono ::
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
        ( forall
            (w :: Type)
            (okW :: w -> Type)
            (eqW :: TPred prop (TriPair w w))
            (u :: TPred prop (TriPair w s))
            (v :: TPred prop (TriPair w s))
            (u12 :: TPred prop (TriTriple w s x))
            (u23 :: TPred prop (TriTriple w s x))
            (um :: TPred prop (TriTriple w s x))
            (mu :: TPred prop (TriPair w x))
            (v12 :: TPred prop (TriTriple w s x))
            (v23 :: TPred prop (TriTriple w s x))
            (vm :: TPred prop (TriTriple w s x))
            (mv :: TPred prop (TriPair w x)).
          TriMor prop ent meetR reidxR exR w okW eqW s okS eqS u ->
          TriMor prop ent meetR reidxR exR w okW eqW s okS eqS v ->
          TriCompSpec prop meetR reidxR exR w s x okW okS okX u relM u12 u23 um mu ->
          TriCompSpec prop meetR reidxR exR w s x okW okS okX v relM v12 v23 vm mv ->
          TriMorEq prop ent w okW x okX mu mv ->
          TriMorEq prop ent w okW s okS u v
        ) ->
        TriIsMono prop ent meetR reidxR exR s okS eqS x okX eqX relM

-- | Internal injectivity of a functional relation: @m(s1, x) /\ m(s2, x) |- eqS(s1, s2)@.
type TriIsInj ::
    forall (prop :: Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type) ->
    forall (s :: Type) ->
    (s -> Type) ->
    TPred prop (TriPair s s) ->
    forall (x :: Type) ->
    (x -> Type) ->
    TPred prop (TriPair s x) ->
    Type
type TriIsInj prop ent meetR reidxR s okS eqS x okX relM =
    forall
        {m13 :: TPred prop (TriTriple s s x)}
        {m23 :: TPred prop (TriTriple s s x)}
        {e12 :: TPred prop (TriTriple s s x)}
        {mm :: TPred prop (TriTriple s s x)}.
    reidxR (TriTriple s s x) (TriPair s x) (TripleOk s s x okS okS okX) (PairOk s x okS okX) (Proj13Rel s s x) relM m13 ->
    reidxR (TriTriple s s x) (TriPair s x) (TripleOk s s x okS okS okX) (PairOk s x okS okX) (Proj23Rel s s x) relM m23 ->
    reidxR (TriTriple s s x) (TriPair s s) (TripleOk s s x okS okS okX) (PairOk s s okS okS) (Proj12Rel s s x) eqS e12 ->
    meetR (TriTriple s s x) (TripleOk s s x okS okS okX) m13 m23 mm ->
    ent (TriTriple s s x) (TripleOk s s x okS okS okX) mm e12

-- | Every equalizer inclusion @incl : Eq(f, g) -> X@ is a monomorphism.
triEqInclIsMono ::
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
        {relG :: TPred prop (TriPair x y)}
        {fgMeet :: TPred prop (TriPair x y)}
        {exEq :: TPred prop x}
        {eqDom :: TPred prop (TriPair x x)}
        {eqE :: TPred prop (TriPair x x)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMor prop ent meetR reidxR exR x okX eqX y okY eqY relF ->
    TriMor prop ent meetR reidxR exR x okX eqX y okY eqY relG ->
    TriEqObjSpec prop meetR reidxR exR x y okX okY eqX relF relG fgMeet exEq eqDom eqE ->
    TriIsMono prop ent meetR reidxR exR x okX eqE x okX eqX eqE
triEqInclIsMono tp _ _ _ =
    MkTriIsMono (\morU morV spIU spIV eqIUIV -> triMorEqTrans tp (triMorEqSym (triIdLeft tp morU spIU)) (triMorEqTrans tp eqIUIV (triIdLeft tp morV spIV)))

-- | Internally injective morphisms in @Set[P]@ are monomorphisms.
triInjToMono ::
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
    TriMor prop ent meetR reidxR exR s okS eqS x okX eqX relM ->
    TriIsInj prop ent meetR reidxR s okS eqS x okX relM ->
    TriIsMono prop ent meetR reidxR exR s okS eqS x okX eqX relM
triInjToMono tp morM injM =
    MkTriIsMono $ \ @w @okW @_ @u @v @u12 @u23 @um @mu @v12 @v23 @vm @mv morU morV (MkTriCompSpec rU12 rM23U mrUM eUM) (MkTriCompSpec rV12 rM23V mrVM eVM) eqMUMV ->
        let hpWS = trFiber tp @(TriPair w s) @(PairOk w s okW okS)
            hpWSX = trFiber tp @(TriTriple w s x) @(TripleOk w s x okW okS okX)
            hpQ = trFiber tp @(TriQuad w s s x) @(QuadOk w s s x okW okS okS okX)
            hpWX = trFiber tp @(TriPair w x) @(PairOk w x okW okX)
            dsWS = diagSndSetFun @w @s @okW @okS
            sndWS = sndSetFun @w @s @okW @okS
            fstSX = fstSetFun @s @x @okS @okX
            diagS = diagSetFun @s @okS
            p12WSX = proj12SetFun @w @s @x @okW @okS @okX
            p23WSX = proj23SetFun @w @s @x @okW @okS @okX
            p13WSX = proj13SetFun @w @s @x @okW @okS @okX
            p12WSS = proj12SetFun @w @s @s @okW @okS @okS
            p13WSS = proj13SetFun @w @s @s @okW @okS @okS
            p23WSS = proj23SetFun @w @s @s @okW @okS @okS
            p12SSX = proj12SetFun @s @s @x @okS @okS @okX
            p13SSX = proj13SetFun @s @s @x @okS @okS @okX
            p23SSX = proj23SetFun @s @s @x @okS @okS @okX
            q12 = q12SetFun @w @s @s @x @okW @okS @okS @okX
            q13 :: SetFun (TriQuad w s s x) (TriPair w s) (QuadOk w s s x okW okS okS okX) (PairOk w s okW okS) (Q13Rel w s s x)
            q13 = MkSetFun (\(MkQuadOk ow _ os2 _) -> MkSomeRelOut (MkPairOk ow os2) MkQ13Rel) (\_ MkQ13Rel MkQ13Rel -> Refl) (\(MkQuadOk ow _ os2 _) MkQ13Rel -> MkPairOk ow os2)
            q24 :: SetFun (TriQuad w s s x) (TriPair s x) (QuadOk w s s x okW okS okS okX) (PairOk s x okS okX) (Q24Rel w s s x)
            q24 = MkSetFun (\(MkQuadOk _ os1 _ ox) -> MkSomeRelOut (MkPairOk os1 ox) MkQ24Rel) (\_ MkQ24Rel MkQ24Rel -> Refl) (\(MkQuadOk _ os1 _ ox) MkQ24Rel -> MkPairOk os1 ox)
            q34 = q34SetFun @w @s @s @x @okW @okS @okS @okX
            q32 :: SetFun (TriQuad w s s x) (TriPair s s) (QuadOk w s s x okW okS okS okX) (PairOk s s okS okS) (Q32Rel w s s x)
            q32 = MkSetFun (\(MkQuadOk _ os1 os2 _) -> MkSomeRelOut (MkPairOk os2 os1) MkQ32Rel) (\_ MkQ32Rel MkQ32Rel -> Refl) (\(MkQuadOk _ os1 os2 _) MkQ32Rel -> MkPairOk os2 os1)
            q124 = q124SetFun @w @s @s @x @okW @okS @okS @okX
            q134 = q134SetFun @w @s @s @x @okW @okS @okS @okX
            q132 :: SetFun (TriQuad w s s x) (TriTriple w s s) (QuadOk w s s x okW okS okS okX) (TripleOk w s s okW okS okS) (Q132Rel w s s x)
            q132 = MkSetFun (\(MkQuadOk ow os1 os2 _) -> MkSomeRelOut (MkTripleOk ow os2 os1) MkQ132Rel) (\_ MkQ132Rel MkQ132Rel -> Refl) (\(MkQuadOk ow os1 os2 _) MkQ132Rel -> MkTripleOk ow os2 os1)
            q324 :: SetFun (TriQuad w s s x) (TriTriple s s x) (QuadOk w s s x okW okS okS okX) (TripleOk s s x okS okS okX) (Q324Rel w s s x)
            q324 = MkSetFun (\(MkQuadOk _ os1 os2 ox) -> MkSomeRelOut (MkTripleOk os2 os1 ox) MkQ324Rel) (\_ MkQ324Rel MkQ324Rel -> Refl) (\(MkQuadOk _ os1 os2 ox) MkQ324Rel -> MkTripleOk os2 os1 ox)
            pbTot :: SetPullback (TriPair s x) (TriPair w s) s (TriTriple w s x) (PairOk s x okS okX) (PairOk w s okW okS) okS (TripleOk w s x okW okS okX) (FstRel s x) (SndRel w s) (Proj23Rel w s x) (Proj12Rel w s x)
            pbTot =
                MkSetPullback
                    { spF = fstSX
                    , spG = sndWS
                    , spP1 = p23WSX
                    , spP2 = p12WSX
                    , spComm = \_ MkProj23Rel MkProj12Rel MkFstRel MkSndRel -> Refl
                    , spFill = \(MkPairOk os ox) (MkPairOk ow _) MkFstRel MkSndRel -> MkSomePbWitness (MkTripleOk ow os ox) MkProj23Rel MkProj12Rel
                    }
            pbMV :: SetPullback (TriTriple w s x) (TriTriple w s x) (TriPair w x) (TriQuad w s s x) (TripleOk w s x okW okS okX) (TripleOk w s x okW okS okX) (PairOk w x okW okX) (QuadOk w s s x okW okS okS okX) (Proj13Rel w s x) (Proj13Rel w s x) (Q134Rel w s s x) (Q124Rel w s s x)
            pbMV =
                MkSetPullback
                    { spF = p13WSX
                    , spG = p13WSX
                    , spP1 = q134
                    , spP2 = q124
                    , spComm = \_ MkQ134Rel MkQ124Rel MkProj13Rel MkProj13Rel -> Refl
                    , spFill = \(MkTripleOk ow os2 ox) (MkTripleOk _ os1 _) MkProj13Rel MkProj13Rel ->
                        MkSomePbWitness (MkQuadOk ow os1 os2 ox) MkQ134Rel MkQ124Rel
                    }
         in case (trReidxTot tp @(TriPair w s) @(TriPair s s) @(PairOk w s okW okS) @(PairOk s s okS okS) @(DiagSndRel w s) @eqS dsWS, trReidxTot tp @s @(TriPair s s) @okS @(PairOk s s okS okS) @(DiagRel s) @eqS diagS, trExistsTot tp @(TriPair s x) @s @(PairOk s x okS okX) @okS @(FstRel s x) @relM fstSX) of
                (MkSomeTriposPred rDsS, MkSomeTriposPred @eqSS rDiagS, MkSomeTriposPred @exM eM) ->
                    case (trReidxTot tp @(TriPair w s) @s @(PairOk w s okW okS) @okS @(SndRel w s) @eqSS sndWS, trReidxTot tp @(TriPair w s) @s @(PairOk w s okW okS) @okS @(SndRel w s) @exM sndWS, trExistsTot tp @(TriTriple w s x) @(TriPair w s) @(TripleOk w s x okW okS okX) @(PairOk w s okW okS) @(Proj12Rel w s x) @u23 p12WSX, trExistsTot tp @(TriTriple w s x) @(TriPair w s) @(TripleOk w s x okW okS okX) @(PairOk w s okW okS) @(Proj12Rel w s x) @um p12WSX, trReidxTot tp @(TriTriple w s x) @(TriPair w s) @(TripleOk w s x okW okS okX) @(PairOk w s okW okS) @(Proj12Rel w s x) @v p12WSX) of
                        (MkSomeTriposPred rSndEqSS, MkSomeTriposPred rSndExM, MkSomeTriposPred @exP12M eP12M, MkSomeTriposPred eP12UM, MkSomeTriposPred @p12V rP12V) ->
                            case hpMeet hpWS (allOk @u) (allOk @exP12M) of
                                MkSomeMeet _ mrUExM isMUExM ->
                                    let toExM = hpTrans hpWS (tmStrictR morU rDsS) (hpTrans hpWS (preFwd (triReidxCompExt tp sndWS diagS dsWS (MkSetFunExtEq (\(MkPairOk _ _) MkDiagSndRel -> MkTriCompRel MkSndRel MkDiagRel) (\_ (MkTriCompRel MkSndRel MkDiagRel) -> MkDiagSndRel)) rDiagS rSndEqSS rDsS)) (hpTrans hpWS (trReidxMono tp sndWS rSndEqSS rSndExM (tmTotal morM rDiagS eM)) (preBwd (trBCExists tp pbTot rM23U eP12M eM rSndExM))))
                                        toFrob1 = hpTrans hpWS (triMeetIntro tp mrUExM (hpRefl hpWS MkAllOk) toExM) (preBwd (triposFrobenius tp p12WSX rU12 (hpMeetSpec hpWSX mrUM) eP12UM eP12M isMUExM))
                                        stepWSX =
                                            case (trReidxTot tp @(TriTriple w s x) @(TriPair w x) @(TripleOk w s x okW okS okX) @(PairOk w x okW okX) @(Proj13Rel w s x) @mu p13WSX, trReidxTot tp @(TriTriple w s x) @(TriPair w x) @(TripleOk w s x okW okS okX) @(PairOk w x okW okX) @(Proj13Rel w s x) @mv p13WSX, trReidxTot tp @(TriQuad w s s x) @(TriTriple w s x) @(QuadOk w s s x okW okS okS okX) @(TripleOk w s x okW okS okX) @(Q134Rel w s s x) @vm q134, trReidxTot tp @(TriQuad w s s x) @(TriTriple w s x) @(QuadOk w s s x okW okS okS okX) @(TripleOk w s x okW okS okX) @(Q124Rel w s s x) @um q124, trReidxTot tp @(TriQuad w s s x) @(TriTriple w s x) @(QuadOk w s s x okW okS okS okX) @(TripleOk w s x okW okS okX) @(Q124Rel w s s x) @p12V q124) of
                                                (MkSomeTriposPred rP13MU, MkSomeTriposPred rP13MV, MkSomeTriposPred @q134VM rQ134VM, MkSomeTriposPred @q124UM rQ124UM, MkSomeTriposPred rQ124V) ->
                                                    case (trExistsTot tp @(TriQuad w s s x) @(TriTriple w s x) @(QuadOk w s s x okW okS okS okX) @(TripleOk w s x okW okS okX) @(Q124Rel w s s x) @q134VM q124, hpMeet hpQ (allOk @q124UM) (allOk @q134VM)) of
                                                        (MkSomeTriposPred @exQ124 eQ124, MkSomeMeet @mQ _ mrQ isMQ) ->
                                                            case (trExistsTot tp @(TriQuad w s s x) @(TriTriple w s x) @(QuadOk w s s x okW okS okS okX) @(TripleOk w s x okW okS okX) @(Q124Rel w s s x) @mQ q124, hpMeet hpWSX (allOk @um) (allOk @exQ124)) of
                                                                (MkSomeTriposPred eMQ, MkSomeMeet _ mrUMExQ isMUMExQ) ->
                                                                    let toMV = hpTrans hpWSX (trExistsAdjFwd tp p13WSX eUM rP13MU (hpRefl hpWX MkAllOk)) (hpTrans hpWSX (trReidxMono tp p13WSX rP13MU rP13MV (preFwd eqMUMV)) (preBwd (trBCExists tp pbMV rQ134VM eQ124 eVM rP13MV)))
                                                                        toFrob2 = hpTrans hpWSX (triMeetIntro tp mrUMExQ (hpRefl hpWSX MkAllOk) toMV) (preBwd (triposFrobenius tp q124 rQ124UM isMQ eMQ eQ124 isMUMExQ))
                                                                        bodyQ =
                                                                            case (trReidxTot tp @(TriQuad w s s x) @(TriTriple w s x) @(QuadOk w s s x okW okS okS okX) @(TripleOk w s x okW okS okX) @(Q124Rel w s s x) @u12 q124, trReidxTot tp @(TriQuad w s s x) @(TriTriple w s x) @(QuadOk w s s x okW okS okS okX) @(TripleOk w s x okW okS okX) @(Q124Rel w s s x) @u23 q124, trReidxTot tp @(TriQuad w s s x) @(TriTriple w s x) @(QuadOk w s s x okW okS okS okX) @(TripleOk w s x okW okS okX) @(Q134Rel w s s x) @v12 q134, trReidxTot tp @(TriQuad w s s x) @(TriTriple w s x) @(QuadOk w s s x okW okS okS okX) @(TripleOk w s x okW okS okX) @(Q134Rel w s s x) @v23 q134, trReidxTot tp @(TriQuad w s s x) @(TriPair s x) @(QuadOk w s s x okW okS okS okX) @(PairOk s x okS okX) @(Q24Rel w s s x) @relM q24, trReidxTot tp @(TriQuad w s s x) @(TriPair s x) @(QuadOk w s s x okW okS okS okX) @(PairOk s x okS okX) @(Q34Rel w s s x) @relM q34, trReidxTot tp @(TriQuad w s s x) @(TriPair w s) @(QuadOk w s s x okW okS okS okX) @(PairOk w s okW okS) @(Q13Rel w s s x) @v q13, trReidxTot tp @(TriQuad w s s x) @(TriPair s s) @(QuadOk w s s x okW okS okS okX) @(PairOk s s okS okS) @(Q32Rel w s s x) @eqS q32, trReidxTot tp @(TriQuad w s s x) @(TriPair w s) @(QuadOk w s s x okW okS okS okX) @(PairOk w s okW okS) @(Q12Rel w s s x) @v q12) of
                                                                                (MkSomeTriposPred @qu12 rQU12, MkSomeTriposPred @qu23 rQU23, MkSomeTriposPred @qv12 rQV12, MkSomeTriposPred @qv23 rQV23, MkSomeTriposPred rQM24, MkSomeTriposPred rQM34, MkSomeTriposPred rQV13, MkSomeTriposPred rQEs32, MkSomeTriposPred rQV12p) ->
                                                                                    case (hpMeet hpQ (allOk @qu12) (allOk @qu23), hpMeet hpQ (allOk @qv12) (allOk @qv23)) of
                                                                                        (MkSomeMeet _ mrQUM _, MkSomeMeet _ mrQVM _) ->
                                                                                            let spUM = hpTrans hpQ (triMeetL tp mrQ) (preFwd (triReidxMeetEq tp q124 mrUM rQU12 rQU23 rQ124UM mrQUM))
                                                                                                spVM = hpTrans hpQ (triMeetR tp mrQ) (preFwd (triReidxMeetEq tp q134 mrVM rQV12 rQV23 rQ134VM mrQVM))
                                                                                                haveM24 = hpTrans hpQ spUM (hpTrans hpQ (triMeetR tp mrQUM) (preBwd (triReidxCompExt tp q124 p23WSX q24 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ24Rel -> MkTriCompRel MkQ124Rel MkProj23Rel) (\_ (MkTriCompRel MkQ124Rel MkProj23Rel) -> MkQ24Rel)) rM23U rQU23 rQM24)))
                                                                                                haveV13 = hpTrans hpQ spVM (hpTrans hpQ (triMeetL tp mrQVM) (preBwd (triReidxCompExt tp q134 p12WSX q13 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ13Rel -> MkTriCompRel MkQ134Rel MkProj12Rel) (\_ (MkTriCompRel MkQ134Rel MkProj12Rel) -> MkQ13Rel)) rV12 rQV12 rQV13)))
                                                                                                haveM34 = hpTrans hpQ spVM (hpTrans hpQ (triMeetR tp mrQVM) (preBwd (triReidxCompExt tp q134 p23WSX q34 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ34Rel -> MkTriCompRel MkQ134Rel MkProj23Rel) (\_ (MkTriCompRel MkQ134Rel MkProj23Rel) -> MkQ34Rel)) rM23V rQV23 rQM34)))
                                                                                                haveEs32 =
                                                                                                    case (trReidxTot tp @(TriTriple s s x) @(TriPair s x) @(TripleOk s s x okS okS okX) @(PairOk s x okS okX) @(Proj13Rel s s x) @relM p13SSX, trReidxTot tp @(TriTriple s s x) @(TriPair s x) @(TripleOk s s x okS okS okX) @(PairOk s x okS okX) @(Proj23Rel s s x) @relM p23SSX, trReidxTot tp @(TriTriple s s x) @(TriPair s s) @(TripleOk s s x okS okS okX) @(PairOk s s okS okS) @(Proj12Rel s s x) @eqS p12SSX) of
                                                                                                        (MkSomeTriposPred @s1 rS1, MkSomeTriposPred @s2 rS2, MkSomeTriposPred @s3 rS3) ->
                                                                                                            case hpMeet (trFiber tp @(TriTriple s s x) @(TripleOk s s x okS okS okX)) (allOk @s1) (allOk @s2) of
                                                                                                                MkSomeMeet @sm _ mrSM _ ->
                                                                                                                    case (trReidxTot tp @(TriQuad w s s x) @(TriTriple s s x) @(QuadOk w s s x okW okS okS okX) @(TripleOk s s x okS okS okX) @(Q324Rel w s s x) @s1 q324, trReidxTot tp @(TriQuad w s s x) @(TriTriple s s x) @(QuadOk w s s x okW okS okS okX) @(TripleOk s s x okS okS okX) @(Q324Rel w s s x) @s2 q324, trReidxTot tp @(TriQuad w s s x) @(TriTriple s s x) @(QuadOk w s s x okW okS okS okX) @(TripleOk s s x okS okS okX) @(Q324Rel w s s x) @s3 q324, trReidxTot tp @(TriQuad w s s x) @(TriTriple s s x) @(QuadOk w s s x okW okS okS okX) @(TripleOk s s x okS okS okX) @(Q324Rel w s s x) @sm q324) of
                                                                                                                        (MkSomeTriposPred @u1 rU1, MkSomeTriposPred @u2 rU2, MkSomeTriposPred rU3, MkSomeTriposPred rUM) ->
                                                                                                                            case hpMeet hpQ (allOk @u1) (allOk @u2) of
                                                                                                                                MkSomeMeet _ mrU _ ->
                                                                                                                                    hpTrans hpQ (hpTrans hpQ (triMeetIntro tp mrU (hpTrans hpQ haveM34 (preFwd (triReidxCompExt tp q324 p13SSX q34 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ34Rel -> MkTriCompRel MkQ324Rel MkProj13Rel) (\_ (MkTriCompRel MkQ324Rel MkProj13Rel) -> MkQ34Rel)) rS1 rU1 rQM34))) (hpTrans hpQ haveM24 (preFwd (triReidxCompExt tp q324 p23SSX q24 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ24Rel -> MkTriCompRel MkQ324Rel MkProj23Rel) (\_ (MkTriCompRel MkQ324Rel MkProj23Rel) -> MkQ24Rel)) rS2 rU2 rQM24)))) (preBwd (triReidxMeetEq tp q324 mrSM rU1 rU2 rUM mrU))) (hpTrans hpQ (trReidxMono tp q324 rUM rU3 (injM rS1 rS2 rS3 mrSM)) (preBwd (triReidxCompExt tp q324 p12SSX q32 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ32Rel -> MkTriCompRel MkQ324Rel MkProj12Rel) (\_ (MkTriCompRel MkQ324Rel MkProj12Rel) -> MkQ32Rel)) rS3 rU3 rQEs32)))
                                                                                                haveV12 =
                                                                                                    case (trReidxTot tp @(TriTriple w s s) @(TriPair w s) @(TripleOk w s s okW okS okS) @(PairOk w s okW okS) @(Proj12Rel w s s) @v p12WSS, trReidxTot tp @(TriTriple w s s) @(TriPair s s) @(TripleOk w s s okW okS okS) @(PairOk s s okS okS) @(Proj23Rel w s s) @eqS p23WSS, trReidxTot tp @(TriTriple w s s) @(TriPair w s) @(TripleOk w s s okW okS okS) @(PairOk w s okW okS) @(Proj13Rel w s s) @v p13WSS) of
                                                                                                        (MkSomeTriposPred @s1 rS1, MkSomeTriposPred @s2 rS2, MkSomeTriposPred @s3 rS3) ->
                                                                                                            case hpMeet (trFiber tp @(TriTriple w s s) @(TripleOk w s s okW okS okS)) (allOk @s1) (allOk @s2) of
                                                                                                                MkSomeMeet @sm _ mrSM _ ->
                                                                                                                    case (trReidxTot tp @(TriQuad w s s x) @(TriTriple w s s) @(QuadOk w s s x okW okS okS okX) @(TripleOk w s s okW okS okS) @(Q132Rel w s s x) @s1 q132, trReidxTot tp @(TriQuad w s s x) @(TriTriple w s s) @(QuadOk w s s x okW okS okS okX) @(TripleOk w s s okW okS okS) @(Q132Rel w s s x) @s2 q132, trReidxTot tp @(TriQuad w s s x) @(TriTriple w s s) @(QuadOk w s s x okW okS okS okX) @(TripleOk w s s okW okS okS) @(Q132Rel w s s x) @s3 q132, trReidxTot tp @(TriQuad w s s x) @(TriTriple w s s) @(QuadOk w s s x okW okS okS okX) @(TripleOk w s s okW okS okS) @(Q132Rel w s s x) @sm q132) of
                                                                                                                        (MkSomeTriposPred @u1 rU1, MkSomeTriposPred @u2 rU2, MkSomeTriposPred rU3, MkSomeTriposPred rUM) ->
                                                                                                                            case hpMeet hpQ (allOk @u1) (allOk @u2) of
                                                                                                                                MkSomeMeet _ mrU _ ->
                                                                                                                                    hpTrans hpQ (hpTrans hpQ (triMeetIntro tp mrU (hpTrans hpQ haveV13 (preFwd (triReidxCompExt tp q132 p12WSS q13 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ13Rel -> MkTriCompRel MkQ132Rel MkProj12Rel) (\_ (MkTriCompRel MkQ132Rel MkProj12Rel) -> MkQ13Rel)) rS1 rU1 rQV13))) (hpTrans hpQ haveEs32 (preFwd (triReidxCompExt tp q132 p23WSS q32 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ32Rel -> MkTriCompRel MkQ132Rel MkProj23Rel) (\_ (MkTriCompRel MkQ132Rel MkProj23Rel) -> MkQ32Rel)) rS2 rU2 rQEs32)))) (preBwd (triReidxMeetEq tp q132 mrSM rU1 rU2 rUM mrU))) (hpTrans hpQ (trReidxMono tp q132 rUM rU3 (tmExtR morV rS1 rS2 rS3 mrSM)) (preBwd (triReidxCompExt tp q132 p13WSS q12 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ12Rel -> MkTriCompRel MkQ132Rel MkProj13Rel) (\_ (MkTriCompRel MkQ132Rel MkProj13Rel) -> MkQ12Rel)) rS3 rU3 rQV12p)))
                                                                                             in hpTrans hpQ haveV12 (preFwd (triReidxCompExt tp q124 p12WSX q12 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ12Rel -> MkTriCompRel MkQ124Rel MkProj12Rel) (\_ (MkTriCompRel MkQ124Rel MkProj12Rel) -> MkQ12Rel)) rP12V rQ124V rQV12p))
                                                                     in hpTrans hpWSX toFrob2 (trExistsAdjBwd tp q124 eMQ rQ124V bodyQ)
                                     in triMorEqFromLeft tp morU morV (hpTrans hpWS toFrob1 (trExistsAdjBwd tp p12WSX eP12UM rP12V stepWSX))

-- | Every monomorphism in @Set[P]@ is internally injective (via kernel-pair pullback of @m@ against @m@).
triMonoToInj ::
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
    TriMor prop ent meetR reidxR exR s okS eqS x okX eqX relM ->
    TriIsMono prop ent meetR reidxR exR s okS eqS x okX eqX relM ->
    TriIsInj prop ent meetR reidxR s okS eqS x okX relM
triMonoToInj tp morM (MkTriIsMono isMono) rM13 rM23 rE12 mrMM =
    -- Build the kernel pair S x_X S of (m, m) via withTriPb!
    -- Because m . p1 <=> m . p2 and m is monic, p1 <=> p2!
    -- Pulling p1 |- p2 back along (s1, s2, x) |-> ((s1, s2), s1) gives m(s1, x) /\ m(s2, x) |- eqS(s1, s2)!
    withTriPb tp morM morM $ \ @e1 @e2 @eqSS @fx @fy @relFst @sx @sy @relSnd @ff12 @ff23 @ffm @fFst @gs12 @gs23 @gsm @gSnd @fgMeet @exEq @eqDom @eqPb @p1a @p1b @p1m @p1 @_ @_ @_ @p2 prodSp fstSp sndSp spFFst spGSnd eqSp spP1 spP2 ->
        case (triCompTot tp @(TriPair s s) @s @x @(PairOk s s okS okS) @okS @okX @p1 @relM, triCompTot tp @(TriPair s s) @s @x @(PairOk s s okS okS) @okS @okX @p2 @relM) of
            (MkSome4 spMP1, MkSome4 spMP2) ->
                let p1Mor = triPbP1Mor tp morM morM prodSp fstSp sndSp spFFst spGSnd eqSp spP1
                    p2Mor = triPbP2Mor tp morM morM prodSp fstSp sndSp spFFst spGSnd eqSp spP2
                    eqP1P2 = isMono p1Mor p2Mor spMP1 spMP2 (triPbSquare tp morM morM prodSp fstSp sndSp spFFst spGSnd eqSp spP1 spP2 spMP1 spMP2)
                    -- Over TriTriple s s x (s1, s2, x):
                    -- Show mm = m(s1, x) /\ m(s2, x) |- ((s1, s2), s1)* p1 |- ((s1, s2), s1)* p2 |- eqS(s1, s2)!
                    hpSSX = trFiber tp @(TriTriple s s x) @(TripleOk s s x okS okS okX)
                    hpSS = trFiber tp @(TriPair s s) @(PairOk s s okS okS)
                    hpSSxS = trFiber tp @(TriTriple (TriPair s s) (TriPair s s) s) @(TripleOk (TriPair s s) (TriPair s s) s (PairOk s s okS okS) (PairOk s s okS okS) okS)
                    hpSSxX = trFiber tp @(TriPair (TriPair s s) x) @(PairOk (TriPair s s) x (PairOk s s okS okS) okX)
                    kToP :: SetFun (TriTriple s s x) (TriPair (TriPair s s) s) (TripleOk s s x okS okS okX) (PairOk (TriPair s s) s (PairOk s s okS okS) okS) (KToPairRel s x)
                    kToP = MkSetFun (\(MkTripleOk os1 os2 _) -> MkSomeRelOut (MkPairOk (MkPairOk os1 os2) os1) MkKToPairRel) (\_ MkKToPairRel MkKToPairRel -> Refl) (\(MkTripleOk os1 os2 _) MkKToPairRel -> MkPairOk (MkPairOk os1 os2) os1)
                    kTo3 :: SetFun (TriTriple s s x) (TriTriple (TriPair s s) (TriPair s s) s) (TripleOk s s x okS okS okX) (TripleOk (TriPair s s) (TriPair s s) s (PairOk s s okS okS) (PairOk s s okS okS) okS) (KToTripRel s x)
                    kTo3 = MkSetFun (\(MkTripleOk os1 os2 _) -> MkSomeRelOut (MkTripleOk (MkPairOk os1 os2) (MkPairOk os1 os2) os1) MkKToTripRel) (\_ MkKToTripRel MkKToTripRel -> Refl) (\(MkTripleOk os1 os2 _) MkKToTripRel -> MkTripleOk (MkPairOk os1 os2) (MkPairOk os1 os2) os1)
                    kToSSX :: SetFun (TriTriple s s x) (TriPair (TriPair s s) x) (TripleOk s s x okS okS okX) (PairOk (TriPair s s) x (PairOk s s okS okS) okX) (KToPairXRel s x)
                    kToSSX = MkSetFun (\(MkTripleOk os1 os2 ox) -> MkSomeRelOut (MkPairOk (MkPairOk os1 os2) ox) MkKToPairXRel) (\_ MkKToPairXRel MkKToPairXRel -> Refl) (\(MkTripleOk os1 os2 ox) MkKToPairXRel -> MkPairOk (MkPairOk os1 os2) ox)
                    kToFF :: SetFun (TriTriple s s x) (TriTriple (TriPair s s) s x) (TripleOk s s x okS okS okX) (TripleOk (TriPair s s) s x (PairOk s s okS okS) okS okX) (KToFFRel s x)
                    kToFF = MkSetFun (\(MkTripleOk os1 os2 ox) -> MkSomeRelOut (MkTripleOk (MkPairOk os1 os2) os1 ox) MkKToFFRel) (\_ MkKToFFRel MkKToFFRel -> Refl) (\(MkTripleOk os1 os2 ox) MkKToFFRel -> MkTripleOk (MkPairOk os1 os2) os1 ox)
                    kToGS :: SetFun (TriTriple s s x) (TriTriple (TriPair s s) s x) (TripleOk s s x okS okS okX) (TripleOk (TriPair s s) s x (PairOk s s okS okS) okS okX) (KToGSRel s x)
                    kToGS = MkSetFun (\(MkTripleOk os1 os2 ox) -> MkSomeRelOut (MkTripleOk (MkPairOk os1 os2) os2 ox) MkKToGSRel) (\_ MkKToGSRel MkKToGSRel -> Refl) (\(MkTripleOk os1 os2 ox) MkKToGSRel -> MkTripleOk (MkPairOk os1 os2) os2 ox)
                    kToDiag :: SetFun (TriTriple s s x) (TriPair (TriPair s s) (TriPair s s)) (TripleOk s s x okS okS okX) (PairOk (TriPair s s) (TriPair s s) (PairOk s s okS okS) (PairOk s s okS okS)) (KToDiagRel s x)
                    kToDiag = MkSetFun (\(MkTripleOk os1 os2 _) -> MkSomeRelOut (MkPairOk (MkPairOk os1 os2) (MkPairOk os1 os2)) MkKToDiagRel) (\_ MkKToDiagRel MkKToDiagRel -> Refl) (\(MkTripleOk os1 os2 _) MkKToDiagRel -> MkPairOk (MkPairOk os1 os2) (MkPairOk os1 os2))
                    kToP2 :: SetFun (TriTriple s s x) (TriPair (TriPair s s) s) (TripleOk s s x okS okS okX) (PairOk (TriPair s s) s (PairOk s s okS okS) okS) (KToPair2Rel s x)
                    kToP2 = MkSetFun (\(MkTripleOk os1 os2 _) -> MkSomeRelOut (MkPairOk (MkPairOk os1 os2) os2) MkKToPair2Rel) (\_ MkKToPair2Rel MkKToPair2Rel -> Refl) (\(MkTripleOk os1 os2 _) MkKToPair2Rel -> MkPairOk (MkPairOk os1 os2) os2)
                    p12K = proj12SetFun @(TriPair s s) @(TriPair s s) @s @(PairOk s s okS okS) @(PairOk s s okS okS) @okS
                    p23K = proj23SetFun @(TriPair s s) @(TriPair s s) @s @(PairOk s s okS okS) @(PairOk s s okS okS) @okS
                    p13K = proj13SetFun @(TriPair s s) @(TriPair s s) @s @(PairOk s s okS okS) @(PairOk s s okS okS) @okS
                    p12FF = proj12SetFun @(TriPair s s) @s @x @(PairOk s s okS okS) @okS @okX
                    p23FF = proj23SetFun @(TriPair s s) @s @x @(PairOk s s okS okS) @okS @okX
                    p13FF = proj13SetFun @(TriPair s s) @s @x @(PairOk s s okS okS) @okS @okX
                    p13SSX = proj13SetFun @s @s @x @okS @okS @okX
                    p23SSX = proj23SetFun @s @s @x @okS @okS @okX
                    p12SSX = proj12SetFun @s @s @x @okS @okS @okX
                    dfSX = diagFstSetFun @s @x @okS @okX
                    ppF = ppFstSetFun @s @s @okS @okS
                    ppS = ppSndSetFun @s @s @okS @okS
                    pFX = pFstXSetFun @s @s @okS @okS
                    pFY = pFstYSetFun @s @s @okS @okS
                    pSX = pSndXSetFun @s @s @okS @okS
                    pSY = pSndYSetFun @s @s @okS @okS
                    fstSSX = fstSetFun @(TriPair s s) @x @(PairOk s s okS okS) @okX
                    fstSSSS = fstSetFun @(TriPair s s) @(TriPair s s) @(PairOk s s okS okS) @(PairOk s s okS okS)
                    swS = swapSetFun @s @s @okS @okS
                    MkTriProdEqSpec rPX rPY mrXY = prodSp
                    MkTriFstSpec rFX rFY mrF = fstSp
                    MkTriSndSpec rSX rSY mrS = sndSp
                    MkTriCompSpec rFF12 rFF23 mrFF eFF = spFFst
                    MkTriCompSpec rGS12 rGS23 mrGS eGS = spGSnd
                    MkTriEqObjSpec mrFGEq eFGEq rDomEq mrPb = eqSp
                    MkTriCompSpec rP1a rP1b mrP1 eP1 = spP1
                    MkTriCompSpec rP2a rP2b mrP2 eP2 = spP2
                 in case (trReidxTot tp @(TriTriple s s x) @(TriPair (TriPair s s) s) @(TripleOk s s x okS okS okX) @(PairOk (TriPair s s) s (PairOk s s okS okS) okS) @(KToPairRel s x) @p1 kToP, trReidxTot tp @(TriTriple s s x) @(TriPair (TriPair s s) s) @(TripleOk s s x okS okS okX) @(PairOk (TriPair s s) s (PairOk s s okS okS) okS) @(KToPairRel s x) @p2 kToP, trReidxTot tp @(TriPair s x) @(TriPair s s) @(PairOk s x okS okX) @(PairOk s s okS okS) @(DiagFstRel s x) @eqS dfSX) of
                        (MkSomeTriposPred rKP1, MkSomeTriposPred rKP2, MkSomeTriposPred @eqS11 rDfSX) ->
                            let
                                -- Step A: mm |- kToP* p1 (via kTo3* (p1a /\ p1b))
                                toKP1 =
                                    case (trReidxTot tp @(TriTriple s s x) @(TriPair s x) @(TripleOk s s x okS okS okX) @(PairOk s x okS okX) @(Proj13Rel s s x) @eqS11 p13SSX, trReidxTot tp @(TriTriple s s x) @(TriPair s x) @(TripleOk s s x okS okS okX) @(PairOk s x okS okX) @(Proj23Rel s s x) @eqS11 p23SSX, trReidxTot tp @(TriTriple s s x) @(TriPair (TriPair s s) (TriPair s s)) @(TripleOk s s x okS okS okX) @(PairOk (TriPair s s) (TriPair s s) (PairOk s s okS okS) (PairOk s s okS okS)) @(KToDiagRel s x) @e1 kToDiag, trReidxTot tp @(TriTriple s s x) @(TriPair (TriPair s s) (TriPair s s)) @(TripleOk s s x okS okS okX) @(PairOk (TriPair s s) (TriPair s s) (PairOk s s okS okS) (PairOk s s okS okS)) @(KToDiagRel s x) @e2 kToDiag, trReidxTot tp @(TriTriple s s x) @(TriPair (TriPair s s) (TriPair s s)) @(TripleOk s s x okS okS okX) @(PairOk (TriPair s s) (TriPair s s) (PairOk s s okS okS) (PairOk s s okS okS)) @(KToDiagRel s x) @eqSS kToDiag, trReidxTot tp @(TriTriple s s x) @(TriPair (TriPair s s) (TriPair s s)) @(TripleOk s s x okS okS okX) @(PairOk (TriPair s s) (TriPair s s) (PairOk s s okS okS) (PairOk s s okS okS)) @(KToDiagRel s x) @eqDom kToDiag, trReidxTot tp @(TriTriple s s x) @(TriPair (TriPair s s) (TriPair s s)) @(TripleOk s s x okS okS okX) @(PairOk (TriPair s s) (TriPair s s) (PairOk s s okS okS) (PairOk s s okS okS)) @(KToDiagRel s x) @eqPb kToDiag) of
                                        (MkSomeTriposPred rS11, MkSomeTriposPred rS22, MkSomeTriposPred @ke1 rKE1, MkSomeTriposPred @ke2 rKE2, MkSomeTriposPred @keqXY rKEqXY, MkSomeTriposPred @keqDom rKEqDom, MkSomeTriposPred rKEqPb) ->
                                            case (hpMeet hpSSX (allOk @ke1) (allOk @ke2), hpMeet hpSSX (allOk @keqXY) (allOk @keqDom), trReidxTot tp @(TriTriple s s x) @(TriPair (TriPair s s) s) @(TripleOk s s x okS okS okX) @(PairOk (TriPair s s) s (PairOk s s okS okS) okS) @(KToPairRel s x) @fx kToP, trReidxTot tp @(TriTriple s s x) @(TriPair (TriPair s s) s) @(TripleOk s s x okS okS okX) @(PairOk (TriPair s s) s (PairOk s s okS okS) okS) @(KToPairRel s x) @fy kToP, trReidxTot tp @(TriTriple s s x) @(TriPair (TriPair s s) s) @(TripleOk s s x okS okS okX) @(PairOk (TriPair s s) s (PairOk s s okS okS) okS) @(KToPairRel s x) @relFst kToP, trReidxTot tp @(TriTriple s s x) @(TriPair (TriPair s s) s) @(TripleOk s s x okS okS okX) @(PairOk (TriPair s s) s (PairOk s s okS okS) okS) @(KToPair2Rel s x) @sx kToP2, trReidxTot tp @(TriTriple s s x) @(TriPair (TriPair s s) s) @(TripleOk s s x okS okS okX) @(PairOk (TriPair s s) s (PairOk s s okS okS) okS) @(KToPair2Rel s x) @sy kToP2, trReidxTot tp @(TriTriple s s x) @(TriPair (TriPair s s) s) @(TripleOk s s x okS okS okX) @(PairOk (TriPair s s) s (PairOk s s okS okS) okS) @(KToPair2Rel s x) @relSnd kToP2) of
                                                (MkSomeMeet _ mrKXY _, MkSomeMeet _ mrKPb _, MkSomeTriposPred @kfx rKFX, MkSomeTriposPred @kfy rKFY, MkSomeTriposPred rKFst, MkSomeTriposPred @ksx rKSX, MkSomeTriposPred @ksy rKSY, MkSomeTriposPred rKSnd) ->
                                                    case (hpMeet hpSSX (allOk @kfx) (allOk @kfy), hpMeet hpSSX (allOk @ksx) (allOk @ksy), trReidxTot tp @(TriTriple s s x) @(TriTriple (TriPair s s) s x) @(TripleOk s s x okS okS okX) @(TripleOk (TriPair s s) s x (PairOk s s okS okS) okS okX) @(KToFFRel s x) @ff12 kToFF, trReidxTot tp @(TriTriple s s x) @(TriTriple (TriPair s s) s x) @(TripleOk s s x okS okS okX) @(TripleOk (TriPair s s) s x (PairOk s s okS okS) okS okX) @(KToFFRel s x) @ff23 kToFF, trReidxTot tp @(TriTriple s s x) @(TriTriple (TriPair s s) s x) @(TripleOk s s x okS okS okX) @(TripleOk (TriPair s s) s x (PairOk s s okS okS) okS okX) @(KToFFRel s x) @ffm kToFF, trReidxTot tp @(TriTriple s s x) @(TriTriple (TriPair s s) s x) @(TripleOk s s x okS okS okX) @(TripleOk (TriPair s s) s x (PairOk s s okS okS) okS okX) @(KToGSRel s x) @gs12 kToGS, trReidxTot tp @(TriTriple s s x) @(TriTriple (TriPair s s) s x) @(TripleOk s s x okS okS okX) @(TripleOk (TriPair s s) s x (PairOk s s okS okS) okS okX) @(KToGSRel s x) @gs23 kToGS, trReidxTot tp @(TriTriple s s x) @(TriTriple (TriPair s s) s x) @(TripleOk s s x okS okS okX) @(TripleOk (TriPair s s) s x (PairOk s s okS okS) okS okX) @(KToGSRel s x) @gsm kToGS) of
                                                        (MkSomeMeet _ mrKF _, MkSomeMeet _ mrKS _, MkSomeTriposPred @kff12 rKFF12, MkSomeTriposPred @kff23 rKFF23, MkSomeTriposPred rKFFM, MkSomeTriposPred @kgs12 rKGS12, MkSomeTriposPred @kgs23 rKGS23, MkSomeTriposPred rKGSM) ->
                                                            case (hpMeet hpSSX (allOk @kff12) (allOk @kff23), hpMeet hpSSX (allOk @kgs12) (allOk @kgs23), trReidxTot tp @(TriTriple (TriPair s s) s x) @(TriPair (TriPair s s) x) @(TripleOk (TriPair s s) s x (PairOk s s okS okS) okS okX) @(PairOk (TriPair s s) x (PairOk s s okS okS) okX) @(Proj13Rel (TriPair s s) s x) @fFst p13FF, trReidxTot tp @(TriTriple (TriPair s s) s x) @(TriPair (TriPair s s) x) @(TripleOk (TriPair s s) s x (PairOk s s okS okS) okS okX) @(PairOk (TriPair s s) x (PairOk s s okS okS) okX) @(Proj13Rel (TriPair s s) s x) @gSnd p13FF, trReidxTot tp @(TriTriple s s x) @(TriPair (TriPair s s) x) @(TripleOk s s x okS okS okX) @(PairOk (TriPair s s) x (PairOk s s okS okS) okX) @(KToPairXRel s x) @fFst kToSSX, trReidxTot tp @(TriTriple s s x) @(TriPair (TriPair s s) x) @(TripleOk s s x okS okS okX) @(PairOk (TriPair s s) x (PairOk s s okS okS) okX) @(KToPairXRel s x) @gSnd kToSSX, trReidxTot tp @(TriTriple s s x) @(TriPair (TriPair s s) x) @(TripleOk s s x okS okS okX) @(PairOk (TriPair s s) x (PairOk s s okS okS) okX) @(KToPairXRel s x) @fgMeet kToSSX, trReidxTot tp @(TriPair (TriPair s s) x) @(TriPair s s) @(PairOk (TriPair s s) x (PairOk s s okS okS) okX) @(PairOk s s okS okS) @(FstRel (TriPair s s) x) @exEq fstSSX) of
                                                                (MkSomeMeet _ mrKFF _, MkSomeMeet _ mrKGS _, MkSomeTriposPred @p13FFst rP13FFst, MkSomeTriposPred @p13GSnd rP13GSnd, MkSomeTriposPred @kFFst rKFFst, MkSomeTriposPred @kGSnd rKGSnd, MkSomeTriposPred rKFGMeet, MkSomeTriposPred @fstSSXEx rFstSSXEx) ->
                                                                    case (hpMeet hpSSX (allOk @kFFst) (allOk @kGSnd), trReidxTot tp @(TriTriple s s x) @(TriTriple (TriPair s s) s x) @(TripleOk s s x okS okS okX) @(TripleOk (TriPair s s) s x (PairOk s s okS okS) okS okX) @(KToFFRel s x) @p13FFst kToFF, trReidxTot tp @(TriTriple s s x) @(TriTriple (TriPair s s) s x) @(TripleOk s s x okS okS okX) @(TripleOk (TriPair s s) s x (PairOk s s okS okS) okS okX) @(KToGSRel s x) @p13GSnd kToGS, trReidxTot tp @(TriTriple s s x) @(TriPair (TriPair s s) x) @(TripleOk s s x okS okS okX) @(PairOk (TriPair s s) x (PairOk s s okS okS) okX) @(KToPairXRel s x) @fstSSXEx kToSSX, trReidxTot tp @(TriTriple s s x) @(TriTriple (TriPair s s) (TriPair s s) s) @(TripleOk s s x okS okS okX) @(TripleOk (TriPair s s) (TriPair s s) s (PairOk s s okS okS) (PairOk s s okS okS) okS) @(KToTripRel s x) @p1a kTo3, trReidxTot tp @(TriTriple s s x) @(TriTriple (TriPair s s) (TriPair s s) s) @(TripleOk s s x okS okS okX) @(TripleOk (TriPair s s) (TriPair s s) s (PairOk s s okS okS) (PairOk s s okS okS) okS) @(KToTripRel s x) @p1b kTo3, trReidxTot tp @(TriTriple s s x) @(TriTriple (TriPair s s) (TriPair s s) s) @(TripleOk s s x okS okS okX) @(TripleOk (TriPair s s) (TriPair s s) s (PairOk s s okS okS) (PairOk s s okS okS) okS) @(KToTripRel s x) @p1m kTo3, trReidxTot tp @(TriTriple (TriPair s s) (TriPair s s) s) @(TriPair (TriPair s s) s) @(TripleOk (TriPair s s) (TriPair s s) s (PairOk s s okS okS) (PairOk s s okS okS) okS) @(PairOk (TriPair s s) s (PairOk s s okS okS) okS) @(Proj13Rel (TriPair s s) (TriPair s s) s) @p1 p13K) of
                                                                        (MkSomeMeet _ mrKFG _, MkSomeTriposPred rKFFP13, MkSomeTriposPred rKGSP13, MkSomeTriposPred rKSSXEx, MkSomeTriposPred @kp1a rKP1a, MkSomeTriposPred @kp1b rKP1b, MkSomeTriposPred rKP1m, MkSomeTriposPred @p13P1 rP13P1) ->
                                                                            case (hpMeet hpSSX (allOk @kp1a) (allOk @kp1b), trReidxTot tp @(TriTriple s s x) @(TriTriple (TriPair s s) (TriPair s s) s) @(TripleOk s s x okS okS okX) @(TripleOk (TriPair s s) (TriPair s s) s (PairOk s s okS okS) (PairOk s s okS okS) okS) @(KToTripRel s x) @p13P1 kTo3) of
                                                                                (MkSomeMeet _ mrKP1 _, MkSomeTriposPred rK3P13) ->
                                                                                    let haveS11 = hpTrans hpSSX (triMeetL tp mrMM) (trReidxMono tp p13SSX rM13 rS11 (tmStrictL morM rDfSX))
                                                                                        haveS22 = hpTrans hpSSX (triMeetR tp mrMM) (trReidxMono tp p23SSX rM23 rS22 (tmStrictL morM rDfSX))
                                                                                        haveKE1 = hpTrans hpSSX haveS11 (preFwd (triReidxSquare tp p13SSX dfSX kToDiag ppF (MkSetFunExtEq (\_ (MkTriCompRel MkProj13Rel MkDiagFstRel) -> MkTriCompRel MkKToDiagRel MkPPFstRel) (\_ (MkTriCompRel MkKToDiagRel MkPPFstRel) -> MkTriCompRel MkProj13Rel MkDiagFstRel)) rDfSX rS11 rPX rKE1))
                                                                                        haveKE2 = hpTrans hpSSX haveS22 (preFwd (triReidxSquare tp p23SSX dfSX kToDiag ppS (MkSetFunExtEq (\_ (MkTriCompRel MkProj23Rel MkDiagFstRel) -> MkTriCompRel MkKToDiagRel MkPPSndRel) (\_ (MkTriCompRel MkKToDiagRel MkPPSndRel) -> MkTriCompRel MkProj23Rel MkDiagFstRel)) rDfSX rS22 rPY rKE2))
                                                                                        haveKEqXY = hpTrans hpSSX (triMeetIntro tp mrKXY haveKE1 haveKE2) (preBwd (triReidxMeetEq tp kToDiag mrXY rKE1 rKE2 rKEqXY mrKXY))
                                                                                        haveKFX = hpTrans hpSSX haveS11 (preFwd (triReidxSquare tp p13SSX dfSX kToP pFX (MkSetFunExtEq (\_ (MkTriCompRel MkProj13Rel MkDiagFstRel) -> MkTriCompRel MkKToPairRel MkPFstXRel) (\_ (MkTriCompRel MkKToPairRel MkPFstXRel) -> MkTriCompRel MkProj13Rel MkDiagFstRel)) rDfSX rS11 rFX rKFX))
                                                                                        haveKFY = hpTrans hpSSX haveS22 (preFwd (triReidxSquare tp p23SSX dfSX kToP pFY (MkSetFunExtEq (\_ (MkTriCompRel MkProj23Rel MkDiagFstRel) -> MkTriCompRel MkKToPairRel MkPFstYRel) (\_ (MkTriCompRel MkKToPairRel MkPFstYRel) -> MkTriCompRel MkProj23Rel MkDiagFstRel)) rDfSX rS22 rFY rKFY))
                                                                                        haveKFst = hpTrans hpSSX (triMeetIntro tp mrKF haveKFX haveKFY) (preBwd (triReidxMeetEq tp kToP mrF rKFX rKFY rKFst mrKF))
                                                                                        haveKSX = hpTrans hpSSX haveS11 (preFwd (triReidxSquare tp p13SSX dfSX kToP2 pSX (MkSetFunExtEq (\_ (MkTriCompRel MkProj13Rel MkDiagFstRel) -> MkTriCompRel MkKToPair2Rel MkPSndXRel) (\_ (MkTriCompRel MkKToPair2Rel MkPSndXRel) -> MkTriCompRel MkProj13Rel MkDiagFstRel)) rDfSX rS11 rSX rKSX))
                                                                                        haveKSY = hpTrans hpSSX haveS22 (preFwd (triReidxSquare tp p23SSX dfSX kToP2 pSY (MkSetFunExtEq (\_ (MkTriCompRel MkProj23Rel MkDiagFstRel) -> MkTriCompRel MkKToPair2Rel MkPSndYRel) (\_ (MkTriCompRel MkKToPair2Rel MkPSndYRel) -> MkTriCompRel MkProj23Rel MkDiagFstRel)) rDfSX rS22 rSY rKSY))
                                                                                        haveKSnd = hpTrans hpSSX (triMeetIntro tp mrKS haveKSX haveKSY) (preBwd (triReidxMeetEq tp kToP2 mrS rKSX rKSY rKSnd mrKS))
                                                                                        haveKFF = hpTrans hpSSX (triMeetIntro tp mrKFF (hpTrans hpSSX haveKFst (preFwd (triReidxCompExt tp kToFF p12FF kToP (MkSetFunExtEq (\(MkTripleOk _ _ _) MkKToPairRel -> MkTriCompRel MkKToFFRel MkProj12Rel) (\_ (MkTriCompRel MkKToFFRel MkProj12Rel) -> MkKToPairRel)) rFF12 rKFF12 rKFst))) (hpTrans hpSSX (triMeetL tp mrMM) (preFwd (triReidxCompExt tp kToFF p23FF p13SSX (MkSetFunExtEq (\(MkTripleOk _ _ _) MkProj13Rel -> MkTriCompRel MkKToFFRel MkProj23Rel) (\_ (MkTriCompRel MkKToFFRel MkProj23Rel) -> MkProj13Rel)) rFF23 rKFF23 rM13)))) (hpTrans hpSSX (preBwd (triReidxMeetEq tp kToFF mrFF rKFF12 rKFF23 rKFFM mrKFF)) (hpTrans hpSSX (trReidxMono tp kToFF rKFFM rKFFP13 (trExistsAdjFwd tp p13FF eFF rP13FFst (hpRefl hpSSxX MkAllOk))) (preBwd (triReidxCompExt tp kToFF p13FF kToSSX (MkSetFunExtEq (\(MkTripleOk _ _ _) MkKToPairXRel -> MkTriCompRel MkKToFFRel MkProj13Rel) (\_ (MkTriCompRel MkKToFFRel MkProj13Rel) -> MkKToPairXRel)) rP13FFst rKFFP13 rKFFst))))
                                                                                        haveKGS = hpTrans hpSSX (triMeetIntro tp mrKGS (hpTrans hpSSX haveKSnd (preFwd (triReidxCompExt tp kToGS p12FF kToP2 (MkSetFunExtEq (\(MkTripleOk _ _ _) MkKToPair2Rel -> MkTriCompRel MkKToGSRel MkProj12Rel) (\_ (MkTriCompRel MkKToGSRel MkProj12Rel) -> MkKToPair2Rel)) rGS12 rKGS12 rKSnd))) (hpTrans hpSSX (triMeetR tp mrMM) (preFwd (triReidxCompExt tp kToGS p23FF p23SSX (MkSetFunExtEq (\(MkTripleOk _ _ _) MkProj23Rel -> MkTriCompRel MkKToGSRel MkProj23Rel) (\_ (MkTriCompRel MkKToGSRel MkProj23Rel) -> MkProj23Rel)) rGS23 rKGS23 rM23)))) (hpTrans hpSSX (preBwd (triReidxMeetEq tp kToGS mrGS rKGS12 rKGS23 rKGSM mrKGS)) (hpTrans hpSSX (trReidxMono tp kToGS rKGSM rKGSP13 (trExistsAdjFwd tp p13FF eGS rP13GSnd (hpRefl hpSSxX MkAllOk))) (preBwd (triReidxCompExt tp kToGS p13FF kToSSX (MkSetFunExtEq (\(MkTripleOk _ _ _) MkKToPairXRel -> MkTriCompRel MkKToGSRel MkProj13Rel) (\_ (MkTriCompRel MkKToGSRel MkProj13Rel) -> MkKToPairXRel)) rP13GSnd rKGSP13 rKGSnd))))
                                                                                        haveKDom = hpTrans hpSSX (triMeetIntro tp mrKFG haveKFF haveKGS) (hpTrans hpSSX (preBwd (triReidxMeetEq tp kToSSX mrFGEq rKFFst rKGSnd rKFGMeet mrKFG)) (hpTrans hpSSX (trReidxMono tp kToSSX rKFGMeet rKSSXEx (trExistsAdjFwd tp fstSSX eFGEq rFstSSXEx (hpRefl hpSS MkAllOk))) (preFwd (triReidxSquare tp kToSSX fstSSX kToDiag fstSSSS (MkSetFunExtEq (\_ (MkTriCompRel MkKToPairXRel MkFstRel) -> MkTriCompRel MkKToDiagRel MkFstRel) (\_ (MkTriCompRel MkKToDiagRel MkFstRel) -> MkTriCompRel MkKToPairXRel MkFstRel)) rFstSSXEx rKSSXEx rDomEq rKEqDom))))
                                                                                        haveKPb = hpTrans hpSSX (triMeetIntro tp mrKPb haveKEqXY haveKDom) (preBwd (triReidxMeetEq tp kToDiag mrPb rKEqXY rKEqDom rKEqPb mrKPb))
                                                                                        toKP1a = hpTrans hpSSX haveKPb (preFwd (triReidxCompExt tp kTo3 p12K kToDiag (MkSetFunExtEq (\(MkTripleOk _ _ _) MkKToDiagRel -> MkTriCompRel MkKToTripRel MkProj12Rel) (\_ (MkTriCompRel MkKToTripRel MkProj12Rel) -> MkKToDiagRel)) rP1a rKP1a rKEqPb))
                                                                                        toKP1b = hpTrans hpSSX haveKFst (preFwd (triReidxCompExt tp kTo3 p23K kToP (MkSetFunExtEq (\(MkTripleOk _ _ _) MkKToPairRel -> MkTriCompRel MkKToTripRel MkProj23Rel) (\_ (MkTriCompRel MkKToTripRel MkProj23Rel) -> MkKToPairRel)) rP1b rKP1b rKFst))
                                                                                     in hpTrans hpSSX (hpTrans hpSSX (triMeetIntro tp mrKP1 toKP1a toKP1b) (preBwd (triReidxMeetEq tp kTo3 mrP1 rKP1a rKP1b rKP1m mrKP1))) (hpTrans hpSSX (trReidxMono tp kTo3 rKP1m rK3P13 (trExistsAdjFwd tp p13K eP1 rP13P1 (hpRefl (trFiber tp @(TriPair (TriPair s s) s) @(PairOk (TriPair s s) s (PairOk s s okS okS) okS)) MkAllOk))) (preBwd (triReidxCompExt tp kTo3 p13K kToP (MkSetFunExtEq (\(MkTripleOk _ _ _) MkKToPairRel -> MkTriCompRel MkKToTripRel MkProj13Rel) (\_ (MkTriCompRel MkKToTripRel MkProj13Rel) -> MkKToPairRel)) rP13P1 rK3P13 rKP1)))
                                -- Step B: p2((s1, s2), s3) |- eqS(s2, s3) (hence kToP* p2 |- eqS(s2, s1) |- eqS(s1, s2))!
                                p2ToEqS23 =
                                    case (trReidxTot tp @(TriPair (TriPair s s) s) @(TriPair s s) @(PairOk (TriPair s s) s (PairOk s s okS okS) okS) @(PairOk s s okS okS) @(PSndYRel s s) @eqS pSY, trReidxTot tp @(TriTriple (TriPair s s) (TriPair s s) s) @(TriPair (TriPair s s) (TriPair s s)) @(TripleOk (TriPair s s) (TriPair s s) s (PairOk s s okS okS) (PairOk s s okS okS) okS) @(PairOk (TriPair s s) (TriPair s s) (PairOk s s okS okS) (PairOk s s okS okS)) @(Proj12Rel (TriPair s s) (TriPair s s) s) @e2 p12K, trReidxTot tp @(TriTriple (TriPair s s) (TriPair s s) s) @(TriPair (TriPair s s) s) @(TripleOk (TriPair s s) (TriPair s s) s (PairOk s s okS okS) (PairOk s s okS okS) okS) @(PairOk (TriPair s s) s (PairOk s s okS okS) okS) @(Proj23Rel (TriPair s s) (TriPair s s) s) @sy p23K) of
                                        (MkSomeTriposPred @syDirect rSYDirect, MkSomeTriposPred rP12E2, MkSomeTriposPred rP23SY) ->
                                            case (trReidxTot tp @(TriTriple (TriPair s s) (TriPair s s) s) @(TriPair (TriPair s s) s) @(TripleOk (TriPair s s) (TriPair s s) s (PairOk s s okS okS) (PairOk s s okS okS) okS) @(PairOk (TriPair s s) s (PairOk s s okS okS) okS) @(Proj13Rel (TriPair s s) (TriPair s s) s) @syDirect p13K, trReidxTot tp @(TriTriple s s s) @(TriPair s s) @(TripleOk s s s okS okS okS) @(PairOk s s okS okS) @(Proj12Rel s s s) @eqS (proj12SetFun @s @s @s @okS @okS @okS), trReidxTot tp @(TriTriple s s s) @(TriPair s s) @(TripleOk s s s okS okS okS) @(PairOk s s okS okS) @(Proj23Rel s s s) @eqS (proj23SetFun @s @s @s @okS @okS @okS), trReidxTot tp @(TriTriple s s s) @(TriPair s s) @(TripleOk s s s okS okS okS) @(PairOk s s okS okS) @(Proj13Rel s s s) @eqS (proj13SetFun @s @s @s @okS @okS @okS)) of
                                                (MkSomeTriposPred rP13SY, MkSomeTriposPred @t12 rT12, MkSomeTriposPred @t23 rT23, MkSomeTriposPred @t13 rT13) ->
                                                    case hpMeet (trFiber tp @(TriTriple s s s) @(TripleOk s s s okS okS okS)) (allOk @t12) (allOk @t23) of
                                                        MkSomeMeet @tm _ mrTM _ ->
                                                            let l3 :: SetFun (TriTriple (TriPair s s) (TriPair s s) s) (TriTriple s s s) (TripleOk (TriPair s s) (TriPair s s) s (PairOk s s okS okS) (PairOk s s okS okS) okS) (TripleOk s s s okS okS okS) (PSndL3YRel s s)
                                                                l3 = MkSetFun (\(MkTripleOk (MkPairOk _ oy1) (MkPairOk _ oy2) oy3) -> MkSomeRelOut (MkTripleOk oy1 oy2 oy3) MkPSndL3YRel) (\_ MkPSndL3YRel MkPSndL3YRel -> Refl) (\(MkTripleOk (MkPairOk _ oy1) (MkPairOk _ oy2) oy3) MkPSndL3YRel -> MkTripleOk oy1 oy2 oy3)
                                                             in case (trReidxTot tp @(TriTriple (TriPair s s) (TriPair s s) s) @(TriTriple s s s) @(TripleOk (TriPair s s) (TriPair s s) s (PairOk s s okS okS) (PairOk s s okS okS) okS) @(TripleOk s s s okS okS okS) @(PSndL3YRel s s) @t12 l3, trReidxTot tp @(TriTriple (TriPair s s) (TriPair s s) s) @(TriTriple s s s) @(TripleOk (TriPair s s) (TriPair s s) s (PairOk s s okS okS) (PairOk s s okS okS) okS) @(TripleOk s s s okS okS okS) @(PSndL3YRel s s) @t23 l3, trReidxTot tp @(TriTriple (TriPair s s) (TriPair s s) s) @(TriTriple s s s) @(TripleOk (TriPair s s) (TriPair s s) s (PairOk s s okS okS) (PairOk s s okS okS) okS) @(TripleOk s s s okS okS okS) @(PSndL3YRel s s) @t13 l3, trReidxTot tp @(TriTriple (TriPair s s) (TriPair s s) s) @(TriTriple s s s) @(TripleOk (TriPair s s) (TriPair s s) s (PairOk s s okS okS) (PairOk s s okS okS) okS) @(TripleOk s s s okS okS okS) @(PSndL3YRel s s) @tm l3, trReidxTot tp @(TriTriple (TriPair s s) (TriPair s s) s) @(TriPair (TriPair s s) (TriPair s s)) @(TripleOk (TriPair s s) (TriPair s s) s (PairOk s s okS okS) (PairOk s s okS okS) okS) @(PairOk (TriPair s s) (TriPair s s) (PairOk s s okS okS) (PairOk s s okS okS)) @(Proj12Rel (TriPair s s) (TriPair s s) s) @eqSS p12K) of
                                                                    (MkSomeTriposPred @lt12 rLT12, MkSomeTriposPred @lt23 rLT23, MkSomeTriposPred rLT13, MkSomeTriposPred rLTM, MkSomeTriposPred rP12XY) ->
                                                                        case (hpMeet hpSSxS (allOk @lt12) (allOk @lt23), trReidxTot tp @(TriTriple s s x) @(TriPair (TriPair s s) s) @(TripleOk s s x okS okS okX) @(PairOk (TriPair s s) s (PairOk s s okS okS) okS) @(KToPairRel s x) @syDirect kToP, trReidxTot tp @(TriPair s s) @(TriPair s s) @(PairOk s s okS okS) @(PairOk s s okS okS) @(SwapRel s s) @eqS swS) of
                                                                            (MkSomeMeet _ mrLT _, MkSomeTriposPred rKSYDirect, MkSomeTriposPred @eqSw rSwS) ->
                                                                                case trReidxTot tp @(TriTriple s s x) @(TriPair s s) @(TripleOk s s x okS okS okX) @(PairOk s s okS okS) @(Proj12Rel s s x) @eqSw p12SSX of
                                                                                    MkSomeTriposPred rP12Sw ->
                                                                                        let g1 = hpTrans hpSSxS (triMeetL tp mrP2) (hpTrans hpSSxS (trReidxMono tp p12K rP2a rP12XY (triMeetL tp mrPb)) (hpTrans hpSSxS (trReidxMono tp p12K rP12XY rP12E2 (triMeetR tp mrXY)) (preFwd (triReidxSquare tp p12K ppS l3 (proj12SetFun @s @s @s @okS @okS @okS) (MkSetFunExtEq (\(MkTripleOk (MkPairOk _ _) (MkPairOk _ _) _) (MkTriCompRel MkProj12Rel MkPPSndRel) -> MkTriCompRel MkPSndL3YRel MkProj12Rel) (\_ (MkTriCompRel MkPSndL3YRel MkProj12Rel) -> MkTriCompRel MkProj12Rel MkPPSndRel)) rPY rP12E2 rT12 rLT12))))
                                                                                            g2 = hpTrans hpSSxS (triMeetR tp mrP2) (hpTrans hpSSxS (trReidxMono tp p23K rP2b rP23SY (triMeetR tp mrS)) (preFwd (triReidxSquare tp p23K pSY l3 (proj23SetFun @s @s @s @okS @okS @okS) (MkSetFunExtEq (\(MkTripleOk (MkPairOk _ _) (MkPairOk _ _) _) (MkTriCompRel MkProj23Rel MkPSndYRel) -> MkTriCompRel MkPSndL3YRel MkProj23Rel) (\_ (MkTriCompRel MkPSndL3YRel MkProj23Rel) -> MkTriCompRel MkProj23Rel MkPSndYRel)) rSY rP23SY rT23 rLT23)))
                                                                                            p2ToSY = trExistsAdjBwd tp p13K eP2 rP13SY (hpTrans hpSSxS (hpTrans hpSSxS (triMeetIntro tp mrLT g1 g2) (preBwd (triReidxMeetEq tp l3 mrTM rLT12 rLT23 rLTM mrLT))) (hpTrans hpSSxS (trReidxMono tp l3 rLTM rLT13 (toTrans (tmDom morM) rT12 rT23 rT13 mrTM)) (preBwd (triReidxSquare tp p13K pSY l3 (proj13SetFun @s @s @s @okS @okS @okS) (MkSetFunExtEq (\(MkTripleOk (MkPairOk _ _) (MkPairOk _ _) _) (MkTriCompRel MkProj13Rel MkPSndYRel) -> MkTriCompRel MkPSndL3YRel MkProj13Rel) (\_ (MkTriCompRel MkPSndL3YRel MkProj13Rel) -> MkTriCompRel MkProj13Rel MkPSndYRel)) rSYDirect rP13SY rT13 rLT13))))
                                                                                            symBack =
                                                                                                case (trReidxTot tp @(TriPair s s) @(TriPair s s) @(PairOk s s okS okS) @(PairOk s s okS okS) @(SwapRel s s) @eqSw swS, trReidxTot tp @(TriPair s s) @(TriPair s s) @(PairOk s s okS okS) @(PairOk s s okS okS) @(IdRel (TriPair s s)) @eqS (idSetFun @(TriPair s s) @(PairOk s s okS okS))) of
                                                                                                    (MkSomeTriposPred rSwSw, MkSomeTriposPred rIdS) ->
                                                                                                        hpTrans hpSS (trReidxMono tp swS rSwS rSwSw (toSym (tmDom morM) rSwS)) (hpTrans hpSS (preBwd (triReidxCompExt tp swS swS (idSetFun @(TriPair s s) @(PairOk s s okS okS)) (MkSetFunExtEq (\(MkPairOk _ _) MkIdRel -> MkTriCompRel MkSwapRel MkSwapRel) (\_ (MkTriCompRel MkSwapRel MkSwapRel) -> MkIdRel)) rSwS rSwSw rIdS)) (preFwd (trReidxId tp rIdS)))
                                                                                         in hpTrans hpSSX (trReidxMono tp kToP rKP2 rKSYDirect p2ToSY) (hpTrans hpSSX (preFwd (triReidxSquare tp kToP pSY p12SSX swS (MkSetFunExtEq (\_ (MkTriCompRel MkKToPairRel MkPSndYRel) -> MkTriCompRel MkProj12Rel MkSwapRel) (\_ (MkTriCompRel MkProj12Rel MkSwapRel) -> MkTriCompRel MkKToPairRel MkPSndYRel)) rSYDirect rKSYDirect rSwS rP12Sw)) (trReidxMono tp p12SSX rP12Sw rE12 symBack))
                             in
                                hpTrans hpSSX toKP1 (hpTrans hpSSX (trReidxMono tp kToP rKP1 rKP2 (preFwd eqP1P2)) p2ToEqS23)

-- | Auxiliary projections for 'triMonoToInj'.
data KToPairRel (s :: Type) (x :: Type) (t :: TriTriple s s x) (p :: TriPair (TriPair s s) s) where
    MkKToPairRel :: forall {s :: Type} {x :: Type} {s1 :: s} {s2 :: s} {vx :: x}. KToPairRel s x (MkTriTriple s1 s2 vx) (MkTriPair (MkTriPair s1 s2) s1)

data KToPair2Rel (s :: Type) (x :: Type) (t :: TriTriple s s x) (p :: TriPair (TriPair s s) s) where
    MkKToPair2Rel :: forall {s :: Type} {x :: Type} {s1 :: s} {s2 :: s} {vx :: x}. KToPair2Rel s x (MkTriTriple s1 s2 vx) (MkTriPair (MkTriPair s1 s2) s2)

data KToTripRel (s :: Type) (x :: Type) (t :: TriTriple s s x) (u :: TriTriple (TriPair s s) (TriPair s s) s) where
    MkKToTripRel :: forall {s :: Type} {x :: Type} {s1 :: s} {s2 :: s} {vx :: x}. KToTripRel s x (MkTriTriple s1 s2 vx) (MkTriTriple (MkTriPair s1 s2) (MkTriPair s1 s2) s1)

data KToPairXRel (s :: Type) (x :: Type) (t :: TriTriple s s x) (p :: TriPair (TriPair s s) x) where
    MkKToPairXRel :: forall {s :: Type} {x :: Type} {s1 :: s} {s2 :: s} {vx :: x}. KToPairXRel s x (MkTriTriple s1 s2 vx) (MkTriPair (MkTriPair s1 s2) vx)

data KToFFRel (s :: Type) (x :: Type) (t :: TriTriple s s x) (u :: TriTriple (TriPair s s) s x) where
    MkKToFFRel :: forall {s :: Type} {x :: Type} {s1 :: s} {s2 :: s} {vx :: x}. KToFFRel s x (MkTriTriple s1 s2 vx) (MkTriTriple (MkTriPair s1 s2) s1 vx)

data KToGSRel (s :: Type) (x :: Type) (t :: TriTriple s s x) (u :: TriTriple (TriPair s s) s x) where
    MkKToGSRel :: forall {s :: Type} {x :: Type} {s1 :: s} {s2 :: s} {vx :: x}. KToGSRel s x (MkTriTriple s1 s2 vx) (MkTriTriple (MkTriPair s1 s2) s2 vx)

data KToDiagRel (s :: Type) (x :: Type) (t :: TriTriple s s x) (p :: TriPair (TriPair s s) (TriPair s s)) where
    MkKToDiagRel :: forall {s :: Type} {x :: Type} {s1 :: s} {s2 :: s} {vx :: x}. KToDiagRel s x (MkTriTriple s1 s2 vx) (MkTriPair (MkTriPair s1 s2) (MkTriPair s1 s2))

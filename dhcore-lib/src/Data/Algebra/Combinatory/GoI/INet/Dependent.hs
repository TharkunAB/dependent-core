{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Lafont Interaction Combinators (Lafont, 1990 and 1997), lock-free parallel
active-pair confluence, and pure @CON@-only linear @BCI@ compilation.

Provides:

  * Soundness of Lafont's four interaction rules (@CON-CON@ annihilation,
    @DUP-DUP@ same-label annihilation vs distinct-label commutation,
    @DUP-CON@ commutation, and @ERA-*@ erasure) preserving symmetric
    irreflexive port wiring ('ValidWiring') and prefix-free cell identifiers
    ('PrefixFree', 'stepPairPreservesValid').
  * The Disjoint Active-Pair Diamond Property ('stepPairCommutes', Strong
    Confluence, Lafont 1997): any two disjoint active pairs stay mutually
    active and commute in one step up to extensional net equivalence ('NetEqv').
  * Lock-free parallel execution soundness ('stepParallelLockFreeEqSeq',
    'stepParallelPreservesValid', 'stepParallelSwap'): decoding a disjoint
    batch purely against the immutable initial snapshot agrees verbatim with
    sequential execution in any order.
  * Pure @CON@-only linear net invariants ('IsConOnly',
    'stepPairPreservesConOnly', 'compileBCIIsConOnly', 'compileBCIValidNet',
    'compileBCIGoIAgree') and universal @CON-CON@ beta-contraction theorems for
    @I@, @B@, and @C@ ('inetIContract', 'inetBContract', 'inetCContract',
    'bciRedexISound').

See Note [Lafont Interaction Combinators and lock-free parallel confluence] and
Note [Upstreaming to dependent-math] in "Data.Algebra.Combinatory.Dependent".
-}
module Data.Algebra.Combinatory.GoI.INet.Dependent (
    -- * Re-exported syntax, rewriting engine, and BCI compiler
    module Data.Algebra.Combinatory.GoI.INet.Syntax.Dependent,

    -- * Cell, slot, endpoint equality and prefix-free ancestor lemmas
    IsCellKind (..),
    IsEndpoint (..),
    eqCellIdRefl,
    eqCellIdSound,
    eqCellIdSym,
    neqCellIdToFalse,
    eqSlotRefl,
    eqSlotSound,
    neqSlotToFalse,
    eqEndpointRefl,
    eqEndpointSound,
    eqEndpointSym,
    neqEndpointToFalse,
    isAncestorEqRefl,
    isAncestorEqSplitL,
    isAncestorEqSplitR,
    isStrictAncestorSplitL,
    isStrictAncestorSplitR,
    isStrictAncestorToEq,
    isAncestorEqTrans,
    isStrictAncestorTrans,
    ancestorDepthLE,
    notStrictAncestorSelf,
    notSplitLEqSelf,
    notSplitREqSelf,

    -- * First-order store lemmas and extensional net equivalence
    lookupSetCellSame,
    lookupSetCellDiff,
    lookupSetWireSame,
    lookupSetWireDiff,
    applyCellEntriesAppend,
    applyWireOpsAppend,
    CellEqv (..),
    cellEqvRefl,
    cellEqvSym,
    cellEqvTrans,
    setCellCong,
    applyCellEntriesCong,
    WireEqv (..),
    wireEqvRefl,
    wireEqvSym,
    wireEqvTrans,
    setWireCong,
    applyWireOpCong,
    applyWireOpsCong,
    NetEqv (..),
    netEqvRefl,
    netEqvSym,
    netEqvTrans,
    stepPairCong,

    -- * Symmetric wiring invariants and atomic WireOp commutation algebra
    ValidWiring (..),
    vwInj,
    OpReady (..),
    applyWireOpValid,
    DisjointOp (..),
    disjointOpSym,
    disjointOpPreservesReady,
    wireOpCommutes,
    OpsReady (..),
    DisjointOps (..),
    applyWireOpsValid,
    disjointOpsPreservesReady,
    applyWireOpsCommute,

    -- * Lafont net validity, Disjoint Active-Pair Diamond, and lock-free parallelism
    PrefixFree (..),
    ValidNet (..),
    IsActivePair (..),
    DisjointPairs (..),
    disjointPairsSym,
    planRedexOpsReady,
    stepPairPreservesValid,
    disjointPairStaysActive,
    stepPairCommutes,
    DisjointFromBatch (..),
    DisjointActiveBatch (..),
    stepParallelLockFreeEqSeq,
    stepParallelPreservesValid,
    stepParallelSwap,
    INetSteps (..),
    inetStepsTrans,
    inetStepsCong,

    -- * Pure CON-only linear nets, BCI compilation, and universal beta-contraction
    IsConOnly (..),
    stepPairPreservesConOnly,
    compileBCIIsConOnly,
    compileBCIValidNet,
    compileBCIGoIAgree,
    IContractRes (..),
    FourNeq (..),
    FourWireRes (..),
    inetIContract,
    inetBContract,
    inetCContract,
    bciRedexISound,
) where

import Data.Algebra.Combinatory.GoI.Dependent (CompiledBCI (..), compileBCIToWitness)
import Data.Algebra.Combinatory.GoI.INet.Syntax.Dependent
import Data.Algebra.Combinatory.GoI.Machine.Dependent (GoI (..), compileBCI (..))
import Data.Kind (Type)
import Data.Logic.Hilbert.Dependent (HTerm (..))
import Data.Nat.Dependent (LE (..), Nat (..), eqNat (..))
import Data.Nat.Dependent.Properties (eqNatRefl, eqNatSound)
import Data.Nat.Order.Dependent (invLESucc, leRefl, leSuccR)
import Data.Type.Equality.Dependent (sym, trans, (:~:) (Refl))
import Data.Void (Void)
import GHC.List (List)

{- Note [Lafont Interaction Combinators and lock-free parallel confluence]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Following Yves Lafont, "Interaction Nets" (POPL 1990) and "Interaction
Combinators" (Information and Computation 137(1), 1997), an interaction net
consists of three combinator agents ('CKCon', 'CKDup' @l@, 'CKEra') connected
by undirected wires ('ValidWiring': symmetric, irreflexive partial involution
on ports). Every active pair connects two principal ports ('SPrin').

Two design choices make parallel confluence and lock-free execution exact
without alpha-renaming or a global allocator:

  1. Prefix-free binary-trie cell identifiers ('CellId'): when active pair
     @(u, v)@ spawns fresh cells (two 'CKEra' cells during erasure, or four
     cells during commutation), it allocates strictly deterministic children
     'SplitL' @u@, 'SplitR' @u@, 'SplitL' @v@, 'SplitR' @v@ of the two
     destroyed cells. The 'PrefixFree' invariant (no live cell has a live or
     wired strict descendant) is preserved by every interaction step and forces
     fresh cells of disjoint active pairs to be strictly disjoint.
  2. Elementary 'WireOp' decomposition with closed-form pointwise lookup specs:
     every Lafont rule decomposes into 'WODisconnect', 'WOConnectFresh',
     'WORedirect', and 'WOSplice'. On any 'ValidWiring', each op has a
     4-branch pointwise specification ('lookupRedirectSpec', 'lookupSpliceSpec'),
     so any two 'DisjointOp' operations preserve each other's readiness and
     commute pointwise ('wireOpCommutes'), including across arbitrary
     aux-to-aux chains and 4-cycles.

Consequently:
  * 'stepPairCommutes' proves the 1-step Disjoint Active-Pair Diamond Property
    (Lafont 1997 strong confluence) up to pointwise 'NetEqv'.
  * 'planRedex' reads only the cell kinds of @(u, v)@ from the frozen initial
    snapshot; 'stepParallelLockFreeEqSeq' proves that two-phase lock-free
    batch reduction produces the exact same 'INet' as sequential reduction,
    and 'stepParallelSwap' proves order independence under transposition.
  * Closed @BCI@ 'HTerm' terms compile ('compileBCIToINet') into pure
    @CON@-only valid nets ('compileBCIIsConOnly', 'compileBCIValidNet') where
    every step is pure @CON-CON@ annihilation ('stepPairPreservesConOnly'),
    matching 'compileGoIToINet' ('compileBCIGoIAgree').
-}

-- ---------------------------------------------------------------------------
-- Equality and prefix-free ancestor lemmas
-- ---------------------------------------------------------------------------

-- | Eliminate 'Void' into any type.
absurdV :: forall (a :: Type). Void -> a
absurdV v = case v of {}

-- | Retained runtime copy of a type-level 'CellKind'.
type IsCellKind :: CellKind -> Type
data IsCellKind k where
    MkIsCellKind :: foreach (k :: CellKind) -> IsCellKind k

-- | Retained runtime copy of a type-level 'Endpoint'.
type IsEndpoint :: Endpoint -> Type
data IsEndpoint e where
    MkIsEndpoint :: foreach (e :: Endpoint) -> IsEndpoint e

-- | Decidable witness splitting a boolean type index without nested retained patterns.
type DecBool :: Bool -> Type
data DecBool b where
    DBTrue :: forall {b :: Bool}. b :~: True -> DecBool b
    DBFalse :: forall {b :: Bool}. b :~: False -> DecBool b

-- | Split any 'Bool' into a 'DecBool' witness.
decBool :: foreach (b :: Bool) -> DecBool b
decBool True = DBTrue Refl
decBool False = DBFalse Refl

-- | Decidable witness splitting a 'Maybe Endpoint' index with retained payload.
type DecMaybeEnd :: Maybe Endpoint -> Type
data DecMaybeEnd m where
    DMENothing :: forall {m :: Maybe Endpoint}. m :~: Nothing -> DecMaybeEnd m
    DMEJust :: forall {m :: Maybe Endpoint} {e :: Endpoint}. IsEndpoint e -> m :~: Just e -> DecMaybeEnd m

-- | Split any 'Maybe Endpoint' into a 'DecMaybeEnd' witness.
decMaybeEnd :: foreach (m :: Maybe Endpoint) -> DecMaybeEnd m
decMaybeEnd Nothing = DMENothing Refl
decMaybeEnd (Just e) = DMEJust (MkIsEndpoint e) Refl

-- | Reflexivity of 'eqCellId'.
eqCellIdRefl :: foreach (c :: CellId) -> eqCellId c c :~: True
eqCellIdRefl (RootCell n) = eqNatRefl n
eqCellIdRefl (SplitL c) = eqCellIdRefl c
eqCellIdRefl (SplitR c) = eqCellIdRefl c

-- | Soundness of 'eqCellId'.
eqCellIdSound :: foreach (a :: CellId) (b :: CellId) -> eqCellId a b :~: True -> a :~: b
eqCellIdSound (RootCell m) (RootCell n) eq = case eqNatSound m n eq of
    Refl -> Refl
eqCellIdSound (SplitL a) (SplitL b) eq = case eqCellIdSound a b eq of
    Refl -> Refl
eqCellIdSound (SplitR a) (SplitR b) eq = case eqCellIdSound a b eq of
    Refl -> Refl
eqCellIdSound (RootCell _) (SplitL _) eq = case eq of {}
eqCellIdSound (RootCell _) (SplitR _) eq = case eq of {}
eqCellIdSound (SplitL _) (RootCell _) eq = case eq of {}
eqCellIdSound (SplitL _) (SplitR _) eq = case eq of {}
eqCellIdSound (SplitR _) (RootCell _) eq = case eq of {}
eqCellIdSound (SplitR _) (SplitL _) eq = case eq of {}

-- | Symmetry of 'eqCellId'.
eqCellIdSym :: foreach (a :: CellId) (b :: CellId) -> eqCellId a b :~: eqCellId b a
eqCellIdSym a b = case decBool (eqCellId a b) of
    DBTrue eqAB -> case eqCellIdSound a b eqAB of
        Refl -> trans eqAB (sym (eqCellIdRefl a))
    DBFalse eqAB -> case decBool (eqCellId b a) of
        DBTrue eqBA -> case eqCellIdSound b a eqBA of
            Refl -> case trans (sym eqAB) (eqCellIdRefl a) of {}
        DBFalse eqBA -> trans eqAB (sym eqBA)

-- | Distinct 'CellId's evaluate 'eqCellId' to 'False'.
neqCellIdToFalse :: foreach (a :: CellId) (b :: CellId) -> (a :~: b -> Void) -> eqCellId a b :~: False
neqCellIdToFalse a b neq = case decBool (eqCellId a b) of
    DBTrue eq -> absurdV (neq (eqCellIdSound a b eq))
    DBFalse eq -> eq

-- | Reflexivity of 'eqSlot'.
eqSlotRefl :: foreach (s :: Slot) -> eqSlot s s :~: True
eqSlotRefl SPrin = Refl
eqSlotRefl SAux1 = Refl
eqSlotRefl SAux2 = Refl

-- | Soundness of 'eqSlot'.
eqSlotSound :: foreach (s1 :: Slot) (s2 :: Slot) -> eqSlot s1 s2 :~: True -> s1 :~: s2
eqSlotSound SPrin SPrin Refl = Refl
eqSlotSound SAux1 SAux1 Refl = Refl
eqSlotSound SAux2 SAux2 Refl = Refl
eqSlotSound SPrin SAux1 eq = case eq of {}
eqSlotSound SPrin SAux2 eq = case eq of {}
eqSlotSound SAux1 SPrin eq = case eq of {}
eqSlotSound SAux1 SAux2 eq = case eq of {}
eqSlotSound SAux2 SPrin eq = case eq of {}
eqSlotSound SAux2 SAux1 eq = case eq of {}

-- | Distinct 'Slot's evaluate 'eqSlot' to 'False'.
neqSlotToFalse :: foreach (s1 :: Slot) (s2 :: Slot) -> (s1 :~: s2 -> Void) -> eqSlot s1 s2 :~: False
neqSlotToFalse s1 s2 neq = case decBool (eqSlot s1 s2) of
    DBTrue eq -> absurdV (neq (eqSlotSound s1 s2 eq))
    DBFalse eq -> eq

-- | Reflexivity of 'eqEndpoint'.
eqEndpointRefl :: foreach (e :: Endpoint) -> eqEndpoint e e :~: True
eqEndpointRefl (EFree n) = eqNatRefl n
eqEndpointRefl (EPort c s) = case eqCellIdRefl c of
    Refl -> eqSlotRefl s

-- | Soundness of 'eqEndpoint'.
eqEndpointSound :: foreach (a :: Endpoint) (b :: Endpoint) -> eqEndpoint a b :~: True -> a :~: b
eqEndpointSound (EFree m) (EFree n) eq = case eqNatSound m n eq of
    Refl -> Refl
eqEndpointSound (EPort c1 s1) (EPort c2 s2) eq =
    case decBool (eqCellId c1 c2) of
        DBTrue eqC -> case eqCellIdSound c1 c2 eqC of
            Refl -> case eqC of
                Refl -> case eqSlotSound s1 s2 eq of
                    Refl -> Refl
        DBFalse eqC -> case eqC of
            Refl -> case eq of {}
eqEndpointSound (EFree _) (EPort _ _) eq = case eq of {}
eqEndpointSound (EPort _ _) (EFree _) eq = case eq of {}

-- | Symmetry of 'eqEndpoint'.
eqEndpointSym :: foreach (a :: Endpoint) (b :: Endpoint) -> eqEndpoint a b :~: eqEndpoint b a
eqEndpointSym a b = case decBool (eqEndpoint a b) of
    DBTrue eqAB -> case eqEndpointSound a b eqAB of
        Refl -> trans eqAB (sym (eqEndpointRefl a))
    DBFalse eqAB -> case decBool (eqEndpoint b a) of
        DBTrue eqBA -> case eqEndpointSound b a eqBA of
            Refl -> case trans (sym eqAB) (eqEndpointRefl a) of {}
        DBFalse eqBA -> trans eqAB (sym eqBA)

-- | Distinct 'Endpoint's evaluate 'eqEndpoint' to 'False'.
neqEndpointToFalse :: foreach (a :: Endpoint) (b :: Endpoint) -> (a :~: b -> Void) -> eqEndpoint a b :~: False
neqEndpointToFalse a b neq = case decBool (eqEndpoint a b) of
    DBTrue eq -> absurdV (neq (eqEndpointSound a b eq))
    DBFalse eq -> eq

-- | Helper: @orBool x True == True@.
orBoolTrueR :: foreach (x :: Bool) -> orBool x True :~: True
orBoolTrueR True = Refl
orBoolTrueR False = Refl

-- | Reflexivity of 'isAncestorEq'.
isAncestorEqRefl :: foreach (c :: CellId) -> isAncestorEq c c :~: True
isAncestorEqRefl (RootCell n) = eqNatRefl n
isAncestorEqRefl (SplitL c) = case eqCellIdRefl c of
    Refl -> Refl
isAncestorEqRefl (SplitR c) = case eqCellIdRefl c of
    Refl -> Refl

-- | Ancestor-or-equal extends under 'SplitL'.
isAncestorEqSplitL :: foreach (a :: CellId) (b :: CellId) -> isAncestorEq a b :~: True -> isAncestorEq a (SplitL b) :~: True
isAncestorEqSplitL a b eq = case eq of
    Refl -> orBoolTrueR (eqCellId a (SplitL b))

-- | Ancestor-or-equal extends under 'SplitR'.
isAncestorEqSplitR :: foreach (a :: CellId) (b :: CellId) -> isAncestorEq a b :~: True -> isAncestorEq a (SplitR b) :~: True
isAncestorEqSplitR a b eq = case eq of
    Refl -> orBoolTrueR (eqCellId a (SplitR b))

-- | @c@ is a strict ancestor of @SplitL c@.
isStrictAncestorSplitL :: foreach (c :: CellId) -> isStrictAncestor c (SplitL c) :~: True
isStrictAncestorSplitL = isAncestorEqRefl

-- | @c@ is a strict ancestor of @SplitR c@.
isStrictAncestorSplitR :: foreach (c :: CellId) -> isStrictAncestor c (SplitR c) :~: True
isStrictAncestorSplitR = isAncestorEqRefl

-- | Strict ancestry implies ancestor-or-equal.
isStrictAncestorToEq :: foreach (a :: CellId) (b :: CellId) -> isStrictAncestor a b :~: True -> isAncestorEq a b :~: True
isStrictAncestorToEq _ (RootCell _) eq = case eq of {}
isStrictAncestorToEq a (SplitL b) eq = isAncestorEqSplitL a b eq
isStrictAncestorToEq a (SplitR b) eq = isAncestorEqSplitR a b eq

-- | Transitivity of 'isAncestorEq'.
isAncestorEqTrans ::
    foreach (a :: CellId) (b :: CellId) (c :: CellId) ->
    isAncestorEq a b :~: True ->
    isAncestorEq b c :~: True ->
    isAncestorEq a c :~: True
isAncestorEqTrans _ b (RootCell n) eqAB eqBC =
    case eqCellIdSound b (RootCell n) eqBC of
        Refl -> eqAB
isAncestorEqTrans a b (SplitL c) eqAB eqBC =
    case decBool (eqCellId b (SplitL c)) of
        DBTrue eqEq -> case eqCellIdSound b (SplitL c) eqEq of
            Refl -> eqAB
        DBFalse eqNeq -> case eqNeq of
            Refl -> isAncestorEqSplitL a c (isAncestorEqTrans a b c eqAB eqBC)
isAncestorEqTrans a b (SplitR c) eqAB eqBC =
    case decBool (eqCellId b (SplitR c)) of
        DBTrue eqEq -> case eqCellIdSound b (SplitR c) eqEq of
            Refl -> eqAB
        DBFalse eqNeq -> case eqNeq of
            Refl -> isAncestorEqSplitR a c (isAncestorEqTrans a b c eqAB eqBC)

-- | Mixed transitivity: ancestor-or-equal followed by strict ancestor is strict ancestor.
isStrictAncestorTrans ::
    foreach (a :: CellId) (b :: CellId) (c :: CellId) ->
    isAncestorEq a b :~: True ->
    isStrictAncestor b c :~: True ->
    isStrictAncestor a c :~: True
isStrictAncestorTrans _ _ (RootCell _) _ eqBC = case eqBC of {}
isStrictAncestorTrans a b (SplitL c) eqAB eqBC = isAncestorEqTrans a b c eqAB eqBC
isStrictAncestorTrans a b (SplitR c) eqAB eqBC = isAncestorEqTrans a b c eqAB eqBC

-- | Ancestor-or-equal preserves depth ordering.
ancestorDepthLE ::
    foreach (a :: CellId) (b :: CellId) ->
    isAncestorEq a b :~: True ->
    LE (cellDepth a) (cellDepth b)
ancestorDepthLE a (RootCell n) eq = case eqCellIdSound a (RootCell n) eq of
    Refl -> leRefl Zero
ancestorDepthLE a (SplitL b) eq = case decBool (eqCellId a (SplitL b)) of
    DBTrue eqEq -> case eqCellIdSound a (SplitL b) eqEq of
        Refl -> leRefl (Succ (cellDepth b))
    DBFalse eqNeq -> case eqNeq of
        Refl -> leSuccR (ancestorDepthLE a b eq)
ancestorDepthLE a (SplitR b) eq = case decBool (eqCellId a (SplitR b)) of
    DBTrue eqEq -> case eqCellIdSound a (SplitR b) eqEq of
        Refl -> leRefl (Succ (cellDepth b))
    DBFalse eqNeq -> case eqNeq of
        Refl -> leSuccR (ancestorDepthLE a b eq)

-- | No natural number satisfies @Succ n <= n@.
notLESuccSelf :: foreach (n :: Nat) -> LE (Succ n) n -> Void
notLESuccSelf Zero le = case le of {}
notLESuccSelf (Succ n) le = notLESuccSelf n (invLESucc le)

-- | No cell is a strict ancestor of itself.
notStrictAncestorSelf :: foreach (c :: CellId) -> isStrictAncestor c c :~: True -> Void
notStrictAncestorSelf (RootCell _) eq = case eq of {}
notStrictAncestorSelf (SplitL c) eq = notLESuccSelf (cellDepth c) (ancestorDepthLE (SplitL c) c eq)
notStrictAncestorSelf (SplitR c) eq = notLESuccSelf (cellDepth c) (ancestorDepthLE (SplitR c) c eq)

-- | Injectivity of 'Succ' on propositional equality without cyclic rewriting.
predNatEq :: forall {a :: Nat} {b :: Nat}. Succ a :~: Succ b -> a :~: b
predNatEq Refl = Refl

-- | No natural number equals its own successor.
notSuccEqSelf :: foreach (n :: Nat) -> Succ n :~: n -> Void
notSuccEqSelf Zero eq = case eq of {}
notSuccEqSelf (Succ n) eq = notSuccEqSelf n (predNatEq eq)

-- | Congruence of 'cellDepth'.
congCellDepth :: forall {a :: CellId} {b :: CellId}. a :~: b -> cellDepth a :~: cellDepth b
congCellDepth Refl = Refl

-- | @SplitL c@ never equals @c@.
notSplitLEqSelf :: foreach (c :: CellId) -> SplitL c :~: c -> Void
notSplitLEqSelf c eq = notSuccEqSelf (cellDepth c) (congCellDepth eq)

-- | @SplitR c@ never equals @c@.
notSplitREqSelf :: foreach (c :: CellId) -> SplitR c :~: c -> Void
notSplitREqSelf c eq = notSuccEqSelf (cellDepth c) (congCellDepth eq)

-- | Two distinct cells with no mutual strict ancestry cannot have matching split children.
neqSplitLOther ::
    foreach (a :: CellId) (b :: CellId) ->
    (isStrictAncestor a b :~: True -> Void) ->
    SplitL a :~: b ->
    Void
neqSplitLOther a _ noAB eq = noAB (case eq of Refl -> isStrictAncestorSplitL a)

-- | Symmetric helper for 'SplitR'.
neqSplitROther ::
    foreach (a :: CellId) (b :: CellId) ->
    (isStrictAncestor a b :~: True -> Void) ->
    SplitR a :~: b ->
    Void
neqSplitROther a _ noAB eq = noAB (case eq of Refl -> isStrictAncestorSplitR a)

-- | Distinct cells yield distinct endpoints on any slots.
neqCellEndpoint ::
    forall {c1 :: CellId} {c2 :: CellId} {s1 :: Slot} {s2 :: Slot}.
    (c1 :~: c2 -> Void) ->
    EPort c1 s1 :~: EPort c2 s2 ->
    Void
neqCellEndpoint neq Refl = neq Refl

-- | Distinct slots on the same cell yield distinct endpoints.
neqSlotEndpoint ::
    forall {c :: CellId} {s1 :: Slot} {s2 :: Slot}.
    (s1 :~: s2 -> Void) ->
    EPort c s1 :~: EPort c s2 ->
    Void
neqSlotEndpoint neq Refl = neq Refl

-- | Disjointness between a 'SplitL' sub-trie and a 'SplitR' sub-trie of the same prefix.
notAncSplitLSplitR ::
    foreach (p :: CellId) (c :: CellId) ->
    isAncestorEq (SplitL p) c :~: True ->
    isAncestorEq (SplitR p) c :~: True ->
    Void
notAncSplitLSplitR p (RootCell n) eqL _ = case eqCellIdSound (SplitL p) (RootCell n) eqL of {}
notAncSplitLSplitR p (SplitL c) eqL eqR = case decBool (eqCellId (SplitL p) (SplitL c)) of
    DBTrue eq1 -> case eqCellIdSound (SplitL p) (SplitL c) eq1 of
        Refl -> case decBool (eqCellId (SplitR p) (SplitL p)) of
            DBTrue eq2 -> case eqCellIdSound (SplitR p) (SplitL p) eq2 of {}
            DBFalse eq2 -> case eq2 of
                Refl -> notLESuccSelf (cellDepth p) (ancestorDepthLE (SplitR p) p eqR)
    DBFalse eq1 -> case eq1 of
        Refl -> case decBool (eqCellId (SplitR p) (SplitL c)) of
            DBTrue eq2 -> case eqCellIdSound (SplitR p) (SplitL c) eq2 of {}
            DBFalse eq2 -> case eq2 of
                Refl -> notAncSplitLSplitR p c eqL eqR
notAncSplitLSplitR p (SplitR c) eqL eqR = case decBool (eqCellId (SplitR p) (SplitR c)) of
    DBTrue eq1 -> case eqCellIdSound (SplitR p) (SplitR c) eq1 of
        Refl -> case decBool (eqCellId (SplitL p) (SplitR p)) of
            DBTrue eq2 -> case eqCellIdSound (SplitL p) (SplitR p) eq2 of {}
            DBFalse eq2 -> case eq2 of
                Refl -> notLESuccSelf (cellDepth p) (ancestorDepthLE (SplitL p) p eqL)
    DBFalse eq1 -> case eq1 of
        Refl -> case decBool (eqCellId (SplitL p) (SplitR c)) of
            DBTrue eq2 -> case eqCellIdSound (SplitL p) (SplitR c) eq2 of {}
            DBFalse eq2 -> case eq2 of
                Refl -> notAncSplitLSplitR p c eqL eqR

-- ---------------------------------------------------------------------------
-- First-order store lemmas and extensional net equivalence
-- ---------------------------------------------------------------------------

-- | Looking up a cell just written by 'setCell' returns the written value.
lookupSetCellSame ::
    foreach (c :: CellId) (v :: Maybe CellKind) (cs :: CellStore) ->
    lookupCell (setCell c v cs) c :~: v
lookupSetCellSame c _ _ = case eqCellIdRefl c of
    Refl -> Refl

-- | Looking up a different cell skips the 'setCell' entry.
lookupSetCellDiff ::
    foreach (c :: CellId) (v :: Maybe CellKind) (cs :: CellStore) (x :: CellId) ->
    (x :~: c -> Void) ->
    lookupCell (setCell c v cs) x :~: lookupCell cs x
lookupSetCellDiff c _ _ x neq = case neqCellIdToFalse x c neq of
    Refl -> Refl

-- | Looking up an endpoint just written by 'setWire' returns the written partner.
lookupSetWireSame ::
    foreach (e :: Endpoint) (v :: Maybe Endpoint) (ws :: WireStore) ->
    lookupWire (setWire e v ws) e :~: v
lookupSetWireSame e _ _ = case eqEndpointRefl e of
    Refl -> Refl

-- | Looking up a different endpoint skips the 'setWire' entry.
lookupSetWireDiff ::
    foreach (e :: Endpoint) (v :: Maybe Endpoint) (ws :: WireStore) (x :: Endpoint) ->
    (x :~: e -> Void) ->
    lookupWire (setWire e v ws) x :~: lookupWire ws x
lookupSetWireDiff e _ _ x neq = case neqEndpointToFalse x e neq of
    Refl -> Refl

-- | 'applyCellEntries' distributes over 'appendCellEntries'.
applyCellEntriesAppend ::
    foreach (xs :: List CellEntry) (ys :: List CellEntry) (cs :: CellStore) ->
    applyCellEntries (appendCellEntries xs ys) cs :~: applyCellEntries ys (applyCellEntries xs cs)
applyCellEntriesAppend [] _ _ = Refl
applyCellEntriesAppend (MkCellEntry c v : xs) ys cs = applyCellEntriesAppend xs ys (setCell c v cs)

-- | 'applyWireOps' distributes over 'appendWireOps'.
applyWireOpsAppend ::
    foreach (xs :: List WireOp) (ys :: List WireOp) (ws :: WireStore) ->
    applyWireOps (appendWireOps xs ys) ws :~: applyWireOps ys (applyWireOps xs ws)
applyWireOpsAppend [] _ _ = Refl
applyWireOpsAppend (op : xs) ys ws = applyWireOpsAppend xs ys (applyWireOp op ws)

-- | Pointwise equivalence of 'CellStore's.
type CellEqv :: CellStore -> CellStore -> Type
data CellEqv cs1 cs2 where
    MkCellEqv ::
        forall {cs1 :: CellStore} {cs2 :: CellStore}.
        (foreach (c :: CellId) -> lookupCell cs1 c :~: lookupCell cs2 c) ->
        CellEqv cs1 cs2

-- | Reflexivity of 'CellEqv'.
cellEqvRefl :: forall {cs :: CellStore}. CellEqv cs cs
cellEqvRefl = MkCellEqv (\_ -> Refl)

-- | Symmetry of 'CellEqv'.
cellEqvSym :: forall {cs1 :: CellStore} {cs2 :: CellStore}. CellEqv cs1 cs2 -> CellEqv cs2 cs1
cellEqvSym (MkCellEqv f) = MkCellEqv (\c -> sym (f c))

-- | Transitivity of 'CellEqv'.
cellEqvTrans :: forall {cs1 :: CellStore} {cs2 :: CellStore} {cs3 :: CellStore}. CellEqv cs1 cs2 -> CellEqv cs2 cs3 -> CellEqv cs1 cs3
cellEqvTrans (MkCellEqv f) (MkCellEqv g) = MkCellEqv (\c -> trans (f c) (g c))

-- | 'setCell' preserves 'CellEqv'.
setCellCong ::
    foreach (c :: CellId) (v :: Maybe CellKind) ->
    forall {cs1 :: CellStore} {cs2 :: CellStore}.
    CellEqv cs1 cs2 ->
    CellEqv (setCell c v cs1) (setCell c v cs2)
setCellCong c _ (MkCellEqv f) =
    MkCellEqv
        ( \x -> case decBool (eqCellId x c) of
            DBTrue eq -> case eq of Refl -> Refl
            DBFalse eq -> case eq of Refl -> f x
        )

-- | 'applyCellEntries' preserves 'CellEqv'.
applyCellEntriesCong ::
    foreach (ces :: List CellEntry) ->
    forall {cs1 :: CellStore} {cs2 :: CellStore}.
    CellEqv cs1 cs2 ->
    CellEqv (applyCellEntries ces cs1) (applyCellEntries ces cs2)
applyCellEntriesCong [] eqv = eqv
applyCellEntriesCong (MkCellEntry c v : rest) eqv =
    applyCellEntriesCong rest (setCellCong c v eqv)

-- | Two 'setCell' updates on distinct cell identifiers commute up to 'CellEqv'.
setCellCommute ::
    foreach (c1 :: CellId) (v1 :: Maybe CellKind) (c2 :: CellId) (v2 :: Maybe CellKind) (cs :: CellStore) ->
    (c1 :~: c2 -> Void) ->
    CellEqv (setCell c2 v2 (setCell c1 v1 cs)) (setCell c1 v1 (setCell c2 v2 cs))
setCellCommute c1 v1 c2 v2 cs neq = MkCellEqv go
  where
    go :: foreach (x :: CellId) -> lookupCell (setCell c2 v2 (setCell c1 v1 cs)) x :~: lookupCell (setCell c1 v1 (setCell c2 v2 cs)) x
    go x = case decBool (eqCellId x c1) of
        DBTrue eq1 -> case eqCellIdSound x c1 eq1 of
            Refl ->
                trans
                    (lookupSetCellDiff c2 v2 (setCell c1 v1 cs) c1 neq)
                    (trans (lookupSetCellSame c1 v1 cs) (sym (lookupSetCellSame c1 v1 (setCell c2 v2 cs))))
        DBFalse eq1 ->
            let neq1 :: x :~: c1 -> Void
                neq1 Refl = case trans (sym eq1) (eqCellIdRefl x) of {}
             in case decBool (eqCellId x c2) of
                    DBTrue eq2 -> case eqCellIdSound x c2 eq2 of
                        Refl ->
                            trans
                                (lookupSetCellSame c2 v2 (setCell c1 v1 cs))
                                (sym (trans (lookupSetCellDiff c1 v1 (setCell c2 v2 cs) c2 neq1) (lookupSetCellSame c2 v2 cs)))
                    DBFalse eq2 ->
                        let neq2 :: x :~: c2 -> Void
                            neq2 Refl = case trans (sym eq2) (eqCellIdRefl x) of {}
                         in trans
                                (lookupSetCellDiff c2 v2 (setCell c1 v1 cs) x neq2)
                                ( trans
                                    (lookupSetCellDiff c1 v1 cs x neq1)
                                    (sym (trans (lookupSetCellDiff c1 v1 (setCell c2 v2 cs) x neq1) (lookupSetCellDiff c2 v2 cs x neq2)))
                                )

-- | Witness that cell @c@ does not appear in cell-entry list @ces@.
type CellDisjointFrom :: CellId -> List CellEntry -> Type
data CellDisjointFrom c ces where
    CDFNil :: forall {c :: CellId}. CellDisjointFrom c []
    CDFCons ::
        forall {c :: CellId} {k :: CellId} {v :: Maybe CellKind} {rest :: List CellEntry}.
        (c :~: k -> Void) ->
        CellDisjointFrom c rest ->
        CellDisjointFrom c (MkCellEntry k v : rest)

-- | Looking up @c@ is unchanged by applying entries disjoint from @c@.
lookupApplyCellEntriesDisjoint ::
    foreach (ces :: List CellEntry) (c :: CellId) (cs :: CellStore) ->
    CellDisjointFrom c ces ->
    lookupCell (applyCellEntries ces cs) c :~: lookupCell cs c
lookupApplyCellEntriesDisjoint [] _ _ CDFNil = Refl
lookupApplyCellEntriesDisjoint (MkCellEntry k v : rest) c cs (CDFCons neq dRest) =
    trans
        (lookupApplyCellEntriesDisjoint rest c (setCell k v cs) dRest)
        (lookupSetCellDiff k v cs c neq)

-- | Witness that two cell-entry lists write to disjoint sets of cells.
type DisjointCellEntries :: List CellEntry -> List CellEntry -> Type
data DisjointCellEntries ces1 ces2 where
    DCENil :: forall {ces2 :: List CellEntry}. DisjointCellEntries [] ces2
    DCECons ::
        forall {c :: CellId} {v :: Maybe CellKind} {rest :: List CellEntry} {ces2 :: List CellEntry}.
        CellDisjointFrom c ces2 ->
        DisjointCellEntries rest ces2 ->
        DisjointCellEntries (MkCellEntry c v : rest) ces2

-- | Commute one 'setCell' past a disjoint 'List CellEntry'.
setCellCommuteList ::
    foreach (c :: CellId) (v :: Maybe CellKind) (ces :: List CellEntry) (cs :: CellStore) ->
    CellDisjointFrom c ces ->
    CellEqv (applyCellEntries ces (setCell c v cs)) (setCell c v (applyCellEntries ces cs))
setCellCommuteList _ _ [] _ CDFNil = cellEqvRefl
setCellCommuteList c v (MkCellEntry k w : rest) cs (CDFCons neq dRest) =
    cellEqvTrans
        (applyCellEntriesCong rest (setCellCommute c v k w cs neq))
        (setCellCommuteList c v rest (setCell k w cs) dRest)

-- | Two disjoint cell-entry lists commute up to 'CellEqv'.
applyCellEntriesCommute ::
    foreach (ces1 :: List CellEntry) (ces2 :: List CellEntry) (cs :: CellStore) ->
    DisjointCellEntries ces1 ces2 ->
    CellEqv (applyCellEntries ces2 (applyCellEntries ces1 cs)) (applyCellEntries ces1 (applyCellEntries ces2 cs))
applyCellEntriesCommute [] _ _ DCENil = cellEqvRefl
applyCellEntriesCommute (MkCellEntry c v : rest) ces2 cs (DCECons dC dRest) =
    cellEqvTrans
        (applyCellEntriesCommute rest ces2 (setCell c v cs) dRest)
        (applyCellEntriesCong rest (setCellCommuteList c v ces2 cs dC))

-- | Pointwise equivalence of 'WireStore's.
type WireEqv :: WireStore -> WireStore -> Type
data WireEqv ws1 ws2 where
    MkWireEqv ::
        forall {ws1 :: WireStore} {ws2 :: WireStore}.
        (foreach (e :: Endpoint) -> lookupWire ws1 e :~: lookupWire ws2 e) ->
        WireEqv ws1 ws2

-- | Reflexivity of 'WireEqv'.
wireEqvRefl :: forall {ws :: WireStore}. WireEqv ws ws
wireEqvRefl = MkWireEqv (\_ -> Refl)

-- | Symmetry of 'WireEqv'.
wireEqvSym :: forall {ws1 :: WireStore} {ws2 :: WireStore}. WireEqv ws1 ws2 -> WireEqv ws2 ws1
wireEqvSym (MkWireEqv f) = MkWireEqv (\e -> sym (f e))

-- | Transitivity of 'WireEqv'.
wireEqvTrans :: forall {ws1 :: WireStore} {ws2 :: WireStore} {ws3 :: WireStore}. WireEqv ws1 ws2 -> WireEqv ws2 ws3 -> WireEqv ws1 ws3
wireEqvTrans (MkWireEqv f) (MkWireEqv g) = MkWireEqv (\e -> trans (f e) (g e))

-- | 'setWire' preserves 'WireEqv'.
setWireCong ::
    foreach (e :: Endpoint) (v :: Maybe Endpoint) ->
    forall {ws1 :: WireStore} {ws2 :: WireStore}.
    WireEqv ws1 ws2 ->
    WireEqv (setWire e v ws1) (setWire e v ws2)
setWireCong e _ (MkWireEqv f) =
    MkWireEqv
        ( \x -> case decBool (eqEndpoint x e) of
            DBTrue eq -> case eq of Refl -> Refl
            DBFalse eq -> case eq of Refl -> f x
        )

-- | 'applyWireOp' preserves 'WireEqv'.
applyWireOpCong ::
    foreach (op :: WireOp) (ws1 :: WireStore) (ws2 :: WireStore) ->
    WireEqv ws1 ws2 ->
    WireEqv (applyWireOp op ws1) (applyWireOp op ws2)
applyWireOpCong (WODisconnect a b) _ _ eqv = setWireCong a Nothing (setWireCong b Nothing eqv)
applyWireOpCong (WOConnectFresh a b) _ _ eqv = setWireCong a (Just b) (setWireCong b (Just a) eqv)
applyWireOpCong (WORedirect old new) ws1 ws2 eqv@(MkWireEqv f) =
    case f old of
        Refl -> go (lookupWire ws1 old) Refl
  where
    go ::
        foreach (m :: Maybe Endpoint) ->
        lookupWire ws1 old :~: m ->
        WireEqv (redirectStep old new m ws1) (redirectStep old new m ws2)
    go Nothing Refl = eqv
    go (Just p) Refl = setWireCong new (Just p) (setWireCong p (Just new) (setWireCong old Nothing eqv))
applyWireOpCong (WOSplice a b) ws1 ws2 eqv@(MkWireEqv f) =
    case f a of
        Refl -> case f b of
            Refl -> go (lookupWire ws1 a) (lookupWire ws1 b) Refl Refl
  where
    go ::
        foreach (ma :: Maybe Endpoint) (mb :: Maybe Endpoint) ->
        lookupWire ws1 a :~: ma ->
        lookupWire ws1 b :~: mb ->
        WireEqv (spliceStep a b ma mb ws1) (spliceStep a b ma mb ws2)
    go Nothing Nothing Refl Refl = eqv
    go (Just x) Nothing Refl Refl = setWireCong x Nothing (setWireCong a Nothing eqv)
    go Nothing (Just y) Refl Refl = setWireCong y Nothing (setWireCong b Nothing eqv)
    go (Just x) (Just y) Refl Refl = case decBool (eqEndpoint x b) of
        DBTrue eq -> case eq of
            Refl -> setWireCong a Nothing (setWireCong b Nothing eqv)
        DBFalse eq -> case eq of
            Refl -> setWireCong x (Just y) (setWireCong y (Just x) (setWireCong a Nothing (setWireCong b Nothing eqv)))

-- | 'applyWireOps' preserves 'WireEqv'.
applyWireOpsCong ::
    foreach (ops :: List WireOp) (ws1 :: WireStore) (ws2 :: WireStore) ->
    WireEqv ws1 ws2 ->
    WireEqv (applyWireOps ops ws1) (applyWireOps ops ws2)
applyWireOpsCong [] _ _ eqv = eqv
applyWireOpsCong (op : rest) ws1 ws2 eqv =
    applyWireOpsCong rest (applyWireOp op ws1) (applyWireOp op ws2) (applyWireOpCong op ws1 ws2 eqv)

-- | Extensional equivalence of 'INet's: identical cells and identical wires at every address.
type NetEqv :: INet -> INet -> Type
data NetEqv n1 n2 where
    MkNetEqv ::
        forall {n1 :: INet} {n2 :: INet}.
        CellEqv (netCells n1) (netCells n2) ->
        WireEqv (netWires n1) (netWires n2) ->
        NetEqv n1 n2

-- | Reflexivity of 'NetEqv'.
netEqvRefl :: forall {n :: INet}. NetEqv n n
netEqvRefl = MkNetEqv cellEqvRefl wireEqvRefl

-- | Symmetry of 'NetEqv'.
netEqvSym :: forall {n1 :: INet} {n2 :: INet}. NetEqv n1 n2 -> NetEqv n2 n1
netEqvSym (MkNetEqv ce we) = MkNetEqv (cellEqvSym ce) (wireEqvSym we)

-- | Transitivity of 'NetEqv'.
netEqvTrans :: forall {n1 :: INet} {n2 :: INet} {n3 :: INet}. NetEqv n1 n2 -> NetEqv n2 n3 -> NetEqv n1 n3
netEqvTrans (MkNetEqv ce1 we1) (MkNetEqv ce2 we2) = MkNetEqv (cellEqvTrans ce1 ce2) (wireEqvTrans we1 we2)

-- | 'stepPair' is a congruence with respect to 'NetEqv'.
stepPairCong ::
    foreach (p :: ActivePair) (n1 :: INet) (n2 :: INet) ->
    NetEqv n1 n2 ->
    NetEqv (stepPair p n1) (stepPair p n2)
stepPairCong (MkActivePair u v) (MkINet cs1 ws1) (MkINet cs2 ws2) (MkNetEqv ce@(MkCellEqv fc) we) =
    case fc u of
        Refl -> case fc v of
            Refl ->
                go (planRedexMaybe u (lookupCell cs1 u) v (lookupCell cs1 v)) Refl
  where
    go ::
        foreach (pl :: RedexPlan) ->
        planRedexMaybe u (lookupCell cs1 u) v (lookupCell cs1 v) :~: pl ->
        NetEqv (applyRedexPlan pl (MkINet cs1 ws1)) (applyRedexPlan pl (MkINet cs2 ws2))
    go (MkRedexPlan ces ops) Refl =
        MkNetEqv (applyCellEntriesCong ces ce) (applyWireOpsCong ops ws1 ws2 we)

-- ---------------------------------------------------------------------------
-- Symmetric wiring invariants and closed-form atomic WireOp specifications
-- ---------------------------------------------------------------------------

-- | Symmetric irreflexive partial-involution invariant on a 'WireStore'.
type ValidWiring :: WireStore -> Type
data ValidWiring ws where
    MkValidWiring ::
        forall {ws :: WireStore}.
        { vwSym :: foreach (x :: Endpoint) (y :: Endpoint) -> lookupWire ws x :~: Just y -> lookupWire ws y :~: Just x
        , vwIrrefl :: foreach (x :: Endpoint) -> lookupWire ws x :~: Just x -> Void
        } ->
        ValidWiring ws

-- | Symmetry makes any 'ValidWiring' injective.
vwInj ::
    forall {ws :: WireStore}.
    ValidWiring ws ->
    foreach (x :: Endpoint) (y :: Endpoint) (z :: Endpoint) ->
    lookupWire ws x :~: Just z ->
    lookupWire ws y :~: Just z ->
    x :~: y
vwInj vw x y z eqX eqY =
    case trans (sym (vwSym vw x z eqX)) (vwSym vw y z eqY) of
        Refl -> Refl

-- | If @lookupWire ws a == Nothing@, no endpoint maps to @Just a@.
vwNoPartnerForNothing ::
    forall {ws :: WireStore}.
    ValidWiring ws ->
    foreach (a :: Endpoint) (x :: Endpoint) ->
    lookupWire ws a :~: Nothing ->
    lookupWire ws x :~: Just a ->
    Void
vwNoPartnerForNothing vw a x eqN eqX =
    case trans (sym eqN) (vwSym vw x a eqX) of {}

-- | Readiness precondition guaranteeing an atomic 'WireOp' preserves 'ValidWiring'.
type OpReady :: WireOp -> WireStore -> Type
data OpReady op ws where
    ORDisconnect ::
        forall {a :: Endpoint} {b :: Endpoint} {ws :: WireStore}.
        (a :~: b -> Void) ->
        lookupWire ws a :~: Just b ->
        OpReady (WODisconnect a b) ws
    ORConnectFresh ::
        forall {a :: Endpoint} {b :: Endpoint} {ws :: WireStore}.
        (a :~: b -> Void) ->
        lookupWire ws a :~: Nothing ->
        lookupWire ws b :~: Nothing ->
        OpReady (WOConnectFresh a b) ws
    ORRedirect ::
        forall {old :: Endpoint} {new :: Endpoint} {ws :: WireStore}.
        (old :~: new -> Void) ->
        lookupWire ws new :~: Nothing ->
        OpReady (WORedirect old new) ws
    ORSplice ::
        forall {a :: Endpoint} {b :: Endpoint} {ws :: WireStore}.
        (a :~: b -> Void) ->
        OpReady (WOSplice a b) ws

-- | Closed-form lookup specification for 'WODisconnect'.
lookupDisconnectA ::
    foreach (a :: Endpoint) (b :: Endpoint) (ws :: WireStore) ->
    lookupWire (applyWireOp (WODisconnect a b) ws) a :~: Nothing
lookupDisconnectA a b ws = lookupSetWireSame a Nothing (setWire b Nothing ws)

-- | Closed-form lookup at @b@ for 'WODisconnect'.
lookupDisconnectB ::
    foreach (a :: Endpoint) (b :: Endpoint) (ws :: WireStore) ->
    (a :~: b -> Void) ->
    lookupWire (applyWireOp (WODisconnect a b) ws) b :~: Nothing
lookupDisconnectB a b ws neq =
    trans (lookupSetWireDiff a Nothing (setWire b Nothing ws) b (\e -> neq (sym e))) (lookupSetWireSame b Nothing ws)

-- | Closed-form lookup outside @{a, b}@ for 'WODisconnect'.
lookupDisconnectOther ::
    foreach (a :: Endpoint) (b :: Endpoint) (ws :: WireStore) (e :: Endpoint) ->
    (e :~: a -> Void) ->
    (e :~: b -> Void) ->
    lookupWire (applyWireOp (WODisconnect a b) ws) e :~: lookupWire ws e
lookupDisconnectOther a b ws e nA nB =
    trans (lookupSetWireDiff a Nothing (setWire b Nothing ws) e nA) (lookupSetWireDiff b Nothing ws e nB)

-- | Closed-form lookup at @a@ for 'WOConnectFresh'.
lookupConnectFreshA ::
    foreach (a :: Endpoint) (b :: Endpoint) (ws :: WireStore) ->
    lookupWire (applyWireOp (WOConnectFresh a b) ws) a :~: Just b
lookupConnectFreshA a b ws = lookupSetWireSame a (Just b) (setWire b (Just a) ws)

-- | Closed-form lookup at @b@ for 'WOConnectFresh'.
lookupConnectFreshB ::
    foreach (a :: Endpoint) (b :: Endpoint) (ws :: WireStore) ->
    (a :~: b -> Void) ->
    lookupWire (applyWireOp (WOConnectFresh a b) ws) b :~: Just a
lookupConnectFreshB a b ws neq =
    trans (lookupSetWireDiff a (Just b) (setWire b (Just a) ws) b (\e -> neq (sym e))) (lookupSetWireSame b (Just a) ws)

-- | Closed-form lookup outside @{a, b}@ for 'WOConnectFresh'.
lookupConnectFreshOther ::
    foreach (a :: Endpoint) (b :: Endpoint) (ws :: WireStore) (e :: Endpoint) ->
    (e :~: a -> Void) ->
    (e :~: b -> Void) ->
    lookupWire (applyWireOp (WOConnectFresh a b) ws) e :~: lookupWire ws e
lookupConnectFreshOther a b ws e nA nB =
    trans (lookupSetWireDiff a (Just b) (setWire b (Just a) ws) e nA) (lookupSetWireDiff b (Just a) ws e nB)

-- | Closed-form lookup at @old@ after 'WORedirect'.
lookupRedirectOld ::
    foreach (old :: Endpoint) (new :: Endpoint) (ws :: WireStore) ->
    ValidWiring ws ->
    OpReady (WORedirect old new) ws ->
    lookupWire (applyWireOp (WORedirect old new) ws) old :~: Nothing
lookupRedirectOld old new ws vw (ORRedirect neqON _) = go (lookupWire ws old) Refl
  where
    go :: foreach (m :: Maybe Endpoint) -> lookupWire ws old :~: m -> lookupWire (redirectStep old new m ws) old :~: Nothing
    go Nothing eqO = eqO
    go (Just p) eqO =
        let nOP :: old :~: p -> Void
            nOP Refl = vwIrrefl vw old eqO
         in trans
                (lookupSetWireDiff new (Just p) (setWire p (Just new) (setWire old Nothing ws)) old neqON)
                (trans (lookupSetWireDiff p (Just new) (setWire old Nothing ws) old nOP) (lookupSetWireSame old Nothing ws))

-- | Closed-form lookup at @new@ after 'WORedirect'.
lookupRedirectNew ::
    foreach (old :: Endpoint) (new :: Endpoint) (ws :: WireStore) ->
    OpReady (WORedirect old new) ws ->
    lookupWire (applyWireOp (WORedirect old new) ws) new :~: lookupWire ws old
lookupRedirectNew old new ws (ORRedirect _ eqNewN) = go (lookupWire ws old) Refl
  where
    go :: foreach (m :: Maybe Endpoint) -> lookupWire ws old :~: m -> lookupWire (redirectStep old new m ws) new :~: m
    go Nothing Refl = eqNewN
    go (Just p) Refl = lookupSetWireSame new (Just p) (setWire p (Just new) (setWire old Nothing ws))

-- | Closed-form lookup at @e /= old, new@ when @ws e == Just old@ after 'WORedirect'.
lookupRedirectHit ::
    foreach (old :: Endpoint) (new :: Endpoint) (ws :: WireStore) (e :: Endpoint) ->
    ValidWiring ws ->
    OpReady (WORedirect old new) ws ->
    lookupWire ws e :~: Just old ->
    lookupWire (applyWireOp (WORedirect old new) ws) e :~: Just new
lookupRedirectHit old new ws e vw (ORRedirect _ eqNewN) eqEO =
    case vwSym vw e old eqEO of
        eqOE ->
            let nEN :: e :~: new -> Void
                nEN Refl = vwNoPartnerForNothing vw new old eqNewN eqOE
             in case eqOE of
                    Refl ->
                        trans
                            (lookupSetWireDiff new (Just e) (setWire e (Just new) (setWire old Nothing ws)) e nEN)
                            (lookupSetWireSame e (Just new) (setWire old Nothing ws))

-- | Closed-form lookup at @e /= old, new@ when @ws e /= Just old@ after 'WORedirect'.
lookupRedirectMiss ::
    foreach (old :: Endpoint) (new :: Endpoint) (ws :: WireStore) (e :: Endpoint) ->
    ValidWiring ws ->
    (e :~: old -> Void) ->
    (e :~: new -> Void) ->
    (lookupWire ws e :~: Just old -> Void) ->
    lookupWire (applyWireOp (WORedirect old new) ws) e :~: lookupWire ws e
lookupRedirectMiss old new ws e vw nEO nEN nHit = go (lookupWire ws old) Refl
  where
    go :: foreach (m :: Maybe Endpoint) -> lookupWire ws old :~: m -> lookupWire (redirectStep old new m ws) e :~: lookupWire ws e
    go Nothing Refl = Refl
    go (Just p) eqO =
        let nEP :: e :~: p -> Void
            nEP Refl = nHit (vwSym vw old e eqO)
         in trans
                (lookupSetWireDiff new (Just p) (setWire p (Just new) (setWire old Nothing ws)) e nEN)
                (trans (lookupSetWireDiff p (Just new) (setWire old Nothing ws) e nEP) (lookupSetWireDiff old Nothing ws e nEO))

-- | Closed-form lookup at @a@ after 'WOSplice'.
lookupSpliceA ::
    foreach (a :: Endpoint) (b :: Endpoint) (ws :: WireStore) ->
    ValidWiring ws ->
    (a :~: b -> Void) ->
    lookupWire (applyWireOp (WOSplice a b) ws) a :~: Nothing
lookupSpliceA a b ws vw neqAB = go (lookupWire ws a) (lookupWire ws b) Refl Refl
  where
    go :: foreach (ma :: Maybe Endpoint) (mb :: Maybe Endpoint) -> lookupWire ws a :~: ma -> lookupWire ws b :~: mb -> lookupWire (spliceStep a b ma mb ws) a :~: Nothing
    go Nothing Nothing eqA _ = eqA
    go (Just x) Nothing eqA _ =
        let nAX :: a :~: x -> Void
            nAX Refl = vwIrrefl vw a eqA
         in trans (lookupSetWireDiff x Nothing (setWire a Nothing ws) a nAX) (lookupSetWireSame a Nothing ws)
    go Nothing (Just y) eqA eqB =
        let nAY :: a :~: y -> Void
            nAY Refl = vwNoPartnerForNothing vw a b eqA eqB
         in trans (lookupSetWireDiff y Nothing (setWire b Nothing ws) a nAY) (trans (lookupSetWireDiff b Nothing ws a neqAB) eqA)
    go (Just x) (Just y) eqA eqB = case decBool (eqEndpoint x b) of
        DBTrue eqXB -> case eqXB of
            Refl -> lookupSetWireSame a Nothing (setWire b Nothing ws)
        DBFalse eqXB -> case eqXB of
            Refl ->
                let nXB :: x :~: b -> Void
                    nXB Refl = case trans (sym eqXB) (eqEndpointRefl b) of {}
                    nAX :: a :~: x -> Void
                    nAX Refl = vwIrrefl vw a eqA
                    nAY :: a :~: y -> Void
                    nAY Refl = nXB (case trans (sym eqA) (vwSym vw b a eqB) of Refl -> Refl)
                 in trans
                        (lookupSetWireDiff x (Just y) (setWire y (Just x) (setWire a Nothing (setWire b Nothing ws))) a nAX)
                        (trans (lookupSetWireDiff y (Just x) (setWire a Nothing (setWire b Nothing ws)) a nAY) (lookupSetWireSame a Nothing (setWire b Nothing ws)))

-- | Closed-form lookup at @b@ after 'WOSplice'.
lookupSpliceB ::
    foreach (a :: Endpoint) (b :: Endpoint) (ws :: WireStore) ->
    ValidWiring ws ->
    (a :~: b -> Void) ->
    lookupWire (applyWireOp (WOSplice a b) ws) b :~: Nothing
lookupSpliceB a b ws vw neqAB = go (lookupWire ws a) (lookupWire ws b) Refl Refl
  where
    go :: foreach (ma :: Maybe Endpoint) (mb :: Maybe Endpoint) -> lookupWire ws a :~: ma -> lookupWire ws b :~: mb -> lookupWire (spliceStep a b ma mb ws) b :~: Nothing
    go Nothing Nothing _ eqB = eqB
    go (Just x) Nothing eqA eqB =
        let nBX :: b :~: x -> Void
            nBX Refl = vwNoPartnerForNothing vw b a eqB eqA
         in trans (lookupSetWireDiff x Nothing (setWire a Nothing ws) b nBX) (trans (lookupSetWireDiff a Nothing ws b (\e -> neqAB (sym e))) eqB)
    go Nothing (Just y) _ eqB =
        let nBY :: b :~: y -> Void
            nBY Refl = vwIrrefl vw b eqB
         in trans (lookupSetWireDiff y Nothing (setWire b Nothing ws) b nBY) (lookupSetWireSame b Nothing ws)
    go (Just x) (Just y) _ eqB = case decBool (eqEndpoint x b) of
        DBTrue eqXB -> case eqXB of
            Refl -> trans (lookupSetWireDiff a Nothing (setWire b Nothing ws) b (\e -> neqAB (sym e))) (lookupSetWireSame b Nothing ws)
        DBFalse eqXB -> case eqXB of
            Refl ->
                let nXB :: x :~: b -> Void
                    nXB Refl = case trans (sym eqXB) (eqEndpointRefl b) of {}
                    nBY :: b :~: y -> Void
                    nBY Refl = vwIrrefl vw b eqB
                 in trans
                        (lookupSetWireDiff x (Just y) (setWire y (Just x) (setWire a Nothing (setWire b Nothing ws))) b (\e -> nXB (sym e)))
                        (trans (lookupSetWireDiff y (Just x) (setWire a Nothing (setWire b Nothing ws)) b nBY) (trans (lookupSetWireDiff a Nothing (setWire b Nothing ws) b (\e -> neqAB (sym e))) (lookupSetWireSame b Nothing ws)))

-- | Closed-form lookup at @e /= a, b@ with @ws e == Just a@ after 'WOSplice': equals @ws b@!
lookupSpliceHitA ::
    foreach (a :: Endpoint) (b :: Endpoint) (ws :: WireStore) (e :: Endpoint) ->
    ValidWiring ws ->
    (a :~: b -> Void) ->
    (e :~: b -> Void) ->
    lookupWire ws e :~: Just a ->
    lookupWire (applyWireOp (WOSplice a b) ws) e :~: lookupWire ws b
lookupSpliceHitA a b ws e vw _ nEB eqEA =
    case vwSym vw e a eqEA of
        eqAE -> case eqAE of
            Refl -> go (lookupWire ws b) Refl
  where
    go :: foreach (mb :: Maybe Endpoint) -> lookupWire ws b :~: mb -> lookupWire (spliceStep a b (Just e) mb ws) e :~: mb
    go Nothing Refl = lookupSetWireSame e Nothing (setWire a Nothing ws)
    go (Just y) Refl = case neqEndpointToFalse e b nEB of
        Refl -> lookupSetWireSame e (Just y) (setWire y (Just e) (setWire a Nothing (setWire b Nothing ws)))

-- | Convert a non-equal ancestor witness into a strict ancestor witness.
ancestorEqNotEqToStrict ::
    foreach (c :: CellId) (q :: CellId) ->
    eqCellId c q :~: False ->
    isAncestorEq c q :~: True ->
    isStrictAncestor c q :~: True
ancestorEqNotEqToStrict _ (RootCell _) eqF anc = case trans (sym eqF) anc of {}
ancestorEqNotEqToStrict _ (SplitL _) eqF anc = case eqF of Refl -> anc
ancestorEqNotEqToStrict _ (SplitR _) eqF anc = case eqF of Refl -> anc

-- | Closed-form lookup at @e /= a, b@ with @ws e == Just b@ after 'WOSplice': equals @ws a@!
lookupSpliceHitB ::
    foreach (a :: Endpoint) (b :: Endpoint) (ws :: WireStore) (e :: Endpoint) ->
    ValidWiring ws ->
    (a :~: b -> Void) ->
    (e :~: a -> Void) ->
    lookupWire ws e :~: Just b ->
    lookupWire (applyWireOp (WOSplice a b) ws) e :~: lookupWire ws a
lookupSpliceHitB a b ws e vw neqAB nEA eqEB =
    case vwSym vw e b eqEB of
        Refl -> go (lookupWire ws a) Refl
  where
    go :: foreach (ma :: Maybe Endpoint) -> lookupWire ws a :~: ma -> lookupWire (spliceStep a b ma (Just e) ws) e :~: ma
    go Nothing Refl = lookupSetWireSame e Nothing (setWire b Nothing ws)
    go (Just x) eqA =
        let nXB :: x :~: b -> Void
            nXB Refl = nEA (vwInj vw e a b eqEB eqA)
            nEX :: e :~: x -> Void
            nEX Refl = neqAB (vwInj vw a b e eqA (vwSym vw e b eqEB))
         in case neqEndpointToFalse x b nXB of
                Refl ->
                    trans
                        (lookupSetWireDiff x (Just e) (setWire e (Just x) (setWire a Nothing (setWire b Nothing ws))) e nEX)
                        (lookupSetWireSame e (Just x) (setWire a Nothing (setWire b Nothing ws)))

-- | Closed-form lookup at @e /= a, b@ with @ws e /= Just a, Just b@ after 'WOSplice': unchanged!
lookupSpliceMiss ::
    foreach (a :: Endpoint) (b :: Endpoint) (ws :: WireStore) (e :: Endpoint) ->
    ValidWiring ws ->
    (e :~: a -> Void) ->
    (e :~: b -> Void) ->
    (lookupWire ws e :~: Just a -> Void) ->
    (lookupWire ws e :~: Just b -> Void) ->
    lookupWire (applyWireOp (WOSplice a b) ws) e :~: lookupWire ws e
lookupSpliceMiss a b ws e vw nEA nEB nHitA nHitB = go (lookupWire ws a) (lookupWire ws b) Refl Refl
  where
    go :: foreach (ma :: Maybe Endpoint) (mb :: Maybe Endpoint) -> lookupWire ws a :~: ma -> lookupWire ws b :~: mb -> lookupWire (spliceStep a b ma mb ws) e :~: lookupWire ws e
    go Nothing Nothing Refl Refl = Refl
    go (Just x) Nothing eqA Refl =
        let nEX :: e :~: x -> Void
            nEX Refl = nHitA (vwSym vw a e eqA)
         in trans (lookupSetWireDiff x Nothing (setWire a Nothing ws) e nEX) (lookupSetWireDiff a Nothing ws e nEA)
    go Nothing (Just y) Refl eqB =
        let nEY :: e :~: y -> Void
            nEY Refl = nHitB (vwSym vw b e eqB)
         in trans (lookupSetWireDiff y Nothing (setWire b Nothing ws) e nEY) (lookupSetWireDiff b Nothing ws e nEB)
    go (Just x) (Just y) eqA eqB =
        let nEX :: e :~: x -> Void
            nEX Refl = nHitA (vwSym vw a e eqA)
            nEY :: e :~: y -> Void
            nEY Refl = nHitB (vwSym vw b e eqB)
         in case decBool (eqEndpoint x b) of
                DBTrue eqXB -> case eqXB of
                    Refl -> trans (lookupSetWireDiff a Nothing (setWire b Nothing ws) e nEA) (lookupSetWireDiff b Nothing ws e nEB)
                DBFalse eqXB -> case eqXB of
                    Refl ->
                        trans
                            (lookupSetWireDiff x (Just y) (setWire y (Just x) (setWire a Nothing (setWire b Nothing ws))) e nEX)
                            (trans (lookupSetWireDiff y (Just x) (setWire a Nothing (setWire b Nothing ws)) e nEY) (trans (lookupSetWireDiff a Nothing (setWire b Nothing ws) e nEA) (lookupSetWireDiff b Nothing ws e nEB)))

-- | Every ready 'WireOp' preserves 'ValidWiring' (proved directly via the closed-form lookup specs!).
applyWireOpValid ::
    foreach (op :: WireOp) (ws :: WireStore) ->
    ValidWiring ws ->
    OpReady op ws ->
    ValidWiring (applyWireOp op ws)
applyWireOpValid (WODisconnect a b) ws vw (ORDisconnect neqAB eqAB) =
    MkValidWiring
        { vwSym = \x y eq ->
            case decBool (eqEndpoint x a) of
                DBTrue eqXA -> case eqEndpointSound x a eqXA of
                    Refl -> case trans (sym (lookupDisconnectA a b ws)) eq of {}
                DBFalse eqXA ->
                    let nXA :: x :~: a -> Void
                        nXA Refl = case trans (sym eqXA) (eqEndpointRefl x) of {}
                     in case decBool (eqEndpoint x b) of
                            DBTrue eqXB -> case eqEndpointSound x b eqXB of
                                Refl -> case trans (sym (lookupDisconnectB a b ws neqAB)) eq of {}
                            DBFalse eqXB ->
                                let nXB :: x :~: b -> Void
                                    nXB Refl = case trans (sym eqXB) (eqEndpointRefl x) of {}
                                    eqOrig = trans (sym (lookupDisconnectOther a b ws x nXA nXB)) eq
                                    nYA :: y :~: a -> Void
                                    nYA Refl = nXB (vwInj vw x b a eqOrig (vwSym vw a b eqAB))
                                    nYB :: y :~: b -> Void
                                    nYB Refl = nXA (vwInj vw x a b eqOrig eqAB)
                                 in trans (lookupDisconnectOther a b ws y nYA nYB) (vwSym vw x y eqOrig)
        , vwIrrefl = \x eq ->
            case decBool (eqEndpoint x a) of
                DBTrue eqXA -> case eqEndpointSound x a eqXA of
                    Refl -> case trans (sym (lookupDisconnectA a b ws)) eq of {}
                DBFalse eqXA ->
                    let nXA :: x :~: a -> Void
                        nXA Refl = case trans (sym eqXA) (eqEndpointRefl x) of {}
                     in case decBool (eqEndpoint x b) of
                            DBTrue eqXB -> case eqEndpointSound x b eqXB of
                                Refl -> case trans (sym (lookupDisconnectB a b ws neqAB)) eq of {}
                            DBFalse eqXB ->
                                let nXB :: x :~: b -> Void
                                    nXB Refl = case trans (sym eqXB) (eqEndpointRefl x) of {}
                                 in vwIrrefl vw x (trans (sym (lookupDisconnectOther a b ws x nXA nXB)) eq)
        }
applyWireOpValid (WOConnectFresh a b) ws vw (ORConnectFresh neqAB eqAN eqBN) =
    MkValidWiring
        { vwSym = \x y eq ->
            case decBool (eqEndpoint x a) of
                DBTrue eqXA -> case eqEndpointSound x a eqXA of
                    Refl -> case trans (sym (lookupConnectFreshA a b ws)) eq of
                        Refl -> lookupConnectFreshB a b ws neqAB
                DBFalse eqXA ->
                    let nXA :: x :~: a -> Void
                        nXA Refl = case trans (sym eqXA) (eqEndpointRefl x) of {}
                     in case decBool (eqEndpoint x b) of
                            DBTrue eqXB -> case eqEndpointSound x b eqXB of
                                Refl -> case trans (sym (lookupConnectFreshB a b ws neqAB)) eq of
                                    Refl -> lookupConnectFreshA a b ws
                            DBFalse eqXB ->
                                let nXB :: x :~: b -> Void
                                    nXB Refl = case trans (sym eqXB) (eqEndpointRefl x) of {}
                                    eqOrig = trans (sym (lookupConnectFreshOther a b ws x nXA nXB)) eq
                                    nYA :: y :~: a -> Void
                                    nYA Refl = vwNoPartnerForNothing vw a x eqAN eqOrig
                                    nYB :: y :~: b -> Void
                                    nYB Refl = vwNoPartnerForNothing vw b x eqBN eqOrig
                                 in trans (lookupConnectFreshOther a b ws y nYA nYB) (vwSym vw x y eqOrig)
        , vwIrrefl = \x eq ->
            case decBool (eqEndpoint x a) of
                DBTrue eqXA -> case eqEndpointSound x a eqXA of
                    Refl -> case trans (sym (lookupConnectFreshA a b ws)) eq of
                        Refl -> neqAB Refl
                DBFalse eqXA ->
                    let nXA :: x :~: a -> Void
                        nXA Refl = case trans (sym eqXA) (eqEndpointRefl x) of {}
                     in case decBool (eqEndpoint x b) of
                            DBTrue eqXB -> case eqEndpointSound x b eqXB of
                                Refl -> case trans (sym (lookupConnectFreshB a b ws neqAB)) eq of
                                    Refl -> neqAB Refl
                            DBFalse eqXB ->
                                let nXB :: x :~: b -> Void
                                    nXB Refl = case trans (sym eqXB) (eqEndpointRefl x) of {}
                                 in vwIrrefl vw x (trans (sym (lookupConnectFreshOther a b ws x nXA nXB)) eq)
        }
applyWireOpValid (WORedirect old new) ws vw r@(ORRedirect _ eqNewN) =
    MkValidWiring
        { vwSym = \x y eq ->
            case decBool (eqEndpoint x old) of
                DBTrue eqXO -> case eqEndpointSound x old eqXO of
                    Refl -> case trans (sym (lookupRedirectOld old new ws vw r)) eq of {}
                DBFalse eqXO ->
                    let nXO :: x :~: old -> Void
                        nXO Refl = case trans (sym eqXO) (eqEndpointRefl x) of {}
                     in case decBool (eqEndpoint x new) of
                            DBTrue eqXN -> case eqEndpointSound x new eqXN of
                                Refl ->
                                    let eqOY :: lookupWire ws old :~: Just y
                                        eqOY = trans (sym (lookupRedirectNew old new ws r)) eq
                                     in lookupRedirectHit old new ws y vw r (vwSym vw old y eqOY)
                            DBFalse eqXN ->
                                let nXN :: x :~: new -> Void
                                    nXN Refl = case trans (sym eqXN) (eqEndpointRefl x) of {}
                                 in case decMaybeEnd (lookupWire ws x) of
                                        DMENothing eqWX ->
                                            let nHit :: lookupWire ws x :~: Just old -> Void
                                                nHit e = case trans (sym eqWX) e of {}
                                             in case trans (sym eqWX) (trans (sym (lookupRedirectMiss old new ws x vw nXO nXN nHit)) eq) of {}
                                        DMEJust (MkIsEndpoint p) eqWX -> case decBool (eqEndpoint p old) of
                                            DBTrue eqPO -> case eqEndpointSound p old eqPO of
                                                Refl -> case trans (sym (lookupRedirectHit old new ws x vw r eqWX)) eq of
                                                    Refl -> trans (lookupRedirectNew old new ws r) (vwSym vw x old eqWX)
                                            DBFalse eqPO ->
                                                let nHit :: lookupWire ws x :~: Just old -> Void
                                                    nHit e = case trans (sym eqWX) e of
                                                        Refl -> case trans (sym eqPO) (eqEndpointRefl old) of {}
                                                    eqXY :: lookupWire ws x :~: Just y
                                                    eqXY = trans (sym (lookupRedirectMiss old new ws x vw nXO nXN nHit)) eq
                                                    nYO :: y :~: old -> Void
                                                    nYO Refl = nHit eqXY
                                                    nYN :: y :~: new -> Void
                                                    nYN Refl = vwNoPartnerForNothing vw new x eqNewN eqXY
                                                    nYHit :: lookupWire ws y :~: Just old -> Void
                                                    nYHit e = nXO (case trans (sym (vwSym vw x y eqXY)) e of Refl -> Refl)
                                                 in trans (lookupRedirectMiss old new ws y vw nYO nYN nYHit) (vwSym vw x y eqXY)
        , vwIrrefl = \x eq ->
            case decBool (eqEndpoint x old) of
                DBTrue eqXO -> case eqEndpointSound x old eqXO of
                    Refl -> case trans (sym (lookupRedirectOld old new ws vw r)) eq of {}
                DBFalse eqXO ->
                    let nXO :: x :~: old -> Void
                        nXO Refl = case trans (sym eqXO) (eqEndpointRefl x) of {}
                     in case decBool (eqEndpoint x new) of
                            DBTrue eqXN -> case eqEndpointSound x new eqXN of
                                Refl -> vwNoPartnerForNothing vw new old eqNewN (trans (sym (lookupRedirectNew old new ws r)) eq)
                            DBFalse eqXN ->
                                let nXN :: x :~: new -> Void
                                    nXN Refl = case trans (sym eqXN) (eqEndpointRefl x) of {}
                                 in case decMaybeEnd (lookupWire ws x) of
                                        DMENothing eqWX ->
                                            let nHit :: lookupWire ws x :~: Just old -> Void
                                                nHit e = case trans (sym eqWX) e of {}
                                             in case trans (sym eqWX) (trans (sym (lookupRedirectMiss old new ws x vw nXO nXN nHit)) eq) of {}
                                        DMEJust (MkIsEndpoint p) eqWX -> case decBool (eqEndpoint p old) of
                                            DBTrue eqPO -> case eqEndpointSound p old eqPO of
                                                Refl -> case trans (sym (lookupRedirectHit old new ws x vw r eqWX)) eq of
                                                    Refl -> nXN Refl
                                            DBFalse eqPO ->
                                                let nHit :: lookupWire ws x :~: Just old -> Void
                                                    nHit e = case trans (sym eqWX) e of
                                                        Refl -> case trans (sym eqPO) (eqEndpointRefl old) of {}
                                                 in vwIrrefl vw x (trans (sym (lookupRedirectMiss old new ws x vw nXO nXN nHit)) eq)
        }
applyWireOpValid (WOSplice a b) ws vw (ORSplice neqAB) =
    MkValidWiring
        { vwSym = \x y eq ->
            case decBool (eqEndpoint x a) of
                DBTrue eqXA -> case eqEndpointSound x a eqXA of
                    Refl -> case trans (sym (lookupSpliceA a b ws vw neqAB)) eq of {}
                DBFalse eqXA ->
                    let nXA :: x :~: a -> Void
                        nXA Refl = case trans (sym eqXA) (eqEndpointRefl x) of {}
                     in case decBool (eqEndpoint x b) of
                            DBTrue eqXB -> case eqEndpointSound x b eqXB of
                                Refl -> case trans (sym (lookupSpliceB a b ws vw neqAB)) eq of {}
                            DBFalse eqXB ->
                                let nXB :: x :~: b -> Void
                                    nXB Refl = case trans (sym eqXB) (eqEndpointRefl x) of {}
                                 in case decMaybeEnd (lookupWire ws x) of
                                        DMENothing eqWX ->
                                            let nHitA :: lookupWire ws x :~: Just a -> Void
                                                nHitA e = case trans (sym eqWX) e of {}
                                                nHitB :: lookupWire ws x :~: Just b -> Void
                                                nHitB e = case trans (sym eqWX) e of {}
                                             in case trans (sym eqWX) (trans (sym (lookupSpliceMiss a b ws x vw nXA nXB nHitA nHitB)) eq) of {}
                                        DMEJust (MkIsEndpoint p) eqWX -> case decBool (eqEndpoint p a) of
                                            DBTrue eqPA -> case eqEndpointSound p a eqPA of
                                                Refl ->
                                                    let eqBY :: lookupWire ws b :~: Just y
                                                        eqBY = trans (sym (lookupSpliceHitA a b ws x vw neqAB nXB eqWX)) eq
                                                        nYA :: y :~: a -> Void
                                                        nYA Refl = nXB (vwInj vw x b a eqWX eqBY)
                                                     in trans (lookupSpliceHitB a b ws y vw neqAB nYA (vwSym vw b y eqBY)) (vwSym vw x a eqWX)
                                            DBFalse eqPA ->
                                                let nHitA :: lookupWire ws x :~: Just a -> Void
                                                    nHitA e = case trans (sym eqWX) e of
                                                        Refl -> case trans (sym eqPA) (eqEndpointRefl a) of {}
                                                 in case decBool (eqEndpoint p b) of
                                                        DBTrue eqPB -> case eqEndpointSound p b eqPB of
                                                            Refl ->
                                                                let eqAY :: lookupWire ws a :~: Just y
                                                                    eqAY = trans (sym (lookupSpliceHitB a b ws x vw neqAB nXA eqWX)) eq
                                                                    nYB :: y :~: b -> Void
                                                                    nYB Refl = nXA (vwInj vw x a b eqWX eqAY)
                                                                 in trans (lookupSpliceHitA a b ws y vw neqAB nYB (vwSym vw a y eqAY)) (vwSym vw x b eqWX)
                                                        DBFalse eqPB ->
                                                            let nHitB :: lookupWire ws x :~: Just b -> Void
                                                                nHitB e = case trans (sym eqWX) e of
                                                                    Refl -> case trans (sym eqPB) (eqEndpointRefl b) of {}
                                                                eqXY :: lookupWire ws x :~: Just y
                                                                eqXY = trans (sym (lookupSpliceMiss a b ws x vw nXA nXB nHitA nHitB)) eq
                                                                nYA :: y :~: a -> Void
                                                                nYA Refl = nHitA eqXY
                                                                nYB :: y :~: b -> Void
                                                                nYB Refl = nHitB eqXY
                                                                nYHitA :: lookupWire ws y :~: Just a -> Void
                                                                nYHitA e = nXA (case trans (sym (vwSym vw x y eqXY)) e of Refl -> Refl)
                                                                nYHitB :: lookupWire ws y :~: Just b -> Void
                                                                nYHitB e = nXB (case trans (sym (vwSym vw x y eqXY)) e of Refl -> Refl)
                                                             in trans (lookupSpliceMiss a b ws y vw nYA nYB nYHitA nYHitB) (vwSym vw x y eqXY)
        , vwIrrefl = \x eq ->
            case decBool (eqEndpoint x a) of
                DBTrue eqXA -> case eqEndpointSound x a eqXA of
                    Refl -> case trans (sym (lookupSpliceA a b ws vw neqAB)) eq of {}
                DBFalse eqXA ->
                    let nXA :: x :~: a -> Void
                        nXA Refl = case trans (sym eqXA) (eqEndpointRefl x) of {}
                     in case decBool (eqEndpoint x b) of
                            DBTrue eqXB -> case eqEndpointSound x b eqXB of
                                Refl -> case trans (sym (lookupSpliceB a b ws vw neqAB)) eq of {}
                            DBFalse eqXB ->
                                let nXB :: x :~: b -> Void
                                    nXB Refl = case trans (sym eqXB) (eqEndpointRefl x) of {}
                                 in case decMaybeEnd (lookupWire ws x) of
                                        DMENothing eqWX ->
                                            let nHitA :: lookupWire ws x :~: Just a -> Void
                                                nHitA e = case trans (sym eqWX) e of {}
                                                nHitB :: lookupWire ws x :~: Just b -> Void
                                                nHitB e = case trans (sym eqWX) e of {}
                                             in case trans (sym eqWX) (trans (sym (lookupSpliceMiss a b ws x vw nXA nXB nHitA nHitB)) eq) of {}
                                        DMEJust (MkIsEndpoint p) eqWX -> case decBool (eqEndpoint p a) of
                                            DBTrue eqPA -> case eqEndpointSound p a eqPA of
                                                Refl ->
                                                    let eqBX :: lookupWire ws b :~: Just x
                                                        eqBX = trans (sym (lookupSpliceHitA a b ws x vw neqAB nXB eqWX)) eq
                                                     in neqAB (case trans (sym eqWX) (vwSym vw b x eqBX) of Refl -> Refl)
                                            DBFalse eqPA ->
                                                let nHitA :: lookupWire ws x :~: Just a -> Void
                                                    nHitA e = case trans (sym eqWX) e of
                                                        Refl -> case trans (sym eqPA) (eqEndpointRefl a) of {}
                                                 in case decBool (eqEndpoint p b) of
                                                        DBTrue eqPB -> case eqEndpointSound p b eqPB of
                                                            Refl ->
                                                                let eqAX :: lookupWire ws a :~: Just x
                                                                    eqAX = trans (sym (lookupSpliceHitB a b ws x vw neqAB nXA eqWX)) eq
                                                                 in neqAB (case trans (sym eqWX) (vwSym vw a x eqAX) of Refl -> Refl)
                                                        DBFalse eqPB ->
                                                            let nHitB :: lookupWire ws x :~: Just b -> Void
                                                                nHitB e = case trans (sym eqWX) e of
                                                                    Refl -> case trans (sym eqPB) (eqEndpointRefl b) of {}
                                                             in vwIrrefl vw x (trans (sym (lookupSpliceMiss a b ws x vw nXA nXB nHitA nHitB)) eq)
        }

-- | Two 'WireOp's are disjoint when their four endpoint arguments are pairwise disjoint across ops.
type DisjointOp :: WireOp -> WireOp -> Type
data DisjointOp op1 op2 where
    MkDisjointOp ::
        forall {op1 :: WireOp} {op2 :: WireOp}.
        (opEnd1 op1 :~: opEnd1 op2 -> Void) ->
        (opEnd1 op1 :~: opEnd2 op2 -> Void) ->
        (opEnd2 op1 :~: opEnd1 op2 -> Void) ->
        (opEnd2 op1 :~: opEnd2 op2 -> Void) ->
        DisjointOp op1 op2

-- | Symmetry of 'DisjointOp'.
disjointOpSym :: forall {op1 :: WireOp} {op2 :: WireOp}. DisjointOp op1 op2 -> DisjointOp op2 op1
disjointOpSym (MkDisjointOp d11 d12 d21 d22) =
    MkDisjointOp (\e -> d11 (sym e)) (\e -> d21 (sym e)) (\e -> d12 (sym e)) (\e -> d22 (sym e))

-- | A ready 'WireOp' preserves any unwired endpoint disjoint from its two arguments.
applyWireOpPreservesNothing ::
    foreach (op :: WireOp) (ws :: WireStore) (e :: Endpoint) ->
    ValidWiring ws ->
    OpReady op ws ->
    (e :~: opEnd1 op -> Void) ->
    (e :~: opEnd2 op -> Void) ->
    lookupWire ws e :~: Nothing ->
    lookupWire (applyWireOp op ws) e :~: Nothing
applyWireOpPreservesNothing (WODisconnect a b) ws e _ _ n1 n2 eqN =
    trans (lookupDisconnectOther a b ws e n1 n2) eqN
applyWireOpPreservesNothing (WOConnectFresh a b) ws e _ _ n1 n2 eqN =
    trans (lookupConnectFreshOther a b ws e n1 n2) eqN
applyWireOpPreservesNothing (WORedirect old new) ws e vw _ n1 n2 eqN =
    let nHit :: lookupWire ws e :~: Just old -> Void
        nHit eq = case trans (sym eqN) eq of {}
     in trans (lookupRedirectMiss old new ws e vw n1 n2 nHit) eqN
applyWireOpPreservesNothing (WOSplice a b) ws e vw _ n1 n2 eqN =
    let nHitA :: lookupWire ws e :~: Just a -> Void
        nHitA eq = case trans (sym eqN) eq of {}
        nHitB :: lookupWire ws e :~: Just b -> Void
        nHitB eq = case trans (sym eqN) eq of {}
     in trans (lookupSpliceMiss a b ws e vw n1 n2 nHitA nHitB) eqN

-- | A ready 'WireOp' preserves an existing direct wire @(c, d)@ disjoint from its arguments.
applyWireOpPreservesPair ::
    foreach (op :: WireOp) (ws :: WireStore) (c :: Endpoint) (d :: Endpoint) ->
    ValidWiring ws ->
    OpReady op ws ->
    (c :~: opEnd1 op -> Void) ->
    (c :~: opEnd2 op -> Void) ->
    (d :~: opEnd1 op -> Void) ->
    (d :~: opEnd2 op -> Void) ->
    lookupWire ws c :~: Just d ->
    lookupWire (applyWireOp op ws) c :~: Just d
applyWireOpPreservesPair (WODisconnect a b) ws c _ _ _ nc1 nc2 _ _ eqCD =
    trans (lookupDisconnectOther a b ws c nc1 nc2) eqCD
applyWireOpPreservesPair (WOConnectFresh a b) ws c _ _ _ nc1 nc2 _ _ eqCD =
    trans (lookupConnectFreshOther a b ws c nc1 nc2) eqCD
applyWireOpPreservesPair (WORedirect old new) ws c _ vw _ nc1 nc2 nd1 _ eqCD =
    let nHit :: lookupWire ws c :~: Just old -> Void
        nHit eq = nd1 (case trans (sym eqCD) eq of Refl -> Refl)
     in trans (lookupRedirectMiss old new ws c vw nc1 nc2 nHit) eqCD
applyWireOpPreservesPair (WOSplice a b) ws c _ vw _ nc1 nc2 nd1 nd2 eqCD =
    let nHitA :: lookupWire ws c :~: Just a -> Void
        nHitA eq = nd1 (case trans (sym eqCD) eq of Refl -> Refl)
        nHitB :: lookupWire ws c :~: Just b -> Void
        nHitB eq = nd2 (case trans (sym eqCD) eq of Refl -> Refl)
     in trans (lookupSpliceMiss a b ws c vw nc1 nc2 nHitA nHitB) eqCD

-- | A ready 'WireOp' preserves readiness of any disjoint ready 'WireOp'.
disjointOpPreservesReady ::
    foreach (op1 :: WireOp) (op2 :: WireOp) (ws :: WireStore) ->
    ValidWiring ws ->
    OpReady op1 ws ->
    OpReady op2 ws ->
    DisjointOp op1 op2 ->
    OpReady op2 (applyWireOp op1 ws)
disjointOpPreservesReady op1 (WODisconnect c d) ws vw r1 (ORDisconnect neq eqCD) (MkDisjointOp d11 d12 d21 d22) =
    ORDisconnect
        neq
        (applyWireOpPreservesPair op1 ws c d vw r1 (\e -> d11 (sym e)) (\e -> d21 (sym e)) (\e -> d12 (sym e)) (\e -> d22 (sym e)) eqCD)
disjointOpPreservesReady op1 (WOConnectFresh c d) ws vw r1 (ORConnectFresh neq eqCN eqDN) (MkDisjointOp d11 d12 d21 d22) =
    ORConnectFresh
        neq
        (applyWireOpPreservesNothing op1 ws c vw r1 (\e -> d11 (sym e)) (\e -> d21 (sym e)) eqCN)
        (applyWireOpPreservesNothing op1 ws d vw r1 (\e -> d12 (sym e)) (\e -> d22 (sym e)) eqDN)
disjointOpPreservesReady op1 (WORedirect _ new) ws vw r1 (ORRedirect neq eqN) (MkDisjointOp _ d12 _ d22) =
    ORRedirect neq (applyWireOpPreservesNothing op1 ws new vw r1 (\e -> d12 (sym e)) (\e -> d22 (sym e)) eqN)
disjointOpPreservesReady _ (WOSplice _ _) _ _ _ (ORSplice neq) _ = ORSplice neq

-- | Helper: pointwise commutation when @op1 = WODisconnect a b@.
commuteDisconnectStep ::
    foreach (a :: Endpoint) (b :: Endpoint) (op2 :: WireOp) (ws :: WireStore) ->
    ValidWiring ws ->
    OpReady (WODisconnect a b) ws ->
    OpReady op2 ws ->
    DisjointOp (WODisconnect a b) op2 ->
    WireEqv (applyWireOp op2 (applyWireOp (WODisconnect a b) ws)) (applyWireOp (WODisconnect a b) (applyWireOp op2 ws))
commuteDisconnectStep a b op2 ws vw r1@(ORDisconnect neqAB _) r2 disj@(MkDisjointOp d11 d12 d21 d22) =
    go (applyWireOp (WODisconnect a b) ws) (applyWireOp op2 ws) Refl Refl
  where
    go ::
        foreach (ws1 :: WireStore) (ws2 :: WireStore) ->
        ws1 :~: applyWireOp (WODisconnect a b) ws ->
        ws2 :~: applyWireOp op2 ws ->
        WireEqv (applyWireOp op2 ws1) (applyWireOp (WODisconnect a b) ws2)
    go ws1 ws2 Refl Refl =
        let vw1 = applyWireOpValid (WODisconnect a b) ws vw r1
            r2' = disjointOpPreservesReady (WODisconnect a b) op2 ws vw r1 r2 disj
            evalOther ::
                foreach (e :: Endpoint) ->
                ValidWiring ws1 ->
                OpReady op2 ws1 ->
                (e :~: a -> Void) ->
                (e :~: b -> Void) ->
                lookupWire (applyWireOp op2 ws1) e :~: lookupWire (applyWireOp op2 ws) e
            evalOther = evalOtherWith ws1 Refl
         in MkWireEqv
                ( \e ->
                    case decBool (eqEndpoint e a) of
                        DBTrue eqEA -> case eqEndpointSound e a eqEA of
                            Refl ->
                                trans
                                    (applyWireOpPreservesNothing op2 ws1 a vw1 r2' d11 d12 (lookupDisconnectA a b ws))
                                    (sym (lookupDisconnectA a b ws2))
                        DBFalse eqEA ->
                            let nEA :: e :~: a -> Void
                                nEA Refl = case trans (sym eqEA) (eqEndpointRefl e) of {}
                             in case decBool (eqEndpoint e b) of
                                    DBTrue eqEB -> case eqEndpointSound e b eqEB of
                                        Refl ->
                                            trans
                                                (applyWireOpPreservesNothing op2 ws1 b vw1 r2' d21 d22 (lookupDisconnectB a b ws neqAB))
                                                (sym (lookupDisconnectB a b ws2 neqAB))
                                    DBFalse eqEB ->
                                        let nEB :: e :~: b -> Void
                                            nEB Refl = case trans (sym eqEB) (eqEndpointRefl e) of {}
                                         in trans
                                                (evalOther e vw1 r2' nEA nEB)
                                                (sym (lookupDisconnectOther a b ws2 e nEA nEB))
                )
    evalOtherWith ::
        foreach (ws1 :: WireStore) ->
        ws1 :~: applyWireOp (WODisconnect a b) ws ->
        foreach (e :: Endpoint) ->
        ValidWiring ws1 ->
        OpReady op2 ws1 ->
        (e :~: a -> Void) ->
        (e :~: b -> Void) ->
        lookupWire (applyWireOp op2 ws1) e :~: lookupWire (applyWireOp op2 ws) e
    evalOtherWith ws1 Refl e vw1 r2' nEA nEB = case op2 of
        WODisconnect c d -> case r2 of
            ORDisconnect neqCD _ -> case decBool (eqEndpoint e c) of
                DBTrue eqEC -> case eqEndpointSound e c eqEC of
                    Refl -> trans (lookupDisconnectA c d ws1) (sym (lookupDisconnectA c d ws))
                DBFalse eqEC ->
                    let nEC :: e :~: c -> Void
                        nEC Refl = case trans (sym eqEC) (eqEndpointRefl e) of {}
                     in case decBool (eqEndpoint e d) of
                            DBTrue eqED -> case eqEndpointSound e d eqED of
                                Refl -> trans (lookupDisconnectB c d ws1 neqCD) (sym (lookupDisconnectB c d ws neqCD))
                            DBFalse eqED ->
                                let nED :: e :~: d -> Void
                                    nED Refl = case trans (sym eqED) (eqEndpointRefl e) of {}
                                 in trans (lookupDisconnectOther c d ws1 e nEC nED) (trans (lookupDisconnectOther a b ws e nEA nEB) (sym (lookupDisconnectOther c d ws e nEC nED)))
        WOConnectFresh c d -> case r2 of
            ORConnectFresh neqCD _ _ -> case decBool (eqEndpoint e c) of
                DBTrue eqEC -> case eqEndpointSound e c eqEC of
                    Refl -> trans (lookupConnectFreshA c d ws1) (sym (lookupConnectFreshA c d ws))
                DBFalse eqEC ->
                    let nEC :: e :~: c -> Void
                        nEC Refl = case trans (sym eqEC) (eqEndpointRefl e) of {}
                     in case decBool (eqEndpoint e d) of
                            DBTrue eqED -> case eqEndpointSound e d eqED of
                                Refl -> trans (lookupConnectFreshB c d ws1 neqCD) (sym (lookupConnectFreshB c d ws neqCD))
                            DBFalse eqED ->
                                let nED :: e :~: d -> Void
                                    nED Refl = case trans (sym eqED) (eqEndpointRefl e) of {}
                                 in trans (lookupConnectFreshOther c d ws1 e nEC nED) (trans (lookupDisconnectOther a b ws e nEA nEB) (sym (lookupConnectFreshOther c d ws e nEC nED)))
        WORedirect old new -> case decBool (eqEndpoint e old) of
            DBTrue eqEO -> case eqEndpointSound e old eqEO of
                Refl -> trans (lookupRedirectOld old new ws1 vw1 r2') (sym (lookupRedirectOld old new ws vw r2))
            DBFalse eqEO ->
                let nEO :: e :~: old -> Void
                    nEO Refl = case trans (sym eqEO) (eqEndpointRefl e) of {}
                 in case decBool (eqEndpoint e new) of
                        DBTrue eqEN -> case eqEndpointSound e new eqEN of
                            Refl ->
                                trans
                                    (lookupRedirectNew old new ws1 r2')
                                    (trans (lookupDisconnectOther a b ws old (\z -> d11 (sym z)) (\z -> d21 (sym z))) (sym (lookupRedirectNew old new ws r2)))
                        DBFalse eqEN ->
                            let nEN :: e :~: new -> Void
                                nEN Refl = case trans (sym eqEN) (eqEndpointRefl e) of {}
                                eqWE = lookupDisconnectOther a b ws e nEA nEB
                             in case decMaybeEnd (lookupWire ws e) of
                                    DMENothing eqN ->
                                        let nHit1 :: lookupWire ws1 e :~: Just old -> Void
                                            nHit1 h = case trans (sym eqN) (trans (sym eqWE) h) of {}
                                            nHit0 :: lookupWire ws e :~: Just old -> Void
                                            nHit0 h = case trans (sym eqN) h of {}
                                         in trans (lookupRedirectMiss old new ws1 e vw1 nEO nEN nHit1) (trans eqWE (sym (lookupRedirectMiss old new ws e vw nEO nEN nHit0)))
                                    DMEJust (MkIsEndpoint p) eqP -> case decBool (eqEndpoint p old) of
                                        DBTrue eqPO -> case eqEndpointSound p old eqPO of
                                            Refl -> trans (lookupRedirectHit old new ws1 e vw1 r2' (trans eqWE eqP)) (sym (lookupRedirectHit old new ws e vw r2 eqP))
                                        DBFalse eqPO ->
                                            let nHit0 :: lookupWire ws e :~: Just old -> Void
                                                nHit0 h = case trans (sym eqP) h of
                                                    Refl -> case trans (sym eqPO) (eqEndpointRefl old) of {}
                                                nHit1 :: lookupWire ws1 e :~: Just old -> Void
                                                nHit1 h = nHit0 (trans (sym eqWE) h)
                                             in trans (lookupRedirectMiss old new ws1 e vw1 nEO nEN nHit1) (trans eqWE (sym (lookupRedirectMiss old new ws e vw nEO nEN nHit0)))
        WOSplice c d -> case r2 of
            ORSplice neqCD -> case decBool (eqEndpoint e c) of
                DBTrue eqEC -> case eqEndpointSound e c eqEC of
                    Refl -> trans (lookupSpliceA c d ws1 vw1 neqCD) (sym (lookupSpliceA c d ws vw neqCD))
                DBFalse eqEC ->
                    let nEC :: e :~: c -> Void
                        nEC Refl = case trans (sym eqEC) (eqEndpointRefl e) of {}
                     in case decBool (eqEndpoint e d) of
                            DBTrue eqED -> case eqEndpointSound e d eqED of
                                Refl -> trans (lookupSpliceB c d ws1 vw1 neqCD) (sym (lookupSpliceB c d ws vw neqCD))
                            DBFalse eqED ->
                                let nED :: e :~: d -> Void
                                    nED Refl = case trans (sym eqED) (eqEndpointRefl e) of {}
                                    eqWE = lookupDisconnectOther a b ws e nEA nEB
                                 in case decMaybeEnd (lookupWire ws e) of
                                        DMENothing eqN ->
                                            let nHit1C :: lookupWire ws1 e :~: Just c -> Void
                                                nHit1C h = case trans (sym eqN) (trans (sym eqWE) h) of {}
                                                nHit1D :: lookupWire ws1 e :~: Just d -> Void
                                                nHit1D h = case trans (sym eqN) (trans (sym eqWE) h) of {}
                                                nHit0C :: lookupWire ws e :~: Just c -> Void
                                                nHit0C h = case trans (sym eqN) h of {}
                                                nHit0D :: lookupWire ws e :~: Just d -> Void
                                                nHit0D h = case trans (sym eqN) h of {}
                                             in trans (lookupSpliceMiss c d ws1 e vw1 nEC nED nHit1C nHit1D) (trans eqWE (sym (lookupSpliceMiss c d ws e vw nEC nED nHit0C nHit0D)))
                                        DMEJust (MkIsEndpoint p) eqP -> case decBool (eqEndpoint p c) of
                                            DBTrue eqPC -> case eqEndpointSound p c eqPC of
                                                Refl ->
                                                    trans
                                                        (lookupSpliceHitA c d ws1 e vw1 neqCD nED (trans eqWE eqP))
                                                        (trans (lookupDisconnectOther a b ws d (\z -> d12 (sym z)) (\z -> d22 (sym z))) (sym (lookupSpliceHitA c d ws e vw neqCD nED eqP)))
                                            DBFalse eqPC ->
                                                let nHit0C :: lookupWire ws e :~: Just c -> Void
                                                    nHit0C h = case trans (sym eqP) h of
                                                        Refl -> case trans (sym eqPC) (eqEndpointRefl c) of {}
                                                    nHit1C :: lookupWire ws1 e :~: Just c -> Void
                                                    nHit1C h = nHit0C (trans (sym eqWE) h)
                                                 in case decBool (eqEndpoint p d) of
                                                        DBTrue eqPD -> case eqEndpointSound p d eqPD of
                                                            Refl ->
                                                                trans
                                                                    (lookupSpliceHitB c d ws1 e vw1 neqCD nEC (trans eqWE eqP))
                                                                    (trans (lookupDisconnectOther a b ws c (\z -> d11 (sym z)) (\z -> d21 (sym z))) (sym (lookupSpliceHitB c d ws e vw neqCD nEC eqP)))
                                                        DBFalse eqPD ->
                                                            let nHit0D :: lookupWire ws e :~: Just d -> Void
                                                                nHit0D h = case trans (sym eqP) h of
                                                                    Refl -> case trans (sym eqPD) (eqEndpointRefl d) of {}
                                                                nHit1D :: lookupWire ws1 e :~: Just d -> Void
                                                                nHit1D h = nHit0D (trans (sym eqWE) h)
                                                             in trans (lookupSpliceMiss c d ws1 e vw1 nEC nED nHit1C nHit1D) (trans eqWE (sym (lookupSpliceMiss c d ws e vw nEC nED nHit0C nHit0D)))

-- | Helper: pointwise commutation when @op1 = WOConnectFresh a b@.
commuteConnectFreshStep ::
    foreach (a :: Endpoint) (b :: Endpoint) (op2 :: WireOp) (ws :: WireStore) ->
    ValidWiring ws ->
    OpReady (WOConnectFresh a b) ws ->
    OpReady op2 ws ->
    DisjointOp (WOConnectFresh a b) op2 ->
    WireEqv (applyWireOp op2 (applyWireOp (WOConnectFresh a b) ws)) (applyWireOp (WOConnectFresh a b) (applyWireOp op2 ws))
commuteConnectFreshStep a b op2 ws vw r1@(ORConnectFresh neqAB _ _) r2 disj@(MkDisjointOp d11 d12 d21 d22) =
    go (applyWireOp (WOConnectFresh a b) ws) (applyWireOp op2 ws) Refl Refl
  where
    go ::
        foreach (ws1 :: WireStore) (ws2 :: WireStore) ->
        ws1 :~: applyWireOp (WOConnectFresh a b) ws ->
        ws2 :~: applyWireOp op2 ws ->
        WireEqv (applyWireOp op2 ws1) (applyWireOp (WOConnectFresh a b) ws2)
    go ws1 ws2 Refl Refl =
        let vw1 = applyWireOpValid (WOConnectFresh a b) ws vw r1
            r2' = disjointOpPreservesReady (WOConnectFresh a b) op2 ws vw r1 r2 disj
            evalOther ::
                foreach (e :: Endpoint) ->
                ValidWiring ws1 ->
                OpReady op2 ws1 ->
                (e :~: a -> Void) ->
                (e :~: b -> Void) ->
                lookupWire (applyWireOp op2 ws1) e :~: lookupWire (applyWireOp op2 ws) e
            evalOther = evalOtherWith ws1 Refl
         in MkWireEqv
                ( \e ->
                    case decBool (eqEndpoint e a) of
                        DBTrue eqEA -> case eqEndpointSound e a eqEA of
                            Refl ->
                                trans
                                    (applyWireOpPreservesPair op2 ws1 a b vw1 r2' d11 d12 d21 d22 (lookupConnectFreshA a b ws))
                                    (sym (lookupConnectFreshA a b ws2))
                        DBFalse eqEA ->
                            let nEA :: e :~: a -> Void
                                nEA Refl = case trans (sym eqEA) (eqEndpointRefl e) of {}
                             in case decBool (eqEndpoint e b) of
                                    DBTrue eqEB -> case eqEndpointSound e b eqEB of
                                        Refl ->
                                            trans
                                                (applyWireOpPreservesPair op2 ws1 b a vw1 r2' d21 d22 d11 d12 (lookupConnectFreshB a b ws neqAB))
                                                (sym (lookupConnectFreshB a b ws2 neqAB))
                                    DBFalse eqEB ->
                                        let nEB :: e :~: b -> Void
                                            nEB Refl = case trans (sym eqEB) (eqEndpointRefl e) of {}
                                         in trans
                                                (evalOther e vw1 r2' nEA nEB)
                                                (sym (lookupConnectFreshOther a b ws2 e nEA nEB))
                )
    evalOtherWith ::
        foreach (ws1 :: WireStore) ->
        ws1 :~: applyWireOp (WOConnectFresh a b) ws ->
        foreach (e :: Endpoint) ->
        ValidWiring ws1 ->
        OpReady op2 ws1 ->
        (e :~: a -> Void) ->
        (e :~: b -> Void) ->
        lookupWire (applyWireOp op2 ws1) e :~: lookupWire (applyWireOp op2 ws) e
    evalOtherWith ws1 Refl e vw1 r2' nEA nEB = case op2 of
        WODisconnect c d -> case r2 of
            ORDisconnect neqCD _ -> case decBool (eqEndpoint e c) of
                DBTrue eqEC -> case eqEndpointSound e c eqEC of
                    Refl -> trans (lookupDisconnectA c d ws1) (sym (lookupDisconnectA c d ws))
                DBFalse eqEC ->
                    let nEC :: e :~: c -> Void
                        nEC Refl = case trans (sym eqEC) (eqEndpointRefl e) of {}
                     in case decBool (eqEndpoint e d) of
                            DBTrue eqED -> case eqEndpointSound e d eqED of
                                Refl -> trans (lookupDisconnectB c d ws1 neqCD) (sym (lookupDisconnectB c d ws neqCD))
                            DBFalse eqED ->
                                let nED :: e :~: d -> Void
                                    nED Refl = case trans (sym eqED) (eqEndpointRefl e) of {}
                                 in trans (lookupDisconnectOther c d ws1 e nEC nED) (trans (lookupConnectFreshOther a b ws e nEA nEB) (sym (lookupDisconnectOther c d ws e nEC nED)))
        WOConnectFresh c d -> case r2 of
            ORConnectFresh neqCD _ _ -> case decBool (eqEndpoint e c) of
                DBTrue eqEC -> case eqEndpointSound e c eqEC of
                    Refl -> trans (lookupConnectFreshA c d ws1) (sym (lookupConnectFreshA c d ws))
                DBFalse eqEC ->
                    let nEC :: e :~: c -> Void
                        nEC Refl = case trans (sym eqEC) (eqEndpointRefl e) of {}
                     in case decBool (eqEndpoint e d) of
                            DBTrue eqED -> case eqEndpointSound e d eqED of
                                Refl -> trans (lookupConnectFreshB c d ws1 neqCD) (sym (lookupConnectFreshB c d ws neqCD))
                            DBFalse eqED ->
                                let nED :: e :~: d -> Void
                                    nED Refl = case trans (sym eqED) (eqEndpointRefl e) of {}
                                 in trans (lookupConnectFreshOther c d ws1 e nEC nED) (trans (lookupConnectFreshOther a b ws e nEA nEB) (sym (lookupConnectFreshOther c d ws e nEC nED)))
        WORedirect old new -> case decBool (eqEndpoint e old) of
            DBTrue eqEO -> case eqEndpointSound e old eqEO of
                Refl -> trans (lookupRedirectOld old new ws1 vw1 r2') (sym (lookupRedirectOld old new ws vw r2))
            DBFalse eqEO ->
                let nEO :: e :~: old -> Void
                    nEO Refl = case trans (sym eqEO) (eqEndpointRefl e) of {}
                 in case decBool (eqEndpoint e new) of
                        DBTrue eqEN -> case eqEndpointSound e new eqEN of
                            Refl ->
                                trans
                                    (lookupRedirectNew old new ws1 r2')
                                    (trans (lookupConnectFreshOther a b ws old (\z -> d11 (sym z)) (\z -> d21 (sym z))) (sym (lookupRedirectNew old new ws r2)))
                        DBFalse eqEN ->
                            let nEN :: e :~: new -> Void
                                nEN Refl = case trans (sym eqEN) (eqEndpointRefl e) of {}
                                eqWE = lookupConnectFreshOther a b ws e nEA nEB
                             in case decMaybeEnd (lookupWire ws e) of
                                    DMENothing eqN ->
                                        let nHit1 :: lookupWire ws1 e :~: Just old -> Void
                                            nHit1 h = case trans (sym eqN) (trans (sym eqWE) h) of {}
                                            nHit0 :: lookupWire ws e :~: Just old -> Void
                                            nHit0 h = case trans (sym eqN) h of {}
                                         in trans (lookupRedirectMiss old new ws1 e vw1 nEO nEN nHit1) (trans eqWE (sym (lookupRedirectMiss old new ws e vw nEO nEN nHit0)))
                                    DMEJust (MkIsEndpoint p) eqP -> case decBool (eqEndpoint p old) of
                                        DBTrue eqPO -> case eqEndpointSound p old eqPO of
                                            Refl -> trans (lookupRedirectHit old new ws1 e vw1 r2' (trans eqWE eqP)) (sym (lookupRedirectHit old new ws e vw r2 eqP))
                                        DBFalse eqPO ->
                                            let nHit0 :: lookupWire ws e :~: Just old -> Void
                                                nHit0 h = case trans (sym eqP) h of
                                                    Refl -> case trans (sym eqPO) (eqEndpointRefl old) of {}
                                                nHit1 :: lookupWire ws1 e :~: Just old -> Void
                                                nHit1 h = nHit0 (trans (sym eqWE) h)
                                             in trans (lookupRedirectMiss old new ws1 e vw1 nEO nEN nHit1) (trans eqWE (sym (lookupRedirectMiss old new ws e vw nEO nEN nHit0)))
        WOSplice c d -> case r2 of
            ORSplice neqCD -> case decBool (eqEndpoint e c) of
                DBTrue eqEC -> case eqEndpointSound e c eqEC of
                    Refl -> trans (lookupSpliceA c d ws1 vw1 neqCD) (sym (lookupSpliceA c d ws vw neqCD))
                DBFalse eqEC ->
                    let nEC :: e :~: c -> Void
                        nEC Refl = case trans (sym eqEC) (eqEndpointRefl e) of {}
                     in case decBool (eqEndpoint e d) of
                            DBTrue eqED -> case eqEndpointSound e d eqED of
                                Refl -> trans (lookupSpliceB c d ws1 vw1 neqCD) (sym (lookupSpliceB c d ws vw neqCD))
                            DBFalse eqED ->
                                let nED :: e :~: d -> Void
                                    nED Refl = case trans (sym eqED) (eqEndpointRefl e) of {}
                                    eqWE = lookupConnectFreshOther a b ws e nEA nEB
                                 in case decMaybeEnd (lookupWire ws e) of
                                        DMENothing eqN ->
                                            let nHit1C :: lookupWire ws1 e :~: Just c -> Void
                                                nHit1C h = case trans (sym eqN) (trans (sym eqWE) h) of {}
                                                nHit1D :: lookupWire ws1 e :~: Just d -> Void
                                                nHit1D h = case trans (sym eqN) (trans (sym eqWE) h) of {}
                                                nHit0C :: lookupWire ws e :~: Just c -> Void
                                                nHit0C h = case trans (sym eqN) h of {}
                                                nHit0D :: lookupWire ws e :~: Just d -> Void
                                                nHit0D h = case trans (sym eqN) h of {}
                                             in trans (lookupSpliceMiss c d ws1 e vw1 nEC nED nHit1C nHit1D) (trans eqWE (sym (lookupSpliceMiss c d ws e vw nEC nED nHit0C nHit0D)))
                                        DMEJust (MkIsEndpoint p) eqP -> case decBool (eqEndpoint p c) of
                                            DBTrue eqPC -> case eqEndpointSound p c eqPC of
                                                Refl ->
                                                    trans
                                                        (lookupSpliceHitA c d ws1 e vw1 neqCD nED (trans eqWE eqP))
                                                        (trans (lookupConnectFreshOther a b ws d (\z -> d12 (sym z)) (\z -> d22 (sym z))) (sym (lookupSpliceHitA c d ws e vw neqCD nED eqP)))
                                            DBFalse eqPC ->
                                                let nHit0C :: lookupWire ws e :~: Just c -> Void
                                                    nHit0C h = case trans (sym eqP) h of
                                                        Refl -> case trans (sym eqPC) (eqEndpointRefl c) of {}
                                                    nHit1C :: lookupWire ws1 e :~: Just c -> Void
                                                    nHit1C h = nHit0C (trans (sym eqWE) h)
                                                 in case decBool (eqEndpoint p d) of
                                                        DBTrue eqPD -> case eqEndpointSound p d eqPD of
                                                            Refl ->
                                                                trans
                                                                    (lookupSpliceHitB c d ws1 e vw1 neqCD nEC (trans eqWE eqP))
                                                                    (trans (lookupConnectFreshOther a b ws c (\z -> d11 (sym z)) (\z -> d21 (sym z))) (sym (lookupSpliceHitB c d ws e vw neqCD nEC eqP)))
                                                        DBFalse eqPD ->
                                                            let nHit0D :: lookupWire ws e :~: Just d -> Void
                                                                nHit0D h = case trans (sym eqP) h of
                                                                    Refl -> case trans (sym eqPD) (eqEndpointRefl d) of {}
                                                                nHit1D :: lookupWire ws1 e :~: Just d -> Void
                                                                nHit1D h = nHit0D (trans (sym eqWE) h)
                                                             in trans (lookupSpliceMiss c d ws1 e vw1 nEC nED nHit1C nHit1D) (trans eqWE (sym (lookupSpliceMiss c d ws e vw nEC nED nHit0C nHit0D)))

-- | Helper: pointwise commutation of two disjoint 'WORedirect' ops via closed-form specs.
commuteRedirectRedirectStep ::
    foreach (o1 :: Endpoint) (n1 :: Endpoint) (o2 :: Endpoint) (n2 :: Endpoint) (ws :: WireStore) ->
    ValidWiring ws ->
    OpReady (WORedirect o1 n1) ws ->
    OpReady (WORedirect o2 n2) ws ->
    DisjointOp (WORedirect o1 n1) (WORedirect o2 n2) ->
    WireEqv
        (applyWireOp (WORedirect o2 n2) (applyWireOp (WORedirect o1 n1) ws))
        (applyWireOp (WORedirect o1 n1) (applyWireOp (WORedirect o2 n2) ws))
commuteRedirectRedirectStep o1 n1 o2 n2 ws vw r1 r2 disj@(MkDisjointOp dOO dON dNO dNN) =
    go (applyWireOp (WORedirect o1 n1) ws) (applyWireOp (WORedirect o2 n2) ws) Refl Refl
  where
    go ::
        foreach (ws1 :: WireStore) (ws2 :: WireStore) ->
        ws1 :~: applyWireOp (WORedirect o1 n1) ws ->
        ws2 :~: applyWireOp (WORedirect o2 n2) ws ->
        WireEqv (applyWireOp (WORedirect o2 n2) ws1) (applyWireOp (WORedirect o1 n1) ws2)
    go ws1 ws2 Refl Refl =
        let vw1 = applyWireOpValid (WORedirect o1 n1) ws vw r1
            vw2 = applyWireOpValid (WORedirect o2 n2) ws vw r2
            r2' = disjointOpPreservesReady (WORedirect o1 n1) (WORedirect o2 n2) ws vw r1 r2 disj
            r1' = disjointOpPreservesReady (WORedirect o2 n2) (WORedirect o1 n1) ws vw r2 r1 (disjointOpSym disj)
         in MkWireEqv
                ( \e ->
                    case decBool (eqEndpoint e o1) of
                        DBTrue eqEO1 -> case eqEndpointSound e o1 eqEO1 of
                            Refl ->
                                trans
                                    (applyWireOpPreservesNothing (WORedirect o2 n2) ws1 o1 vw1 r2' dOO dON (lookupRedirectOld o1 n1 ws vw r1))
                                    (sym (lookupRedirectOld o1 n1 ws2 vw2 r1'))
                        DBFalse eqEO1 ->
                            let nEO1 :: e :~: o1 -> Void
                                nEO1 Refl = case trans (sym eqEO1) (eqEndpointRefl e) of {}
                             in case decBool (eqEndpoint e o2) of
                                    DBTrue eqEO2 -> case eqEndpointSound e o2 eqEO2 of
                                        Refl ->
                                            trans
                                                (lookupRedirectOld o2 n2 ws1 vw1 r2')
                                                (sym (applyWireOpPreservesNothing (WORedirect o1 n1) ws2 o2 vw2 r1' (\z -> dOO (sym z)) (\z -> dNO (sym z)) (lookupRedirectOld o2 n2 ws vw r2)))
                                    DBFalse eqEO2 ->
                                        let nEO2 :: e :~: o2 -> Void
                                            nEO2 Refl = case trans (sym eqEO2) (eqEndpointRefl e) of {}
                                         in case decBool (eqEndpoint e n1) of
                                                DBTrue eqEN1 -> case eqEndpointSound e n1 eqEN1 of
                                                    Refl ->
                                                        let eqW1N1 = lookupRedirectNew o1 n1 ws r1
                                                         in case decMaybeEnd (lookupWire ws o1) of
                                                                DMENothing eqO1N ->
                                                                    let nHit :: lookupWire ws1 n1 :~: Just o2 -> Void
                                                                        nHit h = case trans (sym eqO1N) (trans (sym eqW1N1) h) of {}
                                                                        nHitO :: lookupWire ws o1 :~: Just o2 -> Void
                                                                        nHitO h = case trans (sym eqO1N) h of {}
                                                                     in trans
                                                                            (lookupRedirectMiss o2 n2 ws1 n1 vw1 dNO dNN nHit)
                                                                            (trans eqW1N1 (sym (trans (lookupRedirectNew o1 n1 ws2 r1') (lookupRedirectMiss o2 n2 ws o1 vw dOO dON nHitO))))
                                                                DMEJust (MkIsEndpoint p) eqO1P -> case decBool (eqEndpoint p o2) of
                                                                    DBTrue eqPO2 -> case eqEndpointSound p o2 eqPO2 of
                                                                        Refl ->
                                                                            trans
                                                                                (lookupRedirectHit o2 n2 ws1 n1 vw1 r2' (trans eqW1N1 eqO1P))
                                                                                (sym (trans (lookupRedirectNew o1 n1 ws2 r1') (lookupRedirectHit o2 n2 ws o1 vw r2 eqO1P)))
                                                                    DBFalse eqPO2 ->
                                                                        let nHitO :: lookupWire ws o1 :~: Just o2 -> Void
                                                                            nHitO h = case trans (sym eqO1P) h of
                                                                                Refl -> case trans (sym eqPO2) (eqEndpointRefl o2) of {}
                                                                            nHit :: lookupWire ws1 n1 :~: Just o2 -> Void
                                                                            nHit h = nHitO (trans (sym eqW1N1) h)
                                                                         in trans
                                                                                (lookupRedirectMiss o2 n2 ws1 n1 vw1 dNO dNN nHit)
                                                                                (trans eqW1N1 (sym (trans (lookupRedirectNew o1 n1 ws2 r1') (lookupRedirectMiss o2 n2 ws o1 vw dOO dON nHitO))))
                                                DBFalse eqEN1 ->
                                                    let nEN1 :: e :~: n1 -> Void
                                                        nEN1 Refl = case trans (sym eqEN1) (eqEndpointRefl e) of {}
                                                     in case decBool (eqEndpoint e n2) of
                                                            DBTrue eqEN2 -> case eqEndpointSound e n2 eqEN2 of
                                                                Refl ->
                                                                    let eqW2N2 = lookupRedirectNew o2 n2 ws r2
                                                                     in case decMaybeEnd (lookupWire ws o2) of
                                                                            DMENothing eqO2N ->
                                                                                let nHit :: lookupWire ws2 n2 :~: Just o1 -> Void
                                                                                    nHit h = case trans (sym eqO2N) (trans (sym eqW2N2) h) of {}
                                                                                    nHitO :: lookupWire ws o2 :~: Just o1 -> Void
                                                                                    nHitO h = case trans (sym eqO2N) h of {}
                                                                                 in trans
                                                                                        (lookupRedirectNew o2 n2 ws1 r2')
                                                                                        (trans (lookupRedirectMiss o1 n1 ws o2 vw (\z -> dOO (sym z)) (\z -> dNO (sym z)) nHitO) (sym (trans (lookupRedirectMiss o1 n1 ws2 n2 vw2 (\z -> dON (sym z)) (\z -> dNN (sym z)) nHit) eqW2N2)))
                                                                            DMEJust (MkIsEndpoint p) eqO2P -> case decBool (eqEndpoint p o1) of
                                                                                DBTrue eqPO1 -> case eqEndpointSound p o1 eqPO1 of
                                                                                    Refl ->
                                                                                        trans
                                                                                            (lookupRedirectNew o2 n2 ws1 r2')
                                                                                            (trans (lookupRedirectHit o1 n1 ws o2 vw r1 eqO2P) (sym (lookupRedirectHit o1 n1 ws2 n2 vw2 r1' (trans eqW2N2 eqO2P))))
                                                                                DBFalse eqPO1 ->
                                                                                    let nHitO :: lookupWire ws o2 :~: Just o1 -> Void
                                                                                        nHitO h = case trans (sym eqO2P) h of
                                                                                            Refl -> case trans (sym eqPO1) (eqEndpointRefl o1) of {}
                                                                                        nHit :: lookupWire ws2 n2 :~: Just o1 -> Void
                                                                                        nHit h = nHitO (trans (sym eqW2N2) h)
                                                                                     in trans
                                                                                            (lookupRedirectNew o2 n2 ws1 r2')
                                                                                            (trans (lookupRedirectMiss o1 n1 ws o2 vw (\z -> dOO (sym z)) (\z -> dNO (sym z)) nHitO) (sym (trans (lookupRedirectMiss o1 n1 ws2 n2 vw2 (\z -> dON (sym z)) (\z -> dNN (sym z)) nHit) eqW2N2)))
                                                            DBFalse eqEN2 ->
                                                                let nEN2 :: e :~: n2 -> Void
                                                                    nEN2 Refl = case trans (sym eqEN2) (eqEndpointRefl e) of {}
                                                                 in case decMaybeEnd (lookupWire ws e) of
                                                                        DMENothing eqWN ->
                                                                            let nH1 :: lookupWire ws e :~: Just o1 -> Void
                                                                                nH1 h = case trans (sym eqWN) h of {}
                                                                                nH2 :: lookupWire ws e :~: Just o2 -> Void
                                                                                nH2 h = case trans (sym eqWN) h of {}
                                                                                eq1 = trans (lookupRedirectMiss o1 n1 ws e vw nEO1 nEN1 nH1) eqWN
                                                                                eq2 = trans (lookupRedirectMiss o2 n2 ws e vw nEO2 nEN2 nH2) eqWN
                                                                                nH12 :: lookupWire ws1 e :~: Just o2 -> Void
                                                                                nH12 h = case trans (sym eq1) h of {}
                                                                                nH21 :: lookupWire ws2 e :~: Just o1 -> Void
                                                                                nH21 h = case trans (sym eq2) h of {}
                                                                             in trans
                                                                                    (lookupRedirectMiss o2 n2 ws1 e vw1 nEO2 nEN2 nH12)
                                                                                    (trans eq1 (sym (trans (lookupRedirectMiss o1 n1 ws2 e vw2 nEO1 nEN1 nH21) eq2)))
                                                                        DMEJust (MkIsEndpoint p) eqWP -> case decBool (eqEndpoint p o1) of
                                                                            DBTrue eqPO1 -> case eqEndpointSound p o1 eqPO1 of
                                                                                Refl ->
                                                                                    let nH2 :: lookupWire ws e :~: Just o2 -> Void
                                                                                        nH2 h = dOO (case trans (sym eqWP) h of Refl -> Refl)
                                                                                        eq1 = lookupRedirectHit o1 n1 ws e vw r1 eqWP
                                                                                        nH12 :: lookupWire ws1 e :~: Just o2 -> Void
                                                                                        nH12 h = dNO (case trans (sym eq1) h of Refl -> Refl)
                                                                                        eq2 = trans (lookupRedirectMiss o2 n2 ws e vw nEO2 nEN2 nH2) eqWP
                                                                                     in trans
                                                                                            (lookupRedirectMiss o2 n2 ws1 e vw1 nEO2 nEN2 nH12)
                                                                                            (trans eq1 (sym (lookupRedirectHit o1 n1 ws2 e vw2 r1' eq2)))
                                                                            DBFalse eqPO1 ->
                                                                                let nH1 :: lookupWire ws e :~: Just o1 -> Void
                                                                                    nH1 h = case trans (sym eqWP) h of
                                                                                        Refl -> case trans (sym eqPO1) (eqEndpointRefl o1) of {}
                                                                                 in case decBool (eqEndpoint p o2) of
                                                                                        DBTrue eqPO2 -> case eqEndpointSound p o2 eqPO2 of
                                                                                            Refl ->
                                                                                                let eq1 = trans (lookupRedirectMiss o1 n1 ws e vw nEO1 nEN1 nH1) eqWP
                                                                                                    eq2 = lookupRedirectHit o2 n2 ws e vw r2 eqWP
                                                                                                    nH21 :: lookupWire ws2 e :~: Just o1 -> Void
                                                                                                    nH21 h = dON (case trans (sym eq2) h of Refl -> Refl)
                                                                                                 in trans
                                                                                                        (lookupRedirectHit o2 n2 ws1 e vw1 r2' eq1)
                                                                                                        (sym (trans (lookupRedirectMiss o1 n1 ws2 e vw2 nEO1 nEN1 nH21) eq2))
                                                                                        DBFalse eqPO2 ->
                                                                                            let nH2 :: lookupWire ws e :~: Just o2 -> Void
                                                                                                nH2 h = case trans (sym eqWP) h of
                                                                                                    Refl -> case trans (sym eqPO2) (eqEndpointRefl o2) of {}
                                                                                                eq1 = lookupRedirectMiss o1 n1 ws e vw nEO1 nEN1 nH1
                                                                                                eq2 = lookupRedirectMiss o2 n2 ws e vw nEO2 nEN2 nH2
                                                                                                nH12 :: lookupWire ws1 e :~: Just o2 -> Void
                                                                                                nH12 h = nH2 (trans (sym eq1) h)
                                                                                                nH21 :: lookupWire ws2 e :~: Just o1 -> Void
                                                                                                nH21 h = nH1 (trans (sym eq2) h)
                                                                                             in trans
                                                                                                    (lookupRedirectMiss o2 n2 ws1 e vw1 nEO2 nEN2 nH12)
                                                                                                    (trans eq1 (sym (trans (lookupRedirectMiss o1 n1 ws2 e vw2 nEO1 nEN1 nH21) eq2)))
                )

-- | Helper: pointwise commutation of disjoint 'WORedirect' and 'WOSplice' via closed-form specs.
commuteRedirectSpliceStep ::
    foreach (old :: Endpoint) (new :: Endpoint) (a :: Endpoint) (b :: Endpoint) (ws :: WireStore) ->
    ValidWiring ws ->
    OpReady (WORedirect old new) ws ->
    OpReady (WOSplice a b) ws ->
    DisjointOp (WORedirect old new) (WOSplice a b) ->
    WireEqv
        (applyWireOp (WOSplice a b) (applyWireOp (WORedirect old new) ws))
        (applyWireOp (WORedirect old new) (applyWireOp (WOSplice a b) ws))
commuteRedirectSpliceStep old new a b ws vw r1 r2@(ORSplice neqAB) disj@(MkDisjointOp dOA dOB dNA dNB) =
    go (applyWireOp (WORedirect old new) ws) (applyWireOp (WOSplice a b) ws) Refl Refl
  where
    go ::
        foreach (ws1 :: WireStore) (ws2 :: WireStore) ->
        ws1 :~: applyWireOp (WORedirect old new) ws ->
        ws2 :~: applyWireOp (WOSplice a b) ws ->
        WireEqv (applyWireOp (WOSplice a b) ws1) (applyWireOp (WORedirect old new) ws2)
    go ws1 ws2 Refl Refl =
        let vw1 = applyWireOpValid (WORedirect old new) ws vw r1
            vw2 = applyWireOpValid (WOSplice a b) ws vw r2
            r2' = disjointOpPreservesReady (WORedirect old new) (WOSplice a b) ws vw r1 r2 disj
            r1' = disjointOpPreservesReady (WOSplice a b) (WORedirect old new) ws vw r2 r1 (disjointOpSym disj)
            -- Helper: evaluate @ws2 old@ against @applyWireOp (WOSplice a b) ws1@ at @new@.
            evalAtNew :: lookupWire (applyWireOp (WOSplice a b) ws1) new :~: lookupWire ws2 old
            evalAtNew =
                let eqW1N = lookupRedirectNew old new ws r1
                 in case decMaybeEnd (lookupWire ws old) of
                        DMENothing eqON ->
                            let n1A :: lookupWire ws1 new :~: Just a -> Void
                                n1A h = case trans (sym eqON) (trans (sym eqW1N) h) of {}
                                n1B :: lookupWire ws1 new :~: Just b -> Void
                                n1B h = case trans (sym eqON) (trans (sym eqW1N) h) of {}
                                n0A :: lookupWire ws old :~: Just a -> Void
                                n0A h = case trans (sym eqON) h of {}
                                n0B :: lookupWire ws old :~: Just b -> Void
                                n0B h = case trans (sym eqON) h of {}
                             in trans (lookupSpliceMiss a b ws1 new vw1 dNA dNB n1A n1B) (trans eqW1N (sym (lookupSpliceMiss a b ws old vw dOA dOB n0A n0B)))
                        DMEJust (MkIsEndpoint p) eqOP -> case decBool (eqEndpoint p a) of
                            DBTrue eqPA -> case eqEndpointSound p a eqPA of
                                Refl ->
                                    let nBHit :: lookupWire ws b :~: Just old -> Void
                                        nBHit h = neqAB (vwInj vw a b old (vwSym vw old a eqOP) h)
                                     in trans
                                            (lookupSpliceHitA a b ws1 new vw1 neqAB dNB (trans eqW1N eqOP))
                                            (trans (lookupRedirectMiss old new ws b vw (\z -> dOB (sym z)) (\z -> dNB (sym z)) nBHit) (sym (lookupSpliceHitA a b ws old vw neqAB dOB eqOP)))
                            DBFalse eqPA ->
                                let n0A :: lookupWire ws old :~: Just a -> Void
                                    n0A h = case trans (sym eqOP) h of
                                        Refl -> case trans (sym eqPA) (eqEndpointRefl a) of {}
                                    n1A :: lookupWire ws1 new :~: Just a -> Void
                                    n1A h = n0A (trans (sym eqW1N) h)
                                 in case decBool (eqEndpoint p b) of
                                        DBTrue eqPB -> case eqEndpointSound p b eqPB of
                                            Refl ->
                                                let nAHit :: lookupWire ws a :~: Just old -> Void
                                                    nAHit h = neqAB (vwInj vw a b old h (vwSym vw old b eqOP))
                                                 in trans
                                                        (lookupSpliceHitB a b ws1 new vw1 neqAB dNA (trans eqW1N eqOP))
                                                        (trans (lookupRedirectMiss old new ws a vw (\z -> dOA (sym z)) (\z -> dNA (sym z)) nAHit) (sym (lookupSpliceHitB a b ws old vw neqAB dOA eqOP)))
                                        DBFalse eqPB ->
                                            let n0B :: lookupWire ws old :~: Just b -> Void
                                                n0B h = case trans (sym eqOP) h of
                                                    Refl -> case trans (sym eqPB) (eqEndpointRefl b) of {}
                                                n1B :: lookupWire ws1 new :~: Just b -> Void
                                                n1B h = n0B (trans (sym eqW1N) h)
                                             in trans (lookupSpliceMiss a b ws1 new vw1 dNA dNB n1A n1B) (trans eqW1N (sym (lookupSpliceMiss a b ws old vw dOA dOB n0A n0B)))
            -- Helper: evaluate @lookupWire ws1 x@ vs @applyWireOp (WORedirect old new) ws2@ at any @e@ with @ws e == Just a@ or @Just b@.
            evalPartner ::
                foreach (k :: Endpoint) (other :: Endpoint) (e :: Endpoint) ->
                (k :~: old -> Void) ->
                (k :~: new -> Void) ->
                (e :~: old -> Void) ->
                (e :~: new -> Void) ->
                (e :~: other -> Void) ->
                lookupWire ws2 e :~: lookupWire ws k ->
                lookupWire (applyWireOp (WOSplice a b) ws1) e :~: lookupWire ws1 k ->
                lookupWire (applyWireOp (WOSplice a b) ws1) e :~: lookupWire (applyWireOp (WORedirect old new) ws2) e
            evalPartner k _ e nKO nKN nEO nEN _ eqL2 eqL1 =
                case decMaybeEnd (lookupWire ws k) of
                    DMENothing eqKN ->
                        let nHitK :: lookupWire ws k :~: Just old -> Void
                            nHitK h = case trans (sym eqKN) h of {}
                            nHitE :: lookupWire ws2 e :~: Just old -> Void
                            nHitE h = nHitK (trans (sym eqL2) h)
                         in trans eqL1 (trans (lookupRedirectMiss old new ws k vw nKO nKN nHitK) (sym (trans (lookupRedirectMiss old new ws2 e vw2 nEO nEN nHitE) eqL2)))
                    DMEJust (MkIsEndpoint q) eqKQ -> case decBool (eqEndpoint q old) of
                        DBTrue eqQO -> case eqEndpointSound q old eqQO of
                            Refl -> trans eqL1 (trans (lookupRedirectHit old new ws k vw r1 eqKQ) (sym (lookupRedirectHit old new ws2 e vw2 r1' (trans eqL2 eqKQ))))
                        DBFalse eqQO ->
                            let nHitK :: lookupWire ws k :~: Just old -> Void
                                nHitK h = case trans (sym eqKQ) h of
                                    Refl -> case trans (sym eqQO) (eqEndpointRefl old) of {}
                                nHitE :: lookupWire ws2 e :~: Just old -> Void
                                nHitE h = nHitK (trans (sym eqL2) h)
                             in trans eqL1 (trans (lookupRedirectMiss old new ws k vw nKO nKN nHitK) (sym (trans (lookupRedirectMiss old new ws2 e vw2 nEO nEN nHitE) eqL2)))
         in MkWireEqv
                ( \e ->
                    case decBool (eqEndpoint e old) of
                        DBTrue eqEO -> case eqEndpointSound e old eqEO of
                            Refl ->
                                trans
                                    (applyWireOpPreservesNothing (WOSplice a b) ws1 old vw1 r2' dOA dOB (lookupRedirectOld old new ws vw r1))
                                    (sym (lookupRedirectOld old new ws2 vw2 r1'))
                        DBFalse eqEO ->
                            let nEO :: e :~: old -> Void
                                nEO Refl = case trans (sym eqEO) (eqEndpointRefl e) of {}
                             in case decBool (eqEndpoint e new) of
                                    DBTrue eqEN -> case eqEndpointSound e new eqEN of
                                        Refl -> trans evalAtNew (sym (lookupRedirectNew old new ws2 r1'))
                                    DBFalse eqEN ->
                                        let nEN :: e :~: new -> Void
                                            nEN Refl = case trans (sym eqEN) (eqEndpointRefl e) of {}
                                         in case decBool (eqEndpoint e a) of
                                                DBTrue eqEA -> case eqEndpointSound e a eqEA of
                                                    Refl ->
                                                        trans
                                                            (lookupSpliceA a b ws1 vw1 neqAB)
                                                            (sym (applyWireOpPreservesNothing (WORedirect old new) ws2 a vw2 r1' (\z -> dOA (sym z)) (\z -> dNA (sym z)) (lookupSpliceA a b ws vw neqAB)))
                                                DBFalse eqEA ->
                                                    let nEA :: e :~: a -> Void
                                                        nEA Refl = case trans (sym eqEA) (eqEndpointRefl e) of {}
                                                     in case decBool (eqEndpoint e b) of
                                                            DBTrue eqEB -> case eqEndpointSound e b eqEB of
                                                                Refl ->
                                                                    trans
                                                                        (lookupSpliceB a b ws1 vw1 neqAB)
                                                                        (sym (applyWireOpPreservesNothing (WORedirect old new) ws2 b vw2 r1' (\z -> dOB (sym z)) (\z -> dNB (sym z)) (lookupSpliceB a b ws vw neqAB)))
                                                            DBFalse eqEB ->
                                                                let nEB :: e :~: b -> Void
                                                                    nEB Refl = case trans (sym eqEB) (eqEndpointRefl e) of {}
                                                                 in case decMaybeEnd (lookupWire ws e) of
                                                                        DMENothing eqWN ->
                                                                            let nHO :: lookupWire ws e :~: Just old -> Void
                                                                                nHO h = case trans (sym eqWN) h of {}
                                                                                nHA :: lookupWire ws e :~: Just a -> Void
                                                                                nHA h = case trans (sym eqWN) h of {}
                                                                                nHB :: lookupWire ws e :~: Just b -> Void
                                                                                nHB h = case trans (sym eqWN) h of {}
                                                                                eq1 = trans (lookupRedirectMiss old new ws e vw nEO nEN nHO) eqWN
                                                                                eq2 = trans (lookupSpliceMiss a b ws e vw nEA nEB nHA nHB) eqWN
                                                                                n1A :: lookupWire ws1 e :~: Just a -> Void
                                                                                n1A h = case trans (sym eq1) h of {}
                                                                                n1B :: lookupWire ws1 e :~: Just b -> Void
                                                                                n1B h = case trans (sym eq1) h of {}
                                                                                n2O :: lookupWire ws2 e :~: Just old -> Void
                                                                                n2O h = case trans (sym eq2) h of {}
                                                                             in trans (lookupSpliceMiss a b ws1 e vw1 nEA nEB n1A n1B) (trans eq1 (sym (trans (lookupRedirectMiss old new ws2 e vw2 nEO nEN n2O) eq2)))
                                                                        DMEJust (MkIsEndpoint p) eqWP -> case decBool (eqEndpoint p old) of
                                                                            DBTrue eqPO -> case eqEndpointSound p old eqPO of
                                                                                Refl ->
                                                                                    let nHA :: lookupWire ws e :~: Just a -> Void
                                                                                        nHA h = dOA (case trans (sym eqWP) h of Refl -> Refl)
                                                                                        nHB :: lookupWire ws e :~: Just b -> Void
                                                                                        nHB h = dOB (case trans (sym eqWP) h of Refl -> Refl)
                                                                                        eq1 = lookupRedirectHit old new ws e vw r1 eqWP
                                                                                        n1A :: lookupWire ws1 e :~: Just a -> Void
                                                                                        n1A h = dNA (case trans (sym eq1) h of Refl -> Refl)
                                                                                        n1B :: lookupWire ws1 e :~: Just b -> Void
                                                                                        n1B h = dNB (case trans (sym eq1) h of Refl -> Refl)
                                                                                        eq2 = trans (lookupSpliceMiss a b ws e vw nEA nEB nHA nHB) eqWP
                                                                                     in trans (lookupSpliceMiss a b ws1 e vw1 nEA nEB n1A n1B) (trans eq1 (sym (lookupRedirectHit old new ws2 e vw2 r1' eq2)))
                                                                            DBFalse eqPO ->
                                                                                let nHO :: lookupWire ws e :~: Just old -> Void
                                                                                    nHO h = case trans (sym eqWP) h of
                                                                                        Refl -> case trans (sym eqPO) (eqEndpointRefl old) of {}
                                                                                    eq1E = trans (lookupRedirectMiss old new ws e vw nEO nEN nHO) eqWP
                                                                                 in case decBool (eqEndpoint p a) of
                                                                                        DBTrue eqPA -> case eqEndpointSound p a eqPA of
                                                                                            Refl ->
                                                                                                evalPartner
                                                                                                    b
                                                                                                    a
                                                                                                    e
                                                                                                    (\z -> dOB (sym z))
                                                                                                    (\z -> dNB (sym z))
                                                                                                    nEO
                                                                                                    nEN
                                                                                                    nEA
                                                                                                    (lookupSpliceHitA a b ws e vw neqAB nEB eqWP)
                                                                                                    (lookupSpliceHitA a b ws1 e vw1 neqAB nEB eq1E)
                                                                                        DBFalse eqPA ->
                                                                                            let nHA :: lookupWire ws e :~: Just a -> Void
                                                                                                nHA h = case trans (sym eqWP) h of
                                                                                                    Refl -> case trans (sym eqPA) (eqEndpointRefl a) of {}
                                                                                             in case decBool (eqEndpoint p b) of
                                                                                                    DBTrue eqPB -> case eqEndpointSound p b eqPB of
                                                                                                        Refl ->
                                                                                                            evalPartner
                                                                                                                a
                                                                                                                b
                                                                                                                e
                                                                                                                (\z -> dOA (sym z))
                                                                                                                (\z -> dNA (sym z))
                                                                                                                nEO
                                                                                                                nEN
                                                                                                                nEB
                                                                                                                (lookupSpliceHitB a b ws e vw neqAB nEA eqWP)
                                                                                                                (lookupSpliceHitB a b ws1 e vw1 neqAB nEA eq1E)
                                                                                                    DBFalse eqPB ->
                                                                                                        let nHB :: lookupWire ws e :~: Just b -> Void
                                                                                                            nHB h = case trans (sym eqWP) h of
                                                                                                                Refl -> case trans (sym eqPB) (eqEndpointRefl b) of {}
                                                                                                            n1A :: lookupWire ws1 e :~: Just a -> Void
                                                                                                            n1A h = nHA (trans (sym (lookupRedirectMiss old new ws e vw nEO nEN nHO)) h)
                                                                                                            n1B :: lookupWire ws1 e :~: Just b -> Void
                                                                                                            n1B h = nHB (trans (sym (lookupRedirectMiss old new ws e vw nEO nEN nHO)) h)
                                                                                                            eq2 = lookupSpliceMiss a b ws e vw nEA nEB nHA nHB
                                                                                                            n2O :: lookupWire ws2 e :~: Just old -> Void
                                                                                                            n2O h = nHO (trans (sym eq2) h)
                                                                                                         in trans
                                                                                                                (lookupSpliceMiss a b ws1 e vw1 nEA nEB n1A n1B)
                                                                                                                (trans (lookupRedirectMiss old new ws e vw nEO nEN nHO) (sym (trans (lookupRedirectMiss old new ws2 e vw2 nEO nEN n2O) eq2)))
                )

-- | Helper: pointwise commutation of two disjoint 'WOSplice' ops (including chains and 4-cycles).
commuteSpliceSpliceStep ::
    foreach (a1 :: Endpoint) (b1 :: Endpoint) (a2 :: Endpoint) (b2 :: Endpoint) (ws :: WireStore) ->
    ValidWiring ws ->
    OpReady (WOSplice a1 b1) ws ->
    OpReady (WOSplice a2 b2) ws ->
    DisjointOp (WOSplice a1 b1) (WOSplice a2 b2) ->
    WireEqv
        (applyWireOp (WOSplice a2 b2) (applyWireOp (WOSplice a1 b1) ws))
        (applyWireOp (WOSplice a1 b1) (applyWireOp (WOSplice a2 b2) ws))
commuteSpliceSpliceStep a1 b1 a2 b2 ws vw r1@(ORSplice neq1) r2@(ORSplice neq2) disj@(MkDisjointOp d11 d12 d21 d22) =
    go (applyWireOp (WOSplice a1 b1) ws) (applyWireOp (WOSplice a2 b2) ws) Refl Refl
  where
    go ::
        foreach (ws1 :: WireStore) (ws2 :: WireStore) ->
        ws1 :~: applyWireOp (WOSplice a1 b1) ws ->
        ws2 :~: applyWireOp (WOSplice a2 b2) ws ->
        WireEqv (applyWireOp (WOSplice a2 b2) ws1) (applyWireOp (WOSplice a1 b1) ws2)
    go ws1 ws2 Refl Refl =
        let vw1 = applyWireOpValid (WOSplice a1 b1) ws vw r1
            vw2 = applyWireOpValid (WOSplice a2 b2) ws vw r2
            r2' = disjointOpPreservesReady (WOSplice a1 b1) (WOSplice a2 b2) ws vw r1 r2 disj
            r1' = disjointOpPreservesReady (WOSplice a2 b2) (WOSplice a1 b1) ws vw r2 r1 (disjointOpSym disj)
            evalBridge ::
                foreach (e :: Endpoint) (k :: Endpoint) ->
                (e :~: a2 -> Void) ->
                (e :~: b2 -> Void) ->
                (k :~: a2 -> Void) ->
                (k :~: b2 -> Void) ->
                (lookupWire ws b2 :~: Just a1 -> lookupWire ws k :~: Just a2 -> Void) ->
                (lookupWire ws b2 :~: Just b1 -> lookupWire ws k :~: Just a2 -> Void) ->
                (lookupWire ws a2 :~: Just a1 -> lookupWire ws k :~: Just b2 -> Void) ->
                (lookupWire ws a2 :~: Just b1 -> lookupWire ws k :~: Just b2 -> Void) ->
                lookupWire ws1 e :~: lookupWire ws k ->
                lookupWire (applyWireOp (WOSplice a1 b1) ws2) e :~: lookupWire ws2 k ->
                lookupWire (applyWireOp (WOSplice a2 b2) ws1) e :~: lookupWire (applyWireOp (WOSplice a1 b1) ws2) e
            evalBridge e k nEA2 nEB2 nKA2 nKB2 nB2A1 nB2B1 nA2A1 nA2B1 eq1 eq2 =
                case decMaybeEnd (lookupWire ws k) of
                    DMENothing eqKN ->
                        let n1A2 :: lookupWire ws1 e :~: Just a2 -> Void
                            n1A2 h = case trans (sym eqKN) (trans (sym eq1) h) of {}
                            n1B2 :: lookupWire ws1 e :~: Just b2 -> Void
                            n1B2 h = case trans (sym eqKN) (trans (sym eq1) h) of {}
                            n0A2 :: lookupWire ws k :~: Just a2 -> Void
                            n0A2 h = case trans (sym eqKN) h of {}
                            n0B2 :: lookupWire ws k :~: Just b2 -> Void
                            n0B2 h = case trans (sym eqKN) h of {}
                         in trans (lookupSpliceMiss a2 b2 ws1 e vw1 nEA2 nEB2 n1A2 n1B2) (trans eq1 (sym (trans eq2 (lookupSpliceMiss a2 b2 ws k vw nKA2 nKB2 n0A2 n0B2))))
                    DMEJust (MkIsEndpoint q) eqKQ -> case decBool (eqEndpoint q a2) of
                        DBTrue eqQA2 -> case eqEndpointSound q a2 eqQA2 of
                            Refl ->
                                trans
                                    (lookupSpliceHitA a2 b2 ws1 e vw1 neq2 nEB2 (trans eq1 eqKQ))
                                    ( trans
                                        (lookupSpliceMiss a1 b1 ws b2 vw (\z -> d12 (sym z)) (\z -> d22 (sym z)) (\h -> nB2A1 h eqKQ) (\h -> nB2B1 h eqKQ))
                                        (sym (trans eq2 (lookupSpliceHitA a2 b2 ws k vw neq2 nKB2 eqKQ)))
                                    )
                        DBFalse eqQA2 ->
                            let n0A2 :: lookupWire ws k :~: Just a2 -> Void
                                n0A2 h = case trans (sym eqKQ) h of
                                    Refl -> case trans (sym eqQA2) (eqEndpointRefl a2) of {}
                                n1A2 :: lookupWire ws1 e :~: Just a2 -> Void
                                n1A2 h = n0A2 (trans (sym eq1) h)
                             in case decBool (eqEndpoint q b2) of
                                    DBTrue eqQB2 -> case eqEndpointSound q b2 eqQB2 of
                                        Refl ->
                                            trans
                                                (lookupSpliceHitB a2 b2 ws1 e vw1 neq2 nEA2 (trans eq1 eqKQ))
                                                ( trans
                                                    (lookupSpliceMiss a1 b1 ws a2 vw (\z -> d11 (sym z)) (\z -> d21 (sym z)) (\h -> nA2A1 h eqKQ) (\h -> nA2B1 h eqKQ))
                                                    (sym (trans eq2 (lookupSpliceHitB a2 b2 ws k vw neq2 nKA2 eqKQ)))
                                                )
                                    DBFalse eqQB2 ->
                                        let n0B2 :: lookupWire ws k :~: Just b2 -> Void
                                            n0B2 h = case trans (sym eqKQ) h of
                                                Refl -> case trans (sym eqQB2) (eqEndpointRefl b2) of {}
                                            n1B2 :: lookupWire ws1 e :~: Just b2 -> Void
                                            n1B2 h = n0B2 (trans (sym eq1) h)
                                         in trans (lookupSpliceMiss a2 b2 ws1 e vw1 nEA2 nEB2 n1A2 n1B2) (trans eq1 (sym (trans eq2 (lookupSpliceMiss a2 b2 ws k vw nKA2 nKB2 n0A2 n0B2))))
            evalBridge2 ::
                foreach (e :: Endpoint) (k :: Endpoint) ->
                (e :~: a1 -> Void) ->
                (e :~: b1 -> Void) ->
                (k :~: a1 -> Void) ->
                (k :~: b1 -> Void) ->
                (lookupWire ws b1 :~: Just a2 -> lookupWire ws k :~: Just a1 -> Void) ->
                (lookupWire ws b1 :~: Just b2 -> lookupWire ws k :~: Just a1 -> Void) ->
                (lookupWire ws a1 :~: Just a2 -> lookupWire ws k :~: Just b1 -> Void) ->
                (lookupWire ws a1 :~: Just b2 -> lookupWire ws k :~: Just b1 -> Void) ->
                lookupWire ws2 e :~: lookupWire ws k ->
                lookupWire (applyWireOp (WOSplice a2 b2) ws1) e :~: lookupWire ws1 k ->
                lookupWire (applyWireOp (WOSplice a2 b2) ws1) e :~: lookupWire (applyWireOp (WOSplice a1 b1) ws2) e
            evalBridge2 e k nEA1 nEB1 nKA1 nKB1 nB1A2 nB1B2 nA1A2 nA1B2 eq2 eq1 =
                case decMaybeEnd (lookupWire ws k) of
                    DMENothing eqKN ->
                        let n2A1 :: lookupWire ws2 e :~: Just a1 -> Void
                            n2A1 h = case trans (sym eqKN) (trans (sym eq2) h) of {}
                            n2B1 :: lookupWire ws2 e :~: Just b1 -> Void
                            n2B1 h = case trans (sym eqKN) (trans (sym eq2) h) of {}
                            n0A1 :: lookupWire ws k :~: Just a1 -> Void
                            n0A1 h = case trans (sym eqKN) h of {}
                            n0B1 :: lookupWire ws k :~: Just b1 -> Void
                            n0B1 h = case trans (sym eqKN) h of {}
                         in trans eq1 (trans (lookupSpliceMiss a1 b1 ws k vw nKA1 nKB1 n0A1 n0B1) (sym (trans (lookupSpliceMiss a1 b1 ws2 e vw2 nEA1 nEB1 n2A1 n2B1) eq2)))
                    DMEJust (MkIsEndpoint q) eqKQ -> case decBool (eqEndpoint q a1) of
                        DBTrue eqQA1 -> case eqEndpointSound q a1 eqQA1 of
                            Refl ->
                                trans
                                    eq1
                                    ( trans
                                        (lookupSpliceHitA a1 b1 ws k vw neq1 nKB1 eqKQ)
                                        ( sym
                                            ( trans
                                                (lookupSpliceHitA a1 b1 ws2 e vw2 neq1 nEB1 (trans eq2 eqKQ))
                                                (lookupSpliceMiss a2 b2 ws b1 vw d21 d22 (\h -> nB1A2 h eqKQ) (\h -> nB1B2 h eqKQ))
                                            )
                                        )
                                    )
                        DBFalse eqQA1 ->
                            let n0A1 :: lookupWire ws k :~: Just a1 -> Void
                                n0A1 h = case trans (sym eqKQ) h of
                                    Refl -> case trans (sym eqQA1) (eqEndpointRefl a1) of {}
                                n2A1 :: lookupWire ws2 e :~: Just a1 -> Void
                                n2A1 h = n0A1 (trans (sym eq2) h)
                             in case decBool (eqEndpoint q b1) of
                                    DBTrue eqQB1 -> case eqEndpointSound q b1 eqQB1 of
                                        Refl ->
                                            trans
                                                eq1
                                                ( trans
                                                    (lookupSpliceHitB a1 b1 ws k vw neq1 nKA1 eqKQ)
                                                    ( sym
                                                        ( trans
                                                            (lookupSpliceHitB a1 b1 ws2 e vw2 neq1 nEA1 (trans eq2 eqKQ))
                                                            (lookupSpliceMiss a2 b2 ws a1 vw d11 d12 (\h -> nA1A2 h eqKQ) (\h -> nA1B2 h eqKQ))
                                                        )
                                                    )
                                                )
                                    DBFalse eqQB1 ->
                                        let n0B1 :: lookupWire ws k :~: Just b1 -> Void
                                            n0B1 h = case trans (sym eqKQ) h of
                                                Refl -> case trans (sym eqQB1) (eqEndpointRefl b1) of {}
                                            n2B1 :: lookupWire ws2 e :~: Just b1 -> Void
                                            n2B1 h = n0B1 (trans (sym eq2) h)
                                         in trans eq1 (trans (lookupSpliceMiss a1 b1 ws k vw nKA1 nKB1 n0A1 n0B1) (sym (trans (lookupSpliceMiss a1 b1 ws2 e vw2 nEA1 nEB1 n2A1 n2B1) eq2)))
         in MkWireEqv
                ( \e ->
                    case decBool (eqEndpoint e a1) of
                        DBTrue eqEA1 -> case eqEndpointSound e a1 eqEA1 of
                            Refl ->
                                trans
                                    (applyWireOpPreservesNothing (WOSplice a2 b2) ws1 a1 vw1 r2' d11 d12 (lookupSpliceA a1 b1 ws vw neq1))
                                    (sym (lookupSpliceA a1 b1 ws2 vw2 neq1))
                        DBFalse eqEA1 ->
                            let nEA1 :: e :~: a1 -> Void
                                nEA1 Refl = case trans (sym eqEA1) (eqEndpointRefl e) of {}
                             in case decBool (eqEndpoint e b1) of
                                    DBTrue eqEB1 -> case eqEndpointSound e b1 eqEB1 of
                                        Refl ->
                                            trans
                                                (applyWireOpPreservesNothing (WOSplice a2 b2) ws1 b1 vw1 r2' d21 d22 (lookupSpliceB a1 b1 ws vw neq1))
                                                (sym (lookupSpliceB a1 b1 ws2 vw2 neq1))
                                    DBFalse eqEB1 ->
                                        let nEB1 :: e :~: b1 -> Void
                                            nEB1 Refl = case trans (sym eqEB1) (eqEndpointRefl e) of {}
                                         in case decBool (eqEndpoint e a2) of
                                                DBTrue eqEA2 -> case eqEndpointSound e a2 eqEA2 of
                                                    Refl ->
                                                        trans
                                                            (lookupSpliceA a2 b2 ws1 vw1 neq2)
                                                            (sym (applyWireOpPreservesNothing (WOSplice a1 b1) ws2 a2 vw2 r1' (\z -> d11 (sym z)) (\z -> d21 (sym z)) (lookupSpliceA a2 b2 ws vw neq2)))
                                                DBFalse eqEA2 ->
                                                    let nEA2 :: e :~: a2 -> Void
                                                        nEA2 Refl = case trans (sym eqEA2) (eqEndpointRefl e) of {}
                                                     in case decBool (eqEndpoint e b2) of
                                                            DBTrue eqEB2 -> case eqEndpointSound e b2 eqEB2 of
                                                                Refl ->
                                                                    trans
                                                                        (lookupSpliceB a2 b2 ws1 vw1 neq2)
                                                                        (sym (applyWireOpPreservesNothing (WOSplice a1 b1) ws2 b2 vw2 r1' (\z -> d12 (sym z)) (\z -> d22 (sym z)) (lookupSpliceB a2 b2 ws vw neq2)))
                                                            DBFalse eqEB2 ->
                                                                let nEB2 :: e :~: b2 -> Void
                                                                    nEB2 Refl = case trans (sym eqEB2) (eqEndpointRefl e) of {}
                                                                 in case decMaybeEnd (lookupWire ws e) of
                                                                        DMENothing eqWN ->
                                                                            let n0A1 :: lookupWire ws e :~: Just a1 -> Void
                                                                                n0A1 h = case trans (sym eqWN) h of {}
                                                                                n0B1 :: lookupWire ws e :~: Just b1 -> Void
                                                                                n0B1 h = case trans (sym eqWN) h of {}
                                                                                n0A2 :: lookupWire ws e :~: Just a2 -> Void
                                                                                n0A2 h = case trans (sym eqWN) h of {}
                                                                                n0B2 :: lookupWire ws e :~: Just b2 -> Void
                                                                                n0B2 h = case trans (sym eqWN) h of {}
                                                                                eq1 = trans (lookupSpliceMiss a1 b1 ws e vw nEA1 nEB1 n0A1 n0B1) eqWN
                                                                                eq2 = trans (lookupSpliceMiss a2 b2 ws e vw nEA2 nEB2 n0A2 n0B2) eqWN
                                                                                n1A2 :: lookupWire ws1 e :~: Just a2 -> Void
                                                                                n1A2 h = case trans (sym eq1) h of {}
                                                                                n1B2 :: lookupWire ws1 e :~: Just b2 -> Void
                                                                                n1B2 h = case trans (sym eq1) h of {}
                                                                                n2A1 :: lookupWire ws2 e :~: Just a1 -> Void
                                                                                n2A1 h = case trans (sym eq2) h of {}
                                                                                n2B1 :: lookupWire ws2 e :~: Just b1 -> Void
                                                                                n2B1 h = case trans (sym eq2) h of {}
                                                                             in trans (lookupSpliceMiss a2 b2 ws1 e vw1 nEA2 nEB2 n1A2 n1B2) (trans eq1 (sym (trans (lookupSpliceMiss a1 b1 ws2 e vw2 nEA1 nEB1 n2A1 n2B1) eq2)))
                                                                        DMEJust (MkIsEndpoint p) eqWP -> case decBool (eqEndpoint p a1) of
                                                                            DBTrue eqPA1 -> case eqEndpointSound p a1 eqPA1 of
                                                                                Refl ->
                                                                                    let n0A2 :: lookupWire ws e :~: Just a2 -> Void
                                                                                        n0A2 h = d11 (case trans (sym eqWP) h of Refl -> Refl)
                                                                                        n0B2 :: lookupWire ws e :~: Just b2 -> Void
                                                                                        n0B2 h = d12 (case trans (sym eqWP) h of Refl -> Refl)
                                                                                        eq2E = trans (lookupSpliceMiss a2 b2 ws e vw nEA2 nEB2 n0A2 n0B2) eqWP
                                                                                     in evalBridge
                                                                                            e
                                                                                            b1
                                                                                            nEA2
                                                                                            nEB2
                                                                                            d21
                                                                                            d22
                                                                                            (\h _ -> nEB2 (vwInj vw e b2 a1 eqWP h))
                                                                                            (\h eqB1A2 -> neq2 (vwInj vw a2 b2 b1 (vwSym vw b1 a2 eqB1A2) h))
                                                                                            (\h _ -> nEA2 (vwInj vw e a2 a1 eqWP h))
                                                                                            (\h eqB1B2 -> neq2 (vwInj vw a2 b2 b1 h (vwSym vw b1 b2 eqB1B2)))
                                                                                            (lookupSpliceHitA a1 b1 ws e vw neq1 nEB1 eqWP)
                                                                                            (lookupSpliceHitA a1 b1 ws2 e vw2 neq1 nEB1 eq2E)
                                                                            DBFalse eqPA1 ->
                                                                                let n0A1 :: lookupWire ws e :~: Just a1 -> Void
                                                                                    n0A1 h = case trans (sym eqWP) h of
                                                                                        Refl -> case trans (sym eqPA1) (eqEndpointRefl a1) of {}
                                                                                 in case decBool (eqEndpoint p b1) of
                                                                                        DBTrue eqPB1 -> case eqEndpointSound p b1 eqPB1 of
                                                                                            Refl ->
                                                                                                let n0A2 :: lookupWire ws e :~: Just a2 -> Void
                                                                                                    n0A2 h = d21 (case trans (sym eqWP) h of Refl -> Refl)
                                                                                                    n0B2 :: lookupWire ws e :~: Just b2 -> Void
                                                                                                    n0B2 h = d22 (case trans (sym eqWP) h of Refl -> Refl)
                                                                                                    eq2E = trans (lookupSpliceMiss a2 b2 ws e vw nEA2 nEB2 n0A2 n0B2) eqWP
                                                                                                 in evalBridge
                                                                                                        e
                                                                                                        a1
                                                                                                        nEA2
                                                                                                        nEB2
                                                                                                        d11
                                                                                                        d12
                                                                                                        (\h eqA1A2 -> neq2 (vwInj vw a2 b2 a1 (vwSym vw a1 a2 eqA1A2) h))
                                                                                                        (\h _ -> nEB2 (vwInj vw e b2 b1 eqWP h))
                                                                                                        (\h eqA1B2 -> neq2 (vwInj vw a2 b2 a1 h (vwSym vw a1 b2 eqA1B2)))
                                                                                                        (\h _ -> nEA2 (vwInj vw e a2 b1 eqWP h))
                                                                                                        (lookupSpliceHitB a1 b1 ws e vw neq1 nEA1 eqWP)
                                                                                                        (lookupSpliceHitB a1 b1 ws2 e vw2 neq1 nEA1 eq2E)
                                                                                        DBFalse eqPB1 ->
                                                                                            let n0B1 :: lookupWire ws e :~: Just b1 -> Void
                                                                                                n0B1 h = case trans (sym eqWP) h of
                                                                                                    Refl -> case trans (sym eqPB1) (eqEndpointRefl b1) of {}
                                                                                                eq1E = trans (lookupSpliceMiss a1 b1 ws e vw nEA1 nEB1 n0A1 n0B1) eqWP
                                                                                             in case decBool (eqEndpoint p a2) of
                                                                                                    DBTrue eqPA2 -> case eqEndpointSound p a2 eqPA2 of
                                                                                                        Refl ->
                                                                                                            evalBridge2
                                                                                                                e
                                                                                                                b2
                                                                                                                nEA1
                                                                                                                nEB1
                                                                                                                (\z -> d12 (sym z))
                                                                                                                (\z -> d22 (sym z))
                                                                                                                (\h _ -> nEB1 (vwInj vw e b1 a2 eqWP h))
                                                                                                                (\h eqB2A1 -> neq1 (vwInj vw a1 b1 b2 (vwSym vw b2 a1 eqB2A1) h))
                                                                                                                (\h _ -> nEA1 (vwInj vw e a1 a2 eqWP h))
                                                                                                                (\h eqB2B1 -> neq1 (vwInj vw a1 b1 b2 h (vwSym vw b2 b1 eqB2B1)))
                                                                                                                (lookupSpliceHitA a2 b2 ws e vw neq2 nEB2 eqWP)
                                                                                                                (lookupSpliceHitA a2 b2 ws1 e vw1 neq2 nEB2 eq1E)
                                                                                                    DBFalse eqPA2 ->
                                                                                                        let n0A2 :: lookupWire ws e :~: Just a2 -> Void
                                                                                                            n0A2 h = case trans (sym eqWP) h of
                                                                                                                Refl -> case trans (sym eqPA2) (eqEndpointRefl a2) of {}
                                                                                                         in case decBool (eqEndpoint p b2) of
                                                                                                                DBTrue eqPB2 -> case eqEndpointSound p b2 eqPB2 of
                                                                                                                    Refl ->
                                                                                                                        evalBridge2
                                                                                                                            e
                                                                                                                            a2
                                                                                                                            nEA1
                                                                                                                            nEB1
                                                                                                                            (\z -> d11 (sym z))
                                                                                                                            (\z -> d21 (sym z))
                                                                                                                            (\h eqA2A1 -> neq1 (vwInj vw a1 b1 a2 (vwSym vw a2 a1 eqA2A1) h))
                                                                                                                            (\h _ -> nEB1 (vwInj vw e b1 b2 eqWP h))
                                                                                                                            (\h eqA2B1 -> neq1 (vwInj vw a1 b1 a2 h (vwSym vw a2 b1 eqA2B1)))
                                                                                                                            (\h _ -> nEA1 (vwInj vw e a1 b2 eqWP h))
                                                                                                                            (lookupSpliceHitB a2 b2 ws e vw neq2 nEA2 eqWP)
                                                                                                                            (lookupSpliceHitB a2 b2 ws1 e vw1 neq2 nEA2 eq1E)
                                                                                                                DBFalse eqPB2 ->
                                                                                                                    let n0B2 :: lookupWire ws e :~: Just b2 -> Void
                                                                                                                        n0B2 h = case trans (sym eqWP) h of
                                                                                                                            Refl -> case trans (sym eqPB2) (eqEndpointRefl b2) of {}
                                                                                                                        eq2E = lookupSpliceMiss a2 b2 ws e vw nEA2 nEB2 n0A2 n0B2
                                                                                                                        n1A2 :: lookupWire ws1 e :~: Just a2 -> Void
                                                                                                                        n1A2 h = n0A2 (trans (sym (lookupSpliceMiss a1 b1 ws e vw nEA1 nEB1 n0A1 n0B1)) h)
                                                                                                                        n1B2 :: lookupWire ws1 e :~: Just b2 -> Void
                                                                                                                        n1B2 h = n0B2 (trans (sym (lookupSpliceMiss a1 b1 ws e vw nEA1 nEB1 n0A1 n0B1)) h)
                                                                                                                        n2A1 :: lookupWire ws2 e :~: Just a1 -> Void
                                                                                                                        n2A1 h = n0A1 (trans (sym eq2E) h)
                                                                                                                        n2B1 :: lookupWire ws2 e :~: Just b1 -> Void
                                                                                                                        n2B1 h = n0B1 (trans (sym eq2E) h)
                                                                                                                     in trans
                                                                                                                            (lookupSpliceMiss a2 b2 ws1 e vw1 nEA2 nEB2 n1A2 n1B2)
                                                                                                                            (trans (lookupSpliceMiss a1 b1 ws e vw nEA1 nEB1 n0A1 n0B1) (sym (trans (lookupSpliceMiss a1 b1 ws2 e vw2 nEA1 nEB1 n2A1 n2B1) eq2E)))
                )

-- | Any two disjoint ready 'WireOp's commute pointwise on a 'ValidWiring'.
wireOpCommutes ::
    foreach (op1 :: WireOp) (op2 :: WireOp) (ws :: WireStore) ->
    ValidWiring ws ->
    OpReady op1 ws ->
    OpReady op2 ws ->
    DisjointOp op1 op2 ->
    WireEqv (applyWireOp op2 (applyWireOp op1 ws)) (applyWireOp op1 (applyWireOp op2 ws))
wireOpCommutes (WODisconnect a b) op2 ws vw r1 r2 disj =
    commuteDisconnectStep a b op2 ws vw r1 r2 disj
wireOpCommutes (WOConnectFresh a b) op2 ws vw r1 r2 disj =
    commuteConnectFreshStep a b op2 ws vw r1 r2 disj
wireOpCommutes (WORedirect o1 n1) (WODisconnect a b) ws vw r1 r2 disj =
    wireEqvSym (commuteDisconnectStep a b (WORedirect o1 n1) ws vw r2 r1 (disjointOpSym disj))
wireOpCommutes (WORedirect o1 n1) (WOConnectFresh a b) ws vw r1 r2 disj =
    wireEqvSym (commuteConnectFreshStep a b (WORedirect o1 n1) ws vw r2 r1 (disjointOpSym disj))
wireOpCommutes (WORedirect o1 n1) (WORedirect o2 n2) ws vw r1 r2 disj =
    commuteRedirectRedirectStep o1 n1 o2 n2 ws vw r1 r2 disj
wireOpCommutes (WORedirect old new) (WOSplice a b) ws vw r1 r2 disj =
    commuteRedirectSpliceStep old new a b ws vw r1 r2 disj
wireOpCommutes (WOSplice a b) (WODisconnect c d) ws vw r1 r2 disj =
    wireEqvSym (commuteDisconnectStep c d (WOSplice a b) ws vw r2 r1 (disjointOpSym disj))
wireOpCommutes (WOSplice a b) (WOConnectFresh c d) ws vw r1 r2 disj =
    wireEqvSym (commuteConnectFreshStep c d (WOSplice a b) ws vw r2 r1 (disjointOpSym disj))
wireOpCommutes (WOSplice a b) (WORedirect old new) ws vw r1 r2 disj =
    wireEqvSym (commuteRedirectSpliceStep old new a b ws vw r2 r1 (disjointOpSym disj))
wireOpCommutes (WOSplice a1 b1) (WOSplice a2 b2) ws vw r1 r2 disj =
    commuteSpliceSpliceStep a1 b1 a2 b2 ws vw r1 r2 disj

-- | Sequential readiness of a 'List WireOp' on a 'WireStore'.
type OpsReady :: List WireOp -> WireStore -> Type
data OpsReady ops ws where
    OpsRNil :: forall {ws :: WireStore}. OpsReady [] ws
    OpsRCons ::
        forall {op :: WireOp} {rest :: List WireOp} {ws :: WireStore}.
        OpReady op ws ->
        OpsReady rest (applyWireOp op ws) ->
        OpsReady (op : rest) ws

-- | Witness that a single 'WireOp' is disjoint from every op in a list.
type OpDisjointFromList :: WireOp -> List WireOp -> Type
data OpDisjointFromList op ops where
    ODLNil :: forall {op :: WireOp}. OpDisjointFromList op []
    ODLCons ::
        forall {op :: WireOp} {op2 :: WireOp} {rest :: List WireOp}.
        DisjointOp op op2 ->
        OpDisjointFromList op rest ->
        OpDisjointFromList op (op2 : rest)

-- | Witness that every op in @ops1@ is disjoint from every op in @ops2@.
type DisjointOps :: List WireOp -> List WireOp -> Type
data DisjointOps ops1 ops2 where
    DONil :: forall {ops2 :: List WireOp}. DisjointOps [] ops2
    DOCons ::
        forall {op1 :: WireOp} {rest :: List WireOp} {ops2 :: List WireOp}.
        OpDisjointFromList op1 ops2 ->
        DisjointOps rest ops2 ->
        DisjointOps (op1 : rest) ops2

-- | Transport 'OpsReady' across 'WireEqv'.
opsReadyCong ::
    foreach (ops :: List WireOp) (ws1 :: WireStore) (ws2 :: WireStore) ->
    WireEqv ws1 ws2 ->
    OpsReady ops ws1 ->
    OpsReady ops ws2
opsReadyCong [] _ _ _ OpsRNil = OpsRNil
opsReadyCong (op : rest) ws1 ws2 eqv (OpsRCons r1 rRest) =
    OpsRCons (opReadyCong op eqv r1) (opsReadyCong rest (applyWireOp op ws1) (applyWireOp op ws2) (applyWireOpCong op ws1 ws2 eqv) rRest)

-- | Transport 'OpReady' across 'WireEqv'.
opReadyCong ::
    foreach (op :: WireOp) ->
    forall {ws1 :: WireStore} {ws2 :: WireStore}.
    WireEqv ws1 ws2 ->
    OpReady op ws1 ->
    OpReady op ws2
opReadyCong (WODisconnect a _) (MkWireEqv f) (ORDisconnect neq eq) = ORDisconnect neq (trans (sym (f a)) eq)
opReadyCong (WOConnectFresh a b) (MkWireEqv f) (ORConnectFresh neq eqA eqB) =
    ORConnectFresh neq (trans (sym (f a)) eqA) (trans (sym (f b)) eqB)
opReadyCong (WORedirect _ new) (MkWireEqv f) (ORRedirect neq eqN) =
    ORRedirect neq (trans (sym (f new)) eqN)
opReadyCong (WOSplice _ _) _ (ORSplice neq) = ORSplice neq

-- | Every ready list of 'WireOp's preserves 'ValidWiring'.
applyWireOpsValid ::
    foreach (ops :: List WireOp) (ws :: WireStore) ->
    ValidWiring ws ->
    OpsReady ops ws ->
    ValidWiring (applyWireOps ops ws)
applyWireOpsValid [] _ vw OpsRNil = vw
applyWireOpsValid (op : rest) ws vw (OpsRCons r1 rRest) =
    applyWireOpsValid rest (applyWireOp op ws) (applyWireOpValid op ws vw r1) rRest

-- | Named result bundle for 'disjointOpCommutesList'.
type CommListRes :: WireOp -> List WireOp -> WireStore -> Type
data CommListRes op1 ops2 ws where
    MkCommListRes ::
        forall {op1 :: WireOp} {ops2 :: List WireOp} {ws :: WireStore}.
        OpsReady ops2 (applyWireOp op1 ws) ->
        OpReady op1 (applyWireOps ops2 ws) ->
        WireEqv (applyWireOps ops2 (applyWireOp op1 ws)) (applyWireOp op1 (applyWireOps ops2 ws)) ->
        CommListRes op1 ops2 ws

-- | A ready 'WireOp' preserves readiness of a disjoint ready list of ops, and commutes past it.
disjointOpCommutesList ::
    foreach (op1 :: WireOp) (ops2 :: List WireOp) (ws :: WireStore) ->
    ValidWiring ws ->
    OpReady op1 ws ->
    OpsReady ops2 ws ->
    OpDisjointFromList op1 ops2 ->
    CommListRes op1 ops2 ws
disjointOpCommutesList _ [] _ _ r1 OpsRNil ODLNil = MkCommListRes OpsRNil r1 wireEqvRefl
disjointOpCommutesList op1 (op2 : rest) ws vw r1 (OpsRCons r2 rRest) (ODLCons d12 dRest) =
    let vw2 = applyWireOpValid op2 ws vw r2
        r2' = disjointOpPreservesReady op1 op2 ws vw r1 r2 d12
        r1' = disjointOpPreservesReady op2 op1 ws vw r2 r1 (disjointOpSym d12)
        eq12 = wireOpCommutes op1 op2 ws vw r1 r2 d12
     in case disjointOpCommutesList op1 rest (applyWireOp op2 ws) vw2 r1' rRest dRest of
            MkCommListRes rRestAfter1 r1AfterAll eqRest ->
                MkCommListRes
                    (OpsRCons r2' (opsReadyCong rest (applyWireOp op1 (applyWireOp op2 ws)) (applyWireOp op2 (applyWireOp op1 ws)) (wireEqvSym eq12) rRestAfter1))
                    r1AfterAll
                    (wireEqvTrans (applyWireOpsCong rest (applyWireOp op2 (applyWireOp op1 ws)) (applyWireOp op1 (applyWireOp op2 ws)) eq12) eqRest)

-- | A ready list of ops preserves readiness of any disjoint ready list of ops.
disjointOpsPreservesReady ::
    foreach (ops1 :: List WireOp) (ops2 :: List WireOp) (ws :: WireStore) ->
    ValidWiring ws ->
    OpsReady ops1 ws ->
    OpsReady ops2 ws ->
    DisjointOps ops1 ops2 ->
    OpsReady ops2 (applyWireOps ops1 ws)
disjointOpsPreservesReady [] _ _ _ OpsRNil r2 DONil = r2
disjointOpsPreservesReady (op1 : rest1) ops2 ws vw (OpsRCons r1 rRest1) r2 (DOCons d1 dRest) =
    case disjointOpCommutesList op1 ops2 ws vw r1 r2 d1 of
        MkCommListRes r2After1 _ _ ->
            disjointOpsPreservesReady rest1 ops2 (applyWireOp op1 ws) (applyWireOpValid op1 ws vw r1) rRest1 r2After1 dRest

-- | Two disjoint ready lists of 'WireOp's commute pointwise on any 'ValidWiring'.
applyWireOpsCommute ::
    foreach (ops1 :: List WireOp) (ops2 :: List WireOp) (ws :: WireStore) ->
    ValidWiring ws ->
    OpsReady ops1 ws ->
    OpsReady ops2 ws ->
    DisjointOps ops1 ops2 ->
    WireEqv (applyWireOps ops2 (applyWireOps ops1 ws)) (applyWireOps ops1 (applyWireOps ops2 ws))
applyWireOpsCommute [] _ _ _ OpsRNil _ DONil = wireEqvRefl
applyWireOpsCommute (op1 : rest1) ops2 ws vw (OpsRCons r1 rRest1) r2 (DOCons d1 dRest) =
    case disjointOpCommutesList op1 ops2 ws vw r1 r2 d1 of
        MkCommListRes r2After1 _ eqHead ->
            let vw1 = applyWireOpValid op1 ws vw r1
                eqTail = applyWireOpsCommute rest1 ops2 (applyWireOp op1 ws) vw1 rRest1 r2After1 dRest
             in wireEqvTrans eqTail (applyWireOpsCong rest1 (applyWireOps ops2 (applyWireOp op1 ws)) (applyWireOp op1 (applyWireOps ops2 ws)) eqHead)

-- | A ready list of 'WireOp's preserves an unwired endpoint disjoint from every op in the list.
type EndpointDisjointFromOps :: Endpoint -> List WireOp -> Type
data EndpointDisjointFromOps e ops where
    EDONil :: forall {e :: Endpoint}. EndpointDisjointFromOps e []
    EDOCons ::
        forall {e :: Endpoint} {op :: WireOp} {rest :: List WireOp}.
        (e :~: opEnd1 op -> Void) ->
        (e :~: opEnd2 op -> Void) ->
        EndpointDisjointFromOps e rest ->
        EndpointDisjointFromOps e (op : rest)

-- | Applying a list of ready ops disjoint from @e@ preserves @lookupWire ws e == Nothing@.
applyWireOpsPreservesNothing ::
    foreach (ops :: List WireOp) (ws :: WireStore) (e :: Endpoint) ->
    ValidWiring ws ->
    OpsReady ops ws ->
    EndpointDisjointFromOps e ops ->
    lookupWire ws e :~: Nothing ->
    lookupWire (applyWireOps ops ws) e :~: Nothing
applyWireOpsPreservesNothing [] _ _ _ OpsRNil EDONil eqN = eqN
applyWireOpsPreservesNothing (op : rest) ws e vw (OpsRCons r1 rRest) (EDOCons n1 n2 dRest) eqN =
    applyWireOpsPreservesNothing
        rest
        (applyWireOp op ws)
        e
        (applyWireOpValid op ws vw r1)
        rRest
        dRest
        (applyWireOpPreservesNothing op ws e vw r1 n1 n2 eqN)

-- | Applying a list of ready ops disjoint from @{c, d}@ preserves @lookupWire ws c == Just d@.
applyWireOpsPreservesPair ::
    foreach (ops :: List WireOp) (ws :: WireStore) (c :: Endpoint) (d :: Endpoint) ->
    ValidWiring ws ->
    OpsReady ops ws ->
    EndpointDisjointFromOps c ops ->
    EndpointDisjointFromOps d ops ->
    lookupWire ws c :~: Just d ->
    lookupWire (applyWireOps ops ws) c :~: Just d
applyWireOpsPreservesPair [] _ _ _ _ OpsRNil EDONil EDONil eqCD = eqCD
applyWireOpsPreservesPair (op : rest) ws c d vw (OpsRCons r1 rRest) (EDOCons nc1 nc2 dcRest) (EDOCons nd1 nd2 ddRest) eqCD =
    applyWireOpsPreservesPair
        rest
        (applyWireOp op ws)
        c
        d
        (applyWireOpValid op ws vw r1)
        rRest
        dcRest
        ddRest
        (applyWireOpPreservesPair op ws c d vw r1 nc1 nc2 nd1 nd2 eqCD)

-- ---------------------------------------------------------------------------
-- Lafont net validity, Disjoint Active-Pair Diamond, and lock-free parallelism
-- ---------------------------------------------------------------------------

-- | Prefix-free invariant: no live cell has any live or wired strict descendant.
type PrefixFree :: CellStore -> WireStore -> Type
data PrefixFree cs ws where
    MkPrefixFree ::
        forall {cs :: CellStore} {ws :: WireStore}.
        { pfCell ::
            foreach (c :: CellId) (d :: CellId) (k :: CellKind) ->
            lookupCell cs c :~: Just k ->
            isStrictAncestor c d :~: True ->
            lookupCell cs d :~: Nothing
        , pfWire ::
            foreach (c :: CellId) (d :: CellId) (k :: CellKind) (s :: Slot) ->
            lookupCell cs c :~: Just k ->
            isStrictAncestor c d :~: True ->
            lookupWire ws (EPort d s) :~: Nothing
        } ->
        PrefixFree cs ws

-- | Well-formed Interaction Combinator net: valid symmetric wiring and prefix-free cell addresses.
type ValidNet :: INet -> Type
data ValidNet net where
    MkValidNet ::
        forall {net :: INet}.
        { vnWiring :: ValidWiring (netWires net)
        , vnPrefix :: PrefixFree (netCells net) (netWires net)
        } ->
        ValidNet net

-- | Witness that @(u, v)@ is an active principal-to-principal pair in @net@.
type IsActivePair :: INet -> CellId -> CellId -> Type
data IsActivePair net u v where
    MkIsActivePair ::
        forall {net :: INet} {u :: CellId} {v :: CellId} {ku :: CellKind} {kv :: CellKind}.
        IsCellKind ku ->
        IsCellKind kv ->
        (u :~: v -> Void) ->
        lookupCell (netCells net) u :~: Just ku ->
        lookupCell (netCells net) v :~: Just kv ->
        lookupWire (netWires net) (EPort u SPrin) :~: Just (EPort v SPrin) ->
        IsActivePair net u v

-- | Disjointness witness for two active pairs: all four cell identifiers are pairwise distinct across pairs.
type DisjointPairs :: ActivePair -> ActivePair -> Type
data DisjointPairs p1 p2 where
    MkDisjointPairs ::
        forall {u1 :: CellId} {v1 :: CellId} {u2 :: CellId} {v2 :: CellId}.
        (u1 :~: u2 -> Void) ->
        (u1 :~: v2 -> Void) ->
        (v1 :~: u2 -> Void) ->
        (v1 :~: v2 -> Void) ->
        DisjointPairs (MkActivePair u1 v1) (MkActivePair u2 v2)

-- | Symmetry of 'DisjointPairs'.
disjointPairsSym :: forall {p1 :: ActivePair} {p2 :: ActivePair}. DisjointPairs p1 p2 -> DisjointPairs p2 p1
disjointPairsSym (MkDisjointPairs d11 d12 d21 d22) =
    MkDisjointPairs (\e -> d11 (sym e)) (\e -> d21 (sym e)) (\e -> d12 (sym e)) (\e -> d22 (sym e))

-- | In a prefix-free net, no live cell is a strict ancestor of another live cell.
pfNoLiveStrictAnc ::
    forall {cs :: CellStore} {ws :: WireStore}.
    PrefixFree cs ws ->
    foreach (c :: CellId) (d :: CellId) (kc :: CellKind) (kd :: CellKind) ->
    lookupCell cs c :~: Just kc ->
    lookupCell cs d :~: Just kd ->
    isStrictAncestor c d :~: True ->
    Void
pfNoLiveStrictAnc pf c d kc _ eqC eqD eqAnc =
    case trans (sym eqD) (pfCell pf c d kc eqC eqAnc) of {}

-- | Helper: prove readiness of 'planAnnihilate' ops.
planAnnihilateOpsReady ::
    foreach (u :: CellId) (v :: CellId) (ws :: WireStore) ->
    (u :~: v -> Void) ->
    lookupWire ws (EPort u SPrin) :~: Just (EPort v SPrin) ->
    OpsReady (planOps (planAnnihilate u v)) ws
planAnnihilateOpsReady _ _ _ neq eqUV =
    OpsRCons
        (ORDisconnect (neqCellEndpoint neq) eqUV)
        ( OpsRCons
            (ORSplice (neqCellEndpoint neq))
            (OpsRCons (ORSplice (neqCellEndpoint neq)) OpsRNil)
        )

-- | Helper: prove readiness of 'planEraBin' ops.
planEraBinOpsReady ::
    foreach (u :: CellId) (v :: CellId) (ws :: WireStore) ->
    ValidWiring ws ->
    (u :~: v -> Void) ->
    lookupWire ws (EPort u SPrin) :~: Just (EPort v SPrin) ->
    lookupWire ws (EPort (SplitL v) SPrin) :~: Nothing ->
    lookupWire ws (EPort (SplitR v) SPrin) :~: Nothing ->
    OpsReady (planOps (planEraBin u v)) ws
planEraBinOpsReady u v ws vw neq eqUV eqSL eqSR =
    go (applyWireOp (WODisconnect (EPort u SPrin) (EPort v SPrin)) ws) Refl
  where
    go ::
        foreach (ws1 :: WireStore) ->
        ws1 :~: applyWireOp (WODisconnect (EPort u SPrin) (EPort v SPrin)) ws ->
        OpsReady (planOps (planEraBin u v)) ws
    go ws1 Refl =
        let r1 = ORDisconnect (neqCellEndpoint neq) eqUV
            vw1 = applyWireOpValid (WODisconnect (EPort u SPrin) (EPort v SPrin)) ws vw r1
            nSLU :: SplitL v :~: u -> Void
            nSLU eq = case eq of Refl -> case trans (sym eqSL) eqUV of {}
            nSRU :: SplitR v :~: u -> Void
            nSRU eq = case eq of Refl -> case trans (sym eqSR) eqUV of {}
            eqSL1 = applyWireOpPreservesNothing (WODisconnect (EPort u SPrin) (EPort v SPrin)) ws (EPort (SplitL v) SPrin) vw r1 (neqCellEndpoint nSLU) (neqCellEndpoint (notSplitLEqSelf v)) eqSL
            eqSR1 = applyWireOpPreservesNothing (WODisconnect (EPort u SPrin) (EPort v SPrin)) ws (EPort (SplitR v) SPrin) vw r1 (neqCellEndpoint nSRU) (neqCellEndpoint (notSplitREqSelf v)) eqSR
            r2 = ORRedirect (neqCellEndpoint (\e -> notSplitLEqSelf v (sym e))) eqSL1
            eqSR2 = applyWireOpPreservesNothing (WORedirect (EPort v SAux1) (EPort (SplitL v) SPrin)) ws1 (EPort (SplitR v) SPrin) vw1 r2 (neqCellEndpoint (notSplitREqSelf v)) (neqCellEndpoint (\case {})) eqSR1
         in OpsRCons r1 (OpsRCons r2 (OpsRCons (ORRedirect (neqCellEndpoint (\e -> notSplitREqSelf v (sym e))) eqSR2) OpsRNil))

-- | Helper: prove readiness of 'planCommute' ops (all 9 ops on a valid prefix-free active pair).
planCommuteOpsReady ::
    foreach (u :: CellId) (ku :: CellKind) (v :: CellId) (kv :: CellKind) (cs :: CellStore) (ws :: WireStore) ->
    ValidWiring ws ->
    PrefixFree cs ws ->
    (u :~: v -> Void) ->
    lookupCell cs u :~: Just ku ->
    lookupCell cs v :~: Just kv ->
    lookupWire ws (EPort u SPrin) :~: Just (EPort v SPrin) ->
    OpsReady (planOps (planCommute u ku v kv)) ws
planCommuteOpsReady u ku v kv _ ws vw pf neq eqU eqV eqUV =
    go1 (applyWireOp (WODisconnect (EPort u SPrin) (EPort v SPrin)) ws) Refl
  where
    noUV :: isStrictAncestor u v :~: True -> Void
    noUV = pfNoLiveStrictAnc pf u v ku kv eqU eqV
    noVU :: isStrictAncestor v u :~: True -> Void
    noVU = pfNoLiveStrictAnc pf v u kv ku eqV eqU
    nSLU_V :: SplitL u :~: v -> Void
    nSLU_V = neqSplitLOther u v noUV
    nSRU_V :: SplitR u :~: v -> Void
    nSRU_V = neqSplitROther u v noUV
    nSLV_U :: SplitL v :~: u -> Void
    nSLV_U = neqSplitLOther v u noVU
    nSRV_U :: SplitR v :~: u -> Void
    nSRV_U = neqSplitROther v u noVU
    nSLU_SLV :: SplitL u :~: SplitL v -> Void
    nSLU_SLV Refl = neq Refl
    nSRU_SRV :: SplitR u :~: SplitR v -> Void
    nSRU_SRV Refl = neq Refl
    freshU :: foreach (c :: CellId) (s :: Slot) -> isStrictAncestor u c :~: True -> lookupWire ws (EPort c s) :~: Nothing
    freshU c s anc = pfWire pf u c ku s eqU anc
    freshV :: foreach (c :: CellId) (s :: Slot) -> isStrictAncestor v c :~: True -> lookupWire ws (EPort c s) :~: Nothing
    freshV c s anc = pfWire pf v c kv s eqV anc
    r1 :: OpReady (WODisconnect (EPort u SPrin) (EPort v SPrin)) ws
    r1 = ORDisconnect (neqCellEndpoint neq) eqUV
    go1 ::
        foreach (ws1 :: WireStore) ->
        ws1 :~: applyWireOp (WODisconnect (EPort u SPrin) (EPort v SPrin)) ws ->
        OpsReady (planOps (planCommute u ku v kv)) ws
    go1 ws1 Refl =
        go2 ws1 Refl (applyWireOp (WOConnectFresh (EPort (SplitL u) SAux1) (EPort (SplitL v) SAux1)) ws1) Refl
    go2 ::
        foreach (ws1 :: WireStore) ->
        ws1 :~: applyWireOp (WODisconnect (EPort u SPrin) (EPort v SPrin)) ws ->
        foreach (ws2 :: WireStore) ->
        ws2 :~: applyWireOp (WOConnectFresh (EPort (SplitL u) SAux1) (EPort (SplitL v) SAux1)) ws1 ->
        OpsReady (planOps (planCommute u ku v kv)) ws
    go2 ws1 Refl ws2 Refl =
        go3 ws1 Refl ws2 Refl (applyWireOp (WOConnectFresh (EPort (SplitL u) SAux2) (EPort (SplitR v) SAux1)) ws2) Refl
    go3 ::
        foreach (ws1 :: WireStore) ->
        ws1 :~: applyWireOp (WODisconnect (EPort u SPrin) (EPort v SPrin)) ws ->
        foreach (ws2 :: WireStore) ->
        ws2 :~: applyWireOp (WOConnectFresh (EPort (SplitL u) SAux1) (EPort (SplitL v) SAux1)) ws1 ->
        foreach (ws3 :: WireStore) ->
        ws3 :~: applyWireOp (WOConnectFresh (EPort (SplitL u) SAux2) (EPort (SplitR v) SAux1)) ws2 ->
        OpsReady (planOps (planCommute u ku v kv)) ws
    go3 ws1 Refl ws2 Refl ws3 Refl =
        go4 ws1 Refl ws2 Refl ws3 Refl (applyWireOp (WOConnectFresh (EPort (SplitR u) SAux1) (EPort (SplitL v) SAux2)) ws3) Refl
    go4 ::
        foreach (ws1 :: WireStore) ->
        ws1 :~: applyWireOp (WODisconnect (EPort u SPrin) (EPort v SPrin)) ws ->
        foreach (ws2 :: WireStore) ->
        ws2 :~: applyWireOp (WOConnectFresh (EPort (SplitL u) SAux1) (EPort (SplitL v) SAux1)) ws1 ->
        foreach (ws3 :: WireStore) ->
        ws3 :~: applyWireOp (WOConnectFresh (EPort (SplitL u) SAux2) (EPort (SplitR v) SAux1)) ws2 ->
        foreach (ws4 :: WireStore) ->
        ws4 :~: applyWireOp (WOConnectFresh (EPort (SplitR u) SAux1) (EPort (SplitL v) SAux2)) ws3 ->
        OpsReady (planOps (planCommute u ku v kv)) ws
    go4 ws1 Refl ws2 Refl ws3 Refl ws4 Refl =
        go5 ws1 Refl ws2 Refl ws3 Refl ws4 Refl (applyWireOp (WOConnectFresh (EPort (SplitR u) SAux2) (EPort (SplitR v) SAux2)) ws4) Refl
    go5 ::
        foreach (ws1 :: WireStore) ->
        ws1 :~: applyWireOp (WODisconnect (EPort u SPrin) (EPort v SPrin)) ws ->
        foreach (ws2 :: WireStore) ->
        ws2 :~: applyWireOp (WOConnectFresh (EPort (SplitL u) SAux1) (EPort (SplitL v) SAux1)) ws1 ->
        foreach (ws3 :: WireStore) ->
        ws3 :~: applyWireOp (WOConnectFresh (EPort (SplitL u) SAux2) (EPort (SplitR v) SAux1)) ws2 ->
        foreach (ws4 :: WireStore) ->
        ws4 :~: applyWireOp (WOConnectFresh (EPort (SplitR u) SAux1) (EPort (SplitL v) SAux2)) ws3 ->
        foreach (ws5 :: WireStore) ->
        ws5 :~: applyWireOp (WOConnectFresh (EPort (SplitR u) SAux2) (EPort (SplitR v) SAux2)) ws4 ->
        OpsReady (planOps (planCommute u ku v kv)) ws
    go5 ws1 Refl ws2 Refl ws3 Refl ws4 Refl ws5 Refl =
        go6 ws1 Refl ws2 Refl ws3 Refl ws4 Refl ws5 Refl (applyWireOp (WORedirect (EPort u SAux1) (EPort (SplitL u) SPrin)) ws5) Refl
    go6 ::
        foreach (ws1 :: WireStore) ->
        ws1 :~: applyWireOp (WODisconnect (EPort u SPrin) (EPort v SPrin)) ws ->
        foreach (ws2 :: WireStore) ->
        ws2 :~: applyWireOp (WOConnectFresh (EPort (SplitL u) SAux1) (EPort (SplitL v) SAux1)) ws1 ->
        foreach (ws3 :: WireStore) ->
        ws3 :~: applyWireOp (WOConnectFresh (EPort (SplitL u) SAux2) (EPort (SplitR v) SAux1)) ws2 ->
        foreach (ws4 :: WireStore) ->
        ws4 :~: applyWireOp (WOConnectFresh (EPort (SplitR u) SAux1) (EPort (SplitL v) SAux2)) ws3 ->
        foreach (ws5 :: WireStore) ->
        ws5 :~: applyWireOp (WOConnectFresh (EPort (SplitR u) SAux2) (EPort (SplitR v) SAux2)) ws4 ->
        foreach (ws6 :: WireStore) ->
        ws6 :~: applyWireOp (WORedirect (EPort u SAux1) (EPort (SplitL u) SPrin)) ws5 ->
        OpsReady (planOps (planCommute u ku v kv)) ws
    go6 ws1 Refl ws2 Refl ws3 Refl ws4 Refl ws5 Refl ws6 Refl =
        go7 ws1 Refl ws2 Refl ws3 Refl ws4 Refl ws5 Refl ws6 Refl (applyWireOp (WORedirect (EPort u SAux2) (EPort (SplitR u) SPrin)) ws6) Refl
    go7 ::
        foreach (ws1 :: WireStore) ->
        ws1 :~: applyWireOp (WODisconnect (EPort u SPrin) (EPort v SPrin)) ws ->
        foreach (ws2 :: WireStore) ->
        ws2 :~: applyWireOp (WOConnectFresh (EPort (SplitL u) SAux1) (EPort (SplitL v) SAux1)) ws1 ->
        foreach (ws3 :: WireStore) ->
        ws3 :~: applyWireOp (WOConnectFresh (EPort (SplitL u) SAux2) (EPort (SplitR v) SAux1)) ws2 ->
        foreach (ws4 :: WireStore) ->
        ws4 :~: applyWireOp (WOConnectFresh (EPort (SplitR u) SAux1) (EPort (SplitL v) SAux2)) ws3 ->
        foreach (ws5 :: WireStore) ->
        ws5 :~: applyWireOp (WOConnectFresh (EPort (SplitR u) SAux2) (EPort (SplitR v) SAux2)) ws4 ->
        foreach (ws6 :: WireStore) ->
        ws6 :~: applyWireOp (WORedirect (EPort u SAux1) (EPort (SplitL u) SPrin)) ws5 ->
        foreach (ws7 :: WireStore) ->
        ws7 :~: applyWireOp (WORedirect (EPort u SAux2) (EPort (SplitR u) SPrin)) ws6 ->
        OpsReady (planOps (planCommute u ku v kv)) ws
    go7 ws1 Refl ws2 Refl ws3 Refl ws4 Refl ws5 Refl ws6 Refl ws7 Refl =
        let vw1 = applyWireOpValid (WODisconnect (EPort u SPrin) (EPort v SPrin)) ws vw r1
            k1 :: foreach (c :: CellId) (s :: Slot) -> (c :~: u -> Void) -> (c :~: v -> Void) -> lookupWire ws (EPort c s) :~: Nothing -> lookupWire ws1 (EPort c s) :~: Nothing
            k1 c s nCU nCV = applyWireOpPreservesNothing (WODisconnect (EPort u SPrin) (EPort v SPrin)) ws (EPort c s) vw r1 (neqCellEndpoint nCU) (neqCellEndpoint nCV)
            r2 =
                ORConnectFresh
                    (neqCellEndpoint nSLU_SLV)
                    (k1 (SplitL u) SAux1 (notSplitLEqSelf u) nSLU_V (freshU (SplitL u) SAux1 (isStrictAncestorSplitL u)))
                    (k1 (SplitL v) SAux1 nSLV_U (notSplitLEqSelf v) (freshV (SplitL v) SAux1 (isStrictAncestorSplitL v)))
            vw2 = applyWireOpValid (WOConnectFresh (EPort (SplitL u) SAux1) (EPort (SplitL v) SAux1)) ws1 vw1 r2
            r3 =
                ORConnectFresh
                    (neqCellEndpoint (\case {}))
                    (applyWireOpPreservesNothing (WOConnectFresh (EPort (SplitL u) SAux1) (EPort (SplitL v) SAux1)) ws1 (EPort (SplitL u) SAux2) vw1 r2 (neqSlotEndpoint (\case {})) (neqCellEndpoint nSLU_SLV) (k1 (SplitL u) SAux2 (notSplitLEqSelf u) nSLU_V (freshU (SplitL u) SAux2 (isStrictAncestorSplitL u))))
                    (applyWireOpPreservesNothing (WOConnectFresh (EPort (SplitL u) SAux1) (EPort (SplitL v) SAux1)) ws1 (EPort (SplitR v) SAux1) vw1 r2 (neqCellEndpoint (\case {})) (neqCellEndpoint (\case {})) (k1 (SplitR v) SAux1 nSRV_U (notSplitREqSelf v) (freshV (SplitR v) SAux1 (isStrictAncestorSplitR v))))
            vw3 = applyWireOpValid (WOConnectFresh (EPort (SplitL u) SAux2) (EPort (SplitR v) SAux1)) ws2 vw2 r3
            r4 =
                ORConnectFresh
                    (neqCellEndpoint (\case {}))
                    ( applyWireOpPreservesNothing
                        (WOConnectFresh (EPort (SplitL u) SAux2) (EPort (SplitR v) SAux1))
                        ws2
                        (EPort (SplitR u) SAux1)
                        vw2
                        r3
                        (neqCellEndpoint (\case {}))
                        (neqCellEndpoint nSRU_SRV)
                        (applyWireOpPreservesNothing (WOConnectFresh (EPort (SplitL u) SAux1) (EPort (SplitL v) SAux1)) ws1 (EPort (SplitR u) SAux1) vw1 r2 (neqCellEndpoint (\case {})) (neqCellEndpoint (\case {})) (k1 (SplitR u) SAux1 (notSplitREqSelf u) nSRU_V (freshU (SplitR u) SAux1 (isStrictAncestorSplitR u))))
                    )
                    ( applyWireOpPreservesNothing
                        (WOConnectFresh (EPort (SplitL u) SAux2) (EPort (SplitR v) SAux1))
                        ws2
                        (EPort (SplitL v) SAux2)
                        vw2
                        r3
                        (neqCellEndpoint (\e -> nSLU_SLV (sym e)))
                        (neqCellEndpoint (\case {}))
                        (applyWireOpPreservesNothing (WOConnectFresh (EPort (SplitL u) SAux1) (EPort (SplitL v) SAux1)) ws1 (EPort (SplitL v) SAux2) vw1 r2 (neqCellEndpoint (\e -> nSLU_SLV (sym e))) (neqSlotEndpoint (\case {})) (k1 (SplitL v) SAux2 nSLV_U (notSplitLEqSelf v) (freshV (SplitL v) SAux2 (isStrictAncestorSplitL v))))
                    )
            vw4 = applyWireOpValid (WOConnectFresh (EPort (SplitR u) SAux1) (EPort (SplitL v) SAux2)) ws3 vw3 r4
            r5 =
                ORConnectFresh
                    (neqCellEndpoint nSRU_SRV)
                    ( applyWireOpPreservesNothing
                        (WOConnectFresh (EPort (SplitR u) SAux1) (EPort (SplitL v) SAux2))
                        ws3
                        (EPort (SplitR u) SAux2)
                        vw3
                        r4
                        (neqSlotEndpoint (\case {}))
                        (neqCellEndpoint (\case {}))
                        ( applyWireOpPreservesNothing
                            (WOConnectFresh (EPort (SplitL u) SAux2) (EPort (SplitR v) SAux1))
                            ws2
                            (EPort (SplitR u) SAux2)
                            vw2
                            r3
                            (neqCellEndpoint (\case {}))
                            (neqCellEndpoint nSRU_SRV)
                            (applyWireOpPreservesNothing (WOConnectFresh (EPort (SplitL u) SAux1) (EPort (SplitL v) SAux1)) ws1 (EPort (SplitR u) SAux2) vw1 r2 (neqCellEndpoint (\case {})) (neqCellEndpoint (\case {})) (k1 (SplitR u) SAux2 (notSplitREqSelf u) nSRU_V (freshU (SplitR u) SAux2 (isStrictAncestorSplitR u))))
                        )
                    )
                    ( applyWireOpPreservesNothing
                        (WOConnectFresh (EPort (SplitR u) SAux1) (EPort (SplitL v) SAux2))
                        ws3
                        (EPort (SplitR v) SAux2)
                        vw3
                        r4
                        (neqCellEndpoint (\e -> nSRU_SRV (sym e)))
                        (neqCellEndpoint (\case {}))
                        ( applyWireOpPreservesNothing
                            (WOConnectFresh (EPort (SplitL u) SAux2) (EPort (SplitR v) SAux1))
                            ws2
                            (EPort (SplitR v) SAux2)
                            vw2
                            r3
                            (neqCellEndpoint (\case {}))
                            (neqSlotEndpoint (\case {}))
                            (applyWireOpPreservesNothing (WOConnectFresh (EPort (SplitL u) SAux1) (EPort (SplitL v) SAux1)) ws1 (EPort (SplitR v) SAux2) vw1 r2 (neqCellEndpoint (\case {})) (neqCellEndpoint (\case {})) (k1 (SplitR v) SAux2 nSRV_U (notSplitREqSelf v) (freshV (SplitR v) SAux2 (isStrictAncestorSplitR v))))
                        )
                    )
            vw5 = applyWireOpValid (WOConnectFresh (EPort (SplitR u) SAux2) (EPort (SplitR v) SAux2)) ws4 vw4 r5
            keepPrinAfter5 :: foreach (c :: CellId) -> (c :~: u -> Void) -> (c :~: v -> Void) -> lookupWire ws (EPort c SPrin) :~: Nothing -> lookupWire ws5 (EPort c SPrin) :~: Nothing
            keepPrinAfter5 c nCU nCV eqN =
                applyWireOpPreservesNothing
                    (WOConnectFresh (EPort (SplitR u) SAux2) (EPort (SplitR v) SAux2))
                    ws4
                    (EPort c SPrin)
                    vw4
                    r5
                    (\case {})
                    (\case {})
                    ( applyWireOpPreservesNothing
                        (WOConnectFresh (EPort (SplitR u) SAux1) (EPort (SplitL v) SAux2))
                        ws3
                        (EPort c SPrin)
                        vw3
                        r4
                        (\case {})
                        (\case {})
                        ( applyWireOpPreservesNothing
                            (WOConnectFresh (EPort (SplitL u) SAux2) (EPort (SplitR v) SAux1))
                            ws2
                            (EPort c SPrin)
                            vw2
                            r3
                            (\case {})
                            (\case {})
                            ( applyWireOpPreservesNothing
                                (WOConnectFresh (EPort (SplitL u) SAux1) (EPort (SplitL v) SAux1))
                                ws1
                                (EPort c SPrin)
                                vw1
                                r2
                                (\case {})
                                (\case {})
                                (k1 c SPrin nCU nCV eqN)
                            )
                        )
                    )
            eqP6 = keepPrinAfter5 (SplitL u) (notSplitLEqSelf u) nSLU_V (freshU (SplitL u) SPrin (isStrictAncestorSplitL u))
            eqP7_5 = keepPrinAfter5 (SplitR u) (notSplitREqSelf u) nSRU_V (freshU (SplitR u) SPrin (isStrictAncestorSplitR u))
            eqP8_5 = keepPrinAfter5 (SplitL v) nSLV_U (notSplitLEqSelf v) (freshV (SplitL v) SPrin (isStrictAncestorSplitL v))
            eqP9_5 = keepPrinAfter5 (SplitR v) nSRV_U (notSplitREqSelf v) (freshV (SplitR v) SPrin (isStrictAncestorSplitR v))
            r6 = ORRedirect (neqCellEndpoint (\e -> notSplitLEqSelf u (sym e))) eqP6
            vw6 = applyWireOpValid (WORedirect (EPort u SAux1) (EPort (SplitL u) SPrin)) ws5 vw5 r6
            eqP7 = applyWireOpPreservesNothing (WORedirect (EPort u SAux1) (EPort (SplitL u) SPrin)) ws5 (EPort (SplitR u) SPrin) vw5 r6 (neqCellEndpoint (notSplitREqSelf u)) (neqCellEndpoint (\case {})) eqP7_5
            r7 = ORRedirect (neqCellEndpoint (\e -> notSplitREqSelf u (sym e))) eqP7
            vw7 = applyWireOpValid (WORedirect (EPort u SAux2) (EPort (SplitR u) SPrin)) ws6 vw6 r7
            eqP8 =
                applyWireOpPreservesNothing
                    (WORedirect (EPort u SAux2) (EPort (SplitR u) SPrin))
                    ws6
                    (EPort (SplitL v) SPrin)
                    vw6
                    r7
                    (neqCellEndpoint nSLV_U)
                    (neqCellEndpoint (\case {}))
                    (applyWireOpPreservesNothing (WORedirect (EPort u SAux1) (EPort (SplitL u) SPrin)) ws5 (EPort (SplitL v) SPrin) vw5 r6 (neqCellEndpoint nSLV_U) (neqCellEndpoint (\e -> nSLU_SLV (sym e))) eqP8_5)
            r8 = ORRedirect (neqCellEndpoint (\e -> notSplitLEqSelf v (sym e))) eqP8
            eqP9 =
                applyWireOpPreservesNothing
                    (WORedirect (EPort v SAux1) (EPort (SplitL v) SPrin))
                    ws7
                    (EPort (SplitR v) SPrin)
                    vw7
                    r8
                    (neqCellEndpoint (notSplitREqSelf v))
                    (neqCellEndpoint (\case {}))
                    ( applyWireOpPreservesNothing
                        (WORedirect (EPort u SAux2) (EPort (SplitR u) SPrin))
                        ws6
                        (EPort (SplitR v) SPrin)
                        vw6
                        r7
                        (neqCellEndpoint nSRV_U)
                        (neqCellEndpoint (\e -> nSRU_SRV (sym e)))
                        (applyWireOpPreservesNothing (WORedirect (EPort u SAux1) (EPort (SplitL u) SPrin)) ws5 (EPort (SplitR v) SPrin) vw5 r6 (neqCellEndpoint nSRV_U) (neqCellEndpoint (\case {})) eqP9_5)
                    )
         in OpsRCons r1 (OpsRCons r2 (OpsRCons r3 (OpsRCons r4 (OpsRCons r5 (OpsRCons r6 (OpsRCons r7 (OpsRCons r8 (OpsRCons (ORRedirect (neqCellEndpoint (\e -> notSplitREqSelf v (sym e))) eqP9) OpsRNil))))))))

-- | Every active pair's 'RedexPlan' has ready 'WireOp's on any 'ValidNet'.
planRedexOpsReady ::
    foreach (net :: INet) (u :: CellId) (v :: CellId) ->
    ValidNet net ->
    IsActivePair net u v ->
    OpsReady (planOps (planRedex net (MkActivePair u v))) (netWires net)
planRedexOpsReady (MkINet cs ws) u v (MkValidNet vw pf) (MkIsActivePair ikU ikV neq eqU eqV eqUV) =
    case ikU of
        MkIsCellKind ku -> case ikV of
            MkIsCellKind kv -> case eqU of
                Refl -> case eqV of
                    Refl -> go ku kv Refl Refl
  where
    go ::
        foreach (k1 :: CellKind) (k2 :: CellKind) ->
        lookupCell cs u :~: Just k1 ->
        lookupCell cs v :~: Just k2 ->
        OpsReady (planOps (planRedexKinds u k1 v k2)) ws
    go CKCon CKCon _ _ = planAnnihilateOpsReady u v ws neq eqUV
    go (CKDup l1) (CKDup l2) e1 e2 = case decBool (eqNat l1 l2) of
        DBTrue eqL -> case eqL of
            Refl -> planAnnihilateOpsReady u v ws neq eqUV
        DBFalse eqL -> case eqL of
            Refl -> planCommuteOpsReady u (CKDup l1) v (CKDup l2) cs ws vw pf neq e1 e2 eqUV
    go (CKDup l) CKCon e1 e2 = planCommuteOpsReady u (CKDup l) v CKCon cs ws vw pf neq e1 e2 eqUV
    go CKCon (CKDup l) e1 e2 = planCommuteOpsReady u CKCon v (CKDup l) cs ws vw pf neq e1 e2 eqUV
    go CKEra CKEra _ _ = OpsRCons (ORDisconnect (neqCellEndpoint neq) eqUV) OpsRNil
    go CKEra CKCon _ e2 =
        planEraBinOpsReady u v ws vw neq eqUV (pfWire pf v (SplitL v) CKCon SPrin e2 (isStrictAncestorSplitL v)) (pfWire pf v (SplitR v) CKCon SPrin e2 (isStrictAncestorSplitR v))
    go CKEra (CKDup l) _ e2 =
        planEraBinOpsReady u v ws vw neq eqUV (pfWire pf v (SplitL v) (CKDup l) SPrin e2 (isStrictAncestorSplitL v)) (pfWire pf v (SplitR v) (CKDup l) SPrin e2 (isStrictAncestorSplitR v))
    go CKCon CKEra e1 _ =
        planEraBinOpsReady v u ws vw (\e -> neq (sym e)) (vwSym vw (EPort u SPrin) (EPort v SPrin) eqUV) (pfWire pf u (SplitL u) CKCon SPrin e1 (isStrictAncestorSplitL u)) (pfWire pf u (SplitR u) CKCon SPrin e1 (isStrictAncestorSplitR u))
    go (CKDup l) CKEra e1 _ =
        planEraBinOpsReady v u ws vw (\e -> neq (sym e)) (vwSym vw (EPort u SPrin) (EPort v SPrin) eqUV) (pfWire pf u (SplitL u) (CKDup l) SPrin e1 (isStrictAncestorSplitL u)) (pfWire pf u (SplitR u) (CKDup l) SPrin e1 (isStrictAncestorSplitR u))

-- | Witness that cell @x@ is outside the 6-cell footprint @{u, v, SplitL/R u, SplitL/R v}@ of active pair @(u, v)@.
type CellOutsideFootprint :: CellId -> CellId -> CellId -> Type
data CellOutsideFootprint x u v where
    MkCellOutside ::
        forall {x :: CellId} {u :: CellId} {v :: CellId}.
        (x :~: u -> Void) ->
        (x :~: v -> Void) ->
        (x :~: SplitL u -> Void) ->
        (x :~: SplitR u -> Void) ->
        (x :~: SplitL v -> Void) ->
        (x :~: SplitR v -> Void) ->
        CellOutsideFootprint x u v

-- | A cell outside the 6-cell footprint of @(u, v)@ is disjoint from 'planCells' of @(u, v)@.
planCellsDisjointOutside ::
    foreach (u :: CellId) (ku :: CellKind) (v :: CellId) (kv :: CellKind) (x :: CellId) ->
    CellOutsideFootprint x u v ->
    CellDisjointFrom x (planCells (planRedexKinds u ku v kv))
planCellsDisjointOutside _ CKCon _ CKCon _ (MkCellOutside nU nV _ _ _ _) =
    CDFCons nU (CDFCons nV CDFNil)
planCellsDisjointOutside _ (CKDup l1) _ (CKDup l2) _ (MkCellOutside nU nV nLU nRU nLV nRV) =
    case decBool (eqNat l1 l2) of
        DBTrue eq -> case eq of
            Refl -> CDFCons nU (CDFCons nV CDFNil)
        DBFalse eq -> case eq of
            Refl -> CDFCons nU (CDFCons nV (CDFCons nLU (CDFCons nRU (CDFCons nLV (CDFCons nRV CDFNil)))))
planCellsDisjointOutside _ (CKDup _) _ CKCon _ (MkCellOutside nU nV nLU nRU nLV nRV) =
    CDFCons nU (CDFCons nV (CDFCons nLU (CDFCons nRU (CDFCons nLV (CDFCons nRV CDFNil)))))
planCellsDisjointOutside _ CKCon _ (CKDup _) _ (MkCellOutside nU nV nLU nRU nLV nRV) =
    CDFCons nU (CDFCons nV (CDFCons nLU (CDFCons nRU (CDFCons nLV (CDFCons nRV CDFNil)))))
planCellsDisjointOutside _ CKEra _ CKEra _ (MkCellOutside nU nV _ _ _ _) =
    CDFCons nU (CDFCons nV CDFNil)
planCellsDisjointOutside _ CKEra _ CKCon _ (MkCellOutside nU nV _ _ nLV nRV) =
    CDFCons nU (CDFCons nV (CDFCons nLV (CDFCons nRV CDFNil)))
planCellsDisjointOutside _ CKEra _ (CKDup _) _ (MkCellOutside nU nV _ _ nLV nRV) =
    CDFCons nU (CDFCons nV (CDFCons nLV (CDFCons nRV CDFNil)))
planCellsDisjointOutside _ CKCon _ CKEra _ (MkCellOutside nU nV nLU nRU _ _) =
    CDFCons nV (CDFCons nU (CDFCons nLU (CDFCons nRU CDFNil)))
planCellsDisjointOutside _ (CKDup _) _ CKEra _ (MkCellOutside nU nV nLU nRU _ _) =
    CDFCons nV (CDFCons nU (CDFCons nLU (CDFCons nRU CDFNil)))

-- | Any port on a cell outside the 6-cell footprint of @(u, v)@ is disjoint from all 'planOps' of @(u, v)@.
planOpsDisjointOutside ::
    foreach (u :: CellId) (ku :: CellKind) (v :: CellId) (kv :: CellKind) (x :: CellId) (s :: Slot) ->
    CellOutsideFootprint x u v ->
    EndpointDisjointFromOps (EPort x s) (planOps (planRedexKinds u ku v kv))
planOpsDisjointOutside _ CKCon _ CKCon _ _ (MkCellOutside nU nV _ _ _ _) =
    EDOCons (neqCellEndpoint nU) (neqCellEndpoint nV) (EDOCons (neqCellEndpoint nU) (neqCellEndpoint nV) (EDOCons (neqCellEndpoint nU) (neqCellEndpoint nV) EDONil))
planOpsDisjointOutside _ (CKDup l1) _ (CKDup l2) _ _ (MkCellOutside nU nV nLU nRU nLV nRV) =
    case decBool (eqNat l1 l2) of
        DBTrue eq -> case eq of
            Refl -> EDOCons (neqCellEndpoint nU) (neqCellEndpoint nV) (EDOCons (neqCellEndpoint nU) (neqCellEndpoint nV) (EDOCons (neqCellEndpoint nU) (neqCellEndpoint nV) EDONil))
        DBFalse eq -> case eq of
            Refl ->
                EDOCons
                    (neqCellEndpoint nU)
                    (neqCellEndpoint nV)
                    ( EDOCons
                        (neqCellEndpoint nLU)
                        (neqCellEndpoint nLV)
                        ( EDOCons
                            (neqCellEndpoint nLU)
                            (neqCellEndpoint nRV)
                            ( EDOCons
                                (neqCellEndpoint nRU)
                                (neqCellEndpoint nLV)
                                ( EDOCons
                                    (neqCellEndpoint nRU)
                                    (neqCellEndpoint nRV)
                                    ( EDOCons
                                        (neqCellEndpoint nU)
                                        (neqCellEndpoint nLU)
                                        ( EDOCons
                                            (neqCellEndpoint nU)
                                            (neqCellEndpoint nRU)
                                            ( EDOCons
                                                (neqCellEndpoint nV)
                                                (neqCellEndpoint nLV)
                                                (EDOCons (neqCellEndpoint nV) (neqCellEndpoint nRV) EDONil)
                                            )
                                        )
                                    )
                                )
                            )
                        )
                    )
planOpsDisjointOutside _ (CKDup _) _ CKCon _ _ (MkCellOutside nU nV nLU nRU nLV nRV) =
    EDOCons
        (neqCellEndpoint nU)
        (neqCellEndpoint nV)
        ( EDOCons
            (neqCellEndpoint nLU)
            (neqCellEndpoint nLV)
            ( EDOCons
                (neqCellEndpoint nLU)
                (neqCellEndpoint nRV)
                ( EDOCons
                    (neqCellEndpoint nRU)
                    (neqCellEndpoint nLV)
                    ( EDOCons
                        (neqCellEndpoint nRU)
                        (neqCellEndpoint nRV)
                        ( EDOCons
                            (neqCellEndpoint nU)
                            (neqCellEndpoint nLU)
                            ( EDOCons
                                (neqCellEndpoint nU)
                                (neqCellEndpoint nRU)
                                ( EDOCons
                                    (neqCellEndpoint nV)
                                    (neqCellEndpoint nLV)
                                    (EDOCons (neqCellEndpoint nV) (neqCellEndpoint nRV) EDONil)
                                )
                            )
                        )
                    )
                )
            )
        )
planOpsDisjointOutside _ CKCon _ (CKDup _) _ _ (MkCellOutside nU nV nLU nRU nLV nRV) =
    EDOCons
        (neqCellEndpoint nU)
        (neqCellEndpoint nV)
        ( EDOCons
            (neqCellEndpoint nLU)
            (neqCellEndpoint nLV)
            ( EDOCons
                (neqCellEndpoint nLU)
                (neqCellEndpoint nRV)
                ( EDOCons
                    (neqCellEndpoint nRU)
                    (neqCellEndpoint nLV)
                    ( EDOCons
                        (neqCellEndpoint nRU)
                        (neqCellEndpoint nRV)
                        ( EDOCons
                            (neqCellEndpoint nU)
                            (neqCellEndpoint nLU)
                            ( EDOCons
                                (neqCellEndpoint nU)
                                (neqCellEndpoint nRU)
                                ( EDOCons
                                    (neqCellEndpoint nV)
                                    (neqCellEndpoint nLV)
                                    (EDOCons (neqCellEndpoint nV) (neqCellEndpoint nRV) EDONil)
                                )
                            )
                        )
                    )
                )
            )
        )
planOpsDisjointOutside _ CKEra _ CKEra _ _ (MkCellOutside nU nV _ _ _ _) =
    EDOCons (neqCellEndpoint nU) (neqCellEndpoint nV) EDONil
planOpsDisjointOutside _ CKEra _ CKCon _ _ (MkCellOutside nU nV _ _ nLV nRV) =
    EDOCons (neqCellEndpoint nU) (neqCellEndpoint nV) (EDOCons (neqCellEndpoint nV) (neqCellEndpoint nLV) (EDOCons (neqCellEndpoint nV) (neqCellEndpoint nRV) EDONil))
planOpsDisjointOutside _ CKEra _ (CKDup _) _ _ (MkCellOutside nU nV _ _ nLV nRV) =
    EDOCons (neqCellEndpoint nU) (neqCellEndpoint nV) (EDOCons (neqCellEndpoint nV) (neqCellEndpoint nLV) (EDOCons (neqCellEndpoint nV) (neqCellEndpoint nRV) EDONil))
planOpsDisjointOutside _ CKCon _ CKEra _ _ (MkCellOutside nU nV nLU nRU _ _) =
    EDOCons (neqCellEndpoint nV) (neqCellEndpoint nU) (EDOCons (neqCellEndpoint nU) (neqCellEndpoint nLU) (EDOCons (neqCellEndpoint nU) (neqCellEndpoint nRU) EDONil))
planOpsDisjointOutside _ (CKDup _) _ CKEra _ _ (MkCellOutside nU nV nLU nRU _ _) =
    EDOCons (neqCellEndpoint nV) (neqCellEndpoint nU) (EDOCons (neqCellEndpoint nU) (neqCellEndpoint nLU) (EDOCons (neqCellEndpoint nU) (neqCellEndpoint nRU) EDONil))

-- | After applying 'planRedexKinds' for @(u, v)@, cells @u@ and @v@ are both deleted ('Nothing').
planDeletesU ::
    foreach (u :: CellId) (ku :: CellKind) (v :: CellId) (kv :: CellKind) (cs :: CellStore) ->
    (u :~: v -> Void) ->
    (isStrictAncestor u v :~: True -> Void) ->
    (isStrictAncestor v u :~: True -> Void) ->
    lookupCell (applyCellEntries (planCells (planRedexKinds u ku v kv)) cs) u :~: Nothing
planDeletesU u ku v kv cs neq _ noVU =
    let nUV :: u :~: v -> Void
        nUV = neq
        nU_SLU :: u :~: SplitL u -> Void
        nU_SLU e = notSplitLEqSelf u (sym e)
        nU_SRU :: u :~: SplitR u -> Void
        nU_SRU e = notSplitREqSelf u (sym e)
        nU_SLV :: u :~: SplitL v -> Void
        nU_SLV e = neqSplitLOther v u noVU (sym e)
        nU_SRV :: u :~: SplitR v -> Void
        nU_SRV e = neqSplitROther v u noVU (sym e)
        delComm ::
            foreach (kA :: CellKind) (kB :: CellKind) ->
            lookupCell (applyCellEntries (planCells (planCommute u kA v kB)) cs) u :~: Nothing
        delComm kA kB =
            trans
                ( lookupApplyCellEntriesDisjoint
                    [MkCellEntry v Nothing, MkCellEntry (SplitL u) (Just kB), MkCellEntry (SplitR u) (Just kB), MkCellEntry (SplitL v) (Just kA), MkCellEntry (SplitR v) (Just kA)]
                    u
                    (setCell u Nothing cs)
                    (CDFCons nUV (CDFCons nU_SLU (CDFCons nU_SRU (CDFCons nU_SLV (CDFCons nU_SRV CDFNil)))))
                )
                (lookupSetCellSame u Nothing cs)
        delAnn :: lookupCell (applyCellEntries (planCells (planAnnihilate u v)) cs) u :~: Nothing
        delAnn = trans (lookupSetCellDiff v Nothing (setCell u Nothing cs) u nUV) (lookupSetCellSame u Nothing cs)
        delEraU :: lookupCell (applyCellEntries (planCells (planEraBin u v)) cs) u :~: Nothing
        delEraU =
            trans
                ( lookupApplyCellEntriesDisjoint
                    [MkCellEntry v Nothing, MkCellEntry (SplitL v) (Just CKEra), MkCellEntry (SplitR v) (Just CKEra)]
                    u
                    (setCell u Nothing cs)
                    (CDFCons nUV (CDFCons nU_SLV (CDFCons nU_SRV CDFNil)))
                )
                (lookupSetCellSame u Nothing cs)
        delEraV :: lookupCell (applyCellEntries (planCells (planEraBin v u)) cs) u :~: Nothing
        delEraV =
            trans
                ( lookupApplyCellEntriesDisjoint
                    [MkCellEntry (SplitL u) (Just CKEra), MkCellEntry (SplitR u) (Just CKEra)]
                    u
                    (setCell u Nothing (setCell v Nothing cs))
                    (CDFCons nU_SLU (CDFCons nU_SRU CDFNil))
                )
                (lookupSetCellSame u Nothing (setCell v Nothing cs))
     in case ku of
            CKCon -> case kv of
                CKCon -> delAnn
                CKDup l -> delComm CKCon (CKDup l)
                CKEra -> delEraV
            CKDup l1 -> case kv of
                CKCon -> delComm (CKDup l1) CKCon
                CKDup l2 -> case decBool (eqNat l1 l2) of
                    DBTrue eq -> case eq of Refl -> delAnn
                    DBFalse eq -> case eq of Refl -> delComm (CKDup l1) (CKDup l2)
                CKEra -> delEraV
            CKEra -> case kv of
                CKEra -> delAnn
                CKCon -> delEraU
                CKDup _ -> delEraU

-- | After applying 'planRedexKinds' for @(u, v)@, cell @v@ is deleted ('Nothing').
planDeletesV ::
    foreach (u :: CellId) (ku :: CellKind) (v :: CellId) (kv :: CellKind) (cs :: CellStore) ->
    (u :~: v -> Void) ->
    (isStrictAncestor u v :~: True -> Void) ->
    (isStrictAncestor v u :~: True -> Void) ->
    lookupCell (applyCellEntries (planCells (planRedexKinds u ku v kv)) cs) v :~: Nothing
planDeletesV u ku v kv cs neq noUV _ =
    let nVU :: v :~: u -> Void
        nVU e = neq (sym e)
        nV_SLU :: v :~: SplitL u -> Void
        nV_SLU e = neqSplitLOther u v noUV (sym e)
        nV_SRU :: v :~: SplitR u -> Void
        nV_SRU e = neqSplitROther u v noUV (sym e)
        nV_SLV :: v :~: SplitL v -> Void
        nV_SLV e = notSplitLEqSelf v (sym e)
        nV_SRV :: v :~: SplitR v -> Void
        nV_SRV e = notSplitREqSelf v (sym e)
        delComm ::
            foreach (kA :: CellKind) (kB :: CellKind) ->
            lookupCell (applyCellEntries (planCells (planCommute u kA v kB)) cs) v :~: Nothing
        delComm kA kB =
            trans
                ( lookupApplyCellEntriesDisjoint
                    [MkCellEntry (SplitL u) (Just kB), MkCellEntry (SplitR u) (Just kB), MkCellEntry (SplitL v) (Just kA), MkCellEntry (SplitR v) (Just kA)]
                    v
                    (setCell v Nothing (setCell u Nothing cs))
                    (CDFCons nV_SLU (CDFCons nV_SRU (CDFCons nV_SLV (CDFCons nV_SRV CDFNil))))
                )
                (lookupSetCellSame v Nothing (setCell u Nothing cs))
        delAnn :: lookupCell (applyCellEntries (planCells (planAnnihilate u v)) cs) v :~: Nothing
        delAnn = lookupSetCellSame v Nothing (setCell u Nothing cs)
        delEraU :: lookupCell (applyCellEntries (planCells (planEraBin u v)) cs) v :~: Nothing
        delEraU =
            trans
                ( lookupApplyCellEntriesDisjoint
                    [MkCellEntry (SplitL v) (Just CKEra), MkCellEntry (SplitR v) (Just CKEra)]
                    v
                    (setCell v Nothing (setCell u Nothing cs))
                    (CDFCons nV_SLV (CDFCons nV_SRV CDFNil))
                )
                (lookupSetCellSame v Nothing (setCell u Nothing cs))
        delEraV :: lookupCell (applyCellEntries (planCells (planEraBin v u)) cs) v :~: Nothing
        delEraV =
            trans
                ( lookupApplyCellEntriesDisjoint
                    [MkCellEntry u Nothing, MkCellEntry (SplitL u) (Just CKEra), MkCellEntry (SplitR u) (Just CKEra)]
                    v
                    (setCell v Nothing cs)
                    (CDFCons nVU (CDFCons nV_SLU (CDFCons nV_SRU CDFNil)))
                )
                (lookupSetCellSame v Nothing cs)
     in case ku of
            CKCon -> case kv of
                CKCon -> delAnn
                CKDup l -> delComm CKCon (CKDup l)
                CKEra -> delEraV
            CKDup l1 -> case kv of
                CKCon -> delComm (CKDup l1) CKCon
                CKDup l2 -> case decBool (eqNat l1 l2) of
                    DBTrue eq -> case eq of Refl -> delAnn
                    DBFalse eq -> case eq of Refl -> delComm (CKDup l1) (CKDup l2)
                CKEra -> delEraV
            CKEra -> case kv of
                CKEra -> delAnn
                CKCon -> delEraU
                CKDup _ -> delEraU

-- | Named result bundle for live-cell classification in 'stepPairPreservesValid'.
type ClassifyLiveRes :: CellStore -> WireStore -> CellId -> CellId -> CellId -> Type
data ClassifyLiveRes cs ws u v d where
    MkClassifyLiveRes ::
        forall {cs :: CellStore} {ws :: WireStore} {u :: CellId} {v :: CellId} {d :: CellId}.
        CellOutsideFootprint d u v ->
        lookupCell cs d :~: Nothing ->
        (foreach (s :: Slot) -> lookupWire ws (EPort d s) :~: Nothing) ->
        ClassifyLiveRes cs ws u v d

-- | Named pair of split-child non-equality proofs.
type SplitPairNeq :: CellId -> CellId -> Type
data SplitPairNeq d t where
    MkSplitPairNeq ::
        forall {d :: CellId} {t :: CellId}.
        (d :~: SplitL t -> Void) ->
        (d :~: SplitR t -> Void) ->
        SplitPairNeq d t

-- | Unfold 'applyRedexPlan' on an arbitrary 'RedexPlan' via 'planCells' and 'planOps'.
applyRedexPlanDef ::
    foreach (pl :: RedexPlan) (cs :: CellStore) (ws :: WireStore) ->
    applyRedexPlan pl (MkINet cs ws) :~: MkINet (applyCellEntries (planCells pl) cs) (applyWireOps (planOps pl) ws)
applyRedexPlanDef (MkRedexPlan _ _) _ _ = Refl

-- | Reducing any active pair preserves 'ValidNet' ('ValidWiring' and 'PrefixFree').
stepPairPreservesValid ::
    foreach (net :: INet) (u :: CellId) (v :: CellId) ->
    ValidNet net ->
    IsActivePair net u v ->
    ValidNet (stepPair (MkActivePair u v) net)
stepPairPreservesValid net@(MkINet cs ws) u v vn@(MkValidNet vw pf) ap@(MkIsActivePair ikU ikV neq eqU eqV _) =
    case ikU of
        MkIsCellKind ku -> case ikV of
            MkIsCellKind kv ->
                let opsR = planRedexOpsReady net u v vn ap
                    noUV :: isStrictAncestor u v :~: True -> Void
                    noUV = pfNoLiveStrictAnc pf u v ku kv eqU eqV
                    noVU :: isStrictAncestor v u :~: True -> Void
                    noVU = pfNoLiveStrictAnc pf v u kv ku eqV eqU
                    go ::
                        foreach (pl :: RedexPlan) (cs' :: CellStore) ->
                        pl :~: planRedexKinds u ku v kv ->
                        cs' :~: applyCellEntries (planCells pl) cs ->
                        OpsReady (planOps pl) ws ->
                        ValidNet (MkINet cs' (applyWireOps (planOps pl) ws))
                    go pl cs' Refl Refl opsR' =
                        let vw' = applyWireOpsValid (planOps pl) ws vw opsR'
                            classifyLive ::
                                foreach (c :: CellId) (d :: CellId) (kc :: CellKind) ->
                                lookupCell cs' c :~: Just kc ->
                                isStrictAncestor c d :~: True ->
                                ClassifyLiveRes cs ws u v d
                            classifyLive c d kc eqC' ancCD =
                                let ancParent ::
                                        foreach (w :: CellId) (kw :: CellKind) ->
                                        lookupCell cs w :~: Just kw ->
                                        isStrictAncestor w d :~: True ->
                                        ClassifyLiveRes cs ws u v d
                                    ancParent w kw eqW ancWD =
                                        let nDU :: d :~: u -> Void
                                            nDU Refl = pfNoLiveStrictAnc pf w u kw ku eqW eqU ancWD
                                            nDV :: d :~: v -> Void
                                            nDV Refl = pfNoLiveStrictAnc pf w v kw kv eqW eqV ancWD
                                            notDesc ::
                                                foreach (t :: CellId) ->
                                                (c :~: t -> Void) ->
                                                (isStrictAncestor c t :~: True -> Void) ->
                                                SplitPairNeq d t
                                            notDesc t nCT nAncCT =
                                                MkSplitPairNeq
                                                    ( \case
                                                        Refl -> case decBool (eqCellId c t) of
                                                            DBTrue eq1 -> nCT (eqCellIdSound c t eq1)
                                                            DBFalse eq1 -> nAncCT (ancestorEqNotEqToStrict c t eq1 ancCD)
                                                    )
                                                    ( \case
                                                        Refl -> case decBool (eqCellId c t) of
                                                            DBTrue eq1 -> nCT (eqCellIdSound c t eq1)
                                                            DBFalse eq1 -> nAncCT (ancestorEqNotEqToStrict c t eq1 ancCD)
                                                    )
                                            nCU :: c :~: u -> Void
                                            nCU Refl = case trans (sym eqC') (planDeletesU u ku v kv cs neq noUV noVU) of {}
                                            nCV :: c :~: v -> Void
                                            nCV Refl = case trans (sym eqC') (planDeletesV u ku v kv cs neq noUV noVU) of {}
                                            nAncCU :: isStrictAncestor c u :~: True -> Void
                                            nAncCU ancCU =
                                                case decBool (eqCellId c (SplitL u)) of
                                                    DBTrue e1 -> case eqCellIdSound c (SplitL u) e1 of
                                                        Refl -> notStrictAncestorSelf u (isStrictAncestorTrans u (SplitL u) u (isStrictAncestorToEq u (SplitL u) (isStrictAncestorSplitL u)) ancCU)
                                                    DBFalse e1 ->
                                                        let n1 :: c :~: SplitL u -> Void
                                                            n1 Refl = case trans (sym e1) (eqCellIdRefl c) of {}
                                                         in case decBool (eqCellId c (SplitR u)) of
                                                                DBTrue e2 -> case eqCellIdSound c (SplitR u) e2 of
                                                                    Refl -> notStrictAncestorSelf u (isStrictAncestorTrans u (SplitR u) u (isStrictAncestorToEq u (SplitR u) (isStrictAncestorSplitR u)) ancCU)
                                                                DBFalse e2 ->
                                                                    let n2 :: c :~: SplitR u -> Void
                                                                        n2 Refl = case trans (sym e2) (eqCellIdRefl c) of {}
                                                                     in case decBool (eqCellId c (SplitL v)) of
                                                                            DBTrue e3 -> case eqCellIdSound c (SplitL v) e3 of
                                                                                Refl -> noVU (isStrictAncestorTrans v (SplitL v) u (isStrictAncestorToEq v (SplitL v) (isStrictAncestorSplitL v)) ancCU)
                                                                            DBFalse e3 ->
                                                                                let n3 :: c :~: SplitL v -> Void
                                                                                    n3 Refl = case trans (sym e3) (eqCellIdRefl c) of {}
                                                                                 in case decBool (eqCellId c (SplitR v)) of
                                                                                        DBTrue e4 -> case eqCellIdSound c (SplitR v) e4 of
                                                                                            Refl -> noVU (isStrictAncestorTrans v (SplitR v) u (isStrictAncestorToEq v (SplitR v) (isStrictAncestorSplitR v)) ancCU)
                                                                                        DBFalse e4 ->
                                                                                            let n4 :: c :~: SplitR v -> Void
                                                                                                n4 Refl = case trans (sym e4) (eqCellIdRefl c) of {}
                                                                                                eqOldC = trans (sym (lookupApplyCellEntriesDisjoint (planCells pl) c cs (planCellsDisjointOutside u ku v kv c (MkCellOutside nCU nCV n1 n2 n3 n4)))) eqC'
                                                                                             in pfNoLiveStrictAnc pf c u kc ku eqOldC eqU ancCU
                                            nAncCV :: isStrictAncestor c v :~: True -> Void
                                            nAncCV ancCV =
                                                case decBool (eqCellId c (SplitL u)) of
                                                    DBTrue e1 -> case eqCellIdSound c (SplitL u) e1 of
                                                        Refl -> noUV (isStrictAncestorTrans u (SplitL u) v (isStrictAncestorToEq u (SplitL u) (isStrictAncestorSplitL u)) ancCV)
                                                    DBFalse e1 ->
                                                        let n1 :: c :~: SplitL u -> Void
                                                            n1 Refl = case trans (sym e1) (eqCellIdRefl c) of {}
                                                         in case decBool (eqCellId c (SplitR u)) of
                                                                DBTrue e2 -> case eqCellIdSound c (SplitR u) e2 of
                                                                    Refl -> noUV (isStrictAncestorTrans u (SplitR u) v (isStrictAncestorToEq u (SplitR u) (isStrictAncestorSplitR u)) ancCV)
                                                                DBFalse e2 ->
                                                                    let n2 :: c :~: SplitR u -> Void
                                                                        n2 Refl = case trans (sym e2) (eqCellIdRefl c) of {}
                                                                     in case decBool (eqCellId c (SplitL v)) of
                                                                            DBTrue e3 -> case eqCellIdSound c (SplitL v) e3 of
                                                                                Refl -> notStrictAncestorSelf v (isStrictAncestorTrans v (SplitL v) v (isStrictAncestorToEq v (SplitL v) (isStrictAncestorSplitL v)) ancCV)
                                                                            DBFalse e3 ->
                                                                                let n3 :: c :~: SplitL v -> Void
                                                                                    n3 Refl = case trans (sym e3) (eqCellIdRefl c) of {}
                                                                                 in case decBool (eqCellId c (SplitR v)) of
                                                                                        DBTrue e4 -> case eqCellIdSound c (SplitR v) e4 of
                                                                                            Refl -> notStrictAncestorSelf v (isStrictAncestorTrans v (SplitR v) v (isStrictAncestorToEq v (SplitR v) (isStrictAncestorSplitR v)) ancCV)
                                                                                        DBFalse e4 ->
                                                                                            let n4 :: c :~: SplitR v -> Void
                                                                                                n4 Refl = case trans (sym e4) (eqCellIdRefl c) of {}
                                                                                                eqOldC = trans (sym (lookupApplyCellEntriesDisjoint (planCells pl) c cs (planCellsDisjointOutside u ku v kv c (MkCellOutside nCU nCV n1 n2 n3 n4)))) eqC'
                                                                                             in pfNoLiveStrictAnc pf c v kc kv eqOldC eqV ancCV
                                         in case notDesc u nCU nAncCU of
                                                MkSplitPairNeq nDLU nDRU -> case notDesc v nCV nAncCV of
                                                    MkSplitPairNeq nDLV nDRV ->
                                                        MkClassifyLiveRes
                                                            (MkCellOutside nDU nDV nDLU nDRU nDLV nDRV)
                                                            (pfCell pf w d kw eqW ancWD)
                                                            (\s -> pfWire pf w d kw s eqW ancWD)
                                 in case decBool (eqCellId c (SplitL u)) of
                                        DBTrue e1 -> case eqCellIdSound c (SplitL u) e1 of
                                            Refl -> ancParent u ku eqU (isStrictAncestorTrans u (SplitL u) d (isStrictAncestorToEq u (SplitL u) (isStrictAncestorSplitL u)) ancCD)
                                        DBFalse e1 ->
                                            let n1 :: c :~: SplitL u -> Void
                                                n1 Refl = case trans (sym e1) (eqCellIdRefl c) of {}
                                             in case decBool (eqCellId c (SplitR u)) of
                                                    DBTrue e2 -> case eqCellIdSound c (SplitR u) e2 of
                                                        Refl -> ancParent u ku eqU (isStrictAncestorTrans u (SplitR u) d (isStrictAncestorToEq u (SplitR u) (isStrictAncestorSplitR u)) ancCD)
                                                    DBFalse e2 ->
                                                        let n2 :: c :~: SplitR u -> Void
                                                            n2 Refl = case trans (sym e2) (eqCellIdRefl c) of {}
                                                         in case decBool (eqCellId c (SplitL v)) of
                                                                DBTrue e3 -> case eqCellIdSound c (SplitL v) e3 of
                                                                    Refl -> ancParent v kv eqV (isStrictAncestorTrans v (SplitL v) d (isStrictAncestorToEq v (SplitL v) (isStrictAncestorSplitL v)) ancCD)
                                                                DBFalse e3 ->
                                                                    let n3 :: c :~: SplitL v -> Void
                                                                        n3 Refl = case trans (sym e3) (eqCellIdRefl c) of {}
                                                                     in case decBool (eqCellId c (SplitR v)) of
                                                                            DBTrue e4 -> case eqCellIdSound c (SplitR v) e4 of
                                                                                Refl -> ancParent v kv eqV (isStrictAncestorTrans v (SplitR v) d (isStrictAncestorToEq v (SplitR v) (isStrictAncestorSplitR v)) ancCD)
                                                                            DBFalse e4 ->
                                                                                let n4 :: c :~: SplitR v -> Void
                                                                                    n4 Refl = case trans (sym e4) (eqCellIdRefl c) of {}
                                                                                    nCU :: c :~: u -> Void
                                                                                    nCU Refl = case trans (sym eqC') (planDeletesU u ku v kv cs neq noUV noVU) of {}
                                                                                    nCV :: c :~: v -> Void
                                                                                    nCV Refl = case trans (sym eqC') (planDeletesV u ku v kv cs neq noUV noVU) of {}
                                                                                    eqOldC = trans (sym (lookupApplyCellEntriesDisjoint (planCells pl) c cs (planCellsDisjointOutside u ku v kv c (MkCellOutside nCU nCV n1 n2 n3 n4)))) eqC'
                                                                                 in ancParent c kc eqOldC ancCD
                         in MkValidNet
                                vw'
                                ( MkPrefixFree
                                    { pfCell = \c d kc eqC' ancCD ->
                                        case classifyLive c d kc eqC' ancCD of
                                            MkClassifyLiveRes outD eqDN _ ->
                                                trans (lookupApplyCellEntriesDisjoint (planCells pl) d cs (planCellsDisjointOutside u ku v kv d outD)) eqDN
                                    , pfWire = \c d kc s eqC' ancCD ->
                                        case classifyLive c d kc eqC' ancCD of
                                            MkClassifyLiveRes outD _ eqWN ->
                                                applyWireOpsPreservesNothing (planOps pl) ws (EPort d s) vw opsR' (planOpsDisjointOutside u ku v kv d s outD) (eqWN s)
                                    }
                                )
                 in case eqU of
                        Refl -> case eqV of
                            Refl -> case applyRedexPlanDef (planRedexKinds u ku v kv) cs ws of
                                Refl -> go (planRedexKinds u ku v kv) (applyCellEntries (planCells (planRedexKinds u ku v kv)) cs) Refl Refl opsR

-- | Any live cell @x@ distinct from active pair @(u, v)@ lies strictly outside the 6-cell footprint of @(u, v)@.
liveCellOutsideFootprint ::
    forall {cs :: CellStore} {ws :: WireStore}.
    PrefixFree cs ws ->
    foreach (u :: CellId) (ku :: CellKind) (v :: CellId) (kv :: CellKind) (x :: CellId) (kx :: CellKind) ->
    lookupCell cs u :~: Just ku ->
    lookupCell cs v :~: Just kv ->
    lookupCell cs x :~: Just kx ->
    (x :~: u -> Void) ->
    (x :~: v -> Void) ->
    CellOutsideFootprint x u v
liveCellOutsideFootprint pf u ku v kv x kx eqU eqV eqX nXU nXV =
    MkCellOutside
        nXU
        nXV
        (\e -> pfNoLiveStrictAnc pf u x ku kx eqU eqX (case e of Refl -> isStrictAncestorSplitL u))
        (\e -> pfNoLiveStrictAnc pf u x ku kx eqU eqX (case e of Refl -> isStrictAncestorSplitR u))
        (\e -> pfNoLiveStrictAnc pf v x kv kx eqV eqX (case e of Refl -> isStrictAncestorSplitL v))
        (\e -> pfNoLiveStrictAnc pf v x kv kx eqV eqX (case e of Refl -> isStrictAncestorSplitR v))

-- | Reducing active pair @(u1, v1)@ preserves the activity of any disjoint active pair @(u2, v2)@.
disjointPairStaysActive ::
    foreach (net :: INet) (u1 :: CellId) (v1 :: CellId) (u2 :: CellId) (v2 :: CellId) ->
    ValidNet net ->
    IsActivePair net u1 v1 ->
    IsActivePair net u2 v2 ->
    DisjointPairs (MkActivePair u1 v1) (MkActivePair u2 v2) ->
    IsActivePair (stepPair (MkActivePair u1 v1) net) u2 v2
disjointPairStaysActive net@(MkINet cs ws) u1 v1 u2 v2 vn@(MkValidNet vw pf) ap1@(MkIsActivePair ikU1 ikV1 _ eqU1 eqV1 _) (MkIsActivePair ikU2 ikV2 neq2 eqU2 eqV2 eqUV2) (MkDisjointPairs d11 d12 d21 d22) =
    case ikU1 of
        MkIsCellKind ku1 -> case ikV1 of
            MkIsCellKind kv1 -> case ikU2 of
                MkIsCellKind ku2 -> case ikV2 of
                    MkIsCellKind kv2 ->
                        let opsR1 = planRedexOpsReady net u1 v1 vn ap1
                            outU2 = liveCellOutsideFootprint pf u1 ku1 v1 kv1 u2 ku2 eqU1 eqV1 eqU2 (\e -> d11 (sym e)) (\e -> d21 (sym e))
                            outV2 = liveCellOutsideFootprint pf u1 ku1 v1 kv1 v2 kv2 eqU1 eqV1 eqV2 (\e -> d12 (sym e)) (\e -> d22 (sym e))
                         in case eqU1 of
                                Refl -> case eqV1 of
                                    Refl -> case applyRedexPlanDef (planRedexKinds u1 ku1 v1 kv1) cs ws of
                                        Refl ->
                                            MkIsActivePair
                                                (MkIsCellKind ku2)
                                                (MkIsCellKind kv2)
                                                neq2
                                                (trans (lookupApplyCellEntriesDisjoint (planCells (planRedexKinds u1 ku1 v1 kv1)) u2 cs (planCellsDisjointOutside u1 ku1 v1 kv1 u2 outU2)) eqU2)
                                                (trans (lookupApplyCellEntriesDisjoint (planCells (planRedexKinds u1 ku1 v1 kv1)) v2 cs (planCellsDisjointOutside u1 ku1 v1 kv1 v2 outV2)) eqV2)
                                                ( applyWireOpsPreservesPair
                                                    (planOps (planRedexKinds u1 ku1 v1 kv1))
                                                    ws
                                                    (EPort u2 SPrin)
                                                    (EPort v2 SPrin)
                                                    vw
                                                    opsR1
                                                    (planOpsDisjointOutside u1 ku1 v1 kv1 u2 SPrin outU2)
                                                    (planOpsDisjointOutside u1 ku1 v1 kv1 v2 SPrin outV2)
                                                    eqUV2
                                                )

-- | Reducing @(u1, v1)@ leaves 'planRedex' for any disjoint active pair @(u2, v2)@ literally identical.
disjointPlanInvariant ::
    foreach (net :: INet) (u1 :: CellId) (v1 :: CellId) (u2 :: CellId) (v2 :: CellId) ->
    ValidNet net ->
    IsActivePair net u1 v1 ->
    IsActivePair net u2 v2 ->
    DisjointPairs (MkActivePair u1 v1) (MkActivePair u2 v2) ->
    planRedex (stepPair (MkActivePair u1 v1) net) (MkActivePair u2 v2) :~: planRedex net (MkActivePair u2 v2)
disjointPlanInvariant (MkINet cs ws) u1 v1 u2 v2 (MkValidNet _ pf) (MkIsActivePair ikU1 ikV1 _ eqU1 eqV1 _) (MkIsActivePair ikU2 ikV2 _ eqU2 eqV2 _) (MkDisjointPairs d11 d12 d21 d22) =
    case ikU1 of
        MkIsCellKind ku1 -> case ikV1 of
            MkIsCellKind kv1 -> case ikU2 of
                MkIsCellKind ku2 -> case ikV2 of
                    MkIsCellKind kv2 ->
                        let outU2 = liveCellOutsideFootprint pf u1 ku1 v1 kv1 u2 ku2 eqU1 eqV1 eqU2 (\e -> d11 (sym e)) (\e -> d21 (sym e))
                            outV2 = liveCellOutsideFootprint pf u1 ku1 v1 kv1 v2 kv2 eqU1 eqV1 eqV2 (\e -> d12 (sym e)) (\e -> d22 (sym e))
                         in case eqU1 of
                                Refl -> case eqV1 of
                                    Refl -> case applyRedexPlanDef (planRedexKinds u1 ku1 v1 kv1) cs ws of
                                        Refl ->
                                            case lookupApplyCellEntriesDisjoint (planCells (planRedexKinds u1 ku1 v1 kv1)) u2 cs (planCellsDisjointOutside u1 ku1 v1 kv1 u2 outU2) of
                                                Refl -> case lookupApplyCellEntriesDisjoint (planCells (planRedexKinds u1 ku1 v1 kv1)) v2 cs (planCellsDisjointOutside u1 ku1 v1 kv1 v2 outV2) of
                                                    Refl -> Refl

-- | Named 6-cell footprint disjointness bundle.
type Footprint6 :: CellId -> CellId -> CellId -> CellId -> Type
data Footprint6 u1 v1 u2 v2 where
    MkFootprint6 ::
        forall {u1 :: CellId} {v1 :: CellId} {u2 :: CellId} {v2 :: CellId}.
        CellOutsideFootprint u1 u2 v2 ->
        CellOutsideFootprint v1 u2 v2 ->
        CellOutsideFootprint (SplitL u1) u2 v2 ->
        CellOutsideFootprint (SplitR u1) u2 v2 ->
        CellOutsideFootprint (SplitL v1) u2 v2 ->
        CellOutsideFootprint (SplitR v1) u2 v2 ->
        Footprint6 u1 v1 u2 v2

-- | Witness that every cell in the 6-cell footprint of @(u1, v1)@ is outside the 6-cell footprint of @(u2, v2)@.
footprintPairDisjoint ::
    forall {cs :: CellStore} {ws :: WireStore}.
    PrefixFree cs ws ->
    foreach (u1 :: CellId) (ku1 :: CellKind) (v1 :: CellId) (kv1 :: CellKind) (u2 :: CellId) (ku2 :: CellKind) (v2 :: CellId) (kv2 :: CellKind) ->
    lookupCell cs u1 :~: Just ku1 ->
    lookupCell cs v1 :~: Just kv1 ->
    lookupCell cs u2 :~: Just ku2 ->
    lookupCell cs v2 :~: Just kv2 ->
    DisjointPairs (MkActivePair u1 v1) (MkActivePair u2 v2) ->
    Footprint6 u1 v1 u2 v2
footprintPairDisjoint pf u1 ku1 v1 kv1 u2 ku2 v2 kv2 eqU1 eqV1 eqU2 eqV2 (MkDisjointPairs d11 d12 d21 d22) =
    let oU1 = liveCellOutsideFootprint pf u2 ku2 v2 kv2 u1 ku1 eqU2 eqV2 eqU1 d11 d12
        oV1 = liveCellOutsideFootprint pf u2 ku2 v2 kv2 v1 kv1 eqU2 eqV2 eqV1 d21 d22
        oSLU1 =
            MkCellOutside
                (\e -> pfNoLiveStrictAnc pf u1 u2 ku1 ku2 eqU1 eqU2 (case e of Refl -> isStrictAncestorSplitL u1))
                (\e -> pfNoLiveStrictAnc pf u1 v2 ku1 kv2 eqU1 eqV2 (case e of Refl -> isStrictAncestorSplitL u1))
                (\Refl -> d11 Refl)
                (\case {})
                (\Refl -> d12 Refl)
                (\case {})
        oSRU1 =
            MkCellOutside
                (\e -> pfNoLiveStrictAnc pf u1 u2 ku1 ku2 eqU1 eqU2 (case e of Refl -> isStrictAncestorSplitR u1))
                (\e -> pfNoLiveStrictAnc pf u1 v2 ku1 kv2 eqU1 eqV2 (case e of Refl -> isStrictAncestorSplitR u1))
                (\case {})
                (\Refl -> d11 Refl)
                (\case {})
                (\Refl -> d12 Refl)
        oSLV1 =
            MkCellOutside
                (\e -> pfNoLiveStrictAnc pf v1 u2 kv1 ku2 eqV1 eqU2 (case e of Refl -> isStrictAncestorSplitL v1))
                (\e -> pfNoLiveStrictAnc pf v1 v2 kv1 kv2 eqV1 eqV2 (case e of Refl -> isStrictAncestorSplitL v1))
                (\Refl -> d21 Refl)
                (\case {})
                (\Refl -> d22 Refl)
                (\case {})
        oSRV1 =
            MkCellOutside
                (\e -> pfNoLiveStrictAnc pf v1 u2 kv1 ku2 eqV1 eqU2 (case e of Refl -> isStrictAncestorSplitR v1))
                (\e -> pfNoLiveStrictAnc pf v1 v2 kv1 kv2 eqV1 eqV2 (case e of Refl -> isStrictAncestorSplitR v1))
                (\case {})
                (\Refl -> d21 Refl)
                (\case {})
                (\Refl -> d22 Refl)
     in MkFootprint6 oU1 oV1 oSLU1 oSRU1 oSLV1 oSRV1

-- | Lift two 'EndpointDisjointFromOps' proofs for an op's endpoints to 'OpDisjointFromList'.
mkOpDisjointList ::
    foreach (op :: WireOp) (ops :: List WireOp) ->
    EndpointDisjointFromOps (opEnd1 op) ops ->
    EndpointDisjointFromOps (opEnd2 op) ops ->
    OpDisjointFromList op ops
mkOpDisjointList _ [] EDONil EDONil = ODLNil
mkOpDisjointList op (_ : rest) (EDOCons a1 a2 r1) (EDOCons b1 b2 r2) =
    ODLCons (MkDisjointOp a1 a2 b1 b2) (mkOpDisjointList op rest r1 r2)

-- | Named pair of cell-entry and wire-op disjointness witnesses for two plans.
type PlansApartRes :: RedexPlan -> RedexPlan -> Type
data PlansApartRes p1 p2 where
    MkPlansApartRes ::
        forall {p1 :: RedexPlan} {p2 :: RedexPlan}.
        DisjointCellEntries (planCells p1) (planCells p2) ->
        DisjointOps (planOps p1) (planOps p2) ->
        PlansApartRes p1 p2

-- | Build 'DisjointCellEntries' and 'DisjointOps' for two disjoint active pairs' redex plans.
disjointPlansApart ::
    forall {cs :: CellStore} {ws :: WireStore}.
    PrefixFree cs ws ->
    foreach (u1 :: CellId) (ku1 :: CellKind) (v1 :: CellId) (kv1 :: CellKind) (u2 :: CellId) (ku2 :: CellKind) (v2 :: CellId) (kv2 :: CellKind) ->
    lookupCell cs u1 :~: Just ku1 ->
    lookupCell cs v1 :~: Just kv1 ->
    lookupCell cs u2 :~: Just ku2 ->
    lookupCell cs v2 :~: Just kv2 ->
    DisjointPairs (MkActivePair u1 v1) (MkActivePair u2 v2) ->
    PlansApartRes (planRedexKinds u1 ku1 v1 kv1) (planRedexKinds u2 ku2 v2 kv2)
disjointPlansApart pf u1 ku1 v1 kv1 u2 ku2 v2 kv2 eqU1 eqV1 eqU2 eqV2 disj =
    case footprintPairDisjoint pf u1 ku1 v1 kv1 u2 ku2 v2 kv2 eqU1 eqV1 eqU2 eqV2 disj of
        MkFootprint6 oU1 oV1 oSLU1 oSRU1 oSLV1 oSRV1 ->
            let cD :: foreach (x :: CellId) -> CellOutsideFootprint x u2 v2 -> CellDisjointFrom x (planCells (planRedexKinds u2 ku2 v2 kv2))
                cD x = planCellsDisjointOutside u2 ku2 v2 kv2 x
                eD :: foreach (x :: CellId) (s :: Slot) -> CellOutsideFootprint x u2 v2 -> EndpointDisjointFromOps (EPort x s) (planOps (planRedexKinds u2 ku2 v2 kv2))
                eD x s = planOpsDisjointOutside u2 ku2 v2 kv2 x s
                oD ::
                    foreach (op :: WireOp) ->
                    EndpointDisjointFromOps (opEnd1 op) (planOps (planRedexKinds u2 ku2 v2 kv2)) ->
                    EndpointDisjointFromOps (opEnd2 op) (planOps (planRedexKinds u2 ku2 v2 kv2)) ->
                    OpDisjointFromList op (planOps (planRedexKinds u2 ku2 v2 kv2))
                oD op = mkOpDisjointList op (planOps (planRedexKinds u2 ku2 v2 kv2))
                annCells = DCECons (cD u1 oU1) (DCECons (cD v1 oV1) DCENil)
                annOps =
                    DOCons
                        (oD (WODisconnect (EPort u1 SPrin) (EPort v1 SPrin)) (eD u1 SPrin oU1) (eD v1 SPrin oV1))
                        ( DOCons
                            (oD (WOSplice (EPort u1 SAux1) (EPort v1 SAux1)) (eD u1 SAux1 oU1) (eD v1 SAux1 oV1))
                            (DOCons (oD (WOSplice (EPort u1 SAux2) (EPort v1 SAux2)) (eD u1 SAux2 oU1) (eD v1 SAux2 oV1)) DONil)
                        )
                commCells ::
                    forall (kA :: CellKind) (kB :: CellKind).
                    DisjointCellEntries
                        [MkCellEntry u1 Nothing, MkCellEntry v1 Nothing, MkCellEntry (SplitL u1) (Just kB), MkCellEntry (SplitR u1) (Just kB), MkCellEntry (SplitL v1) (Just kA), MkCellEntry (SplitR v1) (Just kA)]
                        (planCells (planRedexKinds u2 ku2 v2 kv2))
                commCells =
                    DCECons (cD u1 oU1) (DCECons (cD v1 oV1) (DCECons (cD (SplitL u1) oSLU1) (DCECons (cD (SplitR u1) oSRU1) (DCECons (cD (SplitL v1) oSLV1) (DCECons (cD (SplitR v1) oSRV1) DCENil)))))
                commOps =
                    DOCons
                        (oD (WODisconnect (EPort u1 SPrin) (EPort v1 SPrin)) (eD u1 SPrin oU1) (eD v1 SPrin oV1))
                        ( DOCons
                            (oD (WOConnectFresh (EPort (SplitL u1) SAux1) (EPort (SplitL v1) SAux1)) (eD (SplitL u1) SAux1 oSLU1) (eD (SplitL v1) SAux1 oSLV1))
                            ( DOCons
                                (oD (WOConnectFresh (EPort (SplitL u1) SAux2) (EPort (SplitR v1) SAux1)) (eD (SplitL u1) SAux2 oSLU1) (eD (SplitR v1) SAux1 oSRV1))
                                ( DOCons
                                    (oD (WOConnectFresh (EPort (SplitR u1) SAux1) (EPort (SplitL v1) SAux2)) (eD (SplitR u1) SAux1 oSRU1) (eD (SplitL v1) SAux2 oSLV1))
                                    ( DOCons
                                        (oD (WOConnectFresh (EPort (SplitR u1) SAux2) (EPort (SplitR v1) SAux2)) (eD (SplitR u1) SAux2 oSRU1) (eD (SplitR v1) SAux2 oSRV1))
                                        ( DOCons
                                            (oD (WORedirect (EPort u1 SAux1) (EPort (SplitL u1) SPrin)) (eD u1 SAux1 oU1) (eD (SplitL u1) SPrin oSLU1))
                                            ( DOCons
                                                (oD (WORedirect (EPort u1 SAux2) (EPort (SplitR u1) SPrin)) (eD u1 SAux2 oU1) (eD (SplitR u1) SPrin oSRU1))
                                                ( DOCons
                                                    (oD (WORedirect (EPort v1 SAux1) (EPort (SplitL v1) SPrin)) (eD v1 SAux1 oV1) (eD (SplitL v1) SPrin oSLV1))
                                                    (DOCons (oD (WORedirect (EPort v1 SAux2) (EPort (SplitR v1) SPrin)) (eD v1 SAux2 oV1) (eD (SplitR v1) SPrin oSRV1)) DONil)
                                                )
                                            )
                                        )
                                    )
                                )
                            )
                        )
                eraUCells = DCECons (cD u1 oU1) (DCECons (cD v1 oV1) (DCECons (cD (SplitL v1) oSLV1) (DCECons (cD (SplitR v1) oSRV1) DCENil)))
                eraUOps =
                    DOCons
                        (oD (WODisconnect (EPort u1 SPrin) (EPort v1 SPrin)) (eD u1 SPrin oU1) (eD v1 SPrin oV1))
                        ( DOCons
                            (oD (WORedirect (EPort v1 SAux1) (EPort (SplitL v1) SPrin)) (eD v1 SAux1 oV1) (eD (SplitL v1) SPrin oSLV1))
                            (DOCons (oD (WORedirect (EPort v1 SAux2) (EPort (SplitR v1) SPrin)) (eD v1 SAux2 oV1) (eD (SplitR v1) SPrin oSRV1)) DONil)
                        )
                eraVCells = DCECons (cD v1 oV1) (DCECons (cD u1 oU1) (DCECons (cD (SplitL u1) oSLU1) (DCECons (cD (SplitR u1) oSRU1) DCENil)))
                eraVOps =
                    DOCons
                        (oD (WODisconnect (EPort v1 SPrin) (EPort u1 SPrin)) (eD v1 SPrin oV1) (eD u1 SPrin oU1))
                        ( DOCons
                            (oD (WORedirect (EPort u1 SAux1) (EPort (SplitL u1) SPrin)) (eD u1 SAux1 oU1) (eD (SplitL u1) SPrin oSLU1))
                            (DOCons (oD (WORedirect (EPort u1 SAux2) (EPort (SplitR u1) SPrin)) (eD u1 SAux2 oU1) (eD (SplitR u1) SPrin oSRU1)) DONil)
                        )
                eraEraOps = DOCons (oD (WODisconnect (EPort u1 SPrin) (EPort v1 SPrin)) (eD u1 SPrin oU1) (eD v1 SPrin oV1)) DONil
             in case ku1 of
                    CKCon -> case kv1 of
                        CKCon -> MkPlansApartRes annCells annOps
                        CKDup _ -> MkPlansApartRes commCells commOps
                        CKEra -> MkPlansApartRes eraVCells eraVOps
                    CKDup l1 -> case kv1 of
                        CKCon -> MkPlansApartRes commCells commOps
                        CKDup l2 -> case decBool (eqNat l1 l2) of
                            DBTrue eq -> case eq of Refl -> MkPlansApartRes annCells annOps
                            DBFalse eq -> case eq of Refl -> MkPlansApartRes commCells commOps
                        CKEra -> MkPlansApartRes eraVCells eraVOps
                    CKEra -> case kv1 of
                        CKEra -> MkPlansApartRes annCells eraEraOps
                        CKCon -> MkPlansApartRes eraUCells eraUOps
                        CKDup _ -> MkPlansApartRes eraUCells eraUOps

{- | Disjoint Active-Pair Diamond Property (Strong Confluence, Lafont 1997):
reducing any two disjoint active pairs @(u1, v1)@ and @(u2, v2)@ in either
order yields extensionally identical interaction nets ('NetEqv').
-}
stepPairCommutes ::
    foreach (net :: INet) (u1 :: CellId) (v1 :: CellId) (u2 :: CellId) (v2 :: CellId) ->
    ValidNet net ->
    IsActivePair net u1 v1 ->
    IsActivePair net u2 v2 ->
    DisjointPairs (MkActivePair u1 v1) (MkActivePair u2 v2) ->
    NetEqv
        (stepPair (MkActivePair u2 v2) (stepPair (MkActivePair u1 v1) net))
        (stepPair (MkActivePair u1 v1) (stepPair (MkActivePair u2 v2) net))
stepPairCommutes net@(MkINet cs ws) u1 v1 u2 v2 vn@(MkValidNet vw pf) ap1@(MkIsActivePair ikU1 ikV1 _ eqU1 eqV1 _) ap2@(MkIsActivePair ikU2 ikV2 _ eqU2 eqV2 _) disj =
    case ikU1 of
        MkIsCellKind ku1 -> case ikV1 of
            MkIsCellKind kv1 -> case ikU2 of
                MkIsCellKind ku2 -> case ikV2 of
                    MkIsCellKind kv2 ->
                        let inv2 = disjointPlanInvariant net u1 v1 u2 v2 vn ap1 ap2 disj
                            inv1 = disjointPlanInvariant net u2 v2 u1 v1 vn ap2 ap1 (disjointPairsSym disj)
                            opsR1 = planRedexOpsReady net u1 v1 vn ap1
                            opsR2 = planRedexOpsReady net u2 v2 vn ap2
                         in case inv2 of
                                Refl -> case inv1 of
                                    Refl -> case eqU1 of
                                        Refl -> case eqV1 of
                                            Refl -> case eqU2 of
                                                Refl -> case eqV2 of
                                                    Refl -> case applyRedexPlanDef (planRedexKinds u1 ku1 v1 kv1) cs ws of
                                                        Refl -> case applyRedexPlanDef (planRedexKinds u2 ku2 v2 kv2) (applyCellEntries (planCells (planRedexKinds u1 ku1 v1 kv1)) cs) (applyWireOps (planOps (planRedexKinds u1 ku1 v1 kv1)) ws) of
                                                            Refl -> case applyRedexPlanDef (planRedexKinds u2 ku2 v2 kv2) cs ws of
                                                                Refl -> case applyRedexPlanDef (planRedexKinds u1 ku1 v1 kv1) (applyCellEntries (planCells (planRedexKinds u2 ku2 v2 kv2)) cs) (applyWireOps (planOps (planRedexKinds u2 ku2 v2 kv2)) ws) of
                                                                    Refl ->
                                                                        case disjointPlansApart pf u1 ku1 v1 kv1 u2 ku2 v2 kv2 eqU1 eqV1 eqU2 eqV2 disj of
                                                                            MkPlansApartRes dCells dOps ->
                                                                                MkNetEqv
                                                                                    (applyCellEntriesCommute (planCells (planRedexKinds u1 ku1 v1 kv1)) (planCells (planRedexKinds u2 ku2 v2 kv2)) cs dCells)
                                                                                    (applyWireOpsCommute (planOps (planRedexKinds u1 ku1 v1 kv1)) (planOps (planRedexKinds u2 ku2 v2 kv2)) ws vw opsR1 opsR2 dOps)

-- | Witness that active pair @p@ is disjoint from every pair in batch @ps@.
type DisjointFromBatch :: ActivePair -> List ActivePair -> Type
data DisjointFromBatch p ps where
    DFBNil :: forall {p :: ActivePair}. DisjointFromBatch p []
    DFBCons ::
        forall {p :: ActivePair} {q :: ActivePair} {rest :: List ActivePair}.
        DisjointPairs p q ->
        DisjointFromBatch p rest ->
        DisjointFromBatch p (q : rest)

-- | Witness that @ps@ is a pairwise-disjoint batch of active pairs in @net@.
type DisjointActiveBatch :: INet -> List ActivePair -> Type
data DisjointActiveBatch net ps where
    DABNil :: forall {net :: INet}. DisjointActiveBatch net []
    DABCons ::
        forall {net :: INet} {u :: CellId} {v :: CellId} {rest :: List ActivePair}.
        IsActivePair net u v ->
        DisjointFromBatch (MkActivePair u v) rest ->
        DisjointActiveBatch net rest ->
        DisjointActiveBatch net (MkActivePair u v : rest)

-- | Named result bundle for 'disjointBatchAfterStep'.
type BatchStepRes :: INet -> CellId -> CellId -> List ActivePair -> Type
data BatchStepRes net u v ps where
    MkBatchStepRes ::
        forall {net :: INet} {u :: CellId} {v :: CellId} {ps :: List ActivePair}.
        DisjointActiveBatch (stepPair (MkActivePair u v) net) ps ->
        planBatch (stepPair (MkActivePair u v) net) ps :~: planBatch net ps ->
        BatchStepRes net u v ps

-- | Stepping a disjoint active pair @p@ preserves 'DisjointActiveBatch' and keeps 'planBatch' identical.
disjointBatchAfterStep ::
    foreach (net :: INet) (u :: CellId) (v :: CellId) (ps :: List ActivePair) ->
    ValidNet net ->
    IsActivePair net u v ->
    DisjointFromBatch (MkActivePair u v) ps ->
    DisjointActiveBatch net ps ->
    BatchStepRes net u v ps
disjointBatchAfterStep _ _ _ [] _ _ DFBNil DABNil = MkBatchStepRes DABNil Refl
disjointBatchAfterStep net u v (MkActivePair u2 v2 : rest) vn ap (DFBCons dHead dRest) (DABCons ap2 d2Rest dabRest) =
    let ap2' = disjointPairStaysActive net u v u2 v2 vn ap ap2 dHead
        eqPl = disjointPlanInvariant net u v u2 v2 vn ap ap2 dHead
     in case disjointBatchAfterStep net u v rest vn ap dRest dabRest of
            MkBatchStepRes dabRest' eqBatch ->
                MkBatchStepRes
                    (DABCons ap2' d2Rest dabRest')
                    ( case eqPl of
                        Refl -> case eqBatch of
                            Refl -> Refl
                    )

{- | Lock-free parallel batch execution soundness: decoding every active pair
in a disjoint batch purely against the frozen initial snapshot produces the
exact same 'INet' as sequential reduction ('stepSeq').
-}
stepParallelLockFreeEqSeq ::
    foreach (ps :: List ActivePair) (net :: INet) ->
    ValidNet net ->
    DisjointActiveBatch net ps ->
    stepParallelLockFree ps net :~: stepSeq ps net
stepParallelLockFreeEqSeq [] _ _ DABNil = Refl
stepParallelLockFreeEqSeq (MkActivePair u v : rest) net vn (DABCons ap dRest dabRest) =
    case disjointBatchAfterStep net u v rest vn ap dRest dabRest of
        MkBatchStepRes dabRest' eqBatch ->
            case eqBatch of
                Refl ->
                    stepParallelLockFreeEqSeq rest (stepPair (MkActivePair u v) net) (stepPairPreservesValid net u v vn ap) dabRest'

-- | Lock-free parallel batch execution preserves 'ValidNet'.
stepParallelPreservesValid ::
    foreach (ps :: List ActivePair) (net :: INet) ->
    ValidNet net ->
    DisjointActiveBatch net ps ->
    ValidNet (stepParallelLockFree ps net)
stepParallelPreservesValid [] _ vn DABNil = vn
stepParallelPreservesValid (MkActivePair u v : rest) net vn (DABCons ap dRest dabRest) =
    case disjointBatchAfterStep net u v rest vn ap dRest dabRest of
        MkBatchStepRes dabRest' eqBatch ->
            case eqBatch of
                Refl ->
                    stepParallelPreservesValid rest (stepPair (MkActivePair u v) net) (stepPairPreservesValid net u v vn ap) dabRest'

-- | 'stepSeq' preserves 'NetEqv'.
stepSeqCong ::
    foreach (ps :: List ActivePair) (n1 :: INet) (n2 :: INet) ->
    NetEqv n1 n2 ->
    NetEqv (stepSeq ps n1) (stepSeq ps n2)
stepSeqCong [] _ _ eqv = eqv
stepSeqCong (p : rest) n1 n2 eqv =
    stepSeqCong rest (stepPair p n1) (stepPair p n2) (stepPairCong p n1 n2 eqv)

-- | Transposing any two adjacent pairs in a disjoint parallel batch yields an extensionally identical net.
stepParallelSwap ::
    foreach (u1 :: CellId) (v1 :: CellId) (u2 :: CellId) (v2 :: CellId) (rest :: List ActivePair) (net :: INet) ->
    ValidNet net ->
    DisjointActiveBatch net (MkActivePair u1 v1 : MkActivePair u2 v2 : rest) ->
    NetEqv
        (stepParallelLockFree (MkActivePair u1 v1 : MkActivePair u2 v2 : rest) net)
        (stepParallelLockFree (MkActivePair u2 v2 : MkActivePair u1 v1 : rest) net)
stepParallelSwap u1 v1 u2 v2 rest net vn dab1@(DABCons ap1 (DFBCons d12 d1Rest) (DABCons ap2 d2Rest dabRest)) =
    let dab2 = DABCons ap2 (DFBCons (disjointPairsSym d12) d2Rest) (DABCons ap1 d1Rest dabRest)
        eq1 = stepParallelLockFreeEqSeq (MkActivePair u1 v1 : MkActivePair u2 v2 : rest) net vn dab1
        eq2 = stepParallelLockFreeEqSeq (MkActivePair u2 v2 : MkActivePair u1 v1 : rest) net vn dab2
        comm12 = stepPairCommutes net u1 v1 u2 v2 vn ap1 ap2 d12
     in case eq1 of
            Refl -> case eq2 of
                Refl ->
                    stepSeqCong
                        rest
                        (stepPair (MkActivePair u2 v2) (stepPair (MkActivePair u1 v1) net))
                        (stepPair (MkActivePair u1 v1) (stepPair (MkActivePair u2 v2) net))
                        comm12

-- | Multi-step active-pair reduction relation up to 'NetEqv'.
type INetSteps :: INet -> INet -> Type
data INetSteps n1 n2 where
    INRefl :: forall {n1 :: INet} {n2 :: INet}. NetEqv n1 n2 -> INetSteps n1 n2
    INStep ::
        forall {n1 :: INet} {n2 :: INet}.
        foreach (u :: CellId) (v :: CellId) ->
        IsActivePair n1 u v ->
        INetSteps (stepPair (MkActivePair u v) n1) n2 ->
        INetSteps n1 n2

-- | Transitivity of 'INetSteps'.
inetStepsTrans ::
    foreach (n1 :: INet) (n2 :: INet) (n3 :: INet) ->
    INetSteps n1 n2 ->
    INetSteps n2 n3 ->
    INetSteps n1 n3
inetStepsTrans n1 n2 _ (INRefl eqv) s23 = inetStepsCong n1 n2 eqv s23
inetStepsTrans n1 n2 n3 (INStep u v ap s12) s23 = INStep u v ap (inetStepsTrans (stepPair (MkActivePair u v) n1) n2 n3 s12 s23)

-- | Left congruence of 'INetSteps' under 'NetEqv'.
inetStepsCong ::
    foreach (n1 :: INet) (n1' :: INet) ->
    forall {n2 :: INet}.
    NetEqv n1 n1' ->
    INetSteps n1' n2 ->
    INetSteps n1 n2
inetStepsCong _ _ eqv (INRefl eqv2) = INRefl (netEqvTrans eqv eqv2)
inetStepsCong n1 n1' eqv@(MkNetEqv (MkCellEqv fc) (MkWireEqv fw)) (INStep u v (MkIsActivePair ikU ikV neq eqU eqV eqUV) rest) =
    case ikU of
        MkIsCellKind ku -> case ikV of
            MkIsCellKind kv ->
                let ap1 = MkIsActivePair (MkIsCellKind ku) (MkIsCellKind kv) neq (trans (fc u) eqU) (trans (fc v) eqV) (trans (fw (EPort u SPrin)) eqUV)
                 in INStep u v ap1 (inetStepsCong (stepPair (MkActivePair u v) n1) (stepPair (MkActivePair u v) n1') (stepPairCong (MkActivePair u v) n1 n1' eqv) rest)

-- ---------------------------------------------------------------------------
-- Pure CON-only linear nets, BCI compilation, and universal beta-contraction
-- ---------------------------------------------------------------------------

-- | Predicate that every live cell in @net@ is a 'CKCon' cell (no 'CKDup', no 'CKEra').
type IsConOnly :: INet -> Type
data IsConOnly net where
    MkIsConOnly ::
        forall {net :: INet}.
        (foreach (c :: CellId) (k :: CellKind) -> lookupCell (netCells net) c :~: Just k -> k :~: CKCon) ->
        IsConOnly net

-- | Every active-pair step on a 'IsConOnly' net is pure @CON-CON@ annihilation and preserves 'IsConOnly'.
stepPairPreservesConOnly ::
    foreach (net :: INet) (u :: CellId) (v :: CellId) ->
    IsConOnly net ->
    IsActivePair net u v ->
    IsConOnly (stepPair (MkActivePair u v) net)
stepPairPreservesConOnly (MkINet cs _) u v (MkIsConOnly only) (MkIsActivePair ikU ikV _ eqU eqV _) =
    case ikU of
        MkIsCellKind ku -> case ikV of
            MkIsCellKind kv -> case only u ku eqU of
                Refl -> case only v kv eqV of
                    Refl -> case eqU of
                        Refl -> case eqV of
                            Refl ->
                                MkIsConOnly
                                    ( \c k eqC ->
                                        case decBool (eqCellId c v) of
                                            DBTrue eV -> case eqCellIdSound c v eV of
                                                Refl -> case trans (sym (lookupSetCellSame v Nothing (setCell u Nothing cs))) eqC of {}
                                            DBFalse eV ->
                                                let nCV :: c :~: v -> Void
                                                    nCV Refl = case trans (sym eV) (eqCellIdRefl c) of {}
                                                 in case decBool (eqCellId c u) of
                                                        DBTrue eU -> case eqCellIdSound c u eU of
                                                            Refl -> case trans (sym (trans (lookupSetCellDiff v Nothing (setCell u Nothing cs) u nCV) (lookupSetCellSame u Nothing cs))) eqC of {}
                                                        DBFalse eU ->
                                                            let nCU :: c :~: u -> Void
                                                                nCU Refl = case trans (sym eU) (eqCellIdRefl c) of {}
                                                             in only c k (trans (sym (trans (lookupSetCellDiff v Nothing (setCell u Nothing cs) c nCV) (lookupSetCellDiff u Nothing cs c nCU))) eqC)
                                    )

-- | Helper: prove every cell entry emitted by 'compileBCIToNetAt' writes 'Just CKCon'.
type EntriesConOnly :: List CellEntry -> Type
data EntriesConOnly ces where
    ECONil :: EntriesConOnly []
    ECOCons ::
        forall {c :: CellId} {rest :: List CellEntry}.
        EntriesConOnly rest ->
        EntriesConOnly (MkCellEntry c (Just CKCon) : rest)

-- | Append preserves 'EntriesConOnly'.
entriesConOnlyAppend ::
    forall {xs :: List CellEntry} {ys :: List CellEntry}.
    EntriesConOnly xs ->
    EntriesConOnly ys ->
    EntriesConOnly (appendCellEntries xs ys)
entriesConOnlyAppend ECONil ys = ys
entriesConOnlyAppend (ECOCons xs) ys = ECOCons (entriesConOnlyAppend xs ys)

-- | Applying 'EntriesConOnly' entries onto a 'CKCon'-only store keeps every live cell 'CKCon'.
applyEntriesConOnly ::
    foreach (ces :: List CellEntry) (cs :: CellStore) ->
    EntriesConOnly ces ->
    (foreach (c :: CellId) (k :: CellKind) -> lookupCell cs c :~: Just k -> k :~: CKCon) ->
    (foreach (c :: CellId) (k :: CellKind) -> lookupCell (applyCellEntries ces cs) c :~: Just k -> k :~: CKCon)
applyEntriesConOnly [] _ ECONil base = base
applyEntriesConOnly (MkCellEntry c (Just CKCon) : rest) cs (ECOCons eRest) base =
    applyEntriesConOnly
        rest
        (setCell c (Just CKCon) cs)
        eRest
        ( \x k eqX ->
            case decBool (eqCellId x c) of
                DBTrue eXC -> case eqCellIdSound x c eXC of
                    Refl -> case trans (sym (lookupSetCellSame c (Just CKCon) cs)) eqX of
                        Refl -> Refl
                DBFalse eXC ->
                    let nXC :: x :~: c -> Void
                        nXC Refl = case trans (sym eXC) (eqCellIdRefl x) of {}
                     in base x k (trans (sym (lookupSetCellDiff c (Just CKCon) cs x nXC)) eqX)
        )

-- | Every fragment produced by 'compileBCIToNetAt' emits only 'CKCon' cells.
compileBCIToNetAtConOnly ::
    foreach (t :: HTerm) (p :: CellId) (out :: Endpoint) (res :: CompileNetOut) ->
    compileBCIToNetAt p out t :~: Just res ->
    EntriesConOnly (compileNetCells res)
compileBCIToNetAtConOnly HI _ _ _ Refl = ECOCons ECONil
compileBCIToNetAtConOnly HB _ _ _ Refl = ECOCons (ECOCons (ECOCons (ECOCons (ECOCons ECONil))))
compileBCIToNetAtConOnly HC _ _ _ Refl = ECOCons (ECOCons (ECOCons (ECOCons (ECOCons ECONil))))
compileBCIToNetAtConOnly (HApp f a) p out res eq =
    go (compileBCIToNetAt (SplitR (SplitL p)) (EPort (SplitL (SplitL p)) SPrin) f) (compileBCIToNetAt (SplitR p) (EPort (SplitL (SplitL p)) SAux1) a) Refl Refl eq
  where
    go ::
        foreach (mf :: Maybe CompileNetOut) (ma :: Maybe CompileNetOut) ->
        compileBCIToNetAt (SplitR (SplitL p)) (EPort (SplitL (SplitL p)) SPrin) f :~: mf ->
        compileBCIToNetAt (SplitR p) (EPort (SplitL (SplitL p)) SAux1) a :~: ma ->
        compileBCIJoinApp (SplitL (SplitL p)) out mf ma :~: Just res ->
        EntriesConOnly (compileNetCells res)
    go Nothing _ _ _ e = case e of {}
    go (Just _) Nothing _ _ e = case e of {}
    go (Just rF@(MkCompileNetOut _ _)) (Just rA@(MkCompileNetOut _ _)) eqF eqA Refl =
        ECOCons (entriesConOnlyAppend (compileBCIToNetAtConOnly f (SplitR (SplitL p)) (EPort (SplitL (SplitL p)) SPrin) rF eqF) (compileBCIToNetAtConOnly a (SplitR p) (EPort (SplitL (SplitL p)) SAux1) rA eqA))
compileBCIToNetAtConOnly (HVar _) _ _ _ e = case e of {}
compileBCIToNetAtConOnly HK _ _ _ e = case e of {}
compileBCIToNetAtConOnly HW _ _ _ e = case e of {}
compileBCIToNetAtConOnly HS _ _ _ e = case e of {}

-- | Every closed @BCI@ term compiled by 'compileBCIToINet' produces a pure @CON@-only net.
compileBCIIsConOnly ::
    foreach (t :: HTerm) (net :: INet) ->
    compileBCIToINet t :~: Just net ->
    IsConOnly net
compileBCIIsConOnly t net eq = go (compileBCIToNetAt (RootCell Zero) (EFree Zero) t) Refl eq
  where
    go ::
        foreach (m :: Maybe CompileNetOut) ->
        compileBCIToNetAt (RootCell Zero) (EFree Zero) t :~: m ->
        materializeNet m :~: Just net ->
        IsConOnly net
    go Nothing _ e = case e of {}
    go (Just r@(MkCompileNetOut _ _)) eqR Refl =
        MkIsConOnly (applyEntriesConOnly (compileNetCells r) [] (compileBCIToNetAtConOnly t (RootCell Zero) (EFree Zero) r eqR) (\_ _ e -> case e of {}))

-- | Sub-trie freshness invariant: no cell inside sub-trie @p@ is live or wired, and no live cell is an ancestor of @p@.
type SubtrieClear :: CellId -> CellStore -> WireStore -> Type
data SubtrieClear p cs ws where
    MkSubtrieClear ::
        forall {p :: CellId} {cs :: CellStore} {ws :: WireStore}.
        { scNoCell :: foreach (c :: CellId) -> isAncestorEq p c :~: True -> lookupCell cs c :~: Nothing
        , scNoWire :: foreach (c :: CellId) (s :: Slot) -> isAncestorEq p c :~: True -> lookupWire ws (EPort c s) :~: Nothing
        , scNoAnc :: foreach (c :: CellId) (k :: CellKind) -> lookupCell cs c :~: Just k -> isStrictAncestor c p :~: True -> Void
        } ->
        SubtrieClear p cs ws

-- | Helper: @out@ does not live in sub-trie @p@.
type EndpointOutsideSubtrie :: Endpoint -> CellId -> Type
data EndpointOutsideSubtrie e p where
    EOSFree :: forall {n :: Nat} {p :: CellId}. EndpointOutsideSubtrie (EFree n) p
    EOSPort ::
        forall {c :: CellId} {s :: Slot} {p :: CellId}.
        (isAncestorEq p c :~: True -> Void) ->
        EndpointOutsideSubtrie (EPort c s) p

-- | Any endpoint outside sub-trie @p@ is distinct from every port inside sub-trie @p@.
outsideSubtrieNeq ::
    foreach (e :: Endpoint) (p :: CellId) (c :: CellId) (s :: Slot) ->
    EndpointOutsideSubtrie e p ->
    isAncestorEq p c :~: True ->
    e :~: EPort c s ->
    Void
outsideSubtrieNeq _ _ _ _ EOSFree _ e = case e of {}
outsideSubtrieNeq _ _ _ _ (EOSPort noAnc) eqAnc Refl = noAnc eqAnc

-- | Adding one fresh leaf cell @q@ inside a clear sub-trie preserves 'ValidNet' and writes only at @q@.
addLeafCellValid ::
    foreach (q :: CellId) (cs :: CellStore) (ws :: WireStore) ->
    ValidNet (MkINet cs ws) ->
    SubtrieClear q cs ws ->
    ValidNet (MkINet (setCell q (Just CKCon) cs) ws)
addLeafCellValid q cs _ (MkValidNet vw pf) sc =
    MkValidNet
        vw
        ( MkPrefixFree
            { pfCell = \c d k eqC ancCD ->
                case decBool (eqCellId c q) of
                    DBTrue eqCQ -> case eqCellIdSound c q eqCQ of
                        Refl ->
                            let nDQ :: d :~: q -> Void
                                nDQ Refl = notStrictAncestorSelf q ancCD
                             in trans (lookupSetCellDiff q (Just CKCon) cs d nDQ) (scNoCell sc d (isStrictAncestorToEq q d ancCD))
                    DBFalse eqCQ ->
                        let nCQ :: c :~: q -> Void
                            nCQ Refl = case trans (sym eqCQ) (eqCellIdRefl c) of {}
                            eqOldC = trans (sym (lookupSetCellDiff q (Just CKCon) cs c nCQ)) eqC
                            nDQ :: d :~: q -> Void
                            nDQ Refl = scNoAnc sc c k eqOldC ancCD
                         in trans (lookupSetCellDiff q (Just CKCon) cs d nDQ) (pfCell pf c d k eqOldC ancCD)
            , pfWire = \c d k s eqC ancCD ->
                case decBool (eqCellId c q) of
                    DBTrue eqCQ -> case eqCellIdSound c q eqCQ of
                        Refl -> scNoWire sc d s (isStrictAncestorToEq q d ancCD)
                    DBFalse eqCQ ->
                        let nCQ :: c :~: q -> Void
                            nCQ Refl = case trans (sym eqCQ) (eqCellIdRefl c) of {}
                            eqOldC = trans (sym (lookupSetCellDiff q (Just CKCon) cs c nCQ)) eqC
                         in pfWire pf c d k s eqOldC ancCD
            }
        )

-- | Adding one 'WOConnectFresh' wire between two endpoints whose cells are not strict descendants of any live cell preserves 'ValidNet'.
addFreshWireValid ::
    foreach (a :: Endpoint) (b :: Endpoint) (cs :: CellStore) (ws :: WireStore) ->
    ValidNet (MkINet cs ws) ->
    (a :~: b -> Void) ->
    lookupWire ws a :~: Nothing ->
    lookupWire ws b :~: Nothing ->
    (foreach (c :: CellId) (k :: CellKind) (d :: CellId) (s :: Slot) -> lookupCell cs c :~: Just k -> isStrictAncestor c d :~: True -> a :~: EPort d s -> Void) ->
    (foreach (c :: CellId) (k :: CellKind) (d :: CellId) (s :: Slot) -> lookupCell cs c :~: Just k -> isStrictAncestor c d :~: True -> b :~: EPort d s -> Void) ->
    ValidNet (MkINet cs (applyWireOp (WOConnectFresh a b) ws))
addFreshWireValid a b _ ws (MkValidNet vw pf) neq eqA eqB noAncA noAncB =
    let r = ORConnectFresh neq eqA eqB
     in MkValidNet
            (applyWireOpValid (WOConnectFresh a b) ws vw r)
            ( MkPrefixFree
                { pfCell = pfCell pf
                , pfWire = \c d k s eqC ancCD ->
                    applyWireOpPreservesNothing
                        (WOConnectFresh a b)
                        ws
                        (EPort d s)
                        vw
                        r
                        (\e -> noAncA c k d s eqC ancCD (sym e))
                        (\e -> noAncB c k d s eqC ancCD (sym e))
                        (pfWire pf c d k s eqC ancCD)
                }
            )

-- | Named result bundle for 'compileBCIToNetAtValid' and 'compileFiveCellGadgetValid'.
type CompileValidRes :: CellId -> Endpoint -> CellStore -> List WireOp -> CellStore -> WireStore -> Type
data CompileValidRes p out ces ops cs ws where
    MkCompileValidRes ::
        forall {p :: CellId} {out :: Endpoint} {ces :: CellStore} {ops :: List WireOp} {cs :: CellStore} {ws :: WireStore}.
        ValidNet (MkINet (applyCellEntries ces cs) (applyWireOps ops ws)) ->
        (foreach (x :: CellId) -> (isAncestorEq p x :~: True -> Void) -> lookupCell (applyCellEntries ces cs) x :~: lookupCell cs x) ->
        (foreach (e :: Endpoint) -> EndpointOutsideSubtrie e p -> (e :~: out -> Void) -> lookupWire (applyWireOps ops ws) e :~: lookupWire ws e) ->
        CompileValidRes p out ces ops cs ws

-- | Compiling a @BCI@ term into a clear sub-trie @p@ with fresh external port @out@ preserves 'ValidNet' and touches only sub-trie @p@ and @out@.
compileBCIToNetAtValid ::
    foreach (t :: HTerm) (p :: CellId) (out :: Endpoint) (res :: CompileNetOut) (cs :: CellStore) (ws :: WireStore) ->
    compileBCIToNetAt p out t :~: Just res ->
    ValidNet (MkINet cs ws) ->
    SubtrieClear p cs ws ->
    EndpointOutsideSubtrie out p ->
    lookupWire ws out :~: Nothing ->
    (foreach (c :: CellId) (k :: CellKind) (d :: CellId) (s :: Slot) -> lookupCell cs c :~: Just k -> isStrictAncestor c d :~: True -> out :~: EPort d s -> Void) ->
    CompileValidRes p out (compileNetCells res) (compileNetWires res) cs ws
compileBCIToNetAtValid HI p out _ cs ws Refl vn sc eos eqOutN noAncOut =
    goHI (setCell p (Just CKCon) cs) (applyWireOp (WOConnectFresh out (EPort p SPrin)) ws) Refl Refl
  where
    goHI ::
        foreach (cs1 :: CellStore) (ws1 :: WireStore) ->
        cs1 :~: setCell p (Just CKCon) cs ->
        ws1 :~: applyWireOp (WOConnectFresh out (EPort p SPrin)) ws ->
        CompileValidRes p out [MkCellEntry p (Just CKCon)] [WOConnectFresh out (EPort p SPrin), WOConnectFresh (EPort p SAux1) (EPort p SAux2)] cs ws
    goHI cs1 ws1 Refl Refl =
        let vn1 = addLeafCellValid p cs ws vn sc
            noAncP :: foreach (c :: CellId) (k :: CellKind) (d :: CellId) (s :: Slot) -> lookupCell cs1 c :~: Just k -> isStrictAncestor c d :~: True -> p :~: d -> Void
            noAncP c k _ _ eqC ancCD Refl =
                case decBool (eqCellId c p) of
                    DBTrue eCP -> case eqCellIdSound c p eCP of
                        Refl -> notStrictAncestorSelf p ancCD
                    DBFalse eCP ->
                        let nCP :: c :~: p -> Void
                            nCP Refl = case trans (sym eCP) (eqCellIdRefl c) of {}
                         in scNoAnc sc c k (trans (sym (lookupSetCellDiff p (Just CKCon) cs c nCP)) eqC) ancCD
            noAncOut1 :: foreach (c :: CellId) (k :: CellKind) (d :: CellId) (s :: Slot) -> lookupCell cs1 c :~: Just k -> isStrictAncestor c d :~: True -> out :~: EPort d s -> Void
            noAncOut1 c k d s eqC ancCD eqOutD =
                case decBool (eqCellId c p) of
                    DBTrue eCP -> case eqCellIdSound c p eCP of
                        Refl -> outsideSubtrieNeq out p d s eos (isStrictAncestorToEq p d ancCD) eqOutD
                    DBFalse eCP ->
                        let nCP :: c :~: p -> Void
                            nCP Refl = case trans (sym eCP) (eqCellIdRefl c) of {}
                         in noAncOut c k d s (trans (sym (lookupSetCellDiff p (Just CKCon) cs c nCP)) eqC) ancCD eqOutD
            nOutP :: out :~: EPort p SPrin -> Void
            nOutP = outsideSubtrieNeq out p p SPrin eos (isAncestorEqRefl p)
            vn2 = addFreshWireValid out (EPort p SPrin) cs1 ws vn1 nOutP eqOutN (scNoWire sc p SPrin (isAncestorEqRefl p)) noAncOut1 (\c k d s eqC ancCD Refl -> noAncP c k d s eqC ancCD Refl)
            eqA1 = lookupConnectFreshOther out (EPort p SPrin) ws (EPort p SAux1) (\e -> outsideSubtrieNeq out p p SAux1 eos (isAncestorEqRefl p) (sym e)) (neqSlotEndpoint (\case {}))
            eqA2 = lookupConnectFreshOther out (EPort p SPrin) ws (EPort p SAux2) (\e -> outsideSubtrieNeq out p p SAux2 eos (isAncestorEqRefl p) (sym e)) (neqSlotEndpoint (\case {}))
            vn3 =
                addFreshWireValid
                    (EPort p SAux1)
                    (EPort p SAux2)
                    cs1
                    ws1
                    vn2
                    (neqSlotEndpoint (\case {}))
                    (trans eqA1 (scNoWire sc p SAux1 (isAncestorEqRefl p)))
                    (trans eqA2 (scNoWire sc p SAux2 (isAncestorEqRefl p)))
                    (\c k d s eqC ancCD Refl -> noAncP c k d s eqC ancCD Refl)
                    (\c k d s eqC ancCD Refl -> noAncP c k d s eqC ancCD Refl)
         in MkCompileValidRes
                vn3
                (\x nAnc -> lookupSetCellDiff p (Just CKCon) cs x (\Refl -> nAnc (isAncestorEqRefl p)))
                ( \e eosE nEO ->
                    trans
                        (lookupConnectFreshOther (EPort p SAux1) (EPort p SAux2) ws1 e (\z -> outsideSubtrieNeq e p p SAux1 eosE (isAncestorEqRefl p) z) (\z -> outsideSubtrieNeq e p p SAux2 eosE (isAncestorEqRefl p) z))
                        (lookupConnectFreshOther out (EPort p SPrin) ws e nEO (\z -> outsideSubtrieNeq e p p SPrin eosE (isAncestorEqRefl p) z))
                )
compileBCIToNetAtValid HB p out _ cs ws Refl vn sc eos eqOutN noAncOut =
    compileFiveCellGadgetValid p out cs ws vn sc eos eqOutN noAncOut True
compileBCIToNetAtValid HC p out _ cs ws Refl vn sc eos eqOutN noAncOut =
    compileFiveCellGadgetValid p out cs ws vn sc eos eqOutN noAncOut False
compileBCIToNetAtValid (HApp f a) p out res cs ws eq vn sc eos eqOutN noAncOut =
    go (SplitL (SplitL p)) (SplitR (SplitL p)) (SplitR p) Refl Refl Refl (compileBCIToNetAt (SplitR (SplitL p)) (EPort (SplitL (SplitL p)) SPrin) f) (compileBCIToNetAt (SplitR p) (EPort (SplitL (SplitL p)) SAux1) a) Refl Refl eq
  where
    go ::
        foreach (appId :: CellId) (pF :: CellId) (pA :: CellId) ->
        appId :~: SplitL (SplitL p) ->
        pF :~: SplitR (SplitL p) ->
        pA :~: SplitR p ->
        foreach (mf :: Maybe CompileNetOut) (ma :: Maybe CompileNetOut) ->
        compileBCIToNetAt pF (EPort appId SPrin) f :~: mf ->
        compileBCIToNetAt pA (EPort appId SAux1) a :~: ma ->
        compileBCIJoinApp appId out mf ma :~: Just res ->
        CompileValidRes p out (compileNetCells res) (compileNetWires res) cs ws
    go _ _ _ _ _ _ Nothing _ _ _ e = case e of {}
    go _ _ _ _ _ _ (Just _) Nothing _ _ e = case e of {}
    go appId pF pA Refl Refl Refl (Just rF@(MkCompileNetOut csF opsF)) (Just rA@(MkCompileNetOut csA opsA)) eqF eqA Refl =
        go1
            appId
            pF
            pA
            Refl
            Refl
            Refl
            rF
            csF
            opsF
            Refl
            rA
            csA
            opsA
            Refl
            eqF
            eqA
            (setCell appId (Just CKCon) cs)
            (applyWireOp (WOConnectFresh out (EPort appId SAux2)) ws)
            Refl
            Refl
    go1 ::
        foreach
            (appId :: CellId)
            (pF :: CellId)
            (pA :: CellId) ->
        appId :~: SplitL (SplitL p) ->
        pF :~: SplitR (SplitL p) ->
        pA :~: SplitR p ->
        foreach
            (rF :: CompileNetOut)
            (csF :: List CellEntry)
            (opsF :: List WireOp) ->
        rF :~: MkCompileNetOut csF opsF ->
        foreach
            (rA :: CompileNetOut)
            (csA :: List CellEntry)
            (opsA :: List WireOp) ->
        rA :~: MkCompileNetOut csA opsA ->
        compileBCIToNetAt pF (EPort appId SPrin) f :~: Just rF ->
        compileBCIToNetAt pA (EPort appId SAux1) a :~: Just rA ->
        foreach (cs1 :: CellStore) (ws1 :: WireStore) ->
        cs1 :~: setCell appId (Just CKCon) cs ->
        ws1 :~: applyWireOp (WOConnectFresh out (EPort appId SAux2)) ws ->
        CompileValidRes p out (MkCellEntry appId (Just CKCon) : appendCellEntries csF csA) (WOConnectFresh out (EPort appId SAux2) : appendWireOps opsF opsA) cs ws
    go1 appId pF pA Refl Refl Refl rF csF opsF Refl rA csA opsA Refl eqF eqA cs1 ws1 Refl Refl =
        let ancApp :: isAncestorEq p appId :~: True
            ancApp = isAncestorEqSplitL p (SplitL p) (isAncestorEqSplitL p p (isAncestorEqRefl p))
            ancF :: isAncestorEq p pF :~: True
            ancF = isAncestorEqSplitR p (SplitL p) (isAncestorEqSplitL p p (isAncestorEqRefl p))
            ancA :: isAncestorEq p pA :~: True
            ancA = isAncestorEqSplitR p p (isAncestorEqRefl p)
            scApp :: SubtrieClear appId cs ws
            scApp =
                MkSubtrieClear
                    (\c eqC -> scNoCell sc c (isAncestorEqTrans p appId c ancApp eqC))
                    (\c s eqC -> scNoWire sc c s (isAncestorEqTrans p appId c ancApp eqC))
                    ( \c k eqC ancCA ->
                        case decBool (eqCellId c p) of
                            DBTrue eCP -> case eqCellIdSound c p eCP of
                                Refl -> case trans (sym eqC) (scNoCell sc p (isAncestorEqRefl p)) of {}
                            DBFalse eCP ->
                                case decBool (eqCellId c (SplitL p)) of
                                    DBTrue eCL -> case eqCellIdSound c (SplitL p) eCL of
                                        Refl -> case trans (sym eqC) (scNoCell sc (SplitL p) (isAncestorEqSplitL p p (isAncestorEqRefl p))) of {}
                                    DBFalse eCL -> case eCL of
                                        Refl -> scNoAnc sc c k eqC (ancestorEqNotEqToStrict c p eCP ancCA)
                    )
            vn1 = addLeafCellValid appId cs ws vn scApp
            noAncApp1 :: foreach (c :: CellId) (k :: CellKind) (d :: CellId) (s :: Slot) -> lookupCell cs1 c :~: Just k -> isStrictAncestor c d :~: True -> appId :~: d -> Void
            noAncApp1 c k _ _ eqC ancCD Refl =
                case decBool (eqCellId c appId) of
                    DBTrue e1 -> case eqCellIdSound c appId e1 of
                        Refl -> notStrictAncestorSelf appId ancCD
                    DBFalse e1 ->
                        let n1 :: c :~: appId -> Void
                            n1 Refl = case trans (sym e1) (eqCellIdRefl c) of {}
                         in scNoAnc scApp c k (trans (sym (lookupSetCellDiff appId (Just CKCon) cs c n1)) eqC) ancCD
            noAncOut1 :: foreach (c :: CellId) (k :: CellKind) (d :: CellId) (s :: Slot) -> lookupCell cs1 c :~: Just k -> isStrictAncestor c d :~: True -> out :~: EPort d s -> Void
            noAncOut1 c k d s eqC ancCD eqOutD =
                case decBool (eqCellId c appId) of
                    DBTrue e1 -> case eqCellIdSound c appId e1 of
                        Refl -> outsideSubtrieNeq out p d s eos (isAncestorEqTrans p appId d ancApp (isStrictAncestorToEq appId d ancCD)) eqOutD
                    DBFalse e1 ->
                        let n1 :: c :~: appId -> Void
                            n1 Refl = case trans (sym e1) (eqCellIdRefl c) of {}
                         in noAncOut c k d s (trans (sym (lookupSetCellDiff appId (Just CKCon) cs c n1)) eqC) ancCD eqOutD
            vn2 =
                addFreshWireValid
                    out
                    (EPort appId SAux2)
                    cs1
                    ws
                    vn1
                    (outsideSubtrieNeq out p appId SAux2 eos ancApp)
                    eqOutN
                    (scNoWire sc appId SAux2 ancApp)
                    noAncOut1
                    (\c k d s eqC ancCD Refl -> noAncApp1 c k d s eqC ancCD Refl)
            scF :: SubtrieClear pF cs1 ws1
            scF =
                MkSubtrieClear
                    ( \c eqC ->
                        let nCA :: c :~: appId -> Void
                            nCA Refl = notAncSplitLSplitR (SplitL p) appId (isAncestorEqRefl appId) eqC
                         in trans (lookupSetCellDiff appId (Just CKCon) cs c nCA) (scNoCell sc c (isAncestorEqTrans p pF c ancF eqC))
                    )
                    ( \c s eqC ->
                        let nCE :: EPort c s :~: EPort appId SAux2 -> Void
                            nCE Refl = notAncSplitLSplitR (SplitL p) appId (isAncestorEqRefl appId) eqC
                         in trans
                                (lookupConnectFreshOther out (EPort appId SAux2) ws (EPort c s) (\z -> outsideSubtrieNeq out p c s eos (isAncestorEqTrans p pF c ancF eqC) (sym z)) nCE)
                                (scNoWire sc c s (isAncestorEqTrans p pF c ancF eqC))
                    )
                    ( \c k eqC ancCF ->
                        case decBool (eqCellId c appId) of
                            DBTrue e1 -> case eqCellIdSound c appId e1 of
                                Refl -> notAncSplitLSplitR (SplitL p) pF (isStrictAncestorToEq appId pF ancCF) (isAncestorEqRefl pF)
                            DBFalse e1 ->
                                let n1 :: c :~: appId -> Void
                                    n1 Refl = case trans (sym e1) (eqCellIdRefl c) of {}
                                    eqOld = trans (sym (lookupSetCellDiff appId (Just CKCon) cs c n1)) eqC
                                 in case decBool (eqCellId c (SplitL p)) of
                                        DBTrue eCL -> case eqCellIdSound c (SplitL p) eCL of
                                            Refl -> case trans (sym eqOld) (scNoCell sc (SplitL p) (isAncestorEqSplitL p p (isAncestorEqRefl p))) of {}
                                        DBFalse eCL -> case eCL of
                                            Refl -> case decBool (eqCellId c p) of
                                                DBTrue eCP -> case eqCellIdSound c p eCP of
                                                    Refl -> case trans (sym eqOld) (scNoCell sc p (isAncestorEqRefl p)) of {}
                                                DBFalse eCP -> scNoAnc sc c k eqOld (ancestorEqNotEqToStrict c p eCP ancCF)
                    )
            eosAppF :: EndpointOutsideSubtrie (EPort appId SPrin) pF
            eosAppF = EOSPort (\h -> notAncSplitLSplitR (SplitL p) appId (isAncestorEqRefl appId) h)
            eqAppPrinN :: lookupWire ws1 (EPort appId SPrin) :~: Nothing
            eqAppPrinN =
                trans
                    (lookupConnectFreshOther out (EPort appId SAux2) ws (EPort appId SPrin) (\z -> outsideSubtrieNeq out p appId SPrin eos ancApp (sym z)) (neqSlotEndpoint (\case {})))
                    (scNoWire sc appId SPrin ancApp)
            go2 ::
                foreach (cs2 :: CellStore) (ws2 :: WireStore) ->
                cs2 :~: applyCellEntries csF cs1 ->
                ws2 :~: applyWireOps opsF ws1 ->
                ValidNet (MkINet cs2 ws2) ->
                (foreach (c :: CellId) -> (isAncestorEq pF c :~: True -> Void) -> lookupCell cs2 c :~: lookupCell cs1 c) ->
                (foreach (e :: Endpoint) -> EndpointOutsideSubtrie e pF -> (e :~: EPort appId SPrin -> Void) -> lookupWire ws2 e :~: lookupWire ws1 e) ->
                CompileValidRes p out (MkCellEntry appId (Just CKCon) : appendCellEntries csF csA) (WOConnectFresh out (EPort appId SAux2) : appendWireOps opsF opsA) cs ws
            go2 cs2 ws2 Refl Refl vnF cellsFUnch wiresFUnch =
                let notInF_A :: foreach (c :: CellId) -> isAncestorEq pA c :~: True -> isAncestorEq pF c :~: True -> Void
                    notInF_A c eqCA eqCF = notAncSplitLSplitR p c (isAncestorEqTrans (SplitL p) pF c (isAncestorEqSplitR (SplitL p) (SplitL p) (isAncestorEqRefl (SplitL p))) eqCF) eqCA
                    scA :: SubtrieClear pA cs2 ws2
                    scA =
                        MkSubtrieClear
                            ( \c eqCA ->
                                let nCA :: c :~: appId -> Void
                                    nCA Refl = notAncSplitLSplitR p appId (isAncestorEqSplitL (SplitL p) (SplitL p) (isAncestorEqRefl (SplitL p))) eqCA
                                 in trans (cellsFUnch c (notInF_A c eqCA)) (trans (lookupSetCellDiff appId (Just CKCon) cs c nCA) (scNoCell sc c (isAncestorEqTrans p pA c ancA eqCA)))
                            )
                            ( \c s eqCA ->
                                let nCE :: EPort c s :~: EPort appId SAux2 -> Void
                                    nCE Refl = notAncSplitLSplitR p appId (isAncestorEqSplitL (SplitL p) (SplitL p) (isAncestorEqRefl (SplitL p))) eqCA
                                    nCP :: EPort c s :~: EPort appId SPrin -> Void
                                    nCP Refl = notAncSplitLSplitR p appId (isAncestorEqSplitL (SplitL p) (SplitL p) (isAncestorEqRefl (SplitL p))) eqCA
                                 in trans
                                        (wiresFUnch (EPort c s) (EOSPort (notInF_A c eqCA)) nCP)
                                        ( trans
                                            (lookupConnectFreshOther out (EPort appId SAux2) ws (EPort c s) (\z -> outsideSubtrieNeq out p c s eos (isAncestorEqTrans p pA c ancA eqCA) (sym z)) nCE)
                                            (scNoWire sc c s (isAncestorEqTrans p pA c ancA eqCA))
                                        )
                            )
                            ( \c k eqC ancCA ->
                                case decBool (isAncestorEq pF c) of
                                    DBTrue eqCF ->
                                        notAncSplitLSplitR p pA (isAncestorEqTrans (SplitL p) pF pA (isAncestorEqSplitR (SplitL p) (SplitL p) (isAncestorEqRefl (SplitL p))) (isAncestorEqTrans pF c pA eqCF (isStrictAncestorToEq c pA ancCA))) (isAncestorEqRefl pA)
                                    DBFalse eqCF ->
                                        let nCF :: isAncestorEq pF c :~: True -> Void
                                            nCF h = case trans (sym eqCF) h of {}
                                            eqC1 = trans (sym (cellsFUnch c nCF)) eqC
                                         in case decBool (eqCellId c appId) of
                                                DBTrue e1 -> case eqCellIdSound c appId e1 of
                                                    Refl -> notAncSplitLSplitR p pA (isAncestorEqTrans (SplitL p) appId pA (isAncestorEqSplitL (SplitL p) (SplitL p) (isAncestorEqRefl (SplitL p))) (isStrictAncestorToEq appId pA ancCA)) (isAncestorEqRefl pA)
                                                DBFalse e1 ->
                                                    let n1 :: c :~: appId -> Void
                                                        n1 Refl = case trans (sym e1) (eqCellIdRefl c) of {}
                                                        eqOld = trans (sym (lookupSetCellDiff appId (Just CKCon) cs c n1)) eqC1
                                                     in case decBool (eqCellId c p) of
                                                            DBTrue eCP -> case eqCellIdSound c p eCP of
                                                                Refl -> case trans (sym eqOld) (scNoCell sc p (isAncestorEqRefl p)) of {}
                                                            DBFalse eCP -> scNoAnc sc c k eqOld (ancestorEqNotEqToStrict c p eCP ancCA)
                            )
                    eosAppA :: EndpointOutsideSubtrie (EPort appId SAux1) pA
                    eosAppA = EOSPort (\h -> notAncSplitLSplitR p appId (isAncestorEqSplitL (SplitL p) (SplitL p) (isAncestorEqRefl (SplitL p))) h)
                    eqAppAux1N :: lookupWire ws2 (EPort appId SAux1) :~: Nothing
                    eqAppAux1N =
                        trans
                            (wiresFUnch (EPort appId SAux1) (EOSPort (\h -> notAncSplitLSplitR (SplitL p) appId (isAncestorEqRefl appId) h)) (neqSlotEndpoint (\case {})))
                            ( trans
                                (lookupConnectFreshOther out (EPort appId SAux2) ws (EPort appId SAux1) (\z -> outsideSubtrieNeq out p appId SAux1 eos ancApp (sym z)) (neqSlotEndpoint (\case {})))
                                (scNoWire sc appId SAux1 ancApp)
                            )
                    noAncApp2 :: foreach (c :: CellId) (k :: CellKind) (d :: CellId) (s :: Slot) -> lookupCell cs2 c :~: Just k -> isStrictAncestor c d :~: True -> EPort appId SAux1 :~: EPort d s -> Void
                    noAncApp2 c k _ _ eqC ancCD Refl =
                        case decBool (isAncestorEq pF c) of
                            DBTrue eqCF -> notAncSplitLSplitR (SplitL p) appId (isAncestorEqRefl appId) (isAncestorEqTrans pF c appId eqCF (isStrictAncestorToEq c appId ancCD))
                            DBFalse eqCF ->
                                let nCF :: isAncestorEq pF c :~: True -> Void
                                    nCF h = case trans (sym eqCF) h of {}
                                 in noAncApp1 c k appId SAux1 (trans (sym (cellsFUnch c nCF)) eqC) ancCD Refl
                 in case compileBCIToNetAtValid a pA (EPort appId SAux1) rA cs2 ws2 eqA vnF scA eosAppA eqAppAux1N noAncApp2 of
                        MkCompileValidRes vnA cellsAUnch wiresAUnch ->
                            case applyCellEntriesAppend csF csA cs1 of
                                Refl -> case applyWireOpsAppend opsF opsA ws1 of
                                    Refl ->
                                        MkCompileValidRes
                                            vnA
                                            ( \x nAncP ->
                                                let nAncA :: isAncestorEq pA x :~: True -> Void
                                                    nAncA h = nAncP (isAncestorEqTrans p pA x ancA h)
                                                    nAncF :: isAncestorEq pF x :~: True -> Void
                                                    nAncF h = nAncP (isAncestorEqTrans p pF x ancF h)
                                                    nXApp :: x :~: appId -> Void
                                                    nXApp Refl = nAncP ancApp
                                                 in trans (cellsAUnch x nAncA) (trans (cellsFUnch x nAncF) (lookupSetCellDiff appId (Just CKCon) cs x nXApp))
                                            )
                                            ( \e eosE nEO ->
                                                let eosEA :: EndpointOutsideSubtrie e pA
                                                    eosEA = case e of
                                                        EFree _ -> case eosE of
                                                            EOSFree -> EOSFree
                                                        EPort c _ -> case eosE of
                                                            EOSPort noP -> EOSPort (\h -> noP (isAncestorEqTrans p pA c ancA h))
                                                    eosEF :: EndpointOutsideSubtrie e pF
                                                    eosEF = case e of
                                                        EFree _ -> case eosE of
                                                            EOSFree -> EOSFree
                                                        EPort c _ -> case eosE of
                                                            EOSPort noP -> EOSPort (\h -> noP (isAncestorEqTrans p pF c ancF h))
                                                 in trans
                                                        (wiresAUnch e eosEA (\z -> outsideSubtrieNeq e p appId SAux1 eosE ancApp z))
                                                        ( trans
                                                            (wiresFUnch e eosEF (\z -> outsideSubtrieNeq e p appId SPrin eosE ancApp z))
                                                            (lookupConnectFreshOther out (EPort appId SAux2) ws e nEO (\z -> outsideSubtrieNeq e p appId SAux2 eosE ancApp z))
                                                        )
                                            )
         in case compileBCIToNetAtValid f pF (EPort appId SPrin) rF cs1 ws1 eqF vn2 scF eosAppF eqAppPrinN (\c k d s eqC ancCD Refl -> noAncApp1 c k d s eqC ancCD Refl) of
                MkCompileValidRes vnF cellsFUnch wiresFUnch ->
                    go2 (applyCellEntries csF cs1) (applyWireOps opsF ws1) Refl Refl vnF cellsFUnch wiresFUnch
compileBCIToNetAtValid (HVar _) _ _ _ _ _ e _ _ _ _ _ = case e of {}
compileBCIToNetAtValid HK _ _ _ _ _ e _ _ _ _ _ = case e of {}
compileBCIToNetAtValid HW _ _ _ _ _ e _ _ _ _ _ = case e of {}
compileBCIToNetAtValid HS _ _ _ _ _ e _ _ _ _ _ = case e of {}

-- | Five-way non-equality bundle for 'compileFiveCellGadgetValid'.
type FiveNeg :: Type -> Type -> Type -> Type -> Type -> Type
data FiveNeg a b c d e = MkFiveNeg a b c d e

-- | Six-way descendant bundle for 'compileFiveCellGadgetValid'.
type DescOf5Res :: CellId -> CellId -> CellId -> CellId -> CellId -> CellId -> CellId -> Type
data DescOf5Res p d c1 c2 c3 c4 c5 where
    MkDescOf5Res ::
        forall {p :: CellId} {d :: CellId} {c1 :: CellId} {c2 :: CellId} {c3 :: CellId} {c4 :: CellId} {c5 :: CellId}.
        isAncestorEq p d :~: True ->
        (d :~: c1 -> Void) ->
        (d :~: c2 -> Void) ->
        (d :~: c3 -> Void) ->
        (d :~: c4 -> Void) ->
        (d :~: c5 -> Void) ->
        DescOf5Res p d c1 c2 c3 c4 c5

-- | Shared validity proof for the 5-cell @HB@ (@isB = True@) and @HC@ (@isB = False@) pure @CON@ gadgets.
compileFiveCellGadgetValid ::
    foreach (p :: CellId) (out :: Endpoint) (cs :: CellStore) (ws :: WireStore) ->
    ValidNet (MkINet cs ws) ->
    SubtrieClear p cs ws ->
    EndpointOutsideSubtrie out p ->
    lookupWire ws out :~: Nothing ->
    (foreach (c :: CellId) (k :: CellKind) (d :: CellId) (s :: Slot) -> lookupCell cs c :~: Just k -> isStrictAncestor c d :~: True -> out :~: EPort d s -> Void) ->
    foreach (isB :: Bool) ->
    CompileValidRes p out (fiveCellEntries p) (fiveCellWires isB p out) cs ws
compileFiveCellGadgetValid p out cs ws (MkValidNet vw pf) sc eos eqOutN noAncOut isB =
    go
        (SplitL (SplitL p))
        (SplitR (SplitL p))
        (SplitL (SplitR p))
        (SplitL (SplitR (SplitR p)))
        (SplitR (SplitR (SplitR p)))
        (applyCellEntries (fiveCellEntries p) cs)
        (applyWireOp (WOConnectFresh out (EPort (SplitL (SplitL p)) SPrin)) ws)
        (applyWireOp (WOConnectFresh (EPort (SplitL (SplitL p)) SAux2) (EPort (SplitR (SplitL p)) SPrin)) (applyWireOp (WOConnectFresh out (EPort (SplitL (SplitL p)) SPrin)) ws))
        (applyWireOp (WOConnectFresh (EPort (SplitR (SplitL p)) SAux2) (EPort (SplitL (SplitR p)) SPrin)) (applyWireOp (WOConnectFresh (EPort (SplitL (SplitL p)) SAux2) (EPort (SplitR (SplitL p)) SPrin)) (applyWireOp (WOConnectFresh out (EPort (SplitL (SplitL p)) SPrin)) ws)))
        (applyWireOp (WOConnectFresh (EPort (SplitL (SplitL p)) SAux1) (EPort (SplitL (SplitR (SplitR p))) SPrin)) (applyWireOp (WOConnectFresh (EPort (SplitR (SplitL p)) SAux2) (EPort (SplitL (SplitR p)) SPrin)) (applyWireOp (WOConnectFresh (EPort (SplitL (SplitL p)) SAux2) (EPort (SplitR (SplitL p)) SPrin)) (applyWireOp (WOConnectFresh out (EPort (SplitL (SplitL p)) SPrin)) ws))))
        Refl
        Refl
        Refl
        Refl
        Refl
        Refl
        Refl
        Refl
        Refl
        Refl
  where
    go ::
        foreach
            (c1 :: CellId)
            (c2 :: CellId)
            (c3 :: CellId)
            (c4 :: CellId)
            (c5 :: CellId)
            (cs5 :: CellStore)
            (w1 :: WireStore)
            (w2 :: WireStore)
            (w3 :: WireStore)
            (w4 :: WireStore) ->
        c1 :~: SplitL (SplitL p) ->
        c2 :~: SplitR (SplitL p) ->
        c3 :~: SplitL (SplitR p) ->
        c4 :~: SplitL (SplitR (SplitR p)) ->
        c5 :~: SplitR (SplitR (SplitR p)) ->
        cs5 :~: applyCellEntries (fiveCellEntries p) cs ->
        w1 :~: applyWireOp (WOConnectFresh out (EPort c1 SPrin)) ws ->
        w2 :~: applyWireOp (WOConnectFresh (EPort c1 SAux2) (EPort c2 SPrin)) w1 ->
        w3 :~: applyWireOp (WOConnectFresh (EPort c2 SAux2) (EPort c3 SPrin)) w2 ->
        w4 :~: applyWireOp (WOConnectFresh (EPort c1 SAux1) (EPort c4 SPrin)) w3 ->
        CompileValidRes p out (fiveCellEntries p) (fiveCellWires isB p out) cs ws
    go c1 c2 c3 c4 c5 cs5 w1 w2 w3 w4 Refl Refl Refl Refl Refl Refl Refl Refl Refl Refl =
        let a1 = isAncestorEqSplitL p (SplitL p) (isAncestorEqSplitL p p (isAncestorEqRefl p))
            a2 = isAncestorEqSplitR p (SplitL p) (isAncestorEqSplitL p p (isAncestorEqRefl p))
            a3 = isAncestorEqSplitL p (SplitR p) (isAncestorEqSplitR p p (isAncestorEqRefl p))
            a4 = isAncestorEqSplitL p (SplitR (SplitR p)) (isAncestorEqSplitR p (SplitR p) (isAncestorEqSplitR p p (isAncestorEqRefl p)))
            a5 = isAncestorEqSplitR p (SplitR (SplitR p)) (isAncestorEqSplitR p (SplitR p) (isAncestorEqSplitR p p (isAncestorEqRefl p)))
            -- Any cell outside sub-trie @p@ avoids {c1..c5}.
            outsideCells :: foreach (x :: CellId) -> (isAncestorEq p x :~: True -> Void) -> lookupCell cs5 x :~: lookupCell cs x
            outsideCells x nP =
                lookupApplyCellEntriesDisjoint
                    (fiveCellEntries p)
                    x
                    cs
                    (CDFCons (\Refl -> nP a1) (CDFCons (\Refl -> nP a2) (CDFCons (\Refl -> nP a3) (CDFCons (\Refl -> nP a4) (CDFCons (\Refl -> nP a5) CDFNil)))))
            -- None of {c1..c5} is a strict ancestor of any of {c1..c5}.
            notAncLeaf ::
                foreach (x :: CellId) (y :: CellId) ->
                (x :~: c1 -> Void) ->
                (x :~: c2 -> Void) ->
                (x :~: c3 -> Void) ->
                (x :~: c4 -> Void) ->
                (x :~: c5 -> Void) ->
                lookupCell cs5 x :~: lookupCell cs x
            notAncLeaf x _ n1 n2 n3 n4 n5 =
                lookupApplyCellEntriesDisjoint
                    (fiveCellEntries p)
                    x
                    cs
                    (CDFCons n1 (CDFCons n2 (CDFCons n3 (CDFCons n4 (CDFCons n5 CDFNil)))))
            -- Every strict descendant of any cell in {c1..c5} avoids {c1..c5} and lies strictly in sub-trie p.
            noStrictAmong5 ::
                foreach (a :: CellId) (b :: CellId) ->
                a :~: c1 ->
                isStrictAncestor a b :~: True ->
                FiveNeg (b :~: c1 -> Void) (b :~: c2 -> Void) (b :~: c3 -> Void) (b :~: c4 -> Void) (b :~: c5 -> Void)
            noStrictAmong5 _ _ Refl anc =
                MkFiveNeg
                    (\Refl -> notStrictAncestorSelf c1 anc)
                    (\Refl -> notAncSplitLSplitR (SplitL p) c2 (isStrictAncestorToEq c1 c2 anc) (isAncestorEqRefl c2))
                    (\Refl -> notAncSplitLSplitR p c3 (isAncestorEqTrans (SplitL p) c1 c3 (isAncestorEqSplitL (SplitL p) (SplitL p) (isAncestorEqRefl (SplitL p))) (isStrictAncestorToEq c1 c3 anc)) (isAncestorEqSplitL (SplitR p) (SplitR p) (isAncestorEqRefl (SplitR p))))
                    (\Refl -> notAncSplitLSplitR p c4 (isAncestorEqTrans (SplitL p) c1 c4 (isAncestorEqSplitL (SplitL p) (SplitL p) (isAncestorEqRefl (SplitL p))) (isStrictAncestorToEq c1 c4 anc)) (isAncestorEqSplitL (SplitR p) (SplitR (SplitR p)) (isAncestorEqSplitR (SplitR p) (SplitR p) (isAncestorEqRefl (SplitR p)))))
                    (\Refl -> notAncSplitLSplitR p c5 (isAncestorEqTrans (SplitL p) c1 c5 (isAncestorEqSplitL (SplitL p) (SplitL p) (isAncestorEqRefl (SplitL p))) (isStrictAncestorToEq c1 c5 anc)) (isAncestorEqSplitR (SplitR p) (SplitR (SplitR p)) (isAncestorEqSplitR (SplitR p) (SplitR p) (isAncestorEqRefl (SplitR p)))))
            -- Helper: any strict descendant of c1..c5 has isAncestorEq p d == True and avoids c1..c5.
            descOf5 ::
                foreach (c :: CellId) (d :: CellId) ->
                isStrictAncestor c d :~: True ->
                Either5 c c1 c2 c3 c4 c5 ->
                DescOf5Res p d c1 c2 c3 c4 c5
            descOf5 _ d anc E5_1 =
                case noStrictAmong5 c1 d Refl anc of
                    MkFiveNeg n1 n2 n3 n4 n5 -> MkDescOf5Res (isAncestorEqTrans p c1 d a1 (isStrictAncestorToEq c1 d anc)) n1 n2 n3 n4 n5
            descOf5 _ d anc E5_2 =
                MkDescOf5Res
                    (isAncestorEqTrans p c2 d a2 (isStrictAncestorToEq c2 d anc))
                    (\Refl -> notAncSplitLSplitR (SplitL p) c1 (isAncestorEqRefl c1) (isStrictAncestorToEq c2 c1 anc))
                    (\Refl -> notStrictAncestorSelf c2 anc)
                    (\Refl -> notAncSplitLSplitR p c3 (isAncestorEqTrans (SplitL p) c2 c3 (isAncestorEqSplitR (SplitL p) (SplitL p) (isAncestorEqRefl (SplitL p))) (isStrictAncestorToEq c2 c3 anc)) (isAncestorEqSplitL (SplitR p) (SplitR p) (isAncestorEqRefl (SplitR p))))
                    (\Refl -> notAncSplitLSplitR p c4 (isAncestorEqTrans (SplitL p) c2 c4 (isAncestorEqSplitR (SplitL p) (SplitL p) (isAncestorEqRefl (SplitL p))) (isStrictAncestorToEq c2 c4 anc)) (isAncestorEqSplitL (SplitR p) (SplitR (SplitR p)) (isAncestorEqSplitR (SplitR p) (SplitR p) (isAncestorEqRefl (SplitR p)))))
                    (\Refl -> notAncSplitLSplitR p c5 (isAncestorEqTrans (SplitL p) c2 c5 (isAncestorEqSplitR (SplitL p) (SplitL p) (isAncestorEqRefl (SplitL p))) (isStrictAncestorToEq c2 c5 anc)) (isAncestorEqSplitR (SplitR p) (SplitR (SplitR p)) (isAncestorEqSplitR (SplitR p) (SplitR p) (isAncestorEqRefl (SplitR p)))))
            descOf5 _ d anc E5_3 =
                MkDescOf5Res
                    (isAncestorEqTrans p c3 d a3 (isStrictAncestorToEq c3 d anc))
                    (\Refl -> notAncSplitLSplitR p c1 (isAncestorEqSplitL (SplitL p) (SplitL p) (isAncestorEqRefl (SplitL p))) (isAncestorEqTrans (SplitR p) c3 c1 (isAncestorEqSplitL (SplitR p) (SplitR p) (isAncestorEqRefl (SplitR p))) (isStrictAncestorToEq c3 c1 anc)))
                    (\Refl -> notAncSplitLSplitR p c2 (isAncestorEqSplitR (SplitL p) (SplitL p) (isAncestorEqRefl (SplitL p))) (isAncestorEqTrans (SplitR p) c3 c2 (isAncestorEqSplitL (SplitR p) (SplitR p) (isAncestorEqRefl (SplitR p))) (isStrictAncestorToEq c3 c2 anc)))
                    (\Refl -> notStrictAncestorSelf c3 anc)
                    (\Refl -> notAncSplitLSplitR (SplitR p) c4 (isStrictAncestorToEq c3 c4 anc) (isAncestorEqSplitL (SplitR (SplitR p)) (SplitR (SplitR p)) (isAncestorEqRefl (SplitR (SplitR p)))))
                    (\Refl -> notAncSplitLSplitR (SplitR p) c5 (isStrictAncestorToEq c3 c5 anc) (isAncestorEqSplitR (SplitR (SplitR p)) (SplitR (SplitR p)) (isAncestorEqRefl (SplitR (SplitR p)))))
            descOf5 _ d anc E5_4 =
                MkDescOf5Res
                    (isAncestorEqTrans p c4 d a4 (isStrictAncestorToEq c4 d anc))
                    (\Refl -> notAncSplitLSplitR p c1 (isAncestorEqSplitL (SplitL p) (SplitL p) (isAncestorEqRefl (SplitL p))) (isAncestorEqTrans (SplitR p) c4 c1 (isAncestorEqSplitL (SplitR p) (SplitR (SplitR p)) (isAncestorEqSplitR (SplitR p) (SplitR p) (isAncestorEqRefl (SplitR p)))) (isStrictAncestorToEq c4 c1 anc)))
                    (\Refl -> notAncSplitLSplitR p c2 (isAncestorEqSplitR (SplitL p) (SplitL p) (isAncestorEqRefl (SplitL p))) (isAncestorEqTrans (SplitR p) c4 c2 (isAncestorEqSplitL (SplitR p) (SplitR (SplitR p)) (isAncestorEqSplitR (SplitR p) (SplitR p) (isAncestorEqRefl (SplitR p)))) (isStrictAncestorToEq c4 c2 anc)))
                    (\Refl -> notAncSplitLSplitR (SplitR p) c3 (isAncestorEqRefl c3) (isAncestorEqTrans (SplitR (SplitR p)) c4 c3 (isAncestorEqSplitL (SplitR (SplitR p)) (SplitR (SplitR p)) (isAncestorEqRefl (SplitR (SplitR p)))) (isStrictAncestorToEq c4 c3 anc)))
                    (\Refl -> notStrictAncestorSelf c4 anc)
                    (\Refl -> notAncSplitLSplitR (SplitR (SplitR p)) c5 (isStrictAncestorToEq c4 c5 anc) (isAncestorEqRefl c5))
            descOf5 _ d anc E5_5 =
                MkDescOf5Res
                    (isAncestorEqTrans p c5 d a5 (isStrictAncestorToEq c5 d anc))
                    (\Refl -> notAncSplitLSplitR p c1 (isAncestorEqSplitL (SplitL p) (SplitL p) (isAncestorEqRefl (SplitL p))) (isAncestorEqTrans (SplitR p) c5 c1 (isAncestorEqSplitR (SplitR p) (SplitR (SplitR p)) (isAncestorEqSplitR (SplitR p) (SplitR p) (isAncestorEqRefl (SplitR p)))) (isStrictAncestorToEq c5 c1 anc)))
                    (\Refl -> notAncSplitLSplitR p c2 (isAncestorEqSplitR (SplitL p) (SplitL p) (isAncestorEqRefl (SplitL p))) (isAncestorEqTrans (SplitR p) c5 c2 (isAncestorEqSplitR (SplitR p) (SplitR (SplitR p)) (isAncestorEqSplitR (SplitR p) (SplitR p) (isAncestorEqRefl (SplitR p)))) (isStrictAncestorToEq c5 c2 anc)))
                    (\Refl -> notAncSplitLSplitR (SplitR p) c3 (isAncestorEqRefl c3) (isAncestorEqTrans (SplitR (SplitR p)) c5 c3 (isAncestorEqSplitR (SplitR (SplitR p)) (SplitR (SplitR p)) (isAncestorEqRefl (SplitR (SplitR p)))) (isStrictAncestorToEq c5 c3 anc)))
                    (\Refl -> notAncSplitLSplitR (SplitR (SplitR p)) c4 (isAncestorEqRefl c4) (isStrictAncestorToEq c5 c4 anc))
                    (\Refl -> notStrictAncestorSelf c5 anc)
            -- Helper: no old live cell in cs can be a strict ancestor of c1..c5.
            oldNotAncOf5 ::
                foreach (c :: CellId) (k :: CellKind) ->
                lookupCell cs c :~: Just k ->
                FiveNeg (isStrictAncestor c c1 :~: True -> Void) (isStrictAncestor c c2 :~: True -> Void) (isStrictAncestor c c3 :~: True -> Void) (isStrictAncestor c c4 :~: True -> Void) (isStrictAncestor c c5 :~: True -> Void)
            oldNotAncOf5 c k eqC =
                let noP :: isAncestorEq c p :~: True -> Void
                    noP ancCP = case decBool (eqCellId c p) of
                        DBTrue e1 -> case eqCellIdSound c p e1 of
                            Refl -> case trans (sym eqC) (scNoCell sc p (isAncestorEqRefl p)) of {}
                        DBFalse e1 -> case e1 of
                            Refl -> scNoAnc sc c k eqC (undefinedSelfC p c e1 ancCP)
                    noLP :: isAncestorEq c (SplitL p) :~: True -> Void
                    noLP anc = case decBool (eqCellId c (SplitL p)) of
                        DBTrue e1 -> case eqCellIdSound c (SplitL p) e1 of
                            Refl -> case trans (sym eqC) (scNoCell sc (SplitL p) (isAncestorEqSplitL p p (isAncestorEqRefl p))) of {}
                        DBFalse e1 -> case e1 of Refl -> noP anc
                    noRP :: isAncestorEq c (SplitR p) :~: True -> Void
                    noRP anc = case decBool (eqCellId c (SplitR p)) of
                        DBTrue e1 -> case eqCellIdSound c (SplitR p) e1 of
                            Refl -> case trans (sym eqC) (scNoCell sc (SplitR p) (isAncestorEqSplitR p p (isAncestorEqRefl p))) of {}
                        DBFalse e1 -> case e1 of Refl -> noP anc
                    noRRP :: isAncestorEq c (SplitR (SplitR p)) :~: True -> Void
                    noRRP anc = case decBool (eqCellId c (SplitR (SplitR p))) of
                        DBTrue e1 -> case eqCellIdSound c (SplitR (SplitR p)) e1 of
                            Refl -> case trans (sym eqC) (scNoCell sc (SplitR (SplitR p)) (isAncestorEqSplitR p (SplitR p) (isAncestorEqSplitR p p (isAncestorEqRefl p)))) of {}
                        DBFalse e1 -> case e1 of Refl -> noRP anc
                 in MkFiveNeg noLP noLP noRP noRRP noRRP
            undefinedSelfC ::
                foreach (q :: CellId) (c :: CellId) ->
                eqCellId c q :~: False ->
                isAncestorEq c q :~: True ->
                isStrictAncestor c q :~: True
            undefinedSelfC (RootCell _) _ eqF anc = case trans (sym eqF) anc of {}
            undefinedSelfC (SplitL _) _ eqF anc = case eqF of Refl -> anc
            undefinedSelfC (SplitR _) _ eqF anc = case eqF of Refl -> anc
            -- Cell validity after adding all 5 cells to cs.
            vn5Cells :: ValidNet (MkINet cs5 ws)
            vn5Cells =
                MkValidNet
                    vw
                    ( MkPrefixFree
                        { pfCell = \c d k eqC ancCD ->
                            case classify5 c c1 c2 c3 c4 c5 of
                                Left e5 -> case descOf5 c d ancCD e5 of
                                    MkDescOf5Res ancPD n1 n2 n3 n4 n5 -> trans (notAncLeaf d d n1 n2 n3 n4 n5) (scNoCell sc d ancPD)
                                Right (MkFiveNeg n1 n2 n3 n4 n5) ->
                                    let eqOldC = trans (sym (notAncLeaf c c n1 n2 n3 n4 n5)) eqC
                                     in case oldNotAncOf5 c k eqOldC of
                                            MkFiveNeg no1 no2 no3 no4 no5 ->
                                                trans
                                                    (notAncLeaf d d (\Refl -> no1 ancCD) (\Refl -> no2 ancCD) (\Refl -> no3 ancCD) (\Refl -> no4 ancCD) (\Refl -> no5 ancCD))
                                                    (pfCell pf c d k eqOldC ancCD)
                        , pfWire = \c d k s eqC ancCD ->
                            case classify5 c c1 c2 c3 c4 c5 of
                                Left e5 -> case descOf5 c d ancCD e5 of
                                    MkDescOf5Res ancPD _ _ _ _ _ -> scNoWire sc d s ancPD
                                Right (MkFiveNeg n1 n2 n3 n4 n5) ->
                                    pfWire pf c d k s (trans (sym (notAncLeaf c c n1 n2 n3 n4 n5)) eqC) ancCD
                        }
                    )
            -- Every endpoint of {c1..c5} and @out@ is never on a strict descendant of a live cell in cs5.
            noAncLeaf5 ::
                foreach (leaf :: CellId) ->
                Either5 leaf c1 c2 c3 c4 c5 ->
                foreach (c :: CellId) (k :: CellKind) (d :: CellId) (s :: Slot) ->
                lookupCell cs5 c :~: Just k ->
                isStrictAncestor c d :~: True ->
                leaf :~: d ->
                Void
            noAncLeaf5 _ eLeaf c k d _ eqC ancCD Refl =
                case classify5 c c1 c2 c3 c4 c5 of
                    Left eC -> case descOf5 c d ancCD eC of
                        MkDescOf5Res _ n1 n2 n3 n4 n5 -> case eLeaf of
                            E5_1 -> n1 Refl
                            E5_2 -> n2 Refl
                            E5_3 -> n3 Refl
                            E5_4 -> n4 Refl
                            E5_5 -> n5 Refl
                    Right (MkFiveNeg n1 n2 n3 n4 n5) ->
                        case oldNotAncOf5 c k (trans (sym (notAncLeaf c c n1 n2 n3 n4 n5)) eqC) of
                            MkFiveNeg no1 no2 no3 no4 no5 -> case eLeaf of
                                E5_1 -> no1 ancCD
                                E5_2 -> no2 ancCD
                                E5_3 -> no3 ancCD
                                E5_4 -> no4 ancCD
                                E5_5 -> no5 ancCD
            noAncOut5 ::
                foreach (c :: CellId) (k :: CellKind) (d :: CellId) (s :: Slot) ->
                lookupCell cs5 c :~: Just k ->
                isStrictAncestor c d :~: True ->
                out :~: EPort d s ->
                Void
            noAncOut5 c k d s eqC ancCD eqOutD =
                case classify5 c c1 c2 c3 c4 c5 of
                    Left eC -> case descOf5 c d ancCD eC of
                        MkDescOf5Res ancPD _ _ _ _ _ -> outsideSubtrieNeq out p d s eos ancPD eqOutD
                    Right (MkFiveNeg n1 n2 n3 n4 n5) ->
                        noAncOut c k d s (trans (sym (notAncLeaf c c n1 n2 n3 n4 n5)) eqC) ancCD eqOutD
            -- Chain 8 WOConnectFresh ops uniformly over any 8-wire list of pairwise-distinct fresh endpoints in {out, c1..c5}.
            stepFresh ::
                foreach (eA :: Endpoint) (eB :: Endpoint) (wCur :: WireStore) ->
                ValidNet (MkINet cs5 wCur) ->
                (eA :~: eB -> Void) ->
                lookupWire wCur eA :~: Nothing ->
                lookupWire wCur eB :~: Nothing ->
                (foreach (c :: CellId) (k :: CellKind) (d :: CellId) (s :: Slot) -> lookupCell cs5 c :~: Just k -> isStrictAncestor c d :~: True -> eA :~: EPort d s -> Void) ->
                (foreach (c :: CellId) (k :: CellKind) (d :: CellId) (s :: Slot) -> lookupCell cs5 c :~: Just k -> isStrictAncestor c d :~: True -> eB :~: EPort d s -> Void) ->
                ValidNet (MkINet cs5 (applyWireOp (WOConnectFresh eA eB) wCur))
            stepFresh eA eB wCur = addFreshWireValid eA eB cs5 wCur
            nA :: foreach (leaf :: CellId) (s :: Slot) -> Either5 leaf c1 c2 c3 c4 c5 -> (foreach (c :: CellId) (k :: CellKind) (d :: CellId) (s' :: Slot) -> lookupCell cs5 c :~: Just k -> isStrictAncestor c d :~: True -> EPort leaf s :~: EPort d s' -> Void)
            nA leaf _ eL c k d s' eqC ancCD Refl = noAncLeaf5 leaf eL c k d s' eqC ancCD Refl
            -- Distinctness of c1..c5 (all pairwise unequal by constructor structure!).
            n12 :: c1 :~: c2 -> Void
            n12 = \case {}
            n13 :: c1 :~: c3 -> Void
            n13 = \case {}
            n14 :: c1 :~: c4 -> Void
            n14 = \case {}
            n15 :: c1 :~: c5 -> Void
            n15 = \case {}
            n23 :: c2 :~: c3 -> Void
            n23 = \case {}
            n24 :: c2 :~: c4 -> Void
            n24 = \case {}
            n25 :: c2 :~: c5 -> Void
            n25 = \case {}
            n34 :: c3 :~: c4 -> Void
            n34 eq34 = notSuccEqSelf (cellDepth p) (predNatEq (predNatEq (sym (congCellDepth eq34))))
            n35 :: c3 :~: c5 -> Void
            n35 = \case {}
            n45 :: c4 :~: c5 -> Void
            n45 = \case {}
            -- Helper: wire freshness of any port on c1..c4 in ws.
            f1 :: foreach (s :: Slot) -> lookupWire ws (EPort c1 s) :~: Nothing
            f1 s = scNoWire sc c1 s a1
            f2 :: foreach (s :: Slot) -> lookupWire ws (EPort c2 s) :~: Nothing
            f2 s = scNoWire sc c2 s a2
            f3 :: foreach (s :: Slot) -> lookupWire ws (EPort c3 s) :~: Nothing
            f3 s = scNoWire sc c3 s a3
            f4 :: foreach (s :: Slot) -> lookupWire ws (EPort c4 s) :~: Nothing
            f4 s = scNoWire sc c4 s a4
            -- Helper: step a fresh endpoint @q@ past an unrelated WOConnectFresh.
            skipW ::
                foreach (x :: Endpoint) (y :: Endpoint) (w0 :: WireStore) (q :: Endpoint) ->
                (q :~: x -> Void) ->
                (q :~: y -> Void) ->
                lookupWire w0 q :~: Nothing ->
                lookupWire (applyWireOp (WOConnectFresh x y) w0) q :~: Nothing
            skipW x y w0 q nQX nQY eqN = trans (lookupConnectFreshOther x y w0 q nQX nQY) eqN
            outNeq :: foreach (leaf :: CellId) (s :: Slot) -> isAncestorEq p leaf :~: True -> out :~: EPort leaf s -> Void
            outNeq leaf s = outsideSubtrieNeq out p leaf s eos
            -- First 4 wires are identical between HB and HC!
            vnW1 = stepFresh out (EPort c1 SPrin) ws vn5Cells (outNeq c1 SPrin a1) eqOutN (f1 SPrin) noAncOut5 (nA c1 SPrin E5_1)
            vnW2 =
                stepFresh
                    (EPort c1 SAux2)
                    (EPort c2 SPrin)
                    w1
                    vnW1
                    (neqCellEndpoint n12)
                    (skipW out (EPort c1 SPrin) ws (EPort c1 SAux2) (\z -> outNeq c1 SAux2 a1 (sym z)) (neqSlotEndpoint (\case {})) (f1 SAux2))
                    (skipW out (EPort c1 SPrin) ws (EPort c2 SPrin) (\z -> outNeq c2 SPrin a2 (sym z)) (neqCellEndpoint (\z -> n12 (sym z))) (f2 SPrin))
                    (nA c1 SAux2 E5_1)
                    (nA c2 SPrin E5_2)
            vnW3 =
                stepFresh
                    (EPort c2 SAux2)
                    (EPort c3 SPrin)
                    w2
                    vnW2
                    (neqCellEndpoint n23)
                    (skipW (EPort c1 SAux2) (EPort c2 SPrin) w1 (EPort c2 SAux2) (neqCellEndpoint (\z -> n12 (sym z))) (neqSlotEndpoint (\case {})) (skipW out (EPort c1 SPrin) ws (EPort c2 SAux2) (\z -> outNeq c2 SAux2 a2 (sym z)) (neqCellEndpoint (\z -> n12 (sym z))) (f2 SAux2)))
                    (skipW (EPort c1 SAux2) (EPort c2 SPrin) w1 (EPort c3 SPrin) (neqCellEndpoint (\z -> n13 (sym z))) (neqCellEndpoint (\z -> n23 (sym z))) (skipW out (EPort c1 SPrin) ws (EPort c3 SPrin) (\z -> outNeq c3 SPrin a3 (sym z)) (neqCellEndpoint (\z -> n13 (sym z))) (f3 SPrin)))
                    (nA c2 SAux2 E5_2)
                    (nA c3 SPrin E5_3)
            vnW4 =
                stepFresh
                    (EPort c1 SAux1)
                    (EPort c4 SPrin)
                    w3
                    vnW3
                    (neqCellEndpoint n14)
                    (skipW (EPort c2 SAux2) (EPort c3 SPrin) w2 (EPort c1 SAux1) (neqCellEndpoint n12) (neqCellEndpoint n13) (skipW (EPort c1 SAux2) (EPort c2 SPrin) w1 (EPort c1 SAux1) (neqSlotEndpoint (\case {})) (neqCellEndpoint n12) (skipW out (EPort c1 SPrin) ws (EPort c1 SAux1) (\z -> outNeq c1 SAux1 a1 (sym z)) (neqSlotEndpoint (\case {})) (f1 SAux1))))
                    (skipW (EPort c2 SAux2) (EPort c3 SPrin) w2 (EPort c4 SPrin) (neqCellEndpoint (\z -> n24 (sym z))) (neqCellEndpoint (\z -> n34 (sym z))) (skipW (EPort c1 SAux2) (EPort c2 SPrin) w1 (EPort c4 SPrin) (neqCellEndpoint (\z -> n14 (sym z))) (neqCellEndpoint (\z -> n24 (sym z))) (skipW out (EPort c1 SPrin) ws (EPort c4 SPrin) (\z -> outNeq c4 SPrin a4 (sym z)) (neqCellEndpoint (\z -> n14 (sym z))) (f4 SPrin))))
                    (nA c1 SAux1 E5_1)
                    (nA c4 SPrin E5_4)
            -- Remaining 8 unused ports after w4: c2.aux1, c3.aux1, c3.aux2, c4.aux1, c4.aux2, c5.prin, c5.aux1, c5.aux2.
            freshAfter4 ::
                foreach (leaf :: CellId) (s :: Slot) ->
                isAncestorEq p leaf :~: True ->
                (EPort leaf s :~: EPort c1 SPrin -> Void) ->
                (EPort leaf s :~: EPort c1 SAux2 -> Void) ->
                (EPort leaf s :~: EPort c2 SPrin -> Void) ->
                (EPort leaf s :~: EPort c2 SAux2 -> Void) ->
                (EPort leaf s :~: EPort c3 SPrin -> Void) ->
                (EPort leaf s :~: EPort c1 SAux1 -> Void) ->
                (EPort leaf s :~: EPort c4 SPrin -> Void) ->
                lookupWire w4 (EPort leaf s) :~: Nothing
            freshAfter4 leaf s aL k1 k2 k3 k4 k5 k6 k7 =
                skipW
                    (EPort c1 SAux1)
                    (EPort c4 SPrin)
                    w3
                    (EPort leaf s)
                    k6
                    k7
                    ( skipW
                        (EPort c2 SAux2)
                        (EPort c3 SPrin)
                        w2
                        (EPort leaf s)
                        k4
                        k5
                        ( skipW
                            (EPort c1 SAux2)
                            (EPort c2 SPrin)
                            w1
                            (EPort leaf s)
                            k2
                            k3
                            (skipW out (EPort c1 SPrin) ws (EPort leaf s) (\z -> outNeq leaf s aL (sym z)) k1 (scNoWire sc leaf s aL))
                        )
                    )
            q21 = freshAfter4 c2 SAux1 a2 (neqCellEndpoint (\z -> n12 (sym z))) (neqCellEndpoint (\z -> n12 (sym z))) (neqSlotEndpoint (\case {})) (neqSlotEndpoint (\case {})) (neqCellEndpoint n23) (neqCellEndpoint (\z -> n12 (sym z))) (neqCellEndpoint n24)
            q31 = freshAfter4 c3 SAux1 a3 (neqCellEndpoint (\z -> n13 (sym z))) (neqCellEndpoint (\z -> n13 (sym z))) (neqCellEndpoint (\z -> n23 (sym z))) (neqCellEndpoint (\z -> n23 (sym z))) (neqSlotEndpoint (\case {})) (neqCellEndpoint (\z -> n13 (sym z))) (neqCellEndpoint n34)
            q32 = freshAfter4 c3 SAux2 a3 (neqCellEndpoint (\z -> n13 (sym z))) (neqCellEndpoint (\z -> n13 (sym z))) (neqCellEndpoint (\z -> n23 (sym z))) (neqCellEndpoint (\z -> n23 (sym z))) (neqSlotEndpoint (\case {})) (neqCellEndpoint (\z -> n13 (sym z))) (neqCellEndpoint n34)
            q41 = freshAfter4 c4 SAux1 a4 (neqCellEndpoint (\z -> n14 (sym z))) (neqCellEndpoint (\z -> n14 (sym z))) (neqCellEndpoint (\z -> n24 (sym z))) (neqCellEndpoint (\z -> n24 (sym z))) (neqCellEndpoint (\z -> n34 (sym z))) (neqCellEndpoint (\z -> n14 (sym z))) (neqSlotEndpoint (\case {}))
            q42 = freshAfter4 c4 SAux2 a4 (neqCellEndpoint (\z -> n14 (sym z))) (neqCellEndpoint (\z -> n14 (sym z))) (neqCellEndpoint (\z -> n24 (sym z))) (neqCellEndpoint (\z -> n24 (sym z))) (neqCellEndpoint (\z -> n34 (sym z))) (neqCellEndpoint (\z -> n14 (sym z))) (neqSlotEndpoint (\case {}))
            q50 = freshAfter4 c5 SPrin a5 (neqCellEndpoint (\z -> n15 (sym z))) (neqCellEndpoint (\z -> n15 (sym z))) (neqCellEndpoint (\z -> n25 (sym z))) (neqCellEndpoint (\z -> n25 (sym z))) (neqCellEndpoint (\z -> n35 (sym z))) (neqCellEndpoint (\z -> n15 (sym z))) (neqCellEndpoint (\z -> n45 (sym z)))
            q51 = freshAfter4 c5 SAux1 a5 (neqCellEndpoint (\z -> n15 (sym z))) (neqCellEndpoint (\z -> n15 (sym z))) (neqCellEndpoint (\z -> n25 (sym z))) (neqCellEndpoint (\z -> n25 (sym z))) (neqCellEndpoint (\z -> n35 (sym z))) (neqCellEndpoint (\z -> n15 (sym z))) (neqCellEndpoint (\z -> n45 (sym z)))
            q52 = freshAfter4 c5 SAux2 a5 (neqCellEndpoint (\z -> n15 (sym z))) (neqCellEndpoint (\z -> n15 (sym z))) (neqCellEndpoint (\z -> n25 (sym z))) (neqCellEndpoint (\z -> n25 (sym z))) (neqCellEndpoint (\z -> n35 (sym z))) (neqCellEndpoint (\z -> n15 (sym z))) (neqCellEndpoint (\z -> n45 (sym z)))
            -- Helper: wire lookup for any external endpoint @e /= out@ outside sub-trie @p@ skips w1..w4.
            skipW4Ext :: foreach (e :: Endpoint) -> EndpointOutsideSubtrie e p -> (e :~: out -> Void) -> lookupWire w4 e :~: lookupWire ws e
            skipW4Ext e eosE nEO =
                trans
                    (lookupConnectFreshOther (EPort c1 SAux1) (EPort c4 SPrin) w3 e (outsideSubtrieNeq e p c1 SAux1 eosE a1) (outsideSubtrieNeq e p c4 SPrin eosE a4))
                    ( trans
                        (lookupConnectFreshOther (EPort c2 SAux2) (EPort c3 SPrin) w2 e (outsideSubtrieNeq e p c2 SAux2 eosE a2) (outsideSubtrieNeq e p c3 SPrin eosE a3))
                        ( trans
                            (lookupConnectFreshOther (EPort c1 SAux2) (EPort c2 SPrin) w1 e (outsideSubtrieNeq e p c1 SAux2 eosE a1) (outsideSubtrieNeq e p c2 SPrin eosE a2))
                            (lookupConnectFreshOther out (EPort c1 SPrin) ws e nEO (outsideSubtrieNeq e p c1 SPrin eosE a1))
                        )
                    )
            goB ::
                foreach (w5 :: WireStore) (w6 :: WireStore) (w7 :: WireStore) ->
                w5 :~: applyWireOp (WOConnectFresh (EPort c2 SAux1) (EPort c5 SPrin)) w4 ->
                w6 :~: applyWireOp (WOConnectFresh (EPort c3 SAux1) (EPort c5 SAux1)) w5 ->
                w7 :~: applyWireOp (WOConnectFresh (EPort c5 SAux2) (EPort c4 SAux1)) w6 ->
                CompileValidRes p out (fiveCellEntries p) (fiveCellWires True p out) cs ws
            goB w5 w6 w7 Refl Refl Refl =
                let vnW5 = stepFresh (EPort c2 SAux1) (EPort c5 SPrin) w4 vnW4 (neqCellEndpoint n25) q21 q50 (nA c2 SAux1 E5_2) (nA c5 SPrin E5_5)
                    vnW6 =
                        stepFresh
                            (EPort c3 SAux1)
                            (EPort c5 SAux1)
                            w5
                            vnW5
                            (neqCellEndpoint n35)
                            (skipW (EPort c2 SAux1) (EPort c5 SPrin) w4 (EPort c3 SAux1) (neqCellEndpoint (\z -> n23 (sym z))) (neqCellEndpoint n35) q31)
                            (skipW (EPort c2 SAux1) (EPort c5 SPrin) w4 (EPort c5 SAux1) (neqCellEndpoint (\z -> n25 (sym z))) (neqSlotEndpoint (\case {})) q51)
                            (nA c3 SAux1 E5_3)
                            (nA c5 SAux1 E5_5)
                    vnW7 =
                        stepFresh
                            (EPort c5 SAux2)
                            (EPort c4 SAux1)
                            w6
                            vnW6
                            (neqCellEndpoint (\z -> n45 (sym z)))
                            (skipW (EPort c3 SAux1) (EPort c5 SAux1) w5 (EPort c5 SAux2) (neqCellEndpoint (\z -> n35 (sym z))) (neqSlotEndpoint (\case {})) (skipW (EPort c2 SAux1) (EPort c5 SPrin) w4 (EPort c5 SAux2) (neqCellEndpoint (\z -> n25 (sym z))) (neqSlotEndpoint (\case {})) q52))
                            (skipW (EPort c3 SAux1) (EPort c5 SAux1) w5 (EPort c4 SAux1) (neqCellEndpoint (\z -> n34 (sym z))) (neqCellEndpoint n45) (skipW (EPort c2 SAux1) (EPort c5 SPrin) w4 (EPort c4 SAux1) (neqCellEndpoint (\z -> n24 (sym z))) (neqCellEndpoint n45) q41))
                            (nA c5 SAux2 E5_5)
                            (nA c4 SAux1 E5_4)
                    vnW8 =
                        stepFresh
                            (EPort c4 SAux2)
                            (EPort c3 SAux2)
                            w7
                            vnW7
                            (neqCellEndpoint (\z -> n34 (sym z)))
                            (skipW (EPort c5 SAux2) (EPort c4 SAux1) w6 (EPort c4 SAux2) (neqCellEndpoint n45) (neqSlotEndpoint (\case {})) (skipW (EPort c3 SAux1) (EPort c5 SAux1) w5 (EPort c4 SAux2) (neqCellEndpoint (\z -> n34 (sym z))) (neqCellEndpoint n45) (skipW (EPort c2 SAux1) (EPort c5 SPrin) w4 (EPort c4 SAux2) (neqCellEndpoint (\z -> n24 (sym z))) (neqCellEndpoint n45) q42)))
                            (skipW (EPort c5 SAux2) (EPort c4 SAux1) w6 (EPort c3 SAux2) (neqCellEndpoint n35) (neqCellEndpoint n34) (skipW (EPort c3 SAux1) (EPort c5 SAux1) w5 (EPort c3 SAux2) (neqSlotEndpoint (\case {})) (neqCellEndpoint n35) (skipW (EPort c2 SAux1) (EPort c5 SPrin) w4 (EPort c3 SAux2) (neqCellEndpoint (\z -> n23 (sym z))) (neqCellEndpoint n35) q32)))
                            (nA c4 SAux2 E5_4)
                            (nA c3 SAux2 E5_3)
                 in MkCompileValidRes
                        vnW8
                        outsideCells
                        ( \e eosE nEO ->
                            trans
                                (lookupConnectFreshOther (EPort c4 SAux2) (EPort c3 SAux2) w7 e (outsideSubtrieNeq e p c4 SAux2 eosE a4) (outsideSubtrieNeq e p c3 SAux2 eosE a3))
                                ( trans
                                    (lookupConnectFreshOther (EPort c5 SAux2) (EPort c4 SAux1) w6 e (outsideSubtrieNeq e p c5 SAux2 eosE a5) (outsideSubtrieNeq e p c4 SAux1 eosE a4))
                                    ( trans
                                        (lookupConnectFreshOther (EPort c3 SAux1) (EPort c5 SAux1) w5 e (outsideSubtrieNeq e p c3 SAux1 eosE a3) (outsideSubtrieNeq e p c5 SAux1 eosE a5))
                                        (trans (lookupConnectFreshOther (EPort c2 SAux1) (EPort c5 SPrin) w4 e (outsideSubtrieNeq e p c2 SAux1 eosE a2) (outsideSubtrieNeq e p c5 SPrin eosE a5)) (skipW4Ext e eosE nEO))
                                    )
                                )
                        )
            goC ::
                foreach (w5 :: WireStore) (w6 :: WireStore) (w7 :: WireStore) ->
                w5 :~: applyWireOp (WOConnectFresh (EPort c3 SAux1) (EPort c4 SAux1)) w4 ->
                w6 :~: applyWireOp (WOConnectFresh (EPort c4 SAux2) (EPort c5 SPrin)) w5 ->
                w7 :~: applyWireOp (WOConnectFresh (EPort c2 SAux1) (EPort c5 SAux1)) w6 ->
                CompileValidRes p out (fiveCellEntries p) (fiveCellWires False p out) cs ws
            goC w5 w6 w7 Refl Refl Refl =
                let vnW5 = stepFresh (EPort c3 SAux1) (EPort c4 SAux1) w4 vnW4 (neqCellEndpoint n34) q31 q41 (nA c3 SAux1 E5_3) (nA c4 SAux1 E5_4)
                    vnW6 =
                        stepFresh
                            (EPort c4 SAux2)
                            (EPort c5 SPrin)
                            w5
                            vnW5
                            (neqCellEndpoint n45)
                            (skipW (EPort c3 SAux1) (EPort c4 SAux1) w4 (EPort c4 SAux2) (neqCellEndpoint (\z -> n34 (sym z))) (neqSlotEndpoint (\case {})) q42)
                            (skipW (EPort c3 SAux1) (EPort c4 SAux1) w4 (EPort c5 SPrin) (neqCellEndpoint (\z -> n35 (sym z))) (neqCellEndpoint (\z -> n45 (sym z))) q50)
                            (nA c4 SAux2 E5_4)
                            (nA c5 SPrin E5_5)
                    vnW7 =
                        stepFresh
                            (EPort c2 SAux1)
                            (EPort c5 SAux1)
                            w6
                            vnW6
                            (neqCellEndpoint n25)
                            (skipW (EPort c4 SAux2) (EPort c5 SPrin) w5 (EPort c2 SAux1) (neqCellEndpoint n24) (neqCellEndpoint n25) (skipW (EPort c3 SAux1) (EPort c4 SAux1) w4 (EPort c2 SAux1) (neqCellEndpoint n23) (neqCellEndpoint n24) q21))
                            (skipW (EPort c4 SAux2) (EPort c5 SPrin) w5 (EPort c5 SAux1) (neqCellEndpoint (\z -> n45 (sym z))) (neqSlotEndpoint (\case {})) (skipW (EPort c3 SAux1) (EPort c4 SAux1) w4 (EPort c5 SAux1) (neqCellEndpoint (\z -> n35 (sym z))) (neqCellEndpoint (\z -> n45 (sym z))) q51))
                            (nA c2 SAux1 E5_2)
                            (nA c5 SAux1 E5_5)
                    vnW8 =
                        stepFresh
                            (EPort c5 SAux2)
                            (EPort c3 SAux2)
                            w7
                            vnW7
                            (neqCellEndpoint (\z -> n35 (sym z)))
                            (skipW (EPort c2 SAux1) (EPort c5 SAux1) w6 (EPort c5 SAux2) (neqCellEndpoint (\z -> n25 (sym z))) (neqSlotEndpoint (\case {})) (skipW (EPort c4 SAux2) (EPort c5 SPrin) w5 (EPort c5 SAux2) (neqCellEndpoint (\z -> n45 (sym z))) (neqSlotEndpoint (\case {})) (skipW (EPort c3 SAux1) (EPort c4 SAux1) w4 (EPort c5 SAux2) (neqCellEndpoint (\z -> n35 (sym z))) (neqCellEndpoint (\z -> n45 (sym z))) q52)))
                            (skipW (EPort c2 SAux1) (EPort c5 SAux1) w6 (EPort c3 SAux2) (neqCellEndpoint (\z -> n23 (sym z))) (neqCellEndpoint n35) (skipW (EPort c4 SAux2) (EPort c5 SPrin) w5 (EPort c3 SAux2) (neqCellEndpoint n34) (neqCellEndpoint n35) (skipW (EPort c3 SAux1) (EPort c4 SAux1) w4 (EPort c3 SAux2) (neqSlotEndpoint (\case {})) (neqCellEndpoint n34) q32)))
                            (nA c5 SAux2 E5_5)
                            (nA c3 SAux2 E5_3)
                 in MkCompileValidRes
                        vnW8
                        outsideCells
                        ( \e eosE nEO ->
                            trans
                                (lookupConnectFreshOther (EPort c5 SAux2) (EPort c3 SAux2) w7 e (outsideSubtrieNeq e p c5 SAux2 eosE a5) (outsideSubtrieNeq e p c3 SAux2 eosE a3))
                                ( trans
                                    (lookupConnectFreshOther (EPort c2 SAux1) (EPort c5 SAux1) w6 e (outsideSubtrieNeq e p c2 SAux1 eosE a2) (outsideSubtrieNeq e p c5 SAux1 eosE a5))
                                    ( trans
                                        (lookupConnectFreshOther (EPort c4 SAux2) (EPort c5 SPrin) w5 e (outsideSubtrieNeq e p c4 SAux2 eosE a4) (outsideSubtrieNeq e p c5 SPrin eosE a5))
                                        (trans (lookupConnectFreshOther (EPort c3 SAux1) (EPort c4 SAux1) w4 e (outsideSubtrieNeq e p c3 SAux1 eosE a3) (outsideSubtrieNeq e p c4 SAux1 eosE a4)) (skipW4Ext e eosE nEO))
                                    )
                                )
                        )
         in case isB of
                True ->
                    goB
                        (applyWireOp (WOConnectFresh (EPort c2 SAux1) (EPort c5 SPrin)) w4)
                        (applyWireOp (WOConnectFresh (EPort c3 SAux1) (EPort c5 SAux1)) (applyWireOp (WOConnectFresh (EPort c2 SAux1) (EPort c5 SPrin)) w4))
                        (applyWireOp (WOConnectFresh (EPort c5 SAux2) (EPort c4 SAux1)) (applyWireOp (WOConnectFresh (EPort c3 SAux1) (EPort c5 SAux1)) (applyWireOp (WOConnectFresh (EPort c2 SAux1) (EPort c5 SPrin)) w4)))
                        Refl
                        Refl
                        Refl
                False ->
                    goC
                        (applyWireOp (WOConnectFresh (EPort c3 SAux1) (EPort c4 SAux1)) w4)
                        (applyWireOp (WOConnectFresh (EPort c4 SAux2) (EPort c5 SPrin)) (applyWireOp (WOConnectFresh (EPort c3 SAux1) (EPort c4 SAux1)) w4))
                        (applyWireOp (WOConnectFresh (EPort c2 SAux1) (EPort c5 SAux1)) (applyWireOp (WOConnectFresh (EPort c4 SAux2) (EPort c5 SPrin)) (applyWireOp (WOConnectFresh (EPort c3 SAux1) (EPort c4 SAux1)) w4)))
                        Refl
                        Refl
                        Refl

-- | Five-way equality witness helper for 'compileFiveCellGadgetValid'.
type Either5 :: CellId -> CellId -> CellId -> CellId -> CellId -> CellId -> Type
data Either5 c c1 c2 c3 c4 c5 where
    E5_1 :: forall {c1 :: CellId} {c2 :: CellId} {c3 :: CellId} {c4 :: CellId} {c5 :: CellId}. Either5 c1 c1 c2 c3 c4 c5
    E5_2 :: forall {c1 :: CellId} {c2 :: CellId} {c3 :: CellId} {c4 :: CellId} {c5 :: CellId}. Either5 c2 c1 c2 c3 c4 c5
    E5_3 :: forall {c1 :: CellId} {c2 :: CellId} {c3 :: CellId} {c4 :: CellId} {c5 :: CellId}. Either5 c3 c1 c2 c3 c4 c5
    E5_4 :: forall {c1 :: CellId} {c2 :: CellId} {c3 :: CellId} {c4 :: CellId} {c5 :: CellId}. Either5 c4 c1 c2 c3 c4 c5
    E5_5 :: forall {c1 :: CellId} {c2 :: CellId} {c3 :: CellId} {c4 :: CellId} {c5 :: CellId}. Either5 c5 c1 c2 c3 c4 c5

-- | Decide whether @c@ equals one of @{c1..c5}@ or is distinct from all five.
classify5 ::
    foreach (c :: CellId) (c1 :: CellId) (c2 :: CellId) (c3 :: CellId) (c4 :: CellId) (c5 :: CellId) ->
    Either (Either5 c c1 c2 c3 c4 c5) (FiveNeg (c :~: c1 -> Void) (c :~: c2 -> Void) (c :~: c3 -> Void) (c :~: c4 -> Void) (c :~: c5 -> Void))
classify5 c c1 c2 c3 c4 c5 =
    case decBool (eqCellId c c1) of
        DBTrue e1 -> case eqCellIdSound c c1 e1 of Refl -> Left E5_1
        DBFalse e1 ->
            let n1 :: c :~: c1 -> Void
                n1 Refl = case trans (sym e1) (eqCellIdRefl c) of {}
             in case decBool (eqCellId c c2) of
                    DBTrue e2 -> case eqCellIdSound c c2 e2 of Refl -> Left E5_2
                    DBFalse e2 ->
                        let n2 :: c :~: c2 -> Void
                            n2 Refl = case trans (sym e2) (eqCellIdRefl c) of {}
                         in case decBool (eqCellId c c3) of
                                DBTrue e3 -> case eqCellIdSound c c3 e3 of Refl -> Left E5_3
                                DBFalse e3 ->
                                    let n3 :: c :~: c3 -> Void
                                        n3 Refl = case trans (sym e3) (eqCellIdRefl c) of {}
                                     in case decBool (eqCellId c c4) of
                                            DBTrue e4 -> case eqCellIdSound c c4 e4 of Refl -> Left E5_4
                                            DBFalse e4 ->
                                                let n4 :: c :~: c4 -> Void
                                                    n4 Refl = case trans (sym e4) (eqCellIdRefl c) of {}
                                                 in case decBool (eqCellId c c5) of
                                                        DBTrue e5 -> case eqCellIdSound c c5 e5 of Refl -> Left E5_5
                                                        DBFalse e5 ->
                                                            let n5 :: c :~: c5 -> Void
                                                                n5 Refl = case trans (sym e5) (eqCellIdRefl c) of {}
                                                             in Right (MkFiveNeg n1 n2 n3 n4 n5)

-- | Every closed @BCI@ term compiled by 'compileBCIToINet' produces a 'ValidNet'.
compileBCIValidNet ::
    foreach (t :: HTerm) (net :: INet) ->
    compileBCIToINet t :~: Just net ->
    ValidNet net
compileBCIValidNet t net eq = go (compileBCIToNetAt (RootCell Zero) (EFree Zero) t) Refl eq
  where
    emptyVN :: ValidNet (MkINet [] [])
    emptyVN =
        MkValidNet
            (MkValidWiring (\_ _ e -> case e of {}) (\_ e -> case e of {}))
            (MkPrefixFree (\_ _ _ e _ -> case e of {}) (\_ _ _ _ e _ -> case e of {}))
    emptySC :: SubtrieClear (RootCell Zero) [] []
    emptySC = MkSubtrieClear (\_ _ -> Refl) (\_ _ _ -> Refl) (\_ _ e _ -> case e of {})
    go ::
        foreach (m :: Maybe CompileNetOut) ->
        compileBCIToNetAt (RootCell Zero) (EFree Zero) t :~: m ->
        materializeNet m :~: Just net ->
        ValidNet net
    go Nothing _ e = case e of {}
    go (Just r@(MkCompileNetOut _ _)) eqR Refl =
        case compileBCIToNetAtValid t (RootCell Zero) (EFree Zero) r [] [] eqR emptyVN emptySC EOSFree Refl (\_ _ _ _ e _ _ -> case e of {}) of
            MkCompileValidRes vn _ _ -> vn

-- | 'compileGoIToNetAt' agrees verbatim with 'compileBCIToNetAt' on every witnessed 'CompiledBCI' pair.
compileBCIGoIAgreeWitness ::
    forall {t :: HTerm} {g :: GoI}.
    foreach (p :: CellId) (out :: Endpoint) ->
    CompiledBCI t g ->
    compileGoIToNetAt p out g :~: compileBCIToNetAt p out t
compileBCIGoIAgreeWitness _ _ CBI = Refl
compileBCIGoIAgreeWitness _ _ CBB = Refl
compileBCIGoIAgreeWitness _ _ CBC = Refl
compileBCIGoIAgreeWitness p _ (CBApp cf ca) =
    case compileBCIGoIAgreeWitness (SplitR (SplitL p)) (EPort (SplitL (SplitL p)) SPrin) cf of
        Refl -> case compileBCIGoIAgreeWitness (SplitR p) (EPort (SplitL (SplitL p)) SAux1) ca of
            Refl -> Refl

-- | Stage-1 'GoI' compilation followed by 'compileGoIToINet' equals 'compileBCIToINet'.
compileBCIGoIAgree ::
    foreach (t :: HTerm) (g :: GoI) ->
    compileBCI t :~: Just g ->
    compileGoIToINet g :~: compileBCIToINet t
compileBCIGoIAgree t g eq =
    case compileBCIGoIAgreeWitness (RootCell Zero) (EFree Zero) (compileBCIToWitness t g eq) of
        Refl -> Refl

-- ---------------------------------------------------------------------------
-- Universal CON-CON beta-contraction theorems for I, B, and C
-- ---------------------------------------------------------------------------

-- | Helper: reducing one @CON-CON@ annihilation pair @(lam, app)@ splices @(lam.aux1, app.aux1)@ and @(lam.aux2, app.aux2)@.
conAnnihilateStepWires ::
    foreach (net :: INet) (lam :: CellId) (app :: CellId) (x :: Endpoint) (y :: Endpoint) ->
    ValidNet net ->
    (lam :~: app -> Void) ->
    lookupCell (netCells net) lam :~: Just CKCon ->
    lookupCell (netCells net) app :~: Just CKCon ->
    lookupWire (netWires net) (EPort lam SPrin) :~: Just (EPort app SPrin) ->
    lookupWire (netWires net) (EPort lam SAux1) :~: Just x ->
    lookupWire (netWires net) (EPort app SAux1) :~: Just y ->
    (x :~: EPort lam SPrin -> Void) ->
    (x :~: EPort app SPrin -> Void) ->
    (x :~: EPort lam SAux1 -> Void) ->
    (x :~: EPort app SAux1 -> Void) ->
    (x :~: EPort lam SAux2 -> Void) ->
    (x :~: EPort app SAux2 -> Void) ->
    (y :~: EPort lam SPrin -> Void) ->
    (y :~: EPort app SPrin -> Void) ->
    (y :~: EPort lam SAux1 -> Void) ->
    (y :~: EPort app SAux1 -> Void) ->
    (y :~: EPort lam SAux2 -> Void) ->
    (y :~: EPort app SAux2 -> Void) ->
    lookupWire (netWires (stepPair (MkActivePair lam app) net)) x :~: Just y
conAnnihilateStepWires (MkINet _ ws) lam app x y (MkValidNet vw _) neq eqL eqA eqLA eqLX eqAY nXLP nXAP _ nXAA1 nXLA2 nXAA2 _ _ _ _ nYLA2 nYAA2 =
    case eqL of
        Refl -> case eqA of
            Refl ->
                go
                    (applyWireOp (WODisconnect (EPort lam SPrin) (EPort app SPrin)) ws)
                    (applyWireOp (WOSplice (EPort lam SAux1) (EPort app SAux1)) (applyWireOp (WODisconnect (EPort lam SPrin) (EPort app SPrin)) ws))
                    Refl
                    Refl
  where
    go ::
        foreach (ws1 :: WireStore) (ws2 :: WireStore) ->
        ws1 :~: applyWireOp (WODisconnect (EPort lam SPrin) (EPort app SPrin)) ws ->
        ws2 :~: applyWireOp (WOSplice (EPort lam SAux1) (EPort app SAux1)) ws1 ->
        lookupWire (applyWireOp (WOSplice (EPort lam SAux2) (EPort app SAux2)) ws2) x :~: Just y
    go ws1 ws2 Refl Refl =
        let r1 = ORDisconnect (neqCellEndpoint neq) eqLA
            vw1 = applyWireOpValid (WODisconnect (EPort lam SPrin) (EPort app SPrin)) ws vw r1
            r2 = ORSplice (neqCellEndpoint neq)
            vw2 = applyWireOpValid (WOSplice (EPort lam SAux1) (EPort app SAux1)) ws1 vw1 r2
            eqX1 :: lookupWire ws1 x :~: Just (EPort lam SAux1)
            eqX1 = trans (lookupDisconnectOther (EPort lam SPrin) (EPort app SPrin) ws x nXLP nXAP) (vwSym vw (EPort lam SAux1) x eqLX)
            eqA1 :: lookupWire ws1 (EPort app SAux1) :~: Just y
            eqA1 = trans (lookupDisconnectOther (EPort lam SPrin) (EPort app SPrin) ws (EPort app SAux1) (neqCellEndpoint (\e -> neq (sym e))) (neqSlotEndpoint (\case {}))) eqAY
            eqX2 :: lookupWire ws2 x :~: Just y
            eqX2 = trans (lookupSpliceHitA (EPort lam SAux1) (EPort app SAux1) ws1 x vw1 (neqCellEndpoint neq) nXAA1 eqX1) eqA1
            nX2LA2 :: lookupWire ws2 x :~: Just (EPort lam SAux2) -> Void
            nX2LA2 h = nYLA2 (case trans (sym eqX2) h of Refl -> Refl)
            nX2AA2 :: lookupWire ws2 x :~: Just (EPort app SAux2) -> Void
            nX2AA2 h = nYAA2 (case trans (sym eqX2) h of Refl -> Refl)
         in trans (lookupSpliceMiss (EPort lam SAux2) (EPort app SAux2) ws2 x vw2 nXLA2 nXAA2 nX2LA2 nX2AA2) eqX2

-- | Symmetric helper for the second auxiliary port pair @(lam.aux2, app.aux2)@ of a @CON-CON@ annihilation.
conAnnihilateStepWires2 ::
    foreach (net :: INet) (lam :: CellId) (app :: CellId) (x :: Endpoint) (y :: Endpoint) ->
    ValidNet net ->
    (lam :~: app -> Void) ->
    lookupCell (netCells net) lam :~: Just CKCon ->
    lookupCell (netCells net) app :~: Just CKCon ->
    lookupWire (netWires net) (EPort lam SPrin) :~: Just (EPort app SPrin) ->
    lookupWire (netWires net) (EPort lam SAux2) :~: Just x ->
    lookupWire (netWires net) (EPort app SAux2) :~: Just y ->
    (x :~: EPort lam SPrin -> Void) ->
    (x :~: EPort app SPrin -> Void) ->
    (x :~: EPort lam SAux1 -> Void) ->
    (x :~: EPort app SAux1 -> Void) ->
    (x :~: EPort lam SAux2 -> Void) ->
    (x :~: EPort app SAux2 -> Void) ->
    (y :~: EPort lam SPrin -> Void) ->
    (y :~: EPort app SPrin -> Void) ->
    (y :~: EPort lam SAux1 -> Void) ->
    (y :~: EPort app SAux1 -> Void) ->
    (y :~: EPort lam SAux2 -> Void) ->
    (y :~: EPort app SAux2 -> Void) ->
    lookupWire (netWires (stepPair (MkActivePair lam app) net)) x :~: Just y
conAnnihilateStepWires2 (MkINet _ ws) lam app x y (MkValidNet vw _) neq eqL eqA eqLA eqLX eqAY nXLP nXAP nXLA1 nXAA1 _ nXAA2 _ _ nYLA1 nYAA1 _ _ =
    case eqL of
        Refl -> case eqA of
            Refl ->
                go
                    (applyWireOp (WODisconnect (EPort lam SPrin) (EPort app SPrin)) ws)
                    (applyWireOp (WOSplice (EPort lam SAux1) (EPort app SAux1)) (applyWireOp (WODisconnect (EPort lam SPrin) (EPort app SPrin)) ws))
                    Refl
                    Refl
  where
    go ::
        foreach (ws1 :: WireStore) (ws2 :: WireStore) ->
        ws1 :~: applyWireOp (WODisconnect (EPort lam SPrin) (EPort app SPrin)) ws ->
        ws2 :~: applyWireOp (WOSplice (EPort lam SAux1) (EPort app SAux1)) ws1 ->
        lookupWire (applyWireOp (WOSplice (EPort lam SAux2) (EPort app SAux2)) ws2) x :~: Just y
    go ws1 ws2 Refl Refl =
        let r1 = ORDisconnect (neqCellEndpoint neq) eqLA
            vw1 = applyWireOpValid (WODisconnect (EPort lam SPrin) (EPort app SPrin)) ws vw r1
            r2 = ORSplice (neqCellEndpoint neq)
            vw2 = applyWireOpValid (WOSplice (EPort lam SAux1) (EPort app SAux1)) ws1 vw1 r2
            eqX1 :: lookupWire ws1 x :~: Just (EPort lam SAux2)
            eqX1 = trans (lookupDisconnectOther (EPort lam SPrin) (EPort app SPrin) ws x nXLP nXAP) (vwSym vw (EPort lam SAux2) x eqLX)
            eqA1 :: lookupWire ws1 (EPort app SAux2) :~: Just y
            eqA1 = trans (lookupDisconnectOther (EPort lam SPrin) (EPort app SPrin) ws (EPort app SAux2) (neqCellEndpoint (\e -> neq (sym e))) (neqSlotEndpoint (\case {}))) eqAY
            nX1LA1 :: lookupWire ws1 x :~: Just (EPort lam SAux1) -> Void
            nX1LA1 h = case trans (sym eqX1) h of {}
            nX1AA1 :: lookupWire ws1 x :~: Just (EPort app SAux1) -> Void
            nX1AA1 h = case trans (sym eqX1) h of {}
            nA1LA1 :: lookupWire ws1 (EPort app SAux2) :~: Just (EPort lam SAux1) -> Void
            nA1LA1 h = nYLA1 (case trans (sym eqA1) h of Refl -> Refl)
            nA1AA1 :: lookupWire ws1 (EPort app SAux2) :~: Just (EPort app SAux1) -> Void
            nA1AA1 h = nYAA1 (case trans (sym eqA1) h of Refl -> Refl)
            eqX2 :: lookupWire ws2 x :~: Just (EPort lam SAux2)
            eqX2 = trans (lookupSpliceMiss (EPort lam SAux1) (EPort app SAux1) ws1 x vw1 nXLA1 nXAA1 nX1LA1 nX1AA1) eqX1
            eqA2 :: lookupWire ws2 (EPort app SAux2) :~: Just y
            eqA2 = trans (lookupSpliceMiss (EPort lam SAux1) (EPort app SAux1) ws1 (EPort app SAux2) vw1 (neqCellEndpoint (\e -> neq (sym e))) (neqSlotEndpoint (\case {})) nA1LA1 nA1AA1) eqA1
         in trans (lookupSpliceHitA (EPort lam SAux2) (EPort app SAux2) ws2 x vw2 (neqCellEndpoint neq) nXAA2 eqX2) eqA2

-- | Named result bundle for 'inetIContract'.
type IContractRes :: INet -> CellId -> CellId -> Endpoint -> Endpoint -> Type
data IContractRes net lamI app arg res where
    MkIContractRes ::
        forall {net :: INet} {lamI :: CellId} {app :: CellId} {arg :: Endpoint} {res :: Endpoint}.
        lookupCell (netCells (stepPair (MkActivePair lamI app) net)) lamI :~: Nothing ->
        lookupCell (netCells (stepPair (MkActivePair lamI app) net)) app :~: Nothing ->
        lookupWire (netWires (stepPair (MkActivePair lamI app) net)) arg :~: Just res ->
        IContractRes net lamI app arg res

-- | Named four-endpoint non-equality witness for external ports in 'inetBContract' and 'inetCContract'.
type FourNeq :: Endpoint -> Endpoint -> Endpoint -> Endpoint -> Endpoint -> Type
data FourNeq p1 p2 p3 p4 target where
    MkFourNeq ::
        forall {p1 :: Endpoint} {p2 :: Endpoint} {p3 :: Endpoint} {p4 :: Endpoint} {target :: Endpoint}.
        (p1 :~: target -> Void) ->
        (p2 :~: target -> Void) ->
        (p3 :~: target -> Void) ->
        (p4 :~: target -> Void) ->
        FourNeq p1 p2 p3 p4 target

-- | Named four-wire result bundle for 'inetBContract' and 'inetCContract'.
type FourWireRes :: INet -> Endpoint -> Endpoint -> Endpoint -> Endpoint -> Endpoint -> Endpoint -> Endpoint -> Endpoint -> Type
data FourWireRes net a1 b1 a2 b2 a3 b3 a4 b4 where
    MkFourWireRes ::
        forall {net :: INet} {a1 :: Endpoint} {b1 :: Endpoint} {a2 :: Endpoint} {b2 :: Endpoint} {a3 :: Endpoint} {b3 :: Endpoint} {a4 :: Endpoint} {b4 :: Endpoint}.
        lookupWire (netWires net) a1 :~: Just b1 ->
        lookupWire (netWires net) a2 :~: Just b2 ->
        lookupWire (netWires net) a3 :~: Just b3 ->
        lookupWire (netWires net) a4 :~: Just b4 ->
        FourWireRes net a1 b1 a2 b2 a3 b3 a4 b4

{- | Universal @I@ combinator contraction (@I x -> x@):
in any valid net, reducing a @CON@ identity cell @lamI@ (@aux1 <-> aux2@)
against an application @CON@ cell @app@ (@aux1 <-> arg@, @aux2 <-> res@) in one
pure @CON-CON@ step removes @lamI@ and @app@ and wires @arg <-> res@.
-}
inetIContract ::
    foreach (net :: INet) (lamI :: CellId) (app :: CellId) (arg :: Endpoint) (res :: Endpoint) ->
    ValidNet net ->
    (lamI :~: app -> Void) ->
    lookupCell (netCells net) lamI :~: Just CKCon ->
    lookupCell (netCells net) app :~: Just CKCon ->
    lookupWire (netWires net) (EPort lamI SPrin) :~: Just (EPort app SPrin) ->
    lookupWire (netWires net) (EPort lamI SAux1) :~: Just (EPort lamI SAux2) ->
    lookupWire (netWires net) (EPort app SAux1) :~: Just arg ->
    lookupWire (netWires net) (EPort app SAux2) :~: Just res ->
    (arg :~: EPort lamI SPrin -> Void) ->
    (arg :~: EPort app SPrin -> Void) ->
    (arg :~: EPort lamI SAux1 -> Void) ->
    (arg :~: EPort app SAux1 -> Void) ->
    (arg :~: EPort lamI SAux2 -> Void) ->
    (arg :~: EPort app SAux2 -> Void) ->
    (res :~: EPort lamI SPrin -> Void) ->
    (res :~: EPort app SPrin -> Void) ->
    (res :~: EPort lamI SAux1 -> Void) ->
    (res :~: EPort app SAux1 -> Void) ->
    (res :~: EPort lamI SAux2 -> Void) ->
    (res :~: EPort app SAux2 -> Void) ->
    IContractRes net lamI app arg res
inetIContract (MkINet cs ws) lamI app arg res (MkValidNet vw _) neq eqI eqA eqIA eqLoop eqArg eqRes nArgIP nArgAP nArgIA1 _ _ nArgAA2 _ _ _ _ _ _ =
    case eqI of
        Refl -> case eqA of
            Refl ->
                go
                    (applyWireOp (WODisconnect (EPort lamI SPrin) (EPort app SPrin)) ws)
                    (applyWireOp (WOSplice (EPort lamI SAux1) (EPort app SAux1)) (applyWireOp (WODisconnect (EPort lamI SPrin) (EPort app SPrin)) ws))
                    Refl
                    Refl
  where
    go ::
        foreach (ws1 :: WireStore) (ws2 :: WireStore) ->
        ws1 :~: applyWireOp (WODisconnect (EPort lamI SPrin) (EPort app SPrin)) ws ->
        ws2 :~: applyWireOp (WOSplice (EPort lamI SAux1) (EPort app SAux1)) ws1 ->
        IContractRes (MkINet cs ws) lamI app arg res
    go ws1 ws2 Refl Refl =
        case eqI of
            Refl -> case eqA of
                Refl ->
                    let r1 = ORDisconnect (neqCellEndpoint neq) eqIA
                        vw1 = applyWireOpValid (WODisconnect (EPort lamI SPrin) (EPort app SPrin)) ws vw r1
                        r2 = ORSplice (neqCellEndpoint neq)
                        vw2 = applyWireOpValid (WOSplice (EPort lamI SAux1) (EPort app SAux1)) ws1 vw1 r2
                        eqArg1 :: lookupWire ws1 arg :~: Just (EPort app SAux1)
                        eqArg1 = trans (lookupDisconnectOther (EPort lamI SPrin) (EPort app SPrin) ws arg nArgIP nArgAP) (vwSym vw (EPort app SAux1) arg eqArg)
                        eqLoop1 :: lookupWire ws1 (EPort lamI SAux1) :~: Just (EPort lamI SAux2)
                        eqLoop1 = trans (lookupDisconnectOther (EPort lamI SPrin) (EPort app SPrin) ws (EPort lamI SAux1) (neqSlotEndpoint (\case {})) (neqCellEndpoint neq)) eqLoop
                        eqArg2 :: lookupWire ws2 arg :~: Just (EPort lamI SAux2)
                        eqArg2 = trans (lookupSpliceHitB (EPort lamI SAux1) (EPort app SAux1) ws1 arg vw1 (neqCellEndpoint neq) nArgIA1 eqArg1) eqLoop1
                        eqRes1 :: lookupWire ws1 (EPort app SAux2) :~: Just res
                        eqRes1 = trans (lookupDisconnectOther (EPort lamI SPrin) (EPort app SPrin) ws (EPort app SAux2) (neqCellEndpoint (\e -> neq (sym e))) (neqSlotEndpoint (\case {}))) eqRes
                        nResIA1 :: lookupWire ws1 (EPort app SAux2) :~: Just (EPort lamI SAux1) -> Void
                        nResIA1 h = case trans (sym eqRes1) h of
                            Refl -> case trans (sym eqLoop) (vwSym vw (EPort app SAux2) (EPort lamI SAux1) eqRes) of
                                Refl -> neq Refl
                        nResAA1 :: lookupWire ws1 (EPort app SAux2) :~: Just (EPort app SAux1) -> Void
                        nResAA1 h = case trans (sym eqRes1) h of
                            Refl -> nArgAA2 (case trans (sym eqArg) (vwSym vw (EPort app SAux2) (EPort app SAux1) eqRes) of Refl -> Refl)
                        eqRes2 :: lookupWire ws2 (EPort app SAux2) :~: Just res
                        eqRes2 = trans (lookupSpliceMiss (EPort lamI SAux1) (EPort app SAux1) ws1 (EPort app SAux2) vw1 (neqCellEndpoint (\e -> neq (sym e))) (neqSlotEndpoint (\case {})) nResIA1 nResAA1) eqRes1
                     in MkIContractRes
                            (trans (lookupSetCellDiff app Nothing (setCell lamI Nothing cs) lamI neq) (lookupSetCellSame lamI Nothing cs))
                            (lookupSetCellSame app Nothing (setCell lamI Nothing cs))
                            (trans (lookupSpliceHitA (EPort lamI SAux2) (EPort app SAux2) ws2 arg vw2 (neqCellEndpoint neq) nArgAA2 eqArg2) eqRes2)

-- | A @CON-CON@ step leaves every cell distinct from @u@ and @v@ unchanged.
conStepKeepCell ::
    foreach (net :: INet) (u :: CellId) (v :: CellId) (c :: CellId) (k :: CellKind) ->
    lookupCell (netCells net) u :~: Just CKCon ->
    lookupCell (netCells net) v :~: Just CKCon ->
    (c :~: u -> Void) ->
    (c :~: v -> Void) ->
    lookupCell (netCells net) c :~: Just k ->
    lookupCell (netCells (stepPair (MkActivePair u v) net)) c :~: Just k
conStepKeepCell (MkINet cs _) u v c _ eqU eqV nCU nCV eqC =
    case eqU of
        Refl -> case eqV of
            Refl -> trans (lookupSetCellDiff v Nothing (setCell u Nothing cs) c nCV) (trans (lookupSetCellDiff u Nothing cs c nCU) eqC)

-- | A @CON-CON@ step preserves any wire whose endpoints are disjoint from all six ports of @u@ and @v@.
conStepKeepWire ::
    foreach (net :: INet) (u :: CellId) (v :: CellId) (a :: Endpoint) (b :: Endpoint) ->
    ValidNet net ->
    (u :~: v -> Void) ->
    lookupCell (netCells net) u :~: Just CKCon ->
    lookupCell (netCells net) v :~: Just CKCon ->
    lookupWire (netWires net) (EPort u SPrin) :~: Just (EPort v SPrin) ->
    (a :~: EPort u SPrin -> Void) ->
    (a :~: EPort v SPrin -> Void) ->
    (a :~: EPort u SAux1 -> Void) ->
    (a :~: EPort v SAux1 -> Void) ->
    (a :~: EPort u SAux2 -> Void) ->
    (a :~: EPort v SAux2 -> Void) ->
    (b :~: EPort u SPrin -> Void) ->
    (b :~: EPort v SPrin -> Void) ->
    (b :~: EPort u SAux1 -> Void) ->
    (b :~: EPort v SAux1 -> Void) ->
    (b :~: EPort u SAux2 -> Void) ->
    (b :~: EPort v SAux2 -> Void) ->
    lookupWire (netWires net) a :~: Just b ->
    lookupWire (netWires (stepPair (MkActivePair u v) net)) a :~: Just b
conStepKeepWire net@(MkINet _ ws) u v a b vn@(MkValidNet vw _) neq eqU eqV eqUV a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 eqAB =
    let opsR = planRedexOpsReady net u v vn (MkIsActivePair (MkIsCellKind CKCon) (MkIsCellKind CKCon) neq eqU eqV eqUV)
     in case eqU of
            Refl -> case eqV of
                Refl ->
                    applyWireOpsPreservesPair
                        (planOps (planRedexKinds u CKCon v CKCon))
                        ws
                        a
                        b
                        vw
                        opsR
                        (EDOCons a1 a2 (EDOCons a3 a4 (EDOCons a5 a6 EDONil)))
                        (EDOCons b1 b2 (EDOCons b3 b4 (EDOCons b5 b6 EDONil)))
                        eqAB

{- | Universal @B@ combinator contraction (@B f g x -> f (g x)@):
in any valid net, reducing a 5-cell @CON@ composition gadget applied via three
@CON@ application cells in three sequential @CON-CON@ steps wires @appF@ and
@appG@ directly to @fP@, @gP@, @xP@, and @outP@ as @f (g x)@.
-}
inetBContract ::
    foreach (net :: INet) (lamF :: CellId) (lamG :: CellId) (lamX :: CellId) (appF :: CellId) (appG :: CellId) (ext1 :: CellId) (ext2 :: CellId) (ext3 :: CellId) (fP :: Endpoint) (gP :: Endpoint) (xP :: Endpoint) (outP :: Endpoint) ->
    ValidNet net ->
    -- All 8 cells are CKCon
    lookupCell (netCells net) lamF :~: Just CKCon ->
    lookupCell (netCells net) lamG :~: Just CKCon ->
    lookupCell (netCells net) lamX :~: Just CKCon ->
    lookupCell (netCells net) appF :~: Just CKCon ->
    lookupCell (netCells net) appG :~: Just CKCon ->
    lookupCell (netCells net) ext1 :~: Just CKCon ->
    lookupCell (netCells net) ext2 :~: Just CKCon ->
    lookupCell (netCells net) ext3 :~: Just CKCon ->
    -- Distinctness of the 3 active pairs and surviving cells
    (lamF :~: ext1 -> Void) ->
    (lamG :~: ext2 -> Void) ->
    (lamX :~: ext3 -> Void) ->
    (lamG :~: lamF -> Void) ->
    (lamG :~: ext1 -> Void) ->
    (ext2 :~: lamF -> Void) ->
    (ext2 :~: ext1 -> Void) ->
    (lamX :~: lamF -> Void) ->
    (lamX :~: ext1 -> Void) ->
    (lamX :~: lamG -> Void) ->
    (lamX :~: ext2 -> Void) ->
    (ext3 :~: lamF -> Void) ->
    (ext3 :~: ext1 -> Void) ->
    (ext3 :~: lamG -> Void) ->
    (ext3 :~: ext2 -> Void) ->
    (appF :~: lamF -> Void) ->
    (appF :~: ext1 -> Void) ->
    (appF :~: lamG -> Void) ->
    (appF :~: ext2 -> Void) ->
    (appF :~: lamX -> Void) ->
    (appF :~: ext3 -> Void) ->
    (appG :~: lamF -> Void) ->
    (appG :~: ext1 -> Void) ->
    (appG :~: lamG -> Void) ->
    (appG :~: ext2 -> Void) ->
    (appG :~: lamX -> Void) ->
    (appG :~: ext3 -> Void) ->
    (appF :~: appG -> Void) ->
    -- External ports disjoint from the 6 reduced cells
    (foreach (c :: CellId) (s :: Slot) -> Either (c :~: lamF) (Either (c :~: ext1) (Either (c :~: lamG) (Either (c :~: ext2) (Either (c :~: lamX) (c :~: ext3))))) -> FourNeq fP gP xP outP (EPort c s)) ->
    -- B gadget internal wiring + 3 application cells
    lookupWire (netWires net) (EPort lamF SPrin) :~: Just (EPort ext1 SPrin) ->
    lookupWire (netWires net) (EPort lamF SAux1) :~: Just (EPort appF SPrin) ->
    lookupWire (netWires net) (EPort lamF SAux2) :~: Just (EPort lamG SPrin) ->
    lookupWire (netWires net) (EPort lamG SAux1) :~: Just (EPort appG SPrin) ->
    lookupWire (netWires net) (EPort lamG SAux2) :~: Just (EPort lamX SPrin) ->
    lookupWire (netWires net) (EPort lamX SAux1) :~: Just (EPort appG SAux1) ->
    lookupWire (netWires net) (EPort lamX SAux2) :~: Just (EPort appF SAux2) ->
    lookupWire (netWires net) (EPort ext1 SAux1) :~: Just fP ->
    lookupWire (netWires net) (EPort ext1 SAux2) :~: Just (EPort ext2 SPrin) ->
    lookupWire (netWires net) (EPort ext2 SAux1) :~: Just gP ->
    lookupWire (netWires net) (EPort ext2 SAux2) :~: Just (EPort ext3 SPrin) ->
    lookupWire (netWires net) (EPort ext3 SAux1) :~: Just xP ->
    lookupWire (netWires net) (EPort ext3 SAux2) :~: Just outP ->
    FourWireRes
        (stepSeq [MkActivePair lamF ext1, MkActivePair lamG ext2, MkActivePair lamX ext3] net)
        (EPort appF SPrin)
        fP
        (EPort appG SPrin)
        gP
        (EPort appG SAux1)
        xP
        (EPort appF SAux2)
        outP
inetBContract net lamF lamG lamX appF appG ext1 ext2 ext3 fP gP xP outP vn cLF cLG cLX _ _ cE1 cE2 cE3 nLF1 nLG2 nLX3 nLG_LF nLG_E1 nE2_LF nE2_E1 nLX_LF nLX_E1 nLX_LG nLX_E2 nE3_LF nE3_E1 nE3_LG nE3_E2 nAF_LF nAF_E1 nAF_LG nAF_E2 nAF_LX nAF_E3 nAG_LF nAG_E1 nAG_LG nAG_E2 nAG_LX nAG_E3 _ extDisj wLF1 wLFA1 wLFA2 wLGA1 wLGA2 wLXA1 wLXA2 wE1A1 wE1A2 wE2A1 wE2A2 wE3A1 wE3A2 =
    go
        (stepPair (MkActivePair lamF ext1) net)
        (stepPair (MkActivePair lamG ext2) (stepPair (MkActivePair lamF ext1) net))
        Refl
        Refl
  where
    go ::
        foreach (net1 :: INet) (net2 :: INet) ->
        net1 :~: stepPair (MkActivePair lamF ext1) net ->
        net2 :~: stepPair (MkActivePair lamG ext2) net1 ->
        FourWireRes
            (stepSeq [MkActivePair lamF ext1, MkActivePair lamG ext2, MkActivePair lamX ext3] net)
            (EPort appF SPrin)
            fP
            (EPort appG SPrin)
            gP
            (EPort appG SAux1)
            xP
            (EPort appF SAux2)
            outP
    go net1 net2 Refl Refl =
        let fOut :: foreach (c :: CellId) (s :: Slot) -> Either (c :~: lamF) (Either (c :~: ext1) (Either (c :~: lamG) (Either (c :~: ext2) (Either (c :~: lamX) (c :~: ext3))))) -> fP :~: EPort c s -> Void
            fOut c s tag = case extDisj c s tag of MkFourNeq r _ _ _ -> r
            gOut :: foreach (c :: CellId) (s :: Slot) -> Either (c :~: lamF) (Either (c :~: ext1) (Either (c :~: lamG) (Either (c :~: ext2) (Either (c :~: lamX) (c :~: ext3))))) -> gP :~: EPort c s -> Void
            gOut c s tag = case extDisj c s tag of MkFourNeq _ r _ _ -> r
            xOut :: foreach (c :: CellId) (s :: Slot) -> Either (c :~: lamF) (Either (c :~: ext1) (Either (c :~: lamG) (Either (c :~: ext2) (Either (c :~: lamX) (c :~: ext3))))) -> xP :~: EPort c s -> Void
            xOut c s tag = case extDisj c s tag of MkFourNeq _ _ r _ -> r
            oOut :: foreach (c :: CellId) (s :: Slot) -> Either (c :~: lamF) (Either (c :~: ext1) (Either (c :~: lamG) (Either (c :~: ext2) (Either (c :~: lamX) (c :~: ext3))))) -> outP :~: EPort c s -> Void
            oOut c s tag = case extDisj c s tag of MkFourNeq _ _ _ r -> r
            -- Step 1: reduce (lamF, ext1)
            ap1 = MkIsActivePair (MkIsCellKind CKCon) (MkIsCellKind CKCon) nLF1 cLF cE1 wLF1
            vn1 = stepPairPreservesValid net lamF ext1 vn ap1
            keep1CC ::
                foreach (c1 :: CellId) (s1 :: Slot) (c2 :: CellId) (s2 :: Slot) ->
                (c1 :~: lamF -> Void) ->
                (c1 :~: ext1 -> Void) ->
                (c2 :~: lamF -> Void) ->
                (c2 :~: ext1 -> Void) ->
                lookupWire (netWires net) (EPort c1 s1) :~: Just (EPort c2 s2) ->
                lookupWire (netWires net1) (EPort c1 s1) :~: Just (EPort c2 s2)
            keep1CC c1 s1 c2 s2 aL aE bL bE =
                conStepKeepWire net lamF ext1 (EPort c1 s1) (EPort c2 s2) vn nLF1 cLF cE1 wLF1 (neqCellEndpoint aL) (neqCellEndpoint aE) (neqCellEndpoint aL) (neqCellEndpoint aE) (neqCellEndpoint aL) (neqCellEndpoint aE) (neqCellEndpoint bL) (neqCellEndpoint bE) (neqCellEndpoint bL) (neqCellEndpoint bE) (neqCellEndpoint bL) (neqCellEndpoint bE)
            wAF1 = conAnnihilateStepWires net lamF ext1 (EPort appF SPrin) fP vn nLF1 cLF cE1 wLF1 wLFA1 wE1A1 (neqCellEndpoint nAF_LF) (neqCellEndpoint nAF_E1) (neqCellEndpoint nAF_LF) (neqCellEndpoint nAF_E1) (neqCellEndpoint nAF_LF) (neqCellEndpoint nAF_E1) (fOut lamF SPrin (Left Refl)) (fOut ext1 SPrin (Right (Left Refl))) (fOut lamF SAux1 (Left Refl)) (fOut ext1 SAux1 (Right (Left Refl))) (fOut lamF SAux2 (Left Refl)) (fOut ext1 SAux2 (Right (Left Refl)))
            wLG2_1 = conAnnihilateStepWires2 net lamF ext1 (EPort lamG SPrin) (EPort ext2 SPrin) vn nLF1 cLF cE1 wLF1 wLFA2 wE1A2 (neqCellEndpoint nLG_LF) (neqCellEndpoint nLG_E1) (neqCellEndpoint nLG_LF) (neqCellEndpoint nLG_E1) (neqCellEndpoint nLG_LF) (neqCellEndpoint nLG_E1) (neqCellEndpoint nE2_LF) (neqCellEndpoint nE2_E1) (neqCellEndpoint nE2_LF) (neqCellEndpoint nE2_E1) (neqCellEndpoint nE2_LF) (neqCellEndpoint nE2_E1)
            cLG1 = conStepKeepCell net lamF ext1 lamG CKCon cLF cE1 nLG_LF nLG_E1 cLG
            cE2_1 = conStepKeepCell net lamF ext1 ext2 CKCon cLF cE1 nE2_LF nE2_E1 cE2
            cLX1 = conStepKeepCell net lamF ext1 lamX CKCon cLF cE1 nLX_LF nLX_E1 cLX
            cE3_1 = conStepKeepCell net lamF ext1 ext3 CKCon cLF cE1 nE3_LF nE3_E1 cE3
            wLGA1_1 = keep1CC lamG SAux1 appG SPrin nLG_LF nLG_E1 nAG_LF nAG_E1 wLGA1
            wLGA2_1 = keep1CC lamG SAux2 lamX SPrin nLG_LF nLG_E1 nLX_LF nLX_E1 wLGA2
            wLXA1_1 = keep1CC lamX SAux1 appG SAux1 nLX_LF nLX_E1 nAG_LF nAG_E1 wLXA1
            wLXA2_1 = keep1CC lamX SAux2 appF SAux2 nLX_LF nLX_E1 nAF_LF nAF_E1 wLXA2
            wE2A1_1 = conStepKeepWire net lamF ext1 (EPort ext2 SAux1) gP vn nLF1 cLF cE1 wLF1 (neqCellEndpoint nE2_LF) (neqCellEndpoint nE2_E1) (neqCellEndpoint nE2_LF) (neqCellEndpoint nE2_E1) (neqCellEndpoint nE2_LF) (neqCellEndpoint nE2_E1) (gOut lamF SPrin (Left Refl)) (gOut ext1 SPrin (Right (Left Refl))) (gOut lamF SAux1 (Left Refl)) (gOut ext1 SAux1 (Right (Left Refl))) (gOut lamF SAux2 (Left Refl)) (gOut ext1 SAux2 (Right (Left Refl))) wE2A1
            wE2A2_1 = keep1CC ext2 SAux2 ext3 SPrin nE2_LF nE2_E1 nE3_LF nE3_E1 wE2A2
            wE3A1_1 = conStepKeepWire net lamF ext1 (EPort ext3 SAux1) xP vn nLF1 cLF cE1 wLF1 (neqCellEndpoint nE3_LF) (neqCellEndpoint nE3_E1) (neqCellEndpoint nE3_LF) (neqCellEndpoint nE3_E1) (neqCellEndpoint nE3_LF) (neqCellEndpoint nE3_E1) (xOut lamF SPrin (Left Refl)) (xOut ext1 SPrin (Right (Left Refl))) (xOut lamF SAux1 (Left Refl)) (xOut ext1 SAux1 (Right (Left Refl))) (xOut lamF SAux2 (Left Refl)) (xOut ext1 SAux2 (Right (Left Refl))) wE3A1
            wE3A2_1 = conStepKeepWire net lamF ext1 (EPort ext3 SAux2) outP vn nLF1 cLF cE1 wLF1 (neqCellEndpoint nE3_LF) (neqCellEndpoint nE3_E1) (neqCellEndpoint nE3_LF) (neqCellEndpoint nE3_E1) (neqCellEndpoint nE3_LF) (neqCellEndpoint nE3_E1) (oOut lamF SPrin (Left Refl)) (oOut ext1 SPrin (Right (Left Refl))) (oOut lamF SAux1 (Left Refl)) (oOut ext1 SAux1 (Right (Left Refl))) (oOut lamF SAux2 (Left Refl)) (oOut ext1 SAux2 (Right (Left Refl))) wE3A2
            -- Step 2: reduce (lamG, ext2)
            ap2 = MkIsActivePair (MkIsCellKind CKCon) (MkIsCellKind CKCon) nLG2 cLG1 cE2_1 wLG2_1
            vn2 = stepPairPreservesValid net1 lamG ext2 vn1 ap2
            keep2CC ::
                foreach (c1 :: CellId) (s1 :: Slot) (c2 :: CellId) (s2 :: Slot) ->
                (c1 :~: lamG -> Void) ->
                (c1 :~: ext2 -> Void) ->
                (c2 :~: lamG -> Void) ->
                (c2 :~: ext2 -> Void) ->
                lookupWire (netWires net1) (EPort c1 s1) :~: Just (EPort c2 s2) ->
                lookupWire (netWires net2) (EPort c1 s1) :~: Just (EPort c2 s2)
            keep2CC c1 s1 c2 s2 aL aE bL bE =
                conStepKeepWire net1 lamG ext2 (EPort c1 s1) (EPort c2 s2) vn1 nLG2 cLG1 cE2_1 wLG2_1 (neqCellEndpoint aL) (neqCellEndpoint aE) (neqCellEndpoint aL) (neqCellEndpoint aE) (neqCellEndpoint aL) (neqCellEndpoint aE) (neqCellEndpoint bL) (neqCellEndpoint bE) (neqCellEndpoint bL) (neqCellEndpoint bE) (neqCellEndpoint bL) (neqCellEndpoint bE)
            wAF2 = conStepKeepWire net1 lamG ext2 (EPort appF SPrin) fP vn1 nLG2 cLG1 cE2_1 wLG2_1 (neqCellEndpoint nAF_LG) (neqCellEndpoint nAF_E2) (neqCellEndpoint nAF_LG) (neqCellEndpoint nAF_E2) (neqCellEndpoint nAF_LG) (neqCellEndpoint nAF_E2) (fOut lamG SPrin (Right (Right (Left Refl)))) (fOut ext2 SPrin (Right (Right (Right (Left Refl))))) (fOut lamG SAux1 (Right (Right (Left Refl)))) (fOut ext2 SAux1 (Right (Right (Right (Left Refl))))) (fOut lamG SAux2 (Right (Right (Left Refl)))) (fOut ext2 SAux2 (Right (Right (Right (Left Refl))))) wAF1
            wAG2 = conAnnihilateStepWires net1 lamG ext2 (EPort appG SPrin) gP vn1 nLG2 cLG1 cE2_1 wLG2_1 wLGA1_1 wE2A1_1 (neqCellEndpoint nAG_LG) (neqCellEndpoint nAG_E2) (neqCellEndpoint nAG_LG) (neqCellEndpoint nAG_E2) (neqCellEndpoint nAG_LG) (neqCellEndpoint nAG_E2) (gOut lamG SPrin (Right (Right (Left Refl)))) (gOut ext2 SPrin (Right (Right (Right (Left Refl))))) (gOut lamG SAux1 (Right (Right (Left Refl)))) (gOut ext2 SAux1 (Right (Right (Right (Left Refl))))) (gOut lamG SAux2 (Right (Right (Left Refl)))) (gOut ext2 SAux2 (Right (Right (Right (Left Refl)))))
            wLX3_2 = conAnnihilateStepWires2 net1 lamG ext2 (EPort lamX SPrin) (EPort ext3 SPrin) vn1 nLG2 cLG1 cE2_1 wLG2_1 wLGA2_1 wE2A2_1 (neqCellEndpoint nLX_LG) (neqCellEndpoint nLX_E2) (neqCellEndpoint nLX_LG) (neqCellEndpoint nLX_E2) (neqCellEndpoint nLX_LG) (neqCellEndpoint nLX_E2) (neqCellEndpoint nE3_LG) (neqCellEndpoint nE3_E2) (neqCellEndpoint nE3_LG) (neqCellEndpoint nE3_E2) (neqCellEndpoint nE3_LG) (neqCellEndpoint nE3_E2)
            cLX2 = conStepKeepCell net1 lamG ext2 lamX CKCon cLG1 cE2_1 nLX_LG nLX_E2 cLX1
            cE3_2 = conStepKeepCell net1 lamG ext2 ext3 CKCon cLG1 cE2_1 nE3_LG nE3_E2 cE3_1
            wLXA1_2 = keep2CC lamX SAux1 appG SAux1 nLX_LG nLX_E2 nAG_LG nAG_E2 wLXA1_1
            wLXA2_2 = keep2CC lamX SAux2 appF SAux2 nLX_LG nLX_E2 nAF_LG nAF_E2 wLXA2_1
            wE3A1_2 = conStepKeepWire net1 lamG ext2 (EPort ext3 SAux1) xP vn1 nLG2 cLG1 cE2_1 wLG2_1 (neqCellEndpoint nE3_LG) (neqCellEndpoint nE3_E2) (neqCellEndpoint nE3_LG) (neqCellEndpoint nE3_E2) (neqCellEndpoint nE3_LG) (neqCellEndpoint nE3_E2) (xOut lamG SPrin (Right (Right (Left Refl)))) (xOut ext2 SPrin (Right (Right (Right (Left Refl))))) (xOut lamG SAux1 (Right (Right (Left Refl)))) (xOut ext2 SAux1 (Right (Right (Right (Left Refl))))) (xOut lamG SAux2 (Right (Right (Left Refl)))) (xOut ext2 SAux2 (Right (Right (Right (Left Refl))))) wE3A1_1
            wE3A2_2 = conStepKeepWire net1 lamG ext2 (EPort ext3 SAux2) outP vn1 nLG2 cLG1 cE2_1 wLG2_1 (neqCellEndpoint nE3_LG) (neqCellEndpoint nE3_E2) (neqCellEndpoint nE3_LG) (neqCellEndpoint nE3_E2) (neqCellEndpoint nE3_LG) (neqCellEndpoint nE3_E2) (oOut lamG SPrin (Right (Right (Left Refl)))) (oOut ext2 SPrin (Right (Right (Right (Left Refl))))) (oOut lamG SAux1 (Right (Right (Left Refl)))) (oOut ext2 SAux1 (Right (Right (Right (Left Refl))))) (oOut lamG SAux2 (Right (Right (Left Refl)))) (oOut ext2 SAux2 (Right (Right (Right (Left Refl))))) wE3A2_1
            -- Step 3: reduce (lamX, ext3)
            wAF3 = conStepKeepWire net2 lamX ext3 (EPort appF SPrin) fP vn2 nLX3 cLX2 cE3_2 wLX3_2 (neqCellEndpoint nAF_LX) (neqCellEndpoint nAF_E3) (neqCellEndpoint nAF_LX) (neqCellEndpoint nAF_E3) (neqCellEndpoint nAF_LX) (neqCellEndpoint nAF_E3) (fOut lamX SPrin (Right (Right (Right (Right (Left Refl)))))) (fOut ext3 SPrin (Right (Right (Right (Right (Right Refl)))))) (fOut lamX SAux1 (Right (Right (Right (Right (Left Refl)))))) (fOut ext3 SAux1 (Right (Right (Right (Right (Right Refl)))))) (fOut lamX SAux2 (Right (Right (Right (Right (Left Refl)))))) (fOut ext3 SAux2 (Right (Right (Right (Right (Right Refl)))))) wAF2
            wAG3 = conStepKeepWire net2 lamX ext3 (EPort appG SPrin) gP vn2 nLX3 cLX2 cE3_2 wLX3_2 (neqCellEndpoint nAG_LX) (neqCellEndpoint nAG_E3) (neqCellEndpoint nAG_LX) (neqCellEndpoint nAG_E3) (neqCellEndpoint nAG_LX) (neqCellEndpoint nAG_E3) (gOut lamX SPrin (Right (Right (Right (Right (Left Refl)))))) (gOut ext3 SPrin (Right (Right (Right (Right (Right Refl)))))) (gOut lamX SAux1 (Right (Right (Right (Right (Left Refl)))))) (gOut ext3 SAux1 (Right (Right (Right (Right (Right Refl)))))) (gOut lamX SAux2 (Right (Right (Right (Right (Left Refl)))))) (gOut ext3 SAux2 (Right (Right (Right (Right (Right Refl)))))) wAG2
            wAGX3 = conAnnihilateStepWires net2 lamX ext3 (EPort appG SAux1) xP vn2 nLX3 cLX2 cE3_2 wLX3_2 wLXA1_2 wE3A1_2 (neqCellEndpoint nAG_LX) (neqCellEndpoint nAG_E3) (neqCellEndpoint nAG_LX) (neqCellEndpoint nAG_E3) (neqCellEndpoint nAG_LX) (neqCellEndpoint nAG_E3) (xOut lamX SPrin (Right (Right (Right (Right (Left Refl)))))) (xOut ext3 SPrin (Right (Right (Right (Right (Right Refl)))))) (xOut lamX SAux1 (Right (Right (Right (Right (Left Refl)))))) (xOut ext3 SAux1 (Right (Right (Right (Right (Right Refl)))))) (xOut lamX SAux2 (Right (Right (Right (Right (Left Refl)))))) (xOut ext3 SAux2 (Right (Right (Right (Right (Right Refl))))))
            wAFOut3 = conAnnihilateStepWires2 net2 lamX ext3 (EPort appF SAux2) outP vn2 nLX3 cLX2 cE3_2 wLX3_2 wLXA2_2 wE3A2_2 (neqCellEndpoint nAF_LX) (neqCellEndpoint nAF_E3) (neqCellEndpoint nAF_LX) (neqCellEndpoint nAF_E3) (neqCellEndpoint nAF_LX) (neqCellEndpoint nAF_E3) (oOut lamX SPrin (Right (Right (Right (Right (Left Refl)))))) (oOut ext3 SPrin (Right (Right (Right (Right (Right Refl)))))) (oOut lamX SAux1 (Right (Right (Right (Right (Left Refl)))))) (oOut ext3 SAux1 (Right (Right (Right (Right (Right Refl)))))) (oOut lamX SAux2 (Right (Right (Right (Right (Left Refl)))))) (oOut ext3 SAux2 (Right (Right (Right (Right (Right Refl))))))
         in MkFourWireRes wAF3 wAG3 wAGX3 wAFOut3

{- | Universal @C@ combinator contraction (@C f x y -> (f y) x@):
in any valid net, reducing a 5-cell @CON@ exchange gadget applied via three
@CON@ application cells in three sequential @CON-CON@ steps wires @app1@ and
@app2@ directly to @fP@, @yP@, @xP@, and @outP@ as @(f y) x@.
-}
inetCContract ::
    foreach (net :: INet) (lamF :: CellId) (lamX :: CellId) (lamY :: CellId) (app1 :: CellId) (app2 :: CellId) (ext1 :: CellId) (ext2 :: CellId) (ext3 :: CellId) (fP :: Endpoint) (xP :: Endpoint) (yP :: Endpoint) (outP :: Endpoint) ->
    ValidNet net ->
    lookupCell (netCells net) lamF :~: Just CKCon ->
    lookupCell (netCells net) lamX :~: Just CKCon ->
    lookupCell (netCells net) lamY :~: Just CKCon ->
    lookupCell (netCells net) app1 :~: Just CKCon ->
    lookupCell (netCells net) app2 :~: Just CKCon ->
    lookupCell (netCells net) ext1 :~: Just CKCon ->
    lookupCell (netCells net) ext2 :~: Just CKCon ->
    lookupCell (netCells net) ext3 :~: Just CKCon ->
    (lamF :~: ext1 -> Void) ->
    (lamX :~: ext2 -> Void) ->
    (lamY :~: ext3 -> Void) ->
    (lamX :~: lamF -> Void) ->
    (lamX :~: ext1 -> Void) ->
    (ext2 :~: lamF -> Void) ->
    (ext2 :~: ext1 -> Void) ->
    (lamY :~: lamF -> Void) ->
    (lamY :~: ext1 -> Void) ->
    (lamY :~: lamX -> Void) ->
    (lamY :~: ext2 -> Void) ->
    (ext3 :~: lamF -> Void) ->
    (ext3 :~: ext1 -> Void) ->
    (ext3 :~: lamX -> Void) ->
    (ext3 :~: ext2 -> Void) ->
    (app1 :~: lamF -> Void) ->
    (app1 :~: ext1 -> Void) ->
    (app1 :~: lamX -> Void) ->
    (app1 :~: ext2 -> Void) ->
    (app1 :~: lamY -> Void) ->
    (app1 :~: ext3 -> Void) ->
    (app2 :~: lamF -> Void) ->
    (app2 :~: ext1 -> Void) ->
    (app2 :~: lamX -> Void) ->
    (app2 :~: ext2 -> Void) ->
    (app2 :~: lamY -> Void) ->
    (app2 :~: ext3 -> Void) ->
    (app1 :~: app2 -> Void) ->
    (foreach (c :: CellId) (s :: Slot) -> Either (c :~: lamF) (Either (c :~: ext1) (Either (c :~: lamX) (Either (c :~: ext2) (Either (c :~: lamY) (c :~: ext3))))) -> FourNeq fP xP yP outP (EPort c s)) ->
    lookupWire (netWires net) (EPort lamF SPrin) :~: Just (EPort ext1 SPrin) ->
    lookupWire (netWires net) (EPort lamF SAux1) :~: Just (EPort app1 SPrin) ->
    lookupWire (netWires net) (EPort lamF SAux2) :~: Just (EPort lamX SPrin) ->
    lookupWire (netWires net) (EPort lamX SAux1) :~: Just (EPort app2 SAux1) ->
    lookupWire (netWires net) (EPort lamX SAux2) :~: Just (EPort lamY SPrin) ->
    lookupWire (netWires net) (EPort lamY SAux1) :~: Just (EPort app1 SAux1) ->
    lookupWire (netWires net) (EPort lamY SAux2) :~: Just (EPort app2 SAux2) ->
    lookupWire (netWires net) (EPort ext1 SAux1) :~: Just fP ->
    lookupWire (netWires net) (EPort ext1 SAux2) :~: Just (EPort ext2 SPrin) ->
    lookupWire (netWires net) (EPort ext2 SAux1) :~: Just xP ->
    lookupWire (netWires net) (EPort ext2 SAux2) :~: Just (EPort ext3 SPrin) ->
    lookupWire (netWires net) (EPort ext3 SAux1) :~: Just yP ->
    lookupWire (netWires net) (EPort ext3 SAux2) :~: Just outP ->
    FourWireRes
        (stepSeq [MkActivePair lamF ext1, MkActivePair lamX ext2, MkActivePair lamY ext3] net)
        (EPort app1 SPrin)
        fP
        (EPort app2 SAux1)
        xP
        (EPort app1 SAux1)
        yP
        (EPort app2 SAux2)
        outP
inetCContract net lamF lamX lamY app1 app2 ext1 ext2 ext3 fP xP yP outP vn cLF cLX cLY _ _ cE1 cE2 cE3 nLF1 nLX2 nLY3 nLX_LF nLX_E1 nE2_LF nE2_E1 nLY_LF nLY_E1 nLY_LX nLY_E2 nE3_LF nE3_E1 nE3_LX nE3_E2 nA1_LF nA1_E1 nA1_LX nA1_E2 nA1_LY nA1_E3 nA2_LF nA2_E1 nA2_LX nA2_E2 nA2_LY nA2_E3 _ extDisj wLF1 wLFA1 wLFA2 wLXA1 wLXA2 wLYA1 wLYA2 wE1A1 wE1A2 wE2A1 wE2A2 wE3A1 wE3A2 =
    go
        (stepPair (MkActivePair lamF ext1) net)
        (stepPair (MkActivePair lamX ext2) (stepPair (MkActivePair lamF ext1) net))
        Refl
        Refl
  where
    go ::
        foreach (net1 :: INet) (net2 :: INet) ->
        net1 :~: stepPair (MkActivePair lamF ext1) net ->
        net2 :~: stepPair (MkActivePair lamX ext2) net1 ->
        FourWireRes
            (stepSeq [MkActivePair lamF ext1, MkActivePair lamX ext2, MkActivePair lamY ext3] net)
            (EPort app1 SPrin)
            fP
            (EPort app2 SAux1)
            xP
            (EPort app1 SAux1)
            yP
            (EPort app2 SAux2)
            outP
    go net1 net2 Refl Refl =
        let fOut :: foreach (c :: CellId) (s :: Slot) -> Either (c :~: lamF) (Either (c :~: ext1) (Either (c :~: lamX) (Either (c :~: ext2) (Either (c :~: lamY) (c :~: ext3))))) -> fP :~: EPort c s -> Void
            fOut c s tag = case extDisj c s tag of MkFourNeq r _ _ _ -> r
            xOut :: foreach (c :: CellId) (s :: Slot) -> Either (c :~: lamF) (Either (c :~: ext1) (Either (c :~: lamX) (Either (c :~: ext2) (Either (c :~: lamY) (c :~: ext3))))) -> xP :~: EPort c s -> Void
            xOut c s tag = case extDisj c s tag of MkFourNeq _ r _ _ -> r
            yOut :: foreach (c :: CellId) (s :: Slot) -> Either (c :~: lamF) (Either (c :~: ext1) (Either (c :~: lamX) (Either (c :~: ext2) (Either (c :~: lamY) (c :~: ext3))))) -> yP :~: EPort c s -> Void
            yOut c s tag = case extDisj c s tag of MkFourNeq _ _ r _ -> r
            oOut :: foreach (c :: CellId) (s :: Slot) -> Either (c :~: lamF) (Either (c :~: ext1) (Either (c :~: lamX) (Either (c :~: ext2) (Either (c :~: lamY) (c :~: ext3))))) -> outP :~: EPort c s -> Void
            oOut c s tag = case extDisj c s tag of MkFourNeq _ _ _ r -> r
            ap1 = MkIsActivePair (MkIsCellKind CKCon) (MkIsCellKind CKCon) nLF1 cLF cE1 wLF1
            vn1 = stepPairPreservesValid net lamF ext1 vn ap1
            keep1CC ::
                foreach (c1 :: CellId) (s1 :: Slot) (c2 :: CellId) (s2 :: Slot) ->
                (c1 :~: lamF -> Void) ->
                (c1 :~: ext1 -> Void) ->
                (c2 :~: lamF -> Void) ->
                (c2 :~: ext1 -> Void) ->
                lookupWire (netWires net) (EPort c1 s1) :~: Just (EPort c2 s2) ->
                lookupWire (netWires net1) (EPort c1 s1) :~: Just (EPort c2 s2)
            keep1CC c1 s1 c2 s2 aL aE bL bE =
                conStepKeepWire net lamF ext1 (EPort c1 s1) (EPort c2 s2) vn nLF1 cLF cE1 wLF1 (neqCellEndpoint aL) (neqCellEndpoint aE) (neqCellEndpoint aL) (neqCellEndpoint aE) (neqCellEndpoint aL) (neqCellEndpoint aE) (neqCellEndpoint bL) (neqCellEndpoint bE) (neqCellEndpoint bL) (neqCellEndpoint bE) (neqCellEndpoint bL) (neqCellEndpoint bE)
            wA1_1 = conAnnihilateStepWires net lamF ext1 (EPort app1 SPrin) fP vn nLF1 cLF cE1 wLF1 wLFA1 wE1A1 (neqCellEndpoint nA1_LF) (neqCellEndpoint nA1_E1) (neqCellEndpoint nA1_LF) (neqCellEndpoint nA1_E1) (neqCellEndpoint nA1_LF) (neqCellEndpoint nA1_E1) (fOut lamF SPrin (Left Refl)) (fOut ext1 SPrin (Right (Left Refl))) (fOut lamF SAux1 (Left Refl)) (fOut ext1 SAux1 (Right (Left Refl))) (fOut lamF SAux2 (Left Refl)) (fOut ext1 SAux2 (Right (Left Refl)))
            wLX2_1 = conAnnihilateStepWires2 net lamF ext1 (EPort lamX SPrin) (EPort ext2 SPrin) vn nLF1 cLF cE1 wLF1 wLFA2 wE1A2 (neqCellEndpoint nLX_LF) (neqCellEndpoint nLX_E1) (neqCellEndpoint nLX_LF) (neqCellEndpoint nLX_E1) (neqCellEndpoint nLX_LF) (neqCellEndpoint nLX_E1) (neqCellEndpoint nE2_LF) (neqCellEndpoint nE2_E1) (neqCellEndpoint nE2_LF) (neqCellEndpoint nE2_E1) (neqCellEndpoint nE2_LF) (neqCellEndpoint nE2_E1)
            cLX1 = conStepKeepCell net lamF ext1 lamX CKCon cLF cE1 nLX_LF nLX_E1 cLX
            cE2_1 = conStepKeepCell net lamF ext1 ext2 CKCon cLF cE1 nE2_LF nE2_E1 cE2
            cLY1 = conStepKeepCell net lamF ext1 lamY CKCon cLF cE1 nLY_LF nLY_E1 cLY
            cE3_1 = conStepKeepCell net lamF ext1 ext3 CKCon cLF cE1 nE3_LF nE3_E1 cE3
            wLXA1_1 = keep1CC lamX SAux1 app2 SAux1 nLX_LF nLX_E1 nA2_LF nA2_E1 wLXA1
            wLXA2_1 = keep1CC lamX SAux2 lamY SPrin nLX_LF nLX_E1 nLY_LF nLY_E1 wLXA2
            wLYA1_1 = keep1CC lamY SAux1 app1 SAux1 nLY_LF nLY_E1 nA1_LF nA1_E1 wLYA1
            wLYA2_1 = keep1CC lamY SAux2 app2 SAux2 nLY_LF nLY_E1 nA2_LF nA2_E1 wLYA2
            wE2A1_1 = conStepKeepWire net lamF ext1 (EPort ext2 SAux1) xP vn nLF1 cLF cE1 wLF1 (neqCellEndpoint nE2_LF) (neqCellEndpoint nE2_E1) (neqCellEndpoint nE2_LF) (neqCellEndpoint nE2_E1) (neqCellEndpoint nE2_LF) (neqCellEndpoint nE2_E1) (xOut lamF SPrin (Left Refl)) (xOut ext1 SPrin (Right (Left Refl))) (xOut lamF SAux1 (Left Refl)) (xOut ext1 SAux1 (Right (Left Refl))) (xOut lamF SAux2 (Left Refl)) (xOut ext1 SAux2 (Right (Left Refl))) wE2A1
            wE2A2_1 = keep1CC ext2 SAux2 ext3 SPrin nE2_LF nE2_E1 nE3_LF nE3_E1 wE2A2
            wE3A1_1 = conStepKeepWire net lamF ext1 (EPort ext3 SAux1) yP vn nLF1 cLF cE1 wLF1 (neqCellEndpoint nE3_LF) (neqCellEndpoint nE3_E1) (neqCellEndpoint nE3_LF) (neqCellEndpoint nE3_E1) (neqCellEndpoint nE3_LF) (neqCellEndpoint nE3_E1) (yOut lamF SPrin (Left Refl)) (yOut ext1 SPrin (Right (Left Refl))) (yOut lamF SAux1 (Left Refl)) (yOut ext1 SAux1 (Right (Left Refl))) (yOut lamF SAux2 (Left Refl)) (yOut ext1 SAux2 (Right (Left Refl))) wE3A1
            wE3A2_1 = conStepKeepWire net lamF ext1 (EPort ext3 SAux2) outP vn nLF1 cLF cE1 wLF1 (neqCellEndpoint nE3_LF) (neqCellEndpoint nE3_E1) (neqCellEndpoint nE3_LF) (neqCellEndpoint nE3_E1) (neqCellEndpoint nE3_LF) (neqCellEndpoint nE3_E1) (oOut lamF SPrin (Left Refl)) (oOut ext1 SPrin (Right (Left Refl))) (oOut lamF SAux1 (Left Refl)) (oOut ext1 SAux1 (Right (Left Refl))) (oOut lamF SAux2 (Left Refl)) (oOut ext1 SAux2 (Right (Left Refl))) wE3A2
            -- Step 2: reduce (lamX, ext2)
            ap2 = MkIsActivePair (MkIsCellKind CKCon) (MkIsCellKind CKCon) nLX2 cLX1 cE2_1 wLX2_1
            vn2 = stepPairPreservesValid net1 lamX ext2 vn1 ap2
            keep2CC ::
                foreach (c1 :: CellId) (s1 :: Slot) (c2 :: CellId) (s2 :: Slot) ->
                (c1 :~: lamX -> Void) ->
                (c1 :~: ext2 -> Void) ->
                (c2 :~: lamX -> Void) ->
                (c2 :~: ext2 -> Void) ->
                lookupWire (netWires net1) (EPort c1 s1) :~: Just (EPort c2 s2) ->
                lookupWire (netWires net2) (EPort c1 s1) :~: Just (EPort c2 s2)
            keep2CC c1 s1 c2 s2 aL aE bL bE =
                conStepKeepWire net1 lamX ext2 (EPort c1 s1) (EPort c2 s2) vn1 nLX2 cLX1 cE2_1 wLX2_1 (neqCellEndpoint aL) (neqCellEndpoint aE) (neqCellEndpoint aL) (neqCellEndpoint aE) (neqCellEndpoint aL) (neqCellEndpoint aE) (neqCellEndpoint bL) (neqCellEndpoint bE) (neqCellEndpoint bL) (neqCellEndpoint bE) (neqCellEndpoint bL) (neqCellEndpoint bE)
            wA1_2 = conStepKeepWire net1 lamX ext2 (EPort app1 SPrin) fP vn1 nLX2 cLX1 cE2_1 wLX2_1 (neqCellEndpoint nA1_LX) (neqCellEndpoint nA1_E2) (neqCellEndpoint nA1_LX) (neqCellEndpoint nA1_E2) (neqCellEndpoint nA1_LX) (neqCellEndpoint nA1_E2) (fOut lamX SPrin (Right (Right (Left Refl)))) (fOut ext2 SPrin (Right (Right (Right (Left Refl))))) (fOut lamX SAux1 (Right (Right (Left Refl)))) (fOut ext2 SAux1 (Right (Right (Right (Left Refl))))) (fOut lamX SAux2 (Right (Right (Left Refl)))) (fOut ext2 SAux2 (Right (Right (Right (Left Refl))))) wA1_1
            wA2X_2 = conAnnihilateStepWires net1 lamX ext2 (EPort app2 SAux1) xP vn1 nLX2 cLX1 cE2_1 wLX2_1 wLXA1_1 wE2A1_1 (neqCellEndpoint nA2_LX) (neqCellEndpoint nA2_E2) (neqCellEndpoint nA2_LX) (neqCellEndpoint nA2_E2) (neqCellEndpoint nA2_LX) (neqCellEndpoint nA2_E2) (xOut lamX SPrin (Right (Right (Left Refl)))) (xOut ext2 SPrin (Right (Right (Right (Left Refl))))) (xOut lamX SAux1 (Right (Right (Left Refl)))) (xOut ext2 SAux1 (Right (Right (Right (Left Refl))))) (xOut lamX SAux2 (Right (Right (Left Refl)))) (xOut ext2 SAux2 (Right (Right (Right (Left Refl)))))
            wLY3_2 = conAnnihilateStepWires2 net1 lamX ext2 (EPort lamY SPrin) (EPort ext3 SPrin) vn1 nLX2 cLX1 cE2_1 wLX2_1 wLXA2_1 wE2A2_1 (neqCellEndpoint nLY_LX) (neqCellEndpoint nLY_E2) (neqCellEndpoint nLY_LX) (neqCellEndpoint nLY_E2) (neqCellEndpoint nLY_LX) (neqCellEndpoint nLY_E2) (neqCellEndpoint nE3_LX) (neqCellEndpoint nE3_E2) (neqCellEndpoint nE3_LX) (neqCellEndpoint nE3_E2) (neqCellEndpoint nE3_LX) (neqCellEndpoint nE3_E2)
            cLY2 = conStepKeepCell net1 lamX ext2 lamY CKCon cLX1 cE2_1 nLY_LX nLY_E2 cLY1
            cE3_2 = conStepKeepCell net1 lamX ext2 ext3 CKCon cLX1 cE2_1 nE3_LX nE3_E2 cE3_1
            wLYA1_2 = keep2CC lamY SAux1 app1 SAux1 nLY_LX nLY_E2 nA1_LX nA1_E2 wLYA1_1
            wLYA2_2 = keep2CC lamY SAux2 app2 SAux2 nLY_LX nLY_E2 nA2_LX nA2_E2 wLYA2_1
            wE3A1_2 = conStepKeepWire net1 lamX ext2 (EPort ext3 SAux1) yP vn1 nLX2 cLX1 cE2_1 wLX2_1 (neqCellEndpoint nE3_LX) (neqCellEndpoint nE3_E2) (neqCellEndpoint nE3_LX) (neqCellEndpoint nE3_E2) (neqCellEndpoint nE3_LX) (neqCellEndpoint nE3_E2) (yOut lamX SPrin (Right (Right (Left Refl)))) (yOut ext2 SPrin (Right (Right (Right (Left Refl))))) (yOut lamX SAux1 (Right (Right (Left Refl)))) (yOut ext2 SAux1 (Right (Right (Right (Left Refl))))) (yOut lamX SAux2 (Right (Right (Left Refl)))) (yOut ext2 SAux2 (Right (Right (Right (Left Refl))))) wE3A1_1
            wE3A2_2 = conStepKeepWire net1 lamX ext2 (EPort ext3 SAux2) outP vn1 nLX2 cLX1 cE2_1 wLX2_1 (neqCellEndpoint nE3_LX) (neqCellEndpoint nE3_E2) (neqCellEndpoint nE3_LX) (neqCellEndpoint nE3_E2) (neqCellEndpoint nE3_LX) (neqCellEndpoint nE3_E2) (oOut lamX SPrin (Right (Right (Left Refl)))) (oOut ext2 SPrin (Right (Right (Right (Left Refl))))) (oOut lamX SAux1 (Right (Right (Left Refl)))) (oOut ext2 SAux1 (Right (Right (Right (Left Refl))))) (oOut lamX SAux2 (Right (Right (Left Refl)))) (oOut ext2 SAux2 (Right (Right (Right (Left Refl))))) wE3A2_1
            -- Step 3: reduce (lamY, ext3)
            wA1_3 = conStepKeepWire net2 lamY ext3 (EPort app1 SPrin) fP vn2 nLY3 cLY2 cE3_2 wLY3_2 (neqCellEndpoint nA1_LY) (neqCellEndpoint nA1_E3) (neqCellEndpoint nA1_LY) (neqCellEndpoint nA1_E3) (neqCellEndpoint nA1_LY) (neqCellEndpoint nA1_E3) (fOut lamY SPrin (Right (Right (Right (Right (Left Refl)))))) (fOut ext3 SPrin (Right (Right (Right (Right (Right Refl)))))) (fOut lamY SAux1 (Right (Right (Right (Right (Left Refl)))))) (fOut ext3 SAux1 (Right (Right (Right (Right (Right Refl)))))) (fOut lamY SAux2 (Right (Right (Right (Right (Left Refl)))))) (fOut ext3 SAux2 (Right (Right (Right (Right (Right Refl)))))) wA1_2
            wA2X_3 = conStepKeepWire net2 lamY ext3 (EPort app2 SAux1) xP vn2 nLY3 cLY2 cE3_2 wLY3_2 (neqCellEndpoint nA2_LY) (neqCellEndpoint nA2_E3) (neqCellEndpoint nA2_LY) (neqCellEndpoint nA2_E3) (neqCellEndpoint nA2_LY) (neqCellEndpoint nA2_E3) (xOut lamY SPrin (Right (Right (Right (Right (Left Refl)))))) (xOut ext3 SPrin (Right (Right (Right (Right (Right Refl)))))) (xOut lamY SAux1 (Right (Right (Right (Right (Left Refl)))))) (xOut ext3 SAux1 (Right (Right (Right (Right (Right Refl)))))) (xOut lamY SAux2 (Right (Right (Right (Right (Left Refl)))))) (xOut ext3 SAux2 (Right (Right (Right (Right (Right Refl)))))) wA2X_2
            wA1Y_3 = conAnnihilateStepWires net2 lamY ext3 (EPort app1 SAux1) yP vn2 nLY3 cLY2 cE3_2 wLY3_2 wLYA1_2 wE3A1_2 (neqCellEndpoint nA1_LY) (neqCellEndpoint nA1_E3) (neqCellEndpoint nA1_LY) (neqCellEndpoint nA1_E3) (neqCellEndpoint nA1_LY) (neqCellEndpoint nA1_E3) (yOut lamY SPrin (Right (Right (Right (Right (Left Refl)))))) (yOut ext3 SPrin (Right (Right (Right (Right (Right Refl)))))) (yOut lamY SAux1 (Right (Right (Right (Right (Left Refl)))))) (yOut ext3 SAux1 (Right (Right (Right (Right (Right Refl)))))) (yOut lamY SAux2 (Right (Right (Right (Right (Left Refl)))))) (yOut ext3 SAux2 (Right (Right (Right (Right (Right Refl))))))
            wA2Out_3 = conAnnihilateStepWires2 net2 lamY ext3 (EPort app2 SAux2) outP vn2 nLY3 cLY2 cE3_2 wLY3_2 wLYA2_2 wE3A2_2 (neqCellEndpoint nA2_LY) (neqCellEndpoint nA2_E3) (neqCellEndpoint nA2_LY) (neqCellEndpoint nA2_E3) (neqCellEndpoint nA2_LY) (neqCellEndpoint nA2_E3) (oOut lamY SPrin (Right (Right (Right (Right (Left Refl)))))) (oOut ext3 SPrin (Right (Right (Right (Right (Right Refl)))))) (oOut lamY SAux1 (Right (Right (Right (Right (Left Refl)))))) (oOut ext3 SAux1 (Right (Right (Right (Right (Right Refl)))))) (oOut lamY SAux2 (Right (Right (Right (Right (Left Refl)))))) (oOut ext3 SAux2 (Right (Right (Right (Right (Right Refl))))))
         in MkFourWireRes wA1_3 wA2X_3 wA1Y_3 wA2Out_3

{- | Concrete compiled @I@-redex soundness: compiling @HApp HI x@ and stepping
its root @CON-CON@ active pair removes the @I@ and @app@ cells and wires the
root interface port @EFree Zero@ directly to @x@'s compiled root endpoint.
-}
bciRedexISound ::
    foreach (x :: HTerm) (net :: INet) (xRoot :: Endpoint) ->
    compileBCIToINet (HApp HI x) :~: Just net ->
    lookupWire (netWires net) (EPort (SplitL (SplitL (RootCell Zero))) SAux1) :~: Just xRoot ->
    (xRoot :~: EPort (SplitR (SplitL (RootCell Zero))) SPrin -> Void) ->
    (xRoot :~: EPort (SplitL (SplitL (RootCell Zero))) SPrin -> Void) ->
    (xRoot :~: EPort (SplitR (SplitL (RootCell Zero))) SAux1 -> Void) ->
    (xRoot :~: EPort (SplitL (SplitL (RootCell Zero))) SAux1 -> Void) ->
    (xRoot :~: EPort (SplitR (SplitL (RootCell Zero))) SAux2 -> Void) ->
    (xRoot :~: EPort (SplitL (SplitL (RootCell Zero))) SAux2 -> Void) ->
    lookupWire
        (netWires (stepPair (MkActivePair (SplitR (SplitL (RootCell Zero))) (SplitL (SplitL (RootCell Zero)))) net))
        (EFree Zero)
        :~: Just xRoot
bciRedexISound x net xRoot eqNet eqArg n1 n2 n3 n4 n5 n6 =
    let vn = compileBCIValidNet (HApp HI x) net eqNet
     in go
            (RootCell Zero)
            (SplitL (SplitL (RootCell Zero)))
            (SplitR (SplitL (RootCell Zero)))
            (SplitR (RootCell Zero))
            Refl
            Refl
            Refl
            Refl
            (compileBCIToNetAt (SplitR (RootCell Zero)) (EPort (SplitL (SplitL (RootCell Zero))) SAux1) x)
            Refl
            eqNet
            vn
  where
    go ::
        foreach (p :: CellId) (appId :: CellId) (lamI :: CellId) (pA :: CellId) ->
        p :~: RootCell Zero ->
        appId :~: SplitL (SplitL p) ->
        lamI :~: SplitR (SplitL p) ->
        pA :~: SplitR p ->
        foreach (ma :: Maybe CompileNetOut) ->
        compileBCIToNetAt pA (EPort appId SAux1) x :~: ma ->
        materializeNet (compileBCIJoinApp appId (EFree Zero) (compileBCIToNetAt lamI (EPort appId SPrin) HI) ma) :~: Just net ->
        ValidNet net ->
        lookupWire (netWires (stepPair (MkActivePair lamI appId) net)) (EFree Zero) :~: Just xRoot
    go _ _ _ _ _ _ _ _ Nothing _ e _ = case e of {}
    go p appId lamI pA Refl Refl Refl Refl (Just rA@(MkCompileNetOut csA opsA)) eqA Refl vn =
        go2
            (setCell lamI (Just CKCon) (setCell appId (Just CKCon) []))
            (applyWireOp (WOConnectFresh (EFree Zero) (EPort appId SAux2)) [])
            (applyWireOp (WOConnectFresh (EPort appId SPrin) (EPort lamI SPrin)) (applyWireOp (WOConnectFresh (EFree Zero) (EPort appId SAux2)) []))
            (applyWireOp (WOConnectFresh (EPort lamI SAux1) (EPort lamI SAux2)) (applyWireOp (WOConnectFresh (EPort appId SPrin) (EPort lamI SPrin)) (applyWireOp (WOConnectFresh (EFree Zero) (EPort appId SAux2)) [])))
            Refl
            Refl
            Refl
            Refl
      where
        go2 ::
            foreach (csBase :: CellStore) (ws0 :: WireStore) (ws1 :: WireStore) (wsBase :: WireStore) ->
            csBase :~: setCell lamI (Just CKCon) (setCell appId (Just CKCon) []) ->
            ws0 :~: applyWireOp (WOConnectFresh (EFree Zero) (EPort appId SAux2)) [] ->
            ws1 :~: applyWireOp (WOConnectFresh (EPort appId SPrin) (EPort lamI SPrin)) ws0 ->
            wsBase :~: applyWireOp (WOConnectFresh (EPort lamI SAux1) (EPort lamI SAux2)) ws1 ->
            lookupWire (netWires (stepPair (MkActivePair lamI appId) net)) (EFree Zero) :~: Just xRoot
        go2 csBase ws0 ws1 wsBase Refl Refl Refl Refl =
            let emptyVN :: ValidNet (MkINet [] [])
                emptyVN = MkValidNet (MkValidWiring (\_ _ e -> case e of {}) (\_ e -> case e of {})) (MkPrefixFree (\_ _ _ e _ -> case e of {}) (\_ _ _ _ e _ -> case e of {}))
                scA :: SubtrieClear pA csBase wsBase
                scA =
                    MkSubtrieClear
                        ( \c eqCA ->
                            let nCI :: c :~: lamI -> Void
                                nCI Refl = notAncSplitLSplitR p lamI (isAncestorEqSplitR (SplitL p) (SplitL p) (isAncestorEqRefl (SplitL p))) eqCA
                                nCApp :: c :~: appId -> Void
                                nCApp Refl = notAncSplitLSplitR p appId (isAncestorEqSplitL (SplitL p) (SplitL p) (isAncestorEqRefl (SplitL p))) eqCA
                             in trans (lookupSetCellDiff lamI (Just CKCon) (setCell appId (Just CKCon) []) c nCI) (lookupSetCellDiff appId (Just CKCon) [] c nCApp)
                        )
                        ( \c s eqCA ->
                            let nCI :: c :~: lamI -> Void
                                nCI Refl = notAncSplitLSplitR p lamI (isAncestorEqSplitR (SplitL p) (SplitL p) (isAncestorEqRefl (SplitL p))) eqCA
                                nCApp :: c :~: appId -> Void
                                nCApp Refl = notAncSplitLSplitR p appId (isAncestorEqSplitL (SplitL p) (SplitL p) (isAncestorEqRefl (SplitL p))) eqCA
                             in trans
                                    (lookupConnectFreshOther (EPort lamI SAux1) (EPort lamI SAux2) ws1 (EPort c s) (neqCellEndpoint nCI) (neqCellEndpoint nCI))
                                    ( trans
                                        (lookupConnectFreshOther (EPort appId SPrin) (EPort lamI SPrin) ws0 (EPort c s) (neqCellEndpoint nCApp) (neqCellEndpoint nCI))
                                        (lookupConnectFreshOther (EFree Zero) (EPort appId SAux2) [] (EPort c s) (\case {}) (neqCellEndpoint nCApp))
                                    )
                        )
                        ( \c _ eqC ancCA ->
                            case decBool (eqCellId c lamI) of
                                DBTrue e1 -> case eqCellIdSound c lamI e1 of
                                    Refl -> notAncSplitLSplitR p pA (isAncestorEqTrans (SplitL p) lamI pA (isAncestorEqSplitR (SplitL p) (SplitL p) (isAncestorEqRefl (SplitL p))) (isStrictAncestorToEq lamI pA ancCA)) (isAncestorEqRefl pA)
                                DBFalse e1 ->
                                    let nc1 :: c :~: lamI -> Void
                                        nc1 Refl = case trans (sym e1) (eqCellIdRefl c) of {}
                                     in case decBool (eqCellId c appId) of
                                            DBTrue e2 -> case eqCellIdSound c appId e2 of
                                                Refl -> notAncSplitLSplitR p pA (isAncestorEqTrans (SplitL p) appId pA (isAncestorEqSplitL (SplitL p) (SplitL p) (isAncestorEqRefl (SplitL p))) (isStrictAncestorToEq appId pA ancCA)) (isAncestorEqRefl pA)
                                            DBFalse e2 ->
                                                let nc2 :: c :~: appId -> Void
                                                    nc2 Refl = case trans (sym e2) (eqCellIdRefl c) of {}
                                                 in case trans (sym (trans (lookupSetCellDiff lamI (Just CKCon) (setCell appId (Just CKCon) []) c nc1) (lookupSetCellDiff appId (Just CKCon) [] c nc2))) eqC of {}
                        )
                vnBase :: ValidNet (MkINet csBase wsBase)
                vnBase =
                    case compileBCIToNetAtValid HI lamI (EPort appId SPrin) (MkCompileNetOut [MkCellEntry lamI (Just CKCon)] [WOConnectFresh (EPort appId SPrin) (EPort lamI SPrin), WOConnectFresh (EPort lamI SAux1) (EPort lamI SAux2)]) (setCell appId (Just CKCon) []) ws0 Refl (addFreshWireValid (EFree Zero) (EPort appId SAux2) (setCell appId (Just CKCon) []) [] (addLeafCellValid appId [] [] emptyVN (MkSubtrieClear (\_ _ -> Refl) (\_ _ _ -> Refl) (\_ _ e _ -> case e of {}))) (\case {}) Refl Refl (\_ _ _ _ _ _ e -> case e of {}) (\c _ _ _ eqC ancCD Refl -> case decBool (eqCellId c appId) of DBTrue e1 -> (case eqCellIdSound c appId e1 of Refl -> notStrictAncestorSelf appId ancCD); DBFalse e1 -> case trans (sym (lookupSetCellDiff appId (Just CKCon) [] c (\Refl -> case trans (sym e1) (eqCellIdRefl c) of {}))) eqC of {})) (MkSubtrieClear (\c eqC -> lookupSetCellDiff appId (Just CKCon) [] c (\Refl -> notAncSplitLSplitR (SplitL p) appId (isAncestorEqRefl appId) eqC)) (\c s eqC -> lookupConnectFreshOther (EFree Zero) (EPort appId SAux2) [] (EPort c s) (\case {}) (\Refl -> notAncSplitLSplitR (SplitL p) appId (isAncestorEqRefl appId) eqC)) (\c _ eqC ancCI -> case decBool (eqCellId c appId) of DBTrue e1 -> (case eqCellIdSound c appId e1 of Refl -> notAncSplitLSplitR (SplitL p) lamI (isStrictAncestorToEq appId lamI ancCI) (isAncestorEqRefl lamI)); DBFalse e1 -> case trans (sym (lookupSetCellDiff appId (Just CKCon) [] c (\Refl -> case trans (sym e1) (eqCellIdRefl c) of {}))) eqC of {})) (EOSPort (\h -> notAncSplitLSplitR (SplitL p) appId (isAncestorEqRefl appId) h)) Refl (\c _ _ _ eqC ancCD Refl -> case decBool (eqCellId c appId) of DBTrue e1 -> (case eqCellIdSound c appId e1 of Refl -> notStrictAncestorSelf appId ancCD); DBFalse e1 -> case trans (sym (lookupSetCellDiff appId (Just CKCon) [] c (\Refl -> case trans (sym e1) (eqCellIdRefl c) of {}))) eqC of {}) of
                        MkCompileValidRes vB _ _ -> vB
                eosAppA :: EndpointOutsideSubtrie (EPort appId SAux1) pA
                eosAppA = EOSPort (\h -> notAncSplitLSplitR p appId (isAncestorEqSplitL (SplitL p) (SplitL p) (isAncestorEqRefl (SplitL p))) h)
                noAncAppBase :: foreach (c :: CellId) (k :: CellKind) (d :: CellId) (s :: Slot) -> lookupCell csBase c :~: Just k -> isStrictAncestor c d :~: True -> EPort appId SAux1 :~: EPort d s -> Void
                noAncAppBase c _ _ _ eqC ancCD Refl =
                    case decBool (eqCellId c lamI) of
                        DBTrue e1 -> case eqCellIdSound c lamI e1 of
                            Refl -> notAncSplitLSplitR (SplitL p) appId (isAncestorEqRefl appId) (isStrictAncestorToEq lamI appId ancCD)
                        DBFalse e1 ->
                            let nc1 :: c :~: lamI -> Void
                                nc1 Refl = case trans (sym e1) (eqCellIdRefl c) of {}
                             in case decBool (eqCellId c appId) of
                                    DBTrue e2 -> case eqCellIdSound c appId e2 of
                                        Refl -> notStrictAncestorSelf appId ancCD
                                    DBFalse e2 ->
                                        let nc2 :: c :~: appId -> Void
                                            nc2 Refl = case trans (sym e2) (eqCellIdRefl c) of {}
                                         in case trans (sym (trans (lookupSetCellDiff lamI (Just CKCon) (setCell appId (Just CKCon) []) c nc1) (lookupSetCellDiff appId (Just CKCon) [] c nc2))) eqC of {}
             in case compileBCIToNetAtValid x pA (EPort appId SAux1) rA csBase wsBase eqA vnBase scA eosAppA Refl noAncAppBase of
                    MkCompileValidRes _ cellsAUnch wiresAUnch ->
                        let notInPA_I :: isAncestorEq pA lamI :~: True -> Void
                            notInPA_I h = notAncSplitLSplitR p lamI (isAncestorEqSplitR (SplitL p) (SplitL p) (isAncestorEqRefl (SplitL p))) h
                            notInPA_App :: isAncestorEq pA appId :~: True -> Void
                            notInPA_App h = notAncSplitLSplitR p appId (isAncestorEqSplitL (SplitL p) (SplitL p) (isAncestorEqRefl (SplitL p))) h
                            eqI = cellsAUnch lamI notInPA_I
                            eqApp = cellsAUnch appId notInPA_App
                            eqIA = wiresAUnch (EPort lamI SPrin) (EOSPort notInPA_I) (\case {})
                            eqLoop = wiresAUnch (EPort lamI SAux1) (EOSPort notInPA_I) (\case {})
                            eqRes = wiresAUnch (EPort appId SAux2) (EOSPort notInPA_App) (neqSlotEndpoint (\case {}))
                            vnStep = stepPairPreservesValid (MkINet (applyCellEntries csA csBase) (applyWireOps opsA wsBase)) lamI appId vn (MkIsActivePair (MkIsCellKind CKCon) (MkIsCellKind CKCon) (\case {}) eqI eqApp eqIA)
                         in case inetIContract
                                (MkINet (applyCellEntries csA csBase) (applyWireOps opsA wsBase))
                                lamI
                                appId
                                xRoot
                                (EFree Zero)
                                vn
                                (\case {})
                                eqI
                                eqApp
                                eqIA
                                eqLoop
                                eqArg
                                eqRes
                                n1
                                n2
                                n3
                                n4
                                n5
                                n6
                                (\case {})
                                (\case {})
                                (\case {})
                                (\case {})
                                (\case {})
                                (\case {}) of
                                MkIContractRes _ _ eqWire ->
                                    vwSym (vnWiring vnStep) xRoot (EFree Zero) eqWire

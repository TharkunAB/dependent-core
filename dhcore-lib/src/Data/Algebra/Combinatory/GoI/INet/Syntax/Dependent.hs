{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Plain algebraic syntax and executable rewriting operations for Lafont's
Interaction Combinators (Lafont, 1990 and 1997).

Provides:

  * Prefix-free binary-trie cell addresses ('CellId') that eliminate global
    counters and enable order-independent fresh cell allocation.
  * Lafont's three combinator cells ('CKCon', 'CKDup' with level tag, 'CKEra')
    and explicit undirected port wiring ('WireStore').
  * Atomic wiring primitives ('WODisconnect', 'WOConnectFresh', 'WORedirect',
    'WOSplice') and two-phase lock-free parallel reduction
    ('planRedex', 'stepPair', 'stepSeq', 'stepParallelLockFree').
  * Pure @CON@-only compilation of closed @BCI@ 'HTerm' terms and linear 'GoI'
    circuits ('compileBCIToINet', 'compileGoIToINet').

Kept in a plain-ADT module with flat top-level pattern matching so every
definition exports a compiled 'SourceTable' for
"Data.Algebra.Combinatory.GoI.INet.Dependent".
-}
module Data.Algebra.Combinatory.GoI.INet.Syntax.Dependent (
    -- * Prefix-free cell addresses, ports, and endpoints
    CellId (..),
    cellDepth (..),
    eqCellId (..),
    orBool (..),
    andBool (..),
    notBool (..),
    isAncestorEq (..),
    isStrictAncestor (..),
    Slot (..),
    eqSlot (..),
    Endpoint (..),
    eqEndpoint (..),
    endpointCell (..),

    -- * Lafont combinator cells
    CellKind (..),
    eqCellKind (..),
    isConKind (..),

    -- * First-order cell and wire stores
    CellEntry (..),
    CellStore,
    lookupCellHit (..),
    lookupCell (..),
    setCell (..),
    applyCellEntries (..),
    WireEntry (..),
    WireStore,
    lookupWireHit (..),
    lookupWire (..),
    setWire (..),
    appendCellEntries (..),
    appendWireOps (..),

    -- * Atomic wiring operations and redex plans
    WireOp (..),
    opEnd1 (..),
    opEnd2 (..),
    redirectStep (..),
    spliceBoth (..),
    spliceStep (..),
    applyWireOp (..),
    applyWireOps (..),
    ActivePair (..),
    RedexPlan (..),
    planCells (..),
    planOps (..),
    INet (..),
    netCells (..),
    netWires (..),

    -- * Lafont interaction rules and lock-free parallel reduction
    planCommute (..),
    planAnnihilate (..),
    planEraBin (..),
    planDupDup (..),
    planRedexKinds (..),
    planRedexMaybe (..),
    planRedex (..),
    applyRedexPlan (..),
    applyRedexPlans (..),
    stepPair (..),
    stepSeq (..),
    planBatch (..),
    stepParallelLockFree (..),

    -- * Executable active-pair discovery and parallel normalization
    isActivePairHit (..),
    isActivePairBool (..),
    cellInList (..),
    collectLiveCellsStep (..),
    collectLiveCells (..),
    pairMatchesPartner (..),
    findDisjointBatchAdd (..),
    findDisjointBatchCheck (..),
    findDisjointBatchGo (..),
    findDisjointBatch (..),
    stepAllDisjoint (..),
    normalizeNetStep (..),
    normalizeNet (..),

    -- * Pure CON-only linear BCI and GoI compilation
    CompileNetOut (..),
    compileNetCells (..),
    compileNetWires (..),
    fiveCellEntries (..),
    fiveCellWires (..),
    compileBCIToNetAt (..),
    compileBCIJoinApp (..),
    materializeNet (..),
    compileBCIToINet (..),
    compileGoIToNetAt (..),
    compileGoIJoinApp (..),
    compileGoIToINet (..),
    ReadoutTree (..),
    readoutAtCell (..),
    readoutStep (..),
    readoutAtEndpoint (..),
    readoutNet (..),
) where

import Data.Algebra.Combinatory.GoI.Machine.Dependent (AtomKind (..), GoI (..))
import Data.Logic.Hilbert.Dependent (HTerm (..))
import Data.Nat.Dependent (Nat (..), eqNat (..))
import GHC.List (List)

-- ---------------------------------------------------------------------------
-- Prefix-free cell addresses, ports, and endpoints
-- ---------------------------------------------------------------------------

{- | Deterministic binary-trie cell identifier.

Initial nets place cells at prefix-free leaves. Each interaction step that
spawns fresh cells allocates only 'SplitL' and 'SplitR' children of the two
destroyed parent cells, avoiding any global allocator.
-}
data CellId
    = RootCell Nat
    | SplitL CellId
    | SplitR CellId
    deriving (Eq, Show)

-- | Split depth of a 'CellId' above its 'RootCell'.
cellDepth :: CellId -> Nat
cellDepth (RootCell _) = Zero
cellDepth (SplitL c) = Succ (cellDepth c)
cellDepth (SplitR c) = Succ (cellDepth c)

-- | Boolean structural equality on 'CellId'.
eqCellId :: CellId -> CellId -> Bool
eqCellId (RootCell m) (RootCell n) = eqNat m n
eqCellId (SplitL a) (SplitL b) = eqCellId a b
eqCellId (SplitR a) (SplitR b) = eqCellId a b
eqCellId (RootCell _) (SplitL _) = False
eqCellId (RootCell _) (SplitR _) = False
eqCellId (SplitL _) (RootCell _) = False
eqCellId (SplitL _) (SplitR _) = False
eqCellId (SplitR _) (RootCell _) = False
eqCellId (SplitR _) (SplitL _) = False

-- | Return 'True' when @a@ equals @b@ or @a@ is an ancestor of @b@.
isAncestorEq :: CellId -> CellId -> Bool
isAncestorEq a (RootCell n) = eqCellId a (RootCell n)
isAncestorEq a (SplitL b) = orBool (eqCellId a (SplitL b)) (isAncestorEq a b)
isAncestorEq a (SplitR b) = orBool (eqCellId a (SplitR b)) (isAncestorEq a b)

-- | Boolean disjunction helper with a flat 'SourceTable'.
orBool :: Bool -> Bool -> Bool
orBool True _ = True
orBool False b = b

-- | Return 'True' when @a@ is a strict ancestor of @b@.
isStrictAncestor :: CellId -> CellId -> Bool
isStrictAncestor _ (RootCell _) = False
isStrictAncestor a (SplitL b) = isAncestorEq a b
isStrictAncestor a (SplitR b) = isAncestorEq a b

-- | Port slot on a combinator cell: one principal port and two auxiliary ports.
data Slot
    = SPrin
    | SAux1
    | SAux2
    deriving (Eq, Show)

-- | Boolean equality on 'Slot'.
eqSlot :: Slot -> Slot -> Bool
eqSlot SPrin SPrin = True
eqSlot SAux1 SAux1 = True
eqSlot SAux2 SAux2 = True
eqSlot SPrin SAux1 = False
eqSlot SPrin SAux2 = False
eqSlot SAux1 SPrin = False
eqSlot SAux1 SAux2 = False
eqSlot SAux2 SPrin = False
eqSlot SAux2 SAux1 = False

-- | Wire endpoint: either a free boundary port or a port on a cell.
data Endpoint
    = EFree Nat
    | EPort CellId Slot
    deriving (Eq, Show)

-- | Boolean structural equality on 'Endpoint'.
eqEndpoint :: Endpoint -> Endpoint -> Bool
eqEndpoint (EFree m) (EFree n) = eqNat m n
eqEndpoint (EPort c1 s1) (EPort c2 s2) = andBool (eqCellId c1 c2) (eqSlot s1 s2)
eqEndpoint (EFree _) (EPort _ _) = False
eqEndpoint (EPort _ _) (EFree _) = False

-- | Boolean conjunction helper with a flat 'SourceTable'.
andBool :: Bool -> Bool -> Bool
andBool True b = b
andBool False _ = False

-- | Extract the owning cell of an endpoint, or 'Nothing' for a free port.
endpointCell :: Endpoint -> Maybe CellId
endpointCell (EFree _) = Nothing
endpointCell (EPort c _) = Just c

-- ---------------------------------------------------------------------------
-- Lafont combinator cells
-- ---------------------------------------------------------------------------

{- | Lafont's three Interaction Combinator agents (Lafont, 1997):

  * 'CKCon': constructor (@gamma@), arity 2.
  * 'CKDup' @l@: duplicator (@delta_l@) tagged with level @l@, arity 2.
    Two duplicators with equal levels annihilate; distinct levels commute.
  * 'CKEra': eraser (@epsilon@), arity 0.
-}
data CellKind
    = CKCon
    | CKDup Nat
    | CKEra
    deriving (Eq, Show)

-- | Boolean equality on 'CellKind'.
eqCellKind :: CellKind -> CellKind -> Bool
eqCellKind CKCon CKCon = True
eqCellKind (CKDup m) (CKDup n) = eqNat m n
eqCellKind CKEra CKEra = True
eqCellKind CKCon (CKDup _) = False
eqCellKind CKCon CKEra = False
eqCellKind (CKDup _) CKCon = False
eqCellKind (CKDup _) CKEra = False
eqCellKind CKEra CKCon = False
eqCellKind CKEra (CKDup _) = False

-- | Return 'True' when a cell kind is 'CKCon'.
isConKind :: CellKind -> Bool
isConKind CKCon = True
isConKind (CKDup _) = False
isConKind CKEra = False

-- ---------------------------------------------------------------------------
-- First-order cell and wire stores
-- ---------------------------------------------------------------------------

-- | Single update entry in a 'CellStore'.
data CellEntry = MkCellEntry CellId (Maybe CellKind)
    deriving (Eq, Show)

-- | Association-log store mapping cell identifiers to optional cell kinds.
type CellStore = List CellEntry

-- | Branch helper for 'lookupCell'.
lookupCellHit :: Bool -> Maybe CellKind -> CellStore -> CellId -> Maybe CellKind
lookupCellHit True v _ _ = v
lookupCellHit False _ rest c = lookupCell rest c

-- | Look up the current kind of a cell in a 'CellStore'.
lookupCell :: CellStore -> CellId -> Maybe CellKind
lookupCell [] _ = Nothing
lookupCell (MkCellEntry k v : rest) c = lookupCellHit (eqCellId c k) v rest c

-- | Record a cell update at the head of a 'CellStore'.
setCell :: CellId -> Maybe CellKind -> CellStore -> CellStore
setCell c v cs = MkCellEntry c v : cs

-- | Apply a list of cell updates left-to-right onto a 'CellStore'.
applyCellEntries :: List CellEntry -> CellStore -> CellStore
applyCellEntries [] cs = cs
applyCellEntries (MkCellEntry c v : rest) cs = applyCellEntries rest (setCell c v cs)

-- | Single update entry in a 'WireStore'.
data WireEntry = MkWireEntry Endpoint (Maybe Endpoint)
    deriving (Eq, Show)

-- | Association-log store mapping endpoints to their connected partner endpoint.
type WireStore = List WireEntry

-- | Branch helper for 'lookupWire'.
lookupWireHit :: Bool -> Maybe Endpoint -> WireStore -> Endpoint -> Maybe Endpoint
lookupWireHit True v _ _ = v
lookupWireHit False _ rest e = lookupWire rest e

-- | Look up the connected partner of an endpoint in a 'WireStore'.
lookupWire :: WireStore -> Endpoint -> Maybe Endpoint
lookupWire [] _ = Nothing
lookupWire (MkWireEntry k v : rest) e = lookupWireHit (eqEndpoint e k) v rest e

-- | Record a wire update at the head of a 'WireStore'.
setWire :: Endpoint -> Maybe Endpoint -> WireStore -> WireStore
setWire e v ws = MkWireEntry e v : ws

-- | Append two cell-entry lists.
appendCellEntries :: List CellEntry -> List CellEntry -> List CellEntry
appendCellEntries [] ys = ys
appendCellEntries (x : xs) ys = x : appendCellEntries xs ys

-- | Append two wire-operation lists.
appendWireOps :: List WireOp -> List WireOp -> List WireOp
appendWireOps [] ys = ys
appendWireOps (x : xs) ys = x : appendWireOps xs ys

-- ---------------------------------------------------------------------------
-- Atomic wiring operations and redex plans
-- ---------------------------------------------------------------------------

{- | Elementary symmetric-wiring update:

  * 'WODisconnect' @a b@: delete the direct wire between @a@ and @b@.
  * 'WOConnectFresh' @a b@: connect two currently unwired distinct endpoints.
  * 'WORedirect' @old new@: move any partner of @old@ onto a fresh endpoint @new@.
  * 'WOSplice' @a b@: delete @a@ and @b@ and join their external partners.
-}
data WireOp
    = WODisconnect Endpoint Endpoint
    | WOConnectFresh Endpoint Endpoint
    | WORedirect Endpoint Endpoint
    | WOSplice Endpoint Endpoint
    deriving (Eq, Show)

-- | Extract the first endpoint argument of a 'WireOp'.
opEnd1 :: WireOp -> Endpoint
opEnd1 (WODisconnect a _) = a
opEnd1 (WOConnectFresh a _) = a
opEnd1 (WORedirect a _) = a
opEnd1 (WOSplice a _) = a

-- | Extract the second endpoint argument of a 'WireOp'.
opEnd2 :: WireOp -> Endpoint
opEnd2 (WODisconnect _ b) = b
opEnd2 (WOConnectFresh _ b) = b
opEnd2 (WORedirect _ b) = b
opEnd2 (WOSplice _ b) = b

-- | Helper for 'WORedirect' after reading @lookupWire ws old@.
redirectStep :: Endpoint -> Endpoint -> Maybe Endpoint -> WireStore -> WireStore
redirectStep _ _ Nothing ws = ws
redirectStep old new (Just partner) ws =
    setWire new (Just partner) (setWire partner (Just new) (setWire old Nothing ws))

-- | Helper for 'WOSplice' when both endpoints have partners.
spliceBoth :: Bool -> Endpoint -> Endpoint -> Endpoint -> Endpoint -> WireStore -> WireStore
spliceBoth True a b _ _ ws =
    setWire a Nothing (setWire b Nothing ws)
spliceBoth False a b x y ws =
    setWire x (Just y) (setWire y (Just x) (setWire a Nothing (setWire b Nothing ws)))

-- | Helper for 'WOSplice' after reading partners of @a@ and @b@.
spliceStep :: Endpoint -> Endpoint -> Maybe Endpoint -> Maybe Endpoint -> WireStore -> WireStore
spliceStep _ _ Nothing Nothing ws = ws
spliceStep a _ (Just x) Nothing ws =
    setWire x Nothing (setWire a Nothing ws)
spliceStep _ b Nothing (Just y) ws =
    setWire y Nothing (setWire b Nothing ws)
spliceStep a b (Just x) (Just y) ws =
    spliceBoth (eqEndpoint x b) a b x y ws

-- | Execute one atomic 'WireOp' on a 'WireStore'.
applyWireOp :: WireOp -> WireStore -> WireStore
applyWireOp (WODisconnect a b) ws =
    setWire a Nothing (setWire b Nothing ws)
applyWireOp (WOConnectFresh a b) ws =
    setWire a (Just b) (setWire b (Just a) ws)
applyWireOp (WORedirect old new) ws =
    redirectStep old new (lookupWire ws old) ws
applyWireOp (WOSplice a b) ws =
    spliceStep a b (lookupWire ws a) (lookupWire ws b) ws

-- | Execute a sequence of 'WireOp's left-to-right on a 'WireStore'.
applyWireOps :: List WireOp -> WireStore -> WireStore
applyWireOps [] ws = ws
applyWireOps (op : rest) ws = applyWireOps rest (applyWireOp op ws)

-- | Pair of cell identifiers forming a principal-to-principal active pair.
data ActivePair = MkActivePair CellId CellId
    deriving (Eq, Show)

-- | Local rewrite plan for one active pair, decoded purely from cell kinds.
data RedexPlan = MkRedexPlan CellStore (List WireOp)
    deriving (Eq, Show)

-- | Extract cell updates from a 'RedexPlan'.
planCells :: RedexPlan -> CellStore
planCells (MkRedexPlan cs _) = cs

-- | Extract wire operations from a 'RedexPlan'.
planOps :: RedexPlan -> List WireOp
planOps (MkRedexPlan _ ops) = ops

-- | Complete Interaction Combinator net state.
data INet = MkINet CellStore WireStore
    deriving (Eq, Show)

-- | Extract the cell store of an 'INet'.
netCells :: INet -> CellStore
netCells (MkINet cs _) = cs

-- | Extract the wire store of an 'INet'.
netWires :: INet -> WireStore
netWires (MkINet _ ws) = ws

-- ---------------------------------------------------------------------------
-- Lafont interaction rules and lock-free parallel reduction
-- ---------------------------------------------------------------------------

-- | Build the annihilation 'RedexPlan' for two binary cells (@CON-CON@ or same-label @DUP-DUP@).
planAnnihilate :: CellId -> CellId -> RedexPlan
planAnnihilate u v =
    MkRedexPlan
        [ MkCellEntry u Nothing
        , MkCellEntry v Nothing
        ]
        [ WODisconnect (EPort u SPrin) (EPort v SPrin)
        , WOSplice (EPort u SAux1) (EPort v SAux1)
        , WOSplice (EPort u SAux2) (EPort v SAux2)
        ]

-- | Build the commutation 'RedexPlan' for two distinct binary cells (@DUP-CON@ or distinct-label @DUP-DUP@).
planCommute :: CellId -> CellKind -> CellId -> CellKind -> RedexPlan
planCommute u ku v kv =
    MkRedexPlan
        [ MkCellEntry u Nothing
        , MkCellEntry v Nothing
        , MkCellEntry (SplitL u) (Just kv)
        , MkCellEntry (SplitR u) (Just kv)
        , MkCellEntry (SplitL v) (Just ku)
        , MkCellEntry (SplitR v) (Just ku)
        ]
        [ WODisconnect (EPort u SPrin) (EPort v SPrin)
        , WOConnectFresh (EPort (SplitL u) SAux1) (EPort (SplitL v) SAux1)
        , WOConnectFresh (EPort (SplitL u) SAux2) (EPort (SplitR v) SAux1)
        , WOConnectFresh (EPort (SplitR u) SAux1) (EPort (SplitL v) SAux2)
        , WOConnectFresh (EPort (SplitR u) SAux2) (EPort (SplitR v) SAux2)
        , WORedirect (EPort u SAux1) (EPort (SplitL u) SPrin)
        , WORedirect (EPort u SAux2) (EPort (SplitR u) SPrin)
        , WORedirect (EPort v SAux1) (EPort (SplitL v) SPrin)
        , WORedirect (EPort v SAux2) (EPort (SplitR v) SPrin)
        ]

-- | Build the erasure 'RedexPlan' when @uEra@ (@CKEra@) meets binary cell @vBin@.
planEraBin :: CellId -> CellId -> RedexPlan
planEraBin uEra vBin =
    MkRedexPlan
        [ MkCellEntry uEra Nothing
        , MkCellEntry vBin Nothing
        , MkCellEntry (SplitL vBin) (Just CKEra)
        , MkCellEntry (SplitR vBin) (Just CKEra)
        ]
        [ WODisconnect (EPort uEra SPrin) (EPort vBin SPrin)
        , WORedirect (EPort vBin SAux1) (EPort (SplitL vBin) SPrin)
        , WORedirect (EPort vBin SAux2) (EPort (SplitR vBin) SPrin)
        ]

-- | Dispatch @DUP-DUP@ interaction: annihilate on equal levels, commute on distinct levels.
planDupDup :: Bool -> CellId -> Nat -> CellId -> Nat -> RedexPlan
planDupDup True u _ v _ = planAnnihilate u v
planDupDup False u l1 v l2 = planCommute u (CKDup l1) v (CKDup l2)

-- | Compute the Lafont interaction 'RedexPlan' from the two cell kinds.
planRedexKinds :: CellId -> CellKind -> CellId -> CellKind -> RedexPlan
planRedexKinds u CKCon v CKCon = planAnnihilate u v
planRedexKinds u (CKDup l1) v (CKDup l2) = planDupDup (eqNat l1 l2) u l1 v l2
planRedexKinds u (CKDup l) v CKCon = planCommute u (CKDup l) v CKCon
planRedexKinds u CKCon v (CKDup l) = planCommute u CKCon v (CKDup l)
planRedexKinds u CKEra v CKEra =
    MkRedexPlan
        [ MkCellEntry u Nothing
        , MkCellEntry v Nothing
        ]
        [ WODisconnect (EPort u SPrin) (EPort v SPrin)
        ]
planRedexKinds u CKEra v CKCon = planEraBin u v
planRedexKinds u CKEra v (CKDup _) = planEraBin u v
planRedexKinds u CKCon v CKEra = planEraBin v u
planRedexKinds u (CKDup _) v CKEra = planEraBin v u

-- | Helper for 'planRedex' handling optional cell lookup results.
planRedexMaybe :: CellId -> Maybe CellKind -> CellId -> Maybe CellKind -> RedexPlan
planRedexMaybe u (Just ku) v (Just kv) = planRedexKinds u ku v kv
planRedexMaybe _ Nothing _ _ = MkRedexPlan [] []
planRedexMaybe _ (Just _) _ Nothing = MkRedexPlan [] []

{- | Phase 1 (lock-free snapshot decode): compute the local 'RedexPlan' for one
active pair by reading only the two cells' kinds from the frozen net.
-}
planRedex :: INet -> ActivePair -> RedexPlan
planRedex (MkINet cs _) (MkActivePair u v) =
    planRedexMaybe u (lookupCell cs u) v (lookupCell cs v)

-- | Apply one 'RedexPlan' to an 'INet'.
applyRedexPlan :: RedexPlan -> INet -> INet
applyRedexPlan (MkRedexPlan ces ops) (MkINet cs ws) =
    MkINet (applyCellEntries ces cs) (applyWireOps ops ws)

-- | Apply a batch of 'RedexPlan's left-to-right to an 'INet'.
applyRedexPlans :: List RedexPlan -> INet -> INet
applyRedexPlans [] net = net
applyRedexPlans (p : ps) net = applyRedexPlans ps (applyRedexPlan p net)

-- | Reduce a single active pair in an 'INet'.
stepPair :: ActivePair -> INet -> INet
stepPair p net = applyRedexPlan (planRedex net p) net

-- | Sequentially reduce a list of active pairs in an 'INet'.
stepSeq :: List ActivePair -> INet -> INet
stepSeq [] net = net
stepSeq (p : ps) net = stepSeq ps (stepPair p net)

-- | Phase 1 batch decode: plan every active pair independently against the frozen net.
planBatch :: INet -> List ActivePair -> List RedexPlan
planBatch _ [] = []
planBatch net (p : ps) = planRedex net p : planBatch net ps

{- | Two-phase lock-free parallel reduction of a disjoint batch of active pairs.

Phase 1 ('planBatch') decodes every active pair purely against the immutable
snapshot @net@ without synchronization. Phase 2 ('applyRedexPlans') commits the
confluent cell and wire updates.
-}
stepParallelLockFree :: List ActivePair -> INet -> INet
stepParallelLockFree ps net = applyRedexPlans (planBatch net ps) net

-- ---------------------------------------------------------------------------
-- Executable active-pair discovery and parallel normalization
-- ---------------------------------------------------------------------------

-- | Helper for 'isActivePairBool'.
isActivePairHit :: CellId -> CellId -> Maybe CellKind -> Maybe CellKind -> Maybe Endpoint -> Bool
isActivePairHit u v (Just _) (Just _) (Just (EPort w SPrin)) =
    andBool (notBool (eqCellId u v)) (eqCellId w v)
isActivePairHit _ _ _ _ _ = False

-- | Boolean negation helper with a flat 'SourceTable'.
notBool :: Bool -> Bool
notBool True = False
notBool False = True

-- | Decide whether @(u, v)@ is currently an active pair in @net@.
isActivePairBool :: INet -> ActivePair -> Bool
isActivePairBool (MkINet cs ws) (MkActivePair u v) =
    isActivePairHit u v (lookupCell cs u) (lookupCell cs v) (lookupWire ws (EPort u SPrin))

-- | Membership test on a list of 'CellId's.
cellInList :: CellId -> List CellId -> Bool
cellInList _ [] = False
cellInList c (x : xs) = orBool (eqCellId c x) (cellInList c xs)

-- | Helper for 'collectLiveCells'.
collectLiveCellsStep :: Bool -> Maybe CellKind -> CellId -> List CellId -> List CellId
collectLiveCellsStep True _ _ acc = acc
collectLiveCellsStep False Nothing _ acc = acc
collectLiveCellsStep False (Just _) c acc = c : acc

-- | Collect distinct live cell identifiers from a 'CellStore'.
collectLiveCells :: CellStore -> CellStore -> List CellId -> List CellId
collectLiveCells _ [] acc = acc
collectLiveCells full (MkCellEntry c _ : rest) acc =
    collectLiveCells full rest (collectLiveCellsStep (cellInList c acc) (lookupCell full c) c acc)

-- | Helper for 'findDisjointBatchGo'.
pairMatchesPartner ::
    INet ->
    CellId ->
    Maybe Endpoint ->
    List CellId ->
    List CellId ->
    List ActivePair ->
    List ActivePair
pairMatchesPartner net u (Just (EPort v SPrin)) seen rest acc =
    findDisjointBatchAdd (andBool (notBool (eqCellId u v)) (andBool (notBool (cellInList v seen)) (isActivePairBool net (MkActivePair u v)))) net u v seen rest acc
pairMatchesPartner net _ _ seen rest acc =
    findDisjointBatchGo net seen rest acc

-- | Add an active pair to the disjoint batch when both cells are unclaimed.
findDisjointBatchAdd ::
    Bool ->
    INet ->
    CellId ->
    CellId ->
    List CellId ->
    List CellId ->
    List ActivePair ->
    List ActivePair
findDisjointBatchAdd True net u v seen rest acc =
    findDisjointBatchGo net (u : v : seen) rest (MkActivePair u v : acc)
findDisjointBatchAdd False net _ _ seen rest acc =
    findDisjointBatchGo net seen rest acc

-- | Scan live cells to extract a maximal pairwise-disjoint batch of active pairs.
findDisjointBatchGo :: INet -> List CellId -> List CellId -> List ActivePair -> List ActivePair
findDisjointBatchGo _ _ [] acc = acc
findDisjointBatchGo net seen (u : rest) acc =
    findDisjointBatchCheck (cellInList u seen) net u seen rest acc

-- | Skip already claimed cells in 'findDisjointBatchGo'.
findDisjointBatchCheck :: Bool -> INet -> CellId -> List CellId -> List CellId -> List ActivePair -> List ActivePair
findDisjointBatchCheck True net _ seen rest acc = findDisjointBatchGo net seen rest acc
findDisjointBatchCheck False net u seen rest acc =
    pairMatchesPartner net u (lookupWire (netWires net) (EPort u SPrin)) seen rest acc

-- | Discover a maximal pairwise-disjoint batch of active pairs in @net@.
findDisjointBatch :: INet -> List ActivePair
findDisjointBatch net =
    findDisjointBatchGo net [] (collectLiveCells (netCells net) (netCells net) []) []

-- | Perform one lock-free parallel round reducing all discovered disjoint active pairs.
stepAllDisjoint :: INet -> INet
stepAllDisjoint net = stepParallelLockFree (findDisjointBatch net) net

-- | Helper for 'normalizeNet' checking whether a batch is empty.
normalizeNetStep :: Nat -> List ActivePair -> INet -> INet
normalizeNetStep _ [] net = net
normalizeNetStep fuel ps net = normalizeNet fuel (stepParallelLockFree ps net)

-- | Fuel-bounded lock-free parallel normalization of an 'INet'.
normalizeNet :: Nat -> INet -> INet
normalizeNet Zero net = net
normalizeNet (Succ fuel) net = normalizeNetStep fuel (findDisjointBatch net) net

-- ---------------------------------------------------------------------------
-- Pure CON-only linear BCI and GoI compilation
-- ---------------------------------------------------------------------------

-- | Output of compiling a closed @BCI@ term into a prefix-free cell/wire fragment.
data CompileNetOut = MkCompileNetOut CellStore (List WireOp)
    deriving (Eq, Show)

-- | Extract compiled cell entries.
compileNetCells :: CompileNetOut -> CellStore
compileNetCells (MkCompileNetOut cs _) = cs

-- | Extract compiled wire connections.
compileNetWires :: CompileNetOut -> List WireOp
compileNetWires (MkCompileNetOut _ ops) = ops

-- | Five prefix-free @CON@ cell entries shared by the @B@ and @C@ gadgets.
fiveCellEntries :: CellId -> CellStore
fiveCellEntries p =
    [ MkCellEntry (SplitL (SplitL p)) (Just CKCon)
    , MkCellEntry (SplitR (SplitL p)) (Just CKCon)
    , MkCellEntry (SplitL (SplitR p)) (Just CKCon)
    , MkCellEntry (SplitL (SplitR (SplitR p))) (Just CKCon)
    , MkCellEntry (SplitR (SplitR (SplitR p))) (Just CKCon)
    ]

-- | Eight internal wires for the 5-cell @B@ (@True@) or @C@ (@False@) gadget.
fiveCellWires :: Bool -> CellId -> Endpoint -> List WireOp
fiveCellWires True p out =
    [ WOConnectFresh out (EPort (SplitL (SplitL p)) SPrin)
    , WOConnectFresh (EPort (SplitL (SplitL p)) SAux2) (EPort (SplitR (SplitL p)) SPrin)
    , WOConnectFresh (EPort (SplitR (SplitL p)) SAux2) (EPort (SplitL (SplitR p)) SPrin)
    , WOConnectFresh (EPort (SplitL (SplitL p)) SAux1) (EPort (SplitL (SplitR (SplitR p))) SPrin)
    , WOConnectFresh (EPort (SplitR (SplitL p)) SAux1) (EPort (SplitR (SplitR (SplitR p))) SPrin)
    , WOConnectFresh (EPort (SplitL (SplitR p)) SAux1) (EPort (SplitR (SplitR (SplitR p))) SAux1)
    , WOConnectFresh (EPort (SplitR (SplitR (SplitR p))) SAux2) (EPort (SplitL (SplitR (SplitR p))) SAux1)
    , WOConnectFresh (EPort (SplitL (SplitR (SplitR p))) SAux2) (EPort (SplitL (SplitR p)) SAux2)
    ]
fiveCellWires False p out =
    [ WOConnectFresh out (EPort (SplitL (SplitL p)) SPrin)
    , WOConnectFresh (EPort (SplitL (SplitL p)) SAux2) (EPort (SplitR (SplitL p)) SPrin)
    , WOConnectFresh (EPort (SplitR (SplitL p)) SAux2) (EPort (SplitL (SplitR p)) SPrin)
    , WOConnectFresh (EPort (SplitL (SplitL p)) SAux1) (EPort (SplitL (SplitR (SplitR p))) SPrin)
    , WOConnectFresh (EPort (SplitL (SplitR p)) SAux1) (EPort (SplitL (SplitR (SplitR p))) SAux1)
    , WOConnectFresh (EPort (SplitL (SplitR (SplitR p))) SAux2) (EPort (SplitR (SplitR (SplitR p))) SPrin)
    , WOConnectFresh (EPort (SplitR (SplitL p)) SAux1) (EPort (SplitR (SplitR (SplitR p))) SAux1)
    , WOConnectFresh (EPort (SplitR (SplitR (SplitR p))) SAux2) (EPort (SplitL (SplitR p)) SAux2)
    ]

{- | Compile a closed @BCI@ 'HTerm' into a pure @CON@-only linear Interaction Net
fragment placed in the prefix-free binary sub-trie rooted at @p@, with its value
port connected to @out@. Returns 'Nothing' on non-@BCI@ terms ('HVar', 'HK',
'HW', 'HS').
-}
compileBCIToNetAt :: CellId -> Endpoint -> HTerm -> Maybe CompileNetOut
compileBCIToNetAt p out HI =
    Just
        ( MkCompileNetOut
            [ MkCellEntry p (Just CKCon)
            ]
            [ WOConnectFresh out (EPort p SPrin)
            , WOConnectFresh (EPort p SAux1) (EPort p SAux2)
            ]
        )
compileBCIToNetAt p out HB =
    Just (MkCompileNetOut (fiveCellEntries p) (fiveCellWires True p out))
compileBCIToNetAt p out HC =
    Just (MkCompileNetOut (fiveCellEntries p) (fiveCellWires False p out))
compileBCIToNetAt p out (HApp f a) =
    compileBCIJoinApp
        (SplitL (SplitL p))
        out
        (compileBCIToNetAt (SplitR (SplitL p)) (EPort (SplitL (SplitL p)) SPrin) f)
        (compileBCIToNetAt (SplitR p) (EPort (SplitL (SplitL p)) SAux1) a)
compileBCIToNetAt _ _ (HVar _) = Nothing
compileBCIToNetAt _ _ HK = Nothing
compileBCIToNetAt _ _ HW = Nothing
compileBCIToNetAt _ _ HS = Nothing

-- | Join compiled function and argument fragments around a new @CON@ application cell.
compileBCIJoinApp :: CellId -> Endpoint -> Maybe CompileNetOut -> Maybe CompileNetOut -> Maybe CompileNetOut
compileBCIJoinApp appId out (Just (MkCompileNetOut csF opsF)) (Just (MkCompileNetOut csA opsA)) =
    Just
        ( MkCompileNetOut
            (MkCellEntry appId (Just CKCon) : appendCellEntries csF csA)
            (WOConnectFresh out (EPort appId SAux2) : appendWireOps opsF opsA)
        )
compileBCIJoinApp _ _ Nothing _ = Nothing
compileBCIJoinApp _ _ (Just _) Nothing = Nothing

-- | Materialize a 'CompileNetOut' into a complete 'INet'.
materializeNet :: Maybe CompileNetOut -> Maybe INet
materializeNet Nothing = Nothing
materializeNet (Just (MkCompileNetOut cs ops)) =
    Just (MkINet (applyCellEntries cs []) (applyWireOps ops []))

{- | Compile a closed @BCI@ 'HTerm' into a pure @CON@-only Lafont Interaction
Net rooted at free interface port @EFree Zero@.
-}
compileBCIToINet :: HTerm -> Maybe INet
compileBCIToINet t = materializeNet (compileBCIToNetAt (RootCell Zero) (EFree Zero) t)

{- | Compile a pure combinator 'GoI' circuit (built from 'AKI', 'AKB', 'AKC',
and 'GApp') into the exact same @CON@-only Lafont Interaction Net fragment.
Returns 'Nothing' on opaque 'AKTable' wire tables.
-}
compileGoIToNetAt :: CellId -> Endpoint -> GoI -> Maybe CompileNetOut
compileGoIToNetAt p out (GAtom AKI) = compileBCIToNetAt p out HI
compileGoIToNetAt p out (GAtom AKB) = compileBCIToNetAt p out HB
compileGoIToNetAt p out (GAtom AKC) = compileBCIToNetAt p out HC
compileGoIToNetAt _ _ (GAtom (AKTable _)) = Nothing
compileGoIToNetAt p out (GApp f a) =
    compileGoIJoinApp
        (SplitL (SplitL p))
        out
        (compileGoIToNetAt (SplitR (SplitL p)) (EPort (SplitL (SplitL p)) SPrin) f)
        (compileGoIToNetAt (SplitR p) (EPort (SplitL (SplitL p)) SAux1) a)

-- | Join helper for 'compileGoIToNetAt'.
compileGoIJoinApp :: CellId -> Endpoint -> Maybe CompileNetOut -> Maybe CompileNetOut -> Maybe CompileNetOut
compileGoIJoinApp appId out mf ma = compileBCIJoinApp appId out mf ma

-- | Compile a pure combinator 'GoI' circuit into a @CON@-only 'INet'.
compileGoIToINet :: GoI -> Maybe INet
compileGoIToINet g = materializeNet (compileGoIToNetAt (RootCell Zero) (EFree Zero) g)

-- ---------------------------------------------------------------------------
-- Normal-form tree readout for testing and observation
-- ---------------------------------------------------------------------------

-- | Observable tree readout starting from an interface port of an 'INet'.
data ReadoutTree
    = RTFree Nat
    | RTCon ReadoutTree ReadoutTree
    | RTDup Nat ReadoutTree ReadoutTree
    | RTEra
    | RTBack Slot
    | RTBlocked
    deriving (Eq, Show)

-- | Helper for 'readoutAtEndpoint' when entering a cell on its principal port.
readoutAtCell :: Nat -> INet -> CellId -> Maybe CellKind -> ReadoutTree
readoutAtCell fuel net c (Just CKCon) =
    RTCon
        (readoutAtEndpoint fuel net (EPort c SAux1))
        (readoutAtEndpoint fuel net (EPort c SAux2))
readoutAtCell fuel net c (Just (CKDup l)) =
    RTDup
        l
        (readoutAtEndpoint fuel net (EPort c SAux1))
        (readoutAtEndpoint fuel net (EPort c SAux2))
readoutAtCell _ _ _ (Just CKEra) = RTEra
readoutAtCell _ _ _ Nothing = RTBlocked

-- | Step one wire outward during readout.
readoutStep :: Nat -> INet -> Maybe Endpoint -> ReadoutTree
readoutStep _ _ Nothing = RTBlocked
readoutStep _ _ (Just (EFree n)) = RTFree n
readoutStep fuel net (Just (EPort c SPrin)) =
    readoutAtCell fuel net c (lookupCell (netCells net) c)
readoutStep _ _ (Just (EPort _ SAux1)) = RTBack SAux1
readoutStep _ _ (Just (EPort _ SAux2)) = RTBack SAux2

-- | Fuel-bounded readout from an endpoint of an 'INet'.
readoutAtEndpoint :: Nat -> INet -> Endpoint -> ReadoutTree
readoutAtEndpoint Zero _ _ = RTBlocked
readoutAtEndpoint (Succ fuel) net ep =
    readoutStep fuel net (lookupWire (netWires net) ep)

-- | Fuel-bounded readout from the root interface port @EFree Zero@.
readoutNet :: Nat -> INet -> ReadoutTree
readoutNet fuel net = readoutAtEndpoint fuel net (EFree Zero)

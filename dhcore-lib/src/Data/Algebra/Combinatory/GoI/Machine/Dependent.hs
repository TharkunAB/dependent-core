{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Plain algebraic syntax and executable token-machine definitions for the
linear (@BCI@) Geometry of Interaction partial-injection model (Abramsky,
Haghverdi, and Scott, MSCS 2002).

Kept in a dedicated plain-ADT module with flat, top-level pattern matching so
every token-machine transition, Execution Formula partial sum, and static
wiring-net compiler exports compiled 'SourceTable' entries before
"Data.Algebra.Combinatory.GoI.Dependent" uses them in dependent types and
soundness proofs.

See Note [Linear GoI partial-injection token machine] in
"Data.Algebra.Combinatory.GoI.Dependent".
-}
module Data.Algebra.Combinatory.GoI.Machine.Dependent (
    -- * Tagged addresses and finite partial-injection wire tables
    Addr (..),
    eqAddr (..),
    Wire (..),
    lookupWire (..),
    hasKey (..),
    hasVal (..),
    isValidWires (..),

    -- * Atomic combinator wirings (I, B, C) and GoI circuits
    AtomKind (..),
    evalI (..),
    evalB (..),
    evalC (..),
    evalAtom (..),
    isValidAtom (..),
    GoI (..),
    goiI (..),
    goiB (..),
    goiC (..),
    goiTable (..),
    isValidGoI (..),
    compileBCI (..),

    -- * Fuel-bounded Execution Formula partial sums
    mul4 (..),
    execPartialSum (..),
    execPartialAppStep (..),
    execPartialLoop (..),
    execPartialLoopStep1 (..),
    execPartialLoopStep2 (..),
    execCutSum (..),
    execCutStep (..),
    execCutLoop (..),
    execCutLoopStep1 (..),
    execCutLoopStep2 (..),

    -- * Fixed read-only wiring net and single-token machine
    PortDir (..),
    ParentLink (..),
    NodeKind (..),
    NetNode (..),
    GoINet (..),
    netRoot (..),
    netNodes (..),
    GoIToken (..),
    StepResult (..),
    stepResultToMaybe (..),
    lenNodes (..),
    appendNodes (..),
    lookupNode (..),
    stepAtomOut (..),
    stepDownNode (..),
    stepUpFunApp (..),
    stepUpArgApp (..),
    stepUpNode (..),
    stepNodes (..),
    stepToken (..),
    runNodesCont (..),
    runNodes (..),
    runToken (..),
    evalNet (..),

    -- * Static compiler from GoI circuits and BCI terms to read-only nets
    CompileAcc (..),
    accNodes (..),
    compileAppJoin (..),
    compileAppStep (..),
    compileGoIAt (..),
    accToNet (..),
    compileGoI (..),
    compileBCINet (..),
) where

import Data.Logic.Hilbert.Dependent (HTerm (..))
import Data.Nat.Dependent (Nat (..), eqNat (..))
import GHC.List (List)

-- ---------------------------------------------------------------------------
-- Tagged addresses and finite wire tables
-- ---------------------------------------------------------------------------

{- | Token address in the reflexive carrier @U@ with disjoint tags @TagL@
(argument wire, @j_1@) and @TagR@ (result wire, @j_2@) over observable
natural-number base addresses.
-}
data Addr
    = Base Nat
    | TagL Addr
    | TagR Addr
    deriving (Eq, Show)

-- | Boolean structural equality on 'Addr'.
eqAddr :: Addr -> Addr -> Bool
eqAddr (Base m) (Base n) = eqNat m n
eqAddr (TagL a) (TagL b) = eqAddr a b
eqAddr (TagR a) (TagR b) = eqAddr a b
eqAddr (Base _) (TagL _) = False
eqAddr (Base _) (TagR _) = False
eqAddr (TagL _) (Base _) = False
eqAddr (TagL _) (TagR _) = False
eqAddr (TagR _) (Base _) = False
eqAddr (TagR _) (TagL _) = False

-- | One directed wire entry mapping an input address to an output address.
data Wire = MkWire Addr Addr
    deriving (Eq, Show)

-- | Helper for conditional branch in 'lookupWire'.
lookupWireHit :: Addr -> Addr -> List Wire -> Bool -> Maybe Addr
lookupWireHit _ v _ True = Just v
lookupWireHit x _ ws False = lookupWire x ws

-- | Look up the output address of an input address in a wire table.
lookupWire :: Addr -> List Wire -> Maybe Addr
lookupWire _ [] = Nothing
lookupWire x (MkWire k v : ws) = lookupWireHit x v ws (eqAddr x k)

-- | Helper for 'hasKey'.
hasKeyHit :: Addr -> List Wire -> Bool -> Bool
hasKeyHit _ _ True = True
hasKeyHit x ws False = hasKey x ws

-- | Test whether an address occurs as a key in a wire table.
hasKey :: Addr -> List Wire -> Bool
hasKey _ [] = False
hasKey x (MkWire k _ : ws) = hasKeyHit x ws (eqAddr x k)

-- | Helper for 'hasVal'.
hasValHit :: Addr -> List Wire -> Bool -> Bool
hasValHit _ _ True = True
hasValHit y ws False = hasVal y ws

-- | Test whether an address occurs as a value in a wire table.
hasVal :: Addr -> List Wire -> Bool
hasVal _ [] = False
hasVal y (MkWire _ v : ws) = hasValHit y ws (eqAddr y v)

-- | Helper for 'isValidWires'.
isValidWiresStep :: Addr -> List Wire -> Bool -> Bool
isValidWiresStep _ _ True = False
isValidWiresStep v ws False = isValidWiresVal ws (hasVal v ws)

-- | Second helper for 'isValidWires'.
isValidWiresVal :: List Wire -> Bool -> Bool
isValidWiresVal _ True = False
isValidWiresVal ws False = isValidWires ws

{- | Decide whether a finite wire table has pairwise distinct keys and pairwise
distinct values, so 'lookupWire' defines a finite partial injection.
-}
isValidWires :: List Wire -> Bool
isValidWires [] = True
isValidWires (MkWire k v : ws) = isValidWiresStep v ws (hasKey k ws)

-- ---------------------------------------------------------------------------
-- Atomic combinator wirings (I, B, C) and GoI circuits
-- ---------------------------------------------------------------------------

-- | Atomic partial-injection wiring block.
data AtomKind
    = -- | Identity combinator @I@: swaps @TagR u@ and @TagL u@.
      AKI
    | -- | Composition combinator @B@: three-pair wire involution.
      AKB
    | -- | Exchange combinator @C@: three-pair wire involution.
      AKC
    | -- | Explicit finite partial-injection wire table.
      AKTable (List Wire)
    deriving (Eq, Show)

{- | Partial-injection wiring of identity @I@ (@I x = x@):
@TagR u <-> TagL u@.
-}
evalI :: Addr -> Maybe Addr
evalI (TagR u) = Just (TagL u)
evalI (TagL u) = Just (TagR u)
evalI (Base _) = Nothing

{- | Partial-injection wiring of composition @B@ (@B f g x = f (g x)@):

  * @TagR (TagR (TagR u)) <-> TagL (TagR u)@ (result to @f@ result)
  * @TagL (TagL v) <-> TagR (TagL (TagR v))@ (@f@ argument to @g@ result)
  * @TagR (TagL (TagL w)) <-> TagR (TagR (TagL w))@ (@g@ argument to @x@)
-}
evalB :: Addr -> Maybe Addr
evalB (TagR (TagR (TagR u))) = Just (TagL (TagR u))
evalB (TagL (TagR u)) = Just (TagR (TagR (TagR u)))
evalB (TagL (TagL v)) = Just (TagR (TagL (TagR v)))
evalB (TagR (TagL (TagR v))) = Just (TagL (TagL v))
evalB (TagR (TagL (TagL w))) = Just (TagR (TagR (TagL w)))
evalB (TagR (TagR (TagL w))) = Just (TagR (TagL (TagL w)))
evalB _ = Nothing

{- | Partial-injection wiring of exchange @C@ (@C f x y = f y x@):

  * @TagR (TagR (TagR u)) <-> TagL (TagR (TagR u))@ (result to @f@ result)
  * @TagR (TagL v) <-> TagL (TagR (TagL v))@ (@x@ argument to @f@ second argument)
  * @TagR (TagR (TagL w)) <-> TagL (TagL w)@ (@y@ argument to @f@ first argument)
-}
evalC :: Addr -> Maybe Addr
evalC (TagR (TagR (TagR u))) = Just (TagL (TagR (TagR u)))
evalC (TagL (TagR (TagR u))) = Just (TagR (TagR (TagR u)))
evalC (TagR (TagL v)) = Just (TagL (TagR (TagL v)))
evalC (TagL (TagR (TagL v))) = Just (TagR (TagL v))
evalC (TagR (TagR (TagL w))) = Just (TagL (TagL w))
evalC (TagL (TagL w)) = Just (TagR (TagR (TagL w)))
evalC _ = Nothing

-- | Evaluate an atomic partial-injection wiring block on an address.
evalAtom :: AtomKind -> Addr -> Maybe Addr
evalAtom AKI x = evalI x
evalAtom AKB x = evalB x
evalAtom AKC x = evalC x
evalAtom (AKTable ws) x = lookupWire x ws

-- | Decide whether an atomic block is a valid partial injection.
isValidAtom :: AtomKind -> Bool
isValidAtom AKI = True
isValidAtom AKB = True
isValidAtom AKC = True
isValidAtom (AKTable ws) = isValidWires ws

{- | Linear Geometry of Interaction circuit built from atomic partial
injections and traced application ('GApp', Girard's Execution Formula).
-}
data GoI
    = GAtom AtomKind
    | GApp GoI GoI
    deriving (Eq, Show)

-- | Identity combinator @I@ in 'GoI'.
goiI :: GoI
goiI = GAtom AKI

-- | Composition combinator @B@ in 'GoI'.
goiB :: GoI
goiB = GAtom AKB

-- | Exchange combinator @C@ in 'GoI'.
goiC :: GoI
goiC = GAtom AKC

-- | Finite partial-injection table as a 'GoI' circuit.
goiTable :: List Wire -> GoI
goiTable ws = GAtom (AKTable ws)

-- | Helper for 'isValidGoI'.
andValidGoI :: Bool -> GoI -> Bool
andValidGoI True g = isValidGoI g
andValidGoI False _ = False

-- | Decide whether every atomic wire table in a 'GoI' circuit is injective.
isValidGoI :: GoI -> Bool
isValidGoI (GAtom ak) = isValidAtom ak
isValidGoI (GApp f g) = andValidGoI (isValidGoI f) g

-- | Helper for 'compileBCI' on 'HApp'.
compileBCIApp2 :: GoI -> Maybe GoI -> Maybe GoI
compileBCIApp2 _ Nothing = Nothing
compileBCIApp2 f' (Just a') = Just (GApp f' a')

-- | Helper for 'compileBCI' on 'HApp'.
compileBCIApp1 :: HTerm -> Maybe GoI -> Maybe GoI
compileBCIApp1 _ Nothing = Nothing
compileBCIApp1 a (Just f') = compileBCIApp2 f' (compileBCI a)

{- | Compile a closed @BCI@ Hilbert combinator term into a linear 'GoI'
circuit. Rejects variables and non-linear combinators (@K@, @W@, @S@).
-}
compileBCI :: HTerm -> Maybe GoI
compileBCI HI = Just (GAtom AKI)
compileBCI HB = Just (GAtom AKB)
compileBCI HC = Just (GAtom AKC)
compileBCI (HApp f a) = compileBCIApp1 a (compileBCI f)
compileBCI (HVar _) = Nothing
compileBCI HK = Nothing
compileBCI HW = Nothing
compileBCI HS = Nothing

-- ---------------------------------------------------------------------------
-- Execution Formula partial sums
-- ---------------------------------------------------------------------------

-- | Multiply a Peano natural by four (four token hops per feedback bounce).
mul4 :: Nat -> Nat
mul4 Zero = Zero
mul4 (Succ n) = Succ (Succ (Succ (Succ (mul4 n))))

-- | Dispatch helper for 'execPartialSum' on a 'GApp' head result.
execPartialAppStep :: Nat -> GoI -> GoI -> Maybe Addr -> Maybe Addr
execPartialAppStep _ _ _ Nothing = Nothing
execPartialAppStep _ _ _ (Just (Base _)) = Nothing
execPartialAppStep _ _ _ (Just (TagR y)) = Just y
execPartialAppStep k f g (Just (TagL u)) = execPartialLoop k f g u

-- | First dispatch helper for 'execPartialLoop' after evaluating @g@.
execPartialLoopStep1 :: Nat -> GoI -> GoI -> Maybe Addr -> Maybe Addr
execPartialLoopStep1 _ _ _ Nothing = Nothing
execPartialLoopStep1 k f g (Just v) = execPartialLoopStep2 k f g (execPartialSum k f (TagL v))

-- | Second dispatch helper for 'execPartialLoop' after returning through @f@.
execPartialLoopStep2 :: Nat -> GoI -> GoI -> Maybe Addr -> Maybe Addr
execPartialLoopStep2 _ _ _ Nothing = Nothing
execPartialLoopStep2 _ _ _ (Just (Base _)) = Nothing
execPartialLoopStep2 _ _ _ (Just (TagR y)) = Just y
execPartialLoopStep2 k f g (Just (TagL u')) = execPartialLoop k f g u'

{- | Fuel-bounded evaluation of Girard's Execution Formula across nested
'GoI' applications. Decreases strictly on the first argument across every
recursive cycle.
-}
execPartialSum :: Nat -> GoI -> Addr -> Maybe Addr
execPartialSum Zero _ _ = Nothing
execPartialSum (Succ _) (GAtom ak) x = evalAtom ak x
execPartialSum (Succ k) (GApp f g) x = execPartialAppStep k f g (execPartialSum k f (TagR x))

-- | Feedback-loop helper for 'execPartialSum'.
execPartialLoop :: Nat -> GoI -> GoI -> Addr -> Maybe Addr
execPartialLoop Zero _ _ _ = Nothing
execPartialLoop (Succ k) f g u = execPartialLoopStep1 k f g (execPartialSum k g u)

-- | Dispatch helper for 'execCutSum'.
execCutStep :: Nat -> AtomKind -> AtomKind -> Maybe Addr -> Maybe Addr
execCutStep _ _ _ Nothing = Nothing
execCutStep _ _ _ (Just (Base _)) = Nothing
execCutStep _ _ _ (Just (TagR y)) = Just y
execCutStep n f g (Just (TagL u)) = execCutLoop n f g u

-- | First dispatch helper for 'execCutLoop'.
execCutLoopStep1 :: Nat -> AtomKind -> AtomKind -> Maybe Addr -> Maybe Addr
execCutLoopStep1 _ _ _ Nothing = Nothing
execCutLoopStep1 k f g (Just v) = execCutLoopStep2 k f g (evalAtom f (TagL v))

-- | Second dispatch helper for 'execCutLoop'.
execCutLoopStep2 :: Nat -> AtomKind -> AtomKind -> Maybe Addr -> Maybe Addr
execCutLoopStep2 _ _ _ Nothing = Nothing
execCutLoopStep2 _ _ _ (Just (Base _)) = Nothing
execCutLoopStep2 _ _ _ (Just (TagR y)) = Just y
execCutLoopStep2 k f g (Just (TagL u')) = execCutLoop k f g u'

{- | Exact @n@-bounce partial sum of Girard's Execution Formula on a single
cut @(f, g)@:

  * @n = Zero@ computes @f_RR(x)@ (zero bounces through @g@);
  * @n = Succ k@ computes @f_RR(x) + sum_{j=0}^{k} (f_RL . g . (f_LL . g)^j . f_LR)(x)@.
-}
execCutSum :: Nat -> AtomKind -> AtomKind -> Addr -> Maybe Addr
execCutSum n f g x = execCutStep n f g (evalAtom f (TagR x))

-- | Bounce loop for 'execCutSum', allowing at most @n@ traversals of @g@.
execCutLoop :: Nat -> AtomKind -> AtomKind -> Addr -> Maybe Addr
execCutLoop Zero _ _ _ = Nothing
execCutLoop (Succ k) f g u = execCutLoopStep1 k f g (evalAtom g u)

-- ---------------------------------------------------------------------------
-- Fixed read-only wiring net and single-token machine
-- ---------------------------------------------------------------------------

-- | Direction of token travel at a static net node.
data PortDir
    = -- | Entering the node from its parent port.
      DirDown
    | -- | Exiting the node toward its parent port.
      DirUp
    deriving (Eq, Show)

-- | Static upward wire from a node to its enclosing parent or root interface.
data ParentLink
    = -- | Root interface: exiting here halts the token machine with an output.
      PLRoot
    | -- | Function child of the @NKApp@ node at the given identifier.
      PLFunChild Nat
    | -- | Argument child of the @NKApp@ node at the given identifier.
      PLArgChild Nat
    deriving (Eq, Show)

-- | Static node body inside a read-only 'GoINet'.
data NodeKind
    = -- | Atomic partial-injection wiring block.
      NKAtom AtomKind
    | -- | Static cut/application node connecting function child and argument child.
      NKApp Nat Nat
    deriving (Eq, Show)

-- | One immutable node in a static 'GoINet'.
data NetNode = MkNetNode ParentLink NodeKind
    deriving (Eq, Show)

-- | Fixed, read-only Geometry of Interaction wiring net: root identifier and static node table.
data GoINet = MkGoINet Nat (List NetNode)
    deriving (Eq, Show)

-- | Extract the root node identifier of a 'GoINet'.
netRoot :: GoINet -> Nat
netRoot (MkGoINet r _) = r

-- | Extract the immutable node table of a 'GoINet'.
netNodes :: GoINet -> List NetNode
netNodes (MkGoINet _ nodes) = nodes

-- | Single moving token state: current node identifier, travel direction, and address.
data GoIToken = MkGoIToken Nat PortDir Addr
    deriving (Eq, Show)

-- | Result of stepping or running the single-token machine.
data StepResult
    = -- | Token moved to the next static port.
      StepMove GoIToken
    | -- | Token exited the root interface port with the observable result address.
      StepExit Addr
    | -- | Token hit an undefined port (domain miss).
      StepStuck
    deriving (Eq, Show)

-- | Extract an observable output address from a 'StepResult'.
stepResultToMaybe :: StepResult -> Maybe Addr
stepResultToMaybe (StepMove _) = Nothing
stepResultToMaybe (StepExit y) = Just y
stepResultToMaybe StepStuck = Nothing

-- | Number of nodes in a static node list.
lenNodes :: List NetNode -> Nat
lenNodes [] = Zero
lenNodes (_ : ns) = Succ (lenNodes ns)

-- | Concatenate two static node lists.
appendNodes :: List NetNode -> List NetNode -> List NetNode
appendNodes [] ys = ys
appendNodes (x : xs) ys = x : appendNodes xs ys

-- | Look up the node at a given 'Nat' identifier in a static node table.
lookupNode :: Nat -> List NetNode -> Maybe NetNode
lookupNode _ [] = Nothing
lookupNode Zero (n : _) = Just n
lookupNode (Succ k) (_ : ns) = lookupNode k ns

-- | Helper turning an atomic wiring lookup into a 'StepResult'.
stepAtomOut :: Nat -> Maybe Addr -> StepResult
stepAtomOut _ Nothing = StepStuck
stepAtomOut nid (Just out) = StepMove (MkGoIToken nid DirUp out)

-- | Helper for downward token entry at a looked-up 'NetNode'.
stepDownNode :: Nat -> Addr -> Maybe NetNode -> StepResult
stepDownNode _ _ Nothing = StepStuck
stepDownNode nid addr (Just (MkNetNode _ (NKAtom ak))) = stepAtomOut nid (evalAtom ak addr)
stepDownNode _ addr (Just (MkNetNode _ (NKApp fId _))) = StepMove (MkGoIToken fId DirDown (TagR addr))

-- | Helper for upward token exit from a function child into its parent @NKApp@.
stepUpFunApp :: Nat -> Addr -> Maybe NetNode -> StepResult
stepUpFunApp appId (TagR y) (Just (MkNetNode _ (NKApp _ _))) = StepMove (MkGoIToken appId DirUp y)
stepUpFunApp _ (TagL u) (Just (MkNetNode _ (NKApp _ gId))) = StepMove (MkGoIToken gId DirDown u)
stepUpFunApp _ (Base _) (Just (MkNetNode _ (NKApp _ _))) = StepStuck
stepUpFunApp _ _ (Just (MkNetNode _ (NKAtom _))) = StepStuck
stepUpFunApp _ _ Nothing = StepStuck

-- | Helper for upward token exit from an argument child into its parent @NKApp@.
stepUpArgApp :: Addr -> Maybe NetNode -> StepResult
stepUpArgApp addr (Just (MkNetNode _ (NKApp fId _))) = StepMove (MkGoIToken fId DirDown (TagL addr))
stepUpArgApp _ (Just (MkNetNode _ (NKAtom _))) = StepStuck
stepUpArgApp _ Nothing = StepStuck

-- | Helper for upward token exit at a looked-up 'NetNode'.
stepUpNode :: List NetNode -> Addr -> Maybe NetNode -> StepResult
stepUpNode _ _ Nothing = StepStuck
stepUpNode _ addr (Just (MkNetNode PLRoot _)) = StepExit addr
stepUpNode nodes addr (Just (MkNetNode (PLFunChild appId) _)) = stepUpFunApp appId addr (lookupNode appId nodes)
stepUpNode nodes addr (Just (MkNetNode (PLArgChild appId) _)) = stepUpArgApp addr (lookupNode appId nodes)

{- | Execute one static wire transition of a single token on a read-only node
table. Performs zero heap mutation and zero copying of net nodes.
-}
stepNodes :: List NetNode -> GoIToken -> StepResult
stepNodes nodes (MkGoIToken nid DirDown addr) = stepDownNode nid addr (lookupNode nid nodes)
stepNodes nodes (MkGoIToken nid DirUp addr) = stepUpNode nodes addr (lookupNode nid nodes)

-- | Execute one single-token transition on a read-only 'GoINet'.
stepToken :: GoINet -> GoIToken -> StepResult
stepToken (MkGoINet _ nodes) tok = stepNodes nodes tok

-- | Continuation helper for 'runNodes'.
runNodesCont :: Nat -> List NetNode -> StepResult -> StepResult
runNodesCont k nodes (StepMove tok') = runNodes k nodes tok'
runNodesCont _ _ (StepExit y) = StepExit y
runNodesCont _ _ StepStuck = StepStuck

{- | Run at most @k@ single-token transitions on a read-only node table,
stopping immediately on 'StepExit' or 'StepStuck'.
-}
runNodes :: Nat -> List NetNode -> GoIToken -> StepResult
runNodes Zero _ tok = StepMove tok
runNodes (Succ k) nodes tok = runNodesCont k nodes (stepNodes nodes tok)

-- | Run at most @k@ single-token transitions on a read-only 'GoINet'.
runToken :: Nat -> GoINet -> GoIToken -> StepResult
runToken k (MkGoINet _ nodes) tok = runNodes k nodes tok

-- | Feed an input address into the root interface of a 'GoINet' for up to @k@ steps.
evalNet :: Nat -> GoINet -> Addr -> Maybe Addr
evalNet k (MkGoINet root nodes) x = stepResultToMaybe (runNodes k nodes (MkGoIToken root DirDown x))

-- ---------------------------------------------------------------------------
-- Static compiler from GoI circuits and BCI terms to read-only nets
-- ---------------------------------------------------------------------------

-- | Compiler accumulator holding the next free node identifier and emitted nodes.
data CompileAcc = MkCompileAcc Nat (List NetNode)
    deriving (Eq, Show)

-- | Extract the emitted node list from a 'CompileAcc'.
accNodes :: CompileAcc -> List NetNode
accNodes (MkCompileAcc _ ns) = ns

-- | Join compiled function and argument subtrees under one static @NKApp@ node.
compileAppJoin :: ParentLink -> Nat -> Nat -> List NetNode -> CompileAcc -> CompileAcc
compileAppJoin pl nid gId fNodes (MkCompileAcc endId gNodes) =
    MkCompileAcc endId (MkNetNode pl (NKApp (Succ nid) gId) : appendNodes fNodes gNodes)

-- | Compile the argument subtree after the function subtree of a 'GApp'.
compileAppStep :: ParentLink -> Nat -> GoI -> CompileAcc -> CompileAcc
compileAppStep pl nid g (MkCompileAcc gId fNodes) =
    compileAppJoin pl nid gId fNodes (compileGoIAt (PLArgChild nid) gId g)

-- | Compile a 'GoI' circuit at node identifier @nid@ with parent link @pl@.
compileGoIAt :: ParentLink -> Nat -> GoI -> CompileAcc
compileGoIAt pl nid (GAtom ak) =
    MkCompileAcc (Succ nid) (MkNetNode pl (NKAtom ak) : [])
compileGoIAt pl nid (GApp f g) =
    compileAppStep pl nid g (compileGoIAt (PLFunChild nid) (Succ nid) f)

-- | Package a compiled root accumulator into a 'GoINet' rooted at @Zero@.
accToNet :: CompileAcc -> GoINet
accToNet (MkCompileAcc _ nodes) = MkGoINet Zero nodes

-- | Compile any 'GoI' circuit to a fixed, read-only 'GoINet' rooted at node @Zero@.
compileGoI :: GoI -> GoINet
compileGoI e = accToNet (compileGoIAt PLRoot Zero e)

-- | Helper for 'compileBCINet'.
compileBCINetMaybe :: Maybe GoI -> Maybe GoINet
compileBCINetMaybe Nothing = Nothing
compileBCINetMaybe (Just g) = Just (compileGoI g)

-- | Compile a closed @BCI@ Hilbert combinator term directly to a fixed 'GoINet'.
compileBCINet :: HTerm -> Maybe GoINet
compileBCINet t = compileBCINetMaybe (compileBCI t)

{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Plain algebraic syntax and executable single-token machine definitions for
the exponential (@!@) Geometry of Interaction partial-injection model
(Girard 1989; Mackie 1995; Abramsky, Haghverdi, and Scott, MSCS 2002).

Kept in a dedicated plain-ADT module with flat, top-level pattern matching so
every exponential combinator wiring, token-machine transition, and static
wiring-net compiler exports compiled 'SourceTable' entries before
"Data.Algebra.Combinatory.GoI.Exp.Dependent" uses them in dependent types and
'IsExpLinearCA' / 'IsCombinatoryAlgebra' soundness proofs.

See Note [Exponential GoI token machine and Girard Kleisli SKI] in
"Data.Algebra.Combinatory.GoI.Exp.Dependent".
-}
module Data.Algebra.Combinatory.GoI.Exp.Machine.Dependent (
    -- * Copy tags, exponential addresses, and finite wire tables
    CopyTag (..),
    eqCopyTag (..),
    EAddr (..),
    eqEAddr (..),
    EWire (..),
    lookupEWire (..),
    hasEKey (..),
    hasEVal (..),
    isValidEWires (..),

    -- * Atomic linear and exponential combinator wirings
    ExpAtom (..),
    evalEI (..),
    evalEB (..),
    evalEC (..),
    evalEK (..),
    evalEW (..),
    evalED (..),
    evalEDelta (..),
    evalEF (..),
    evalExpAtom (..),
    isValidExpAtom (..),

    -- * Exponential GoI circuits and Girard Kleisli SKI combinators
    GoIExp (..),
    expI (..),
    expB (..),
    expC (..),
    expK (..),
    expW (..),
    expD (..),
    expDelta (..),
    expF (..),
    expTable (..),
    expKleisliApp (..),
    SKAtom (..),
    goiSKAtom (..),
    goiSK_K (..),
    goiSK_S (..),
    goiSK_I (..),
    isValidGoIExp (..),
    compileSKIJoinApp (..),
    compileSKIToGoIExp (..),

    -- * Fixed read-only exponential wiring net and single-token machine
    EPortDir (..),
    EParentLink (..),
    ENodeKind (..),
    ENetNode (..),
    GoIExpNet (..),
    expNetRoot (..),
    expNetNodes (..),
    GoIExpToken (..),
    EStepResult (..),
    eStepResultToMaybe (..),
    lenENodes (..),
    appendENodes (..),
    lookupENode (..),
    stepEAtomOut (..),
    stepEDownBox (..),
    stepEDownNode (..),
    stepEUpFunApp (..),
    stepEUpArgApp (..),
    stepEUpBox (..),
    stepEUpNode (..),
    stepENodes (..),
    stepExpToken (..),
    runENodesCont (..),
    runENodes (..),
    runExpToken (..),
    evalExpNet (..),

    -- * Static compiler from GoIExp circuits and SKI terms to read-only nets
    ECompileAcc (..),
    eAccNodes (..),
    compileEAppJoin (..),
    compileEAppStep (..),
    compileEBoxStep (..),
    compileGoIExpAt (..),
    eAccToNet (..),
    compileGoIExp (..),
    compileSKINet (..),
) where

import Data.Logic.Hilbert.Dependent (HTerm (..))
import Data.Nat.Dependent (Nat (..), eqNat (..))
import GHC.List (List)

-- ---------------------------------------------------------------------------
-- Copy tags, exponential addresses, and finite wire tables
-- ---------------------------------------------------------------------------

{- | Exponential copy-index tag (Mackie 1995; Abramsky, Haghverdi, and Scott
2002). Tags multiplex independent calls into a single shared @!@-boxed
subgraph without duplicating graph nodes.
-}
data CopyTag
    = -- | Unit tag injected by dereliction @D@.
      CTUnit
    | -- | Left-branch tag injected by contraction @W@.
      CTL CopyTag
    | -- | Right-branch tag injected by contraction @W@.
      CTR CopyTag
    | -- | Paired tag injected by digging @delta@.
      CTPair CopyTag CopyTag
    deriving (Eq, Show)

-- | Boolean conjunction helper with flat equations.
andBool :: Bool -> Bool -> Bool
andBool True b = b
andBool False _ = False

-- | Boolean structural equality on 'CopyTag'.
eqCopyTag :: CopyTag -> CopyTag -> Bool
eqCopyTag CTUnit CTUnit = True
eqCopyTag (CTL a) (CTL b) = eqCopyTag a b
eqCopyTag (CTR a) (CTR b) = eqCopyTag a b
eqCopyTag (CTPair a1 a2) (CTPair b1 b2) = andBool (eqCopyTag a1 b1) (eqCopyTag a2 b2)
eqCopyTag CTUnit (CTL _) = False
eqCopyTag CTUnit (CTR _) = False
eqCopyTag CTUnit (CTPair _ _) = False
eqCopyTag (CTL _) CTUnit = False
eqCopyTag (CTL _) (CTR _) = False
eqCopyTag (CTL _) (CTPair _ _) = False
eqCopyTag (CTR _) CTUnit = False
eqCopyTag (CTR _) (CTL _) = False
eqCopyTag (CTR _) (CTPair _ _) = False
eqCopyTag (CTPair _ _) CTUnit = False
eqCopyTag (CTPair _ _) (CTL _) = False
eqCopyTag (CTPair _ _) (CTR _) = False

{- | Exponential GoI token address combining binary argument/result routing
('ETagL', 'ETagR') with copy-indexed exponential boxes ('EPair').
-}
data EAddr
    = EBase Nat
    | ETagL EAddr
    | ETagR EAddr
    | EPair CopyTag EAddr
    deriving (Eq, Show)

-- | Boolean structural equality on 'EAddr'.
eqEAddr :: EAddr -> EAddr -> Bool
eqEAddr (EBase m) (EBase n) = eqNat m n
eqEAddr (ETagL a) (ETagL b) = eqEAddr a b
eqEAddr (ETagR a) (ETagR b) = eqEAddr a b
eqEAddr (EPair k1 a) (EPair k2 b) = andBool (eqCopyTag k1 k2) (eqEAddr a b)
eqEAddr (EBase _) (ETagL _) = False
eqEAddr (EBase _) (ETagR _) = False
eqEAddr (EBase _) (EPair _ _) = False
eqEAddr (ETagL _) (EBase _) = False
eqEAddr (ETagL _) (ETagR _) = False
eqEAddr (ETagL _) (EPair _ _) = False
eqEAddr (ETagR _) (EBase _) = False
eqEAddr (ETagR _) (ETagL _) = False
eqEAddr (ETagR _) (EPair _ _) = False
eqEAddr (EPair _ _) (EBase _) = False
eqEAddr (EPair _ _) (ETagL _) = False
eqEAddr (EPair _ _) (ETagR _) = False

-- | One directed wire entry mapping an input 'EAddr' to an output 'EAddr'.
data EWire = MkEWire EAddr EAddr
    deriving (Eq, Show)

-- | Helper for conditional branch in 'lookupEWire'.
lookupEWireHit :: EAddr -> EAddr -> List EWire -> Bool -> Maybe EAddr
lookupEWireHit _ v _ True = Just v
lookupEWireHit x _ ws False = lookupEWire x ws

-- | Look up the output address of an input address in an exponential wire table.
lookupEWire :: EAddr -> List EWire -> Maybe EAddr
lookupEWire _ [] = Nothing
lookupEWire x (MkEWire k v : ws) = lookupEWireHit x v ws (eqEAddr x k)

-- | Helper for 'hasEKey'.
hasEKeyHit :: EAddr -> List EWire -> Bool -> Bool
hasEKeyHit _ _ True = True
hasEKeyHit x ws False = hasEKey x ws

-- | Test whether an address occurs as a key in an exponential wire table.
hasEKey :: EAddr -> List EWire -> Bool
hasEKey _ [] = False
hasEKey x (MkEWire k _ : ws) = hasEKeyHit x ws (eqEAddr x k)

-- | Helper for 'hasEVal'.
hasEValHit :: EAddr -> List EWire -> Bool -> Bool
hasEValHit _ _ True = True
hasEValHit y ws False = hasEVal y ws

-- | Test whether an address occurs as a value in an exponential wire table.
hasEVal :: EAddr -> List EWire -> Bool
hasEVal _ [] = False
hasEVal y (MkEWire _ v : ws) = hasEValHit y ws (eqEAddr y v)

-- | First helper for 'isValidEWires'.
isValidEWiresStep :: EAddr -> List EWire -> Bool -> Bool
isValidEWiresStep _ _ True = False
isValidEWiresStep v ws False = isValidEWiresVal ws (hasEVal v ws)

-- | Second helper for 'isValidEWires'.
isValidEWiresVal :: List EWire -> Bool -> Bool
isValidEWiresVal _ True = False
isValidEWiresVal ws False = isValidEWires ws

{- | Decide whether a finite exponential wire table has pairwise distinct keys
and pairwise distinct values, so 'lookupEWire' defines a partial injection.
-}
isValidEWires :: List EWire -> Bool
isValidEWires [] = True
isValidEWires (MkEWire k v : ws) = isValidEWiresStep v ws (hasEKey k ws)

-- ---------------------------------------------------------------------------
-- Atomic linear and exponential combinator wirings
-- ---------------------------------------------------------------------------

-- | Atomic partial-injection wiring block for exponential linear combinators.
data ExpAtom
    = -- | Linear identity @I@ (@I x = x@).
      EAI
    | -- | Linear composition @B@ (@B f g x = f (g x)@).
      EAB
    | -- | Linear exchange @C@ (@C f x y = f y x@).
      EAC
    | -- | Exponential weakening @K@ (@K x (!y) = x@).
      EAK
    | -- | Copy-free exponential contraction @W@ (@W x (!y) = x (!y) (!y)@).
      EAW
    | -- | Exponential dereliction @D@ (@D (!x) = x@).
      EAD
    | -- | Exponential digging @delta@ (@delta (!x) = !(!x)@).
      EADelta
    | -- | Exponential monoidal distribution @F@ (@F (!x) (!y) = !(x y)@).
      EAF
    | -- | Explicit finite partial-injection wire table.
      EATable (List EWire)
    deriving (Eq, Show)

-- | Identity wiring @I@: @ETagR u <-> ETagL u@.
evalEI :: EAddr -> Maybe EAddr
evalEI (ETagR u) = Just (ETagL u)
evalEI (ETagL u) = Just (ETagR u)
evalEI (EBase _) = Nothing
evalEI (EPair _ _) = Nothing

-- | Composition wiring @B@ (@B f g x = f (g x)@).
evalEB :: EAddr -> Maybe EAddr
evalEB (ETagR (ETagR (ETagR u))) = Just (ETagL (ETagR u))
evalEB (ETagL (ETagR u)) = Just (ETagR (ETagR (ETagR u)))
evalEB (ETagL (ETagL v)) = Just (ETagR (ETagL (ETagR v)))
evalEB (ETagR (ETagL (ETagR v))) = Just (ETagL (ETagL v))
evalEB (ETagR (ETagL (ETagL w))) = Just (ETagR (ETagR (ETagL w)))
evalEB (ETagR (ETagR (ETagL w))) = Just (ETagR (ETagL (ETagL w)))
evalEB _ = Nothing

-- | Exchange wiring @C@ (@C f x y = f y x@).
evalEC :: EAddr -> Maybe EAddr
evalEC (ETagR (ETagR (ETagR u))) = Just (ETagL (ETagR (ETagR u)))
evalEC (ETagL (ETagR (ETagR u))) = Just (ETagR (ETagR (ETagR u)))
evalEC (ETagR (ETagL v)) = Just (ETagL (ETagR (ETagL v)))
evalEC (ETagL (ETagR (ETagL v))) = Just (ETagR (ETagL v))
evalEC (ETagR (ETagR (ETagL w))) = Just (ETagL (ETagL w))
evalEC (ETagL (ETagL w)) = Just (ETagR (ETagR (ETagL w)))
evalEC _ = Nothing

{- | Weakening wiring @K@ (@K x (!y) = x@): routes the result directly to @x@
and leaves the @!y@ port completely disconnected.
-}
evalEK :: EAddr -> Maybe EAddr
evalEK (ETagR (ETagR u)) = Just (ETagL u)
evalEK (ETagL u) = Just (ETagR (ETagR u))
evalEK _ = Nothing

{- | Copy-free contraction wiring @W@ (@W x (!y) = x (!y) (!y)@): multiplexes
the two @!y@ argument ports of @x@ onto the single shared @!y@ port using
disjoint copy tags 'CTL' and 'CTR'.
-}
evalEW :: EAddr -> Maybe EAddr
evalEW (ETagR (ETagR u)) = Just (ETagL (ETagR (ETagR u)))
evalEW (ETagL (ETagR (ETagR u))) = Just (ETagR (ETagR u))
evalEW (ETagL (ETagL (EPair k v))) = Just (ETagR (ETagL (EPair (CTL k) v)))
evalEW (ETagR (ETagL (EPair (CTL k) v))) = Just (ETagL (ETagL (EPair k v)))
evalEW (ETagL (ETagR (ETagL (EPair k w)))) = Just (ETagR (ETagL (EPair (CTR k) w)))
evalEW (ETagR (ETagL (EPair (CTR k) w))) = Just (ETagL (ETagR (ETagL (EPair k w))))
evalEW _ = Nothing

-- | Dereliction wiring @D@ (@D (!x) = x@): injects fixed unit tag 'CTUnit'.
evalED :: EAddr -> Maybe EAddr
evalED (ETagR u) = Just (ETagL (EPair CTUnit u))
evalED (ETagL (EPair CTUnit u)) = Just (ETagR u)
evalED _ = Nothing

-- | Digging wiring @delta@ (@delta (!x) = !(!x)@): packs nested tags with 'CTPair'.
evalEDelta :: EAddr -> Maybe EAddr
evalEDelta (ETagR (EPair k1 (EPair k2 u))) = Just (ETagL (EPair (CTPair k1 k2) u))
evalEDelta (ETagL (EPair (CTPair k1 k2) u)) = Just (ETagR (EPair k1 (EPair k2 u)))
evalEDelta _ = Nothing

{- | Monoidal distribution wiring @F@ (@F (!x) (!y) = !(x y)@): propagates one
copy tag @k@ uniformly through both @!x@ and @!y@.
-}
evalEF :: EAddr -> Maybe EAddr
evalEF (ETagR (ETagR (EPair k u))) = Just (ETagL (EPair k (ETagR u)))
evalEF (ETagL (EPair k (ETagR u))) = Just (ETagR (ETagR (EPair k u)))
evalEF (ETagL (EPair k (ETagL w))) = Just (ETagR (ETagL (EPair k w)))
evalEF (ETagR (ETagL (EPair k w))) = Just (ETagL (EPair k (ETagL w)))
evalEF _ = Nothing

-- | Evaluate an exponential atomic partial-injection block on an address.
evalExpAtom :: ExpAtom -> EAddr -> Maybe EAddr
evalExpAtom EAI x = evalEI x
evalExpAtom EAB x = evalEB x
evalExpAtom EAC x = evalEC x
evalExpAtom EAK x = evalEK x
evalExpAtom EAW x = evalEW x
evalExpAtom EAD x = evalED x
evalExpAtom EADelta x = evalEDelta x
evalExpAtom EAF x = evalEF x
evalExpAtom (EATable ws) x = lookupEWire x ws

-- | Decide whether an exponential atomic block is a valid partial injection.
isValidExpAtom :: ExpAtom -> Bool
isValidExpAtom EAI = True
isValidExpAtom EAB = True
isValidExpAtom EAC = True
isValidExpAtom EAK = True
isValidExpAtom EAW = True
isValidExpAtom EAD = True
isValidExpAtom EADelta = True
isValidExpAtom EAF = True
isValidExpAtom (EATable ws) = isValidEWires ws

-- ---------------------------------------------------------------------------
-- Exponential GoI circuits and Girard Kleisli SKI combinators
-- ---------------------------------------------------------------------------

{- | Exponential Geometry of Interaction circuit built from atomic partial
injections, traced application ('GEApp'), and copy-indexed exponential boxes
('GEBang').
-}
data GoIExp
    = GEAtom ExpAtom
    | GEApp GoIExp GoIExp
    | GEBang GoIExp
    deriving (Eq, Show)

-- | Identity combinator @I@ in 'GoIExp'.
expI :: GoIExp
expI = GEAtom EAI

-- | Composition combinator @B@ in 'GoIExp'.
expB :: GoIExp
expB = GEAtom EAB

-- | Exchange combinator @C@ in 'GoIExp'.
expC :: GoIExp
expC = GEAtom EAC

-- | Weakening combinator @K@ in 'GoIExp'.
expK :: GoIExp
expK = GEAtom EAK

-- | Contraction combinator @W@ in 'GoIExp'.
expW :: GoIExp
expW = GEAtom EAW

-- | Dereliction combinator @D@ in 'GoIExp'.
expD :: GoIExp
expD = GEAtom EAD

-- | Digging combinator @delta@ in 'GoIExp'.
expDelta :: GoIExp
expDelta = GEAtom EADelta

-- | Monoidal distribution combinator @F@ in 'GoIExp'.
expF :: GoIExp
expF = GEAtom EAF

-- | Finite partial-injection table as a 'GoIExp' circuit.
expTable :: List EWire -> GoIExp
expTable ws = GEAtom (EATable ws)

-- | Girard call-by-name Kleisli application @f \@ x = f (!x)@.
expKleisliApp :: GoIExp -> GoIExp -> GoIExp
expKleisliApp f x = GEApp f (GEBang x)

-- | Tag selecting the Girard Kleisli @K@ or @S@ combinator in 'goiSKAtom'.
data SKAtom = SKK | SKS
    deriving (Eq, Show)

-- | Non-recursive 1-argument constructor for Girard Kleisli @K@ and @S@ (exports a full 'SourceTable').
goiSKAtom :: SKAtom -> GoIExp
goiSKAtom SKK = GEApp (GEApp (GEAtom EAB) (GEAtom EAK)) (GEAtom EAD)
goiSKAtom SKS =
    GEApp
        ( GEApp
            (GEAtom EAB)
            ( GEApp
                (GEApp (GEAtom EAB) (GEApp (GEAtom EAB) (GEAtom EAW)))
                ( GEApp
                    (GEApp (GEAtom EAB) (GEApp (GEApp (GEAtom EAC) (GEAtom EAB)) (GEApp (GEApp (GEAtom EAB) (GEApp (GEApp (GEAtom EAC) (GEAtom EAB)) (GEAtom EADelta))) (GEAtom EAF))))
                    (GEApp (GEApp (GEAtom EAB) (GEAtom EAC)) (GEApp (GEAtom EAB) (GEAtom EAB)))
                )
            )
        )
        (GEAtom EAD)

-- | Girard Kleisli @K@ combinator @B K D@ matching 'expLinearToCA'.
goiSK_K :: GoIExp
goiSK_K = goiSKAtom SKK

-- | Girard Kleisli @S@ combinator matching 'expLinearToCA'.
goiSK_S :: GoIExp
goiSK_S = goiSKAtom SKS

-- | Girard Kleisli @I@ combinator @S K K@ (equivalent to @D@ under Kleisli application).
goiSK_I :: GoIExp
goiSK_I = expKleisliApp (expKleisliApp (goiSKAtom SKS) (goiSKAtom SKK)) (goiSKAtom SKK)

-- | Helper for 'isValidGoIExp'.
andValidGoIExp :: Bool -> GoIExp -> Bool
andValidGoIExp True g = isValidGoIExp g
andValidGoIExp False _ = False

-- | Decide whether every atomic wire table in a 'GoIExp' circuit is injective.
isValidGoIExp :: GoIExp -> Bool
isValidGoIExp (GEAtom ak) = isValidExpAtom ak
isValidGoIExp (GEApp f g) = andValidGoIExp (isValidGoIExp f) g
isValidGoIExp (GEBang g) = isValidGoIExp g

-- | Non-recursive join helper for 'compileSKIToGoIExp' on 'HApp'.
compileSKIJoinApp :: Maybe GoIExp -> Maybe GoIExp -> Maybe GoIExp
compileSKIJoinApp (Just f') (Just a') = Just (expKleisliApp f' a')
compileSKIJoinApp Nothing _ = Nothing
compileSKIJoinApp (Just _) Nothing = Nothing

{- | Compile any closed 'HTerm' (@S@, @K@, @I@, @B@, @C@, @W@) into a copy-free
'GoIExp' circuit via Girard's call-by-name Kleisli translation. Rejects free
variables.
-}
compileSKIToGoIExp :: HTerm -> Maybe GoIExp
compileSKIToGoIExp HK = Just (goiSKAtom SKK)
compileSKIToGoIExp HS = Just (goiSKAtom SKS)
compileSKIToGoIExp HI = Just (expKleisliApp (expKleisliApp (goiSKAtom SKS) (goiSKAtom SKK)) (goiSKAtom SKK))
compileSKIToGoIExp HB = Just (expKleisliApp (expKleisliApp (goiSKAtom SKS) (expKleisliApp (goiSKAtom SKK) (goiSKAtom SKS))) (goiSKAtom SKK))
compileSKIToGoIExp HC =
    Just
        ( expKleisliApp
            ( expKleisliApp
                (goiSKAtom SKS)
                ( expKleisliApp
                    ( expKleisliApp
                        (expKleisliApp (expKleisliApp (goiSKAtom SKS) (expKleisliApp (goiSKAtom SKK) (goiSKAtom SKS))) (goiSKAtom SKK))
                        (expKleisliApp (expKleisliApp (goiSKAtom SKS) (expKleisliApp (goiSKAtom SKK) (goiSKAtom SKS))) (goiSKAtom SKK))
                    )
                    (goiSKAtom SKS)
                )
            )
            (expKleisliApp (goiSKAtom SKK) (goiSKAtom SKK))
        )
compileSKIToGoIExp HW = Just (expKleisliApp (expKleisliApp (goiSKAtom SKS) (goiSKAtom SKS)) (expKleisliApp (goiSKAtom SKK) (expKleisliApp (expKleisliApp (goiSKAtom SKS) (goiSKAtom SKK)) (goiSKAtom SKK))))
compileSKIToGoIExp (HApp f a) = compileSKIJoinApp (compileSKIToGoIExp f) (compileSKIToGoIExp a)
compileSKIToGoIExp (HVar _) = Nothing

-- ---------------------------------------------------------------------------
-- Fixed read-only exponential wiring net and single-token machine
-- ---------------------------------------------------------------------------

-- | Direction of token travel at a static exponential net node.
data EPortDir
    = -- | Entering the node from its parent port.
      EDirDown
    | -- | Exiting the node toward its parent port.
      EDirUp
    deriving (Eq, Show)

-- | Static upward wire from a node to its enclosing parent or root interface.
data EParentLink
    = -- | Root interface: exiting here halts the token machine with an output.
      EPLRoot
    | -- | Function child of the @ENKApp@ node at the given identifier.
      EPLFunChild Nat
    | -- | Argument child of the @ENKApp@ node at the given identifier.
      EPLArgChild Nat
    | -- | Body child of the @ENKBox@ node at the given identifier.
      EPLBoxChild Nat
    deriving (Eq, Show)

-- | Static node body inside a read-only 'GoIExpNet'.
data ENodeKind
    = -- | Atomic partial-injection wiring block.
      ENKAtom ExpAtom
    | -- | Static cut/application node connecting function child and argument child.
      ENKApp Nat Nat
    | -- | Exponential @!@ box node wrapping its shared body child.
      ENKBox Nat
    deriving (Eq, Show)

-- | One immutable node in a static 'GoIExpNet'.
data ENetNode = MkENetNode EParentLink ENodeKind
    deriving (Eq, Show)

-- | Fixed, read-only exponential GoI wiring net: root identifier and static node table.
data GoIExpNet = MkGoIExpNet Nat (List ENetNode)
    deriving (Eq, Show)

-- | Extract the root node identifier of a 'GoIExpNet'.
expNetRoot :: GoIExpNet -> Nat
expNetRoot (MkGoIExpNet r _) = r

-- | Extract the immutable node table of a 'GoIExpNet'.
expNetNodes :: GoIExpNet -> List ENetNode
expNetNodes (MkGoIExpNet _ nodes) = nodes

{- | Single moving token state for an exponential GoI net: current node
identifier, travel direction, address, and Mackie exponential copy-tag stack.
-}
data GoIExpToken = MkGoIExpToken Nat EPortDir EAddr (List CopyTag)
    deriving (Eq, Show)

-- | Result of stepping or running the exponential single-token machine.
data EStepResult
    = -- | Token moved to the next static port.
      EStepMove GoIExpToken
    | -- | Token exited the root interface port with result address and stack.
      EStepExit EAddr (List CopyTag)
    | -- | Token hit an undefined port (domain miss or stack underflow).
      EStepStuck
    deriving (Eq, Show)

-- | Extract an observable root output address (requiring empty remaining stack).
eStepResultToMaybe :: EStepResult -> Maybe EAddr
eStepResultToMaybe (EStepMove _) = Nothing
eStepResultToMaybe (EStepExit y []) = Just y
eStepResultToMaybe (EStepExit _ (_ : _)) = Nothing
eStepResultToMaybe EStepStuck = Nothing

-- | Number of nodes in a static exponential node list.
lenENodes :: List ENetNode -> Nat
lenENodes [] = Zero
lenENodes (_ : ns) = Succ (lenENodes ns)

-- | Concatenate two static exponential node lists.
appendENodes :: List ENetNode -> List ENetNode -> List ENetNode
appendENodes [] ys = ys
appendENodes (x : xs) ys = x : appendENodes xs ys

-- | Look up the node at a given 'Nat' identifier in a static node table.
lookupENode :: Nat -> List ENetNode -> Maybe ENetNode
lookupENode _ [] = Nothing
lookupENode Zero (n : _) = Just n
lookupENode (Succ k) (_ : ns) = lookupENode k ns

-- | Helper turning an atomic wiring lookup into an 'EStepResult'.
stepEAtomOut :: Nat -> List CopyTag -> Maybe EAddr -> EStepResult
stepEAtomOut _ _ Nothing = EStepStuck
stepEAtomOut nid stk (Just out) = EStepMove (MkGoIExpToken nid EDirUp out stk)

-- | Helper for downward entry into an 'ENKBox' node: pop tag off 'EPair' onto token stack.
stepEDownBox :: Nat -> EAddr -> List CopyTag -> EStepResult
stepEDownBox bodyId (EPair k inner) stk = EStepMove (MkGoIExpToken bodyId EDirDown inner (k : stk))
stepEDownBox _ (EBase _) _ = EStepStuck
stepEDownBox _ (ETagL _) _ = EStepStuck
stepEDownBox _ (ETagR _) _ = EStepStuck

-- | Helper for downward token entry at a looked-up 'ENetNode'.
stepEDownNode :: Nat -> EAddr -> List CopyTag -> Maybe ENetNode -> EStepResult
stepEDownNode _ _ _ Nothing = EStepStuck
stepEDownNode nid addr stk (Just (MkENetNode _ (ENKAtom ak))) = stepEAtomOut nid stk (evalExpAtom ak addr)
stepEDownNode _ addr stk (Just (MkENetNode _ (ENKApp fId _))) = EStepMove (MkGoIExpToken fId EDirDown (ETagR addr) stk)
stepEDownNode _ addr stk (Just (MkENetNode _ (ENKBox bodyId))) = stepEDownBox bodyId addr stk

-- | Helper for upward token exit from a function child into its parent @ENKApp@.
stepEUpFunApp :: Nat -> EAddr -> List CopyTag -> Maybe ENetNode -> EStepResult
stepEUpFunApp appId (ETagR y) stk (Just (MkENetNode _ (ENKApp _ _))) = EStepMove (MkGoIExpToken appId EDirUp y stk)
stepEUpFunApp _ (ETagL u) stk (Just (MkENetNode _ (ENKApp _ gId))) = EStepMove (MkGoIExpToken gId EDirDown u stk)
stepEUpFunApp _ (EBase _) _ (Just (MkENetNode _ (ENKApp _ _))) = EStepStuck
stepEUpFunApp _ (EPair _ _) _ (Just (MkENetNode _ (ENKApp _ _))) = EStepStuck
stepEUpFunApp _ _ _ (Just (MkENetNode _ (ENKAtom _))) = EStepStuck
stepEUpFunApp _ _ _ (Just (MkENetNode _ (ENKBox _))) = EStepStuck
stepEUpFunApp _ _ _ Nothing = EStepStuck

-- | Helper for upward token exit from an argument child into its parent @ENKApp@.
stepEUpArgApp :: EAddr -> List CopyTag -> Maybe ENetNode -> EStepResult
stepEUpArgApp addr stk (Just (MkENetNode _ (ENKApp fId _))) = EStepMove (MkGoIExpToken fId EDirDown (ETagL addr) stk)
stepEUpArgApp _ _ (Just (MkENetNode _ (ENKAtom _))) = EStepStuck
stepEUpArgApp _ _ (Just (MkENetNode _ (ENKBox _))) = EStepStuck
stepEUpArgApp _ _ Nothing = EStepStuck

-- | Helper for upward token exit from a box body into its parent @ENKBox@.
stepEUpBox :: Nat -> EAddr -> List CopyTag -> Maybe ENetNode -> EStepResult
stepEUpBox boxId addr (k : stk) (Just (MkENetNode _ (ENKBox _))) = EStepMove (MkGoIExpToken boxId EDirUp (EPair k addr) stk)
stepEUpBox _ _ [] (Just (MkENetNode _ (ENKBox _))) = EStepStuck
stepEUpBox _ _ _ (Just (MkENetNode _ (ENKAtom _))) = EStepStuck
stepEUpBox _ _ _ (Just (MkENetNode _ (ENKApp _ _))) = EStepStuck
stepEUpBox _ _ _ Nothing = EStepStuck

-- | Helper for upward token exit at a looked-up 'ENetNode'.
stepEUpNode :: List ENetNode -> EAddr -> List CopyTag -> Maybe ENetNode -> EStepResult
stepEUpNode _ _ _ Nothing = EStepStuck
stepEUpNode _ addr stk (Just (MkENetNode EPLRoot _)) = EStepExit addr stk
stepEUpNode nodes addr stk (Just (MkENetNode (EPLFunChild appId) _)) = stepEUpFunApp appId addr stk (lookupENode appId nodes)
stepEUpNode nodes addr stk (Just (MkENetNode (EPLArgChild appId) _)) = stepEUpArgApp addr stk (lookupENode appId nodes)
stepEUpNode nodes addr stk (Just (MkENetNode (EPLBoxChild boxId) _)) = stepEUpBox boxId addr stk (lookupENode boxId nodes)

{- | Execute one static wire transition of a single exponential token on a
read-only node table. Performs zero heap mutation and zero net copying.
-}
stepENodes :: List ENetNode -> GoIExpToken -> EStepResult
stepENodes nodes (MkGoIExpToken nid EDirDown addr stk) = stepEDownNode nid addr stk (lookupENode nid nodes)
stepENodes nodes (MkGoIExpToken nid EDirUp addr stk) = stepEUpNode nodes addr stk (lookupENode nid nodes)

-- | Execute one single-token transition on a read-only 'GoIExpNet'.
stepExpToken :: GoIExpNet -> GoIExpToken -> EStepResult
stepExpToken (MkGoIExpNet _ nodes) tok = stepENodes nodes tok

-- | Continuation helper for 'runENodes'.
runENodesCont :: Nat -> List ENetNode -> EStepResult -> EStepResult
runENodesCont k nodes (EStepMove tok') = runENodes k nodes tok'
runENodesCont _ _ (EStepExit y stk) = EStepExit y stk
runENodesCont _ _ EStepStuck = EStepStuck

{- | Run at most @k@ single-token transitions on a read-only exponential node
table, stopping immediately on 'EStepExit' or 'EStepStuck'.
-}
runENodes :: Nat -> List ENetNode -> GoIExpToken -> EStepResult
runENodes Zero _ tok = EStepMove tok
runENodes (Succ k) nodes tok = runENodesCont k nodes (stepENodes nodes tok)

-- | Run at most @k@ single-token transitions on a read-only 'GoIExpNet'.
runExpToken :: Nat -> GoIExpNet -> GoIExpToken -> EStepResult
runExpToken k (MkGoIExpNet _ nodes) tok = runENodes k nodes tok

-- | Feed an input address with empty tag stack into the root interface of a 'GoIExpNet'.
evalExpNet :: Nat -> GoIExpNet -> EAddr -> Maybe EAddr
evalExpNet k (MkGoIExpNet root nodes) x = eStepResultToMaybe (runENodes k nodes (MkGoIExpToken root EDirDown x []))

-- ---------------------------------------------------------------------------
-- Static compiler from GoIExp circuits and SKI terms to read-only nets
-- ---------------------------------------------------------------------------

-- | Compiler accumulator holding the next free node identifier and emitted nodes.
data ECompileAcc = MkECompileAcc Nat (List ENetNode)
    deriving (Eq, Show)

-- | Extract the emitted node list from an 'ECompileAcc'.
eAccNodes :: ECompileAcc -> List ENetNode
eAccNodes (MkECompileAcc _ ns) = ns

-- | Join compiled function and argument subtrees under one static @ENKApp@ node.
compileEAppJoin :: EParentLink -> Nat -> Nat -> List ENetNode -> ECompileAcc -> ECompileAcc
compileEAppJoin pl nid gId fNodes (MkECompileAcc endId gNodes) =
    MkECompileAcc endId (MkENetNode pl (ENKApp (Succ nid) gId) : appendENodes fNodes gNodes)

-- | Compile the argument subtree after the function subtree of a 'GEApp'.
compileEAppStep :: EParentLink -> Nat -> GoIExp -> ECompileAcc -> ECompileAcc
compileEAppStep pl nid g (MkECompileAcc gId fNodes) =
    compileEAppJoin pl nid gId fNodes (compileGoIExpAt (EPLArgChild nid) gId g)

-- | Wrap a compiled body subtree under one static @ENKBox@ node.
compileEBoxStep :: EParentLink -> Nat -> ECompileAcc -> ECompileAcc
compileEBoxStep pl nid (MkECompileAcc endId bodyNodes) =
    MkECompileAcc endId (MkENetNode pl (ENKBox (Succ nid)) : bodyNodes)

-- | Compile a 'GoIExp' circuit at node identifier @nid@ with parent link @pl@.
compileGoIExpAt :: EParentLink -> Nat -> GoIExp -> ECompileAcc
compileGoIExpAt pl nid (GEAtom ak) =
    MkECompileAcc (Succ nid) (MkENetNode pl (ENKAtom ak) : [])
compileGoIExpAt pl nid (GEApp f g) =
    compileEAppStep pl nid g (compileGoIExpAt (EPLFunChild nid) (Succ nid) f)
compileGoIExpAt pl nid (GEBang g) =
    compileEBoxStep pl nid (compileGoIExpAt (EPLBoxChild nid) (Succ nid) g)

-- | Package a compiled root accumulator into a 'GoIExpNet' rooted at @Zero@.
eAccToNet :: ECompileAcc -> GoIExpNet
eAccToNet (MkECompileAcc _ nodes) = MkGoIExpNet Zero nodes

-- | Compile any 'GoIExp' circuit to a fixed, read-only 'GoIExpNet' rooted at node @Zero@.
compileGoIExp :: GoIExp -> GoIExpNet
compileGoIExp e = eAccToNet (compileGoIExpAt EPLRoot Zero e)

-- | Helper for 'compileSKINet'.
compileSKINetMaybe :: Maybe GoIExp -> Maybe GoIExpNet
compileSKINetMaybe Nothing = Nothing
compileSKINetMaybe (Just g) = Just (compileGoIExp g)

-- | Compile a closed 'HTerm' (@SKI@) directly to a fixed read-only 'GoIExpNet'.
compileSKINet :: HTerm -> Maybe GoIExpNet
compileSKINet t = compileSKINetMaybe (compileSKIToGoIExp t)

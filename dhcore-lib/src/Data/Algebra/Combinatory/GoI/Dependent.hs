{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Linear (@BCI@) Geometry of Interaction partial-injection combinatory
algebra, Girard Execution Formula partial sums, and fixed read-only
single-token machine (Abramsky, Haghverdi, and Scott, MSCS 2002).

Provides:

  * Machine-checked partial-injection preservation for Girard's Execution
    Formula ('Exec', 'execFun', 'execInj').
  * A universal 'IsLinearCA' instance ('goiIsLinearCA') for the copy-free
    partial-injection encodings of @B@, @C@, and @I@ under traced application
    ('GApp'), with extensional partial-injection equivalence ('GoIEqv').
  * Fuel-bounded Execution Formula partial sums ('execPartialSum', 'execCutSum')
    with monotonicity and exact equivalence to 'Exec' ('execPartialSumSound',
    'execToPartialSum').
  * Exact @n@-th partial-sum theorem ('cutTokenMatchesPartialSum'): @4 + 4n@
    single-token hops on a static cut net compute 'execCutSum' @n@ verbatim.
  * General static net compiler correctness ('compileGoIWellWired',
    'execToRunToken', 'runTokenToExec'): the fixed read-only 'GoINet'
    single-token machine is sound and complete with respect to 'Exec' for
    every nested 'GoI' circuit.
  * Beta-conversion soundness ('bciConvSound', 'bciConvSameNetResult') for
    closed @BCI@ 'HTerm' programs compiled to static 'GoINet' machines.

See Note [Linear GoI partial-injection token machine] and
Note [Upstreaming to dependent-math] in "Data.Algebra.Combinatory.Dependent".
-}
module Data.Algebra.Combinatory.GoI.Dependent (
    -- * Re-exported executable token machine and compiler
    module Data.Algebra.Combinatory.GoI.Machine.Dependent,

    -- * Address and index witnesses, equality, and atomic partial-injection proofs
    IsNat (..),
    IsAddr (..),
    IsAtomKind (..),
    IsNodeKind (..),
    eqAddrRefl,
    eqAddrSound,
    lookupWireInj,
    evalIInvol,
    evalIInj,
    evalBInvol,
    evalBInj,
    evalCInvol,
    evalCInj,
    evalAtomInj,

    -- * Execution Formula semantics and partial-injection preservation
    ValidGoI (..),
    validGoIFromBool,
    Exec (..),
    ExecLoop (..),
    execIn,
    execOut,
    execFun,
    execInj,

    -- * Abramsky-Haghverdi-Scott linear combinatory algebra instance
    GoIEqv (..),
    goiEqvRefl,
    goiEqvSym,
    goiEqvTrans,
    goiEqvAppL,
    goiEqvAppR,
    goiILaw,
    goiBLaw,
    goiCLaw,
    goiIsLinearCA,

    -- * Execution Formula partial sums and equivalence with Exec
    execPartialSumMono,
    execPartialLoopMono,
    execPartialSumMonoLe,
    execPartialSumSound,
    ExFuel (..),
    execToPartialSum,

    -- * Static GoINet single-token machine soundness and completeness
    cutTokenMatchesPartialSum,
    WellWired (..),
    compileGoIWellWired,
    runNodesAdd,
    ExistsSteps (..),
    execToRunToken,
    runTokenToExec,

    -- * Closed BCI HTerm compilation and beta-conversion soundness
    CompiledBCI (..),
    compileBCIToWitness,
    compiledBCIToEq,
    compiledBCIUnique,
    bciStepSound,
    bciConvSound,
    ExistsNetEval (..),
    bciConvSameNetResult,
) where

import Data.Algebra.Combinatory.GoI.Machine.Dependent
import Data.Algebra.Combinatory.Linear.Dependent (
    HConv (..),
    HStep (..),
    IsLinearCA (..),
 )
import Data.Kind (Type)
import Data.Logic.Hilbert.Dependent (HTerm (..), Tier (..))
import Data.Nat.Dependent (LE (..), Nat (..), maxNat (..), plus (..))
import Data.Nat.Dependent.Properties (eqNatRefl, eqNatSound, plusAssoc, plusSucc, plusZero)
import Data.Nat.Order.Dependent (invLESucc, leRefl, leSuccR, leTrans)
import Data.Type.Equality.Dependent (Inspect (..), sym, trans, (:~:) (Refl))
import GHC.List (List)

{- Note [Linear GoI partial-injection token machine]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Following Abramsky, Haghverdi, and Scott, "Geometry of Interaction and linear
combinatory algebras" (MSCS 2002, Sections 4–6), the particle-style GoI model
over the category @PInj@ of sets and partial injections represents every linear
combinator as a partial injection @f : Addr -|-> Addr@ over tagged binary
paths @Addr = Base Nat | TagL Addr | TagR Addr@:

  * @TagL@ (@j_1@) tags the argument feedback wire and @TagR@ (@j_2@) tags the
    result wire.
  * Application @GApp f g@ implements Girard's Execution Formula:
    @Ex(f, g) = f_RR + sum_{k >= 0} f_RL . g . (f_LL . g)^k . f_LR@.
  * The three @BCI@ combinators ('AKI', 'AKB', 'AKC') are symmetric partial
    involutions over disjoint address patterns, so each is a valid partial
    injection without heap allocation or copying.

A 'GoI' circuit compiles once ('compileGoI') into a fixed, read-only array of
'NetNode' records ('GoINet') with static 'ParentLink' back-pointers. A single
token @MkGoIToken nid dir addr@ traverses static wires via 'stepToken'.
For a single cut @(f, g)@, 'cutTokenMatchesPartialSum' proves that @4 + 4n@
token hops compute 'execCutSum' @n f g x@ identically. For arbitrary nested
'GoI' circuits, 'execToRunToken' and 'runTokenToExec' prove soundness and
completeness of 'runToken' against 'Exec', and 'bciConvSound' lifts @BCI@
beta-conversion ('HConv NoK NoW') to extensional partial-injection equivalence
and identical token-machine observations.
-}

-- ---------------------------------------------------------------------------
-- Address witnesses, equality, and atomic partial-injection proofs
-- ---------------------------------------------------------------------------

-- | Retained runtime copy of a type-level 'Nat'.
type IsNat :: Nat -> Type
data IsNat n where
    MkIsNat :: foreach (n :: Nat) -> IsNat n

-- | Retained runtime copy of a type-level 'Addr'.
type IsAddr :: Addr -> Type
data IsAddr a where
    MkIsAddr :: foreach (a :: Addr) -> IsAddr a

-- | Retained runtime copy of a type-level 'AtomKind'.
type IsAtomKind :: AtomKind -> Type
data IsAtomKind ak where
    MkIsAtomKind :: foreach (ak :: AtomKind) -> IsAtomKind ak

-- | Retained runtime copy of a type-level 'NodeKind'.
type IsNodeKind :: NodeKind -> Type
data IsNodeKind nk where
    MkIsNodeKind :: foreach (nk :: NodeKind) -> IsNodeKind nk

-- | Strip a 'TagL' layer from an 'IsAddr' witness.
unTagLIs :: forall {a :: Addr}. IsAddr (TagL a) -> IsAddr a
unTagLIs (MkIsAddr (TagL u)) = MkIsAddr u

-- | Strip a 'TagR' layer from an 'IsAddr' witness.
unTagRIs :: forall {a :: Addr}. IsAddr (TagR a) -> IsAddr a
unTagRIs (MkIsAddr (TagR u)) = MkIsAddr u

-- | Reflexivity of boolean address equality.
eqAddrRefl :: foreach (a :: Addr) -> eqAddr a a :~: True
eqAddrRefl (Base n) = eqNatRefl n
eqAddrRefl (TagL a) = eqAddrRefl a
eqAddrRefl (TagR a) = eqAddrRefl a

-- | Soundness of boolean address equality.
eqAddrSound :: foreach (a :: Addr) (b :: Addr) -> eqAddr a b :~: True -> a :~: b
eqAddrSound (Base m) (Base n) eq = case eqNatSound m n eq of
    Refl -> Refl
eqAddrSound (TagL a) (TagL b) eq = case eqAddrSound a b eq of
    Refl -> Refl
eqAddrSound (TagR a) (TagR b) eq = case eqAddrSound a b eq of
    Refl -> Refl
eqAddrSound (Base _) (TagL _) eq = case eq of {}
eqAddrSound (Base _) (TagR _) eq = case eq of {}
eqAddrSound (TagL _) (Base _) eq = case eq of {}
eqAddrSound (TagL _) (TagR _) eq = case eq of {}
eqAddrSound (TagR _) (Base _) eq = case eq of {}
eqAddrSound (TagR _) (TagL _) eq = case eq of {}

-- | If 'lookupWire' finds @y@ in @ws@, then 'hasVal' @y ws@ is 'True'.
lookupWireHasVal ::
    foreach (x :: Addr) (ws :: List Wire) (y :: Addr) ->
    lookupWire x ws :~: Just y ->
    hasVal y ws :~: True
lookupWireHasVal _ [] _ eq = case eq of {}
lookupWireHasVal x (MkWire k v : ws) y eq = case eqAddr x k of
    True -> case eq of
        Refl -> case eqAddrRefl y of
            Refl -> Refl
    False -> case eqAddr y v of
        True -> Refl
        False -> lookupWireHasVal x ws y eq

-- | 'lookupWire' on a valid wire table is injective.
lookupWireInj ::
    foreach (ws :: List Wire) (x1 :: Addr) (x2 :: Addr) (y :: Addr) ->
    isValidWires ws :~: True ->
    lookupWire x1 ws :~: Just y ->
    lookupWire x2 ws :~: Just y ->
    x1 :~: x2
lookupWireInj [] _ _ _ _ eq1 _ = case eq1 of {}
lookupWireInj (MkWire k v : ws) x1 x2 y valid eq1 eq2 = case hasKey k ws of
    True -> case valid of {}
    False -> case hasVal v ws of
        True -> case valid of {}
        False -> case eqAddr x1 k of
            True -> case eqAddrSound x1 k Refl of
                Refl -> case eq1 of
                    Refl -> case eqAddr x2 k of
                        True -> case eqAddrSound x2 k Refl of
                            Refl -> Refl
                        False -> case lookupWireHasVal x2 ws v eq2 of {}
            False -> case eqAddr x2 k of
                True -> case eq2 of
                    Refl -> case lookupWireHasVal x1 ws v eq1 of {}
                False -> lookupWireInj ws x1 x2 y valid eq1 eq2

-- | Identity wiring @I@ is an involution on its domain.
evalIInvol :: foreach (a :: Addr) (b :: Addr) -> evalI a :~: Just b -> evalI b :~: Just a
evalIInvol (TagR _) _ Refl = Refl
evalIInvol (TagL _) _ Refl = Refl
evalIInvol (Base _) _ eq = case eq of {}

-- | Identity wiring @I@ is a partial injection.
evalIInj :: foreach (a1 :: Addr) (a2 :: Addr) (b :: Addr) -> evalI a1 :~: Just b -> evalI a2 :~: Just b -> a1 :~: a2
evalIInj a1 a2 b eq1 eq2 = case trans (sym (evalIInvol a1 b eq1)) (evalIInvol a2 b eq2) of
    Refl -> Refl

-- | Composition wiring @B@ is an involution on its domain.
evalBInvol :: foreach (a :: Addr) (b :: Addr) -> evalB a :~: Just b -> evalB b :~: Just a
evalBInvol (Base _) _ eq = case eq of {}
evalBInvol (TagL (Base _)) _ eq = case eq of {}
evalBInvol (TagL (TagR _)) _ Refl = Refl
evalBInvol (TagL (TagL _)) _ Refl = Refl
evalBInvol (TagR (Base _)) _ eq = case eq of {}
evalBInvol (TagR (TagL (Base _))) _ eq = case eq of {}
evalBInvol (TagR (TagL (TagR _))) _ Refl = Refl
evalBInvol (TagR (TagL (TagL _))) _ Refl = Refl
evalBInvol (TagR (TagR (Base _))) _ eq = case eq of {}
evalBInvol (TagR (TagR (TagR _))) _ Refl = Refl
evalBInvol (TagR (TagR (TagL _))) _ Refl = Refl

-- | Composition wiring @B@ is a partial injection.
evalBInj :: foreach (a1 :: Addr) (a2 :: Addr) (b :: Addr) -> evalB a1 :~: Just b -> evalB a2 :~: Just b -> a1 :~: a2
evalBInj a1 a2 b eq1 eq2 = case trans (sym (evalBInvol a1 b eq1)) (evalBInvol a2 b eq2) of
    Refl -> Refl

-- | Exchange wiring @C@ is an involution on its domain.
evalCInvol :: foreach (a :: Addr) (b :: Addr) -> evalC a :~: Just b -> evalC b :~: Just a
evalCInvol (Base _) _ eq = case eq of {}
evalCInvol (TagL (Base _)) _ eq = case eq of {}
evalCInvol (TagL (TagL _)) _ Refl = Refl
evalCInvol (TagL (TagR (Base _))) _ eq = case eq of {}
evalCInvol (TagL (TagR (TagR _))) _ Refl = Refl
evalCInvol (TagL (TagR (TagL _))) _ Refl = Refl
evalCInvol (TagR (Base _)) _ eq = case eq of {}
evalCInvol (TagR (TagL _)) _ Refl = Refl
evalCInvol (TagR (TagR (Base _))) _ eq = case eq of {}
evalCInvol (TagR (TagR (TagR _))) _ Refl = Refl
evalCInvol (TagR (TagR (TagL _))) _ Refl = Refl

-- | Exchange wiring @C@ is a partial injection.
evalCInj :: foreach (a1 :: Addr) (a2 :: Addr) (b :: Addr) -> evalC a1 :~: Just b -> evalC a2 :~: Just b -> a1 :~: a2
evalCInj a1 a2 b eq1 eq2 = case trans (sym (evalCInvol a1 b eq1)) (evalCInvol a2 b eq2) of
    Refl -> Refl

-- | Every valid atomic wiring block defines a partial injection.
evalAtomInj ::
    foreach (ak :: AtomKind) (a1 :: Addr) (a2 :: Addr) (b :: Addr) ->
    isValidAtom ak :~: True ->
    evalAtom ak a1 :~: Just b ->
    evalAtom ak a2 :~: Just b ->
    a1 :~: a2
evalAtomInj AKI a1 a2 b _ eq1 eq2 = evalIInj a1 a2 b eq1 eq2
evalAtomInj AKB a1 a2 b _ eq1 eq2 = evalBInj a1 a2 b eq1 eq2
evalAtomInj AKC a1 a2 b _ eq1 eq2 = evalCInj a1 a2 b eq1 eq2
evalAtomInj (AKTable ws) a1 a2 b valid eq1 eq2 = lookupWireInj ws a1 a2 b valid eq1 eq2

-- ---------------------------------------------------------------------------
-- Execution Formula semantics and partial-injection preservation
-- ---------------------------------------------------------------------------

-- | Structural validity witness that every atomic wire table in a 'GoI' circuit is injective.
type ValidGoI :: GoI -> Type
data ValidGoI e where
    ValidAtom :: isValidAtom ak :~: True -> ValidGoI (GAtom ak)
    ValidApp :: ValidGoI f -> ValidGoI g -> ValidGoI (GApp f g)

-- | Convert a boolean 'isValidGoI' check into a structural 'ValidGoI' witness.
validGoIFromBool :: foreach (e :: GoI) -> isValidGoI e :~: True -> ValidGoI e
validGoIFromBool (GAtom _) ok = ValidAtom ok
validGoIFromBool (GApp f g) ok = case isValidGoI f of
    True -> ValidApp (validGoIFromBool f Refl) (validGoIFromBool g ok)
    False -> case ok of {}

{- | Girard's Execution Formula as an inductive partial-injection trace:
@Exec e x y@ witnesses that @Ex(e)(x) = y@.
-}
type Exec :: GoI -> Addr -> Addr -> Type
data Exec e x y where
    -- | Atomic wiring transition with retained endpoint witnesses.
    ExecAtom ::
        IsAddr x ->
        IsAddr y ->
        evalAtom ak x :~: Just y ->
        Exec (GAtom ak) x y
    -- | Zero-bounce application hit: @f(TagR x) = TagR y@ (@f_RR@).
    ExecAppDirect ::
        Exec f (TagR x) (TagR y) ->
        Exec (GApp f g) x y
    -- | Feedback application trajectory: @f(TagR x) = TagL u@, then bounce through @g@ and @f@.
    ExecAppEnter ::
        Exec f (TagR x) (TagL u) ->
        ExecLoop f g u y ->
        Exec (GApp f g) x y

-- | Non-empty feedback bounce loop inside @GApp f g@ from argument port @u@ to result port @y@.
type ExecLoop :: GoI -> GoI -> Addr -> Addr -> Type
data ExecLoop f g u y where
    -- | Final bounce: @g(u) = v@ and @f(TagL v) = TagR y@.
    LoopExit ::
        Exec g u v ->
        Exec f (TagL v) (TagR y) ->
        ExecLoop f g u y
    -- | Continuing bounce: @g(u) = v@, @f(TagL v) = TagL u'@, continue from @u'@.
    LoopBounce ::
        Exec g u v ->
        Exec f (TagL v) (TagL u') ->
        ExecLoop f g u' y ->
        ExecLoop f g u y

-- | Recover the retained input address from an 'Exec' derivation.
execIn :: forall {e :: GoI} {x :: Addr} {y :: Addr}. Exec e x y -> IsAddr x
execIn (ExecAtom ix _ _) = ix
execIn (ExecAppDirect ef) = unTagRIs (execIn ef)
execIn (ExecAppEnter ef _) = unTagRIs (execIn ef)

-- | Recover the retained output address from an 'ExecLoop' derivation.
execLoopOut :: forall {f :: GoI} {g :: GoI} {u :: Addr} {y :: Addr}. ExecLoop f g u y -> IsAddr y
execLoopOut (LoopExit _ ef) = unTagRIs (execOut ef)
execLoopOut (LoopBounce _ _ rest) = execLoopOut rest

-- | Recover the retained output address from an 'Exec' derivation.
execOut :: forall {e :: GoI} {x :: Addr} {y :: Addr}. Exec e x y -> IsAddr y
execOut (ExecAtom _ iy _) = iy
execOut (ExecAppDirect ef) = unTagRIs (execOut ef)
execOut (ExecAppEnter _ lp) = execLoopOut lp

-- | Functionality of 'Exec' (every 'GoI' circuit defines a deterministic partial function).
execFun :: forall {e :: GoI} {x :: Addr} {y1 :: Addr} {y2 :: Addr}. Exec e x y1 -> Exec e x y2 -> y1 :~: y2
execFun (ExecAtom _ _ eq1) (ExecAtom _ _ eq2) = case trans (sym eq1) eq2 of
    Refl -> Refl
execFun (ExecAppDirect ef1) (ExecAppDirect ef2) = case execFun ef1 ef2 of
    Refl -> Refl
execFun (ExecAppDirect ef1) (ExecAppEnter ef2 _) = case execFun ef1 ef2 of {}
execFun (ExecAppEnter ef1 _) (ExecAppDirect ef2) = case execFun ef1 ef2 of {}
execFun (ExecAppEnter ef1 lp1) (ExecAppEnter ef2 lp2) = case execFun ef1 ef2 of
    Refl -> execLoopFun lp1 lp2

-- | Functionality of 'ExecLoop'.
execLoopFun :: forall {f :: GoI} {g :: GoI} {u :: Addr} {y1 :: Addr} {y2 :: Addr}. ExecLoop f g u y1 -> ExecLoop f g u y2 -> y1 :~: y2
execLoopFun (LoopExit eg1 ef1) (LoopExit eg2 ef2) = case execFun eg1 eg2 of
    Refl -> case execFun ef1 ef2 of
        Refl -> Refl
execLoopFun (LoopExit eg1 ef1) (LoopBounce eg2 ef2 _) = case execFun eg1 eg2 of
    Refl -> case execFun ef1 ef2 of {}
execLoopFun (LoopBounce eg1 ef1 _) (LoopExit eg2 ef2) = case execFun eg1 eg2 of
    Refl -> case execFun ef1 ef2 of {}
execLoopFun (LoopBounce eg1 ef1 lp1) (LoopBounce eg2 ef2 lp2) = case execFun eg1 eg2 of
    Refl -> case execFun ef1 ef2 of
        Refl -> execLoopFun lp1 lp2

-- | Snoc-reversed prefix of a feedback loop, used to invert 'Exec' backwards for injectivity.
type LoopRev :: GoI -> GoI -> Addr -> Addr -> Type
data LoopRev f g u v where
    LRStart :: Exec g u v -> LoopRev f g u v
    LRStep :: LoopRev f g u v0 -> Exec f (TagL v0) (TagL u1) -> Exec g u1 v -> LoopRev f g u v

-- | Final-exit decomposition of an 'ExecLoop'.
type LoopLast :: GoI -> GoI -> Addr -> Addr -> Type
data LoopLast f g u y where
    MkLoopLast :: LoopRev f g u v -> Exec f (TagL v) (TagR y) -> LoopLast f g u y

-- | Reverse an 'ExecLoop' onto a 'LoopRev' accumulator to expose its final exit step.
revLoopAcc ::
    forall {f :: GoI} {g :: GoI} {u0 :: Addr} {v :: Addr} {u :: Addr} {y :: Addr}.
    LoopRev f g u0 v ->
    Exec f (TagL v) (TagL u) ->
    ExecLoop f g u y ->
    LoopLast f g u0 y
revLoopAcc acc ef (LoopExit eg ex) = MkLoopLast (LRStep acc ef eg) ex
revLoopAcc acc ef (LoopBounce eg ef2 rest) = revLoopAcc (LRStep acc ef eg) ef2 rest

-- | Expose the final exit step of an 'ExecLoop'.
toLoopLast :: forall {f :: GoI} {g :: GoI} {u :: Addr} {y :: Addr}. ExecLoop f g u y -> LoopLast f g u y
toLoopLast (LoopExit eg ex) = MkLoopLast (LRStart eg) ex
toLoopLast (LoopBounce eg ef rest) = revLoopAcc (LRStart eg) ef rest

-- | Walk two snoc-reversed feedback traces backwards using injectivity of @f@ and @g@.
loopRevInj ::
    forall {f :: GoI} {g :: GoI} {x1 :: Addr} {x2 :: Addr} {u1 :: Addr} {u2 :: Addr} {v :: Addr}.
    foreach (f' :: GoI) (g' :: GoI) ->
    f' :~: f ->
    g' :~: g ->
    ValidGoI f ->
    ValidGoI g ->
    Exec f (TagR x1) (TagL u1) ->
    Exec f (TagR x2) (TagL u2) ->
    LoopRev f g u1 v ->
    LoopRev f g u2 v ->
    x1 :~: x2
loopRevInj f' g' Refl Refl vf vg ef1 ef2 (LRStart eg1) (LRStart eg2) =
    case execInj g' vg eg1 eg2 of
        Refl -> case execInj f' vf ef1 ef2 of
            Refl -> Refl
loopRevInj f' g' Refl Refl vf vg ef1 _ (LRStart eg1) (LRStep _ mf2 eg2) =
    case execInj g' vg eg1 eg2 of
        Refl -> case execInj f' vf ef1 mf2 of {}
loopRevInj f' g' Refl Refl vf vg _ ef2 (LRStep _ mf1 eg1) (LRStart eg2) =
    case execInj g' vg eg1 eg2 of
        Refl -> case execInj f' vf mf1 ef2 of {}
loopRevInj f' g' Refl Refl vf vg ef1 ef2 (LRStep r1 mf1 eg1) (LRStep r2 mf2 eg2) =
    case execInj g' vg eg1 eg2 of
        Refl -> case execInj f' vf mf1 mf2 of
            Refl -> loopRevInj f' g' Refl Refl vf vg ef1 ef2 r1 r2

-- | Injectivity of 'Exec': Girard's Execution Formula preserves partial injections.
execInj ::
    forall {x1 :: Addr} {x2 :: Addr} {y :: Addr}.
    foreach (e :: GoI) ->
    ValidGoI e ->
    Exec e x1 y ->
    Exec e x2 y ->
    x1 :~: x2
execInj (GAtom ak) (ValidAtom valid) (ExecAtom (MkIsAddr a1) (MkIsAddr b) eq1) (ExecAtom (MkIsAddr a2) _ eq2) =
    evalAtomInj ak a1 a2 b valid eq1 eq2
execInj (GApp f _) (ValidApp vf _) (ExecAppDirect ef1) (ExecAppDirect ef2) =
    case execInj f vf ef1 ef2 of
        Refl -> Refl
execInj (GApp f _) (ValidApp vf _) (ExecAppDirect ef1) (ExecAppEnter _ lp2) =
    case toLoopLast lp2 of
        MkLoopLast _ ex2 -> case execInj f vf ef1 ex2 of {}
execInj (GApp f _) (ValidApp vf _) (ExecAppEnter _ lp1) (ExecAppDirect ef2) =
    case toLoopLast lp1 of
        MkLoopLast _ ex1 -> case execInj f vf ex1 ef2 of {}
execInj (GApp f g) (ValidApp vf vg) (ExecAppEnter ef1 lp1) (ExecAppEnter ef2 lp2) =
    case toLoopLast lp1 of
        MkLoopLast r1 ex1 -> case toLoopLast lp2 of
            MkLoopLast r2 ex2 -> case execInj f vf ex1 ex2 of
                Refl -> loopRevInj f g Refl Refl vf vg ef1 ef2 r1 r2

-- ---------------------------------------------------------------------------
-- Abramsky-Haghverdi-Scott linear combinatory algebra instance
-- ---------------------------------------------------------------------------

-- | Extensional partial-injection equivalence of 'GoI' circuits under 'Exec'.
type GoIEqv :: GoI -> GoI -> Type
data GoIEqv f g where
    MkGoIEqv ::
        (forall (x :: Addr) (y :: Addr). Exec f x y -> Exec g x y) ->
        (forall (x :: Addr) (y :: Addr). Exec g x y -> Exec f x y) ->
        GoIEqv f g

-- | Reflexivity of 'GoIEqv'.
goiEqvRefl :: forall {f :: GoI}. GoIEqv f f
goiEqvRefl = MkGoIEqv (\ex -> ex) (\ex -> ex)

-- | Symmetry of 'GoIEqv'.
goiEqvSym :: forall {f :: GoI} {g :: GoI}. GoIEqv f g -> GoIEqv g f
goiEqvSym (MkGoIEqv fwd bwd) = MkGoIEqv bwd fwd

-- | Transitivity of 'GoIEqv'.
goiEqvTrans :: forall {f :: GoI} {g :: GoI} {h :: GoI}. GoIEqv f g -> GoIEqv g h -> GoIEqv f h
goiEqvTrans (MkGoIEqv f1 b1) (MkGoIEqv f2 b2) = MkGoIEqv (\ex -> f2 (f1 ex)) (\ex -> b1 (b2 ex))

-- | Left congruence helper on 'ExecLoop'.
execLoopMapL ::
    forall {f :: GoI} {f' :: GoI} {g :: GoI} {u :: Addr} {y :: Addr}.
    GoIEqv f f' ->
    ExecLoop f g u y ->
    ExecLoop f' g u y
execLoopMapL (MkGoIEqv fwd _) (LoopExit eg ef) = LoopExit eg (fwd ef)
execLoopMapL eqv@(MkGoIEqv fwd _) (LoopBounce eg ef rest) = LoopBounce eg (fwd ef) (execLoopMapL eqv rest)

-- | Left congruence helper on 'Exec (GApp f g)'.
execAppMapL ::
    forall {f :: GoI} {f' :: GoI} {g :: GoI} {x :: Addr} {y :: Addr}.
    GoIEqv f f' ->
    Exec (GApp f g) x y ->
    Exec (GApp f' g) x y
execAppMapL (MkGoIEqv fwd _) (ExecAppDirect ef) = ExecAppDirect (fwd ef)
execAppMapL eqv@(MkGoIEqv fwd _) (ExecAppEnter ef lp) = ExecAppEnter (fwd ef) (execLoopMapL eqv lp)

-- | Left congruence of 'GApp' with respect to 'GoIEqv'.
goiEqvAppL :: forall {f :: GoI} {f' :: GoI} {g :: GoI}. GoIEqv f f' -> GoIEqv (GApp f g) (GApp f' g)
goiEqvAppL eqv = MkGoIEqv (execAppMapL eqv) (execAppMapL (goiEqvSym eqv))

-- | Right congruence helper on 'ExecLoop'.
execLoopMapR ::
    forall {f :: GoI} {g :: GoI} {g' :: GoI} {u :: Addr} {y :: Addr}.
    GoIEqv g g' ->
    ExecLoop f g u y ->
    ExecLoop f g' u y
execLoopMapR (MkGoIEqv fwd _) (LoopExit eg ef) = LoopExit (fwd eg) ef
execLoopMapR eqv@(MkGoIEqv fwd _) (LoopBounce eg ef rest) = LoopBounce (fwd eg) ef (execLoopMapR eqv rest)

-- | Right congruence helper on 'Exec (GApp f g)'.
execAppMapR ::
    forall {f :: GoI} {g :: GoI} {g' :: GoI} {x :: Addr} {y :: Addr}.
    GoIEqv g g' ->
    Exec (GApp f g) x y ->
    Exec (GApp f g') x y
execAppMapR _ (ExecAppDirect ef) = ExecAppDirect ef
execAppMapR eqv (ExecAppEnter ef lp) = ExecAppEnter ef (execLoopMapR eqv lp)

-- | Right congruence of 'GApp' with respect to 'GoIEqv'.
goiEqvAppR :: forall {f :: GoI} {g :: GoI} {g' :: GoI}. GoIEqv g g' -> GoIEqv (GApp f g) (GApp f g')
goiEqvAppR eqv = MkGoIEqv (execAppMapR eqv) (execAppMapR (goiEqvSym eqv))

-- ---- Identity law: GApp (GAtom AKI) x == x --------------------------------

goiIFwd :: forall {x :: GoI} {a :: Addr} {b :: Addr}. Exec (GApp (GAtom AKI) x) a b -> Exec x a b
goiIFwd (ExecAppDirect (ExecAtom _ _ eq)) = case eq of {}
goiIFwd (ExecAppEnter (ExecAtom _ _ Refl) (LoopExit ex (ExecAtom _ _ Refl))) = ex
goiIFwd (ExecAppEnter (ExecAtom _ _ Refl) (LoopBounce _ (ExecAtom _ _ eq) _)) = case eq of {}

goiIBwd :: forall {x :: GoI} {a :: Addr} {b :: Addr}. Exec x a b -> Exec (GApp (GAtom AKI) x) a b
goiIBwd ex = case execIn ex of
    MkIsAddr a -> case execOut ex of
        MkIsAddr b ->
            ExecAppEnter
                (ExecAtom (MkIsAddr (TagR a)) (MkIsAddr (TagL a)) Refl)
                (LoopExit ex (ExecAtom (MkIsAddr (TagL b)) (MkIsAddr (TagR b)) Refl))

-- | Identity law @I x = x@ in the GoI partial-injection algebra.
goiILaw :: foreach (x :: GoI) -> GoIEqv (GApp (GAtom AKI) x) x
goiILaw _ = MkGoIEqv goiIFwd goiIBwd

-- ---- Composition law: GApp (GApp (GApp (GAtom AKB) f) g) x == GApp f (GApp g x)

-- | First-order inversion of @evalB (TagL v) = Just (TagR b)@.
type B1After :: GoI -> Addr -> Addr -> Type
data B1After f src b where
    B1AfterR :: Exec f src (TagR u') -> B1After f src (TagR (TagR u'))
    B1AfterL :: Exec f src (TagL v') -> B1After f src (TagL (TagR v'))

b1After ::
    forall {f :: GoI} {src :: Addr} {v :: Addr} {b :: Addr}.
    Exec f src v ->
    evalB (TagL v) :~: Just (TagR b) ->
    B1After f src b
b1After ef eq = case execOut ef of
    MkIsAddr (Base _) -> case eq of {}
    MkIsAddr (TagR _) -> case eq of
        Refl -> B1AfterR ef
    MkIsAddr (TagL _) -> case eq of
        Refl -> B1AfterL ef

b1NoLoop :: forall {f :: GoI} {src :: Addr} {v :: Addr} {u :: Addr} {r :: Type}. Exec f src v -> evalB (TagL v) :~: Just (TagL u) -> r
b1NoLoop ef eq = case execOut ef of
    MkIsAddr (Base _) -> case eq of {}
    MkIsAddr (TagR _) -> case eq of {}
    MkIsAddr (TagL _) -> case eq of {}

-- | Exact one-bounce characterization of @GApp (GAtom AKB) f@.
type B1View :: GoI -> Addr -> Addr -> Type
data B1View f a b where
    B1_RR :: Exec f (TagR u) (TagR u') -> B1View f (TagR (TagR u)) (TagR (TagR u'))
    B1_RL :: Exec f (TagR u) (TagL v) -> B1View f (TagR (TagR u)) (TagL (TagR v))
    B1_LR :: Exec f (TagL v) (TagR u') -> B1View f (TagL (TagR v)) (TagR (TagR u'))
    B1_LL :: Exec f (TagL v) (TagL v') -> B1View f (TagL (TagR v)) (TagL (TagR v'))
    B1_X1 :: IsAddr w -> B1View f (TagL (TagL w)) (TagR (TagL w))
    B1_X2 :: IsAddr w -> B1View f (TagR (TagL w)) (TagL (TagL w))

b1ToView :: forall {f :: GoI} {a :: Addr} {b :: Addr}. Exec (GApp (GAtom AKB) f) a b -> B1View f a b
b1ToView ex = case execIn ex of
    MkIsAddr (Base _) -> case ex of
        ExecAppDirect (ExecAtom _ _ eq) -> case eq of {}
        ExecAppEnter (ExecAtom _ _ eq) _ -> case eq of {}
    MkIsAddr (TagL (Base _)) -> case ex of
        ExecAppDirect (ExecAtom _ _ eq) -> case eq of {}
        ExecAppEnter (ExecAtom _ _ eq) _ -> case eq of {}
    MkIsAddr (TagL (TagL w)) -> case ex of
        ExecAppDirect (ExecAtom _ _ Refl) -> B1_X1 (MkIsAddr w)
        ExecAppEnter (ExecAtom _ _ eq) _ -> case eq of {}
    MkIsAddr (TagL (TagR _)) -> case ex of
        ExecAppDirect (ExecAtom _ _ eq) -> case eq of {}
        ExecAppEnter (ExecAtom _ _ Refl) (LoopExit ef (ExecAtom _ _ eq)) -> case b1After ef eq of
            B1AfterR ef' -> B1_LR ef'
            B1AfterL ef' -> B1_LL ef'
        ExecAppEnter (ExecAtom _ _ Refl) (LoopBounce ef (ExecAtom _ _ eq) _) -> b1NoLoop ef eq
    MkIsAddr (TagR (Base _)) -> case ex of
        ExecAppDirect (ExecAtom _ _ eq) -> case eq of {}
        ExecAppEnter (ExecAtom _ _ eq) _ -> case eq of {}
    MkIsAddr (TagR (TagL w)) -> case ex of
        ExecAppDirect (ExecAtom _ _ Refl) -> B1_X2 (MkIsAddr w)
        ExecAppEnter (ExecAtom _ _ eq) _ -> case eq of {}
    MkIsAddr (TagR (TagR _)) -> case ex of
        ExecAppDirect (ExecAtom _ _ eq) -> case eq of {}
        ExecAppEnter (ExecAtom _ _ Refl) (LoopExit ef (ExecAtom _ _ eq)) -> case b1After ef eq of
            B1AfterR ef' -> B1_RR ef'
            B1AfterL ef' -> B1_RL ef'
        ExecAppEnter (ExecAtom _ _ Refl) (LoopBounce ef (ExecAtom _ _ eq) _) -> b1NoLoop ef eq

viewToB1 :: forall {f :: GoI} {a :: Addr} {b :: Addr}. B1View f a b -> Exec (GApp (GAtom AKB) f) a b
viewToB1 (B1_RR ef) = case execIn ef of
    MkIsAddr (TagR u) -> case execOut ef of
        MkIsAddr (TagR u') ->
            ExecAppEnter
                (ExecAtom (MkIsAddr (TagR (TagR (TagR u)))) (MkIsAddr (TagL (TagR u))) Refl)
                (LoopExit ef (ExecAtom (MkIsAddr (TagL (TagR u'))) (MkIsAddr (TagR (TagR (TagR u')))) Refl))
viewToB1 (B1_RL ef) = case execIn ef of
    MkIsAddr (TagR u) -> case execOut ef of
        MkIsAddr (TagL v) ->
            ExecAppEnter
                (ExecAtom (MkIsAddr (TagR (TagR (TagR u)))) (MkIsAddr (TagL (TagR u))) Refl)
                (LoopExit ef (ExecAtom (MkIsAddr (TagL (TagL v))) (MkIsAddr (TagR (TagL (TagR v)))) Refl))
viewToB1 (B1_LR ef) = case execIn ef of
    MkIsAddr (TagL v) -> case execOut ef of
        MkIsAddr (TagR u') ->
            ExecAppEnter
                (ExecAtom (MkIsAddr (TagR (TagL (TagR v)))) (MkIsAddr (TagL (TagL v))) Refl)
                (LoopExit ef (ExecAtom (MkIsAddr (TagL (TagR u'))) (MkIsAddr (TagR (TagR (TagR u')))) Refl))
viewToB1 (B1_LL ef) = case execIn ef of
    MkIsAddr (TagL v) -> case execOut ef of
        MkIsAddr (TagL v') ->
            ExecAppEnter
                (ExecAtom (MkIsAddr (TagR (TagL (TagR v)))) (MkIsAddr (TagL (TagL v))) Refl)
                (LoopExit ef (ExecAtom (MkIsAddr (TagL (TagL v'))) (MkIsAddr (TagR (TagL (TagR v')))) Refl))
viewToB1 (B1_X1 (MkIsAddr w)) =
    ExecAppDirect (ExecAtom (MkIsAddr (TagR (TagL (TagL w)))) (MkIsAddr (TagR (TagR (TagL w)))) Refl)
viewToB1 (B1_X2 (MkIsAddr w)) =
    ExecAppDirect (ExecAtom (MkIsAddr (TagR (TagR (TagL w)))) (MkIsAddr (TagR (TagL (TagL w)))) Refl)

-- | Active component state in a flat three-party trajectory for @B f g x = f (g x)@.
data BState
    = BS_F Addr
    | BS_G Addr
    | BS_X Addr
    deriving (Eq, Show)

-- | Flat three-party trajectory through @f@, @g@, and @x@ mediating the @B@ law.
type BTrace :: GoI -> GoI -> GoI -> BState -> Addr -> Type
data BTrace f g x st y where
    BEnd :: Exec f a (TagR y) -> BTrace f g x (BS_F a) y
    BFtoG :: Exec f a (TagL v) -> BTrace f g x (BS_G (TagR v)) y -> BTrace f g x (BS_F a) y
    BGtoF :: Exec g b (TagR v) -> BTrace f g x (BS_F (TagL v)) y -> BTrace f g x (BS_G b) y
    BGtoX :: Exec g b (TagL w) -> BTrace f g x (BS_X w) y -> BTrace f g x (BS_G b) y
    BXtoG :: Exec x w w' -> BTrace f g x (BS_G (TagL w')) y -> BTrace f g x (BS_X w) y

-- | First-order snoc prefix for building @Exec (GApp g x)@ from 'BTrace'.
type LoopPrefix :: GoI -> GoI -> Addr -> Addr -> Type
data LoopPrefix g x v w where
    LPStart :: Exec g (TagR v) (TagL w) -> LoopPrefix g x v w
    LPStep :: LoopPrefix g x v w -> Exec x w w1 -> Exec g (TagL w1) (TagL w2) -> LoopPrefix g x v w2

closeLoopPrefix :: forall {g :: GoI} {x :: GoI} {v :: Addr} {w :: Addr} {v' :: Addr}. LoopPrefix g x v w -> ExecLoop g x w v' -> Exec (GApp g x) v v'
closeLoopPrefix (LPStart eg) lp = ExecAppEnter eg lp
closeLoopPrefix (LPStep pre ex eg) lp = closeLoopPrefix pre (LoopBounce ex eg lp)

gxLoopToTrace :: forall {f :: GoI} {g :: GoI} {x :: GoI} {w :: Addr} {v' :: Addr} {y :: Addr}. ExecLoop g x w v' -> BTrace f g x (BS_F (TagL v')) y -> BTrace f g x (BS_X w) y
gxLoopToTrace (LoopExit ex eg) cont = BXtoG ex (BGtoF eg cont)
gxLoopToTrace (LoopBounce ex eg rest) cont = BXtoG ex (BGtoX eg (gxLoopToTrace rest cont))

gxToTrace :: forall {f :: GoI} {g :: GoI} {x :: GoI} {v :: Addr} {v' :: Addr} {y :: Addr}. Exec (GApp g x) v v' -> BTrace f g x (BS_F (TagL v')) y -> BTrace f g x (BS_G (TagR v)) y
gxToTrace (ExecAppDirect eg) cont = BGtoF eg cont
gxToTrace (ExecAppEnter eg lp) cont = BGtoX eg (gxLoopToTrace lp cont)

bRightLoopToTrace :: forall {f :: GoI} {g :: GoI} {x :: GoI} {v :: Addr} {y :: Addr}. ExecLoop f (GApp g x) v y -> BTrace f g x (BS_G (TagR v)) y
bRightLoopToTrace (LoopExit egx ef) = gxToTrace egx (BEnd ef)
bRightLoopToTrace (LoopBounce egx ef rest) = gxToTrace egx (BFtoG ef (bRightLoopToTrace rest))

bRightToTrace :: forall {f :: GoI} {g :: GoI} {x :: GoI} {u :: Addr} {y :: Addr}. Exec (GApp f (GApp g x)) u y -> BTrace f g x (BS_F (TagR u)) y
bRightToTrace (ExecAppDirect ef) = BEnd ef
bRightToTrace (ExecAppEnter ef lp) = BFtoG ef (bRightLoopToTrace lp)

bTraceFromGLoop :: forall {f :: GoI} {g :: GoI} {x :: GoI} {v :: Addr} {w :: Addr} {y :: Addr}. LoopPrefix g x v w -> BTrace f g x (BS_X w) y -> ExecLoop f (GApp g x) v y
bTraceFromGLoop pre (BXtoG ex (BGtoF eg (BEnd ef))) =
    LoopExit (closeLoopPrefix pre (LoopExit ex eg)) ef
bTraceFromGLoop pre (BXtoG ex (BGtoF eg (BFtoG ef tr))) =
    LoopBounce (closeLoopPrefix pre (LoopExit ex eg)) ef (bTraceFromG tr)
bTraceFromGLoop pre (BXtoG ex (BGtoX eg tr)) =
    bTraceFromGLoop (LPStep pre ex eg) tr

bTraceFromG :: forall {f :: GoI} {g :: GoI} {x :: GoI} {v :: Addr} {y :: Addr}. BTrace f g x (BS_G (TagR v)) y -> ExecLoop f (GApp g x) v y
bTraceFromG (BGtoF eg (BEnd ef)) = LoopExit (ExecAppDirect eg) ef
bTraceFromG (BGtoF eg (BFtoG ef tr)) = LoopBounce (ExecAppDirect eg) ef (bTraceFromG tr)
bTraceFromG (BGtoX eg tr) = bTraceFromGLoop (LPStart eg) tr

bTraceToRight :: forall {f :: GoI} {g :: GoI} {x :: GoI} {u :: Addr} {y :: Addr}. BTrace f g x (BS_F (TagR u)) y -> Exec (GApp f (GApp g x)) u y
bTraceToRight (BEnd ef) = ExecAppDirect ef
bTraceToRight (BFtoG ef tr) = ExecAppEnter ef (bTraceFromG tr)

-- | First-order exit continuation for @B2 = GApp (GApp (GAtom AKB) f) g@.
type B2Cont :: GoI -> GoI -> GoI -> Addr -> Addr -> Type
data B2Cont f g x out y where
    B2OutDone :: B2Cont f g x (TagR y) y
    B2OutToX :: BTrace f g x (BS_X w) y -> B2Cont f g x (TagL w) y

b2LoopToTrace ::
    forall {f :: GoI} {g :: GoI} {x :: GoI} {b :: Addr} {out :: Addr} {y :: Addr}.
    ExecLoop (GApp (GAtom AKB) f) g b out ->
    B2Cont f g x out y ->
    BTrace f g x (BS_G b) y
b2LoopToTrace (LoopExit eg eb1) cont = case b1ToView eb1 of
    B1_X1 _ -> case cont of
        B2OutToX tr -> BGtoX eg tr
    B1_LR ef -> case cont of
        B2OutDone -> BGtoF eg (BEnd ef)
b2LoopToTrace (LoopBounce eg eb1 rest) cont = case b1ToView eb1 of
    B1_LL ef -> BGtoF eg (BFtoG ef (b2LoopToTrace rest cont))

b2ExecToTraceR ::
    forall {f :: GoI} {g :: GoI} {x :: GoI} {u :: Addr} {out :: Addr} {y :: Addr}.
    Exec (GApp (GApp (GAtom AKB) f) g) (TagR u) out ->
    B2Cont f g x out y ->
    BTrace f g x (BS_F (TagR u)) y
b2ExecToTraceR (ExecAppDirect eb1) cont = case b1ToView eb1 of
    B1_RR ef -> case cont of
        B2OutDone -> BEnd ef
b2ExecToTraceR (ExecAppEnter eb1 lp) cont = case b1ToView eb1 of
    B1_RL ef -> BFtoG ef (b2LoopToTrace lp cont)

b2ExecToTraceL ::
    forall {f :: GoI} {g :: GoI} {x :: GoI} {w :: Addr} {out :: Addr} {y :: Addr}.
    Exec (GApp (GApp (GAtom AKB) f) g) (TagL w) out ->
    B2Cont f g x out y ->
    BTrace f g x (BS_G (TagL w)) y
b2ExecToTraceL (ExecAppDirect eb1) _ = case b1ToView eb1 of {}
b2ExecToTraceL (ExecAppEnter eb1 lp) cont = case b1ToView eb1 of
    B1_X2 _ -> b2LoopToTrace lp cont

bLeftLoopToTrace :: forall {f :: GoI} {g :: GoI} {x :: GoI} {w :: Addr} {y :: Addr}. ExecLoop (GApp (GApp (GAtom AKB) f) g) x w y -> BTrace f g x (BS_X w) y
bLeftLoopToTrace (LoopExit ex eb2) = BXtoG ex (b2ExecToTraceL eb2 B2OutDone)
bLeftLoopToTrace (LoopBounce ex eb2 rest) = BXtoG ex (b2ExecToTraceL eb2 (B2OutToX (bLeftLoopToTrace rest)))

bLeftToTrace :: forall {f :: GoI} {g :: GoI} {x :: GoI} {u :: Addr} {y :: Addr}. Exec (GApp (GApp (GApp (GAtom AKB) f) g) x) u y -> BTrace f g x (BS_F (TagR u)) y
bLeftToTrace (ExecAppDirect eb2) = b2ExecToTraceR eb2 B2OutDone
bLeftToTrace (ExecAppEnter eb2 lp) = b2ExecToTraceR eb2 (B2OutToX (bLeftLoopToTrace lp))

-- | First-order snoc prefix for building @Exec (GApp (GApp (GAtom AKB) f) g)@ from 'BTrace'.
type B2Prefix :: GoI -> GoI -> Addr -> Addr -> Type
data B2Prefix f g a b where
    B2P_FromF :: Exec f (TagR u) (TagL v) -> B2Prefix f g (TagR u) (TagR v)
    B2P_FromX :: IsAddr w -> B2Prefix f g (TagL w) (TagL w)
    B2P_Step :: B2Prefix f g a b0 -> Exec g b0 (TagR v) -> Exec f (TagL v) (TagL v') -> B2Prefix f g a (TagR v')

closeB2Prefix ::
    forall {f :: GoI} {g :: GoI} {a :: Addr} {b :: Addr} {out :: Addr}.
    B2Prefix f g a b ->
    ExecLoop (GApp (GAtom AKB) f) g b out ->
    Exec (GApp (GApp (GAtom AKB) f) g) a out
closeB2Prefix (B2P_FromF ef) lp = ExecAppEnter (viewToB1 (B1_RL ef)) lp
closeB2Prefix (B2P_FromX iw) lp = ExecAppEnter (viewToB1 (B1_X2 iw)) lp
closeB2Prefix (B2P_Step pre eg ef) lp = closeB2Prefix pre (LoopBounce eg (viewToB1 (B1_LL ef)) lp)

bTraceBuildB2R ::
    forall {f :: GoI} {g :: GoI} {x :: GoI} {u :: Addr} {b :: Addr} {y :: Addr}.
    B2Prefix f g (TagR u) b ->
    BTrace f g x (BS_G b) y ->
    Exec (GApp (GApp (GApp (GAtom AKB) f) g) x) u y
bTraceBuildB2R pre (BGtoF eg (BEnd ef)) =
    ExecAppDirect (closeB2Prefix pre (LoopExit eg (viewToB1 (B1_LR ef))))
bTraceBuildB2R pre (BGtoF eg (BFtoG ef tr)) =
    bTraceBuildB2R (B2P_Step pre eg ef) tr
bTraceBuildB2R pre (BGtoX eg tr) =
    ExecAppEnter
        (closeB2Prefix pre (LoopExit eg (viewToB1 (B1_X1 (unTagLIs (execOut eg))))))
        (bTraceToLeftLoop tr)

bTraceBuildB2L ::
    forall {f :: GoI} {g :: GoI} {x :: GoI} {w0 :: Addr} {w :: Addr} {b :: Addr} {y :: Addr}.
    Exec x w0 w ->
    B2Prefix f g (TagL w) b ->
    BTrace f g x (BS_G b) y ->
    ExecLoop (GApp (GApp (GAtom AKB) f) g) x w0 y
bTraceBuildB2L ex pre (BGtoF eg (BEnd ef)) =
    LoopExit ex (closeB2Prefix pre (LoopExit eg (viewToB1 (B1_LR ef))))
bTraceBuildB2L ex pre (BGtoF eg (BFtoG ef tr)) =
    bTraceBuildB2L ex (B2P_Step pre eg ef) tr
bTraceBuildB2L ex pre (BGtoX eg tr) =
    LoopBounce
        ex
        (closeB2Prefix pre (LoopExit eg (viewToB1 (B1_X1 (unTagLIs (execOut eg))))))
        (bTraceToLeftLoop tr)

bTraceToLeftLoop :: forall {f :: GoI} {g :: GoI} {x :: GoI} {w :: Addr} {y :: Addr}. BTrace f g x (BS_X w) y -> ExecLoop (GApp (GApp (GAtom AKB) f) g) x w y
bTraceToLeftLoop (BXtoG ex tr) = bTraceBuildB2L ex (B2P_FromX (execOut ex)) tr

bTraceToLeft :: forall {f :: GoI} {g :: GoI} {x :: GoI} {u :: Addr} {y :: Addr}. BTrace f g x (BS_F (TagR u)) y -> Exec (GApp (GApp (GApp (GAtom AKB) f) g) x) u y
bTraceToLeft (BEnd ef) = ExecAppDirect (ExecAppDirect (viewToB1 (B1_RR ef)))
bTraceToLeft (BFtoG ef tr) = bTraceBuildB2R (B2P_FromF ef) tr

-- | Composition law @B f g x = f (g x)@ in the GoI partial-injection algebra.
goiBLaw :: foreach (f :: GoI) (g :: GoI) (x :: GoI) -> GoIEqv (GApp (GApp (GApp (GAtom AKB) f) g) x) (GApp f (GApp g x))
goiBLaw _ _ _ = MkGoIEqv (\ex -> bTraceToRight (bLeftToTrace ex)) (\ex -> bTraceToLeft (bRightToTrace ex))

-- ---- Exchange law: GApp (GApp (GApp (GAtom AKC) f) x) y == GApp (GApp f y) x

-- | First-order inversion of @evalC (TagL v) = Just (TagR b)@.
type C1After :: GoI -> Addr -> Addr -> Type
data C1After f src b where
    C1AfterRR :: Exec f src (TagR (TagR u')) -> C1After f src (TagR (TagR u'))
    C1AfterRL :: Exec f src (TagR (TagL v')) -> C1After f src (TagL v')
    C1AfterL :: Exec f src (TagL w') -> C1After f src (TagR (TagL w'))

c1After ::
    forall {f :: GoI} {src :: Addr} {v :: Addr} {b :: Addr}.
    Exec f src v ->
    evalC (TagL v) :~: Just (TagR b) ->
    C1After f src b
c1After ef eq = case execOut ef of
    MkIsAddr (Base _) -> case eq of {}
    MkIsAddr (TagL _) -> case eq of
        Refl -> C1AfterL ef
    MkIsAddr (TagR (Base _)) -> case eq of {}
    MkIsAddr (TagR (TagR _)) -> case eq of
        Refl -> C1AfterRR ef
    MkIsAddr (TagR (TagL _)) -> case eq of
        Refl -> C1AfterRL ef

c1NoLoop :: forall {f :: GoI} {src :: Addr} {v :: Addr} {u :: Addr} {r :: Type}. Exec f src v -> evalC (TagL v) :~: Just (TagL u) -> r
c1NoLoop ef eq = case execOut ef of
    MkIsAddr (Base _) -> case eq of {}
    MkIsAddr (TagL _) -> case eq of {}
    MkIsAddr (TagR (Base _)) -> case eq of {}
    MkIsAddr (TagR (TagR _)) -> case eq of {}
    MkIsAddr (TagR (TagL _)) -> case eq of {}

-- | Three-slot classification for a two-argument GoI circuit @h :: a -> b -> c@.
data CSlot
    = CS_Res Addr
    | CS_X Addr
    | CS_Y Addr
    deriving (Eq, Show)

-- | One step of a two-argument circuit @h@ indexed by its three ports (@Res@, @X@, @Y@).
type CEdge :: GoI -> CSlot -> CSlot -> Type
data CEdge h p q where
    CE_RR :: Exec h (TagR (TagR u)) (TagR (TagR u')) -> CEdge h (CS_Res u) (CS_Res u')
    CE_RX :: Exec h (TagR (TagR u)) (TagR (TagL v)) -> CEdge h (CS_Res u) (CS_X v)
    CE_RY :: Exec h (TagR (TagR u)) (TagL w) -> CEdge h (CS_Res u) (CS_Y w)
    CE_XR :: Exec h (TagR (TagL v)) (TagR (TagR u')) -> CEdge h (CS_X v) (CS_Res u')
    CE_XX :: Exec h (TagR (TagL v)) (TagR (TagL v')) -> CEdge h (CS_X v) (CS_X v')
    CE_XY :: Exec h (TagR (TagL v)) (TagL w) -> CEdge h (CS_X v) (CS_Y w)
    CE_YR :: Exec h (TagL w) (TagR (TagR u')) -> CEdge h (CS_Y w) (CS_Res u')
    CE_YX :: Exec h (TagL w) (TagR (TagL v)) -> CEdge h (CS_Y w) (CS_X v)
    CE_YY :: Exec h (TagL w) (TagL w') -> CEdge h (CS_Y w) (CS_Y w')

-- | Symmetric three-party trajectory for @GApp (GApp h y) x@.
type CTrace :: GoI -> GoI -> GoI -> CSlot -> Addr -> Type
data CTrace h x y p r where
    CT_End :: CEdge h p (CS_Res r) -> CTrace h x y p r
    CT_X :: CEdge h p (CS_X v) -> Exec x v v' -> CTrace h x y (CS_X v') r -> CTrace h x y p r
    CT_Y :: CEdge h p (CS_Y w) -> Exec y w w' -> CTrace h x y (CS_Y w') r -> CTrace h x y p r

-- | First-order exit continuation for the inner application @GApp h y@.
type CInnerCont :: GoI -> GoI -> GoI -> Addr -> Addr -> Type
data CInnerCont h x y out r where
    CI_Done :: CInnerCont h x y (TagR r) r
    CI_ToX :: Exec x v v' -> CTrace h x y (CS_X v') r -> CInnerCont h x y (TagL v) r

-- | Direct conversion of @ExecLoop h y w out@ given an incoming @CEdge h p (CS_Y w)@.
cLoopWithEdge ::
    forall {h :: GoI} {x :: GoI} {y :: GoI} {p :: CSlot} {w :: Addr} {out :: Addr} {r :: Addr}.
    CEdge h p (CS_Y w) ->
    ExecLoop h y w out ->
    CInnerCont h x y out r ->
    CTrace h x y p r
cLoopWithEdge edge (LoopExit ey eh) cont = case cont of
    CI_Done -> CT_Y edge ey (CT_End (CE_YR eh))
    CI_ToX ex tr -> CT_Y edge ey (CT_X (CE_YX eh) ex tr)
cLoopWithEdge edge (LoopBounce ey eh rest) cont =
    CT_Y edge ey (cLoopWithEdge (CE_YY eh) rest cont)

cInnerToTraceR ::
    forall {h :: GoI} {x :: GoI} {y :: GoI} {u :: Addr} {out :: Addr} {r :: Addr}.
    Exec (GApp h y) (TagR u) out ->
    CInnerCont h x y out r ->
    CTrace h x y (CS_Res u) r
cInnerToTraceR (ExecAppDirect eh) cont = case cont of
    CI_Done -> CT_End (CE_RR eh)
    CI_ToX ex tr -> CT_X (CE_RX eh) ex tr
cInnerToTraceR (ExecAppEnter eh lp) cont = cLoopWithEdge (CE_RY eh) lp cont

cInnerToTraceX ::
    forall {h :: GoI} {x :: GoI} {y :: GoI} {v :: Addr} {out :: Addr} {r :: Addr}.
    Exec (GApp h y) (TagL v) out ->
    CInnerCont h x y out r ->
    CTrace h x y (CS_X v) r
cInnerToTraceX (ExecAppDirect eh) cont = case cont of
    CI_Done -> CT_End (CE_XR eh)
    CI_ToX ex tr -> CT_X (CE_XX eh) ex tr
cInnerToTraceX (ExecAppEnter eh lp) cont = cLoopWithEdge (CE_XY eh) lp cont

cOuterLoopToTrace ::
    forall {h :: GoI} {x :: GoI} {y :: GoI} {v :: Addr} {r :: Addr}.
    ExecLoop (GApp h y) x v r ->
    CInnerCont h x y (TagL v) r
cOuterLoopToTrace (LoopExit ex ehy) = CI_ToX ex (cInnerToTraceX ehy CI_Done)
cOuterLoopToTrace (LoopBounce ex ehy rest) = CI_ToX ex (cInnerToTraceX ehy (cOuterLoopToTrace rest))

nestedToCTrace :: forall {h :: GoI} {x :: GoI} {y :: GoI} {u :: Addr} {r :: Addr}. Exec (GApp (GApp h y) x) u r -> CTrace h x y (CS_Res u) r
nestedToCTrace (ExecAppDirect ehy) = cInnerToTraceR ehy CI_Done
nestedToCTrace (ExecAppEnter ehy lp) = cInnerToTraceR ehy (cOuterLoopToTrace lp)

-- | First-order snoc prefix for building @Exec (GApp h y)@ from 'CTrace'.
type CInnerPrefix :: GoI -> GoI -> Addr -> Addr -> Type
data CInnerPrefix h y a w where
    CIP_Start :: Exec h (TagR a) (TagL w) -> CInnerPrefix h y a w
    CIP_Step :: CInnerPrefix h y a w0 -> Exec y w0 w1 -> Exec h (TagL w1) (TagL w2) -> CInnerPrefix h y a w2

closeCInnerPrefix ::
    forall {h :: GoI} {y :: GoI} {a :: Addr} {w :: Addr} {out :: Addr}.
    CInnerPrefix h y a w ->
    ExecLoop h y w out ->
    Exec (GApp h y) a out
closeCInnerPrefix (CIP_Start eh) lp = ExecAppEnter eh lp
closeCInnerPrefix (CIP_Step pre ey eh) lp = closeCInnerPrefix pre (LoopBounce ey eh lp)

cTraceBuildInnerR ::
    forall {h :: GoI} {x :: GoI} {y :: GoI} {u :: Addr} {w :: Addr} {w' :: Addr} {r :: Addr}.
    CInnerPrefix h y (TagR u) w ->
    Exec y w w' ->
    CTrace h x y (CS_Y w') r ->
    Exec (GApp (GApp h y) x) u r
cTraceBuildInnerR pre ey (CT_End (CE_YR eh)) =
    ExecAppDirect (closeCInnerPrefix pre (LoopExit ey eh))
cTraceBuildInnerR pre ey (CT_X (CE_YX eh) ex tr) =
    ExecAppEnter (closeCInnerPrefix pre (LoopExit ey eh)) (cTraceToNestedLoop ex tr)
cTraceBuildInnerR pre ey (CT_Y (CE_YY eh) ey2 tr) =
    cTraceBuildInnerR (CIP_Step pre ey eh) ey2 tr

cTraceBuildInnerX ::
    forall {h :: GoI} {x :: GoI} {y :: GoI} {v0 :: Addr} {v :: Addr} {w :: Addr} {w' :: Addr} {r :: Addr}.
    Exec x v0 v ->
    CInnerPrefix h y (TagL v) w ->
    Exec y w w' ->
    CTrace h x y (CS_Y w') r ->
    ExecLoop (GApp h y) x v0 r
cTraceBuildInnerX ex0 pre ey (CT_End (CE_YR eh)) =
    LoopExit ex0 (closeCInnerPrefix pre (LoopExit ey eh))
cTraceBuildInnerX ex0 pre ey (CT_X (CE_YX eh) ex tr) =
    LoopBounce ex0 (closeCInnerPrefix pre (LoopExit ey eh)) (cTraceToNestedLoop ex tr)
cTraceBuildInnerX ex0 pre ey (CT_Y (CE_YY eh) ey2 tr) =
    cTraceBuildInnerX ex0 (CIP_Step pre ey eh) ey2 tr

cTraceToNestedLoop ::
    forall {h :: GoI} {x :: GoI} {y :: GoI} {v0 :: Addr} {v :: Addr} {r :: Addr}.
    Exec x v0 v ->
    CTrace h x y (CS_X v) r ->
    ExecLoop (GApp h y) x v0 r
cTraceToNestedLoop ex0 (CT_End (CE_XR eh)) = LoopExit ex0 (ExecAppDirect eh)
cTraceToNestedLoop ex0 (CT_X (CE_XX eh) ex tr) = LoopBounce ex0 (ExecAppDirect eh) (cTraceToNestedLoop ex tr)
cTraceToNestedLoop ex0 (CT_Y (CE_XY eh) ey tr) = cTraceBuildInnerX ex0 (CIP_Start eh) ey tr

cTraceToNested :: forall {h :: GoI} {x :: GoI} {y :: GoI} {u :: Addr} {r :: Addr}. CTrace h x y (CS_Res u) r -> Exec (GApp (GApp h y) x) u r
cTraceToNested (CT_End (CE_RR eh)) = ExecAppDirect (ExecAppDirect eh)
cTraceToNested (CT_X (CE_RX eh) ex tr) = ExecAppEnter (ExecAppDirect eh) (cTraceToNestedLoop ex tr)
cTraceToNested (CT_Y (CE_RY eh) ey tr) = cTraceBuildInnerR (CIP_Start eh) ey tr

-- ---- Lift and unlift one edge through C1 = GApp (GAtom AKC) f (swapping X and Y)

mkC1RR :: forall {f :: GoI} {u :: Addr} {u' :: Addr}. Exec f (TagR (TagR u)) (TagR (TagR u')) -> Exec (GApp (GAtom AKC) f) (TagR (TagR u)) (TagR (TagR u'))
mkC1RR ef = case execIn ef of
    MkIsAddr (TagR (TagR u)) -> case execOut ef of
        MkIsAddr (TagR (TagR u')) ->
            ExecAppEnter
                (ExecAtom (MkIsAddr (TagR (TagR (TagR u)))) (MkIsAddr (TagL (TagR (TagR u)))) Refl)
                (LoopExit ef (ExecAtom (MkIsAddr (TagL (TagR (TagR u')))) (MkIsAddr (TagR (TagR (TagR u')))) Refl))

mkC1RX :: forall {f :: GoI} {u :: Addr} {v :: Addr}. Exec f (TagR (TagR u)) (TagR (TagL v)) -> Exec (GApp (GAtom AKC) f) (TagR (TagR u)) (TagL v)
mkC1RX ef = case execIn ef of
    MkIsAddr (TagR (TagR u)) -> case execOut ef of
        MkIsAddr (TagR (TagL v)) ->
            ExecAppEnter
                (ExecAtom (MkIsAddr (TagR (TagR (TagR u)))) (MkIsAddr (TagL (TagR (TagR u)))) Refl)
                (LoopExit ef (ExecAtom (MkIsAddr (TagL (TagR (TagL v)))) (MkIsAddr (TagR (TagL v))) Refl))

mkC1RY :: forall {f :: GoI} {u :: Addr} {w :: Addr}. Exec f (TagR (TagR u)) (TagL w) -> Exec (GApp (GAtom AKC) f) (TagR (TagR u)) (TagR (TagL w))
mkC1RY ef = case execIn ef of
    MkIsAddr (TagR (TagR u)) -> case execOut ef of
        MkIsAddr (TagL w) ->
            ExecAppEnter
                (ExecAtom (MkIsAddr (TagR (TagR (TagR u)))) (MkIsAddr (TagL (TagR (TagR u)))) Refl)
                (LoopExit ef (ExecAtom (MkIsAddr (TagL (TagL w))) (MkIsAddr (TagR (TagR (TagL w)))) Refl))

mkC1XR :: forall {f :: GoI} {v :: Addr} {u' :: Addr}. Exec f (TagR (TagL v)) (TagR (TagR u')) -> Exec (GApp (GAtom AKC) f) (TagL v) (TagR (TagR u'))
mkC1XR ef = case execIn ef of
    MkIsAddr (TagR (TagL v)) -> case execOut ef of
        MkIsAddr (TagR (TagR u')) ->
            ExecAppEnter
                (ExecAtom (MkIsAddr (TagR (TagL v))) (MkIsAddr (TagL (TagR (TagL v)))) Refl)
                (LoopExit ef (ExecAtom (MkIsAddr (TagL (TagR (TagR u')))) (MkIsAddr (TagR (TagR (TagR u')))) Refl))

mkC1XX :: forall {f :: GoI} {v :: Addr} {v' :: Addr}. Exec f (TagR (TagL v)) (TagR (TagL v')) -> Exec (GApp (GAtom AKC) f) (TagL v) (TagL v')
mkC1XX ef = case execIn ef of
    MkIsAddr (TagR (TagL v)) -> case execOut ef of
        MkIsAddr (TagR (TagL v')) ->
            ExecAppEnter
                (ExecAtom (MkIsAddr (TagR (TagL v))) (MkIsAddr (TagL (TagR (TagL v)))) Refl)
                (LoopExit ef (ExecAtom (MkIsAddr (TagL (TagR (TagL v')))) (MkIsAddr (TagR (TagL v'))) Refl))

mkC1XY :: forall {f :: GoI} {v :: Addr} {w :: Addr}. Exec f (TagR (TagL v)) (TagL w) -> Exec (GApp (GAtom AKC) f) (TagL v) (TagR (TagL w))
mkC1XY ef = case execIn ef of
    MkIsAddr (TagR (TagL v)) -> case execOut ef of
        MkIsAddr (TagL w) ->
            ExecAppEnter
                (ExecAtom (MkIsAddr (TagR (TagL v))) (MkIsAddr (TagL (TagR (TagL v)))) Refl)
                (LoopExit ef (ExecAtom (MkIsAddr (TagL (TagL w))) (MkIsAddr (TagR (TagR (TagL w)))) Refl))

mkC1YR :: forall {f :: GoI} {w :: Addr} {u' :: Addr}. Exec f (TagL w) (TagR (TagR u')) -> Exec (GApp (GAtom AKC) f) (TagR (TagL w)) (TagR (TagR u'))
mkC1YR ef = case execIn ef of
    MkIsAddr (TagL w) -> case execOut ef of
        MkIsAddr (TagR (TagR u')) ->
            ExecAppEnter
                (ExecAtom (MkIsAddr (TagR (TagR (TagL w)))) (MkIsAddr (TagL (TagL w))) Refl)
                (LoopExit ef (ExecAtom (MkIsAddr (TagL (TagR (TagR u')))) (MkIsAddr (TagR (TagR (TagR u')))) Refl))

mkC1YX :: forall {f :: GoI} {w :: Addr} {v :: Addr}. Exec f (TagL w) (TagR (TagL v)) -> Exec (GApp (GAtom AKC) f) (TagR (TagL w)) (TagL v)
mkC1YX ef = case execIn ef of
    MkIsAddr (TagL w) -> case execOut ef of
        MkIsAddr (TagR (TagL v)) ->
            ExecAppEnter
                (ExecAtom (MkIsAddr (TagR (TagR (TagL w)))) (MkIsAddr (TagL (TagL w))) Refl)
                (LoopExit ef (ExecAtom (MkIsAddr (TagL (TagR (TagL v)))) (MkIsAddr (TagR (TagL v))) Refl))

mkC1YY :: forall {f :: GoI} {w :: Addr} {w' :: Addr}. Exec f (TagL w) (TagL w') -> Exec (GApp (GAtom AKC) f) (TagR (TagL w)) (TagR (TagL w'))
mkC1YY ef = case execIn ef of
    MkIsAddr (TagL w) -> case execOut ef of
        MkIsAddr (TagL w') ->
            ExecAppEnter
                (ExecAtom (MkIsAddr (TagR (TagR (TagL w)))) (MkIsAddr (TagL (TagL w))) Refl)
                (LoopExit ef (ExecAtom (MkIsAddr (TagL (TagL w'))) (MkIsAddr (TagR (TagR (TagL w')))) Refl))

unC1RR :: forall {f :: GoI} {u :: Addr} {u' :: Addr}. Exec (GApp (GAtom AKC) f) (TagR (TagR u)) (TagR (TagR u')) -> Exec f (TagR (TagR u)) (TagR (TagR u'))
unC1RR (ExecAppDirect (ExecAtom _ _ eq)) = case eq of {}
unC1RR (ExecAppEnter (ExecAtom _ _ Refl) (LoopExit ef (ExecAtom _ _ eq))) = case c1After ef eq of
    C1AfterRR ef' -> ef'
unC1RR (ExecAppEnter (ExecAtom _ _ Refl) (LoopBounce ef (ExecAtom _ _ eq) _)) = c1NoLoop ef eq

unC1RX :: forall {f :: GoI} {u :: Addr} {v :: Addr}. Exec (GApp (GAtom AKC) f) (TagR (TagR u)) (TagL v) -> Exec f (TagR (TagR u)) (TagR (TagL v))
unC1RX (ExecAppDirect (ExecAtom _ _ eq)) = case eq of {}
unC1RX (ExecAppEnter (ExecAtom _ _ Refl) (LoopExit ef (ExecAtom _ _ eq))) = case c1After ef eq of
    C1AfterRL ef' -> ef'
unC1RX (ExecAppEnter (ExecAtom _ _ Refl) (LoopBounce ef (ExecAtom _ _ eq) _)) = c1NoLoop ef eq

unC1RY :: forall {f :: GoI} {u :: Addr} {w :: Addr}. Exec (GApp (GAtom AKC) f) (TagR (TagR u)) (TagR (TagL w)) -> Exec f (TagR (TagR u)) (TagL w)
unC1RY (ExecAppDirect (ExecAtom _ _ eq)) = case eq of {}
unC1RY (ExecAppEnter (ExecAtom _ _ Refl) (LoopExit ef (ExecAtom _ _ eq))) = case c1After ef eq of
    C1AfterL ef' -> ef'
unC1RY (ExecAppEnter (ExecAtom _ _ Refl) (LoopBounce ef (ExecAtom _ _ eq) _)) = c1NoLoop ef eq

unC1XR :: forall {f :: GoI} {v :: Addr} {u' :: Addr}. Exec (GApp (GAtom AKC) f) (TagL v) (TagR (TagR u')) -> Exec f (TagR (TagL v)) (TagR (TagR u'))
unC1XR (ExecAppDirect (ExecAtom _ _ eq)) = case eq of {}
unC1XR (ExecAppEnter (ExecAtom _ _ Refl) (LoopExit ef (ExecAtom _ _ eq))) = case c1After ef eq of
    C1AfterRR ef' -> ef'
unC1XR (ExecAppEnter (ExecAtom _ _ Refl) (LoopBounce ef (ExecAtom _ _ eq) _)) = c1NoLoop ef eq

unC1XX :: forall {f :: GoI} {v :: Addr} {v' :: Addr}. Exec (GApp (GAtom AKC) f) (TagL v) (TagL v') -> Exec f (TagR (TagL v)) (TagR (TagL v'))
unC1XX (ExecAppDirect (ExecAtom _ _ eq)) = case eq of {}
unC1XX (ExecAppEnter (ExecAtom _ _ Refl) (LoopExit ef (ExecAtom _ _ eq))) = case c1After ef eq of
    C1AfterRL ef' -> ef'
unC1XX (ExecAppEnter (ExecAtom _ _ Refl) (LoopBounce ef (ExecAtom _ _ eq) _)) = c1NoLoop ef eq

unC1XY :: forall {f :: GoI} {v :: Addr} {w :: Addr}. Exec (GApp (GAtom AKC) f) (TagL v) (TagR (TagL w)) -> Exec f (TagR (TagL v)) (TagL w)
unC1XY (ExecAppDirect (ExecAtom _ _ eq)) = case eq of {}
unC1XY (ExecAppEnter (ExecAtom _ _ Refl) (LoopExit ef (ExecAtom _ _ eq))) = case c1After ef eq of
    C1AfterL ef' -> ef'
unC1XY (ExecAppEnter (ExecAtom _ _ Refl) (LoopBounce ef (ExecAtom _ _ eq) _)) = c1NoLoop ef eq

unC1YR :: forall {f :: GoI} {w :: Addr} {u' :: Addr}. Exec (GApp (GAtom AKC) f) (TagR (TagL w)) (TagR (TagR u')) -> Exec f (TagL w) (TagR (TagR u'))
unC1YR (ExecAppDirect (ExecAtom _ _ eq)) = case eq of {}
unC1YR (ExecAppEnter (ExecAtom _ _ Refl) (LoopExit ef (ExecAtom _ _ eq))) = case c1After ef eq of
    C1AfterRR ef' -> ef'
unC1YR (ExecAppEnter (ExecAtom _ _ Refl) (LoopBounce ef (ExecAtom _ _ eq) _)) = c1NoLoop ef eq

unC1YX :: forall {f :: GoI} {w :: Addr} {v :: Addr}. Exec (GApp (GAtom AKC) f) (TagR (TagL w)) (TagL v) -> Exec f (TagL w) (TagR (TagL v))
unC1YX (ExecAppDirect (ExecAtom _ _ eq)) = case eq of {}
unC1YX (ExecAppEnter (ExecAtom _ _ Refl) (LoopExit ef (ExecAtom _ _ eq))) = case c1After ef eq of
    C1AfterRL ef' -> ef'
unC1YX (ExecAppEnter (ExecAtom _ _ Refl) (LoopBounce ef (ExecAtom _ _ eq) _)) = c1NoLoop ef eq

unC1YY :: forall {f :: GoI} {w :: Addr} {w' :: Addr}. Exec (GApp (GAtom AKC) f) (TagR (TagL w)) (TagR (TagL w')) -> Exec f (TagL w) (TagL w')
unC1YY (ExecAppDirect (ExecAtom _ _ eq)) = case eq of {}
unC1YY (ExecAppEnter (ExecAtom _ _ Refl) (LoopExit ef (ExecAtom _ _ eq))) = case c1After ef eq of
    C1AfterL ef' -> ef'
unC1YY (ExecAppEnter (ExecAtom _ _ Refl) (LoopBounce ef (ExecAtom _ _ eq) _)) = c1NoLoop ef eq

cTraceFlipR :: forall {f :: GoI} {x :: GoI} {y :: GoI} {u :: Addr} {r :: Addr}. CTrace f x y (CS_Res u) r -> CTrace (GApp (GAtom AKC) f) y x (CS_Res u) r
cTraceFlipR (CT_End (CE_RR ef)) = CT_End (CE_RR (mkC1RR ef))
cTraceFlipR (CT_X (CE_RX ef) ex tr) = CT_Y (CE_RY (mkC1RX ef)) ex (cTraceFlipX tr)
cTraceFlipR (CT_Y (CE_RY ef) ey tr) = CT_X (CE_RX (mkC1RY ef)) ey (cTraceFlipY tr)

cTraceFlipX :: forall {f :: GoI} {x :: GoI} {y :: GoI} {v :: Addr} {r :: Addr}. CTrace f x y (CS_X v) r -> CTrace (GApp (GAtom AKC) f) y x (CS_Y v) r
cTraceFlipX (CT_End (CE_XR ef)) = CT_End (CE_YR (mkC1XR ef))
cTraceFlipX (CT_X (CE_XX ef) ex tr) = CT_Y (CE_YY (mkC1XX ef)) ex (cTraceFlipX tr)
cTraceFlipX (CT_Y (CE_XY ef) ey tr) = CT_X (CE_YX (mkC1XY ef)) ey (cTraceFlipY tr)

cTraceFlipY :: forall {f :: GoI} {x :: GoI} {y :: GoI} {w :: Addr} {r :: Addr}. CTrace f x y (CS_Y w) r -> CTrace (GApp (GAtom AKC) f) y x (CS_X w) r
cTraceFlipY (CT_End (CE_YR ef)) = CT_End (CE_XR (mkC1YR ef))
cTraceFlipY (CT_X (CE_YX ef) ex tr) = CT_Y (CE_XY (mkC1YX ef)) ex (cTraceFlipX tr)
cTraceFlipY (CT_Y (CE_YY ef) ey tr) = CT_X (CE_XX (mkC1YY ef)) ey (cTraceFlipY tr)

cTraceUnflipR :: forall {f :: GoI} {x :: GoI} {y :: GoI} {u :: Addr} {r :: Addr}. CTrace (GApp (GAtom AKC) f) y x (CS_Res u) r -> CTrace f x y (CS_Res u) r
cTraceUnflipR (CT_End (CE_RR ef)) = CT_End (CE_RR (unC1RR ef))
cTraceUnflipR (CT_X (CE_RX ef) ey tr) = CT_Y (CE_RY (unC1RY ef)) ey (cTraceUnflipX tr)
cTraceUnflipR (CT_Y (CE_RY ef) ex tr) = CT_X (CE_RX (unC1RX ef)) ex (cTraceUnflipY tr)

cTraceUnflipX :: forall {f :: GoI} {x :: GoI} {y :: GoI} {w :: Addr} {r :: Addr}. CTrace (GApp (GAtom AKC) f) y x (CS_X w) r -> CTrace f x y (CS_Y w) r
cTraceUnflipX (CT_End (CE_XR ef)) = CT_End (CE_YR (unC1YR ef))
cTraceUnflipX (CT_X (CE_XX ef) ey tr) = CT_Y (CE_YY (unC1YY ef)) ey (cTraceUnflipX tr)
cTraceUnflipX (CT_Y (CE_XY ef) ex tr) = CT_X (CE_YX (unC1YX ef)) ex (cTraceUnflipY tr)

cTraceUnflipY :: forall {f :: GoI} {x :: GoI} {y :: GoI} {v :: Addr} {r :: Addr}. CTrace (GApp (GAtom AKC) f) y x (CS_Y v) r -> CTrace f x y (CS_X v) r
cTraceUnflipY (CT_End (CE_YR ef)) = CT_End (CE_XR (unC1XR ef))
cTraceUnflipY (CT_X (CE_YX ef) ey tr) = CT_Y (CE_XY (unC1XY ef)) ey (cTraceUnflipX tr)
cTraceUnflipY (CT_Y (CE_YY ef) ex tr) = CT_X (CE_XX (unC1XX ef)) ex (cTraceUnflipY tr)

-- | Exchange law @C f x y = f y x@ in the GoI partial-injection algebra.
goiCLaw :: foreach (f :: GoI) (x :: GoI) (y :: GoI) -> GoIEqv (GApp (GApp (GApp (GAtom AKC) f) x) y) (GApp (GApp f y) x)
goiCLaw _ _ _ =
    MkGoIEqv
        (\ex -> cTraceToNested (cTraceUnflipR (nestedToCTrace ex)))
        (\ex -> cTraceToNested (cTraceFlipR (nestedToCTrace ex)))

-- | The Abramsky-Haghverdi-Scott linear combinatory algebra of GoI partial injections.
goiIsLinearCA :: IsLinearCA GoI GApp (GAtom AKB) (GAtom AKC) (GAtom AKI) GoIEqv
goiIsLinearCA =
    MkIsLinearCA
        { lcaApply = \x y -> Reveal (GApp x y) Refl
        , lcaRefl = \_ -> goiEqvRefl
        , lcaSym = \_ -> goiEqvSym
        , lcaTrans = goiEqvTrans
        , lcaAppL = \_ -> goiEqvAppL
        , lcaAppR = \_ -> goiEqvAppR
        , lcaB = goiBLaw
        , lcaC = goiCLaw
        , lcaI = goiILaw
        }

-- ---------------------------------------------------------------------------
-- Execution Formula partial sums and equivalence with Exec
-- ---------------------------------------------------------------------------

-- | Monotonicity of 'execPartialSum' under one extra step of fuel.
execPartialSumMono ::
    foreach (k :: Nat) (e :: GoI) (x :: Addr) (y :: Addr) ->
    execPartialSum k e x :~: Just y ->
    execPartialSum (Succ k) e x :~: Just y
execPartialSumMono Zero _ _ _ eq = case eq of {}
execPartialSumMono (Succ _) (GAtom _) _ _ eq = eq
execPartialSumMono (Succ k) (GApp f g) x y eq = case execPartialSum k f (TagR x) of
    Nothing -> case eq of {}
    Just (Base _) -> case eq of {}
    Just (TagR y0) -> case execPartialSumMono k f (TagR x) (TagR y0) Refl of
        Refl -> eq
    Just (TagL u) -> case execPartialSumMono k f (TagR x) (TagL u) Refl of
        Refl -> execPartialLoopMono k f g u y eq

-- | Monotonicity of 'execPartialLoop' under one extra step of fuel.
execPartialLoopMono ::
    foreach (k :: Nat) (f :: GoI) (g :: GoI) (u :: Addr) (y :: Addr) ->
    execPartialLoop k f g u :~: Just y ->
    execPartialLoop (Succ k) f g u :~: Just y
execPartialLoopMono Zero _ _ _ _ eq = case eq of {}
execPartialLoopMono (Succ k) f g u y eq = case execPartialSum k g u of
    Nothing -> case eq of {}
    Just v -> case execPartialSumMono k g u v Refl of
        Refl -> case execPartialSum k f (TagL v) of
            Nothing -> case eq of {}
            Just (Base _) -> case eq of {}
            Just (TagR y0) -> case execPartialSumMono k f (TagL v) (TagR y0) Refl of
                Refl -> eq
            Just (TagL u') -> case execPartialSumMono k f (TagL v) (TagL u') Refl of
                Refl -> execPartialLoopMono k f g u' y eq

-- | Helper: @LE m (maxNat m n)@.
leMaxL :: foreach (m :: Nat) (n :: Nat) -> LE m (maxNat m n)
leMaxL Zero _ = LEZero
leMaxL (Succ m) Zero = leRefl (Succ m)
leMaxL (Succ m) (Succ n) = LESucc (leMaxL m n)

-- | Helper: @LE n (maxNat m n)@.
leMaxR :: foreach (m :: Nat) (n :: Nat) -> LE n (maxNat m n)
leMaxR Zero n = leRefl n
leMaxR (Succ _) Zero = LEZero
leMaxR (Succ m) (Succ n) = LESucc (leMaxR m n)

-- | Soundness of 'execPartialSum': any partial-sum hit belongs to 'Exec'.
execPartialSumSound ::
    foreach (k :: Nat) (e :: GoI) (x :: Addr) (y :: Addr) ->
    execPartialSum k e x :~: Just y ->
    Exec e x y
execPartialSumSound Zero _ _ _ eq = case eq of {}
execPartialSumSound (Succ _) (GAtom _) x y eq = ExecAtom (MkIsAddr x) (MkIsAddr y) eq
execPartialSumSound (Succ k) (GApp f g) x y eq = case execPartialSum k f (TagR x) of
    Nothing -> case eq of {}
    Just (Base _) -> case eq of {}
    Just (TagR y0) -> case eq of
        Refl -> ExecAppDirect (execPartialSumSound k f (TagR x) (TagR y0) Refl)
    Just (TagL u) ->
        ExecAppEnter
            (execPartialSumSound k f (TagR x) (TagL u) Refl)
            (execPartialLoopSound k f g u y eq)

-- | Soundness of 'execPartialLoop'.
execPartialLoopSound ::
    foreach (k :: Nat) (f :: GoI) (g :: GoI) (u :: Addr) (y :: Addr) ->
    execPartialLoop k f g u :~: Just y ->
    ExecLoop f g u y
execPartialLoopSound Zero _ _ _ _ eq = case eq of {}
execPartialLoopSound (Succ k) f g u y eq = case execPartialSum k g u of
    Nothing -> case eq of {}
    Just v -> case execPartialSum k f (TagL v) of
        Nothing -> case eq of {}
        Just (Base _) -> case eq of {}
        Just (TagR y0) -> case eq of
            Refl ->
                LoopExit
                    (execPartialSumSound k g u v Refl)
                    (execPartialSumSound k f (TagL v) (TagR y0) Refl)
        Just (TagL u') ->
            LoopBounce
                (execPartialSumSound k g u v Refl)
                (execPartialSumSound k f (TagL v) (TagL u') Refl)
                (execPartialLoopSound k f g u' y eq)

-- | Existential fuel witness showing that 'execPartialSum' converges to @Just y@.
type ExFuel :: GoI -> Addr -> Addr -> Type
data ExFuel e x y where
    MkExFuel :: IsNat k -> execPartialSum k e x :~: Just y -> ExFuel e x y

type ExLoopFuel :: GoI -> GoI -> Addr -> Addr -> Type
data ExLoopFuel f g u y where
    MkExLoopFuel :: IsNat k -> execPartialLoop k f g u :~: Just y -> ExLoopFuel f g u y

-- | Monotonicity of 'execPartialSum' by adding extra fuel @d@.
execPartialSumPlus ::
    foreach (d :: Nat) (k :: Nat) (e :: GoI) (x :: Addr) (y :: Addr) ->
    execPartialSum k e x :~: Just y ->
    execPartialSum (plus d k) e x :~: Just y
execPartialSumPlus Zero _ _ _ _ eq = eq
execPartialSumPlus (Succ d) k e x y eq =
    execPartialSumMono (plus d k) e x y (execPartialSumPlus d k e x y eq)

-- | Monotonicity of 'execPartialLoop' by adding extra fuel @d@.
execPartialLoopPlus ::
    foreach (d :: Nat) (k :: Nat) (f :: GoI) (g :: GoI) (u :: Addr) (y :: Addr) ->
    execPartialLoop k f g u :~: Just y ->
    execPartialLoop (plus d k) f g u :~: Just y
execPartialLoopPlus Zero _ _ _ _ _ eq = eq
execPartialLoopPlus (Succ d) k f g u y eq =
    execPartialLoopMono (plus d k) f g u y (execPartialLoopPlus d k f g u y eq)

-- | Witness @LE a b@ as an explicit additive difference @plus d a :~: b@.
type DiffLE :: Nat -> Nat -> Type
data DiffLE a b where
    MkDiffLE :: IsNat d -> plus d a :~: b -> DiffLE a b

leToDiff :: foreach (a :: Nat) (b :: Nat) -> LE a b -> DiffLE a b
leToDiff Zero b LEZero = MkDiffLE (MkIsNat b) (plusZero b)
leToDiff (Succ a) (Succ b) (LESucc le) = case leToDiff a b le of
    MkDiffLE (MkIsNat d) eq -> MkDiffLE (MkIsNat d) (trans (plusSucc d a) (congSuccEq eq))
  where
    congSuccEq :: forall {m :: Nat} {n :: Nat}. m :~: n -> Succ m :~: Succ n
    congSuccEq Refl = Refl

-- | Monotonicity of 'execPartialSum' for any @k1 <= k2@.
execPartialSumMonoLe ::
    foreach (k1 :: Nat) (k2 :: Nat) (e :: GoI) (x :: Addr) (y :: Addr) ->
    LE k1 k2 ->
    execPartialSum k1 e x :~: Just y ->
    execPartialSum k2 e x :~: Just y
execPartialSumMonoLe k1 k2 e x y le eq = case leToDiff k1 k2 le of
    MkDiffLE (MkIsNat d) Refl -> execPartialSumPlus d k1 e x y eq

execPartialLoopLe ::
    foreach (k1 :: Nat) (k2 :: Nat) (f :: GoI) (g :: GoI) (u :: Addr) (y :: Addr) ->
    LE k1 k2 ->
    execPartialLoop k1 f g u :~: Just y ->
    execPartialLoop k2 f g u :~: Just y
execPartialLoopLe k1 k2 f g u y le eq = case leToDiff k1 k2 le of
    MkDiffLE (MkIsNat d) Refl -> execPartialLoopPlus d k1 f g u y eq

execLoopToPartialSum ::
    foreach (f :: GoI) (g :: GoI) ->
    forall {u :: Addr} {y :: Addr}.
    ExecLoop f g u y ->
    ExLoopFuel f g u y
execLoopToPartialSum f g (LoopExit eg ef) = case execToPartialSum g eg of
    MkExFuel (MkIsNat kg) eqg -> case execToPartialSum f ef of
        MkExFuel (MkIsNat kf) eqf ->
            let k = maxNat kg kf
             in case execOut eg of
                    MkIsAddr v -> case execOut ef of
                        MkIsAddr (TagR y) ->
                            case execIn eg of
                                MkIsAddr u ->
                                    case execPartialSumMonoLe kg k g u v (leMaxL kg kf) eqg of
                                        Refl -> case execPartialSumMonoLe kf k f (TagL v) (TagR y) (leMaxR kg kf) eqf of
                                            Refl -> MkExLoopFuel (MkIsNat (Succ k)) Refl
execLoopToPartialSum f g (LoopBounce eg ef rest) = case execToPartialSum g eg of
    MkExFuel (MkIsNat kg) eqg -> case execToPartialSum f ef of
        MkExFuel (MkIsNat kf) eqf -> case execLoopToPartialSum f g rest of
            MkExLoopFuel (MkIsNat kr) eqr ->
                let k1 = maxNat kg kf
                    k = maxNat k1 kr
                 in case execIn eg of
                        MkIsAddr u -> case execOut eg of
                            MkIsAddr v -> case execOut ef of
                                MkIsAddr (TagL u') -> case execLoopOut rest of
                                    MkIsAddr y ->
                                        case execPartialSumMonoLe kg k g u v (leTrans (leMaxL kg kf) (leMaxL k1 kr)) eqg of
                                            Refl -> case execPartialSumMonoLe kf k f (TagL v) (TagL u') (leTrans (leMaxR kg kf) (leMaxL k1 kr)) eqf of
                                                Refl -> case execPartialLoopLe kr k f g u' y (leMaxR k1 kr) eqr of
                                                    Refl -> MkExLoopFuel (MkIsNat (Succ k)) Refl

-- | Completeness of 'execPartialSum': every 'Exec' derivation converges at some finite fuel.
execToPartialSum ::
    foreach (e :: GoI) ->
    forall {x :: Addr} {y :: Addr}.
    Exec e x y ->
    ExFuel e x y
execToPartialSum (GAtom _) (ExecAtom _ _ eq) = MkExFuel (MkIsNat (Succ Zero)) eq
execToPartialSum (GApp f _) (ExecAppDirect ef) = case execToPartialSum f ef of
    MkExFuel (MkIsNat kf) eqf -> case eqf of
        Refl -> MkExFuel (MkIsNat (Succ kf)) Refl
execToPartialSum (GApp f g) (ExecAppEnter ef lp) = case execToPartialSum f ef of
    MkExFuel (MkIsNat kf) eqf -> case execLoopToPartialSum f g lp of
        MkExLoopFuel (MkIsNat kl) eql ->
            let k = maxNat kf kl
             in case execIn ef of
                    MkIsAddr (TagR x) -> case execOut ef of
                        MkIsAddr (TagL u) -> case execLoopOut lp of
                            MkIsAddr y ->
                                case execPartialSumMonoLe kf k f (TagR x) (TagL u) (leMaxL kf kl) eqf of
                                    Refl -> case execPartialLoopLe kl k f g u y (leMaxR kf kl) eql of
                                        Refl -> MkExFuel (MkIsNat (Succ k)) Refl

-- ---------------------------------------------------------------------------
-- Static GoINet single-token machine soundness and completeness
-- ---------------------------------------------------------------------------

-- | Exact loop correspondence for a single static cut @(f, g)@ at @1 + 4n@ hops.
cutLoopMatches ::
    foreach (n :: Nat) (f :: AtomKind) (g :: AtomKind) (u :: Addr) ->
    stepResultToMaybe
        ( runNodes
            (Succ (mul4 n))
            ( MkNetNode PLRoot (NKApp (Succ Zero) (Succ (Succ Zero)))
                : MkNetNode (PLFunChild Zero) (NKAtom f)
                : MkNetNode (PLArgChild Zero) (NKAtom g)
                : []
            )
            (MkGoIToken (Succ (Succ Zero)) DirDown u)
        )
        :~: execCutLoop n f g u
cutLoopMatches Zero _ g u = case evalAtom g u of
    Nothing -> Refl
    Just _ -> Refl
cutLoopMatches (Succ k) f g u = case evalAtom g u of
    Nothing -> Refl
    Just v -> case evalAtom f (TagL v) of
        Nothing -> Refl
        Just (Base _) -> Refl
        Just (TagR _) -> Refl
        Just (TagL u') -> cutLoopMatches k f g u'

{- | Exact @n@-th partial-sum theorem for a single static cut @(f, g)@:
@4 + 4n@ steps of the single-token machine on @compileGoI (GApp (GAtom f) (GAtom g))@
compute 'execCutSum' @n f g x@ verbatim, for every @n@, @f@, @g@, and @x@.
-}
cutTokenMatchesPartialSum ::
    foreach (n :: Nat) (f :: AtomKind) (g :: AtomKind) (x :: Addr) ->
    evalNet (Succ (Succ (Succ (Succ (mul4 n))))) (compileGoI (GApp (GAtom f) (GAtom g))) x :~: execCutSum n f g x
cutTokenMatchesPartialSum n f g x = case evalAtom f (TagR x) of
    Nothing -> Refl
    Just (Base _) -> Refl
    Just (TagR _) -> Refl
    Just (TagL u) -> cutLoopMatches n f g u

-- ---- General static GoINet soundness and completeness for arbitrary nested circuits

-- | Structural well-wiredness invariant tying a static 'NetNode' table at @nid@ to a 'GoI' circuit.
type WellWired :: List NetNode -> Nat -> ParentLink -> GoI -> Type
data WellWired nodes nid pl e where
    WWAtom ::
        IsAtomKind ak ->
        lookupNode nid nodes :~: Just (MkNetNode pl (NKAtom ak)) ->
        WellWired nodes nid pl (GAtom ak)
    WWApp ::
        IsNat fId ->
        IsNat gId ->
        lookupNode nid nodes :~: Just (MkNetNode pl (NKApp fId gId)) ->
        WellWired nodes fId (PLFunChild nid) f ->
        WellWired nodes gId (PLArgChild nid) g ->
        WellWired nodes nid pl (GApp f g)

-- | Extract the root node lookup from a 'WellWired' witness.
wellWiredParent ::
    forall {nodes :: List NetNode} {nid :: Nat} {pl :: ParentLink} {e :: GoI}.
    WellWired nodes nid pl e ->
    IsParentLookup nodes nid pl
wellWiredParent (WWAtom (MkIsAtomKind ak) lk) = MkIsParentLookup (MkIsNodeKind (NKAtom ak)) lk
wellWiredParent (WWApp (MkIsNat fId) (MkIsNat gId) lk _ _) = MkIsParentLookup (MkIsNodeKind (NKApp fId gId)) lk

-- | Existential 'NodeKind' witness proving @lookupNode nid nodes == Just (MkNetNode pl _)@.
type IsParentLookup :: List NetNode -> Nat -> ParentLink -> Type
data IsParentLookup nodes nid pl where
    MkIsParentLookup ::
        IsNodeKind nk ->
        lookupNode nid nodes :~: Just (MkNetNode pl nk) ->
        IsParentLookup nodes nid pl

-- | Right identity for 'appendNodes'.
appendNodesNilR :: foreach (xs :: List NetNode) -> appendNodes xs [] :~: xs
appendNodesNilR [] = Refl
appendNodesNilR (_ : xs) = case appendNodesNilR xs of
    Refl -> Refl

-- | Associativity of 'appendNodes'.
appendNodesAssoc ::
    foreach (xs :: List NetNode) (ys :: List NetNode) (zs :: List NetNode) ->
    appendNodes (appendNodes xs ys) zs :~: appendNodes xs (appendNodes ys zs)
appendNodesAssoc [] _ _ = Refl
appendNodesAssoc (_ : xs) ys zs = case appendNodesAssoc xs ys zs of
    Refl -> Refl

-- | Length of 'appendNodes'.
lenAppendNodes :: foreach (xs :: List NetNode) (ys :: List NetNode) -> lenNodes (appendNodes xs ys) :~: plus (lenNodes xs) (lenNodes ys)
lenAppendNodes [] _ = Refl
lenAppendNodes (_ : xs) ys = case lenAppendNodes xs ys of
    Refl -> Refl

-- | Lookup at the exact head of the right operand of 'appendNodes'.
lookupAppendHead ::
    foreach (pre :: List NetNode) (n :: NetNode) (suf :: List NetNode) ->
    lookupNode (lenNodes pre) (appendNodes pre (n : suf)) :~: Just n
lookupAppendHead [] _ _ = Refl
lookupAppendHead (_ : pre) n suf = lookupAppendHead pre n suf

-- | Result of proving 'compileGoIAt' well-wired in any enclosing prefix/suffix.
type CompileWW :: List NetNode -> Nat -> ParentLink -> GoI -> CompileAcc -> Type
data CompileWW full nid pl e acc where
    MkCompileWW ::
        plus nid (lenNodes nodes) :~: endId ->
        WellWired full nid pl e ->
        CompileWW full nid pl e (MkCompileAcc endId nodes)

compileGoIAtWW ::
    foreach (e :: GoI) (pl :: ParentLink) (pre :: List NetNode) (suf :: List NetNode) ->
    CompileWW
        (appendNodes pre (appendNodes (accNodes (compileGoIAt pl (lenNodes pre) e)) suf))
        (lenNodes pre)
        pl
        e
        (compileGoIAt pl (lenNodes pre) e)
compileGoIAtWW (GAtom ak) pl pre suf =
    MkCompileWW
        (trans (plusSucc (lenNodes pre) Zero) (congSuccEq (plusZero (lenNodes pre))))
        (WWAtom (MkIsAtomKind ak) (lookupAppendHead pre (MkNetNode pl (NKAtom ak)) suf))
  where
    congSuccEq :: forall {m :: Nat} {n :: Nat}. m :~: n -> Succ m :~: Succ n
    congSuccEq Refl = Refl
compileGoIAtWW (GApp f g) pl pre suf =
    let nid = lenNodes pre
     in case compileGoIAt (PLFunChild nid) (Succ nid) f of
            MkCompileAcc gId fNodes ->
                case compileGoIAt (PLArgChild nid) gId g of
                    MkCompileAcc endId gNodes ->
                        let nRoot = MkNetNode pl (NKApp (Succ nid) gId)
                            preF = appendNodes pre (nRoot : [])
                            sufF = appendNodes gNodes suf
                            preG = appendNodes preF fNodes
                            lenPreF :: lenNodes preF :~: Succ nid
                            lenPreF = trans (lenAppendNodes pre (nRoot : [])) (trans (plusSucc nid Zero) (congSuccEq (plusZero nid)))
                            eqFullF ::
                                appendNodes preF (appendNodes fNodes sufF)
                                    :~: appendNodes pre (appendNodes (nRoot : appendNodes fNodes gNodes) suf)
                            eqFullF =
                                trans
                                    (appendNodesAssoc pre (nRoot : []) (appendNodes fNodes (appendNodes gNodes suf)))
                                    (congPre pre (congCons nRoot (sym (appendNodesAssoc fNodes gNodes suf))))
                            eqFullG ::
                                appendNodes preG (appendNodes gNodes suf)
                                    :~: appendNodes preF (appendNodes fNodes sufF)
                            eqFullG = appendNodesAssoc preF fNodes (appendNodes gNodes suf)
                         in case lenPreF of
                                Refl -> case compileGoIAtWW f (PLFunChild nid) preF sufF of
                                    MkCompileWW eqGId wwF ->
                                        let lenPreG :: lenNodes preG :~: gId
                                            lenPreG = trans (lenAppendNodes preF fNodes) eqGId
                                         in case lenPreG of
                                                Refl -> case compileGoIAtWW g (PLArgChild nid) preG suf of
                                                    MkCompileWW eqEndId wwG ->
                                                        case eqFullF of
                                                            Refl -> case eqFullG of
                                                                Refl ->
                                                                    let lenTotal ::
                                                                            plus nid (Succ (lenNodes (appendNodes fNodes gNodes))) :~: endId
                                                                        lenTotal =
                                                                            trans
                                                                                (plusSucc nid (lenNodes (appendNodes fNodes gNodes)))
                                                                                ( trans
                                                                                    (congSuccEq (congPlusR nid (lenAppendNodes fNodes gNodes)))
                                                                                    ( trans
                                                                                        (sym (plusAssoc (Succ nid) (lenNodes fNodes) (lenNodes gNodes)))
                                                                                        (trans (congPlusL (lenNodes gNodes) eqGId) eqEndId)
                                                                                    )
                                                                                )
                                                                     in MkCompileWW
                                                                            lenTotal
                                                                            ( WWApp
                                                                                (MkIsNat (Succ nid))
                                                                                (MkIsNat gId)
                                                                                (lookupAppendHead pre nRoot (appendNodes (appendNodes fNodes gNodes) suf))
                                                                                wwF
                                                                                wwG
                                                                            )
  where
    congSuccEq :: forall {m :: Nat} {n :: Nat}. m :~: n -> Succ m :~: Succ n
    congSuccEq Refl = Refl
    congPre :: foreach (p :: List NetNode) -> forall {a :: List NetNode} {b :: List NetNode}. a :~: b -> appendNodes p a :~: appendNodes p b
    congPre _ Refl = Refl
    congCons :: foreach (hd :: NetNode) -> forall {a :: List NetNode} {b :: List NetNode}. a :~: b -> (hd : a) :~: (hd : b)
    congCons _ Refl = Refl
    congPlusR :: foreach (m :: Nat) -> forall {a :: Nat} {b :: Nat}. a :~: b -> plus m a :~: plus m b
    congPlusR _ Refl = Refl
    congPlusL :: foreach (r :: Nat) -> forall {a :: Nat} {b :: Nat}. a :~: b -> plus a r :~: plus b r
    congPlusL _ Refl = Refl

-- | 'netNodes' of 'accToNet' agrees with 'accNodes'.
netNodesAccToNet :: foreach (acc :: CompileAcc) -> netNodes (accToNet acc) :~: accNodes acc
netNodesAccToNet (MkCompileAcc _ _) = Refl

-- | Every 'GoI' circuit compiles via 'compileGoI' to a 'WellWired' static 'GoINet'.
compileGoIWellWired :: foreach (e :: GoI) -> WellWired (netNodes (compileGoI e)) Zero PLRoot e
compileGoIWellWired e = case compileGoIAtWW e PLRoot [] [] of
    MkCompileWW _ ww -> case appendNodesNilR (accNodes (compileGoIAt PLRoot Zero e)) of
        Refl -> case netNodesAccToNet (compileGoIAt PLRoot Zero e) of
            Refl -> ww

-- | Composition of 'runNodes' across additive step counts when the first segment ends in 'StepMove'.
runNodesAdd ::
    foreach (m :: Nat) (n :: Nat) (nodes :: List NetNode) (tok :: GoIToken) (tok1 :: GoIToken) ->
    runNodes m nodes tok :~: StepMove tok1 ->
    runNodes (plus m n) nodes tok :~: runNodes n nodes tok1
runNodesAdd Zero _ _ _ _ Refl = Refl
runNodesAdd (Succ m) n nodes tok tok1 eq = case stepNodes nodes tok of
    StepMove tok' -> runNodesAdd m n nodes tok' tok1 eq
    StepExit _ -> case eq of {}
    StepStuck -> case eq of {}

-- | Existential step count for a subtree traversal from @(nid, DirDown, x)@ to @(nid, DirUp, y)@.
type ExistsSubtreeSteps :: List NetNode -> Nat -> Addr -> Addr -> Type
data ExistsSubtreeSteps nodes nid x y where
    MkSubtreeSteps ::
        IsNat k ->
        runNodes k nodes (MkGoIToken nid DirDown x) :~: StepMove (MkGoIToken nid DirUp y) ->
        ExistsSubtreeSteps nodes nid x y

type ExistsLoopSteps :: List NetNode -> Nat -> Nat -> Addr -> Addr -> Type
data ExistsLoopSteps nodes appId gId u y where
    MkLoopSteps ::
        IsNat k ->
        runNodes k nodes (MkGoIToken gId DirDown u) :~: StepMove (MkGoIToken appId DirUp y) ->
        ExistsLoopSteps nodes appId gId u y

execLoopToSubtreeSteps ::
    foreach (nodes :: List NetNode) (appId :: Nat) (fId :: Nat) (gId :: Nat) ->
    forall {pl :: ParentLink} {f :: GoI} {g :: GoI} {u :: Addr} {y :: Addr}.
    lookupNode appId nodes :~: Just (MkNetNode pl (NKApp fId gId)) ->
    WellWired nodes fId (PLFunChild appId) f ->
    WellWired nodes gId (PLArgChild appId) g ->
    ExecLoop f g u y ->
    ExistsLoopSteps nodes appId gId u y
execLoopToSubtreeSteps nodes appId fId gId lkApp wwF wwG (LoopExit eg ef) =
    case execToSubtreeSteps nodes gId wwG eg of
        MkSubtreeSteps (MkIsNat kg) eqG -> case execToSubtreeSteps nodes fId wwF ef of
            MkSubtreeSteps (MkIsNat kf) eqF -> case wellWiredParent wwG of
                MkIsParentLookup _ lkG -> case wellWiredParent wwF of
                    MkIsParentLookup _ lkF -> case execIn eg of
                        MkIsAddr u -> case execOut eg of
                            MkIsAddr v -> case execOut ef of
                                MkIsAddr (TagR y) ->
                                    let stepGtoF ::
                                            runNodes (Succ Zero) nodes (MkGoIToken gId DirUp v)
                                                :~: StepMove (MkGoIToken fId DirDown (TagL v))
                                        stepGtoF = case lkG of
                                            Refl -> case lkApp of
                                                Refl -> Refl
                                        stepFtoApp ::
                                            runNodes (Succ Zero) nodes (MkGoIToken fId DirUp (TagR y))
                                                :~: StepMove (MkGoIToken appId DirUp y)
                                        stepFtoApp = case lkF of
                                            Refl -> case lkApp of
                                                Refl -> Refl
                                        eq1 =
                                            trans
                                                (runNodesAdd kg (Succ Zero) nodes (MkGoIToken gId DirDown u) (MkGoIToken gId DirUp v) eqG)
                                                stepGtoF
                                        eq2 =
                                            trans
                                                (runNodesAdd (plus kg (Succ Zero)) kf nodes (MkGoIToken gId DirDown u) (MkGoIToken fId DirDown (TagL v)) eq1)
                                                eqF
                                        eq3 =
                                            trans
                                                (runNodesAdd (plus (plus kg (Succ Zero)) kf) (Succ Zero) nodes (MkGoIToken gId DirDown u) (MkGoIToken fId DirUp (TagR y)) eq2)
                                                stepFtoApp
                                     in MkLoopSteps (MkIsNat (plus (plus (plus kg (Succ Zero)) kf) (Succ Zero))) eq3
execLoopToSubtreeSteps nodes appId fId gId lkApp wwF wwG (LoopBounce eg ef rest) =
    case execToSubtreeSteps nodes gId wwG eg of
        MkSubtreeSteps (MkIsNat kg) eqG -> case execToSubtreeSteps nodes fId wwF ef of
            MkSubtreeSteps (MkIsNat kf) eqF -> case execLoopToSubtreeSteps nodes appId fId gId lkApp wwF wwG rest of
                MkLoopSteps (MkIsNat kr) eqR -> case wellWiredParent wwG of
                    MkIsParentLookup _ lkG -> case wellWiredParent wwF of
                        MkIsParentLookup _ lkF -> case execIn eg of
                            MkIsAddr u -> case execOut eg of
                                MkIsAddr v -> case execOut ef of
                                    MkIsAddr (TagL u') ->
                                        let stepGtoF ::
                                                runNodes (Succ Zero) nodes (MkGoIToken gId DirUp v)
                                                    :~: StepMove (MkGoIToken fId DirDown (TagL v))
                                            stepGtoF = case lkG of
                                                Refl -> case lkApp of
                                                    Refl -> Refl
                                            stepFtoG ::
                                                runNodes (Succ Zero) nodes (MkGoIToken fId DirUp (TagL u'))
                                                    :~: StepMove (MkGoIToken gId DirDown u')
                                            stepFtoG = case lkF of
                                                Refl -> case lkApp of
                                                    Refl -> Refl
                                            eq1 =
                                                trans
                                                    (runNodesAdd kg (Succ Zero) nodes (MkGoIToken gId DirDown u) (MkGoIToken gId DirUp v) eqG)
                                                    stepGtoF
                                            eq2 =
                                                trans
                                                    (runNodesAdd (plus kg (Succ Zero)) kf nodes (MkGoIToken gId DirDown u) (MkGoIToken fId DirDown (TagL v)) eq1)
                                                    eqF
                                            eq3 =
                                                trans
                                                    (runNodesAdd (plus (plus kg (Succ Zero)) kf) (Succ Zero) nodes (MkGoIToken gId DirDown u) (MkGoIToken fId DirUp (TagL u')) eq2)
                                                    stepFtoG
                                            eq4 =
                                                trans
                                                    (runNodesAdd (plus (plus (plus kg (Succ Zero)) kf) (Succ Zero)) kr nodes (MkGoIToken gId DirDown u) (MkGoIToken gId DirDown u') eq3)
                                                    eqR
                                         in MkLoopSteps (MkIsNat (plus (plus (plus (plus kg (Succ Zero)) kf) (Succ Zero)) kr)) eq4

execToSubtreeSteps ::
    foreach (nodes :: List NetNode) (nid :: Nat) ->
    forall {pl :: ParentLink} {e :: GoI} {x :: Addr} {y :: Addr}.
    WellWired nodes nid pl e ->
    Exec e x y ->
    ExistsSubtreeSteps nodes nid x y
execToSubtreeSteps _ _ (WWAtom _ lk) (ExecAtom _ _ eqEval) =
    case lk of
        Refl -> case eqEval of
            Refl -> MkSubtreeSteps (MkIsNat (Succ Zero)) Refl
execToSubtreeSteps nodes nid (WWApp (MkIsNat fId) _ lkApp wwF _) (ExecAppDirect ef) =
    case execToSubtreeSteps nodes fId wwF ef of
        MkSubtreeSteps (MkIsNat kf) eqF -> case wellWiredParent wwF of
            MkIsParentLookup _ lkF -> case execIn ef of
                MkIsAddr (TagR x) -> case execOut ef of
                    MkIsAddr (TagR y) ->
                        let stepEnter ::
                                runNodes (Succ Zero) nodes (MkGoIToken nid DirDown x)
                                    :~: StepMove (MkGoIToken fId DirDown (TagR x))
                            stepEnter = case lkApp of
                                Refl -> Refl
                            stepExit ::
                                runNodes (Succ Zero) nodes (MkGoIToken fId DirUp (TagR y))
                                    :~: StepMove (MkGoIToken nid DirUp y)
                            stepExit = case lkF of
                                Refl -> case lkApp of
                                    Refl -> Refl
                            eq1 =
                                trans
                                    (runNodesAdd (Succ Zero) kf nodes (MkGoIToken nid DirDown x) (MkGoIToken fId DirDown (TagR x)) stepEnter)
                                    eqF
                            eq2 =
                                trans
                                    (runNodesAdd (plus (Succ Zero) kf) (Succ Zero) nodes (MkGoIToken nid DirDown x) (MkGoIToken fId DirUp (TagR y)) eq1)
                                    stepExit
                         in MkSubtreeSteps (MkIsNat (plus (plus (Succ Zero) kf) (Succ Zero))) eq2
execToSubtreeSteps nodes nid (WWApp (MkIsNat fId) (MkIsNat gId) lkApp wwF wwG) (ExecAppEnter ef lp) =
    case execToSubtreeSteps nodes fId wwF ef of
        MkSubtreeSteps (MkIsNat kf) eqF -> case execLoopToSubtreeSteps nodes nid fId gId lkApp wwF wwG lp of
            MkLoopSteps (MkIsNat kl) eqL -> case wellWiredParent wwF of
                MkIsParentLookup _ lkF -> case execIn ef of
                    MkIsAddr (TagR x) -> case execOut ef of
                        MkIsAddr (TagL u) ->
                            let stepEnter ::
                                    runNodes (Succ Zero) nodes (MkGoIToken nid DirDown x)
                                        :~: StepMove (MkGoIToken fId DirDown (TagR x))
                                stepEnter = case lkApp of
                                    Refl -> Refl
                                stepFtoG ::
                                    runNodes (Succ Zero) nodes (MkGoIToken fId DirUp (TagL u))
                                        :~: StepMove (MkGoIToken gId DirDown u)
                                stepFtoG = case lkF of
                                    Refl -> case lkApp of
                                        Refl -> Refl
                                eq1 =
                                    trans
                                        (runNodesAdd (Succ Zero) kf nodes (MkGoIToken nid DirDown x) (MkGoIToken fId DirDown (TagR x)) stepEnter)
                                        eqF
                                eq2 =
                                    trans
                                        (runNodesAdd (plus (Succ Zero) kf) (Succ Zero) nodes (MkGoIToken nid DirDown x) (MkGoIToken fId DirUp (TagL u)) eq1)
                                        stepFtoG
                                eq3 =
                                    trans
                                        (runNodesAdd (plus (plus (Succ Zero) kf) (Succ Zero)) kl nodes (MkGoIToken nid DirDown x) (MkGoIToken gId DirDown u) eq2)
                                        eqL
                             in MkSubtreeSteps (MkIsNat (plus (plus (plus (Succ Zero) kf) (Succ Zero)) kl)) eq3

-- | Existential step count proving @evalNet k (compileGoI e) x == Just y@.
type ExistsSteps :: GoI -> Addr -> Addr -> Type
data ExistsSteps e x y where
    MkExistsSteps ::
        IsNat k ->
        evalNet k (compileGoI e) x :~: Just y ->
        ExistsSteps e x y

-- | Completeness of the static single-token machine with respect to Girard's Execution Formula.
execToRunToken ::
    foreach (e :: GoI) ->
    forall {x :: Addr} {y :: Addr}.
    Exec e x y ->
    ExistsSteps e x y
execToRunToken e ex = go (compileGoIAt PLRoot Zero e) Refl (compileGoIWellWired e) ex
  where
    congMaybe :: forall {r1 :: StepResult} {r2 :: StepResult}. r1 :~: r2 -> stepResultToMaybe r1 :~: stepResultToMaybe r2
    congMaybe Refl = Refl
    go ::
        foreach (acc :: CompileAcc) ->
        forall {x :: Addr} {y :: Addr}.
        acc :~: compileGoIAt PLRoot Zero e ->
        WellWired (netNodes (compileGoI e)) Zero PLRoot e ->
        Exec e x y ->
        ExistsSteps e x y
    go (MkCompileAcc _ nodes) Refl ww ex' = case execToSubtreeSteps nodes Zero ww ex' of
        MkSubtreeSteps (MkIsNat k) eqSub -> case wellWiredParent ww of
            MkIsParentLookup _ lkRoot -> case execIn ex' of
                MkIsAddr x -> case execOut ex' of
                    MkIsAddr y ->
                        let stepRoot ::
                                runNodes (Succ Zero) nodes (MkGoIToken Zero DirUp y)
                                    :~: StepExit y
                            stepRoot = case lkRoot of
                                Refl -> Refl
                            eqAll =
                                trans
                                    (runNodesAdd k (Succ Zero) nodes (MkGoIToken Zero DirDown x) (MkGoIToken Zero DirUp y) eqSub)
                                    stepRoot
                         in MkExistsSteps (MkIsNat (plus k (Succ Zero))) (congMaybe eqAll)

-- ---- Soundness of the static single-token machine via strong induction on step bound

-- | Witness that a subtree token run reaching @StepExit z@ first exits @nid@ upward with @Exec e x y@.
type SubtreeExit :: List NetNode -> Nat -> GoI -> Addr -> Nat -> Addr -> Type
data SubtreeExit nodes nid e x k z where
    MkSubtreeExit ::
        IsNat m ->
        IsAddr y ->
        LE (Succ m) k ->
        Exec e x y ->
        runNodes m nodes (MkGoIToken nid DirUp y) :~: StepExit z ->
        SubtreeExit nodes nid e x k z

-- | Witness for a feedback-loop run from @(gId, DirDown, u)@ exiting @(appId, DirUp, y)@.
type LoopExitRun :: List NetNode -> Nat -> GoI -> GoI -> Addr -> Nat -> Addr -> Type
data LoopExitRun nodes appId f g u k z where
    MkLoopExitRun ::
        IsNat m ->
        IsAddr y ->
        LE (Succ m) k ->
        ExecLoop f g u y ->
        runNodes m nodes (MkGoIToken appId DirUp y) :~: StepExit z ->
        LoopExitRun nodes appId f g u k z

lePred :: foreach (a :: Nat) -> forall {b :: Nat}. LE (Succ a) b -> LE a b
lePred a le = leTrans (leSuccR (leRefl a)) le

runNodesLoopSound ::
    foreach (fuel :: Nat) (k :: Nat) (nodes :: List NetNode) (appId :: Nat) (fId :: Nat) (gId :: Nat) (u :: Addr) (z :: Addr) ->
    forall {pl :: ParentLink} {f :: GoI} {g :: GoI}.
    LE k fuel ->
    lookupNode appId nodes :~: Just (MkNetNode pl (NKApp fId gId)) ->
    WellWired nodes fId (PLFunChild appId) f ->
    WellWired nodes gId (PLArgChild appId) g ->
    runNodes k nodes (MkGoIToken gId DirDown u) :~: StepExit z ->
    LoopExitRun nodes appId f g u k z
runNodesLoopSound fuel k nodes appId fId gId u z leK lkApp wwF wwG eq =
    case runNodesSubtreeSound fuel k nodes gId u z leK wwG eq of
        MkSubtreeExit (MkIsNat m1) (MkIsAddr v) le1 exG eq1 -> case m1 of
            Zero -> case eq1 of {}
            Succ m1' -> case wellWiredParent wwG of
                MkIsParentLookup _ lkG -> case lkG of
                    Refl -> case lkApp of
                        Refl ->
                            let leM1'K :: LE m1' k
                                leM1'K = leTrans (lePred m1' (leRefl (Succ m1'))) (lePred (Succ m1') le1)
                             in case runNodesSubtreeSound fuel m1' nodes fId (TagL v) z (leTrans leM1'K leK) wwF eq1 of
                                    MkSubtreeExit (MkIsNat m2) (MkIsAddr out2) le2 exF eq2 -> case m2 of
                                        Zero -> case eq2 of {}
                                        Succ m2' -> case wellWiredParent wwF of
                                            MkIsParentLookup _ lkF -> case lkF of
                                                Refl -> case out2 of
                                                    Base _ -> case eq2 of {}
                                                    TagR y ->
                                                        let leM2'M1' :: LE (Succ m2') m1'
                                                            leM2'M1' = lePred (Succ m2') le2
                                                            leM2'K :: LE (Succ m2') k
                                                            leM2'K = leTrans leM2'M1' leM1'K
                                                         in MkLoopExitRun (MkIsNat m2') (MkIsAddr y) leM2'K (LoopExit exG exF) eq2
                                                    TagL u' ->
                                                        case fuel of
                                                            Zero -> case leTrans le2 (leTrans leM1'K leK) of {}
                                                            Succ fuel' ->
                                                                let leM2'Fuel' :: LE m2' fuel'
                                                                    leM2'Fuel' = invLESucc (leTrans (lePred (Succ m2') le2) (leTrans (lePred m1' (leRefl (Succ m1'))) (leTrans (lePred (Succ m1') le1) leK)))
                                                                 in case runNodesLoopSound fuel' m2' nodes appId fId gId u' z leM2'Fuel' lkApp wwF wwG eq2 of
                                                                        MkLoopExitRun (MkIsNat m3) (MkIsAddr y) le3 lp eq3 ->
                                                                            let leM3K :: LE (Succ m3) k
                                                                                leM3K =
                                                                                    leTrans
                                                                                        le3
                                                                                        (leTrans (lePred m2' (leRefl (Succ m2'))) (leTrans (lePred (Succ m2') le2) leM1'K))
                                                                             in MkLoopExitRun (MkIsNat m3) (MkIsAddr y) leM3K (LoopBounce exG exF lp) eq3

runNodesSubtreeSound ::
    foreach (fuel :: Nat) (k :: Nat) (nodes :: List NetNode) (nid :: Nat) (x :: Addr) (z :: Addr) ->
    forall {pl :: ParentLink} {e :: GoI}.
    LE k fuel ->
    WellWired nodes nid pl e ->
    runNodes k nodes (MkGoIToken nid DirDown x) :~: StepExit z ->
    SubtreeExit nodes nid e x k z
runNodesSubtreeSound _ Zero _ _ _ _ _ _ eq = case eq of {}
runNodesSubtreeSound Zero (Succ _) _ _ _ _ le _ _ = case le of {}
runNodesSubtreeSound (Succ fuel') (Succ k') nodes nid x z le ww eq =
    let leK' = invLESucc le
     in case ww of
            WWAtom (MkIsAtomKind ak) lk -> case lk of
                Refl -> case evalAtom ak x of
                    Nothing -> case eq of {}
                    Just y -> MkSubtreeExit (MkIsNat k') (MkIsAddr y) (leRefl (Succ k')) (ExecAtom (MkIsAddr x) (MkIsAddr y) Refl) eq
            WWApp (MkIsNat fId) (MkIsNat gId) lkApp wwF wwG -> case lkApp of
                Refl -> case runNodesSubtreeSound fuel' k' nodes fId (TagR x) z leK' wwF eq of
                    MkSubtreeExit (MkIsNat m1) (MkIsAddr out1) le1 exF eq1 -> case m1 of
                        Zero -> case eq1 of {}
                        Succ m1' -> case wellWiredParent wwF of
                            MkIsParentLookup _ lkF -> case lkF of
                                Refl -> case out1 of
                                    Base _ -> case eq1 of {}
                                    TagR y ->
                                        let leM1'K :: LE (Succ m1') (Succ k')
                                            leM1'K = leSuccR (lePred (Succ m1') le1)
                                         in MkSubtreeExit (MkIsNat m1') (MkIsAddr y) leM1'K (ExecAppDirect exF) eq1
                                    TagL u ->
                                        let leM1'K' :: LE m1' k'
                                            leM1'K' = leTrans (lePred m1' (leRefl (Succ m1'))) (lePred (Succ m1') le1)
                                         in case runNodesLoopSound fuel' m1' nodes nid fId gId u z (leTrans leM1'K' leK') lkApp wwF wwG eq1 of
                                                MkLoopExitRun (MkIsNat m2) (MkIsAddr y) le2 lp eq2 ->
                                                    MkSubtreeExit (MkIsNat m2) (MkIsAddr y) (leSuccR (leTrans le2 leM1'K')) (ExecAppEnter exF lp) eq2

-- | Extract 'StepExit' equality from 'stepResultToMaybe'.
stepResultJustExit :: foreach (res :: StepResult) (z :: Addr) -> stepResultToMaybe res :~: Just z -> res :~: StepExit z
stepResultJustExit (StepMove _) _ eq = case eq of {}
stepResultJustExit (StepExit _) _ Refl = Refl
stepResultJustExit StepStuck _ eq = case eq of {}

-- | Soundness of the static single-token machine: any exit of 'evalNet' belongs to 'Exec'.
runTokenToExec ::
    foreach (k :: Nat) (e :: GoI) (x :: Addr) (z :: Addr) ->
    evalNet k (compileGoI e) x :~: Just z ->
    Exec e x z
runTokenToExec k e x z eqMaybe = go (compileGoIAt PLRoot Zero e) Refl (compileGoIWellWired e) eqMaybe
  where
    go ::
        foreach (acc :: CompileAcc) ->
        acc :~: compileGoIAt PLRoot Zero e ->
        WellWired (netNodes (compileGoI e)) Zero PLRoot e ->
        evalNet k (compileGoI e) x :~: Just z ->
        Exec e x z
    go (MkCompileAcc _ nodes) Refl ww eqM =
        let eqExit = stepResultJustExit (runNodes k nodes (MkGoIToken Zero DirDown x)) z eqM
         in case runNodesSubtreeSound k k nodes Zero x z (leRefl k) ww eqExit of
                MkSubtreeExit (MkIsNat m) _ _ ex eqUp -> case m of
                    Zero -> case eqUp of {}
                    Succ _ -> case wellWiredParent ww of
                        MkIsParentLookup _ lkRoot -> case lkRoot of
                            Refl -> case eqUp of
                                Refl -> ex

-- ---------------------------------------------------------------------------
-- Closed BCI HTerm compilation and beta-conversion soundness
-- ---------------------------------------------------------------------------

-- | Inductive witness that a closed @BCI@ Hilbert term compiles to a 'GoI' circuit.
type CompiledBCI :: HTerm -> GoI -> Type
data CompiledBCI t g where
    CBI :: CompiledBCI HI (GAtom AKI)
    CBB :: CompiledBCI HB (GAtom AKB)
    CBC :: CompiledBCI HC (GAtom AKC)
    CBApp :: CompiledBCI f gf -> CompiledBCI a ga -> CompiledBCI (HApp f a) (GApp gf ga)

-- | Convert a successful 'compileBCI' call into a structural 'CompiledBCI' witness.
compileBCIToWitness :: foreach (t :: HTerm) (g :: GoI) -> compileBCI t :~: Just g -> CompiledBCI t g
compileBCIToWitness HI _ Refl = CBI
compileBCIToWitness HB _ Refl = CBB
compileBCIToWitness HC _ Refl = CBC
compileBCIToWitness (HApp f a) _ eq = case compileBCI f of
    Nothing -> case eq of {}
    Just gf -> case compileBCI a of
        Nothing -> case eq of {}
        Just ga -> case eq of
            Refl -> CBApp (compileBCIToWitness f gf Refl) (compileBCIToWitness a ga Refl)
compileBCIToWitness (HVar _) _ eq = case eq of {}
compileBCIToWitness HK _ eq = case eq of {}
compileBCIToWitness HW _ eq = case eq of {}
compileBCIToWitness HS _ eq = case eq of {}

-- | Recover the 'compileBCI' equation from a 'CompiledBCI' witness.
compiledBCIToEq :: forall {t :: HTerm} {g :: GoI}. CompiledBCI t g -> compileBCI t :~: Just g
compiledBCIToEq CBI = Refl
compiledBCIToEq CBB = Refl
compiledBCIToEq CBC = Refl
compiledBCIToEq (CBApp cf ca) = case compiledBCIToEq cf of
    Refl -> case compiledBCIToEq ca of
        Refl -> Refl

-- | Compilation of a closed @BCI@ term is unique.
compiledBCIUnique :: forall {t :: HTerm} {g1 :: GoI} {g2 :: GoI}. CompiledBCI t g1 -> CompiledBCI t g2 -> g1 :~: g2
compiledBCIUnique CBI CBI = Refl
compiledBCIUnique CBB CBB = Refl
compiledBCIUnique CBC CBC = Refl
compiledBCIUnique (CBApp f1 a1) (CBApp f2 a2) = case compiledBCIUnique f1 f2 of
    Refl -> case compiledBCIUnique a1 a2 of
        Refl -> Refl

-- | Existential compiled target with 'GoIEqv' witness for one @BCI@ reduction step.
type ExistsStepTarget :: HTerm -> GoI -> Type
data ExistsStepTarget t g1 where
    MkExistsStepTarget :: CompiledBCI t g2 -> GoIEqv g1 g2 -> ExistsStepTarget t g1

bciStepFwd :: forall {a :: HTerm} {b :: HTerm} {g1 :: GoI}. HStep TierBCI a b -> CompiledBCI a g1 -> ExistsStepTarget b g1
bciStepFwd HSB (CBApp (CBApp (CBApp CBB cx) cy) cz) =
    MkExistsStepTarget (CBApp cx (CBApp cy cz)) (MkGoIEqv (\ex -> bTraceToRight (bLeftToTrace ex)) (\ex -> bTraceToLeft (bRightToTrace ex)))
bciStepFwd HSC (CBApp (CBApp (CBApp CBC cx) cy) cz) =
    MkExistsStepTarget
        (CBApp (CBApp cx cz) cy)
        (MkGoIEqv (\ex -> cTraceToNested (cTraceUnflipR (nestedToCTrace ex))) (\ex -> cTraceToNested (cTraceFlipR (nestedToCTrace ex))))
bciStepFwd HSI (CBApp CBI cx) =
    MkExistsStepTarget cx (MkGoIEqv goiIFwd goiIBwd)
bciStepFwd (HSK ak) _ = case ak of {}
bciStepFwd (HSW aw) _ = case aw of {}
bciStepFwd (HSAppL st) (CBApp cf ca) = case bciStepFwd st cf of
    MkExistsStepTarget cf' eqv -> MkExistsStepTarget (CBApp cf' ca) (goiEqvAppL eqv)
bciStepFwd (HSAppR st) (CBApp cf ca) = case bciStepFwd st ca of
    MkExistsStepTarget ca' eqv -> MkExistsStepTarget (CBApp cf ca') (goiEqvAppR eqv)

bciStepBwd :: forall {a :: HTerm} {b :: HTerm} {g1 :: GoI}. HStep TierBCI b a -> CompiledBCI a g1 -> ExistsStepTarget b g1
bciStepBwd HSB (CBApp cx (CBApp cy cz)) =
    MkExistsStepTarget
        (CBApp (CBApp (CBApp CBB cx) cy) cz)
        (MkGoIEqv (\ex -> bTraceToLeft (bRightToTrace ex)) (\ex -> bTraceToRight (bLeftToTrace ex)))
bciStepBwd HSC (CBApp (CBApp cx cz) cy) =
    MkExistsStepTarget
        (CBApp (CBApp (CBApp CBC cx) cy) cz)
        (MkGoIEqv (\ex -> cTraceToNested (cTraceFlipR (nestedToCTrace ex))) (\ex -> cTraceToNested (cTraceUnflipR (nestedToCTrace ex))))
bciStepBwd HSI cx =
    MkExistsStepTarget (CBApp CBI cx) (MkGoIEqv goiIBwd goiIFwd)
bciStepBwd (HSK ak) _ = case ak of {}
bciStepBwd (HSW aw) _ = case aw of {}
bciStepBwd (HSAppL st) (CBApp cf ca) = case bciStepBwd st cf of
    MkExistsStepTarget cf' eqv -> MkExistsStepTarget (CBApp cf' ca) (goiEqvAppL eqv)
bciStepBwd (HSAppR st) (CBApp cf ca) = case bciStepBwd st ca of
    MkExistsStepTarget ca' eqv -> MkExistsStepTarget (CBApp cf ca') (goiEqvAppR eqv)

-- | One-step @BCI@ beta reduction preserves extensional GoI partial-injection semantics.
bciStepSound ::
    forall {a :: HTerm} {b :: HTerm} {g1 :: GoI} {g2 :: GoI}.
    HStep TierBCI a b ->
    CompiledBCI a g1 ->
    CompiledBCI b g2 ->
    GoIEqv g1 g2
bciStepSound st ca cb = case bciStepFwd st ca of
    MkExistsStepTarget cb' eqv -> case compiledBCIUnique cb' cb of
        Refl -> eqv

-- | Multi-step @BCI@ beta conversion preserves extensional GoI partial-injection semantics.
bciConvSound ::
    forall {a :: HTerm} {b :: HTerm} {g1 :: GoI} {g2 :: GoI}.
    HConv TierBCI a b ->
    CompiledBCI a g1 ->
    CompiledBCI b g2 ->
    GoIEqv g1 g2
bciConvSound HCRefl ca cb = case compiledBCIUnique ca cb of
    Refl -> goiEqvRefl
bciConvSound (HCFwd st rest) ca cb = case bciStepFwd st ca of
    MkExistsStepTarget cm eqv1 -> goiEqvTrans eqv1 (bciConvSound rest cm cb)
bciConvSound (HCBwd st rest) ca cb = case bciStepBwd st ca of
    MkExistsStepTarget cm eqv1 -> goiEqvTrans eqv1 (bciConvSound rest cm cb)

-- | Existential step-count witness that @evalNet k (compileGoI g) x == Just y@.
type ExistsNetEval :: GoI -> Addr -> Addr -> Type
data ExistsNetEval g x y where
    MkExistsNetEval :: IsNat k -> evalNet k (compileGoI g) x :~: Just y -> ExistsNetEval g x y

{- | Observable token-machine equivalence under @BCI@ beta conversion:
if two closed @BCI@ terms @t1@ and @t2@ are convertible ('HConv TierBCI'),
and the static token machine for @t1@ exits with @y@ on input @x@ within @n1@
steps, then the static token machine for @t2@ exits with the exact same @y@
on input @x@ within some finite @n2@ steps.
-}
bciConvSameNetResult ::
    forall {t1 :: HTerm} {t2 :: HTerm}.
    foreach (n1 :: Nat) (g1 :: GoI) (g2 :: GoI) (x :: Addr) (y :: Addr) ->
    HConv TierBCI t1 t2 ->
    CompiledBCI t1 g1 ->
    CompiledBCI t2 g2 ->
    evalNet n1 (compileGoI g1) x :~: Just y ->
    ExistsNetEval g2 x y
bciConvSameNetResult n1 g1 g2 x y conv c1 c2 eq1 =
    let ex1 = runTokenToExec n1 g1 x y eq1
     in case bciConvSound conv c1 c2 of
            MkGoIEqv fwd _ -> case execToRunToken g2 (fwd ex1) of
                MkExistsSteps ik eq2 -> MkExistsNetEval ik eq2

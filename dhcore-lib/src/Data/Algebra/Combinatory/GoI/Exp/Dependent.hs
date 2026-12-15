{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Exponential (@!@) Geometry of Interaction partial-injection combinatory
algebra, Abramsky-Haghverdi-Scott 'IsExpLinearCA' instance, Girard Kleisli
'IsCombinatoryAlgebra' (@SKI@), and fixed read-only single-token machine with
Mackie copy-tag stack (Girard 1989; Mackie 1995; Abramsky, Haghverdi, and
Scott, MSCS 2002).

Provides:

  * Machine-checked partial-injection preservation for the exponential
    Execution Formula ('EExec', 'eExecFun', 'eExecInj'), including copy-indexed
    boxes 'GEBang'.
  * A universal 'IsExpLinearCA' instance ('goiExpIsExpLinearCA') proving all
    eight linear and exponential laws (@B@, @C@, @I@, @K@, @W@, @D@, @delta@,
    @F@) over copy-free partial involutions on 'EAddr'.
  * A universal 'IsCombinatoryAlgebra' instance ('goiExpKleisliCA') for full
    @SKI@ under Girard's Kleisli application @f \@ x = f (!x)@, derived
    directly via 'expLinearToCA' from "Data.Algebra.Combinatory.Linear.Dependent".
  * Static read-only 'GoIExpNet' single-token machine soundness and
    completeness ('compileGoIExpWellWired', 'eExecToRunToken',
    'runExpTokenToEExec'): one moving token with a 'CopyTag' stack executes
    nested 'GEApp' and 'GEBang' circuits with zero graph copying.
  * Full @SKI@ reduction soundness ('skiReducesSound', 'skiReducesSameNetResult')
    for closed 'HTerm' programs compiled to fixed 'GoIExpNet' machines.

See Note [Exponential GoI token machine and Girard Kleisli SKI] and
Note [Upstreaming to dependent-math] in "Data.Algebra.Combinatory.Dependent".
-}
module Data.Algebra.Combinatory.GoI.Exp.Dependent (
    -- * Re-exported executable exponential token machine and compiler
    module Data.Algebra.Combinatory.GoI.Exp.Machine.Dependent,

    -- * Retained witnesses, equality, and atomic partial-injection proofs
    IsENat (..),
    IsCopyTag (..),
    IsEAddr (..),
    IsExpAtom (..),
    IsENodeKind (..),
    IsTagStack (..),
    eqCopyTagRefl,
    eqCopyTagSound,
    eqEAddrRefl,
    eqEAddrSound,
    lookupEWireInj,
    evalEIInvol,
    evalEIInj,
    evalEBInvol,
    evalEBInj,
    evalECInvol,
    evalECInj,
    evalEKInvol,
    evalEKInj,
    evalEWInvol,
    evalEWInj,
    evalEDInvol,
    evalEDInj,
    evalEDeltaInvol,
    evalEDeltaInj,
    evalEFInvol,
    evalEFInj,
    evalExpAtomInj,

    -- * Exponential Execution Formula and partial-injection preservation
    ValidGoIExp (..),
    validGoIExpFromBool,
    EExec (..),
    EExecLoop (..),
    eExecIn,
    eExecOut,
    eExecFun,
    eExecInj,

    -- * Exponential linear combinatory algebra and Girard Kleisli SKI algebra
    GoIExpEqv (..),
    goiExpEqvRefl,
    goiExpEqvSym,
    goiExpEqvTrans,
    goiExpEqvAppL,
    goiExpEqvAppR,
    goiExpEqvBang,
    expILaw,
    expBLaw,
    expCLaw,
    expKLaw,
    expWLaw,
    expDLaw,
    expDeltaLaw,
    expFLaw,
    goiExpIsLinearCA,
    goiExpIsExpLinearCA,
    goiExpKleisliCA,

    -- * Static GoIExpNet single-token machine soundness and completeness
    EWellWired (..),
    compileGoIExpWellWired,
    runENodesAdd,
    ExistsESteps (..),
    eExecToRunToken,
    runExpTokenToEExec,
    ExistsExpNetEval (..),
    goiExpEqvSameNetResult,

    -- * Full SKI compilation and reduction soundness
    IsGoIExp (..),
    CompiledSKI (..),
    compiledSKIGoI,
    compileSKIToWitness,
    compiledSKIToEq,
    compiledSKIUnique,
    skiStepSound,
    SKIReduces (..),
    skiReducesSound,
    skiReducesSameNetResult,
) where

import Data.Algebra.Combinatory.Dependent (IsCombinatoryAlgebra (..))
import Data.Algebra.Combinatory.GoI.Exp.Machine.Dependent
import Data.Algebra.Combinatory.Linear.Dependent (
    HStep (..),
    IsExpLinearCA (..),
    IsLinearCA (..),
    expLinearToCA,
 )
import Data.Kind (Type)
import Data.Logic.Hilbert.Dependent (HTerm (..), Tier (..))
import Data.Nat.Dependent (LE (..), Nat (..), plus (..))
import Data.Nat.Dependent.Properties (eqNatRefl, eqNatSound, plusAssoc, plusSucc, plusZero)
import Data.Nat.Order.Dependent (invLESucc, leRefl, leSuccR, leTrans)
import Data.Type.Equality.Dependent (Inspect (..), sym, trans, (:~:) (Refl))
import GHC.List (List)

{- Note [Exponential GoI token machine and Girard Kleisli SKI]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Following Girard (1989), Mackie (1995), and Abramsky, Haghverdi, and Scott
(MSCS 2002, Sections 5-6), extending the linear partial-injection GoI model
with an exponential modality @!@ requires no graph duplication:

  * Addresses carry copy-index tags 'EPair' @k a@ over binary/paired tags
    'CopyTag' = @CTUnit | CTL CopyTag | CTR CopyTag | CTPair CopyTag CopyTag@.
  * A box 'GEBang' @g@ acts as @id_CopyTag x g@ on 'EPair' addresses:
    entering a static 'ENKBox' node pops @k@ from 'EPair' onto the token's
    copy-tag stack, runs the single shared body @g@ unchanged, and re-wraps
    @k@ when exiting upward ('eExecToRunToken', 'runExpTokenToEExec').
  * Contraction 'EAW' (@W x (!y) = x (!y) (!y)@) multiplexes the two @!y@
    occurrences of @x@ onto the single shared @!y@ port via disjoint tags
    'CTL' @k@ and 'CTR' @k@. Because 'GEBang' preserves every tag verbatim,
    tokens returning from @!y@ carry 'CTL' or 'CTR' and route back to the
    exact call site in @x@ without copying @!y@.
  * Weakening 'EAK' leaves the @!y@ port disconnected; dereliction 'EAD'
    supplies 'CTUnit'; digging 'EADelta' packs nested tags via 'CTPair';
    and monoidal distribution 'EAF' distributes one tag @k@ across @x@ and @y@.

Together these eight atomic partial involutions satisfy 'IsExpLinearCA'
('goiExpIsExpLinearCA'). Applying 'expLinearToCA' from
"Data.Algebra.Combinatory.Linear.Dependent" immediately derives a full
'IsCombinatoryAlgebra' ('goiExpKleisliCA') for @SKI@ under Girard's Kleisli
application @f \@ x = f (!x)@, lifting arbitrary @SKI@ beta-conversions
('skiReducesSound') directly to identical copy-free 'GoIExpNet' token-machine
observations ('skiReducesSameNetResult').
-}

-- ---------------------------------------------------------------------------
-- Retained witnesses, equality, and atomic partial-injection proofs
-- ---------------------------------------------------------------------------

-- | Retained runtime copy of a type-level 'Nat'.
type IsENat :: Nat -> Type
data IsENat n where
    MkIsENat :: foreach (n :: Nat) -> IsENat n

-- | Retained runtime copy of a type-level 'CopyTag'.
type IsCopyTag :: CopyTag -> Type
data IsCopyTag k where
    MkIsCopyTag :: foreach (k :: CopyTag) -> IsCopyTag k

-- | Retained runtime copy of a type-level 'EAddr'.
type IsEAddr :: EAddr -> Type
data IsEAddr a where
    MkIsEAddr :: foreach (a :: EAddr) -> IsEAddr a

-- | Retained runtime copy of a type-level 'ExpAtom'.
type IsExpAtom :: ExpAtom -> Type
data IsExpAtom ak where
    MkIsExpAtom :: foreach (ak :: ExpAtom) -> IsExpAtom ak

-- | Retained runtime copy of a type-level 'ENodeKind'.
type IsENodeKind :: ENodeKind -> Type
data IsENodeKind nk where
    MkIsENodeKind :: foreach (nk :: ENodeKind) -> IsENodeKind nk

-- | Retained runtime copy of a type-level 'CopyTag' stack.
type IsTagStack :: List CopyTag -> Type
data IsTagStack stk where
    MkIsTagStack :: foreach (stk :: List CopyTag) -> IsTagStack stk

-- | Strip an 'ETagL' layer from an 'IsEAddr' witness.
unETagLIs :: forall {a :: EAddr}. IsEAddr (ETagL a) -> IsEAddr a
unETagLIs (MkIsEAddr (ETagL u)) = MkIsEAddr u

-- | Reflexivity of boolean 'CopyTag' equality.
eqCopyTagRefl :: foreach (k :: CopyTag) -> eqCopyTag k k :~: True
eqCopyTagRefl CTUnit = Refl
eqCopyTagRefl (CTL k) = eqCopyTagRefl k
eqCopyTagRefl (CTR k) = eqCopyTagRefl k
eqCopyTagRefl (CTPair k1 k2) = case eqCopyTagRefl k1 of
    Refl -> eqCopyTagRefl k2

-- | Soundness of boolean 'CopyTag' equality.
eqCopyTagSound :: foreach (k1 :: CopyTag) (k2 :: CopyTag) -> eqCopyTag k1 k2 :~: True -> k1 :~: k2
eqCopyTagSound CTUnit CTUnit _ = Refl
eqCopyTagSound (CTL a) (CTL b) eq = case eqCopyTagSound a b eq of
    Refl -> Refl
eqCopyTagSound (CTR a) (CTR b) eq = case eqCopyTagSound a b eq of
    Refl -> Refl
eqCopyTagSound (CTPair a1 a2) (CTPair b1 b2) eq = case eqCopyTag a1 b1 of
    True -> case eqCopyTagSound a1 b1 Refl of
        Refl -> case eqCopyTagSound a2 b2 eq of
            Refl -> Refl
    False -> case eq of {}
eqCopyTagSound CTUnit (CTL _) eq = case eq of {}
eqCopyTagSound CTUnit (CTR _) eq = case eq of {}
eqCopyTagSound CTUnit (CTPair _ _) eq = case eq of {}
eqCopyTagSound (CTL _) CTUnit eq = case eq of {}
eqCopyTagSound (CTL _) (CTR _) eq = case eq of {}
eqCopyTagSound (CTL _) (CTPair _ _) eq = case eq of {}
eqCopyTagSound (CTR _) CTUnit eq = case eq of {}
eqCopyTagSound (CTR _) (CTL _) eq = case eq of {}
eqCopyTagSound (CTR _) (CTPair _ _) eq = case eq of {}
eqCopyTagSound (CTPair _ _) CTUnit eq = case eq of {}
eqCopyTagSound (CTPair _ _) (CTL _) eq = case eq of {}
eqCopyTagSound (CTPair _ _) (CTR _) eq = case eq of {}

-- | Reflexivity of boolean 'EAddr' equality.
eqEAddrRefl :: foreach (a :: EAddr) -> eqEAddr a a :~: True
eqEAddrRefl (EBase n) = eqNatRefl n
eqEAddrRefl (ETagL a) = eqEAddrRefl a
eqEAddrRefl (ETagR a) = eqEAddrRefl a
eqEAddrRefl (EPair k a) = case eqCopyTagRefl k of
    Refl -> eqEAddrRefl a

-- | Soundness of boolean 'EAddr' equality.
eqEAddrSound :: foreach (a :: EAddr) (b :: EAddr) -> eqEAddr a b :~: True -> a :~: b
eqEAddrSound (EBase m) (EBase n) eq = case eqNatSound m n eq of
    Refl -> Refl
eqEAddrSound (ETagL a) (ETagL b) eq = case eqEAddrSound a b eq of
    Refl -> Refl
eqEAddrSound (ETagR a) (ETagR b) eq = case eqEAddrSound a b eq of
    Refl -> Refl
eqEAddrSound (EPair k1 a) (EPair k2 b) eq = case eqCopyTag k1 k2 of
    True -> case eqCopyTagSound k1 k2 Refl of
        Refl -> case eqEAddrSound a b eq of
            Refl -> Refl
    False -> case eq of {}
eqEAddrSound (EBase _) (ETagL _) eq = case eq of {}
eqEAddrSound (EBase _) (ETagR _) eq = case eq of {}
eqEAddrSound (EBase _) (EPair _ _) eq = case eq of {}
eqEAddrSound (ETagL _) (EBase _) eq = case eq of {}
eqEAddrSound (ETagL _) (ETagR _) eq = case eq of {}
eqEAddrSound (ETagL _) (EPair _ _) eq = case eq of {}
eqEAddrSound (ETagR _) (EBase _) eq = case eq of {}
eqEAddrSound (ETagR _) (ETagL _) eq = case eq of {}
eqEAddrSound (ETagR _) (EPair _ _) eq = case eq of {}
eqEAddrSound (EPair _ _) (EBase _) eq = case eq of {}
eqEAddrSound (EPair _ _) (ETagL _) eq = case eq of {}
eqEAddrSound (EPair _ _) (ETagR _) eq = case eq of {}

-- | If 'lookupEWire' finds @y@ in @ws@, then 'hasEVal' @y ws@ is 'True'.
lookupEWireHasVal ::
    foreach (x :: EAddr) (ws :: List EWire) (y :: EAddr) ->
    lookupEWire x ws :~: Just y ->
    hasEVal y ws :~: True
lookupEWireHasVal _ [] _ eq = case eq of {}
lookupEWireHasVal x (MkEWire k v : ws) y eq = case eqEAddr x k of
    True -> case eq of
        Refl -> case eqEAddrRefl y of
            Refl -> Refl
    False -> case eqEAddr y v of
        True -> Refl
        False -> lookupEWireHasVal x ws y eq

-- | 'lookupEWire' on a valid exponential wire table is injective.
lookupEWireInj ::
    foreach (ws :: List EWire) (x1 :: EAddr) (x2 :: EAddr) (y :: EAddr) ->
    isValidEWires ws :~: True ->
    lookupEWire x1 ws :~: Just y ->
    lookupEWire x2 ws :~: Just y ->
    x1 :~: x2
lookupEWireInj [] _ _ _ _ eq1 _ = case eq1 of {}
lookupEWireInj (MkEWire k v : ws) x1 x2 y valid eq1 eq2 = case hasEKey k ws of
    True -> case valid of {}
    False -> case hasEVal v ws of
        True -> case valid of {}
        False -> case eqEAddr x1 k of
            True -> case eqEAddrSound x1 k Refl of
                Refl -> case eq1 of
                    Refl -> case eqEAddr x2 k of
                        True -> case eqEAddrSound x2 k Refl of
                            Refl -> Refl
                        False -> case lookupEWireHasVal x2 ws v eq2 of {}
            False -> case eqEAddr x2 k of
                True -> case eq2 of
                    Refl -> case lookupEWireHasVal x1 ws v eq1 of {}
                False -> lookupEWireInj ws x1 x2 y valid eq1 eq2

-- ---- Atomic involution and injectivity proofs for all 8 combinators -------

-- | Identity wiring @I@ is an involution.
evalEIInvol :: foreach (a :: EAddr) (b :: EAddr) -> evalEI a :~: Just b -> evalEI b :~: Just a
evalEIInvol (ETagR _) _ Refl = Refl
evalEIInvol (ETagL _) _ Refl = Refl
evalEIInvol (EBase _) _ eq = case eq of {}
evalEIInvol (EPair _ _) _ eq = case eq of {}

-- | Identity wiring @I@ is a partial injection.
evalEIInj :: foreach (a1 :: EAddr) (a2 :: EAddr) (b :: EAddr) -> evalEI a1 :~: Just b -> evalEI a2 :~: Just b -> a1 :~: a2
evalEIInj a1 a2 b eq1 eq2 = case trans (sym (evalEIInvol a1 b eq1)) (evalEIInvol a2 b eq2) of
    Refl -> Refl

-- | Composition wiring @B@ is an involution.
evalEBInvol :: foreach (a :: EAddr) (b :: EAddr) -> evalEB a :~: Just b -> evalEB b :~: Just a
evalEBInvol (EBase _) _ eq = case eq of {}
evalEBInvol (EPair _ _) _ eq = case eq of {}
evalEBInvol (ETagL (EBase _)) _ eq = case eq of {}
evalEBInvol (ETagL (EPair _ _)) _ eq = case eq of {}
evalEBInvol (ETagL (ETagR _)) _ Refl = Refl
evalEBInvol (ETagL (ETagL _)) _ Refl = Refl
evalEBInvol (ETagR (EBase _)) _ eq = case eq of {}
evalEBInvol (ETagR (EPair _ _)) _ eq = case eq of {}
evalEBInvol (ETagR (ETagL (EBase _))) _ eq = case eq of {}
evalEBInvol (ETagR (ETagL (EPair _ _))) _ eq = case eq of {}
evalEBInvol (ETagR (ETagL (ETagR _))) _ Refl = Refl
evalEBInvol (ETagR (ETagL (ETagL _))) _ Refl = Refl
evalEBInvol (ETagR (ETagR (EBase _))) _ eq = case eq of {}
evalEBInvol (ETagR (ETagR (EPair _ _))) _ eq = case eq of {}
evalEBInvol (ETagR (ETagR (ETagR _))) _ Refl = Refl
evalEBInvol (ETagR (ETagR (ETagL _))) _ Refl = Refl

-- | Composition wiring @B@ is a partial injection.
evalEBInj :: foreach (a1 :: EAddr) (a2 :: EAddr) (b :: EAddr) -> evalEB a1 :~: Just b -> evalEB a2 :~: Just b -> a1 :~: a2
evalEBInj a1 a2 b eq1 eq2 = case trans (sym (evalEBInvol a1 b eq1)) (evalEBInvol a2 b eq2) of
    Refl -> Refl

-- | Exchange wiring @C@ is an involution.
evalECInvol :: foreach (a :: EAddr) (b :: EAddr) -> evalEC a :~: Just b -> evalEC b :~: Just a
evalECInvol (EBase _) _ eq = case eq of {}
evalECInvol (EPair _ _) _ eq = case eq of {}
evalECInvol (ETagL (EBase _)) _ eq = case eq of {}
evalECInvol (ETagL (EPair _ _)) _ eq = case eq of {}
evalECInvol (ETagL (ETagL _)) _ Refl = Refl
evalECInvol (ETagL (ETagR (EBase _))) _ eq = case eq of {}
evalECInvol (ETagL (ETagR (EPair _ _))) _ eq = case eq of {}
evalECInvol (ETagL (ETagR (ETagR _))) _ Refl = Refl
evalECInvol (ETagL (ETagR (ETagL _))) _ Refl = Refl
evalECInvol (ETagR (EBase _)) _ eq = case eq of {}
evalECInvol (ETagR (EPair _ _)) _ eq = case eq of {}
evalECInvol (ETagR (ETagL _)) _ Refl = Refl
evalECInvol (ETagR (ETagR (EBase _))) _ eq = case eq of {}
evalECInvol (ETagR (ETagR (EPair _ _))) _ eq = case eq of {}
evalECInvol (ETagR (ETagR (ETagR _))) _ Refl = Refl
evalECInvol (ETagR (ETagR (ETagL _))) _ Refl = Refl

-- | Exchange wiring @C@ is a partial injection.
evalECInj :: foreach (a1 :: EAddr) (a2 :: EAddr) (b :: EAddr) -> evalEC a1 :~: Just b -> evalEC a2 :~: Just b -> a1 :~: a2
evalECInj a1 a2 b eq1 eq2 = case trans (sym (evalECInvol a1 b eq1)) (evalECInvol a2 b eq2) of
    Refl -> Refl

-- | Weakening wiring @K@ is an involution.
evalEKInvol :: foreach (a :: EAddr) (b :: EAddr) -> evalEK a :~: Just b -> evalEK b :~: Just a
evalEKInvol (ETagR (ETagR _)) _ Refl = Refl
evalEKInvol (ETagL _) _ Refl = Refl
evalEKInvol (EBase _) _ eq = case eq of {}
evalEKInvol (EPair _ _) _ eq = case eq of {}
evalEKInvol (ETagR (EBase _)) _ eq = case eq of {}
evalEKInvol (ETagR (ETagL _)) _ eq = case eq of {}
evalEKInvol (ETagR (EPair _ _)) _ eq = case eq of {}

-- | Weakening wiring @K@ is a partial injection.
evalEKInj :: foreach (a1 :: EAddr) (a2 :: EAddr) (b :: EAddr) -> evalEK a1 :~: Just b -> evalEK a2 :~: Just b -> a1 :~: a2
evalEKInj a1 a2 b eq1 eq2 = case trans (sym (evalEKInvol a1 b eq1)) (evalEKInvol a2 b eq2) of
    Refl -> Refl

-- | Contraction wiring @W@ is an involution.
evalEWInvol :: foreach (a :: EAddr) (b :: EAddr) -> evalEW a :~: Just b -> evalEW b :~: Just a
evalEWInvol (EBase _) _ eq = case eq of {}
evalEWInvol (EPair _ _) _ eq = case eq of {}
evalEWInvol (ETagR (EBase _)) _ eq = case eq of {}
evalEWInvol (ETagR (EPair _ _)) _ eq = case eq of {}
evalEWInvol (ETagR (ETagR _)) _ Refl = Refl
evalEWInvol (ETagR (ETagL (EBase _))) _ eq = case eq of {}
evalEWInvol (ETagR (ETagL (ETagL _))) _ eq = case eq of {}
evalEWInvol (ETagR (ETagL (ETagR _))) _ eq = case eq of {}
evalEWInvol (ETagR (ETagL (EPair CTUnit _))) _ eq = case eq of {}
evalEWInvol (ETagR (ETagL (EPair (CTL _) _))) _ Refl = Refl
evalEWInvol (ETagR (ETagL (EPair (CTR _) _))) _ Refl = Refl
evalEWInvol (ETagR (ETagL (EPair (CTPair _ _) _))) _ eq = case eq of {}
evalEWInvol (ETagL (EBase _)) _ eq = case eq of {}
evalEWInvol (ETagL (EPair _ _)) _ eq = case eq of {}
evalEWInvol (ETagL (ETagL (EBase _))) _ eq = case eq of {}
evalEWInvol (ETagL (ETagL (ETagL _))) _ eq = case eq of {}
evalEWInvol (ETagL (ETagL (ETagR _))) _ eq = case eq of {}
evalEWInvol (ETagL (ETagL (EPair _ _))) _ Refl = Refl
evalEWInvol (ETagL (ETagR (EBase _))) _ eq = case eq of {}
evalEWInvol (ETagL (ETagR (EPair _ _))) _ eq = case eq of {}
evalEWInvol (ETagL (ETagR (ETagR _))) _ Refl = Refl
evalEWInvol (ETagL (ETagR (ETagL (EBase _)))) _ eq = case eq of {}
evalEWInvol (ETagL (ETagR (ETagL (ETagL _)))) _ eq = case eq of {}
evalEWInvol (ETagL (ETagR (ETagL (ETagR _)))) _ eq = case eq of {}
evalEWInvol (ETagL (ETagR (ETagL (EPair _ _)))) _ Refl = Refl

-- | Contraction wiring @W@ is a partial injection.
evalEWInj :: foreach (a1 :: EAddr) (a2 :: EAddr) (b :: EAddr) -> evalEW a1 :~: Just b -> evalEW a2 :~: Just b -> a1 :~: a2
evalEWInj a1 a2 b eq1 eq2 = case trans (sym (evalEWInvol a1 b eq1)) (evalEWInvol a2 b eq2) of
    Refl -> Refl

-- | Dereliction wiring @D@ is an involution.
evalEDInvol :: foreach (a :: EAddr) (b :: EAddr) -> evalED a :~: Just b -> evalED b :~: Just a
evalEDInvol (ETagR _) _ Refl = Refl
evalEDInvol (ETagL (EPair CTUnit _)) _ Refl = Refl
evalEDInvol (EBase _) _ eq = case eq of {}
evalEDInvol (EPair _ _) _ eq = case eq of {}
evalEDInvol (ETagL (EBase _)) _ eq = case eq of {}
evalEDInvol (ETagL (ETagL _)) _ eq = case eq of {}
evalEDInvol (ETagL (ETagR _)) _ eq = case eq of {}
evalEDInvol (ETagL (EPair (CTL _) _)) _ eq = case eq of {}
evalEDInvol (ETagL (EPair (CTR _) _)) _ eq = case eq of {}
evalEDInvol (ETagL (EPair (CTPair _ _) _)) _ eq = case eq of {}

-- | Dereliction wiring @D@ is a partial injection.
evalEDInj :: foreach (a1 :: EAddr) (a2 :: EAddr) (b :: EAddr) -> evalED a1 :~: Just b -> evalED a2 :~: Just b -> a1 :~: a2
evalEDInj a1 a2 b eq1 eq2 = case trans (sym (evalEDInvol a1 b eq1)) (evalEDInvol a2 b eq2) of
    Refl -> Refl

-- | Digging wiring @delta@ is an involution.
evalEDeltaInvol :: foreach (a :: EAddr) (b :: EAddr) -> evalEDelta a :~: Just b -> evalEDelta b :~: Just a
evalEDeltaInvol (ETagR (EPair _ (EPair _ _))) _ Refl = Refl
evalEDeltaInvol (ETagL (EPair (CTPair _ _) _)) _ Refl = Refl
evalEDeltaInvol (EBase _) _ eq = case eq of {}
evalEDeltaInvol (EPair _ _) _ eq = case eq of {}
evalEDeltaInvol (ETagR (EBase _)) _ eq = case eq of {}
evalEDeltaInvol (ETagR (ETagL _)) _ eq = case eq of {}
evalEDeltaInvol (ETagR (ETagR _)) _ eq = case eq of {}
evalEDeltaInvol (ETagR (EPair _ (EBase _))) _ eq = case eq of {}
evalEDeltaInvol (ETagR (EPair _ (ETagL _))) _ eq = case eq of {}
evalEDeltaInvol (ETagR (EPair _ (ETagR _))) _ eq = case eq of {}
evalEDeltaInvol (ETagL (EBase _)) _ eq = case eq of {}
evalEDeltaInvol (ETagL (ETagL _)) _ eq = case eq of {}
evalEDeltaInvol (ETagL (ETagR _)) _ eq = case eq of {}
evalEDeltaInvol (ETagL (EPair CTUnit _)) _ eq = case eq of {}
evalEDeltaInvol (ETagL (EPair (CTL _) _)) _ eq = case eq of {}
evalEDeltaInvol (ETagL (EPair (CTR _) _)) _ eq = case eq of {}

-- | Digging wiring @delta@ is a partial injection.
evalEDeltaInj :: foreach (a1 :: EAddr) (a2 :: EAddr) (b :: EAddr) -> evalEDelta a1 :~: Just b -> evalEDelta a2 :~: Just b -> a1 :~: a2
evalEDeltaInj a1 a2 b eq1 eq2 = case trans (sym (evalEDeltaInvol a1 b eq1)) (evalEDeltaInvol a2 b eq2) of
    Refl -> Refl

-- | Monoidal distribution wiring @F@ is an involution.
evalEFInvol :: foreach (a :: EAddr) (b :: EAddr) -> evalEF a :~: Just b -> evalEF b :~: Just a
evalEFInvol (ETagR (ETagR (EPair _ _))) _ Refl = Refl
evalEFInvol (ETagL (EPair _ (ETagR _))) _ Refl = Refl
evalEFInvol (ETagL (EPair _ (ETagL _))) _ Refl = Refl
evalEFInvol (ETagR (ETagL (EPair _ _))) _ Refl = Refl
evalEFInvol (EBase _) _ eq = case eq of {}
evalEFInvol (EPair _ _) _ eq = case eq of {}
evalEFInvol (ETagR (EBase _)) _ eq = case eq of {}
evalEFInvol (ETagR (EPair _ _)) _ eq = case eq of {}
evalEFInvol (ETagR (ETagR (EBase _))) _ eq = case eq of {}
evalEFInvol (ETagR (ETagR (ETagL _))) _ eq = case eq of {}
evalEFInvol (ETagR (ETagR (ETagR _))) _ eq = case eq of {}
evalEFInvol (ETagR (ETagL (EBase _))) _ eq = case eq of {}
evalEFInvol (ETagR (ETagL (ETagL _))) _ eq = case eq of {}
evalEFInvol (ETagR (ETagL (ETagR _))) _ eq = case eq of {}
evalEFInvol (ETagL (EBase _)) _ eq = case eq of {}
evalEFInvol (ETagL (ETagL _)) _ eq = case eq of {}
evalEFInvol (ETagL (ETagR _)) _ eq = case eq of {}
evalEFInvol (ETagL (EPair _ (EBase _))) _ eq = case eq of {}
evalEFInvol (ETagL (EPair _ (EPair _ _))) _ eq = case eq of {}

-- | Monoidal distribution wiring @F@ is a partial injection.
evalEFInj :: foreach (a1 :: EAddr) (a2 :: EAddr) (b :: EAddr) -> evalEF a1 :~: Just b -> evalEF a2 :~: Just b -> a1 :~: a2
evalEFInj a1 a2 b eq1 eq2 = case trans (sym (evalEFInvol a1 b eq1)) (evalEFInvol a2 b eq2) of
    Refl -> Refl

-- | Every valid 'ExpAtom' defines a partial injection on 'EAddr'.
evalExpAtomInj ::
    foreach (ak :: ExpAtom) (a1 :: EAddr) (a2 :: EAddr) (b :: EAddr) ->
    isValidExpAtom ak :~: True ->
    evalExpAtom ak a1 :~: Just b ->
    evalExpAtom ak a2 :~: Just b ->
    a1 :~: a2
evalExpAtomInj EAI a1 a2 b _ eq1 eq2 = evalEIInj a1 a2 b eq1 eq2
evalExpAtomInj EAB a1 a2 b _ eq1 eq2 = evalEBInj a1 a2 b eq1 eq2
evalExpAtomInj EAC a1 a2 b _ eq1 eq2 = evalECInj a1 a2 b eq1 eq2
evalExpAtomInj EAK a1 a2 b _ eq1 eq2 = evalEKInj a1 a2 b eq1 eq2
evalExpAtomInj EAW a1 a2 b _ eq1 eq2 = evalEWInj a1 a2 b eq1 eq2
evalExpAtomInj EAD a1 a2 b _ eq1 eq2 = evalEDInj a1 a2 b eq1 eq2
evalExpAtomInj EADelta a1 a2 b _ eq1 eq2 = evalEDeltaInj a1 a2 b eq1 eq2
evalExpAtomInj EAF a1 a2 b _ eq1 eq2 = evalEFInj a1 a2 b eq1 eq2
evalExpAtomInj (EATable ws) a1 a2 b valid eq1 eq2 = lookupEWireInj ws a1 a2 b valid eq1 eq2

-- ---------------------------------------------------------------------------
-- Exponential Execution Formula and partial-injection preservation
-- ---------------------------------------------------------------------------

-- | Structural validity witness certifying every wire table in a 'GoIExp' circuit is injective.
type ValidGoIExp :: GoIExp -> Type
data ValidGoIExp e where
    VGEAtom :: foreach (ak :: ExpAtom) -> isValidExpAtom ak :~: True -> ValidGoIExp (GEAtom ak)
    VGEApp :: ValidGoIExp f -> ValidGoIExp g -> ValidGoIExp (GEApp f g)
    VGEBang :: ValidGoIExp g -> ValidGoIExp (GEBang g)

-- | Convert a boolean 'isValidGoIExp' check into a structural 'ValidGoIExp' proof.
validGoIExpFromBool :: foreach (e :: GoIExp) -> isValidGoIExp e :~: True -> ValidGoIExp e
validGoIExpFromBool (GEAtom ak) eq = VGEAtom ak eq
validGoIExpFromBool (GEApp f g) eq = case isValidGoIExp f of
    True -> VGEApp (validGoIExpFromBool f Refl) (validGoIExpFromBool g eq)
    False -> case eq of {}
validGoIExpFromBool (GEBang g) eq = VGEBang (validGoIExpFromBool g eq)

{- | Exponential Execution Formula relation @EExec e x y@: a token entering
circuit @e@ at 'EAddr' @x@ exits at 'EAddr' @y@.
-}
type EExec :: GoIExp -> EAddr -> EAddr -> Type
data EExec e x y where
    EExecAtom ::
        IsEAddr x ->
        IsEAddr y ->
        evalExpAtom ak x :~: Just y ->
        EExec (GEAtom ak) x y
    EExecAppDirect ::
        EExec f (ETagR x) (ETagR y) ->
        EExec (GEApp f g) x y
    EExecAppEnter ::
        EExec f (ETagR x) (ETagL u) ->
        EExecLoop f g u y ->
        EExec (GEApp f g) x y
    EExecBang ::
        IsCopyTag k ->
        EExec g a b ->
        EExec (GEBang g) (EPair k a) (EPair k b)

-- | Feedback-loop bounces @g . (f_LL . g)^n . f_RL@ inside 'GEApp'.
type EExecLoop :: GoIExp -> GoIExp -> EAddr -> EAddr -> Type
data EExecLoop f g u y where
    ELoopExit ::
        EExec g u v ->
        EExec f (ETagL v) (ETagR y) ->
        EExecLoop f g u y
    ELoopBounce ::
        EExec g u v ->
        EExec f (ETagL v) (ETagL u') ->
        EExecLoop f g u' y ->
        EExecLoop f g u y

-- | Recover the retained input address of any 'EExec' derivation.
eExecIn :: forall {e :: GoIExp} {x :: EAddr} {y :: EAddr}. EExec e x y -> IsEAddr x
eExecIn (EExecAtom ix _ _) = ix
eExecIn (EExecAppDirect ef) = case eExecIn ef of
    MkIsEAddr (ETagR x) -> MkIsEAddr x
eExecIn (EExecAppEnter ef _) = case eExecIn ef of
    MkIsEAddr (ETagR x) -> MkIsEAddr x
eExecIn (EExecBang (MkIsCopyTag k) eg) = case eExecIn eg of
    MkIsEAddr a -> MkIsEAddr (EPair k a)

-- | Recover the retained output address of any 'EExec' derivation.
eExecOut :: forall {e :: GoIExp} {x :: EAddr} {y :: EAddr}. EExec e x y -> IsEAddr y
eExecOut (EExecAtom _ iy _) = iy
eExecOut (EExecAppDirect ef) = case eExecOut ef of
    MkIsEAddr (ETagR y) -> MkIsEAddr y
eExecOut (EExecAppEnter _ lp) = eExecLoopOut lp
eExecOut (EExecBang (MkIsCopyTag k) eg) = case eExecOut eg of
    MkIsEAddr b -> MkIsEAddr (EPair k b)

-- | Recover the retained output address of an 'EExecLoop' derivation.
eExecLoopOut :: forall {f :: GoIExp} {g :: GoIExp} {u :: EAddr} {y :: EAddr}. EExecLoop f g u y -> IsEAddr y
eExecLoopOut (ELoopExit _ ef) = case eExecOut ef of
    MkIsEAddr (ETagR y) -> MkIsEAddr y
eExecLoopOut (ELoopBounce _ _ rest) = eExecLoopOut rest

-- | Determinism (partial functionality) of 'EExecLoop'.
eExecLoopFun ::
    forall {f :: GoIExp} {g :: GoIExp} {u :: EAddr} {y1 :: EAddr} {y2 :: EAddr}.
    ValidGoIExp f ->
    ValidGoIExp g ->
    EExecLoop f g u y1 ->
    EExecLoop f g u y2 ->
    y1 :~: y2
eExecLoopFun vf vg (ELoopExit eg1 ef1) (ELoopExit eg2 ef2) = case eExecFun vg eg1 eg2 of
    Refl -> case eExecFun vf ef1 ef2 of
        Refl -> Refl
eExecLoopFun vf vg (ELoopExit eg1 ef1) (ELoopBounce eg2 ef2 _) = case eExecFun vg eg1 eg2 of
    Refl -> case eExecFun vf ef1 ef2 of {}
eExecLoopFun vf vg (ELoopBounce eg1 ef1 _) (ELoopExit eg2 ef2) = case eExecFun vg eg1 eg2 of
    Refl -> case eExecFun vf ef1 ef2 of {}
eExecLoopFun vf vg (ELoopBounce eg1 ef1 r1) (ELoopBounce eg2 ef2 r2) = case eExecFun vg eg1 eg2 of
    Refl -> case eExecFun vf ef1 ef2 of
        Refl -> eExecLoopFun vf vg r1 r2

-- | Determinism (partial functionality) of 'EExec': every valid circuit is a partial function.
eExecFun ::
    forall {e :: GoIExp} {x :: EAddr} {y1 :: EAddr} {y2 :: EAddr}.
    ValidGoIExp e ->
    EExec e x y1 ->
    EExec e x y2 ->
    y1 :~: y2
eExecFun (VGEAtom _ _) (EExecAtom _ _ eq1) (EExecAtom _ _ eq2) = case trans (sym eq1) eq2 of
    Refl -> Refl
eExecFun (VGEApp vf _) (EExecAppDirect ef1) (EExecAppDirect ef2) = case eExecFun vf ef1 ef2 of
    Refl -> Refl
eExecFun (VGEApp vf _) (EExecAppDirect ef1) (EExecAppEnter ef2 _) = case eExecFun vf ef1 ef2 of {}
eExecFun (VGEApp vf _) (EExecAppEnter ef1 _) (EExecAppDirect ef2) = case eExecFun vf ef1 ef2 of {}
eExecFun (VGEApp vf vg) (EExecAppEnter ef1 lp1) (EExecAppEnter ef2 lp2) = case eExecFun vf ef1 ef2 of
    Refl -> eExecLoopFun vf vg lp1 lp2
eExecFun (VGEBang vg) (EExecBang _ eg1) (EExecBang _ eg2) = case eExecFun vg eg1 eg2 of
    Refl -> Refl

-- | Reverse snoc-view of 'EExecLoop' for proving injectivity by induction on feedback steps.
type ERevLoop :: GoIExp -> GoIExp -> EAddr -> EAddr -> Type
data ERevLoop f g x w where
    ERLStart :: EExec f (ETagR x) (ETagL u) -> EExec g u v -> ERevLoop f g x v
    ERLStep :: ERevLoop f g x v -> EExec f (ETagL v) (ETagL u') -> EExec g u' v' -> ERevLoop f g x v'

type ERevDone :: GoIExp -> GoIExp -> EAddr -> EAddr -> Type
data ERevDone f g x y where
    ERD :: ERevLoop f g x v -> EExec f (ETagL v) (ETagR y) -> ERevDone f g x y

eLoopToRev ::
    forall {f :: GoIExp} {g :: GoIExp} {x :: EAddr} {u :: EAddr} {y :: EAddr}.
    EExec f (ETagR x) (ETagL u) ->
    EExecLoop f g u y ->
    ERevDone f g x y
eLoopToRev ef0 (ELoopExit eg ef) = ERD (ERLStart ef0 eg) ef
eLoopToRev ef0 (ELoopBounce eg ef rest) = eLoopToRevAcc (ERLStart ef0 eg) ef rest

eLoopToRevAcc ::
    forall {f :: GoIExp} {g :: GoIExp} {x :: EAddr} {v :: EAddr} {u' :: EAddr} {y :: EAddr}.
    ERevLoop f g x v ->
    EExec f (ETagL v) (ETagL u') ->
    EExecLoop f g u' y ->
    ERevDone f g x y
eLoopToRevAcc acc ef (ELoopExit eg efEnd) = ERD (ERLStep acc ef eg) efEnd
eLoopToRevAcc acc ef (ELoopBounce eg efNext rest) = eLoopToRevAcc (ERLStep acc ef eg) efNext rest

eRevLoopInj ::
    forall {f :: GoIExp} {g :: GoIExp} {x1 :: EAddr} {x2 :: EAddr} {v :: EAddr}.
    ValidGoIExp f ->
    ValidGoIExp g ->
    ERevLoop f g x1 v ->
    ERevLoop f g x2 v ->
    x1 :~: x2
eRevLoopInj vf vg (ERLStart ef1 eg1) (ERLStart ef2 eg2) = case eExecInj vg eg1 eg2 of
    Refl -> case eExecInj vf ef1 ef2 of
        Refl -> Refl
eRevLoopInj vf vg (ERLStart ef1 eg1) (ERLStep _ ef2 eg2) = case eExecInj vg eg1 eg2 of
    Refl -> case eExecInj vf ef1 ef2 of {}
eRevLoopInj vf vg (ERLStep _ ef1 eg1) (ERLStart ef2 eg2) = case eExecInj vg eg1 eg2 of
    Refl -> case eExecInj vf ef1 ef2 of {}
eRevLoopInj vf vg (ERLStep acc1 ef1 eg1) (ERLStep acc2 ef2 eg2) = case eExecInj vg eg1 eg2 of
    Refl -> case eExecInj vf ef1 ef2 of
        Refl -> eRevLoopInj vf vg acc1 acc2

-- | Injectivity of 'EExec': traced application 'GEApp' and exponential boxes 'GEBang' preserve partial injections.
eExecInj ::
    forall {e :: GoIExp} {x1 :: EAddr} {x2 :: EAddr} {y :: EAddr}.
    ValidGoIExp e ->
    EExec e x1 y ->
    EExec e x2 y ->
    x1 :~: x2
eExecInj (VGEAtom ak valid) (EExecAtom (MkIsEAddr x1) (MkIsEAddr y) eq1) (EExecAtom (MkIsEAddr x2) _ eq2) =
    evalExpAtomInj ak x1 x2 y valid eq1 eq2
eExecInj (VGEApp vf _) (EExecAppDirect ef1) (EExecAppDirect ef2) = case eExecInj vf ef1 ef2 of
    Refl -> Refl
eExecInj (VGEApp vf _) (EExecAppDirect ef1) (EExecAppEnter ef2 lp2) = case eLoopToRev ef2 lp2 of
    ERD _ efEnd -> case eExecInj vf ef1 efEnd of {}
eExecInj (VGEApp vf _) (EExecAppEnter ef1 lp1) (EExecAppDirect ef2) = case eLoopToRev ef1 lp1 of
    ERD _ efEnd -> case eExecInj vf efEnd ef2 of {}
eExecInj (VGEApp vf vg) (EExecAppEnter ef1 lp1) (EExecAppEnter ef2 lp2) = case eLoopToRev ef1 lp1 of
    ERD r1 efEnd1 -> case eLoopToRev ef2 lp2 of
        ERD r2 efEnd2 -> case eExecInj vf efEnd1 efEnd2 of
            Refl -> eRevLoopInj vf vg r1 r2
eExecInj (VGEBang vg) (EExecBang _ eg1) (EExecBang _ eg2) = case eExecInj vg eg1 eg2 of
    Refl -> Refl

-- ---------------------------------------------------------------------------
-- Extensional equivalence and exponential combinatory algebra laws
-- ---------------------------------------------------------------------------

-- | Extensional equivalence of exponential GoI circuits: identical 'EExec' input-output graph.
type GoIExpEqv :: GoIExp -> GoIExp -> Type
data GoIExpEqv f g where
    MkGoIExpEqv ::
        (forall {x :: EAddr} {y :: EAddr}. EExec f x y -> EExec g x y) ->
        (forall {x :: EAddr} {y :: EAddr}. EExec g x y -> EExec f x y) ->
        GoIExpEqv f g

-- | Reflexivity of 'GoIExpEqv'.
goiExpEqvRefl :: forall (f :: GoIExp). GoIExpEqv f f
goiExpEqvRefl = MkGoIExpEqv (\ex -> ex) (\ex -> ex)

-- | Symmetry of 'GoIExpEqv'.
goiExpEqvSym :: forall {f :: GoIExp} {g :: GoIExp}. GoIExpEqv f g -> GoIExpEqv g f
goiExpEqvSym (MkGoIExpEqv fwd bwd) = MkGoIExpEqv bwd fwd

-- | Transitivity of 'GoIExpEqv'.
goiExpEqvTrans :: forall {f :: GoIExp} {g :: GoIExp} {h :: GoIExp}. GoIExpEqv f g -> GoIExpEqv g h -> GoIExpEqv f h
goiExpEqvTrans (MkGoIExpEqv f1 b1) (MkGoIExpEqv f2 b2) = MkGoIExpEqv (\ex -> f2 (f1 ex)) (\ex -> b1 (b2 ex))

eExecLoopMapL ::
    forall {f :: GoIExp} {f' :: GoIExp} {g :: GoIExp} {u :: EAddr} {y :: EAddr}.
    GoIExpEqv f f' ->
    EExecLoop f g u y ->
    EExecLoop f' g u y
eExecLoopMapL (MkGoIExpEqv fwd _) (ELoopExit eg ef) = ELoopExit eg (fwd ef)
eExecLoopMapL eqv@(MkGoIExpEqv fwd _) (ELoopBounce eg ef rest) = ELoopBounce eg (fwd ef) (eExecLoopMapL eqv rest)

eExecAppMapL ::
    forall {f :: GoIExp} {f' :: GoIExp} {g :: GoIExp} {x :: EAddr} {y :: EAddr}.
    GoIExpEqv f f' ->
    EExec (GEApp f g) x y ->
    EExec (GEApp f' g) x y
eExecAppMapL (MkGoIExpEqv fwd _) (EExecAppDirect ef) = EExecAppDirect (fwd ef)
eExecAppMapL eqv@(MkGoIExpEqv fwd _) (EExecAppEnter ef lp) = EExecAppEnter (fwd ef) (eExecLoopMapL eqv lp)

-- | Left application congruence of 'GoIExpEqv'.
goiExpEqvAppL :: forall {f :: GoIExp} {f' :: GoIExp} {g :: GoIExp}. GoIExpEqv f f' -> GoIExpEqv (GEApp f g) (GEApp f' g)
goiExpEqvAppL eqv = MkGoIExpEqv (eExecAppMapL eqv) (eExecAppMapL (goiExpEqvSym eqv))

eExecLoopMapR ::
    forall {f :: GoIExp} {g :: GoIExp} {g' :: GoIExp} {u :: EAddr} {y :: EAddr}.
    GoIExpEqv g g' ->
    EExecLoop f g u y ->
    EExecLoop f g' u y
eExecLoopMapR (MkGoIExpEqv fwd _) (ELoopExit eg ef) = ELoopExit (fwd eg) ef
eExecLoopMapR eqv@(MkGoIExpEqv fwd _) (ELoopBounce eg ef rest) = ELoopBounce (fwd eg) ef (eExecLoopMapR eqv rest)

eExecAppMapR ::
    forall {f :: GoIExp} {g :: GoIExp} {g' :: GoIExp} {x :: EAddr} {y :: EAddr}.
    GoIExpEqv g g' ->
    EExec (GEApp f g) x y ->
    EExec (GEApp f g') x y
eExecAppMapR _ (EExecAppDirect ef) = EExecAppDirect ef
eExecAppMapR eqv (EExecAppEnter ef lp) = EExecAppEnter ef (eExecLoopMapR eqv lp)

-- | Right application congruence of 'GoIExpEqv'.
goiExpEqvAppR :: forall {f :: GoIExp} {g :: GoIExp} {g' :: GoIExp}. GoIExpEqv g g' -> GoIExpEqv (GEApp f g) (GEApp f g')
goiExpEqvAppR eqv = MkGoIExpEqv (eExecAppMapR eqv) (eExecAppMapR (goiExpEqvSym eqv))

eExecBangMap ::
    forall {x :: GoIExp} {y :: GoIExp} {a :: EAddr} {b :: EAddr}.
    GoIExpEqv x y ->
    EExec (GEBang x) a b ->
    EExec (GEBang y) a b
eExecBangMap (MkGoIExpEqv fwd _) (EExecBang ik ex) = EExecBang ik (fwd ex)

-- | Congruence of exponential box 'GEBang' with respect to 'GoIExpEqv'.
goiExpEqvBang :: forall {x :: GoIExp} {y :: GoIExp}. GoIExpEqv x y -> GoIExpEqv (GEBang x) (GEBang y)
goiExpEqvBang eqv = MkGoIExpEqv (eExecBangMap eqv) (eExecBangMap (goiExpEqvSym eqv))

-- ---- Law 1: I x = x -------------------------------------------------------

expIFwd :: forall {x :: GoIExp} {a :: EAddr} {b :: EAddr}. EExec (GEApp (GEAtom EAI) x) a b -> EExec x a b
expIFwd (EExecAppDirect (EExecAtom _ _ eq)) = case eq of {}
expIFwd (EExecAppEnter (EExecAtom _ _ Refl) (ELoopExit ex (EExecAtom _ _ Refl))) = ex
expIFwd (EExecAppEnter (EExecAtom _ _ Refl) (ELoopBounce _ (EExecAtom _ _ eq) _)) = case eq of {}

expIBwd :: forall {x :: GoIExp} {a :: EAddr} {b :: EAddr}. EExec x a b -> EExec (GEApp (GEAtom EAI) x) a b
expIBwd ex = case eExecIn ex of
    MkIsEAddr a -> case eExecOut ex of
        MkIsEAddr b ->
            EExecAppEnter
                (EExecAtom (MkIsEAddr (ETagR a)) (MkIsEAddr (ETagL a)) Refl)
                (ELoopExit ex (EExecAtom (MkIsEAddr (ETagL b)) (MkIsEAddr (ETagR b)) Refl))

-- | Linear identity law @I x = x@ in 'GoIExp'.
expILaw :: foreach (x :: GoIExp) -> GoIExpEqv (GEApp expI x) x
expILaw _ = MkGoIExpEqv expIFwd expIBwd

-- ---- Law 2: B f g x = f (g x) ---------------------------------------------

type EB1After :: GoIExp -> EAddr -> EAddr -> Type
data EB1After f src b where
    EB1AfterR :: EExec f src (ETagR u') -> EB1After f src (ETagR (ETagR u'))
    EB1AfterL :: EExec f src (ETagL v') -> EB1After f src (ETagL (ETagR v'))

eb1After ::
    forall {f :: GoIExp} {src :: EAddr} {v :: EAddr} {b :: EAddr}.
    EExec f src v ->
    evalEB (ETagL v) :~: Just (ETagR b) ->
    EB1After f src b
eb1After ef eq = case eExecOut ef of
    MkIsEAddr (EBase _) -> case eq of {}
    MkIsEAddr (EPair _ _) -> case eq of {}
    MkIsEAddr (ETagR _) -> case eq of
        Refl -> EB1AfterR ef
    MkIsEAddr (ETagL _) -> case eq of
        Refl -> EB1AfterL ef

eb1NoLoop :: forall {f :: GoIExp} {src :: EAddr} {v :: EAddr} {u :: EAddr} {r :: Type}. EExec f src v -> evalEB (ETagL v) :~: Just (ETagL u) -> r
eb1NoLoop ef eq = case eExecOut ef of
    MkIsEAddr (EBase _) -> case eq of {}
    MkIsEAddr (EPair _ _) -> case eq of {}
    MkIsEAddr (ETagR _) -> case eq of {}
    MkIsEAddr (ETagL _) -> case eq of {}

type EB1View :: GoIExp -> EAddr -> EAddr -> Type
data EB1View f a b where
    EB1_RR :: EExec f (ETagR u) (ETagR u') -> EB1View f (ETagR (ETagR u)) (ETagR (ETagR u'))
    EB1_RL :: EExec f (ETagR u) (ETagL v) -> EB1View f (ETagR (ETagR u)) (ETagL (ETagR v))
    EB1_LR :: EExec f (ETagL v) (ETagR u') -> EB1View f (ETagL (ETagR v)) (ETagR (ETagR u'))
    EB1_LL :: EExec f (ETagL v) (ETagL v') -> EB1View f (ETagL (ETagR v)) (ETagL (ETagR v'))
    EB1_X1 :: IsEAddr w -> EB1View f (ETagL (ETagL w)) (ETagR (ETagL w))
    EB1_X2 :: IsEAddr w -> EB1View f (ETagR (ETagL w)) (ETagL (ETagL w))

eb1ToView :: forall {f :: GoIExp} {a :: EAddr} {b :: EAddr}. EExec (GEApp (GEAtom EAB) f) a b -> EB1View f a b
eb1ToView ex = case eExecIn ex of
    MkIsEAddr (EBase _) -> case ex of
        EExecAppDirect (EExecAtom _ _ eq) -> case eq of {}
        EExecAppEnter (EExecAtom _ _ eq) _ -> case eq of {}
    MkIsEAddr (EPair _ _) -> case ex of
        EExecAppDirect (EExecAtom _ _ eq) -> case eq of {}
        EExecAppEnter (EExecAtom _ _ eq) _ -> case eq of {}
    MkIsEAddr (ETagL (EBase _)) -> case ex of
        EExecAppDirect (EExecAtom _ _ eq) -> case eq of {}
        EExecAppEnter (EExecAtom _ _ eq) _ -> case eq of {}
    MkIsEAddr (ETagL (EPair _ _)) -> case ex of
        EExecAppDirect (EExecAtom _ _ eq) -> case eq of {}
        EExecAppEnter (EExecAtom _ _ eq) _ -> case eq of {}
    MkIsEAddr (ETagL (ETagL w)) -> case ex of
        EExecAppDirect (EExecAtom _ _ Refl) -> EB1_X1 (MkIsEAddr w)
        EExecAppEnter (EExecAtom _ _ eq) _ -> case eq of {}
    MkIsEAddr (ETagL (ETagR _)) -> case ex of
        EExecAppDirect (EExecAtom _ _ eq) -> case eq of {}
        EExecAppEnter (EExecAtom _ _ Refl) (ELoopExit ef (EExecAtom _ _ eq)) -> case eb1After ef eq of
            EB1AfterR ef' -> EB1_LR ef'
            EB1AfterL ef' -> EB1_LL ef'
        EExecAppEnter (EExecAtom _ _ Refl) (ELoopBounce ef (EExecAtom _ _ eq) _) -> eb1NoLoop ef eq
    MkIsEAddr (ETagR (EBase _)) -> case ex of
        EExecAppDirect (EExecAtom _ _ eq) -> case eq of {}
        EExecAppEnter (EExecAtom _ _ eq) _ -> case eq of {}
    MkIsEAddr (ETagR (EPair _ _)) -> case ex of
        EExecAppDirect (EExecAtom _ _ eq) -> case eq of {}
        EExecAppEnter (EExecAtom _ _ eq) _ -> case eq of {}
    MkIsEAddr (ETagR (ETagL w)) -> case ex of
        EExecAppDirect (EExecAtom _ _ Refl) -> EB1_X2 (MkIsEAddr w)
        EExecAppEnter (EExecAtom _ _ eq) _ -> case eq of {}
    MkIsEAddr (ETagR (ETagR _)) -> case ex of
        EExecAppDirect (EExecAtom _ _ eq) -> case eq of {}
        EExecAppEnter (EExecAtom _ _ Refl) (ELoopExit ef (EExecAtom _ _ eq)) -> case eb1After ef eq of
            EB1AfterR ef' -> EB1_RR ef'
            EB1AfterL ef' -> EB1_RL ef'
        EExecAppEnter (EExecAtom _ _ Refl) (ELoopBounce ef (EExecAtom _ _ eq) _) -> eb1NoLoop ef eq

viewToEB1 :: forall {f :: GoIExp} {a :: EAddr} {b :: EAddr}. EB1View f a b -> EExec (GEApp (GEAtom EAB) f) a b
viewToEB1 (EB1_RR ef) = case eExecIn ef of
    MkIsEAddr (ETagR u) -> case eExecOut ef of
        MkIsEAddr (ETagR u') ->
            EExecAppEnter
                (EExecAtom (MkIsEAddr (ETagR (ETagR (ETagR u)))) (MkIsEAddr (ETagL (ETagR u))) Refl)
                (ELoopExit ef (EExecAtom (MkIsEAddr (ETagL (ETagR u'))) (MkIsEAddr (ETagR (ETagR (ETagR u')))) Refl))
viewToEB1 (EB1_RL ef) = case eExecIn ef of
    MkIsEAddr (ETagR u) -> case eExecOut ef of
        MkIsEAddr (ETagL v) ->
            EExecAppEnter
                (EExecAtom (MkIsEAddr (ETagR (ETagR (ETagR u)))) (MkIsEAddr (ETagL (ETagR u))) Refl)
                (ELoopExit ef (EExecAtom (MkIsEAddr (ETagL (ETagL v))) (MkIsEAddr (ETagR (ETagL (ETagR v)))) Refl))
viewToEB1 (EB1_LR ef) = case eExecIn ef of
    MkIsEAddr (ETagL v) -> case eExecOut ef of
        MkIsEAddr (ETagR u') ->
            EExecAppEnter
                (EExecAtom (MkIsEAddr (ETagR (ETagL (ETagR v)))) (MkIsEAddr (ETagL (ETagL v))) Refl)
                (ELoopExit ef (EExecAtom (MkIsEAddr (ETagL (ETagR u'))) (MkIsEAddr (ETagR (ETagR (ETagR u')))) Refl))
viewToEB1 (EB1_LL ef) = case eExecIn ef of
    MkIsEAddr (ETagL v) -> case eExecOut ef of
        MkIsEAddr (ETagL v') ->
            EExecAppEnter
                (EExecAtom (MkIsEAddr (ETagR (ETagL (ETagR v)))) (MkIsEAddr (ETagL (ETagL v))) Refl)
                (ELoopExit ef (EExecAtom (MkIsEAddr (ETagL (ETagL v'))) (MkIsEAddr (ETagR (ETagL (ETagR v')))) Refl))
viewToEB1 (EB1_X1 (MkIsEAddr w)) =
    EExecAppDirect (EExecAtom (MkIsEAddr (ETagR (ETagL (ETagL w)))) (MkIsEAddr (ETagR (ETagR (ETagL w)))) Refl)
viewToEB1 (EB1_X2 (MkIsEAddr w)) =
    EExecAppDirect (EExecAtom (MkIsEAddr (ETagR (ETagR (ETagL w)))) (MkIsEAddr (ETagR (ETagL (ETagL w)))) Refl)

data EBState
    = EBS_F EAddr
    | EBS_G EAddr
    | EBS_X EAddr
    deriving (Eq, Show)

type EBTrace :: GoIExp -> GoIExp -> GoIExp -> EBState -> EAddr -> Type
data EBTrace f g x st y where
    EBEnd :: EExec f a (ETagR y) -> EBTrace f g x (EBS_F a) y
    EBFtoG :: EExec f a (ETagL v) -> EBTrace f g x (EBS_G (ETagR v)) y -> EBTrace f g x (EBS_F a) y
    EBGtoF :: EExec g b (ETagR v) -> EBTrace f g x (EBS_F (ETagL v)) y -> EBTrace f g x (EBS_G b) y
    EBGtoX :: EExec g b (ETagL w) -> EBTrace f g x (EBS_X w) y -> EBTrace f g x (EBS_G b) y
    EBXtoG :: EExec x w w' -> EBTrace f g x (EBS_G (ETagL w')) y -> EBTrace f g x (EBS_X w) y

type ELoopPrefix :: GoIExp -> GoIExp -> EAddr -> EAddr -> Type
data ELoopPrefix g x v w where
    ELPStart :: EExec g (ETagR v) (ETagL w) -> ELoopPrefix g x v w
    ELPStep :: ELoopPrefix g x v w -> EExec x w w1 -> EExec g (ETagL w1) (ETagL w2) -> ELoopPrefix g x v w2

closeELoopPrefix :: forall {g :: GoIExp} {x :: GoIExp} {v :: EAddr} {w :: EAddr} {v' :: EAddr}. ELoopPrefix g x v w -> EExecLoop g x w v' -> EExec (GEApp g x) v v'
closeELoopPrefix (ELPStart eg) lp = EExecAppEnter eg lp
closeELoopPrefix (ELPStep pre ex eg) lp = closeELoopPrefix pre (ELoopBounce ex eg lp)

egxLoopToTrace :: forall {f :: GoIExp} {g :: GoIExp} {x :: GoIExp} {w :: EAddr} {v' :: EAddr} {y :: EAddr}. EExecLoop g x w v' -> EBTrace f g x (EBS_F (ETagL v')) y -> EBTrace f g x (EBS_X w) y
egxLoopToTrace (ELoopExit ex eg) cont = EBXtoG ex (EBGtoF eg cont)
egxLoopToTrace (ELoopBounce ex eg rest) cont = EBXtoG ex (EBGtoX eg (egxLoopToTrace rest cont))

egxToTrace :: forall {f :: GoIExp} {g :: GoIExp} {x :: GoIExp} {v :: EAddr} {v' :: EAddr} {y :: EAddr}. EExec (GEApp g x) v v' -> EBTrace f g x (EBS_F (ETagL v')) y -> EBTrace f g x (EBS_G (ETagR v)) y
egxToTrace (EExecAppDirect eg) cont = EBGtoF eg cont
egxToTrace (EExecAppEnter eg lp) cont = EBGtoX eg (egxLoopToTrace lp cont)

ebRightLoopToTrace :: forall {f :: GoIExp} {g :: GoIExp} {x :: GoIExp} {v :: EAddr} {y :: EAddr}. EExecLoop f (GEApp g x) v y -> EBTrace f g x (EBS_G (ETagR v)) y
ebRightLoopToTrace (ELoopExit egx ef) = egxToTrace egx (EBEnd ef)
ebRightLoopToTrace (ELoopBounce egx ef rest) = egxToTrace egx (EBFtoG ef (ebRightLoopToTrace rest))

ebRightToTrace :: forall {f :: GoIExp} {g :: GoIExp} {x :: GoIExp} {u :: EAddr} {y :: EAddr}. EExec (GEApp f (GEApp g x)) u y -> EBTrace f g x (EBS_F (ETagR u)) y
ebRightToTrace (EExecAppDirect ef) = EBEnd ef
ebRightToTrace (EExecAppEnter ef lp) = EBFtoG ef (ebRightLoopToTrace lp)

ebTraceFromGLoop :: forall {f :: GoIExp} {g :: GoIExp} {x :: GoIExp} {v :: EAddr} {w :: EAddr} {y :: EAddr}. ELoopPrefix g x v w -> EBTrace f g x (EBS_X w) y -> EExecLoop f (GEApp g x) v y
ebTraceFromGLoop pre (EBXtoG ex (EBGtoF eg (EBEnd ef))) = ELoopExit (closeELoopPrefix pre (ELoopExit ex eg)) ef
ebTraceFromGLoop pre (EBXtoG ex (EBGtoF eg (EBFtoG ef tr))) = ELoopBounce (closeELoopPrefix pre (ELoopExit ex eg)) ef (ebTraceFromG tr)
ebTraceFromGLoop pre (EBXtoG ex (EBGtoX eg tr)) = ebTraceFromGLoop (ELPStep pre ex eg) tr

ebTraceFromG :: forall {f :: GoIExp} {g :: GoIExp} {x :: GoIExp} {v :: EAddr} {y :: EAddr}. EBTrace f g x (EBS_G (ETagR v)) y -> EExecLoop f (GEApp g x) v y
ebTraceFromG (EBGtoF eg (EBEnd ef)) = ELoopExit (EExecAppDirect eg) ef
ebTraceFromG (EBGtoF eg (EBFtoG ef tr)) = ELoopBounce (EExecAppDirect eg) ef (ebTraceFromG tr)
ebTraceFromG (EBGtoX eg tr) = ebTraceFromGLoop (ELPStart eg) tr

ebTraceToRight :: forall {f :: GoIExp} {g :: GoIExp} {x :: GoIExp} {u :: EAddr} {y :: EAddr}. EBTrace f g x (EBS_F (ETagR u)) y -> EExec (GEApp f (GEApp g x)) u y
ebTraceToRight (EBEnd ef) = EExecAppDirect ef
ebTraceToRight (EBFtoG ef tr) = EExecAppEnter ef (ebTraceFromG tr)

type EB2Cont :: GoIExp -> GoIExp -> GoIExp -> EAddr -> EAddr -> Type
data EB2Cont f g x out y where
    EB2OutDone :: EB2Cont f g x (ETagR y) y
    EB2OutToX :: EBTrace f g x (EBS_X w) y -> EB2Cont f g x (ETagL w) y

eb2LoopToTrace ::
    forall {f :: GoIExp} {g :: GoIExp} {x :: GoIExp} {b :: EAddr} {out :: EAddr} {y :: EAddr}.
    EExecLoop (GEApp (GEAtom EAB) f) g b out ->
    EB2Cont f g x out y ->
    EBTrace f g x (EBS_G b) y
eb2LoopToTrace (ELoopExit eg eb1) cont = case eb1ToView eb1 of
    EB1_X1 _ -> case cont of
        EB2OutToX tr -> EBGtoX eg tr
    EB1_LR ef -> case cont of
        EB2OutDone -> EBGtoF eg (EBEnd ef)
eb2LoopToTrace (ELoopBounce eg eb1 rest) cont = case eb1ToView eb1 of
    EB1_LL ef -> EBGtoF eg (EBFtoG ef (eb2LoopToTrace rest cont))

eb2ExecToTraceR ::
    forall {f :: GoIExp} {g :: GoIExp} {x :: GoIExp} {u :: EAddr} {out :: EAddr} {y :: EAddr}.
    EExec (GEApp (GEApp (GEAtom EAB) f) g) (ETagR u) out ->
    EB2Cont f g x out y ->
    EBTrace f g x (EBS_F (ETagR u)) y
eb2ExecToTraceR (EExecAppDirect eb1) cont = case eb1ToView eb1 of
    EB1_RR ef -> case cont of
        EB2OutDone -> EBEnd ef
eb2ExecToTraceR (EExecAppEnter eb1 lp) cont = case eb1ToView eb1 of
    EB1_RL ef -> EBFtoG ef (eb2LoopToTrace lp cont)

eb2ExecToTraceL ::
    forall {f :: GoIExp} {g :: GoIExp} {x :: GoIExp} {w :: EAddr} {out :: EAddr} {y :: EAddr}.
    EExec (GEApp (GEApp (GEAtom EAB) f) g) (ETagL w) out ->
    EB2Cont f g x out y ->
    EBTrace f g x (EBS_G (ETagL w)) y
eb2ExecToTraceL (EExecAppDirect eb1) _ = case eb1ToView eb1 of {}
eb2ExecToTraceL (EExecAppEnter eb1 lp) cont = case eb1ToView eb1 of
    EB1_X2 _ -> eb2LoopToTrace lp cont

ebLeftLoopToTrace :: forall {f :: GoIExp} {g :: GoIExp} {x :: GoIExp} {w :: EAddr} {y :: EAddr}. EExecLoop (GEApp (GEApp (GEAtom EAB) f) g) x w y -> EBTrace f g x (EBS_X w) y
ebLeftLoopToTrace (ELoopExit ex eb2) = EBXtoG ex (eb2ExecToTraceL eb2 EB2OutDone)
ebLeftLoopToTrace (ELoopBounce ex eb2 rest) = EBXtoG ex (eb2ExecToTraceL eb2 (EB2OutToX (ebLeftLoopToTrace rest)))

ebLeftToTrace :: forall {f :: GoIExp} {g :: GoIExp} {x :: GoIExp} {u :: EAddr} {y :: EAddr}. EExec (GEApp (GEApp (GEApp (GEAtom EAB) f) g) x) u y -> EBTrace f g x (EBS_F (ETagR u)) y
ebLeftToTrace (EExecAppDirect eb2) = eb2ExecToTraceR eb2 EB2OutDone
ebLeftToTrace (EExecAppEnter eb2 lp) = eb2ExecToTraceR eb2 (EB2OutToX (ebLeftLoopToTrace lp))

type EB2Prefix :: GoIExp -> GoIExp -> EAddr -> EAddr -> Type
data EB2Prefix f g a b where
    EB2P_FromF :: EExec f (ETagR u) (ETagL v) -> EB2Prefix f g (ETagR u) (ETagR v)
    EB2P_FromX :: IsEAddr w -> EB2Prefix f g (ETagL w) (ETagL w)
    EB2P_Step :: EB2Prefix f g a b0 -> EExec g b0 (ETagR v) -> EExec f (ETagL v) (ETagL v') -> EB2Prefix f g a (ETagR v')

closeEB2Prefix ::
    forall {f :: GoIExp} {g :: GoIExp} {a :: EAddr} {b :: EAddr} {out :: EAddr}.
    EB2Prefix f g a b ->
    EExecLoop (GEApp (GEAtom EAB) f) g b out ->
    EExec (GEApp (GEApp (GEAtom EAB) f) g) a out
closeEB2Prefix (EB2P_FromF ef) lp = EExecAppEnter (viewToEB1 (EB1_RL ef)) lp
closeEB2Prefix (EB2P_FromX iw) lp = EExecAppEnter (viewToEB1 (EB1_X2 iw)) lp
closeEB2Prefix (EB2P_Step pre eg ef) lp = closeEB2Prefix pre (ELoopBounce eg (viewToEB1 (EB1_LL ef)) lp)

ebTraceBuildB2R ::
    forall {f :: GoIExp} {g :: GoIExp} {x :: GoIExp} {u :: EAddr} {b :: EAddr} {y :: EAddr}.
    EB2Prefix f g (ETagR u) b ->
    EBTrace f g x (EBS_G b) y ->
    EExec (GEApp (GEApp (GEApp (GEAtom EAB) f) g) x) u y
ebTraceBuildB2R pre (EBGtoF eg (EBEnd ef)) =
    EExecAppDirect (closeEB2Prefix pre (ELoopExit eg (viewToEB1 (EB1_LR ef))))
ebTraceBuildB2R pre (EBGtoF eg (EBFtoG ef tr)) =
    ebTraceBuildB2R (EB2P_Step pre eg ef) tr
ebTraceBuildB2R pre (EBGtoX eg tr) =
    EExecAppEnter
        (closeEB2Prefix pre (ELoopExit eg (viewToEB1 (EB1_X1 (unETagLIs (eExecOut eg))))))
        (ebTraceToLeftLoop tr)

ebTraceBuildB2L ::
    forall {f :: GoIExp} {g :: GoIExp} {x :: GoIExp} {w0 :: EAddr} {w :: EAddr} {b :: EAddr} {y :: EAddr}.
    EExec x w0 w ->
    EB2Prefix f g (ETagL w) b ->
    EBTrace f g x (EBS_G b) y ->
    EExecLoop (GEApp (GEApp (GEAtom EAB) f) g) x w0 y
ebTraceBuildB2L ex pre (EBGtoF eg (EBEnd ef)) =
    ELoopExit ex (closeEB2Prefix pre (ELoopExit eg (viewToEB1 (EB1_LR ef))))
ebTraceBuildB2L ex pre (EBGtoF eg (EBFtoG ef tr)) =
    ebTraceBuildB2L ex (EB2P_Step pre eg ef) tr
ebTraceBuildB2L ex pre (EBGtoX eg tr) =
    ELoopBounce
        ex
        (closeEB2Prefix pre (ELoopExit eg (viewToEB1 (EB1_X1 (unETagLIs (eExecOut eg))))))
        (ebTraceToLeftLoop tr)

ebTraceToLeftLoop :: forall {f :: GoIExp} {g :: GoIExp} {x :: GoIExp} {w :: EAddr} {y :: EAddr}. EBTrace f g x (EBS_X w) y -> EExecLoop (GEApp (GEApp (GEAtom EAB) f) g) x w y
ebTraceToLeftLoop (EBXtoG ex tr) = ebTraceBuildB2L ex (EB2P_FromX (eExecOut ex)) tr

ebTraceToLeft :: forall {f :: GoIExp} {g :: GoIExp} {x :: GoIExp} {u :: EAddr} {y :: EAddr}. EBTrace f g x (EBS_F (ETagR u)) y -> EExec (GEApp (GEApp (GEApp (GEAtom EAB) f) g) x) u y
ebTraceToLeft (EBEnd ef) = EExecAppDirect (EExecAppDirect (viewToEB1 (EB1_RR ef)))
ebTraceToLeft (EBFtoG ef tr) = ebTraceBuildB2R (EB2P_FromF ef) tr

-- | Linear composition law @B f g x = f (g x)@ in 'GoIExp'.
expBLaw :: foreach (f :: GoIExp) (g :: GoIExp) (x :: GoIExp) -> GoIExpEqv (GEApp (GEApp (GEApp expB f) g) x) (GEApp f (GEApp g x))
expBLaw _ _ _ = MkGoIExpEqv (\ex -> ebTraceToRight (ebLeftToTrace ex)) (\ex -> ebTraceToLeft (ebRightToTrace ex))

-- ---- Shared two-argument trajectory (used for BOTH C and W laws!) ---------

data ECSlot
    = ECS_Res EAddr
    | ECS_X EAddr
    | ECS_Y EAddr
    deriving (Eq, Show)

type ECEdge :: GoIExp -> ECSlot -> ECSlot -> Type
data ECEdge h p q where
    ECE_RR :: EExec h (ETagR (ETagR u)) (ETagR (ETagR u')) -> ECEdge h (ECS_Res u) (ECS_Res u')
    ECE_RX :: EExec h (ETagR (ETagR u)) (ETagR (ETagL v)) -> ECEdge h (ECS_Res u) (ECS_X v)
    ECE_RY :: EExec h (ETagR (ETagR u)) (ETagL w) -> ECEdge h (ECS_Res u) (ECS_Y w)
    ECE_XR :: EExec h (ETagR (ETagL v)) (ETagR (ETagR u')) -> ECEdge h (ECS_X v) (ECS_Res u')
    ECE_XX :: EExec h (ETagR (ETagL v)) (ETagR (ETagL v')) -> ECEdge h (ECS_X v) (ECS_X v')
    ECE_XY :: EExec h (ETagR (ETagL v)) (ETagL w) -> ECEdge h (ECS_X v) (ECS_Y w)
    ECE_YR :: EExec h (ETagL w) (ETagR (ETagR u')) -> ECEdge h (ECS_Y w) (ECS_Res u')
    ECE_YX :: EExec h (ETagL w) (ETagR (ETagL v)) -> ECEdge h (ECS_Y w) (ECS_X v)
    ECE_YY :: EExec h (ETagL w) (ETagL w') -> ECEdge h (ECS_Y w) (ECS_Y w')

type ECTrace :: GoIExp -> GoIExp -> GoIExp -> ECSlot -> EAddr -> Type
data ECTrace h x y p r where
    ECT_End :: ECEdge h p (ECS_Res r) -> ECTrace h x y p r
    ECT_X :: ECEdge h p (ECS_X v) -> EExec x v v' -> ECTrace h x y (ECS_X v') r -> ECTrace h x y p r
    ECT_Y :: ECEdge h p (ECS_Y w) -> EExec y w w' -> ECTrace h x y (ECS_Y w') r -> ECTrace h x y p r

type ECInnerCont :: GoIExp -> GoIExp -> GoIExp -> EAddr -> EAddr -> Type
data ECInnerCont h x y out r where
    ECI_Done :: ECInnerCont h x y (ETagR r) r
    ECI_ToX :: EExec x v v' -> ECTrace h x y (ECS_X v') r -> ECInnerCont h x y (ETagL v) r

ecLoopWithEdge ::
    forall {h :: GoIExp} {x :: GoIExp} {y :: GoIExp} {p :: ECSlot} {w :: EAddr} {out :: EAddr} {r :: EAddr}.
    ECEdge h p (ECS_Y w) ->
    EExecLoop h y w out ->
    ECInnerCont h x y out r ->
    ECTrace h x y p r
ecLoopWithEdge edge (ELoopExit ey eh) cont = case cont of
    ECI_Done -> ECT_Y edge ey (ECT_End (ECE_YR eh))
    ECI_ToX ex tr -> ECT_Y edge ey (ECT_X (ECE_YX eh) ex tr)
ecLoopWithEdge edge (ELoopBounce ey eh rest) cont =
    ECT_Y edge ey (ecLoopWithEdge (ECE_YY eh) rest cont)

ecInnerToTraceR ::
    forall {h :: GoIExp} {x :: GoIExp} {y :: GoIExp} {u :: EAddr} {out :: EAddr} {r :: EAddr}.
    EExec (GEApp h y) (ETagR u) out ->
    ECInnerCont h x y out r ->
    ECTrace h x y (ECS_Res u) r
ecInnerToTraceR (EExecAppDirect eh) cont = case cont of
    ECI_Done -> ECT_End (ECE_RR eh)
    ECI_ToX ex tr -> ECT_X (ECE_RX eh) ex tr
ecInnerToTraceR (EExecAppEnter eh lp) cont = ecLoopWithEdge (ECE_RY eh) lp cont

ecInnerToTraceX ::
    forall {h :: GoIExp} {x :: GoIExp} {y :: GoIExp} {v :: EAddr} {out :: EAddr} {r :: EAddr}.
    EExec (GEApp h y) (ETagL v) out ->
    ECInnerCont h x y out r ->
    ECTrace h x y (ECS_X v) r
ecInnerToTraceX (EExecAppDirect eh) cont = case cont of
    ECI_Done -> ECT_End (ECE_XR eh)
    ECI_ToX ex tr -> ECT_X (ECE_XX eh) ex tr
ecInnerToTraceX (EExecAppEnter eh lp) cont = ecLoopWithEdge (ECE_XY eh) lp cont

ecOuterLoopToTrace ::
    forall {h :: GoIExp} {x :: GoIExp} {y :: GoIExp} {v :: EAddr} {r :: EAddr}.
    EExecLoop (GEApp h y) x v r ->
    ECInnerCont h x y (ETagL v) r
ecOuterLoopToTrace (ELoopExit ex ehy) = ECI_ToX ex (ecInnerToTraceX ehy ECI_Done)
ecOuterLoopToTrace (ELoopBounce ex ehy rest) = ECI_ToX ex (ecInnerToTraceX ehy (ecOuterLoopToTrace rest))

nestedToECTrace :: forall {h :: GoIExp} {x :: GoIExp} {y :: GoIExp} {u :: EAddr} {r :: EAddr}. EExec (GEApp (GEApp h y) x) u r -> ECTrace h x y (ECS_Res u) r
nestedToECTrace (EExecAppDirect ehy) = ecInnerToTraceR ehy ECI_Done
nestedToECTrace (EExecAppEnter ehy lp) = ecInnerToTraceR ehy (ecOuterLoopToTrace lp)

type ECInnerPrefix :: GoIExp -> GoIExp -> EAddr -> EAddr -> Type
data ECInnerPrefix h y a w where
    ECIP_Start :: EExec h (ETagR a) (ETagL w) -> ECInnerPrefix h y a w
    ECIP_Step :: ECInnerPrefix h y a w0 -> EExec y w0 w1 -> EExec h (ETagL w1) (ETagL w2) -> ECInnerPrefix h y a w2

closeECInnerPrefix ::
    forall {h :: GoIExp} {y :: GoIExp} {a :: EAddr} {w :: EAddr} {out :: EAddr}.
    ECInnerPrefix h y a w ->
    EExecLoop h y w out ->
    EExec (GEApp h y) a out
closeECInnerPrefix (ECIP_Start eh) lp = EExecAppEnter eh lp
closeECInnerPrefix (ECIP_Step pre ey eh) lp = closeECInnerPrefix pre (ELoopBounce ey eh lp)

ecTraceBuildInnerR ::
    forall {h :: GoIExp} {x :: GoIExp} {y :: GoIExp} {u :: EAddr} {w :: EAddr} {w' :: EAddr} {r :: EAddr}.
    ECInnerPrefix h y (ETagR u) w ->
    EExec y w w' ->
    ECTrace h x y (ECS_Y w') r ->
    EExec (GEApp (GEApp h y) x) u r
ecTraceBuildInnerR pre ey (ECT_End (ECE_YR eh)) =
    EExecAppDirect (closeECInnerPrefix pre (ELoopExit ey eh))
ecTraceBuildInnerR pre ey (ECT_X (ECE_YX eh) ex tr) =
    EExecAppEnter (closeECInnerPrefix pre (ELoopExit ey eh)) (ecTraceToNestedLoop ex tr)
ecTraceBuildInnerR pre ey (ECT_Y (ECE_YY eh) ey2 tr) =
    ecTraceBuildInnerR (ECIP_Step pre ey eh) ey2 tr

ecTraceBuildInnerX ::
    forall {h :: GoIExp} {x :: GoIExp} {y :: GoIExp} {v0 :: EAddr} {v :: EAddr} {w :: EAddr} {w' :: EAddr} {r :: EAddr}.
    EExec x v0 v ->
    ECInnerPrefix h y (ETagL v) w ->
    EExec y w w' ->
    ECTrace h x y (ECS_Y w') r ->
    EExecLoop (GEApp h y) x v0 r
ecTraceBuildInnerX ex0 pre ey (ECT_End (ECE_YR eh)) =
    ELoopExit ex0 (closeECInnerPrefix pre (ELoopExit ey eh))
ecTraceBuildInnerX ex0 pre ey (ECT_X (ECE_YX eh) ex tr) =
    ELoopBounce ex0 (closeECInnerPrefix pre (ELoopExit ey eh)) (ecTraceToNestedLoop ex tr)
ecTraceBuildInnerX ex0 pre ey (ECT_Y (ECE_YY eh) ey2 tr) =
    ecTraceBuildInnerX ex0 (ECIP_Step pre ey eh) ey2 tr

ecTraceToNestedLoop ::
    forall {h :: GoIExp} {x :: GoIExp} {y :: GoIExp} {v0 :: EAddr} {v :: EAddr} {r :: EAddr}.
    EExec x v0 v ->
    ECTrace h x y (ECS_X v) r ->
    EExecLoop (GEApp h y) x v0 r
ecTraceToNestedLoop ex0 (ECT_End (ECE_XR eh)) = ELoopExit ex0 (EExecAppDirect eh)
ecTraceToNestedLoop ex0 (ECT_X (ECE_XX eh) ex tr) = ELoopBounce ex0 (EExecAppDirect eh) (ecTraceToNestedLoop ex tr)
ecTraceToNestedLoop ex0 (ECT_Y (ECE_XY eh) ey tr) = ecTraceBuildInnerX ex0 (ECIP_Start eh) ey tr

ecTraceToNested :: forall {h :: GoIExp} {x :: GoIExp} {y :: GoIExp} {u :: EAddr} {r :: EAddr}. ECTrace h x y (ECS_Res u) r -> EExec (GEApp (GEApp h y) x) u r
ecTraceToNested (ECT_End (ECE_RR eh)) = EExecAppDirect (EExecAppDirect eh)
ecTraceToNested (ECT_X (ECE_RX eh) ex tr) = EExecAppEnter (EExecAppDirect eh) (ecTraceToNestedLoop ex tr)
ecTraceToNested (ECT_Y (ECE_RY eh) ey tr) = ecTraceBuildInnerR (ECIP_Start eh) ey tr

-- ---- Law 3: C f x y = f y x -----------------------------------------------

type EC1After :: GoIExp -> EAddr -> EAddr -> Type
data EC1After f src b where
    EC1AfterRR :: EExec f src (ETagR (ETagR u')) -> EC1After f src (ETagR (ETagR u'))
    EC1AfterRL :: EExec f src (ETagR (ETagL v')) -> EC1After f src (ETagL v')
    EC1AfterL :: EExec f src (ETagL w') -> EC1After f src (ETagR (ETagL w'))

ec1After ::
    forall {f :: GoIExp} {src :: EAddr} {v :: EAddr} {b :: EAddr}.
    EExec f src v ->
    evalEC (ETagL v) :~: Just (ETagR b) ->
    EC1After f src b
ec1After ef eq = case eExecOut ef of
    MkIsEAddr (EBase _) -> case eq of {}
    MkIsEAddr (EPair _ _) -> case eq of {}
    MkIsEAddr (ETagL _) -> case eq of
        Refl -> EC1AfterL ef
    MkIsEAddr (ETagR (EBase _)) -> case eq of {}
    MkIsEAddr (ETagR (EPair _ _)) -> case eq of {}
    MkIsEAddr (ETagR (ETagR _)) -> case eq of
        Refl -> EC1AfterRR ef
    MkIsEAddr (ETagR (ETagL _)) -> case eq of
        Refl -> EC1AfterRL ef

ec1NoLoop :: forall {f :: GoIExp} {src :: EAddr} {v :: EAddr} {u :: EAddr} {r :: Type}. EExec f src v -> evalEC (ETagL v) :~: Just (ETagL u) -> r
ec1NoLoop ef eq = case eExecOut ef of
    MkIsEAddr (EBase _) -> case eq of {}
    MkIsEAddr (EPair _ _) -> case eq of {}
    MkIsEAddr (ETagL _) -> case eq of {}
    MkIsEAddr (ETagR (EBase _)) -> case eq of {}
    MkIsEAddr (ETagR (EPair _ _)) -> case eq of {}
    MkIsEAddr (ETagR (ETagR _)) -> case eq of {}
    MkIsEAddr (ETagR (ETagL _)) -> case eq of {}

mkEC1RR :: forall {f :: GoIExp} {u :: EAddr} {u' :: EAddr}. EExec f (ETagR (ETagR u)) (ETagR (ETagR u')) -> EExec (GEApp (GEAtom EAC) f) (ETagR (ETagR u)) (ETagR (ETagR u'))
mkEC1RR ef = case eExecIn ef of
    MkIsEAddr (ETagR (ETagR u)) -> case eExecOut ef of
        MkIsEAddr (ETagR (ETagR u')) ->
            EExecAppEnter
                (EExecAtom (MkIsEAddr (ETagR (ETagR (ETagR u)))) (MkIsEAddr (ETagL (ETagR (ETagR u)))) Refl)
                (ELoopExit ef (EExecAtom (MkIsEAddr (ETagL (ETagR (ETagR u')))) (MkIsEAddr (ETagR (ETagR (ETagR u')))) Refl))

mkEC1RX :: forall {f :: GoIExp} {u :: EAddr} {v :: EAddr}. EExec f (ETagR (ETagR u)) (ETagR (ETagL v)) -> EExec (GEApp (GEAtom EAC) f) (ETagR (ETagR u)) (ETagL v)
mkEC1RX ef = case eExecIn ef of
    MkIsEAddr (ETagR (ETagR u)) -> case eExecOut ef of
        MkIsEAddr (ETagR (ETagL v)) ->
            EExecAppEnter
                (EExecAtom (MkIsEAddr (ETagR (ETagR (ETagR u)))) (MkIsEAddr (ETagL (ETagR (ETagR u)))) Refl)
                (ELoopExit ef (EExecAtom (MkIsEAddr (ETagL (ETagR (ETagL v)))) (MkIsEAddr (ETagR (ETagL v))) Refl))

mkEC1RY :: forall {f :: GoIExp} {u :: EAddr} {w :: EAddr}. EExec f (ETagR (ETagR u)) (ETagL w) -> EExec (GEApp (GEAtom EAC) f) (ETagR (ETagR u)) (ETagR (ETagL w))
mkEC1RY ef = case eExecIn ef of
    MkIsEAddr (ETagR (ETagR u)) -> case eExecOut ef of
        MkIsEAddr (ETagL w) ->
            EExecAppEnter
                (EExecAtom (MkIsEAddr (ETagR (ETagR (ETagR u)))) (MkIsEAddr (ETagL (ETagR (ETagR u)))) Refl)
                (ELoopExit ef (EExecAtom (MkIsEAddr (ETagL (ETagL w))) (MkIsEAddr (ETagR (ETagR (ETagL w)))) Refl))

mkEC1XR :: forall {f :: GoIExp} {v :: EAddr} {u' :: EAddr}. EExec f (ETagR (ETagL v)) (ETagR (ETagR u')) -> EExec (GEApp (GEAtom EAC) f) (ETagL v) (ETagR (ETagR u'))
mkEC1XR ef = case eExecIn ef of
    MkIsEAddr (ETagR (ETagL v)) -> case eExecOut ef of
        MkIsEAddr (ETagR (ETagR u')) ->
            EExecAppEnter
                (EExecAtom (MkIsEAddr (ETagR (ETagL v))) (MkIsEAddr (ETagL (ETagR (ETagL v)))) Refl)
                (ELoopExit ef (EExecAtom (MkIsEAddr (ETagL (ETagR (ETagR u')))) (MkIsEAddr (ETagR (ETagR (ETagR u')))) Refl))

mkEC1XX :: forall {f :: GoIExp} {v :: EAddr} {v' :: EAddr}. EExec f (ETagR (ETagL v)) (ETagR (ETagL v')) -> EExec (GEApp (GEAtom EAC) f) (ETagL v) (ETagL v')
mkEC1XX ef = case eExecIn ef of
    MkIsEAddr (ETagR (ETagL v)) -> case eExecOut ef of
        MkIsEAddr (ETagR (ETagL v')) ->
            EExecAppEnter
                (EExecAtom (MkIsEAddr (ETagR (ETagL v))) (MkIsEAddr (ETagL (ETagR (ETagL v)))) Refl)
                (ELoopExit ef (EExecAtom (MkIsEAddr (ETagL (ETagR (ETagL v')))) (MkIsEAddr (ETagR (ETagL v'))) Refl))

mkEC1XY :: forall {f :: GoIExp} {v :: EAddr} {w :: EAddr}. EExec f (ETagR (ETagL v)) (ETagL w) -> EExec (GEApp (GEAtom EAC) f) (ETagL v) (ETagR (ETagL w))
mkEC1XY ef = case eExecIn ef of
    MkIsEAddr (ETagR (ETagL v)) -> case eExecOut ef of
        MkIsEAddr (ETagL w) ->
            EExecAppEnter
                (EExecAtom (MkIsEAddr (ETagR (ETagL v))) (MkIsEAddr (ETagL (ETagR (ETagL v)))) Refl)
                (ELoopExit ef (EExecAtom (MkIsEAddr (ETagL (ETagL w))) (MkIsEAddr (ETagR (ETagR (ETagL w)))) Refl))

mkEC1YR :: forall {f :: GoIExp} {w :: EAddr} {u' :: EAddr}. EExec f (ETagL w) (ETagR (ETagR u')) -> EExec (GEApp (GEAtom EAC) f) (ETagR (ETagL w)) (ETagR (ETagR u'))
mkEC1YR ef = case eExecIn ef of
    MkIsEAddr (ETagL w) -> case eExecOut ef of
        MkIsEAddr (ETagR (ETagR u')) ->
            EExecAppEnter
                (EExecAtom (MkIsEAddr (ETagR (ETagR (ETagL w)))) (MkIsEAddr (ETagL (ETagL w))) Refl)
                (ELoopExit ef (EExecAtom (MkIsEAddr (ETagL (ETagR (ETagR u')))) (MkIsEAddr (ETagR (ETagR (ETagR u')))) Refl))

mkEC1YX :: forall {f :: GoIExp} {w :: EAddr} {v :: EAddr}. EExec f (ETagL w) (ETagR (ETagL v)) -> EExec (GEApp (GEAtom EAC) f) (ETagR (ETagL w)) (ETagL v)
mkEC1YX ef = case eExecIn ef of
    MkIsEAddr (ETagL w) -> case eExecOut ef of
        MkIsEAddr (ETagR (ETagL v)) ->
            EExecAppEnter
                (EExecAtom (MkIsEAddr (ETagR (ETagR (ETagL w)))) (MkIsEAddr (ETagL (ETagL w))) Refl)
                (ELoopExit ef (EExecAtom (MkIsEAddr (ETagL (ETagR (ETagL v)))) (MkIsEAddr (ETagR (ETagL v))) Refl))

mkEC1YY :: forall {f :: GoIExp} {w :: EAddr} {w' :: EAddr}. EExec f (ETagL w) (ETagL w') -> EExec (GEApp (GEAtom EAC) f) (ETagR (ETagL w)) (ETagR (ETagL w'))
mkEC1YY ef = case eExecIn ef of
    MkIsEAddr (ETagL w) -> case eExecOut ef of
        MkIsEAddr (ETagL w') ->
            EExecAppEnter
                (EExecAtom (MkIsEAddr (ETagR (ETagR (ETagL w)))) (MkIsEAddr (ETagL (ETagL w))) Refl)
                (ELoopExit ef (EExecAtom (MkIsEAddr (ETagL (ETagL w'))) (MkIsEAddr (ETagR (ETagR (ETagL w')))) Refl))

unEC1RR :: forall {f :: GoIExp} {u :: EAddr} {u' :: EAddr}. EExec (GEApp (GEAtom EAC) f) (ETagR (ETagR u)) (ETagR (ETagR u')) -> EExec f (ETagR (ETagR u)) (ETagR (ETagR u'))
unEC1RR (EExecAppDirect (EExecAtom _ _ eq)) = case eq of {}
unEC1RR (EExecAppEnter (EExecAtom _ _ Refl) (ELoopExit ef (EExecAtom _ _ eq))) = case ec1After ef eq of
    EC1AfterRR ef' -> ef'
unEC1RR (EExecAppEnter (EExecAtom _ _ Refl) (ELoopBounce ef (EExecAtom _ _ eq) _)) = ec1NoLoop ef eq

unEC1RX :: forall {f :: GoIExp} {u :: EAddr} {v :: EAddr}. EExec (GEApp (GEAtom EAC) f) (ETagR (ETagR u)) (ETagL v) -> EExec f (ETagR (ETagR u)) (ETagR (ETagL v))
unEC1RX (EExecAppDirect (EExecAtom _ _ eq)) = case eq of {}
unEC1RX (EExecAppEnter (EExecAtom _ _ Refl) (ELoopExit ef (EExecAtom _ _ eq))) = case ec1After ef eq of
    EC1AfterRL ef' -> ef'
unEC1RX (EExecAppEnter (EExecAtom _ _ Refl) (ELoopBounce ef (EExecAtom _ _ eq) _)) = ec1NoLoop ef eq

unEC1RY :: forall {f :: GoIExp} {u :: EAddr} {w :: EAddr}. EExec (GEApp (GEAtom EAC) f) (ETagR (ETagR u)) (ETagR (ETagL w)) -> EExec f (ETagR (ETagR u)) (ETagL w)
unEC1RY (EExecAppDirect (EExecAtom _ _ eq)) = case eq of {}
unEC1RY (EExecAppEnter (EExecAtom _ _ Refl) (ELoopExit ef (EExecAtom _ _ eq))) = case ec1After ef eq of
    EC1AfterL ef' -> ef'
unEC1RY (EExecAppEnter (EExecAtom _ _ Refl) (ELoopBounce ef (EExecAtom _ _ eq) _)) = ec1NoLoop ef eq

unEC1XR :: forall {f :: GoIExp} {v :: EAddr} {u' :: EAddr}. EExec (GEApp (GEAtom EAC) f) (ETagL v) (ETagR (ETagR u')) -> EExec f (ETagR (ETagL v)) (ETagR (ETagR u'))
unEC1XR (EExecAppDirect (EExecAtom _ _ eq)) = case eq of {}
unEC1XR (EExecAppEnter (EExecAtom _ _ Refl) (ELoopExit ef (EExecAtom _ _ eq))) = case ec1After ef eq of
    EC1AfterRR ef' -> ef'
unEC1XR (EExecAppEnter (EExecAtom _ _ Refl) (ELoopBounce ef (EExecAtom _ _ eq) _)) = ec1NoLoop ef eq

unEC1XX :: forall {f :: GoIExp} {v :: EAddr} {v' :: EAddr}. EExec (GEApp (GEAtom EAC) f) (ETagL v) (ETagL v') -> EExec f (ETagR (ETagL v)) (ETagR (ETagL v'))
unEC1XX (EExecAppDirect (EExecAtom _ _ eq)) = case eq of {}
unEC1XX (EExecAppEnter (EExecAtom _ _ Refl) (ELoopExit ef (EExecAtom _ _ eq))) = case ec1After ef eq of
    EC1AfterRL ef' -> ef'
unEC1XX (EExecAppEnter (EExecAtom _ _ Refl) (ELoopBounce ef (EExecAtom _ _ eq) _)) = ec1NoLoop ef eq

unEC1XY :: forall {f :: GoIExp} {v :: EAddr} {w :: EAddr}. EExec (GEApp (GEAtom EAC) f) (ETagL v) (ETagR (ETagL w)) -> EExec f (ETagR (ETagL v)) (ETagL w)
unEC1XY (EExecAppDirect (EExecAtom _ _ eq)) = case eq of {}
unEC1XY (EExecAppEnter (EExecAtom _ _ Refl) (ELoopExit ef (EExecAtom _ _ eq))) = case ec1After ef eq of
    EC1AfterL ef' -> ef'
unEC1XY (EExecAppEnter (EExecAtom _ _ Refl) (ELoopBounce ef (EExecAtom _ _ eq) _)) = ec1NoLoop ef eq

unEC1YR :: forall {f :: GoIExp} {w :: EAddr} {u' :: EAddr}. EExec (GEApp (GEAtom EAC) f) (ETagR (ETagL w)) (ETagR (ETagR u')) -> EExec f (ETagL w) (ETagR (ETagR u'))
unEC1YR (EExecAppDirect (EExecAtom _ _ eq)) = case eq of {}
unEC1YR (EExecAppEnter (EExecAtom _ _ Refl) (ELoopExit ef (EExecAtom _ _ eq))) = case ec1After ef eq of
    EC1AfterRR ef' -> ef'
unEC1YR (EExecAppEnter (EExecAtom _ _ Refl) (ELoopBounce ef (EExecAtom _ _ eq) _)) = ec1NoLoop ef eq

unEC1YX :: forall {f :: GoIExp} {w :: EAddr} {v :: EAddr}. EExec (GEApp (GEAtom EAC) f) (ETagR (ETagL w)) (ETagL v) -> EExec f (ETagL w) (ETagR (ETagL v))
unEC1YX (EExecAppDirect (EExecAtom _ _ eq)) = case eq of {}
unEC1YX (EExecAppEnter (EExecAtom _ _ Refl) (ELoopExit ef (EExecAtom _ _ eq))) = case ec1After ef eq of
    EC1AfterRL ef' -> ef'
unEC1YX (EExecAppEnter (EExecAtom _ _ Refl) (ELoopBounce ef (EExecAtom _ _ eq) _)) = ec1NoLoop ef eq

unEC1YY :: forall {f :: GoIExp} {w :: EAddr} {w' :: EAddr}. EExec (GEApp (GEAtom EAC) f) (ETagR (ETagL w)) (ETagR (ETagL w')) -> EExec f (ETagL w) (ETagL w')
unEC1YY (EExecAppDirect (EExecAtom _ _ eq)) = case eq of {}
unEC1YY (EExecAppEnter (EExecAtom _ _ Refl) (ELoopExit ef (EExecAtom _ _ eq))) = case ec1After ef eq of
    EC1AfterL ef' -> ef'
unEC1YY (EExecAppEnter (EExecAtom _ _ Refl) (ELoopBounce ef (EExecAtom _ _ eq) _)) = ec1NoLoop ef eq

ecTraceSwapR :: forall {f :: GoIExp} {x :: GoIExp} {y :: GoIExp} {u :: EAddr} {r :: EAddr}. ECTrace f x y (ECS_Res u) r -> ECTrace (GEApp (GEAtom EAC) f) y x (ECS_Res u) r
ecTraceSwapR (ECT_End (ECE_RR ef)) = ECT_End (ECE_RR (mkEC1RR ef))
ecTraceSwapR (ECT_X (ECE_RX ef) ex tr) = ECT_Y (ECE_RY (mkEC1RX ef)) ex (ecTraceSwapX tr)
ecTraceSwapR (ECT_Y (ECE_RY ef) ey tr) = ECT_X (ECE_RX (mkEC1RY ef)) ey (ecTraceSwapY tr)

ecTraceSwapX :: forall {f :: GoIExp} {x :: GoIExp} {y :: GoIExp} {v :: EAddr} {r :: EAddr}. ECTrace f x y (ECS_X v) r -> ECTrace (GEApp (GEAtom EAC) f) y x (ECS_Y v) r
ecTraceSwapX (ECT_End (ECE_XR ef)) = ECT_End (ECE_YR (mkEC1XR ef))
ecTraceSwapX (ECT_X (ECE_XX ef) ex tr) = ECT_Y (ECE_YY (mkEC1XX ef)) ex (ecTraceSwapX tr)
ecTraceSwapX (ECT_Y (ECE_XY ef) ey tr) = ECT_X (ECE_YX (mkEC1XY ef)) ey (ecTraceSwapY tr)

ecTraceSwapY :: forall {f :: GoIExp} {x :: GoIExp} {y :: GoIExp} {w :: EAddr} {r :: EAddr}. ECTrace f x y (ECS_Y w) r -> ECTrace (GEApp (GEAtom EAC) f) y x (ECS_X w) r
ecTraceSwapY (ECT_End (ECE_YR ef)) = ECT_End (ECE_XR (mkEC1YR ef))
ecTraceSwapY (ECT_X (ECE_YX ef) ex tr) = ECT_Y (ECE_XY (mkEC1YX ef)) ex (ecTraceSwapX tr)
ecTraceSwapY (ECT_Y (ECE_YY ef) ey tr) = ECT_X (ECE_XX (mkEC1YY ef)) ey (ecTraceSwapY tr)

ecTraceUnswapR :: forall {f :: GoIExp} {x :: GoIExp} {y :: GoIExp} {u :: EAddr} {r :: EAddr}. ECTrace (GEApp (GEAtom EAC) f) y x (ECS_Res u) r -> ECTrace f x y (ECS_Res u) r
ecTraceUnswapR (ECT_End (ECE_RR ef)) = ECT_End (ECE_RR (unEC1RR ef))
ecTraceUnswapR (ECT_X (ECE_RX ef) ey tr) = ECT_Y (ECE_RY (unEC1RY ef)) ey (ecTraceUnswapX tr)
ecTraceUnswapR (ECT_Y (ECE_RY ef) ex tr) = ECT_X (ECE_RX (unEC1RX ef)) ex (ecTraceUnswapY tr)

ecTraceUnswapX :: forall {f :: GoIExp} {x :: GoIExp} {y :: GoIExp} {w :: EAddr} {r :: EAddr}. ECTrace (GEApp (GEAtom EAC) f) y x (ECS_X w) r -> ECTrace f x y (ECS_Y w) r
ecTraceUnswapX (ECT_End (ECE_XR ef)) = ECT_End (ECE_YR (unEC1YR ef))
ecTraceUnswapX (ECT_X (ECE_XX ef) ey tr) = ECT_Y (ECE_YY (unEC1YY ef)) ey (ecTraceUnswapX tr)
ecTraceUnswapX (ECT_Y (ECE_XY ef) ex tr) = ECT_X (ECE_YX (unEC1YX ef)) ex (ecTraceUnswapY tr)

ecTraceUnswapY :: forall {f :: GoIExp} {x :: GoIExp} {y :: GoIExp} {v :: EAddr} {r :: EAddr}. ECTrace (GEApp (GEAtom EAC) f) y x (ECS_Y v) r -> ECTrace f x y (ECS_X v) r
ecTraceUnswapY (ECT_End (ECE_YR ef)) = ECT_End (ECE_XR (unEC1XR ef))
ecTraceUnswapY (ECT_X (ECE_YX ef) ey tr) = ECT_Y (ECE_XY (unEC1XY ef)) ey (ecTraceUnswapX tr)
ecTraceUnswapY (ECT_Y (ECE_YY ef) ex tr) = ECT_X (ECE_XX (unEC1XX ef)) ex (ecTraceUnswapY tr)

-- | Linear exchange law @C f x y = f y x@ in 'GoIExp'.
expCLaw :: foreach (f :: GoIExp) (x :: GoIExp) (y :: GoIExp) -> GoIExpEqv (GEApp (GEApp (GEApp expC f) x) y) (GEApp (GEApp f y) x)
expCLaw _ _ _ =
    MkGoIExpEqv
        (\ex -> ecTraceToNested (ecTraceUnswapR (nestedToECTrace ex)))
        (\ex -> ecTraceToNested (ecTraceSwapR (nestedToECTrace ex)))

-- ---- Law 4: K x (!y) = x --------------------------------------------------

expKFwd :: forall {x :: GoIExp} {y :: GoIExp} {a :: EAddr} {b :: EAddr}. EExec (GEApp (GEApp (GEAtom EAK) x) (GEBang y)) a b -> EExec x a b
expKFwd (EExecAppDirect (EExecAppDirect (EExecAtom _ _ eq))) = case eq of {}
expKFwd (EExecAppDirect (EExecAppEnter (EExecAtom _ _ Refl) (ELoopExit ex (EExecAtom _ _ Refl)))) = ex
expKFwd (EExecAppDirect (EExecAppEnter (EExecAtom _ _ Refl) (ELoopBounce _ (EExecAtom _ _ eq) _))) = case eq of {}
expKFwd (EExecAppEnter (EExecAppDirect (EExecAtom _ _ eq)) _) = case eq of {}
expKFwd (EExecAppEnter (EExecAppEnter (EExecAtom _ _ Refl) (ELoopExit _ (EExecAtom _ _ eq))) _) = case eq of {}
expKFwd (EExecAppEnter (EExecAppEnter (EExecAtom _ _ Refl) (ELoopBounce _ (EExecAtom _ _ eq) _)) _) = case eq of {}

expKBwd :: forall {x :: GoIExp} {y :: GoIExp} {a :: EAddr} {b :: EAddr}. EExec x a b -> EExec (GEApp (GEApp (GEAtom EAK) x) (GEBang y)) a b
expKBwd ex = case eExecIn ex of
    MkIsEAddr a -> case eExecOut ex of
        MkIsEAddr b ->
            EExecAppDirect
                ( EExecAppEnter
                    (EExecAtom (MkIsEAddr (ETagR (ETagR a))) (MkIsEAddr (ETagL a)) Refl)
                    (ELoopExit ex (EExecAtom (MkIsEAddr (ETagL b)) (MkIsEAddr (ETagR (ETagR b))) Refl))
                )

-- | Exponential weakening law @K x (!y) = x@ in 'GoIExp'.
expKLaw :: forall (y :: GoIExp). foreach (x :: GoIExp) -> GoIExpEqv (GEApp (GEApp expK x) (GEBang y)) x
expKLaw _ = MkGoIExpEqv expKFwd expKBwd

-- ---- Law 5: W x (!y) = x (!y) (!y) (copy-free contraction via ECTrace!) ---

-- | Classify any exit of @evalEW (ETagL v) = Just (ETagR b)@.
type EW1After :: GoIExp -> EAddr -> EAddr -> Type
data EW1After x src b where
    EW1AfterRes :: EExec x src (ETagR (ETagR u')) -> EW1After x src (ETagR u')
    EW1AfterY :: IsCopyTag k -> EExec x src (ETagL (EPair k w')) -> EW1After x src (ETagL (EPair (CTL k) w'))
    EW1AfterX :: IsCopyTag k -> EExec x src (ETagR (ETagL (EPair k v'))) -> EW1After x src (ETagL (EPair (CTR k) v'))

ew1After ::
    forall {x :: GoIExp} {src :: EAddr} {v :: EAddr} {b :: EAddr}.
    EExec x src v ->
    evalEW (ETagL v) :~: Just (ETagR b) ->
    EW1After x src b
ew1After ex eq = case eExecOut ex of
    MkIsEAddr (EBase _) -> case eq of {}
    MkIsEAddr (EPair _ _) -> case eq of {}
    MkIsEAddr (ETagL (EBase _)) -> case eq of {}
    MkIsEAddr (ETagL (ETagL _)) -> case eq of {}
    MkIsEAddr (ETagL (ETagR _)) -> case eq of {}
    MkIsEAddr (ETagL (EPair k _)) -> case eq of
        Refl -> EW1AfterY (MkIsCopyTag k) ex
    MkIsEAddr (ETagR (EBase _)) -> case eq of {}
    MkIsEAddr (ETagR (EPair _ _)) -> case eq of {}
    MkIsEAddr (ETagR (ETagR _)) -> case eq of
        Refl -> EW1AfterRes ex
    MkIsEAddr (ETagR (ETagL (EBase _))) -> case eq of {}
    MkIsEAddr (ETagR (ETagL (ETagL _))) -> case eq of {}
    MkIsEAddr (ETagR (ETagL (ETagR _))) -> case eq of {}
    MkIsEAddr (ETagR (ETagL (EPair k _))) -> case eq of
        Refl -> EW1AfterX (MkIsCopyTag k) ex

ew1NoLoop :: forall {x :: GoIExp} {src :: EAddr} {v :: EAddr} {u :: EAddr} {r :: Type}. EExec x src v -> evalEW (ETagL v) :~: Just (ETagL u) -> r
ew1NoLoop ex eq = case eExecOut ex of
    MkIsEAddr (EBase _) -> case eq of {}
    MkIsEAddr (EPair _ _) -> case eq of {}
    MkIsEAddr (ETagL (EBase _)) -> case eq of {}
    MkIsEAddr (ETagL (ETagL _)) -> case eq of {}
    MkIsEAddr (ETagL (ETagR _)) -> case eq of {}
    MkIsEAddr (ETagL (EPair _ _)) -> case eq of {}
    MkIsEAddr (ETagR (EBase _)) -> case eq of {}
    MkIsEAddr (ETagR (EPair _ _)) -> case eq of {}
    MkIsEAddr (ETagR (ETagR _)) -> case eq of {}
    MkIsEAddr (ETagR (ETagL (EBase _))) -> case eq of {}
    MkIsEAddr (ETagR (ETagL (ETagL _))) -> case eq of {}
    MkIsEAddr (ETagR (ETagL (ETagR _))) -> case eq of {}
    MkIsEAddr (ETagR (ETagL (EPair _ _))) -> case eq of {}

-- | Result of unpacking a single-hop @W1 = GEApp expW x@ exit to @ETagR r@ or @ETagL u@.
type EW1ToEdge :: GoIExp -> ECSlot -> EAddr -> Type
data EW1ToEdge x p out where
    EW1OutRes :: ECEdge x p (ECS_Res r) -> EW1ToEdge x p (ETagR r)
    EW1OutY :: IsCopyTag k -> ECEdge x p (ECS_Y (EPair k w)) -> EW1ToEdge x p (ETagL (EPair (CTL k) w))
    EW1OutX :: IsCopyTag k -> ECEdge x p (ECS_X (EPair k v)) -> EW1ToEdge x p (ETagL (EPair (CTR k) v))

ew1UnpackRes ::
    forall {x :: GoIExp} {u :: EAddr} {out :: EAddr}.
    EExec (GEApp (GEAtom EAW) x) (ETagR u) out ->
    EW1ToEdge x (ECS_Res u) out
ew1UnpackRes (EExecAppDirect (EExecAtom _ _ eq)) = case eq of {}
ew1UnpackRes (EExecAppEnter (EExecAtom _ _ Refl) (ELoopExit ex (EExecAtom _ _ eq))) = case ew1After ex eq of
    EW1AfterRes ex' -> EW1OutRes (ECE_RR ex')
    EW1AfterY ik ex' -> EW1OutY ik (ECE_RY ex')
    EW1AfterX ik ex' -> EW1OutX ik (ECE_RX ex')
ew1UnpackRes (EExecAppEnter (EExecAtom _ _ Refl) (ELoopBounce ex (EExecAtom _ _ eq) _)) = ew1NoLoop ex eq

ew1UnpackY ::
    forall {x :: GoIExp} {k :: CopyTag} {w :: EAddr} {out :: EAddr}.
    EExec (GEApp (GEAtom EAW) x) (ETagL (EPair (CTL k) w)) out ->
    EW1ToEdge x (ECS_Y (EPair k w)) out
ew1UnpackY (EExecAppDirect (EExecAtom _ _ eq)) = case eq of {}
ew1UnpackY (EExecAppEnter (EExecAtom _ _ Refl) (ELoopExit ex (EExecAtom _ _ eq))) = case ew1After ex eq of
    EW1AfterRes ex' -> EW1OutRes (ECE_YR ex')
    EW1AfterY ik ex' -> EW1OutY ik (ECE_YY ex')
    EW1AfterX ik ex' -> EW1OutX ik (ECE_YX ex')
ew1UnpackY (EExecAppEnter (EExecAtom _ _ Refl) (ELoopBounce ex (EExecAtom _ _ eq) _)) = ew1NoLoop ex eq

ew1UnpackX ::
    forall {x :: GoIExp} {k :: CopyTag} {v :: EAddr} {out :: EAddr}.
    EExec (GEApp (GEAtom EAW) x) (ETagL (EPair (CTR k) v)) out ->
    EW1ToEdge x (ECS_X (EPair k v)) out
ew1UnpackX (EExecAppDirect (EExecAtom _ _ eq)) = case eq of {}
ew1UnpackX (EExecAppEnter (EExecAtom _ _ Refl) (ELoopExit ex (EExecAtom _ _ eq))) = case ew1After ex eq of
    EW1AfterRes ex' -> EW1OutRes (ECE_XR ex')
    EW1AfterY ik ex' -> EW1OutY ik (ECE_XY ex')
    EW1AfterX ik ex' -> EW1OutX ik (ECE_XX ex')
ew1UnpackX (EExecAppEnter (EExecAtom _ _ Refl) (ELoopBounce ex (EExecAtom _ _ eq) _)) = ew1NoLoop ex eq

-- | Forward direction of @W@: translate @GEApp (GEApp expW x) (!y)@ loop into 'ECTrace'.
ewLoopToCTrace ::
    forall {x :: GoIExp} {y :: GoIExp} {p :: ECSlot} {u :: EAddr} {r :: EAddr}.
    EW1ToEdge x p (ETagL u) ->
    EExecLoop (GEApp (GEAtom EAW) x) (GEBang y) u r ->
    ECTrace x (GEBang y) (GEBang y) p r
ewLoopToCTrace (EW1OutY ik edge) (ELoopExit (EExecBang _ ey) ew1) = case ew1UnpackY ew1 of
    EW1OutRes edgeEnd -> ECT_Y edge (EExecBang ik ey) (ECT_End edgeEnd)
ewLoopToCTrace (EW1OutX ik edge) (ELoopExit (EExecBang _ ey) ew1) = case ew1UnpackX ew1 of
    EW1OutRes edgeEnd -> ECT_X edge (EExecBang ik ey) (ECT_End edgeEnd)
ewLoopToCTrace (EW1OutY ik edge) (ELoopBounce (EExecBang _ ey) ew1 rest) =
    ECT_Y edge (EExecBang ik ey) (ewLoopToCTrace (ew1UnpackY ew1) rest)
ewLoopToCTrace (EW1OutX ik edge) (ELoopBounce (EExecBang _ ey) ew1 rest) =
    ECT_X edge (EExecBang ik ey) (ewLoopToCTrace (ew1UnpackX ew1) rest)

ewLeftToCTrace ::
    forall {x :: GoIExp} {y :: GoIExp} {u :: EAddr} {r :: EAddr}.
    EExec (GEApp (GEApp (GEAtom EAW) x) (GEBang y)) u r ->
    ECTrace x (GEBang y) (GEBang y) (ECS_Res u) r
ewLeftToCTrace (EExecAppDirect ew1) = case ew1UnpackRes ew1 of
    EW1OutRes edge -> ECT_End edge
ewLeftToCTrace (EExecAppEnter ew1 lp) = ewLoopToCTrace (ew1UnpackRes ew1) lp

-- | Pack any 'ECEdge' @x@ with boxed @X@/@Y@ endpoints into a single-hop @W1 = GEApp expW x@ derivation.
mkEW1 ::
    forall {x :: GoIExp} {a :: EAddr} {b :: EAddr} {src :: EAddr} {dst :: EAddr}.
    IsEAddr a ->
    IsEAddr b ->
    evalEW (ETagR a) :~: Just (ETagL src) ->
    evalEW (ETagL dst) :~: Just (ETagR b) ->
    EExec x src dst ->
    EExec (GEApp (GEAtom EAW) x) a b
mkEW1 (MkIsEAddr a) (MkIsEAddr b) eqIn eqOut ex = case eExecIn ex of
    MkIsEAddr s -> case eExecOut ex of
        MkIsEAddr d ->
            EExecAppEnter
                (EExecAtom (MkIsEAddr (ETagR a)) (MkIsEAddr (ETagL s)) eqIn)
                (ELoopExit ex (EExecAtom (MkIsEAddr (ETagL d)) (MkIsEAddr (ETagR b)) eqOut))

-- | Backward direction of @W@: build @EExecLoop W1 (!y)@ from 'ECTrace' starting at @X@ or @Y@.
ecTraceToWLoopX ::
    forall {x :: GoIExp} {y :: GoIExp} {k :: CopyTag} {v0 :: EAddr} {v :: EAddr} {r :: EAddr}.
    IsCopyTag k ->
    EExec y v0 v ->
    ECTrace x (GEBang y) (GEBang y) (ECS_X (EPair k v)) r ->
    EExecLoop (GEApp (GEAtom EAW) x) (GEBang y) (EPair (CTR k) v0) r
ecTraceToWLoopX (MkIsCopyTag k) ey0 (ECT_End (ECE_XR ex)) = case eExecIn ex of
    MkIsEAddr (ETagR (ETagL (EPair _ v))) -> case eExecOut ex of
        MkIsEAddr (ETagR (ETagR r)) ->
            ELoopExit
                (EExecBang (MkIsCopyTag (CTR k)) ey0)
                (mkEW1 (MkIsEAddr (ETagL (EPair (CTR k) v))) (MkIsEAddr (ETagR r)) Refl Refl ex)
ecTraceToWLoopX (MkIsCopyTag k) ey0 (ECT_X (ECE_XX ex) (EExecBang (MkIsCopyTag k2) ey2) tr) = case eExecIn ex of
    MkIsEAddr (ETagR (ETagL (EPair _ v))) -> case eExecOut ex of
        MkIsEAddr (ETagR (ETagL (EPair _ v2))) ->
            ELoopBounce
                (EExecBang (MkIsCopyTag (CTR k)) ey0)
                (mkEW1 (MkIsEAddr (ETagL (EPair (CTR k) v))) (MkIsEAddr (ETagL (EPair (CTR k2) v2))) Refl Refl ex)
                (ecTraceToWLoopX (MkIsCopyTag k2) ey2 tr)
ecTraceToWLoopX (MkIsCopyTag k) ey0 (ECT_Y (ECE_XY ex) (EExecBang (MkIsCopyTag k2) ey2) tr) = case eExecIn ex of
    MkIsEAddr (ETagR (ETagL (EPair _ v))) -> case eExecOut ex of
        MkIsEAddr (ETagL (EPair _ w2)) ->
            ELoopBounce
                (EExecBang (MkIsCopyTag (CTR k)) ey0)
                (mkEW1 (MkIsEAddr (ETagL (EPair (CTR k) v))) (MkIsEAddr (ETagL (EPair (CTL k2) w2))) Refl Refl ex)
                (ecTraceToWLoopY (MkIsCopyTag k2) ey2 tr)

ecTraceToWLoopY ::
    forall {x :: GoIExp} {y :: GoIExp} {k :: CopyTag} {w0 :: EAddr} {w :: EAddr} {r :: EAddr}.
    IsCopyTag k ->
    EExec y w0 w ->
    ECTrace x (GEBang y) (GEBang y) (ECS_Y (EPair k w)) r ->
    EExecLoop (GEApp (GEAtom EAW) x) (GEBang y) (EPair (CTL k) w0) r
ecTraceToWLoopY (MkIsCopyTag k) ey0 (ECT_End (ECE_YR ex)) = case eExecIn ex of
    MkIsEAddr (ETagL (EPair _ w)) -> case eExecOut ex of
        MkIsEAddr (ETagR (ETagR r)) ->
            ELoopExit
                (EExecBang (MkIsCopyTag (CTL k)) ey0)
                (mkEW1 (MkIsEAddr (ETagL (EPair (CTL k) w))) (MkIsEAddr (ETagR r)) Refl Refl ex)
ecTraceToWLoopY (MkIsCopyTag k) ey0 (ECT_X (ECE_YX ex) (EExecBang (MkIsCopyTag k2) ey2) tr) = case eExecIn ex of
    MkIsEAddr (ETagL (EPair _ w)) -> case eExecOut ex of
        MkIsEAddr (ETagR (ETagL (EPair _ v2))) ->
            ELoopBounce
                (EExecBang (MkIsCopyTag (CTL k)) ey0)
                (mkEW1 (MkIsEAddr (ETagL (EPair (CTL k) w))) (MkIsEAddr (ETagL (EPair (CTR k2) v2))) Refl Refl ex)
                (ecTraceToWLoopX (MkIsCopyTag k2) ey2 tr)
ecTraceToWLoopY (MkIsCopyTag k) ey0 (ECT_Y (ECE_YY ex) (EExecBang (MkIsCopyTag k2) ey2) tr) = case eExecIn ex of
    MkIsEAddr (ETagL (EPair _ w)) -> case eExecOut ex of
        MkIsEAddr (ETagL (EPair _ w2)) ->
            ELoopBounce
                (EExecBang (MkIsCopyTag (CTL k)) ey0)
                (mkEW1 (MkIsEAddr (ETagL (EPair (CTL k) w))) (MkIsEAddr (ETagL (EPair (CTL k2) w2))) Refl Refl ex)
                (ecTraceToWLoopY (MkIsCopyTag k2) ey2 tr)

ecTraceToWLeft ::
    forall {x :: GoIExp} {y :: GoIExp} {u :: EAddr} {r :: EAddr}.
    ECTrace x (GEBang y) (GEBang y) (ECS_Res u) r ->
    EExec (GEApp (GEApp (GEAtom EAW) x) (GEBang y)) u r
ecTraceToWLeft (ECT_End (ECE_RR ex)) = case eExecIn ex of
    MkIsEAddr (ETagR (ETagR u)) -> case eExecOut ex of
        MkIsEAddr (ETagR (ETagR r)) ->
            EExecAppDirect (mkEW1 (MkIsEAddr (ETagR u)) (MkIsEAddr (ETagR r)) Refl Refl ex)
ecTraceToWLeft (ECT_X (ECE_RX ex) (EExecBang (MkIsCopyTag k) ey) tr) = case eExecIn ex of
    MkIsEAddr (ETagR (ETagR u)) -> case eExecOut ex of
        MkIsEAddr (ETagR (ETagL (EPair _ v))) ->
            EExecAppEnter
                (mkEW1 (MkIsEAddr (ETagR u)) (MkIsEAddr (ETagL (EPair (CTR k) v))) Refl Refl ex)
                (ecTraceToWLoopX (MkIsCopyTag k) ey tr)
ecTraceToWLeft (ECT_Y (ECE_RY ex) (EExecBang (MkIsCopyTag k) ey) tr) = case eExecIn ex of
    MkIsEAddr (ETagR (ETagR u)) -> case eExecOut ex of
        MkIsEAddr (ETagL (EPair _ w)) ->
            EExecAppEnter
                (mkEW1 (MkIsEAddr (ETagR u)) (MkIsEAddr (ETagL (EPair (CTL k) w))) Refl Refl ex)
                (ecTraceToWLoopY (MkIsCopyTag k) ey tr)

-- | Copy-free exponential contraction law @W x (!y) = x (!y) (!y)@ in 'GoIExp'.
expWLaw :: foreach (x :: GoIExp) (y :: GoIExp) -> GoIExpEqv (GEApp (GEApp expW x) (GEBang y)) (GEApp (GEApp x (GEBang y)) (GEBang y))
expWLaw _ _ =
    MkGoIExpEqv
        (\ex -> ecTraceToNested (ewLeftToCTrace ex))
        (\ex -> ecTraceToWLeft (nestedToECTrace ex))

-- ---- Law 6: D (!x) = x ----------------------------------------------------

expDFwd :: forall {x :: GoIExp} {a :: EAddr} {b :: EAddr}. EExec (GEApp (GEAtom EAD) (GEBang x)) a b -> EExec x a b
expDFwd (EExecAppDirect (EExecAtom _ _ eq)) = case eq of {}
expDFwd (EExecAppEnter (EExecAtom _ _ Refl) (ELoopExit (EExecBang _ ex) (EExecAtom _ _ Refl))) = ex
expDFwd (EExecAppEnter (EExecAtom _ _ Refl) (ELoopBounce (EExecBang _ _) (EExecAtom _ _ eq) _)) = case eq of {}

expDBwd :: forall {x :: GoIExp} {a :: EAddr} {b :: EAddr}. EExec x a b -> EExec (GEApp (GEAtom EAD) (GEBang x)) a b
expDBwd ex = case eExecIn ex of
    MkIsEAddr a -> case eExecOut ex of
        MkIsEAddr b ->
            EExecAppEnter
                (EExecAtom (MkIsEAddr (ETagR a)) (MkIsEAddr (ETagL (EPair CTUnit a))) Refl)
                (ELoopExit (EExecBang (MkIsCopyTag CTUnit) ex) (EExecAtom (MkIsEAddr (ETagL (EPair CTUnit b))) (MkIsEAddr (ETagR b)) Refl))

-- | Exponential dereliction law @D (!x) = x@ in 'GoIExp'.
expDLaw :: foreach (x :: GoIExp) -> GoIExpEqv (GEApp expD (GEBang x)) x
expDLaw _ = MkGoIExpEqv expDFwd expDBwd

-- ---- Law 7: delta (!x) = !(!x) --------------------------------------------

expDeltaFwd :: forall {x :: GoIExp} {a :: EAddr} {b :: EAddr}. EExec (GEApp (GEAtom EADelta) (GEBang x)) a b -> EExec (GEBang (GEBang x)) a b
expDeltaFwd ex = case eExecIn ex of
    MkIsEAddr (EBase _) -> case ex of
        EExecAppDirect (EExecAtom _ _ eq) -> case eq of {}
        EExecAppEnter (EExecAtom _ _ eq) _ -> case eq of {}
    MkIsEAddr (ETagL _) -> case ex of
        EExecAppDirect (EExecAtom _ _ eq) -> case eq of {}
        EExecAppEnter (EExecAtom _ _ eq) _ -> case eq of {}
    MkIsEAddr (ETagR _) -> case ex of
        EExecAppDirect (EExecAtom _ _ eq) -> case eq of {}
        EExecAppEnter (EExecAtom _ _ eq) _ -> case eq of {}
    MkIsEAddr (EPair _ (EBase _)) -> case ex of
        EExecAppDirect (EExecAtom _ _ eq) -> case eq of {}
        EExecAppEnter (EExecAtom _ _ eq) _ -> case eq of {}
    MkIsEAddr (EPair _ (ETagL _)) -> case ex of
        EExecAppDirect (EExecAtom _ _ eq) -> case eq of {}
        EExecAppEnter (EExecAtom _ _ eq) _ -> case eq of {}
    MkIsEAddr (EPair _ (ETagR _)) -> case ex of
        EExecAppDirect (EExecAtom _ _ eq) -> case eq of {}
        EExecAppEnter (EExecAtom _ _ eq) _ -> case eq of {}
    MkIsEAddr (EPair k1 (EPair k2 _)) -> case ex of
        EExecAppDirect (EExecAtom _ _ eq) -> case eq of {}
        EExecAppEnter (EExecAtom _ _ Refl) (ELoopExit (EExecBang _ ex') (EExecAtom _ _ Refl)) ->
            EExecBang (MkIsCopyTag k1) (EExecBang (MkIsCopyTag k2) ex')
        EExecAppEnter (EExecAtom _ _ Refl) (ELoopBounce (EExecBang _ _) (EExecAtom _ _ eq) _) -> case eq of {}

expDeltaBwd :: forall {x :: GoIExp} {a :: EAddr} {b :: EAddr}. EExec (GEBang (GEBang x)) a b -> EExec (GEApp (GEAtom EADelta) (GEBang x)) a b
expDeltaBwd (EExecBang (MkIsCopyTag k1) (EExecBang (MkIsCopyTag k2) ex)) = case eExecIn ex of
    MkIsEAddr u -> case eExecOut ex of
        MkIsEAddr v ->
            EExecAppEnter
                (EExecAtom (MkIsEAddr (ETagR (EPair k1 (EPair k2 u)))) (MkIsEAddr (ETagL (EPair (CTPair k1 k2) u))) Refl)
                ( ELoopExit
                    (EExecBang (MkIsCopyTag (CTPair k1 k2)) ex)
                    (EExecAtom (MkIsEAddr (ETagL (EPair (CTPair k1 k2) v))) (MkIsEAddr (ETagR (EPair k1 (EPair k2 v)))) Refl)
                )

-- | Exponential digging law @delta (!x) = !(!x)@ in 'GoIExp'.
expDeltaLaw :: foreach (x :: GoIExp) -> GoIExpEqv (GEApp expDelta (GEBang x)) (GEBang (GEBang x))
expDeltaLaw _ = MkGoIExpEqv expDeltaFwd expDeltaBwd

-- ---- Law 8: F (!x) (!y) = !(x y) ------------------------------------------

type EF1After :: GoIExp -> CopyTag -> EAddr -> EAddr -> Type
data EF1After x k src b where
    EF1AfterR :: EExec x src (ETagR v) -> EF1After x k src (ETagR (EPair k v))
    EF1AfterL :: EExec x src (ETagL w) -> EF1After x k src (ETagL (EPair k w))

ef1After ::
    forall {x :: GoIExp} {k :: CopyTag} {src :: EAddr} {v :: EAddr} {b :: EAddr}.
    IsCopyTag k ->
    EExec x src v ->
    evalEF (ETagL (EPair k v)) :~: Just (ETagR b) ->
    EF1After x k src b
ef1After _ ex eq = case eExecOut ex of
    MkIsEAddr (EBase _) -> case eq of {}
    MkIsEAddr (EPair _ _) -> case eq of {}
    MkIsEAddr (ETagR _) -> case eq of
        Refl -> EF1AfterR ex
    MkIsEAddr (ETagL _) -> case eq of
        Refl -> EF1AfterL ex

ef1NoLoop :: forall {x :: GoIExp} {k :: CopyTag} {src :: EAddr} {v :: EAddr} {u :: EAddr} {r :: Type}. IsCopyTag k -> EExec x src v -> evalEF (ETagL (EPair k v)) :~: Just (ETagL u) -> r
ef1NoLoop _ ex eq = case eExecOut ex of
    MkIsEAddr (EBase _) -> case eq of {}
    MkIsEAddr (EPair _ _) -> case eq of {}
    MkIsEAddr (ETagR _) -> case eq of {}
    MkIsEAddr (ETagL _) -> case eq of {}

efLoopFwd ::
    forall {x :: GoIExp} {y :: GoIExp} {k :: CopyTag} {w :: EAddr} {b :: EAddr}.
    IsCopyTag k ->
    EExecLoop (GEApp (GEAtom EAF) (GEBang x)) (GEBang y) (EPair k w) b ->
    EExecLoopRes x y k w b
efLoopFwd ik (ELoopExit (EExecBang _ ey) ef1) = case ef1 of
    EExecAppDirect (EExecAtom _ _ eq) -> case eq of {}
    EExecAppEnter (EExecAtom _ _ Refl) (ELoopExit (EExecBang ikx ex) (EExecAtom _ _ eq)) -> case ef1After ikx ex eq of
        EF1AfterR ex' -> MkELoopRes ik (ELoopExit ey ex')
    EExecAppEnter (EExecAtom _ _ Refl) (ELoopBounce (EExecBang ikx ex) (EExecAtom _ _ eq) _) -> ef1NoLoop ikx ex eq
efLoopFwd ik (ELoopBounce (EExecBang _ ey) ef1 rest) = case ef1 of
    EExecAppDirect (EExecAtom _ _ eq) -> case eq of {}
    EExecAppEnter (EExecAtom _ _ Refl) (ELoopExit (EExecBang ikx ex) (EExecAtom _ _ eq)) -> case ef1After ikx ex eq of
        EF1AfterL ex' -> case efLoopFwd ik rest of
            MkELoopRes _ lp -> MkELoopRes ik (ELoopBounce ey ex' lp)
    EExecAppEnter (EExecAtom _ _ Refl) (ELoopBounce (EExecBang ikx ex) (EExecAtom _ _ eq) _) -> ef1NoLoop ikx ex eq

type EExecLoopRes :: GoIExp -> GoIExp -> CopyTag -> EAddr -> EAddr -> Type
data EExecLoopRes x y k w b where
    MkELoopRes :: IsCopyTag k -> EExecLoop x y w v -> EExecLoopRes x y k w (EPair k v)

expFFwd :: forall {x :: GoIExp} {y :: GoIExp} {a :: EAddr} {b :: EAddr}. EExec (GEApp (GEApp (GEAtom EAF) (GEBang x)) (GEBang y)) a b -> EExec (GEBang (GEApp x y)) a b
expFFwd ex = case eExecIn ex of
    MkIsEAddr (EBase _) -> case ex of
        EExecAppDirect (EExecAppDirect (EExecAtom _ _ eq)) -> case eq of {}
        EExecAppDirect (EExecAppEnter (EExecAtom _ _ eq) _) -> case eq of {}
        EExecAppEnter (EExecAppDirect (EExecAtom _ _ eq)) _ -> case eq of {}
        EExecAppEnter (EExecAppEnter (EExecAtom _ _ eq) _) _ -> case eq of {}
    MkIsEAddr (ETagL _) -> case ex of
        EExecAppDirect (EExecAppDirect (EExecAtom _ _ eq)) -> case eq of {}
        EExecAppDirect (EExecAppEnter (EExecAtom _ _ eq) _) -> case eq of {}
        EExecAppEnter (EExecAppDirect (EExecAtom _ _ eq)) _ -> case eq of {}
        EExecAppEnter (EExecAppEnter (EExecAtom _ _ eq) _) _ -> case eq of {}
    MkIsEAddr (ETagR _) -> case ex of
        EExecAppDirect (EExecAppDirect (EExecAtom _ _ eq)) -> case eq of {}
        EExecAppDirect (EExecAppEnter (EExecAtom _ _ eq) _) -> case eq of {}
        EExecAppEnter (EExecAppDirect (EExecAtom _ _ eq)) _ -> case eq of {}
        EExecAppEnter (EExecAppEnter (EExecAtom _ _ eq) _) _ -> case eq of {}
    MkIsEAddr (EPair k _) -> case ex of
        EExecAppDirect (EExecAppDirect (EExecAtom _ _ eq)) -> case eq of {}
        EExecAppDirect (EExecAppEnter (EExecAtom _ _ Refl) (ELoopExit (EExecBang ikx ex') (EExecAtom _ _ eq))) -> case ef1After ikx ex' eq of
            EF1AfterR ex'' -> EExecBang (MkIsCopyTag k) (EExecAppDirect ex'')
        EExecAppDirect (EExecAppEnter (EExecAtom _ _ Refl) (ELoopBounce (EExecBang ikx ex') (EExecAtom _ _ eq) _)) -> ef1NoLoop ikx ex' eq
        EExecAppEnter (EExecAppDirect (EExecAtom _ _ eq)) _ -> case eq of {}
        EExecAppEnter (EExecAppEnter (EExecAtom _ _ Refl) (ELoopExit (EExecBang ikx ex') (EExecAtom _ _ eq))) lp -> case ef1After ikx ex' eq of
            EF1AfterL ex'' -> case efLoopFwd (MkIsCopyTag k) lp of
                MkELoopRes ik lp' -> EExecBang ik (EExecAppEnter ex'' lp')
        EExecAppEnter (EExecAppEnter (EExecAtom _ _ Refl) (ELoopBounce (EExecBang ikx ex') (EExecAtom _ _ eq) _)) _ -> ef1NoLoop ikx ex' eq

efLoopBwd ::
    forall {x :: GoIExp} {y :: GoIExp} {k :: CopyTag} {w :: EAddr} {v :: EAddr}.
    IsCopyTag k ->
    EExecLoop x y w v ->
    EExecLoop (GEApp (GEAtom EAF) (GEBang x)) (GEBang y) (EPair k w) (EPair k v)
efLoopBwd (MkIsCopyTag k) (ELoopExit ey ex) = case eExecOut ey of
    MkIsEAddr w' -> case eExecOut ex of
        MkIsEAddr (ETagR v) ->
            ELoopExit
                (EExecBang (MkIsCopyTag k) ey)
                ( EExecAppEnter
                    (EExecAtom (MkIsEAddr (ETagR (ETagL (EPair k w')))) (MkIsEAddr (ETagL (EPair k (ETagL w')))) Refl)
                    ( ELoopExit
                        (EExecBang (MkIsCopyTag k) ex)
                        (EExecAtom (MkIsEAddr (ETagL (EPair k (ETagR v)))) (MkIsEAddr (ETagR (ETagR (EPair k v)))) Refl)
                    )
                )
efLoopBwd (MkIsCopyTag k) (ELoopBounce ey ex rest) = case eExecOut ey of
    MkIsEAddr w' -> case eExecOut ex of
        MkIsEAddr (ETagL w2) ->
            ELoopBounce
                (EExecBang (MkIsCopyTag k) ey)
                ( EExecAppEnter
                    (EExecAtom (MkIsEAddr (ETagR (ETagL (EPair k w')))) (MkIsEAddr (ETagL (EPair k (ETagL w')))) Refl)
                    ( ELoopExit
                        (EExecBang (MkIsCopyTag k) ex)
                        (EExecAtom (MkIsEAddr (ETagL (EPair k (ETagL w2)))) (MkIsEAddr (ETagR (ETagL (EPair k w2)))) Refl)
                    )
                )
                (efLoopBwd (MkIsCopyTag k) rest)

expFBwd :: forall {x :: GoIExp} {y :: GoIExp} {a :: EAddr} {b :: EAddr}. EExec (GEBang (GEApp x y)) a b -> EExec (GEApp (GEApp (GEAtom EAF) (GEBang x)) (GEBang y)) a b
expFBwd (EExecBang (MkIsCopyTag k) (EExecAppDirect ex)) = case eExecIn ex of
    MkIsEAddr (ETagR u) -> case eExecOut ex of
        MkIsEAddr (ETagR v) ->
            EExecAppDirect
                ( EExecAppEnter
                    (EExecAtom (MkIsEAddr (ETagR (ETagR (EPair k u)))) (MkIsEAddr (ETagL (EPair k (ETagR u)))) Refl)
                    ( ELoopExit
                        (EExecBang (MkIsCopyTag k) ex)
                        (EExecAtom (MkIsEAddr (ETagL (EPair k (ETagR v)))) (MkIsEAddr (ETagR (ETagR (EPair k v)))) Refl)
                    )
                )
expFBwd (EExecBang (MkIsCopyTag k) (EExecAppEnter ex lp)) = case eExecIn ex of
    MkIsEAddr (ETagR u) -> case eExecOut ex of
        MkIsEAddr (ETagL w) ->
            EExecAppEnter
                ( EExecAppEnter
                    (EExecAtom (MkIsEAddr (ETagR (ETagR (EPair k u)))) (MkIsEAddr (ETagL (EPair k (ETagR u)))) Refl)
                    ( ELoopExit
                        (EExecBang (MkIsCopyTag k) ex)
                        (EExecAtom (MkIsEAddr (ETagL (EPair k (ETagL w)))) (MkIsEAddr (ETagR (ETagL (EPair k w)))) Refl)
                    )
                )
                (efLoopBwd (MkIsCopyTag k) lp)

-- | Exponential monoidal distribution law @F (!x) (!y) = !(x y)@ in 'GoIExp'.
expFLaw :: foreach (x :: GoIExp) (y :: GoIExp) -> GoIExpEqv (GEApp (GEApp expF (GEBang x)) (GEBang y)) (GEBang (GEApp x y))
expFLaw _ _ = MkGoIExpEqv expFFwd expFBwd

-- ---- Full IsLinearCA, IsExpLinearCA, and Girard Kleisli IsCombinatoryAlgebra

-- | Linear (@BCI@) combinatory algebra structure on 'GoIExp'.
goiExpIsLinearCA :: IsLinearCA GoIExp GEApp expB expC expI GoIExpEqv
goiExpIsLinearCA =
    MkIsLinearCA
        { lcaApply = \x y -> Reveal (GEApp x y) Refl
        , lcaRefl = \x -> goiExpEqvRefl @x
        , lcaSym = \_ -> goiExpEqvSym
        , lcaTrans = goiExpEqvTrans
        , lcaAppL = \_ -> goiExpEqvAppL
        , lcaAppR = \_ -> goiExpEqvAppR
        , lcaB = expBLaw
        , lcaC = expCLaw
        , lcaI = expILaw
        }

-- | Abramsky-Haghverdi-Scott exponential linear combinatory algebra on 'GoIExp'.
goiExpIsExpLinearCA ::
    IsExpLinearCA
        GoIExp
        GEApp
        GEBang
        expB
        expC
        expI
        expK
        expW
        expD
        expDelta
        expF
        GoIExpEqv
goiExpIsExpLinearCA =
    MkIsExpLinearCA
        { elcaLinear = goiExpIsLinearCA
        , elcaBang = \x -> Reveal (GEBang x) Refl
        , elcaBangCong = goiExpEqvBang
        , elcaK = expKLaw
        , elcaW = expWLaw
        , elcaD = expDLaw
        , elcaDelta = expDeltaLaw
        , elcaF = expFLaw
        }

{- | Standard @SKI@ combinatory algebra derived from 'goiExpIsExpLinearCA' via
Girard's Kleisli construction ('expLinearToCA'): every @SKI@ combinator
executes copy-free in the exponential GoI partial-injection model.
-}
goiExpKleisliCA :: IsCombinatoryAlgebra GoIExp expKleisliApp goiSK_K goiSK_S GoIExpEqv
goiExpKleisliCA =
    expLinearToCA
        @GoIExp
        @GEApp
        @GEBang
        @expKleisliApp
        @expI
        @GoIExpEqv
        expB
        expC
        expK
        expW
        expD
        expDelta
        expF
        goiExpIsExpLinearCA
        Refl
        goiExpEqvAppL

-- ---------------------------------------------------------------------------
-- Static GoIExpNet single-token machine soundness and completeness
-- ---------------------------------------------------------------------------

-- | Structural well-wiredness invariant tying a static 'ENetNode' table at @nid@ to a 'GoIExp' circuit.
type EWellWired :: List ENetNode -> Nat -> EParentLink -> GoIExp -> Type
data EWellWired nodes nid pl e where
    EWWAtom ::
        IsExpAtom ak ->
        lookupENode nid nodes :~: Just (MkENetNode pl (ENKAtom ak)) ->
        EWellWired nodes nid pl (GEAtom ak)
    EWWApp ::
        IsENat fId ->
        IsENat gId ->
        lookupENode nid nodes :~: Just (MkENetNode pl (ENKApp fId gId)) ->
        EWellWired nodes fId (EPLFunChild nid) f ->
        EWellWired nodes gId (EPLArgChild nid) g ->
        EWellWired nodes nid pl (GEApp f g)
    EWWBox ::
        IsENat bodyId ->
        lookupENode nid nodes :~: Just (MkENetNode pl (ENKBox bodyId)) ->
        EWellWired nodes bodyId (EPLBoxChild nid) g ->
        EWellWired nodes nid pl (GEBang g)

type IsEParentLookup :: List ENetNode -> Nat -> EParentLink -> Type
data IsEParentLookup nodes nid pl where
    MkIsEParentLookup ::
        IsENodeKind nk ->
        lookupENode nid nodes :~: Just (MkENetNode pl nk) ->
        IsEParentLookup nodes nid pl

eWellWiredParent ::
    forall {nodes :: List ENetNode} {nid :: Nat} {pl :: EParentLink} {e :: GoIExp}.
    EWellWired nodes nid pl e ->
    IsEParentLookup nodes nid pl
eWellWiredParent (EWWAtom (MkIsExpAtom ak) lk) = MkIsEParentLookup (MkIsENodeKind (ENKAtom ak)) lk
eWellWiredParent (EWWApp (MkIsENat fId) (MkIsENat gId) lk _ _) = MkIsEParentLookup (MkIsENodeKind (ENKApp fId gId)) lk
eWellWiredParent (EWWBox (MkIsENat bId) lk _) = MkIsEParentLookup (MkIsENodeKind (ENKBox bId)) lk

appendENodesNilR :: foreach (xs :: List ENetNode) -> appendENodes xs [] :~: xs
appendENodesNilR [] = Refl
appendENodesNilR (_ : xs) = case appendENodesNilR xs of
    Refl -> Refl

appendENodesAssoc ::
    foreach (xs :: List ENetNode) (ys :: List ENetNode) (zs :: List ENetNode) ->
    appendENodes (appendENodes xs ys) zs :~: appendENodes xs (appendENodes ys zs)
appendENodesAssoc [] _ _ = Refl
appendENodesAssoc (_ : xs) ys zs = case appendENodesAssoc xs ys zs of
    Refl -> Refl

lenAppendENodes :: foreach (xs :: List ENetNode) (ys :: List ENetNode) -> lenENodes (appendENodes xs ys) :~: plus (lenENodes xs) (lenENodes ys)
lenAppendENodes [] _ = Refl
lenAppendENodes (_ : xs) ys = case lenAppendENodes xs ys of
    Refl -> Refl

lookupEAppendHead ::
    foreach (pre :: List ENetNode) (n :: ENetNode) (suf :: List ENetNode) ->
    lookupENode (lenENodes pre) (appendENodes pre (n : suf)) :~: Just n
lookupEAppendHead [] _ _ = Refl
lookupEAppendHead (_ : pre) n suf = lookupEAppendHead pre n suf

type ECompileWW :: List ENetNode -> Nat -> EParentLink -> GoIExp -> ECompileAcc -> Type
data ECompileWW full nid pl e acc where
    MkECompileWW ::
        plus nid (lenENodes nodes) :~: endId ->
        EWellWired full nid pl e ->
        ECompileWW full nid pl e (MkECompileAcc endId nodes)

compileGoIExpAtWW ::
    foreach (e :: GoIExp) (pl :: EParentLink) (pre :: List ENetNode) (suf :: List ENetNode) ->
    ECompileWW
        (appendENodes pre (appendENodes (eAccNodes (compileGoIExpAt pl (lenENodes pre) e)) suf))
        (lenENodes pre)
        pl
        e
        (compileGoIExpAt pl (lenENodes pre) e)
compileGoIExpAtWW (GEAtom ak) pl pre suf =
    MkECompileWW
        (trans (plusSucc (lenENodes pre) Zero) (congSuccEq (plusZero (lenENodes pre))))
        (EWWAtom (MkIsExpAtom ak) (lookupEAppendHead pre (MkENetNode pl (ENKAtom ak)) suf))
  where
    congSuccEq :: forall {m :: Nat} {n :: Nat}. m :~: n -> Succ m :~: Succ n
    congSuccEq Refl = Refl
compileGoIExpAtWW (GEApp f g) pl pre suf =
    let nid = lenENodes pre
     in case compileGoIExpAt (EPLFunChild nid) (Succ nid) f of
            MkECompileAcc gId fNodes ->
                case compileGoIExpAt (EPLArgChild nid) gId g of
                    MkECompileAcc endId gNodes ->
                        let nRoot = MkENetNode pl (ENKApp (Succ nid) gId)
                            preF = appendENodes pre (nRoot : [])
                            sufF = appendENodes gNodes suf
                            preG = appendENodes preF fNodes
                            lenPreF :: lenENodes preF :~: Succ nid
                            lenPreF = trans (lenAppendENodes pre (nRoot : [])) (trans (plusSucc nid Zero) (congSuccEq (plusZero nid)))
                            eqFullF ::
                                appendENodes preF (appendENodes fNodes sufF)
                                    :~: appendENodes pre (appendENodes (nRoot : appendENodes fNodes gNodes) suf)
                            eqFullF =
                                trans
                                    (appendENodesAssoc pre (nRoot : []) (appendENodes fNodes (appendENodes gNodes suf)))
                                    (congPre pre (congCons nRoot (sym (appendENodesAssoc fNodes gNodes suf))))
                            eqFullG ::
                                appendENodes preG (appendENodes gNodes suf)
                                    :~: appendENodes preF (appendENodes fNodes sufF)
                            eqFullG = appendENodesAssoc preF fNodes (appendENodes gNodes suf)
                         in case lenPreF of
                                Refl -> case compileGoIExpAtWW f (EPLFunChild nid) preF sufF of
                                    MkECompileWW eqGId wwF ->
                                        let lenPreG :: lenENodes preG :~: gId
                                            lenPreG = trans (lenAppendENodes preF fNodes) eqGId
                                         in case lenPreG of
                                                Refl -> case compileGoIExpAtWW g (EPLArgChild nid) preG suf of
                                                    MkECompileWW eqEndId wwG ->
                                                        case eqFullF of
                                                            Refl -> case eqFullG of
                                                                Refl ->
                                                                    let lenTotal ::
                                                                            plus nid (Succ (lenENodes (appendENodes fNodes gNodes))) :~: endId
                                                                        lenTotal =
                                                                            trans
                                                                                (plusSucc nid (lenENodes (appendENodes fNodes gNodes)))
                                                                                ( trans
                                                                                    (congSuccEq (congPlusR nid (lenAppendENodes fNodes gNodes)))
                                                                                    ( trans
                                                                                        (sym (plusAssoc (Succ nid) (lenENodes fNodes) (lenENodes gNodes)))
                                                                                        (trans (congPlusL (lenENodes gNodes) eqGId) eqEndId)
                                                                                    )
                                                                                )
                                                                     in MkECompileWW
                                                                            lenTotal
                                                                            ( EWWApp
                                                                                (MkIsENat (Succ nid))
                                                                                (MkIsENat gId)
                                                                                (lookupEAppendHead pre nRoot (appendENodes (appendENodes fNodes gNodes) suf))
                                                                                wwF
                                                                                wwG
                                                                            )
  where
    congSuccEq :: forall {m :: Nat} {n :: Nat}. m :~: n -> Succ m :~: Succ n
    congSuccEq Refl = Refl
    congPre :: foreach (p :: List ENetNode) -> forall {a :: List ENetNode} {b :: List ENetNode}. a :~: b -> appendENodes p a :~: appendENodes p b
    congPre _ Refl = Refl
    congCons :: foreach (hd :: ENetNode) -> forall {a :: List ENetNode} {b :: List ENetNode}. a :~: b -> (hd : a) :~: (hd : b)
    congCons _ Refl = Refl
    congPlusR :: foreach (m :: Nat) -> forall {a :: Nat} {b :: Nat}. a :~: b -> plus m a :~: plus m b
    congPlusR _ Refl = Refl
    congPlusL :: foreach (r :: Nat) -> forall {a :: Nat} {b :: Nat}. a :~: b -> plus a r :~: plus b r
    congPlusL _ Refl = Refl
compileGoIExpAtWW (GEBang g) pl pre suf =
    let nid = lenENodes pre
     in case compileGoIExpAt (EPLBoxChild nid) (Succ nid) g of
            MkECompileAcc endId gNodes ->
                let nRoot = MkENetNode pl (ENKBox (Succ nid))
                    preG = appendENodes pre (nRoot : [])
                    lenPreG :: lenENodes preG :~: Succ nid
                    lenPreG = trans (lenAppendENodes pre (nRoot : [])) (trans (plusSucc nid Zero) (congSuccEq (plusZero nid)))
                    eqFullG ::
                        appendENodes preG (appendENodes gNodes suf)
                            :~: appendENodes pre (appendENodes (nRoot : gNodes) suf)
                    eqFullG = appendENodesAssoc pre (nRoot : []) (appendENodes gNodes suf)
                 in case lenPreG of
                        Refl -> case compileGoIExpAtWW g (EPLBoxChild nid) preG suf of
                            MkECompileWW eqEndId wwG ->
                                case eqFullG of
                                    Refl ->
                                        let lenTotal :: plus nid (Succ (lenENodes gNodes)) :~: endId
                                            lenTotal = trans (plusSucc nid (lenENodes gNodes)) eqEndId
                                         in MkECompileWW
                                                lenTotal
                                                ( EWWBox
                                                    (MkIsENat (Succ nid))
                                                    (lookupEAppendHead pre nRoot (appendENodes gNodes suf))
                                                    wwG
                                                )
  where
    congSuccEq :: forall {m :: Nat} {n :: Nat}. m :~: n -> Succ m :~: Succ n
    congSuccEq Refl = Refl

expNetNodesAccToNet :: foreach (acc :: ECompileAcc) -> expNetNodes (eAccToNet acc) :~: eAccNodes acc
expNetNodesAccToNet (MkECompileAcc _ _) = Refl

-- | Every 'GoIExp' circuit compiles via 'compileGoIExp' to an 'EWellWired' static 'GoIExpNet'.
compileGoIExpWellWired :: foreach (e :: GoIExp) -> EWellWired (expNetNodes (compileGoIExp e)) Zero EPLRoot e
compileGoIExpWellWired e = case compileGoIExpAtWW e EPLRoot [] [] of
    MkECompileWW _ ww -> case appendENodesNilR (eAccNodes (compileGoIExpAt EPLRoot Zero e)) of
        Refl -> case expNetNodesAccToNet (compileGoIExpAt EPLRoot Zero e) of
            Refl -> ww

-- | Composition of 'runENodes' across additive step counts when the first segment ends in 'EStepMove'.
runENodesAdd ::
    foreach (m :: Nat) (n :: Nat) (nodes :: List ENetNode) (tok :: GoIExpToken) (tok1 :: GoIExpToken) ->
    runENodes m nodes tok :~: EStepMove tok1 ->
    runENodes (plus m n) nodes tok :~: runENodes n nodes tok1
runENodesAdd Zero _ _ _ _ Refl = Refl
runENodesAdd (Succ m) n nodes tok tok1 eq = case stepENodes nodes tok of
    EStepMove tok' -> runENodesAdd m n nodes tok' tok1 eq
    EStepExit _ _ -> case eq of {}
    EStepStuck -> case eq of {}

type ExistsESubtreeSteps :: List ENetNode -> Nat -> EAddr -> EAddr -> List CopyTag -> Type
data ExistsESubtreeSteps nodes nid x y stk where
    MkESubtreeSteps ::
        IsENat k ->
        runENodes k nodes (MkGoIExpToken nid EDirDown x stk) :~: EStepMove (MkGoIExpToken nid EDirUp y stk) ->
        ExistsESubtreeSteps nodes nid x y stk

type ExistsELoopSteps :: List ENetNode -> Nat -> Nat -> EAddr -> EAddr -> List CopyTag -> Type
data ExistsELoopSteps nodes appId gId u y stk where
    MkELoopSteps ::
        IsENat k ->
        runENodes k nodes (MkGoIExpToken gId EDirDown u stk) :~: EStepMove (MkGoIExpToken appId EDirUp y stk) ->
        ExistsELoopSteps nodes appId gId u y stk

eExecLoopToSubtreeSteps ::
    foreach (nodes :: List ENetNode) (appId :: Nat) (fId :: Nat) (gId :: Nat) (stk :: List CopyTag) ->
    forall {pl :: EParentLink} {f :: GoIExp} {g :: GoIExp} {u :: EAddr} {y :: EAddr}.
    lookupENode appId nodes :~: Just (MkENetNode pl (ENKApp fId gId)) ->
    EWellWired nodes fId (EPLFunChild appId) f ->
    EWellWired nodes gId (EPLArgChild appId) g ->
    EExecLoop f g u y ->
    ExistsELoopSteps nodes appId gId u y stk
eExecLoopToSubtreeSteps nodes appId fId gId stk lkApp wwF wwG (ELoopExit eg ef) =
    case eExecToSubtreeSteps nodes gId stk wwG eg of
        MkESubtreeSteps (MkIsENat kg) eqG -> case eExecToSubtreeSteps nodes fId stk wwF ef of
            MkESubtreeSteps (MkIsENat kf) eqF -> case eWellWiredParent wwG of
                MkIsEParentLookup _ lkG -> case eWellWiredParent wwF of
                    MkIsEParentLookup _ lkF -> case eExecIn eg of
                        MkIsEAddr u -> case eExecOut eg of
                            MkIsEAddr v -> case eExecOut ef of
                                MkIsEAddr (ETagR y) ->
                                    let stepGtoF ::
                                            runENodes (Succ Zero) nodes (MkGoIExpToken gId EDirUp v stk)
                                                :~: EStepMove (MkGoIExpToken fId EDirDown (ETagL v) stk)
                                        stepGtoF = case lkG of
                                            Refl -> case lkApp of
                                                Refl -> Refl
                                        stepFtoApp ::
                                            runENodes (Succ Zero) nodes (MkGoIExpToken fId EDirUp (ETagR y) stk)
                                                :~: EStepMove (MkGoIExpToken appId EDirUp y stk)
                                        stepFtoApp = case lkF of
                                            Refl -> case lkApp of
                                                Refl -> Refl
                                        eq1 =
                                            trans
                                                (runENodesAdd kg (Succ Zero) nodes (MkGoIExpToken gId EDirDown u stk) (MkGoIExpToken gId EDirUp v stk) eqG)
                                                stepGtoF
                                        eq2 =
                                            trans
                                                (runENodesAdd (plus kg (Succ Zero)) kf nodes (MkGoIExpToken gId EDirDown u stk) (MkGoIExpToken fId EDirDown (ETagL v) stk) eq1)
                                                eqF
                                        eq3 =
                                            trans
                                                (runENodesAdd (plus (plus kg (Succ Zero)) kf) (Succ Zero) nodes (MkGoIExpToken gId EDirDown u stk) (MkGoIExpToken fId EDirUp (ETagR y) stk) eq2)
                                                stepFtoApp
                                     in MkELoopSteps (MkIsENat (plus (plus (plus kg (Succ Zero)) kf) (Succ Zero))) eq3
eExecLoopToSubtreeSteps nodes appId fId gId stk lkApp wwF wwG (ELoopBounce eg ef rest) =
    case eExecToSubtreeSteps nodes gId stk wwG eg of
        MkESubtreeSteps (MkIsENat kg) eqG -> case eExecToSubtreeSteps nodes fId stk wwF ef of
            MkESubtreeSteps (MkIsENat kf) eqF -> case eExecLoopToSubtreeSteps nodes appId fId gId stk lkApp wwF wwG rest of
                MkELoopSteps (MkIsENat kr) eqR -> case eWellWiredParent wwG of
                    MkIsEParentLookup _ lkG -> case eWellWiredParent wwF of
                        MkIsEParentLookup _ lkF -> case eExecIn eg of
                            MkIsEAddr u -> case eExecOut eg of
                                MkIsEAddr v -> case eExecOut ef of
                                    MkIsEAddr (ETagL u') ->
                                        let stepGtoF ::
                                                runENodes (Succ Zero) nodes (MkGoIExpToken gId EDirUp v stk)
                                                    :~: EStepMove (MkGoIExpToken fId EDirDown (ETagL v) stk)
                                            stepGtoF = case lkG of
                                                Refl -> case lkApp of
                                                    Refl -> Refl
                                            stepFtoG ::
                                                runENodes (Succ Zero) nodes (MkGoIExpToken fId EDirUp (ETagL u') stk)
                                                    :~: EStepMove (MkGoIExpToken gId EDirDown u' stk)
                                            stepFtoG = case lkF of
                                                Refl -> case lkApp of
                                                    Refl -> Refl
                                            eq1 =
                                                trans
                                                    (runENodesAdd kg (Succ Zero) nodes (MkGoIExpToken gId EDirDown u stk) (MkGoIExpToken gId EDirUp v stk) eqG)
                                                    stepGtoF
                                            eq2 =
                                                trans
                                                    (runENodesAdd (plus kg (Succ Zero)) kf nodes (MkGoIExpToken gId EDirDown u stk) (MkGoIExpToken fId EDirDown (ETagL v) stk) eq1)
                                                    eqF
                                            eq3 =
                                                trans
                                                    (runENodesAdd (plus (plus kg (Succ Zero)) kf) (Succ Zero) nodes (MkGoIExpToken gId EDirDown u stk) (MkGoIExpToken fId EDirUp (ETagL u') stk) eq2)
                                                    stepFtoG
                                            eq4 =
                                                trans
                                                    (runENodesAdd (plus (plus (plus kg (Succ Zero)) kf) (Succ Zero)) kr nodes (MkGoIExpToken gId EDirDown u stk) (MkGoIExpToken gId EDirDown u' stk) eq3)
                                                    eqR
                                         in MkELoopSteps (MkIsENat (plus (plus (plus (plus kg (Succ Zero)) kf) (Succ Zero)) kr)) eq4

eExecToSubtreeSteps ::
    foreach (nodes :: List ENetNode) (nid :: Nat) (stk :: List CopyTag) ->
    forall {pl :: EParentLink} {e :: GoIExp} {x :: EAddr} {y :: EAddr}.
    EWellWired nodes nid pl e ->
    EExec e x y ->
    ExistsESubtreeSteps nodes nid x y stk
eExecToSubtreeSteps _ _ _ (EWWAtom _ lk) (EExecAtom _ _ eqEval) =
    case lk of
        Refl -> case eqEval of
            Refl -> MkESubtreeSteps (MkIsENat (Succ Zero)) Refl
eExecToSubtreeSteps nodes nid stk (EWWApp (MkIsENat fId) _ lkApp wwF _) (EExecAppDirect ef) =
    case eExecToSubtreeSteps nodes fId stk wwF ef of
        MkESubtreeSteps (MkIsENat kf) eqF -> case eWellWiredParent wwF of
            MkIsEParentLookup _ lkF -> case eExecIn ef of
                MkIsEAddr (ETagR x) -> case eExecOut ef of
                    MkIsEAddr (ETagR y) ->
                        let stepEnter ::
                                runENodes (Succ Zero) nodes (MkGoIExpToken nid EDirDown x stk)
                                    :~: EStepMove (MkGoIExpToken fId EDirDown (ETagR x) stk)
                            stepEnter = case lkApp of
                                Refl -> Refl
                            stepExit ::
                                runENodes (Succ Zero) nodes (MkGoIExpToken fId EDirUp (ETagR y) stk)
                                    :~: EStepMove (MkGoIExpToken nid EDirUp y stk)
                            stepExit = case lkF of
                                Refl -> case lkApp of
                                    Refl -> Refl
                            eq1 =
                                trans
                                    (runENodesAdd (Succ Zero) kf nodes (MkGoIExpToken nid EDirDown x stk) (MkGoIExpToken fId EDirDown (ETagR x) stk) stepEnter)
                                    eqF
                            eq2 =
                                trans
                                    (runENodesAdd (plus (Succ Zero) kf) (Succ Zero) nodes (MkGoIExpToken nid EDirDown x stk) (MkGoIExpToken fId EDirUp (ETagR y) stk) eq1)
                                    stepExit
                         in MkESubtreeSteps (MkIsENat (plus (plus (Succ Zero) kf) (Succ Zero))) eq2
eExecToSubtreeSteps nodes nid stk (EWWApp (MkIsENat fId) (MkIsENat gId) lkApp wwF wwG) (EExecAppEnter ef lp) =
    case eExecToSubtreeSteps nodes fId stk wwF ef of
        MkESubtreeSteps (MkIsENat kf) eqF -> case eExecLoopToSubtreeSteps nodes nid fId gId stk lkApp wwF wwG lp of
            MkELoopSteps (MkIsENat kl) eqL -> case eWellWiredParent wwF of
                MkIsEParentLookup _ lkF -> case eExecIn ef of
                    MkIsEAddr (ETagR x) -> case eExecOut ef of
                        MkIsEAddr (ETagL u) ->
                            let stepEnter ::
                                    runENodes (Succ Zero) nodes (MkGoIExpToken nid EDirDown x stk)
                                        :~: EStepMove (MkGoIExpToken fId EDirDown (ETagR x) stk)
                                stepEnter = case lkApp of
                                    Refl -> Refl
                                stepFtoG ::
                                    runENodes (Succ Zero) nodes (MkGoIExpToken fId EDirUp (ETagL u) stk)
                                        :~: EStepMove (MkGoIExpToken gId EDirDown u stk)
                                stepFtoG = case lkF of
                                    Refl -> case lkApp of
                                        Refl -> Refl
                                eq1 =
                                    trans
                                        (runENodesAdd (Succ Zero) kf nodes (MkGoIExpToken nid EDirDown x stk) (MkGoIExpToken fId EDirDown (ETagR x) stk) stepEnter)
                                        eqF
                                eq2 =
                                    trans
                                        (runENodesAdd (plus (Succ Zero) kf) (Succ Zero) nodes (MkGoIExpToken nid EDirDown x stk) (MkGoIExpToken fId EDirUp (ETagL u) stk) eq1)
                                        stepFtoG
                                eq3 =
                                    trans
                                        (runENodesAdd (plus (plus (Succ Zero) kf) (Succ Zero)) kl nodes (MkGoIExpToken nid EDirDown x stk) (MkGoIExpToken gId EDirDown u stk) eq2)
                                        eqL
                             in MkESubtreeSteps (MkIsENat (plus (plus (plus (Succ Zero) kf) (Succ Zero)) kl)) eq3
eExecToSubtreeSteps nodes nid stk (EWWBox (MkIsENat bodyId) lkBox wwBody) (EExecBang (MkIsCopyTag k) eg) =
    case eExecToSubtreeSteps nodes bodyId (k : stk) wwBody eg of
        MkESubtreeSteps (MkIsENat kb) eqB -> case eWellWiredParent wwBody of
            MkIsEParentLookup _ lkBody -> case eExecIn eg of
                MkIsEAddr x -> case eExecOut eg of
                    MkIsEAddr y ->
                        let stepEnter ::
                                runENodes (Succ Zero) nodes (MkGoIExpToken nid EDirDown (EPair k x) stk)
                                    :~: EStepMove (MkGoIExpToken bodyId EDirDown x (k : stk))
                            stepEnter = case lkBox of
                                Refl -> Refl
                            stepExit ::
                                runENodes (Succ Zero) nodes (MkGoIExpToken bodyId EDirUp y (k : stk))
                                    :~: EStepMove (MkGoIExpToken nid EDirUp (EPair k y) stk)
                            stepExit = case lkBody of
                                Refl -> case lkBox of
                                    Refl -> Refl
                            eq1 =
                                trans
                                    (runENodesAdd (Succ Zero) kb nodes (MkGoIExpToken nid EDirDown (EPair k x) stk) (MkGoIExpToken bodyId EDirDown x (k : stk)) stepEnter)
                                    eqB
                            eq2 =
                                trans
                                    (runENodesAdd (plus (Succ Zero) kb) (Succ Zero) nodes (MkGoIExpToken nid EDirDown (EPair k x) stk) (MkGoIExpToken bodyId EDirUp y (k : stk)) eq1)
                                    stepExit
                         in MkESubtreeSteps (MkIsENat (plus (plus (Succ Zero) kb) (Succ Zero))) eq2

-- | Existential step count proving @evalExpNet k (compileGoIExp e) x == Just y@.
type ExistsESteps :: GoIExp -> EAddr -> EAddr -> Type
data ExistsESteps e x y where
    MkExistsESteps ::
        IsENat k ->
        evalExpNet k (compileGoIExp e) x :~: Just y ->
        ExistsESteps e x y

-- | Completeness of the copy-free static 'GoIExpNet' single-token machine with respect to 'EExec'.
eExecToRunToken ::
    foreach (e :: GoIExp) ->
    forall {x :: EAddr} {y :: EAddr}.
    EExec e x y ->
    ExistsESteps e x y
eExecToRunToken e ex = go (compileGoIExpAt EPLRoot Zero e) Refl (compileGoIExpWellWired e) ex
  where
    congMaybe :: forall {r1 :: EStepResult} {r2 :: EStepResult}. r1 :~: r2 -> eStepResultToMaybe r1 :~: eStepResultToMaybe r2
    congMaybe Refl = Refl
    go ::
        foreach (acc :: ECompileAcc) ->
        forall {x :: EAddr} {y :: EAddr}.
        acc :~: compileGoIExpAt EPLRoot Zero e ->
        EWellWired (expNetNodes (compileGoIExp e)) Zero EPLRoot e ->
        EExec e x y ->
        ExistsESteps e x y
    go (MkECompileAcc _ nodes) Refl ww ex' = case eExecToSubtreeSteps nodes Zero [] ww ex' of
        MkESubtreeSteps (MkIsENat k) eqSub -> case eWellWiredParent ww of
            MkIsEParentLookup _ lkRoot -> case eExecIn ex' of
                MkIsEAddr x -> case eExecOut ex' of
                    MkIsEAddr y ->
                        let stepRoot ::
                                runENodes (Succ Zero) nodes (MkGoIExpToken Zero EDirUp y [])
                                    :~: EStepExit y []
                            stepRoot = case lkRoot of
                                Refl -> Refl
                            eqAll =
                                trans
                                    (runENodesAdd k (Succ Zero) nodes (MkGoIExpToken Zero EDirDown x []) (MkGoIExpToken Zero EDirUp y []) eqSub)
                                    stepRoot
                         in MkExistsESteps (MkIsENat (plus k (Succ Zero))) (congMaybe eqAll)

-- ---- Soundness of the static exponential single-token machine -------------

type ESubtreeExit :: List ENetNode -> Nat -> GoIExp -> EAddr -> List CopyTag -> Nat -> EAddr -> Type
data ESubtreeExit nodes nid e x stk k z where
    MkESubtreeExit ::
        IsENat m ->
        IsEAddr y ->
        LE (Succ m) k ->
        EExec e x y ->
        runENodes m nodes (MkGoIExpToken nid EDirUp y stk) :~: EStepExit z [] ->
        ESubtreeExit nodes nid e x stk k z

type ELoopExitRun :: List ENetNode -> Nat -> GoIExp -> GoIExp -> EAddr -> List CopyTag -> Nat -> EAddr -> Type
data ELoopExitRun nodes appId f g u stk k z where
    MkELoopExitRun ::
        IsENat m ->
        IsEAddr y ->
        LE (Succ m) k ->
        EExecLoop f g u y ->
        runENodes m nodes (MkGoIExpToken appId EDirUp y stk) :~: EStepExit z [] ->
        ELoopExitRun nodes appId f g u stk k z

lePredE :: foreach (a :: Nat) -> forall {b :: Nat}. LE (Succ a) b -> LE a b
lePredE a le = leTrans (leSuccR (leRefl a)) le

runENodesLoopSound ::
    foreach (fuel :: Nat) (k :: Nat) (nodes :: List ENetNode) (appId :: Nat) (fId :: Nat) (gId :: Nat) (u :: EAddr) (stk :: List CopyTag) (z :: EAddr) ->
    forall {pl :: EParentLink} {f :: GoIExp} {g :: GoIExp}.
    LE k fuel ->
    lookupENode appId nodes :~: Just (MkENetNode pl (ENKApp fId gId)) ->
    EWellWired nodes fId (EPLFunChild appId) f ->
    EWellWired nodes gId (EPLArgChild appId) g ->
    runENodes k nodes (MkGoIExpToken gId EDirDown u stk) :~: EStepExit z [] ->
    ELoopExitRun nodes appId f g u stk k z
runENodesLoopSound fuel k nodes appId fId gId u stk z leK lkApp wwF wwG eq =
    case runENodesSubtreeSound fuel k nodes gId u stk z leK wwG eq of
        MkESubtreeExit (MkIsENat m1) (MkIsEAddr v) le1 exG eq1 -> case m1 of
            Zero -> case eq1 of {}
            Succ m1' -> case eWellWiredParent wwG of
                MkIsEParentLookup _ lkG -> case lkG of
                    Refl -> case lkApp of
                        Refl ->
                            let leM1'K :: LE m1' k
                                leM1'K = leTrans (lePredE m1' (leRefl (Succ m1'))) (lePredE (Succ m1') le1)
                             in case runENodesSubtreeSound fuel m1' nodes fId (ETagL v) stk z (leTrans leM1'K leK) wwF eq1 of
                                    MkESubtreeExit (MkIsENat m2) (MkIsEAddr out2) le2 exF eq2 -> case m2 of
                                        Zero -> case eq2 of {}
                                        Succ m2' -> case eWellWiredParent wwF of
                                            MkIsEParentLookup _ lkF -> case lkF of
                                                Refl -> case out2 of
                                                    EBase _ -> case eq2 of {}
                                                    EPair _ _ -> case eq2 of {}
                                                    ETagR y ->
                                                        let leM2'M1' :: LE (Succ m2') m1'
                                                            leM2'M1' = lePredE (Succ m2') le2
                                                            leM2'K :: LE (Succ m2') k
                                                            leM2'K = leTrans leM2'M1' leM1'K
                                                         in MkELoopExitRun (MkIsENat m2') (MkIsEAddr y) leM2'K (ELoopExit exG exF) eq2
                                                    ETagL u' ->
                                                        case fuel of
                                                            Zero -> case leTrans le2 (leTrans leM1'K leK) of {}
                                                            Succ fuel' ->
                                                                let leM2'Fuel' :: LE m2' fuel'
                                                                    leM2'Fuel' = invLESucc (leTrans (lePredE (Succ m2') le2) (leTrans (lePredE m1' (leRefl (Succ m1'))) (leTrans (lePredE (Succ m1') le1) leK)))
                                                                 in case runENodesLoopSound fuel' m2' nodes appId fId gId u' stk z leM2'Fuel' lkApp wwF wwG eq2 of
                                                                        MkELoopExitRun (MkIsENat m3) (MkIsEAddr y) le3 lp eq3 ->
                                                                            let leM3K :: LE (Succ m3) k
                                                                                leM3K =
                                                                                    leTrans
                                                                                        le3
                                                                                        (leTrans (lePredE m2' (leRefl (Succ m2'))) (leTrans (lePredE (Succ m2') le2) leM1'K))
                                                                             in MkELoopExitRun (MkIsENat m3) (MkIsEAddr y) leM3K (ELoopBounce exG exF lp) eq3

runENodesSubtreeSound ::
    foreach (fuel :: Nat) (k :: Nat) (nodes :: List ENetNode) (nid :: Nat) (x :: EAddr) (stk :: List CopyTag) (z :: EAddr) ->
    forall {pl :: EParentLink} {e :: GoIExp}.
    LE k fuel ->
    EWellWired nodes nid pl e ->
    runENodes k nodes (MkGoIExpToken nid EDirDown x stk) :~: EStepExit z [] ->
    ESubtreeExit nodes nid e x stk k z
runENodesSubtreeSound _ Zero _ _ _ _ _ _ _ eq = case eq of {}
runENodesSubtreeSound Zero (Succ _) _ _ _ _ _ le _ _ = case le of {}
runENodesSubtreeSound (Succ fuel') (Succ k') nodes nid x stk z le ww eq =
    let leK' = invLESucc le
     in case ww of
            EWWAtom (MkIsExpAtom ak) lk -> case lk of
                Refl -> case evalExpAtom ak x of
                    Nothing -> case eq of {}
                    Just y -> MkESubtreeExit (MkIsENat k') (MkIsEAddr y) (leRefl (Succ k')) (EExecAtom (MkIsEAddr x) (MkIsEAddr y) Refl) eq
            EWWApp (MkIsENat fId) (MkIsENat gId) lkApp wwF wwG -> case lkApp of
                Refl -> case runENodesSubtreeSound fuel' k' nodes fId (ETagR x) stk z leK' wwF eq of
                    MkESubtreeExit (MkIsENat m1) (MkIsEAddr out1) le1 exF eq1 -> case m1 of
                        Zero -> case eq1 of {}
                        Succ m1' -> case eWellWiredParent wwF of
                            MkIsEParentLookup _ lkF -> case lkF of
                                Refl -> case out1 of
                                    EBase _ -> case eq1 of {}
                                    EPair _ _ -> case eq1 of {}
                                    ETagR y ->
                                        let leM1'K :: LE (Succ m1') (Succ k')
                                            leM1'K = leSuccR (lePredE (Succ m1') le1)
                                         in MkESubtreeExit (MkIsENat m1') (MkIsEAddr y) leM1'K (EExecAppDirect exF) eq1
                                    ETagL u ->
                                        let leM1'K' :: LE m1' k'
                                            leM1'K' = leTrans (lePredE m1' (leRefl (Succ m1'))) (lePredE (Succ m1') le1)
                                         in case runENodesLoopSound fuel' m1' nodes nid fId gId u stk z (leTrans leM1'K' leK') lkApp wwF wwG eq1 of
                                                MkELoopExitRun (MkIsENat m2) (MkIsEAddr y) le2 lp eq2 ->
                                                    MkESubtreeExit (MkIsENat m2) (MkIsEAddr y) (leSuccR (leTrans le2 leM1'K')) (EExecAppEnter exF lp) eq2
            EWWBox (MkIsENat bodyId) lkBox wwBody -> case lkBox of
                Refl -> case x of
                    EBase _ -> case eq of {}
                    ETagL _ -> case eq of {}
                    ETagR _ -> case eq of {}
                    EPair kTag inner -> case runENodesSubtreeSound fuel' k' nodes bodyId inner (kTag : stk) z leK' wwBody eq of
                        MkESubtreeExit (MkIsENat m1) (MkIsEAddr y) le1 exBody eq1 -> case m1 of
                            Zero -> case eq1 of {}
                            Succ m1' -> case eWellWiredParent wwBody of
                                MkIsEParentLookup _ lkBody -> case lkBody of
                                    Refl ->
                                        let leM1'K :: LE (Succ m1') (Succ k')
                                            leM1'K = leSuccR (lePredE (Succ m1') le1)
                                         in MkESubtreeExit (MkIsENat m1') (MkIsEAddr (EPair kTag y)) leM1'K (EExecBang (MkIsCopyTag kTag) exBody) eq1

eStepResultJustExit :: foreach (res :: EStepResult) (z :: EAddr) -> eStepResultToMaybe res :~: Just z -> res :~: EStepExit z []
eStepResultJustExit (EStepMove _) _ eq = case eq of {}
eStepResultJustExit (EStepExit _ []) _ Refl = Refl
eStepResultJustExit (EStepExit _ (_ : _)) _ eq = case eq of {}
eStepResultJustExit EStepStuck _ eq = case eq of {}

-- | Soundness of the copy-free static 'GoIExpNet' single-token machine: any exit of 'evalExpNet' belongs to 'EExec'.
runExpTokenToEExec ::
    foreach (k :: Nat) (e :: GoIExp) (x :: EAddr) (z :: EAddr) ->
    evalExpNet k (compileGoIExp e) x :~: Just z ->
    EExec e x z
runExpTokenToEExec k e x z eqMaybe = go (compileGoIExpAt EPLRoot Zero e) Refl (compileGoIExpWellWired e) eqMaybe
  where
    go ::
        foreach (acc :: ECompileAcc) ->
        acc :~: compileGoIExpAt EPLRoot Zero e ->
        EWellWired (expNetNodes (compileGoIExp e)) Zero EPLRoot e ->
        evalExpNet k (compileGoIExp e) x :~: Just z ->
        EExec e x z
    go (MkECompileAcc _ nodes) Refl ww eqM =
        let eqExit = eStepResultJustExit (runENodes k nodes (MkGoIExpToken Zero EDirDown x [])) z eqM
         in case runENodesSubtreeSound k k nodes Zero x [] z (leRefl k) ww eqExit of
                MkESubtreeExit (MkIsENat m) _ _ ex eqUp -> case m of
                    Zero -> case eqUp of {}
                    Succ _ -> case eWellWiredParent ww of
                        MkIsEParentLookup _ lkRoot -> case lkRoot of
                            Refl -> case eqUp of
                                Refl -> ex

-- | Existential step count for observational agreement between two 'GoIExp' nets.
type ExistsExpNetEval :: GoIExp -> EAddr -> EAddr -> Type
data ExistsExpNetEval g x y where
    MkExistsExpNetEval ::
        IsENat k ->
        evalExpNet k (compileGoIExp g) x :~: Just y ->
        ExistsExpNetEval g x y

-- | Equivalent 'GoIExp' circuits produce the exact same static token-machine observations.
goiExpEqvSameNetResult ::
    foreach (k :: Nat) (g1 :: GoIExp) (g2 :: GoIExp) (x :: EAddr) (y :: EAddr) ->
    GoIExpEqv g1 g2 ->
    evalExpNet k (compileGoIExp g1) x :~: Just y ->
    ExistsExpNetEval g2 x y
goiExpEqvSameNetResult k g1 g2 x y (MkGoIExpEqv fwd _) eqRun =
    case eExecToRunToken g2 (fwd (runExpTokenToEExec k g1 x y eqRun)) of
        MkExistsESteps k2 eq2 -> MkExistsExpNetEval k2 eq2

-- ---------------------------------------------------------------------------
-- Full SKI compilation and beta-conversion soundness
-- ---------------------------------------------------------------------------

-- | Inductive witness that a closed 'HTerm' (@SKI@) compiles via Girard Kleisli translation to a 'GoIExp' circuit.
type CompiledSKI :: HTerm -> GoIExp -> Type
data CompiledSKI t g where
    CSKIK :: CompiledSKI HK goiSK_K
    CSKIS :: CompiledSKI HS goiSK_S
    CSKII :: CompiledSKI HI goiSK_I
    CSKIB :: CompiledSKI HB (expKleisliApp (expKleisliApp goiSK_S (expKleisliApp goiSK_K goiSK_S)) goiSK_K)
    CSKIC ::
        CompiledSKI
            HC
            ( expKleisliApp
                ( expKleisliApp
                    goiSK_S
                    ( expKleisliApp
                        ( expKleisliApp
                            (expKleisliApp (expKleisliApp goiSK_S (expKleisliApp goiSK_K goiSK_S)) goiSK_K)
                            (expKleisliApp (expKleisliApp goiSK_S (expKleisliApp goiSK_K goiSK_S)) goiSK_K)
                        )
                        goiSK_S
                    )
                )
                (expKleisliApp goiSK_K goiSK_K)
            )
    CSKIW :: CompiledSKI HW (expKleisliApp (expKleisliApp goiSK_S goiSK_S) (expKleisliApp goiSK_K goiSK_I))
    CSKIApp :: CompiledSKI f gf -> CompiledSKI a ga -> CompiledSKI (HApp f a) (expKleisliApp gf ga)

-- | Convert a successful 'compileSKIToGoIExp' call into a structural 'CompiledSKI' witness.
compileSKIToWitness :: foreach (t :: HTerm) (g :: GoIExp) -> compileSKIToGoIExp t :~: Just g -> CompiledSKI t g
compileSKIToWitness HK _ Refl = CSKIK
compileSKIToWitness HS _ Refl = CSKIS
compileSKIToWitness HI _ Refl = CSKII
compileSKIToWitness HB _ Refl = CSKIB
compileSKIToWitness HC _ Refl = CSKIC
compileSKIToWitness HW _ Refl = CSKIW
compileSKIToWitness (HApp f a) g eq = go (compileSKIToGoIExp f) (compileSKIToGoIExp a) Refl Refl eq
  where
    go ::
        foreach (mf :: Maybe GoIExp) (ma :: Maybe GoIExp) ->
        compileSKIToGoIExp f :~: mf ->
        compileSKIToGoIExp a :~: ma ->
        compileSKIJoinApp mf ma :~: Just g ->
        CompiledSKI (HApp f a) g
    go Nothing _ _ _ e = case e of {}
    go (Just _) Nothing _ _ e = case e of {}
    go (Just gf) (Just ga) eqF eqA Refl = CSKIApp (compileSKIToWitness f gf eqF) (compileSKIToWitness a ga eqA)
compileSKIToWitness (HVar _) _ eq = case eq of {}

-- | Recover the 'compileSKIToGoIExp' equation from a 'CompiledSKI' witness.
compiledSKIToEq :: forall {t :: HTerm} {g :: GoIExp}. CompiledSKI t g -> compileSKIToGoIExp t :~: Just g
compiledSKIToEq CSKIK = Refl
compiledSKIToEq CSKIS = Refl
compiledSKIToEq CSKII = Refl
compiledSKIToEq CSKIB = Refl
compiledSKIToEq CSKIC = Refl
compiledSKIToEq CSKIW = Refl
compiledSKIToEq (CSKIApp cf ca) = case compiledSKIToEq cf of
    Refl -> case compiledSKIToEq ca of
        Refl -> Refl

-- | Compilation of a closed 'HTerm' via 'compileSKIToGoIExp' is unique.
compiledSKIUnique :: forall {t :: HTerm} {g1 :: GoIExp} {g2 :: GoIExp}. CompiledSKI t g1 -> CompiledSKI t g2 -> g1 :~: g2
compiledSKIUnique CSKIK CSKIK = Refl
compiledSKIUnique CSKIS CSKIS = Refl
compiledSKIUnique CSKII CSKII = Refl
compiledSKIUnique CSKIB CSKIB = Refl
compiledSKIUnique CSKIC CSKIC = Refl
compiledSKIUnique CSKIW CSKIW = Refl
compiledSKIUnique (CSKIApp f1 a1) (CSKIApp f2 a2) = case compiledSKIUnique f1 f2 of
    Refl -> case compiledSKIUnique a1 a2 of
        Refl -> Refl

-- | Retained runtime copy of a type-level 'GoIExp'.
type IsGoIExp :: GoIExp -> Type
data IsGoIExp g where
    MkIsGoIExp :: foreach (g :: GoIExp) -> IsGoIExp g

-- | Recover the retained 'GoIExp' circuit from a 'CompiledSKI' witness.
compiledSKIGoI :: forall {t :: HTerm} {g :: GoIExp}. CompiledSKI t g -> IsGoIExp g
compiledSKIGoI CSKIK = MkIsGoIExp goiSK_K
compiledSKIGoI CSKIS = MkIsGoIExp goiSK_S
compiledSKIGoI CSKII = MkIsGoIExp goiSK_I
compiledSKIGoI CSKIB = MkIsGoIExp (expKleisliApp (expKleisliApp goiSK_S (expKleisliApp goiSK_K goiSK_S)) goiSK_K)
compiledSKIGoI CSKIC =
    MkIsGoIExp
        ( expKleisliApp
            ( expKleisliApp
                goiSK_S
                ( expKleisliApp
                    ( expKleisliApp
                        (expKleisliApp (expKleisliApp goiSK_S (expKleisliApp goiSK_K goiSK_S)) goiSK_K)
                        (expKleisliApp (expKleisliApp goiSK_S (expKleisliApp goiSK_K goiSK_S)) goiSK_K)
                    )
                    goiSK_S
                )
            )
            (expKleisliApp goiSK_K goiSK_K)
        )
compiledSKIGoI CSKIW = MkIsGoIExp (expKleisliApp (expKleisliApp goiSK_S goiSK_S) (expKleisliApp goiSK_K goiSK_I))
compiledSKIGoI (CSKIApp cf ca) = case compiledSKIGoI cf of
    MkIsGoIExp gf -> case compiledSKIGoI ca of
        MkIsGoIExp ga -> MkIsGoIExp (expKleisliApp gf ga)

-- | Derived @I@ law for @goiSK_I = S K K@ in 'goiExpKleisliCA'.
goiSKILaw :: foreach (x :: GoIExp) -> GoIExpEqv (expKleisliApp goiSK_I x) x
goiSKILaw x =
    goiExpEqvTrans
        (caS goiExpKleisliCA goiSK_K goiSK_K x)
        (caK goiExpKleisliCA @(expKleisliApp goiSK_K x) x)

-- | Derived @B@ law in 'goiExpKleisliCA'.
goiSKBLaw ::
    foreach (x :: GoIExp) (y :: GoIExp) (z :: GoIExp) ->
    GoIExpEqv
        (expKleisliApp (expKleisliApp (expKleisliApp (expKleisliApp (expKleisliApp goiSK_S (expKleisliApp goiSK_K goiSK_S)) goiSK_K) x) y) z)
        (expKleisliApp x (expKleisliApp y z))
goiSKBLaw x y z =
    goiExpEqvTrans
        (caAppL goiExpKleisliCA z (caAppL goiExpKleisliCA y (caS goiExpKleisliCA (expKleisliApp goiSK_K goiSK_S) goiSK_K x)))
        ( goiExpEqvTrans
            (caAppL goiExpKleisliCA z (caAppL goiExpKleisliCA y (caAppL goiExpKleisliCA (expKleisliApp goiSK_K x) (caK goiExpKleisliCA @x goiSK_S))))
            ( goiExpEqvTrans
                (caS goiExpKleisliCA (expKleisliApp goiSK_K x) y z)
                (caAppL goiExpKleisliCA (expKleisliApp y z) (caK goiExpKleisliCA @z x))
            )
        )

-- | Derived @C@ law in 'goiExpKleisliCA'.
goiSKCLaw ::
    foreach (x :: GoIExp) (y :: GoIExp) (z :: GoIExp) ->
    GoIExpEqv
        ( expKleisliApp
            ( expKleisliApp
                ( expKleisliApp
                    ( expKleisliApp
                        ( expKleisliApp
                            goiSK_S
                            ( expKleisliApp
                                ( expKleisliApp
                                    (expKleisliApp (expKleisliApp goiSK_S (expKleisliApp goiSK_K goiSK_S)) goiSK_K)
                                    (expKleisliApp (expKleisliApp goiSK_S (expKleisliApp goiSK_K goiSK_S)) goiSK_K)
                                )
                                goiSK_S
                            )
                        )
                        (expKleisliApp goiSK_K goiSK_K)
                    )
                    x
                )
                y
            )
            z
        )
        (expKleisliApp (expKleisliApp x z) y)
goiSKCLaw x y z =
    go
        (expKleisliApp (expKleisliApp goiSK_S (expKleisliApp goiSK_K goiSK_S)) goiSK_K)
        Refl
  where
    go ::
        foreach (bSk :: GoIExp) ->
        bSk :~: expKleisliApp (expKleisliApp goiSK_S (expKleisliApp goiSK_K goiSK_S)) goiSK_K ->
        GoIExpEqv
            (expKleisliApp (expKleisliApp (expKleisliApp (expKleisliApp (expKleisliApp goiSK_S (expKleisliApp (expKleisliApp bSk bSk) goiSK_S)) (expKleisliApp goiSK_K goiSK_K)) x) y) z)
            (expKleisliApp (expKleisliApp x z) y)
    go bSk Refl =
        goiExpEqvTrans
            (caAppL goiExpKleisliCA z (caAppL goiExpKleisliCA y (caS goiExpKleisliCA (expKleisliApp (expKleisliApp bSk bSk) goiSK_S) (expKleisliApp goiSK_K goiSK_K) x)))
            ( goiExpEqvTrans
                (caAppL goiExpKleisliCA z (caAppL goiExpKleisliCA y (caAppR goiExpKleisliCA (expKleisliApp (expKleisliApp (expKleisliApp bSk bSk) goiSK_S) x) (caK goiExpKleisliCA @x goiSK_K))))
                ( goiExpEqvTrans
                    (caAppL goiExpKleisliCA z (caAppL goiExpKleisliCA y (caAppL goiExpKleisliCA goiSK_K (goiSKBLaw bSk goiSK_S x))))
                    ( goiExpEqvTrans
                        (caAppL goiExpKleisliCA z (goiSKBLaw (expKleisliApp goiSK_S x) goiSK_K y))
                        ( goiExpEqvTrans
                            (caS goiExpKleisliCA x (expKleisliApp goiSK_K y) z)
                            (caAppR goiExpKleisliCA (expKleisliApp x z) (caK goiExpKleisliCA @z y))
                        )
                    )
                )
            )

-- | Derived @W@ law in 'goiExpKleisliCA'.
goiSKWLaw ::
    foreach (x :: GoIExp) (y :: GoIExp) ->
    GoIExpEqv
        (expKleisliApp (expKleisliApp (expKleisliApp (expKleisliApp goiSK_S goiSK_S) (expKleisliApp goiSK_K goiSK_I)) x) y)
        (expKleisliApp (expKleisliApp x y) y)
goiSKWLaw x y =
    goiExpEqvTrans
        (caAppL goiExpKleisliCA y (caS goiExpKleisliCA goiSK_S (expKleisliApp goiSK_K goiSK_I) x))
        ( goiExpEqvTrans
            (caAppL goiExpKleisliCA y (caAppR goiExpKleisliCA (expKleisliApp goiSK_S x) (caK goiExpKleisliCA @x goiSK_I)))
            ( goiExpEqvTrans
                (caS goiExpKleisliCA x goiSK_I y)
                (caAppR goiExpKleisliCA (expKleisliApp x y) (goiSKILaw y))
            )
        )

-- | Every single 'HStep' at tier @TierSK@ preserves extensional 'GoIExpEqv'.
skiStepSound ::
    forall {t1 :: HTerm} {t2 :: HTerm} {g1 :: GoIExp} {g2 :: GoIExp}.
    HStep TierSK t1 t2 ->
    CompiledSKI t1 g1 ->
    CompiledSKI t2 g2 ->
    GoIExpEqv g1 g2
skiStepSound HSB (CSKIApp (CSKIApp (CSKIApp CSKIB cx) cy) cz) (CSKIApp cx' (CSKIApp cy' cz')) =
    case compiledSKIUnique cx cx' of
        Refl -> case compiledSKIUnique cy cy' of
            Refl -> case compiledSKIUnique cz cz' of
                Refl -> case compiledSKIGoI cx of
                    MkIsGoIExp gx -> case compiledSKIGoI cy of
                        MkIsGoIExp gy -> case compiledSKIGoI cz of
                            MkIsGoIExp gz -> goiSKBLaw gx gy gz
skiStepSound HSC (CSKIApp (CSKIApp (CSKIApp CSKIC cx) cy) cz) (CSKIApp (CSKIApp cx' cz') cy') =
    case compiledSKIUnique cx cx' of
        Refl -> case compiledSKIUnique cy cy' of
            Refl -> case compiledSKIUnique cz cz' of
                Refl -> case compiledSKIGoI cx of
                    MkIsGoIExp gx -> case compiledSKIGoI cy of
                        MkIsGoIExp gy -> case compiledSKIGoI cz of
                            MkIsGoIExp gz -> goiSKCLaw gx gy gz
skiStepSound HSI (CSKIApp CSKII cx) cx' =
    case compiledSKIUnique cx cx' of
        Refl -> case compiledSKIGoI cx of
            MkIsGoIExp gx -> goiSKILaw gx
skiStepSound (HSK _) (CSKIApp (CSKIApp CSKIK cx) _) cx' =
    case compiledSKIUnique cx cx' of
        Refl -> case compiledSKIGoI cx of
            MkIsGoIExp gx -> caK goiExpKleisliCA gx
skiStepSound (HSW _) (CSKIApp (CSKIApp CSKIW cx) cy) (CSKIApp (CSKIApp cx' cy1) cy2) =
    case compiledSKIUnique cx cx' of
        Refl -> case compiledSKIUnique cy cy1 of
            Refl -> case compiledSKIUnique cy cy2 of
                Refl -> case compiledSKIGoI cx of
                    MkIsGoIExp gx -> case compiledSKIGoI cy of
                        MkIsGoIExp gy -> goiSKWLaw gx gy
skiStepSound (HSAppL st) (CSKIApp cf1 ca1) (CSKIApp cf2 ca2) =
    case compiledSKIUnique ca1 ca2 of
        Refl -> goiExpEqvAppL (skiStepSound st cf1 cf2)
skiStepSound (HSAppR st) (CSKIApp cf1 ca1) (CSKIApp cf2 ca2) =
    case compiledSKIUnique cf1 cf2 of
        Refl -> goiExpEqvAppR (goiExpEqvBang (skiStepSound st ca1 ca2))

-- | Every 'HStep' at tier @TierSK@ preserves closed compilability.
compiledSKIStepPres ::
    forall {t1 :: HTerm} {t2 :: HTerm} {g1 :: GoIExp}.
    HStep TierSK t1 t2 ->
    CompiledSKI t1 g1 ->
    ExistsCompiledSKI t2
compiledSKIStepPres HSB (CSKIApp (CSKIApp (CSKIApp CSKIB cx) cy) cz) = MkExistsCompiledSKI (CSKIApp cx (CSKIApp cy cz))
compiledSKIStepPres HSC (CSKIApp (CSKIApp (CSKIApp CSKIC cx) cy) cz) = MkExistsCompiledSKI (CSKIApp (CSKIApp cx cz) cy)
compiledSKIStepPres HSI (CSKIApp CSKII cx) = MkExistsCompiledSKI cx
compiledSKIStepPres (HSK _) (CSKIApp (CSKIApp CSKIK cx) _) = MkExistsCompiledSKI cx
compiledSKIStepPres (HSW _) (CSKIApp (CSKIApp CSKIW cx) cy) = MkExistsCompiledSKI (CSKIApp (CSKIApp cx cy) cy)
compiledSKIStepPres (HSAppL st) (CSKIApp cf ca) = case compiledSKIStepPres st cf of
    MkExistsCompiledSKI cf' -> MkExistsCompiledSKI (CSKIApp cf' ca)
compiledSKIStepPres (HSAppR st) (CSKIApp cf ca) = case compiledSKIStepPres st ca of
    MkExistsCompiledSKI ca' -> MkExistsCompiledSKI (CSKIApp cf ca')

type ExistsCompiledSKI :: HTerm -> Type
data ExistsCompiledSKI t where
    MkExistsCompiledSKI :: forall {t :: HTerm} {g :: GoIExp}. CompiledSKI t g -> ExistsCompiledSKI t

-- | Multi-step forward reduction on 'HTerm' at tier @TierSK@.
type SKIReduces :: HTerm -> HTerm -> Type
data SKIReduces a b where
    SKIRefl :: SKIReduces a a
    SKIStep :: HStep TierSK a mid -> SKIReduces mid b -> SKIReduces a b

-- | Soundness of multi-step @SKI@ reduction for closed 'HTerm' programs compiled to 'GoIExp'.
skiReducesSound ::
    forall {t1 :: HTerm} {t2 :: HTerm} {g1 :: GoIExp} {g2 :: GoIExp}.
    SKIReduces t1 t2 ->
    CompiledSKI t1 g1 ->
    CompiledSKI t2 g2 ->
    GoIExpEqv g1 g2
skiReducesSound SKIRefl c1 c2 = case compiledSKIUnique c1 c2 of
    Refl -> goiExpEqvRefl
skiReducesSound (SKIStep st rest) c1 c2 = case compiledSKIStepPres st c1 of
    MkExistsCompiledSKI cmid ->
        goiExpEqvTrans (skiStepSound st c1 cmid) (skiReducesSound rest cmid c2)

-- | Closed @SKI@-reducible terms produce identical copy-free 'GoIExpNet' token-machine observations.
skiReducesSameNetResult ::
    foreach (k :: Nat) (t1 :: HTerm) (t2 :: HTerm) (g1 :: GoIExp) (g2 :: GoIExp) (x :: EAddr) (y :: EAddr) ->
    compileSKIToGoIExp t1 :~: Just g1 ->
    compileSKIToGoIExp t2 :~: Just g2 ->
    SKIReduces t1 t2 ->
    evalExpNet k (compileGoIExp g1) x :~: Just y ->
    ExistsExpNetEval g2 x y
skiReducesSameNetResult k t1 t2 g1 g2 x y eq1 eq2 red eqRun =
    goiExpEqvSameNetResult
        k
        g1
        g2
        x
        y
        (skiReducesSound red (compileSKIToWitness t1 g1 eq1) (compileSKIToWitness t2 g2 eq2))
        eqRun

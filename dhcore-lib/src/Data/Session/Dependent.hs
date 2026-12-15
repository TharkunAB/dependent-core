{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE LinearTypes #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# OPTIONS_GHC -Wall -Werror -Werror=incomplete-patterns #-}

{- | Dependent linear and adjoint session types parameterized by involutive
dual mode theories ("Data.Logic.Adjoint.Dual.Dependent").

This module provides:

  * The five-mode involutive session mode theory @u >= a >= l >= a^perp >= c@
    ('SessMode', 'sessDualModeTheory') unifying shared persistent services
    ('SMShared'), affine cancellable channels ('SMAff'), and strictly linear
    channels ('SMLin'), together with dual mode homomorphisms from classical
    linear adjoint logic ('llToSessHom') and Ghost Doubling ('ghostToSessHom').
  * A small value universe ('ValTy', 'Val') supporting length-indexed vectors
    (@Vec Bool n@, @Vec Nat n@) and dependent session types ('Session') with
    'End', value-dependent 'Send'/'Recv', simple 'SendVal'/'RecvVal', internal
    choice 'Select', external choice 'Offer', and adjoint mode shifts
    'ShiftUp'/'ShiftDown'.
  * Constructive proofs of exact involutive duality ('dualSessionInv'),
    pairwise mode compatibility ('dualSessionCompat'), two-endpoint sequent
    well-formedness ('dualSessionWfSeq'), shift well-formedness preservation
    ('dualPreservesWf'), and negative 'Void' proofs rejecting mismatched
    endpoints ('noSendSend', 'noRecvRecv', 'noSendEnd', 'noMismatchedPayload',
    'noMismatchedVecLen', 'noMismatchedModeShared', 'noLinearUpToShared').
  * Small-step operational semantics for communicating dual endpoints ('Proc',
    'Config', 'StepRel', 'stepConfig', 'stepConfigLinear') with proofs of
    session fidelity ('stepPreservesDual', 'stepPreservesWf'), communication
    progress and deadlock-freedom ('dualProgress'), single-use linear channel
    consumption, and dual communication trace extraction ('TraceAction',
    'dualTrace', 'dualTraceInv', 'runConfigWithTrace').
  * Concrete worked protocols: length-indexed vector transfer
    ('vecTransferSender', 'vecTransferReceiver', 'runVecTransfer'), a
    replicable adjoint shared service with 'ShiftUp'/'ShiftDown' and choice
    ('sharedServiceServer', 'sharedServiceClientDouble',
    'sharedServiceClientVec', 'runSharedServicePair'), and affine channel
    cancellation ('cancelWeakEndpoint').

See Note [Dependent Linear and Adjoint Session Types] and
Note [Polarized Continuations for Exact Involutive Duality].
-}
module Data.Session.Dependent (
    -- * Five-mode involutive session mode theory
    SessMode (..),
    SingMode (..),
    demoteMode,
    SessGe (..),
    sessDual (..),
    SessHasRule (..),
    sessDualModeTheory,
    sessValueShared,
    sessHypShared,
    sessOnlyValueShared,
    sessOnlyHypShared,
    sessLinearTwoSidedRigid,
    sessAffineCanWeaken,
    sessAffineNoContr,
    sessLinearNoWeak,
    sessLinearNoContr,
    sessNotLinGeShared,
    sessNotAffGeShared,
    sessNotLinGeAff,
    llToSess (..),
    llToSessHom,
    ghostToSess (..),
    ghostToSessHom,
    affToSess (..),
    affToSessGe,
    affToSessRule,

    -- * Small value universe for dependent payloads
    ValTy (..),
    Val (..),
    valTyOf,
    eqVal,

    -- * Dependent adjoint session types and exact involutive duality
    Cont (..),
    flipCont (..),
    flipContInv,
    Session (..),
    dualSession (..),
    dualSessionInv,
    evalCont (..),
    evalContDual,
    sessionMode (..),
    dualSessionMode,
    dualSessionCompat,
    dualSessionWfSeq,
    WfSessionHead (..),
    dualPreservesWfHead,
    WfSession (..),
    dualPreservesWf,
    DualPair (..),
    dualPairSym,
    dualPairCompat,

    -- * Negative proofs rejecting mismatched endpoints and illegal shifts
    noSendSend,
    noRecvRecv,
    noSendValSendVal,
    noRecvValRecvVal,
    noSendEnd,
    noRecvEnd,
    noSelectSelect,
    noOfferOffer,
    noShiftUpShiftUp,
    noShiftDownShiftDown,
    noMismatchedPayload,
    noMismatchedVecLen,
    noMismatchedModeShared,
    noLinearUpToShared,

    -- * Communication traces and trace duality
    TraceAction (..),
    dualAction (..),
    dualActionInv,
    dualTrace (..),
    dualTraceInv,

    -- * Endpoint processes, small-step operational semantics, fidelity, and progress
    Proc (..),
    Config (..),
    StepResult (..),
    StepRel (..),
    WfStepResult (..),
    Progress (..),
    RunTrace (..),
    stepConfig,
    stepConfigLinear,
    stepPreservesDual,
    stepPreservesWf,
    dualProgress,
    runConfig,
    runConfigWithTrace,
    cancelWeakEndpoint,
    replicateSharedEndpoint,

    -- * Worked protocols: vector transfer, adjoint shared service, and affine cancellation
    vecTransferCont (..),
    vecTransferSender,
    vecTransferReceiver,
    runVecTransfer,
    sharedDoubleCont (..),
    sharedVecCont (..),
    sharedServiceProto (..),
    sharedServiceServer,
    sharedServiceClientDouble,
    sharedServiceClientVec,
    runSharedServicePair,
    affineProto (..),
    affineCancelExample,
) where

import Data.Kind (Type)
import Data.Logic.Adjoint.Dual.Dependent (
    Compat (..),
    CtxCompat (..),
    DualModeHom (..),
    DualModeTheory (..),
    GhostGe (..),
    GhostHasRule (..),
    GhostMode (..),
    HypMode (..),
    LLGe (..),
    LLHasRule (..),
    LLMode (..),
    Rigid (..),
    TwoSidedRigid (..),
    ValueMode (..),
    WfSeq (..),
    ghostDual (..),
    ghostOnlyValueU0,
    llDual (..),
 )
import Data.Logic.Adjoint.Mode.Dependent (
    AffGe (..),
    AffHasRule (..),
    AffMode (..),
    ModeAnn (..),
    ModeTheory (..),
    StructRule (..),
 )
import Data.Nat.Dependent (Nat (..), eqNat, plus)
import Data.Type.Equality ((:~:) (Refl))
import Data.Type.Equality.Dependent (Inspect (..), Matchability (..), sym)
import Data.Vec.Dependent (Vec (..), replicateVec)
import Data.Void (Void)
import Prelude (Bool (..), Eq (..), Show, (&&))

{- Note [Dependent Linear and Adjoint Session Types]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Binary session types govern structured communication between two dual
endpoints. Under the propositions-as-sessions correspondence, linear logic
propositions classify channels, cut reduction corresponds to synchronized
communication, and duality guarantees protocol fidelity and deadlock-freedom.

Primary published sources:

  * Kohei Honda (1993), "Types for Dyadic Interaction", CONCUR 1993,
    Springer LNCS 715, pp. 509-523 (binary session types and duality).
  * Luis Caires and Frank Pfenning (2010), "Session Types as Intuitionistic
    Linear Propositions", CONCUR 2010, Springer LNCS 6269, pp. 222-236
    (linear logic typing of session processes, fidelity, and progress).
  * Bernardo Toninho, Luis Caires, and Frank Pfenning (2011), "Dependent
    Session Types via Intuitionistic Linear Type Theory", PPDP 2011, ACM,
    pp. 161-172 (value-dependent send/receive quantification and progress).
  * Philip Wadler (2012), "Propositions as Sessions", ICFP 2012, ACM,
    pp. 273-286 (classical linear logic, involutive duality, and cut
    reduction as communication).
  * Klaas Pruiksma and Frank Pfenning (2021), "A Message-Passing
    Interpretation of Adjoint Logic", Journal of Logical and Algebraic
    Methods in Programming 120:100637; earlier version in PLACES 2019,
    EPTCS 291, pp. 60-79 (adjoint session types unifying linear, affine, and
    shared/replicable channels through mode shifts).

This module grounds adjoint session modes directly in the involutive dual
mode theory framework ('DualModeTheory', 'Compat', 'WfSeq', 'DualModeHom')
from "Data.Logic.Adjoint.Dual.Dependent" (Aram Hăvărneanu, Adjoint Logic,
manuscript, December 2026). In 'sessDualModeTheory':

  * @SMShared@ (@u@) is the unique value mode with @sigma(u) = {W, C}@:
    shared persistent services can be replicated ('replicateSharedEndpoint')
    or discarded ('cancelWeakEndpoint').
  * @SMAff@ (@a@) has @sigma(a) = {W}@: affine channels can be cancelled via
    weakening but cannot be duplicated ('sessAffineNoContr').
  * @SMLin@ (@l@) is two-sided rigid with @sigma(l) = {}@: linear channels
    step strictly once per action with neither weakening nor contraction.
  * @SMAffHyp@ (@a^perp@) and @SMSharedHyp@ (@c@) are the dual client modes
    with @dual u = c@, @dual a = a^perp@, and @dual l = l@.

An adjoint shift 'ShiftUp' @m k s@ (with @m >= k@) moves an endpoint from a
higher mode @m@ down to a lower mode @k@ (for example, a shared service at
@SMShared@ accepting an acquire request into a linear @SMLin@ session). Its
dual 'ShiftDown' @dual m@ @dual k@ @dual s@ satisfies @dual k >= dual m@ by
order anti-automorphism ('dmtDualAnti').
-}

{- Note [Polarized Continuations for Exact Involutive Duality]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A value-dependent session type carries a continuation function
@k :: Val t -> Session mode@. Naive dualization
@dual (Send m t k) = Recv (dual m) t (\x -> dual (k x))@ introduces a fresh
lambda inside the recursive definition. Without function extensionality,
@(\x -> dual (dual (k x)))@ does not equal @k@ propositionally, and a lambda
in a recursive RHS prevents the function from reducing in types.

To obtain exact propositional involution @dualSession d (dualSession d s) :~: s@
and full type-level reduction of 'dualSession', we wrap every dependent
continuation in a two-constructor polarized container 'Cont':

  * @KPos k@ denotes the direct continuation @x |-> k x@.
  * @KNeg k@ denotes the dualized continuation @x |-> dualSession d (k x)@.

Dualization flips only the constructor tag ('flipCont'), which is definitionally
involutive ('flipContInv') with no lambda in 'dualSession'. When a dependent
'Send'/'Recv' communicates a value @x :: Val t@, 'evalCont' forces the tag
and 'evalContDual' relates the two sides.

The payload universe 'ValTy'/'Val' is kept small (closed algebraic types with
length-indexed vectors) so that 'Session' and 'Proc' remain strictly positive
and every definition in this module verifies as total.
-}

-- ---------------------------------------------------------------------------
-- 1. Five-mode involutive session mode theory
-- ---------------------------------------------------------------------------

{- | Five-point involutive session mode chain @u >= a >= l >= a^perp >= c@:
shared persistent services ('SMShared'), affine cancellable endpoints
('SMAff'), strictly linear endpoints ('SMLin'), affine dual handles
('SMAffHyp'), and shared-service client handles ('SMSharedHyp').
-}
data SessMode
    = SMShared
    | SMAff
    | SMLin
    | SMAffHyp
    | SMSharedHyp
    deriving (Eq, Show)

-- | Runtime singleton witness for a concrete 'SessMode' index.
type SingMode :: SessMode -> Type
data SingMode m where
    SMSharedS :: SingMode SMShared
    SMAffS :: SingMode SMAff
    SMLinS :: SingMode SMLin
    SMAffHypS :: SingMode SMAffHyp
    SMSharedHypS :: SingMode SMSharedHyp

-- | Demote a 'SingMode' witness to its value-level 'SessMode'.
demoteMode :: SingMode m -> SessMode
demoteMode SMSharedS = SMShared
demoteMode SMAffS = SMAff
demoteMode SMLinS = SMLin
demoteMode SMAffHypS = SMAffHyp
demoteMode SMSharedHypS = SMSharedHyp

-- | Preorder on 'SessMode': @SMShared >= SMAff >= SMLin >= SMAffHyp >= SMSharedHyp@.
type SessGe :: SessMode -> SessMode -> Type
data SessGe m k where
    SGRefl :: SessGe m m
    SGSharedAff :: SessGe SMShared SMAff
    SGSharedLin :: SessGe SMShared SMLin
    SGSharedAffHyp :: SessGe SMShared SMAffHyp
    SGSharedHyp :: SessGe SMShared SMSharedHyp
    SGAffLin :: SessGe SMAff SMLin
    SGAffAffHyp :: SessGe SMAff SMAffHyp
    SGAffHyp :: SessGe SMAff SMSharedHyp
    SGLinAffHyp :: SessGe SMLin SMAffHyp
    SGLinHyp :: SessGe SMLin SMSharedHyp
    SGAffHypHyp :: SessGe SMAffHyp SMSharedHyp

-- | Order-reversing involution on 'SessMode'.
sessDual :: SessMode -> SessMode
sessDual SMShared = SMSharedHyp
sessDual SMAff = SMAffHyp
sessDual SMLin = SMLin
sessDual SMAffHyp = SMAff
sessDual SMSharedHyp = SMShared

-- | Structural permissions of 'SessMode': @sigma(u) = {W, C}@, @sigma(a) = {W}@, all others empty.
type SessHasRule :: StructRule -> SessMode -> Type
data SessHasRule r m where
    SHRWeakShared :: SessHasRule SRWeak SMShared
    SHRContrShared :: SessHasRule SRContr SMShared
    SHRWeakAff :: SessHasRule SRWeak SMAff

-- | Retained evaluator for 'sessDual'.
sessDualEval :: foreach (m :: SessMode) -> Inspect (sessDual m)
sessDualEval SMShared = Reveal SMSharedHyp Refl
sessDualEval SMAff = Reveal SMAffHyp Refl
sessDualEval SMLin = Reveal SMLin Refl
sessDualEval SMAffHyp = Reveal SMAff Refl
sessDualEval SMSharedHyp = Reveal SMShared Refl

-- | Proof that 'sessDual' is an involution.
sessDualInv :: foreach (m :: SessMode) -> sessDual (sessDual m) :~: m
sessDualInv SMShared = Refl
sessDualInv SMAff = Refl
sessDualInv SMLin = Refl
sessDualInv SMAffHyp = Refl
sessDualInv SMSharedHyp = Refl

-- | Verified five-mode involutive dual mode theory for adjoint session types.
sessDualModeTheory :: DualModeTheory SessMode SessGe sessDual SessHasRule
sessDualModeTheory =
    MkDualModeTheory
        { dmtBase =
            MkModeTheory
                { mtRefl = SGRefl
                , mtTrans = transSG
                , mtMono = monoSG
                }
        , dmtDualEval = sessDualEval
        , dmtDualInv = sessDualInv
        , dmtDualAnti = antiSG
        }
  where
    transSG :: SessGe m k -> SessGe k r -> SessGe m r
    transSG SGRefl g = g
    transSG g SGRefl = g
    transSG SGSharedAff SGAffLin = SGSharedLin
    transSG SGSharedAff SGAffAffHyp = SGSharedAffHyp
    transSG SGSharedAff SGAffHyp = SGSharedHyp
    transSG SGSharedLin SGLinAffHyp = SGSharedAffHyp
    transSG SGSharedLin SGLinHyp = SGSharedHyp
    transSG SGSharedAffHyp SGAffHypHyp = SGSharedHyp
    transSG SGAffLin SGLinAffHyp = SGAffAffHyp
    transSG SGAffLin SGLinHyp = SGAffHyp
    transSG SGAffAffHyp SGAffHypHyp = SGAffHyp
    transSG SGLinAffHyp SGAffHypHyp = SGLinHyp

    monoSG :: SessGe m k -> SessHasRule r k -> SessHasRule r m
    monoSG SGRefl h = h
    monoSG SGSharedAff SHRWeakAff = SHRWeakShared
    monoSG SGSharedLin h = case h of {}
    monoSG SGSharedAffHyp h = case h of {}
    monoSG SGSharedHyp h = case h of {}
    monoSG SGAffLin h = case h of {}
    monoSG SGAffAffHyp h = case h of {}
    monoSG SGAffHyp h = case h of {}
    monoSG SGLinAffHyp h = case h of {}
    monoSG SGLinHyp h = case h of {}
    monoSG SGAffHypHyp h = case h of {}

    antiSG :: SessGe m k -> SessGe (sessDual k) (sessDual m)
    antiSG SGRefl = SGRefl
    antiSG SGSharedAff = SGAffHypHyp
    antiSG SGSharedLin = SGLinHyp
    antiSG SGSharedAffHyp = SGAffHyp
    antiSG SGSharedHyp = SGSharedHyp
    antiSG SGAffLin = SGLinAffHyp
    antiSG SGAffAffHyp = SGAffAffHyp
    antiSG SGAffHyp = SGSharedAffHyp
    antiSG SGLinAffHyp = SGAffLin
    antiSG SGLinHyp = SGSharedLin
    antiSG SGAffHypHyp = SGSharedAff

-- | In 'SessMode', shared mode 'SMShared' is a value mode.
sessValueShared :: ValueMode SessGe sessDual SessHasRule SMShared
sessValueShared =
    MkValueMode
        { vmWeak = SHRWeakShared
        , vmContr = SHRContrShared
        , vmRigid = MkRigid (\h -> case h of {})
        , vmUpper = SGSharedHyp
        }

-- | In 'SessMode', shared client mode 'SMSharedHyp' is a hypothesis mode.
sessHypShared :: HypMode SessGe sessDual SessHasRule SMSharedHyp
sessHypShared = MkHypMode sessValueShared

-- | 'SMShared' is the unique value mode of 'sessDualModeTheory'.
sessOnlyValueShared :: foreach (m :: SessMode) -> ValueMode SessGe sessDual SessHasRule m -> m :~: SMShared
sessOnlyValueShared SMShared _ = Refl
sessOnlyValueShared SMAff vm = case vmContr vm of {}
sessOnlyValueShared SMLin vm = case vmWeak vm of {}
sessOnlyValueShared SMAffHyp vm = case vmWeak vm of {}
sessOnlyValueShared SMSharedHyp vm = case vmWeak vm of {}

-- | 'SMSharedHyp' is the unique hypothesis mode of 'sessDualModeTheory'.
sessOnlyHypShared :: foreach (m :: SessMode) -> HypMode SessGe sessDual SessHasRule m -> m :~: SMSharedHyp
sessOnlyHypShared SMShared (MkHypMode vm) = case vmWeak vm of {}
sessOnlyHypShared SMAff (MkHypMode vm) = case vmWeak vm of {}
sessOnlyHypShared SMLin (MkHypMode vm) = case vmWeak vm of {}
sessOnlyHypShared SMAffHyp (MkHypMode vm) = case vmContr vm of {}
sessOnlyHypShared SMSharedHyp _ = Refl

-- | Strictly linear session mode 'SMLin' is two-sided rigid.
sessLinearTwoSidedRigid :: TwoSidedRigid sessDual SessHasRule SMLin
sessLinearTwoSidedRigid = MkTwoSidedRigid (\h -> case h of {}) (\h -> case h of {})

-- | Affine session mode 'SMAff' admits weakening (channel cancellation).
sessAffineCanWeaken :: SessHasRule SRWeak SMAff
sessAffineCanWeaken = SHRWeakAff

-- | Affine session mode 'SMAff' does not admit contraction (duplication).
sessAffineNoContr :: SessHasRule SRContr SMAff -> Void
sessAffineNoContr h = case h of {}

-- | Strictly linear session mode 'SMLin' does not admit weakening.
sessLinearNoWeak :: SessHasRule SRWeak SMLin -> Void
sessLinearNoWeak h = case h of {}

-- | Strictly linear session mode 'SMLin' does not admit contraction.
sessLinearNoContr :: SessHasRule SRContr SMLin -> Void
sessLinearNoContr h = case h of {}

-- | Strict separation: linear mode cannot shift up to shared mode.
sessNotLinGeShared :: SessGe SMLin SMShared -> Void
sessNotLinGeShared g = case g of {}

-- | Strict separation: affine mode cannot shift up to shared mode.
sessNotAffGeShared :: SessGe SMAff SMShared -> Void
sessNotAffGeShared g = case g of {}

-- | Strict separation: linear mode cannot shift up to affine mode.
sessNotLinGeAff :: SessGe SMLin SMAff -> Void
sessNotLinGeAff g = case g of {}

-- | Embedding of classical linear adjoint modes 'LLMode' into 'SessMode'.
llToSess :: LLMode -> SessMode
llToSess LLU = SMShared
llToSess LLL = SMLin
llToSess LLC = SMSharedHyp

-- | Proof that 'llToSess' commutes with duality.
llToSessDual :: foreach (m :: LLMode) -> llToSess (llDual m) :~: sessDual (llToSess m)
llToSessDual LLU = Refl
llToSessDual LLL = Refl
llToSessDual LLC = Refl

-- | Dual mode theory homomorphism embedding @LL@ into 'sessDualModeTheory'.
llToSessHom :: DualModeHom LLGe llDual LLHasRule SessGe sessDual SessHasRule llToSess
llToSessHom =
    MkDualModeHom
        { homGe = \g -> case g of
            LLGeRefl -> SGRefl
            LLGeUL -> SGSharedLin
            LLGeLC -> SGLinHyp
            LLGeUC -> SGSharedHyp
        , homDual = llToSessDual
        , homHasRule = \h -> case h of
            LLWeakU -> SHRWeakShared
            LLContrU -> SHRContrShared
        , homValue = \m vm -> case m of
            LLU -> sessValueShared
            LLL -> case vmWeak vm of {}
            LLC -> case vmWeak vm of {}
        }

-- | Embedding of Ghost Doubling @M_G@ ('GhostMode') into 'SessMode'.
ghostToSess :: GhostMode -> SessMode
ghostToSess GMU0 = SMShared
ghostToSess GML = SMLin
ghostToSess GML0 = SMLin
ghostToSess GMC0 = SMSharedHyp

-- | Proof that 'ghostToSess' commutes with duality.
ghostToSessDual :: foreach (m :: GhostMode) -> ghostToSess (ghostDual m) :~: sessDual (ghostToSess m)
ghostToSessDual GMU0 = Refl
ghostToSessDual GML = Refl
ghostToSessDual GML0 = Refl
ghostToSessDual GMC0 = Refl

-- | Dual mode theory homomorphism embedding Ghost Doubling @M_G@ into 'sessDualModeTheory'.
ghostToSessHom :: DualModeHom GhostGe ghostDual GhostHasRule SessGe sessDual SessHasRule ghostToSess
ghostToSessHom =
    MkDualModeHom
        { homGe = \g -> case g of
            GGRefl -> SGRefl
            GGU0L -> SGSharedLin
            GGU0L0 -> SGSharedLin
            GGLC0 -> SGLinHyp
            GGL0C0 -> SGLinHyp
            GGU0C0 -> SGSharedHyp
        , homDual = ghostToSessDual
        , homHasRule = \h -> case h of
            GHRWeakU0 -> SHRWeakShared
            GHRContrU0 -> SHRContrShared
        , homValue = \m vm -> case ghostOnlyValueU0 m vm of
            Refl -> sessValueShared
        }

-- | Embedding of intuitionistic 'AffMode' (@U >= A >= L@) into the upper half of 'SessMode'.
affToSess :: AffMode -> SessMode
affToSess AffU = SMShared
affToSess AffA = SMAff
affToSess AffL = SMLin

-- | 'affToSess' preserves the affine/linear/unrestricted preorder.
affToSessGe :: AffGe m k -> SessGe (affToSess m) (affToSess k)
affToSessGe AffGeRefl = SGRefl
affToSessGe AffGeUA = SGSharedAff
affToSessGe AffGeAL = SGAffLin
affToSessGe AffGeUL = SGSharedLin

-- | 'affToSess' preserves structural permissions.
affToSessRule :: AffHasRule r m -> SessHasRule r (affToSess m)
affToSessRule AffWeakU = SHRWeakShared
affToSessRule AffContrU = SHRContrShared
affToSessRule AffWeakA = SHRWeakAff

-- ---------------------------------------------------------------------------
-- 2. Small value universe for dependent payloads
-- ---------------------------------------------------------------------------

-- | Codes for small payload types exchanged over dependent sessions and choreographies.
data ValTy
    = VTUnit
    | VTBool
    | VTNat
    | VTVecBool Nat
    | VTVecNat Nat
    | VTPair ValTy ValTy
    deriving (Eq, Show)

-- | Typed runtime values classified by 'ValTy'.
type Val :: ValTy -> Type
data Val t where
    ValUnit :: Val VTUnit
    ValBool :: Bool -> Val VTBool
    ValNat :: Nat -> Val VTNat
    ValVecBool :: Vec Bool n -> Val (VTVecBool n)
    ValVecNat :: Vec Nat n -> Val (VTVecNat n)
    ValPair :: Val t1 -> Val t2 -> Val (VTPair t1 t2)

-- | Extract the length of a 'Vec' at runtime.
vecLen :: Vec a n -> Nat
vecLen VNil = Zero
vecLen (VCons _ xs) = Succ (vecLen xs)

-- | Recover the 'ValTy' code of a runtime payload value.
valTyOf :: Val t -> ValTy
valTyOf ValUnit = VTUnit
valTyOf (ValBool _) = VTBool
valTyOf (ValNat _) = VTNat
valTyOf (ValVecBool xs) = VTVecBool (vecLen xs)
valTyOf (ValVecNat xs) = VTVecNat (vecLen xs)
valTyOf (ValPair a b) = VTPair (valTyOf a) (valTyOf b)

-- | Decidable equality on equal-length boolean vectors.
eqVecBool :: Vec Bool n -> Vec Bool n -> Bool
eqVecBool VNil VNil = True
eqVecBool (VCons b1 xs) (VCons b2 ys) = eqBool b1 b2 && eqVecBool xs ys
  where
    eqBool True True = True
    eqBool False False = True
    eqBool _ _ = False

-- | Decidable equality on equal-length natural-number vectors.
eqVecNat :: Vec Nat n -> Vec Nat n -> Bool
eqVecNat VNil VNil = True
eqVecNat (VCons x xs) (VCons y ys) = eqNat x y && eqVecNat xs ys

-- | Decidable structural equality on typed 'Val' payloads.
eqVal :: Val t -> Val t -> Bool
eqVal ValUnit ValUnit = True
eqVal (ValBool True) (ValBool True) = True
eqVal (ValBool False) (ValBool False) = True
eqVal (ValBool _) (ValBool _) = False
eqVal (ValNat m) (ValNat n) = eqNat m n
eqVal (ValVecBool xs) (ValVecBool ys) = eqVecBool xs ys
eqVal (ValVecNat xs) (ValVecNat ys) = eqVecNat xs ys
eqVal (ValPair a1 b1) (ValPair a2 b2) = eqVal a1 a2 && eqVal b1 b2

-- ---------------------------------------------------------------------------
-- 3. Dependent adjoint session types and exact involutive duality
-- ---------------------------------------------------------------------------

{- | Polarized dependent session continuation.
See Note [Polarized Continuations for Exact Involutive Duality].
-}
data Cont mode (t :: ValTy)
    = KPos (Val t %Unmatchable -> Session mode)
    | KNeg (Val t %Unmatchable -> Session mode)

-- | Invert the polarity of a dependent continuation.
flipCont :: Cont mode t -> Cont mode t
flipCont (KPos k) = KNeg k
flipCont (KNeg k) = KPos k

-- | Proof that 'flipCont' is definitionally involutive.
flipContInv :: forall {mode :: Type} {t :: ValTy}. foreach (c :: Cont mode t) -> flipCont (flipCont c) :~: c
flipContInv (KPos _) = Refl
flipContInv (KNeg _) = Refl

{- | Dependent adjoint session type parameterized by an arbitrary mode carrier
@mode@. Supports protocol termination ('End'), value-dependent send/receive
('Send', 'Recv'), non-dependent send/receive ('SendVal', 'RecvVal'), internal
and external binary choice ('Select', 'Offer'), and adjoint mode shifts
('ShiftUp', 'ShiftDown').
-}
type Session :: Type -> Type
data Session mode where
    End :: mode -> Session mode
    Send :: forall (mode :: Type). mode -> foreach (t :: ValTy) -> Cont mode t -> Session mode
    Recv :: forall (mode :: Type). mode -> foreach (t :: ValTy) -> Cont mode t -> Session mode
    SendVal :: mode -> ValTy -> Session mode -> Session mode
    RecvVal :: mode -> ValTy -> Session mode -> Session mode
    Select :: mode -> Session mode -> Session mode -> Session mode
    Offer :: mode -> Session mode -> Session mode -> Session mode
    ShiftUp :: mode -> mode -> Session mode -> Session mode
    ShiftDown :: mode -> mode -> Session mode -> Session mode

-- | Compute the dual session type under an involutive mode map @dual@.
dualSession :: (mode %Unmatchable -> mode) -> Session mode -> Session mode
dualSession d (End m) = End (d m)
dualSession d (Send m t c) = Recv (d m) t (flipCont c)
dualSession d (Recv m t c) = Send (d m) t (flipCont c)
dualSession d (SendVal m t s) = RecvVal (d m) t (dualSession d s)
dualSession d (RecvVal m t s) = SendVal (d m) t (dualSession d s)
dualSession d (Select m s1 s2) = Offer (d m) (dualSession d s1) (dualSession d s2)
dualSession d (Offer m s1 s2) = Select (d m) (dualSession d s1) (dualSession d s2)
dualSession d (ShiftUp m k s) = ShiftDown (d m) (d k) (dualSession d s)
dualSession d (ShiftDown m k s) = ShiftUp (d m) (d k) (dualSession d s)

{- | Exact propositional involution of session duality: for every 'DualModeTheory'
and every dependent session @s@, @dualSession dual (dualSession dual s) :~: s@.
-}
dualSessionInv ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {dual :: mode %Unmatchable -> mode} {hasRule :: StructRule -> mode -> Type}.
    DualModeTheory mode ge dual hasRule ->
    foreach (s :: Session mode) ->
    dualSession dual (dualSession dual s) :~: s
dualSessionInv dmt (End m) = case dmtDualInv dmt m of Refl -> Refl
dualSessionInv dmt (Send m _ c) = case (dmtDualInv dmt m, flipContInv c) of (Refl, Refl) -> Refl
dualSessionInv dmt (Recv m _ c) = case (dmtDualInv dmt m, flipContInv c) of (Refl, Refl) -> Refl
dualSessionInv dmt (SendVal m _ s) = case (dmtDualInv dmt m, dualSessionInv dmt s) of (Refl, Refl) -> Refl
dualSessionInv dmt (RecvVal m _ s) = case (dmtDualInv dmt m, dualSessionInv dmt s) of (Refl, Refl) -> Refl
dualSessionInv dmt (Select m s1 s2) =
    case (dmtDualInv dmt m, dualSessionInv dmt s1, dualSessionInv dmt s2) of
        (Refl, Refl, Refl) -> Refl
dualSessionInv dmt (Offer m s1 s2) =
    case (dmtDualInv dmt m, dualSessionInv dmt s1, dualSessionInv dmt s2) of
        (Refl, Refl, Refl) -> Refl
dualSessionInv dmt (ShiftUp m k s) =
    case (dmtDualInv dmt m, dmtDualInv dmt k, dualSessionInv dmt s) of
        (Refl, Refl, Refl) -> Refl
dualSessionInv dmt (ShiftDown m k s) =
    case (dmtDualInv dmt m, dmtDualInv dmt k, dualSessionInv dmt s) of
        (Refl, Refl, Refl) -> Refl

-- | Evaluate a polarized continuation at a transmitted payload value.
evalCont :: (mode %Unmatchable -> mode) -> Cont mode t -> Val t -> Session mode
evalCont _ (KPos k) x = k x
evalCont d (KNeg k) x = dualSession d (k x)

-- | Inverting a continuation commutes with 'evalCont' and 'dualSession'.
evalContDual ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {dual :: mode %Unmatchable -> mode} {hasRule :: StructRule -> mode -> Type} {t :: ValTy}.
    DualModeTheory mode ge dual hasRule ->
    foreach (c :: Cont mode t) ->
    foreach (x :: Val t) ->
    evalCont dual (flipCont c) x :~: dualSession dual (evalCont dual c x)
evalContDual _ (KPos _) _ = Refl
evalContDual dmt (KNeg k) x = sym (dualSessionInv dmt (k x))

-- | Extract the ambient mode of a session type's outermost action.
sessionMode :: Session mode -> mode
sessionMode (End m) = m
sessionMode (Send m _ _) = m
sessionMode (Recv m _ _) = m
sessionMode (SendVal m _ _) = m
sessionMode (RecvVal m _ _) = m
sessionMode (Select m _ _) = m
sessionMode (Offer m _ _) = m
sessionMode (ShiftUp m _ _) = m
sessionMode (ShiftDown m _ _) = m

-- | Duality maps the ambient mode of @s@ to @dual (sessionMode s)@.
dualSessionMode ::
    forall (mode :: Type) (dual :: mode %Unmatchable -> mode).
    foreach (s :: Session mode) ->
    sessionMode (dualSession dual s) :~: dual (sessionMode s)
dualSessionMode (End _) = Refl
dualSessionMode (Send _ _ _) = Refl
dualSessionMode (Recv _ _ _) = Refl
dualSessionMode (SendVal _ _ _) = Refl
dualSessionMode (RecvVal _ _ _) = Refl
dualSessionMode (Select _ _ _) = Refl
dualSessionMode (Offer _ _ _) = Refl
dualSessionMode (ShiftUp _ _ _) = Refl
dualSessionMode (ShiftDown _ _ _) = Refl

{- | Dual compatibility: for any 'DualModeTheory' and any session @s@, the
ambient modes of @s@ and @dualSession dual s@ are pairwise compatible
(@sessionMode s # sessionMode (dualSession dual s)@).
-}
dualSessionCompat ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {dual :: mode %Unmatchable -> mode} {hasRule :: StructRule -> mode -> Type}.
    DualModeTheory mode ge dual hasRule ->
    foreach (s :: Session mode) ->
    Compat ge dual (sessionMode s) (sessionMode (dualSession dual s))
dualSessionCompat dmt s =
    case dualSessionMode @mode @dual s of
        Refl -> MkCompat (mtRefl (dmtBase dmt))

{- | Two-endpoint sequent well-formedness: a session @s@ and its dual
@dualSession dual s@ form a well-formed two-occurrence sequent 'WfSeq'
in any 'DualModeTheory'.
-}
dualSessionWfSeq ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {dual :: mode %Unmatchable -> mode} {hasRule :: StructRule -> mode -> Type}.
    DualModeTheory mode ge dual hasRule ->
    foreach (s :: Session mode) ->
    WfSeq
        (Compat ge dual)
        [ MkModeAnn (sessionMode s) s
        , MkModeAnn (sessionMode (dualSession dual s)) (dualSession dual s)
        ]
dualSessionWfSeq dmt s =
    WfSeqCons
        (CtxCompatCons (dualSessionCompat dmt s) CtxCompatNil)
        (WfSeqCons CtxCompatNil WfSeqNil)

{- | Outermost shift well-formedness predicate for an arbitrary mode preorder @ge@.
Verifies @ge m k@ on 'ShiftUp' and @ge k m@ on 'ShiftDown'.
-}
type WfSessionHead :: forall {mode :: Type}. (mode -> mode -> Type) -> Session mode -> Type
data WfSessionHead ge s where
    WfHeadEnd :: WfSessionHead ge (End m)
    WfHeadSend :: WfSessionHead ge (Send m t c)
    WfHeadRecv :: WfSessionHead ge (Recv m t c)
    WfHeadSendVal :: WfSessionHead ge (SendVal m t s)
    WfHeadRecvVal :: WfSessionHead ge (RecvVal m t s)
    WfHeadSelect :: WfSessionHead ge (Select m s1 s2)
    WfHeadOffer :: WfSessionHead ge (Offer m s1 s2)
    WfHeadShiftUp :: ge m k -> WfSessionHead ge (ShiftUp m k s)
    WfHeadShiftDown :: ge k m -> WfSessionHead ge (ShiftDown m k s)

-- | Duality preserves outermost shift well-formedness via order anti-automorphism ('dmtDualAnti').
dualPreservesWfHead ::
    DualModeTheory mode ge dual hasRule ->
    WfSessionHead ge s ->
    WfSessionHead ge (dualSession dual s)
dualPreservesWfHead _ WfHeadEnd = WfHeadEnd
dualPreservesWfHead _ WfHeadSend = WfHeadRecv
dualPreservesWfHead _ WfHeadRecv = WfHeadSend
dualPreservesWfHead _ WfHeadSendVal = WfHeadRecvVal
dualPreservesWfHead _ WfHeadRecvVal = WfHeadSendVal
dualPreservesWfHead _ WfHeadSelect = WfHeadOffer
dualPreservesWfHead _ WfHeadOffer = WfHeadSelect
dualPreservesWfHead dmt (WfHeadShiftUp g) = WfHeadShiftDown (dmtDualAnti dmt g)
dualPreservesWfHead dmt (WfHeadShiftDown g) = WfHeadShiftUp (dmtDualAnti dmt g)

{- | Deep recursive shift well-formedness over 'SessMode', checking every
'ShiftUp' and 'ShiftDown' along all branches and value-dependent continuations.
-}
type WfSession :: Session SessMode -> Type
data WfSession s where
    WfEnd :: WfSession (End m)
    WfSendPos ::
        (foreach (x :: Val t) -> WfSession (k x)) ->
        WfSession (Send m t (KPos k))
    WfSendNeg ::
        (foreach (x :: Val t) -> WfSession (k x)) ->
        WfSession (Send m t (KNeg k))
    WfRecvPos ::
        (foreach (x :: Val t) -> WfSession (k x)) ->
        WfSession (Recv m t (KPos k))
    WfRecvNeg ::
        (foreach (x :: Val t) -> WfSession (k x)) ->
        WfSession (Recv m t (KNeg k))
    WfSendVal :: WfSession s -> WfSession (SendVal m t s)
    WfRecvVal :: WfSession s -> WfSession (RecvVal m t s)
    WfSelect :: WfSession s1 -> WfSession s2 -> WfSession (Select m s1 s2)
    WfOffer :: WfSession s1 -> WfSession s2 -> WfSession (Offer m s1 s2)
    WfShiftUp :: SessGe m k -> WfSession s -> WfSession (ShiftUp m k s)
    WfShiftDown :: SessGe k m -> WfSession s -> WfSession (ShiftDown m k s)

-- | Duality preserves deep shift well-formedness across all branches and dependent continuations.
dualPreservesWf :: WfSession s -> WfSession (dualSession sessDual s)
dualPreservesWf WfEnd = WfEnd
dualPreservesWf (WfSendPos wk) = WfRecvNeg wk
dualPreservesWf (WfSendNeg wk) = WfRecvPos wk
dualPreservesWf (WfRecvPos wk) = WfSendNeg wk
dualPreservesWf (WfRecvNeg wk) = WfSendPos wk
dualPreservesWf (WfSendVal ws) = WfRecvVal (dualPreservesWf ws)
dualPreservesWf (WfRecvVal ws) = WfSendVal (dualPreservesWf ws)
dualPreservesWf (WfSelect w1 w2) = WfOffer (dualPreservesWf w1) (dualPreservesWf w2)
dualPreservesWf (WfOffer w1 w2) = WfSelect (dualPreservesWf w1) (dualPreservesWf w2)
dualPreservesWf (WfShiftUp g ws) = WfShiftDown (dmtDualAnti sessDualModeTheory g) (dualPreservesWf ws)
dualPreservesWf (WfShiftDown g ws) = WfShiftUp (dmtDualAnti sessDualModeTheory g) (dualPreservesWf ws)

{- | Symmetric witness that two sessions @s1@ and @s2@ are dual under @dual@.
Using 'DPForward' and 'DPBackward' lets operational steps stay definitionally
well-typed without runtime equality casts on dependent continuations.
-}
type DualPair :: forall (mode :: Type) -> (mode %Unmatchable -> mode) -> Session mode -> Session mode -> Type
data DualPair mode dual s1 s2 where
    DPForward :: DualPair mode dual s (dualSession dual s)
    DPBackward :: DualPair mode dual (dualSession dual s) s

-- | Symmetry of 'DualPair'.
dualPairSym :: DualPair mode dual s1 s2 -> DualPair mode dual s2 s1
dualPairSym DPForward = DPBackward
dualPairSym DPBackward = DPForward

-- | Any 'DualPair' induces pairwise mode compatibility in the underlying 'DualModeTheory'.
dualPairCompat ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {dual :: mode %Unmatchable -> mode} {hasRule :: StructRule -> mode -> Type}.
    DualModeTheory mode ge dual hasRule ->
    foreach (s1 :: Session mode) (s2 :: Session mode) ->
    DualPair mode dual s1 s2 ->
    Compat ge dual (sessionMode s1) (sessionMode s2)
dualPairCompat dmt s1 _ DPForward = dualSessionCompat dmt s1
dualPairCompat dmt s1 s2 DPBackward =
    case dualSessionMode @mode @dual s2 of
        Refl -> case dmtDualInv dmt (sessionMode s2) of
            Refl -> case s1 of
                _ -> MkCompat (mtRefl (dmtBase dmt))

-- ---------------------------------------------------------------------------
-- 4. Negative proofs rejecting mismatched endpoints and illegal shifts
-- ---------------------------------------------------------------------------

-- | Two dependent 'Send' endpoints cannot form a dual pair.
noSendSend :: DualPair mode dual (Send m1 t1 c1) (Send m2 t2 c2) -> Void
noSendSend dp = case dp of {}

-- | Two dependent 'Recv' endpoints cannot form a dual pair.
noRecvRecv :: DualPair mode dual (Recv m1 t1 c1) (Recv m2 t2 c2) -> Void
noRecvRecv dp = case dp of {}

-- | Two non-dependent 'SendVal' endpoints cannot form a dual pair.
noSendValSendVal :: DualPair mode dual (SendVal m1 t1 s1) (SendVal m2 t2 s2) -> Void
noSendValSendVal dp = case dp of {}

-- | Two non-dependent 'RecvVal' endpoints cannot form a dual pair.
noRecvValRecvVal :: DualPair mode dual (RecvVal m1 t1 s1) (RecvVal m2 t2 s2) -> Void
noRecvValRecvVal dp = case dp of {}

-- | A 'Send' endpoint cannot pair with a terminated 'End' endpoint.
noSendEnd :: DualPair mode dual (Send m1 t1 c1) (End m2) -> Void
noSendEnd dp = case dp of {}

-- | A 'Recv' endpoint cannot pair with a terminated 'End' endpoint.
noRecvEnd :: DualPair mode dual (Recv m1 t1 c1) (End m2) -> Void
noRecvEnd dp = case dp of {}

-- | Two 'Select' endpoints cannot form a dual pair.
noSelectSelect :: DualPair mode dual (Select m1 s1 s2) (Select m2 t1 t2) -> Void
noSelectSelect dp = case dp of {}

-- | Two 'Offer' endpoints cannot form a dual pair.
noOfferOffer :: DualPair mode dual (Offer m1 s1 s2) (Offer m2 t1 t2) -> Void
noOfferOffer dp = case dp of {}

-- | Two 'ShiftUp' endpoints cannot form a dual pair.
noShiftUpShiftUp :: DualPair mode dual (ShiftUp m1 k1 s1) (ShiftUp m2 k2 s2) -> Void
noShiftUpShiftUp dp = case dp of {}

-- | Two 'ShiftDown' endpoints cannot form a dual pair.
noShiftDownShiftDown :: DualPair mode dual (ShiftDown m1 k1 s1) (ShiftDown m2 k2 s2) -> Void
noShiftDownShiftDown dp = case dp of {}

-- | Sending 'VTNat' cannot pair with receiving 'VTBool'.
noMismatchedPayload :: DualPair mode dual (Send m1 VTNat c1) (Recv m2 VTBool c2) -> Void
noMismatchedPayload dp = case dp of {}

-- | Sending a length-@Zero@ vector cannot pair with receiving a length-@Succ n@ vector.
noMismatchedVecLen :: DualPair mode dual (SendVal m1 (VTVecBool Zero) s1) (RecvVal m2 (VTVecBool (Succ n)) s2) -> Void
noMismatchedVecLen dp = case dp of {}

-- | Two shared-mode 'SMShared' endpoints cannot pair because @sessDual SMShared = SMSharedHyp@.
noMismatchedModeShared :: DualPair SessMode sessDual (End SMShared) (End SMShared) -> Void
noMismatchedModeShared dp = case dp of {}

-- | A linear endpoint cannot shift up into shared mode (@not (SMLin >= SMShared)@).
noLinearUpToShared :: WfSessionHead SessGe (ShiftUp SMLin SMShared s) -> Void
noLinearUpToShared (WfHeadShiftUp g) = sessNotLinGeShared g

-- ---------------------------------------------------------------------------
-- 5. Communication traces and trace duality
-- ---------------------------------------------------------------------------

-- | Single observable endpoint action recorded during session execution.
data TraceAction mode
    = ActEnd mode
    | ActSend mode ValTy
    | ActRecv mode ValTy
    | ActSelectL mode
    | ActSelectR mode
    | ActOfferL mode
    | ActOfferR mode
    | ActShiftUp mode mode
    | ActShiftDown mode mode
    deriving (Eq, Show)

-- | Compute the dual observable action under @dual@.
dualAction :: (mode %Unmatchable -> mode) -> TraceAction mode -> TraceAction mode
dualAction d (ActEnd m) = ActEnd (d m)
dualAction d (ActSend m t) = ActRecv (d m) t
dualAction d (ActRecv m t) = ActSend (d m) t
dualAction d (ActSelectL m) = ActOfferL (d m)
dualAction d (ActSelectR m) = ActOfferR (d m)
dualAction d (ActOfferL m) = ActSelectL (d m)
dualAction d (ActOfferR m) = ActSelectR (d m)
dualAction d (ActShiftUp m k) = ActShiftDown (d m) (d k)
dualAction d (ActShiftDown m k) = ActShiftUp (d m) (d k)

-- | Proof that 'dualAction' is involutive in any 'DualModeTheory'.
dualActionInv ::
    DualModeTheory mode ge dual hasRule ->
    foreach (act :: TraceAction mode) ->
    dualAction dual (dualAction dual act) :~: act
dualActionInv dmt (ActEnd m) = case dmtDualInv dmt m of Refl -> Refl
dualActionInv dmt (ActSend m _) = case dmtDualInv dmt m of Refl -> Refl
dualActionInv dmt (ActRecv m _) = case dmtDualInv dmt m of Refl -> Refl
dualActionInv dmt (ActSelectL m) = case dmtDualInv dmt m of Refl -> Refl
dualActionInv dmt (ActSelectR m) = case dmtDualInv dmt m of Refl -> Refl
dualActionInv dmt (ActOfferL m) = case dmtDualInv dmt m of Refl -> Refl
dualActionInv dmt (ActOfferR m) = case dmtDualInv dmt m of Refl -> Refl
dualActionInv dmt (ActShiftUp m k) = case (dmtDualInv dmt m, dmtDualInv dmt k) of (Refl, Refl) -> Refl
dualActionInv dmt (ActShiftDown m k) = case (dmtDualInv dmt m, dmtDualInv dmt k) of (Refl, Refl) -> Refl

-- | Dualize a complete endpoint trace action by action.
dualTrace :: (mode %Unmatchable -> mode) -> [TraceAction mode] -> [TraceAction mode]
dualTrace _ [] = []
dualTrace d (a : as) = dualAction d a : dualTrace d as

-- | Proof that 'dualTrace' is involutive on every trace.
dualTraceInv ::
    DualModeTheory mode ge dual hasRule ->
    foreach (tr :: [TraceAction mode]) ->
    dualTrace dual (dualTrace dual tr) :~: tr
dualTraceInv _ [] = Refl
dualTraceInv dmt (a : as) =
    case (dualActionInv dmt a, dualTraceInv dmt as) of
        (Refl, Refl) -> Refl

-- ---------------------------------------------------------------------------
-- 6. Endpoint processes, small-step semantics, fidelity, and progress
-- ---------------------------------------------------------------------------

{- | Well-typed endpoint process indexed by its remaining session type
@s :: Session SessMode@ and final local result type @r@.
-}
type Proc :: Session SessMode -> Type -> Type
data Proc s r where
    PEnd ::
        forall (r :: Type) (m :: SessMode).
        SingMode m ->
        r ->
        Proc (End m) r
    PSendPos ::
        forall (r :: Type) (m :: SessMode) (t :: ValTy) (k :: Val t %Unmatchable -> Session SessMode).
        SingMode m ->
        foreach (x :: Val t) ->
        Proc (k x) r ->
        Proc (Send m t (KPos k)) r
    PSendNeg ::
        forall (r :: Type) (m :: SessMode) (t :: ValTy) (k :: Val t %Unmatchable -> Session SessMode).
        SingMode m ->
        foreach (x :: Val t) ->
        Proc (dualSession sessDual (k x)) r ->
        Proc (Send m t (KNeg k)) r
    PRecvPos ::
        forall (r :: Type) (m :: SessMode) (t :: ValTy) (k :: Val t %Unmatchable -> Session SessMode).
        SingMode m ->
        (foreach (x :: Val t) -> Proc (k x) r) ->
        Proc (Recv m t (KPos k)) r
    PRecvNeg ::
        forall (r :: Type) (m :: SessMode) (t :: ValTy) (k :: Val t %Unmatchable -> Session SessMode).
        SingMode m ->
        (foreach (x :: Val t) -> Proc (dualSession sessDual (k x)) r) ->
        Proc (Recv m t (KNeg k)) r
    PSendVal ::
        forall (r :: Type) (m :: SessMode) (t :: ValTy) (s :: Session SessMode).
        SingMode m ->
        Val t ->
        Proc s r ->
        Proc (SendVal m t s) r
    PRecvVal ::
        forall (r :: Type) (m :: SessMode) (t :: ValTy) (s :: Session SessMode).
        SingMode m ->
        (Val t -> Proc s r) ->
        Proc (RecvVal m t s) r
    PSelectL ::
        forall (r :: Type) (m :: SessMode) (s1 :: Session SessMode) (s2 :: Session SessMode).
        SingMode m ->
        Proc s1 r ->
        Proc (Select m s1 s2) r
    PSelectR ::
        forall (r :: Type) (m :: SessMode) (s1 :: Session SessMode) (s2 :: Session SessMode).
        SingMode m ->
        Proc s2 r ->
        Proc (Select m s1 s2) r
    POffer ::
        forall (r :: Type) (m :: SessMode) (s1 :: Session SessMode) (s2 :: Session SessMode).
        SingMode m ->
        Proc s1 r ->
        Proc s2 r ->
        Proc (Offer m s1 s2) r
    PShiftUp ::
        forall (r :: Type) (m :: SessMode) (k :: SessMode) (s :: Session SessMode).
        SingMode m ->
        SingMode k ->
        SessGe m k ->
        Proc s r ->
        Proc (ShiftUp m k s) r
    PShiftDown ::
        forall (r :: Type) (m :: SessMode) (k :: SessMode) (s :: Session SessMode).
        SingMode m ->
        SingMode k ->
        SessGe k m ->
        Proc s r ->
        Proc (ShiftDown m k s) r

-- | Paired configuration of two dual communicating endpoints.
type Config :: Session SessMode -> Session SessMode -> Type -> Type -> Type
data Config s1 s2 r1 r2 where
    MkConfig ::
        DualPair SessMode sessDual s1 s2 ->
        Proc s1 r1 ->
        Proc s2 r2 ->
        Config s1 s2 r1 r2

-- | Outcome of executing one small step on a 'Config'.
type StepResult :: Type -> Type -> Type
data StepResult r1 r2 where
    StepDone ::
        TraceAction SessMode ->
        TraceAction SessMode ->
        r1 ->
        r2 ->
        StepResult r1 r2
    StepMoved ::
        forall (r1 :: Type) (r2 :: Type) (s1' :: Session SessMode) (s2' :: Session SessMode).
        TraceAction SessMode ->
        TraceAction SessMode ->
        Config s1' s2' r1 r2 ->
        StepResult r1 r2

{- | Inductive small-step transition witness relating two dual configurations
and certifying that the two endpoints perform dual actions @act2 :~: dualAction sessDual act1@.
-}
type StepRel ::
    Session SessMode ->
    Session SessMode ->
    Session SessMode ->
    Session SessMode ->
    Type ->
    Type ->
    Type
data StepRel s1 s2 s1' s2' r1 r2 where
    MkStepRel ::
        foreach (act1 :: TraceAction SessMode) (act2 :: TraceAction SessMode) ->
        act2 :~: dualAction sessDual act1 ->
        DualPair SessMode sessDual s1' s2' ->
        Config s1' s2' r1 r2 ->
        StepRel s1 s2 s1' s2' r1 r2

{- | Communication progress witness: every dual configuration either terminates
at matching 'End' modes or takes a matched synchronized step preserving duality.
-}
type Progress :: Session SessMode -> Session SessMode -> Type -> Type -> Type
data Progress s1 s2 r1 r2 where
    ProgDone ::
        forall (r1 :: Type) (r2 :: Type) (m1 :: SessMode) (m2 :: SessMode).
        m2 :~: sessDual m1 ->
        r1 ->
        r2 ->
        Progress (End m1) (End m2) r1 r2
    ProgStep ::
        forall (s1 :: Session SessMode) (s2 :: Session SessMode) (s1' :: Session SessMode) (s2' :: Session SessMode) (r1 :: Type) (r2 :: Type).
        StepRel s1 s2 s1' s2' r1 r2 ->
        Progress s1 s2 r1 r2

-- | Complete execution result pairing final endpoint values with dual matching traces.
type RunTrace :: Type -> Type -> Type
data RunTrace r1 r2 where
    MkRunTrace ::
        r1 ->
        r2 ->
        foreach (tr1 :: [TraceAction SessMode]) (tr2 :: [TraceAction SessMode]) ->
        tr2 :~: dualTrace sessDual tr1 ->
        RunTrace r1 r2

-- | Proof that matching 'SingMode' witnesses on a 'DualPair' satisfy @m2 :~: sessDual m1@.
singDualBack :: SingMode m2 -> m2 :~: sessDual (sessDual m2)
singDualBack SMSharedS = Refl
singDualBack SMAffS = Refl
singDualBack SMLinS = Refl
singDualBack SMAffHypS = Refl
singDualBack SMSharedHypS = Refl

-- | Execute one small step of a dual endpoint configuration.
stepConfig :: Config s1 s2 r1 r2 -> StepResult r1 r2
stepConfig (MkConfig DPForward (PEnd m1 r1) (PEnd m2 r2)) =
    StepDone (ActEnd (demoteMode m1)) (ActEnd (demoteMode m2)) r1 r2
stepConfig (MkConfig DPBackward (PEnd m1 r1) (PEnd m2 r2)) =
    StepDone (ActEnd (demoteMode m1)) (ActEnd (demoteMode m2)) r1 r2
stepConfig (MkConfig DPForward (PSendPos m1 x p1) (PRecvNeg m2 k2)) =
    StepMoved (ActSend (demoteMode m1) (valTyOf x)) (ActRecv (demoteMode m2) (valTyOf x)) (MkConfig DPForward p1 (k2 x))
stepConfig (MkConfig DPForward (PSendNeg m1 x p1) (PRecvPos m2 k2)) =
    StepMoved (ActSend (demoteMode m1) (valTyOf x)) (ActRecv (demoteMode m2) (valTyOf x)) (MkConfig DPBackward p1 (k2 x))
stepConfig (MkConfig DPBackward (PSendPos m1 x p1) (PRecvNeg m2 k2)) =
    StepMoved (ActSend (demoteMode m1) (valTyOf x)) (ActRecv (demoteMode m2) (valTyOf x)) (MkConfig DPForward p1 (k2 x))
stepConfig (MkConfig DPBackward (PSendNeg m1 x p1) (PRecvPos m2 k2)) =
    StepMoved (ActSend (demoteMode m1) (valTyOf x)) (ActRecv (demoteMode m2) (valTyOf x)) (MkConfig DPBackward p1 (k2 x))
stepConfig (MkConfig DPForward (PRecvPos m1 k1) (PSendNeg m2 x p2)) =
    StepMoved (ActRecv (demoteMode m1) (valTyOf x)) (ActSend (demoteMode m2) (valTyOf x)) (MkConfig DPForward (k1 x) p2)
stepConfig (MkConfig DPForward (PRecvNeg m1 k1) (PSendPos m2 x p2)) =
    StepMoved (ActRecv (demoteMode m1) (valTyOf x)) (ActSend (demoteMode m2) (valTyOf x)) (MkConfig DPBackward (k1 x) p2)
stepConfig (MkConfig DPBackward (PRecvPos m1 k1) (PSendNeg m2 x p2)) =
    StepMoved (ActRecv (demoteMode m1) (valTyOf x)) (ActSend (demoteMode m2) (valTyOf x)) (MkConfig DPForward (k1 x) p2)
stepConfig (MkConfig DPBackward (PRecvNeg m1 k1) (PSendPos m2 x p2)) =
    StepMoved (ActRecv (demoteMode m1) (valTyOf x)) (ActSend (demoteMode m2) (valTyOf x)) (MkConfig DPBackward (k1 x) p2)
stepConfig (MkConfig DPForward (PSendVal m1 x p1) (PRecvVal m2 k2)) =
    StepMoved (ActSend (demoteMode m1) (valTyOf x)) (ActRecv (demoteMode m2) (valTyOf x)) (MkConfig DPForward p1 (k2 x))
stepConfig (MkConfig DPBackward (PSendVal m1 x p1) (PRecvVal m2 k2)) =
    StepMoved (ActSend (demoteMode m1) (valTyOf x)) (ActRecv (demoteMode m2) (valTyOf x)) (MkConfig DPBackward p1 (k2 x))
stepConfig (MkConfig DPForward (PRecvVal m1 k1) (PSendVal m2 x p2)) =
    StepMoved (ActRecv (demoteMode m1) (valTyOf x)) (ActSend (demoteMode m2) (valTyOf x)) (MkConfig DPForward (k1 x) p2)
stepConfig (MkConfig DPBackward (PRecvVal m1 k1) (PSendVal m2 x p2)) =
    StepMoved (ActRecv (demoteMode m1) (valTyOf x)) (ActSend (demoteMode m2) (valTyOf x)) (MkConfig DPBackward (k1 x) p2)
stepConfig (MkConfig DPForward (PSelectL m1 p1) (POffer m2 q1 _)) =
    StepMoved (ActSelectL (demoteMode m1)) (ActOfferL (demoteMode m2)) (MkConfig DPForward p1 q1)
stepConfig (MkConfig DPForward (PSelectR m1 p2) (POffer m2 _ q2)) =
    StepMoved (ActSelectR (demoteMode m1)) (ActOfferR (demoteMode m2)) (MkConfig DPForward p2 q2)
stepConfig (MkConfig DPBackward (PSelectL m1 p1) (POffer m2 q1 _)) =
    StepMoved (ActSelectL (demoteMode m1)) (ActOfferL (demoteMode m2)) (MkConfig DPBackward p1 q1)
stepConfig (MkConfig DPBackward (PSelectR m1 p2) (POffer m2 _ q2)) =
    StepMoved (ActSelectR (demoteMode m1)) (ActOfferR (demoteMode m2)) (MkConfig DPBackward p2 q2)
stepConfig (MkConfig DPForward (POffer m1 p1 _) (PSelectL m2 q1)) =
    StepMoved (ActOfferL (demoteMode m1)) (ActSelectL (demoteMode m2)) (MkConfig DPForward p1 q1)
stepConfig (MkConfig DPForward (POffer m1 _ p2) (PSelectR m2 q2)) =
    StepMoved (ActOfferR (demoteMode m1)) (ActSelectR (demoteMode m2)) (MkConfig DPForward p2 q2)
stepConfig (MkConfig DPBackward (POffer m1 p1 _) (PSelectL m2 q1)) =
    StepMoved (ActOfferL (demoteMode m1)) (ActSelectL (demoteMode m2)) (MkConfig DPBackward p1 q1)
stepConfig (MkConfig DPBackward (POffer m1 _ p2) (PSelectR m2 q2)) =
    StepMoved (ActOfferR (demoteMode m1)) (ActSelectR (demoteMode m2)) (MkConfig DPBackward p2 q2)
stepConfig (MkConfig DPForward (PShiftUp m1 k1 _ p1) (PShiftDown m2 k2 _ p2)) =
    StepMoved (ActShiftUp (demoteMode m1) (demoteMode k1)) (ActShiftDown (demoteMode m2) (demoteMode k2)) (MkConfig DPForward p1 p2)
stepConfig (MkConfig DPBackward (PShiftUp m1 k1 _ p1) (PShiftDown m2 k2 _ p2)) =
    StepMoved (ActShiftUp (demoteMode m1) (demoteMode k1)) (ActShiftDown (demoteMode m2) (demoteMode k2)) (MkConfig DPBackward p1 p2)
stepConfig (MkConfig DPForward (PShiftDown m1 k1 _ p1) (PShiftUp m2 k2 _ p2)) =
    StepMoved (ActShiftDown (demoteMode m1) (demoteMode k1)) (ActShiftUp (demoteMode m2) (demoteMode k2)) (MkConfig DPForward p1 p2)
stepConfig (MkConfig DPBackward (PShiftDown m1 k1 _ p1) (PShiftUp m2 k2 _ p2)) =
    StepMoved (ActShiftDown (demoteMode m1) (demoteMode k1)) (ActShiftUp (demoteMode m2) (demoteMode k2)) (MkConfig DPBackward p1 p2)

{- | Linear single-use channel step enforcing at the type level (@%1 ->@) that
the configuration is consumed once and replaced by its continuation with zero
duplicated or dropped channels.
-}
stepConfigLinear :: Config s1 s2 r1 r2 %1 -> StepResult r1 r2
stepConfigLinear (MkConfig dp p1 p2) = stepConfig (MkConfig dp p1 p2)

-- | Session fidelity (duality preservation): every 'StepRel' yields a valid 'DualPair' on the continuation.
stepPreservesDual :: StepRel s1 s2 s1' s2' r1 r2 -> DualPair SessMode sessDual s1' s2'
stepPreservesDual (MkStepRel _ _ _ dp _) = dp

-- | Helper packing a 'ProgStep' from one action and its exact dual.
mkProgStep ::
    foreach (a1 :: TraceAction SessMode) ->
    DualPair SessMode sessDual s1' s2' ->
    Config s1' s2' r1 r2 ->
    Progress s1 s2 r1 r2
mkProgStep a1 dp cfg = ProgStep (MkStepRel a1 (dualAction sessDual a1) Refl dp cfg)

{- | Communication progress and deadlock-freedom for dual endpoint processes:
every well-typed dual 'Config' either has terminated at matching 'End' modes
or can take a matched step with dual observable actions.
-}
dualProgress :: Config s1 s2 r1 r2 -> Progress s1 s2 r1 r2
dualProgress (MkConfig DPForward (PEnd _ r1) (PEnd _ r2)) =
    ProgDone Refl r1 r2
dualProgress (MkConfig DPBackward (PEnd _ r1) (PEnd m2 r2)) =
    ProgDone (singDualBack m2) r1 r2
dualProgress (MkConfig DPForward (PSendPos m1 x p1) (PRecvNeg _ k2)) =
    mkProgStep (ActSend (demoteMode m1) (valTyOf x)) DPForward (MkConfig DPForward p1 (k2 x))
dualProgress (MkConfig DPForward (PSendNeg m1 x p1) (PRecvPos _ k2)) =
    mkProgStep (ActSend (demoteMode m1) (valTyOf x)) DPBackward (MkConfig DPBackward p1 (k2 x))
dualProgress (MkConfig DPBackward (PSendPos m1 x p1) (PRecvNeg _ k2)) =
    mkProgStep (ActSend (demoteMode m1) (valTyOf x)) DPForward (MkConfig DPForward p1 (k2 x))
dualProgress (MkConfig DPBackward (PSendNeg m1 x p1) (PRecvPos _ k2)) =
    mkProgStep (ActSend (demoteMode m1) (valTyOf x)) DPBackward (MkConfig DPBackward p1 (k2 x))
dualProgress (MkConfig DPForward (PRecvPos m1 k1) (PSendNeg _ x p2)) =
    mkProgStep (ActRecv (demoteMode m1) (valTyOf x)) DPForward (MkConfig DPForward (k1 x) p2)
dualProgress (MkConfig DPForward (PRecvNeg m1 k1) (PSendPos _ x p2)) =
    mkProgStep (ActRecv (demoteMode m1) (valTyOf x)) DPBackward (MkConfig DPBackward (k1 x) p2)
dualProgress (MkConfig DPBackward (PRecvPos m1 k1) (PSendNeg _ x p2)) =
    mkProgStep (ActRecv (demoteMode m1) (valTyOf x)) DPForward (MkConfig DPForward (k1 x) p2)
dualProgress (MkConfig DPBackward (PRecvNeg m1 k1) (PSendPos _ x p2)) =
    mkProgStep (ActRecv (demoteMode m1) (valTyOf x)) DPBackward (MkConfig DPBackward (k1 x) p2)
dualProgress (MkConfig DPForward (PSendVal m1 x p1) (PRecvVal _ k2)) =
    mkProgStep (ActSend (demoteMode m1) (valTyOf x)) DPForward (MkConfig DPForward p1 (k2 x))
dualProgress (MkConfig DPBackward (PSendVal m1 x p1) (PRecvVal _ k2)) =
    mkProgStep (ActSend (demoteMode m1) (valTyOf x)) DPBackward (MkConfig DPBackward p1 (k2 x))
dualProgress (MkConfig DPForward (PRecvVal m1 k1) (PSendVal _ x p2)) =
    mkProgStep (ActRecv (demoteMode m1) (valTyOf x)) DPForward (MkConfig DPForward (k1 x) p2)
dualProgress (MkConfig DPBackward (PRecvVal m1 k1) (PSendVal _ x p2)) =
    mkProgStep (ActRecv (demoteMode m1) (valTyOf x)) DPBackward (MkConfig DPBackward (k1 x) p2)
dualProgress (MkConfig DPForward (PSelectL m1 p1) (POffer _ q1 _)) =
    mkProgStep (ActSelectL (demoteMode m1)) DPForward (MkConfig DPForward p1 q1)
dualProgress (MkConfig DPForward (PSelectR m1 p2) (POffer _ _ q2)) =
    mkProgStep (ActSelectR (demoteMode m1)) DPForward (MkConfig DPForward p2 q2)
dualProgress (MkConfig DPBackward (PSelectL m1 p1) (POffer _ q1 _)) =
    mkProgStep (ActSelectL (demoteMode m1)) DPBackward (MkConfig DPBackward p1 q1)
dualProgress (MkConfig DPBackward (PSelectR m1 p2) (POffer _ _ q2)) =
    mkProgStep (ActSelectR (demoteMode m1)) DPBackward (MkConfig DPBackward p2 q2)
dualProgress (MkConfig DPForward (POffer m1 p1 _) (PSelectL _ q1)) =
    mkProgStep (ActOfferL (demoteMode m1)) DPForward (MkConfig DPForward p1 q1)
dualProgress (MkConfig DPForward (POffer m1 _ p2) (PSelectR _ q2)) =
    mkProgStep (ActOfferR (demoteMode m1)) DPForward (MkConfig DPForward p2 q2)
dualProgress (MkConfig DPBackward (POffer m1 p1 _) (PSelectL _ q1)) =
    mkProgStep (ActOfferL (demoteMode m1)) DPBackward (MkConfig DPBackward p1 q1)
dualProgress (MkConfig DPBackward (POffer m1 _ p2) (PSelectR _ q2)) =
    mkProgStep (ActOfferR (demoteMode m1)) DPBackward (MkConfig DPBackward p2 q2)
dualProgress (MkConfig DPForward (PShiftUp m1 k1 _ p1) (PShiftDown _ _ _ p2)) =
    mkProgStep (ActShiftUp (demoteMode m1) (demoteMode k1)) DPForward (MkConfig DPForward p1 p2)
dualProgress (MkConfig DPBackward (PShiftUp m1 k1 _ p1) (PShiftDown _ _ _ p2)) =
    mkProgStep (ActShiftUp (demoteMode m1) (demoteMode k1)) DPBackward (MkConfig DPBackward p1 p2)
dualProgress (MkConfig DPForward (PShiftDown m1 k1 _ p1) (PShiftUp _ _ _ p2)) =
    mkProgStep (ActShiftDown (demoteMode m1) (demoteMode k1)) DPForward (MkConfig DPForward p1 p2)
dualProgress (MkConfig DPBackward (PShiftDown m1 k1 _ p1) (PShiftUp _ _ _ p2)) =
    mkProgStep (ActShiftDown (demoteMode m1) (demoteMode k1)) DPBackward (MkConfig DPBackward p1 p2)

-- | Outcome of stepping a well-formed configuration while preserving 'WfSession' on both endpoints.
type WfStepResult :: Type -> Type -> Type
data WfStepResult r1 r2 where
    WfStepDone :: r1 -> r2 -> WfStepResult r1 r2
    WfStepMoved ::
        forall (r1 :: Type) (r2 :: Type) (s1' :: Session SessMode) (s2' :: Session SessMode).
        WfSession s1' ->
        WfSession s2' ->
        Config s1' s2' r1 r2 ->
        WfStepResult r1 r2

-- | Session fidelity (well-formedness preservation): stepping a well-formed 'Config' preserves 'WfSession' on both continuations.
stepPreservesWf :: Config s1 s2 r1 r2 -> WfSession s1 -> WfSession s2 -> WfStepResult r1 r2
stepPreservesWf (MkConfig DPForward (PEnd _ r1) (PEnd _ r2)) WfEnd WfEnd = WfStepDone r1 r2
stepPreservesWf (MkConfig DPBackward (PEnd _ r1) (PEnd _ r2)) WfEnd WfEnd = WfStepDone r1 r2
stepPreservesWf (MkConfig DPForward (PSendPos _ x p1) (PRecvNeg _ k2)) (WfSendPos w1) (WfRecvNeg w2) =
    WfStepMoved (w1 x) (dualPreservesWf (w2 x)) (MkConfig DPForward p1 (k2 x))
stepPreservesWf (MkConfig DPForward (PSendNeg _ x p1) (PRecvPos _ k2)) (WfSendNeg w1) (WfRecvPos w2) =
    WfStepMoved (dualPreservesWf (w1 x)) (w2 x) (MkConfig DPBackward p1 (k2 x))
stepPreservesWf (MkConfig DPBackward (PSendPos _ x p1) (PRecvNeg _ k2)) (WfSendPos w1) (WfRecvNeg w2) =
    WfStepMoved (w1 x) (dualPreservesWf (w2 x)) (MkConfig DPForward p1 (k2 x))
stepPreservesWf (MkConfig DPBackward (PSendNeg _ x p1) (PRecvPos _ k2)) (WfSendNeg w1) (WfRecvPos w2) =
    WfStepMoved (dualPreservesWf (w1 x)) (w2 x) (MkConfig DPBackward p1 (k2 x))
stepPreservesWf (MkConfig DPForward (PRecvPos _ k1) (PSendNeg _ x p2)) (WfRecvPos w1) (WfSendNeg w2) =
    WfStepMoved (w1 x) (dualPreservesWf (w2 x)) (MkConfig DPForward (k1 x) p2)
stepPreservesWf (MkConfig DPForward (PRecvNeg _ k1) (PSendPos _ x p2)) (WfRecvNeg w1) (WfSendPos w2) =
    WfStepMoved (dualPreservesWf (w1 x)) (w2 x) (MkConfig DPBackward (k1 x) p2)
stepPreservesWf (MkConfig DPBackward (PRecvPos _ k1) (PSendNeg _ x p2)) (WfRecvPos w1) (WfSendNeg w2) =
    WfStepMoved (w1 x) (dualPreservesWf (w2 x)) (MkConfig DPForward (k1 x) p2)
stepPreservesWf (MkConfig DPBackward (PRecvNeg _ k1) (PSendPos _ x p2)) (WfRecvNeg w1) (WfSendPos w2) =
    WfStepMoved (dualPreservesWf (w1 x)) (w2 x) (MkConfig DPBackward (k1 x) p2)
stepPreservesWf (MkConfig DPForward (PSendVal _ x p1) (PRecvVal _ k2)) (WfSendVal w1) (WfRecvVal w2) =
    WfStepMoved w1 w2 (MkConfig DPForward p1 (k2 x))
stepPreservesWf (MkConfig DPBackward (PSendVal _ x p1) (PRecvVal _ k2)) (WfSendVal w1) (WfRecvVal w2) =
    WfStepMoved w1 w2 (MkConfig DPBackward p1 (k2 x))
stepPreservesWf (MkConfig DPForward (PRecvVal _ k1) (PSendVal _ x p2)) (WfRecvVal w1) (WfSendVal w2) =
    WfStepMoved w1 w2 (MkConfig DPForward (k1 x) p2)
stepPreservesWf (MkConfig DPBackward (PRecvVal _ k1) (PSendVal _ x p2)) (WfRecvVal w1) (WfSendVal w2) =
    WfStepMoved w1 w2 (MkConfig DPBackward (k1 x) p2)
stepPreservesWf (MkConfig DPForward (PSelectL _ p1) (POffer _ q1 _)) (WfSelect w1 _) (WfOffer w2 _) =
    WfStepMoved w1 w2 (MkConfig DPForward p1 q1)
stepPreservesWf (MkConfig DPForward (PSelectR _ p2) (POffer _ _ q2)) (WfSelect _ w1) (WfOffer _ w2) =
    WfStepMoved w1 w2 (MkConfig DPForward p2 q2)
stepPreservesWf (MkConfig DPBackward (PSelectL _ p1) (POffer _ q1 _)) (WfSelect w1 _) (WfOffer w2 _) =
    WfStepMoved w1 w2 (MkConfig DPBackward p1 q1)
stepPreservesWf (MkConfig DPBackward (PSelectR _ p2) (POffer _ _ q2)) (WfSelect _ w1) (WfOffer _ w2) =
    WfStepMoved w1 w2 (MkConfig DPBackward p2 q2)
stepPreservesWf (MkConfig DPForward (POffer _ p1 _) (PSelectL _ q1)) (WfOffer w1 _) (WfSelect w2 _) =
    WfStepMoved w1 w2 (MkConfig DPForward p1 q1)
stepPreservesWf (MkConfig DPForward (POffer _ _ p2) (PSelectR _ q2)) (WfOffer _ w1) (WfSelect _ w2) =
    WfStepMoved w1 w2 (MkConfig DPForward p2 q2)
stepPreservesWf (MkConfig DPBackward (POffer _ p1 _) (PSelectL _ q1)) (WfOffer w1 _) (WfSelect w2 _) =
    WfStepMoved w1 w2 (MkConfig DPBackward p1 q1)
stepPreservesWf (MkConfig DPBackward (POffer _ _ p2) (PSelectR _ q2)) (WfOffer _ w1) (WfSelect _ w2) =
    WfStepMoved w1 w2 (MkConfig DPBackward p2 q2)
stepPreservesWf (MkConfig DPForward (PShiftUp _ _ _ p1) (PShiftDown _ _ _ p2)) (WfShiftUp _ w1) (WfShiftDown _ w2) =
    WfStepMoved w1 w2 (MkConfig DPForward p1 p2)
stepPreservesWf (MkConfig DPBackward (PShiftUp _ _ _ p1) (PShiftDown _ _ _ p2)) (WfShiftUp _ w1) (WfShiftDown _ w2) =
    WfStepMoved w1 w2 (MkConfig DPBackward p1 p2)
stepPreservesWf (MkConfig DPForward (PShiftDown _ _ _ p1) (PShiftUp _ _ _ p2)) (WfShiftDown _ w1) (WfShiftUp _ w2) =
    WfStepMoved w1 w2 (MkConfig DPForward p1 p2)
stepPreservesWf (MkConfig DPBackward (PShiftDown _ _ _ p1) (PShiftUp _ _ _ p2)) (WfShiftDown _ w1) (WfShiftUp _ w2) =
    WfStepMoved w1 w2 (MkConfig DPBackward p1 p2)

-- | Dual partner endpoint bundled with its 'DualPair' witness, indexed by the primary session @s1@.
type DualPartner :: Session SessMode -> Type -> Type
data DualPartner s1 r2 where
    MkDualPartner :: DualPair SessMode sessDual s1 s2 -> Proc s2 r2 -> DualPartner s1 r2

-- | Received dependent value together with the stepped partner.
type RecvDepStep :: forall (t :: ValTy) -> Cont SessMode t -> Type -> Type
data RecvDepStep t c r2 where
    MkRecvDepStep ::
        foreach (x :: Val t) ->
        DualPartner (evalCont sessDual c x) r2 ->
        RecvDepStep t c r2

-- | Received non-dependent value together with the stepped partner.
type RecvValStep :: ValTy -> Session SessMode -> Type -> Type
data RecvValStep t s r2 where
    MkRecvValStep :: Val t -> DualPartner s r2 -> RecvValStep t s r2

-- | Left or right selection matched against an 'Offer'.
type OfferStep :: Session SessMode -> Session SessMode -> Type -> Type
data OfferStep s1 s2 r2 where
    OfferStepL :: DualPartner s1 r2 -> OfferStep s1 s2 r2
    OfferStepR :: DualPartner s2 r2 -> OfferStep s1 s2 r2

matchEnd :: DualPartner (End m1) r2 -> r2
matchEnd (MkDualPartner DPForward (PEnd _ r2)) = r2
matchEnd (MkDualPartner DPBackward (PEnd _ r2)) = r2

matchSendPos ::
    forall {m1 :: SessMode} {t :: ValTy} {k :: Val t %Unmatchable -> Session SessMode} {r2 :: Type}.
    foreach (x :: Val t) ->
    DualPartner (Send m1 t (KPos k)) r2 ->
    DualPartner (k x) r2
matchSendPos x (MkDualPartner DPForward (PRecvNeg _ k2)) = MkDualPartner DPForward (k2 x)
matchSendPos x (MkDualPartner DPBackward (PRecvNeg _ k2)) = MkDualPartner DPForward (k2 x)

matchSendNeg ::
    forall {m1 :: SessMode} {t :: ValTy} {k :: Val t %Unmatchable -> Session SessMode} {r2 :: Type}.
    foreach (x :: Val t) ->
    DualPartner (Send m1 t (KNeg k)) r2 ->
    DualPartner (dualSession sessDual (k x)) r2
matchSendNeg x (MkDualPartner DPForward (PRecvPos _ k2)) = MkDualPartner DPBackward (k2 x)
matchSendNeg x (MkDualPartner DPBackward (PRecvPos _ k2)) = MkDualPartner DPBackward (k2 x)

matchRecvPos ::
    forall {m1 :: SessMode} {t :: ValTy} {k :: Val t %Unmatchable -> Session SessMode} {r2 :: Type}.
    DualPartner (Recv m1 t (KPos k)) r2 ->
    RecvDepStep t (KPos k) r2
matchRecvPos (MkDualPartner DPForward (PSendNeg _ x p2)) = MkRecvDepStep x (MkDualPartner DPForward p2)
matchRecvPos (MkDualPartner DPBackward (PSendNeg _ x p2)) = MkRecvDepStep x (MkDualPartner DPForward p2)

matchRecvNeg ::
    forall {m1 :: SessMode} {t :: ValTy} {k :: Val t %Unmatchable -> Session SessMode} {r2 :: Type}.
    DualPartner (Recv m1 t (KNeg k)) r2 ->
    RecvDepStep t (KNeg k) r2
matchRecvNeg (MkDualPartner DPForward (PSendPos _ x p2)) = MkRecvDepStep x (MkDualPartner DPBackward p2)
matchRecvNeg (MkDualPartner DPBackward (PSendPos _ x p2)) = MkRecvDepStep x (MkDualPartner DPBackward p2)

matchSendVal :: Val t -> DualPartner (SendVal m1 t s) r2 -> DualPartner s r2
matchSendVal x (MkDualPartner DPForward (PRecvVal _ k2)) = MkDualPartner DPForward (k2 x)
matchSendVal x (MkDualPartner DPBackward (PRecvVal _ k2)) = MkDualPartner DPBackward (k2 x)

matchRecvVal :: DualPartner (RecvVal m1 t s) r2 -> RecvValStep t s r2
matchRecvVal (MkDualPartner DPForward (PSendVal _ x p2)) = MkRecvValStep x (MkDualPartner DPForward p2)
matchRecvVal (MkDualPartner DPBackward (PSendVal _ x p2)) = MkRecvValStep x (MkDualPartner DPBackward p2)

matchSelectL :: DualPartner (Select m1 s1 s2) r2 -> DualPartner s1 r2
matchSelectL (MkDualPartner DPForward (POffer _ q1 _)) = MkDualPartner DPForward q1
matchSelectL (MkDualPartner DPBackward (POffer _ q1 _)) = MkDualPartner DPBackward q1

matchSelectR :: DualPartner (Select m1 s1 s2) r2 -> DualPartner s2 r2
matchSelectR (MkDualPartner DPForward (POffer _ _ q2)) = MkDualPartner DPForward q2
matchSelectR (MkDualPartner DPBackward (POffer _ _ q2)) = MkDualPartner DPBackward q2

matchOffer :: DualPartner (Offer m1 s1 s2) r2 -> OfferStep s1 s2 r2
matchOffer (MkDualPartner DPForward (PSelectL _ q1)) = OfferStepL (MkDualPartner DPForward q1)
matchOffer (MkDualPartner DPForward (PSelectR _ q2)) = OfferStepR (MkDualPartner DPForward q2)
matchOffer (MkDualPartner DPBackward (PSelectL _ q1)) = OfferStepL (MkDualPartner DPBackward q1)
matchOffer (MkDualPartner DPBackward (PSelectR _ q2)) = OfferStepR (MkDualPartner DPBackward q2)

matchShiftUp :: DualPartner (ShiftUp m1 k1 s) r2 -> DualPartner s r2
matchShiftUp (MkDualPartner DPForward (PShiftDown _ _ _ p2)) = MkDualPartner DPForward p2
matchShiftUp (MkDualPartner DPBackward (PShiftDown _ _ _ p2)) = MkDualPartner DPBackward p2

matchShiftDown :: DualPartner (ShiftDown m1 k1 s) r2 -> DualPartner s r2
matchShiftDown (MkDualPartner DPForward (PShiftUp _ _ _ p2)) = MkDualPartner DPForward p2
matchShiftDown (MkDualPartner DPBackward (PShiftUp _ _ _ p2)) = MkDualPartner DPBackward p2

-- | Prepend one action and its exact dual onto a completed 'RunTrace'.
consDualAction ::
    foreach (a1 :: TraceAction SessMode) ->
    RunTrace r1 r2 ->
    RunTrace r1 r2
consDualAction a1 (MkRunTrace r1 r2 tr1 tr2 Refl) =
    MkRunTrace r1 r2 (a1 : tr1) (dualAction sessDual a1 : tr2) Refl

-- | Build a single-action 'RunTrace' with provably dual endpoints.
singletonDualTrace ::
    r1 ->
    r2 ->
    foreach (a1 :: TraceAction SessMode) ->
    RunTrace r1 r2
singletonDualTrace r1 r2 a1 = MkRunTrace r1 r2 [a1] [dualAction sessDual a1] Refl

-- | Structural trace-recording worker strictly decreasing on its first 'Proc' argument.
runDualWithTrace :: Proc s1 r1 -> DualPartner s1 r2 -> RunTrace r1 r2
runDualWithTrace (PEnd m1 r1) dp2 =
    singletonDualTrace r1 (matchEnd dp2) (ActEnd (demoteMode m1))
runDualWithTrace (PSendPos m1 x p1) dp2 =
    consDualAction (ActSend (demoteMode m1) (valTyOf x)) (runDualWithTrace p1 (matchSendPos x dp2))
runDualWithTrace (PSendNeg m1 x p1) dp2 =
    consDualAction (ActSend (demoteMode m1) (valTyOf x)) (runDualWithTrace p1 (matchSendNeg x dp2))
runDualWithTrace (PRecvPos m1 k1) dp2 =
    case matchRecvPos dp2 of
        MkRecvDepStep x dp2' -> consDualAction (ActRecv (demoteMode m1) (valTyOf x)) (runDualWithTrace (k1 x) dp2')
runDualWithTrace (PRecvNeg m1 k1) dp2 =
    case matchRecvNeg dp2 of
        MkRecvDepStep x dp2' -> consDualAction (ActRecv (demoteMode m1) (valTyOf x)) (runDualWithTrace (k1 x) dp2')
runDualWithTrace (PSendVal m1 x p1) dp2 =
    consDualAction (ActSend (demoteMode m1) (valTyOf x)) (runDualWithTrace p1 (matchSendVal x dp2))
runDualWithTrace (PRecvVal m1 k1) dp2 =
    case matchRecvVal dp2 of
        MkRecvValStep x dp2' -> consDualAction (ActRecv (demoteMode m1) (valTyOf x)) (runDualWithTrace (k1 x) dp2')
runDualWithTrace (PSelectL m1 p1) dp2 =
    consDualAction (ActSelectL (demoteMode m1)) (runDualWithTrace p1 (matchSelectL dp2))
runDualWithTrace (PSelectR m1 p1) dp2 =
    consDualAction (ActSelectR (demoteMode m1)) (runDualWithTrace p1 (matchSelectR dp2))
runDualWithTrace (POffer m1 p1l p1r) dp2 =
    case matchOffer dp2 of
        OfferStepL dp2' -> consDualAction (ActOfferL (demoteMode m1)) (runDualWithTrace p1l dp2')
        OfferStepR dp2' -> consDualAction (ActOfferR (demoteMode m1)) (runDualWithTrace p1r dp2')
runDualWithTrace (PShiftUp m1 k1 _ p1) dp2 =
    consDualAction (ActShiftUp (demoteMode m1) (demoteMode k1)) (runDualWithTrace p1 (matchShiftUp dp2))
runDualWithTrace (PShiftDown m1 k1 _ p1) dp2 =
    consDualAction (ActShiftDown (demoteMode m1) (demoteMode k1)) (runDualWithTrace p1 (matchShiftDown dp2))

{- | Execute a dual configuration to completion, returning both final results
together with a constructive proof that the two recorded communication traces
are exact duals (@tr2 :~: dualTrace sessDual tr1@).
-}
runConfigWithTrace :: Config s1 s2 r1 r2 -> RunTrace r1 r2
runConfigWithTrace (MkConfig dp p1 p2) = runDualWithTrace p1 (MkDualPartner dp p2)

-- | Execute a dual configuration to completion, returning both endpoint results.
runConfig :: Config s1 s2 r1 r2 -> (r1, r2)
runConfig cfg = case runConfigWithTrace cfg of
    MkRunTrace r1 r2 _ _ _ -> (r1, r2)

{- | Cancel a session at any mode admitting weakening ('SMAff' or 'SMShared'),
terminating immediately with a local fallback value. Linear mode 'SMLin' is
excluded statically by 'sessLinearNoWeak'.
-}
cancelWeakEndpoint :: SingMode m -> SessHasRule SRWeak m -> r -> Proc (End m) r
cancelWeakEndpoint m _ r = PEnd m r

{- | Replicate a persistent service endpoint at any mode admitting contraction
('SMShared'). Linear ('sessLinearNoContr') and affine ('sessAffineNoContr')
endpoints are statically excluded.
-}
replicateSharedEndpoint ::
    forall {s :: Session SessMode} {r :: Type}.
    SessHasRule SRContr (sessionMode s) ->
    Proc s r ->
    (Proc s r, Proc s r)
replicateSharedEndpoint _ p = (p, p)

-- ---------------------------------------------------------------------------
-- 7. Worked protocols: vector transfer, adjoint shared service, and affine cancellation
-- ---------------------------------------------------------------------------

-- | Dependent continuation: after sending @n :: Nat@, receive @Vec Bool n@ and end.
vecTransferCont :: Val VTNat -> Session SessMode
vecTransferCont (ValNat n) = RecvVal SMLin (VTVecBool n) (End SMLin)

-- | Linear client sending length @n@ and receiving a statically length-@n@ boolean vector.
vecTransferSender :: foreach (n :: Nat) -> Proc (Send SMLin VTNat (KPos vecTransferCont)) (Vec Bool n)
vecTransferSender n =
    PSendPos SMLinS (ValNat n) (PRecvVal SMLinS (\(ValVecBool v) -> PEnd SMLinS v))

-- | Dual linear server receiving @n@ and replying with @replicateVec n True :: Vec Bool n@.
vecTransferReceiver :: Proc (dualSession sessDual (Send SMLin VTNat (KPos vecTransferCont))) Nat
vecTransferReceiver =
    PRecvNeg SMLinS (\(ValNat n) -> PSendVal SMLinS (ValVecBool (replicateVec n True)) (PEnd SMLinS n))

-- | Run the length-indexed vector transfer protocol for any runtime @n :: Nat@.
runVecTransfer :: foreach (n :: Nat) -> RunTrace (Vec Bool n) Nat
runVecTransfer n =
    runConfigWithTrace (MkConfig DPForward (vecTransferSender n) vecTransferReceiver)

-- | Left branch of the shared service: receive @n :: Nat@, reply with @Nat@, and end.
sharedDoubleCont :: Val VTNat -> Session SessMode
sharedDoubleCont _ = SendVal SMLin VTNat (End SMLin)

-- | Right branch of the shared service: receive @n :: Nat@, reply with @Vec Bool n@, and end.
sharedVecCont :: Val VTNat -> Session SessMode
sharedVecCont (ValNat n) = SendVal SMLin (VTVecBool n) (End SMLin)

{- | Persistent shared-service protocol at mode 'SMShared': accept an acquire
shift ('ShiftUp' @SMShared SMLin@) into a linear session offering either a
doubling request (left) or a length-indexed vector allocation (right).
-}
sharedServiceProto :: SessMode -> Session SessMode
sharedServiceProto m =
    ShiftUp
        m
        SMLin
        ( Offer
            SMLin
            (Recv SMLin VTNat (KPos sharedDoubleCont))
            (Recv SMLin VTNat (KPos sharedVecCont))
        )

-- | Shared persistent server implementing @sharedServiceProto SMShared@.
sharedServiceServer :: Proc (sharedServiceProto SMShared) Nat
sharedServiceServer =
    PShiftUp
        SMSharedS
        SMLinS
        SGSharedLin
        ( POffer
            SMLinS
            (PRecvPos SMLinS (\(ValNat n) -> PSendVal SMLinS (ValNat (plus n n)) (PEnd SMLinS n)))
            (PRecvPos SMLinS (\(ValNat n) -> PSendVal SMLinS (ValVecBool (replicateVec n True)) (PEnd SMLinS n)))
        )

-- | Dual client at 'SMSharedHyp' acquiring the shared server and requesting @2 * n@.
sharedServiceClientDouble :: foreach (n :: Nat) -> Proc (dualSession sessDual (sharedServiceProto SMShared)) Nat
sharedServiceClientDouble n =
    PShiftDown
        SMSharedHypS
        SMLinS
        SGLinHyp
        ( PSelectL
            SMLinS
            (PSendNeg SMLinS (ValNat n) (PRecvVal SMLinS (\(ValNat r) -> PEnd SMLinS r)))
        )

-- | Dual client at 'SMSharedHyp' acquiring the shared server and requesting a @Vec Bool n@.
sharedServiceClientVec :: foreach (n :: Nat) -> Proc (dualSession sessDual (sharedServiceProto SMShared)) (Vec Bool n)
sharedServiceClientVec n =
    PShiftDown
        SMSharedHypS
        SMLinS
        SGLinHyp
        ( PSelectR
            SMLinS
            (PSendNeg SMLinS (ValNat n) (PRecvVal SMLinS (\(ValVecBool v) -> PEnd SMLinS v)))
        )

{- | Replicate one 'SMShared' persistent server via 'replicateSharedEndpoint' and
serve both a doubling client and a length-indexed vector client.
-}
runSharedServicePair ::
    foreach (n1 :: Nat) (n2 :: Nat) ->
    (RunTrace Nat Nat, RunTrace Nat (Vec Bool n2))
runSharedServicePair n1 n2 =
    let (srv1, srv2) = replicateSharedEndpoint SHRContrShared sharedServiceServer
     in ( runConfigWithTrace (MkConfig DPForward srv1 (sharedServiceClientDouble n1))
        , runConfigWithTrace (MkConfig DPForward srv2 (sharedServiceClientVec n2))
        )

-- | Affine session protocol at 'SMAff' admitting cancellation via 'SHRWeakAff'.
affineProto :: Session SessMode
affineProto = SendVal SMAff VTNat (End SMAff)

-- | Cancel an affine endpoint at 'SMAff' cleanly with fallback value @Zero@.
affineCancelExample :: Proc (End SMAff) Nat
affineCancelExample = cancelWeakEndpoint SMAffS sessAffineCanWeaken Zero

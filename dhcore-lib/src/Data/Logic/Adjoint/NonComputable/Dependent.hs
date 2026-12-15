{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# LANGUAGE TypeFamilies #-}
{-# OPTIONS_GHC -Wall -Werror -Werror=incomplete-patterns #-}

{- | The 4-mode @(soundness x executability)@ adjoint mode lattice
('FullMode', 'FullModeGe', 'fullModeTheory') separating logical (@MLogical@),
programmatic (@MProgrammatic@), non-computable (@MNonComputable@), and
proof-irrelevant propositional (@MProp@) terms; its 5-mode involutive dual
ghost-doubling extension ('NCDualMode', 'ncDualModeTheory') embedding the
3-mode classical HOL dual mode theory ('holToNCDualHom') with erasure and
forgetting homomorphisms ('ncDualEraseHom', 'ncDualForgetHom'); exact
partiality and execution wall theorems ('wallPartialNeverTotal',
'wallErasedNeverRunnable'); and a mode-indexed core calculus ('NCTerm') with
constructive @MLogical@ canonicity ('extractLogical', 'logicalConsistent',
'logicalBoolSplits', 'logicalTrueNeFalse') together with both axiom-free
double-negation ('evalNCClassical', 'nonComputableConsistentDirect') and
classical set-model ('ChoiceOracle', 'evalSetModel',
'nonComputableSetConsistent') soundness proofs for classical choice
@Squash a -> a@ in @MNonComputable@.

See Note [The 4-Mode Soundness and Executability Lattice],
Note [5-Mode Dual Ghost-Doubling Bridge to Classical HOL], and
Note [Classical Choice Soundness and Constructive MLogical Canonicity].
-}
module Data.Logic.Adjoint.NonComputable.Dependent (
    -- * 4-mode (soundness x executability) lattice and adjoint mode theory
    FullMode (..),
    SoundFlag (..),
    ExecFlag (..),
    fullModeSound (..),
    fullModeExec (..),
    TotalMode (..),
    ExecMode (..),
    TotalValMode (..),
    totalValToTotal,
    FullModeGe (..),
    fullModeGeTrans,
    FullHasRule (..),
    fullModeTheory,
    fullIntEnvTheory,
    ValEmbedGe (..),
    valEmbedTrans,
    valEmbedToFullGe,
    valEmbedPreservesTotal,
    fullModeGePreservesTotal,
    fullModeGePreservesExec,

    -- * Permitted transitions and exact forbidden walls
    transLogicalToProgrammatic,
    transLogicalToNonComputable,
    transLogicalToProp,
    transNonComputableToProp,
    transPropToNonComputable,
    wallPToL,
    wallPToNC,
    wallPToProp,
    wallPartialNeverTotal,
    wallNCToL,
    wallNCToP,
    wallPropToL,
    wallPropToP,
    wallErasedNeverRunnable,
    wallPropNeverRunnable,
    valWallPToL,
    valWallPToNC,
    valWallNCToL,
    valWallNCToP,

    -- * 5-mode involutive dual mode theory (v >= g >= c >= dg >= dv) and HOL bridge
    NCDualMode (..),
    NCDualGe (..),
    ncDual (..),
    NCDualHasRule (..),
    ncDualModeTheory,
    ncDualValueV,
    ncDualValueG,
    ncDualHypDG,
    ncDualHypDV,
    ncDualCBothWeak,
    ncDualCNotValue,
    ncDualNotGGeV,
    ncDualNotCGeV,
    ncDualNotCGeG,
    ncDualDef97VIndexC,
    ncDualDef97GIndexC,
    ncDualVIncompatC,
    ncDualGIncompatC,
    ncDualVIncompatG,
    holToNCDual (..),
    holToNCDualHom,
    ncDualForget (..),
    ncDualForgetHom,
    ncDualForgetAfterHol,
    ncDualErase (..),
    ncDualEraseHom,
    ncDualEraseIdem,
    ncDualForgetAfterErase,

    -- * Mode-indexed calculus with Squash, LEM, and classical choice
    NCTy (..),
    Elem (..),
    Ren,
    renId,
    renShift,
    renLift,
    NCTerm (..),
    renameNCTerm,
    weakenNCTerm,
    ncChoiceProp,
    ncPropDecidable,
    ncDecBool,
    ncChooseOr,
    ncHilbertEpsilon,
    ncChooseFamily,
    ncLogicalNot,
    ncCallLogicalNotInNC,

    -- * Phase separation and constructive MLogical canonicity
    PureLogTerm (..),
    extractLogical (..),
    extractTrueEq,
    extractFalseEq,
    extractTrueNeFalse,
    PureVal,
    PureEnv (..),
    lookupPureEnv,
    evalPure,
    evalLogical,
    logicalConsistent,
    logicalBoolCanonicity,
    logicalTrueNeFalse,

    -- * Axiom-free double-negation soundness for MNonComputable + choice
    ClVal,
    ClEnv (..),
    lookupClEnv,
    evalNCClassical,
    nonComputableConsistentDirect,
    propConsistentDirect,
    nonComputableTrueNeFalseDirect,
    propTrueNeFalseDirect,

    -- * Classical set-model (ChoiceOracle) soundness for MNonComputable + choice
    ChoiceOracle (..),
    SetVal,
    SetEnv (..),
    lookupSetEnv,
    evalSetModel,
    nonComputableSetConsistent,
    propSetConsistent,
    nonComputableSetTrueNeFalse,
    setModelDecUnitElim,
    setModelDecVoidElim,
    NCSemProp (..),
    ncSemNeg (..),
    ncSemOr (..),
    ncSemLEM,
    ncSemChoiceBool (..),
    ncSemChoiceTrue,
    ncSemChoiceFalse,
    ncSemHilbertEps (..),
    ncSemPredIsTrue (..),
    ncSemPredFalse (..),
    ncSemHilbertEpsHit,
    ncSemHilbertEpsFallback,
) where

import Data.Kind (Type)
import Data.Logic.Adjoint.Dual.Dependent (
    BothWeak (..),
    Compat (..),
    DualCompHasRule (..),
    DualCopy (..),
    DualModeHom (..),
    DualModeTheory (..),
    HypMode (..),
    IntEnvGe (..),
    Rigid (..),
    ValueMode (..),
    dualCopyInv (..),
    intuitionisticEnvelope,
 )
import Data.Logic.Adjoint.HOL.Dependent (
    ClassicalProp (..),
    HOLGe (..),
    HOLHasRule (..),
    HOLMode (..),
    SumP (..),
    classicalBind,
    classicalIntro,
    classicalLEM,
    holDual (..),
    holValueV,
 )
import Data.Logic.Adjoint.Mode.Dependent (
    ModeTheory (..),
    StructRule (..),
 )
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Type.Equality.Dependent (Inspect (..))
import Data.Void (Void)
import Prelude (Bool (..), Eq, Show)

{- Note [The 4-Mode Soundness and Executability Lattice]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Separating logical soundness from runtime executability yields four modes
('FullMode') arranged along two orthogonal axes ('SoundFlag' and 'ExecFlag'):

  * @MLogical@      (TotalSound, Executable): constructive, terminating,
    strictly positive, and runnable at runtime.
  * @MProgrammatic@ (PartialGeneral, Executable): general recursion and
    effects, runnable at runtime, excluded from logical proofs.
  * @MNonComputable@ (TotalSound, ErasedSpec): total and logically sound with
    classical choice @Squash a -> a@ (Hilbert and Bernays 1939; Diaconescu
    1975; Carneiro 2019), erased before code generation.
  * @MProp@         (TotalSound, ErasedSpec): impredicative, proof-irrelevant
    propositions (Awodey and Bauer 2004), erased before code generation.

Permitted transitions ('FullModeGe') form an intuitionistic adjoint mode
theory ('fullModeTheory'; Reed 2009; Pruiksma et al. 2018; Licata, Shulman,
and Riley 2017; Jang et al. 2024):

  * @MLogical -> MProgrammatic@    (total values run in general programs)
  * @MLogical -> MNonComputable@   (constructive values embed into erased math)
  * @MLogical -> MProp@            (constructive proofs squash into @Prop@)
  * @MNonComputable -> MProp@      (non-computable proofs squash into @Prop@)
  * @MProp -> MNonComputable@      (classical @choice :: Squash a -> a@)

Two exact walls hold unconditionally as 'Void' theorems:

  1. Partiality wall ('wallPartialNeverTotal'): @MProgrammatic@ never enters
     @MLogical@, @MNonComputable@, or @MProp@.
  2. Execution wall ('wallErasedNeverRunnable', 'wallPropNeverRunnable'):
     neither @MNonComputable@ nor @MProp@ ever enters @MLogical@ or
     @MProgrammatic@.
-}

{- Note [5-Mode Dual Ghost-Doubling Bridge to Classical HOL]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
In the involutive dual mode framework (Aram Hăvărneanu, Adjoint Logic,
manuscript, December 2026, Definitions 1.1 and 2.4; Section 9.3.6), splitting
the constructive value mode @v@ of classical HOL (@v >= c >= d@ in
"Data.Logic.Adjoint.HOL.Dependent") into an executable logical value mode
@NCV@ and an erased non-computable ghost value mode @NCG@ produces the 5-mode
linear dual mode theory @NCV >= NCG >= NCC >= NCDG >= NCDV@ ('NCDualMode',
'ncDualModeTheory'):

  * @NCV@ and @NCG@ are both 'ValueMode's ('ncDualValueV', 'ncDualValueG'),
    so Lemma 9.2 (Hăvărneanu, December 2026) enforces single-conclusion shape
    for both executable and non-computable total definitions.
  * @NCC@ is self-dual with weakening and contraction on both sides
    ('ncDualCBothWeak'), placing classical @Prop@ inside the Lafont
    proof-irrelevance regime (Lafont 1995; Hăvărneanu, December 2026,
    Propositions 9.4 and 9.17).
  * Both @NCV@ and @NCG@ satisfy the cross-mode indexing criterion of
    Definition 9.7(2) (Hăvărneanu, December 2026) over @NCC@
    ('ncDualDef97VIndexC', 'ncDualDef97GIndexC').
  * Neither @NCG@ nor @NCC@ dominates @NCV@ ('ncDualNotGGeV', 'ncDualNotCGeV'),
    blocking erased non-computable values and classical proofs from escaping
    into executable @MLogical@ code (preventing Herbelin collapse; Herbelin
    2005).

Three 'DualModeHom' morphisms mirror Lemma 9.37 (Hăvărneanu, December 2026):

  * 'holToNCDualHom' embeds 3-mode HOL faithfully at @{NCV, NCC, NCDV}@.
  * 'ncDualEraseHom' projects executable @NCV@ / @NCDV@ to erased @NCG@ /
    @NCDG@ idempotently ('ncDualEraseIdem').
  * 'ncDualForgetHom' forgets the executable/erased distinction back onto
    @HOLMode@, retracting 'holToNCDualHom' ('ncDualForgetAfterHol') and
    absorbing erasure ('ncDualForgetAfterErase').
-}

{- Note [Classical Choice Soundness and Constructive MLogical Canonicity]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
In the mode-indexed calculus 'NCTerm', classical excluded middle
('NCLemSquash') lives in @MProp@ and classical choice
('NCChoice' :: @Squash a -> a@) lives strictly in @MNonComputable@. From
these two primitives, 'MNonComputable' derives propositional decidability
('ncPropDecidable', 'ncDecBool'), choice on disjunctions ('ncChooseOr'),
Hilbert's epsilon operator ('ncHilbertEpsilon'; Hilbert and Bernays 1939),
and pointwise family choice ('ncChooseFamily').

Soundness and canonicity are established by three independent theorems:

  1. Phase separation and constructive @MLogical@ canonicity
     ('extractLogical', 'extractTrueNeFalse', 'evalLogical',
     'logicalConsistent', 'logicalBoolCanonicity', 'logicalTrueNeFalse'):
     every @MLogical@ term extracts to a pure constructive 'PureLogTerm' free
     of @NCBottom@, @NCLemSquash@, and @NCChoice@, evaluating directly to
     canonical values with no proof of @TYBoolEq True False@.
  2. Axiom-free double-negation classical soundness ('evalNCClassical',
     'nonComputableConsistentDirect', 'propConsistentDirect',
     'nonComputableTrueNeFalseDirect', 'propTrueNeFalseDirect'): interpreting
     every total mode into the double-negation monad 'ClassicalProp' models
     @NCLemSquash@ via 'classicalLEM' and @NCChoice@ via monadic join
     @ClassicalProp (ClassicalProp a) -> ClassicalProp a@, proving consistency
     and non-degeneracy of @MNonComputable + choice + LEM@ with zero axioms.
  3. Parameterized classical set-model ('ChoiceOracle', 'evalSetModel',
     'nonComputableSetConsistent', 'propSetConsistent',
     'nonComputableSetTrueNeFalse', 'setModelDecUnitElim',
     'setModelDecVoidElim') and concrete 2-valued classical choice model
     ('NCSemProp', 'ncSemLEM', 'ncSemChoiceBool', 'ncSemHilbertEps'): given
     any set-theoretic choice oracle @forall a. ClassicalProp a -> a@
     (Carneiro 2019), every total term evaluates directly to a set value while
     preserving consistency and deciding inhabited versus empty propositions.
-}

-- ---------------------------------------------------------------------------
-- 1. 4-mode (soundness x executability) lattice and adjoint mode theory
-- ---------------------------------------------------------------------------

-- | The four modes classifying soundness and runtime executability.
data FullMode
    = MLogical
    | MProgrammatic
    | MNonComputable
    | MProp
    deriving (Eq, Show)

-- | Logical soundness axis: total sound terms versus partial general programs.
data SoundFlag
    = TotalSound
    | PartialGeneral
    deriving (Eq, Show)

-- | Runtime executability axis: executable code versus erased specifications.
data ExecFlag
    = Executable
    | ErasedSpec
    deriving (Eq, Show)

-- | Soundness classification of each 'FullMode'.
fullModeSound :: FullMode -> SoundFlag
fullModeSound MLogical = TotalSound
fullModeSound MProgrammatic = PartialGeneral
fullModeSound MNonComputable = TotalSound
fullModeSound MProp = TotalSound

-- | Executability classification of each 'FullMode'.
fullModeExec :: FullMode -> ExecFlag
fullModeExec MLogical = Executable
fullModeExec MProgrammatic = Executable
fullModeExec MNonComputable = ErasedSpec
fullModeExec MProp = ErasedSpec

-- | Witness that a 'FullMode' is logically sound (total).
type TotalMode :: FullMode -> Type
data TotalMode m where
    TMLogical :: TotalMode MLogical
    TMNonComputable :: TotalMode MNonComputable
    TMProp :: TotalMode MProp

-- | Witness that a 'FullMode' is executable at runtime.
type ExecMode :: FullMode -> Type
data ExecMode m where
    EMLogical :: ExecMode MLogical
    EMProgrammatic :: ExecMode MProgrammatic

-- | Witness that a 'FullMode' is a total value-bearing mode (@MLogical@ or @MNonComputable@).
type TotalValMode :: FullMode -> Type
data TotalValMode m where
    TVLogical :: TotalValMode MLogical
    TVNonComputable :: TotalValMode MNonComputable

-- | Every 'TotalValMode' is a 'TotalMode'.
totalValToTotal :: TotalValMode m -> TotalMode m
totalValToTotal TVLogical = TMLogical
totalValToTotal TVNonComputable = TMNonComputable

{- | The 4-mode transition preorder @m >= n@ (information at mode @m@ may enter
mode @n@ via embedding, @Squash@, or classical @choice@).
-}
type FullModeGe :: FullMode -> FullMode -> Type
data FullModeGe m n where
    FMGRefl :: FullModeGe m m
    FMGLToP :: FullModeGe MLogical MProgrammatic
    FMGLToNC :: FullModeGe MLogical MNonComputable
    FMGLToProp :: FullModeGe MLogical MProp
    FMGNCToProp :: FullModeGe MNonComputable MProp
    FMGPropToNC :: FullModeGe MProp MNonComputable

-- | Transitivity of the 4-mode transition preorder.
fullModeGeTrans :: FullModeGe m k -> FullModeGe k r -> FullModeGe m r
fullModeGeTrans FMGRefl q = q
fullModeGeTrans p FMGRefl = p
fullModeGeTrans FMGLToNC FMGNCToProp = FMGLToProp
fullModeGeTrans FMGLToProp FMGPropToNC = FMGLToNC
fullModeGeTrans FMGNCToProp FMGPropToNC = FMGRefl
fullModeGeTrans FMGPropToNC FMGNCToProp = FMGRefl

-- | All four modes of 'FullMode' permit weakening and contraction.
type FullHasRule :: StructRule -> FullMode -> Type
data FullHasRule r m where
    FullHasRuleAll :: FullHasRule r m

-- | Intuitionistic 'ModeTheory' instance for the 4-mode transition preorder.
fullModeTheory :: ModeTheory FullMode FullModeGe FullHasRule
fullModeTheory =
    MkModeTheory
        { mtRefl = FMGRefl
        , mtTrans = fullModeGeTrans
        , mtMono = \_ FullHasRuleAll -> FullHasRuleAll
        }

-- | Intuitionistic dual adjoint envelope induced by 'fullModeTheory'.
fullIntEnvTheory ::
    DualModeTheory (DualCopy FullMode) (IntEnvGe FullModeGe) dualCopyInv (DualCompHasRule FullHasRule)
fullIntEnvTheory = intuitionisticEnvelope fullModeTheory

{- | Type-preserving value submode partial order: @MLogical@ embeds into
@MProgrammatic@ and @MNonComputable@ without changing types.
-}
type ValEmbedGe :: FullMode -> FullMode -> Type
data ValEmbedGe m n where
    VERefl :: ValEmbedGe m m
    VELToP :: ValEmbedGe MLogical MProgrammatic
    VELToNC :: ValEmbedGe MLogical MNonComputable

-- | Transitivity of 'ValEmbedGe'.
valEmbedTrans :: ValEmbedGe m k -> ValEmbedGe k r -> ValEmbedGe m r
valEmbedTrans VERefl q = q
valEmbedTrans p VERefl = p

-- | Every type-preserving value embedding is a valid 'FullModeGe' transition.
valEmbedToFullGe :: ValEmbedGe m n -> FullModeGe m n
valEmbedToFullGe VERefl = FMGRefl
valEmbedToFullGe VELToP = FMGLToP
valEmbedToFullGe VELToNC = FMGLToNC

-- | Any mode embedding into a 'TotalMode' is itself a 'TotalMode'.
valEmbedPreservesTotal :: TotalMode n -> ValEmbedGe m n -> TotalMode m
valEmbedPreservesTotal tm VERefl = tm
valEmbedPreservesTotal TMNonComputable VELToNC = TMLogical

-- | Backward closure of 'TotalMode' under 'FullModeGe' (soundness preservation).
fullModeGePreservesTotal :: TotalMode n -> FullModeGe m n -> TotalMode m
fullModeGePreservesTotal tm FMGRefl = tm
fullModeGePreservesTotal TMNonComputable FMGLToNC = TMLogical
fullModeGePreservesTotal TMNonComputable FMGPropToNC = TMProp
fullModeGePreservesTotal TMProp FMGLToProp = TMLogical
fullModeGePreservesTotal TMProp FMGNCToProp = TMNonComputable

-- | Backward closure of 'ExecMode' under 'FullModeGe' (executability preservation).
fullModeGePreservesExec :: ExecMode n -> FullModeGe m n -> ExecMode m
fullModeGePreservesExec em FMGRefl = em
fullModeGePreservesExec EMProgrammatic FMGLToP = EMLogical

-- ---------------------------------------------------------------------------
-- 2. Permitted transitions and exact forbidden walls
-- ---------------------------------------------------------------------------

-- | Permitted transition: @MLogical -> MProgrammatic@.
transLogicalToProgrammatic :: FullModeGe MLogical MProgrammatic
transLogicalToProgrammatic = FMGLToP

-- | Permitted transition: @MLogical -> MNonComputable@.
transLogicalToNonComputable :: FullModeGe MLogical MNonComputable
transLogicalToNonComputable = FMGLToNC

-- | Permitted transition: @MLogical -> MProp@ via @Squash@.
transLogicalToProp :: FullModeGe MLogical MProp
transLogicalToProp = FMGLToProp

-- | Permitted transition: @MNonComputable -> MProp@ via @Squash@.
transNonComputableToProp :: FullModeGe MNonComputable MProp
transNonComputableToProp = FMGNCToProp

-- | Permitted transition: @MProp -> MNonComputable@ via classical @choice@.
transPropToNonComputable :: FullModeGe MProp MNonComputable
transPropToNonComputable = FMGPropToNC

-- | Partiality wall: @MProgrammatic@ never enters @MLogical@.
wallPToL :: FullModeGe MProgrammatic MLogical -> Void
wallPToL g = case g of {}

-- | Partiality wall: @MProgrammatic@ never enters @MNonComputable@.
wallPToNC :: FullModeGe MProgrammatic MNonComputable -> Void
wallPToNC g = case g of {}

-- | Partiality wall: @MProgrammatic@ never enters @MProp@.
wallPToProp :: FullModeGe MProgrammatic MProp -> Void
wallPToProp g = case g of {}

-- | Combined partiality wall: @MProgrammatic@ never enters any 'TotalMode'.
wallPartialNeverTotal :: TotalMode n -> FullModeGe MProgrammatic n -> Void
wallPartialNeverTotal TMLogical g = wallPToL g
wallPartialNeverTotal TMNonComputable g = wallPToNC g
wallPartialNeverTotal TMProp g = wallPToProp g

-- | Execution wall: @MNonComputable@ never enters @MLogical@.
wallNCToL :: FullModeGe MNonComputable MLogical -> Void
wallNCToL g = case g of {}

-- | Execution wall: @MNonComputable@ never enters @MProgrammatic@.
wallNCToP :: FullModeGe MNonComputable MProgrammatic -> Void
wallNCToP g = case g of {}

-- | Execution wall: @MProp@ never enters @MLogical@.
wallPropToL :: FullModeGe MProp MLogical -> Void
wallPropToL g = case g of {}

-- | Execution wall: @MProp@ never enters @MProgrammatic@.
wallPropToP :: FullModeGe MProp MProgrammatic -> Void
wallPropToP g = case g of {}

-- | Combined execution wall: @MNonComputable@ never enters any 'ExecMode'.
wallErasedNeverRunnable :: ExecMode n -> FullModeGe MNonComputable n -> Void
wallErasedNeverRunnable EMLogical g = wallNCToL g
wallErasedNeverRunnable EMProgrammatic g = wallNCToP g

-- | Combined execution wall: @MProp@ never enters any 'ExecMode'.
wallPropNeverRunnable :: ExecMode n -> FullModeGe MProp n -> Void
wallPropNeverRunnable EMLogical g = wallPropToL g
wallPropNeverRunnable EMProgrammatic g = wallPropToP g

-- | Value-embedding partiality wall: @MProgrammatic@ never embeds into @MLogical@.
valWallPToL :: ValEmbedGe MProgrammatic MLogical -> Void
valWallPToL g = case g of {}

-- | Value-embedding partiality wall: @MProgrammatic@ never embeds into @MNonComputable@.
valWallPToNC :: ValEmbedGe MProgrammatic MNonComputable -> Void
valWallPToNC g = case g of {}

-- | Value-embedding execution wall: @MNonComputable@ never embeds into @MLogical@.
valWallNCToL :: ValEmbedGe MNonComputable MLogical -> Void
valWallNCToL g = case g of {}

-- | Value-embedding execution wall: @MNonComputable@ never embeds into @MProgrammatic@.
valWallNCToP :: ValEmbedGe MNonComputable MProgrammatic -> Void
valWallNCToP g = case g of {}

-- ---------------------------------------------------------------------------
-- 3. 5-mode involutive dual mode theory (v >= g >= c >= dg >= dv) & HOL bridge
-- ---------------------------------------------------------------------------

{- | 5-mode involutive dual mode theory splitting classical HOL's value mode
into executable logical values (@NCV@) and erased non-computable ghost values
(@NCG@), ordered @NCV >= NCG >= NCC >= NCDG >= NCDV@.
-}
data NCDualMode
    = NCV
    | NCG
    | NCC
    | NCDG
    | NCDV
    deriving (Eq, Show)

-- | Linear preorder @NCV >= NCG >= NCC >= NCDG >= NCDV@.
type NCDualGe :: NCDualMode -> NCDualMode -> Type
data NCDualGe m n where
    NCDRefl :: NCDualGe m m
    NCDVGeG :: NCDualGe NCV NCG
    NCDVGeC :: NCDualGe NCV NCC
    NCDVGeDG :: NCDualGe NCV NCDG
    NCDVGeDV :: NCDualGe NCV NCDV
    NCDGGeC :: NCDualGe NCG NCC
    NCDGGeDG :: NCDualGe NCG NCDG
    NCDGGeDV :: NCDualGe NCG NCDV
    NCDCGeDG :: NCDualGe NCC NCDG
    NCDCGeDV :: NCDualGe NCC NCDV
    NCDDGGeDV :: NCDualGe NCDG NCDV

-- | Order-reversing involution on 'NCDualMode'.
ncDual :: NCDualMode -> NCDualMode
ncDual NCV = NCDV
ncDual NCG = NCDG
ncDual NCC = NCC
ncDual NCDG = NCG
ncDual NCDV = NCV

-- | Structural permissions: @sigma(NCV) = sigma(NCG) = sigma(NCC) = {W, C}@; @sigma(NCDG) = sigma(NCDV) = {}@.
type NCDualHasRule :: StructRule -> NCDualMode -> Type
data NCDualHasRule r m where
    NCDRuleV :: NCDualHasRule r NCV
    NCDRuleG :: NCDualHasRule r NCG
    NCDRuleC :: NCDualHasRule r NCC

-- | Transitivity of 'NCDualGe'.
ncDualGeTrans :: NCDualGe m k -> NCDualGe k r -> NCDualGe m r
ncDualGeTrans NCDRefl q = q
ncDualGeTrans p NCDRefl = p
ncDualGeTrans NCDVGeG NCDGGeC = NCDVGeC
ncDualGeTrans NCDVGeG NCDGGeDG = NCDVGeDG
ncDualGeTrans NCDVGeG NCDGGeDV = NCDVGeDV
ncDualGeTrans NCDVGeC NCDCGeDG = NCDVGeDG
ncDualGeTrans NCDVGeC NCDCGeDV = NCDVGeDV
ncDualGeTrans NCDVGeDG NCDDGGeDV = NCDVGeDV
ncDualGeTrans NCDGGeC NCDCGeDG = NCDGGeDG
ncDualGeTrans NCDGGeC NCDCGeDV = NCDGGeDV
ncDualGeTrans NCDGGeDG NCDDGGeDV = NCDGGeDV
ncDualGeTrans NCDCGeDG NCDDGGeDV = NCDCGeDV

-- | Structural monotonicity of 'NCDualHasRule' along 'NCDualGe'.
ncDualMono :: NCDualGe m k -> NCDualHasRule r k -> NCDualHasRule r m
ncDualMono NCDRefl h = h
ncDualMono NCDVGeG NCDRuleG = NCDRuleV
ncDualMono NCDVGeC NCDRuleC = NCDRuleV
ncDualMono NCDGGeC NCDRuleC = NCDRuleG
ncDualMono NCDVGeDG h = case h of {}
ncDualMono NCDVGeDV h = case h of {}
ncDualMono NCDGGeDG h = case h of {}
ncDualMono NCDGGeDV h = case h of {}
ncDualMono NCDCGeDG h = case h of {}
ncDualMono NCDCGeDV h = case h of {}
ncDualMono NCDDGGeDV h = case h of {}

-- | Involution proof @ncDual (ncDual m) :~: m@.
ncDualInv :: foreach (m :: NCDualMode) -> ncDual (ncDual m) :~: m
ncDualInv NCV = Refl
ncDualInv NCG = Refl
ncDualInv NCC = Refl
ncDualInv NCDG = Refl
ncDualInv NCDV = Refl

-- | Evaluation witness for 'ncDual'.
ncDualEval :: foreach (m :: NCDualMode) -> Inspect (ncDual m)
ncDualEval NCV = Reveal NCDV Refl
ncDualEval NCG = Reveal NCDG Refl
ncDualEval NCC = Reveal NCC Refl
ncDualEval NCDG = Reveal NCG Refl
ncDualEval NCDV = Reveal NCV Refl

-- | Anti-automorphism of 'ncDual' over 'NCDualGe'.
ncDualAnti :: NCDualGe m k -> NCDualGe (ncDual k) (ncDual m)
ncDualAnti NCDRefl = NCDRefl
ncDualAnti NCDVGeG = NCDDGGeDV
ncDualAnti NCDVGeC = NCDCGeDV
ncDualAnti NCDVGeDG = NCDGGeDV
ncDualAnti NCDVGeDV = NCDVGeDV
ncDualAnti NCDGGeC = NCDCGeDG
ncDualAnti NCDGGeDG = NCDGGeDG
ncDualAnti NCDGGeDV = NCDVGeDG
ncDualAnti NCDCGeDG = NCDGGeC
ncDualAnti NCDCGeDV = NCDVGeC
ncDualAnti NCDDGGeDV = NCDVGeG

-- | 'DualModeTheory' witness for the 5-mode classical non-computable dual mode theory.
ncDualModeTheory :: DualModeTheory NCDualMode NCDualGe ncDual NCDualHasRule
ncDualModeTheory =
    MkDualModeTheory
        { dmtBase =
            MkModeTheory
                { mtRefl = NCDRefl
                , mtTrans = ncDualGeTrans
                , mtMono = ncDualMono
                }
        , dmtDualEval = ncDualEval
        , dmtDualInv = ncDualInv
        , dmtDualAnti = ncDualAnti
        }

-- | @NCV@ (executable logical values) is a 'ValueMode' (Lemma 9.2 single-conclusion shape).
ncDualValueV :: ValueMode NCDualGe ncDual NCDualHasRule NCV
ncDualValueV =
    MkValueMode
        { vmWeak = NCDRuleV
        , vmContr = NCDRuleV
        , vmUpper = NCDVGeDV
        , vmRigid = MkRigid (\h -> case h of {})
        }

-- | @NCG@ (erased non-computable values) is a 'ValueMode' (Lemma 9.2 single-conclusion shape).
ncDualValueG :: ValueMode NCDualGe ncDual NCDualHasRule NCG
ncDualValueG =
    MkValueMode
        { vmWeak = NCDRuleG
        , vmContr = NCDRuleG
        , vmUpper = NCDGGeDG
        , vmRigid = MkRigid (\h -> case h of {})
        }

-- | @NCDG@ is a 'HypMode'.
ncDualHypDG :: HypMode NCDualGe ncDual NCDualHasRule NCDG
ncDualHypDG = MkHypMode ncDualValueG

-- | @NCDV@ is a 'HypMode'.
ncDualHypDV :: HypMode NCDualGe ncDual NCDualHasRule NCDV
ncDualHypDV = MkHypMode ncDualValueV

-- | @NCC@ has weakening on both sides (Lafont proof-irrelevance critical pair).
ncDualCBothWeak :: BothWeak NCDualHasRule ncDual NCC
ncDualCBothWeak = MkBothWeak NCDRuleC NCDRuleC

-- | @NCC@ is not a 'ValueMode'.
ncDualCNotValue :: ValueMode NCDualGe ncDual NCDualHasRule NCC -> Void
ncDualCNotValue vm = case vmRigid vm of
    MkRigid noDual -> noDual NCDRuleC

-- | Execution wall in 'NCDualMode': erased @NCG@ never dominates executable @NCV@.
ncDualNotGGeV :: NCDualGe NCG NCV -> Void
ncDualNotGGeV g = case g of {}

-- | No large elimination from classical @Prop@ (@NCC@) into executable @NCV@.
ncDualNotCGeV :: NCDualGe NCC NCV -> Void
ncDualNotCGeV g = case g of {}

-- | No direct syntactic submode coercion from classical @Prop@ (@NCC@) into @NCG@ without @choice@.
ncDualNotCGeG :: NCDualGe NCC NCG -> Void
ncDualNotCGeG g = case g of {}

-- | Definition 9.7(2) cross-mode indexing: executable @NCV@ values index classical @NCC@ predicates.
ncDualDef97VIndexC :: (NCDualGe NCV NCC, NCDualGe NCV (ncDual NCC))
ncDualDef97VIndexC = (NCDVGeC, NCDVGeC)

-- | Definition 9.7(2) cross-mode indexing: erased @NCG@ values also index classical @NCC@ predicates.
ncDualDef97GIndexC :: (NCDualGe NCG NCC, NCDualGe NCG (ncDual NCC))
ncDualDef97GIndexC = (NCDGGeC, NCDGGeC)

-- | @NCV@ and @NCC@ are incompatible in a sequent (@not (NCV # NCC)@).
ncDualVIncompatC :: Compat NCDualGe ncDual NCV NCC -> Void
ncDualVIncompatC (MkCompat g) = case g of {}

-- | @NCG@ and @NCC@ are incompatible in a sequent (@not (NCG # NCC)@).
ncDualGIncompatC :: Compat NCDualGe ncDual NCG NCC -> Void
ncDualGIncompatC (MkCompat g) = case g of {}

-- | @NCV@ and @NCG@ are incompatible as joint conclusions (@not (NCV # NCG)@).
ncDualVIncompatG :: Compat NCDualGe ncDual NCV NCG -> Void
ncDualVIncompatG (MkCompat g) = case g of {}

-- | Faithful embedding of 3-mode 'HOLMode' into 5-mode 'NCDualMode'.
holToNCDual :: HOLMode -> NCDualMode
holToNCDual HOLV = NCV
holToNCDual HOLC = NCC
holToNCDual HOLD = NCDV

-- | 'holToNCDual' preserves preorder inequalities.
holToNCDualGe :: HOLGe m n -> NCDualGe (holToNCDual m) (holToNCDual n)
holToNCDualGe HOLGeRefl = NCDRefl
holToNCDualGe HOLGeVC = NCDVGeC
holToNCDualGe HOLGeVD = NCDVGeDV
holToNCDualGe HOLGeCD = NCDCGeDV

-- | 'holToNCDual' commutes with duality.
holToNCDualDual :: foreach (m :: HOLMode) -> holToNCDual (holDual m) :~: ncDual (holToNCDual m)
holToNCDualDual HOLV = Refl
holToNCDualDual HOLC = Refl
holToNCDualDual HOLD = Refl

-- | 'holToNCDual' preserves structural permissions.
holToNCDualHasRule :: HOLHasRule r m -> NCDualHasRule r (holToNCDual m)
holToNCDualHasRule HOLRuleV = NCDRuleV
holToNCDualHasRule HOLRuleC = NCDRuleC

-- | 'holToNCDual' preserves 'ValueMode'.
holToNCDualValue ::
    foreach (m :: HOLMode) ->
    ValueMode HOLGe holDual HOLHasRule m ->
    ValueMode NCDualGe ncDual NCDualHasRule (holToNCDual m)
holToNCDualValue HOLV _ = ncDualValueV
holToNCDualValue HOLC vm = case vmRigid vm of
    MkRigid noDual -> case noDual HOLRuleC of {}
holToNCDualValue HOLD vm = case vmWeak vm of {}

-- | 'DualModeHom' faithfully embedding 3-mode HOL into 5-mode 'NCDualMode'.
holToNCDualHom :: DualModeHom HOLGe holDual HOLHasRule NCDualGe ncDual NCDualHasRule holToNCDual
holToNCDualHom =
    MkDualModeHom
        { homGe = holToNCDualGe
        , homDual = holToNCDualDual
        , homHasRule = holToNCDualHasRule
        , homValue = holToNCDualValue
        }

-- | Forgetting map collapsing executable @NCV@ and erased @NCG@ back onto @HOLV@.
ncDualForget :: NCDualMode -> HOLMode
ncDualForget NCV = HOLV
ncDualForget NCG = HOLV
ncDualForget NCC = HOLC
ncDualForget NCDG = HOLD
ncDualForget NCDV = HOLD

-- | 'ncDualForget' preserves preorder inequalities.
ncDualForgetGe :: NCDualGe m n -> HOLGe (ncDualForget m) (ncDualForget n)
ncDualForgetGe NCDRefl = HOLGeRefl
ncDualForgetGe NCDVGeG = HOLGeRefl
ncDualForgetGe NCDVGeC = HOLGeVC
ncDualForgetGe NCDVGeDG = HOLGeVD
ncDualForgetGe NCDVGeDV = HOLGeVD
ncDualForgetGe NCDGGeC = HOLGeVC
ncDualForgetGe NCDGGeDG = HOLGeVD
ncDualForgetGe NCDGGeDV = HOLGeVD
ncDualForgetGe NCDCGeDG = HOLGeCD
ncDualForgetGe NCDCGeDV = HOLGeCD
ncDualForgetGe NCDDGGeDV = HOLGeRefl

-- | 'ncDualForget' commutes with duality.
ncDualForgetDual :: foreach (m :: NCDualMode) -> ncDualForget (ncDual m) :~: holDual (ncDualForget m)
ncDualForgetDual NCV = Refl
ncDualForgetDual NCG = Refl
ncDualForgetDual NCC = Refl
ncDualForgetDual NCDG = Refl
ncDualForgetDual NCDV = Refl

-- | 'ncDualForget' preserves structural permissions.
ncDualForgetHasRule :: NCDualHasRule r m -> HOLHasRule r (ncDualForget m)
ncDualForgetHasRule NCDRuleV = HOLRuleV
ncDualForgetHasRule NCDRuleG = HOLRuleV
ncDualForgetHasRule NCDRuleC = HOLRuleC

-- | 'ncDualForget' preserves 'ValueMode'.
ncDualForgetValue ::
    foreach (m :: NCDualMode) ->
    ValueMode NCDualGe ncDual NCDualHasRule m ->
    ValueMode HOLGe holDual HOLHasRule (ncDualForget m)
ncDualForgetValue NCV _ = holValueV
ncDualForgetValue NCG _ = holValueV
ncDualForgetValue NCC vm = case ncDualCNotValue vm of {}
ncDualForgetValue NCDG vm = case vmWeak vm of {}
ncDualForgetValue NCDV vm = case vmWeak vm of {}

-- | 'DualModeHom' forgetting the executable/non-computable distinction back to 'HOLMode'.
ncDualForgetHom :: DualModeHom NCDualGe ncDual NCDualHasRule HOLGe holDual HOLHasRule ncDualForget
ncDualForgetHom =
    MkDualModeHom
        { homGe = ncDualForgetGe
        , homDual = ncDualForgetDual
        , homHasRule = ncDualForgetHasRule
        , homValue = ncDualForgetValue
        }

-- | Retraction law: @ncDualForget (holToNCDual m) :~: m@.
ncDualForgetAfterHol :: foreach (m :: HOLMode) -> ncDualForget (holToNCDual m) :~: m
ncDualForgetAfterHol HOLV = Refl
ncDualForgetAfterHol HOLC = Refl
ncDualForgetAfterHol HOLD = Refl

-- | Ghost-doubling erasure endomorphism projecting executable @NCV@/@NCDV@ to erased @NCG@/@NCDG@.
ncDualErase :: NCDualMode -> NCDualMode
ncDualErase NCV = NCG
ncDualErase NCG = NCG
ncDualErase NCC = NCC
ncDualErase NCDG = NCDG
ncDualErase NCDV = NCDG

-- | 'ncDualErase' preserves preorder inequalities.
ncDualEraseGe :: NCDualGe m n -> NCDualGe (ncDualErase m) (ncDualErase n)
ncDualEraseGe NCDRefl = NCDRefl
ncDualEraseGe NCDVGeG = NCDRefl
ncDualEraseGe NCDVGeC = NCDGGeC
ncDualEraseGe NCDVGeDG = NCDGGeDG
ncDualEraseGe NCDVGeDV = NCDGGeDG
ncDualEraseGe NCDGGeC = NCDGGeC
ncDualEraseGe NCDGGeDG = NCDGGeDG
ncDualEraseGe NCDGGeDV = NCDGGeDG
ncDualEraseGe NCDCGeDG = NCDCGeDG
ncDualEraseGe NCDCGeDV = NCDCGeDG
ncDualEraseGe NCDDGGeDV = NCDRefl

-- | 'ncDualErase' commutes with duality.
ncDualEraseDual :: foreach (m :: NCDualMode) -> ncDualErase (ncDual m) :~: ncDual (ncDualErase m)
ncDualEraseDual NCV = Refl
ncDualEraseDual NCG = Refl
ncDualEraseDual NCC = Refl
ncDualEraseDual NCDG = Refl
ncDualEraseDual NCDV = Refl

-- | 'ncDualErase' preserves structural permissions.
ncDualEraseHasRule :: NCDualHasRule r m -> NCDualHasRule r (ncDualErase m)
ncDualEraseHasRule NCDRuleV = NCDRuleG
ncDualEraseHasRule NCDRuleG = NCDRuleG
ncDualEraseHasRule NCDRuleC = NCDRuleC

-- | 'ncDualErase' preserves 'ValueMode'.
ncDualEraseValue ::
    foreach (m :: NCDualMode) ->
    ValueMode NCDualGe ncDual NCDualHasRule m ->
    ValueMode NCDualGe ncDual NCDualHasRule (ncDualErase m)
ncDualEraseValue NCV _ = ncDualValueG
ncDualEraseValue NCG _ = ncDualValueG
ncDualEraseValue NCC vm = case ncDualCNotValue vm of {}
ncDualEraseValue NCDG vm = case vmWeak vm of {}
ncDualEraseValue NCDV vm = case vmWeak vm of {}

-- | Ghost-doubling erasure 'DualModeHom' endomorphism on 'NCDualMode'.
ncDualEraseHom :: DualModeHom NCDualGe ncDual NCDualHasRule NCDualGe ncDual NCDualHasRule ncDualErase
ncDualEraseHom =
    MkDualModeHom
        { homGe = ncDualEraseGe
        , homDual = ncDualEraseDual
        , homHasRule = ncDualEraseHasRule
        , homValue = ncDualEraseValue
        }

-- | Idempotence of ghost-doubling erasure: @ncDualErase (ncDualErase m) :~: ncDualErase m@.
ncDualEraseIdem :: foreach (m :: NCDualMode) -> ncDualErase (ncDualErase m) :~: ncDualErase m
ncDualEraseIdem NCV = Refl
ncDualEraseIdem NCG = Refl
ncDualEraseIdem NCC = Refl
ncDualEraseIdem NCDG = Refl
ncDualEraseIdem NCDV = Refl

-- | Forgetting absorbs erasure: @ncDualForget (ncDualErase m) :~: ncDualForget m@.
ncDualForgetAfterErase :: foreach (m :: NCDualMode) -> ncDualForget (ncDualErase m) :~: ncDualForget m
ncDualForgetAfterErase NCV = Refl
ncDualForgetAfterErase NCG = Refl
ncDualForgetAfterErase NCC = Refl
ncDualForgetAfterErase NCDG = Refl
ncDualForgetAfterErase NCDV = Refl

-- ---------------------------------------------------------------------------
-- 4. Mode-indexed calculus with Squash, LEM, and classical choice
-- ---------------------------------------------------------------------------

-- | Object types of the 4-mode core calculus.
data NCTy
    = TYUnit
    | TYBool
    | TYNat
    | TYVoid
    | TYPair NCTy NCTy
    | TYSum NCTy NCTy
    | TYSquash NCTy
    | TYBoolEq Bool Bool
    | TYArr FullMode NCTy NCTy
    deriving (Eq, Show)

-- | Typed de Bruijn variable lookup witness into a typing context.
type Elem :: [NCTy] -> NCTy -> Type
data Elem ctx a where
    ElemHere :: Elem (a : ctx) a
    ElemThere :: Elem ctx a -> Elem (b : ctx) a

-- | Context renaming from @ctx@ to @ctx'@.
type Ren ctx ctx' = forall (x :: NCTy). Elem ctx x -> Elem ctx' x

-- | Identity context renaming.
renId :: Ren ctx ctx
renId i = i

-- | Shift a context by prepending one bound variable.
renShift :: Ren ctx (b : ctx)
renShift = ElemThere

-- | Lift a renaming under one bound variable.
renLift :: Ren ctx ctx' -> Ren (b : ctx) (b : ctx')
renLift _ ElemHere = ElemHere
renLift f (ElemThere i) = ElemThere (f i)

{- | First-order, strictly positive, mode-indexed core calculus combining
constructive @MLogical@, partial @MProgrammatic@ ('NCBottom'), proof-irrelevant
@MProp@ ('NCSquash', 'NCLemSquash'), and erased classical @MNonComputable@
('NCPropToNC', 'NCChoice').
-}
type NCTerm :: [NCTy] -> FullMode -> NCTy -> Type
data NCTerm ctx m a where
    NCVar :: Elem ctx a -> NCTerm ctx m a
    NCUnit :: NCTerm ctx m TYUnit
    NCTrue :: NCTerm ctx m TYBool
    NCFalse :: NCTerm ctx m TYBool
    NCIf :: NCTerm ctx m TYBool -> NCTerm ctx m a -> NCTerm ctx m a -> NCTerm ctx m a
    NCZero :: NCTerm ctx m TYNat
    NCSucc :: NCTerm ctx m TYNat -> NCTerm ctx m TYNat
    NCPair :: NCTerm ctx m a -> NCTerm ctx m b -> NCTerm ctx m (TYPair a b)
    NCFst :: NCTerm ctx m (TYPair a b) -> NCTerm ctx m a
    NCSnd :: NCTerm ctx m (TYPair a b) -> NCTerm ctx m b
    NCInL :: NCTerm ctx m a -> NCTerm ctx m (TYSum a b)
    NCInR :: NCTerm ctx m b -> NCTerm ctx m (TYSum a b)
    NCCaseSum ::
        NCTerm ctx m (TYSum a b) ->
        NCTerm (a : ctx) m c ->
        NCTerm (b : ctx) m c ->
        NCTerm ctx m c
    NCAbsurd :: NCTerm ctx m TYVoid -> NCTerm ctx m a
    NCLam :: NCTerm (a : ctx) m b -> NCTerm ctx m (TYArr m a b)
    NCApp :: ValEmbedGe mf m -> NCTerm ctx m (TYArr mf a b) -> NCTerm ctx m a -> NCTerm ctx m b
    NCEmbed :: ValEmbedGe m0 m -> NCTerm ctx m0 a -> NCTerm ctx m a
    NCBottom :: NCTerm ctx MProgrammatic a
    NCSquash :: TotalValMode m0 -> NCTerm ctx m0 a -> NCTerm ctx MProp (TYSquash a)
    NCLemSquash :: NCTerm ctx MProp (TYSquash (TYSum a (TYArr MLogical a TYVoid)))
    NCPropToNC :: NCTerm ctx MProp (TYSquash a) -> NCTerm ctx MNonComputable (TYSquash a)
    NCBoxPropL :: NCTerm ctx MProp (TYSquash a) -> NCTerm ctx MLogical (TYSquash a)
    NCChoice :: NCTerm ctx MNonComputable (TYSquash a) -> NCTerm ctx MNonComputable a
    NCBoolEqRefl :: NCTerm ctx m (TYBoolEq b b)
    NCBoolEqSym :: NCTerm ctx m (TYBoolEq b1 b2) -> NCTerm ctx m (TYBoolEq b2 b1)
    NCBoolEqTrans :: NCTerm ctx m (TYBoolEq b1 b2) -> NCTerm ctx m (TYBoolEq b2 b3) -> NCTerm ctx m (TYBoolEq b1 b3)

-- | Structural context renaming for 'NCTerm'.
renameNCTerm :: Ren ctx ctx' -> NCTerm ctx m a -> NCTerm ctx' m a
renameNCTerm r (NCVar i) = NCVar (r i)
renameNCTerm _ NCUnit = NCUnit
renameNCTerm _ NCTrue = NCTrue
renameNCTerm _ NCFalse = NCFalse
renameNCTerm r (NCIf c t e) = NCIf (renameNCTerm r c) (renameNCTerm r t) (renameNCTerm r e)
renameNCTerm _ NCZero = NCZero
renameNCTerm r (NCSucc n) = NCSucc (renameNCTerm r n)
renameNCTerm r (NCPair x y) = NCPair (renameNCTerm r x) (renameNCTerm r y)
renameNCTerm r (NCFst p) = NCFst (renameNCTerm r p)
renameNCTerm r (NCSnd p) = NCSnd (renameNCTerm r p)
renameNCTerm r (NCInL x) = NCInL (renameNCTerm r x)
renameNCTerm r (NCInR y) = NCInR (renameNCTerm r y)
renameNCTerm r (NCCaseSum s l e) =
    NCCaseSum (renameNCTerm r s) (renameNCTerm (renLift r) l) (renameNCTerm (renLift r) e)
renameNCTerm r (NCAbsurd v) = NCAbsurd (renameNCTerm r v)
renameNCTerm r (NCLam body) = NCLam (renameNCTerm (renLift r) body)
renameNCTerm r (NCApp g f arg) = NCApp g (renameNCTerm r f) (renameNCTerm r arg)
renameNCTerm r (NCEmbed g t) = NCEmbed g (renameNCTerm r t)
renameNCTerm _ NCBottom = NCBottom
renameNCTerm r (NCSquash tvm t) = NCSquash tvm (renameNCTerm r t)
renameNCTerm _ NCLemSquash = NCLemSquash
renameNCTerm r (NCPropToNC p) = NCPropToNC (renameNCTerm r p)
renameNCTerm r (NCBoxPropL p) = NCBoxPropL (renameNCTerm r p)
renameNCTerm r (NCChoice s) = NCChoice (renameNCTerm r s)
renameNCTerm _ NCBoolEqRefl = NCBoolEqRefl
renameNCTerm r (NCBoolEqSym eq) = NCBoolEqSym (renameNCTerm r eq)
renameNCTerm r (NCBoolEqTrans eq1 eq2) = NCBoolEqTrans (renameNCTerm r eq1) (renameNCTerm r eq2)

-- | Weaken an 'NCTerm' by one unused context variable.
weakenNCTerm :: NCTerm ctx m a -> NCTerm (b : ctx) m a
weakenNCTerm = renameNCTerm renShift

-- | Direct classical choice from an @MProp@ squashed witness into @MNonComputable@.
ncChoiceProp :: NCTerm ctx MProp (TYSquash a) -> NCTerm ctx MNonComputable a
ncChoiceProp p = NCChoice (NCPropToNC p)

-- | Derived classical propositional decidability in @MNonComputable@.
ncPropDecidable ::
    forall {ctx :: [NCTy]}.
    foreach (a :: NCTy) ->
    NCTerm ctx MNonComputable (TYSum a (TYArr MLogical a TYVoid))
ncPropDecidable _ = ncChoiceProp NCLemSquash

-- | Derived classical Boolean decider in @MNonComputable@.
ncDecBool ::
    forall {ctx :: [NCTy]}.
    foreach (a :: NCTy) ->
    NCTerm ctx MNonComputable TYBool
ncDecBool a = NCCaseSum (ncPropDecidable a) NCTrue NCFalse

-- | Derived classical choice on squashed disjunctions in @MNonComputable@.
ncChooseOr :: NCTerm ctx MProp (TYSquash (TYSum a b)) -> NCTerm ctx MNonComputable (TYSum a b)
ncChooseOr = ncChoiceProp

{- | Derived Hilbert epsilon operator in @MNonComputable@: given a default
@d : a@ and a witness projection @proj : w -> a@, selects a projected witness
whenever @w@ is inhabited and returns @d@ otherwise.
-}
ncHilbertEpsilon ::
    forall {ctx :: [NCTy]} {a :: NCTy}.
    foreach (w :: NCTy) ->
    NCTerm ctx MNonComputable a ->
    NCTerm ctx MNonComputable (TYArr MNonComputable w a) ->
    NCTerm ctx MNonComputable a
ncHilbertEpsilon w d proj =
    NCCaseSum
        (ncPropDecidable w)
        (NCApp VERefl (weakenNCTerm proj) (NCVar ElemHere))
        (weakenNCTerm d)

-- | Derived pointwise Axiom of Choice over arbitrary families in @MNonComputable@.
ncChooseFamily ::
    NCTerm ctx MNonComputable (TYArr MNonComputable a (TYSquash b)) ->
    NCTerm ctx MNonComputable (TYArr MNonComputable a b)
ncChooseFamily f = NCLam (NCChoice (NCApp VERefl (weakenNCTerm f) (NCVar ElemHere)))

-- | Pure logical Boolean negation defined at @MLogical@.
ncLogicalNot :: NCTerm ctx MLogical (TYArr MLogical TYBool TYBool)
ncLogicalNot = NCLam (NCIf (NCVar ElemHere) NCFalse NCTrue)

-- | Calling an @MLogical@ function inside @MNonComputable@ via 'VELToNC'.
ncCallLogicalNotInNC :: NCTerm ctx MNonComputable TYBool -> NCTerm ctx MNonComputable TYBool
ncCallLogicalNotInNC b = NCApp VELToNC (NCEmbed VELToNC ncLogicalNot) b

-- ---------------------------------------------------------------------------
-- 5. Phase separation and constructive MLogical canonicity
-- ---------------------------------------------------------------------------

{- | Pure constructive fragment extracted from @MLogical@ terms. Contains zero
partiality ('NCBottom'), zero classical excluded middle ('NCLemSquash'), and
zero choice ('NCChoice').
-}
type PureLogTerm :: [NCTy] -> NCTy -> Type
data PureLogTerm ctx a where
    PLVar :: Elem ctx a -> PureLogTerm ctx a
    PLUnit :: PureLogTerm ctx TYUnit
    PLTrue :: PureLogTerm ctx TYBool
    PLFalse :: PureLogTerm ctx TYBool
    PLIf :: PureLogTerm ctx TYBool -> PureLogTerm ctx a -> PureLogTerm ctx a -> PureLogTerm ctx a
    PLZero :: PureLogTerm ctx TYNat
    PLSucc :: PureLogTerm ctx TYNat -> PureLogTerm ctx TYNat
    PLPair :: PureLogTerm ctx a -> PureLogTerm ctx b -> PureLogTerm ctx (TYPair a b)
    PLFst :: PureLogTerm ctx (TYPair a b) -> PureLogTerm ctx a
    PLSnd :: PureLogTerm ctx (TYPair a b) -> PureLogTerm ctx b
    PLInL :: PureLogTerm ctx a -> PureLogTerm ctx (TYSum a b)
    PLInR :: PureLogTerm ctx b -> PureLogTerm ctx (TYSum a b)
    PLCaseSum ::
        PureLogTerm ctx (TYSum a b) ->
        PureLogTerm (a : ctx) c ->
        PureLogTerm (b : ctx) c ->
        PureLogTerm ctx c
    PLAbsurd :: PureLogTerm ctx TYVoid -> PureLogTerm ctx a
    PLLam :: PureLogTerm (a : ctx) b -> PureLogTerm ctx (TYArr MLogical a b)
    PLApp :: PureLogTerm ctx (TYArr MLogical a b) -> PureLogTerm ctx a -> PureLogTerm ctx b
    PLBoxErase :: PureLogTerm ctx (TYSquash a)
    PLBoolEqRefl :: PureLogTerm ctx (TYBoolEq b b)
    PLBoolEqSym :: PureLogTerm ctx (TYBoolEq b1 b2) -> PureLogTerm ctx (TYBoolEq b2 b1)
    PLBoolEqTrans :: PureLogTerm ctx (TYBoolEq b1 b2) -> PureLogTerm ctx (TYBoolEq b2 b3) -> PureLogTerm ctx (TYBoolEq b1 b3)

{- | Phase-separation extraction theorem: every @MLogical@ term extracts cleanly
to a pure constructive 'PureLogTerm' with no @MProgrammatic@ or @MNonComputable@
dependencies.
-}
extractLogical :: NCTerm ctx MLogical a -> PureLogTerm ctx a
extractLogical (NCVar i) = PLVar i
extractLogical NCUnit = PLUnit
extractLogical NCTrue = PLTrue
extractLogical NCFalse = PLFalse
extractLogical (NCIf c t e) = PLIf (extractLogical c) (extractLogical t) (extractLogical e)
extractLogical NCZero = PLZero
extractLogical (NCSucc n) = PLSucc (extractLogical n)
extractLogical (NCPair x y) = PLPair (extractLogical x) (extractLogical y)
extractLogical (NCFst p) = PLFst (extractLogical p)
extractLogical (NCSnd p) = PLSnd (extractLogical p)
extractLogical (NCInL x) = PLInL (extractLogical x)
extractLogical (NCInR y) = PLInR (extractLogical y)
extractLogical (NCCaseSum s l r) = PLCaseSum (extractLogical s) (extractLogical l) (extractLogical r)
extractLogical (NCAbsurd v) = PLAbsurd (extractLogical v)
extractLogical (NCLam body) = PLLam (extractLogical body)
extractLogical (NCApp VERefl f arg) = PLApp (extractLogical f) (extractLogical arg)
extractLogical (NCEmbed VERefl t) = extractLogical t
extractLogical (NCBoxPropL _) = PLBoxErase
extractLogical NCBoolEqRefl = PLBoolEqRefl
extractLogical (NCBoolEqSym eq) = PLBoolEqSym (extractLogical eq)
extractLogical (NCBoolEqTrans eq1 eq2) = PLBoolEqTrans (extractLogical eq1) (extractLogical eq2)

-- | 'NCTrue' extracts definitionally to pure constructive 'PLTrue'.
extractTrueEq :: extractLogical NCTrue :~: PLTrue
extractTrueEq = Refl

-- | 'NCFalse' extracts definitionally to pure constructive 'PLFalse'.
extractFalseEq :: extractLogical NCFalse :~: PLFalse
extractFalseEq = Refl

-- | Phase separation preserves distinctness of 'NCTrue' and 'NCFalse'.
extractTrueNeFalse :: extractLogical NCTrue :~: extractLogical NCFalse -> Void
extractTrueNeFalse eq = case eq of {}

-- | Constructive value denotation for @MLogical@ types.
type PureVal :: NCTy -> Type
type family PureVal a where
    PureVal TYUnit = ()
    PureVal TYBool = Bool
    PureVal TYNat = Nat
    PureVal TYVoid = Void
    PureVal (TYPair a b) = (PureVal a, PureVal b)
    PureVal (TYSum a b) = SumP (PureVal a) (PureVal b)
    PureVal (TYSquash a) = ()
    PureVal (TYBoolEq b1 b2) = b1 :~: b2
    PureVal (TYArr MLogical a b) = PureVal a -> PureVal b
    PureVal (TYArr MProgrammatic a b) = ()
    PureVal (TYArr MNonComputable a b) = ()
    PureVal (TYArr MProp a b) = ()

-- | Constructive valuation environment for 'PureLogTerm'.
type PureEnv :: [NCTy] -> Type
data PureEnv ctx where
    PENil :: PureEnv '[]
    PECons :: PureVal a -> PureEnv ctx -> PureEnv (a : ctx)

-- | Look up a bound variable in a constructive 'PureEnv'.
lookupPureEnv :: Elem ctx a -> PureEnv ctx -> PureVal a
lookupPureEnv ElemHere (PECons x _) = x
lookupPureEnv (ElemThere i) (PECons _ env) = lookupPureEnv i env

-- | Total constructive evaluator for 'PureLogTerm'.
evalPure :: PureEnv ctx -> PureLogTerm ctx a -> PureVal a
evalPure env (PLVar i) = lookupPureEnv i env
evalPure _ PLUnit = ()
evalPure _ PLTrue = True
evalPure _ PLFalse = False
evalPure env (PLIf c t e) = case evalPure env c of
    True -> evalPure env t
    False -> evalPure env e
evalPure _ PLZero = Zero
evalPure env (PLSucc n) = Succ (evalPure env n)
evalPure env (PLPair x y) = (evalPure env x, evalPure env y)
evalPure env (PLFst p) = case evalPure env p of
    (x, _) -> x
evalPure env (PLSnd p) = case evalPure env p of
    (_, y) -> y
evalPure env (PLInL x) = InLP (evalPure env x)
evalPure env (PLInR y) = InRP (evalPure env y)
evalPure env (PLCaseSum s l r) = case evalPure env s of
    InLP x -> evalPure (PECons x env) l
    InRP y -> evalPure (PECons y env) r
evalPure env (PLAbsurd v) = case evalPure env v of {}
evalPure env (PLLam body) = \x -> evalPure (PECons x env) body
evalPure env (PLApp f arg) = evalPure env f (evalPure env arg)
evalPure _ PLBoxErase = ()
evalPure _ PLBoolEqRefl = Refl
evalPure env (PLBoolEqSym eq) = case evalPure env eq of
    Refl -> Refl
evalPure env (PLBoolEqTrans eq1 eq2) = case evalPure env eq1 of
    Refl -> evalPure env eq2

-- | Total constructive evaluator for closed @MLogical@ terms.
evalLogical :: NCTerm '[] MLogical a -> PureVal a
evalLogical t = evalPure PENil (extractLogical t)

-- | Constructive consistency of @MLogical@: no closed @MLogical@ term inhabits @TYVoid@.
logicalConsistent :: NCTerm '[] MLogical TYVoid -> Void
logicalConsistent = evalLogical

-- | Constructive Boolean canonicity of @MLogical@: every closed Boolean evaluates to 'Bool'.
logicalBoolCanonicity :: NCTerm '[] MLogical TYBool -> Bool
logicalBoolCanonicity = evalLogical

-- | Constructive non-degeneracy of @MLogical@: no closed @MLogical@ term proves @TYBoolEq True False@.
logicalTrueNeFalse :: NCTerm '[] MLogical (TYBoolEq True False) -> Void
logicalTrueNeFalse t = case evalLogical t of {}

-- ---------------------------------------------------------------------------
-- 6. Axiom-free double-negation soundness for MNonComputable + choice
-- ---------------------------------------------------------------------------

-- | Double-negation classical value interpretation for total modes.
type ClVal :: NCTy -> Type
type family ClVal a where
    ClVal TYUnit = ()
    ClVal TYBool = Bool
    ClVal TYNat = Nat
    ClVal TYVoid = Void
    ClVal (TYPair a b) = (ClVal a, ClVal b)
    ClVal (TYSum a b) = SumP (ClVal a) (ClVal b)
    ClVal (TYSquash a) = ClassicalProp (ClVal a)
    ClVal (TYBoolEq b1 b2) = b1 :~: b2
    ClVal (TYArr MLogical a b) = ClVal a -> ClassicalProp (ClVal b)
    ClVal (TYArr MNonComputable a b) = ClVal a -> ClassicalProp (ClVal b)
    ClVal (TYArr MProp a b) = ClVal a -> ClassicalProp (ClVal b)
    ClVal (TYArr MProgrammatic a b) = ()

-- | Valuation environment for double-negation classical semantics.
type ClEnv :: [NCTy] -> Type
data ClEnv ctx where
    CENil :: ClEnv '[]
    CECons :: ClVal a -> ClEnv ctx -> ClEnv (a : ctx)

-- | Look up a bound variable in 'ClEnv'.
lookupClEnv :: Elem ctx a -> ClEnv ctx -> ClVal a
lookupClEnv ElemHere (CECons x _) = x
lookupClEnv (ElemThere i) (CECons _ env) = lookupClEnv i env

{- | Axiom-free double-negation classical soundness model for all three total
modes (@MLogical@, @MNonComputable@, @MProp@). Models @NCLemSquash@ via
'classicalLEM' and @NCChoice :: Squash a -> a@ via monadic join of
'ClassicalProp'.
-}
evalNCClassical :: TotalMode m -> ClEnv ctx -> NCTerm ctx m a -> ClassicalProp (ClVal a)
evalNCClassical _ env (NCVar i) = classicalIntro (lookupClEnv i env)
evalNCClassical _ _ NCUnit = classicalIntro ()
evalNCClassical _ _ NCTrue = classicalIntro True
evalNCClassical _ _ NCFalse = classicalIntro False
evalNCClassical tm env (NCIf c t e) =
    classicalBind
        (evalNCClassical tm env c)
        ( \b -> case b of
            True -> evalNCClassical tm env t
            False -> evalNCClassical tm env e
        )
evalNCClassical _ _ NCZero = classicalIntro Zero
evalNCClassical tm env (NCSucc n) =
    classicalBind (evalNCClassical tm env n) (\k -> classicalIntro (Succ k))
evalNCClassical tm env (NCPair x y) =
    classicalBind (evalNCClassical tm env x) (\vx -> classicalBind (evalNCClassical tm env y) (\vy -> classicalIntro (vx, vy)))
evalNCClassical tm env (NCFst p) =
    classicalBind (evalNCClassical tm env p) (\(vx, _) -> classicalIntro vx)
evalNCClassical tm env (NCSnd p) =
    classicalBind (evalNCClassical tm env p) (\(_, vy) -> classicalIntro vy)
evalNCClassical tm env (NCInL x) =
    classicalBind (evalNCClassical tm env x) (\vx -> classicalIntro (InLP vx))
evalNCClassical tm env (NCInR y) =
    classicalBind (evalNCClassical tm env y) (\vy -> classicalIntro (InRP vy))
evalNCClassical tm env (NCCaseSum s l r) =
    classicalBind
        (evalNCClassical tm env s)
        ( \v -> case v of
            InLP vx -> evalNCClassical tm (CECons vx env) l
            InRP vy -> evalNCClassical tm (CECons vy env) r
        )
evalNCClassical tm env (NCAbsurd v) =
    classicalBind (evalNCClassical tm env v) (\bot -> case bot of {})
evalNCClassical tm env (NCLam body) = case tm of
    TMLogical -> classicalIntro (\vx -> evalNCClassical TMLogical (CECons vx env) body)
    TMNonComputable -> classicalIntro (\vx -> evalNCClassical TMNonComputable (CECons vx env) body)
    TMProp -> classicalIntro (\vx -> evalNCClassical TMProp (CECons vx env) body)
evalNCClassical tm env (NCApp g f arg) = case valEmbedPreservesTotal tm g of
    TMLogical -> classicalBind (evalNCClassical tm env f) (\fn -> classicalBind (evalNCClassical tm env arg) fn)
    TMNonComputable -> classicalBind (evalNCClassical tm env f) (\fn -> classicalBind (evalNCClassical tm env arg) fn)
    TMProp -> classicalBind (evalNCClassical tm env f) (\fn -> classicalBind (evalNCClassical tm env arg) fn)
evalNCClassical tm env (NCEmbed g t) =
    evalNCClassical (valEmbedPreservesTotal tm g) env t
evalNCClassical tm _ NCBottom = case tm of {}
evalNCClassical _ env (NCSquash tvm t) =
    classicalIntro (evalNCClassical (totalValToTotal tvm) env t)
evalNCClassical _ _ NCLemSquash =
    classicalIntro
        ( classicalBind
            classicalLEM
            ( \s -> case s of
                InLP vx -> classicalIntro (InLP vx)
                InRP nvx -> classicalIntro (InRP (\vx -> case nvx vx of {}))
            )
        )
evalNCClassical _ env (NCPropToNC p) = evalNCClassical TMProp env p
evalNCClassical _ env (NCBoxPropL p) = evalNCClassical TMProp env p
evalNCClassical _ env (NCChoice s) =
    classicalBind (evalNCClassical TMNonComputable env s) (\inner -> inner)
evalNCClassical _ _ NCBoolEqRefl = classicalIntro Refl
evalNCClassical tm env (NCBoolEqSym eq) =
    classicalBind (evalNCClassical tm env eq) (\Refl -> classicalIntro Refl)
evalNCClassical tm env (NCBoolEqTrans eq1 eq2) =
    classicalBind (evalNCClassical tm env eq1) (\Refl -> evalNCClassical tm env eq2)

{- | Unconditional, axiom-free consistency of @MNonComputable@ with @choice@
and @LEM@: no closed @MNonComputable@ term inhabits @TYVoid@.
-}
nonComputableConsistentDirect :: NCTerm '[] MNonComputable TYVoid -> Void
nonComputableConsistentDirect t = case evalNCClassical TMNonComputable CENil t of
    MkClassicalProp k -> k (\v -> v)

{- | Unconditional, axiom-free consistency of @MProp@: no closed @MProp@ term
proves @TYSquash TYVoid@.
-}
propConsistentDirect :: NCTerm '[] MProp (TYSquash TYVoid) -> Void
propConsistentDirect p = nonComputableConsistentDirect (ncChoiceProp p)

{- | Unconditional, axiom-free non-degeneracy: no closed @MNonComputable@ term
(with @choice@ and @LEM@) proves @TYBoolEq True False@.
-}
nonComputableTrueNeFalseDirect :: NCTerm '[] MNonComputable (TYBoolEq True False) -> Void
nonComputableTrueNeFalseDirect t = case evalNCClassical TMNonComputable CENil t of
    MkClassicalProp k -> k (\eq -> case eq of {})

{- | Unconditional, axiom-free non-degeneracy of @MProp@: no closed @MProp@
term proves @TYSquash (TYBoolEq True False)@.
-}
propTrueNeFalseDirect :: NCTerm '[] MProp (TYSquash (TYBoolEq True False)) -> Void
propTrueNeFalseDirect p = nonComputableTrueNeFalseDirect (ncChoiceProp p)

-- ---------------------------------------------------------------------------
-- 7. Classical set-model (ChoiceOracle) soundness for MNonComputable + choice
-- ---------------------------------------------------------------------------

{- | Classical set-theoretic choice oracle picking a concrete element from any
classically nonempty type (Carneiro 2019). Parameterized explicitly so the
module requires zero global axioms.
-}
data ChoiceOracle = MkChoiceOracle
    {runChoiceOracle :: forall (a :: Type). ClassicalProp a -> a}

-- | Direct set-model value interpretation for total modes under 'ChoiceOracle'.
type SetVal :: NCTy -> Type
type family SetVal a where
    SetVal TYUnit = ()
    SetVal TYBool = Bool
    SetVal TYNat = Nat
    SetVal TYVoid = Void
    SetVal (TYPair a b) = (SetVal a, SetVal b)
    SetVal (TYSum a b) = SumP (SetVal a) (SetVal b)
    SetVal (TYSquash a) = ClassicalProp (SetVal a)
    SetVal (TYBoolEq b1 b2) = b1 :~: b2
    SetVal (TYArr MLogical a b) = SetVal a -> SetVal b
    SetVal (TYArr MNonComputable a b) = SetVal a -> SetVal b
    SetVal (TYArr MProp a b) = SetVal a -> SetVal b
    SetVal (TYArr MProgrammatic a b) = ()

-- | Valuation environment for the direct classical set-model.
type SetEnv :: [NCTy] -> Type
data SetEnv ctx where
    SENil :: SetEnv '[]
    SECons :: SetVal a -> SetEnv ctx -> SetEnv (a : ctx)

-- | Look up a bound variable in 'SetEnv'.
lookupSetEnv :: Elem ctx a -> SetEnv ctx -> SetVal a
lookupSetEnv ElemHere (SECons x _) = x
lookupSetEnv (ElemThere i) (SECons _ env) = lookupSetEnv i env

{- | Direct classical set-model evaluator for all total modes under an explicit
'ChoiceOracle'. Evaluates @NCChoice@ directly to a set element via
'runChoiceOracle' while refusing @NCBottom@ via 'TotalMode'.
-}
evalSetModel :: ChoiceOracle -> TotalMode m -> SetEnv ctx -> NCTerm ctx m a -> SetVal a
evalSetModel _ _ env (NCVar i) = lookupSetEnv i env
evalSetModel _ _ _ NCUnit = ()
evalSetModel _ _ _ NCTrue = True
evalSetModel _ _ _ NCFalse = False
evalSetModel oracle tm env (NCIf c t e) = case evalSetModel oracle tm env c of
    True -> evalSetModel oracle tm env t
    False -> evalSetModel oracle tm env e
evalSetModel _ _ _ NCZero = Zero
evalSetModel oracle tm env (NCSucc n) = Succ (evalSetModel oracle tm env n)
evalSetModel oracle tm env (NCPair x y) = (evalSetModel oracle tm env x, evalSetModel oracle tm env y)
evalSetModel oracle tm env (NCFst p) = case evalSetModel oracle tm env p of
    (vx, _) -> vx
evalSetModel oracle tm env (NCSnd p) = case evalSetModel oracle tm env p of
    (_, vy) -> vy
evalSetModel oracle tm env (NCInL x) = InLP (evalSetModel oracle tm env x)
evalSetModel oracle tm env (NCInR y) = InRP (evalSetModel oracle tm env y)
evalSetModel oracle tm env (NCCaseSum s l r) = case evalSetModel oracle tm env s of
    InLP vx -> evalSetModel oracle tm (SECons vx env) l
    InRP vy -> evalSetModel oracle tm (SECons vy env) r
evalSetModel oracle tm env (NCAbsurd v) = case evalSetModel oracle tm env v of {}
evalSetModel oracle tm env (NCLam body) = case tm of
    TMLogical -> \vx -> evalSetModel oracle TMLogical (SECons vx env) body
    TMNonComputable -> \vx -> evalSetModel oracle TMNonComputable (SECons vx env) body
    TMProp -> \vx -> evalSetModel oracle TMProp (SECons vx env) body
evalSetModel oracle tm env (NCApp g f arg) = case valEmbedPreservesTotal tm g of
    TMLogical -> evalSetModel oracle tm env f (evalSetModel oracle tm env arg)
    TMNonComputable -> evalSetModel oracle tm env f (evalSetModel oracle tm env arg)
    TMProp -> evalSetModel oracle tm env f (evalSetModel oracle tm env arg)
evalSetModel oracle tm env (NCEmbed g t) =
    evalSetModel oracle (valEmbedPreservesTotal tm g) env t
evalSetModel _ tm _ NCBottom = case tm of {}
evalSetModel oracle _ env (NCSquash tvm t) =
    classicalIntro (evalSetModel oracle (totalValToTotal tvm) env t)
evalSetModel _ _ _ NCLemSquash =
    classicalBind
        classicalLEM
        ( \s -> case s of
            InLP vx -> classicalIntro (InLP vx)
            InRP nvx -> classicalIntro (InRP (\vx -> case nvx vx of {}))
        )
evalSetModel oracle _ env (NCPropToNC p) = evalSetModel oracle TMProp env p
evalSetModel oracle _ env (NCBoxPropL p) = evalSetModel oracle TMProp env p
evalSetModel oracle _ env (NCChoice s) =
    runChoiceOracle oracle (evalSetModel oracle TMNonComputable env s)
evalSetModel _ _ _ NCBoolEqRefl = Refl
evalSetModel oracle tm env (NCBoolEqSym eq) = case evalSetModel oracle tm env eq of
    Refl -> Refl
evalSetModel oracle tm env (NCBoolEqTrans eq1 eq2) = case evalSetModel oracle tm env eq1 of
    Refl -> evalSetModel oracle tm env eq2

-- | Set-model consistency of @MNonComputable@ under any 'ChoiceOracle'.
nonComputableSetConsistent :: ChoiceOracle -> NCTerm '[] MNonComputable TYVoid -> Void
nonComputableSetConsistent oracle t = evalSetModel oracle TMNonComputable SENil t

-- | Set-model consistency of @MProp@ under any 'ChoiceOracle'.
propSetConsistent :: ChoiceOracle -> NCTerm '[] MProp (TYSquash TYVoid) -> Void
propSetConsistent oracle p = nonComputableSetConsistent oracle (ncChoiceProp p)

-- | Set-model non-degeneracy: under any 'ChoiceOracle', no @MNonComputable@ term proves @TYBoolEq True False@.
nonComputableSetTrueNeFalse :: ChoiceOracle -> NCTerm '[] MNonComputable (TYBoolEq True False) -> Void
nonComputableSetTrueNeFalse oracle t = case evalSetModel oracle TMNonComputable SENil t of {}

{- | Under every 'ChoiceOracle', @ncPropDecidable TYUnit@ must select the left
branch (its right refutation branch @() -> Void@ is uninhabited).
-}
setModelDecUnitElim :: ChoiceOracle -> ()
setModelDecUnitElim oracle =
    case evalSetModel oracle TMNonComputable SENil (ncPropDecidable TYUnit) of
        InLP () -> ()
        InRP f -> case f () of {}

{- | Under every 'ChoiceOracle', @ncPropDecidable TYVoid@ must select the right
branch (its left witness branch @Void@ is uninhabited).
-}
setModelDecVoidElim :: ChoiceOracle -> (Void -> Void)
setModelDecVoidElim oracle =
    case evalSetModel oracle TMNonComputable SENil (ncPropDecidable TYVoid) of
        InLP v -> case v of {}
        InRP f -> f

-- | Two-valued classical truth-value model for @MProp@ propositions.
data NCSemProp
    = NCPropFalse
    | NCPropTrue
    deriving (Eq, Show)

-- | Classical negation in the 2-valued @MProp@ model.
ncSemNeg :: NCSemProp -> NCSemProp
ncSemNeg NCPropFalse = NCPropTrue
ncSemNeg NCPropTrue = NCPropFalse

-- | Classical disjunction in the 2-valued @MProp@ model.
ncSemOr :: NCSemProp -> NCSemProp -> NCSemProp
ncSemOr NCPropTrue _ = NCPropTrue
ncSemOr NCPropFalse q = q

-- | Excluded middle holds identically in the 2-valued @MProp@ model.
ncSemLEM :: foreach (p :: NCSemProp) -> ncSemOr p (ncSemNeg p) :~: NCPropTrue
ncSemLEM NCPropFalse = Refl
ncSemLEM NCPropTrue = Refl

-- | Concrete non-computable Boolean decider modeling @propDecidable@ in the 2-valued model.
ncSemChoiceBool :: NCSemProp -> Bool
ncSemChoiceBool NCPropTrue = True
ncSemChoiceBool NCPropFalse = False

-- | @ncSemChoiceBool@ decodes inhabited 'NCPropTrue' to 'True'.
ncSemChoiceTrue :: ncSemChoiceBool NCPropTrue :~: True
ncSemChoiceTrue = Refl

-- | @ncSemChoiceBool@ decodes empty 'NCPropFalse' to 'False'.
ncSemChoiceFalse :: ncSemChoiceBool NCPropFalse :~: False
ncSemChoiceFalse = Refl

{- | Concrete Hilbert epsilon selector on 'Bool' in the 2-valued model: picks
@True@ if @p True@, else @False@ if @p False@, else returns the default @d@.
-}
ncSemHilbertEps :: Bool -> (Bool -> NCSemProp) -> Bool
ncSemHilbertEps d p = case p True of
    NCPropTrue -> True
    NCPropFalse -> case p False of
        NCPropTrue -> False
        NCPropFalse -> d

-- | Named predicate selecting only 'True' in the 2-valued model.
ncSemPredIsTrue :: Bool -> NCSemProp
ncSemPredIsTrue True = NCPropTrue
ncSemPredIsTrue False = NCPropFalse

-- | Named everywhere-false predicate in the 2-valued model.
ncSemPredFalse :: Bool -> NCSemProp
ncSemPredFalse _ = NCPropFalse

-- | Hilbert epsilon picks @True@ whenever @True@ satisfies the predicate.
ncSemHilbertEpsHit ::
    foreach (d :: Bool) ->
    ncSemHilbertEps d ncSemPredIsTrue :~: True
ncSemHilbertEpsHit _ = Refl

-- | Hilbert epsilon falls back to the default @d@ when the predicate is everywhere false.
ncSemHilbertEpsFallback ::
    foreach (d :: Bool) ->
    ncSemHilbertEps d ncSemPredFalse :~: d
ncSemHilbertEpsFallback _ = Refl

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

{- | The 3-mode classical Higher-Order Logic (HOL) dual mode theory
@v >= c >= d@ ('HOLMode', 'holDualModeTheory'), Lafont's critical-pair proof
irrelevance theorem at two-sided weakening modes ('SeqProof', 'CutStep',
'ProofEquiv', 'lafontCriticalPairIrrel', 'holCProofIrrel', 'holSemBoxIrrel'),
classical excluded middle and conservative Hilbert @epsilon_c@ choice semantics
at @c@ ('ClassicalProp', 'classicalLEM', 'classicalDNE', 'classicalPeirce',
'classicalDrinker', 'classicalEpsConservative'), syntactic soundness and
non-degeneracy without Herbelin collapse for the @HOLV@/@HOLC@/@HOLBox@
calculus ('HOLCalc', 'holSoundness', 'holCalcConsistent',
'holNoHerbelinCollapse'), mode sensitivity of Hilbert's @epsilon@ operator
('LinSeq', 'linDrinkerWithEps', 'linDrinkerNoEps'), the classical Boolean
'Tripos' ('holTripos') and 'Hyperdoctrine' ('holHyperdoctrine'), and the
mechanized intuitionistic adjoint mode theory @M_LJ + o_{j+}@ ('IntTriposMode',
'intTriposModeTheory', 'LTNucleus', 'TriposALBridge') instantiated directly on
'setPropTripos', 'localicTripos', 'sierpinskiTripos', and 'realizabilityTripos'.

See Note [The 3-Mode Classical HOL Dual Mode Theory],
Note [Mode Sensitivity of Hilbert Choice and Non-Degeneracy of v], and
Note [Tripos-AL Bridge: Classical HOL vs Intuitionistic and Realizability Triposes].
-}
module Data.Logic.Adjoint.HOL.Dependent (
    -- * The 3-mode classical HOL dual mode theory (v >= c >= d)
    HOLMode (..),
    HOLGe (..),
    holDual (..),
    HOLHasRule (..),
    holDualModeTheory,
    holValueV,
    holOnlyValueV,
    holHypD,
    holOnlyHypD,
    holCBothWeak,
    holCNotValue,
    holVNoCriticalPair,
    holVCompatOnlyD,
    holVIncompatV,
    holVIncompatC,
    holNotCGeV,
    holDef97IndexOk,
    holCompatCD,
    holCompatCC,
    holLKEmbed (..),
    holLKEmbedHom,

    -- * Lafont critical-pair proof irrelevance (Propositions 9.4 and 9.17)
    SeqProof (..),
    CutStep (..),
    ProofEquiv (..),
    lafontCriticalPairIrrel,
    holCProofIrrel,
    holVNoWeakenL,

    -- * Classical LEM, conservative Hilbert epsilon_c, and HOLCalc soundness
    SumP (..),
    ExP (..),
    DrinkerWit (..),
    ClassicalProp (..),
    classicalIntro,
    classicalBind,
    classicalDNE,
    classicalLEM,
    classicalPeirce,
    classicalDrinker,
    classicalEpsConservative,
    HOLBox (..),
    holBoxIntro,
    holBoxElim,
    HOLSemBool (..),
    HOLSemProp (..),
    HOLSemBox (..),
    holSemNeg (..),
    holSemOr (..),
    holSemImp (..),
    holSemBoolEq (..),
    holSemBoolEqRefl,
    holSemLEM,
    holSemDNE,
    holSemEps,
    holSemBoxIntro,
    holSemBoxIrrel,
    HOLVBoolExpr (..),
    HOLBoolPred (..),
    HOLCForm (..),
    HOLTy (..),
    HOLCalc (..),
    evalHOLVBool (..),
    holApplyPred (..),
    evalHOLBoolPred (..),
    holSemEpsPred (..),
    evalHOLCForm (..),
    HOLSemVal,
    extractHOLVBool (..),
    holSoundness,
    holCalcConsistent,
    holNoHerbelinCollapse,
    holVNonDegenerate,
    holModelNonDegenerate,

    -- * Mode sensitivity of Hilbert epsilon (Proposition 9.31)
    EpsFlag (..),
    LinTerm (..),
    shiftLinTerm (..),
    substLinTerm (..),
    LinForm (..),
    shiftLinForm (..),
    shiftLinForms (..),
    substLinForm (..),
    FinLt (..),
    InScope (..),
    Rem (..),
    LinSeq (..),
    LinDrinker,
    linDrinkerWithEps,
    linDrinkerNoEps,

    -- * Tripos-AL bridge: classical Boolean Tripos and Hyperdoctrine over Set
    DNEnt (..),
    DNTop (..),
    DNBot,
    DNMeet (..),
    DNMeetGraph (..),
    DNJoin (..),
    DNImp (..),
    DNImpGraph (..),
    DNReidx (..),
    DNReidxGraph (..),
    DNExists (..),
    DNExistsGraph (..),
    DNForall (..),
    DNForallGraph (..),
    DNTr (..),
    holFiberHeyting,
    holTripos,
    holTriposDNE,
    holTriposLEM,
    holTriposPeirce,
    HOLPred (..),
    unHOLPred (..),
    HOLPredOk (..),
    FunOk (..),
    FunComp (..),
    FunId (..),
    SomeFunPbWit (..),
    FunPb (..),
    DNFunReidx (..),
    DNFunExists (..),
    DNFunForall (..),
    HDEnt (..),
    HDMeetGraph (..),
    HDImpGraph (..),
    HDReidxGraph (..),
    HDExistsGraph (..),
    HDForallGraph (..),
    holHyperdoctrine,
    holHyperdoctrineDNE,
    holHyperdoctrineLEM,

    -- * Intuitionistic adjoint mode theory M_LJ + o_{j+} and Tripos-AL bridges
    IntTriposMode (..),
    IntTriposGe (..),
    IntTriposHasRule (..),
    intTriposModeTheory,
    intTriposDualEnvelope,
    intTriposNotOGeV,
    intTriposNotJGeV,
    intTriposNotJGeO,
    LTNucleus (..),
    ltMeetEquiv,
    TriposALBridge (..),
    LocIdPred (..),
    localicIdNucleus,
    localicTriposBridge,
    setPropTriposBridge,
    sierpinskiTriposBridge,
    sierpinskiSeparatesFromHOL,
    LocDNPred (..),
    localicDNNucleus,
    localicDNTriposBridge,
    PIdPred (..),
    realizabilityIdNucleus,
    realizabilityTriposBridge,
    combTermTriposBridge,
    skTriposBridge,
) where

import Data.Algebra.Combinatory.Dependent (IsCombinatoryAlgebra (..))
import Data.Algebra.Combinatory.Lowering.Dependent (SKEq, skIsCombinatoryAlgebra)
import Data.Algebra.Combinatory.Term.Dependent (combTermIsCombinatoryAlgebra)
import Data.Category.Tripos.Dependent (
    AllOk (..),
    BoolLE (..),
    ChiRel (..),
    HeytingPreorder (..),
    Hyperdoctrine (..),
    IdRel (..),
    IsBot (..),
    IsImp (..),
    IsJoin (..),
    IsMeet (..),
    IsPreorder (..),
    IsTop (..),
    LocBot,
    LocEnt (..),
    LocExistsGraph (..),
    LocForallGraph (..),
    LocImp (..),
    LocImpGraph (..),
    LocMeet (..),
    LocMeetGraph (..),
    LocProp,
    LocReidxGraph (..),
    LocTr (..),
    PreEquiv (..),
    SatDown (..),
    SetFun (..),
    SetPullback (..),
    SierpMid (..),
    SomeBot (..),
    SomeCatPred (..),
    SomeImp (..),
    SomeJoin (..),
    SomeMeet (..),
    SomePbWitness (..),
    SomeRelOut (..),
    SomeTop (..),
    SomeTriposPred (..),
    TPred,
    TriCompRel (..),
    TriUnit (..),
    Tripos (..),
    UnitLE (..),
    UnitOk (..),
    boolOrderPreorder,
    localicTripos,
    satDownIntro,
    satDownMono,
    setPropTripos,
    sierpinskiNotBoolean,
    sierpinskiTripos,
    unitPreorder,
 )
import Data.Combinator.Confluence.Dependent (CombConv)
import Data.Combinator.Dependent (CombOp (..), CombTerm (..))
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
    LKGe (..),
    LKHasRule (..),
    LKMode (..),
    Rigid (..),
    ValueMode (..),
    dualCopyInv (..),
    intuitionisticEnvelope,
    lkDual (..),
    valueModeNoCriticalPair,
 )
import Data.Logic.Adjoint.Mode.Dependent (
    ModeTheory (..),
    StructRule (..),
 )
import Data.Nat.Dependent (Nat (..))
import Data.Realizability.Assembly.Dependent (iComb, iCombLaw)
import Data.Realizability.Topos.Limits.Dependent (RTPred, SatPred (..))
import Data.Realizability.Tripos.Dependent (
    PEntails (..),
    PExistsGraph (..),
    PForallGraph (..),
    PImpGraph (..),
    PMeetGraph (..),
    PMeetPred (..),
    PReidxGraph (..),
    PTrPred (..),
    combTermTripos,
    realizabilityTripos,
    skTripos,
 )
import Data.Type.Equality ((:~:) (Refl))
import Data.Type.Equality.Dependent (Inspect (..), Matchability (..), inspect)
import Data.Void (Void)
import Prelude (Bool (..), Eq, Show)

{- Note [The 3-Mode Classical HOL Dual Mode Theory]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Classical higher-order logic (Church 1940; Gordon and Melham 1993; Harrison
2009) separates individuals and functions (terms) from classical propositions
(@Prop_c@). In an involutive dual mode theory @(M, >=, dual, sigma)@
(Aram Hăvărneanu, Adjoint Logic, manuscript, December 2026, Definitions 1.1
and 2.4), this separation is captured by the 3-mode linear order
@v >= c >= d@:

  * @HOLV@ (@v@): constructive value mode with @dual v = d@ and
    @sigma(v) = {W, C}@. Because @sigma(d) = {}@, @v@ is the unique value mode
    ('holValueV', 'holOnlyValueV'). By Lemma 9.2 (Hăvărneanu, December 2026),
    every well-formed sequent with a @v@-conclusion has forced
    single-conclusion shape and only @d@-hypotheses.
  * @HOLC@ (@c@): self-dual classical proposition mode with @dual c = c@ and
    @sigma(c) = {W, C}@. Both @c@ and @dual c@ carry weakening and contraction
    ('holCBothWeak'), placing @c@ inside the Lafont structural critical-pair
    regime (Lafont 1995; Hăvărneanu, December 2026, Propositions 9.4 and
    9.17). 'lafontCriticalPairIrrel' proves constructively that at any mode
    with 'BothWeak', any two sequent derivations @d1, d2@ ('SeqProof') are
    proof-equivalent ('ProofEquiv') via one-step cut reductions ('CutStep')
    from @SPCut (SPWeakenR wR d1) (SPWeakenL wL d2)@; 'holCProofIrrel'
    instantiates this directly at @HOLC@, while 'holVNoWeakenL' shows
    'SPWeakenL' is uninhabited at @HOLV@. Classical @LK@ embeds faithfully at
    @c@ ('holLKEmbedHom').
  * @HOLD@ (@d@): hypothesis mode dual to @v@, with @dual d = v@ and
    @sigma(d) = {}@.

The cross-mode indexing inequalities @v >= c@ and @v >= dual c@
('holDef97IndexOk') satisfy the indexing criterion of Definition 9.7(2)
(Hăvărneanu, December 2026), so constructive @v@-values safely index classical
@c@-predicates @forall (x : A_v). P_c(x)@. Crucially, @not (c >= v)@
('holNotCGeV') and @not (v # c)@ ('holVIncompatC'), so no large elimination
extracts constructive @v@-data from classical @c@-proofs.
-}

{- Note [Mode Sensitivity of Hilbert Choice and Non-Degeneracy of v]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Hilbert's choice operator @epsilon@ (Hilbert and Bernays 1939) adds a witness
term @epsilon x. A@ satisfying @A[t/x] ==> A[epsilon x. A / x]@. In classical
logic (@LK@ / mode @c@), the second epsilon-theorem makes @epsilon@
conservative: the Drinker formula @exists x. (exists y. P(y)) -> P(x)@ is
already classically valid over any inhabited domain ('classicalDrinker',
'classicalEpsConservative'), as exploited by the HOL family of proof
assistants (Gordon and Melham 1993; Harrison 2009).

In intuitionistic logic and toposes, adding full choice forces excluded middle
(Diaconescu 1975). More sharply, in adjoint logic, the conservativity of
@epsilon@ is mode sensitive (Aram Hăvărneanu, Adjoint Logic, manuscript,
December 2026, Proposition 9.31): at a rigid linear mode @m@ with
@sigma(m) = sigma(dual m) = {}@, the linear Drinker sequent
@|- exists x. ((exists y. P(y)) -o P(x))@ is derivable with @epsilon@
('linDrinkerWithEps') and strictly underivable without @epsilon@ even over an
infinitely inhabited constant domain ('linDrinkerNoEps').

Meanwhile, adding classical LEM, DNE, Peirce, and conservative Hilbert
@epsilon_c@ at mode @c@ together with the upward shift @up^v_c@ ('HOLBox' /
'HVBox') does NOT collapse constructive @v@-values: because @not (c >= v)@
('holNotCGeV'), there is no downward elimination from @c@ to @v@ and thus no
Herbelin collapse of booleans or strong Sigma-types (Herbelin 2005; contrast
"Data.Logic.Adjoint.Herbelin.Dependent"). 'holSoundness' interprets the
syntactic 3-mode calculus 'HOLCalc' (with 'HCLem', 'HCDne', 'HCEpsAxiom',
'HVBox', and 'HCUnbox') into the 2-valued semantic model ('HOLSemBool',
'HOLSemProp', 'HOLSemBox'), proving consistency ('holCalcConsistent'),
subsingleton equality for boxed truth values ('holSemBoxIrrel'), and zero
Herbelin collapse ('holNoHerbelinCollapse':
@HOLCalc HOLC (HTProp (HCEqBool HVBTrue HVBFalse)) -> Void@).
-}

{- Note [Tripos-AL Bridge: Classical HOL vs Intuitionistic and Realizability Triposes]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Lawvere (1969) introduced first-order hyperdoctrines and Hyland, Johnstone,
and Pitts (1980; Pitts 1981, 2002) introduced triposes to capture impredicative
higher-order logic over @Set@ via a generic predicate @tr : Prop -> Prop@.

Under the 3-mode classical HOL theory @v >= c >= d@ ('HOLMode'), the fiber
mapping each constructive @v@-carrier @A@ to classical @c@-predicates
@TPred Type A = A %Matchable -> Type@ ordered by double-negation entailment
'DNEnt' instantiates BOTH:

  * a classical Boolean 'Tripos' ('holTripos') in
    "Data.Category.Tripos.Dependent", satisfying universal double-negation
    elimination ('holTriposDNE'), excluded middle ('holTriposLEM'), and
    Peirce's law ('holTriposPeirce') — constructively separated from the
    non-Boolean Sierpinski tripos ('sierpinskiSeparatesFromHOL'); and
  * a classical Boolean categorical 'Hyperdoctrine' ('holHyperdoctrine') over
    total @Set@ functions with wrapper 'HOLPred'.

Replacing the self-dual classical mode @c@ by the 3-mode intuitionistic adjoint
theory @M_LJ + o_{j+}@ ('IntTriposMode': @ITV >= ITO >= ITJ@,
'intTriposModeTheory', dual envelope 'intTriposDualEnvelope'; Reed 2009;
Pruiksma, Chargin, Pfenning, and Reed 2018) together with a Lawvere-Tierney
nucleus ('LTNucleus'; Lawvere 1971; Tierney 1972; Mac Lane and Moerdijk 1992)
mechanizes the intuitionistic tripos family directly via 'TriposALBridge':

  * @j = id@ over @TriUnit@ yields 'setPropTriposBridge' (wrapping
    'Data.Category.Tripos.Dependent.setPropTripos');
  * @j = id@ and the double-negation nucleus @j = ~~@ ('localicDNNucleus') over
    any preorder @(W, <=)@ yield 'localicTriposBridge' and
    'localicDNTriposBridge' (wrapping
    'Data.Category.Tripos.Dependent.localicTripos'), with concrete instance
    'sierpinskiTriposBridge' ('Data.Category.Tripos.Dependent.sierpinskiTripos');
  * realizability predicates @P(A)@ over any combinatory algebra yield
    'realizabilityTriposBridge' (wrapping
    'Data.Realizability.Tripos.Dependent.realizabilityTripos'), with concrete
    instances 'combTermTriposBridge' ('combTermTripos') and 'skTriposBridge'
    ('skTripos').
-}

-- ---------------------------------------------------------------------------
-- 1. The 3-mode classical HOL dual mode theory (v >= c >= d)
-- ---------------------------------------------------------------------------

{- | The three modes of classical HOL: constructive values @v@, classical
propositions @c@, and constructive hypotheses @d@.
-}
data HOLMode
    = HOLV
    | HOLC
    | HOLD
    deriving (Eq, Show)

-- | Linear preorder @HOLV >= HOLC >= HOLD@ on 'HOLMode'.
type HOLGe :: HOLMode -> HOLMode -> Type
data HOLGe m n where
    HOLGeRefl :: HOLGe m m
    HOLGeVC :: HOLGe HOLV HOLC
    HOLGeCD :: HOLGe HOLC HOLD
    HOLGeVD :: HOLGe HOLV HOLD

-- | Transitivity of 'HOLGe'.
holGeTrans :: HOLGe m n -> HOLGe n k -> HOLGe m k
holGeTrans HOLGeRefl g = g
holGeTrans g HOLGeRefl = g
holGeTrans HOLGeVC HOLGeCD = HOLGeVD

-- | Order-reversing involution on 'HOLMode': @dual v = d@, @dual c = c@, @dual d = v@.
holDual :: HOLMode -> HOLMode
holDual HOLV = HOLD
holDual HOLC = HOLC
holDual HOLD = HOLV

-- | Structural permissions on 'HOLMode': @sigma(v) = sigma(c) = {W, C}@, @sigma(d) = {}@.
type HOLHasRule :: StructRule -> HOLMode -> Type
data HOLHasRule r m where
    HOLRuleV :: HOLHasRule r HOLV
    HOLRuleC :: HOLHasRule r HOLC

-- | Monotonicity of structural permissions under 'HOLGe'.
holMono :: HOLGe m n -> HOLHasRule r n -> HOLHasRule r m
holMono HOLGeRefl h = h
holMono HOLGeVC HOLRuleC = HOLRuleV
holMono HOLGeCD h = case h of {}
holMono HOLGeVD h = case h of {}

-- | Retained evaluator for 'holDual'.
holDualEval :: foreach (m :: HOLMode) -> Inspect (holDual m)
holDualEval HOLV = Reveal HOLD Refl
holDualEval HOLC = Reveal HOLC Refl
holDualEval HOLD = Reveal HOLV Refl

-- | Proof that 'holDual' is involutive.
holDualInv :: foreach (m :: HOLMode) -> holDual (holDual m) :~: m
holDualInv HOLV = Refl
holDualInv HOLC = Refl
holDualInv HOLD = Refl

-- | Proof that 'holDual' reverses 'HOLGe'.
holDualAnti :: HOLGe m n -> HOLGe (holDual n) (holDual m)
holDualAnti HOLGeRefl = HOLGeRefl
holDualAnti HOLGeVC = HOLGeCD
holDualAnti HOLGeCD = HOLGeVC
holDualAnti HOLGeVD = HOLGeVD

-- | Verified 3-mode classical HOL dual mode theory @v >= c >= d@.
holDualModeTheory :: DualModeTheory HOLMode HOLGe holDual HOLHasRule
holDualModeTheory =
    MkDualModeTheory
        { dmtBase =
            MkModeTheory
                { mtRefl = HOLGeRefl
                , mtTrans = holGeTrans
                , mtMono = holMono
                }
        , dmtDualEval = holDualEval
        , dmtDualInv = holDualInv
        , dmtDualAnti = holDualAnti
        }

-- | Constructive mode @v@ is a 'ValueMode' in 'HOLMode'.
holValueV :: ValueMode HOLGe holDual HOLHasRule HOLV
holValueV =
    MkValueMode
        { vmWeak = HOLRuleV
        , vmContr = HOLRuleV
        , vmUpper = HOLGeVD
        , vmRigid = MkRigid (\h -> case h of {})
        }

-- | Constructive mode @v@ is the unique 'ValueMode' of 'HOLMode' (Lemma 9.2).
holOnlyValueV :: foreach (m :: HOLMode) -> ValueMode HOLGe holDual HOLHasRule m -> m :~: HOLV
holOnlyValueV HOLV _ = Refl
holOnlyValueV HOLC vm = case vmRigid vm of
    MkRigid noDual -> case noDual HOLRuleC of {}
holOnlyValueV HOLD vm = case vmWeak vm of {}

-- | Constructive hypothesis mode @d@ is a 'HypMode' in 'HOLMode'.
holHypD :: HypMode HOLGe holDual HOLHasRule HOLD
holHypD = MkHypMode holValueV

-- | Constructive hypothesis mode @d@ is the unique 'HypMode' of 'HOLMode'.
holOnlyHypD :: foreach (m :: HOLMode) -> HypMode HOLGe holDual HOLHasRule m -> m :~: HOLD
holOnlyHypD HOLV (MkHypMode vm) = case vmWeak vm of {}
holOnlyHypD HOLC (MkHypMode vm) = case vmRigid vm of
    MkRigid noDual -> case noDual HOLRuleC of {}
holOnlyHypD HOLD _ = Refl

{- | Classical proposition mode @c@ has weakening on both @c@ and @dual c = c@,
triggering Lafont's structural critical pair and automatic proof irrelevance
(Lafont 1995; Hăvărneanu, December 2026, Propositions 9.4 and 9.17).
-}
holCBothWeak :: BothWeak HOLHasRule holDual HOLC
holCBothWeak = MkBothWeak HOLRuleC HOLRuleC

-- | Classical proposition mode @c@ is not a 'ValueMode'.
holCNotValue :: ValueMode HOLGe holDual HOLHasRule HOLC -> Void
holCNotValue vm = valueModeNoCriticalPair vm holCBothWeak

-- | Constructive value mode @v@ admits no structural critical pair.
holVNoCriticalPair :: BothWeak HOLHasRule holDual HOLV -> Void
holVNoCriticalPair = valueModeNoCriticalPair holValueV

-- | Only hypothesis mode @d@ is pairwise compatible with value mode @v@.
holVCompatOnlyD :: foreach (m :: HOLMode) -> Compat HOLGe holDual HOLV m -> m :~: HOLD
holVCompatOnlyD HOLV (MkCompat g) = case g of {}
holVCompatOnlyD HOLC (MkCompat g) = case g of {}
holVCompatOnlyD HOLD _ = Refl

-- | Two value conclusions at @v@ are never compatible (single-conclusion shape).
holVIncompatV :: Compat HOLGe holDual HOLV HOLV -> Void
holVIncompatV (MkCompat g) = case g of {}

-- | A value conclusion at @v@ is never compatible with a classical @c@-occurrence.
holVIncompatC :: Compat HOLGe holDual HOLV HOLC -> Void
holVIncompatC (MkCompat g) = case g of {}

-- | No downward shift exists from classical @c@ to constructive values @v@ (blocks large elimination).
holNotCGeV :: HOLGe HOLC HOLV -> Void
holNotCGeV g = case g of {}

{- | Definition 9.7(2) indexing witness: @v >= c@ and @v >= dual c@, allowing
constructive @v@-values to index classical @c@-predicates @forall (x : A_v). P_c(x)@.
-}
holDef97IndexOk :: (HOLGe HOLV HOLC, HOLGe HOLV (holDual HOLC))
holDef97IndexOk = (HOLGeVC, HOLGeVC)

-- | Classical conclusions at @c@ are compatible with constructive hypotheses at @d@.
holCompatCD :: Compat HOLGe holDual HOLC HOLD
holCompatCD = MkCompat HOLGeCD

-- | Multiple classical conclusions at @c@ are pairwise compatible (multi-conclusion @LK@).
holCompatCC :: Compat HOLGe holDual HOLC HOLC
holCompatCC = MkCompat HOLGeRefl

-- | Faithful embedding of single-mode classical @LK@ into 'HOLMode' at @HOLC@.
holLKEmbed :: LKMode -> HOLMode
holLKEmbed ModeK = HOLC

-- | Proof that 'holLKEmbed' commutes with duality.
holLKEmbedDual :: foreach (m :: LKMode) -> holLKEmbed (lkDual m) :~: holDual (holLKEmbed m)
holLKEmbedDual ModeK = Refl

-- | Vacuous value-mode preservation for 'holLKEmbed' (since @LK@ has no value modes).
holLKEmbedValue ::
    foreach (m :: LKMode) ->
    ValueMode LKGe lkDual LKHasRule m ->
    ValueMode HOLGe holDual HOLHasRule (holLKEmbed m)
holLKEmbedValue ModeK vm = case vmRigid vm of
    MkRigid noDual -> case noDual LKHasRuleAll of {}

-- | 'DualModeHom' embedding single-mode classical @LK@ into @HOLMode@ at @c@.
holLKEmbedHom :: DualModeHom LKGe lkDual LKHasRule HOLGe holDual HOLHasRule holLKEmbed
holLKEmbedHom =
    MkDualModeHom
        { homGe = \LKGeRefl -> HOLGeRefl
        , homDual = holLKEmbedDual
        , homHasRule = \LKHasRuleAll -> HOLRuleC
        , homValue = holLKEmbedValue
        }

-- ---------------------------------------------------------------------------
-- 1b. Lafont critical-pair proof irrelevance (Propositions 9.4 and 9.17)
-- ---------------------------------------------------------------------------

{- | Sequent proof trees at mode @m@ with atomic proof generators ('SPAxiom'),
right weakening ('SPWeakenR', requiring @hasRule SRWeak m@), left weakening
('SPWeakenL', requiring @hasRule SRWeak (dual m)@), and cut ('SPCut').
-}
type SeqProof ::
    forall {mode :: Type}.
    (StructRule -> mode -> Type) ->
    (mode %Unmatchable -> mode) ->
    mode ->
    Type ->
    Type
data SeqProof hasRule dual m a where
    SPAxiom :: a -> SeqProof hasRule dual m a
    SPWeakenR :: hasRule SRWeak m -> SeqProof hasRule dual m a -> SeqProof hasRule dual m a
    SPWeakenL :: hasRule SRWeak (dual m) -> SeqProof hasRule dual m a -> SeqProof hasRule dual m a
    SPCut :: SeqProof hasRule dual m a -> SeqProof hasRule dual m a -> SeqProof hasRule dual m a

{- | One-step cut reduction on 'SeqProof': cutting a right-weakened derivation
eliminates the right branch ('CSCutWeakenR'), and cutting against a
left-weakened derivation eliminates the left branch ('CSCutWeakenL').
-}
type CutStep ::
    forall {mode :: Type} {hasRule :: StructRule -> mode -> Type} {dual :: mode %Unmatchable -> mode} {m :: mode} {a :: Type}.
    SeqProof hasRule dual m a ->
    SeqProof hasRule dual m a ->
    Type
data CutStep d1 d2 where
    CSCutWeakenR ::
        forall {mode :: Type} {hasRule :: StructRule -> mode -> Type} {dual :: mode %Unmatchable -> mode} {m :: mode} {a :: Type} {w :: hasRule SRWeak m} {d1 :: SeqProof hasRule dual m a} {d2 :: SeqProof hasRule dual m a}.
        CutStep (SPCut (SPWeakenR w d1) d2) d1
    CSCutWeakenL ::
        forall {mode :: Type} {hasRule :: StructRule -> mode -> Type} {dual :: mode %Unmatchable -> mode} {m :: mode} {a :: Type} {w :: hasRule SRWeak (dual m)} {d1 :: SeqProof hasRule dual m a} {d2 :: SeqProof hasRule dual m a}.
        CutStep (SPCut d1 (SPWeakenL w d2)) d2

-- | Symmetric-transitive conversion closure generated by 'CutStep'.
type ProofEquiv ::
    forall {mode :: Type} {hasRule :: StructRule -> mode -> Type} {dual :: mode %Unmatchable -> mode} {m :: mode} {a :: Type}.
    SeqProof hasRule dual m a ->
    SeqProof hasRule dual m a ->
    Type
data ProofEquiv d1 d2 where
    PERefl :: ProofEquiv d d
    PEStepFwd :: CutStep d1 d2 -> ProofEquiv d1 d2
    PEStepBwd :: CutStep d2 d1 -> ProofEquiv d1 d2
    PETrans :: ProofEquiv d1 d2 -> ProofEquiv d2 d3 -> ProofEquiv d1 d3

{- | Lafont's critical-pair proof irrelevance theorem (Lafont 1995, Appendix B;
Aram Hăvărneanu, Adjoint Logic, manuscript, December 2026, Propositions 9.4
and 9.17): at any mode @m@ admitting weakening on both sides ('BothWeak'),
any two derivations @d1@ and @d2@ are proof-equivalent via the single
intermediate cut @SPCut (SPWeakenR wR d1) (SPWeakenL wL d2)@.
-}
lafontCriticalPairIrrel ::
    forall {mode :: Type} {hasRule :: StructRule -> mode -> Type} {dual :: mode %Unmatchable -> mode} {m :: mode} {a :: Type}.
    foreach (bw :: BothWeak hasRule dual m) (d1 :: SeqProof hasRule dual m a) (d2 :: SeqProof hasRule dual m a) ->
    ProofEquiv d1 d2
lafontCriticalPairIrrel (MkBothWeak wR wL) d1 d2 =
    PETrans
        (PEStepBwd (CSCutWeakenR :: CutStep (SPCut (SPWeakenR wR d1) (SPWeakenL wL d2)) d1))
        (PEStepFwd (CSCutWeakenL :: CutStep (SPCut (SPWeakenR wR d1) (SPWeakenL wL d2)) d2))

-- | Proof irrelevance at classical mode @HOLC@ instantiated via 'holCBothWeak'.
holCProofIrrel ::
    forall {a :: Type}.
    foreach (d1 :: SeqProof HOLHasRule holDual HOLC a) (d2 :: SeqProof HOLHasRule holDual HOLC a) ->
    ProofEquiv d1 d2
holCProofIrrel = lafontCriticalPairIrrel holCBothWeak

{- | Constructive value mode @HOLV@ lacks dual weakening, so 'SPWeakenL' and
Lafont's critical pair cannot be formed at @HOLV@.
-}
holVNoWeakenL :: HOLHasRule SRWeak (holDual HOLV) -> Void
holVNoWeakenL h = case h of {}

-- ---------------------------------------------------------------------------
-- 2. Classical LEM, conservative Hilbert epsilon_c, and HOLV non-degeneracy
-- ---------------------------------------------------------------------------

-- | Constructive disjoint sum used inside classical double-negation propositions.
type SumP :: Type -> Type -> Type
data SumP a b where
    InLP :: a -> SumP a b
    InRP :: b -> SumP a b

-- | Constructive dependent existential witness used inside classical propositions.
type ExP :: forall (a :: Type) -> (a -> Type) -> Type
data ExP a p where
    MkExP :: forall {a :: Type} {p :: a -> Type}. foreach (x :: a) -> p x -> ExP a p

{- | Classical proposition at mode @HOLC@ realized by double-negation semantics
@((p -> Void) -> Void)@.
-}
type ClassicalProp :: Type -> Type
data ClassicalProp p where
    MkClassicalProp :: ((p -> Void) -> Void) -> ClassicalProp p

-- | Embed any constructive witness into a classical proposition at @HOLC@.
classicalIntro :: p -> ClassicalProp p
classicalIntro x = MkClassicalProp (\k -> k x)

-- | Monadic composition of classical propositions at @HOLC@.
classicalBind :: ClassicalProp p -> (p -> ClassicalProp q) -> ClassicalProp q
classicalBind (MkClassicalProp mp) f =
    MkClassicalProp (\nq -> mp (\x -> case f x of MkClassicalProp mq -> mq nq))

-- | Classical double-negation elimination at @HOLC@.
classicalDNE :: ((ClassicalProp p -> Void) -> Void) -> ClassicalProp p
classicalDNE k = MkClassicalProp (\np -> k (\(MkClassicalProp nn) -> nn np))

-- | Classical Law of Excluded Middle at @HOLC@.
classicalLEM :: ClassicalProp (SumP p (p -> Void))
classicalLEM = MkClassicalProp (\k -> k (InRP (\x -> k (InLP x))))

-- | Classical Peirce's law at @HOLC@.
classicalPeirce :: forall (p :: Type) (q :: Type). ClassicalProp (((p -> q) -> p) -> p)
classicalPeirce =
    MkClassicalProp
        ( \k ->
            let pToQ :: p -> q
                pToQ x = case k (\_ -> x) of {}
             in k (\f -> f pToQ)
        )

-- | Witness for the Drinker implication @(exists y. p y) -> p x@ at element @x@.
type DrinkerWit :: forall (a :: Type) -> (a -> Type) -> a -> Type
data DrinkerWit a p x where
    MkDrinkerWit :: (ExP a p -> p x) -> DrinkerWit a p x

-- | Classical Drinker formula at @HOLC@ over any inhabited @HOLV@ domain @a@.
classicalDrinker :: forall (a :: Type) (p :: a -> Type). foreach (a0 :: a) -> ClassicalProp (ExP a (DrinkerWit a p))
classicalDrinker a0 =
    MkClassicalProp
        ( \k ->
            let notEx :: ExP a p -> Void
                notEx (MkExP x px) = k (MkExP x (MkDrinkerWit (\_ -> px)))
             in k (MkExP a0 (MkDrinkerWit (\ex -> case notEx ex of {})))
        )

{- | Conservativity of Hilbert's @epsilon_c@ choice specification at @HOLC@
(Hilbert and Bernays 1939): any classical conclusion @ClassicalProp r@
derivable from a Hilbert witness @e@ satisfying @(exists x. p x) -> p e@ over
an inhabited domain @a@ is already derivable without @epsilon_c@.
-}
classicalEpsConservative ::
    forall (a :: Type) (p :: a -> Type) (r :: Type).
    foreach (a0 :: a) ->
    (foreach (e :: a) -> (ExP a p -> p e) -> ClassicalProp r) ->
    ClassicalProp r
classicalEpsConservative a0 useEps =
    classicalBind (classicalDrinker @a @p a0) (\(MkExP e (MkDrinkerWit spec)) -> useEps e spec)

{- | Boxed upward shift @up^v_c P_c@ landing in the constructive value mode
@HOLV@ (admissible because @HOLV >= HOLC@).
-}
type HOLBox :: Type -> Type
data HOLBox p where
    MkHOLBox :: ClassicalProp p -> HOLBox p

-- | Introduction of the upward shift @up^v_c@ into @HOLV@.
holBoxIntro :: ClassicalProp p -> HOLBox p
holBoxIntro = MkHOLBox

-- | Elimination of @up^v_c@ back into classical mode @HOLC@.
holBoxElim :: HOLBox p -> (ClassicalProp p -> ClassicalProp q) -> ClassicalProp q
holBoxElim (MkHOLBox cp) f = f cp

-- | Semantic @HOLV@ boolean value in the 2-valued HOL non-degeneracy model.
data HOLSemBool
    = SemFalse
    | SemTrue
    deriving (Eq, Show)

-- | Semantic @HOLC@ proposition truth value in the 2-valued Boolean model.
data HOLSemProp
    = PropFalse
    | PropTrue
    deriving (Eq, Show)

{- | Semantic @HOLV@ interpretation of @up^v_c P_c@: an opaque singleton token
carrying zero classical branch choice into @HOLV@.
-}
data HOLSemBox (p :: HOLSemProp) where
    MkHOLSemBox :: HOLSemBox PropTrue

-- | Classical negation in the 2-valued @HOLC@ model.
holSemNeg :: HOLSemProp -> HOLSemProp
holSemNeg PropFalse = PropTrue
holSemNeg PropTrue = PropFalse

-- | Classical disjunction in the 2-valued @HOLC@ model.
holSemOr :: HOLSemProp -> HOLSemProp -> HOLSemProp
holSemOr PropTrue _ = PropTrue
holSemOr PropFalse q = q

-- | Classical implication in the 2-valued @HOLC@ model.
holSemImp :: HOLSemProp -> HOLSemProp -> HOLSemProp
holSemImp PropFalse _ = PropTrue
holSemImp PropTrue q = q

-- | Semantic equality predicate on @HOLV@ booleans in the 2-valued model.
holSemBoolEq :: HOLSemBool -> HOLSemBool -> HOLSemProp
holSemBoolEq SemFalse SemFalse = PropTrue
holSemBoolEq SemTrue SemTrue = PropTrue
holSemBoolEq SemFalse SemTrue = PropFalse
holSemBoolEq SemTrue SemFalse = PropFalse

-- | Reflexivity of 'holSemBoolEq'.
holSemBoolEqRefl :: foreach (b :: HOLSemBool) -> holSemBoolEq b b :~: PropTrue
holSemBoolEqRefl SemFalse = Refl
holSemBoolEqRefl SemTrue = Refl

-- | Excluded middle holds identically in the 2-valued @HOLC@ model.
holSemLEM :: foreach (p :: HOLSemProp) -> holSemOr p (holSemNeg p) :~: PropTrue
holSemLEM PropFalse = Refl
holSemLEM PropTrue = Refl

-- | Double-negation elimination holds identically in the 2-valued @HOLC@ model.
holSemDNE :: foreach (p :: HOLSemProp) -> holSemNeg (holSemNeg p) :~: p
holSemDNE PropFalse = Refl
holSemDNE PropTrue = Refl

-- | Classical Hilbert @epsilon_c@ choice function on 'HOLSemBool' in the 2-valued model.
holSemEps :: (HOLSemBool -> HOLSemProp) -> HOLSemBool
holSemEps predF = case predF SemTrue of
    PropTrue -> SemTrue
    PropFalse -> SemFalse

-- | Box introduction in the 2-valued model embeds true @HOLC@ propositions into @HOLV@.
holSemBoxIntro :: foreach (p :: HOLSemProp) -> p :~: PropTrue -> HOLSemBox p
holSemBoxIntro PropTrue Refl = MkHOLSemBox

-- | Semantic proof irrelevance: any two elements of 'HOLSemBox' are propositionally equal.
holSemBoxIrrel :: foreach (b1 :: HOLSemBox p) (b2 :: HOLSemBox p) -> b1 :~: b2
holSemBoxIrrel MkHOLSemBox MkHOLSemBox = Refl

-- | Closed constructive boolean expressions at mode @HOLV@.
data HOLVBoolExpr
    = HVBTrue
    | HVBFalse
    | HVBIf HOLVBoolExpr HOLVBoolExpr HOLVBoolExpr
    deriving (Eq, Show)

-- | First-order predicates over @HOLV@ booleans for Hilbert's @epsilon_c@.
data HOLBoolPred
    = HBPFalse
    | HBPTrue
    | HBPIsTrue
    | HBPIsFalse
    | HBPNeg HOLBoolPred
    | HBPOr HOLBoolPred HOLBoolPred
    deriving (Eq, Show)

{- | Classical formulas at mode @HOLC@ indexed by @HOLV@ boolean expressions
(Definition 9.7(2) cross-mode indexing @v >= c, v >= dual c@).
-}
data HOLCForm
    = HCBot
    | HCTop
    | HCEqBool HOLVBoolExpr HOLVBoolExpr
    | HCNeg HOLCForm
    | HCOr HOLCForm HOLCForm
    | HCImp HOLCForm HOLCForm
    | HCExistsBool HOLBoolPred
    | HCEpsApp HOLBoolPred
    deriving (Eq, Show)

-- | Types of the 3-mode syntactic calculus 'HOLCalc'.
data HOLTy
    = HTBool
    | HTBox HOLCForm
    | HTProp HOLCForm
    deriving (Eq, Show)

-- | Conditional branch on 'HOLSemBool' (non-recursive helper for 'evalHOLVBool').
holSemIf :: HOLSemBool -> HOLSemBool -> HOLSemBool -> HOLSemBool
holSemIf SemTrue t _ = t
holSemIf SemFalse _ e = e

-- | Evaluate a closed @HOLV@ boolean expression in the 2-valued semantic model.
evalHOLVBool :: HOLVBoolExpr -> HOLSemBool
evalHOLVBool HVBTrue = SemTrue
evalHOLVBool HVBFalse = SemFalse
evalHOLVBool (HVBIf c t e) = holSemIf (evalHOLVBool c) (evalHOLVBool t) (evalHOLVBool e)

-- | Apply a syntactic 'HOLBoolPred' to a @HOLV@ boolean expression.
holApplyPred :: HOLBoolPred -> HOLVBoolExpr -> HOLCForm
holApplyPred HBPFalse _ = HCBot
holApplyPred HBPTrue _ = HCTop
holApplyPred HBPIsTrue e = HCEqBool e HVBTrue
holApplyPred HBPIsFalse e = HCEqBool e HVBFalse
holApplyPred (HBPNeg pr) e = HCNeg (holApplyPred pr e)
holApplyPred (HBPOr pr1 pr2) e = HCOr (holApplyPred pr1 e) (holApplyPred pr2 e)

-- | Evaluate a syntactic 'HOLBoolPred' at a semantic 'HOLSemBool'.
evalHOLBoolPred :: HOLBoolPred -> HOLSemBool -> HOLSemProp
evalHOLBoolPred HBPFalse _ = PropFalse
evalHOLBoolPred HBPTrue _ = PropTrue
evalHOLBoolPred HBPIsTrue b = holSemBoolEq b SemTrue
evalHOLBoolPred HBPIsFalse b = holSemBoolEq b SemFalse
evalHOLBoolPred (HBPNeg pr) b = holSemNeg (evalHOLBoolPred pr b)
evalHOLBoolPred (HBPOr pr1 pr2) b = holSemOr (evalHOLBoolPred pr1 b) (evalHOLBoolPred pr2 b)

-- | Non-recursive selector step for 'holSemEpsPred'.
holSemEpsChoice :: HOLSemProp -> HOLSemBool
holSemEpsChoice PropTrue = SemTrue
holSemEpsChoice PropFalse = SemFalse

-- | First-order semantic Hilbert @epsilon_c@ selector for syntactic 'HOLBoolPred'.
holSemEpsPred :: HOLBoolPred -> HOLSemBool
holSemEpsPred pr = holSemEpsChoice (evalHOLBoolPred pr SemTrue)

-- | Retained view helper for 'evalHOLBoolPred'.
inspectEvalBoolPred :: foreach (pr :: HOLBoolPred) (b :: HOLSemBool) -> Inspect (evalHOLBoolPred pr b)
inspectEvalBoolPred pr b = Reveal (evalHOLBoolPred pr b) Refl

-- | Evaluate a classical @HOLC@ formula in the 2-valued Boolean model.
evalHOLCForm :: HOLCForm -> HOLSemProp
evalHOLCForm HCBot = PropFalse
evalHOLCForm HCTop = PropTrue
evalHOLCForm (HCEqBool e1 e2) = holSemBoolEq (evalHOLVBool e1) (evalHOLVBool e2)
evalHOLCForm (HCNeg p) = holSemNeg (evalHOLCForm p)
evalHOLCForm (HCOr p q) = holSemOr (evalHOLCForm p) (evalHOLCForm q)
evalHOLCForm (HCImp p q) = holSemImp (evalHOLCForm p) (evalHOLCForm q)
evalHOLCForm (HCExistsBool pr) = holSemOr (evalHOLBoolPred pr SemTrue) (evalHOLBoolPred pr SemFalse)
evalHOLCForm (HCEpsApp pr) = evalHOLBoolPred pr (holSemEpsPred pr)

-- | Agreement between syntactic 'holApplyPred' and semantic 'evalHOLBoolPred'.
evalHolApplyPred ::
    foreach (pr :: HOLBoolPred) (e :: HOLVBoolExpr) ->
    evalHOLCForm (holApplyPred pr e) :~: evalHOLBoolPred pr (evalHOLVBool e)
evalHolApplyPred HBPFalse _ = Refl
evalHolApplyPred HBPTrue _ = Refl
evalHolApplyPred HBPIsTrue _ = Refl
evalHolApplyPred HBPIsFalse _ = Refl
evalHolApplyPred (HBPNeg pr) e = case evalHolApplyPred pr e of
    Refl -> Refl
evalHolApplyPred (HBPOr pr1 pr2) e = case evalHolApplyPred pr1 e of
    Refl -> case evalHolApplyPred pr2 e of
        Refl -> Refl

-- | Semantic validity of Hilbert's @epsilon_c@ axiom @(exists x. P x) -> P (eps P)@.
holSemEpsAxiomSound ::
    foreach (pr :: HOLBoolPred) ->
    holSemImp (holSemOr (evalHOLBoolPred pr SemTrue) (evalHOLBoolPred pr SemFalse)) (evalHOLBoolPred pr (holSemEpsPred pr)) :~: PropTrue
holSemEpsAxiomSound pr = case inspectEvalBoolPred pr SemTrue of
    Reveal bT Refl -> case bT of
        PropTrue -> Refl
        PropFalse -> case inspectEvalBoolPred pr SemFalse of
            Reveal bF Refl -> case bF of
                PropFalse -> Refl
                PropTrue -> Refl

-- | Semantic validity of classical K axiom.
holSemKSound :: foreach (a :: HOLSemProp) (b :: HOLSemProp) -> holSemImp a (holSemImp b a) :~: PropTrue
holSemKSound PropFalse _ = Refl
holSemKSound PropTrue PropFalse = Refl
holSemKSound PropTrue PropTrue = Refl

-- | Semantic validity of classical S axiom.
holSemSSound ::
    foreach (a :: HOLSemProp) (b :: HOLSemProp) (c :: HOLSemProp) ->
    holSemImp (holSemImp a (holSemImp b c)) (holSemImp (holSemImp a b) (holSemImp a c)) :~: PropTrue
holSemSSound PropFalse _ _ = Refl
holSemSSound PropTrue PropFalse _ = Refl
holSemSSound PropTrue PropTrue PropFalse = Refl
holSemSSound PropTrue PropTrue PropTrue = Refl

-- | Semantic validity of negation forward equivalence @~p -> (p -> bot)@.
holSemNegFwdSound :: foreach (a :: HOLSemProp) -> holSemImp (holSemNeg a) (holSemImp a PropFalse) :~: PropTrue
holSemNegFwdSound PropFalse = Refl
holSemNegFwdSound PropTrue = Refl

-- | Semantic validity of negation backward equivalence @(p -> bot) -> ~p@.
holSemNegBwdSound :: foreach (a :: HOLSemProp) -> holSemImp (holSemImp a PropFalse) (holSemNeg a) :~: PropTrue
holSemNegBwdSound PropFalse = Refl
holSemNegBwdSound PropTrue = Refl

-- | Semantic validity of existential introduction @P(e) -> exists x. P(x)@.
holSemExIntroSound ::
    foreach (pr :: HOLBoolPred) (b :: HOLSemBool) ->
    holSemImp (evalHOLBoolPred pr b) (holSemOr (evalHOLBoolPred pr SemTrue) (evalHOLBoolPred pr SemFalse)) :~: PropTrue
holSemExIntroSound pr SemTrue = case inspectEvalBoolPred pr SemTrue of
    Reveal bT Refl -> case bT of
        PropFalse -> Refl
        PropTrue -> Refl
holSemExIntroSound pr SemFalse = case inspectEvalBoolPred pr SemTrue of
    Reveal bT Refl -> case bT of
        PropTrue -> case inspectEvalBoolPred pr SemFalse of
            Reveal bF Refl -> case bF of
                PropFalse -> Refl
                PropTrue -> Refl
        PropFalse -> case inspectEvalBoolPred pr SemFalse of
            Reveal bF Refl -> case bF of
                PropFalse -> Refl
                PropTrue -> Refl

{- | First-order, strictly positive 3-mode syntactic calculus combining
constructive @HOLV@ booleans and upward-shifted boxes ('HVBoolTerm', 'HVIf',
'HVBox') with full classical @HOLC@ logic ('HCLem', 'HCDne', 'HCEpsAxiom',
'HCEqRefl', 'HCUnbox', Hilbert 'HCImpK'/'HCImpS'/'HCModusPonens'). Crucially,
no constructor eliminates 'HOLC' into @HOLV@ booleans (zero Herbelin collapse).
-}
type HOLCalc :: HOLMode -> HOLTy -> Type
data HOLCalc m t where
    HVBoolTerm :: HOLVBoolExpr -> HOLCalc HOLV HTBool
    HVIf :: HOLCalc HOLV HTBool -> HOLCalc HOLV t -> HOLCalc HOLV t -> HOLCalc HOLV t
    HVBox :: foreach (p :: HOLCForm) -> HOLCalc HOLC (HTProp p) -> HOLCalc HOLV (HTBox p)
    HCUnbox :: HOLCalc HOLV (HTBox p) -> HOLCalc HOLC (HTProp p)
    HCTopIntro :: HOLCalc HOLC (HTProp HCTop)
    HCBotElim :: HOLCalc HOLC (HTProp HCBot) -> HOLCalc HOLC (HTProp q)
    HCEqRefl :: foreach (e :: HOLVBoolExpr) -> HOLCalc HOLC (HTProp (HCEqBool e e))
    HCLem :: foreach (p :: HOLCForm) -> HOLCalc HOLC (HTProp (HCOr p (HCNeg p)))
    HCDne :: foreach (p :: HOLCForm) -> HOLCalc HOLC (HTProp (HCNeg (HCNeg p))) -> HOLCalc HOLC (HTProp p)
    HCEpsAxiom :: foreach (pr :: HOLBoolPred) -> HOLCalc HOLC (HTProp (HCImp (HCExistsBool pr) (HCEpsApp pr)))
    HCImpK :: foreach (p :: HOLCForm) (q :: HOLCForm) -> HOLCalc HOLC (HTProp (HCImp p (HCImp q p)))
    HCImpS ::
        foreach (p :: HOLCForm) (q :: HOLCForm) (r :: HOLCForm) ->
        HOLCalc HOLC (HTProp (HCImp (HCImp p (HCImp q r)) (HCImp (HCImp p q) (HCImp p r))))
    HCModusPonens ::
        foreach (p :: HOLCForm) (q :: HOLCForm) ->
        HOLCalc HOLC (HTProp (HCImp p q)) ->
        HOLCalc HOLC (HTProp p) ->
        HOLCalc HOLC (HTProp q)
    HCOrIntroL :: foreach (p :: HOLCForm) (q :: HOLCForm) -> HOLCalc HOLC (HTProp p) -> HOLCalc HOLC (HTProp (HCOr p q))
    HCOrIntroR :: foreach (p :: HOLCForm) (q :: HOLCForm) -> HOLCalc HOLC (HTProp q) -> HOLCalc HOLC (HTProp (HCOr p q))
    HCOrElim ::
        foreach (p :: HOLCForm) (q :: HOLCForm) (r :: HOLCForm) ->
        HOLCalc HOLC (HTProp (HCOr p q)) ->
        HOLCalc HOLC (HTProp (HCImp p r)) ->
        HOLCalc HOLC (HTProp (HCImp q r)) ->
        HOLCalc HOLC (HTProp r)
    HCNegDefFwd :: foreach (p :: HOLCForm) -> HOLCalc HOLC (HTProp (HCImp (HCNeg p) (HCImp p HCBot)))
    HCNegDefBwd :: foreach (p :: HOLCForm) -> HOLCalc HOLC (HTProp (HCImp (HCImp p HCBot) (HCNeg p)))
    HCExIntro ::
        foreach (pr :: HOLBoolPred) (e :: HOLVBoolExpr) ->
        HOLCalc HOLC (HTProp (HCImp (holApplyPred pr e) (HCExistsBool pr)))

-- | Phase separation for @HOLV@ booleans: every @HOLV@ boolean term is free of @HOLC@ proofs.
extractHOLVBool :: HOLCalc HOLV HTBool -> HOLVBoolExpr
extractHOLVBool (HVBoolTerm e) = e
extractHOLVBool (HVIf c t e) = HVBIf (extractHOLVBool c) (extractHOLVBool t) (extractHOLVBool e)

-- | Semantic domain family for the 'HOLCalc' soundness interpreter.
type HOLSemVal :: HOLMode -> HOLTy -> Type
type family HOLSemVal m t where
    HOLSemVal HOLV HTBool = HOLSemBool
    HOLSemVal HOLV (HTBox p) = HOLSemBox (evalHOLCForm p)
    HOLSemVal HOLC (HTProp p) = evalHOLCForm p :~: PropTrue
    HOLSemVal _ _ = ()

{- | Soundness theorem for the 3-mode classical HOL calculus 'HOLCalc' with
excluded middle, double-negation elimination, Hilbert @epsilon_c@, and
@up^v_c@ boxing/unboxing.
-}
holSoundness :: HOLCalc m t -> HOLSemVal m t
holSoundness (HVBoolTerm e) = evalHOLVBool e
holSoundness (HVIf c t e) = case holSoundness c of
    SemTrue -> holSoundness t
    SemFalse -> holSoundness e
holSoundness (HVBox p d) = holSemBoxIntro (evalHOLCForm p) (holSoundness d)
holSoundness (HCUnbox bx) = case holSoundness bx of
    MkHOLSemBox -> Refl
holSoundness HCTopIntro = Refl
holSoundness (HCBotElim d) = case holSoundness d of {}
holSoundness (HCEqRefl e) = holSemBoolEqRefl (evalHOLVBool e)
holSoundness (HCLem p) = holSemLEM (evalHOLCForm p)
holSoundness (HCDne p d) = case holSoundness d of
    eq -> case holSemDNE (evalHOLCForm p) of
        Refl -> eq
holSoundness (HCEpsAxiom pr) = holSemEpsAxiomSound pr
holSoundness (HCImpK p q) = holSemKSound (evalHOLCForm p) (evalHOLCForm q)
holSoundness (HCImpS p q r) = holSemSSound (evalHOLCForm p) (evalHOLCForm q) (evalHOLCForm r)
holSoundness (HCModusPonens p q df dx) = case holSoundness dx of
    Refl -> case holSoundness df of
        eq -> case inspect evalHOLCForm p of
            Reveal vp Refl -> case vp of
                PropTrue -> case inspect evalHOLCForm q of
                    Reveal vq Refl -> case vq of
                        PropTrue -> Refl
                        PropFalse -> case eq of {}
holSoundness (HCOrIntroL p _ dp) = case holSoundness dp of
    Refl -> case inspect evalHOLCForm p of
        Reveal vp Refl -> case vp of
            PropTrue -> Refl
holSoundness (HCOrIntroR p q dq) = case holSoundness dq of
    Refl -> case inspect evalHOLCForm p of
        Reveal vp Refl -> case vp of
            PropTrue -> Refl
            PropFalse -> case inspect evalHOLCForm q of
                Reveal vq Refl -> case vq of
                    PropTrue -> Refl
holSoundness (HCOrElim p q r dor dpr dqr) = case inspect evalHOLCForm p of
    Reveal vp Refl -> case vp of
        PropTrue -> case holSoundness dpr of
            eq -> case inspect evalHOLCForm r of
                Reveal vr Refl -> case vr of
                    PropTrue -> Refl
                    PropFalse -> case eq of {}
        PropFalse -> case inspect evalHOLCForm q of
            Reveal vq Refl -> case vq of
                PropTrue -> case holSoundness dqr of
                    eq -> case inspect evalHOLCForm r of
                        Reveal vr Refl -> case vr of
                            PropTrue -> Refl
                            PropFalse -> case eq of {}
                PropFalse -> case holSoundness dor of {}
holSoundness (HCNegDefFwd p) = holSemNegFwdSound (evalHOLCForm p)
holSoundness (HCNegDefBwd p) = holSemNegBwdSound (evalHOLCForm p)
holSoundness (HCExIntro pr e) = case evalHolApplyPred pr e of
    Refl -> holSemExIntroSound pr (evalHOLVBool e)

{- | Syntactic consistency of 'HOLCalc': no proof in @HOLC@ (with LEM, DNE,
Hilbert @epsilon_c@, and @up^v_c@ boxing) derives 'HCBot'.
-}
holCalcConsistent :: HOLCalc HOLC (HTProp HCBot) -> Void
holCalcConsistent d = case holSoundness d of {}

{- | Zero Herbelin collapse (Herbelin 2005; contrast
"Data.Logic.Adjoint.Herbelin.Dependent"): even with classical @LEM@, @DNE@,
Hilbert @epsilon_c@, and boxed classical proofs 'HVBox' at @HOLV@, no
derivation in 'HOLCalc' equates @HVBTrue@ and @HVBFalse@.
-}
holNoHerbelinCollapse :: HOLCalc HOLC (HTProp (HCEqBool HVBTrue HVBFalse)) -> Void
holNoHerbelinCollapse d = case holSoundness d of {}

-- | Constructive @HOLV@ booleans evaluate to distinct semantic values (@SemTrue /= SemFalse@).
holVNonDegenerate :: evalHOLVBool HVBTrue :~: evalHOLVBool HVBFalse -> Void
holVNonDegenerate eq = case eq of {}

{- | Non-degeneracy of @HOLV@ even in the presence of a boxed classical @LEM@
witness in @HOLV@: 'HOLCalc' still cannot equate @HVBTrue@ and @HVBFalse@.
-}
holModelNonDegenerate ::
    HOLCalc HOLV (HTBox (HCOr HCBot (HCNeg HCBot))) ->
    HOLCalc HOLC (HTProp (HCEqBool HVBTrue HVBFalse)) ->
    Void
holModelNonDegenerate bx eqProof = case holSoundness bx of
    MkHOLSemBox -> holNoHerbelinCollapse eqProof

-- ---------------------------------------------------------------------------
-- 3. Mode sensitivity of Hilbert epsilon (Proposition 9.31)
-- ---------------------------------------------------------------------------

-- | Flag selecting whether Hilbert's @epsilon@ term and rule are present.
data EpsFlag
    = NoEps
    | WithEps
    deriving (Eq, Show)

{- | First-order terms over an infinitely inhabited constant domain ('LTConst')
with de Bruijn variables ('LTVar') and Hilbert's @epsilon x. P(x)@ ('LTEps').
-}
data LinTerm
    = LTVar Nat
    | LTConst Nat
    | LTEps
    deriving (Eq, Show)

-- | Shift a de Bruijn variable index at cutoff @k@.
shiftLinVar :: Nat -> Nat -> Nat
shiftLinVar Zero n = Succ n
shiftLinVar (Succ _) Zero = Zero
shiftLinVar (Succ k) (Succ n) = Succ (shiftLinVar k n)

-- | Shift de Bruijn variables in a 'LinTerm' at cutoff @k@.
shiftLinTerm :: Nat -> LinTerm -> LinTerm
shiftLinTerm _ (LTConst c) = LTConst c
shiftLinTerm _ LTEps = LTEps
shiftLinTerm k (LTVar n) = LTVar (shiftLinVar k n)

-- | Substitute term @u@ for variable @k@ in a 'LinTerm'.
substLinTerm :: Nat -> LinTerm -> LinTerm -> LinTerm
substLinTerm _ _ (LTConst c) = LTConst c
substLinTerm _ _ LTEps = LTEps
substLinTerm Zero u (LTVar Zero) = u
substLinTerm Zero _ (LTVar (Succ n)) = LTVar n
substLinTerm (Succ _) _ (LTVar Zero) = LTVar Zero
substLinTerm (Succ k) u (LTVar (Succ n)) = shiftLinTerm Zero (substLinTerm k u (LTVar n))

-- | First-order one-sided linear formulas at a rigid mode @sigma(m) = sigma(dual m) = {}@.
data LinForm
    = LFAtom LinTerm
    | LFNegAtom LinTerm
    | LFPar LinForm LinForm
    | LFExists LinForm
    | LFForall LinForm
    deriving (Eq, Show)

-- | Shift de Bruijn variables in a 'LinForm' at cutoff @k@.
shiftLinForm :: Nat -> LinForm -> LinForm
shiftLinForm k (LFAtom t) = LFAtom (shiftLinTerm k t)
shiftLinForm k (LFNegAtom t) = LFNegAtom (shiftLinTerm k t)
shiftLinForm k (LFPar a b) = LFPar (shiftLinForm k a) (shiftLinForm k b)
shiftLinForm k (LFExists body) = LFExists (shiftLinForm (Succ k) body)
shiftLinForm k (LFForall body) = LFForall (shiftLinForm (Succ k) body)

-- | Shift de Bruijn variables in a sequent context at cutoff @k@.
shiftLinForms :: Nat -> [LinForm] -> [LinForm]
shiftLinForms _ [] = []
shiftLinForms k (f : fs) = shiftLinForm k f : shiftLinForms k fs

-- | Substitute term @u@ for variable @k@ in a 'LinForm'.
substLinForm :: Nat -> LinTerm -> LinForm -> LinForm
substLinForm k u (LFAtom t) = LFAtom (substLinTerm k u t)
substLinForm k u (LFNegAtom t) = LFNegAtom (substLinTerm k u t)
substLinForm k u (LFPar a b) = LFPar (substLinForm k u a) (substLinForm k u b)
substLinForm k u (LFExists body) = LFExists (substLinForm (Succ k) (shiftLinTerm Zero u) body)
substLinForm k u (LFForall body) = LFForall (substLinForm (Succ k) (shiftLinTerm Zero u) body)

-- | Witness that de Bruijn index @v@ is strictly below scope depth @d@.
type FinLt :: Nat -> Nat -> Type
data FinLt v d where
    FinZero :: FinLt Zero (Succ d)
    FinSucc :: FinLt v d -> FinLt (Succ v) (Succ d)

-- | Well-scopedness of a 'LinTerm' at flag @ef@ and variable depth @d@.
type InScope :: EpsFlag -> Nat -> LinTerm -> Type
data InScope ef d t where
    ISVar :: FinLt v d -> InScope ef d (LTVar v)
    ISConst :: InScope ef d (LTConst c)
    ISEps :: InScope WithEps d LTEps

-- | Selection of one formula @x@ from a sequent list @xs@, leaving @rest@.
type Rem :: [LinForm] -> LinForm -> [LinForm] -> Type
data Rem xs x rest where
    RemHere :: Rem (x : xs) x xs
    RemThere :: Rem xs x rest -> Rem (y : xs) x (y : rest)

{- | Cut-free one-sided linear sequent calculus at a rigid mode
(@sigma(m) = sigma(dual m) = {}@, zero weakening and zero contraction),
parameterized by 'EpsFlag' to formalize Proposition 9.31
(Aram Hăvărneanu, Adjoint Logic, manuscript, December 2026).
-}
type LinSeq :: EpsFlag -> Nat -> [LinForm] -> Type
data LinSeq ef d ctx where
    LSAx ::
        Rem ctx (LFNegAtom t) (LFAtom t : '[]) ->
        LinSeq ef d ctx
    LSPar ::
        Rem ctx (LFPar a b) rest ->
        LinSeq ef d (a : b : rest) ->
        LinSeq ef d ctx
    LSForall ::
        Rem ctx (LFForall body) rest ->
        LinSeq ef (Succ d) (body : shiftLinForms Zero rest) ->
        LinSeq ef d ctx
    LSExists ::
        forall {ef :: EpsFlag} {d :: Nat} {ctx :: [LinForm]} {body :: LinForm} {rest :: [LinForm]} (t :: LinTerm).
        Rem ctx (LFExists body) rest ->
        InScope ef d t ->
        LinSeq ef d (substLinForm Zero t body : rest) ->
        LinSeq ef d ctx
    LSEps ::
        forall {d :: Nat} {ctx :: [LinForm]} {rest :: [LinForm]} (t :: LinTerm).
        Rem ctx (LFAtom LTEps) rest ->
        InScope WithEps d t ->
        LinSeq WithEps d (LFAtom t : rest) ->
        LinSeq WithEps d ctx

{- | The linear Drinker formula @exists x. ((exists y. P(y)) -o P(x))@, written
in one-sided form as @exists x. ((forall y. P(y)^perp) par P(x))@.
-}
type LinDrinker :: LinForm
type LinDrinker = LFExists (LFPar (LFForall (LFNegAtom (LTVar Zero))) (LFAtom (LTVar Zero)))

{- | Proposition 9.31 (positive direction): the linear Drinker sequent is
derivable once Hilbert's @epsilon@ rule is present.
-}
linDrinkerWithEps :: LinSeq WithEps Zero (LinDrinker : '[])
linDrinkerWithEps =
    LSExists
        @LTEps
        RemHere
        ISEps
        ( LSPar
            RemHere
            ( LSForall
                RemHere
                ( LSEps
                    @(LTVar Zero)
                    (RemThere RemHere)
                    (ISVar FinZero)
                    (LSAx (RemThere RemHere))
                )
            )
        )

{- | Proposition 9.31 (negative direction): at a rigid mode with
@sigma(m) = sigma(dual m) = {}@, the linear Drinker sequent is strictly
underivable without @epsilon@, even over an infinitely inhabited domain.
-}
linDrinkerNoEps :: LinSeq NoEps Zero (LinDrinker : '[]) -> Void
linDrinkerNoEps deriv = case deriv of
    LSAx remA -> case remA of {}
    LSPar remP _ -> case remP of
        RemThere r -> case r of {}
    LSForall remF _ -> case remF of
        RemThere r -> case r of {}
    LSExists remE inSc sub1 -> case remE of
        RemThere r -> case r of {}
        RemHere -> case inSc of
            ISVar fv -> case fv of {}
            ISConst -> case sub1 of
                LSAx remA1 -> case remA1 of {}
                LSForall remF1 _ -> case remF1 of
                    RemThere r -> case r of {}
                LSExists remE1 _ _ -> case remE1 of
                    RemThere r -> case r of {}
                LSPar remP1 sub2 -> case remP1 of
                    RemThere r -> case r of {}
                    RemHere -> case sub2 of
                        LSAx remA2 -> case remA2 of {}
                        LSPar remP2 _ -> case remP2 of
                            RemThere r -> case r of
                                RemThere r' -> case r' of {}
                        LSExists remE2 _ _ -> case remE2 of
                            RemThere r -> case r of
                                RemThere r' -> case r' of {}
                        LSForall remF2 sub3 -> case remF2 of
                            RemThere r -> case r of
                                RemThere r' -> case r' of {}
                            RemHere -> case sub3 of
                                LSAx remA3 -> case remA3 of {}
                                LSPar remP3 _ -> case remP3 of
                                    RemThere r -> case r of
                                        RemThere r' -> case r' of {}
                                LSForall remF3 _ -> case remF3 of
                                    RemThere r -> case r of
                                        RemThere r' -> case r' of {}
                                LSExists remE3 _ _ -> case remE3 of
                                    RemThere r -> case r of
                                        RemThere r' -> case r' of {}

-- ---------------------------------------------------------------------------
-- 4. Tripos-AL bridge: classical Boolean Tripos and Hyperdoctrine over Set
-- ---------------------------------------------------------------------------

-- | Double-negation unit.
dnRet :: a -> (a -> Void) -> Void
dnRet x k = k x

-- | Double-negation monadic bind.
dnBind :: ((a -> Void) -> Void) -> (a -> (b -> Void) -> Void) -> (b -> Void) -> Void
dnBind m f k = m (\x -> f x k)

-- | Double-negation entailment @phi <=_DN psi@ on classical @HOLC@ predicates over @(i, okI)@.
type DNEnt :: forall (i :: Type) -> (i -> Type) -> TPred Type i -> TPred Type i -> Type
data DNEnt i okI phi psi where
    MkDNEnt ::
        forall {i :: Type} {okI :: i -> Type} {phi :: TPred Type i} {psi :: TPred Type i}.
        (forall (x :: i). okI x -> ((phi x -> Void) -> Void) -> ((psi x -> Void) -> Void)) ->
        DNEnt i okI phi psi

-- | Truth predicate @top@ in the classical HOL tripos.
data DNTop (i :: Type) (x :: i) where
    MkDNTop :: forall {i :: Type} {x :: i}. DNTop i x

-- | Falsity predicate @bot@ in the classical HOL tripos.
data DNBot (i :: Type) (x :: i)

-- | Conjunction @phi /\ psi@ in the classical HOL tripos.
data DNMeet (i :: Type) (phi :: TPred Type i) (psi :: TPred Type i) (x :: i) where
    MkDNMeet :: forall {i :: Type} {phi :: TPred Type i} {psi :: TPred Type i} {x :: i}. phi x -> psi x -> DNMeet i phi psi x

-- | Graph relation of 'DNMeet'.
type DNMeetGraph :: forall (i :: Type) -> (i -> Type) -> TPred Type i -> TPred Type i -> TPred Type i -> Type
data DNMeetGraph i okI phi psi m where
    MkDNMeetGraph ::
        forall (i :: Type) (okI :: i -> Type) (phi :: TPred Type i) (psi :: TPred Type i).
        DNMeetGraph i okI phi psi (DNMeet i phi psi)

-- | Disjunction @phi \/ psi@ in the classical HOL tripos.
data DNJoin (i :: Type) (phi :: TPred Type i) (psi :: TPred Type i) (x :: i) where
    DNJoinL :: forall {i :: Type} {phi :: TPred Type i} {psi :: TPred Type i} {x :: i}. phi x -> DNJoin i phi psi x
    DNJoinR :: forall {i :: Type} {phi :: TPred Type i} {psi :: TPred Type i} {x :: i}. psi x -> DNJoin i phi psi x

-- | Classical implication @phi =>_c psi@ in the classical HOL tripos.
data DNImp (i :: Type) (phi :: TPred Type i) (psi :: TPred Type i) (x :: i) where
    MkDNImp ::
        forall {i :: Type} {phi :: TPred Type i} {psi :: TPred Type i} {x :: i}.
        (phi x -> (psi x -> Void) -> Void) ->
        DNImp i phi psi x

-- | Graph relation of 'DNImp'.
type DNImpGraph :: forall (i :: Type) -> (i -> Type) -> TPred Type i -> TPred Type i -> TPred Type i -> Type
data DNImpGraph i okI phi psi m where
    MkDNImpGraph ::
        forall (i :: Type) (okI :: i -> Type) (phi :: TPred Type i) (psi :: TPred Type i).
        DNImpGraph i okI phi psi (DNImp i phi psi)

-- | Relational reindexing @f* phi@ in the classical HOL tripos.
data DNReidx (i :: Type) (j :: Type) (f :: i -> j -> Type) (phi :: TPred Type j) (x :: i) where
    MkDNReidx ::
        forall {i :: Type} {j :: Type} {f :: i -> j -> Type} {phi :: TPred Type j} {x :: i} (y :: j).
        f x y ->
        phi y ->
        DNReidx i j f phi x

-- | Graph relation of 'DNReidx'.
type DNReidxGraph ::
    forall (i :: Type) (j :: Type) ->
    (i -> Type) ->
    (j -> Type) ->
    (i -> j -> Type) ->
    TPred Type j ->
    TPred Type i ->
    Type
data DNReidxGraph i j okI okJ f phi psi where
    MkDNReidxGraph ::
        forall (i :: Type) (j :: Type) (okI :: i -> Type) (okJ :: j -> Type) (f :: i -> j -> Type) (phi :: TPred Type j).
        DNReidxGraph i j okI okJ f phi (DNReidx i j f phi)

-- | Relational existential quantifier @exists_f phi@ in the classical HOL tripos.
data DNExists (i :: Type) (j :: Type) (okI :: i -> Type) (f :: i -> j -> Type) (phi :: TPred Type i) (y :: j) where
    MkDNExists ::
        forall {i :: Type} {j :: Type} {okI :: i -> Type} {f :: i -> j -> Type} {phi :: TPred Type i} {y :: j} (x :: i).
        okI x ->
        f x y ->
        phi x ->
        DNExists i j okI f phi y

-- | Graph relation of 'DNExists'.
type DNExistsGraph ::
    forall (i :: Type) (j :: Type) ->
    (i -> Type) ->
    (j -> Type) ->
    (i -> j -> Type) ->
    TPred Type i ->
    TPred Type j ->
    Type
data DNExistsGraph i j okI okJ f phi psi where
    MkDNExistsGraph ::
        forall (i :: Type) (j :: Type) (okI :: i -> Type) (okJ :: j -> Type) (f :: i -> j -> Type) (phi :: TPred Type i).
        DNExistsGraph i j okI okJ f phi (DNExists i j okI f phi)

-- | Relational universal quantifier @forall_f phi@ in the classical HOL tripos.
data DNForall (i :: Type) (j :: Type) (okI :: i -> Type) (f :: i -> j -> Type) (phi :: TPred Type i) (y :: j) where
    MkDNForall ::
        forall {i :: Type} {j :: Type} {okI :: i -> Type} {f :: i -> j -> Type} {phi :: TPred Type i} {y :: j}.
        (forall {x :: i}. okI x -> f x y -> (phi x -> Void) -> Void) ->
        DNForall i j okI f phi y

-- | Graph relation of 'DNForall'.
type DNForallGraph ::
    forall (i :: Type) (j :: Type) ->
    (i -> Type) ->
    (j -> Type) ->
    (i -> j -> Type) ->
    TPred Type i ->
    TPred Type j ->
    Type
data DNForallGraph i j okI okJ f phi psi where
    MkDNForallGraph ::
        forall (i :: Type) (j :: Type) (okI :: i -> Type) (okJ :: j -> Type) (f :: i -> j -> Type) (phi :: TPred Type i).
        DNForallGraph i j okI okJ f phi (DNForall i j okI f phi)

-- | Generic predicate @tr :: TPred Type Type@ classifying all @HOLC@ predicates.
data DNTr (p :: Type) where
    MkDNTr :: forall {p :: Type}. p -> DNTr p

-- | Construct the classical Boolean fiber Heyting prealgebra over @(i, okI)@.
holFiberHeyting ::
    forall (i :: Type) (okI :: i -> Type).
    HeytingPreorder (TPred Type i) (AllOk (TPred Type i)) (DNEnt i okI) (DNMeetGraph i okI) (DNImpGraph i okI)
holFiberHeyting =
    MkHeytingPreorder
        { hpRefl = \_ -> MkDNEnt (\_ h -> h)
        , hpTrans = \(MkDNEnt f) (MkDNEnt g) -> MkDNEnt (\ox h -> g ox (f ox h))
        , hpTop = MkSomeTop @(DNTop i) MkAllOk (MkIsTop (\_ -> MkDNEnt (\_ _ -> dnRet MkDNTop)))
        , hpBot = MkSomeBot @(DNBot i) MkAllOk (MkIsBot (\_ -> MkDNEnt (\_ hb -> dnBind hb (\b -> case b of {}))))
        , hpMeet = \ @p @q _ _ ->
            MkSomeMeet @(DNMeet i p q)
                MkAllOk
                (MkDNMeetGraph @i @okI @p @q)
                ( MkIsMeet
                    (MkDNEnt (\_ hm -> dnBind hm (\(MkDNMeet hp _) -> dnRet hp)))
                    (MkDNEnt (\_ hm -> dnBind hm (\(MkDNMeet _ hq) -> dnRet hq)))
                    ( \_ (MkDNEnt zp) (MkDNEnt zq) ->
                        MkDNEnt (\ox hz -> dnBind (zp ox hz) (\hp -> dnBind (zq ox hz) (\hq -> dnRet (MkDNMeet hp hq))))
                    )
                )
        , hpMeetSpec = \MkDNMeetGraph ->
            MkIsMeet
                (MkDNEnt (\_ hm -> dnBind hm (\(MkDNMeet hp _) -> dnRet hp)))
                (MkDNEnt (\_ hm -> dnBind hm (\(MkDNMeet _ hq) -> dnRet hq)))
                ( \_ (MkDNEnt zp) (MkDNEnt zq) ->
                    MkDNEnt (\ox hz -> dnBind (zp ox hz) (\hp -> dnBind (zq ox hz) (\hq -> dnRet (MkDNMeet hp hq))))
                )
        , hpJoin = \ @p @q _ _ ->
            MkSomeJoin @(DNJoin i p q)
                MkAllOk
                ( MkIsJoin
                    (MkDNEnt (\_ hp -> dnBind hp (\a -> dnRet (DNJoinL a))))
                    (MkDNEnt (\_ hq -> dnBind hq (\b -> dnRet (DNJoinR b))))
                    ( \_ (MkDNEnt pz) (MkDNEnt qz) ->
                        MkDNEnt
                            ( \ox hj ->
                                dnBind
                                    hj
                                    ( \j -> case j of
                                        DNJoinL a -> pz ox (dnRet a)
                                        DNJoinR b -> qz ox (dnRet b)
                                    )
                            )
                    )
                )
        , hpImp = \ @p @q _ _ ->
            MkSomeImp @(DNImp i p q) MkAllOk (MkDNImpGraph @i @okI @p @q)
        , hpImpSpec = \MkDNImpGraph ->
            MkIsImp
                ( \_ (MkDNEnt zh) (MkDNEnt zp) ->
                    MkDNEnt (\ox hz -> dnBind (zh ox hz) (\(MkDNImp f) -> dnBind (zp ox hz) f))
                )
                ( \_ _ MkDNMeetGraph (MkDNEnt mq) ->
                    MkDNEnt (\ox hz -> dnRet (MkDNImp (\hp -> mq ox (dnBind hz (\az -> dnRet (MkDNMeet az hp))))))
                )
        }

{- | The classical Boolean @Tripos@ over @Set@ induced by the 3-mode HOL theory
@v >= c >= d@: constructive @v@-carriers index impredicative classical
@c@-predicates classified by 'DNTr'.
-}
holTripos :: Tripos Type DNEnt DNMeetGraph DNImpGraph DNReidxGraph DNExistsGraph DNForallGraph DNTr
holTripos =
    MkTripos
        { trFiber = \ @i @okI -> holFiberHeyting @i @okI
        , trReidxTot = \ @i @j @okI @okJ @f @phi _ -> MkSomeTriposPred (MkDNReidxGraph @i @j @okI @okJ @f @phi)
        , trReidxMono = \sf MkDNReidxGraph MkDNReidxGraph (MkDNEnt h) ->
            MkDNEnt (\ox hr -> dnBind hr (\(MkDNReidx fxy py) -> dnBind (h (sfCodOk sf ox fxy) (dnRet py)) (\qy -> dnRet (MkDNReidx fxy qy))))
        , trReidxId = \MkDNReidxGraph ->
            MkPreEquiv
                (MkDNEnt (\_ hr -> dnBind hr (\(MkDNReidx MkIdRel px) -> dnRet px)))
                (MkDNEnt (\_ hp -> dnBind hp (\px -> dnRet (MkDNReidx MkIdRel px))))
        , trReidxComp = \_ _ MkDNReidxGraph MkDNReidxGraph MkDNReidxGraph ->
            MkPreEquiv
                (MkDNEnt (\_ hr -> dnBind hr (\(MkDNReidx (MkTriCompRel fxy gyz) pz) -> dnRet (MkDNReidx fxy (MkDNReidx gyz pz)))))
                (MkDNEnt (\_ hr -> dnBind hr (\(MkDNReidx fxy (MkDNReidx gyz pz)) -> dnRet (MkDNReidx (MkTriCompRel fxy gyz) pz))))
        , trReidxPreservesImp = \sf (MkIsImp eImp iImp) (MkDNReidxGraph @i @j @okI @okJ @f @p) MkDNReidxGraph (MkDNReidxGraph @_ @_ @_ @_ @_ @h) ->
            MkIsImp
                ( \_ (MkDNEnt zh) (MkDNEnt zp) ->
                    MkDNEnt
                        ( \ox hz ->
                            dnBind
                                (zh ox hz)
                                ( \(MkDNReidx fxy1 hy) ->
                                    dnBind
                                        (zp ox hz)
                                        ( \(MkDNReidx fxy2 py) ->
                                            case sfFun sf ox fxy1 fxy2 of
                                                Refl ->
                                                    case eImp
                                                        MkAllOk
                                                        (MkDNEnt (\_ hm -> dnBind hm (\(MkDNMeet h1 _) -> dnRet h1)) :: DNEnt j okJ (DNMeet j h p) h)
                                                        (MkDNEnt (\_ hm -> dnBind hm (\(MkDNMeet _ h2) -> dnRet h2))) of
                                                        MkDNEnt ej ->
                                                            dnBind (ej (sfCodOk sf ox fxy1) (dnRet (MkDNMeet hy py))) (\qy -> dnRet (MkDNReidx fxy1 qy))
                                        )
                                )
                        )
                )
                ( \ @z _ _ MkDNMeetGraph (MkDNEnt mq) ->
                    case iImp
                        @(DNExists i j okI f z)
                        MkAllOk
                        MkAllOk
                        (MkDNMeetGraph @j @okJ @(DNExists i j okI f z) @p)
                        ( MkDNEnt
                            ( \_ hm ->
                                dnBind
                                    hm
                                    ( \(MkDNMeet (MkDNExists ox' fx'y' hz') hp') ->
                                        dnBind
                                            (mq ox' (dnRet (MkDNMeet hz' (MkDNReidx fx'y' hp'))))
                                            ( \(MkDNReidx fx'y'' qy'') ->
                                                case sfFun sf ox' fx'y' fx'y'' of
                                                    Refl -> dnRet qy''
                                            )
                                    )
                            )
                        ) of
                        MkDNEnt toH ->
                            MkDNEnt
                                ( \ox hz -> case sfTotal sf ox of
                                    MkSomeRelOut oy fxy ->
                                        dnBind (toH oy (dnBind hz (\az -> dnRet (MkDNExists ox fxy az)))) (\hy -> dnRet (MkDNReidx fxy hy))
                                )
                )
        , trExistsTot = \ @i @j @okI @okJ @f @phi _ -> MkSomeTriposPred (MkDNExistsGraph @i @j @okI @okJ @f @phi)
        , trExistsAdjFwd = \sf MkDNExistsGraph MkDNReidxGraph (MkDNEnt h) ->
            MkDNEnt
                ( \ox hp -> case sfTotal sf ox of
                    MkSomeRelOut oy fxy ->
                        dnBind (h oy (dnBind hp (\px -> dnRet (MkDNExists ox fxy px)))) (\qy -> dnRet (MkDNReidx fxy qy))
                )
        , trExistsAdjBwd = \sf MkDNExistsGraph MkDNReidxGraph (MkDNEnt h) ->
            MkDNEnt
                ( \_ he ->
                    dnBind
                        he
                        ( \(MkDNExists ox fxy px) ->
                            dnBind
                                (h ox (dnRet px))
                                ( \(MkDNReidx fxy' py) ->
                                    case sfFun sf ox fxy fxy' of
                                        Refl -> dnRet py
                                )
                        )
                )
        , trForallTot = \ @i @j @okI @okJ @f @phi _ -> MkSomeTriposPred (MkDNForallGraph @i @j @okI @okJ @f @phi)
        , trForallAdjFwd = \sf MkDNForallGraph MkDNReidxGraph (MkDNEnt h) ->
            MkDNEnt
                ( \ox hr ->
                    dnBind
                        hr
                        ( \(MkDNReidx fxy py) ->
                            dnBind (h (sfCodOk sf ox fxy) (dnRet py)) (\(MkDNForall k) -> k ox fxy)
                        )
                )
        , trForallAdjBwd = \_ MkDNForallGraph MkDNReidxGraph (MkDNEnt h) ->
            MkDNEnt (\_ hp -> dnRet (MkDNForall (\ox fxy -> h ox (dnBind hp (\py -> dnRet (MkDNReidx fxy py))))))
        , trBCExists = \pb MkDNReidxGraph MkDNExistsGraph MkDNExistsGraph MkDNReidxGraph ->
            MkPreEquiv
                ( MkDNEnt
                    ( \ob he ->
                        dnBind
                            he
                            ( \(MkDNExists op p2pb (MkDNReidx p1pa pa)) ->
                                let oa = sfCodOk (spP1 pb) op p1pa
                                 in case (sfTotal (spF pb) oa, sfTotal (spG pb) ob) of
                                        (MkSomeRelOut _ fac, MkSomeRelOut _ gbc) ->
                                            case spComm pb op p1pa p2pb fac gbc of
                                                Refl -> dnRet (MkDNReidx gbc (MkDNExists oa fac pa))
                            )
                    )
                )
                ( MkDNEnt
                    ( \ob hr ->
                        dnBind
                            hr
                            ( \(MkDNReidx gbc (MkDNExists oa fac pa)) ->
                                case spFill pb oa ob fac gbc of
                                    MkSomePbWitness op p1pa p2pb ->
                                        dnRet (MkDNExists op p2pb (MkDNReidx p1pa pa))
                            )
                    )
                )
        , trBCForall = \pb MkDNReidxGraph MkDNForallGraph MkDNForallGraph MkDNReidxGraph ->
            MkPreEquiv
                ( MkDNEnt
                    ( \_ hr ->
                        dnBind
                            hr
                            ( \(MkDNReidx gbc (MkDNForall k)) ->
                                dnRet
                                    ( MkDNForall
                                        ( \op p2pb ->
                                            case sfTotal (spP1 pb) op of
                                                MkSomeRelOut oa p1pa ->
                                                    case sfTotal (spF pb) oa of
                                                        MkSomeRelOut _ fac ->
                                                            case spComm pb op p1pa p2pb fac gbc of
                                                                Refl -> dnBind (k oa fac) (\pa -> dnRet (MkDNReidx p1pa pa))
                                        )
                                    )
                            )
                    )
                )
                ( MkDNEnt
                    ( \ob ha ->
                        case sfTotal (spG pb) ob of
                            MkSomeRelOut _ gbc ->
                                dnBind
                                    ha
                                    ( \(MkDNForall k) ->
                                        dnRet
                                            ( MkDNReidx
                                                gbc
                                                ( MkDNForall
                                                    ( \oa fac ->
                                                        case spFill pb oa ob fac gbc of
                                                            MkSomePbWitness op p1pa p2pb ->
                                                                dnBind
                                                                    (k op p2pb)
                                                                    ( \(MkDNReidx p1pa' pa') ->
                                                                        case sfFun (spP1 pb) op p1pa p1pa' of
                                                                            Refl -> dnRet pa'
                                                                    )
                                                    )
                                                )
                                            )
                                    )
                    )
                )
        , trGeneric = \MkDNReidxGraph ->
            MkPreEquiv
                (MkDNEnt (\_ hr -> dnBind hr (\(MkDNReidx MkChiRel (MkDNTr px)) -> dnRet px)))
                (MkDNEnt (\_ hp -> dnBind hp (\px -> dnRet (MkDNReidx MkChiRel (MkDNTr px)))))
        }

{- | Universal double-negation elimination in 'holTripos': @~~phi <=_DN phi@ for
every predicate @phi@ (directly contrasting with 'sierpinskiNotBoolean').
-}
holTriposDNE ::
    forall (i :: Type) (okI :: i -> Type) (phi :: TPred Type i).
    DNEnt i okI (DNImp i (DNImp i phi (DNBot i)) (DNBot i)) phi
holTriposDNE =
    MkDNEnt
        ( \_ h nphi ->
            dnBind h (\(MkDNImp f) -> f (MkDNImp (\px _ -> nphi px))) (\b -> case b of {})
        )

-- | Universal Law of Excluded Middle in 'holTripos': @top <=_DN phi \/ ~phi@.
holTriposLEM ::
    forall (i :: Type) (okI :: i -> Type) (phi :: TPred Type i).
    DNEnt i okI (DNTop i) (DNJoin i phi (DNImp i phi (DNBot i)))
holTriposLEM =
    MkDNEnt
        ( \_ _ k ->
            k (DNJoinR (MkDNImp (\px _ -> k (DNJoinL px))))
        )

-- | Universal Peirce's law in 'holTripos': @((phi => psi) => phi) <=_DN phi@.
holTriposPeirce ::
    forall (i :: Type) (okI :: i -> Type) (phi :: TPred Type i) (psi :: TPred Type i).
    DNEnt i okI (DNImp i (DNImp i phi psi) phi) phi
holTriposPeirce =
    MkDNEnt
        ( \_ h nphi ->
            dnBind h (\(MkDNImp f) -> f (MkDNImp (\px _ -> nphi px))) nphi
        )

-- ---------------------------------------------------------------------------
-- 5. Categorical Hyperdoctrine instance for classical HOL over Set
-- ---------------------------------------------------------------------------

-- | Wrapped @HOLC@ predicate over @HOLV@ carrier @i@ for 'Hyperdoctrine'.
type HOLPred :: Type -> Type
data HOLPred i where
    MkHOLPred :: forall {i :: Type}. TPred Type i -> HOLPred i

-- | Project the underlying 'TPred' from a wrapped 'HOLPred'.
unHOLPred :: forall {i :: Type}. HOLPred i -> TPred Type i
unHOLPred (MkHOLPred phi) = phi

-- | Domain witness unveiling the underlying 'TPred' of a 'HOLPred'.
type HOLPredOk :: forall (i :: Type) -> HOLPred i -> Type
data HOLPredOk i p where
    MkHOLPredOk :: forall (i :: Type) (phi :: TPred Type i). HOLPredOk i (MkHOLPred phi)

-- | Trivial morphism validity witness for total @Set@ functions.
type FunOk :: forall {a :: Type} {b :: Type}. (a %Unmatchable -> b) -> Type
data FunOk f where
    MkFunOk :: FunOk f

-- | Pointwise function composition relation @g . f = gf@.
type FunComp :: forall {a :: Type} {b :: Type} {c :: Type}. (b %Unmatchable -> c) -> (a %Unmatchable -> b) -> (a %Unmatchable -> c) -> Type
data FunComp g f gf where
    MkFunComp :: (forall (x :: a). g (f x) :~: gf x) -> FunComp g f gf

-- | Pointwise identity function relation @idA x = x@.
type FunId :: forall {a :: Type}. (a %Unmatchable -> a) -> Type
data FunId idA where
    MkFunId :: (forall (x :: a). idA x :~: x) -> FunId idA

-- | Existential pullback mediator witness for total @Set@ functions.
type SomeFunPbWit :: forall {p :: Type} {a :: Type} {b :: Type}. (p %Unmatchable -> a) -> (p %Unmatchable -> b) -> a -> b -> Type
data SomeFunPbWit p1 p2 u v where
    MkSomeFunPbWit ::
        forall {p :: Type} {a :: Type} {b :: Type} {p1 :: p %Unmatchable -> a} {p2 :: p %Unmatchable -> b} {u :: a} {v :: b} (x :: p).
        p1 x :~: u ->
        p2 x :~: v ->
        SomeFunPbWit p1 p2 u v

-- | Pullback square witness for total @Set@ functions.
type FunPb :: forall {a :: Type} {b :: Type} {c :: Type} {p :: Type}. (a %Unmatchable -> c) -> (b %Unmatchable -> c) -> (p %Unmatchable -> a) -> (p %Unmatchable -> b) -> Type
data FunPb f g p1 p2 where
    MkFunPb ::
        (forall (x :: p). f (p1 x) :~: g (p2 x)) ->
        (forall {u :: a} {v :: b}. f u :~: g v -> SomeFunPbWit p1 p2 u v) ->
        FunPb f g p1 p2

-- | Functional reindexing @f* phi = phi . f@ in 'holHyperdoctrine'.
data DNFunReidx (x :: Type) (y :: Type) (f :: x %Unmatchable -> y) (phi :: TPred Type y) (a :: x) where
    MkDNFunReidx :: forall {x :: Type} {y :: Type} {f :: x %Unmatchable -> y} {phi :: TPred Type y} {a :: x}. phi (f a) -> DNFunReidx x y f phi a

-- | Functional existential quantifier @exists_f phi@ in 'holHyperdoctrine'.
data DNFunExists (x :: Type) (y :: Type) (f :: x %Unmatchable -> y) (phi :: TPred Type x) (b :: y) where
    MkDNFunExists ::
        forall {x :: Type} {y :: Type} {f :: x %Unmatchable -> y} {phi :: TPred Type x} {b :: y} (a :: x).
        f a :~: b ->
        phi a ->
        DNFunExists x y f phi b

-- | Functional universal quantifier @forall_f phi@ in 'holHyperdoctrine'.
data DNFunForall (x :: Type) (y :: Type) (f :: x %Unmatchable -> y) (phi :: TPred Type x) (b :: y) where
    MkDNFunForall ::
        forall {x :: Type} {y :: Type} {f :: x %Unmatchable -> y} {phi :: TPred Type x} {b :: y}.
        (forall (a :: x). f a :~: b -> (phi a -> Void) -> Void) ->
        DNFunForall x y f phi b

-- | Entailment between wrapped 'HOLPred' predicates in 'holHyperdoctrine'.
type HDEnt :: forall (i :: Type) -> HOLPred i -> HOLPred i -> Type
data HDEnt i p q where
    MkHDEnt ::
        forall {i :: Type} {p :: HOLPred i} {q :: HOLPred i}.
        (forall (x :: i). ((unHOLPred p x -> Void) -> Void) -> ((unHOLPred q x -> Void) -> Void)) ->
        HDEnt i p q

-- | Meet graph on wrapped 'HOLPred' predicates.
type HDMeetGraph :: forall (i :: Type) -> HOLPred i -> HOLPred i -> HOLPred i -> Type
data HDMeetGraph i p q m where
    MkHDMeetGraph ::
        forall (i :: Type) (phi :: TPred Type i) (psi :: TPred Type i).
        HDMeetGraph i (MkHOLPred phi) (MkHOLPred psi) (MkHOLPred (DNMeet i phi psi))

-- | Implication graph on wrapped 'HOLPred' predicates.
type HDImpGraph :: forall (i :: Type) -> HOLPred i -> HOLPred i -> HOLPred i -> Type
data HDImpGraph i p q m where
    MkHDImpGraph ::
        forall (i :: Type) (phi :: TPred Type i) (psi :: TPred Type i).
        HDImpGraph i (MkHOLPred phi) (MkHOLPred psi) (MkHOLPred (DNImp i phi psi))

-- | Reindexing graph on wrapped 'HOLPred' predicates along total @Set@ functions.
type HDReidxGraph :: forall {x :: Type} {y :: Type}. (x %Unmatchable -> y) -> HOLPred y -> HOLPred x -> Type
data HDReidxGraph f p q where
    MkHDReidxGraph ::
        forall (x :: Type) (y :: Type) (f :: x %Unmatchable -> y) (phi :: TPred Type y).
        HDReidxGraph f (MkHOLPred phi) (MkHOLPred (DNFunReidx x y f phi))

-- | Existential quantifier graph on wrapped 'HOLPred' predicates.
type HDExistsGraph :: forall {x :: Type} {y :: Type}. (x %Unmatchable -> y) -> HOLPred x -> HOLPred y -> Type
data HDExistsGraph f p q where
    MkHDExistsGraph ::
        forall (x :: Type) (y :: Type) (f :: x %Unmatchable -> y) (phi :: TPred Type x).
        HDExistsGraph f (MkHOLPred phi) (MkHOLPred (DNFunExists x y f phi))

-- | Universal quantifier graph on wrapped 'HOLPred' predicates.
type HDForallGraph :: forall {x :: Type} {y :: Type}. (x %Unmatchable -> y) -> HOLPred x -> HOLPred y -> Type
data HDForallGraph f p q where
    MkHDForallGraph ::
        forall (x :: Type) (y :: Type) (f :: x %Unmatchable -> y) (phi :: TPred Type x).
        HDForallGraph f (MkHOLPred phi) (MkHOLPred (DNFunForall x y f phi))

-- | Wrapped Heyting prealgebra fiber for 'holHyperdoctrine'.
holHDFiber ::
    forall (i :: Type).
    HeytingPreorder (HOLPred i) (HOLPredOk i) (HDEnt i) (HDMeetGraph i) (HDImpGraph i)
holHDFiber =
    MkHeytingPreorder
        { hpRefl = \_ -> MkHDEnt (\h -> h)
        , hpTrans = \(MkHDEnt f) (MkHDEnt g) -> MkHDEnt (\h -> g (f h))
        , hpTop =
            MkSomeTop @(MkHOLPred (DNTop i))
                MkHOLPredOk
                (MkIsTop (\_ -> MkHDEnt (\_ -> dnRet MkDNTop)))
        , hpBot =
            MkSomeBot @(MkHOLPred (DNBot i))
                MkHOLPredOk
                (MkIsBot (\_ -> MkHDEnt (\hb -> dnBind hb (\b -> case b of {}))))
        , hpMeet = \(MkHOLPredOk @_ @p) (MkHOLPredOk @_ @q) ->
            MkSomeMeet @(MkHOLPred (DNMeet i p q))
                MkHOLPredOk
                (MkHDMeetGraph @i @p @q)
                ( MkIsMeet
                    (MkHDEnt (\hm -> dnBind hm (\(MkDNMeet hp _) -> dnRet hp)))
                    (MkHDEnt (\hm -> dnBind hm (\(MkDNMeet _ hq) -> dnRet hq)))
                    ( \_ (MkHDEnt zp) (MkHDEnt zq) ->
                        MkHDEnt (\hz -> dnBind (zp hz) (\hp -> dnBind (zq hz) (\hq -> dnRet (MkDNMeet hp hq))))
                    )
                )
        , hpMeetSpec = \MkHDMeetGraph ->
            MkIsMeet
                (MkHDEnt (\hm -> dnBind hm (\(MkDNMeet hp _) -> dnRet hp)))
                (MkHDEnt (\hm -> dnBind hm (\(MkDNMeet _ hq) -> dnRet hq)))
                ( \_ (MkHDEnt zp) (MkHDEnt zq) ->
                    MkHDEnt (\hz -> dnBind (zp hz) (\hp -> dnBind (zq hz) (\hq -> dnRet (MkDNMeet hp hq))))
                )
        , hpJoin = \(MkHOLPredOk @_ @p) (MkHOLPredOk @_ @q) ->
            MkSomeJoin @(MkHOLPred (DNJoin i p q))
                MkHOLPredOk
                ( MkIsJoin
                    (MkHDEnt (\hp -> dnBind hp (\a -> dnRet (DNJoinL a))))
                    (MkHDEnt (\hq -> dnBind hq (\b -> dnRet (DNJoinR b))))
                    ( \_ (MkHDEnt pz) (MkHDEnt qz) ->
                        MkHDEnt
                            ( \hj ->
                                dnBind
                                    hj
                                    ( \j -> case j of
                                        DNJoinL a -> pz (dnRet a)
                                        DNJoinR b -> qz (dnRet b)
                                    )
                            )
                    )
                )
        , hpImp = \(MkHOLPredOk @_ @p) (MkHOLPredOk @_ @q) ->
            MkSomeImp @(MkHOLPred (DNImp i p q)) MkHOLPredOk (MkHDImpGraph @i @p @q)
        , hpImpSpec = \MkHDImpGraph ->
            MkIsImp
                ( \_ (MkHDEnt zh) (MkHDEnt zp) ->
                    MkHDEnt (\hz -> dnBind (zh hz) (\(MkDNImp f) -> dnBind (zp hz) f))
                )
                ( \_ _ MkHDMeetGraph (MkHDEnt mq) ->
                    MkHDEnt (\hz -> dnRet (MkDNImp (\hp -> mq (dnBind hz (\az -> dnRet (MkDNMeet az hp))))))
                )
        }

{- | Classical Boolean first-order 'Hyperdoctrine' over total @Set@ functions
induced by the 3-mode HOL dual mode theory @v >= c >= d@.
-}
holHyperdoctrine ::
    Hyperdoctrine
        (AllOk Type)
        (->)
        FunOk
        FunComp
        FunId
        FunPb
        HOLPred
        HOLPredOk
        HDEnt
        HDMeetGraph
        HDImpGraph
        HDReidxGraph
        HDExistsGraph
        HDForallGraph
holHyperdoctrine =
    MkHyperdoctrine
        { hdFiber = \_ -> holHDFiber
        , hdReidxTot = \_ _ _ MkHOLPredOk ->
            MkSomeCatPred MkHOLPredOk MkHDReidxGraph
        , hdReidxMono = \_ _ _ _ _ MkHDReidxGraph MkHDReidxGraph (MkHDEnt h) ->
            MkHDEnt (\hr -> dnBind hr (\(MkDNFunReidx py) -> dnBind (h (dnRet py)) (\qy -> dnRet (MkDNFunReidx qy))))
        , hdReidxId = \_ _ _ (MkFunId idEq) MkHDReidxGraph ->
            MkPreEquiv
                ( MkHDEnt
                    ( \ @pt hr ->
                        dnBind hr (\(MkDNFunReidx px) -> case idEq @pt of Refl -> dnRet px)
                    )
                )
                ( MkHDEnt
                    ( \ @pt hp ->
                        dnBind hp (\px -> case idEq @pt of Refl -> dnRet (MkDNFunReidx px))
                    )
                )
        , hdReidxComp = \_ _ _ _ _ _ _ (MkFunComp compEq) MkHDReidxGraph MkHDReidxGraph MkHDReidxGraph ->
            MkPreEquiv
                ( MkHDEnt
                    ( \ @pt hr ->
                        dnBind hr (\(MkDNFunReidx pz) -> case compEq @pt of Refl -> dnRet (MkDNFunReidx (MkDNFunReidx pz)))
                    )
                )
                ( MkHDEnt
                    ( \ @pt hr ->
                        dnBind hr (\(MkDNFunReidx (MkDNFunReidx pz)) -> case compEq @pt of Refl -> dnRet (MkDNFunReidx pz))
                    )
                )
        , hdReidxPreservesImp = \_ _ _ _ _ _ (MkIsImp eImp iImp) (MkHDReidxGraph @x @y @f @p) MkHDReidxGraph (MkHDReidxGraph @_ @_ @_ @h) ->
            MkIsImp
                ( \_ (MkHDEnt zh) (MkHDEnt zp) ->
                    MkHDEnt
                        ( \hz ->
                            dnBind
                                (zh hz)
                                ( \(MkDNFunReidx hy) ->
                                    dnBind
                                        (zp hz)
                                        ( \(MkDNFunReidx py) ->
                                            case eImp
                                                MkHOLPredOk
                                                (MkHDEnt (\hm -> dnBind hm (\(MkDNMeet h1 _) -> dnRet h1)) :: HDEnt y (MkHOLPred (DNMeet y h p)) (MkHOLPred h))
                                                (MkHDEnt (\hm -> dnBind hm (\(MkDNMeet _ h2) -> dnRet h2))) of
                                                MkHDEnt ej ->
                                                    dnBind (ej (dnRet (MkDNMeet hy py))) (\qy -> dnRet (MkDNFunReidx qy))
                                        )
                                )
                        )
                )
                ( \(MkHOLPredOk @_ @z) MkHOLPredOk MkHDMeetGraph (MkHDEnt mq) ->
                    case iImp
                        @(MkHOLPred (DNFunExists x y f z))
                        MkHOLPredOk
                        MkHOLPredOk
                        (MkHDMeetGraph @y @(DNFunExists x y f z) @p)
                        ( MkHDEnt
                            ( \hm ->
                                dnBind
                                    hm
                                    ( \(MkDNMeet (MkDNFunExists Refl hz') hp') ->
                                        dnBind (mq (dnRet (MkDNMeet hz' (MkDNFunReidx hp')))) (\(MkDNFunReidx qy') -> dnRet qy')
                                    )
                            )
                        ) of
                        MkHDEnt toH ->
                            MkHDEnt
                                ( \hz ->
                                    dnBind (toH (dnBind hz (\az -> dnRet (MkDNFunExists Refl az)))) (\hy -> dnRet (MkDNFunReidx hy))
                                )
                )
        , hdExistsTot = \_ _ _ MkHOLPredOk ->
            MkSomeCatPred MkHOLPredOk MkHDExistsGraph
        , hdExistsAdjFwd = \_ _ _ _ _ MkHDExistsGraph MkHDReidxGraph (MkHDEnt h) ->
            MkHDEnt (\hp -> dnBind (h (dnBind hp (\px -> dnRet (MkDNFunExists Refl px)))) (\qy -> dnRet (MkDNFunReidx qy)))
        , hdExistsAdjBwd = \_ _ _ _ _ MkHDExistsGraph MkHDReidxGraph (MkHDEnt h) ->
            MkHDEnt (\he -> dnBind he (\(MkDNFunExists Refl px) -> dnBind (h (dnRet px)) (\(MkDNFunReidx qy) -> dnRet qy)))
        , hdForallTot = \_ _ _ MkHOLPredOk ->
            MkSomeCatPred MkHOLPredOk MkHDForallGraph
        , hdForallAdjFwd = \_ _ _ _ _ MkHDForallGraph MkHDReidxGraph (MkHDEnt h) ->
            MkHDEnt (\hr -> dnBind hr (\(MkDNFunReidx py) -> dnBind (h (dnRet py)) (\(MkDNFunForall k) -> k Refl)))
        , hdForallAdjBwd = \_ _ _ _ _ MkHDForallGraph MkHDReidxGraph (MkHDEnt h) ->
            MkHDEnt (\hp -> dnRet (MkDNFunForall (\Refl -> h (dnBind hp (\py -> dnRet (MkDNFunReidx py))))))
        , hdBeckChevalleyExists = \_ _ _ _ _ _ _ _ _ (MkFunPb comm fill) MkHDReidxGraph MkHDExistsGraph MkHDExistsGraph MkHDReidxGraph ->
            MkPreEquiv
                ( MkHDEnt
                    ( \he ->
                        dnBind
                            he
                            ( \(MkDNFunExists @ep Refl (MkDNFunReidx pa)) ->
                                case comm @ep of
                                    Refl -> dnRet (MkDNFunReidx (MkDNFunExists Refl pa))
                            )
                    )
                )
                ( MkHDEnt
                    ( \hr ->
                        dnBind
                            hr
                            ( \(MkDNFunReidx (MkDNFunExists eqF pa)) ->
                                case fill eqF of
                                    MkSomeFunPbWit Refl Refl -> dnRet (MkDNFunExists Refl (MkDNFunReidx pa))
                            )
                    )
                )
        , hdBeckChevalleyForall = \_ _ _ _ _ _ _ _ _ (MkFunPb comm fill) MkHDReidxGraph MkHDForallGraph MkHDForallGraph MkHDReidxGraph ->
            MkPreEquiv
                ( MkHDEnt
                    ( \hr ->
                        dnBind
                            hr
                            ( \(MkDNFunReidx (MkDNFunForall k)) ->
                                dnRet
                                    ( MkDNFunForall
                                        ( \ @ep Refl ->
                                            case comm @ep of
                                                Refl -> dnBind (k Refl) (\pa -> dnRet (MkDNFunReidx pa))
                                        )
                                    )
                            )
                    )
                )
                ( MkHDEnt
                    ( \ha ->
                        dnBind
                            ha
                            ( \(MkDNFunForall k) ->
                                dnRet
                                    ( MkDNFunReidx
                                        ( MkDNFunForall
                                            ( \eqF ->
                                                case fill eqF of
                                                    MkSomeFunPbWit Refl Refl ->
                                                        dnBind (k Refl) (\(MkDNFunReidx pa) -> dnRet pa)
                                            )
                                        )
                                    )
                            )
                    )
                )
        }

-- | Double-negation elimination in 'holHyperdoctrine'.
holHyperdoctrineDNE ::
    forall (i :: Type) (phi :: TPred Type i).
    HDEnt i (MkHOLPred (DNImp i (DNImp i phi (DNBot i)) (DNBot i))) (MkHOLPred phi)
holHyperdoctrineDNE =
    MkHDEnt
        ( \h nphi ->
            dnBind h (\(MkDNImp f) -> f (MkDNImp (\px _ -> nphi px))) (\b -> case b of {})
        )

-- | Excluded middle in 'holHyperdoctrine'.
holHyperdoctrineLEM ::
    forall (i :: Type) (phi :: TPred Type i).
    HDEnt i (MkHOLPred (DNTop i)) (MkHOLPred (DNJoin i phi (DNImp i phi (DNBot i))))
holHyperdoctrineLEM =
    MkHDEnt (\_ k -> k (DNJoinR (MkDNImp (\px _ -> k (DNJoinL px)))))

-- ---------------------------------------------------------------------------
-- 5. Intuitionistic adjoint mode theory M_LJ + o_{j+} and Tripos-AL bridges
-- ---------------------------------------------------------------------------

{- | The 3-mode intuitionistic tripos mode system @M_LJ + o_{j+}@:
constructive carrier values (@ITV@), intuitionistic propositions (@ITO@),
and Lawvere-Tierney @j@-modal propositions (@ITJ@), ordered
@ITV >= ITO >= ITJ@.
-}
data IntTriposMode
    = ITV
    | ITO
    | ITJ
    deriving (Eq, Show)

-- | Linear preorder @ITV >= ITO >= ITJ@ on 'IntTriposMode'.
type IntTriposGe :: IntTriposMode -> IntTriposMode -> Type
data IntTriposGe m n where
    ITGRefl :: IntTriposGe m m
    ITGVGeO :: IntTriposGe ITV ITO
    ITGOGeJ :: IntTriposGe ITO ITJ
    ITGVGeJ :: IntTriposGe ITV ITJ

-- | Transitivity of 'IntTriposGe'.
intTriposGeTrans :: IntTriposGe m k -> IntTriposGe k r -> IntTriposGe m r
intTriposGeTrans ITGRefl q = q
intTriposGeTrans p ITGRefl = p
intTriposGeTrans ITGVGeO ITGOGeJ = ITGVGeJ

-- | All three modes of @M_LJ + o_{j+}@ allow weakening and contraction.
type IntTriposHasRule :: StructRule -> IntTriposMode -> Type
data IntTriposHasRule r m where
    ITRuleAll :: IntTriposHasRule r m

-- | Intuitionistic 'ModeTheory' instance for @M_LJ + o_{j+}@.
intTriposModeTheory :: ModeTheory IntTriposMode IntTriposGe IntTriposHasRule
intTriposModeTheory =
    MkModeTheory
        { mtRefl = ITGRefl
        , mtTrans = intTriposGeTrans
        , mtMono = \_ ITRuleAll -> ITRuleAll
        }

-- | Dual adjoint envelope of @M_LJ + o_{j+}@ via 'intuitionisticEnvelope'.
intTriposDualEnvelope ::
    DualModeTheory (DualCopy IntTriposMode) (IntEnvGe IntTriposGe) dualCopyInv (DualCompHasRule IntTriposHasRule)
intTriposDualEnvelope = intuitionisticEnvelope intTriposModeTheory

-- | No large elimination from intuitionistic @Prop@ (@ITO@) into constructive values (@ITV@).
intTriposNotOGeV :: IntTriposGe ITO ITV -> Void
intTriposNotOGeV g = case g of {}

-- | No large elimination from @j@-modal propositions (@ITJ@) into constructive values (@ITV@).
intTriposNotJGeV :: IntTriposGe ITJ ITV -> Void
intTriposNotJGeV g = case g of {}

-- | The Lawvere-Tierney shift @ITO -> ITJ@ does not reverse unconditionally.
intTriposNotJGeO :: IntTriposGe ITJ ITO -> Void
intTriposNotJGeO g = case g of {}

{- | Lawvere-Tierney nucleus / closure operator @j@ on a Heyting prealgebra
@(p, ok, ent, meetR)@ (Lawvere 1971; Tierney 1972; Mac Lane and Moerdijk 1992),
modeling the modal shift @ITO -> ITJ@.
-}
type LTNucleus ::
    forall (p :: Type) ->
    (p -> Type) ->
    (p -> p -> Type) ->
    (p -> p -> p -> Type) ->
    (p %Matchable -> p) ->
    Type
data LTNucleus p ok ent meetR j where
    MkLTNucleus ::
        forall (p :: Type) (ok :: p -> Type) (ent :: p -> p -> Type) (meetR :: p -> p -> p -> Type) (j :: p %Matchable -> p).
        { ltOk :: forall {x :: p}. ok x -> ok (j x)
        , ltInfl :: forall {x :: p}. ok x -> ent x (j x)
        , ltIdem :: forall {x :: p}. ok x -> ent (j (j x)) (j x)
        , ltMono :: forall {x :: p} {y :: p}. ok x -> ok y -> ent x y -> ent (j x) (j y)
        , ltMeet ::
            forall {x :: p} {y :: p} {xy :: p} {jxjy :: p}.
            ok x ->
            ok y ->
            meetR x y xy ->
            meetR (j x) (j y) jxjy ->
            ent jxjy (j xy)
        } ->
        LTNucleus p ok ent meetR j

-- | Derived finite-meet preservation @j(x /\\ y) == j(x) /\\ j(y)@ for any 'LTNucleus'.
ltMeetEquiv ::
    forall {p :: Type} {ok :: p -> Type} {ent :: p -> p -> Type} {meetR :: p -> p -> p -> Type} {impR :: p -> p -> p -> Type} {j :: p %Matchable -> p} {x :: p} {y :: p} {xy :: p} {jxjy :: p}.
    HeytingPreorder p ok ent meetR impR ->
    LTNucleus p ok ent meetR j ->
    ok x ->
    ok y ->
    ok xy ->
    meetR x y xy ->
    meetR (j x) (j y) jxjy ->
    PreEquiv ent (j xy) jxjy
ltMeetEquiv hp nuc ox oy oxy mXY mJ =
    let specXY = hpMeetSpec hp mXY
        specJ = hpMeetSpec hp mJ
        fwd =
            meetUniv
                specJ
                (ltOk nuc oxy)
                (ltMono nuc oxy ox (meetProjL specXY))
                (ltMono nuc oxy oy (meetProjR specXY))
        bwd = ltMeet nuc ox oy mXY mJ
     in MkPreEquiv fwd bwd

{- | Typed bridge pairing the intuitionistic adjoint mode theory
@M_LJ + o_{j+}@ ('intTriposModeTheory') with a concrete 'Tripos' and a
fiberwise Lawvere-Tierney nucleus ('LTNucleus').
-}
type TriposALBridge ::
    forall (prop :: Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type) ->
    TPred prop prop ->
    (forall (i :: Type) -> TPred prop i %Matchable -> TPred prop i) ->
    Type
data TriposALBridge prop ent meetR impR reidxR exR allR tr j where
    MkTriposALBridge ::
        forall
            (prop :: Type)
            (ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type)
            (meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type)
            (impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type)
            (reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type)
            (exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type)
            (allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type)
            (tr :: TPred prop prop)
            (j :: forall (i :: Type) -> TPred prop i %Matchable -> TPred prop i).
        { tabModes :: ModeTheory IntTriposMode IntTriposGe IntTriposHasRule
        , tabTripos :: Tripos prop ent meetR impR reidxR exR allR tr
        , tabNucleus ::
            forall (i :: Type) (okI :: i -> Type).
            LTNucleus (TPred prop i) (AllOk (TPred prop i)) (ent i okI) (meetR i okI) (j i)
        } ->
        TriposALBridge prop ent meetR impR reidxR exR allR tr j

-- | Matchable identity nucleus wrapper on localic predicates over @(w, leW)@.
data LocIdPred (w :: Type) (i :: Type) (phi :: TPred (LocProp w) i) (x :: i) (u :: w) where
    MkLocIdPred ::
        forall {w :: Type} {i :: Type} {phi :: TPred (LocProp w) i} {x :: i} {u :: w}.
        phi x u ->
        LocIdPred w i phi x u

-- | Identity Lawvere-Tierney nucleus @j = id@ on any localic fiber over @(w, leW)@.
localicIdNucleus ::
    forall (w :: Type) (leW :: w -> w -> Type) (i :: Type) (okI :: i -> Type).
    IsPreorder w leW ->
    LTNucleus (TPred (LocProp w) i) (AllOk (TPred (LocProp w) i)) (LocEnt w leW i okI) (LocMeetGraph w leW i okI) (LocIdPred w i)
localicIdNucleus _ =
    MkLTNucleus
        { ltOk = \_ -> MkAllOk
        , ltInfl = \_ -> MkLocEnt (\_ (MkSatDown leUV pv) -> MkSatDown leUV (MkLocIdPred pv))
        , ltIdem = \_ -> MkLocEnt (\_ (MkSatDown leUV (MkLocIdPred (MkLocIdPred pv))) -> MkSatDown leUV (MkLocIdPred pv))
        , ltMono = \_ _ (MkLocEnt h) ->
            MkLocEnt
                ( \ox (MkSatDown leUV (MkLocIdPred pv)) ->
                    case h ox (MkSatDown leUV pv) of
                        MkSatDown leUZ qz -> MkSatDown leUZ (MkLocIdPred qz)
                )
        , ltMeet = \_ _ MkLocMeetGraph MkLocMeetGraph ->
            MkLocEnt
                ( \_ (MkSatDown leUV (MkLocMeet (MkSatDown le1 (MkLocIdPred p1)) (MkSatDown le2 (MkLocIdPred p2)))) ->
                    MkSatDown leUV (MkLocIdPred (MkLocMeet (MkSatDown le1 p1) (MkSatDown le2 p2)))
                )
        }

-- | @M_LJ + o_{id}@ bridge to the general localic / Kripke tripos over any preorder.
localicTriposBridge ::
    forall (w :: Type) (leW :: w -> w -> Type).
    IsPreorder w leW ->
    TriposALBridge
        (LocProp w)
        (LocEnt w leW)
        (LocMeetGraph w leW)
        (LocImpGraph w leW)
        (LocReidxGraph w leW)
        (LocExistsGraph w leW)
        (LocForallGraph w leW)
        (LocTr w)
        (LocIdPred w)
localicTriposBridge po =
    MkTriposALBridge
        { tabModes = intTriposModeTheory
        , tabTripos = localicTripos po
        , tabNucleus = \ @i @okI -> localicIdNucleus @w @leW @i @okI po
        }

-- | @M_LJ + o_{id}@ bridge to the constructive @Set@ tripos 'setPropTripos'.
setPropTriposBridge ::
    TriposALBridge
        (LocProp TriUnit)
        (LocEnt TriUnit UnitLE)
        (LocMeetGraph TriUnit UnitLE)
        (LocImpGraph TriUnit UnitLE)
        (LocReidxGraph TriUnit UnitLE)
        (LocExistsGraph TriUnit UnitLE)
        (LocForallGraph TriUnit UnitLE)
        (LocTr TriUnit)
        (LocIdPred TriUnit)
setPropTriposBridge =
    MkTriposALBridge
        { tabModes = intTriposModeTheory
        , tabTripos = setPropTripos
        , tabNucleus = \ @i @okI -> localicIdNucleus @TriUnit @UnitLE @i @okI unitPreorder
        }

-- | @M_LJ + o_{id}@ bridge to the 3-valued intuitionistic Sierpinski tripos 'sierpinskiTripos'.
sierpinskiTriposBridge ::
    TriposALBridge
        (LocProp Bool)
        (LocEnt Bool BoolLE)
        (LocMeetGraph Bool BoolLE)
        (LocImpGraph Bool BoolLE)
        (LocReidxGraph Bool BoolLE)
        (LocExistsGraph Bool BoolLE)
        (LocForallGraph Bool BoolLE)
        (LocTr Bool)
        (LocIdPred Bool)
sierpinskiTriposBridge =
    MkTriposALBridge
        { tabModes = intTriposModeTheory
        , tabTripos = sierpinskiTripos
        , tabNucleus = \ @i @okI -> localicIdNucleus @Bool @BoolLE @i @okI boolOrderPreorder
        }

{- | Constructive separation between the classical HOL tripos ('holTripos')
and the intuitionistic Sierpinski tripos ('sierpinskiTriposBridge'):
double-negation elimination holds universally in 'holTripos' ('holTriposDNE')
and is uninhabited on 'SierpMid' in 'sierpinskiTripos' ('sierpinskiNotBoolean').
-}
sierpinskiSeparatesFromHOL ::
    forall (i :: Type) (okI :: i -> Type) (phi :: TPred Type i).
    ( DNEnt i okI (DNImp i (DNImp i phi (DNBot i)) (DNBot i)) phi
    , LocEnt
        Bool
        BoolLE
        TriUnit
        UnitOk
        (LocImp Bool BoolLE TriUnit (LocImp Bool BoolLE TriUnit SierpMid (LocBot Bool TriUnit)) (LocBot Bool TriUnit))
        SierpMid ->
      Void
    )
sierpinskiSeparatesFromHOL = (holTriposDNE @i @okI @phi, sierpinskiNotBoolean)

-- | Matchable double-negation Lawvere-Tierney nucleus @j(phi) = ~~phi@ on localic predicates.
data LocDNPred (w :: Type) (leW :: w -> w -> Type) (i :: Type) (phi :: TPred (LocProp w) i) (x :: i) (u :: w) where
    MkLocDNPred ::
        forall {w :: Type} {leW :: w -> w -> Type} {i :: Type} {phi :: TPred (LocProp w) i} {x :: i} {u :: w}.
        LocImp w leW i (LocImp w leW i phi (LocBot w i)) (LocBot w i) x u ->
        LocDNPred w leW i phi x u

-- | Non-trivial Lawvere-Tierney double-negation nucleus @j = ~~@ on any localic fiber.
localicDNNucleus ::
    forall (w :: Type) (leW :: w -> w -> Type) (i :: Type) (okI :: i -> Type).
    IsPreorder w leW ->
    LTNucleus (TPred (LocProp w) i) (AllOk (TPred (LocProp w) i)) (LocEnt w leW i okI) (LocMeetGraph w leW i okI) (LocDNPred w leW i)
localicDNNucleus po =
    MkLTNucleus
        { ltOk = \_ -> MkAllOk
        , ltInfl = \_ ->
            MkLocEnt
                ( \_ sdPhi ->
                    satDownIntro
                        po
                        ( MkLocDNPred
                            ( MkLocImp
                                ( \leVU (MkSatDown leVW (MkLocImp fNotPhi)) ->
                                    fNotPhi leVW (satDownMono po leVU sdPhi)
                                )
                            )
                        )
                )
        , ltIdem = \_ ->
            MkLocEnt
                ( \_ (MkSatDown leUW (MkLocDNPred (MkLocImp gDDDD))) ->
                    satDownIntro
                        po
                        ( MkLocDNPred
                            ( MkLocImp
                                ( \leVU sdNotPhi ->
                                    gDDDD
                                        (poTrans po leVU leUW)
                                        ( satDownIntro
                                            po
                                            ( MkLocImp
                                                ( \leZV (MkSatDown leZT (MkLocDNPred (MkLocImp hDD))) ->
                                                    hDD leZT (satDownMono po leZV sdNotPhi)
                                                )
                                            )
                                        )
                                )
                            )
                        )
                )
        , ltMono = \_ _ (MkLocEnt h) ->
            MkLocEnt
                ( \ox (MkSatDown leUW (MkLocDNPred (MkLocImp gDD))) ->
                    satDownIntro
                        po
                        ( MkLocDNPred
                            ( MkLocImp
                                ( \leVU (MkSatDown leVR (MkLocImp fNotPsi)) ->
                                    gDD
                                        (poTrans po leVU leUW)
                                        ( satDownIntro
                                            po
                                            ( MkLocImp
                                                ( \leZV sdPhiZ ->
                                                    fNotPsi (poTrans po leZV leVR) (h ox sdPhiZ)
                                                )
                                            )
                                        )
                                )
                            )
                        )
                )
        , ltMeet = \_ _ MkLocMeetGraph MkLocMeetGraph ->
            MkLocEnt
                ( \_ (MkSatDown leUW (MkLocMeet (MkSatDown leW1 (MkLocDNPred (MkLocImp gPhi))) (MkSatDown leW2 (MkLocDNPred (MkLocImp gPsi))))) ->
                    satDownIntro
                        po
                        ( MkLocDNPred
                            ( MkLocImp
                                ( \leVU (MkSatDown leVR (MkLocImp fNotMeet)) ->
                                    gPhi
                                        (poTrans po leVU (poTrans po leUW leW1))
                                        ( satDownIntro
                                            po
                                            ( MkLocImp
                                                ( \leZV sdPhiZ ->
                                                    gPsi
                                                        (poTrans po leZV (poTrans po leVU (poTrans po leUW leW2)))
                                                        ( satDownIntro
                                                            po
                                                            ( MkLocImp
                                                                ( \leRZ sdPsiR ->
                                                                    fNotMeet
                                                                        (poTrans po leRZ (poTrans po leZV leVR))
                                                                        (satDownIntro po (MkLocMeet (satDownMono po leRZ sdPhiZ) sdPsiR))
                                                                )
                                                            )
                                                        )
                                                )
                                            )
                                        )
                                )
                            )
                        )
                )
        }

-- | @M_LJ + o_{~~}@ bridge equipping any localic tripos with its double-negation Lawvere-Tierney nucleus.
localicDNTriposBridge ::
    forall (w :: Type) (leW :: w -> w -> Type).
    IsPreorder w leW ->
    TriposALBridge
        (LocProp w)
        (LocEnt w leW)
        (LocMeetGraph w leW)
        (LocImpGraph w leW)
        (LocReidxGraph w leW)
        (LocExistsGraph w leW)
        (LocForallGraph w leW)
        (LocTr w)
        (LocDNPred w leW)
localicDNTriposBridge po =
    MkTriposALBridge
        { tabModes = intTriposModeTheory
        , tabTripos = localicTripos po
        , tabNucleus = \ @i @okI -> localicDNNucleus @w @leW @i @okI po
        }

-- | Matchable identity nucleus wrapper on realizability predicates over a combinatory algebra @a@.
data PIdPred (a :: Type) (i :: Type) (phi :: TPred (RTPred a) i) (x :: i) (r :: a) where
    MkPIdPred ::
        forall {a :: Type} {i :: Type} {phi :: TPred (RTPred a) i} {x :: i} {r :: a}.
        phi x r ->
        PIdPred a i phi x r

-- | Identity Lawvere-Tierney nucleus @j = id@ on the realizability tripos fiber over any combinatory algebra.
realizabilityIdNucleus ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (i :: Type) (okI :: i -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    LTNucleus (TPred (RTPred a) i) (AllOk (TPred (RTPred a) i)) (PEntails a app eqv i okI) (PMeetGraph a app k s eqv i okI) (PIdPred a i)
realizabilityIdNucleus k s ca =
    MkLTNucleus
        { ltOk = \_ -> MkAllOk
        , ltInfl = \_ ->
            case iComb k s ca of
                Reveal iVal Refl ->
                    MkPEntails
                        iVal
                        ( \_ r (MkSatPred r' eRR' h) ->
                            case caApply ca iVal r of
                                Reveal _ Refl -> MkSatPred r' (caTrans ca (iCombLaw k ca r) eRR') (MkPIdPred h)
                        )
        , ltIdem = \_ ->
            case iComb k s ca of
                Reveal iVal Refl ->
                    MkPEntails
                        iVal
                        ( \_ r (MkSatPred r' eRR' (MkPIdPred (MkPIdPred h))) ->
                            case caApply ca iVal r of
                                Reveal _ Refl -> MkSatPred r' (caTrans ca (iCombLaw k ca r) eRR') (MkPIdPred h)
                        )
        , ltMono = \_ _ (MkPEntails e h) ->
            MkPEntails
                e
                ( \ox r (MkSatPred r' eRR' (MkPIdPred px)) ->
                    case h ox r (MkSatPred r' eRR' px) of
                        MkSatPred s' eS' py -> MkSatPred s' eS' (MkPIdPred py)
                )
        , ltMeet = \_ _ MkPMeetGraph MkPMeetGraph ->
            case iComb k s ca of
                Reveal iVal Refl ->
                    MkPEntails
                        iVal
                        ( \_ r (MkSatPred r' eRR' (MkPMeetPred (MkSatPred p1' e1 (MkPIdPred h1)) (MkSatPred p2' e2 (MkPIdPred h2)))) ->
                            case caApply ca iVal r of
                                Reveal _ Refl ->
                                    MkSatPred
                                        r'
                                        (caTrans ca (iCombLaw k ca r) eRR')
                                        (MkPIdPred (MkPMeetPred (MkSatPred p1' e1 h1) (MkSatPred p2' e2 h2)))
                        )
        }

-- | @M_LJ + o_{id}@ bridge to the PCA realizability tripos 'realizabilityTripos' over any combinatory algebra.
realizabilityTriposBridge ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    TriposALBridge
        (RTPred a)
        (PEntails a app eqv)
        (PMeetGraph a app k s eqv)
        (PImpGraph a app eqv)
        (PReidxGraph a eqv)
        (PExistsGraph a eqv)
        (PForallGraph a eqv)
        (PTrPred a)
        (PIdPred a)
realizabilityTriposBridge k s ca =
    MkTriposALBridge
        { tabModes = intTriposModeTheory
        , tabTripos = realizabilityTripos k s ca
        , tabNucleus = \ @i @okI -> realizabilityIdNucleus @a @app @eqv @i @okI k s ca
        }

-- | Concrete @M_LJ + o_{id}@ bridge to the combinator term-model realizability tripos 'combTermTripos'.
combTermTriposBridge ::
    TriposALBridge
        (RTPred CombTerm)
        (PEntails CombTerm CApp CombConv)
        (PMeetGraph CombTerm CApp (CComb CK) (CComb CS) CombConv)
        (PImpGraph CombTerm CApp CombConv)
        (PReidxGraph CombTerm CombConv)
        (PExistsGraph CombTerm CombConv)
        (PForallGraph CombTerm CombConv)
        (PTrPred CombTerm)
        (PIdPred CombTerm)
combTermTriposBridge =
    MkTriposALBridge
        { tabModes = intTriposModeTheory
        , tabTripos = combTermTripos
        , tabNucleus = \ @i @okI -> realizabilityIdNucleus @CombTerm @CApp @CombConv @i @okI (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra
        }

-- | Concrete @M_LJ + o_{id}@ bridge to the @{S, K}@ realizability tripos 'skTripos'.
skTriposBridge ::
    TriposALBridge
        (RTPred CombTerm)
        (PEntails CombTerm CApp SKEq)
        (PMeetGraph CombTerm CApp (CComb CK) (CComb CS) SKEq)
        (PImpGraph CombTerm CApp SKEq)
        (PReidxGraph CombTerm SKEq)
        (PExistsGraph CombTerm SKEq)
        (PForallGraph CombTerm SKEq)
        (PTrPred CombTerm)
        (PIdPred CombTerm)
skTriposBridge =
    MkTriposALBridge
        { tabModes = intTriposModeTheory
        , tabTripos = skTripos
        , tabNucleus = \ @i @okI -> realizabilityIdNucleus @CombTerm @CApp @SKEq @i @okI (CComb CK) (CComb CS) skIsCombinatoryAlgebra
        }

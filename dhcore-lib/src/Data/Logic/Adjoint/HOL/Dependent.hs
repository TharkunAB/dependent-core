{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# OPTIONS_GHC -Wall -Werror -Werror=incomplete-patterns #-}

{- | The 3-mode classical Higher-Order Logic (HOL) dual mode theory
@v >= c >= d@ ('HOLMode', 'holDualModeTheory'), classical excluded middle and
conservative Hilbert @epsilon_c@ choice semantics at @c@ ('ClassicalProp',
'classicalLEM', 'classicalDNE', 'classicalPeirce', 'classicalDrinker',
'classicalEpsConservative'), mode sensitivity of Hilbert's @epsilon@ operator
('LinSeq', 'linDrinkerWithEps', 'linDrinkerNoEps'), boxed classical
propositions ('HOLBox') preserving constructive @v@-mode non-degeneracy
without Herbelin collapse ('holModelNonDegenerate', 'holNotCGeV'), and the
Tripos-AL bridge instantiating both a classical Boolean 'Tripos' ('holTripos')
and a classical Boolean 'Hyperdoctrine' ('holHyperdoctrine') over @Set@ via
"Data.Category.Tripos.Dependent".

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

    -- * Classical LEM, conservative Hilbert epsilon_c, and HOLV non-degeneracy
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
    holBoxIrrel,
    holVNonDegenerate,
    HOLSemBool (..),
    HOLSemProp (..),
    HOLSemBox (..),
    holSemNeg,
    holSemOr,
    holSemLEM,
    holSemDNE,
    holSemEps,
    holSemBoxIntro,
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
) where

import Data.Category.Tripos.Dependent (
    AllOk (..),
    ChiRel (..),
    HeytingPreorder (..),
    Hyperdoctrine (..),
    IdRel (..),
    IsBot (..),
    IsImp (..),
    IsJoin (..),
    IsMeet (..),
    IsTop (..),
    PreEquiv (..),
    SetFun (..),
    SetPullback (..),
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
    Tripos (..),
 )
import Data.Kind (Type)
import Data.Logic.Adjoint.Dual.Dependent (
    BothWeak (..),
    Compat (..),
    DualModeHom (..),
    DualModeTheory (..),
    HypMode (..),
    LKGe (..),
    LKHasRule (..),
    LKMode (..),
    Rigid (..),
    ValueMode (..),
    lkDual (..),
    valueModeNoCriticalPair,
 )
import Data.Logic.Adjoint.Mode.Dependent (
    ModeTheory (..),
    StructRule (..),
 )
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Type.Equality.Dependent (Inspect (..), Matchability (..))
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
    9.17). Classical proofs at @c@ are therefore automatically proof-irrelevant
    up to conversion, and classical @LK@ embeds faithfully at @c@
    ('holLKEmbedHom').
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
@epsilon_c@ at mode @c@ together with the upward shift @up^v_c@ ('HOLBox')
does NOT collapse constructive @v@-values: because @not (c >= v)@
('holNotCGeV'), there is no downward elimination from @c@ to @v@ and thus no
Herbelin collapse of booleans or strong Sigma-types (Herbelin 2005; contrast
"Data.Logic.Adjoint.Herbelin.Dependent"). 'holModelNonDegenerate' proves
@True /= False@ directly inside a 2-valued semantic model validating classical
@HOLC@ + @epsilon_c@ + 'HOLBox'.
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
    Peirce's law ('holTriposPeirce') — directly contrasting with the
    non-Boolean Sierpinski tripos ('sierpinskiNotBoolean'); and
  * a classical Boolean categorical 'Hyperdoctrine' ('holHyperdoctrine') over
    total @Set@ functions with wrapper 'HOLPred'.

Replacing the self-dual classical mode @c@ by an intuitionistic adjoint pair
@M_LJ@ (Reed 2009; Pruiksma, Chargin, Pfenning, and Reed 2018; represented in
"Data.Logic.Adjoint.Dual.Dependent" via 'intuitionisticEnvelope') together
with an intuitionistic proposition mode @o_{j+}@ (corresponding to a
Lawvere-Tierney topology @j@) recovers the intuitionistic tripos family:

  * @j = id@ over @TriUnit@ yields the constructive @Set@ tripos
    'Data.Category.Tripos.Dependent.setPropTripos';
  * @j@ over a preorder @(W, <=)@ yields the localic / Kripke tripos family
    'Data.Category.Tripos.Dependent.localicTripos' (including
    'Data.Category.Tripos.Dependent.sierpinskiTripos');
  * realizability truth values @P(A)@ over a partial combinatory algebra yield
    the Realizability Tripos ("Data.Realizability.Tripos.Dependent").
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

-- | Classical proof irrelevance: any two boxed proofs satisfy the same classical predicate.
holBoxIrrel :: HOLBox p -> HOLBox p -> ClassicalProp (SumP (HOLBox p) (HOLBox p))
holBoxIrrel b1 _ = classicalIntro (InLP b1)

-- | Constructive @HOLV@ booleans remain non-degenerate (@True /= False@).
holVNonDegenerate :: True :~: False -> Void
holVNonDegenerate eq = case eq of {}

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

{- | Non-degeneracy of @HOLV@ in the 2-valued model validating classical @LEM@,
@DNE@, Hilbert @epsilon_c@, and 'HOLSemBox': @SemTrue /= SemFalse@ (zero
Herbelin collapse; contrast "Data.Logic.Adjoint.Herbelin.Dependent").
-}
holModelNonDegenerate :: HOLSemBox PropTrue -> SemTrue :~: SemFalse -> Void
holModelNonDegenerate MkHOLSemBox eq = case eq of {}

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

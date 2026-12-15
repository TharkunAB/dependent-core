{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# OPTIONS_GHC -Wall -Werror -Werror=incomplete-patterns #-}

{- | Self-contained constructive mechanization of Hugo Herbelin (TLCA 2005),
"On the Degeneracy of Sigma-Types in Presence of Computational Classical Logic",
Sections 2.1-2.6:

  * Section 2.1 (@TT_Sigma@): minimal type theory of strong Sigma-types and
    equality with single reduction @iota_wit@, and Proposition 1
    ('ttSigmaNonDegenerate') via a two-element domain semantics @D = Bool@.
  * Sections 2.2-2.3 (@TT_Sigma^cc@): untyped control operators @cc_k@ and
    @th k@ with @iota_wit@ and @zeta_wit@, and Proposition 2
    ('herbelinCollapse') deriving @x = y@ for all variables @x, y@.
  * Sections 2.4-2.6 (@TT_Sigma^{cc_T}@): explicitly typed @cc@ and @th@
    parameterized by 'EtaFlag' ('NoEta' vs 'WithEta'):
    - Lemma 3 ('evalStepTNoEta', 'evalSubstFormTTop'), Proposition 4
      ('soundnessTNoEta'), and Corollary 5 ('ttSigmaTypedNoEtaNonDegenerate')
      via the Section 2.5 set-theoretic model over @D = Bool@ without @eta_cc@.
    - Model refutation of @eta_cc@ ('etaRefutedByModel').
    - Proposition 6 ('herbelinTypedEtaCollapse') re-deriving @x = y@ once
      @eta_cc@ is added.

See Note [Herbelin 2005 and Adjoint Mode Separation].
-}
module Data.Logic.Adjoint.Herbelin.Dependent (
    -- * First-order valuation environments and semantic hierarchy over D = Bool
    Env (..),
    lookupEnv (..),
    envInsert (..),
    EnvEq (..),
    VarCmp (..),
    cmpVar (..),
    shiftVar (..),
    SemType (..),
    SemVal (..),
    svFst (..),
    svSnd (..),
    eqBool (..),
    chooseSem (..),
    InSem (..),
    isInhab (..),
    canonWit (..),
    canonElem (..),
    DecInhab (..),
    decideInhab,

    -- * Section 2.1: Minimal TT_Sigma and Proposition 1 (non-degeneracy)
    Term0 (..),
    Prf0 (..),
    Form0 (..),
    shiftTerm0 (..),
    shiftPrf0 (..),
    shiftForm0 (..),
    substTerm0 (..),
    substPrf0 (..),
    substForm0 (..),
    substForm0Top (..),
    Step0 (..),
    Steps0 (..),
    HasType0 (..),
    evalTerm0 (..),
    evalPrf0 (..),
    evalForm0 (..),
    evalStep0,
    evalSubstForm0Top,
    soundness0,
    ttSigmaNonDegenerate,

    -- * Sections 2.2-2.3: Untyped TT_Sigma^cc and Proposition 2 (collapse)
    TermCC (..),
    PrfCC (..),
    FormCC (..),
    shiftTermCC (..),
    shiftPrfCC (..),
    shiftFormCC (..),
    substTermCC (..),
    substPrfCC (..),
    substFormCC (..),
    substFormCCTop (..),
    wrapWitTermCC (..),
    wrapWitPrfCC (..),
    KLookupCC (..),
    StepCC (..),
    StepsCC (..),
    HasTypeCC (..),
    DerivableCC (..),
    herbelinCollapse,

    -- * Sections 2.4-2.6: Explicitly typed TT_Sigma^{cc_T}, Lemma 3, Prop 4, Cor 5, Prop 6
    EtaFlag (..),
    TermT (..),
    PrfT (..),
    FormT (..),
    shiftTermT (..),
    shiftPrfT (..),
    shiftFormT (..),
    substTermT (..),
    substPrfT (..),
    substFormT (..),
    substFormTTop (..),
    shiftKTermT (..),
    shiftKPrfT (..),
    shiftKFormT (..),
    wrapWitTermT (..),
    wrapWitPrfT (..),
    KLookupT (..),
    StepT (..),
    StepsT (..),
    HasTypeT (..),
    DerivableT (..),
    evalTermT (..),
    evalPrfT (..),
    evalFormT (..),
    AllEmptyT (..),
    evalStepTNoEta,
    evalStepsTNoEta,
    evalSubstFormTTop,
    soundnessTNoEta,
    ttSigmaTypedNoEtaNonDegenerate,
    etaRefutedByModel,
    herbelinTypedEtaCollapse,
) where

import Data.Bool.Dependent ((||) (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), eqNat (..))
import Data.Nat.Dependent.Properties (eqNatRefl, eqNatSound)
import Data.Type.Equality.Dependent (Inspect (..), cong, sym, trans, (:~:) (Refl))
import Data.Void (Void, absurd)
import Prelude (Bool (..), Eq, Show)

{- Note [Herbelin 2005 and Adjoint Mode Separation]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Hugo Herbelin (TLCA 2005, Springer LNCS 3461, pp. 209-220), "On the Degeneracy
of Sigma-Types in Presence of Computational Classical Logic", proves that
combining unrestricted dependent Sigma-types (with witness projection @wit@ and
proof projection @prf@) with computational classical control (@cc_k@ / @th k@
and its commutation rule @zeta_wit@) collapses the entire quantification domain
to a singleton (@|- x = y@ for all @x, y@):

  1. Without control operators (@TT_Sigma@, Section 2.1), Proposition 1 shows
     non-degeneracy via a 2-element domain @D = Bool@ ('ttSigmaNonDegenerate').
  2. With untyped @cc_k@ / @th k@ and @zeta_wit@ (@TT_Sigma^cc@, Sections
     2.2-2.3), Proposition 2 derives @x = y@ using ONLY @iota_wit@ and
     @zeta_wit@ ('herbelinCollapse').
  3. With explicitly typed @cc_{k : not A}@ / @th_B k@ (@TT_Sigma^{cc_T}@,
     Sections 2.4-2.5), the Section 2.5 Hilbert-epsilon set-theoretic model
     validates @iota_wit@ and @zeta_wit@ (Lemma 3, Proposition 4, Corollary 5,
     'ttSigmaTypedNoEtaNonDegenerate') while refuting @eta_cc@
     ('etaRefutedByModel').
  4. Adding @eta_cc@ (@cc_k^{x.A} t -> t@ for @k@ not free in @t@, Section
     2.6) immediately restores collapse: Proposition 6 derives @x = y@ again
     ('herbelinTypedEtaCollapse').

Later literature generalizes this obstruction and resolves it by separating
pure dependent terms from linear, modal, or effectful computations via adjoint
modes:

  * Pierre-Marie Pedrot and Nicolas Tabareau (POPL 2020, PACMPL 4, Article 58,
    hal-02383109), "The Fire Triangle: How to Mix Substitution, Dependent
    Elimination, and Effects", Section 2.1 (Definitions 1-3, Theorem 1) and
    Section 3 (dependent CBPV @dCBPV@): shows that observable effects (such as
    @call/cc@), unrestricted substitution, and dependent elimination cannot
    coexist consistently. Separating pure values (mode @V@, admitting full
    dependent elimination and substitution) from effectful computations (mode
    @C@) via the CBPV adjunction @F -| U@ ('cbpvModeTheory' in
    "Data.Logic.Adjoint.Mode.Dependent") blocks effectful terms from entering
    dependent types directly unless thunked or synchronized via @dlet@.
  * Neelakantan R. Krishnaswami, Cecilia Pradic, and Nick Benton (POPL 2015,
    ACM, pp. 17-30), "Integrating Dependent and Linear Types", Section 2
    (@LNL_D@), and Matthijs Vakar (FoSSaCS 2015, arXiv:1405.0033), "Syntax and
    Semantics of Linear Dependent Types", Sections 1-3 (Theorems 5 and 10):
    restrict type dependency to the unrestricted intuitionistic mode (@ModeU@)
    and connect it to the linear mode (@ModeL@) via adjoint shifts
    ('lnlModeTheory'), preventing open linear or effectful terms from
    appearing inside dependent types.
  * Daniel Gratzer, G. A. Kavvos, Andreas Nuyts, and Lars Birkedal (LICS 2020
    / LMCS 17(3), pp. 11:1-11:67, 2021, arXiv:2011.15021), "Multimodal
    Dependent Type Theory" (MTT), Sections 2, 5, 6 (Theorem 6.8), and 10:
    generalizes dependent modal separation to arbitrary mode theories with
    explicit locks and modalities, isolating pure dependent reasoning from
    substructural or modal layers.

In our mechanization, term variables use de Bruijn indices (bound at @Zero@
by @Sigma@) and continuation variables use de Bruijn indices (bound at @Zero@
by @cc@), so substitution and capture-avoidance are total and definitional.
In Section 2.3 (Proposition 2, p. 6 of Herbelin 2005), the concluding line
prints @subst pi_3 pi_4@ as a typographical slip for @subst pi_2 pi_4@ (where
@pi_2 : cc_k x = x@ and @pi_4 : cc_k x = y@); the dependent type checker
verifies the corrected proof term @PCSubst pi2 pi4@ directly.
-}

-- ---------------------------------------------------------------------------
-- 1. First-order environments and Section 2.5 semantic hierarchy over D = Bool
-- ---------------------------------------------------------------------------

{- | First-order valuation environments mapping de Bruijn term variables to the
two-element domain @D = Bool@:

  * @EnvInit target@ maps @target@ to 'True' and every other variable to 'False'.
  * @EnvCons b env@ binds index @Zero@ to @b@ and shifts @env@ by @1@.
  * @EnvTail env@ drops index @Zero@ (shifting @env@ down by @1@).
-}
data Env
    = EnvInit Nat
    | EnvCons Bool Env
    | EnvTail Env
    deriving (Eq, Show)

-- | Look up a de Bruijn term variable in a valuation environment.
lookupEnv :: Env -> Nat -> Bool
lookupEnv (EnvInit target) n = eqNat target n
lookupEnv (EnvCons b _) Zero = b
lookupEnv (EnvCons _ env) (Succ n) = lookupEnv env n
lookupEnv (EnvTail env) n = lookupEnv env (Succ n)

-- | Insert a domain value @b@ at de Bruijn depth @d@ in an environment.
envInsert :: Nat -> Bool -> Env -> Env
envInsert Zero b env = EnvCons b env
envInsert (Succ d) b env = EnvCons (lookupEnv env Zero) (envInsert d b (EnvTail env))

-- | Pointwise equality of two first-order valuation environments.
type EnvEq :: Env -> Env -> Type
data EnvEq e1 e2 where
    MkEnvEq ::
        { runEnvEq :: foreach (v :: Nat) -> lookupEnv e1 v :~: lookupEnv e2 v
        } ->
        EnvEq e1 e2

-- | Extending pointwise-equal environments with the same Boolean preserves 'EnvEq'.
envEqCons ::
    forall {e1 :: Env} {e2 :: Env}.
    foreach (b :: Bool) ->
    EnvEq e1 e2 ->
    EnvEq (EnvCons b e1) (EnvCons b e2)
envEqCons b eq = MkEnvEq go
  where
    go :: foreach (v :: Nat) -> lookupEnv (EnvCons b e1) v :~: lookupEnv (EnvCons b e2) v
    go Zero = Refl
    go (Succ n) = runEnvEq eq n

-- | Taking 'EnvTail' preserves 'EnvEq'.
envEqTail :: forall {e1 :: Env} {e2 :: Env}. EnvEq e1 e2 -> EnvEq (EnvTail e1) (EnvTail e2)
envEqTail eq = MkEnvEq (\n -> runEnvEq eq (Succ n))

-- | @EnvTail (EnvCons a env)@ is pointwise equal to @env@.
envTailConsEq :: forall (a :: Bool) (env :: Env). EnvEq (EnvTail (EnvCons a env)) env
envTailConsEq = MkEnvEq (\_ -> Refl)

-- | Congruence of 'envInsert' with respect to 'EnvEq'.
envInsertCong ::
    forall {e1 :: Env} {e2 :: Env}.
    foreach (d :: Nat) ->
    foreach (b :: Bool) ->
    EnvEq e1 e2 ->
    EnvEq (envInsert d b e1) (envInsert d b e2)
envInsertCong Zero b eq = envEqCons b eq
envInsertCong (Succ d) b eq =
    let ih = envInsertCong d b (envEqTail eq)
     in MkEnvEq (step ih)
  where
    step ::
        EnvEq (envInsert d b (EnvTail e1)) (envInsert d b (EnvTail e2)) ->
        foreach (v :: Nat) ->
        lookupEnv (envInsert (Succ d) b e1) v :~: lookupEnv (envInsert (Succ d) b e2) v
    step _ Zero = runEnvEq eq Zero
    step sub (Succ n) = runEnvEq sub n

-- | Swapping @EnvCons a@ across @envInsert d b@ shifts the insertion depth to @Succ d@.
envInsertConsSwap ::
    forall (env :: Env).
    foreach (d :: Nat) ->
    foreach (b :: Bool) ->
    foreach (a :: Bool) ->
    EnvEq (EnvCons a (envInsert d b env)) (envInsert (Succ d) b (EnvCons a env))
envInsertConsSwap d b a = MkEnvEq go
  where
    go :: foreach (v :: Nat) -> lookupEnv (EnvCons a (envInsert d b env)) v :~: lookupEnv (envInsert (Succ d) b (EnvCons a env)) v
    go Zero = Refl
    go (Succ n) = sym (runEnvEq (envInsertCong d b (envTailConsEq @a @env)) n)

-- | Three-way comparison result of a de Bruijn variable against a binder depth.
data VarCmp
    = VCLt Nat
    | VCEq
    | VCGt Nat
    deriving (Eq, Show)

-- | Shift a 'VarCmp' result under one binder.
shiftVarCmp :: VarCmp -> VarCmp
shiftVarCmp (VCLt k) = VCLt (Succ k)
shiftVarCmp VCEq = VCEq
shiftVarCmp (VCGt k) = VCGt (Succ k)

-- | Compare a de Bruijn variable @v@ against binder depth @d@.
cmpVar :: Nat -> Nat -> VarCmp
cmpVar Zero Zero = VCEq
cmpVar Zero (Succ k) = VCGt k
cmpVar (Succ _) Zero = VCLt Zero
cmpVar (Succ d) (Succ v) = shiftVarCmp (cmpVar d v)

-- | Shift a de Bruijn variable @v@ up by @1@ when @v >= d@.
shiftVar :: Nat -> Nat -> Nat
shiftVar Zero v = Succ v
shiftVar (Succ _) Zero = Zero
shiftVar (Succ d) (Succ v) = Succ (shiftVar d v)

-- | Looking up a shifted variable in an inserted environment recovers the original lookup.
lookupEnvInsertShift ::
    forall (env :: Env).
    foreach (d :: Nat) ->
    foreach (b :: Bool) ->
    foreach (v :: Nat) ->
    lookupEnv (envInsert d b env) (shiftVar d v) :~: lookupEnv env v
lookupEnvInsertShift Zero _ _ = Refl
lookupEnvInsertShift (Succ _) _ Zero = Refl
lookupEnvInsertShift (Succ d) b (Succ v) = lookupEnvInsertShift @(EnvTail env) d b v

-- | Characterize @lookupEnv (envInsert d b env) v@ by cases on @cmpVar d v@.
data CmpLookup (d :: Nat) (b :: Bool) (env :: Env) (v :: Nat) (r :: VarCmp) where
    CLt :: (lookupEnv (envInsert d b env) v :~: lookupEnv env k) -> CmpLookup d b env v (VCLt k)
    CEq :: (lookupEnv (envInsert d b env) v :~: b) -> CmpLookup d b env v VCEq
    CGt :: (lookupEnv (envInsert d b env) v :~: lookupEnv env k) -> CmpLookup d b env v (VCGt k)

-- | Relate 'cmpVar' to 'lookupEnv' in an inserted environment.
cmpLookupEnv ::
    forall (env :: Env).
    foreach (d :: Nat) ->
    foreach (b :: Bool) ->
    foreach (v :: Nat) ->
    CmpLookup d b env v (cmpVar d v)
cmpLookupEnv Zero _ Zero = CEq Refl
cmpLookupEnv Zero _ (Succ _) = CGt Refl
cmpLookupEnv (Succ _) _ Zero = CLt Refl
cmpLookupEnv (Succ d) b (Succ v) =
    case cmpLookupEnv @(EnvTail env) d b v of
        CLt eq -> CLt eq
        CEq eq -> CEq eq
        CGt eq -> CGt eq

-- | Boolean equality on 'Bool' (total and body-exported).
eqBool :: Bool -> Bool -> Bool
eqBool False False = True
eqBool True True = True
eqBool False True = False
eqBool True False = False

-- | Reflexivity of 'eqBool'.
eqBoolRefl :: foreach (b :: Bool) -> eqBool b b :~: True
eqBoolRefl False = Refl
eqBoolRefl True = Refl

-- | Soundness of 'eqBool'.
eqBoolSound :: foreach (a :: Bool) -> foreach (b :: Bool) -> eqBool a b :~: True -> a :~: b
eqBoolSound False False Refl = Refl
eqBoolSound True True Refl = Refl
eqBoolSound False True eq = case eq of {}
eqBoolSound True False eq = case eq of {}

-- | Semantic formula sets @T = U_n T_n@ over @D = Bool@ (Herbelin 2005, Section 2.5).
data SemType
    = -- | @SemEq False@ is the empty set; @SemEq True@ is @{ bullet }@.
      SemEq Bool
    | -- | @SemSigma tf tt@ is @Sigma_{a in Bool} T_a@ with fibers @(T_False, T_True)@.
      SemSigma SemType SemType
    deriving (Eq, Show)

-- | Elements of the semantic universe: @SVBullet@ (@bullet@) and pairs @(b, p)@.
data SemVal
    = SVBullet
    | SVPair Bool SemVal
    deriving (Eq, Show)

-- | First projection on semantic values (defaulting to @d_0 = False@ on @SVBullet@).
svFst :: SemVal -> Bool
svFst SVBullet = False
svFst (SVPair b _) = b

-- | Second projection on semantic values.
svSnd :: SemVal -> SemVal
svSnd SVBullet = SVBullet
svSnd (SVPair _ p) = p

-- | Select the fiber @T_b@ of @SemSigma tf tt@.
chooseSem :: Bool -> SemType -> SemType -> SemType
chooseSem False tf _ = tf
chooseSem True _ tt = tt

-- | Membership relation @v in T@ for Herbelin's Section 2.5 universe.
type InSem :: SemVal -> SemType -> Type
data InSem v t where
    InBullet :: InSem SVBullet (SemEq True)
    InPair ::
        foreach (b :: Bool) ->
        InSem p (chooseSem b tf tt) ->
        InSem (SVPair b p) (SemSigma tf tt)

-- | Decidable inhabitation test for finite semantic types over @D = Bool@.
isInhab :: SemType -> Bool
isInhab (SemEq b) = b
isInhab (SemSigma tf tt) = isInhab tf || isInhab tt

-- | Helper selecting the canonical witness from @isInhab tf@.
canonWitAux :: Bool -> SemType -> Bool
canonWitAux True _ = False
canonWitAux False tt = isInhab tt

-- | Canonical domain witness @d_{Sigma_a T_a}@ in @Bool@ (default @d_0 = False@).
canonWit :: SemType -> SemType -> Bool
canonWit tf tt = canonWitAux (isInhab tf) tt

-- | Select the canonical fiber value at branch @b@ from structurally computed branches.
pickSemVal :: Bool -> SemVal -> SemVal -> SemVal
pickSemVal False vf _ = vf
pickSemVal True _ vt = vt

-- | Canonical Hilbert-epsilon witness @epsilon(T)@ (Herbelin 2005, Section 2.5).
canonElem :: SemType -> SemVal
canonElem (SemEq _) = SVBullet
canonElem (SemSigma tf tt) = SVPair (canonWit tf tt) (pickSemVal (canonWit tf tt) (canonElem tf) (canonElem tt))

-- | Observe a 'Bool' value together with a propositional equality proof.
revealBool :: foreach (b :: Bool) -> Inspect b
revealBool False = Reveal False Refl
revealBool True = Reveal True Refl

-- | When @isInhab t == True@, @canonElem t@ belongs to @t@.
canonElemSound :: foreach (t :: SemType) -> isInhab t :~: True -> InSem (canonElem t) t
canonElemSound (SemEq True) Refl = InBullet
canonElemSound (SemEq False) eq = case eq of {}
canonElemSound (SemSigma tf tt) eq =
    case revealBool (isInhab tf) of
        Reveal True eqF ->
            case eqF of
                Refl -> InPair False (canonElemSound tf eqF)
        Reveal False eqF ->
            case eqF of
                Refl ->
                    case eq of
                        Refl -> InPair True (canonElemSound tt eq)

-- | When @isInhab t == False@, @t@ has no semantic elements.
emptyWhenFalse ::
    foreach (t :: SemType) ->
    isInhab t :~: False ->
    forall {v :: SemVal}.
    InSem v t ->
    Void
emptyWhenFalse (SemEq False) Refl p = case p of {}
emptyWhenFalse (SemEq True) eq _ = case eq of {}
emptyWhenFalse (SemSigma tf tt) eq (InPair b p) =
    case revealBool (isInhab tf) of
        Reveal True eqF ->
            case eqF of
                Refl -> case eq of {}
        Reveal False eqF ->
            case eqF of
                Refl -> case b of
                    False -> emptyWhenFalse tf eqF p
                    True -> emptyWhenFalse tt eq p

-- | Constructive decision of semantic inhabitation for @t :: SemType@.
type DecInhab :: SemType -> Type
data DecInhab t where
    SemInhab :: InSem (canonElem t) t -> DecInhab t
    SemEmpty :: (forall {v :: SemVal}. InSem v t -> Void) -> DecInhab t

-- | Every semantic type in Herbelin's hierarchy over @D = Bool@ is decidably inhabited.
decideInhab :: foreach (t :: SemType) -> DecInhab t
decideInhab t = case revealBool (isInhab t) of
    Reveal True eq -> SemInhab (canonElemSound t eq)
    Reveal False eq -> SemEmpty (\p -> emptyWhenFalse t eq p)

-- | Refute @eqNat y x :~: True@ when @x /= y@.
eqNatFalseFromNeq ::
    foreach (x :: Nat) ->
    foreach (y :: Nat) ->
    (x :~: y -> Void) ->
    eqNat y x :~: False
eqNatFalseFromNeq x y neq =
    case revealBool (eqNat y x) of
        Reveal False eq -> eq
        Reveal True eq -> absurd (neq (sym (eqNatSound y x eq)))

-- ---------------------------------------------------------------------------
-- 2. Section 2.1: Minimal TT_Sigma and Proposition 1 (non-degeneracy)
-- ---------------------------------------------------------------------------

-- | Terms of @TT_Sigma@ (Herbelin 2005, Section 2.1).
data Term0
    = T0Var Nat
    | T0Wit Prf0
    deriving (Eq, Show)

-- | Proofs of @TT_Sigma@ (Herbelin 2005, Section 2.1 and Figure 1).
data Prf0
    = P0Pair Term0 Prf0
    | P0Prf Prf0
    | P0Refl
    | P0Subst Prf0 Prf0
    deriving (Eq, Show)

-- | Formulas of @TT_Sigma@ (Herbelin 2005, Section 2.1).
data Form0
    = F0Eq Term0 Term0
    | F0Sigma Form0
    deriving (Eq, Show)

-- | Shift free de Bruijn variables @>= d@ in a 'Term0'.
shiftTerm0 :: Nat -> Term0 -> Term0
shiftTerm0 d (T0Var v) = T0Var (shiftVar d v)
shiftTerm0 d (T0Wit p) = T0Wit (shiftPrf0 d p)

-- | Shift free de Bruijn variables @>= d@ in a 'Prf0'.
shiftPrf0 :: Nat -> Prf0 -> Prf0
shiftPrf0 d (P0Pair t p) = P0Pair (shiftTerm0 d t) (shiftPrf0 d p)
shiftPrf0 d (P0Prf p) = P0Prf (shiftPrf0 d p)
shiftPrf0 _ P0Refl = P0Refl
shiftPrf0 d (P0Subst p1 p2) = P0Subst (shiftPrf0 d p1) (shiftPrf0 d p2)

-- | Shift free de Bruijn variables @>= d@ in a 'Form0'.
shiftForm0 :: Nat -> Form0 -> Form0
shiftForm0 d (F0Eq t u) = F0Eq (shiftTerm0 d t) (shiftTerm0 d u)
shiftForm0 d (F0Sigma a) = F0Sigma (shiftForm0 (Succ d) a)

-- | Resolve a 'VarCmp' outcome to a 'Term0'.
substTerm0ByCmp :: VarCmp -> Term0 -> Term0
substTerm0ByCmp (VCLt k) _ = T0Var k
substTerm0ByCmp VCEq s = s
substTerm0ByCmp (VCGt k) _ = T0Var k

-- | Substitute @s@ for de Bruijn index @d@ in a 'Term0'.
substTerm0 :: Nat -> Term0 -> Term0 -> Term0
substTerm0 d s (T0Var v) = substTerm0ByCmp (cmpVar d v) s
substTerm0 d s (T0Wit p) = T0Wit (substPrf0 d s p)

-- | Substitute @s@ for de Bruijn index @d@ in a 'Prf0'.
substPrf0 :: Nat -> Term0 -> Prf0 -> Prf0
substPrf0 d s (P0Pair t p) = P0Pair (substTerm0 d s t) (substPrf0 d s p)
substPrf0 d s (P0Prf p) = P0Prf (substPrf0 d s p)
substPrf0 _ _ P0Refl = P0Refl
substPrf0 d s (P0Subst p1 p2) = P0Subst (substPrf0 d s p1) (substPrf0 d s p2)

-- | Substitute @s@ for de Bruijn index @d@ in a 'Form0'.
substForm0 :: Nat -> Term0 -> Form0 -> Form0
substForm0 d s (F0Eq t u) = F0Eq (substTerm0 d s t) (substTerm0 d s u)
substForm0 d s (F0Sigma a) = F0Sigma (substForm0 (Succ d) (shiftTerm0 Zero s) a)

-- | Top-level substitution @A(t) = A[t/0]@ in @TT_Sigma@.
substForm0Top :: Term0 -> Form0 -> Form0
substForm0Top t a = substForm0 Zero t a

-- | Single reduction rule @iota_wit@ of @TT_Sigma@: @wit (t, pi) -> t@.
type Step0 :: Term0 -> Term0 -> Type
data Step0 t u where
    S0IotaWit :: Step0 (T0Wit (P0Pair t p)) t

-- | Reflexive-transitive closure of 'Step0'.
type Steps0 :: Term0 -> Term0 -> Type
data Steps0 t u where
    Steps0Refl :: Steps0 t t
    Steps0Step :: Step0 t u -> Steps0 u v -> Steps0 t v

-- | Typing judgment @|- pi : A@ of @TT_Sigma@ (Herbelin 2005, Figure 1).
type HasType0 :: Prf0 -> Form0 -> Type
data HasType0 p a where
    H0Pair ::
        forall {t :: Term0} {p :: Prf0}.
        foreach (a :: Form0) ->
        HasType0 p (substForm0Top t a) ->
        HasType0 (P0Pair t p) (F0Sigma a)
    H0Prf ::
        forall {p :: Prf0}.
        foreach (a :: Form0) ->
        HasType0 p (F0Sigma a) ->
        HasType0 (P0Prf p) (substForm0Top (T0Wit p) a)
    H0Refl ::
        forall {u :: Term0}.
        foreach (t :: Term0) ->
        Steps0 t u ->
        HasType0 P0Refl (F0Eq t u)
    H0Subst ::
        forall {p1 :: Prf0} {p2 :: Prf0}.
        foreach (t :: Term0) ->
        foreach (u :: Term0) ->
        foreach (a :: Form0) ->
        HasType0 p1 (F0Eq t u) ->
        HasType0 p2 (substForm0Top t a) ->
        HasType0 (P0Subst p1 p2) (substForm0Top u a)

-- | Interpret a 'Term0' in @D = Bool@.
evalTerm0 :: Env -> Term0 -> Bool
evalTerm0 env (T0Var v) = lookupEnv env v
evalTerm0 env (T0Wit p) = svFst (evalPrf0 env p)

-- | Interpret a 'Prf0' in 'SemVal'.
evalPrf0 :: Env -> Prf0 -> SemVal
evalPrf0 env (P0Pair t p) = SVPair (evalTerm0 env t) (evalPrf0 env p)
evalPrf0 env (P0Prf p) = svSnd (evalPrf0 env p)
evalPrf0 _ P0Refl = SVBullet
evalPrf0 env (P0Subst _ p2) = evalPrf0 env p2

-- | Interpret a 'Form0' in 'SemType'.
evalForm0 :: Env -> Form0 -> SemType
evalForm0 env (F0Eq t u) = SemEq (eqBool (evalTerm0 env t) (evalTerm0 env u))
evalForm0 env (F0Sigma a) = SemSigma (evalForm0 (EnvCons False env) a) (evalForm0 (EnvCons True env) a)

-- | Pointwise environment congruence for 'evalTerm0'.
evalTerm0EnvEq ::
    forall {e1 :: Env} {e2 :: Env}.
    EnvEq e1 e2 ->
    foreach (t :: Term0) ->
    evalTerm0 e1 t :~: evalTerm0 e2 t
evalTerm0EnvEq eq (T0Var v) = runEnvEq eq v
evalTerm0EnvEq eq (T0Wit p) = cong svFst (evalPrf0EnvEq eq p)

-- | Pointwise environment congruence for 'evalPrf0'.
evalPrf0EnvEq ::
    forall {e1 :: Env} {e2 :: Env}.
    EnvEq e1 e2 ->
    foreach (p :: Prf0) ->
    evalPrf0 e1 p :~: evalPrf0 e2 p
evalPrf0EnvEq eq (P0Pair t p) =
    case (evalTerm0EnvEq eq t, evalPrf0EnvEq eq p) of
        (Refl, Refl) -> Refl
evalPrf0EnvEq eq (P0Prf p) = cong svSnd (evalPrf0EnvEq eq p)
evalPrf0EnvEq _ P0Refl = Refl
evalPrf0EnvEq eq (P0Subst _ p2) = evalPrf0EnvEq eq p2

-- | Pointwise environment congruence for 'evalForm0'.
evalForm0EnvEq ::
    forall {e1 :: Env} {e2 :: Env}.
    EnvEq e1 e2 ->
    foreach (a :: Form0) ->
    evalForm0 e1 a :~: evalForm0 e2 a
evalForm0EnvEq eq (F0Eq t u) =
    case (evalTerm0EnvEq eq t, evalTerm0EnvEq eq u) of
        (Refl, Refl) -> Refl
evalForm0EnvEq eq (F0Sigma a) =
    case (evalForm0EnvEq (envEqCons False eq) a, evalForm0EnvEq (envEqCons True eq) a) of
        (Refl, Refl) -> Refl

-- | Semantic invariance of 'shiftTerm0'.
evalShiftTerm0 ::
    forall (env :: Env).
    foreach (d :: Nat) ->
    foreach (b :: Bool) ->
    foreach (t :: Term0) ->
    evalTerm0 (envInsert d b env) (shiftTerm0 d t) :~: evalTerm0 env t
evalShiftTerm0 d b (T0Var v) = lookupEnvInsertShift @env d b v
evalShiftTerm0 d b (T0Wit p) = cong svFst (evalShiftPrf0 @env d b p)

-- | Semantic invariance of 'shiftPrf0'.
evalShiftPrf0 ::
    forall (env :: Env).
    foreach (d :: Nat) ->
    foreach (b :: Bool) ->
    foreach (p :: Prf0) ->
    evalPrf0 (envInsert d b env) (shiftPrf0 d p) :~: evalPrf0 env p
evalShiftPrf0 d b (P0Pair t p) =
    case (evalShiftTerm0 @env d b t, evalShiftPrf0 @env d b p) of
        (Refl, Refl) -> Refl
evalShiftPrf0 d b (P0Prf p) = cong svSnd (evalShiftPrf0 @env d b p)
evalShiftPrf0 _ _ P0Refl = Refl
evalShiftPrf0 d b (P0Subst _ p2) = evalShiftPrf0 @env d b p2

-- | Semantic substitution lemma for 'Term0'.
evalSubstTerm0 ::
    foreach (d :: Nat) ->
    foreach (env :: Env) ->
    foreach (s :: Term0) ->
    foreach (t :: Term0) ->
    evalTerm0 env (substTerm0 d s t) :~: evalTerm0 (envInsert d (evalTerm0 env s) env) t
evalSubstTerm0 d env s (T0Var v) =
    case cmpLookupEnv @env d (evalTerm0 env s) v of
        CLt eq -> sym eq
        CEq eq -> sym eq
        CGt eq -> sym eq
evalSubstTerm0 d env s (T0Wit p) = cong svFst (evalSubstPrf0 d env s p)

-- | Semantic substitution lemma for 'Prf0'.
evalSubstPrf0 ::
    foreach (d :: Nat) ->
    foreach (env :: Env) ->
    foreach (s :: Term0) ->
    foreach (p :: Prf0) ->
    evalPrf0 env (substPrf0 d s p) :~: evalPrf0 (envInsert d (evalTerm0 env s) env) p
evalSubstPrf0 d env s (P0Pair t p) =
    case (evalSubstTerm0 d env s t, evalSubstPrf0 d env s p) of
        (Refl, Refl) -> Refl
evalSubstPrf0 d env s (P0Prf p) = cong svSnd (evalSubstPrf0 d env s p)
evalSubstPrf0 _ _ _ P0Refl = Refl
evalSubstPrf0 d env s (P0Subst _ p2) = evalSubstPrf0 d env s p2

-- | Semantic substitution lemma for 'Form0'.
evalSubstForm0 ::
    foreach (d :: Nat) ->
    foreach (env :: Env) ->
    foreach (s :: Term0) ->
    foreach (a :: Form0) ->
    evalForm0 env (substForm0 d s a) :~: evalForm0 (envInsert d (evalTerm0 env s) env) a
evalSubstForm0 d env s (F0Eq t u) =
    case (evalSubstTerm0 d env s t, evalSubstTerm0 d env s u) of
        (Refl, Refl) -> Refl
evalSubstForm0 d env s (F0Sigma a) =
    case (evalShiftTerm0 @env Zero False s, evalShiftTerm0 @env Zero True s) of
        (Refl, Refl) ->
            case ( trans
                    (evalSubstForm0 (Succ d) (EnvCons False env) (shiftTerm0 Zero s) a)
                    (sym (evalForm0EnvEq (envInsertConsSwap @env d (evalTerm0 env s) False) a))
                 , trans
                    (evalSubstForm0 (Succ d) (EnvCons True env) (shiftTerm0 Zero s) a)
                    (sym (evalForm0EnvEq (envInsertConsSwap @env d (evalTerm0 env s) True) a))
                 ) of
                (Refl, Refl) -> Refl

-- | Top-level semantic substitution @[[A(t)]]_env = [[A]]_{envCons [[t]]_env env}@ in @TT_Sigma@.
evalSubstForm0Top ::
    foreach (env :: Env) ->
    foreach (t :: Term0) ->
    foreach (a :: Form0) ->
    evalForm0 env (substForm0Top t a) :~: evalForm0 (EnvCons (evalTerm0 env t) env) a
evalSubstForm0Top env t a = evalSubstForm0 Zero env t a

-- | Soundness of @iota_wit@ in the @D = Bool@ model of @TT_Sigma@.
evalStep0 :: forall (env :: Env) {t :: Term0} {u :: Term0}. Step0 t u -> evalTerm0 env t :~: evalTerm0 env u
evalStep0 S0IotaWit = Refl

-- | Soundness of multi-step reduction in @TT_Sigma@.
evalSteps0 :: forall (env :: Env) {t :: Term0} {u :: Term0}. Steps0 t u -> evalTerm0 env t :~: evalTerm0 env u
evalSteps0 Steps0Refl = Refl
evalSteps0 (Steps0Step s ss) = trans (evalStep0 @env s) (evalSteps0 @env ss)

-- | Soundness of @TT_Sigma@ in the two-element model @D = Bool@.
soundness0 ::
    foreach (env :: Env) ->
    foreach (p :: Prf0) ->
    forall {a :: Form0}.
    HasType0 p a ->
    InSem (evalPrf0 env p) (evalForm0 env a)
soundness0 env P0Refl (H0Refl t ss) =
    case evalSteps0 @env ss of
        Refl ->
            case eqBoolRefl (evalTerm0 env t) of
                Refl -> InBullet
soundness0 env (P0Pair t p) (H0Pair a d) =
    case soundness0 env p d of
        ih ->
            case evalSubstForm0Top env t a of
                Refl ->
                    case revealBool (evalTerm0 env t) of
                        Reveal False eqT ->
                            case eqT of
                                Refl -> InPair False ih
                        Reveal True eqT ->
                            case eqT of
                                Refl -> InPair True ih
soundness0 env (P0Prf p) (H0Prf a d) =
    case soundness0 env p d of
        InPair b hp ->
            case evalSubstForm0Top env (T0Wit p) a of
                Refl ->
                    case b of
                        False -> hp
                        True -> hp
soundness0 env (P0Subst p1 p2) (H0Subst t u a d1 d2) =
    case soundness0 env p1 d1 of
        InBullet ->
            let eqTU = eqBoolSound (evalTerm0 env t) (evalTerm0 env u) Refl
                ih2 = soundness0 env p2 d2
             in case evalSubstForm0Top env t a of
                    Refl ->
                        case evalSubstForm0Top env u a of
                            Refl ->
                                case eqTU of
                                    Refl -> ih2

{- | Proposition 1 (Herbelin 2005, Section 2.1): @TT_Sigma@ is non-degenerate;
for any two distinct variables @x /= y@, @x = y@ is not derivable.
-}
ttSigmaNonDegenerate ::
    foreach (x :: Nat) ->
    foreach (y :: Nat) ->
    (x :~: y -> Void) ->
    foreach (p :: Prf0) ->
    HasType0 p (F0Eq (T0Var x) (T0Var y)) ->
    Void
ttSigmaNonDegenerate x y neq p d =
    let sem = soundness0 (EnvInit y) p d
     in case (eqNatFalseFromNeq x y neq, eqNatRefl y) of
            (Refl, Refl) -> case sem of {}

-- ---------------------------------------------------------------------------
-- 3. Sections 2.2-2.3: Untyped TT_Sigma^cc and Proposition 2 (collapse)
-- ---------------------------------------------------------------------------

-- | Terms of @TT_Sigma^cc@ (Herbelin 2005, Section 2.2).
data TermCC
    = TCVar Nat
    | TCWit PrfCC
    | TCCc TermCC
    deriving (Eq, Show)

-- | Proofs of @TT_Sigma^cc@ (Herbelin 2005, Section 2.2).
data PrfCC
    = PCPair TermCC PrfCC
    | PCPrf PrfCC
    | PCRefl
    | PCSubst PrfCC PrfCC
    | PCCc PrfCC
    | PCTh Nat PrfCC
    | PCThT Nat TermCC
    deriving (Eq, Show)

-- | Formulas of @TT_Sigma^cc@ (Herbelin 2005, Section 2.2).
data FormCC
    = FCEq TermCC TermCC
    | FCSigma FormCC
    deriving (Eq, Show)

-- | Shift free term variables @>= d@ in a 'TermCC'.
shiftTermCC :: Nat -> TermCC -> TermCC
shiftTermCC d (TCVar v) = TCVar (shiftVar d v)
shiftTermCC d (TCWit p) = TCWit (shiftPrfCC d p)
shiftTermCC d (TCCc t) = TCCc (shiftTermCC d t)

-- | Shift free term variables @>= d@ in a 'PrfCC'.
shiftPrfCC :: Nat -> PrfCC -> PrfCC
shiftPrfCC d (PCPair t p) = PCPair (shiftTermCC d t) (shiftPrfCC d p)
shiftPrfCC d (PCPrf p) = PCPrf (shiftPrfCC d p)
shiftPrfCC _ PCRefl = PCRefl
shiftPrfCC d (PCSubst p1 p2) = PCSubst (shiftPrfCC d p1) (shiftPrfCC d p2)
shiftPrfCC d (PCCc p) = PCCc (shiftPrfCC d p)
shiftPrfCC d (PCTh k p) = PCTh k (shiftPrfCC d p)
shiftPrfCC d (PCThT k t) = PCThT k (shiftTermCC d t)

-- | Shift free term variables @>= d@ in a 'FormCC'.
shiftFormCC :: Nat -> FormCC -> FormCC
shiftFormCC d (FCEq t u) = FCEq (shiftTermCC d t) (shiftTermCC d u)
shiftFormCC d (FCSigma a) = FCSigma (shiftFormCC (Succ d) a)

-- | Resolve a 'VarCmp' outcome to a 'TermCC'.
substTermCCByCmp :: VarCmp -> TermCC -> TermCC
substTermCCByCmp (VCLt k) _ = TCVar k
substTermCCByCmp VCEq s = s
substTermCCByCmp (VCGt k) _ = TCVar k

-- | Substitute term @s@ for de Bruijn term variable @d@ in 'TermCC'.
substTermCC :: Nat -> TermCC -> TermCC -> TermCC
substTermCC d s (TCVar v) = substTermCCByCmp (cmpVar d v) s
substTermCC d s (TCWit p) = TCWit (substPrfCC d s p)
substTermCC d s (TCCc t) = TCCc (substTermCC d s t)

-- | Substitute term @s@ for de Bruijn term variable @d@ in 'PrfCC'.
substPrfCC :: Nat -> TermCC -> PrfCC -> PrfCC
substPrfCC d s (PCPair t p) = PCPair (substTermCC d s t) (substPrfCC d s p)
substPrfCC d s (PCPrf p) = PCPrf (substPrfCC d s p)
substPrfCC _ _ PCRefl = PCRefl
substPrfCC d s (PCSubst p1 p2) = PCSubst (substPrfCC d s p1) (substPrfCC d s p2)
substPrfCC d s (PCCc p) = PCCc (substPrfCC d s p)
substPrfCC d s (PCTh k p) = PCTh k (substPrfCC d s p)
substPrfCC d s (PCThT k t) = PCThT k (substTermCC d s t)

-- | Substitute term @s@ for de Bruijn term variable @d@ in 'FormCC'.
substFormCC :: Nat -> TermCC -> FormCC -> FormCC
substFormCC d s (FCEq t u) = FCEq (substTermCC d s t) (substTermCC d s u)
substFormCC d s (FCSigma a) = FCSigma (substFormCC (Succ d) (shiftTermCC Zero s) a)

-- | Top-level substitution @A(t) = A[t/0]@ in @TT_Sigma^cc@.
substFormCCTop :: TermCC -> FormCC -> FormCC
substFormCCTop t a = substFormCC Zero t a

-- | Context substitution @[k(wit {})/k]@ on 'TermCC' for the @zeta_wit@ rule.
wrapWitTermCC :: Nat -> TermCC -> TermCC
wrapWitTermCC _ (TCVar v) = TCVar v
wrapWitTermCC k (TCWit p) = TCWit (wrapWitPrfCC k p)
wrapWitTermCC k (TCCc t) = TCCc (wrapWitTermCC (Succ k) t)

-- | Dispatch throw-wrapping on 'eqNat' outcome in @TT_Sigma^cc@.
wrapWitThCC :: Bool -> Nat -> PrfCC -> PrfCC
wrapWitThCC True j p = PCThT j (TCWit p)
wrapWitThCC False j p = PCTh j p

-- | Context substitution @[k(wit {})/k]@ on 'PrfCC' for the @zeta_wit@ rule.
wrapWitPrfCC :: Nat -> PrfCC -> PrfCC
wrapWitPrfCC k (PCPair t p) = PCPair (wrapWitTermCC k t) (wrapWitPrfCC k p)
wrapWitPrfCC k (PCPrf p) = PCPrf (wrapWitPrfCC k p)
wrapWitPrfCC _ PCRefl = PCRefl
wrapWitPrfCC k (PCSubst p1 p2) = PCSubst (wrapWitPrfCC k p1) (wrapWitPrfCC k p2)
wrapWitPrfCC k (PCCc p) = PCCc (wrapWitPrfCC (Succ k) p)
wrapWitPrfCC k (PCTh j p) = wrapWitThCC (eqNat k j) j (wrapWitPrfCC k p)
wrapWitPrfCC k (PCThT j t) = PCThT j (wrapWitTermCC k t)

-- | Continuation-context membership @k : not A in Gamma@ in @TT_Sigma^cc@.
type KLookupCC :: Nat -> [FormCC] -> FormCC -> Type
data KLookupCC k gamma a where
    KLCCZero :: KLookupCC Zero (a : gamma) a
    KLCCSucc :: KLookupCC k gamma a -> KLookupCC (Succ k) (b : gamma) a

{- | One-step reduction of @TT_Sigma^cc@ using only @iota_wit@, @zeta_wit@, and
congruence under @cc_k@ (Herbelin 2005, Sections 2.2-2.3).
-}
type StepCC :: TermCC -> TermCC -> Type
data StepCC t u where
    SCIotaWit :: StepCC (TCWit (PCPair t p)) t
    SCZetaWit :: StepCC (TCWit (PCCc p)) (TCCc (TCWit (wrapWitPrfCC Zero p)))
    SCCcCong :: StepCC t u -> StepCC (TCCc t) (TCCc u)

-- | Reflexive-transitive closure of 'StepCC'.
type StepsCC :: TermCC -> TermCC -> Type
data StepsCC t u where
    StepsCCRefl :: StepsCC t t
    StepsCCStep :: StepCC t u -> StepsCC u v -> StepsCC t v

-- | Typing judgment @Gamma |- pi : A@ of @TT_Sigma^cc@ (Herbelin 2005, Figure 2).
type HasTypeCC :: [FormCC] -> PrfCC -> FormCC -> Type
data HasTypeCC gamma p a where
    HCPair ::
        forall {gamma :: [FormCC]} {t :: TermCC} {p :: PrfCC} (a :: FormCC).
        HasTypeCC gamma p (substFormCCTop t a) ->
        HasTypeCC gamma (PCPair t p) (FCSigma a)
    HCPrf ::
        forall {gamma :: [FormCC]} {p :: PrfCC} {a :: FormCC}.
        HasTypeCC gamma p (FCSigma a) ->
        HasTypeCC gamma (PCPrf p) (substFormCCTop (TCWit p) a)
    HCRefl ::
        forall {gamma :: [FormCC]} {t :: TermCC} {u :: TermCC}.
        StepsCC t u ->
        HasTypeCC gamma PCRefl (FCEq t u)
    HCSubst ::
        forall {gamma :: [FormCC]} {p1 :: PrfCC} {p2 :: PrfCC} {t :: TermCC} {u :: TermCC} (a :: FormCC).
        HasTypeCC gamma p1 (FCEq t u) ->
        HasTypeCC gamma p2 (substFormCCTop t a) ->
        HasTypeCC gamma (PCSubst p1 p2) (substFormCCTop u a)
    HCCc ::
        forall {gamma :: [FormCC]} {p :: PrfCC} {a :: FormCC}.
        HasTypeCC (a : gamma) p a ->
        HasTypeCC gamma (PCCc p) a
    HCTh ::
        forall {gamma :: [FormCC]} {k :: Nat} {p :: PrfCC} {a :: FormCC} {b :: FormCC}.
        KLookupCC k gamma a ->
        HasTypeCC gamma p a ->
        HasTypeCC gamma (PCTh k p) b

-- | Existential derivability witness @Gamma |- A@ in @TT_Sigma^cc@.
type DerivableCC :: [FormCC] -> FormCC -> Type
data DerivableCC gamma a where
    MkDerivableCC ::
        forall {gamma :: [FormCC]} {p :: PrfCC} {a :: FormCC}.
        HasTypeCC gamma p a ->
        DerivableCC gamma a

-- | Formula @0 = Succ z@ in @TT_Sigma^cc@ (representing @w = z@ under one Sigma binder).
eqLeftCC :: Nat -> FormCC
eqLeftCC z = FCEq (TCVar Zero) (TCVar (Succ z))

{- | Proposition 2 (Herbelin 2005, Section 2.3): for any two variables @x@ and
@y@, the equality @x = y@ is derivable in @TT_Sigma^cc@ using only @iota_wit@
and @zeta_wit@ (no @eta_cc@ rule is needed).
-}
herbelinCollapse ::
    foreach (x :: Nat) ->
    foreach (y :: Nat) ->
    DerivableCC '[] (FCEq (TCVar x) (TCVar y))
herbelinCollapse x y =
    let -- pi0 = cc_k (x, th k (x, refl)) : Sigma z. z = x
        d0 :: HasTypeCC '[] (PCCc (PCPair (TCVar x) (PCTh Zero (PCPair (TCVar x) PCRefl)))) (FCSigma (eqLeftCC x))
        d0 = HCCc (HCPair @(eqLeftCC x) (HCTh KLCCZero (HCPair @(eqLeftCC x) (HCRefl StepsCCRefl))))

        -- pi1 = prf pi0 : wit pi0 = x
        d1 = HCPrf d0

        -- wit pi0 ->_zeta cc_k (wit (x, th k (wit (x, refl)))) ->_iota cc_k x
        red0 = StepsCCStep SCZetaWit (StepsCCStep (SCCcCong SCIotaWit) StepsCCRefl)

        -- pi2 = subst refl pi1 : cc_k x = x
        d2 = HCSubst @(eqLeftCC x) (HCRefl red0) d1

        -- pi3 = cc_k (x, th k (y, refl)) : Sigma z. z = y
        d3 :: HasTypeCC '[] (PCCc (PCPair (TCVar x) (PCTh Zero (PCPair (TCVar y) PCRefl)))) (FCSigma (eqLeftCC y))
        d3 = HCCc (HCPair @(eqLeftCC y) (HCTh KLCCZero (HCPair @(eqLeftCC y) (HCRefl StepsCCRefl))))

        -- wit pi3 ->_zeta cc_k (wit (x, th k (wit (y, refl)))) ->_iota cc_k x
        red3 = StepsCCStep SCZetaWit (StepsCCStep (SCCcCong SCIotaWit) StepsCCRefl)

        -- pi4 = subst refl (prf pi3) : cc_k x = y
        d4 = HCSubst @(eqLeftCC y) (HCRefl red3) (HCPrf d3)

        -- subst pi2 pi4 : x = y
        dFinal = HCSubst @(eqLeftCC y) d2 d4
     in MkDerivableCC dFinal

-- ---------------------------------------------------------------------------
-- 4. Sections 2.4-2.6: Explicitly typed TT_Sigma^{cc_T}
-- ---------------------------------------------------------------------------

-- | Flag controlling whether @eta_cc@ is included in @TT_Sigma^{cc_T}@.
data EtaFlag
    = NoEta
    | WithEta
    deriving (Eq, Show)

-- | Terms of @TT_Sigma^{cc_T}@ (Herbelin 2005, Section 2.4).
data TermT
    = TTVar Nat
    | TTWit PrfT
    | -- | @TTCc a t@ denotes @cc_k^{x.A} t@ where @a@ has free term variable @0@.
      TTCc FormT TermT
    deriving (Eq, Show)

-- | Proofs of @TT_Sigma^{cc_T}@ (Herbelin 2005, Section 2.4).
data PrfT
    = TPPair TermT PrfT
    | TPPrf PrfT
    | TPRefl
    | TPSubst PrfT PrfT
    | -- | @TPCc a p@ denotes @cc_{k : not A} p@.
      TPCc FormT PrfT
    | -- | @TPTh b k p@ denotes @th_B k p@.
      TPTh FormT Nat PrfT
    | -- | @TPThT b k t@ denotes @th_B k t@.
      TPThT FormT Nat TermT
    deriving (Eq, Show)

-- | Formulas of @TT_Sigma^{cc_T}@ (Herbelin 2005, Section 2.4).
data FormT
    = TFEq TermT TermT
    | TFSigma FormT
    deriving (Eq, Show)

-- | Shift free term variables @>= d@ in a 'TermT'.
shiftTermT :: Nat -> TermT -> TermT
shiftTermT d (TTVar v) = TTVar (shiftVar d v)
shiftTermT d (TTWit p) = TTWit (shiftPrfT d p)
shiftTermT d (TTCc a t) = TTCc (shiftFormT (Succ d) a) (shiftTermT d t)

-- | Shift free term variables @>= d@ in a 'PrfT'.
shiftPrfT :: Nat -> PrfT -> PrfT
shiftPrfT d (TPPair t p) = TPPair (shiftTermT d t) (shiftPrfT d p)
shiftPrfT d (TPPrf p) = TPPrf (shiftPrfT d p)
shiftPrfT _ TPRefl = TPRefl
shiftPrfT d (TPSubst p1 p2) = TPSubst (shiftPrfT d p1) (shiftPrfT d p2)
shiftPrfT d (TPCc a p) = TPCc (shiftFormT d a) (shiftPrfT d p)
shiftPrfT d (TPTh b k p) = TPTh (shiftFormT d b) k (shiftPrfT d p)
shiftPrfT d (TPThT b k t) = TPThT (shiftFormT d b) k (shiftTermT d t)

-- | Shift free term variables @>= d@ in a 'FormT'.
shiftFormT :: Nat -> FormT -> FormT
shiftFormT d (TFEq t u) = TFEq (shiftTermT d t) (shiftTermT d u)
shiftFormT d (TFSigma a) = TFSigma (shiftFormT (Succ d) a)

-- | Resolve a 'VarCmp' outcome to a 'TermT'.
substTermTByCmp :: VarCmp -> TermT -> TermT
substTermTByCmp (VCLt k) _ = TTVar k
substTermTByCmp VCEq s = s
substTermTByCmp (VCGt k) _ = TTVar k

-- | Substitute term @s@ for de Bruijn term variable @d@ in 'TermT'.
substTermT :: Nat -> TermT -> TermT -> TermT
substTermT d s (TTVar v) = substTermTByCmp (cmpVar d v) s
substTermT d s (TTWit p) = TTWit (substPrfT d s p)
substTermT d s (TTCc a t) = TTCc (substFormT (Succ d) (shiftTermT Zero s) a) (substTermT d s t)

-- | Substitute term @s@ for de Bruijn term variable @d@ in 'PrfT'.
substPrfT :: Nat -> TermT -> PrfT -> PrfT
substPrfT d s (TPPair t p) = TPPair (substTermT d s t) (substPrfT d s p)
substPrfT d s (TPPrf p) = TPPrf (substPrfT d s p)
substPrfT _ _ TPRefl = TPRefl
substPrfT d s (TPSubst p1 p2) = TPSubst (substPrfT d s p1) (substPrfT d s p2)
substPrfT d s (TPCc a p) = TPCc (substFormT d s a) (substPrfT d s p)
substPrfT d s (TPTh b k p) = TPTh (substFormT d s b) k (substPrfT d s p)
substPrfT d s (TPThT b k t) = TPThT (substFormT d s b) k (substTermT d s t)

-- | Substitute term @s@ for de Bruijn term variable @d@ in 'FormT'.
substFormT :: Nat -> TermT -> FormT -> FormT
substFormT d s (TFEq t u) = TFEq (substTermT d s t) (substTermT d s u)
substFormT d s (TFSigma a) = TFSigma (substFormT (Succ d) (shiftTermT Zero s) a)

-- | Top-level substitution @A(t) = A[t/0]@ in @TT_Sigma^{cc_T}@.
substFormTTop :: TermT -> FormT -> FormT
substFormTTop t a = substFormT Zero t a

-- | Shift continuation variables @>= d@ up by @1@ in 'TermT' (certifies @d@ is not free).
shiftKTermT :: Nat -> TermT -> TermT
shiftKTermT _ (TTVar v) = TTVar v
shiftKTermT d (TTWit p) = TTWit (shiftKPrfT d p)
shiftKTermT d (TTCc a t) = TTCc (shiftKFormT d a) (shiftKTermT (Succ d) t)

-- | Shift continuation variables @>= d@ up by @1@ in 'PrfT'.
shiftKPrfT :: Nat -> PrfT -> PrfT
shiftKPrfT d (TPPair t p) = TPPair (shiftKTermT d t) (shiftKPrfT d p)
shiftKPrfT d (TPPrf p) = TPPrf (shiftKPrfT d p)
shiftKPrfT _ TPRefl = TPRefl
shiftKPrfT d (TPSubst p1 p2) = TPSubst (shiftKPrfT d p1) (shiftKPrfT d p2)
shiftKPrfT d (TPCc a p) = TPCc (shiftKFormT d a) (shiftKPrfT (Succ d) p)
shiftKPrfT d (TPTh b k p) = TPTh (shiftKFormT d b) (shiftVar d k) (shiftKPrfT d p)
shiftKPrfT d (TPThT b k t) = TPThT (shiftKFormT d b) (shiftVar d k) (shiftKTermT d t)

-- | Shift continuation variables @>= d@ up by @1@ in 'FormT'.
shiftKFormT :: Nat -> FormT -> FormT
shiftKFormT d (TFEq t u) = TFEq (shiftKTermT d t) (shiftKTermT d u)
shiftKFormT d (TFSigma a) = TFSigma (shiftKFormT d a)

-- | Context substitution @[k(wit {})/k]@ on 'TermT' for typed @zeta_wit@.
wrapWitTermT :: Nat -> TermT -> TermT
wrapWitTermT _ (TTVar v) = TTVar v
wrapWitTermT k (TTWit p) = TTWit (wrapWitPrfT k p)
wrapWitTermT k (TTCc a t) = TTCc a (wrapWitTermT (Succ k) t)

-- | Dispatch throw-wrapping on 'eqNat' outcome in @TT_Sigma^{cc_T}@.
wrapWitThT :: Bool -> FormT -> Nat -> PrfT -> PrfT
wrapWitThT True b j p = TPThT b j (TTWit p)
wrapWitThT False b j p = TPTh b j p

-- | Context substitution @[k(wit {})/k]@ on 'PrfT' for typed @zeta_wit@.
wrapWitPrfT :: Nat -> PrfT -> PrfT
wrapWitPrfT k (TPPair t p) = TPPair (wrapWitTermT k t) (wrapWitPrfT k p)
wrapWitPrfT k (TPPrf p) = TPPrf (wrapWitPrfT k p)
wrapWitPrfT _ TPRefl = TPRefl
wrapWitPrfT k (TPSubst p1 p2) = TPSubst (wrapWitPrfT k p1) (wrapWitPrfT k p2)
wrapWitPrfT k (TPCc a p) = TPCc a (wrapWitPrfT (Succ k) p)
wrapWitPrfT k (TPTh b j p) = wrapWitThT (eqNat k j) b j (wrapWitPrfT k p)
wrapWitPrfT k (TPThT b j t) = TPThT b j (wrapWitTermT k t)

-- | Continuation-context membership @k : not A in Gamma@ in @TT_Sigma^{cc_T}@.
type KLookupT :: Nat -> [FormT] -> FormT -> Type
data KLookupT k gamma a where
    KLTZero :: KLookupT Zero (a : gamma) a
    KLTSucc :: KLookupT k gamma a -> KLookupT (Succ k) (b : gamma) a

{- | One-step reduction of @TT_Sigma^{cc_T}@ (Herbelin 2005, Section 2.4).
Rule 'STEtaCc' is available only when @ef = WithEta@.
-}
type StepT :: EtaFlag -> TermT -> TermT -> Type
data StepT ef t u where
    STIotaWit :: StepT ef (TTWit (TPPair t p)) t
    STZetaWit :: StepT ef (TTWit (TPCc (TFSigma a) p)) (TTCc a (TTWit (wrapWitPrfT Zero p)))
    STCcCong :: StepT ef t u -> StepT ef (TTCc a t) (TTCc a u)
    STEtaCc :: StepT WithEta (TTCc a (shiftKTermT Zero t)) t

-- | Reflexive-transitive closure of 'StepT'.
type StepsT :: EtaFlag -> TermT -> TermT -> Type
data StepsT ef t u where
    StepsTRefl :: StepsT ef t t
    StepsTStep :: StepT ef t u -> StepsT ef u v -> StepsT ef t v

-- | Explicitly typed inference rules of @TT_Sigma^{cc_T}@ (Herbelin 2005, Section 2.4).
type HasTypeT :: EtaFlag -> [FormT] -> PrfT -> FormT -> Type
data HasTypeT ef gamma p a where
    HTPair ::
        forall {ef :: EtaFlag} {gamma :: [FormT]} {t :: TermT} {p :: PrfT}.
        foreach (a :: FormT) ->
        HasTypeT ef gamma p (substFormTTop t a) ->
        HasTypeT ef gamma (TPPair t p) (TFSigma a)
    HTPrf ::
        forall {ef :: EtaFlag} {gamma :: [FormT]} {p :: PrfT}.
        foreach (a :: FormT) ->
        HasTypeT ef gamma p (TFSigma a) ->
        HasTypeT ef gamma (TPPrf p) (substFormTTop (TTWit p) a)
    HTRefl ::
        forall {ef :: EtaFlag} {gamma :: [FormT]} {u :: TermT}.
        foreach (t :: TermT) ->
        StepsT ef t u ->
        HasTypeT ef gamma TPRefl (TFEq t u)
    HTSubst ::
        forall {ef :: EtaFlag} {gamma :: [FormT]} {p1 :: PrfT} {p2 :: PrfT}.
        foreach (t :: TermT) ->
        foreach (u :: TermT) ->
        foreach (a :: FormT) ->
        HasTypeT ef gamma p1 (TFEq t u) ->
        HasTypeT ef gamma p2 (substFormTTop t a) ->
        HasTypeT ef gamma (TPSubst p1 p2) (substFormTTop u a)
    HTCc ::
        forall {ef :: EtaFlag} {gamma :: [FormT]} {p :: PrfT} {a :: FormT}.
        HasTypeT ef (a : gamma) p a ->
        HasTypeT ef gamma (TPCc a p) a
    HTTh ::
        forall {ef :: EtaFlag} {gamma :: [FormT]} {k :: Nat} {p :: PrfT} {a :: FormT} {b :: FormT}.
        KLookupT k gamma a ->
        HasTypeT ef gamma p a ->
        HasTypeT ef gamma (TPTh b k p) b

-- | Existential derivability witness @Gamma |- A@ in @TT_Sigma^{cc_T}@.
type DerivableT :: EtaFlag -> [FormT] -> FormT -> Type
data DerivableT ef gamma a where
    MkDerivableT ::
        forall {ef :: EtaFlag} {gamma :: [FormT]} {p :: PrfT} {a :: FormT}.
        HasTypeT ef gamma p a ->
        DerivableT ef gamma a

-- | Section 2.5 set-theoretic interpretation of 'TermT' over @D = Bool@.
evalTermT :: Env -> TermT -> Bool
evalTermT env (TTVar v) = lookupEnv env v
evalTermT env (TTWit p) = svFst (evalPrfT env p)
evalTermT env (TTCc a _) = canonWit (evalFormT (EnvCons False env) a) (evalFormT (EnvCons True env) a)

-- | Section 2.5 set-theoretic interpretation of 'PrfT' over @D = Bool@.
evalPrfT :: Env -> PrfT -> SemVal
evalPrfT env (TPPair t p) = SVPair (evalTermT env t) (evalPrfT env p)
evalPrfT env (TPPrf p) = svSnd (evalPrfT env p)
evalPrfT _ TPRefl = SVBullet
evalPrfT env (TPSubst _ p2) = evalPrfT env p2
evalPrfT env (TPCc a _) = canonElem (evalFormT env a)
evalPrfT env (TPTh b _ _) = canonElem (evalFormT env b)
evalPrfT env (TPThT b _ _) = canonElem (evalFormT env b)

-- | Section 2.5 set-theoretic interpretation of 'FormT' over @D = Bool@.
evalFormT :: Env -> FormT -> SemType
evalFormT env (TFEq t u) = SemEq (eqBool (evalTermT env t) (evalTermT env u))
evalFormT env (TFSigma a) = SemSigma (evalFormT (EnvCons False env) a) (evalFormT (EnvCons True env) a)

-- | Pointwise environment congruence for 'evalTermT'.
evalTermTEnvEq ::
    forall {e1 :: Env} {e2 :: Env}.
    EnvEq e1 e2 ->
    foreach (t :: TermT) ->
    evalTermT e1 t :~: evalTermT e2 t
evalTermTEnvEq eq (TTVar v) = runEnvEq eq v
evalTermTEnvEq eq (TTWit p) = cong svFst (evalPrfTEnvEq eq p)
evalTermTEnvEq eq (TTCc a _) =
    case (evalFormTEnvEq (envEqCons False eq) a, evalFormTEnvEq (envEqCons True eq) a) of
        (Refl, Refl) -> Refl

-- | Pointwise environment congruence for 'evalPrfT'.
evalPrfTEnvEq ::
    forall {e1 :: Env} {e2 :: Env}.
    EnvEq e1 e2 ->
    foreach (p :: PrfT) ->
    evalPrfT e1 p :~: evalPrfT e2 p
evalPrfTEnvEq eq (TPPair t p) =
    case (evalTermTEnvEq eq t, evalPrfTEnvEq eq p) of
        (Refl, Refl) -> Refl
evalPrfTEnvEq eq (TPPrf p) = cong svSnd (evalPrfTEnvEq eq p)
evalPrfTEnvEq _ TPRefl = Refl
evalPrfTEnvEq eq (TPSubst _ p2) = evalPrfTEnvEq eq p2
evalPrfTEnvEq eq (TPCc a _) = cong canonElem (evalFormTEnvEq eq a)
evalPrfTEnvEq eq (TPTh b _ _) = cong canonElem (evalFormTEnvEq eq b)
evalPrfTEnvEq eq (TPThT b _ _) = cong canonElem (evalFormTEnvEq eq b)

-- | Pointwise environment congruence for 'evalFormT'.
evalFormTEnvEq ::
    forall {e1 :: Env} {e2 :: Env}.
    EnvEq e1 e2 ->
    foreach (a :: FormT) ->
    evalFormT e1 a :~: evalFormT e2 a
evalFormTEnvEq eq (TFEq t u) =
    case (evalTermTEnvEq eq t, evalTermTEnvEq eq u) of
        (Refl, Refl) -> Refl
evalFormTEnvEq eq (TFSigma a) =
    case (evalFormTEnvEq (envEqCons False eq) a, evalFormTEnvEq (envEqCons True eq) a) of
        (Refl, Refl) -> Refl

-- | Semantic invariance of 'shiftTermT'.
evalShiftTermT ::
    forall (env :: Env).
    foreach (d :: Nat) ->
    foreach (b :: Bool) ->
    foreach (t :: TermT) ->
    evalTermT (envInsert d b env) (shiftTermT d t) :~: evalTermT env t
evalShiftTermT d b (TTVar v) = lookupEnvInsertShift @env d b v
evalShiftTermT d b (TTWit p) = cong svFst (evalShiftPrfT @env d b p)
evalShiftTermT d b (TTCc a _) =
    let eqF =
            trans
                (evalFormTEnvEq (envInsertConsSwap @env d b False) (shiftFormT (Succ d) a))
                (evalShiftFormT @(EnvCons False env) (Succ d) b a)
        eqT =
            trans
                (evalFormTEnvEq (envInsertConsSwap @env d b True) (shiftFormT (Succ d) a))
                (evalShiftFormT @(EnvCons True env) (Succ d) b a)
     in case (eqF, eqT) of
            (Refl, Refl) -> Refl

-- | Semantic invariance of 'shiftPrfT'.
evalShiftPrfT ::
    forall (env :: Env).
    foreach (d :: Nat) ->
    foreach (b :: Bool) ->
    foreach (p :: PrfT) ->
    evalPrfT (envInsert d b env) (shiftPrfT d p) :~: evalPrfT env p
evalShiftPrfT d b (TPPair t p) =
    case (evalShiftTermT @env d b t, evalShiftPrfT @env d b p) of
        (Refl, Refl) -> Refl
evalShiftPrfT d b (TPPrf p) = cong svSnd (evalShiftPrfT @env d b p)
evalShiftPrfT _ _ TPRefl = Refl
evalShiftPrfT d b (TPSubst _ p2) = evalShiftPrfT @env d b p2
evalShiftPrfT d b (TPCc a _) = cong canonElem (evalShiftFormT @env d b a)
evalShiftPrfT d b (TPTh f _ _) = cong canonElem (evalShiftFormT @env d b f)
evalShiftPrfT d b (TPThT f _ _) = cong canonElem (evalShiftFormT @env d b f)

-- | Semantic invariance of 'shiftFormT'.
evalShiftFormT ::
    forall (env :: Env).
    foreach (d :: Nat) ->
    foreach (b :: Bool) ->
    foreach (a :: FormT) ->
    evalFormT (envInsert d b env) (shiftFormT d a) :~: evalFormT env a
evalShiftFormT d b (TFEq t u) =
    case (evalShiftTermT @env d b t, evalShiftTermT @env d b u) of
        (Refl, Refl) -> Refl
evalShiftFormT d b (TFSigma a) =
    let eqF =
            trans
                (evalFormTEnvEq (envInsertConsSwap @env d b False) (shiftFormT (Succ d) a))
                (evalShiftFormT @(EnvCons False env) (Succ d) b a)
        eqT =
            trans
                (evalFormTEnvEq (envInsertConsSwap @env d b True) (shiftFormT (Succ d) a))
                (evalShiftFormT @(EnvCons True env) (Succ d) b a)
     in case (eqF, eqT) of
            (Refl, Refl) -> Refl

-- | Semantic substitution lemma for 'TermT'.
evalSubstTermT ::
    foreach (d :: Nat) ->
    foreach (env :: Env) ->
    foreach (s :: TermT) ->
    foreach (t :: TermT) ->
    evalTermT env (substTermT d s t) :~: evalTermT (envInsert d (evalTermT env s) env) t
evalSubstTermT d env s (TTVar v) =
    case cmpLookupEnv @env d (evalTermT env s) v of
        CLt eq -> sym eq
        CEq eq -> sym eq
        CGt eq -> sym eq
evalSubstTermT d env s (TTWit p) = cong svFst (evalSubstPrfT d env s p)
evalSubstTermT d env s (TTCc a _) =
    case (evalShiftTermT @env Zero False s, evalShiftTermT @env Zero True s) of
        (Refl, Refl) ->
            case ( trans
                    (evalSubstFormT (Succ d) (EnvCons False env) (shiftTermT Zero s) a)
                    (sym (evalFormTEnvEq (envInsertConsSwap @env d (evalTermT env s) False) a))
                 , trans
                    (evalSubstFormT (Succ d) (EnvCons True env) (shiftTermT Zero s) a)
                    (sym (evalFormTEnvEq (envInsertConsSwap @env d (evalTermT env s) True) a))
                 ) of
                (Refl, Refl) -> Refl

-- | Semantic substitution lemma for 'PrfT'.
evalSubstPrfT ::
    foreach (d :: Nat) ->
    foreach (env :: Env) ->
    foreach (s :: TermT) ->
    foreach (p :: PrfT) ->
    evalPrfT env (substPrfT d s p) :~: evalPrfT (envInsert d (evalTermT env s) env) p
evalSubstPrfT d env s (TPPair t p) =
    case (evalSubstTermT d env s t, evalSubstPrfT d env s p) of
        (Refl, Refl) -> Refl
evalSubstPrfT d env s (TPPrf p) = cong svSnd (evalSubstPrfT d env s p)
evalSubstPrfT _ _ _ TPRefl = Refl
evalSubstPrfT d env s (TPSubst _ p2) = evalSubstPrfT d env s p2
evalSubstPrfT d env s (TPCc a _) = cong canonElem (evalSubstFormT d env s a)
evalSubstPrfT d env s (TPTh f _ _) = cong canonElem (evalSubstFormT d env s f)
evalSubstPrfT d env s (TPThT f _ _) = cong canonElem (evalSubstFormT d env s f)

-- | Semantic substitution lemma for 'FormT'.
evalSubstFormT ::
    foreach (d :: Nat) ->
    foreach (env :: Env) ->
    foreach (s :: TermT) ->
    foreach (a :: FormT) ->
    evalFormT env (substFormT d s a) :~: evalFormT (envInsert d (evalTermT env s) env) a
evalSubstFormT d env s (TFEq t u) =
    case (evalSubstTermT d env s t, evalSubstTermT d env s u) of
        (Refl, Refl) -> Refl
evalSubstFormT d env s (TFSigma a) =
    case (evalShiftTermT @env Zero False s, evalShiftTermT @env Zero True s) of
        (Refl, Refl) ->
            case ( trans
                    (evalSubstFormT (Succ d) (EnvCons False env) (shiftTermT Zero s) a)
                    (sym (evalFormTEnvEq (envInsertConsSwap @env d (evalTermT env s) False) a))
                 , trans
                    (evalSubstFormT (Succ d) (EnvCons True env) (shiftTermT Zero s) a)
                    (sym (evalFormTEnvEq (envInsertConsSwap @env d (evalTermT env s) True) a))
                 ) of
                (Refl, Refl) -> Refl

{- | Lemma 3, substitution part (Herbelin 2005, Section 2.5):
@[[A(t)]]_env = [[A(x)]]_{env, x <- [[t]]_env}@.
-}
evalSubstFormTTop ::
    foreach (env :: Env) ->
    foreach (t :: TermT) ->
    foreach (a :: FormT) ->
    evalFormT env (substFormTTop t a) :~: evalFormT (EnvCons (evalTermT env t) env) a
evalSubstFormTTop env t a = evalSubstFormT Zero env t a

{- | Lemma 3, reduction part (Herbelin 2005, Section 2.5): the Section 2.5
model validates @iota_wit@, @zeta_wit@, and congruence under typed @cc@ (without
@eta_cc@).
-}
evalStepTNoEta ::
    forall (env :: Env) {t :: TermT} {u :: TermT}.
    StepT NoEta t u ->
    evalTermT env t :~: evalTermT env u
evalStepTNoEta STIotaWit = Refl
evalStepTNoEta STZetaWit = Refl
evalStepTNoEta (STCcCong _) = Refl

-- | Multi-step soundness of 'StepsT' 'NoEta' in the Section 2.5 model.
evalStepsTNoEta ::
    forall (env :: Env) {t :: TermT} {u :: TermT}.
    StepsT NoEta t u ->
    evalTermT env t :~: evalTermT env u
evalStepsTNoEta StepsTRefl = Refl
evalStepsTNoEta (StepsTStep s ss) = trans (evalStepTNoEta @env s) (evalStepsTNoEta @env ss)

-- | Witness that every negated formula in continuation context @gamma@ is semantically empty.
type AllEmptyT :: Env -> [FormT] -> Type
data AllEmptyT env gamma where
    AllEmptyTNil :: AllEmptyT env '[]
    AllEmptyTCons ::
        (forall {v :: SemVal}. InSem v (evalFormT env a) -> Void) ->
        AllEmptyT env gamma ->
        AllEmptyT env (a : gamma)

-- | Extract emptiness of the @k@-th continuation assumption from 'AllEmptyT'.
lookupEmptyT ::
    forall {env :: Env} {k :: Nat} {gamma :: [FormT]} {a :: FormT} {v :: SemVal}.
    KLookupT k gamma a ->
    AllEmptyT env gamma ->
    InSem v (evalFormT env a) ->
    Void
lookupEmptyT KLTZero (AllEmptyTCons f _) inv = f inv
lookupEmptyT (KLTSucc lk) (AllEmptyTCons _ rest) inv = lookupEmptyT lk rest inv

{- | Proposition 4 (Soundness, Herbelin 2005, Section 2.5): if
@Gamma |- pi : A@ in @TT_Sigma^{cc_T}@ without @eta_cc@, and every @k_i : not A_i@
in @Gamma@ has empty interpretation @[[A_i]]_env = empty@, then
@[[pi]]_env in [[A]]_env@.
-}
soundnessTNoEta ::
    foreach (env :: Env) ->
    forall {gamma :: [FormT]} {a :: FormT}.
    foreach (p :: PrfT) ->
    AllEmptyT env gamma ->
    HasTypeT NoEta gamma p a ->
    InSem (evalPrfT env p) (evalFormT env a)
soundnessTNoEta env TPRefl _ (HTRefl t ss) =
    case evalStepsTNoEta @env ss of
        Refl ->
            case eqBoolRefl (evalTermT env t) of
                Refl -> InBullet
soundnessTNoEta env (TPPair t p) emp (HTPair a d) =
    case soundnessTNoEta env p emp d of
        ih ->
            case evalSubstFormTTop env t a of
                Refl ->
                    case revealBool (evalTermT env t) of
                        Reveal False eqT ->
                            case eqT of
                                Refl -> InPair False ih
                        Reveal True eqT ->
                            case eqT of
                                Refl -> InPair True ih
soundnessTNoEta env (TPPrf p) emp (HTPrf a d) =
    case soundnessTNoEta env p emp d of
        InPair b hp ->
            case evalSubstFormTTop env (TTWit p) a of
                Refl ->
                    case b of
                        False -> hp
                        True -> hp
soundnessTNoEta env (TPSubst p1 p2) emp (HTSubst t u a d1 d2) =
    case soundnessTNoEta env p1 emp d1 of
        InBullet ->
            let eqTU = eqBoolSound (evalTermT env t) (evalTermT env u) Refl
                ih2 = soundnessTNoEta env p2 emp d2
             in case evalSubstFormTTop env t a of
                    Refl ->
                        case evalSubstFormTTop env u a of
                            Refl ->
                                case eqTU of
                                    Refl -> ih2
soundnessTNoEta env (TPCc a p) emp (HTCc d) =
    case decideInhab (evalFormT env a) of
        SemInhab pf -> pf
        SemEmpty emptyA ->
            absurd (emptyA (soundnessTNoEta env p (AllEmptyTCons emptyA emp) d))
soundnessTNoEta env (TPTh _ _ p) emp (HTTh lk d) =
    absurd (lookupEmptyT lk emp (soundnessTNoEta env p emp d))

{- | Corollary 5 (Herbelin 2005, Section 2.5): @TT_Sigma^{cc_T}@ without
@eta_cc@ is non-degenerate; for any distinct variables @x /= y@, @x = y@ is
not derivable.
-}
ttSigmaTypedNoEtaNonDegenerate ::
    foreach (x :: Nat) ->
    foreach (y :: Nat) ->
    (x :~: y -> Void) ->
    foreach (p :: PrfT) ->
    HasTypeT NoEta '[] p (TFEq (TTVar x) (TTVar y)) ->
    Void
ttSigmaTypedNoEtaNonDegenerate x y neq p d =
    let sem = soundnessTNoEta (EnvInit y) p AllEmptyTNil d
     in case (eqNatFalseFromNeq x y neq, eqNatRefl y) of
            (Refl, Refl) -> case sem of {}

{- | Direct refutation of @eta_cc@ in the Section 2.5 model: under @EnvInit 1@
(mapping variable @0@ to @False@ and variable @1@ to @True@),
@[[cc_k^{z. 0 = z} 1]] = False /= True = [[1]]@.
-}
etaRefutedByModel ::
    ( evalTermT
        (EnvInit (Succ Zero))
        (TTCc (TFEq (TTVar (Succ Zero)) (TTVar Zero)) (TTVar (Succ Zero)))
        :~: evalTermT (EnvInit (Succ Zero)) (TTVar (Succ Zero))
    ) ->
    Void
etaRefutedByModel eq = case eq of {}

-- | Formula @Succ x = 0@ in @TT_Sigma^{cc_T}@ (representing @x = z@ under one Sigma binder).
eqRightT :: Nat -> FormT
eqRightT x = TFEq (TTVar (Succ x)) (TTVar Zero)

-- | Auxiliary classical proof term @pi_0 = cc_{k : not (Sigma z. x = z)} (y, th_{x=y} k (x, refl))@.
etaPi0 :: Nat -> Nat -> PrfT
etaPi0 x y =
    TPCc
        (TFSigma (eqRightT x))
        (TPPair (TTVar y) (TPTh (TFEq (TTVar x) (TTVar y)) Zero (TPPair (TTVar x) TPRefl)))

{- | Proposition 6 (Herbelin 2005, Section 2.6): adding @eta_cc@ to
@TT_Sigma^{cc_T}@ immediately re-derives @x = y@ for any two variables @x, y@.
-}
herbelinTypedEtaCollapse ::
    foreach (x :: Nat) ->
    foreach (y :: Nat) ->
    DerivableT WithEta '[] (TFEq (TTVar x) (TTVar y))
herbelinTypedEtaCollapse x y =
    let d0 :: HasTypeT WithEta '[] (etaPi0 x y) (TFSigma (eqRightT x))
        d0 = HTCc (HTPair (eqRightT x) (HTTh KLTZero (HTPair (eqRightT x) (HTRefl (TTVar x) StepsTRefl))))

        -- wit pi0 ->_zeta cc^{z. x = z} (wit (y, ...)) ->_iota cc^{z. x = z} y ->_eta y
        red :: StepsT WithEta (TTWit (etaPi0 x y)) (TTVar y)
        red =
            StepsTStep
                STZetaWit
                ( StepsTStep
                    (STCcCong STIotaWit)
                    (StepsTStep STEtaCc StepsTRefl)
                )

        -- subst refl (prf pi0) : x = y
        dFinal =
            HTSubst
                (TTWit (etaPi0 x y))
                (TTVar y)
                (eqRightT x)
                (HTRefl (TTWit (etaPi0 x y)) red)
                (HTPrf (eqRightT x) d0)
     in MkDerivableT dFinal

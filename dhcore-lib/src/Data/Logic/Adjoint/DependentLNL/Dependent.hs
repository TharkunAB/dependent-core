{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}
{-# OPTIONS_GHC -Wall -Werror -Werror=incomplete-patterns #-}

{- | Two-mode dependent adjoint calculus separating a pure structural dependent
mode @U@ (strong @Sigma@-types with @wit@ and @prf@, dependent @Pi@-types with
full substitution, full dependent elimination on @Bool@, propositional equality
@Eq@ with @Refl@ and @Subst@, and conversion) from an effectful classical
computation mode @C@ (full computational classical control @cc_k@ / @th k@ with
@zeta@-commutation and @eta_cc@, plus @F_D@, @Pi_C@, and @A ->_C X@), connected
by adjoint shifts @F : U -> C@ and @G : C -> U@ (@F -| G@) such that types and
indices in both modes may depend ONLY on pure @U@-mode terms.

Main mechanized results:

  * Full mode-@C@ reduction relation ('StepC') including @beta_F@, @beta_Dom@,
    @beta_G@, @beta_Pi@, @beta_Arrow@, @zeta_throw@, @zeta_let@, @beta_cc@, and
    @eta_cc@ ('SCEtaCC'), feeding directly into mode-@U@ proof/term/type
    conversion via 'SUPCongThunk'.
  * Constructive two-mode semantic model: two-element domain @D = Bool@ and
    strict value hierarchy 'SemValU' for mode @U@, paired with polymorphic
    continuation-passing semantics ('InSemU', 'SemPackU', 'KType') for mode @C@
    ('evalStepUTerm', 'evalStepUPrf', 'stepCConversionSound', 'soundU',
    'soundC').
  * Core theorem ('modeSeparatedNonDegenerate'): even with full @cc_k@,
    @th k@, @zeta_let@, and @eta_cc@ active in mode @C@ and in conversion (and
    classical principles such as double negation elimination boxed into mode
    @U@ via @G@), mode @U@ remains strictly non-degenerate
    (@DerivableU [] (UFEq (UVar x) (UVar y)) -> Void@ for @x /= y@),
    separates @True@ from @False@ ('modeSeparatedBoolDistinct'), and is
    logically consistent ('modeSeparatedConsistent').
  * Direct comparison ('herbelinCollapseVsModeSeparation') juxtaposing
    Herbelin's single-mode collapse theorems ('herbelinCollapse',
    'herbelinTypedEtaCollapse') against 'modeSeparatedNonDegenerate'.

See Note [Mode-Separated Dependent Types and the Fire Triangle].
-}
module Data.Logic.Adjoint.DependentLNL.Dependent (
    -- * Pure mode U and effectful mode C syntax
    UTerm (..),
    UPrf (..),
    UForm (..),
    CForm (..),
    CComp (..),

    -- * Shifting and substitution (domain, U-proof, and continuation scopes)
    shiftDomUTerm (..),
    shiftDomUPrf (..),
    shiftDomUForm (..),
    shiftDomCForm (..),
    shiftDomCComp (..),
    shiftDomCtxU (..),
    shiftDomCtxC (..),
    substDomUTerm (..),
    substDomUPrf (..),
    substDomUForm (..),
    substDomCForm (..),
    substDomCComp (..),
    substDomUFormTop (..),
    substDomCFormTop (..),
    shiftPrfUTerm (..),
    shiftPrfUPrf (..),
    shiftPrfUForm (..),
    shiftPrfCForm (..),
    shiftPrfCComp (..),
    shiftPrfCtxU (..),
    shiftPrfCtxC (..),
    substPrfUTerm (..),
    substPrfUPrf (..),
    substPrfCComp (..),
    shiftKCComp (..),
    wrapLetC (..),

    -- * Reductions in mode U and mode C (including zeta_let and eta_cc) and type conversion
    StepC (..),
    StepUTerm (..),
    StepUPrf (..),
    StepUForm (..),
    StepCForm (..),
    ConvUForm (..),
    ConvCForm (..),

    -- * Typing judgments for mode U and mode C
    ULookup (..),
    KLookup (..),
    KInsert (..),
    HasTypeU (..),
    HasTypeC (..),
    DerivableU (..),
    shiftKHasTypeC,

    -- * Two-mode semantic model (D = Bool for U, polymorphic CPS for C)
    SemValU (..),
    svFst (..),
    svSnd (..),
    svApp (..),
    pickBool (..),
    envTailU (..),
    envInsertU (..),
    ValEnv (..),
    lookupValEnv (..),
    valEnvInsert (..),
    evalUTerm (..),
    evalUPrf (..),
    InSemU,
    SemPackU,
    UnpackedU (..),
    KType,
    VEnvSatAt (..),
    KEnvSat (..),
    evalStepUTerm,
    evalStepUPrf,
    stepCConversionSound,
    soundU,
    soundC,

    -- * Non-degeneracy, consistency, and direct contrast with Herbelin (2005)
    modeSeparatedNonDegenerate,
    modeSeparatedBoolDistinct,
    modeSeparatedConsistent,
    CollapseContrast (..),
    herbelinCollapseVsModeSeparation,

    -- * Concrete derivations exercising mode U dependency, F -| G, and mode C classical control
    dneTypeC (..),
    dniC,
    dneC,
    dneElimC,
    thunkedDNE,
    thunkedEtaCC,
    adjointUnitU,
    adjointCounitC,
    depBoolIdU,
    sigmaWitExampleU,
    etaCCReductionWitness,
) where

import Data.Kind (Type)
import Data.Logic.Adjoint.Herbelin.Dependent (
    DerivableCC (..),
    DerivableT (..),
    Env (..),
    EtaFlag (..),
    FormCC (..),
    FormT (..),
    TermCC (..),
    TermT (..),
    VarCmp (..),
    cmpVar (..),
    herbelinCollapse,
    herbelinTypedEtaCollapse,
    lookupEnv (..),
    shiftVar (..),
 )
import Data.Nat.Dependent (Nat (..), eqNat (..), plus (..))
import Data.Nat.Dependent.Properties (eqNatRefl)
import Data.Type.Equality.Dependent (Inspect (..), cong, sym, trans, (:~:) (Refl))
import Data.Void (Void, absurd)
import Prelude (Bool (..), Either (..), Eq, Show)

{- Note [Mode-Separated Dependent Types and the Fire Triangle]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
"Data.Logic.Adjoint.Herbelin.Dependent" mechanizes Hugo Herbelin's
(TLCA 2005) degeneracy theorems: when strong dependent Sigma-types (@wit@,
@prf@) share the same mode as computational classical control (@cc_k@ / @th k@
with @zeta_wit@, or typed @cc_k@ / @th k@ with @eta_cc@), the entire domain
collapses to a singleton (@|- x = y@ for all @x, y@).

This module mechanizes the adjoint mode-separation resolution developed across
the dependent linear, effectful, and multimodal literature:

  * Hugo Herbelin (2005), "On the Degeneracy of Sigma-Types in Presence of
    Computational Classical Logic", TLCA 2005, Springer LNCS 3461, pp. 209-220,
    Propositions 1, 2, 4, and 6, and Corollary 5.
  * Neelakantan R. Krishnaswami, Cecilia Pradic, and Nick Benton (2015),
    "Integrating Dependent and Linear Types", POPL 2015, ACM, pp. 17-30,
    Section 2 (Figures 1-5, system @LNL_D@) and Section 4 (Theorem 2): types
    in both the intuitionistic mode and the linear/effectful mode may depend
    ONLY on terms of the unrestricted intuitionistic mode, with adjoint shifts
    @F -| G@ mediating between modes.
  * Matthijs Vakar (2015), "Syntax and Semantics of Linear Dependent Types",
    FoSSaCS 2015 (arXiv:1405.0033), Sections 1-3 (Theorems 5 and 10): linear
    types are indexed over intuitionistic contexts and connected via a
    monoidal adjunction.
  * Pierre-Marie Pedrot and Nicolas Tabareau (2020), "The Fire Triangle: How
    to Mix Substitution, Dependent Elimination, and Effects", POPL 2020,
    PACMPL 4, Article 58 (hal-02383109), Section 2.1 (Definitions 1-3,
    Theorem 1) and Section 3 (Figure 3, dependent CBPV @dCBPV@): observable
    effects, unrestricted substitution, and dependent elimination cannot
    coexist in a single mode, but separating pure values (mode @U@/@V@) from
    effectful computations (mode @C@) via the CBPV adjunction @F -| U@
    restores full substitution and dependent elimination on pure values while
    confining observable effects to computations.
  * Daniel Gratzer, G. A. Kavvos, Andreas Nuyts, and Lars Birkedal (2021),
    "Multimodal Dependent Type Theory" (MTT), LICS 2020 / LMCS 17(3),
    pp. 11:1-11:67 (arXiv:2011.15021), Sections 2, 5, 6 (Theorem 6.8), and 10:
    generalizes modal separation of dependent contexts to arbitrary mode
    theories with explicit modalities.

Why mode separation blocks Herbelin's collapse even with full @eta_cc@:

  1. Pure mode @U@ supports strong @Sigma@-types ('UFSigma', 'UWit', 'UPPrf'),
     dependent @Pi@-types ('UFPi', 'UPLamD', 'UPAppD') with full substitution,
     dependent @Bool@ elimination ('UPBoolElim'), propositional equality
     ('UFEq', 'UPRefl', 'UPSubst'), and thunked @C@-computations ('UFG',
     'UPThunk').
  2. Mode @C@ supports full computational classical logic ('CCallCC',
     'CThrow'), adjoint shifts @F@ ('CFF', 'CReturn', 'CLet'), @F_D@
     ('CFDom', 'CRetDom', 'CLetDom'), @G@-forcing ('CForce'), dependent
     computations ('CFPi', 'CLamD', 'CAppD'), and value-to-computation arrows
     ('CFArrow', 'CLam', 'CApp'), together with full @StepC@ reductions
     including @zeta_let@ and @eta_cc@ ('SCEtaCC') participating in conversion
     under 'SUPCongThunk'.
  3. Because @UTerm@ (the only syntax allowed inside dependent types and
     equality) contains ONLY pure mode-@U@ constructs and 'UPThunk' evaluates
     opaquely to 'SVThunk' in 'evalUPrf', mode @U@ interprets into @D = Bool@
     while mode @C@ interprets into polymorphic continuation-passing semantics
     ('KType'). Thus @eta_cc@ and @zeta_let@ are validated without collapsing
     mode @U@ ('modeSeparatedNonDegenerate').
-}

-- ---------------------------------------------------------------------------
-- 1. Pure mode U and effectful mode C syntax
-- ---------------------------------------------------------------------------

-- | Pure mode-@U@ domain terms (the ONLY terms permitted in types and equality).
data UTerm
    = UVar Nat
    | UBool Bool
    | UWit UPrf
    | -- | Pure conditional @case cond of False -> falseBranch; True -> trueBranch@.
      UIf UTerm UTerm UTerm
    deriving (Eq, Show)

-- | Pure mode-@U@ proof terms (structural, pure dependent mode).
data UPrf
    = UPVar Nat
    | UPPair UTerm UPrf
    | UPPrf UPrf
    | UPRefl UTerm
    | UPSubst UPrf UPrf
    | UPLamD UPrf
    | UPAppD UPrf UTerm
    | -- | Dependent elimination on @Bool@: @rec_Bool scrut falseBranch trueBranch@.
      UPBoolElim UTerm UPrf UPrf
    | UPUnit
    | UPAbort UPrf
    | -- | Adjoint @G@-introduction: box a continuation-closed mode-@C@ computation as a pure value.
      UPThunk CComp
    deriving (Eq, Show)

-- | Pure mode-@U@ propositions / value types.
data UForm
    = UFEq UTerm UTerm
    | UFSigma UForm
    | UFPi UForm
    | UFTop
    | UFBot
    | -- | Adjoint shift @G : C -> U@ embedding a computation type into mode @U@.
      UFG CForm
    deriving (Eq, Show)

-- | Effectful / classical mode-@C@ computation types (indexed only by mode-@U@ terms).
data CForm
    = -- | Adjoint shift @F : U -> C@ lifting a mode-@U@ proposition into a computation type.
      CFF UForm
    | -- | Domain-returning computation @F_D@ producing a domain value in @D@.
      CFDom
    | -- | Dependent computation @Pi x : D. X(x)@ indexed by a pure mode-@U@ variable.
      CFPi CForm
    | -- | CBPV arrow @A ->_C X@ taking a pure mode-@U@ proof and running a mode-@C@ computation.
      CFArrow UForm CForm
    | -- | First-class classical negation @not_C X@ (reified continuation type) in mode @C@.
      CFNeg CForm
    | -- | Classical falsity @Bot_C@ in mode @C@.
      CFBot
    deriving (Eq, Show)

-- | Effectful / classical mode-@C@ computations with full @cc_k@ and @th k@.
data CComp
    = CReturn UPrf
    | CLet CComp CComp
    | CRetDom UTerm
    | CLetDom CComp CComp
    | CForce UPrf
    | CLamD CComp
    | CAppD CComp UTerm
    | CLam CComp
    | CApp CComp UPrf
    | CCallCC CComp
    | CThrow Nat CComp
    | CRefute Nat
    | CApplyNeg CComp CComp
    | CDNI CComp
    deriving (Eq, Show)

-- ---------------------------------------------------------------------------
-- 2. Shifting and substitution (domain, U-proof, and continuation scopes)
-- ---------------------------------------------------------------------------

-- | Shift domain variables @>= d@ by @1@ in a mode-@U@ term.
shiftDomUTerm :: Nat -> UTerm -> UTerm
shiftDomUTerm d (UVar n) = UVar (shiftVar d n)
shiftDomUTerm _ (UBool b) = UBool b
shiftDomUTerm d (UWit p) = UWit (shiftDomUPrf d p)
shiftDomUTerm d (UIf t tF tT) =
    UIf (shiftDomUTerm d t) (shiftDomUTerm d tF) (shiftDomUTerm d tT)

-- | Shift domain variables @>= d@ by @1@ in a mode-@U@ proof.
shiftDomUPrf :: Nat -> UPrf -> UPrf
shiftDomUPrf _ (UPVar i) = UPVar i
shiftDomUPrf d (UPPair t p) = UPPair (shiftDomUTerm d t) (shiftDomUPrf d p)
shiftDomUPrf d (UPPrf p) = UPPrf (shiftDomUPrf d p)
shiftDomUPrf d (UPRefl t) = UPRefl (shiftDomUTerm d t)
shiftDomUPrf d (UPSubst p1 p2) = UPSubst (shiftDomUPrf d p1) (shiftDomUPrf d p2)
shiftDomUPrf d (UPLamD p) = UPLamD (shiftDomUPrf (Succ d) p)
shiftDomUPrf d (UPAppD p t) = UPAppD (shiftDomUPrf d p) (shiftDomUTerm d t)
shiftDomUPrf d (UPBoolElim t pF pT) =
    UPBoolElim (shiftDomUTerm d t) (shiftDomUPrf d pF) (shiftDomUPrf d pT)
shiftDomUPrf _ UPUnit = UPUnit
shiftDomUPrf d (UPAbort p) = UPAbort (shiftDomUPrf d p)
shiftDomUPrf d (UPThunk c) = UPThunk (shiftDomCComp d c)

-- | Shift domain variables @>= d@ by @1@ in a mode-@U@ formula.
shiftDomUForm :: Nat -> UForm -> UForm
shiftDomUForm d (UFEq t1 t2) = UFEq (shiftDomUTerm d t1) (shiftDomUTerm d t2)
shiftDomUForm d (UFSigma a) = UFSigma (shiftDomUForm (Succ d) a)
shiftDomUForm d (UFPi a) = UFPi (shiftDomUForm (Succ d) a)
shiftDomUForm _ UFTop = UFTop
shiftDomUForm _ UFBot = UFBot
shiftDomUForm d (UFG x) = UFG (shiftDomCForm d x)

-- | Shift domain variables @>= d@ by @1@ in a mode-@C@ computation type.
shiftDomCForm :: Nat -> CForm -> CForm
shiftDomCForm d (CFF a) = CFF (shiftDomUForm d a)
shiftDomCForm _ CFDom = CFDom
shiftDomCForm d (CFPi x) = CFPi (shiftDomCForm (Succ d) x)
shiftDomCForm d (CFArrow a x) = CFArrow (shiftDomUForm d a) (shiftDomCForm d x)
shiftDomCForm d (CFNeg x) = CFNeg (shiftDomCForm d x)
shiftDomCForm _ CFBot = CFBot

-- | Shift domain variables @>= d@ by @1@ in a mode-@C@ computation.
shiftDomCComp :: Nat -> CComp -> CComp
shiftDomCComp d (CReturn p) = CReturn (shiftDomUPrf d p)
shiftDomCComp d (CLet c1 c2) = CLet (shiftDomCComp d c1) (shiftDomCComp d c2)
shiftDomCComp d (CRetDom t) = CRetDom (shiftDomUTerm d t)
shiftDomCComp d (CLetDom c1 c2) = CLetDom (shiftDomCComp d c1) (shiftDomCComp (Succ d) c2)
shiftDomCComp d (CForce p) = CForce (shiftDomUPrf d p)
shiftDomCComp d (CLamD c) = CLamD (shiftDomCComp (Succ d) c)
shiftDomCComp d (CAppD c t) = CAppD (shiftDomCComp d c) (shiftDomUTerm d t)
shiftDomCComp d (CLam c) = CLam (shiftDomCComp d c)
shiftDomCComp d (CApp c p) = CApp (shiftDomCComp d c) (shiftDomUPrf d p)
shiftDomCComp d (CCallCC c) = CCallCC (shiftDomCComp d c)
shiftDomCComp d (CThrow k c) = CThrow k (shiftDomCComp d c)
shiftDomCComp _ (CRefute k) = CRefute k
shiftDomCComp d (CApplyNeg c1 c2) = CApplyNeg (shiftDomCComp d c1) (shiftDomCComp d c2)
shiftDomCComp d (CDNI c) = CDNI (shiftDomCComp d c)

-- | Shift domain variables @>= d@ pointwise across a mode-@U@ context.
shiftDomCtxU :: Nat -> [UForm] -> [UForm]
shiftDomCtxU _ [] = []
shiftDomCtxU d (a : g) = shiftDomUForm d a : shiftDomCtxU d g

-- | Shift domain variables @>= d@ pointwise across a continuation context.
shiftDomCtxC :: Nat -> [CForm] -> [CForm]
shiftDomCtxC _ [] = []
shiftDomCtxC d (x : g) = shiftDomCForm d x : shiftDomCtxC d g

-- | Resolve a domain-variable comparison outcome to a mode-@U@ term.
substDomVarByCmp :: VarCmp -> UTerm -> UTerm
substDomVarByCmp (VCLt k) _ = UVar k
substDomVarByCmp VCEq u = u
substDomVarByCmp (VCGt k) _ = UVar k

-- | Substitute a pure mode-@U@ term @u@ for domain variable @d@ in a mode-@U@ term.
substDomUTerm :: Nat -> UTerm -> UTerm -> UTerm
substDomUTerm d u (UVar n) = substDomVarByCmp (cmpVar d n) u
substDomUTerm _ _ (UBool b) = UBool b
substDomUTerm d u (UWit p) = UWit (substDomUPrf d u p)
substDomUTerm d u (UIf t tF tT) =
    UIf (substDomUTerm d u t) (substDomUTerm d u tF) (substDomUTerm d u tT)

-- | Substitute a pure mode-@U@ term @u@ for domain variable @d@ in a mode-@U@ proof.
substDomUPrf :: Nat -> UTerm -> UPrf -> UPrf
substDomUPrf _ _ (UPVar i) = UPVar i
substDomUPrf d u (UPPair t p) = UPPair (substDomUTerm d u t) (substDomUPrf d u p)
substDomUPrf d u (UPPrf p) = UPPrf (substDomUPrf d u p)
substDomUPrf d u (UPRefl t) = UPRefl (substDomUTerm d u t)
substDomUPrf d u (UPSubst p1 p2) = UPSubst (substDomUPrf d u p1) (substDomUPrf d u p2)
substDomUPrf d u (UPLamD p) = UPLamD (substDomUPrf (Succ d) (shiftDomUTerm Zero u) p)
substDomUPrf d u (UPAppD p t) = UPAppD (substDomUPrf d u p) (substDomUTerm d u t)
substDomUPrf d u (UPBoolElim t pF pT) =
    UPBoolElim (substDomUTerm d u t) (substDomUPrf d u pF) (substDomUPrf d u pT)
substDomUPrf _ _ UPUnit = UPUnit
substDomUPrf d u (UPAbort p) = UPAbort (substDomUPrf d u p)
substDomUPrf d u (UPThunk c) = UPThunk (substDomCComp d u c)

-- | Substitute a pure mode-@U@ term @u@ for domain variable @d@ in a mode-@U@ formula.
substDomUForm :: Nat -> UTerm -> UForm -> UForm
substDomUForm d u (UFEq t1 t2) = UFEq (substDomUTerm d u t1) (substDomUTerm d u t2)
substDomUForm d u (UFSigma a) = UFSigma (substDomUForm (Succ d) (shiftDomUTerm Zero u) a)
substDomUForm d u (UFPi a) = UFPi (substDomUForm (Succ d) (shiftDomUTerm Zero u) a)
substDomUForm _ _ UFTop = UFTop
substDomUForm _ _ UFBot = UFBot
substDomUForm d u (UFG x) = UFG (substDomCForm d u x)

-- | Substitute a pure mode-@U@ term @u@ for domain variable @d@ in a mode-@C@ type.
substDomCForm :: Nat -> UTerm -> CForm -> CForm
substDomCForm d u (CFF a) = CFF (substDomUForm d u a)
substDomCForm _ _ CFDom = CFDom
substDomCForm d u (CFPi x) = CFPi (substDomCForm (Succ d) (shiftDomUTerm Zero u) x)
substDomCForm d u (CFArrow a x) = CFArrow (substDomUForm d u a) (substDomCForm d u x)
substDomCForm d u (CFNeg x) = CFNeg (substDomCForm d u x)
substDomCForm _ _ CFBot = CFBot

-- | Substitute a pure mode-@U@ term @u@ for domain variable @d@ in a mode-@C@ computation.
substDomCComp :: Nat -> UTerm -> CComp -> CComp
substDomCComp d u (CReturn p) = CReturn (substDomUPrf d u p)
substDomCComp d u (CLet c1 c2) =
    CLet (substDomCComp d u c1) (substDomCComp d (shiftPrfUTerm Zero u) c2)
substDomCComp d u (CRetDom t) = CRetDom (substDomUTerm d u t)
substDomCComp d u (CLetDom c1 c2) =
    CLetDom (substDomCComp d u c1) (substDomCComp (Succ d) (shiftDomUTerm Zero u) c2)
substDomCComp d u (CForce p) = CForce (substDomUPrf d u p)
substDomCComp d u (CLamD c) = CLamD (substDomCComp (Succ d) (shiftDomUTerm Zero u) c)
substDomCComp d u (CAppD c t) = CAppD (substDomCComp d u c) (substDomUTerm d u t)
substDomCComp d u (CLam c) = CLam (substDomCComp d (shiftPrfUTerm Zero u) c)
substDomCComp d u (CApp c p) = CApp (substDomCComp d u c) (substDomUPrf d u p)
substDomCComp d u (CCallCC c) = CCallCC (substDomCComp d u c)
substDomCComp d u (CThrow k c) = CThrow k (substDomCComp d u c)
substDomCComp _ _ (CRefute k) = CRefute k
substDomCComp d u (CApplyNeg c1 c2) = CApplyNeg (substDomCComp d u c1) (substDomCComp d u c2)
substDomCComp d u (CDNI c) = CDNI (substDomCComp d u c)

-- | Substitute @u@ for the top bound domain variable @Zero@ in a mode-@U@ formula.
substDomUFormTop :: UTerm -> UForm -> UForm
substDomUFormTop u a = substDomUForm Zero u a

-- | Substitute @u@ for the top bound domain variable @Zero@ in a mode-@C@ type.
substDomCFormTop :: UTerm -> CForm -> CForm
substDomCFormTop u x = substDomCForm Zero u x

-- | Shift mode-@U@ hypothesis variables @>= d@ by @1@ in a mode-@U@ term.
shiftPrfUTerm :: Nat -> UTerm -> UTerm
shiftPrfUTerm _ (UVar n) = UVar n
shiftPrfUTerm _ (UBool b) = UBool b
shiftPrfUTerm d (UWit p) = UWit (shiftPrfUPrf d p)
shiftPrfUTerm d (UIf t tF tT) =
    UIf (shiftPrfUTerm d t) (shiftPrfUTerm d tF) (shiftPrfUTerm d tT)

-- | Shift mode-@U@ hypothesis variables @>= d@ by @1@ in a mode-@U@ proof.
shiftPrfUPrf :: Nat -> UPrf -> UPrf
shiftPrfUPrf d (UPVar i) = UPVar (shiftVar d i)
shiftPrfUPrf d (UPPair t p) = UPPair (shiftPrfUTerm d t) (shiftPrfUPrf d p)
shiftPrfUPrf d (UPPrf p) = UPPrf (shiftPrfUPrf d p)
shiftPrfUPrf d (UPRefl t) = UPRefl (shiftPrfUTerm d t)
shiftPrfUPrf d (UPSubst p1 p2) = UPSubst (shiftPrfUPrf d p1) (shiftPrfUPrf d p2)
shiftPrfUPrf d (UPLamD p) = UPLamD (shiftPrfUPrf d p)
shiftPrfUPrf d (UPAppD p t) = UPAppD (shiftPrfUPrf d p) (shiftPrfUTerm d t)
shiftPrfUPrf d (UPBoolElim t pF pT) =
    UPBoolElim (shiftPrfUTerm d t) (shiftPrfUPrf d pF) (shiftPrfUPrf d pT)
shiftPrfUPrf _ UPUnit = UPUnit
shiftPrfUPrf d (UPAbort p) = UPAbort (shiftPrfUPrf d p)
shiftPrfUPrf d (UPThunk c) = UPThunk (shiftPrfCComp d c)

-- | Shift mode-@U@ hypothesis variables @>= d@ by @1@ in a mode-@U@ formula.
shiftPrfUForm :: Nat -> UForm -> UForm
shiftPrfUForm d (UFEq t1 t2) = UFEq (shiftPrfUTerm d t1) (shiftPrfUTerm d t2)
shiftPrfUForm d (UFSigma a) = UFSigma (shiftPrfUForm d a)
shiftPrfUForm d (UFPi a) = UFPi (shiftPrfUForm d a)
shiftPrfUForm _ UFTop = UFTop
shiftPrfUForm _ UFBot = UFBot
shiftPrfUForm d (UFG x) = UFG (shiftPrfCForm d x)

-- | Shift mode-@U@ hypothesis variables @>= d@ by @1@ in a mode-@C@ type.
shiftPrfCForm :: Nat -> CForm -> CForm
shiftPrfCForm d (CFF a) = CFF (shiftPrfUForm d a)
shiftPrfCForm _ CFDom = CFDom
shiftPrfCForm d (CFPi x) = CFPi (shiftPrfCForm d x)
shiftPrfCForm d (CFArrow a x) = CFArrow (shiftPrfUForm d a) (shiftPrfCForm d x)
shiftPrfCForm d (CFNeg x) = CFNeg (shiftPrfCForm d x)
shiftPrfCForm _ CFBot = CFBot

-- | Shift mode-@U@ hypothesis variables @>= d@ by @1@ in a mode-@C@ computation.
shiftPrfCComp :: Nat -> CComp -> CComp
shiftPrfCComp d (CReturn p) = CReturn (shiftPrfUPrf d p)
shiftPrfCComp d (CLet c1 c2) = CLet (shiftPrfCComp d c1) (shiftPrfCComp (Succ d) c2)
shiftPrfCComp d (CRetDom t) = CRetDom (shiftPrfUTerm d t)
shiftPrfCComp d (CLetDom c1 c2) = CLetDom (shiftPrfCComp d c1) (shiftPrfCComp d c2)
shiftPrfCComp d (CForce p) = CForce (shiftPrfUPrf d p)
shiftPrfCComp d (CLamD c) = CLamD (shiftPrfCComp d c)
shiftPrfCComp d (CAppD c t) = CAppD (shiftPrfCComp d c) (shiftPrfUTerm d t)
shiftPrfCComp d (CLam c) = CLam (shiftPrfCComp (Succ d) c)
shiftPrfCComp d (CApp c p) = CApp (shiftPrfCComp d c) (shiftPrfUPrf d p)
shiftPrfCComp d (CCallCC c) = CCallCC (shiftPrfCComp d c)
shiftPrfCComp d (CThrow k c) = CThrow k (shiftPrfCComp d c)
shiftPrfCComp _ (CRefute k) = CRefute k
shiftPrfCComp d (CApplyNeg c1 c2) = CApplyNeg (shiftPrfCComp d c1) (shiftPrfCComp d c2)
shiftPrfCComp d (CDNI c) = CDNI (shiftPrfCComp d c)

-- | Shift mode-@U@ hypothesis variables @>= d@ pointwise across a mode-@U@ context.
shiftPrfCtxU :: Nat -> [UForm] -> [UForm]
shiftPrfCtxU _ [] = []
shiftPrfCtxU d (a : g) = shiftPrfUForm d a : shiftPrfCtxU d g

-- | Shift mode-@U@ hypothesis variables @>= d@ pointwise across a continuation context.
shiftPrfCtxC :: Nat -> [CForm] -> [CForm]
shiftPrfCtxC _ [] = []
shiftPrfCtxC d (x : g) = shiftPrfCForm d x : shiftPrfCtxC d g

-- | Substitute a pure mode-@U@ proof @q@ for hypothesis variable @d@ in a mode-@U@ term.
substPrfUTerm :: Nat -> UPrf -> UTerm -> UTerm
substPrfUTerm _ _ (UVar n) = UVar n
substPrfUTerm _ _ (UBool b) = UBool b
substPrfUTerm d q (UWit p) = UWit (substPrfUPrf d q p)
substPrfUTerm d q (UIf t tF tT) =
    UIf (substPrfUTerm d q t) (substPrfUTerm d q tF) (substPrfUTerm d q tT)

-- | Resolve a proof-variable comparison outcome to a mode-@U@ proof.
substPrfVarByCmp :: VarCmp -> UPrf -> UPrf
substPrfVarByCmp (VCLt k) _ = UPVar k
substPrfVarByCmp VCEq q = q
substPrfVarByCmp (VCGt k) _ = UPVar k

-- | Substitute a pure mode-@U@ proof @q@ for hypothesis variable @d@ in a mode-@U@ proof.
substPrfUPrf :: Nat -> UPrf -> UPrf -> UPrf
substPrfUPrf d q (UPVar i) = substPrfVarByCmp (cmpVar d i) q
substPrfUPrf d q (UPPair t p) = UPPair (substPrfUTerm d q t) (substPrfUPrf d q p)
substPrfUPrf d q (UPPrf p) = UPPrf (substPrfUPrf d q p)
substPrfUPrf d q (UPRefl t) = UPRefl (substPrfUTerm d q t)
substPrfUPrf d q (UPSubst p1 p2) = UPSubst (substPrfUPrf d q p1) (substPrfUPrf d q p2)
substPrfUPrf d q (UPLamD p) = UPLamD (substPrfUPrf d (shiftDomUPrf Zero q) p)
substPrfUPrf d q (UPAppD p t) = UPAppD (substPrfUPrf d q p) (substPrfUTerm d q t)
substPrfUPrf d q (UPBoolElim t pF pT) =
    UPBoolElim (substPrfUTerm d q t) (substPrfUPrf d q pF) (substPrfUPrf d q pT)
substPrfUPrf _ _ UPUnit = UPUnit
substPrfUPrf d q (UPAbort p) = UPAbort (substPrfUPrf d q p)
substPrfUPrf d q (UPThunk c) = UPThunk (substPrfCComp d q c)

-- | Substitute a pure mode-@U@ proof @q@ for hypothesis variable @d@ in a mode-@C@ computation.
substPrfCComp :: Nat -> UPrf -> CComp -> CComp
substPrfCComp d q (CReturn p) = CReturn (substPrfUPrf d q p)
substPrfCComp d q (CLet c1 c2) =
    CLet (substPrfCComp d q c1) (substPrfCComp (Succ d) (shiftPrfUPrf Zero q) c2)
substPrfCComp d q (CRetDom t) = CRetDom (substPrfUTerm d q t)
substPrfCComp d q (CLetDom c1 c2) =
    CLetDom (substPrfCComp d q c1) (substPrfCComp d (shiftDomUPrf Zero q) c2)
substPrfCComp d q (CForce p) = CForce (substPrfUPrf d q p)
substPrfCComp d q (CLamD c) = CLamD (substPrfCComp d (shiftDomUPrf Zero q) c)
substPrfCComp d q (CAppD c t) = CAppD (substPrfCComp d q c) (substPrfUTerm d q t)
substPrfCComp d q (CLam c) = CLam (substPrfCComp (Succ d) (shiftPrfUPrf Zero q) c)
substPrfCComp d q (CApp c p) = CApp (substPrfCComp d q c) (substPrfUPrf d q p)
substPrfCComp d q (CCallCC c) = CCallCC (substPrfCComp d q c)
substPrfCComp d q (CThrow k c) = CThrow k (substPrfCComp d q c)
substPrfCComp _ _ (CRefute k) = CRefute k
substPrfCComp d q (CApplyNeg c1 c2) = CApplyNeg (substPrfCComp d q c1) (substPrfCComp d q c2)
substPrfCComp d q (CDNI c) = CDNI (substPrfCComp d q c)

{- | Shift free continuation variables @>= d@ by @1@ in a mode-@C@ computation.
Because mode-@U@ thunks ('UPThunk') are closed in continuations, shifting does
not enter mode-@U@ terms or types.
-}
shiftKCComp :: Nat -> CComp -> CComp
shiftKCComp _ (CReturn p) = CReturn p
shiftKCComp d (CLet c1 c2) = CLet (shiftKCComp d c1) (shiftKCComp d c2)
shiftKCComp _ (CRetDom t) = CRetDom t
shiftKCComp d (CLetDom c1 c2) = CLetDom (shiftKCComp d c1) (shiftKCComp d c2)
shiftKCComp _ (CForce p) = CForce p
shiftKCComp d (CLamD c) = CLamD (shiftKCComp d c)
shiftKCComp d (CAppD c t) = CAppD (shiftKCComp d c) t
shiftKCComp d (CLam c) = CLam (shiftKCComp d c)
shiftKCComp d (CApp c p) = CApp (shiftKCComp d c) p
shiftKCComp d (CCallCC c) = CCallCC (shiftKCComp (Succ d) c)
shiftKCComp d (CThrow k c) = CThrow (shiftVar d k) (shiftKCComp d c)
shiftKCComp d (CRefute k) = CRefute (shiftVar d k)
shiftKCComp d (CApplyNeg c1 c2) = CApplyNeg (shiftKCComp d c1) (shiftKCComp d c2)
shiftKCComp d (CDNI c) = CDNI (shiftKCComp d c)

-- | Decide whether a throw targets the @zeta_let@-captured continuation.
wrapLetThrow :: Bool -> Nat -> CComp -> CComp -> CComp
wrapLetThrow True k inner u = CThrow k (CLet inner u)
wrapLetThrow False k inner _ = CThrow k inner

{- | Structural commutation helper for @zeta_let@ in mode @C@: replace every
throw to continuation @target@ with a throw to @target@ wrapped in @CLet (-) u@.
-}
wrapLetC :: Nat -> CComp -> CComp -> CComp
wrapLetC _ _ (CReturn p) = CReturn p
wrapLetC target u (CLet c1 c2) =
    CLet (wrapLetC target u c1) (wrapLetC target (shiftPrfCComp Zero u) c2)
wrapLetC _ _ (CRetDom t) = CRetDom t
wrapLetC target u (CLetDom c1 c2) =
    CLetDom (wrapLetC target u c1) (wrapLetC target (shiftDomCComp Zero u) c2)
wrapLetC _ _ (CForce p) = CForce p
wrapLetC target u (CLamD c) = CLamD (wrapLetC target (shiftDomCComp Zero u) c)
wrapLetC target u (CAppD c t) = CAppD (wrapLetC target u c) t
wrapLetC target u (CLam c) = CLam (wrapLetC target (shiftPrfCComp Zero u) c)
wrapLetC target u (CApp c p) = CApp (wrapLetC target u c) p
wrapLetC target u (CCallCC c) = CCallCC (wrapLetC (Succ target) (shiftKCComp Zero u) c)
wrapLetC target u (CThrow k c) = wrapLetThrow (eqNat target k) k (wrapLetC target u c) u
wrapLetC _ _ (CRefute k) = CRefute k
wrapLetC target u (CApplyNeg c1 c2) = CApplyNeg (wrapLetC target u c1) (wrapLetC target u c2)
wrapLetC target u (CDNI c) = CDNI (wrapLetC target u c)

-- ---------------------------------------------------------------------------
-- 3. Mode C and Mode U reductions (including zeta_let and eta_cc) and conversion
-- ---------------------------------------------------------------------------

{- | One-step reduction on mode-@C@ computations, including adjoint @F@/@G@
beta rules, classical @zeta_throw@ and @zeta_let@ commutation rules, @beta_cc@,
and full @eta_cc@ ('SCEtaCC').
-}
type StepC :: CComp -> CComp -> Type
data StepC c1 c2 where
    SCBetaF :: StepC (CLet (CReturn p) c2) (substPrfCComp Zero p c2)
    SCBetaDom :: StepC (CLetDom (CRetDom t) c2) (substDomCComp Zero t c2)
    SCBetaG :: StepC (CForce (UPThunk c)) c
    SCBetaPi :: StepC (CAppD (CLamD c) t) (substDomCComp Zero t c)
    SCBetaArrow :: StepC (CApp (CLam c) p) (substPrfCComp Zero p c)
    SCZetaThrow :: StepC (CLet (CThrow k c) c2) (CThrow k c)
    SCZetaLet ::
        StepC
            (CLet (CCallCC c1) c2)
            (CCallCC (CLet (wrapLetC Zero (shiftKCComp Zero c2) c1) (shiftKCComp Zero c2)))
    SCBetaCC :: StepC (CCallCC (CThrow Zero (shiftKCComp Zero c))) c
    -- | Full @eta_cc@ reduction active in mode @C@: @cc_k c -> c@ when @k@ is not free in @c@.
    SCEtaCC :: StepC (CCallCC (shiftKCComp Zero c)) c
    SCCongLet1 :: StepC c1 c1' -> StepC (CLet c1 c2) (CLet c1' c2)
    SCCongLet2 :: StepC c2 c2' -> StepC (CLet c1 c2) (CLet c1 c2')
    SCCongCallCC :: StepC c c' -> StepC (CCallCC c) (CCallCC c')
    SCCongThrow :: StepC c c' -> StepC (CThrow k c) (CThrow k c')

-- | One-step pure reduction on mode-@U@ domain terms.
type StepUTerm :: UTerm -> UTerm -> Type
data StepUTerm t1 t2 where
    SUTIotaWit :: StepUTerm (UWit (UPPair t p)) t
    SUTIfFalse :: StepUTerm (UIf (UBool False) tF tT) tF
    SUTIfTrue :: StepUTerm (UIf (UBool True) tF tT) tT
    SUTCongWit :: StepUPrf p p' -> StepUTerm (UWit p) (UWit p')
    SUTCongIfCond :: StepUTerm t t' -> StepUTerm (UIf t tF tT) (UIf t' tF tT)
    SUTCongIfF :: StepUTerm tF tF' -> StepUTerm (UIf t tF tT) (UIf t tF' tT)
    SUTCongIfT :: StepUTerm tT tT' -> StepUTerm (UIf t tF tT) (UIf t tF tT')

{- | One-step reduction on mode-@U@ proofs, including 'SUPCongThunk' so that
full mode-@C@ reductions (including @zeta_let@ and @eta_cc@) participate in
conversion inside mode-@U@ thunks.
-}
type StepUPrf :: UPrf -> UPrf -> Type
data StepUPrf p1 p2 where
    SUPIotaPrf :: StepUPrf (UPPrf (UPPair t p)) p
    SUPBetaPi ::
        foreach (p :: UPrf) (t :: UTerm) ->
        StepUPrf (UPAppD (UPLamD p) t) (substDomUPrf Zero t p)
    SUPBetaBoolF :: StepUPrf (UPBoolElim (UBool False) pF pT) pF
    SUPBetaBoolT :: StepUPrf (UPBoolElim (UBool True) pF pT) pT
    SUPBetaSubst :: StepUPrf (UPSubst (UPRefl t) p) p
    SUPCongPairT :: StepUTerm t t' -> StepUPrf (UPPair t p) (UPPair t' p)
    SUPCongPairP :: StepUPrf p p' -> StepUPrf (UPPair t p) (UPPair t p')
    SUPCongPrf :: StepUPrf p p' -> StepUPrf (UPPrf p) (UPPrf p')
    SUPCongAppP :: StepUPrf p p' -> StepUPrf (UPAppD p t) (UPAppD p' t)
    SUPCongAppT :: StepUTerm t t' -> StepUPrf (UPAppD p t) (UPAppD p t')
    SUPCongBoolT :: StepUTerm t t' -> StepUPrf (UPBoolElim t pF pT) (UPBoolElim t' pF pT)
    -- | Congruence lifting any mode-@C@ reduction (including 'SCEtaCC' and 'SCZetaLet') into 'UPThunk'.
    SUPCongThunk :: StepC c c' -> StepUPrf (UPThunk c) (UPThunk c')

-- | One-step type reduction on mode-@U@ formulas.
type StepUForm :: UForm -> UForm -> Type
data StepUForm a b where
    SUFEqL :: StepUTerm t1 t1' -> StepUForm (UFEq t1 t2) (UFEq t1' t2)
    SUFEqR :: StepUTerm t2 t2' -> StepUForm (UFEq t1 t2) (UFEq t1 t2')
    SUFSigma :: StepUForm a b -> StepUForm (UFSigma a) (UFSigma b)
    SUFPi :: StepUForm a b -> StepUForm (UFPi a) (UFPi b)
    SUFG :: StepCForm x y -> StepUForm (UFG x) (UFG y)

-- | One-step type reduction on mode-@C@ computation types.
type StepCForm :: CForm -> CForm -> Type
data StepCForm x y where
    SCFF :: StepUForm a b -> StepCForm (CFF a) (CFF b)
    SCFPi :: StepCForm x y -> StepCForm (CFPi x) (CFPi y)
    SCFArrowA :: StepUForm a b -> StepCForm (CFArrow a x) (CFArrow b x)
    SCFArrowX :: StepCForm x y -> StepCForm (CFArrow a x) (CFArrow a y)
    SCFNeg :: StepCForm x y -> StepCForm (CFNeg x) (CFNeg y)

-- | Symmetric-transitive conversion on mode-@U@ formulas.
type ConvUForm :: UForm -> UForm -> Type
data ConvUForm a b where
    ConvURefl :: ConvUForm a a
    ConvUStep :: StepUForm a b -> ConvUForm a b
    ConvUSym :: ConvUForm a b -> ConvUForm b a
    ConvUTrans :: ConvUForm a b -> ConvUForm b c -> ConvUForm a c

-- | Symmetric-transitive conversion on mode-@C@ computation types.
type ConvCForm :: CForm -> CForm -> Type
data ConvCForm x y where
    ConvCRefl :: ConvCForm x x
    ConvCStep :: StepCForm x y -> ConvCForm x y
    ConvCSym :: ConvCForm x y -> ConvCForm y x
    ConvCTrans :: ConvCForm x y -> ConvCForm y z -> ConvCForm x z

-- ---------------------------------------------------------------------------
-- 4. Typing judgments for mode U and mode C
-- ---------------------------------------------------------------------------

-- | De Bruijn lookup in a pure mode-@U@ hypothesis context @Gamma@.
type ULookup :: [UForm] -> Nat -> UForm -> Type
data ULookup g i a where
    ULZero :: ULookup (a : g) Zero a
    ULSucc :: ULookup g i a -> ULookup (b : g) (Succ i) a

-- | De Bruijn lookup in a mode-@C@ continuation context @Delta@.
type KLookup :: [CForm] -> Nat -> CForm -> Type
data KLookup d i x where
    KLZero :: KLookup (x : d) Zero x
    KLSucc :: KLookup d i x -> KLookup (y : d) (Succ i) x

-- | Insertion position of a continuation type @y@ at depth @k@ into @d@ to produce @dWithY@.
type KInsert :: Nat -> CForm -> [CForm] -> [CForm] -> Type
data KInsert k y d dWithY where
    KIHere :: KInsert Zero y d (y : d)
    KIThere :: KInsert k y d dWithY -> KInsert (Succ k) y (z : d) (z : dWithY)

{- | Pure mode-@U@ typing judgment @Gamma |-_U p : A@. Supports full strong
@Sigma@-types, dependent @Pi@-types, full dependent @Bool@ elimination,
equality, conversion, and thunking of continuation-closed mode-@C@ computations.
-}
type HasTypeU :: [UForm] -> UPrf -> UForm -> Type
data HasTypeU g p a where
    HTUVar ::
        ULookup g i a ->
        HasTypeU g (UPVar i) a
    HTUPair ::
        foreach (a :: UForm) (t :: UTerm) (p :: UPrf) ->
        HasTypeU g p (substDomUFormTop t a) ->
        HasTypeU g (UPPair t p) (UFSigma a)
    HTUPrf ::
        foreach (a :: UForm) (p :: UPrf) ->
        HasTypeU g p (UFSigma a) ->
        HasTypeU g (UPPrf p) (substDomUFormTop (UWit p) a)
    HTURefl ::
        HasTypeU g (UPRefl t) (UFEq t t)
    HTUSubst ::
        foreach (a :: UForm) (t1 :: UTerm) (t2 :: UTerm) (p1 :: UPrf) (p2 :: UPrf) ->
        HasTypeU g p1 (UFEq t1 t2) ->
        HasTypeU g p2 (substDomUFormTop t1 a) ->
        HasTypeU g (UPSubst p1 p2) (substDomUFormTop t2 a)
    HTULamD ::
        HasTypeU (shiftDomCtxU Zero g) p a ->
        HasTypeU g (UPLamD p) (UFPi a)
    HTUAppD ::
        foreach (a :: UForm) (t :: UTerm) (p :: UPrf) ->
        HasTypeU g p (UFPi a) ->
        HasTypeU g (UPAppD p t) (substDomUFormTop t a)
    HTUBoolElim ::
        foreach (a :: UForm) (t :: UTerm) (pF :: UPrf) (pT :: UPrf) ->
        HasTypeU g pF (substDomUFormTop (UBool False) a) ->
        HasTypeU g pT (substDomUFormTop (UBool True) a) ->
        HasTypeU g (UPBoolElim t pF pT) (substDomUFormTop t a)
    HTUUnit ::
        HasTypeU g UPUnit UFTop
    HTUAbort ::
        HasTypeU g p UFBot ->
        HasTypeU g (UPAbort p) a
    HTUThunk ::
        HasTypeC g '[] c x ->
        HasTypeU g (UPThunk c) (UFG x)
    HTUConv ::
        forall {g :: [UForm]} {b :: UForm} {a :: UForm}.
        foreach (p :: UPrf) ->
        ConvUForm a b ->
        HasTypeU g p a ->
        HasTypeU g p b

{- | Effectful / classical mode-@C@ typing judgment @Gamma ; Delta |-_C c : X@.
Supports adjoint @F@ and @G@ shifts, @F_D@, dependent computations @Pi_C@,
CBPV arrows @A ->_C X@, and full classical control @cc_k@ / @th k@.
-}
type HasTypeC :: [UForm] -> [CForm] -> CComp -> CForm -> Type
data HasTypeC g d c x where
    HTCReturn ::
        forall {g :: [UForm]} {d :: [CForm]}.
        foreach (a :: UForm) (p :: UPrf) ->
        HasTypeU g p a ->
        HasTypeC g d (CReturn p) (CFF a)
    HTCLet ::
        foreach (a :: UForm) (y :: CForm) ->
        HasTypeC g d c1 (CFF a) ->
        HasTypeC (shiftPrfUForm Zero a : shiftPrfCtxU Zero g) (shiftPrfCtxC Zero d) c2 (shiftPrfCForm Zero y) ->
        HasTypeC g d (CLet c1 c2) y
    HTCRetDom ::
        foreach (t :: UTerm) ->
        HasTypeC g d (CRetDom t) CFDom
    HTCLetDom ::
        foreach (y :: CForm) ->
        HasTypeC g d c1 CFDom ->
        HasTypeC (shiftDomCtxU Zero g) (shiftDomCtxC Zero d) c2 (shiftDomCForm Zero y) ->
        HasTypeC g d (CLetDom c1 c2) y
    HTCForce ::
        foreach (v :: UPrf) ->
        HasTypeU g v (UFG x) ->
        HasTypeC g d (CForce v) x
    HTCLamD ::
        HasTypeC (shiftDomCtxU Zero g) (shiftDomCtxC Zero d) c x ->
        HasTypeC g d (CLamD c) (CFPi x)
    HTCAppD ::
        foreach (x :: CForm) (t :: UTerm) ->
        HasTypeC g d c (CFPi x) ->
        HasTypeC g d (CAppD c t) (substDomCFormTop t x)
    HTCLam ::
        foreach (a :: UForm) (x :: CForm) ->
        HasTypeC (shiftPrfUForm Zero a : shiftPrfCtxU Zero g) (shiftPrfCtxC Zero d) c (shiftPrfCForm Zero x) ->
        HasTypeC g d (CLam c) (CFArrow a x)
    HTCApp ::
        forall {g :: [UForm]} {d :: [CForm]} {x :: CForm} {c :: CComp}.
        foreach (a :: UForm) (p :: UPrf) ->
        HasTypeC g d c (CFArrow a x) ->
        HasTypeU g p a ->
        HasTypeC g d (CApp c p) x
    HTCCallCC ::
        foreach (x :: CForm) ->
        HasTypeC g (x : d) c x ->
        HasTypeC g d (CCallCC c) x
    HTCThrow ::
        KLookup d i y ->
        HasTypeC g d c y ->
        HasTypeC g d (CThrow i c) z
    HTCRefute ::
        KLookup d i x ->
        HasTypeC g d (CRefute i) (CFNeg x)
    HTCApplyNeg ::
        HasTypeC g d c1 (CFNeg x) ->
        HasTypeC g d c2 x ->
        HasTypeC g d (CApplyNeg c1 c2) z
    HTCDNI ::
        HasTypeC g d c x ->
        HasTypeC g d (CDNI c) (CFNeg (CFNeg x))
    HTCConv ::
        ConvCForm x y ->
        HasTypeC g d c x ->
        HasTypeC g d c y

-- | Derivability of a pure mode-@U@ proposition @A@ in context @Gamma@.
type DerivableU :: [UForm] -> UForm -> Type
data DerivableU g a where
    MkDerivableU :: foreach (p :: UPrf) -> HasTypeU g p a -> DerivableU g a

-- | Shift a continuation lookup across an inserted continuation entry at depth @k@.
shiftKLookup ::
    forall {k :: Nat} {y :: CForm} {d :: [CForm]} {dWithY :: [CForm]} {i :: Nat} {x :: CForm}.
    KInsert k y d dWithY ->
    KLookup d i x ->
    KLookup dWithY (shiftVar k i) x
shiftKLookup KIHere lk = KLSucc lk
shiftKLookup (KIThere _) KLZero = KLZero
shiftKLookup (KIThere ins) (KLSucc lk) = KLSucc (shiftKLookup ins lk)

-- | Shift a 'KInsert' witness across a domain shift on the continuation context.
shiftDomKInsert ::
    forall {k :: Nat} {y :: CForm} {d :: [CForm]} {dWithY :: [CForm]}.
    KInsert k y d dWithY ->
    KInsert k (shiftDomCForm Zero y) (shiftDomCtxC Zero d) (shiftDomCtxC Zero dWithY)
shiftDomKInsert KIHere = KIHere
shiftDomKInsert (KIThere ins) = KIThere (shiftDomKInsert ins)

-- | Shift a 'KInsert' witness across a proof-variable shift on the continuation context.
shiftPrfKInsert ::
    forall {k :: Nat} {y :: CForm} {d :: [CForm]} {dWithY :: [CForm]}.
    KInsert k y d dWithY ->
    KInsert k (shiftPrfCForm Zero y) (shiftPrfCtxC Zero d) (shiftPrfCtxC Zero dWithY)
shiftPrfKInsert KIHere = KIHere
shiftPrfKInsert (KIThere ins) = KIThere (shiftPrfKInsert ins)

-- | Continuation-weakening admissibility for mode-@C@ typing derivations.
shiftKHasTypeC ::
    forall {g :: [UForm]} {k :: Nat} {y :: CForm} {d :: [CForm]} {dWithY :: [CForm]} {c :: CComp} {x :: CForm}.
    KInsert k y d dWithY ->
    HasTypeC g d c x ->
    HasTypeC g dWithY (shiftKCComp k c) x
shiftKHasTypeC _ (HTCReturn a p hp) = HTCReturn a p hp
shiftKHasTypeC ins (HTCLet a y' h1 h2) =
    HTCLet a y' (shiftKHasTypeC ins h1) (shiftKHasTypeC (shiftPrfKInsert ins) h2)
shiftKHasTypeC _ (HTCRetDom t) = HTCRetDom t
shiftKHasTypeC ins (HTCLetDom y' h1 h2) =
    HTCLetDom y' (shiftKHasTypeC ins h1) (shiftKHasTypeC (shiftDomKInsert ins) h2)
shiftKHasTypeC _ (HTCForce v hv) = HTCForce v hv
shiftKHasTypeC ins (HTCLamD hc) = HTCLamD (shiftKHasTypeC (shiftDomKInsert ins) hc)
shiftKHasTypeC ins (HTCAppD x' t hc) = HTCAppD x' t (shiftKHasTypeC ins hc)
shiftKHasTypeC ins (HTCLam a x' hc) = HTCLam a x' (shiftKHasTypeC (shiftPrfKInsert ins) hc)
shiftKHasTypeC ins (HTCApp a p hc hp) = HTCApp a p (shiftKHasTypeC ins hc) hp
shiftKHasTypeC ins (HTCCallCC x' hc) = HTCCallCC x' (shiftKHasTypeC (KIThere ins) hc)
shiftKHasTypeC ins (HTCThrow lk hc) = HTCThrow (shiftKLookup ins lk) (shiftKHasTypeC ins hc)
shiftKHasTypeC ins (HTCRefute lk) = HTCRefute (shiftKLookup ins lk)
shiftKHasTypeC ins (HTCApplyNeg h1 h2) = HTCApplyNeg (shiftKHasTypeC ins h1) (shiftKHasTypeC ins h2)
shiftKHasTypeC ins (HTCDNI hc) = HTCDNI (shiftKHasTypeC ins hc)
shiftKHasTypeC ins (HTCConv cv hc) = HTCConv cv (shiftKHasTypeC ins hc)

-- ---------------------------------------------------------------------------
-- 5. Two-mode semantic model (D = Bool for U, polymorphic CPS for C)
-- ---------------------------------------------------------------------------

-- | Semantic value hierarchy for pure mode-@U@ proofs over @D = Bool@.
data SemValU
    = SVUnit
    | SVPair Bool SemValU
    | SVPi SemValU SemValU
    | SVThunk
    deriving (Eq, Show)

-- | First projection of a semantic pair.
svFst :: SemValU -> Bool
svFst (SVPair b _) = b
svFst _ = False

-- | Second projection of a semantic pair.
svSnd :: SemValU -> SemValU
svSnd (SVPair _ v) = v
svSnd _ = SVUnit

-- | Semantic application of a @Pi@-value over @D = Bool@.
svApp :: SemValU -> Bool -> SemValU
svApp (SVPi vF _) False = vF
svApp (SVPi _ vT) True = vT
svApp _ _ = SVUnit

-- | Conditional selection on @Bool@ (false branch first, true branch second).
pickBool :: forall {a :: Type}. Bool -> a -> a -> a
pickBool False x _ = x
pickBool True _ y = y

-- | Tail of a domain environment collapsing @EnvCons _ e@ definitionally to @e@.
envTailU :: Env -> Env
envTailU (EnvCons _ e) = e
envTailU (EnvInit x) = EnvTail (EnvInit x)
envTailU (EnvTail e) = EnvTail (EnvTail e)

-- | Insert a domain value @b@ at depth @d@ in @Env@ so @envInsertU (Succ d) b (EnvCons a rho) == EnvCons a (envInsertU d b rho)@.
envInsertU :: Nat -> Bool -> Env -> Env
envInsertU Zero b e = EnvCons b e
envInsertU (Succ d) b e = EnvCons (lookupEnv e Zero) (envInsertU d b (envTailU e))

-- | Valuation environment mapping pure mode-@U@ hypothesis variables to 'SemValU'.
data ValEnv
    = ValEnvNil
    | ValEnvCons SemValU ValEnv
    | ValEnvTail ValEnv
    deriving (Eq, Show)

-- | Look up a mode-@U@ hypothesis variable in a 'ValEnv'.
lookupValEnv :: ValEnv -> Nat -> SemValU
lookupValEnv ValEnvNil _ = SVUnit
lookupValEnv (ValEnvCons v _) Zero = v
lookupValEnv (ValEnvCons _ g) (Succ n) = lookupValEnv g n
lookupValEnv (ValEnvTail g) n = lookupValEnv g (Succ n)

-- | Insert a semantic value @v@ at depth @d@ in a 'ValEnv'.
valEnvInsert :: Nat -> SemValU -> ValEnv -> ValEnv
valEnvInsert Zero v g = ValEnvCons v g
valEnvInsert (Succ d) v g = ValEnvCons (lookupValEnv g Zero) (valEnvInsert d v (ValEnvTail g))

-- | Evaluate a pure mode-@U@ domain term in @D = Bool@.
evalUTerm :: Env -> ValEnv -> UTerm -> Bool
evalUTerm rho _ (UVar n) = lookupEnv rho n
evalUTerm _ _ (UBool b) = b
evalUTerm rho gamma (UWit p) = svFst (evalUPrf rho gamma p)
evalUTerm rho gamma (UIf t tF tT) =
    pickBool (evalUTerm rho gamma t) (evalUTerm rho gamma tF) (evalUTerm rho gamma tT)

{- | Evaluate a pure mode-@U@ proof in 'SemValU'. Crucially, 'UPThunk' evaluates
to the opaque value 'SVThunk' without running the mode-@C@ computation, so
every mode-@C@ reduction (including @eta_cc@ and @zeta_let@) leaves 'evalUPrf'
strictly invariant.
-}
evalUPrf :: Env -> ValEnv -> UPrf -> SemValU
evalUPrf _ gamma (UPVar i) = lookupValEnv gamma i
evalUPrf rho gamma (UPPair t p) = SVPair (evalUTerm rho gamma t) (evalUPrf rho gamma p)
evalUPrf rho gamma (UPPrf p) = svSnd (evalUPrf rho gamma p)
evalUPrf _ _ (UPRefl _) = SVUnit
evalUPrf rho gamma (UPSubst _ p2) = evalUPrf rho gamma p2
evalUPrf rho gamma (UPLamD p) =
    SVPi (evalUPrf (EnvCons False rho) gamma p) (evalUPrf (EnvCons True rho) gamma p)
evalUPrf rho gamma (UPAppD p t) = svApp (evalUPrf rho gamma p) (evalUTerm rho gamma t)
evalUPrf rho gamma (UPBoolElim t pF pT) =
    pickBool (evalUTerm rho gamma t) (evalUPrf rho gamma pF) (evalUPrf rho gamma pT)
evalUPrf _ _ UPUnit = SVUnit
evalUPrf _ _ (UPAbort _) = SVUnit
evalUPrf _ _ (UPThunk _) = SVThunk

-- | Two-equation singleton inspection for @Bool@.
revealBool :: foreach (b :: Bool) -> Inspect b
revealBool False = Reveal False Refl
revealBool True = Reveal True Refl

-- | Four-equation singleton inspection for 'SemValU'.
revealSemValU :: foreach (v :: SemValU) -> Inspect v
revealSemValU SVUnit = Reveal SVUnit Refl
revealSemValU (SVPair b v2) = Reveal (SVPair b v2) Refl
revealSemValU (SVPi vF vT) = Reveal (SVPi vF vT) Refl
revealSemValU SVThunk = Reveal SVThunk Refl

-- | Looking up in @envTailU e@ agrees with shifted lookup in @e@.
lookupEnvTailU ::
    foreach (e :: Env) (k :: Nat) ->
    lookupEnv (envTailU e) k :~: lookupEnv e (Succ k)
lookupEnvTailU (EnvCons _ _) _ = Refl
lookupEnvTailU (EnvInit _) _ = Refl
lookupEnvTailU (EnvTail _) _ = Refl

-- | Looking up a shifted variable in an 'envInsertU'-extended domain environment.
lookupEnvInsertShift ::
    foreach (rho :: Env) (d :: Nat) (b :: Bool) (n :: Nat) ->
    lookupEnv (envInsertU d b rho) (shiftVar d n) :~: lookupEnv rho n
lookupEnvInsertShift _ Zero _ _ = Refl
lookupEnvInsertShift _ (Succ _) _ Zero = Refl
lookupEnvInsertShift rho (Succ d) b (Succ k) =
    trans (lookupEnvInsertShift (envTailU rho) d b k) (lookupEnvTailU rho k)

-- | Looking up a shifted variable in a 'valEnvInsert'-extended proof environment.
lookupValEnvInsertShift ::
    forall (gamma :: ValEnv).
    foreach (d :: Nat) (v :: SemValU) (n :: Nat) ->
    lookupValEnv (valEnvInsert d v gamma) (shiftVar d n) :~: lookupValEnv gamma n
lookupValEnvInsertShift Zero _ _ = Refl
lookupValEnvInsertShift (Succ _) _ Zero = Refl
lookupValEnvInsertShift (Succ d) v (Succ k) = lookupValEnvInsertShift @(ValEnvTail gamma) d v k

-- | Characterize @lookupEnv (envInsertU d b rho) n@ by cases on @cmpVar d n@.
type CmpLookupU :: Nat -> Bool -> Env -> Nat -> VarCmp -> Type
data CmpLookupU d b rho n r where
    CLtU :: foreach (k :: Nat) -> (lookupEnv (envInsertU d b rho) n :~: lookupEnv rho k) -> CmpLookupU d b rho n (VCLt k)
    CEqU :: (lookupEnv (envInsertU d b rho) n :~: b) -> CmpLookupU d b rho n VCEq
    CGtU :: foreach (k :: Nat) -> (lookupEnv (envInsertU d b rho) n :~: lookupEnv rho k) -> CmpLookupU d b rho n (VCGt k)

-- | Looking up a variable compared against @d@ in an 'envInsertU'-extended environment.
cmpLookupEnvU ::
    foreach (rho :: Env) (d :: Nat) (b :: Bool) (n :: Nat) ->
    CmpLookupU d b rho n (cmpVar d n)
cmpLookupEnvU _ Zero _ Zero = CEqU Refl
cmpLookupEnvU _ Zero _ (Succ k) = CGtU k Refl
cmpLookupEnvU _ (Succ _) _ Zero = CLtU Zero Refl
cmpLookupEnvU rho (Succ d) b (Succ k) =
    case cmpLookupEnvU (envTailU rho) d b k of
        CLtU j eq -> CLtU (Succ j) (trans eq (lookupEnvTailU rho j))
        CEqU eq -> CEqU eq
        CGtU j eq -> CGtU (Succ j) (trans eq (lookupEnvTailU rho j))

-- | Domain-shift invariance for 'evalUTerm'.
evalShiftDomUTerm ::
    foreach (rho :: Env) (gamma :: ValEnv) (d :: Nat) (b :: Bool) (t :: UTerm) ->
    evalUTerm (envInsertU d b rho) gamma (shiftDomUTerm d t) :~: evalUTerm rho gamma t
evalShiftDomUTerm rho _ d b (UVar n) = lookupEnvInsertShift rho d b n
evalShiftDomUTerm _ _ _ _ (UBool _) = Refl
evalShiftDomUTerm rho gamma d b (UWit p) = cong svFst (evalShiftDomUPrf rho gamma d b p)
evalShiftDomUTerm rho gamma d b (UIf t tF tT) =
    case evalShiftDomUTerm rho gamma d b t of
        Refl ->
            case evalShiftDomUTerm rho gamma d b tF of
                Refl ->
                    case evalShiftDomUTerm rho gamma d b tT of
                        Refl -> Refl

-- | Domain-shift invariance for 'evalUPrf'.
evalShiftDomUPrf ::
    foreach (rho :: Env) (gamma :: ValEnv) (d :: Nat) (b :: Bool) (p :: UPrf) ->
    evalUPrf (envInsertU d b rho) gamma (shiftDomUPrf d p) :~: evalUPrf rho gamma p
evalShiftDomUPrf _ _ _ _ (UPVar _) = Refl
evalShiftDomUPrf rho gamma d b (UPPair t p) =
    case evalShiftDomUTerm rho gamma d b t of
        Refl ->
            case evalShiftDomUPrf rho gamma d b p of
                Refl -> Refl
evalShiftDomUPrf rho gamma d b (UPPrf p) = cong svSnd (evalShiftDomUPrf rho gamma d b p)
evalShiftDomUPrf _ _ _ _ (UPRefl _) = Refl
evalShiftDomUPrf rho gamma d b (UPSubst _ p2) = evalShiftDomUPrf rho gamma d b p2
evalShiftDomUPrf rho gamma d b (UPLamD p) =
    case evalShiftDomUPrf (EnvCons False rho) gamma (Succ d) b p of
        Refl ->
            case evalShiftDomUPrf (EnvCons True rho) gamma (Succ d) b p of
                Refl -> Refl
evalShiftDomUPrf rho gamma d b (UPAppD p t) =
    case evalShiftDomUPrf rho gamma d b p of
        Refl ->
            case evalShiftDomUTerm rho gamma d b t of
                Refl -> Refl
evalShiftDomUPrf rho gamma d b (UPBoolElim t pF pT) =
    case evalShiftDomUTerm rho gamma d b t of
        Refl ->
            case evalShiftDomUPrf rho gamma d b pF of
                Refl ->
                    case evalShiftDomUPrf rho gamma d b pT of
                        Refl -> Refl
evalShiftDomUPrf _ _ _ _ UPUnit = Refl
evalShiftDomUPrf _ _ _ _ (UPAbort _) = Refl
evalShiftDomUPrf _ _ _ _ (UPThunk _) = Refl

-- | Domain substitution lemma for 'evalUTerm'.
evalSubstDomUTerm ::
    foreach (rho :: Env) (gamma :: ValEnv) (d :: Nat) (u :: UTerm) (t :: UTerm) ->
    evalUTerm rho gamma (substDomUTerm d u t)
        :~: evalUTerm (envInsertU d (evalUTerm rho gamma u) rho) gamma t
evalSubstDomUTerm rho gamma d u (UVar n) =
    case cmpLookupEnvU rho d (evalUTerm rho gamma u) n of
        CLtU _ eq -> sym eq
        CEqU eq -> sym eq
        CGtU _ eq -> sym eq
evalSubstDomUTerm _ _ _ _ (UBool _) = Refl
evalSubstDomUTerm rho gamma d u (UWit p) = cong svFst (evalSubstDomUPrf rho gamma d u p)
evalSubstDomUTerm rho gamma d u (UIf t tF tT) =
    case evalSubstDomUTerm rho gamma d u t of
        Refl ->
            case evalSubstDomUTerm rho gamma d u tF of
                Refl ->
                    case evalSubstDomUTerm rho gamma d u tT of
                        Refl -> Refl

-- | Domain substitution lemma for 'evalUPrf'.
evalSubstDomUPrf ::
    foreach (rho :: Env) (gamma :: ValEnv) (d :: Nat) (u :: UTerm) (p :: UPrf) ->
    evalUPrf rho gamma (substDomUPrf d u p)
        :~: evalUPrf (envInsertU d (evalUTerm rho gamma u) rho) gamma p
evalSubstDomUPrf _ _ _ _ (UPVar _) = Refl
evalSubstDomUPrf rho gamma d u (UPPair t p) =
    case evalSubstDomUTerm rho gamma d u t of
        Refl ->
            case evalSubstDomUPrf rho gamma d u p of
                Refl -> Refl
evalSubstDomUPrf rho gamma d u (UPPrf p) = cong svSnd (evalSubstDomUPrf rho gamma d u p)
evalSubstDomUPrf _ _ _ _ (UPRefl _) = Refl
evalSubstDomUPrf rho gamma d u (UPSubst _ p2) = evalSubstDomUPrf rho gamma d u p2
evalSubstDomUPrf rho gamma d u (UPLamD p) =
    case evalShiftDomUTerm rho gamma Zero False u of
        Refl ->
            case evalShiftDomUTerm rho gamma Zero True u of
                Refl ->
                    case evalSubstDomUPrf (EnvCons False rho) gamma (Succ d) (shiftDomUTerm Zero u) p of
                        Refl ->
                            case evalSubstDomUPrf (EnvCons True rho) gamma (Succ d) (shiftDomUTerm Zero u) p of
                                Refl -> Refl
evalSubstDomUPrf rho gamma d u (UPAppD p t) =
    case evalSubstDomUPrf rho gamma d u p of
        Refl ->
            case evalSubstDomUTerm rho gamma d u t of
                Refl -> Refl
evalSubstDomUPrf rho gamma d u (UPBoolElim t pF pT) =
    case evalSubstDomUTerm rho gamma d u t of
        Refl ->
            case evalSubstDomUPrf rho gamma d u pF of
                Refl ->
                    case evalSubstDomUPrf rho gamma d u pT of
                        Refl -> Refl
evalSubstDomUPrf _ _ _ _ UPUnit = Refl
evalSubstDomUPrf _ _ _ _ (UPAbort _) = Refl
evalSubstDomUPrf _ _ _ _ (UPThunk _) = Refl

-- | Proof-variable shift invariance for 'evalUTerm'.
evalShiftPrfUTerm ::
    foreach (rho :: Env) (gamma :: ValEnv) (d :: Nat) (v :: SemValU) (t :: UTerm) ->
    evalUTerm rho (valEnvInsert d v gamma) (shiftPrfUTerm d t) :~: evalUTerm rho gamma t
evalShiftPrfUTerm _ _ _ _ (UVar _) = Refl
evalShiftPrfUTerm _ _ _ _ (UBool _) = Refl
evalShiftPrfUTerm rho gamma d v (UWit p) = cong svFst (evalShiftPrfUPrf rho gamma d v p)
evalShiftPrfUTerm rho gamma d v (UIf t tF tT) =
    case evalShiftPrfUTerm rho gamma d v t of
        Refl ->
            case evalShiftPrfUTerm rho gamma d v tF of
                Refl ->
                    case evalShiftPrfUTerm rho gamma d v tT of
                        Refl -> Refl

-- | Proof-variable shift invariance for 'evalUPrf'.
evalShiftPrfUPrf ::
    foreach (rho :: Env) (gamma :: ValEnv) (d :: Nat) (v :: SemValU) (p :: UPrf) ->
    evalUPrf rho (valEnvInsert d v gamma) (shiftPrfUPrf d p) :~: evalUPrf rho gamma p
evalShiftPrfUPrf _ gamma d v (UPVar i) = lookupValEnvInsertShift @gamma d v i
evalShiftPrfUPrf rho gamma d v (UPPair t p) =
    case evalShiftPrfUTerm rho gamma d v t of
        Refl ->
            case evalShiftPrfUPrf rho gamma d v p of
                Refl -> Refl
evalShiftPrfUPrf rho gamma d v (UPPrf p) = cong svSnd (evalShiftPrfUPrf rho gamma d v p)
evalShiftPrfUPrf _ _ _ _ (UPRefl _) = Refl
evalShiftPrfUPrf rho gamma d v (UPSubst _ p2) = evalShiftPrfUPrf rho gamma d v p2
evalShiftPrfUPrf rho gamma d v (UPLamD p) =
    case evalShiftPrfUPrf (EnvCons False rho) gamma d v p of
        Refl ->
            case evalShiftPrfUPrf (EnvCons True rho) gamma d v p of
                Refl -> Refl
evalShiftPrfUPrf rho gamma d v (UPAppD p t) =
    case evalShiftPrfUPrf rho gamma d v p of
        Refl ->
            case evalShiftPrfUTerm rho gamma d v t of
                Refl -> Refl
evalShiftPrfUPrf rho gamma d v (UPBoolElim t pF pT) =
    case evalShiftPrfUTerm rho gamma d v t of
        Refl ->
            case evalShiftPrfUPrf rho gamma d v pF of
                Refl ->
                    case evalShiftPrfUPrf rho gamma d v pT of
                        Refl -> Refl
evalShiftPrfUPrf _ _ _ _ UPUnit = Refl
evalShiftPrfUPrf _ _ _ _ (UPAbort _) = Refl
evalShiftPrfUPrf _ _ _ _ (UPThunk _) = Refl

-- | Soundness of mode-@U@ domain-term reductions in @D = Bool@.
evalStepUTerm ::
    forall {t1 :: UTerm} {t2 :: UTerm}.
    foreach (rho :: Env) (gamma :: ValEnv) ->
    StepUTerm t1 t2 ->
    evalUTerm rho gamma t1 :~: evalUTerm rho gamma t2
evalStepUTerm _ _ SUTIotaWit = Refl
evalStepUTerm _ _ SUTIfFalse = Refl
evalStepUTerm _ _ SUTIfTrue = Refl
evalStepUTerm rho gamma (SUTCongWit sp) = cong svFst (evalStepUPrf rho gamma sp)
evalStepUTerm rho gamma (SUTCongIfCond st) =
    case evalStepUTerm rho gamma st of
        Refl -> Refl
evalStepUTerm rho gamma (SUTCongIfF st) =
    case evalStepUTerm rho gamma st of
        Refl -> Refl
evalStepUTerm rho gamma (SUTCongIfT st) =
    case evalStepUTerm rho gamma st of
        Refl -> Refl

{- | Soundness of mode-@U@ proof reductions in 'SemValU', including
'SUPCongThunk' for arbitrary mode-@C@ reductions (such as @eta_cc@ and
@zeta_let@).
-}
evalStepUPrf ::
    forall {p1 :: UPrf} {p2 :: UPrf}.
    foreach (rho :: Env) (gamma :: ValEnv) ->
    StepUPrf p1 p2 ->
    evalUPrf rho gamma p1 :~: evalUPrf rho gamma p2
evalStepUPrf _ _ SUPIotaPrf = Refl
evalStepUPrf rho gamma (SUPBetaPi p t) =
    case evalSubstDomUPrf rho gamma Zero t p of
        eqSub ->
            case revealBool (evalUTerm rho gamma t) of
                Reveal False Refl -> sym eqSub
                Reveal True Refl -> sym eqSub
evalStepUPrf _ _ SUPBetaBoolF = Refl
evalStepUPrf _ _ SUPBetaBoolT = Refl
evalStepUPrf _ _ SUPBetaSubst = Refl
evalStepUPrf rho gamma (SUPCongPairT st) =
    case evalStepUTerm rho gamma st of
        Refl -> Refl
evalStepUPrf rho gamma (SUPCongPairP sp) =
    case evalStepUPrf rho gamma sp of
        Refl -> Refl
evalStepUPrf rho gamma (SUPCongPrf sp) = cong svSnd (evalStepUPrf rho gamma sp)
evalStepUPrf rho gamma (SUPCongAppP sp) =
    case evalStepUPrf rho gamma sp of
        Refl -> Refl
evalStepUPrf rho gamma (SUPCongAppT st) =
    case evalStepUTerm rho gamma st of
        Refl -> Refl
evalStepUPrf rho gamma (SUPCongBoolT st) =
    case evalStepUTerm rho gamma st of
        Refl -> Refl
evalStepUPrf _ _ (SUPCongThunk _) = Refl

-- | Logical relation interpreting pure mode-@U@ formulas into Haskell 'Type'.
type InSemU :: Type -> Env -> ValEnv -> SemValU -> UForm -> Type
type family InSemU r rho gamma v a where
    InSemU r rho gamma SVUnit (UFEq t1 t2) = evalUTerm rho gamma t1 :~: evalUTerm rho gamma t2
    InSemU r rho gamma _ (UFEq _ _) = Void
    InSemU r rho gamma (SVPair b v2) (UFSigma a) = InSemU r (EnvCons b rho) gamma v2 a
    InSemU r rho gamma _ (UFSigma _) = Void
    InSemU r rho gamma (SVPi vF vT) (UFPi a) =
        (InSemU r (EnvCons False rho) gamma vF a, InSemU r (EnvCons True rho) gamma vT a)
    InSemU r rho gamma _ (UFPi _) = Void
    InSemU r rho gamma SVUnit UFTop = ()
    InSemU r rho gamma _ UFTop = Void
    InSemU r rho gamma _ UFBot = Void
    InSemU r rho gamma SVThunk (UFG x) = KType r rho gamma x -> r
    InSemU r rho gamma _ (UFG _) = Void

-- | Closed type family packing a mode-@U@ semantic value together with its 'InSemU' witness.
type SemPackU :: Type -> Env -> ValEnv -> UForm -> Type
type family SemPackU r rho gamma a where
    SemPackU r rho gamma (UFEq t1 t2) = evalUTerm rho gamma t1 :~: evalUTerm rho gamma t2
    SemPackU r rho gamma (UFSigma a) =
        Either (SemPackU r (EnvCons False rho) gamma a) (SemPackU r (EnvCons True rho) gamma a)
    SemPackU r rho gamma (UFPi a) =
        (SemPackU r (EnvCons False rho) gamma a, SemPackU r (EnvCons True rho) gamma a)
    SemPackU _ _ _ UFTop = ()
    SemPackU _ _ _ UFBot = Void
    SemPackU r rho gamma (UFG x) = KType r rho gamma x -> r

-- | Non-recursive existential unpacker pairing a 'SemValU' with its 'InSemU' witness.
type UnpackedU :: Type -> Env -> ValEnv -> UForm -> Type
data UnpackedU r rho gamma a where
    MkUnpackedU ::
        foreach (v :: SemValU) ->
        InSemU r rho gamma v a ->
        UnpackedU r rho gamma a

-- | Pack a value and its 'InSemU' witness into the closed family 'SemPackU'.
packInSemU ::
    forall (r :: Type).
    foreach (rho :: Env) (gamma :: ValEnv) (v :: SemValU) (a :: UForm) ->
    InSemU r rho gamma v a ->
    SemPackU r rho gamma a
packInSemU _ _ SVUnit (UFEq _ _) eq = eq
packInSemU _ _ (SVPair _ _) (UFEq _ _) h = absurd h
packInSemU _ _ (SVPi _ _) (UFEq _ _) h = absurd h
packInSemU _ _ SVThunk (UFEq _ _) h = absurd h
packInSemU rho gamma (SVPair False v2) (UFSigma a) h =
    Left (packInSemU @r (EnvCons False rho) gamma v2 a h)
packInSemU rho gamma (SVPair True v2) (UFSigma a) h =
    Right (packInSemU @r (EnvCons True rho) gamma v2 a h)
packInSemU _ _ SVUnit (UFSigma _) h = absurd h
packInSemU _ _ (SVPi _ _) (UFSigma _) h = absurd h
packInSemU _ _ SVThunk (UFSigma _) h = absurd h
packInSemU rho gamma (SVPi vF vT) (UFPi a) (hF, hT) =
    ( packInSemU @r (EnvCons False rho) gamma vF a hF
    , packInSemU @r (EnvCons True rho) gamma vT a hT
    )
packInSemU _ _ SVUnit (UFPi _) h = absurd h
packInSemU _ _ (SVPair _ _) (UFPi _) h = absurd h
packInSemU _ _ SVThunk (UFPi _) h = absurd h
packInSemU _ _ SVUnit UFTop () = ()
packInSemU _ _ (SVPair _ _) UFTop h = absurd h
packInSemU _ _ (SVPi _ _) UFTop h = absurd h
packInSemU _ _ SVThunk UFTop h = absurd h
packInSemU _ _ _ UFBot h = h
packInSemU _ _ SVThunk (UFG _) f = f
packInSemU _ _ SVUnit (UFG _) h = absurd h
packInSemU _ _ (SVPair _ _) (UFG _) h = absurd h
packInSemU _ _ (SVPi _ _) (UFG _) h = absurd h

-- | Unpack a 'SemPackU' element into a concrete 'SemValU' and its 'InSemU' witness.
unpackSemPackU ::
    forall (r :: Type).
    foreach (rho :: Env) (gamma :: ValEnv) (a :: UForm) ->
    SemPackU r rho gamma a ->
    UnpackedU r rho gamma a
unpackSemPackU _ _ (UFEq _ _) eq = MkUnpackedU SVUnit eq
unpackSemPackU rho gamma (UFSigma a) (Left pk) =
    case unpackSemPackU @r (EnvCons False rho) gamma a pk of
        MkUnpackedU v2 h2 -> MkUnpackedU (SVPair False v2) h2
unpackSemPackU rho gamma (UFSigma a) (Right pk) =
    case unpackSemPackU @r (EnvCons True rho) gamma a pk of
        MkUnpackedU v2 h2 -> MkUnpackedU (SVPair True v2) h2
unpackSemPackU rho gamma (UFPi a) (pkF, pkT) =
    case unpackSemPackU @r (EnvCons False rho) gamma a pkF of
        MkUnpackedU vF hF ->
            case unpackSemPackU @r (EnvCons True rho) gamma a pkT of
                MkUnpackedU vT hT -> MkUnpackedU (SVPi vF vT) (hF, hT)
unpackSemPackU _ _ UFTop () = MkUnpackedU SVUnit ()
unpackSemPackU _ _ UFBot v = absurd v
unpackSemPackU _ _ (UFG _) f = MkUnpackedU SVThunk f

-- | Polymorphic CPS continuation type interpreting mode-@C@ computation types.
type KType :: Type -> Env -> ValEnv -> CForm -> Type
type family KType r rho gamma x where
    KType r rho gamma (CFF a) = SemPackU r rho gamma a -> r
    KType r _ _ CFDom = Bool -> r
    KType r rho gamma (CFPi x) =
        (KType r (EnvCons False rho) gamma x -> r, KType r (EnvCons True rho) gamma x -> r) -> r
    KType r rho gamma (CFArrow a x) =
        (SemPackU r rho gamma a -> KType r rho gamma x -> r) -> r
    KType r rho gamma (CFNeg x) = KType r rho gamma x -> r
    KType r _ _ CFBot = Void -> r

-- | Satisfaction of a mode-@U@ hypothesis context @g@ starting at offset @d@.
type VEnvSatAt :: Type -> Env -> ValEnv -> Nat -> [UForm] -> Type
data VEnvSatAt r rho gamma d g where
    VESNil :: VEnvSatAt r rho gamma d '[]
    VESCons ::
        InSemU r rho gamma (lookupValEnv gamma d) a ->
        VEnvSatAt r rho gamma (Succ d) g ->
        VEnvSatAt r rho gamma d (a : g)

-- | Satisfaction of a mode-@C@ continuation context @Delta@.
type KEnvSat :: Type -> Env -> ValEnv -> [CForm] -> Type
data KEnvSat r rho gamma d where
    KESNil :: KEnvSat r rho gamma '[]
    KESCons ::
        KType r rho gamma x ->
        KEnvSat r rho gamma d ->
        KEnvSat r rho gamma (x : d)

-- ---------------------------------------------------------------------------
-- 6. Semantic transport lemmas for InSemU and KType
-- ---------------------------------------------------------------------------

-- | Transport 'InSemU' forward across a domain shift @shiftDomUForm d a@.
inSemUShiftDom ::
    forall (r :: Type).
    foreach (rho :: Env) (gamma :: ValEnv) (d :: Nat) (b :: Bool) (v :: SemValU) (a :: UForm) ->
    InSemU r rho gamma v a ->
    InSemU r (envInsertU d b rho) gamma v (shiftDomUForm d a)
inSemUShiftDom rho gamma d b SVUnit (UFEq t1 t2) eq =
    trans (evalShiftDomUTerm rho gamma d b t1) (trans eq (sym (evalShiftDomUTerm rho gamma d b t2)))
inSemUShiftDom _ _ _ _ (SVPair _ _) (UFEq _ _) x = x
inSemUShiftDom _ _ _ _ (SVPi _ _) (UFEq _ _) x = x
inSemUShiftDom _ _ _ _ SVThunk (UFEq _ _) x = x
inSemUShiftDom rho gamma d b (SVPair b0 v2) (UFSigma a) h =
    inSemUShiftDom @r (EnvCons b0 rho) gamma (Succ d) b v2 a h
inSemUShiftDom _ _ _ _ SVUnit (UFSigma _) x = x
inSemUShiftDom _ _ _ _ (SVPi _ _) (UFSigma _) x = x
inSemUShiftDom _ _ _ _ SVThunk (UFSigma _) x = x
inSemUShiftDom rho gamma d b (SVPi vF vT) (UFPi a) (hF, hT) =
    ( inSemUShiftDom @r (EnvCons False rho) gamma (Succ d) b vF a hF
    , inSemUShiftDom @r (EnvCons True rho) gamma (Succ d) b vT a hT
    )
inSemUShiftDom _ _ _ _ SVUnit (UFPi _) x = x
inSemUShiftDom _ _ _ _ (SVPair _ _) (UFPi _) x = x
inSemUShiftDom _ _ _ _ SVThunk (UFPi _) x = x
inSemUShiftDom _ _ _ _ SVUnit UFTop () = ()
inSemUShiftDom _ _ _ _ (SVPair _ _) UFTop x = x
inSemUShiftDom _ _ _ _ (SVPi _ _) UFTop x = x
inSemUShiftDom _ _ _ _ SVThunk UFTop x = x
inSemUShiftDom _ _ _ _ _ UFBot x = x
inSemUShiftDom rho gamma d b SVThunk (UFG x) f = \kx -> f (kTypeUnshiftDom @r rho gamma d b x kx)
inSemUShiftDom _ _ _ _ SVUnit (UFG _) x = x
inSemUShiftDom _ _ _ _ (SVPair _ _) (UFG _) x = x
inSemUShiftDom _ _ _ _ (SVPi _ _) (UFG _) x = x

-- | Transport 'InSemU' backward across a domain shift @shiftDomUForm d a@.
inSemUUnshiftDom ::
    forall (r :: Type).
    foreach (rho :: Env) (gamma :: ValEnv) (d :: Nat) (b :: Bool) (v :: SemValU) (a :: UForm) ->
    InSemU r (envInsertU d b rho) gamma v (shiftDomUForm d a) ->
    InSemU r rho gamma v a
inSemUUnshiftDom rho gamma d b SVUnit (UFEq t1 t2) eq =
    trans (sym (evalShiftDomUTerm rho gamma d b t1)) (trans eq (evalShiftDomUTerm rho gamma d b t2))
inSemUUnshiftDom _ _ _ _ (SVPair _ _) (UFEq _ _) x = x
inSemUUnshiftDom _ _ _ _ (SVPi _ _) (UFEq _ _) x = x
inSemUUnshiftDom _ _ _ _ SVThunk (UFEq _ _) x = x
inSemUUnshiftDom rho gamma d b (SVPair b0 v2) (UFSigma a) h =
    inSemUUnshiftDom @r (EnvCons b0 rho) gamma (Succ d) b v2 a h
inSemUUnshiftDom _ _ _ _ SVUnit (UFSigma _) x = x
inSemUUnshiftDom _ _ _ _ (SVPi _ _) (UFSigma _) x = x
inSemUUnshiftDom _ _ _ _ SVThunk (UFSigma _) x = x
inSemUUnshiftDom rho gamma d b (SVPi vF vT) (UFPi a) (hF, hT) =
    ( inSemUUnshiftDom @r (EnvCons False rho) gamma (Succ d) b vF a hF
    , inSemUUnshiftDom @r (EnvCons True rho) gamma (Succ d) b vT a hT
    )
inSemUUnshiftDom _ _ _ _ SVUnit (UFPi _) x = x
inSemUUnshiftDom _ _ _ _ (SVPair _ _) (UFPi _) x = x
inSemUUnshiftDom _ _ _ _ SVThunk (UFPi _) x = x
inSemUUnshiftDom _ _ _ _ SVUnit UFTop () = ()
inSemUUnshiftDom _ _ _ _ (SVPair _ _) UFTop x = x
inSemUUnshiftDom _ _ _ _ (SVPi _ _) UFTop x = x
inSemUUnshiftDom _ _ _ _ SVThunk UFTop x = x
inSemUUnshiftDom _ _ _ _ _ UFBot x = x
inSemUUnshiftDom rho gamma d b SVThunk (UFG x) f = \kx -> f (kTypeShiftDom @r rho gamma d b x kx)
inSemUUnshiftDom _ _ _ _ SVUnit (UFG _) x = x
inSemUUnshiftDom _ _ _ _ (SVPair _ _) (UFG _) x = x
inSemUUnshiftDom _ _ _ _ (SVPi _ _) (UFG _) x = x

-- | Transport 'KType' forward across a domain shift @shiftDomCForm d x@.
kTypeShiftDom ::
    forall (r :: Type).
    foreach (rho :: Env) (gamma :: ValEnv) (d :: Nat) (b :: Bool) (x :: CForm) ->
    KType r rho gamma x ->
    KType r (envInsertU d b rho) gamma (shiftDomCForm d x)
kTypeShiftDom rho gamma d b (CFF a) k =
    \pk ->
        case unpackSemPackU @r (envInsertU d b rho) gamma (shiftDomUForm d a) pk of
            MkUnpackedU v hv -> k (packInSemU @r rho gamma v a (inSemUUnshiftDom @r rho gamma d b v a hv))
kTypeShiftDom _ _ _ _ CFDom k = k
kTypeShiftDom rho gamma d b (CFPi x) k =
    \(fF, fT) ->
        k
            ( \kF -> fF (kTypeShiftDom @r (EnvCons False rho) gamma (Succ d) b x kF)
            , \kT -> fT (kTypeShiftDom @r (EnvCons True rho) gamma (Succ d) b x kT)
            )
kTypeShiftDom rho gamma d b (CFArrow a x) k =
    \f ->
        k
            ( \pk kx ->
                case unpackSemPackU @r rho gamma a pk of
                    MkUnpackedU v hv ->
                        f
                            (packInSemU @r (envInsertU d b rho) gamma v (shiftDomUForm d a) (inSemUShiftDom @r rho gamma d b v a hv))
                            (kTypeShiftDom @r rho gamma d b x kx)
            )
kTypeShiftDom rho gamma d b (CFNeg x) k = \kx -> k (kTypeUnshiftDom @r rho gamma d b x kx)
kTypeShiftDom _ _ _ _ CFBot k = k

-- | Transport 'KType' backward across a domain shift @shiftDomCForm d x@.
kTypeUnshiftDom ::
    forall (r :: Type).
    foreach (rho :: Env) (gamma :: ValEnv) (d :: Nat) (b :: Bool) (x :: CForm) ->
    KType r (envInsertU d b rho) gamma (shiftDomCForm d x) ->
    KType r rho gamma x
kTypeUnshiftDom rho gamma d b (CFF a) k =
    \pk ->
        case unpackSemPackU @r rho gamma a pk of
            MkUnpackedU v hv ->
                k (packInSemU @r (envInsertU d b rho) gamma v (shiftDomUForm d a) (inSemUShiftDom @r rho gamma d b v a hv))
kTypeUnshiftDom _ _ _ _ CFDom k = k
kTypeUnshiftDom rho gamma d b (CFPi x) k =
    \(fF, fT) ->
        k
            ( \kF -> fF (kTypeUnshiftDom @r (EnvCons False rho) gamma (Succ d) b x kF)
            , \kT -> fT (kTypeUnshiftDom @r (EnvCons True rho) gamma (Succ d) b x kT)
            )
kTypeUnshiftDom rho gamma d b (CFArrow a x) k =
    \f ->
        k
            ( \pk kx ->
                case unpackSemPackU @r (envInsertU d b rho) gamma (shiftDomUForm d a) pk of
                    MkUnpackedU v hv ->
                        f
                            (packInSemU @r rho gamma v a (inSemUUnshiftDom @r rho gamma d b v a hv))
                            (kTypeUnshiftDom @r rho gamma d b x kx)
            )
kTypeUnshiftDom rho gamma d b (CFNeg x) k = \kx -> k (kTypeShiftDom @r rho gamma d b x kx)
kTypeUnshiftDom _ _ _ _ CFBot k = k

-- | Transport 'InSemU' forward across domain substitution @substDomUForm d u a@.
inSemUSubstDom ::
    forall (r :: Type).
    foreach (rho :: Env) (gamma :: ValEnv) (d :: Nat) (u :: UTerm) (v :: SemValU) (a :: UForm) ->
    InSemU r (envInsertU d (evalUTerm rho gamma u) rho) gamma v a ->
    InSemU r rho gamma v (substDomUForm d u a)
inSemUSubstDom rho gamma d u SVUnit (UFEq t1 t2) eq =
    trans (evalSubstDomUTerm rho gamma d u t1) (trans eq (sym (evalSubstDomUTerm rho gamma d u t2)))
inSemUSubstDom _ _ _ _ (SVPair _ _) (UFEq _ _) x = x
inSemUSubstDom _ _ _ _ (SVPi _ _) (UFEq _ _) x = x
inSemUSubstDom _ _ _ _ SVThunk (UFEq _ _) x = x
inSemUSubstDom rho gamma d u (SVPair b0 v2) (UFSigma a) h =
    case evalShiftDomUTerm rho gamma Zero b0 u of
        Refl -> inSemUSubstDom @r (EnvCons b0 rho) gamma (Succ d) (shiftDomUTerm Zero u) v2 a h
inSemUSubstDom _ _ _ _ SVUnit (UFSigma _) x = x
inSemUSubstDom _ _ _ _ (SVPi _ _) (UFSigma _) x = x
inSemUSubstDom _ _ _ _ SVThunk (UFSigma _) x = x
inSemUSubstDom rho gamma d u (SVPi vF vT) (UFPi a) (hF, hT) =
    ( case evalShiftDomUTerm rho gamma Zero False u of
        Refl -> inSemUSubstDom @r (EnvCons False rho) gamma (Succ d) (shiftDomUTerm Zero u) vF a hF
    , case evalShiftDomUTerm rho gamma Zero True u of
        Refl -> inSemUSubstDom @r (EnvCons True rho) gamma (Succ d) (shiftDomUTerm Zero u) vT a hT
    )
inSemUSubstDom _ _ _ _ SVUnit (UFPi _) x = x
inSemUSubstDom _ _ _ _ (SVPair _ _) (UFPi _) x = x
inSemUSubstDom _ _ _ _ SVThunk (UFPi _) x = x
inSemUSubstDom _ _ _ _ SVUnit UFTop () = ()
inSemUSubstDom _ _ _ _ (SVPair _ _) UFTop x = x
inSemUSubstDom _ _ _ _ (SVPi _ _) UFTop x = x
inSemUSubstDom _ _ _ _ SVThunk UFTop x = x
inSemUSubstDom _ _ _ _ _ UFBot x = x
inSemUSubstDom rho gamma d u SVThunk (UFG x) f = \kx -> f (kTypeUnsubstDom @r rho gamma d u x kx)
inSemUSubstDom _ _ _ _ SVUnit (UFG _) x = x
inSemUSubstDom _ _ _ _ (SVPair _ _) (UFG _) x = x
inSemUSubstDom _ _ _ _ (SVPi _ _) (UFG _) x = x

-- | Transport 'InSemU' backward across domain substitution @substDomUForm d u a@.
inSemUUnsubstDom ::
    forall (r :: Type).
    foreach (rho :: Env) (gamma :: ValEnv) (d :: Nat) (u :: UTerm) (v :: SemValU) (a :: UForm) ->
    InSemU r rho gamma v (substDomUForm d u a) ->
    InSemU r (envInsertU d (evalUTerm rho gamma u) rho) gamma v a
inSemUUnsubstDom rho gamma d u SVUnit (UFEq t1 t2) eq =
    trans (sym (evalSubstDomUTerm rho gamma d u t1)) (trans eq (evalSubstDomUTerm rho gamma d u t2))
inSemUUnsubstDom _ _ _ _ (SVPair _ _) (UFEq _ _) x = x
inSemUUnsubstDom _ _ _ _ (SVPi _ _) (UFEq _ _) x = x
inSemUUnsubstDom _ _ _ _ SVThunk (UFEq _ _) x = x
inSemUUnsubstDom rho gamma d u (SVPair b0 v2) (UFSigma a) h =
    case evalShiftDomUTerm rho gamma Zero b0 u of
        Refl -> inSemUUnsubstDom @r (EnvCons b0 rho) gamma (Succ d) (shiftDomUTerm Zero u) v2 a h
inSemUUnsubstDom _ _ _ _ SVUnit (UFSigma _) x = x
inSemUUnsubstDom _ _ _ _ (SVPi _ _) (UFSigma _) x = x
inSemUUnsubstDom _ _ _ _ SVThunk (UFSigma _) x = x
inSemUUnsubstDom rho gamma d u (SVPi vF vT) (UFPi a) (hF, hT) =
    ( case evalShiftDomUTerm rho gamma Zero False u of
        Refl -> inSemUUnsubstDom @r (EnvCons False rho) gamma (Succ d) (shiftDomUTerm Zero u) vF a hF
    , case evalShiftDomUTerm rho gamma Zero True u of
        Refl -> inSemUUnsubstDom @r (EnvCons True rho) gamma (Succ d) (shiftDomUTerm Zero u) vT a hT
    )
inSemUUnsubstDom _ _ _ _ SVUnit (UFPi _) x = x
inSemUUnsubstDom _ _ _ _ (SVPair _ _) (UFPi _) x = x
inSemUUnsubstDom _ _ _ _ SVThunk (UFPi _) x = x
inSemUUnsubstDom _ _ _ _ SVUnit UFTop () = ()
inSemUUnsubstDom _ _ _ _ (SVPair _ _) UFTop x = x
inSemUUnsubstDom _ _ _ _ (SVPi _ _) UFTop x = x
inSemUUnsubstDom _ _ _ _ SVThunk UFTop x = x
inSemUUnsubstDom _ _ _ _ _ UFBot x = x
inSemUUnsubstDom rho gamma d u SVThunk (UFG x) f = \kx -> f (kTypeSubstDom @r rho gamma d u x kx)
inSemUUnsubstDom _ _ _ _ SVUnit (UFG _) x = x
inSemUUnsubstDom _ _ _ _ (SVPair _ _) (UFG _) x = x
inSemUUnsubstDom _ _ _ _ (SVPi _ _) (UFG _) x = x

-- | Transport 'KType' forward across domain substitution @substDomCForm d u x@.
kTypeSubstDom ::
    forall (r :: Type).
    foreach (rho :: Env) (gamma :: ValEnv) (d :: Nat) (u :: UTerm) (x :: CForm) ->
    KType r (envInsertU d (evalUTerm rho gamma u) rho) gamma x ->
    KType r rho gamma (substDomCForm d u x)
kTypeSubstDom rho gamma d u (CFF a) k =
    \pk ->
        case unpackSemPackU @r rho gamma (substDomUForm d u a) pk of
            MkUnpackedU v hv ->
                k
                    ( packInSemU
                        @r
                        (envInsertU d (evalUTerm rho gamma u) rho)
                        gamma
                        v
                        a
                        (inSemUUnsubstDom @r rho gamma d u v a hv)
                    )
kTypeSubstDom _ _ _ _ CFDom k = k
kTypeSubstDom rho gamma d u (CFPi x) k =
    \(fF, fT) ->
        k
            ( case evalShiftDomUTerm rho gamma Zero False u of
                Refl -> \kF -> fF (kTypeSubstDom @r (EnvCons False rho) gamma (Succ d) (shiftDomUTerm Zero u) x kF)
            , case evalShiftDomUTerm rho gamma Zero True u of
                Refl -> \kT -> fT (kTypeSubstDom @r (EnvCons True rho) gamma (Succ d) (shiftDomUTerm Zero u) x kT)
            )
kTypeSubstDom rho gamma d u (CFArrow a x) k =
    \f ->
        k
            ( \pk kx ->
                case unpackSemPackU @r (envInsertU d (evalUTerm rho gamma u) rho) gamma a pk of
                    MkUnpackedU v hv ->
                        f
                            (packInSemU @r rho gamma v (substDomUForm d u a) (inSemUSubstDom @r rho gamma d u v a hv))
                            (kTypeSubstDom @r rho gamma d u x kx)
            )
kTypeSubstDom rho gamma d u (CFNeg x) k = \kx -> k (kTypeUnsubstDom @r rho gamma d u x kx)
kTypeSubstDom _ _ _ _ CFBot k = k

-- | Transport 'KType' backward across domain substitution @substDomCForm d u x@.
kTypeUnsubstDom ::
    forall (r :: Type).
    foreach (rho :: Env) (gamma :: ValEnv) (d :: Nat) (u :: UTerm) (x :: CForm) ->
    KType r rho gamma (substDomCForm d u x) ->
    KType r (envInsertU d (evalUTerm rho gamma u) rho) gamma x
kTypeUnsubstDom rho gamma d u (CFF a) k =
    \pk ->
        case unpackSemPackU @r (envInsertU d (evalUTerm rho gamma u) rho) gamma a pk of
            MkUnpackedU v hv ->
                k (packInSemU @r rho gamma v (substDomUForm d u a) (inSemUSubstDom @r rho gamma d u v a hv))
kTypeUnsubstDom _ _ _ _ CFDom k = k
kTypeUnsubstDom rho gamma d u (CFPi x) k =
    \(fF, fT) ->
        k
            ( case evalShiftDomUTerm rho gamma Zero False u of
                Refl -> \kF -> fF (kTypeUnsubstDom @r (EnvCons False rho) gamma (Succ d) (shiftDomUTerm Zero u) x kF)
            , case evalShiftDomUTerm rho gamma Zero True u of
                Refl -> \kT -> fT (kTypeUnsubstDom @r (EnvCons True rho) gamma (Succ d) (shiftDomUTerm Zero u) x kT)
            )
kTypeUnsubstDom rho gamma d u (CFArrow a x) k =
    \f ->
        k
            ( \pk kx ->
                case unpackSemPackU @r rho gamma (substDomUForm d u a) pk of
                    MkUnpackedU v hv ->
                        f
                            ( packInSemU
                                @r
                                (envInsertU d (evalUTerm rho gamma u) rho)
                                gamma
                                v
                                a
                                (inSemUUnsubstDom @r rho gamma d u v a hv)
                            )
                            (kTypeUnsubstDom @r rho gamma d u x kx)
            )
kTypeUnsubstDom rho gamma d u (CFNeg x) k = \kx -> k (kTypeSubstDom @r rho gamma d u x kx)
kTypeUnsubstDom _ _ _ _ CFBot k = k

-- | Transport 'InSemU' forward across a proof-variable shift @shiftPrfUForm d a@.
inSemUShiftPrf ::
    forall (r :: Type).
    foreach (rho :: Env) (gamma :: ValEnv) (d :: Nat) (w :: SemValU) (v :: SemValU) (a :: UForm) ->
    InSemU r rho gamma v a ->
    InSemU r rho (valEnvInsert d w gamma) v (shiftPrfUForm d a)
inSemUShiftPrf rho gamma d w SVUnit (UFEq t1 t2) eq =
    trans (evalShiftPrfUTerm rho gamma d w t1) (trans eq (sym (evalShiftPrfUTerm rho gamma d w t2)))
inSemUShiftPrf _ _ _ _ (SVPair _ _) (UFEq _ _) x = x
inSemUShiftPrf _ _ _ _ (SVPi _ _) (UFEq _ _) x = x
inSemUShiftPrf _ _ _ _ SVThunk (UFEq _ _) x = x
inSemUShiftPrf rho gamma d w (SVPair b0 v2) (UFSigma a) h =
    inSemUShiftPrf @r (EnvCons b0 rho) gamma d w v2 a h
inSemUShiftPrf _ _ _ _ SVUnit (UFSigma _) x = x
inSemUShiftPrf _ _ _ _ (SVPi _ _) (UFSigma _) x = x
inSemUShiftPrf _ _ _ _ SVThunk (UFSigma _) x = x
inSemUShiftPrf rho gamma d w (SVPi vF vT) (UFPi a) (hF, hT) =
    ( inSemUShiftPrf @r (EnvCons False rho) gamma d w vF a hF
    , inSemUShiftPrf @r (EnvCons True rho) gamma d w vT a hT
    )
inSemUShiftPrf _ _ _ _ SVUnit (UFPi _) x = x
inSemUShiftPrf _ _ _ _ (SVPair _ _) (UFPi _) x = x
inSemUShiftPrf _ _ _ _ SVThunk (UFPi _) x = x
inSemUShiftPrf _ _ _ _ SVUnit UFTop () = ()
inSemUShiftPrf _ _ _ _ (SVPair _ _) UFTop x = x
inSemUShiftPrf _ _ _ _ (SVPi _ _) UFTop x = x
inSemUShiftPrf _ _ _ _ SVThunk UFTop x = x
inSemUShiftPrf _ _ _ _ _ UFBot x = x
inSemUShiftPrf rho gamma d w SVThunk (UFG x) f = \kx -> f (kTypeUnshiftPrf @r rho gamma d w x kx)
inSemUShiftPrf _ _ _ _ SVUnit (UFG _) x = x
inSemUShiftPrf _ _ _ _ (SVPair _ _) (UFG _) x = x
inSemUShiftPrf _ _ _ _ (SVPi _ _) (UFG _) x = x

-- | Transport 'InSemU' backward across a proof-variable shift @shiftPrfUForm d a@.
inSemUUnshiftPrf ::
    forall (r :: Type).
    foreach (rho :: Env) (gamma :: ValEnv) (d :: Nat) (w :: SemValU) (v :: SemValU) (a :: UForm) ->
    InSemU r rho (valEnvInsert d w gamma) v (shiftPrfUForm d a) ->
    InSemU r rho gamma v a
inSemUUnshiftPrf rho gamma d w SVUnit (UFEq t1 t2) eq =
    trans (sym (evalShiftPrfUTerm rho gamma d w t1)) (trans eq (evalShiftPrfUTerm rho gamma d w t2))
inSemUUnshiftPrf _ _ _ _ (SVPair _ _) (UFEq _ _) x = x
inSemUUnshiftPrf _ _ _ _ (SVPi _ _) (UFEq _ _) x = x
inSemUUnshiftPrf _ _ _ _ SVThunk (UFEq _ _) x = x
inSemUUnshiftPrf rho gamma d w (SVPair b0 v2) (UFSigma a) h =
    inSemUUnshiftPrf @r (EnvCons b0 rho) gamma d w v2 a h
inSemUUnshiftPrf _ _ _ _ SVUnit (UFSigma _) x = x
inSemUUnshiftPrf _ _ _ _ (SVPi _ _) (UFSigma _) x = x
inSemUUnshiftPrf _ _ _ _ SVThunk (UFSigma _) x = x
inSemUUnshiftPrf rho gamma d w (SVPi vF vT) (UFPi a) (hF, hT) =
    ( inSemUUnshiftPrf @r (EnvCons False rho) gamma d w vF a hF
    , inSemUUnshiftPrf @r (EnvCons True rho) gamma d w vT a hT
    )
inSemUUnshiftPrf _ _ _ _ SVUnit (UFPi _) x = x
inSemUUnshiftPrf _ _ _ _ (SVPair _ _) (UFPi _) x = x
inSemUUnshiftPrf _ _ _ _ SVThunk (UFPi _) x = x
inSemUUnshiftPrf _ _ _ _ SVUnit UFTop () = ()
inSemUUnshiftPrf _ _ _ _ (SVPair _ _) UFTop x = x
inSemUUnshiftPrf _ _ _ _ (SVPi _ _) UFTop x = x
inSemUUnshiftPrf _ _ _ _ SVThunk UFTop x = x
inSemUUnshiftPrf _ _ _ _ _ UFBot x = x
inSemUUnshiftPrf rho gamma d w SVThunk (UFG x) f = \kx -> f (kTypeShiftPrf @r rho gamma d w x kx)
inSemUUnshiftPrf _ _ _ _ SVUnit (UFG _) x = x
inSemUUnshiftPrf _ _ _ _ (SVPair _ _) (UFG _) x = x
inSemUUnshiftPrf _ _ _ _ (SVPi _ _) (UFG _) x = x

-- | Transport 'KType' forward across a proof-variable shift @shiftPrfCForm d x@.
kTypeShiftPrf ::
    forall (r :: Type).
    foreach (rho :: Env) (gamma :: ValEnv) (d :: Nat) (w :: SemValU) (x :: CForm) ->
    KType r rho gamma x ->
    KType r rho (valEnvInsert d w gamma) (shiftPrfCForm d x)
kTypeShiftPrf rho gamma d w (CFF a) k =
    \pk ->
        case unpackSemPackU @r rho (valEnvInsert d w gamma) (shiftPrfUForm d a) pk of
            MkUnpackedU v hv -> k (packInSemU @r rho gamma v a (inSemUUnshiftPrf @r rho gamma d w v a hv))
kTypeShiftPrf _ _ _ _ CFDom k = k
kTypeShiftPrf rho gamma d w (CFPi x) k =
    \(fF, fT) ->
        k
            ( \kF -> fF (kTypeShiftPrf @r (EnvCons False rho) gamma d w x kF)
            , \kT -> fT (kTypeShiftPrf @r (EnvCons True rho) gamma d w x kT)
            )
kTypeShiftPrf rho gamma d w (CFArrow a x) k =
    \f ->
        k
            ( \pk kx ->
                case unpackSemPackU @r rho gamma a pk of
                    MkUnpackedU v hv ->
                        f
                            (packInSemU @r rho (valEnvInsert d w gamma) v (shiftPrfUForm d a) (inSemUShiftPrf @r rho gamma d w v a hv))
                            (kTypeShiftPrf @r rho gamma d w x kx)
            )
kTypeShiftPrf rho gamma d w (CFNeg x) k = \kx -> k (kTypeUnshiftPrf @r rho gamma d w x kx)
kTypeShiftPrf _ _ _ _ CFBot k = k

-- | Transport 'KType' backward across a proof-variable shift @shiftPrfCForm d x@.
kTypeUnshiftPrf ::
    forall (r :: Type).
    foreach (rho :: Env) (gamma :: ValEnv) (d :: Nat) (w :: SemValU) (x :: CForm) ->
    KType r rho (valEnvInsert d w gamma) (shiftPrfCForm d x) ->
    KType r rho gamma x
kTypeUnshiftPrf rho gamma d w (CFF a) k =
    \pk ->
        case unpackSemPackU @r rho gamma a pk of
            MkUnpackedU v hv ->
                k (packInSemU @r rho (valEnvInsert d w gamma) v (shiftPrfUForm d a) (inSemUShiftPrf @r rho gamma d w v a hv))
kTypeUnshiftPrf _ _ _ _ CFDom k = k
kTypeUnshiftPrf rho gamma d w (CFPi x) k =
    \(fF, fT) ->
        k
            ( \kF -> fF (kTypeUnshiftPrf @r (EnvCons False rho) gamma d w x kF)
            , \kT -> fT (kTypeUnshiftPrf @r (EnvCons True rho) gamma d w x kT)
            )
kTypeUnshiftPrf rho gamma d w (CFArrow a x) k =
    \f ->
        k
            ( \pk kx ->
                case unpackSemPackU @r rho (valEnvInsert d w gamma) (shiftPrfUForm d a) pk of
                    MkUnpackedU v hv ->
                        f
                            (packInSemU @r rho gamma v a (inSemUUnshiftPrf @r rho gamma d w v a hv))
                            (kTypeUnshiftPrf @r rho gamma d w x kx)
            )
kTypeUnshiftPrf rho gamma d w (CFNeg x) k = \kx -> k (kTypeShiftPrf @r rho gamma d w x kx)
kTypeUnshiftPrf _ _ _ _ CFBot k = k

-- | Transport 'InSemU' forward across one step of 'StepUForm'.
inSemUStepU ::
    forall (r :: Type) {a :: UForm} {b :: UForm}.
    foreach (rho :: Env) (gamma :: ValEnv) ->
    StepUForm a b ->
    foreach (v :: SemValU) ->
    InSemU r rho gamma v a ->
    InSemU r rho gamma v b
inSemUStepU rho gamma (SUFEqL st) SVUnit eq = trans (sym (evalStepUTerm rho gamma st)) eq
inSemUStepU _ _ (SUFEqL _) (SVPair _ _) x = x
inSemUStepU _ _ (SUFEqL _) (SVPi _ _) x = x
inSemUStepU _ _ (SUFEqL _) SVThunk x = x
inSemUStepU rho gamma (SUFEqR st) SVUnit eq = trans eq (evalStepUTerm rho gamma st)
inSemUStepU _ _ (SUFEqR _) (SVPair _ _) x = x
inSemUStepU _ _ (SUFEqR _) (SVPi _ _) x = x
inSemUStepU _ _ (SUFEqR _) SVThunk x = x
inSemUStepU rho gamma (SUFSigma sa) (SVPair b0 v2) h = inSemUStepU @r (EnvCons b0 rho) gamma sa v2 h
inSemUStepU _ _ (SUFSigma _) SVUnit x = x
inSemUStepU _ _ (SUFSigma _) (SVPi _ _) x = x
inSemUStepU _ _ (SUFSigma _) SVThunk x = x
inSemUStepU rho gamma (SUFPi sa) (SVPi vF vT) (hF, hT) =
    ( inSemUStepU @r (EnvCons False rho) gamma sa vF hF
    , inSemUStepU @r (EnvCons True rho) gamma sa vT hT
    )
inSemUStepU _ _ (SUFPi _) SVUnit x = x
inSemUStepU _ _ (SUFPi _) (SVPair _ _) x = x
inSemUStepU _ _ (SUFPi _) SVThunk x = x
inSemUStepU rho gamma (SUFG sx) SVThunk f = \kx -> f (kTypeUnstepC @r rho gamma sx kx)
inSemUStepU _ _ (SUFG _) SVUnit x = x
inSemUStepU _ _ (SUFG _) (SVPair _ _) x = x
inSemUStepU _ _ (SUFG _) (SVPi _ _) x = x

-- | Transport 'InSemU' backward across one step of 'StepUForm'.
inSemUUnstepU ::
    forall (r :: Type) {a :: UForm} {b :: UForm}.
    foreach (rho :: Env) (gamma :: ValEnv) ->
    StepUForm a b ->
    foreach (v :: SemValU) ->
    InSemU r rho gamma v b ->
    InSemU r rho gamma v a
inSemUUnstepU rho gamma (SUFEqL st) SVUnit eq = trans (evalStepUTerm rho gamma st) eq
inSemUUnstepU _ _ (SUFEqL _) (SVPair _ _) x = x
inSemUUnstepU _ _ (SUFEqL _) (SVPi _ _) x = x
inSemUUnstepU _ _ (SUFEqL _) SVThunk x = x
inSemUUnstepU rho gamma (SUFEqR st) SVUnit eq = trans eq (sym (evalStepUTerm rho gamma st))
inSemUUnstepU _ _ (SUFEqR _) (SVPair _ _) x = x
inSemUUnstepU _ _ (SUFEqR _) (SVPi _ _) x = x
inSemUUnstepU _ _ (SUFEqR _) SVThunk x = x
inSemUUnstepU rho gamma (SUFSigma sa) (SVPair b0 v2) h = inSemUUnstepU @r (EnvCons b0 rho) gamma sa v2 h
inSemUUnstepU _ _ (SUFSigma _) SVUnit x = x
inSemUUnstepU _ _ (SUFSigma _) (SVPi _ _) x = x
inSemUUnstepU _ _ (SUFSigma _) SVThunk x = x
inSemUUnstepU rho gamma (SUFPi sa) (SVPi vF vT) (hF, hT) =
    ( inSemUUnstepU @r (EnvCons False rho) gamma sa vF hF
    , inSemUUnstepU @r (EnvCons True rho) gamma sa vT hT
    )
inSemUUnstepU _ _ (SUFPi _) SVUnit x = x
inSemUUnstepU _ _ (SUFPi _) (SVPair _ _) x = x
inSemUUnstepU _ _ (SUFPi _) SVThunk x = x
inSemUUnstepU rho gamma (SUFG sx) SVThunk f = \kx -> f (kTypeStepC @r rho gamma sx kx)
inSemUUnstepU _ _ (SUFG _) SVUnit x = x
inSemUUnstepU _ _ (SUFG _) (SVPair _ _) x = x
inSemUUnstepU _ _ (SUFG _) (SVPi _ _) x = x

-- | Transport 'SemPackU' forward across one step of 'StepUForm'.
semPackStepU ::
    forall (r :: Type) {a :: UForm} {b :: UForm}.
    foreach (rho :: Env) (gamma :: ValEnv) ->
    StepUForm a b ->
    SemPackU r rho gamma a ->
    SemPackU r rho gamma b
semPackStepU rho gamma (SUFEqL st) eq = trans (sym (evalStepUTerm rho gamma st)) eq
semPackStepU rho gamma (SUFEqR st) eq = trans eq (evalStepUTerm rho gamma st)
semPackStepU rho gamma (SUFSigma sa) (Left x) = Left (semPackStepU @r (EnvCons False rho) gamma sa x)
semPackStepU rho gamma (SUFSigma sa) (Right x) = Right (semPackStepU @r (EnvCons True rho) gamma sa x)
semPackStepU rho gamma (SUFPi sa) (xF, xT) =
    ( semPackStepU @r (EnvCons False rho) gamma sa xF
    , semPackStepU @r (EnvCons True rho) gamma sa xT
    )
semPackStepU rho gamma (SUFG sx) f = \kx -> f (kTypeUnstepC @r rho gamma sx kx)

-- | Transport 'SemPackU' backward across one step of 'StepUForm'.
semPackUnstepU ::
    forall (r :: Type) {a :: UForm} {b :: UForm}.
    foreach (rho :: Env) (gamma :: ValEnv) ->
    StepUForm a b ->
    SemPackU r rho gamma b ->
    SemPackU r rho gamma a
semPackUnstepU rho gamma (SUFEqL st) eq = trans (evalStepUTerm rho gamma st) eq
semPackUnstepU rho gamma (SUFEqR st) eq = trans eq (sym (evalStepUTerm rho gamma st))
semPackUnstepU rho gamma (SUFSigma sa) (Left x) = Left (semPackUnstepU @r (EnvCons False rho) gamma sa x)
semPackUnstepU rho gamma (SUFSigma sa) (Right x) = Right (semPackUnstepU @r (EnvCons True rho) gamma sa x)
semPackUnstepU rho gamma (SUFPi sa) (xF, xT) =
    ( semPackUnstepU @r (EnvCons False rho) gamma sa xF
    , semPackUnstepU @r (EnvCons True rho) gamma sa xT
    )
semPackUnstepU rho gamma (SUFG sx) f = \kx -> f (kTypeStepC @r rho gamma sx kx)

-- | Transport 'KType' forward across one step of 'StepCForm'.
kTypeStepC ::
    forall (r :: Type) {x :: CForm} {y :: CForm}.
    foreach (rho :: Env) (gamma :: ValEnv) ->
    StepCForm x y ->
    KType r rho gamma x ->
    KType r rho gamma y
kTypeStepC rho gamma (SCFF sa) k = \pk -> k (semPackUnstepU @r rho gamma sa pk)
kTypeStepC rho gamma (SCFPi sx) k =
    \(fF, fT) ->
        k
            ( \kF -> fF (kTypeStepC @r (EnvCons False rho) gamma sx kF)
            , \kT -> fT (kTypeStepC @r (EnvCons True rho) gamma sx kT)
            )
kTypeStepC rho gamma (SCFArrowA sa) k =
    \f -> k (\pk kx -> f (semPackStepU @r rho gamma sa pk) kx)
kTypeStepC rho gamma (SCFArrowX sx) k =
    \f -> k (\pk kx -> f pk (kTypeStepC @r rho gamma sx kx))
kTypeStepC rho gamma (SCFNeg sx) k = \kx -> k (kTypeUnstepC @r rho gamma sx kx)

-- | Transport 'KType' backward across one step of 'StepCForm'.
kTypeUnstepC ::
    forall (r :: Type) {x :: CForm} {y :: CForm}.
    foreach (rho :: Env) (gamma :: ValEnv) ->
    StepCForm x y ->
    KType r rho gamma y ->
    KType r rho gamma x
kTypeUnstepC rho gamma (SCFF sa) k = \pk -> k (semPackStepU @r rho gamma sa pk)
kTypeUnstepC rho gamma (SCFPi sx) k =
    \(fF, fT) ->
        k
            ( \kF -> fF (kTypeUnstepC @r (EnvCons False rho) gamma sx kF)
            , \kT -> fT (kTypeUnstepC @r (EnvCons True rho) gamma sx kT)
            )
kTypeUnstepC rho gamma (SCFArrowA sa) k =
    \f -> k (\pk kx -> f (semPackUnstepU @r rho gamma sa pk) kx)
kTypeUnstepC rho gamma (SCFArrowX sx) k =
    \f -> k (\pk kx -> f pk (kTypeUnstepC @r rho gamma sx kx))
kTypeUnstepC rho gamma (SCFNeg sx) k = \kx -> k (kTypeStepC @r rho gamma sx kx)

-- | Transport 'InSemU' across symmetric-transitive 'ConvUForm'.
inSemUConv ::
    forall (r :: Type) {a :: UForm} {b :: UForm}.
    foreach (rho :: Env) (gamma :: ValEnv) ->
    ConvUForm a b ->
    foreach (v :: SemValU) ->
    InSemU r rho gamma v a ->
    InSemU r rho gamma v b
inSemUConv _ _ ConvURefl _ h = h
inSemUConv rho gamma (ConvUStep s) v h = inSemUStepU @r rho gamma s v h
inSemUConv rho gamma (ConvUSym cv) v h = inSemUUnconv @r rho gamma cv v h
inSemUConv rho gamma (ConvUTrans cv1 cv2) v h = inSemUConv @r rho gamma cv2 v (inSemUConv @r rho gamma cv1 v h)

-- | Backward companion to 'inSemUConv'.
inSemUUnconv ::
    forall (r :: Type) {a :: UForm} {b :: UForm}.
    foreach (rho :: Env) (gamma :: ValEnv) ->
    ConvUForm a b ->
    foreach (v :: SemValU) ->
    InSemU r rho gamma v b ->
    InSemU r rho gamma v a
inSemUUnconv _ _ ConvURefl _ h = h
inSemUUnconv rho gamma (ConvUStep s) v h = inSemUUnstepU @r rho gamma s v h
inSemUUnconv rho gamma (ConvUSym cv) v h = inSemUConv @r rho gamma cv v h
inSemUUnconv rho gamma (ConvUTrans cv1 cv2) v h = inSemUUnconv @r rho gamma cv1 v (inSemUUnconv @r rho gamma cv2 v h)

-- | Transport 'KType' across symmetric-transitive 'ConvCForm'.
kTypeConv ::
    forall (r :: Type) {x :: CForm} {y :: CForm}.
    foreach (rho :: Env) (gamma :: ValEnv) ->
    ConvCForm x y ->
    KType r rho gamma x ->
    KType r rho gamma y
kTypeConv _ _ ConvCRefl k = k
kTypeConv rho gamma (ConvCStep s) k = kTypeStepC @r rho gamma s k
kTypeConv rho gamma (ConvCSym cv) k = kTypeUnconv @r rho gamma cv k
kTypeConv rho gamma (ConvCTrans cv1 cv2) k = kTypeConv @r rho gamma cv2 (kTypeConv @r rho gamma cv1 k)

-- | Backward companion to 'kTypeConv'.
kTypeUnconv ::
    forall (r :: Type) {x :: CForm} {y :: CForm}.
    foreach (rho :: Env) (gamma :: ValEnv) ->
    ConvCForm x y ->
    KType r rho gamma y ->
    KType r rho gamma x
kTypeUnconv _ _ ConvCRefl k = k
kTypeUnconv rho gamma (ConvCStep s) k = kTypeUnstepC @r rho gamma s k
kTypeUnconv rho gamma (ConvCSym cv) k = kTypeConv @r rho gamma cv k
kTypeUnconv rho gamma (ConvCTrans cv1 cv2) k = kTypeUnconv @r rho gamma cv1 (kTypeUnconv @r rho gamma cv2 k)

-- | Right-identity arithmetic helper for 'lookupVEnvSat'.
plusZeroR :: foreach (n :: Nat) -> plus n Zero :~: n
plusZeroR Zero = Refl
plusZeroR (Succ k) = cong Succ (plusZeroR k)

-- | Successor shift arithmetic helper indexed by 'ULookup'.
plusSuccRLk ::
    forall {g :: [UForm]} {i :: Nat} {a :: UForm}.
    foreach (d :: Nat) ->
    ULookup g i a ->
    plus d (Succ i) :~: plus (Succ d) i
plusSuccRLk Zero _ = Refl
plusSuccRLk (Succ k) lk = cong Succ (plusSuccRLk k lk)

-- | Look up a satisfied hypothesis in 'VEnvSatAt'.
lookupVEnvSat ::
    forall (r :: Type) {rho :: Env} {gamma :: ValEnv} {g :: [UForm]} {i :: Nat} {a :: UForm}.
    foreach (d :: Nat) ->
    ULookup g i a ->
    VEnvSatAt r rho gamma d g ->
    InSemU r rho gamma (lookupValEnv gamma (plus d i)) a
lookupVEnvSat d ULZero (VESCons h _) =
    case plusZeroR d of
        Refl -> h
lookupVEnvSat d (ULSucc lk) (VESCons _ rest) =
    case plusSuccRLk d lk of
        Refl -> lookupVEnvSat @r (Succ d) lk rest

-- | Shift a satisfied mode-@U@ environment across a domain binder.
vEnvSatShiftDom ::
    forall (r :: Type).
    foreach (rho :: Env) (gamma :: ValEnv) (d :: Nat) (b :: Bool) (g :: [UForm]) ->
    VEnvSatAt r rho gamma d g ->
    VEnvSatAt r (EnvCons b rho) gamma d (shiftDomCtxU Zero g)
vEnvSatShiftDom _ _ _ _ [] VESNil = VESNil
vEnvSatShiftDom rho gamma d b (a : gs) (VESCons h rest) =
    VESCons
        (inSemUShiftDom @r rho gamma Zero b (lookupValEnv gamma d) a h)
        (vEnvSatShiftDom @r rho gamma (Succ d) b gs rest)

-- | Shift a satisfied mode-@U@ environment across a proof-variable binder.
vEnvSatShiftPrf ::
    forall (r :: Type).
    foreach (rho :: Env) (gamma :: ValEnv) (d :: Nat) (w :: SemValU) (g :: [UForm]) ->
    VEnvSatAt r rho gamma d g ->
    VEnvSatAt r rho (ValEnvCons w gamma) (Succ d) (shiftPrfCtxU Zero g)
vEnvSatShiftPrf _ _ _ _ [] VESNil = VESNil
vEnvSatShiftPrf rho gamma d w (a : gs) (VESCons h rest) =
    VESCons
        (inSemUShiftPrf @r rho gamma Zero w (lookupValEnv gamma d) a h)
        (vEnvSatShiftPrf @r rho gamma (Succ d) w gs rest)

-- | Push a new satisfied mode-@U@ hypothesis onto a 'VEnvSatAt'.
vEnvSatPush ::
    forall (r :: Type).
    foreach (rho :: Env) (gamma :: ValEnv) (a :: UForm) (g :: [UForm]) (w :: SemValU) ->
    InSemU r rho gamma w a ->
    VEnvSatAt r rho gamma Zero g ->
    VEnvSatAt r rho (ValEnvCons w gamma) Zero (shiftPrfUForm Zero a : shiftPrfCtxU Zero g)
vEnvSatPush rho gamma a g w hw gEnv =
    VESCons
        (inSemUShiftPrf @r rho gamma Zero w w a hw)
        (vEnvSatShiftPrf @r rho gamma Zero w g gEnv)

-- | Look up a continuation in 'KEnvSat'.
lookupKEnvSat ::
    forall (r :: Type) {rho :: Env} {gamma :: ValEnv} {d :: [CForm]} {i :: Nat} {x :: CForm}.
    KLookup d i x ->
    KEnvSat r rho gamma d ->
    KType r rho gamma x
lookupKEnvSat KLZero (KESCons k _) = k
lookupKEnvSat (KLSucc lk) (KESCons _ rest) = lookupKEnvSat @r lk rest

-- | Shift a satisfied continuation environment across a domain binder.
kEnvSatShiftDom ::
    forall (r :: Type).
    foreach (rho :: Env) (gamma :: ValEnv) (b :: Bool) (d :: [CForm]) ->
    KEnvSat r rho gamma d ->
    KEnvSat r (EnvCons b rho) gamma (shiftDomCtxC Zero d)
kEnvSatShiftDom _ _ _ [] KESNil = KESNil
kEnvSatShiftDom rho gamma b (x : xs) (KESCons k rest) =
    KESCons (kTypeShiftDom @r rho gamma Zero b x k) (kEnvSatShiftDom @r rho gamma b xs rest)

-- | Shift a satisfied continuation environment across a proof-variable binder.
kEnvSatShiftPrf ::
    forall (r :: Type).
    foreach (rho :: Env) (gamma :: ValEnv) (w :: SemValU) (d :: [CForm]) ->
    KEnvSat r rho gamma d ->
    KEnvSat r rho (ValEnvCons w gamma) (shiftPrfCtxC Zero d)
kEnvSatShiftPrf _ _ _ [] KESNil = KESNil
kEnvSatShiftPrf rho gamma w (x : xs) (KESCons k rest) =
    KESCons (kTypeShiftPrf @r rho gamma Zero w x k) (kEnvSatShiftPrf @r rho gamma w xs rest)

-- ---------------------------------------------------------------------------
-- 7. Soundness (soundU, soundC) and CPS soundness of mode C reductions
-- ---------------------------------------------------------------------------

{- | Semantic soundness of pure mode-@U@ derivations in the @D = Bool@ /
polymorphic CPS model.
-}
soundU ::
    forall (r :: Type) {p :: UPrf} {a :: UForm}.
    foreach (g :: [UForm]) ->
    HasTypeU g p a ->
    foreach (rho :: Env) (gamma :: ValEnv) ->
    VEnvSatAt r rho gamma Zero g ->
    InSemU r rho gamma (evalUPrf rho gamma p) a
soundU _ (HTUVar lk) _ _ gEnv = lookupVEnvSat @r Zero lk gEnv
soundU g (HTUPair a t p hp) rho gamma gEnv =
    inSemUUnsubstDom @r rho gamma Zero t (evalUPrf rho gamma p) a (soundU @r g hp rho gamma gEnv)
soundU g (HTUPrf a p hp) rho gamma gEnv =
    case soundU @r g hp rho gamma gEnv of
        hSig ->
            case revealSemValU (evalUPrf rho gamma p) of
                Reveal (SVPair _ v2) Refl -> inSemUSubstDom @r rho gamma Zero (UWit p) v2 a hSig
                Reveal SVUnit Refl -> absurd hSig
                Reveal (SVPi _ _) Refl -> absurd hSig
                Reveal SVThunk Refl -> absurd hSig
soundU _ HTURefl _ _ _ = Refl
soundU g (HTUSubst a t1 t2 p1 p2 hp1 hp2) rho gamma gEnv =
    case soundU @r g hp1 rho gamma gEnv of
        hEq ->
            case revealSemValU (evalUPrf rho gamma p1) of
                Reveal SVUnit Refl ->
                    case hEq of
                        Refl ->
                            inSemUSubstDom
                                @r
                                rho
                                gamma
                                Zero
                                t2
                                (evalUPrf rho gamma p2)
                                a
                                ( inSemUUnsubstDom
                                    @r
                                    rho
                                    gamma
                                    Zero
                                    t1
                                    (evalUPrf rho gamma p2)
                                    a
                                    (soundU @r g hp2 rho gamma gEnv)
                                )
                Reveal (SVPair _ _) Refl -> absurd hEq
                Reveal (SVPi _ _) Refl -> absurd hEq
                Reveal SVThunk Refl -> absurd hEq
soundU g (HTULamD hp) rho gamma gEnv =
    ( soundU @r (shiftDomCtxU Zero g) hp (EnvCons False rho) gamma (vEnvSatShiftDom @r rho gamma Zero False g gEnv)
    , soundU @r (shiftDomCtxU Zero g) hp (EnvCons True rho) gamma (vEnvSatShiftDom @r rho gamma Zero True g gEnv)
    )
soundU g (HTUAppD a t p hp) rho gamma gEnv =
    case soundU @r g hp rho gamma gEnv of
        hPi ->
            case revealSemValU (evalUPrf rho gamma p) of
                Reveal (SVPi vF vT) Refl ->
                    case hPi of
                        (hF, hT) ->
                            case revealBool (evalUTerm rho gamma t) of
                                Reveal False Refl -> inSemUSubstDom @r rho gamma Zero t vF a hF
                                Reveal True Refl -> inSemUSubstDom @r rho gamma Zero t vT a hT
                Reveal SVUnit Refl -> absurd hPi
                Reveal (SVPair _ _) Refl -> absurd hPi
                Reveal SVThunk Refl -> absurd hPi
soundU g (HTUBoolElim a t pF pT hpF hpT) rho gamma gEnv =
    case revealBool (evalUTerm rho gamma t) of
        Reveal False Refl ->
            inSemUSubstDom
                @r
                rho
                gamma
                Zero
                t
                (evalUPrf rho gamma pF)
                a
                ( inSemUUnsubstDom
                    @r
                    rho
                    gamma
                    Zero
                    (UBool False)
                    (evalUPrf rho gamma pF)
                    a
                    (soundU @r g hpF rho gamma gEnv)
                )
        Reveal True Refl ->
            inSemUSubstDom
                @r
                rho
                gamma
                Zero
                t
                (evalUPrf rho gamma pT)
                a
                ( inSemUUnsubstDom
                    @r
                    rho
                    gamma
                    Zero
                    (UBool True)
                    (evalUPrf rho gamma pT)
                    a
                    (soundU @r g hpT rho gamma gEnv)
                )
soundU _ HTUUnit _ _ _ = ()
soundU g (HTUAbort hp) rho gamma gEnv = absurd (soundU @r g hp rho gamma gEnv)
soundU g (HTUThunk hc) rho gamma gEnv = \kx -> soundC @r g [] hc rho gamma gEnv KESNil kx
soundU g (HTUConv p cv hp) rho gamma gEnv =
    inSemUConv @r rho gamma cv (evalUPrf rho gamma p) (soundU @r g hp rho gamma gEnv)

{- | Semantic soundness of effectful/classical mode-@C@ derivations in the
polymorphic CPS model.
-}
soundC ::
    forall (r :: Type) {c :: CComp} {x :: CForm}.
    foreach (g :: [UForm]) (d :: [CForm]) ->
    HasTypeC g d c x ->
    foreach (rho :: Env) (gamma :: ValEnv) ->
    VEnvSatAt r rho gamma Zero g ->
    KEnvSat r rho gamma d ->
    KType r rho gamma x ->
    r
soundC g _ (HTCReturn a p hp) rho gamma gEnv _ k =
    k (packInSemU @r rho gamma (evalUPrf rho gamma p) a (soundU @r g hp rho gamma gEnv))
soundC g d (HTCLet a y hc1 hc2) rho gamma gEnv kEnv k =
    soundC @r g d hc1 rho gamma gEnv kEnv (letContC @r g d a y hc2 rho gamma gEnv kEnv k)
soundC _ _ (HTCRetDom t) rho gamma _ _ k =
    k (evalUTerm rho gamma t)
soundC g d (HTCLetDom y hc1 hc2) rho gamma gEnv kEnv k =
    soundC
        @r
        g
        d
        hc1
        rho
        gamma
        gEnv
        kEnv
        ( \b ->
            soundC
                @r
                (shiftDomCtxU Zero g)
                (shiftDomCtxC Zero d)
                hc2
                (EnvCons b rho)
                gamma
                (vEnvSatShiftDom @r rho gamma Zero b g gEnv)
                (kEnvSatShiftDom @r rho gamma b d kEnv)
                (kTypeShiftDom @r rho gamma Zero b y k)
        )
soundC g _ (HTCForce v hv) rho gamma gEnv _ k =
    case soundU @r g hv rho gamma gEnv of
        hG ->
            case revealSemValU (evalUPrf rho gamma v) of
                Reveal SVThunk Refl -> hG k
                Reveal SVUnit Refl -> absurd hG
                Reveal (SVPair _ _) Refl -> absurd hG
                Reveal (SVPi _ _) Refl -> absurd hG
soundC g d (HTCLamD hc) rho gamma gEnv kEnv k =
    k
        ( \kF ->
            soundC
                @r
                (shiftDomCtxU Zero g)
                (shiftDomCtxC Zero d)
                hc
                (EnvCons False rho)
                gamma
                (vEnvSatShiftDom @r rho gamma Zero False g gEnv)
                (kEnvSatShiftDom @r rho gamma False d kEnv)
                kF
        , \kT ->
            soundC
                @r
                (shiftDomCtxU Zero g)
                (shiftDomCtxC Zero d)
                hc
                (EnvCons True rho)
                gamma
                (vEnvSatShiftDom @r rho gamma Zero True g gEnv)
                (kEnvSatShiftDom @r rho gamma True d kEnv)
                kT
        )
soundC g d (HTCAppD x t hc) rho gamma gEnv kEnv k =
    soundC
        @r
        g
        d
        hc
        rho
        gamma
        gEnv
        kEnv
        ( \(fF, fT) ->
            case revealBool (evalUTerm rho gamma t) of
                Reveal False Refl -> fF (kTypeUnsubstDom @r rho gamma Zero t x k)
                Reveal True Refl -> fT (kTypeUnsubstDom @r rho gamma Zero t x k)
        )
soundC g d (HTCLam a x hc) rho gamma gEnv kEnv k =
    k
        ( \pk kx ->
            case unpackSemPackU @r rho gamma a pk of
                MkUnpackedU v hv ->
                    soundC
                        @r
                        (shiftPrfUForm Zero a : shiftPrfCtxU Zero g)
                        (shiftPrfCtxC Zero d)
                        hc
                        rho
                        (ValEnvCons v gamma)
                        (vEnvSatPush @r rho gamma a g v hv gEnv)
                        (kEnvSatShiftPrf @r rho gamma v d kEnv)
                        (kTypeShiftPrf @r rho gamma Zero v x kx)
        )
soundC g d (HTCApp a p hc hp) rho gamma gEnv kEnv k =
    soundC
        @r
        g
        d
        hc
        rho
        gamma
        gEnv
        kEnv
        (\f -> f (packInSemU @r rho gamma (evalUPrf rho gamma p) a (soundU @r g hp rho gamma gEnv)) k)
soundC g d (HTCCallCC x hc) rho gamma gEnv kEnv k =
    soundC @r g (x : d) hc rho gamma gEnv (KESCons k kEnv) k
soundC g d (HTCThrow lk hc) rho gamma gEnv kEnv _ =
    soundC @r g d hc rho gamma gEnv kEnv (lookupKEnvSat @r lk kEnv)
soundC _ _ (HTCRefute lk) _ _ _ kEnv k =
    k (lookupKEnvSat @r lk kEnv)
soundC g d (HTCApplyNeg hNeg hVal) rho gamma gEnv kEnv _ =
    soundC @r g d hNeg rho gamma gEnv kEnv (\kx -> soundC @r g d hVal rho gamma gEnv kEnv kx)
soundC g d (HTCDNI hc) rho gamma gEnv kEnv k =
    k (\kx -> soundC @r g d hc rho gamma gEnv kEnv kx)
soundC g d (HTCConv cv hc) rho gamma gEnv kEnv k =
    soundC @r g d hc rho gamma gEnv kEnv (kTypeUnconv @r rho gamma cv k)

-- | Evaluation continuation of @CLet@ used by 'soundC' and 'cpsSoundZetaLet'.
letContC ::
    forall (r :: Type) {c2 :: CComp}.
    foreach (g :: [UForm]) (d :: [CForm]) (a :: UForm) (y :: CForm) ->
    HasTypeC (shiftPrfUForm Zero a : shiftPrfCtxU Zero g) (shiftPrfCtxC Zero d) c2 (shiftPrfCForm Zero y) ->
    foreach (rho :: Env) (gamma :: ValEnv) ->
    VEnvSatAt r rho gamma Zero g ->
    KEnvSat r rho gamma d ->
    KType r rho gamma y ->
    SemPackU r rho gamma a ->
    r
letContC g d a y hc2 rho gamma gEnv kEnv k pk =
    case unpackSemPackU @r rho gamma a pk of
        MkUnpackedU v hv ->
            soundC
                @r
                (shiftPrfUForm Zero a : shiftPrfCtxU Zero g)
                (shiftPrfCtxC Zero d)
                hc2
                rho
                (ValEnvCons v gamma)
                (vEnvSatPush @r rho gamma a g v hv gEnv)
                (kEnvSatShiftPrf @r rho gamma v d kEnv)
                (kTypeShiftPrf @r rho gamma Zero v y k)

-- | Any mode-@C@ reduction (including @beta_G@, @beta_F@, @zeta_throw@, @zeta_let@, and @eta_cc@) preserves mode-@U@ thunk denotation.
stepCConversionSound ::
    forall {c1 :: CComp} {c2 :: CComp}.
    foreach (rho :: Env) (gamma :: ValEnv) ->
    StepC c1 c2 ->
    evalUPrf rho gamma (UPThunk c1) :~: evalUPrf rho gamma (UPThunk c2)
stepCConversionSound rho gamma sc = evalStepUPrf rho gamma (SUPCongThunk sc)

-- ---------------------------------------------------------------------------
-- 8. Non-degeneracy, consistency, and direct contrast with Herbelin (2005)
-- ---------------------------------------------------------------------------

{- | Core Theorem — Mode Separation Blocks Herbelin's Collapse:
even with full strong @Sigma@-types, dependent @Pi@-types, dependent @Bool@
elimination, and equality in mode @U@, and full classical control @cc_k@ /
@th k@ with @zeta_let@ and @eta_cc@ active in mode @C@ and in conversion,
the combined two-mode calculus CANNOT derive @x = y@ for distinct variables
@x /= y@.
-}
modeSeparatedNonDegenerate ::
    foreach (x :: Nat) (y :: Nat) ->
    eqNat x y :~: False ->
    DerivableU '[] (UFEq (UVar x) (UVar y)) ->
    Void
modeSeparatedNonDegenerate x _ neq (MkDerivableU p hp) =
    case soundU @() [] hp (EnvInit x) ValEnvNil VESNil of
        hEq ->
            case revealSemValU (evalUPrf (EnvInit x) ValEnvNil p) of
                Reveal SVUnit Refl ->
                    case trans (sym (eqNatRefl x)) (trans hEq neq) of {}
                Reveal (SVPair _ _) Refl -> absurd hEq
                Reveal (SVPi _ _) Refl -> absurd hEq
                Reveal SVThunk Refl -> absurd hEq

-- | Mode @U@ distinguishes the Boolean constants @True@ and @False@.
modeSeparatedBoolDistinct :: DerivableU '[] (UFEq (UBool True) (UBool False)) -> Void
modeSeparatedBoolDistinct (MkDerivableU p hp) =
    case soundU @() [] hp (EnvInit Zero) ValEnvNil VESNil of
        hEq ->
            case revealSemValU (evalUPrf (EnvInit Zero) ValEnvNil p) of
                Reveal SVUnit Refl -> case hEq of {}
                Reveal (SVPair _ _) Refl -> absurd hEq
                Reveal (SVPi _ _) Refl -> absurd hEq
                Reveal SVThunk Refl -> absurd hEq

-- | Logical consistency of pure mode @U@: @UFBot@ is uninhabited in the empty context.
modeSeparatedConsistent :: DerivableU '[] UFBot -> Void
modeSeparatedConsistent (MkDerivableU _ hp) =
    soundU @() [] hp (EnvInit Zero) ValEnvNil VESNil

{- | Direct side-by-side witness contrasting single-mode collapse (Herbelin
2005, Propositions 2 and 6) against two-mode non-degeneracy for any distinct
variables @x /= y@.
-}
type CollapseContrast :: Nat -> Nat -> Type
data CollapseContrast x y where
    MkCollapseContrast ::
        { ccUntypedSingleModeCollapse :: DerivableCC '[] (FCEq (TCVar x) (TCVar y))
        , ccTypedEtaSingleModeCollapse :: DerivableT WithEta '[] (TFEq (TTVar x) (TTVar y))
        , ccTwoModeBlocksCollapse :: DerivableU '[] (UFEq (UVar x) (UVar y)) -> Void
        } ->
        CollapseContrast x y

{- | Constructive proof contrasting Herbelin's single-mode collapse against
two-mode non-degeneracy for any distinct @x /= y@.
-}
herbelinCollapseVsModeSeparation ::
    foreach (x :: Nat) (y :: Nat) ->
    eqNat x y :~: False ->
    CollapseContrast x y
herbelinCollapseVsModeSeparation x y neq =
    MkCollapseContrast
        { ccUntypedSingleModeCollapse = herbelinCollapse x y
        , ccTypedEtaSingleModeCollapse = herbelinTypedEtaCollapse x y
        , ccTwoModeBlocksCollapse = modeSeparatedNonDegenerate x y neq
        }

-- ---------------------------------------------------------------------------
-- 9. Concrete derivations exercising mode U dependency, F -| G, and mode C control
-- ---------------------------------------------------------------------------

-- | Double negation elimination type in mode @C@: @G (not_C (not_C X)) ->_C X@.
dneTypeC :: CForm -> CForm
dneTypeC x = CFArrow (UFG (CFNeg (CFNeg x))) x

-- | Double negation introduction in mode @C@: @c : X@ yields @CDNI c : not_C (not_C X)@.
dniC ::
    forall {g :: [UForm]} {d :: [CForm]} {c :: CComp} {x :: CForm}.
    HasTypeC g d c x ->
    HasTypeC g d (CDNI c) (CFNeg (CFNeg x))
dniC = HTCDNI

-- | Contextual double negation elimination in mode @C@ via @cc_k@, @CApplyNeg@, and @CRefute@.
dneElimC ::
    forall {g :: [UForm]} {d :: [CForm]} {c :: CComp}.
    foreach (x :: CForm) ->
    HasTypeC g d c (CFNeg (CFNeg x)) ->
    HasTypeC g d (CCallCC (CApplyNeg (shiftKCComp Zero c) (CRefute Zero))) x
dneElimC x hDN =
    HTCCallCC x (HTCApplyNeg (shiftKHasTypeC KIHere hDN) (HTCRefute KLZero))

-- | Closed derivation of classical double negation elimination @G (not_C (not_C X)) ->_C X@ in mode @C@.
dneC ::
    foreach (x :: CForm) ->
    HasTypeC
        '[]
        '[]
        (CLam (CCallCC (CApplyNeg (CForce (UPVar Zero)) (CRefute Zero))))
        (dneTypeC x)
dneC x =
    HTCLam
        (UFG (CFNeg (CFNeg x)))
        x
        ( HTCCallCC
            (shiftPrfCForm Zero x)
            (HTCApplyNeg (HTCForce (UPVar Zero) (HTUVar ULZero)) (HTCRefute KLZero))
        )

-- | Boxed classical double negation elimination living inside mode @U@ via @G@.
thunkedDNE ::
    foreach (x :: CForm) ->
    HasTypeU
        '[]
        (UPThunk (CLam (CCallCC (CApplyNeg (CForce (UPVar Zero)) (CRefute Zero)))))
        (UFG (dneTypeC x))
thunkedDNE x = HTUThunk (dneC x)

-- | Boxed @eta_cc@-reducible classical computation living inside mode @U@ via @G@.
thunkedEtaCC ::
    HasTypeU
        '[]
        (UPThunk (CCallCC (shiftKCComp Zero (CRetDom (UBool False)))))
        (UFG CFDom)
thunkedEtaCC =
    HTUThunk (HTCCallCC CFDom (shiftKHasTypeC KIHere (HTCRetDom (UBool False))))

-- | Adjoint unit @A |-_U G (F A)@ witnessing @F -| G@.
adjointUnitU ::
    foreach (a :: UForm) ->
    HasTypeU '[a] (UPThunk (CReturn (UPVar Zero))) (UFG (CFF a))
adjointUnitU a = HTUThunk (HTCReturn a (UPVar Zero) (HTUVar ULZero))

-- | Adjoint counit @|-_C G X ->_C X@ witnessing @F -| G@.
adjointCounitC ::
    foreach (x :: CForm) ->
    HasTypeC '[] '[] (CLam (CForce (UPVar Zero))) (CFArrow (UFG x) x)
adjointCounitC x =
    HTCLam (UFG x) x (HTCForce (UPVar Zero) (HTUVar ULZero))

-- | Mode-@U@ dependent elimination on @Bool@: @|-_U Pi x:D. (case x of False -> False; True -> True) = x@.
depBoolIdU ::
    HasTypeU
        '[]
        (UPLamD (UPBoolElim (UVar Zero) (UPRefl (UBool False)) (UPRefl (UBool True))))
        (UFPi (UFEq (UIf (UVar Zero) (UBool False) (UBool True)) (UVar Zero)))
depBoolIdU =
    HTULamD
        ( HTUBoolElim
            (UFEq (UIf (UVar Zero) (UBool False) (UBool True)) (UVar Zero))
            (UVar Zero)
            (UPRefl (UBool False))
            (UPRefl (UBool True))
            (HTUConv (UPRefl (UBool False)) (ConvUSym (ConvUStep (SUFEqL SUTIfFalse))) HTURefl)
            (HTUConv (UPRefl (UBool True)) (ConvUSym (ConvUStep (SUFEqL SUTIfTrue))) HTURefl)
        )

-- | Strong @Sigma@-type example in mode @U@: @|-_U (True, refl True) : Sigma x:D. x = True@, with @wit -> True@.
sigmaWitExampleU ::
    HasTypeU
        '[]
        (UPPair (UBool True) (UPRefl (UBool True)))
        (UFSigma (UFEq (UVar Zero) (UBool True)))
sigmaWitExampleU =
    HTUPair (UFEq (UVar Zero) (UBool True)) (UBool True) (UPRefl (UBool True)) HTURefl

-- | Explicit mode-@U@ reduction witness lifting @eta_cc@ ('SCEtaCC') into 'StepUPrf' via 'SUPCongThunk'.
etaCCReductionWitness ::
    StepUPrf
        (UPThunk (CCallCC (shiftKCComp Zero (CRetDom (UBool False)))))
        (UPThunk (CRetDom (UBool False)))
etaCCReductionWitness = SUPCongThunk SCEtaCC

{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Wall -Werror -Werror=incomplete-patterns #-}

{- | Instantiations of intuitionistic adjoint mode theories
("Data.Logic.Adjoint.Mode.Dependent") for Dependent Core's modal and
substructural axes:

  * Termination / purity ('TermMode': @ModeL >= ModeP@), isomorphic to
    'LaxMode'.
  * Polymorphic and concrete linearity ('Mult': @p >= q@ reverses 'SubMult',
    and concrete 'SemMult' is isomorphic to 'LNLMode').
  * Relevance / erasure ('EvalMode': @Runtime >= Irrel@, aligned with
    "DHCore.Dep.Typing.ModeLe").
  * Substructural binder tiers ('Tier', isomorphic to 'StructPerm').
  * Product core mode ('CoreMode' = @ProdMode TermMode Mult@) via
    'prodModeTheory'.
  * Read-only correspondence with "DHCore.Dep.SystemDE.Syntax.Delta".

See Note [Core adjoint mode theories].
-}
module DHCore.Dep.Adjoint.Mode (
    -- * Termination / purity mode theory (TermMode)
    TermModeGe (..),
    termModeGeRefl,
    termModeGeTrans,
    termModeGeProg,
    decTermModeGe,
    notProgGeLogical,
    TermModeHasRule (..),
    termModePerm (..),
    termModeTheory,
    termModeToLax (..),
    laxToTermMode (..),
    termModeLaxRoundTrip,
    laxTermModeRoundTrip,
    termModeGeToLax,
    laxGeToTermMode,
    declTermMode (..),

    -- * Polymorphic and concrete linearity mode theory (Mult / SemMult)
    MultGe (..),
    MultHasRule (..),
    multGePreservesMany,
    multHasRuleIsMany,
    multModeTheory,
    multNotOneGeMany,
    multOneNoRule,
    semMultToLNL (..),
    lnlToSemMult (..),
    semMultLNLRoundTrip,
    lnlSemMultRoundTrip,
    semSubMultToLNLGe,
    lnlGeToSemSubMult,

    -- * Relevance / erasure mode theory (EvalMode)
    EvalModeGe (..),
    EvalModeHasRule (..),
    evalModeTheory,
    evalNotIrrelGeRuntime,

    -- * Four-tier substructural mode theory (Tier <-> StructPerm)
    tierToPerm (..),
    permToTier (..),
    tierPermRoundTrip,
    permTierRoundTrip,
    TierGe (..),
    TierHasRule (..),
    tierModeTheory,

    -- * Product core mode theory (TermMode x Mult)
    CoreMode,
    CoreModeGe,
    CoreModeHasRule,
    coreModeTheory,
    coreModeNotProgGeLogical,
    coreModeNotOneGeMany,
    coreModeOneNoRule,

    -- * Read-only correspondence with System DE (Delta)
    relToEvalMode (..),
    evalModeToRel (..),
    sysModeToTermMode (..),
    termModeToSysMode (..),
    deltaToCoreRelTerm (..),
    coreRelTermToDelta (..),
    deltaRoundTrip,
    coreRelTermRoundTrip,
    deltaLeToProdGe,
    prodGeToDeltaLe,
) where

import DHCore.Dep.Hilbert.Substructural (TierLe (..), tierLeTrans)
import DHCore.Dep.Linear.Mult (
    Mult (..),
    SemMult (..),
    SemSubMult (..),
    SubMult (..),
    Val (..),
    evalMult (..),
    subMultSound,
 )
import DHCore.Dep.Sig (Decl (..))
import DHCore.Dep.Syntax (TermMode (..))
import qualified DHCore.Dep.SystemDE.Syntax as SDE
import DHCore.Dep.Typing (EvalMode (..))
import qualified DHCore.Dep.Typing as CoreTyping
import Data.Kind (Type)
import Data.Logic.Adjoint.Mode.Dependent (
    InPerm (..),
    LNLGe (..),
    LNLMode (ModeU),
    LaxGe (..),
    LaxMode (..),
    ModeTheory (..),
    ProdGe (..),
    ProdHasRule (..),
    ProdMode (..),
    StructPerm (..),
    StructRule (..),
    prodModeTheory,
 )
import qualified Data.Logic.Adjoint.Mode.Dependent as Adj
import Data.Logic.Hilbert.Dependent (Tier (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void)

{- Note [Core adjoint mode theories]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Dependent Core tracks three modal axes using published adjoint-logic mode
theories @(M, >=, sigma)@ from "Data.Logic.Adjoint.Mode.Dependent":

  * Jason Reed (2009), "A Judgmental Deconstruction of Modal Logic",
    Section 4.4; Klaas Pruiksma, William Chargin, Frank Pfenning, and
    Jason Reed (2018), "Adjoint Logic", Section 2; Frank Pfenning (2023),
    CMU 15-836 Lecture 11; Junyoung Jang, Sophia Roshal, Frank Pfenning,
    and Brigitte Pientka (2024), "Adjoint Natural Deduction", FSCD 2024
    (arXiv:2402.01428), Section 2.
  * Neelakantan R. Krishnaswami, Cecilia Pradic, and Nick Benton (2015),
    "Integrating Dependent and Linear Types", POPL 2015, Section 2;
    Pierre-Marie Pedrot and Nicolas Tabareau (2020), "The Fire Triangle",
    POPL 2020 (hal-02383109), Section 3; Pritam Choudhury, Harley Eades III,
    Richard A. Eisenberg, and Stephanie Weirich (2021), "A Graded Dependent
    Type System with a Usage-Aware Semantics" (GraD), POPL 2021; Yiyun Liu
    and Stephanie Weirich (2023), "Dependently-Typed Programming with
    Logical Equality Reflection" (System DE), ICFP 2023.

Design invariants:

  1. Termination ('TermMode'): @ModeL >= ModeP@ with @sigma = {W, C}@ on both
     modes ('termModeTheory', isomorphic to 'laxModeTheory'). Pure terminating
     assumptions embed into programmatic positions, never the reverse.
  2. Linearity ('Mult'): 'MultGe' reverses 'SubMult' (@q <= p@ gives @p >= q@),
     so @MMany >= m >= MOne@, with structural rules available iff @MMany <= p@.
     Soundness ('multGePreservesMany', 'multHasRuleIsMany') proves that linear
     @MOne@ admits neither weakening nor contraction and cannot satisfy
     @MOne >= MMany@.
  3. Relevance ('EvalMode'): @EvalModeGe m k@ aligns with
     "DHCore.Dep.Typing.ModeLe" (@Runtime >= Irrel@), with @sigma = {W, C}@.
  4. Why erased grade @0@ ('UZero') stays in 'UsageCtx' rather than inside a
     flat @{0, 1, omega}@ 'ModeTheory': in types and coercions (@0@ / 'Irrel'),
     erased binders admit weakening and contraction (@sigma(0) = {W, C}@),
     whereas linear runtime binders have @sigma(1) = {}@. Putting @1 >= 0@ into
     a single flat 'ModeTheory' would violate monotonicity @sigma(0) <= sigma(1)@.
     Keeping quantitative @{bot, 0, 1, m, omega}@ usage arithmetic in 'UsageCtx'
     alongside 'coreModeTheory' preserves 'mtMono' and polymorphic multiplicity
     checking.
  5. 'Sized' ordinal subtyping and 'FunExt' observational equality remain
     orthogonal; 'ModeCheck' gates sized/coinductive forms via @TermModeGe ModeP m@.
-}

-- ---------------------------------------------------------------------------
-- 1. Termination / purity mode theory (TermMode)
-- ---------------------------------------------------------------------------

-- | Adjoint preorder on 'TermMode': terminating 'ModeL' >= programmatic 'ModeP'.
type TermModeGe :: TermMode -> TermMode -> Type
data TermModeGe m k where
    TMGeRefl :: TermModeGe m m
    TMGeLP :: TermModeGe ModeL ModeP

-- | Reflexivity of 'TermModeGe'.
termModeGeRefl :: foreach (m :: TermMode) -> TermModeGe m m
termModeGeRefl _ = TMGeRefl

-- | Transitivity of 'TermModeGe'.
termModeGeTrans :: TermModeGe m k -> TermModeGe k r -> TermModeGe m r
termModeGeTrans TMGeRefl g = g
termModeGeTrans g TMGeRefl = g

-- | Every termination mode embeds into 'ModeP'.
termModeGeProg :: foreach (m :: TermMode) -> TermModeGe m ModeP
termModeGeProg ModeP = TMGeRefl
termModeGeProg ModeL = TMGeLP

-- | Decide whether @m >= k@ in 'TermModeGe'.
decTermModeGe :: foreach (m :: TermMode) (k :: TermMode) -> Maybe (TermModeGe m k)
decTermModeGe ModeL ModeL = Just TMGeRefl
decTermModeGe ModeL ModeP = Just TMGeLP
decTermModeGe ModeP ModeP = Just TMGeRefl
decTermModeGe ModeP ModeL = Nothing

-- | Programmatic mode does not satisfy @ModeP >= ModeL@.
notProgGeLogical :: TermModeGe ModeP ModeL -> Void
notProgGeLogical g = case g of {}

-- | Structural permissions of 'TermMode': both modes admit weakening and contraction.
type TermModeHasRule :: StructRule -> TermMode -> Type
data TermModeHasRule r m where
    TMHasRuleAll :: TermModeHasRule r m

-- | Concrete permission set for each 'TermMode'.
termModePerm :: TermMode -> StructPerm
termModePerm ModeL = MkStructPerm True True
termModePerm ModeP = MkStructPerm True True

-- | Verified intuitionistic adjoint mode theory for 'TermMode'.
termModeTheory :: ModeTheory TermMode TermModeGe TermModeHasRule
termModeTheory =
    MkModeTheory
        { mtRefl = TMGeRefl
        , mtTrans = termModeGeTrans
        , mtMono = \_ _ -> TMHasRuleAll
        }

-- | Map 'TermMode' to 'LaxMode' (@ModeL -> LaxT@, @ModeP -> LaxX@).
termModeToLax :: TermMode -> LaxMode
termModeToLax ModeL = LaxT
termModeToLax ModeP = LaxX

-- | Map 'LaxMode' back to 'TermMode'.
laxToTermMode :: LaxMode -> TermMode
laxToTermMode LaxT = ModeL
laxToTermMode LaxX = ModeP

-- | Round-trip law for 'termModeToLax' / 'laxToTermMode'.
termModeLaxRoundTrip :: foreach (m :: TermMode) -> laxToTermMode (termModeToLax m) :~: m
termModeLaxRoundTrip ModeL = Refl
termModeLaxRoundTrip ModeP = Refl

-- | Round-trip law for 'laxToTermMode' / 'termModeToLax'.
laxTermModeRoundTrip :: foreach (m :: LaxMode) -> termModeToLax (laxToTermMode m) :~: m
laxTermModeRoundTrip LaxT = Refl
laxTermModeRoundTrip LaxX = Refl

-- | Transport 'TermModeGe' into 'LaxGe'.
termModeGeToLax :: TermModeGe m k -> LaxGe (termModeToLax m) (termModeToLax k)
termModeGeToLax TMGeRefl = LaxGeRefl
termModeGeToLax TMGeLP = LaxGeTX

-- | Transport 'LaxGe' back into 'TermModeGe'.
laxGeToTermMode :: LaxGe m k -> TermModeGe (laxToTermMode m) (laxToTermMode k)
laxGeToTermMode LaxGeRefl = TMGeRefl
laxGeToTermMode LaxGeTX = TMGeLP

-- | Termination mode required to construct a declaration: inductive in 'ModeL', coinductive and other declarations in 'ModeP'.
declTermMode :: Decl -> TermMode
declTermMode (MkDecl _ _) = ModeL
declTermMode (MkCoDecl _ _) = ModeP
declTermMode (MkNewDecl _ _) = ModeP
declTermMode (MkFamilyDecl _ _ _) = ModeP
declTermMode (MkIdxFamilyDecl _ _ _ _) = ModeP

-- ---------------------------------------------------------------------------
-- 2. Polymorphic and concrete linearity mode theory (Mult / SemMult)
-- ---------------------------------------------------------------------------

-- | Adjoint preorder on polymorphic 'Mult': generated by reversing 'SubMult' (@q <= p@ gives @p >= q@).
type MultGe :: Mult -> Mult -> Type
data MultGe p q where
    MGRefl :: MultGe p p
    MGSub :: foreach (q :: Mult) (p :: Mult) -> SubMult q p -> MultGe p q
    MGTrans :: MultGe p q -> MultGe q r -> MultGe p r

-- | Structural permissions on polymorphic 'Mult': @W@ and @C@ hold iff @MMany <= p@.
type MultHasRule :: StructRule -> Mult -> Type
data MultHasRule r p where
    MHRMany :: foreach (p :: Mult) -> SubMult MMany p -> MultHasRule r p
    MHRStep :: MultGe p q -> MultHasRule r q -> MultHasRule r p

-- | Soundness of 'MultGe': if @p >= q@ and @q@ evaluates to @SMany@, then @p@ evaluates to @SMany@.
multGePreservesMany ::
    foreach (rho :: Val) ->
    MultGe p q ->
    evalMult rho q :~: SMany ->
    evalMult rho p :~: SMany
multGePreservesMany _ MGRefl eq = eq
multGePreservesMany rho (MGSub q p d) eq = case eq of
    Refl -> case subMultSound rho q p d of
        SSMMany -> Refl
multGePreservesMany rho (MGTrans g1 g2) eq =
    multGePreservesMany rho g1 (multGePreservesMany rho g2 eq)

-- | Soundness of 'MultHasRule': any multiplicity admitting @W@ or @C@ evaluates to @SMany@.
multHasRuleIsMany ::
    foreach (rho :: Val) ->
    MultHasRule r p ->
    evalMult rho p :~: SMany
multHasRuleIsMany rho (MHRMany p d) = case subMultSound rho MMany p d of
    SSMMany -> Refl
multHasRuleIsMany rho (MHRStep g h) =
    multGePreservesMany rho g (multHasRuleIsMany rho h)

-- | Verified intuitionistic adjoint mode theory over polymorphic 'Mult'.
multModeTheory :: ModeTheory Mult MultGe MultHasRule
multModeTheory =
    MkModeTheory
        { mtRefl = MGRefl
        , mtTrans = MGTrans
        , mtMono = MHRStep
        }

-- | Linear multiplicity @MOne@ does not satisfy @MOne >= MMany@.
multNotOneGeMany :: MultGe MOne MMany -> Void
multNotOneGeMany g = case multGePreservesMany (VConst SOne) g Refl of {}

-- | Linear multiplicity @MOne@ admits neither weakening nor contraction.
multOneNoRule :: MultHasRule r MOne -> Void
multOneNoRule h = case multHasRuleIsMany (VConst SOne) h of {}

-- | Map concrete semantic multiplicity 'SemMult' to 'LNLMode'.
semMultToLNL :: SemMult -> LNLMode
semMultToLNL SOne = Adj.ModeL
semMultToLNL SMany = ModeU

-- | Map 'LNLMode' back to concrete semantic multiplicity 'SemMult'.
lnlToSemMult :: LNLMode -> SemMult
lnlToSemMult Adj.ModeL = SOne
lnlToSemMult ModeU = SMany

-- | Round-trip law for 'semMultToLNL' / 'lnlToSemMult'.
semMultLNLRoundTrip :: foreach (s :: SemMult) -> lnlToSemMult (semMultToLNL s) :~: s
semMultLNLRoundTrip SOne = Refl
semMultLNLRoundTrip SMany = Refl

-- | Round-trip law for 'lnlToSemMult' / 'semMultToLNL'.
lnlSemMultRoundTrip :: foreach (m :: LNLMode) -> semMultToLNL (lnlToSemMult m) :~: m
lnlSemMultRoundTrip ModeU = Refl
lnlSemMultRoundTrip Adj.ModeL = Refl

-- | Dualize 'SemSubMult' into 'LNLGe'.
semSubMultToLNLGe :: foreach (p :: SemMult) (q :: SemMult) -> SemSubMult q p -> LNLGe (semMultToLNL p) (semMultToLNL q)
semSubMultToLNLGe SOne SOne SSMOne = LNLGeRefl
semSubMultToLNLGe SMany SOne SSMOne = LNLGeUL
semSubMultToLNLGe SMany SMany SSMMany = LNLGeRefl

-- | Dualize 'LNLGe' back into 'SemSubMult'.
lnlGeToSemSubMult :: foreach (m :: LNLMode) (k :: LNLMode) -> LNLGe m k -> SemSubMult (lnlToSemMult k) (lnlToSemMult m)
lnlGeToSemSubMult ModeU ModeU LNLGeRefl = SSMMany
lnlGeToSemSubMult Adj.ModeL Adj.ModeL LNLGeRefl = SSMOne
lnlGeToSemSubMult ModeU Adj.ModeL LNLGeUL = SSMOne

-- ---------------------------------------------------------------------------
-- 3. Relevance / erasure mode theory (EvalMode)
-- ---------------------------------------------------------------------------

-- | Adjoint preorder on 'EvalMode': @Runtime >= Irrel@ (aligned with 'CoreTyping.ModeLe').
type EvalModeGe :: EvalMode -> EvalMode -> Type
data EvalModeGe m k where
    MkEvalModeGe :: CoreTyping.ModeLe m k -> EvalModeGe m k

-- | Transitivity of 'EvalModeGe'.
evalModeGeTrans :: EvalModeGe m k -> EvalModeGe k r -> EvalModeGe m r
evalModeGeTrans (MkEvalModeGe CoreTyping.MRefl) (MkEvalModeGe kr) = MkEvalModeGe kr
evalModeGeTrans (MkEvalModeGe CoreTyping.MToIrrel) (MkEvalModeGe CoreTyping.MRefl) =
    MkEvalModeGe CoreTyping.MToIrrel

-- | Structural permissions on 'EvalMode': both modes admit weakening and contraction.
type EvalModeHasRule :: StructRule -> EvalMode -> Type
data EvalModeHasRule r m where
    EMHasRuleAll :: EvalModeHasRule r m

-- | Verified intuitionistic adjoint mode theory for 'EvalMode'.
evalModeTheory :: ModeTheory EvalMode EvalModeGe EvalModeHasRule
evalModeTheory =
    MkModeTheory
        { mtRefl = MkEvalModeGe CoreTyping.MRefl
        , mtTrans = evalModeGeTrans
        , mtMono = \_ _ -> EMHasRuleAll
        }

-- | Irrelevant terms do not satisfy @Irrel >= Runtime@.
evalNotIrrelGeRuntime :: EvalModeGe Irrel Runtime -> Void
evalNotIrrelGeRuntime (MkEvalModeGe d) = case d of {}

-- ---------------------------------------------------------------------------
-- 4. Four-tier substructural mode theory (Tier <-> StructPerm)
-- ---------------------------------------------------------------------------

-- | Map a substructural 'Tier' to its exact 'StructPerm' subset of @{W, C}@.
tierToPerm :: Tier -> StructPerm
tierToPerm TierBCI = MkStructPerm False False
tierToPerm TierBCK = MkStructPerm True False
tierToPerm TierBCIW = MkStructPerm False True
tierToPerm TierSK = MkStructPerm True True

-- | Map a 'StructPerm' subset of @{W, C}@ back to its substructural 'Tier'.
permToTier :: StructPerm -> Tier
permToTier (MkStructPerm False False) = TierBCI
permToTier (MkStructPerm True False) = TierBCK
permToTier (MkStructPerm False True) = TierBCIW
permToTier (MkStructPerm True True) = TierSK

-- | Round-trip law: @permToTier (tierToPerm t) == t@.
tierPermRoundTrip :: foreach (t :: Tier) -> permToTier (tierToPerm t) :~: t
tierPermRoundTrip TierBCI = Refl
tierPermRoundTrip TierBCK = Refl
tierPermRoundTrip TierBCIW = Refl
tierPermRoundTrip TierSK = Refl

-- | Round-trip law: @tierToPerm (permToTier p) == p@.
permTierRoundTrip :: foreach (p :: StructPerm) -> tierToPerm (permToTier p) :~: p
permTierRoundTrip (MkStructPerm False False) = Refl
permTierRoundTrip (MkStructPerm True False) = Refl
permTierRoundTrip (MkStructPerm False True) = Refl
permTierRoundTrip (MkStructPerm True True) = Refl

-- | Adjoint preorder on 'Tier': @m >= k@ iff @TierLe k m@.
type TierGe :: Tier -> Tier -> Type
data TierGe m k where
    MkTierGe :: TierLe k m -> TierGe m k

-- | Structural permissions of 'Tier' via 'InPerm' and 'tierToPerm'.
type TierHasRule :: StructRule -> Tier -> Type
data TierHasRule r t where
    MkTierHasRule :: InPerm r (tierToPerm t) -> TierHasRule r t

-- | Monotonicity of 'TierHasRule' along 'TierGe'.
tierMono :: TierGe m k -> TierHasRule s k -> TierHasRule s m
tierMono (MkTierGe TLRefl) h = h
tierMono (MkTierGe TLBCI_BCK) (MkTierHasRule h) = case h of {}
tierMono (MkTierGe TLBCI_BCIW) (MkTierHasRule h) = case h of {}
tierMono (MkTierGe TLBCI_SK) (MkTierHasRule h) = case h of {}
tierMono (MkTierGe TLBCK_SK) (MkTierHasRule InPermWeak) = MkTierHasRule InPermWeak
tierMono (MkTierGe TLBCIW_SK) (MkTierHasRule InPermContr) = MkTierHasRule InPermContr

-- | Verified four-tier intuitionistic adjoint mode theory over 'Tier'.
tierModeTheory :: ModeTheory Tier TierGe TierHasRule
tierModeTheory =
    MkModeTheory
        { mtRefl = MkTierGe TLRefl
        , mtTrans = \(MkTierGe km) (MkTierGe rk) -> MkTierGe (tierLeTrans rk km)
        , mtMono = tierMono
        }

-- ---------------------------------------------------------------------------
-- 5. Product core mode theory (TermMode x Mult)
-- ---------------------------------------------------------------------------

-- | Combined Dependent Core adjoint mode pairing termination mode and multiplicity.
type CoreMode = ProdMode TermMode Mult

-- | Combined preorder on 'CoreMode': @(tm1, p1) >= (tm2, p2)@ iff @tm1 >= tm2@ and @p1 >= p2@.
type CoreModeGe = ProdGe TermModeGe MultGe

-- | Combined structural permissions on 'CoreMode': @W@/@C@ hold iff @MMany <= p@.
type CoreModeHasRule = ProdHasRule TermModeHasRule MultHasRule

-- | Verified product adjoint mode theory @TermMode x Mult@.
coreModeTheory :: ModeTheory CoreMode CoreModeGe CoreModeHasRule
coreModeTheory = prodModeTheory termModeTheory multModeTheory

-- | Programmatic mode cannot embed into logical mode inside 'CoreMode'.
coreModeNotProgGeLogical :: CoreModeGe (MkProdMode ModeP p1) (MkProdMode ModeL p2) -> Void
coreModeNotProgGeLogical (MkProdGe g _) = notProgGeLogical g

-- | Linear multiplicity cannot embed into unrestricted multiplicity inside 'CoreMode'.
coreModeNotOneGeMany :: CoreModeGe (MkProdMode tm1 MOne) (MkProdMode tm2 MMany) -> Void
coreModeNotOneGeMany (MkProdGe _ g) = multNotOneGeMany g

-- | Linear 'CoreMode' entries admit neither weakening nor contraction.
coreModeOneNoRule :: CoreModeHasRule r (MkProdMode tm MOne) -> Void
coreModeOneNoRule (MkProdHasRule _ h) = multOneNoRule h

-- ---------------------------------------------------------------------------
-- 6. Read-only correspondence with System DE (Delta)
-- ---------------------------------------------------------------------------

-- | Map System DE 'SDE.Rel' to kernel 'EvalMode'.
relToEvalMode :: SDE.Rel -> EvalMode
relToEvalMode SDE.RRel = Runtime
relToEvalMode SDE.RIrrel = Irrel

-- | Map kernel 'EvalMode' back to System DE 'SDE.Rel'.
evalModeToRel :: EvalMode -> SDE.Rel
evalModeToRel Runtime = SDE.RRel
evalModeToRel Irrel = SDE.RIrrel

-- | Map System DE 'SDE.Mode' to kernel 'TermMode'.
sysModeToTermMode :: SDE.Mode -> TermMode
sysModeToTermMode SDE.ModeL = ModeL
sysModeToTermMode SDE.ModeP = ModeP

-- | Map kernel 'TermMode' back to System DE 'SDE.Mode'.
termModeToSysMode :: TermMode -> SDE.Mode
termModeToSysMode ModeL = SDE.ModeL
termModeToSysMode ModeP = SDE.ModeP

-- | Map System DE 'SDE.Delta' to @ProdMode EvalMode TermMode@.
deltaToCoreRelTerm :: SDE.Delta -> ProdMode EvalMode TermMode
deltaToCoreRelTerm (SDE.MkDelta r m) = MkProdMode (relToEvalMode r) (sysModeToTermMode m)

-- | Map @ProdMode EvalMode TermMode@ back to System DE 'SDE.Delta'.
coreRelTermToDelta :: ProdMode EvalMode TermMode -> SDE.Delta
coreRelTermToDelta (MkProdMode r m) = SDE.MkDelta (evalModeToRel r) (termModeToSysMode m)

-- | Round-trip law for 'SDE.Delta'.
deltaRoundTrip :: foreach (d :: SDE.Delta) -> coreRelTermToDelta (deltaToCoreRelTerm d) :~: d
deltaRoundTrip (SDE.MkDelta SDE.RRel SDE.ModeL) = Refl
deltaRoundTrip (SDE.MkDelta SDE.RRel SDE.ModeP) = Refl
deltaRoundTrip (SDE.MkDelta SDE.RIrrel SDE.ModeL) = Refl
deltaRoundTrip (SDE.MkDelta SDE.RIrrel SDE.ModeP) = Refl

-- | Round-trip law for @ProdMode EvalMode TermMode@.
coreRelTermRoundTrip :: foreach (p :: ProdMode EvalMode TermMode) -> deltaToCoreRelTerm (coreRelTermToDelta p) :~: p
coreRelTermRoundTrip (MkProdMode Runtime ModeL) = Refl
coreRelTermRoundTrip (MkProdMode Runtime ModeP) = Refl
coreRelTermRoundTrip (MkProdMode Irrel ModeL) = Refl
coreRelTermRoundTrip (MkProdMode Irrel ModeP) = Refl

-- | Transport System DE 'SDE.DeltaLe' (@d1 <= d2@) into adjoint @ProdGe EvalModeGe TermModeGe@ (@d1 >= d2@).
deltaLeToProdGe :: SDE.DeltaLe d1 d2 -> ProdGe EvalModeGe TermModeGe (deltaToCoreRelTerm d1) (deltaToCoreRelTerm d2)
deltaLeToProdGe (SDE.MkDeltaLe rl ml) =
    let eg = case rl of
            SDE.RelLeRefl -> MkEvalModeGe CoreTyping.MRefl
            SDE.RelLeRI -> MkEvalModeGe CoreTyping.MToIrrel
        tg = case ml of
            SDE.ModeLeRefl -> TMGeRefl
            SDE.ModeLeLP -> TMGeLP
     in MkProdGe eg tg

-- | Transport adjoint @ProdGe EvalModeGe TermModeGe@ back into System DE 'SDE.DeltaLe'.
prodGeToDeltaLe ::
    foreach (p1 :: ProdMode EvalMode TermMode) (p2 :: ProdMode EvalMode TermMode) ->
    ProdGe EvalModeGe TermModeGe p1 p2 ->
    SDE.DeltaLe (coreRelTermToDelta p1) (coreRelTermToDelta p2)
prodGeToDeltaLe (MkProdMode _ _) (MkProdMode _ _) (MkProdGe (MkEvalModeGe eg) tg) =
    let rl = case eg of
            CoreTyping.MRefl -> SDE.RelLeRefl
            CoreTyping.MToIrrel -> SDE.RelLeRI
        ml = case tg of
            TMGeRefl -> SDE.ModeLeRefl
            TMGeLP -> SDE.ModeLeLP
     in SDE.MkDeltaLe rl ml

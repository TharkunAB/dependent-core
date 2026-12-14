{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Realizability Category with Families (CwF) interpretation of open Gödel
System T combinators over the @{S, K}@ algebra ('skIsCombinatoryAlgebra').

Every System T type @ty :: TTy@ is interpreted as a saturated partial
equivalence relation ('TTyPER'), hence as a modest assembly ('ttyAssembly',
'ttyIsModest') and a constant CwF type family ('ttyFam'). Every context
@ctx :: List TTy@ is interpreted as an iterated modest product assembly
('ctxAssembly', 'ctxIsModest'). Every typed open combinator
@HasTOpen ctx o ty@ becomes a tracked assembly morphism ('interpOpenMor') and
a CwF section ('interpOpenSec'), every typed substitution 'SubOpen' becomes a
tracked context morphism ('interpSubMor'), and the CwF substitution lemma
('interpSubstLemma', 'interpSubstSecLemma') and bracket-abstraction beta law
('interpAbsBeta') hold without extra axioms.

See Note [Modesty of System T numerals] and
Note [Realizability CwF for open System T over {S, K}].
-}
module DHCore.Dep.Realizability.CwF (
    -- * Modesty of System T numerals
    sysTNumeralInj,
    lowerToSKNumeral,
    skNumeralInj,

    -- * Modest PER assemblies for System T types over {S, K}
    NatSKPER (..),
    natSKIsPER,
    TTyPERBody,
    TTyPER (..),
    ttyIsPER,
    ttyAssembly,
    ttyIsModest,
    ttyFam,
    ttyArrToArrowPER,
    arrowPERToTTyArr,
    ttyNatToRealizes,
    realizesNatToTTyPER,

    -- * Context assemblies
    CtxEnvPER (..),
    ctxEnvSym,
    ctxEnvTrans,
    CtxEl (..),
    CtxElEq (..),
    CtxReal (..),
    CtxElReal (..),
    ctxAssembly,
    ctxIsModest,

    -- * Open System T combinator evaluation and substitution
    nthComb (..),
    openToComb (..),
    nthTOpen (..),
    substOpen (..),
    mapOpenToComb (..),
    openToCombSubst,
    openToCombClosed,
    openToCombDropZero,

    -- * Soundness, tracking, and CwF interpretation
    evalOpenPER,
    evalOpenTrack,
    OpenTermGr (..),
    interpOpenMor,
    interpOpenSec,
    SubOpen (..),
    substOpenTyped,
    SubOpenGr (..),
    interpSubMor,
    interpSubstLemma,
    interpSubstSecLemma,
    interpAbsBeta,
    interpClosedPER,
) where

import DHCore.Dep.Realizability.Syntax (
    mapOpenToComb (..),
    nthComb (..),
    nthTOpen (..),
    openToComb (..),
    substOpen (..),
 )
import Data.Algebra.Combinatory.Dependent (IsCombinatoryAlgebra (..))
import Data.Algebra.Combinatory.Lowering.Dependent (
    SKEq (..),
    lowerToSKConv,
    lowerToSKFix,
    lowerToSKIdem,
    skIsCombinatoryAlgebra,
 )
import Data.Algebra.Combinatory.Morphism.Dependent (CompRel (..), Exists (..))
import Data.Combinator.Confluence.Dependent (
    CombConv (..),
    combConvAppL,
    combConvAppR,
    combConvSym,
    combConvTrans,
 )
import Data.Combinator.Dependent (CombOp (..), CombTerm (..), lowerToSK (..))
import Data.Combinator.Elimination.Dependent (BasisSK, InBasis)
import Data.Combinator.Nontrivial.Dependent (combKNotConvS)
import Data.Kind (Type)
import Data.List.Dependent.All (Lookup (..))
import Data.Logic.Hilbert.OnePoint.Dependent (TTerm (..), TTy (..))
import Data.Logic.SystemT.Dependent (HasSysT (..))
import Data.Logic.SystemT.Open.Dependent (TOpen (..), absTO (..), closeTO (..), dropZeroTO (..))
import Data.Logic.SystemT.Relation.Dependent (HasTOpen (..))
import Data.Nat.Dependent (Nat (..))
import Data.Realizability.Assembly.CwF.Dependent (
    AsmFam,
    AsmSec,
    AsmSecEq (..),
    ConstFamEq (..),
    ConstFamReal,
    morToConstSec,
    perFam,
 )
import Data.Realizability.Assembly.Dependent (
    AsmMor (..),
    AsmMorEq (..),
    Assembly (..),
    IsSetoid (..),
    RelTrackedBy (..),
    bComb,
    bCombLaw,
    forkComb,
    forkFstLaw,
    forkSndLaw,
    fstComb,
    fstCombLaw,
    iComb,
    iCombLaw,
    pairComb,
    pairFstLaw,
    pairSndLaw,
    sndComb,
    sndCombLaw,
 )
import Data.Realizability.Assembly.Modest.Dependent (
    ArrowPER (..),
    InPERDom (..),
    IsModest (..),
    IsPER (..),
    PERDom,
    PERDomEq (..),
    PERDomReal (..),
    perDomAssembly,
    perDomIsModest,
    perSatR,
 )
import Data.Realizability.SystemT.Dependent (
    IsSysTAlgebra (..),
    NatReal (..),
    numeralC (..),
    recMhs (..),
    skSysT,
    tToComb (..),
 )
import Data.Retained.Dependent (Is (..))
import Data.Type.Equality.Dependent (Inspect (..), (:~:) (Refl))
import Data.Void (Void)
import GHC.List (List)

{- Note [Modesty of System T numerals]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Any 'IsSysTAlgebra k s z sc r' separates distinct numerals up to 'CombConv'
('sysTNumeralInj'):

  * Zero vs Succ: apply @r K (k (k S))@ to both numerals. The zero law
    ('staRecZ') reduces the left side to @K@; the successor law ('staRecS')
    and two applications of 'caK' reduce the right side to @S@. This
    contradicts 'combKNotConvS'.
  * Succ vs Succ: apply @r z k@ to both numerals. The successor law and 'caK'
    recover the predecessor numeral on each side, so induction on @m@ and @n@
    proves @m :~: n@.

For the pure @{S, K}@ instance 'skSysT', every numeral
@numeralC (CComb CK) (lowerToSK (CComb CJ)) n@ is fixed by 'lowerToSK'
('lowerToSKNumeral'). Therefore 'SKEq' between two @{S, K}@ numerals reduces
directly to 'CombConv', giving 'skNumeralInj' and proving that 'NatSKPER'
yields a modest set over 'skIsCombinatoryAlgebra'.
-}

{- Note [Realizability CwF for open System T over {S, K}]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
To interpret every System T type @ty :: TTy@ as a saturated PER over
'skIsCombinatoryAlgebra' without unsaturated type families or non-positive
recursion, we split the definition in two:

  1. 'TTyPERBody' is a closed type family that decreases structurally on
     @ty :: TTy@ (matching 'Data.Realizability.SystemT.Dependent.Realizes' and
     'Data.Logic.SystemT.Relation.Dependent.TRel').
  2. 'TTyPER' is a non-recursive data wrapper around 'TTyPERBody'. Because
     'TTyPER' does not occur inside 'TTyPERBody', it is strictly positive and
     can be partially applied as @TTyPER ty :: CombTerm -> CombTerm -> Type@.

Every context @ctx :: List TTy@ becomes an assembly 'ctxAssembly' whose carrier
@CtxEl ctx@ pairs a list of combinator terms with a self-relatedness proof
@CtxEnvPER ctx rs rs@. Realizers encode contexts as right-nested Church pairs
using the same @r K@ and @r (K I)@ projections as 'ProdReal' and 'ExtReal'.

Open System T combinators evaluate directly through the plain-ADT function
'openToComb', which takes the five System T constants as explicit parameters
(avoiding the constant-wrapper unfolding issue of
Note [Lowering the recursor laws to {S, K}] in
"Data.Realizability.SystemT.Dependent"). Because 'openToCombSubst' holds as a
propositional equality on 'TOpen', the CwF substitution lemma
('interpSubstLemma', 'interpSubstSecLemma') follows directly by transitivity of
'TTyPER'.
-}

-- ---------------------------------------------------------------------------
-- Modesty of System T numerals
-- ---------------------------------------------------------------------------

-- | Distinguish @z@ from @CApp sc m@ in any 'IsSysTAlgebra' via @r K (k (k S))@.
sysTZeroNotSucc ::
    foreach (k :: CombTerm) (s :: CombTerm) (z :: CombTerm) (sc :: CombTerm) (r :: CombTerm) (m :: CombTerm) ->
    IsSysTAlgebra k s z sc r ->
    CombConv z (CApp sc m) ->
    Void
sysTZeroNotSucc k _ z _ r m sta conv =
    let ca = staComb sta
        stepFn = CApp k (CApp k (CComb CS))
        tester = CApp (CApp r (CComb CK)) stepFn
        recM = CApp tester m
        toK = combConvSym (CApp tester z) (staRecZ sta (CComb CK) stepFn)
        step1 = combConvAppR tester conv
        step2 = staRecS sta (CComb CK) stepFn m
        step3 = combConvAppL recM (caK ca @m (CApp k (CComb CS)))
        step4 = caK ca @recM (CComb CS)
        kToS = combConvTrans toK (combConvTrans step1 (combConvTrans step2 (combConvTrans step3 step4)))
     in combKNotConvS kToS

-- | Extract predecessor convertibility from @CApp sc m ~ CApp sc n@ via @r z k@.
sysTSuccInj ::
    foreach (k :: CombTerm) (s :: CombTerm) (z :: CombTerm) (sc :: CombTerm) (r :: CombTerm) (m :: CombTerm) (n :: CombTerm) ->
    IsSysTAlgebra k s z sc r ->
    CombConv (CApp sc m) (CApp sc n) ->
    CombConv m n
sysTSuccInj k _ z sc r m n sta conv =
    let ca = staComb sta
        predFn = CApp (CApp r z) k
        recM = CApp predFn m
        recN = CApp predFn n
        mToPred = combConvSym (CApp predFn (CApp sc m)) (combConvTrans (staRecS sta z k m) (caK ca @recM m))
        predToN = combConvTrans (staRecS sta z k n) (caK ca @recN n)
     in combConvTrans mToPred (combConvTrans (combConvAppR predFn conv) predToN)

-- | Distinct numerals are never convertible in any 'IsSysTAlgebra'. See Note [Modesty of System T numerals].
sysTNumeralInj ::
    foreach (k :: CombTerm) (s :: CombTerm) (z :: CombTerm) (sc :: CombTerm) (r :: CombTerm) (m :: Nat) (n :: Nat) ->
    IsSysTAlgebra k s z sc r ->
    CombConv (numeralC z sc m) (numeralC z sc n) ->
    m :~: n
sysTNumeralInj _ _ _ _ _ Zero Zero _ _ = Refl
sysTNumeralInj k s z sc r Zero (Succ n) sta conv =
    case sysTZeroNotSucc k s z sc r (numeralC z sc n) sta conv of {}
sysTNumeralInj k s z sc r (Succ m) Zero sta conv =
    case sysTZeroNotSucc k s z sc r (numeralC z sc m) sta (combConvSym (CApp sc (numeralC z sc m)) conv) of {}
sysTNumeralInj k s z sc r (Succ m) (Succ n) sta conv =
    case sysTNumeralInj k s z sc r m n sta (sysTSuccInj k s z sc r (numeralC z sc m) (numeralC z sc n) sta conv) of
        Refl -> Refl

-- | Every @{S, K}@ numeral is fixed by 'lowerToSK'.
lowerToSKNumeral ::
    foreach (n :: Nat) ->
    lowerToSK (numeralC (CComb CK) (lowerToSK (CComb CJ)) n) :~: numeralC (CComb CK) (lowerToSK (CComb CJ)) n
lowerToSKNumeral Zero = Refl
lowerToSKNumeral (Succ n) =
    case lowerToSKIdem (CComb CJ) of
        Refl -> case lowerToSKNumeral n of
            Refl -> Refl

-- | Distinct @{S, K}@ numerals are never equivalent under 'SKEq'.
skNumeralInj ::
    foreach (m :: Nat) (n :: Nat) ->
    SKEq (numeralC (CComb CK) (lowerToSK (CComb CJ)) m) (numeralC (CComb CK) (lowerToSK (CComb CJ)) n) ->
    m :~: n
skNumeralInj m n (MkSKEq conv) =
    case lowerToSKNumeral m of
        Refl -> case lowerToSKNumeral n of
            Refl ->
                sysTNumeralInj
                    (CComb CK)
                    (CComb CS)
                    (CComb CK)
                    (lowerToSK (CComb CJ))
                    (lowerToSK recMhs)
                    m
                    n
                    skSysT
                    conv

-- ---------------------------------------------------------------------------
-- Modest PER assemblies for System T types over {S, K}
-- ---------------------------------------------------------------------------

-- | The saturated PER of @{S, K}@ natural numbers over 'skIsCombinatoryAlgebra'.
type NatSKPER :: CombTerm -> CombTerm -> Type
data NatSKPER r1 r2 where
    MkNatSKPER ::
        foreach (n :: Nat) ->
        SKEq r1 (numeralC (CComb CK) (lowerToSK (CComb CJ)) n) ->
        SKEq r2 (numeralC (CComb CK) (lowerToSK (CComb CJ)) n) ->
        NatSKPER r1 r2

-- | 'NatSKPER' is a saturated PER over 'skIsCombinatoryAlgebra'.
natSKIsPER :: IsPER CombTerm SKEq NatSKPER
natSKIsPER =
    MkIsPER
        { perSym = \(MkNatSKPER n e1 e2) -> MkNatSKPER n e2 e1
        , perTrans = \r2 (MkNatSKPER n1 e1 e2) (MkNatSKPER n2 e2' e3) ->
            let eqN = caTrans skIsCombinatoryAlgebra (caSym skIsCombinatoryAlgebra r2 e2) e2'
             in case skNumeralInj n1 n2 eqN of
                    Refl -> MkNatSKPER n1 e1 e3
        , perSatL = \eq (MkNatSKPER n e1 e2) ->
            MkNatSKPER n (caTrans skIsCombinatoryAlgebra eq e1) e2
        }

-- | Closed structural type family defining the body of the System T PER.
type TTyPERBody :: TTy -> CombTerm -> CombTerm -> Type
type family TTyPERBody ty r1 r2 where
    TTyPERBody TNat r1 r2 = NatSKPER r1 r2
    TTyPERBody (TArr a b) f1 f2 =
        foreach (u1 :: CombTerm) (u2 :: CombTerm) ->
        TTyPERBody a u1 u2 ->
        TTyPERBody b (CApp f1 u1) (CApp f2 u2)

{- | Saturated PER interpreting a System T type @ty :: TTy@ over
'skIsCombinatoryAlgebra'. See Note [Realizability CwF for open System T over {S, K}].
-}
type TTyPER :: TTy -> CombTerm -> CombTerm -> Type
data TTyPER ty r1 r2 where
    MkTTyPER :: forall (ty :: TTy) (r1 :: CombTerm) (r2 :: CombTerm). TTyPERBody ty r1 r2 -> TTyPER ty r1 r2

-- | Symmetry of 'TTyPERBody'.
ttyBodySym ::
    foreach (ty :: TTy) ->
    forall (r1 :: CombTerm) (r2 :: CombTerm).
    TTyPERBody ty r1 r2 ->
    TTyPERBody ty r2 r1
ttyBodySym TNat p = perSym natSKIsPER p
ttyBodySym (TArr a b) @f1 @f2 f =
    \u1 u2 pa -> ttyBodySym b @(CApp f1 u2) @(CApp f2 u1) (f u2 u1 (ttyBodySym a @u1 @u2 pa))

-- | Transitivity of 'TTyPERBody'.
ttyBodyTrans ::
    foreach (ty :: TTy) ->
    forall (r1 :: CombTerm) (r3 :: CombTerm).
    foreach (r2 :: CombTerm) ->
    TTyPERBody ty r1 r2 ->
    TTyPERBody ty r2 r3 ->
    TTyPERBody ty r1 r3
ttyBodyTrans TNat r2 p12 p23 = perTrans natSKIsPER r2 p12 p23
ttyBodyTrans (TArr a b) @f1 @f3 f2 h12 h23 =
    \u1 u2 pu ->
        let pu11 = ttyBodyTrans a @u1 @u1 u2 pu (ttyBodySym a @u1 @u2 pu)
         in ttyBodyTrans b @(CApp f1 u1) @(CApp f3 u2) (CApp f2 u1) (h12 u1 u1 pu11) (h23 u1 u2 pu)

-- | Left saturation of 'TTyPERBody' under 'SKEq'.
ttyBodySatL ::
    foreach (ty :: TTy) ->
    forall (r1 :: CombTerm) (r1' :: CombTerm) (r2 :: CombTerm).
    SKEq r1 r1' ->
    TTyPERBody ty r1' r2 ->
    TTyPERBody ty r1 r2
ttyBodySatL TNat eq p = perSatL natSKIsPER eq p
ttyBodySatL (TArr _ b) @f1 @f1' @f2 eq f =
    \u1 u2 pu -> ttyBodySatL b @(CApp f1 u1) @(CApp f1' u1) @(CApp f2 u2) (caAppL skIsCombinatoryAlgebra u1 eq) (f u1 u2 pu)

-- | Symmetry helper for 'ttyIsPER'.
ttyPerSym ::
    foreach (ty :: TTy) ->
    forall {r1 :: CombTerm} {r2 :: CombTerm}.
    TTyPER ty r1 r2 ->
    TTyPER ty r2 r1
ttyPerSym ty (MkTTyPER @_ @r1 @r2 p) = MkTTyPER (ttyBodySym ty @r1 @r2 p)

-- | Transitivity helper for 'ttyIsPER'.
ttyPerTrans ::
    foreach (ty :: TTy) ->
    forall {r1 :: CombTerm} {r3 :: CombTerm}.
    foreach (r2 :: CombTerm) ->
    TTyPER ty r1 r2 ->
    TTyPER ty r2 r3 ->
    TTyPER ty r1 r3
ttyPerTrans ty r2 (MkTTyPER @_ @r1 p12) (MkTTyPER @_ @_ @r3 p23) = MkTTyPER (ttyBodyTrans ty @r1 @r3 r2 p12 p23)

-- | Left-saturation helper for 'ttyIsPER'.
ttyPerSatL ::
    foreach (ty :: TTy) ->
    forall {r1 :: CombTerm} {r1' :: CombTerm} {r2 :: CombTerm}.
    SKEq r1 r1' ->
    TTyPER ty r1' r2 ->
    TTyPER ty r1 r2
ttyPerSatL ty (eq :: SKEq r1 r1') (MkTTyPER @_ @_ @r2 p) = MkTTyPER (ttyBodySatL ty @r1 @r1' @r2 eq p)

-- | Every System T type @ty@ yields a saturated PER over 'skIsCombinatoryAlgebra'.
ttyIsPER :: foreach (ty :: TTy) -> IsPER CombTerm SKEq (TTyPER ty)
ttyIsPER ty =
    MkIsPER
        { perSym = ttyPerSym ty
        , perTrans = ttyPerTrans ty
        , perSatL = ttyPerSatL ty
        }

-- | The modest assembly interpreting a System T type @ty@ over 'skIsCombinatoryAlgebra'.
ttyAssembly ::
    foreach (ty :: TTy) ->
    Assembly CombTerm SKEq (PERDom CombTerm (TTyPER ty)) (PERDomEq CombTerm (TTyPER ty)) (PERDomReal CombTerm (TTyPER ty))
ttyAssembly ty = perDomAssembly (ttyIsPER ty)

-- | Every System T type assembly 'ttyAssembly' is modest.
ttyIsModest ::
    foreach (ty :: TTy) ->
    IsModest CombTerm (PERDom CombTerm (TTyPER ty)) (PERDomEq CombTerm (TTyPER ty)) (PERDomReal CombTerm (TTyPER ty))
ttyIsModest ty = perDomIsModest (ttyIsPER ty)

-- | Every System T type @ty@ lifts to a constant CwF type family over any context assembly.
ttyFam ::
    forall (gam :: Type) (eqG :: gam -> gam -> Type).
    foreach (ty :: TTy) ->
    AsmFam
        CombTerm
        SKEq
        gam
        eqG
        (PERDom CombTerm (TTyPER ty))
        (ConstFamEq gam (PERDom CombTerm (TTyPER ty)) (PERDomEq CombTerm (TTyPER ty)))
        (ConstFamReal CombTerm gam (PERDom CombTerm (TTyPER ty)) (PERDomReal CombTerm (TTyPER ty)))
ttyFam ty = perFam (ttyIsPER ty)

-- | Forward isomorphism from @TTyPER (TArr a b)@ to 'ArrowPER'.
ttyArrToArrowPER ::
    forall (a :: TTy) (b :: TTy) (f1 :: CombTerm) (f2 :: CombTerm).
    TTyPER (TArr a b) f1 f2 ->
    ArrowPER CombTerm CApp (TTyPER a) (TTyPER b) f1 f2
ttyArrToArrowPER (MkTTyPER h) = MkArrowPER (\u1 u2 (MkTTyPER pa) -> MkTTyPER (h u1 u2 pa))

-- | Backward isomorphism from 'ArrowPER' to @TTyPER (TArr a b)@.
arrowPERToTTyArr ::
    forall (a :: TTy) (b :: TTy) (f1 :: CombTerm) (f2 :: CombTerm).
    ArrowPER CombTerm CApp (TTyPER a) (TTyPER b) f1 f2 ->
    TTyPER (TArr a b) f1 f2
arrowPERToTTyArr (MkArrowPER h) =
    MkTTyPER (\u1 u2 pa -> case h u1 u2 (MkTTyPER pa) of MkTTyPER pb -> pb)

-- | Any @{S, K}@-basis term in @TTyPER TNat@ realizes 'TNat' in 'NatReal'.
ttyNatToRealizes ::
    forall (r :: CombTerm).
    InBasis BasisSK r ->
    TTyPER TNat r r ->
    NatReal (CComb CK) (lowerToSK (CComb CJ)) r
ttyNatToRealizes basis (MkTTyPER (MkNatSKPER n (MkSKEq conv) _)) =
    case lowerToSKFix basis of
        Refl -> case lowerToSKNumeral n of
            Refl -> MkNatReal n conv

-- | Any term realizing 'TNat' in 'NatReal' belongs to @TTyPER TNat@.
realizesNatToTTyPER ::
    foreach (r :: CombTerm) ->
    NatReal (CComb CK) (lowerToSK (CComb CJ)) r ->
    TTyPER TNat r r
realizesNatToTTyPER r (MkNatReal n conv) =
    let eq = MkSKEq (lowerToSKConv r conv)
     in MkTTyPER (MkNatSKPER n eq eq)

-- ---------------------------------------------------------------------------
-- Context assemblies
-- ---------------------------------------------------------------------------

-- | Pointwise PER relation on lists of combinator terms matching a context @ctx :: List TTy@.
type CtxEnvPER :: List TTy -> List CombTerm -> List CombTerm -> Type
data CtxEnvPER ctx rs1 rs2 where
    CtxEnvNil :: CtxEnvPER [] [] []
    CtxEnvCons ::
        forall {a :: TTy} {ctx :: List TTy} {r1 :: CombTerm} {r2 :: CombTerm} {rs1 :: List CombTerm} {rs2 :: List CombTerm}.
        TTyPER a r1 r2 ->
        CtxEnvPER ctx rs1 rs2 ->
        CtxEnvPER (a : ctx) (r1 : rs1) (r2 : rs2)

-- | Symmetry of 'CtxEnvPER'.
ctxEnvSym :: foreach (ctx :: List TTy) -> forall {rs1 :: List CombTerm} {rs2 :: List CombTerm}. CtxEnvPER ctx rs1 rs2 -> CtxEnvPER ctx rs2 rs1
ctxEnvSym [] CtxEnvNil = CtxEnvNil
ctxEnvSym (a : ctx) (CtxEnvCons p rest) = CtxEnvCons (perSym (ttyIsPER a) p) (ctxEnvSym ctx rest)

-- | Transitivity of 'CtxEnvPER'.
ctxEnvTrans ::
    foreach (ctx :: List TTy) ->
    forall {rs1 :: List CombTerm} {rs3 :: List CombTerm}.
    foreach (rs2 :: List CombTerm) ->
    CtxEnvPER ctx rs1 rs2 ->
    CtxEnvPER ctx rs2 rs3 ->
    CtxEnvPER ctx rs1 rs3
ctxEnvTrans [] [] CtxEnvNil CtxEnvNil = CtxEnvNil
ctxEnvTrans (a : ctx) (r2 : rs2) (CtxEnvCons p12 rest12) (CtxEnvCons p23 rest23) =
    CtxEnvCons (perTrans (ttyIsPER a) r2 p12 p23) (ctxEnvTrans ctx rs2 rest12 rest23)

-- | Element of the context assembly @[[ctx]]@.
type CtxEl :: List TTy -> Type
data CtxEl ctx where
    MkCtxEl :: foreach (rs :: List CombTerm) -> CtxEnvPER ctx rs rs -> CtxEl ctx

-- | Setoid equivalence on @CtxEl ctx@.
type CtxElEq :: forall (ctx :: List TTy) -> CtxEl ctx -> CtxEl ctx -> Type
data CtxElEq ctx el1 el2 where
    MkCtxElEq ::
        forall {ctx :: List TTy} {rs1 :: List CombTerm} {p1 :: CtxEnvPER ctx rs1 rs1} {rs2 :: List CombTerm} {p2 :: CtxEnvPER ctx rs2 rs2}.
        CtxEnvPER ctx rs1 rs2 ->
        CtxElEq ctx (MkCtxEl rs1 p1) (MkCtxEl rs2 p2)

-- | Church-pair realizability relation on term environments matching @ctx@.
type CtxReal :: List TTy -> List CombTerm -> CombTerm -> Type
data CtxReal ctx rs rg where
    CtxRealNil :: CtxReal [] [] rg
    CtxRealCons ::
        forall {a :: TTy} {ctx :: List TTy} {r :: CombTerm} {rs :: List CombTerm} {rg :: CombTerm}.
        TTyPER a r (CApp rg (CComb CK)) ->
        CtxReal ctx rs (CApp rg (CApp (CComb CK) (CApp (CApp (CComb CS) (CComb CK)) (CComb CK)))) ->
        CtxReal (a : ctx) (r : rs) rg

-- | Realizability relation on @CtxEl ctx@.
type CtxElReal :: forall (ctx :: List TTy) -> CtxEl ctx -> CombTerm -> Type
data CtxElReal ctx el rg where
    MkCtxElReal ::
        forall {ctx :: List TTy} {rs :: List CombTerm} {p :: CtxEnvPER ctx rs rs} {rg :: CombTerm}.
        CtxReal ctx rs rg ->
        CtxElReal ctx (MkCtxEl rs p) rg

-- | Inhabitation helper for 'CtxReal'.
ctxRealInhabited ::
    foreach (ctx :: List TTy) (rs :: List CombTerm) ->
    CtxEnvPER ctx rs rs ->
    Exists (CtxReal ctx rs)
ctxRealInhabited [] [] CtxEnvNil = MkExists (CComb CK) CtxRealNil
ctxRealInhabited (a : ctx) (r : rs) (CtxEnvCons pr rest) =
    case ctxRealInhabited ctx rs rest of
        MkExists rRest rrRest -> case pairComb (CComb CK) (CComb CS) skIsCombinatoryAlgebra r rRest of
            Reveal prComb Refl ->
                MkExists
                    prComb
                    ( CtxRealCons
                        (perSatR (ttyIsPER a) (pairFstLaw (CComb CK) (CComb CS) skIsCombinatoryAlgebra r rRest) pr)
                        (ctxRealSat ctx rs (pairSndLaw (CComb CK) (CComb CS) skIsCombinatoryAlgebra r rRest) rrRest)
                    )

-- | Saturation helper for 'CtxReal'.
ctxRealSat ::
    foreach (ctx :: List TTy) (rs :: List CombTerm) ->
    forall {rg1 :: CombTerm} {rg2 :: CombTerm}.
    SKEq rg1 rg2 ->
    CtxReal ctx rs rg2 ->
    CtxReal ctx rs rg1
ctxRealSat [] [] _ CtxRealNil = CtxRealNil
ctxRealSat [] (_ : _) _ rr = case rr of {}
ctxRealSat (_ : _) [] _ rr = case rr of {}
ctxRealSat (a : ctx) (_ : rs) eq (CtxRealCons ph pt) =
    case iComb (CComb CK) (CComb CS) skIsCombinatoryAlgebra of
        Reveal i Refl -> case caApply skIsCombinatoryAlgebra (CComb CK) i of
            Reveal ki Refl ->
                CtxRealCons
                    (perSatR (ttyIsPER a) (caAppL skIsCombinatoryAlgebra (CComb CK) eq) ph)
                    (ctxRealSat ctx rs (caAppL skIsCombinatoryAlgebra ki eq) pt)

-- | Equivalence-respect helper for 'CtxReal'.
ctxRealRespects ::
    foreach (ctx :: List TTy) (rs1 :: List CombTerm) (rs2 :: List CombTerm) ->
    forall {rg :: CombTerm}.
    CtxEnvPER ctx rs1 rs2 ->
    CtxReal ctx rs1 rg ->
    CtxReal ctx rs2 rg
ctxRealRespects [] [] [] CtxEnvNil CtxRealNil = CtxRealNil
ctxRealRespects [] (_ : _) _ eq _ = case eq of {}
ctxRealRespects [] [] (_ : _) eq _ = case eq of {}
ctxRealRespects (_ : _) [] _ eq _ = case eq of {}
ctxRealRespects (_ : _) (_ : _) [] eq _ = case eq of {}
ctxRealRespects (a : ctx) (r1 : rs1) (_ : rs2) (CtxEnvCons eqH eqT) (CtxRealCons ph pt) =
    CtxRealCons
        (perTrans (ttyIsPER a) r1 (perSym (ttyIsPER a) eqH) ph)
        (ctxRealRespects ctx rs1 rs2 eqT pt)

-- | Modesty helper for 'CtxReal'.
ctxRealModest ::
    foreach (ctx :: List TTy) (rs1 :: List CombTerm) (rs2 :: List CombTerm) (rg :: CombTerm) ->
    CtxReal ctx rs1 rg ->
    CtxReal ctx rs2 rg ->
    CtxEnvPER ctx rs1 rs2
ctxRealModest [] [] [] _ CtxRealNil CtxRealNil = CtxEnvNil
ctxRealModest (a : ctx) (_ : rs1) (_ : rs2) rg (CtxRealCons ph1 pt1) (CtxRealCons ph2 pt2) =
    CtxEnvCons
        (perTrans (ttyIsPER a) (CApp rg (CComb CK)) ph1 (perSym (ttyIsPER a) ph2))
        (ctxRealModest ctx rs1 rs2 (CApp rg (CApp (CComb CK) (CApp (CApp (CComb CS) (CComb CK)) (CComb CK)))) pt1 pt2)

-- | Reflexivity helper for 'CtxElEq'.
ctxElRefl :: foreach (el :: CtxEl ctx) -> CtxElEq ctx el el
ctxElRefl (MkCtxEl _ p) = MkCtxElEq p

-- | Symmetry helper for 'CtxElEq'.
ctxElSym :: foreach (ctx :: List TTy) (el1 :: CtxEl ctx) (el2 :: CtxEl ctx) -> CtxElEq ctx el1 el2 -> CtxElEq ctx el2 el1
ctxElSym ctx (MkCtxEl _ _) (MkCtxEl _ _) (MkCtxElEq eq) = MkCtxElEq (ctxEnvSym ctx eq)

-- | Transitivity helper for 'CtxElEq'.
ctxElTrans ::
    foreach (ctx :: List TTy) (el1 :: CtxEl ctx) (el2 :: CtxEl ctx) (el3 :: CtxEl ctx) ->
    CtxElEq ctx el1 el2 ->
    CtxElEq ctx el2 el3 ->
    CtxElEq ctx el1 el3
ctxElTrans ctx (MkCtxEl _ _) (MkCtxEl rs2 _) (MkCtxEl _ _) (MkCtxElEq eq12) (MkCtxElEq eq23) =
    MkCtxElEq (ctxEnvTrans ctx rs2 eq12 eq23)

-- | Inhabitation helper for 'CtxElReal'.
ctxElInhabited :: foreach (ctx :: List TTy) (el :: CtxEl ctx) -> Exists (CtxElReal ctx el)
ctxElInhabited ctx (MkCtxEl rs p) =
    case ctxRealInhabited ctx rs p of
        MkExists rg rr -> MkExists rg (MkCtxElReal rr)

-- | Saturation helper for 'CtxElReal'.
ctxElSat ::
    foreach (ctx :: List TTy) ->
    forall {rg1 :: CombTerm} {rg2 :: CombTerm}.
    foreach (el :: CtxEl ctx) ->
    SKEq rg1 rg2 ->
    CtxElReal ctx el rg2 ->
    CtxElReal ctx el rg1
ctxElSat ctx (MkCtxEl rs _) eq (MkCtxElReal rr) = MkCtxElReal (ctxRealSat ctx rs eq rr)

-- | Equivalence-respect helper for 'CtxElReal'.
ctxElRespects ::
    foreach (ctx :: List TTy) ->
    forall {rg :: CombTerm}.
    foreach (el1 :: CtxEl ctx) (el2 :: CtxEl ctx) ->
    CtxElEq ctx el1 el2 ->
    CtxElReal ctx el1 rg ->
    CtxElReal ctx el2 rg
ctxElRespects ctx (MkCtxEl rs1 _) (MkCtxEl rs2 _) (MkCtxElEq eq) (MkCtxElReal rr) =
    MkCtxElReal (ctxRealRespects ctx rs1 rs2 eq rr)

-- | Modesty helper for 'CtxElReal'.
ctxElModest ::
    foreach (ctx :: List TTy) (el1 :: CtxEl ctx) (el2 :: CtxEl ctx) (rg :: CombTerm) ->
    CtxElReal ctx el1 rg ->
    CtxElReal ctx el2 rg ->
    CtxElEq ctx el1 el2
ctxElModest ctx (MkCtxEl rs1 _) (MkCtxEl rs2 _) rg (MkCtxElReal rr1) (MkCtxElReal rr2) =
    MkCtxElEq (ctxRealModest ctx rs1 rs2 rg rr1 rr2)

-- | The modest context assembly interpreting @ctx :: List TTy@ over 'skIsCombinatoryAlgebra'.
ctxAssembly ::
    foreach (ctx :: List TTy) ->
    Assembly CombTerm SKEq (CtxEl ctx) (CtxElEq ctx) (CtxElReal ctx)
ctxAssembly ctx =
    MkAssembly
        { asmSetoid =
            MkIsSetoid
                { setRefl = ctxElRefl
                , setSym = ctxElSym ctx
                , setTrans = ctxElTrans ctx
                }
        , asmInhabited = ctxElInhabited ctx
        , asmSaturated = ctxElSat ctx
        , asmRespectsEq = ctxElRespects ctx
        }

-- | Every context assembly 'ctxAssembly' is modest.
ctxIsModest ::
    foreach (ctx :: List TTy) ->
    IsModest CombTerm (CtxEl ctx) (CtxElEq ctx) (CtxElReal ctx)
ctxIsModest ctx = MkIsModest (ctxElModest ctx)

-- ---------------------------------------------------------------------------
-- Open System T combinator evaluation and substitution
-- ---------------------------------------------------------------------------

-- | Variable-lookup coherence between 'nthTOpen' and 'mapOpenToComb'.
nthCombMap ::
    foreach (k :: CombTerm) (s :: CombTerm) (z :: CombTerm) (sc :: CombTerm) (r :: CombTerm) (rs :: List CombTerm) (os :: List TOpen) (n :: Nat) ->
    openToComb k s z sc r rs (nthTOpen n os) :~: nthComb z (mapOpenToComb k s z sc r rs os) n
nthCombMap _ _ _ _ _ _ [] _ = Refl
nthCombMap _ _ _ _ _ _ (_ : _) Zero = Refl
nthCombMap k s z sc r rs (_ : os) (Succ n) = nthCombMap k s z sc r rs os n

-- | Syntactic substitution commutes propositionally with 'openToComb'.
openToCombSubst ::
    foreach (k :: CombTerm) (s :: CombTerm) (z :: CombTerm) (sc :: CombTerm) (r :: CombTerm) (rs :: List CombTerm) (os :: List TOpen) (o :: TOpen) ->
    openToComb k s z sc r rs (substOpen os o) :~: openToComb k s z sc r (mapOpenToComb k s z sc r rs os) o
openToCombSubst k s z sc r rs os (TOVar n) = nthCombMap k s z sc r rs os n
openToCombSubst _ _ _ _ _ _ _ TOS = Refl
openToCombSubst _ _ _ _ _ _ _ TOK = Refl
openToCombSubst _ _ _ _ _ _ _ TOZ = Refl
openToCombSubst _ _ _ _ _ _ _ TOSucc = Refl
openToCombSubst _ _ _ _ _ _ _ TORec = Refl
openToCombSubst k s z sc r rs os (TOApp f e) =
    case openToCombSubst k s z sc r rs os f of
        Refl -> case openToCombSubst k s z sc r rs os e of
            Refl -> Refl

-- | On closed open terms, 'openToComb' agrees propositionally with 'tToComb' of 'closeTO'.
openToCombClosed ::
    foreach (k :: CombTerm) (s :: CombTerm) (z :: CombTerm) (sc :: CombTerm) (r :: CombTerm) (o :: TOpen) (ty :: TTy) ->
    HasTOpen [] o ty ->
    openToComb k s z sc r [] o :~: tToComb k s z sc r (closeTO o)
openToCombClosed _ _ _ _ _ _ _ (HTOVar _ lk) = case lk of {}
openToCombClosed _ _ _ _ _ _ _ (HTOS _ _ _) = Refl
openToCombClosed _ _ _ _ _ _ _ (HTOK _ _) = Refl
openToCombClosed _ _ _ _ _ _ _ HTOZ = Refl
openToCombClosed _ _ _ _ _ _ _ HTOSucc = Refl
openToCombClosed _ _ _ _ _ _ _ (HTORec _) = Refl
openToCombClosed k s z sc r (TOApp f e) _ (HTOApp (Is a) (Is b) df de) =
    case openToCombClosed k s z sc r f (TArr a b) df of
        Refl -> case openToCombClosed k s z sc r e a de of
            Refl -> Refl

-- | Dropping an unused variable @Zero@ preserves 'openToComb'.
openToCombDropZero ::
    foreach (k :: CombTerm) (s :: CombTerm) (z :: CombTerm) (sc :: CombTerm) (r :: CombTerm) (x :: CombTerm) (rs :: List CombTerm) (o :: TOpen) (o' :: TOpen) ->
    dropZeroTO o :~: Just o' ->
    openToComb k s z sc r rs o' :~: openToComb k s z sc r (x : rs) o
openToCombDropZero _ _ _ _ _ _ _ (TOVar Zero) _ eq = case eq of {}
openToCombDropZero _ _ _ _ _ _ _ (TOVar (Succ _)) _ Refl = Refl
openToCombDropZero _ _ _ _ _ _ _ TOS _ Refl = Refl
openToCombDropZero _ _ _ _ _ _ _ TOK _ Refl = Refl
openToCombDropZero _ _ _ _ _ _ _ TOZ _ Refl = Refl
openToCombDropZero _ _ _ _ _ _ _ TOSucc _ Refl = Refl
openToCombDropZero _ _ _ _ _ _ _ TORec _ Refl = Refl
openToCombDropZero k s z sc r x rs (TOApp f e) _ eq =
    case dropZeroTO f of
        Nothing -> case eq of {}
        Just f' -> case dropZeroTO e of
            Nothing -> case eq of {}
            Just e' -> case eq of
                Refl -> case openToCombDropZero k s z sc r x rs f f' Refl of
                    Refl -> case openToCombDropZero k s z sc r x rs e e' Refl of
                        Refl -> Refl

-- ---------------------------------------------------------------------------
-- Soundness, tracking, and CwF interpretation
-- ---------------------------------------------------------------------------

-- | Lift 'skSysT' zero recursor law to 'SKEq'.
skRecZLaw ::
    foreach (x :: CombTerm) (f :: CombTerm) ->
    SKEq (CApp (CApp (CApp (lowerToSK recMhs) x) f) (CComb CK)) x
skRecZLaw x f =
    MkSKEq (lowerToSKConv (CApp (CApp (CApp (lowerToSK recMhs) x) f) (CComb CK)) (staRecZ skSysT x f))

-- | Lift 'skSysT' successor recursor law to 'SKEq'.
skRecSLaw ::
    foreach (x :: CombTerm) (f :: CombTerm) (m :: CombTerm) ->
    SKEq
        (CApp (CApp (CApp (lowerToSK recMhs) x) f) (CApp (lowerToSK (CComb CJ)) m))
        (CApp (CApp f m) (CApp (CApp (CApp (lowerToSK recMhs) x) f) m))
skRecSLaw x f m =
    MkSKEq
        ( lowerToSKConv
            (CApp (CApp (CApp (lowerToSK recMhs) x) f) (CApp (lowerToSK (CComb CJ)) m))
            (staRecS skSysT x f m)
        )

-- | Saturate a 'TTyPERBody' on both sides via 'ttyIsPER'.
ttyBodySatLR ::
    foreach (ty :: TTy) ->
    forall {r1 :: CombTerm} {r1' :: CombTerm} {r2 :: CombTerm} {r2' :: CombTerm}.
    SKEq r1 r1' ->
    SKEq r2 r2' ->
    TTyPERBody ty r1' r2' ->
    TTyPERBody ty r1 r2
ttyBodySatLR ty eqL eqR body =
    case perSatL (ttyIsPER ty) eqL (perSatR (ttyIsPER ty) eqR (MkTTyPER body)) of
        MkTTyPER res -> res

-- | Recursor soundness in 'TTyPER' by induction on @n :: Nat@.
ttyRecLoop ::
    foreach (a :: TTy) (n :: Nat) (z1 :: CombTerm) (z2 :: CombTerm) (f1 :: CombTerm) (f2 :: CombTerm) ->
    TTyPERBody a z1 z2 ->
    TTyPERBody (TArr TNat (TArr a a)) f1 f2 ->
    TTyPERBody
        a
        (CApp (CApp (CApp (lowerToSK recMhs) z1) f1) (numeralC (CComb CK) (lowerToSK (CComb CJ)) n))
        (CApp (CApp (CApp (lowerToSK recMhs) z2) f2) (numeralC (CComb CK) (lowerToSK (CComb CJ)) n))
ttyRecLoop a Zero z1 z2 f1 f2 pz _ =
    ttyBodySatLR a (skRecZLaw z1 f1) (skRecZLaw z2 f2) pz
ttyRecLoop a (Succ n) z1 z2 f1 f2 pz pf =
    case Reveal (numeralC (CComb CK) (lowerToSK (CComb CJ)) n) Refl of
        Reveal numN Refl ->
            let eqRef = caRefl skIsCombinatoryAlgebra numN
                pNum = MkNatSKPER n eqRef eqRef
                ih = ttyRecLoop a n z1 z2 f1 f2 pz pf
                step =
                    pf
                        numN
                        numN
                        pNum
                        (CApp (CApp (CApp (lowerToSK recMhs) z1) f1) numN)
                        (CApp (CApp (CApp (lowerToSK recMhs) z2) f2) numN)
                        ih
             in ttyBodySatLR a (skRecSLaw z1 f1 numN) (skRecSLaw z2 f2 numN) step

-- | Environment lookup preserves 'TTyPER'.
lookupCtxEnvPER ::
    foreach (ctx :: List TTy) (x :: Nat) (ty :: TTy) (rs1 :: List CombTerm) (rs2 :: List CombTerm) ->
    Lookup ctx x ty ->
    CtxEnvPER ctx rs1 rs2 ->
    TTyPER ty (nthComb (CComb CK) rs1 x) (nthComb (CComb CK) rs2 x)
lookupCtxEnvPER (_ : _) Zero _ (_ : _) (_ : _) LHere (CtxEnvCons p _) = p
lookupCtxEnvPER (_ : ctx) (Succ x) ty (_ : rs1) (_ : rs2) (LThere lk) (CtxEnvCons _ rest) =
    lookupCtxEnvPER ctx x ty rs1 rs2 lk rest

-- | Helper for the @K@ law taking both arguments as retained @foreach@ parameters.
skKLaw :: foreach (x :: CombTerm) (y :: CombTerm) -> SKEq (CApp (CApp (CComb CK) x) y) x
skKLaw x y = caK skIsCombinatoryAlgebra @y x

-- | PER soundness for the @S@ combinator.
evalSPER ::
    foreach (a :: TTy) (b :: TTy) (c :: TTy) ->
    TTyPER (TArr (TArr a (TArr b c)) (TArr (TArr a b) (TArr a c))) (CComb CS) (CComb CS)
evalSPER _ _ c =
    MkTTyPER
        ( \f1 f2 pf g1 g2 pg x1 x2 px ->
            let step = pf x1 x2 px (CApp g1 x1) (CApp g2 x2) (pg x1 x2 px)
             in ttyBodySatLR c (caS skIsCombinatoryAlgebra f1 g1 x1) (caS skIsCombinatoryAlgebra f2 g2 x2) step
        )

-- | PER soundness for the @K@ combinator.
evalKPER ::
    foreach (a :: TTy) (b :: TTy) ->
    TTyPER (TArr a (TArr b a)) (CComb CK) (CComb CK)
evalKPER a _ =
    MkTTyPER
        ( \x1 x2 px y1 y2 _ ->
            ttyBodySatLR a (skKLaw x1 y1) (skKLaw x2 y2) px
        )

-- | PER soundness for the successor combinator.
evalSuccPER :: TTyPER (TArr TNat TNat) (lowerToSK (CComb CJ)) (lowerToSK (CComb CJ))
evalSuccPER =
    MkTTyPER
        ( \_ _ (MkNatSKPER n e1 e2) ->
            MkNatSKPER
                (Succ n)
                (caAppR skIsCombinatoryAlgebra (lowerToSK (CComb CJ)) e1)
                (caAppR skIsCombinatoryAlgebra (lowerToSK (CComb CJ)) e2)
        )

-- | PER soundness for the System T recursor combinator.
evalRecPER ::
    foreach (a :: TTy) ->
    TTyPER (TArr a (TArr (TArr TNat (TArr a a)) (TArr TNat a))) (lowerToSK recMhs) (lowerToSK recMhs)
evalRecPER a =
    MkTTyPER
        ( \z1 z2 pz f1 f2 pf _ _ (MkNatSKPER n e1 e2) ->
            let base = ttyRecLoop a n z1 z2 f1 f2 pz pf
                eL = caAppR skIsCombinatoryAlgebra (CApp (CApp (lowerToSK recMhs) z1) f1) e1
                eR = caAppR skIsCombinatoryAlgebra (CApp (CApp (lowerToSK recMhs) z2) f2) e2
             in ttyBodySatLR a eL eR base
        )

-- | Fundamental PER soundness theorem for open System T combinators over 'skIsCombinatoryAlgebra'.
evalOpenPER ::
    foreach (ctx :: List TTy) (o :: TOpen) (ty :: TTy) (rs1 :: List CombTerm) (rs2 :: List CombTerm) ->
    HasTOpen ctx o ty ->
    CtxEnvPER ctx rs1 rs2 ->
    TTyPER
        ty
        (openToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) rs1 o)
        (openToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) rs2 o)
evalOpenPER ctx (TOVar x) ty rs1 rs2 (HTOVar _ lk) env =
    lookupCtxEnvPER ctx x ty rs1 rs2 lk env
evalOpenPER _ TOS _ _ _ (HTOS (Is a) (Is b) (Is c)) _ = evalSPER a b c
evalOpenPER _ TOK _ _ _ (HTOK (Is a) (Is b)) _ = evalKPER a b
evalOpenPER _ TOZ _ _ _ HTOZ _ =
    let eqZ = caRefl skIsCombinatoryAlgebra (CComb CK)
     in MkTTyPER (MkNatSKPER Zero eqZ eqZ)
evalOpenPER _ TOSucc _ _ _ HTOSucc _ = evalSuccPER
evalOpenPER _ TORec _ _ _ (HTORec (Is a)) _ = evalRecPER a
evalOpenPER ctx (TOApp f e) ty rs1 rs2 (HTOApp (Is a) _ df de) env =
    case evalOpenPER ctx f (TArr a ty) rs1 rs2 df env of
        MkTTyPER pf -> case evalOpenPER ctx e a rs1 rs2 de env of
            MkTTyPER pe ->
                MkTTyPER
                    ( pf
                        (openToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) rs1 e)
                        (openToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) rs2 e)
                        pe
                    )

-- | Tracking evidence for an open System T term over 'CtxReal'.
type OpenTracked :: List TTy -> TOpen -> TTy -> CombTerm -> Type
data OpenTracked ctx o ty tr where
    MkOpenTracked ::
        forall (ctx :: List TTy) (o :: TOpen) (ty :: TTy) (tr :: CombTerm).
        ( foreach (rs :: List CombTerm) (rg :: CombTerm) ->
          CtxReal ctx rs rg ->
          TTyPER
            ty
            (CApp tr rg)
            (openToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) rs o)
        ) ->
        OpenTracked ctx o ty tr

-- | Build the combinator tracker for a variable lookup @Lookup ctx x ty@.
trackLookup ::
    foreach (ctx :: List TTy) (x :: Nat) (ty :: TTy) ->
    Lookup ctx x ty ->
    Exists (OpenTracked ctx (TOVar x) ty)
trackLookup (a : _) Zero _ LHere =
    case fstComb (CComb CK) (CComb CS) skIsCombinatoryAlgebra of
        Reveal fc Refl ->
            MkExists
                fc
                ( MkOpenTracked
                    ( \(_ : _) rg (CtxRealCons ph _) ->
                        perSatL
                            (ttyIsPER a)
                            (fstCombLaw (CComb CK) (CComb CS) skIsCombinatoryAlgebra rg)
                            (perSym (ttyIsPER a) ph)
                    )
                )
trackLookup (_ : ctx) (Succ x) ty (LThere lk) =
    case trackLookup ctx x ty lk of
        MkExists tTail (MkOpenTracked runTail) ->
            case sndComb (CComb CK) (CComb CS) skIsCombinatoryAlgebra of
                Reveal sc Refl ->
                    case bComb (CComb CK) (CComb CS) skIsCombinatoryAlgebra tTail sc of
                        Reveal tr Refl ->
                            MkExists
                                tr
                                ( MkOpenTracked
                                    ( \(_ : rs) rg (CtxRealCons _ pt) ->
                                        let tailRes = runTail rs (CApp rg (CApp (CComb CK) (CApp (CApp (CComb CS) (CComb CK)) (CComb CK)))) pt
                                            eq1 = bCombLaw (CComb CK) skIsCombinatoryAlgebra tTail sc rg
                                            eq2 = caAppR skIsCombinatoryAlgebra tTail (sndCombLaw (CComb CK) (CComb CS) skIsCombinatoryAlgebra rg)
                                         in perSatL (ttyIsPER ty) (caTrans skIsCombinatoryAlgebra eq1 eq2) tailRes
                                    )
                                )

-- | Build a constant-combinator tracker @K c@ for a closed System T combinator.
trackConst ::
    foreach (ctx :: List TTy) (o :: TOpen) (ty :: TTy) (c :: CombTerm) ->
    TTyPER ty c c ->
    ( foreach (rs :: List CombTerm) ->
      openToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) rs o :~: c
    ) ->
    Exists (OpenTracked ctx o ty)
trackConst _ _ ty c selfP constEq =
    MkExists
        (CApp (CComb CK) c)
        ( MkOpenTracked
            ( \rs rg _ ->
                case constEq rs of
                    Refl ->
                        perSatL (ttyIsPER ty) (caK skIsCombinatoryAlgebra @rg c) selfP
            )
        )

-- | Every typed open System T combinator is tracked by an @{S, K}@ combinator.
evalOpenTrack ::
    foreach (ctx :: List TTy) (o :: TOpen) (ty :: TTy) ->
    HasTOpen ctx o ty ->
    Exists (OpenTracked ctx o ty)
evalOpenTrack ctx (TOVar x) ty (HTOVar _ lk) = trackLookup ctx x ty lk
evalOpenTrack ctx TOS ty (HTOS ia ib ic) =
    trackConst ctx TOS ty (CComb CS) (evalOpenPER [] TOS ty [] [] (HTOS ia ib ic) CtxEnvNil) (\_ -> Refl)
evalOpenTrack ctx TOK ty (HTOK ia ib) =
    trackConst ctx TOK ty (CComb CK) (evalOpenPER [] TOK ty [] [] (HTOK ia ib) CtxEnvNil) (\_ -> Refl)
evalOpenTrack ctx TOZ TNat HTOZ =
    trackConst ctx TOZ TNat (CComb CK) (evalOpenPER [] TOZ TNat [] [] HTOZ CtxEnvNil) (\_ -> Refl)
evalOpenTrack ctx TOSucc (TArr TNat TNat) HTOSucc =
    trackConst ctx TOSucc (TArr TNat TNat) (lowerToSK (CComb CJ)) (evalOpenPER [] TOSucc (TArr TNat TNat) [] [] HTOSucc CtxEnvNil) (\_ -> Refl)
evalOpenTrack ctx TORec ty (HTORec ia) =
    trackConst ctx TORec ty (lowerToSK recMhs) (evalOpenPER [] TORec ty [] [] (HTORec ia) CtxEnvNil) (\_ -> Refl)
evalOpenTrack ctx (TOApp f e) ty (HTOApp (Is a) _ df de) =
    case evalOpenTrack ctx f (TArr a ty) df of
        MkExists trF (MkOpenTracked runF) ->
            case evalOpenTrack ctx e a de of
                MkExists trE (MkOpenTracked runE) ->
                    MkExists
                        (CApp (CApp (CComb CS) trF) trE)
                        ( MkOpenTracked
                            ( \rs rg rr ->
                                case runF rs rg rr of
                                    MkTTyPER pf -> case runE rs rg rr of
                                        MkTTyPER pe ->
                                            let appRes =
                                                    MkTTyPER
                                                        ( pf
                                                            (CApp trE rg)
                                                            (openToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) rs e)
                                                            pe
                                                        )
                                             in perSatL (ttyIsPER ty) (caS skIsCombinatoryAlgebra trF trE rg) appRes
                            )
                        )

-- | Graph of the assembly morphism interpreting an open System T term @o@.
type OpenTermGr :: forall (ctx :: List TTy) -> TOpen -> forall (ty :: TTy) -> CtxEl ctx -> PERDom CombTerm (TTyPER ty) -> Type
data OpenTermGr ctx o ty el v where
    MkOpenTermGr ::
        forall
            {ctx :: List TTy}
            (o :: TOpen)
            (ty :: TTy)
            {rs :: List CombTerm}
            {p :: CtxEnvPER ctx rs rs}
            {rv :: CombTerm}
            {w :: InPERDom CombTerm (TTyPER ty) rv}.
        TTyPER ty (openToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) rs o) rv ->
        OpenTermGr ctx o ty (MkCtxEl rs p) (MkExists rv w)

-- | Pack a totality witness for 'OpenTermGr'.
mkOpenTermTotal ::
    forall (ctx :: List TTy) (o :: TOpen) (ty :: TTy) (rs :: List CombTerm) (p :: CtxEnvPER ctx rs rs).
    foreach (rv :: CombTerm) (w :: InPERDom CombTerm (TTyPER ty) rv) ->
    TTyPER ty (openToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) rs o) rv ->
    Exists (OpenTermGr ctx o ty (MkCtxEl rs p))
mkOpenTermTotal rv w pr = MkExists (MkExists rv w) (MkOpenTermGr pr)

-- | Totality helper for 'interpOpenMor'.
interpOpenTotal ::
    foreach (ctx :: List TTy) (o :: TOpen) (ty :: TTy) ->
    HasTOpen ctx o ty ->
    foreach (el :: CtxEl ctx) ->
    Exists (OpenTermGr ctx o ty el)
interpOpenTotal ctx o ty d (MkCtxEl rs p) =
    let pr = evalOpenPER ctx o ty rs rs d p
     in mkOpenTermTotal (openToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) rs o) (MkInPERDom pr) pr

-- | Functionality helper for 'interpOpenMor'.
interpOpenFunc ::
    foreach (ctx :: List TTy) (o :: TOpen) (ty :: TTy) ->
    HasTOpen ctx o ty ->
    foreach (el1 :: CtxEl ctx) (el2 :: CtxEl ctx) (v1 :: PERDom CombTerm (TTyPER ty)) (v2 :: PERDom CombTerm (TTyPER ty)) ->
    CtxElEq ctx el1 el2 ->
    OpenTermGr ctx o ty el1 v1 ->
    OpenTermGr ctx o ty el2 v2 ->
    PERDomEq CombTerm (TTyPER ty) v1 v2
interpOpenFunc ctx o ty d (MkCtxEl rs1 _) (MkCtxEl rs2 _) (MkExists _ _) (MkExists _ _) (MkCtxElEq eqEnv) (MkOpenTermGr g1) (MkOpenTermGr g2) =
    let pt = ttyIsPER ty
        eq12 = evalOpenPER ctx o ty rs1 rs2 d eqEnv
     in MkPERDomEq
            ( perTrans
                pt
                (openToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) rs1 o)
                (perSym pt g1)
                ( perTrans
                    pt
                    (openToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) rs2 o)
                    eq12
                    g2
                )
            )

-- | Codomain-closure helper for 'interpOpenMor'.
interpOpenClosedY ::
    foreach (ctx :: List TTy) (o :: TOpen) (ty :: TTy) ->
    foreach (el :: CtxEl ctx) (v1 :: PERDom CombTerm (TTyPER ty)) (v2 :: PERDom CombTerm (TTyPER ty)) ->
    PERDomEq CombTerm (TTyPER ty) v1 v2 ->
    OpenTermGr ctx o ty el v1 ->
    OpenTermGr ctx o ty el v2
interpOpenClosedY _ _ ty (MkCtxEl _ _) (MkExists r1 _) (MkExists _ _) (MkPERDomEq eq12) (MkOpenTermGr g1) =
    MkOpenTermGr (perTrans (ttyIsPER ty) r1 g1 eq12)

-- | Tracking helper for 'interpOpenMor'.
interpOpenTrackStep ::
    foreach (ctx :: List TTy) (o :: TOpen) (ty :: TTy) (tr :: CombTerm) ->
    OpenTracked ctx o ty tr ->
    foreach (el :: CtxEl ctx) (v :: PERDom CombTerm (TTyPER ty)) (rg :: CombTerm) ->
    OpenTermGr ctx o ty el v ->
    CtxElReal ctx el rg ->
    PERDomReal CombTerm (TTyPER ty) v (CApp tr rg)
interpOpenTrackStep _ o ty _ (MkOpenTracked runTr) (MkCtxEl rs _) (MkExists _ _) rg (MkOpenTermGr gv) (MkCtxElReal rr) =
    let pt = ttyIsPER ty
     in MkPERDomReal
            ( perTrans
                pt
                (openToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) rs o)
                (perSym pt gv)
                (perSym pt (runTr rs rg rr))
            )

-- | Interpret any open System T derivation @HasTOpen ctx o ty@ as a tracked morphism of modest assemblies.
interpOpenMor ::
    foreach (ctx :: List TTy) (o :: TOpen) (ty :: TTy) ->
    HasTOpen ctx o ty ->
    AsmMor
        CombTerm
        CApp
        (CtxEl ctx)
        (CtxElEq ctx)
        (CtxElReal ctx)
        (PERDom CombTerm (TTyPER ty))
        (PERDomEq CombTerm (TTyPER ty))
        (PERDomReal CombTerm (TTyPER ty))
        (OpenTermGr ctx o ty)
interpOpenMor ctx o ty d =
    case evalOpenTrack ctx o ty d of
        MkExists tr trPrf ->
            MkAsmMor
                { morTotal = interpOpenTotal ctx o ty d
                , morFunc = interpOpenFunc ctx o ty d
                , morClosedY = interpOpenClosedY ctx o ty
                , morTracked = MkExists tr (MkRelTrackedBy (interpOpenTrackStep ctx o ty tr trPrf))
                }

-- | Interpret any open System T derivation @HasTOpen ctx o ty@ as a tracked CwF section of @ttyFam ty@.
interpOpenSec ::
    foreach (ctx :: List TTy) (o :: TOpen) (ty :: TTy) ->
    HasTOpen ctx o ty ->
    AsmSec
        CombTerm
        CApp
        (CtxEl ctx)
        (CtxElEq ctx)
        (CtxElReal ctx)
        (PERDom CombTerm (TTyPER ty))
        (ConstFamEq (CtxEl ctx) (PERDom CombTerm (TTyPER ty)) (PERDomEq CombTerm (TTyPER ty)))
        (ConstFamReal CombTerm (CtxEl ctx) (PERDom CombTerm (TTyPER ty)) (PERDomReal CombTerm (TTyPER ty)))
        (OpenTermGr ctx o ty)
interpOpenSec ctx o ty d = morToConstSec (interpOpenMor ctx o ty d)

-- ---------------------------------------------------------------------------
-- Typed substitutions and the CwF substitution lemma
-- ---------------------------------------------------------------------------

-- | Typed simultaneous substitution @SubOpen delta os gamma@ sending @gamma@ to @delta@.
type SubOpen :: List TTy -> List TOpen -> List TTy -> Type
data SubOpen delta os gamma where
    SubOpenNil :: SubOpen delta [] []
    SubOpenCons ::
        HasTOpen delta u a ->
        SubOpen delta os gamma ->
        SubOpen delta (u : os) (a : gamma)

-- | Look up a typed term inside a 'SubOpen'.
lookupSubOpen ::
    foreach (delta :: List TTy) (os :: List TOpen) (gamma :: List TTy) (x :: Nat) (ty :: TTy) ->
    SubOpen delta os gamma ->
    Lookup gamma x ty ->
    HasTOpen delta (nthTOpen x os) ty
lookupSubOpen _ (_ : _) (_ : _) Zero _ (SubOpenCons du _) LHere = du
lookupSubOpen delta (_ : os) (_ : gamma) (Succ x) ty (SubOpenCons _ rest) (LThere lk) =
    lookupSubOpen delta os gamma x ty rest lk

-- | Syntactic substitution preserves 'HasTOpen'.
substOpenTyped ::
    foreach (delta :: List TTy) (os :: List TOpen) (gamma :: List TTy) (o :: TOpen) (ty :: TTy) ->
    SubOpen delta os gamma ->
    HasTOpen gamma o ty ->
    HasTOpen delta (substOpen os o) ty
substOpenTyped delta os gamma (TOVar x) ty sub (HTOVar _ lk) = lookupSubOpen delta os gamma x ty sub lk
substOpenTyped _ _ _ TOS _ _ (HTOS ia ib ic) = HTOS ia ib ic
substOpenTyped _ _ _ TOK _ _ (HTOK ia ib) = HTOK ia ib
substOpenTyped _ _ _ TOZ TNat _ HTOZ = HTOZ
substOpenTyped _ _ _ TOSucc (TArr TNat TNat) _ HTOSucc = HTOSucc
substOpenTyped _ _ _ TORec _ _ (HTORec ia) = HTORec ia
substOpenTyped delta os gamma (TOApp f e) ty sub (HTOApp ia@(Is a) ib df de) =
    HTOApp ia ib (substOpenTyped delta os gamma f (TArr a ty) sub df) (substOpenTyped delta os gamma e a sub de)

-- | Soundness of 'SubOpen' on 'CtxEnvPER'.
evalSubPER ::
    foreach (delta :: List TTy) (os :: List TOpen) (gamma :: List TTy) (rs1 :: List CombTerm) (rs2 :: List CombTerm) ->
    SubOpen delta os gamma ->
    CtxEnvPER delta rs1 rs2 ->
    CtxEnvPER
        gamma
        (mapOpenToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) rs1 os)
        (mapOpenToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) rs2 os)
evalSubPER _ [] [] _ _ SubOpenNil _ = CtxEnvNil
evalSubPER delta (u : os) (a : gamma) rs1 rs2 (SubOpenCons du rest) env =
    CtxEnvCons (evalOpenPER delta u a rs1 rs2 du env) (evalSubPER delta os gamma rs1 rs2 rest env)

-- | Tracking evidence for a 'SubOpen' context morphism.
type SubTracked :: List TTy -> List TOpen -> List TTy -> CombTerm -> Type
data SubTracked delta os gamma tr where
    MkSubTracked ::
        forall (delta :: List TTy) (os :: List TOpen) (gamma :: List TTy) (tr :: CombTerm).
        ( foreach (rs :: List CombTerm) (rg :: CombTerm) ->
          CtxReal delta rs rg ->
          CtxReal
            gamma
            (mapOpenToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) rs os)
            (CApp tr rg)
        ) ->
        SubTracked delta os gamma tr

-- | Every typed substitution 'SubOpen' is tracked by an @{S, K}@ combinator built with 'forkComb'.
evalSubTrack ::
    foreach (delta :: List TTy) (os :: List TOpen) (gamma :: List TTy) ->
    SubOpen delta os gamma ->
    Exists (SubTracked delta os gamma)
evalSubTrack _ [] [] SubOpenNil =
    MkExists (CComb CK) (MkSubTracked (\_ _ _ -> CtxRealNil))
evalSubTrack delta (u : os) (a : gamma) (SubOpenCons du rest) =
    case evalOpenTrack delta u a du of
        MkExists trU (MkOpenTracked runU) ->
            case evalSubTrack delta os gamma rest of
                MkExists trRest (MkSubTracked runRest) ->
                    case forkComb (CComb CK) (CComb CS) skIsCombinatoryAlgebra trU trRest of
                        Reveal fk Refl ->
                            MkExists
                                fk
                                ( MkSubTracked
                                    ( \rs rg rr ->
                                        CtxRealCons
                                            ( perSatR
                                                (ttyIsPER a)
                                                (forkFstLaw (CComb CK) (CComb CS) skIsCombinatoryAlgebra trU trRest rg)
                                                (perSym (ttyIsPER a) (runU rs rg rr))
                                            )
                                            ( ctxRealSat
                                                gamma
                                                (mapOpenToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) rs os)
                                                (forkSndLaw (CComb CK) (CComb CS) skIsCombinatoryAlgebra trU trRest rg)
                                                (runRest rs rg rr)
                                            )
                                    )
                                )

-- | Graph of the context morphism interpreting @SubOpen delta os gamma@.
type SubOpenGr :: forall (delta :: List TTy) -> List TOpen -> forall (gamma :: List TTy) -> CtxEl delta -> CtxEl gamma -> Type
data SubOpenGr delta os gamma elD elG where
    MkSubOpenGr ::
        forall
            {delta :: List TTy}
            (os :: List TOpen)
            {gamma :: List TTy}
            {rsD :: List CombTerm}
            {pD :: CtxEnvPER delta rsD rsD}
            {rsG :: List CombTerm}
            {pG :: CtxEnvPER gamma rsG rsG}.
        CtxEnvPER
            gamma
            (mapOpenToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) rsD os)
            rsG ->
        SubOpenGr delta os gamma (MkCtxEl rsD pD) (MkCtxEl rsG pG)

-- | Pack a totality witness for 'SubOpenGr'.
mkSubOpenTotal ::
    forall (delta :: List TTy) (os :: List TOpen) (gamma :: List TTy) (rsD :: List CombTerm) (pD :: CtxEnvPER delta rsD rsD).
    foreach (rsG :: List CombTerm) (pG :: CtxEnvPER gamma rsG rsG) ->
    CtxEnvPER
        gamma
        (mapOpenToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) rsD os)
        rsG ->
    Exists (SubOpenGr delta os gamma (MkCtxEl rsD pD))
mkSubOpenTotal rsG pG eqG = MkExists (MkCtxEl rsG pG) (MkSubOpenGr eqG)

-- | Totality helper for 'interpSubMor'.
interpSubTotal ::
    foreach (delta :: List TTy) (os :: List TOpen) (gamma :: List TTy) ->
    SubOpen delta os gamma ->
    foreach (elD :: CtxEl delta) ->
    Exists (SubOpenGr delta os gamma elD)
interpSubTotal delta os gamma sub (MkCtxEl rsD pD) =
    let prG = evalSubPER delta os gamma rsD rsD sub pD
     in mkSubOpenTotal
            (mapOpenToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) rsD os)
            prG
            prG

-- | Functionality helper for 'interpSubMor'.
interpSubFunc ::
    foreach (delta :: List TTy) (os :: List TOpen) (gamma :: List TTy) ->
    SubOpen delta os gamma ->
    foreach (elD1 :: CtxEl delta) (elD2 :: CtxEl delta) (elG1 :: CtxEl gamma) (elG2 :: CtxEl gamma) ->
    CtxElEq delta elD1 elD2 ->
    SubOpenGr delta os gamma elD1 elG1 ->
    SubOpenGr delta os gamma elD2 elG2 ->
    CtxElEq gamma elG1 elG2
interpSubFunc delta os gamma sub (MkCtxEl rsD1 _) (MkCtxEl rsD2 _) (MkCtxEl _ _) (MkCtxEl _ _) (MkCtxElEq eqD) (MkSubOpenGr g1) (MkSubOpenGr g2) =
    let eq12 = evalSubPER delta os gamma rsD1 rsD2 sub eqD
     in MkCtxElEq
            ( ctxEnvTrans
                gamma
                (mapOpenToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) rsD1 os)
                (ctxEnvSym gamma g1)
                ( ctxEnvTrans
                    gamma
                    (mapOpenToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) rsD2 os)
                    eq12
                    g2
                )
            )

-- | Codomain-closure helper for 'interpSubMor'.
interpSubClosedY ::
    foreach (delta :: List TTy) (os :: List TOpen) (gamma :: List TTy) ->
    foreach (elD :: CtxEl delta) (elG1 :: CtxEl gamma) (elG2 :: CtxEl gamma) ->
    CtxElEq gamma elG1 elG2 ->
    SubOpenGr delta os gamma elD elG1 ->
    SubOpenGr delta os gamma elD elG2
interpSubClosedY _ _ gamma (MkCtxEl _ _) (MkCtxEl rsG1 _) (MkCtxEl _ _) (MkCtxElEq eq12) (MkSubOpenGr g1) =
    MkSubOpenGr (ctxEnvTrans gamma rsG1 g1 eq12)

-- | Tracking helper for 'interpSubMor'.
interpSubTrackStep ::
    foreach (delta :: List TTy) (os :: List TOpen) (gamma :: List TTy) (tr :: CombTerm) ->
    SubTracked delta os gamma tr ->
    foreach (elD :: CtxEl delta) (elG :: CtxEl gamma) (rg :: CombTerm) ->
    SubOpenGr delta os gamma elD elG ->
    CtxElReal delta elD rg ->
    CtxElReal gamma elG (CApp tr rg)
interpSubTrackStep _ os gamma _ (MkSubTracked runSub) (MkCtxEl rsD _) (MkCtxEl rsG _) rg (MkSubOpenGr gSub) (MkCtxElReal rrD) =
    MkCtxElReal
        ( ctxRealRespects
            gamma
            (mapOpenToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) rsD os)
            rsG
            gSub
            (runSub rsD rg rrD)
        )

-- | Interpret any typed substitution @SubOpen delta os gamma@ as a tracked context morphism.
interpSubMor ::
    foreach (delta :: List TTy) (os :: List TOpen) (gamma :: List TTy) ->
    SubOpen delta os gamma ->
    AsmMor
        CombTerm
        CApp
        (CtxEl delta)
        (CtxElEq delta)
        (CtxElReal delta)
        (CtxEl gamma)
        (CtxElEq gamma)
        (CtxElReal gamma)
        (SubOpenGr delta os gamma)
interpSubMor delta os gamma sub =
    case evalSubTrack delta os gamma sub of
        MkExists tr trPrf ->
            MkAsmMor
                { morTotal = interpSubTotal delta os gamma sub
                , morFunc = interpSubFunc delta os gamma sub
                , morClosedY = interpSubClosedY delta os gamma
                , morTracked = MkExists tr (MkRelTrackedBy (interpSubTrackStep delta os gamma tr trPrf))
                }

-- | Helper step for 'interpSubstLemma'.
interpSubstStep ::
    foreach (delta :: List TTy) (os :: List TOpen) (gamma :: List TTy) (o :: TOpen) (ty :: TTy) ->
    HasTOpen gamma o ty ->
    foreach (elD :: CtxEl delta) (v1 :: PERDom CombTerm (TTyPER ty)) (v2 :: PERDom CombTerm (TTyPER ty)) ->
    CompRel (SubOpenGr delta os gamma) (OpenTermGr gamma o ty) elD v1 ->
    OpenTermGr delta (substOpen os o) ty elD v2 ->
    PERDomEq CombTerm (TTyPER ty) v1 v2
interpSubstStep delta os gamma o ty d elD v1 v2 (MkCompRel elG subG termG) g2 =
    interpSubstUnwrap delta os gamma o ty d elD elG v1 v2 subG termG g2

-- | Pair-unwrapping helper for 'interpSubstStep'.
interpSubstUnwrap ::
    foreach (delta :: List TTy) (os :: List TOpen) (gamma :: List TTy) (o :: TOpen) (ty :: TTy) ->
    HasTOpen gamma o ty ->
    foreach (elD :: CtxEl delta) (elG :: CtxEl gamma) (v1 :: PERDom CombTerm (TTyPER ty)) (v2 :: PERDom CombTerm (TTyPER ty)) ->
    SubOpenGr delta os gamma elD elG ->
    OpenTermGr gamma o ty elG v1 ->
    OpenTermGr delta (substOpen os o) ty elD v2 ->
    PERDomEq CombTerm (TTyPER ty) v1 v2
interpSubstUnwrap _ os gamma o ty d (MkCtxEl rsD _) (MkCtxEl rsG _) (MkExists _ _) (MkExists _ _) (MkSubOpenGr eqG) (MkOpenTermGr g1) (MkOpenTermGr g2) =
    let pt = ttyIsPER ty
        eqEval =
            evalOpenPER
                gamma
                o
                ty
                (mapOpenToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) rsD os)
                rsG
                d
                eqG
     in case openToCombSubst (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) rsD os o of
            Refl ->
                MkPERDomEq
                    ( perTrans
                        pt
                        (openToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) rsG o)
                        (perSym pt g1)
                        ( perTrans
                            pt
                            (openToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) rsD (substOpen os o))
                            (perSym pt eqEval)
                            g2
                        )
                    )

{- | CwF substitution lemma for open System T morphisms:
@interpSubMor sub ; interpOpenMor d ~ interpOpenMor (substOpenTyped sub d)@.
-}
interpSubstLemma ::
    foreach (delta :: List TTy) (os :: List TOpen) (gamma :: List TTy) (o :: TOpen) (ty :: TTy) ->
    HasTOpen gamma o ty ->
    AsmMorEq
        (CtxEl delta)
        (PERDom CombTerm (TTyPER ty))
        (PERDomEq CombTerm (TTyPER ty))
        (CompRel (SubOpenGr delta os gamma) (OpenTermGr gamma o ty))
        (OpenTermGr delta (substOpen os o) ty)
interpSubstLemma delta os gamma o ty d =
    MkAsmMorEq (interpSubstStep delta os gamma o ty d)

{- | CwF substitution lemma for tracked sections of @ttyFam ty@:
@subSec (interpSubMor sub) (interpOpenSec d) ~ interpOpenSec (substOpenTyped sub d)@.
-}
interpSubstSecLemma ::
    foreach (delta :: List TTy) (os :: List TOpen) (gamma :: List TTy) (o :: TOpen) (ty :: TTy) ->
    HasTOpen gamma o ty ->
    AsmSecEq
        (CtxEl delta)
        (PERDom CombTerm (TTyPER ty))
        (ConstFamEq (CtxEl delta) (PERDom CombTerm (TTyPER ty)) (PERDomEq CombTerm (TTyPER ty)))
        (CompRel (SubOpenGr delta os gamma) (OpenTermGr gamma o ty))
        (OpenTermGr delta (substOpen os o) ty)
interpSubstSecLemma delta os gamma o ty d =
    MkAsmSecEq (\elD v1 v2 c1 g2 -> MkConstFamEq (interpSubstStep delta os gamma o ty d elD v1 v2 c1 g2))

-- ---------------------------------------------------------------------------
-- Semantic beta law for Turner/Curry bracket abstraction (absTO)
-- ---------------------------------------------------------------------------

-- | Semantic beta law for 'absTO' in 'TTyPER': @(absTO o) x ~ o[x/0]@.
interpAbsBeta ::
    foreach (ctx :: List TTy) (a :: TTy) (b :: TTy) (o :: TOpen) (rs1 :: List CombTerm) (rs2 :: List CombTerm) (x1 :: CombTerm) (x2 :: CombTerm) ->
    HasTOpen (a : ctx) o b ->
    CtxEnvPER ctx rs1 rs2 ->
    TTyPER a x1 x2 ->
    TTyPER
        b
        (CApp (openToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) rs1 (absTO o)) x1)
        (openToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) (x2 : rs2) o)
interpAbsBeta _ _ b (TOVar Zero) _ _ x1 _ (HTOVar _ LHere) _ px =
    perSatL (ttyIsPER b) (iCombLaw (CComb CK) skIsCombinatoryAlgebra x1) px
interpAbsBeta ctx _ b (TOVar (Succ n)) rs1 rs2 x1 _ (HTOVar _ (LThere lk)) env _ =
    perSatL
        (ttyIsPER b)
        (caK skIsCombinatoryAlgebra @x1 (nthComb (CComb CK) rs1 n))
        (lookupCtxEnvPER ctx n b rs1 rs2 lk env)
interpAbsBeta ctx a b TOS rs1 rs2 x1 x2 d@(HTOS _ _ _) env px =
    perSatL
        (ttyIsPER b)
        (caK skIsCombinatoryAlgebra @x1 (CComb CS))
        (evalOpenPER (a : ctx) TOS b (x1 : rs1) (x2 : rs2) d (CtxEnvCons px env))
interpAbsBeta ctx a b TOK rs1 rs2 x1 x2 d@(HTOK _ _) env px =
    perSatL
        (ttyIsPER b)
        (caK skIsCombinatoryAlgebra @x1 (CComb CK))
        (evalOpenPER (a : ctx) TOK b (x1 : rs1) (x2 : rs2) d (CtxEnvCons px env))
interpAbsBeta ctx a TNat TOZ rs1 rs2 x1 x2 d@HTOZ env px =
    perSatL
        (ttyIsPER TNat)
        (caK skIsCombinatoryAlgebra @x1 (CComb CK))
        (evalOpenPER (a : ctx) TOZ TNat (x1 : rs1) (x2 : rs2) d (CtxEnvCons px env))
interpAbsBeta ctx a (TArr TNat TNat) TOSucc rs1 rs2 x1 x2 d@HTOSucc env px =
    perSatL
        (ttyIsPER (TArr TNat TNat))
        (caK skIsCombinatoryAlgebra @x1 (lowerToSK (CComb CJ)))
        (evalOpenPER (a : ctx) TOSucc (TArr TNat TNat) (x1 : rs1) (x2 : rs2) d (CtxEnvCons px env))
interpAbsBeta ctx a b TORec rs1 rs2 x1 x2 d@(HTORec _) env px =
    perSatL
        (ttyIsPER b)
        (caK skIsCombinatoryAlgebra @x1 (lowerToSK recMhs))
        (evalOpenPER (a : ctx) TORec b (x1 : rs1) (x2 : rs2) d (CtxEnvCons px env))
interpAbsBeta ctx a b (TOApp f e) rs1 rs2 x1 x2 d@(HTOApp (Is tArg) _ df de) env px =
    case dropZeroTO (TOApp f e) of
        Just o' ->
            case openToCombDropZero (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) x1 rs1 (TOApp f e) o' Refl of
                Refl ->
                    perSatL
                        (ttyIsPER b)
                        (caK skIsCombinatoryAlgebra @x1 (openToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) rs1 o'))
                        (evalOpenPER (a : ctx) (TOApp f e) b (x1 : rs1) (x2 : rs2) d (CtxEnvCons px env))
        Nothing ->
            case e of
                TOVar Zero -> case dropZeroTO f of
                    Just f' ->
                        case openToCombDropZero (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) x1 rs1 f f' Refl of
                            Refl ->
                                case evalOpenPER (a : ctx) f (TArr tArg b) (x1 : rs1) (x2 : rs2) df (CtxEnvCons px env) of
                                    MkTTyPER pf -> case de of
                                        HTOVar _ LHere -> case px of
                                            MkTTyPER pxBody -> MkTTyPER (pf x1 x2 pxBody)
                    Nothing ->
                        interpAbsAppS ctx a tArg b f (TOVar Zero) rs1 rs2 x1 x2 df de env px
                TOVar (Succ n) ->
                    interpAbsAppS ctx a tArg b f (TOVar (Succ n)) rs1 rs2 x1 x2 df de env px
                TOS ->
                    interpAbsAppS ctx a tArg b f TOS rs1 rs2 x1 x2 df de env px
                TOK ->
                    interpAbsAppS ctx a tArg b f TOK rs1 rs2 x1 x2 df de env px
                TOZ ->
                    interpAbsAppS ctx a tArg b f TOZ rs1 rs2 x1 x2 df de env px
                TOSucc ->
                    interpAbsAppS ctx a tArg b f TOSucc rs1 rs2 x1 x2 df de env px
                TORec ->
                    interpAbsAppS ctx a tArg b f TORec rs1 rs2 x1 x2 df de env px
                TOApp e1 e2 ->
                    interpAbsAppS ctx a tArg b f (TOApp e1 e2) rs1 rs2 x1 x2 df de env px

-- | Helper for the @S (absTO f) (absTO e)@ branch of 'interpAbsBeta'.
interpAbsAppS ::
    foreach (ctx :: List TTy) (a :: TTy) (tArg :: TTy) (b :: TTy) (f :: TOpen) (e :: TOpen) (rs1 :: List CombTerm) (rs2 :: List CombTerm) (x1 :: CombTerm) (x2 :: CombTerm) ->
    HasTOpen (a : ctx) f (TArr tArg b) ->
    HasTOpen (a : ctx) e tArg ->
    CtxEnvPER ctx rs1 rs2 ->
    TTyPER a x1 x2 ->
    TTyPER
        b
        ( CApp
            ( CApp
                (CApp (CComb CS) (openToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) rs1 (absTO f)))
                (openToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) rs1 (absTO e))
            )
            x1
        )
        ( CApp
            (openToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) (x2 : rs2) f)
            (openToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) (x2 : rs2) e)
        )
interpAbsAppS ctx a tArg b f e rs1 rs2 x1 x2 df de env px =
    case interpAbsBeta ctx a (TArr tArg b) f rs1 rs2 x1 x2 df env px of
        MkTTyPER pf -> case interpAbsBeta ctx a tArg e rs1 rs2 x1 x2 de env px of
            MkTTyPER pe ->
                perSatL
                    (ttyIsPER b)
                    ( caS
                        skIsCombinatoryAlgebra
                        (openToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) rs1 (absTO f))
                        (openToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) rs1 (absTO e))
                        x1
                    )
                    ( MkTTyPER
                        ( pf
                            (CApp (openToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) rs1 (absTO e)) x1)
                            (openToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) (x2 : rs2) e)
                            pe
                        )
                    )

-- ---------------------------------------------------------------------------
-- Closed System T realizability in TTyPER
-- ---------------------------------------------------------------------------

-- | Every closed System T derivation @HasSysT t ty@ belongs to @TTyPER ty@ under @{S, K}@ compilation.
interpClosedPER ::
    foreach (t :: TTerm) (ty :: TTy) ->
    HasSysT t ty ->
    TTyPER
        ty
        (tToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) t)
        (tToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) t)
interpClosedPER TK (TArr a (TArr b _)) (HTK _ _) =
    evalOpenPER [] TOK (TArr a (TArr b a)) [] [] (HTOK (Is a) (Is b)) CtxEnvNil
interpClosedPER TS (TArr (TArr a (TArr b c)) _) (HTS _ _ _) =
    evalOpenPER [] TOS (TArr (TArr a (TArr b c)) (TArr (TArr a b) (TArr a c))) [] [] (HTOS (Is a) (Is b) (Is c)) CtxEnvNil
interpClosedPER TZ TNat HTZ =
    evalOpenPER [] TOZ TNat [] [] HTOZ CtxEnvNil
interpClosedPER TSucc (TArr TNat TNat) HTSucc =
    evalOpenPER [] TOSucc (TArr TNat TNat) [] [] HTOSucc CtxEnvNil
interpClosedPER TRec (TArr a _) (HTRec _) =
    evalOpenPER [] TORec (TArr a (TArr (TArr TNat (TArr a a)) (TArr TNat a))) [] [] (HTORec (Is a)) CtxEnvNil
interpClosedPER (TApp f e) ty (HTApp (Is a) df de) =
    case interpClosedPER f (TArr a ty) df of
        MkTTyPER pf -> case interpClosedPER e a de of
            MkTTyPER pe ->
                MkTTyPER
                    ( pf
                        (tToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) e)
                        (tToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) e)
                        pe
                    )

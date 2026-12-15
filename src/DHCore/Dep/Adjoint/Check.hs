{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Wall -Werror -Werror=incomplete-patterns #-}

{- | Unified single-pass adjoint mode and graded linearity judgment ('AdjointOk')
and checker ('checkAdjointOk') over Dependent Core 'HasType', composing
"DHCore.Dep.Logical.ModeCheck" ('ModeSideOk') with
"DHCore.Dep.Linear.TypedUsage" ('TypedUsageOk') along the product core mode
theory "DHCore.Dep.Adjoint.Mode".

See Note [Unified adjoint mode and graded usage certification].
-}
module DHCore.Dep.Adjoint.Check (
    -- * Unified adjoint judgment and projections
    AdjointOk (..),
    adjointToHasType,
    adjointToModeSide,
    adjointToModeOk,
    adjointToTypedUsage,
    adjointUsageLen,
    adjointUsageBF,

    -- * Automated checker over HasType
    CheckedAdjointOk (..),
    checkAdjointOk,
    checkAdjointOkClosed,

    -- * Joint soundness guards and strong normalization + linearity certification
    adjointNoFixInLogicalMode,
    adjointNoCoDeclInLogicalMode,
    logicalModeToSystemTSN,
    logicalModeExtToSystemTSN,
    adjointLogicalToSystemTSN,
    adjointLogicalExtToSystemTSN,
    LinearLogicalCertified (..),
    certifyLinearLogical,

    -- * Stratified logical adjoint overlay (Layer 3 NbE + consistency + linearity)
    AdjointLogicalOk (..),
    adjointLogicalToHasType,
    adjointLogicalToModeSide,
    adjointLogicalToStrat,
    adjointLogicalToLogicalMode,
    adjointLogicalToAdjoint,
    adjointLogicalToTypedUsage,
    CheckedAdjointLogicalOk (..),
    checkAdjointLogicalOk,
    checkAdjointLogicalOkClosed,
    adjointNormalize,
    adjointNormalizeRuntime,
    adjointNormalizeNeed,
    adjointCanonicalData,
    adjointCanonicalMatch,
    adjointCanonicalPrim,
    adjointReifyClosed,
    adjointConsistent,
    adjointConsistentApp,
    LinearLogicalNbECertified (..),
    certifyLinearLogicalNbE,
) where

import DHCore.Dep.EraseThm (eraseTerm)
import DHCore.Dep.Hilbert.Substructural (InTier)
import DHCore.Dep.Hilbert.SystemTCompile (
    CompiledSN,
    RecognizedLogicalSysT (..),
    compileSystemTExtSN,
    compileSystemTSN,
    recognizeLogicalSystemT,
    recognizeSystemTExt,
 )
import DHCore.Dep.Linear.Tier (
    LambdaProjection,
    OneLambda,
    checkOneLambda,
    oneLambdaInBCI,
 )
import DHCore.Dep.Linear.TypedUsage (
    CheckedTypedUsage (..),
    TypedUsageOk,
    checkTypedUsage,
    checkTypedUsageClosed,
    typedUsageBF,
    typedUsageLen,
 )
import DHCore.Dep.Linear.Usage (BotFreeCtx, SameLen, UsageCtx)
import DHCore.Dep.Logical.Consistency (logicalConsistent, logicalConsistentApp)
import DHCore.Dep.Logical.ModeCheck (
    ModeCtx,
    ModeOk (..),
    ModeSideOk,
    checkModeSideOk,
    modeOkToHasType,
    noCoDeclInLogicalMode,
    noFixInLogicalMode,
 )
import DHCore.Dep.Logical.ModeFundamental (
    LogicalModeOk (..),
    StratCtxOk (..),
    StratSideOk,
    checkStratSideOk,
    modeCanonicalData,
    modeCanonicalMatch,
    modeCanonicalPrim,
    modeNormalize,
    modeNormalizeNeed,
    modeNormalizeRuntime,
    modeReifyClosed,
 )
import DHCore.Dep.Logical.NbE (
    CanonicalData,
    CanonicalMatch,
    CanonicalPrim,
    LogicalNF,
    NeedNormalizes,
    NormalizesTo,
    RNormalizes,
 )
import DHCore.Dep.Logical.Universe (Level, LogicalWfSig)
import DHCore.Dep.Prim (PrimTy)
import DHCore.Dep.Sig (Con, Decl (MkCoDecl, MkDecl), Lookup, Sig)
import DHCore.Dep.Syntax (Expr (..), Kind, TermMode (..), Ty (..), tConApp)
import DHCore.Dep.Typing (Entry, HasType)
import Data.Kind (Type)
import Data.Logic.Hilbert.Dependent (Tier (TierBCI))
import Data.Nat.Dependent (Nat)
import Data.Void (Void)
import GHC.List (List)

{- Note [Unified adjoint mode and graded usage certification]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'AdjointOk sig g ms m e a delta' pairs three certified witnesses over one
Dependent Core typing derivation:

  1. Core typing: @HasType sig g e a@.
  2. Termination / purity mode discipline: @ModeSideOk sig g ms m e a@
     governed by 'DHCore.Dep.Adjoint.Mode.termModeTheory' (@ModeL >= ModeP@),
     including case-arm binder peeling ('AltArmModeOk', 'AltRArmModeOk',
     'SoloArmModeOk').
  3. Graded resource discipline: @TypedUsageOk sig g e a delta@ governed by
     'DHCore.Dep.Linear.Mult' (@{bot, 0, 1, m, omega}@) and
     'DHCore.Dep.Adjoint.Mode.multModeTheory'.

Composing 'ModeSideOk' and 'TypedUsageOk' directly over 'HasType' preserves
100% API compatibility with the call-by-need linearity proof stack while
providing one single-pass entry point ('checkAdjointOk',
'checkAdjointOkClosed') and joint certification ('certifyLinearLogical')
combining System T strong normalization ('CompiledSN') with strict single-use
erasure ('OneLambda' and @InTier TierBCI@).
-}

-- ---------------------------------------------------------------------------
-- 1. Unified adjoint judgment and projections
-- ---------------------------------------------------------------------------

-- | Unified adjoint termination-mode and graded usage witness over 'HasType'.
type AdjointOk :: Sig -> List Entry -> ModeCtx -> TermMode -> Expr -> Ty -> UsageCtx -> Type
data AdjointOk sig g ms m e a delta where
    MkAdjointOk ::
        HasType sig g e a ->
        ModeSideOk sig g ms m e a ->
        TypedUsageOk sig g e a delta ->
        AdjointOk sig g ms m e a delta

-- | Project the underlying Dependent Core typing derivation.
adjointToHasType :: AdjointOk sig g ms m e a delta -> HasType sig g e a
adjointToHasType (MkAdjointOk ht _ _) = ht

-- | Project the termination-mode side-derivation.
adjointToModeSide :: AdjointOk sig g ms m e a delta -> ModeSideOk sig g ms m e a
adjointToModeSide (MkAdjointOk _ ms _) = ms

-- | Project the certified 'ModeOk' derivation.
adjointToModeOk :: AdjointOk sig g ms m e a delta -> ModeOk sig g ms m e a
adjointToModeOk (MkAdjointOk ht ms _) = MkModeOk ht ms

-- | Project the certified graded usage derivation.
adjointToTypedUsage :: AdjointOk sig g ms m e a delta -> TypedUsageOk sig g e a delta
adjointToTypedUsage (MkAdjointOk _ _ tu) = tu

-- | Context length invariant from the graded usage component.
adjointUsageLen :: AdjointOk sig g ms m e a delta -> SameLen g delta
adjointUsageLen (MkAdjointOk _ _ tu) = typedUsageLen tu

-- | Bottom-free usage context invariant from the graded usage component.
adjointUsageBF :: AdjointOk sig g ms m e a delta -> BotFreeCtx delta
adjointUsageBF (MkAdjointOk _ _ tu) = typedUsageBF tu

-- ---------------------------------------------------------------------------
-- 2. Automated checker over HasType
-- ---------------------------------------------------------------------------

-- | Retained checked adjoint derivation carrying its inferred usage context.
type CheckedAdjointOk :: Sig -> List Entry -> ModeCtx -> TermMode -> Expr -> Ty -> Type
data CheckedAdjointOk sig g ms m e a where
    MkCheckedAdjointOk ::
        foreach (delta :: UsageCtx) ->
        AdjointOk sig g ms m e a delta ->
        CheckedAdjointOk sig g ms m e a

-- | Check both termination mode and graded linearity on a verified 'HasType' derivation.
checkAdjointOk ::
    foreach (sig :: Sig) (g :: List Entry) (ms :: ModeCtx) (m :: TermMode) (e :: Expr) ->
    HasType sig g e a ->
    Maybe (CheckedAdjointOk sig g ms m e a)
checkAdjointOk sig g ms m e ht = case checkModeSideOk sig g ms m e ht of
    Nothing -> Nothing
    Just mside -> case checkTypedUsage sig g e ht of
        Nothing -> Nothing
        Just (CheckedTypedUsage delta tu) -> Just (MkCheckedAdjointOk delta (MkAdjointOk ht mside tu))

-- | Check both termination mode and graded linearity on a closed verified 'HasType' derivation.
checkAdjointOkClosed ::
    foreach (sig :: Sig) (m :: TermMode) (e :: Expr) ->
    HasType sig [] e a ->
    Maybe (AdjointOk sig [] [] m e a [])
checkAdjointOkClosed sig m e ht = case checkModeSideOk sig [] [] m e ht of
    Nothing -> Nothing
    Just mside -> case checkTypedUsageClosed sig e ht of
        Nothing -> Nothing
        Just tu -> Just (MkAdjointOk ht mside tu)

-- ---------------------------------------------------------------------------
-- 3. Joint soundness guards and SN + linearity certification
-- ---------------------------------------------------------------------------

-- | General recursion ('EFix') cannot inhabit logical mode ('ModeL').
adjointNoFixInLogicalMode :: AdjointOk sig g ms ModeL (EFix a b) t delta -> Void
adjointNoFixInLogicalMode d = noFixInLogicalMode (adjointToModeOk d)

-- | Coinductive constructors ('MkCoDecl') cannot inhabit logical mode ('ModeL').
adjointNoCoDeclInLogicalMode ::
    AdjointOk sig g ms ModeL (ECon d j ts ord xs kos es) t delta ->
    Lookup sig d (MkCoDecl ks cs) ->
    Void
adjointNoCoDeclInLogicalMode d = noCoDeclInLogicalMode (adjointToModeOk d)

-- | Bridge a closed 'ModeL' derivation into Layer-1 System T strong normalization ('SNT').
logicalModeToSystemTSN ::
    foreach (sig :: Sig) (e :: Expr) (ty :: Ty) ->
    LogicalWfSig sig ->
    ModeOk sig [] [] ModeL e ty ->
    Maybe (CompiledSN sig e ty)
logicalModeToSystemTSN sig e ty lws dm =
    case recognizeLogicalSystemT sig e ty lws (modeOkToHasType dm) of
        Nothing -> Nothing
        Just (MkRecognizedLogicalSysT dl frag) -> Just (compileSystemTSN sig e ty dl frag)

-- | Bridge a closed derivation into Layer-2 System T strong normalization ('SNT', primitive-recursive 'Nat').
logicalModeExtToSystemTSN ::
    foreach (sig :: Sig) (e :: Expr) (ty :: Ty) ->
    LogicalWfSig sig ->
    ModeOk sig [] [] m e ty ->
    Maybe (CompiledSN sig e ty)
logicalModeExtToSystemTSN sig e ty lws dm =
    case recognizeSystemTExt sig e ty lws (modeOkToHasType dm) of
        Nothing -> Nothing
        Just frag -> Just (compileSystemTExtSN sig e ty (modeOkToHasType dm) frag)

-- | Bridge a closed 'ModeL' adjoint derivation into Layer-1 System T strong normalization.
adjointLogicalToSystemTSN ::
    foreach (sig :: Sig) (e :: Expr) (ty :: Ty) ->
    LogicalWfSig sig ->
    AdjointOk sig [] [] ModeL e ty [] ->
    Maybe (CompiledSN sig e ty)
adjointLogicalToSystemTSN sig e ty lws d =
    logicalModeToSystemTSN sig e ty lws (adjointToModeOk d)

-- | Bridge a closed adjoint derivation into Layer-2 System T strong normalization.
adjointLogicalExtToSystemTSN ::
    foreach (sig :: Sig) (e :: Expr) (ty :: Ty) ->
    LogicalWfSig sig ->
    AdjointOk sig [] [] m e ty [] ->
    Maybe (CompiledSN sig e ty)
adjointLogicalExtToSystemTSN sig e ty lws d =
    logicalModeExtToSystemTSN sig e ty lws (adjointToModeOk d)

{- | Joint certificate proving that a closed logical linear term is both
strongly normalizing in System T ('CompiledSN') and strictly linear
('OneLambda' and @InTier TierBCI@ after erasure).
-}
type LinearLogicalCertified :: Sig -> Expr -> Ty -> Type
data LinearLogicalCertified sig e ty where
    MkLinearLogicalCertified ::
        CompiledSN sig e ty ->
        OneLambda [] e ty [] ->
        InTier TierBCI (LambdaProjection sig e) ->
        LinearLogicalCertified sig e ty

-- | Certify both System T strong normalization and strict 'TierBCI' linearity for a closed 'ModeL' term.
certifyLinearLogical ::
    foreach (sig :: Sig) (e :: Expr) (ty :: Ty) ->
    LogicalWfSig sig ->
    AdjointOk sig [] [] ModeL e ty [] ->
    Maybe (LinearLogicalCertified sig e ty)
certifyLinearLogical sig e ty lws d =
    case adjointLogicalToSystemTSN sig e ty lws d of
        Nothing -> Nothing
        Just sn -> case checkOneLambda (adjointToTypedUsage d) of
            Nothing -> Nothing
            Just oneLam -> Just (MkLinearLogicalCertified sn oneLam (oneLambdaInBCI sig [] e oneLam))

-- ---------------------------------------------------------------------------
-- 4. Stratified logical adjoint overlay (NbE + consistency + linearity)
-- ---------------------------------------------------------------------------

{- | Unified stratified logical-mode and graded usage witness pairing
'HasType', 'ModeSideOk' at 'ModeL', 'StratSideOk', and 'TypedUsageOk'.
-}
type AdjointLogicalOk :: Sig -> List Entry -> ModeCtx -> Level -> Expr -> Ty -> UsageCtx -> Type
data AdjointLogicalOk sig g ms lvl e a delta where
    MkAdjointLogicalOk ::
        HasType sig g e a ->
        ModeSideOk sig g ms ModeL e a ->
        StratSideOk sig g lvl e a ->
        TypedUsageOk sig g e a delta ->
        AdjointLogicalOk sig g ms lvl e a delta

-- | Project the underlying Dependent Core typing derivation.
adjointLogicalToHasType :: AdjointLogicalOk sig g ms lvl e a delta -> HasType sig g e a
adjointLogicalToHasType (MkAdjointLogicalOk ht _ _ _) = ht

-- | Project the 'ModeL' termination-mode side-derivation.
adjointLogicalToModeSide :: AdjointLogicalOk sig g ms lvl e a delta -> ModeSideOk sig g ms ModeL e a
adjointLogicalToModeSide (MkAdjointLogicalOk _ ms _ _) = ms

-- | Project the predicative universe stratification side-derivation.
adjointLogicalToStrat :: AdjointLogicalOk sig g ms lvl e a delta -> StratSideOk sig g lvl e a
adjointLogicalToStrat (MkAdjointLogicalOk _ _ st _) = st

-- | Project the certified 'LogicalModeOk' derivation.
adjointLogicalToLogicalMode :: AdjointLogicalOk sig g ms lvl e a delta -> LogicalModeOk sig g ms lvl e a
adjointLogicalToLogicalMode (MkAdjointLogicalOk ht ms st _) = MkLogicalModeOk ht ms st

-- | Forget universe stratification to obtain 'AdjointOk' at 'ModeL'.
adjointLogicalToAdjoint :: AdjointLogicalOk sig g ms lvl e a delta -> AdjointOk sig g ms ModeL e a delta
adjointLogicalToAdjoint (MkAdjointLogicalOk ht ms _ tu) = MkAdjointOk ht ms tu

-- | Project the certified graded usage derivation.
adjointLogicalToTypedUsage :: AdjointLogicalOk sig g ms lvl e a delta -> TypedUsageOk sig g e a delta
adjointLogicalToTypedUsage (MkAdjointLogicalOk _ _ _ tu) = tu

-- | Retained checked 'AdjointLogicalOk' derivation carrying its inferred usage context.
type CheckedAdjointLogicalOk :: Sig -> List Entry -> ModeCtx -> Level -> Expr -> Ty -> Type
data CheckedAdjointLogicalOk sig g ms lvl e a where
    MkCheckedAdjointLogicalOk ::
        foreach (delta :: UsageCtx) ->
        AdjointLogicalOk sig g ms lvl e a delta ->
        CheckedAdjointLogicalOk sig g ms lvl e a

-- | Check termination mode ('ModeL'), predicative stratification, and graded linearity in one pass.
checkAdjointLogicalOk ::
    foreach (sig :: Sig) (g :: List Entry) (ms :: ModeCtx) (lvl :: Level) (e :: Expr) (a :: Ty) ->
    StratCtxOk sig g ->
    HasType sig g e a ->
    Maybe (CheckedAdjointLogicalOk sig g ms lvl e a)
checkAdjointLogicalOk sig g ms lvl e a ctx ht = case checkModeSideOk sig g ms ModeL e ht of
    Nothing -> Nothing
    Just mside -> case checkStratSideOk sig g ms lvl e a ctx ht mside of
        Nothing -> Nothing
        Just sside -> case checkTypedUsage sig g e ht of
            Nothing -> Nothing
            Just (CheckedTypedUsage delta tu) ->
                Just (MkCheckedAdjointLogicalOk delta (MkAdjointLogicalOk ht mside sside tu))

-- | Check a closed expression for 'ModeL', predicative stratification at @lvl@, and graded linearity.
checkAdjointLogicalOkClosed ::
    foreach (sig :: Sig) (lvl :: Level) (e :: Expr) (a :: Ty) ->
    HasType sig [] e a ->
    Maybe (AdjointLogicalOk sig [] [] lvl e a [])
checkAdjointLogicalOkClosed sig lvl e a ht = case checkModeSideOk sig [] [] ModeL e ht of
    Nothing -> Nothing
    Just mside -> case checkStratSideOk sig [] [] lvl e a StratCtxNil ht mside of
        Nothing -> Nothing
        Just sside -> case checkTypedUsageClosed sig e ht of
            Nothing -> Nothing
            Just tu -> Just (MkAdjointLogicalOk ht mside sside tu)

-- | Weak-head normalization directly from a closed 'AdjointLogicalOk' derivation.
adjointNormalize ::
    forall lvl.
    foreach (sig :: Sig) (e :: Expr) (a :: Ty) ->
    LogicalWfSig sig ->
    AdjointLogicalOk sig [] [] lvl e a [] ->
    NormalizesTo sig e
adjointNormalize sig e a lws d = modeNormalize sig e a lws (adjointLogicalToLogicalMode d)

-- | Call-by-name erased runtime normalization directly from a closed 'AdjointLogicalOk' derivation.
adjointNormalizeRuntime ::
    forall lvl.
    foreach (sig :: Sig) (e :: Expr) (a :: Ty) ->
    LogicalWfSig sig ->
    AdjointLogicalOk sig [] [] lvl e a [] ->
    RNormalizes (eraseTerm e)
adjointNormalizeRuntime sig e a lws d = modeNormalizeRuntime sig e a lws (adjointLogicalToLogicalMode d)

-- | Call-by-need erased runtime normalization directly from a closed 'AdjointLogicalOk' derivation.
adjointNormalizeNeed ::
    forall lvl.
    foreach (sig :: Sig) (e :: Expr) (a :: Ty) ->
    LogicalWfSig sig ->
    AdjointLogicalOk sig [] [] lvl e a [] ->
    NeedNormalizes (eraseTerm e)
adjointNormalizeNeed sig e a lws d = modeNormalizeNeed sig e a lws (adjointLogicalToLogicalMode d)

-- | Canonical constructor value form directly from a closed 'AdjointLogicalOk' derivation.
adjointCanonicalData ::
    forall lvl.
    foreach (sig :: Sig) (d :: Nat) (ks :: List Kind) (cs :: List Con) (ts :: List Ty) (e :: Expr) ->
    LogicalWfSig sig ->
    Lookup sig d (MkDecl ks cs) ->
    AdjointLogicalOk sig [] [] lvl e (tConApp d ts) [] ->
    CanonicalData sig d cs ts e
adjointCanonicalData sig d ks cs ts e lws ld ad =
    modeCanonicalData sig d ks cs ts e lws ld (adjointLogicalToLogicalMode ad)

-- | Canonical matchability value form directly from a closed 'AdjointLogicalOk' derivation.
adjointCanonicalMatch ::
    forall lvl.
    foreach (sig :: Sig) (e :: Expr) ->
    LogicalWfSig sig ->
    AdjointLogicalOk sig [] [] lvl e TMatchability [] ->
    CanonicalMatch sig e
adjointCanonicalMatch sig e lws ad = modeCanonicalMatch sig e lws (adjointLogicalToLogicalMode ad)

-- | Canonical primitive literal value form directly from a closed 'AdjointLogicalOk' derivation.
adjointCanonicalPrim ::
    forall lvl.
    foreach (sig :: Sig) (p :: PrimTy) (e :: Expr) ->
    LogicalWfSig sig ->
    AdjointLogicalOk sig [] [] lvl e (TPrim p) [] ->
    CanonicalPrim sig p e
adjointCanonicalPrim sig p e lws ad = modeCanonicalPrim sig p e lws (adjointLogicalToLogicalMode ad)

-- | Reify a closed 'AdjointLogicalOk' expression to its typed weak-head normal form.
adjointReifyClosed ::
    forall lvl.
    foreach (sig :: Sig) (e :: Expr) (a :: Ty) ->
    LogicalWfSig sig ->
    AdjointLogicalOk sig [] [] lvl e a [] ->
    LogicalNF sig e
adjointReifyClosed sig e a lws ad = modeReifyClosed sig e a lws (adjointLogicalToLogicalMode ad)

-- | Logical consistency directly from a closed 'AdjointLogicalOk' derivation of a nullary empty datatype.
adjointConsistent ::
    forall lvl a.
    foreach (sig :: Sig) (d :: Nat) (e :: Expr) ->
    LogicalWfSig sig ->
    Lookup sig d (MkDecl [] []) ->
    AdjointLogicalOk sig [] [] lvl e (TCon d) [] ->
    a
adjointConsistent sig d e lws ld ad = logicalConsistent sig d e lws ld (adjointLogicalToLogicalMode ad)

-- | Logical consistency directly from a closed 'AdjointLogicalOk' derivation of an applied empty datatype.
adjointConsistentApp ::
    forall lvl a.
    foreach (sig :: Sig) (d :: Nat) (ks :: List Kind) (ts :: List Ty) (e :: Expr) ->
    LogicalWfSig sig ->
    Lookup sig d (MkDecl ks []) ->
    AdjointLogicalOk sig [] [] lvl e (tConApp d ts) [] ->
    a
adjointConsistentApp sig d ks ts e lws ld ad =
    logicalConsistentApp sig d ks ts e lws ld (adjointLogicalToLogicalMode ad)

{- | Joint certificate proving that a closed stratified logical linear term
normalizes via NbE (typed and call-by-need erased) and satisfies strict
single-use linearity ('OneLambda' and @InTier TierBCI@ after erasure),
covering 'L0' and Rank-1 'L1' terms beyond System T.
-}
type LinearLogicalNbECertified :: Sig -> Expr -> Ty -> Type
data LinearLogicalNbECertified sig e ty where
    MkLinearLogicalNbECertified ::
        NormalizesTo sig e ->
        NeedNormalizes (eraseTerm e) ->
        OneLambda [] e ty [] ->
        InTier TierBCI (LambdaProjection sig e) ->
        LinearLogicalNbECertified sig e ty

-- | Certify NbE normalization, call-by-need adequacy, and strict 'TierBCI' linearity for a closed 'AdjointLogicalOk' term.
certifyLinearLogicalNbE ::
    forall lvl.
    foreach (sig :: Sig) (e :: Expr) (ty :: Ty) ->
    LogicalWfSig sig ->
    AdjointLogicalOk sig [] [] lvl e ty [] ->
    Maybe (LinearLogicalNbECertified sig e ty)
certifyLinearLogicalNbE sig e ty lws d =
    case checkOneLambda (adjointLogicalToTypedUsage d) of
        Nothing -> Nothing
        Just oneLam ->
            Just
                ( MkLinearLogicalNbECertified
                    (adjointNormalize sig e ty lws d)
                    (adjointNormalizeNeed sig e ty lws d)
                    oneLam
                    (oneLambdaInBCI sig [] e oneLam)
                )

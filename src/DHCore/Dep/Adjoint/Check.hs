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
) where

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
import DHCore.Dep.Logical.ModeCheck (
    ModeCtx,
    ModeOk (..),
    ModeSideOk,
    checkModeSideOk,
    modeOkToHasType,
    noCoDeclInLogicalMode,
    noFixInLogicalMode,
 )
import DHCore.Dep.Logical.Universe (LogicalWfSig)
import DHCore.Dep.Sig (Decl (MkCoDecl), Lookup, Sig)
import DHCore.Dep.Syntax (Expr (..), TermMode (..), Ty)
import DHCore.Dep.Typing (Entry, HasType)
import Data.Kind (Type)
import Data.Logic.Hilbert.Dependent (Tier (TierBCI))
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

{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Wall -Werror -Werror=incomplete-patterns #-}

{- | Unified Normalization by Evaluation (NbE) fundamental theorem, canonical
forms, and reification running directly over Dependent Core 'HasType' paired
with the adjoint termination-mode overlay 'ModeSideOk' at 'ModeL'
("DHCore.Dep.Logical.ModeCheck") and the predicative universe guard
'StratSideOk' ("DHCore.Dep.Logical.Universe").

This module has zero dependency on the standalone reference presentation
"DHCore.Dep.Logical.Typing". See Note [Stratified logical fragment over ModeSideOk ModeL].
-}
module DHCore.Dep.Logical.ModeFundamental (
    -- * Predicative stratification side-judgment over HasType + ModeSideOk ModeL
    StratCtxOk (..),
    SlotsStratOk (..),
    AltArmStratOk (..),
    AltsStratOk (..),
    AltRArmStratOk (..),
    AltsRStratOk (..),
    LitBranchesStratOk (..),
    StratSideOk (..),

    -- * Unified logical-mode overlay and projections
    LogicalModeOk (..),
    logicalModeToHasType,
    logicalModeToModeSide,
    logicalModeToModeOk,
    logicalModeToStrat,

    -- * Determinacy and regularity of StratSideOk
    stratSideTyEq,
    altArmStratTyEq,
    altRArmStratTyEq,
    isLevelStrat,
    stratRegularity0,
    altArmStratRegularity0,
    altRArmStratRegularity0,

    -- * Automated single-pass checkers over HasType and ModeSideOk ModeL
    checkStratSideOk0,
    checkStratSideOk1,
    checkStratSideOk,
    checkLogicalModeOk,
    checkLogicalModeOkClosed,

    -- * Fundamental theorem, normalization, canonical forms, and reification
    modeFundamentalClosed,
    modeNormalize,
    modeNormalizeRuntime,
    modeNormalizeNeed,
    modeCanonicalData,
    modeCanonicalMatch,
    modeCanonicalPrim,
    modeReifyClosed,
) where

import DHCore.Dep.Adjoint.Mode (notProgGeLogical)
import DHCore.Dep.AppendixC.Determinacy (
    CoEndsEq (..),
    coUnique,
    lookupEntryUnique,
    rcoUnique,
    tyUnique,
 )
import DHCore.Dep.Complete (absurdClosedWith)
import DHCore.Dep.Context (
    AllParts (..),
    CoArrParts (..),
    Insert (..),
    Is (..),
    Is2 (..),
    PiParts (..),
    RCoArrParts (..),
    algKinds,
    allParts,
    applyArgsSplit,
    coArrParts,
    entryAt,
    kindOfD,
    lookupVal,
    piParts,
    rcoArrParts,
    tConSpineConApp,
    typeOfD,
 )
import DHCore.Dep.Eq (eqKind)
import DHCore.Dep.Erase (eraseTy (..), eraseTys (..))
import DHCore.Dep.EraseThm (eraseSteps, eraseTerm (..))
import DHCore.Dep.EraseThm.CallByNeed.Adequacy (needCompleteDirect)
import DHCore.Dep.EraseThm.Step (eraseValue)
import DHCore.Dep.Lemmas (substShiftTy)
import DHCore.Dep.Logical.ModeCheck (
    AltArmModeOk (..),
    AltRArmModeOk (..),
    AltsModeOk (..),
    AltsRModeOk (..),
    LitBranchesModeOk (..),
    ModeCtx,
    ModeOk (..),
    ModeSideOk (..),
    SlotsModeOk (..),
    checkModeSideOk,
    modeSideTyEq,
 )
import DHCore.Dep.Logical.NbE
import DHCore.Dep.Logical.Positivity (LogicalSig)
import DHCore.Dep.Logical.Skeleton (
    CompiledSlotsRes (..),
    DeclBoundSkel (..),
    DeclBoundSkels (..),
    NoTypeVarCtx (..),
    PosCode (..),
    SkelTy (..),
    SlotsCodeMatch (..),
    ValidU (..),
    altRSkel (..),
    coPreservesSkel,
    declBases (..),
    evalCompiledSlots,
    galtSkel (..),
    instOpenSkels (..),
    keepParamList (..),
    lenSig (..),
    logicalKindToValidU,
    primFromTagTag,
    rcoPreservesSkel,
    skel0 (..),
    skelSubstCo,
    skelSubstIdxTy,
    skelSubstIndex,
    skelSubstRCo,
    skelUEnvIndep,
    skelUWith (..),
    skelUWithDropShift,
    skelUsWith (..),
 )
import DHCore.Dep.Logical.Universe (
    Level (..),
    LogicalKArgs (..),
    LogicalKind (..),
    LogicalRuntimeType (..),
    LogicalWfIdxKind (..),
    LogicalWfSig (..),
    checkLogicalKArgs,
    checkLogicalKind0,
    checkLogicalKind1,
    checkLogicalRuntimeType,
    checkLogicalWfIdxKind,
    logicalToHasKind,
    logicalToRuntimeType,
 )
import DHCore.Dep.Meta (kArgsToKind, kindedCanon, lookupUnique)
import DHCore.Dep.Prim (PrimLit (..), PrimTy (..), Signed, litType (..))
import DHCore.Dep.Prim.IntAdd (IntWidth, addMachineInt (..))
import DHCore.Dep.PrimCase (branchAt (..), findLit (..))
import DHCore.Dep.Regularity (
    appCoResult,
    appRCoResult,
    appResult,
    appRetResult,
    appTypeResult,
    lambdaResult,
    lowerFreshTerm,
    openResult,
    retainedResult,
    schemaResult,
    subMultRuntime,
 )
import DHCore.Dep.Rel (relWk)
import DHCore.Dep.Retained (RetFunView (..), lowerFresh, mkRetFun (..), retFunView)
import DHCore.Dep.Roles (LeastRoles (..))
import DHCore.Dep.Sig (
    AlgDecl (..),
    AlgEq (..),
    Con (..),
    Decl (..),
    Eqn (..),
    FieldsOf (..),
    Lookup (..),
    LookupAlg (..),
    RoleTable,
    Sig,
    Slot (..),
    TypeRetKind (..),
    galtTy (..),
    lookupAlgInd,
    lookupAlgParams,
    lookupAlgRigid,
    lookupAlgUnique,
    rolesOf (..),
    slotOrder (..),
 )
import DHCore.Dep.SourceRegularity (closeCoTargetKind)
import DHCore.Dep.Step (
    CastRValue (..),
    Eq2 (..),
    PackedWitness (..),
    Star (..),
    Step (..),
    Value (..),
    applyOrd (..),
 )
import DHCore.Dep.StrictFields (
    ErasedSlot (..),
    FieldsReady (..),
    LazySlot (..),
 )
import DHCore.Dep.Subst (HitM (..), SubstAtM (..))
import DHCore.Dep.Syntax (
    Arg (..),
    Co (..),
    Expr (..),
    Kind (..),
    MatchFlag (..),
    RArg (..),
    RetVis (..),
    TermMode (..),
    Ty (..),
    altTy (..),
    applyArgs (..),
    instCo (..),
    instRCo (..),
    instTm (..),
    instTy (..),
    lowerTy (..),
    reflect (..),
    revTys (..),
    shiftTy (..),
    substParamsD (..),
    tConApp (..),
    termRepl (..),
    tyArgs (..),
    unreflect (..),
 )
import DHCore.Dep.Typing (
    AltsOk,
    AltsOkM (..),
    AltsROk,
    AltsROkM (..),
    CoHas,
    Entry (..),
    HasKind (..),
    HasType,
    HasTypeM (..),
    LitBranches,
    LitBranchesM (..),
    LookupEntry (..),
    PrimFieldReduction (..),
    RCoHas,
    RuntimeType (..),
    SizeSubHas (..),
    SlotsOk,
    SlotsOkM (..),
    WfKind (..),
    WfSig,
 )
import DHCore.Dep.Weaken (runtimeWk)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (absurd)
import GHC.List (List)

{- Note [Stratified logical fragment over ModeSideOk ModeL]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'LogicalModeOk sig g ms lvl e a' composes three orthogonal witnesses over one
Dependent Core expression @e@:

  1. Core typing: @HasType sig g e a@.
  2. Adjoint termination mode: @ModeSideOk sig g ms ModeL e a@
     ("DHCore.Dep.Logical.ModeCheck"), which excludes 'EFix', coinductive
     constructors ('MkCoDecl'), sized-type primitives, and 'ModeP' calls
     while peeling syntactic case-arm binders at ambient mode 'ModeL'.
  3. Predicative universe stratification: @StratSideOk sig g lvl e a@,
     using "DHCore.Dep.Logical.Universe" as the single source of truth for
     'Level' ('L0' / 'L1'), 'LogicalKind', 'LogicalKArgs', and
     'LogicalRuntimeType'.

Running the NbE fundamental theorem ('modeFundamentalClosed') directly over
'LogicalModeOk' removes the active normalization and consistency pipeline's
dependence on the duplicated "DHCore.Dep.Logical.Typing" judgment:

  * Any future universe restriction (such as guarding @Type :: Type@ inside
    the logical fragment) updates "DHCore.Dep.Logical.Universe" once and
    propagates automatically to 'StratSideOk', 'modeNormalize',
    'logicalConsistent', and 'DHCore.Dep.Adjoint.Check'.
  * Unlike legacy 'LogicalHasType', 'StratSideOk' also admits machine integer
    addition ('EIntAdd') via 'SSIntAdd'.
  * Suspended 'ModeP' thunks inside 'ModeL': 'ModeSideOk ModeL' allows a user
    lambda @ELam ModeP@ or @ELamR ModeP@ whose body is checked at 'ModeP' (so
    it may use 'EFix'), while 'MSApp' and 'MSAppR' forbid calling a 'ModeP'
    arrow inside 'ModeL'. Tagging 'SKArr' with 'TermMode' and running
    'modeFundamental' at 'ProgOpaque' interprets @SKArr ModeP@ as an opaque
    WHNF value ('RedThunk', 'R1ArrThunk', 'R1PiThunk') without evaluating its
    body. This matches the right-adjoint suspension of Benton's LNL calculus
    (Benton 1994; Krishnaswami-Pradic-Benton 2015) and the suspended
    programming modality @box_D@ in Dependent Adjoint Logic (Aram Hăvărneanu,
    Adjoint Logic, manuscript, December 2026, Definition 9.6). 'SSLamProg' and
    'SSLamRProg' therefore admit suspended 'ModeP' thunks inside 'ModeL',
    while syntactic 'ModeP'-annotated case arms in 'ECase' and 'ECaseR' are
    peeled through 'AltArmStratOk' and 'AltRArmStratOk' and retagged to
    callable 'ModeL' spine arrows via 'galtSkel' and 'altRSkel'.
-}

-- ---------------------------------------------------------------------------
-- 1. Predicative stratification side-judgment over HasType + ModeSideOk ModeL
-- ---------------------------------------------------------------------------

-- | Stratified typing context witness parallel to @g@ for automated checking.
type StratCtxOk :: Sig -> List Entry -> Type
data StratCtxOk sig g where
    StratCtxNil :: StratCtxOk sig []
    SCType :: StratCtxOk sig g -> StratCtxOk sig (EType KType : g)
    SCTypeIdx :: LogicalWfIdxKind sig g k -> StratCtxOk sig g -> StratCtxOk sig (EType k : g)
    SCTerm :: LogicalRuntimeType sig g lvl a -> StratCtxOk sig g -> StratCtxOk sig (ETerm a : g)
    SCRet :: LogicalKind sig g L0 a KType -> StratCtxOk sig g -> StratCtxOk sig (ERet a : g)
    SCTypeR :: LogicalKind sig g L0 a KType -> StratCtxOk sig g -> StratCtxOk sig (ETypeR a : g)
    SCCoer :: StratCtxOk sig g -> StratCtxOk sig (ECoer t1 t2 : g)
    SCCoerR :: StratCtxOk sig g -> StratCtxOk sig (ECoerR t1 t2 : g)

-- | Stratification witness for constructor argument expressions in 'ECon'.
type SlotsStratOk :: Sig -> List Entry -> List Slot -> List Ty -> List RArg -> List Expr -> List Arg -> Type
data SlotsStratOk sig g slots xs kos es env where
    SSlotsNil :: SlotsStratOk sig g [] [] [] [] env
    SSlotsExIdx ::
        SlotsStratOk sig g slots xs kos es (ArgTy x : env) ->
        SlotsStratOk sig g (SEx (KTy a) : slots) (x : xs) kos es env
    SSlotsEq ::
        SlotsStratOk sig g slots xs kos es (ArgCo ko : env) ->
        SlotsStratOk sig g (SEq (MkEqn l rt) : slots) xs (RANom ko : kos) es env
    SSlotsEqR ::
        SlotsStratOk sig g slots xs kos es env ->
        SlotsStratOk sig g (SEqR (MkEqn l rt) : slots) xs (RARep ko : kos) es env
    SSlotsPrim ::
        StratSideOk sig g L0 e (TPrim p) ->
        SlotsStratOk sig g slots xs kos es env ->
        SlotsStratOk sig g (SPrimField p : slots) xs kos (e : es) env
    SSlotsField ::
        StratSideOk sig g L0 e (substParamsD Zero env f) ->
        SlotsStratOk sig g slots xs kos es (ArgTy (reflect e) : env) ->
        SlotsStratOk sig g (SField mp f : slots) xs kos (e : es) env

{- | Stratification witness for one ordinary 'ECase' arm, peeling syntactic
slot binders aligned with 'AltArmModeOk'.
-}
type AltArmStratOk :: Sig -> List Entry -> List Slot -> Expr -> Ty -> Type
data AltArmStratOk sig g slots alt a where
    AltStratNil ::
        StratSideOk sig g L0 alt r ->
        AltArmStratOk sig g [] alt r
    AltStratEx ::
        LogicalWfIdxKind sig g k' ->
        LogicalKind sig (EType k' : g) L0 b KType ->
        AltArmStratOk sig (EType k' : g) slots body b ->
        AltArmStratOk sig g (SEx k : slots) (ETLam tm k' body) (TAll tm (TTm (EMatch Unmatchable)) k' b)
    AltStratEq ::
        HasKind sig g l' k ->
        HasKind sig g rt' k ->
        LogicalKind sig (ECoer l' rt' : g) L0 b KType ->
        AltArmStratOk sig (ECoer l' rt' : g) slots body b ->
        AltArmStratOk sig g (SEq (MkEqn l rt) : slots) (ECoLam l' rt' body) (TCoArr l' rt' b)
    AltStratEqR ::
        LogicalKind sig (ECoerR l' rt' : g) L0 b KType ->
        AltArmStratOk sig (ECoerR l' rt' : g) slots body b ->
        AltArmStratOk sig g (SEqR (MkEqn l rt) : slots) (ECoLamR l' rt' body) (TCoArrR l' rt' b)
    AltStratPrim ::
        LogicalKind sig g L0 a KType ->
        AltArmStratOk sig (ETerm a : g) slots body b ->
        AltArmStratOk sig g (SPrimField p : slots) (ELam tm mp a body) (TArr tm (TTm (EMatch Unmatchable)) mp a (lowerTy b))
    AltStratField ::
        LogicalKind sig g L0 a KType ->
        AltArmStratOk sig (ETerm a : g) slots body b ->
        AltArmStratOk sig g (SField mp f : slots) (ELam tm mp' a body) (TArr tm (TTm (EMatch Unmatchable)) mp' a (lowerTy b))
    AltStratFieldR ::
        LogicalKind sig g L0 a KType ->
        LogicalKind sig (ERet a : g) L0 b KType ->
        AltArmStratOk sig (ERet a : g) slots body b ->
        AltArmStratOk sig g (SField mp f : slots) (ELamR tm vis mp' a body) (mkRetFun tm vis mp' a b)

-- | Stratification witness for ordinary 'ECase' alternatives.
type AltsStratOk :: Sig -> List Entry -> List Expr -> List Con -> Type
data AltsStratOk sig g alts cs where
    ASNil :: AltsStratOk sig g [] []
    ASCons ::
        AltArmStratOk sig g slots alt armTy ->
        AltsStratOk sig g alts cs ->
        AltsStratOk sig g (alt : alts) (MkCon slots : cs)

{- | Stratification witness for one retained 'ECaseR' arm, peeling field
binders and the refinement coercion aligned with 'AltRArmModeOk'.
-}
type AltRArmStratOk :: Sig -> List Entry -> List Ty -> Expr -> Ty -> Type
data AltRArmStratOk sig g fs alt a where
    AltRStratCo ::
        HasKind sig g l k ->
        HasKind sig g rt k ->
        LogicalKind sig (ECoer l rt : g) L0 b KType ->
        StratSideOk sig (ECoer l rt : g) L0 body b ->
        AltRArmStratOk sig g [] (ECoLam l rt body) (TCoArr l rt b)
    AltRStratField ::
        LogicalKind sig g L0 a KType ->
        LogicalKind sig (ERet a : g) L0 b KType ->
        AltRArmStratOk sig (ERet a : g) fs body b ->
        AltRArmStratOk sig g (f : fs) (ELamR tm vis mp a body) (mkRetFun tm vis mp a b)

-- | Stratification witness for retained 'ECaseR' alternatives.
type AltsRStratOk :: Sig -> List Entry -> List Expr -> List Con -> Type
data AltsRStratOk sig g alts cs where
    ASRNil :: AltsRStratOk sig g [] []
    ASRCons ::
        FieldsOf slots mpis fs ->
        AltRArmStratOk sig g fs alt armTy ->
        AltsRStratOk sig g alts cs ->
        AltsRStratOk sig g (alt : alts) (MkCon slots : cs)

-- | Stratification witness for primitive literal case branches.
type LitBranchesStratOk :: Sig -> List Entry -> Level -> List Expr -> Ty -> Type
data LitBranchesStratOk sig g lvl arms r where
    LSBNil :: LitBranchesStratOk sig g lvl [] r
    LSBCons ::
        StratSideOk sig g lvl arm r ->
        LitBranchesStratOk sig g lvl arms r ->
        LitBranchesStratOk sig g lvl (arm : arms) r

-- | Predicative universe stratification side-judgment over 'HasType' and 'ModeSideOk' at 'ModeL'.
type StratSideOk :: Sig -> List Entry -> Level -> Expr -> Ty -> Type
data StratSideOk sig g lvl e a where
    SSVar ::
        LookupEntry g x (ETerm a) ->
        LogicalRuntimeType sig g lvl a ->
        StratSideOk sig g lvl (EVar x) a
    SSVarR ::
        LookupEntry g x (ERet a) ->
        LogicalKind sig g L0 a KType ->
        StratSideOk sig g L0 (EVar x) a
    SSVarTR ::
        LookupEntry g x (ETypeR a) ->
        LogicalKind sig g L0 a KType ->
        StratSideOk sig g L0 (EVar x) a
    SSMatch :: StratSideOk sig g L0 (EMatch m) TMatchability
    SSMultOne :: StratSideOk sig g L0 EMultOne TMultiplicity
    SSMultMany :: StratSideOk sig g L0 EMultMany TMultiplicity
    SSMultMul ::
        StratSideOk sig g L0 p TMultiplicity ->
        StratSideOk sig g L0 q TMultiplicity ->
        StratSideOk sig g L0 (EMultMul p q) TMultiplicity
    SSIntAdd ::
        StratSideOk sig g L0 a (TPrim PInt) ->
        StratSideOk sig g L0 b (TPrim PInt) ->
        StratSideOk sig g L0 (EIntAdd w a b) (TPrim PInt)
    SSLit :: StratSideOk sig g L0 (ELit l) (TPrim (litType l))
    SSLam ::
        LogicalKind sig g L0 a KType ->
        StratSideOk sig (ETerm a : g) lvl body b ->
        StratSideOk sig g lvl (ELam ModeL mp a body) (TArr ModeL (TTm (EMatch Unmatchable)) mp a (lowerTy b))
    SSLamProg ::
        LogicalKind sig g L0 a KType ->
        LogicalRuntimeType sig (ETerm a : g) lvl b ->
        HasType sig (ETerm a : g) body b ->
        StratSideOk sig g lvl (ELam ModeP mp a body) (TArr ModeP (TTm (EMatch Unmatchable)) mp a (lowerTy b))
    SSLamR ::
        LogicalKind sig g L0 a KType ->
        LogicalKind sig (ERet a : g) lvl b KType ->
        StratSideOk sig (ERet a : g) lvl body b ->
        StratSideOk sig g lvl (ELamR ModeL vis mp a body) (mkRetFun ModeL vis mp a b)
    SSLamRProg ::
        LogicalKind sig g L0 a KType ->
        LogicalKind sig (ERet a : g) lvl b KType ->
        HasType sig (ERet a : g) body b ->
        StratSideOk sig g lvl (ELamR ModeP vis mp a body) (mkRetFun ModeP vis mp a b)
    SSApp ::
        StratSideOk sig g lvl f (TArr tm mf mp a b) ->
        StratSideOk sig g L0 arg a ->
        StratSideOk sig g lvl (EApp f arg) b
    SSAppR ::
        StratSideOk sig g lvl f (TPi tm vis mp a b) ->
        StratSideOk sig g L0 arg a ->
        StratSideOk sig g lvl (EApp f arg) (instTm b arg)
    SSTLamIdx ::
        LogicalWfIdxKind sig g k ->
        LogicalKind sig (EType k : g) lvl b KType ->
        StratSideOk sig (EType k : g) lvl body b ->
        StratSideOk sig g lvl (ETLam ModeL k body) (TAll ModeL (TTm (EMatch Unmatchable)) k b)
    SSTAppIdx ::
        StratSideOk sig g lvl f (TAll tm mf (KTy a) b) ->
        StratSideOk sig g lvl (ETApp f t) (instTy b t)
    SSTLamType ::
        LogicalKind sig (EType KType : g) L1 b KType ->
        StratSideOk sig (EType KType : g) L1 body b ->
        StratSideOk sig g L1 (ETLam ModeL KType body) (TAll ModeL (TTm (EMatch Unmatchable)) KType b)
    SSTAppType ::
        StratSideOk sig g L1 f (TAll tm mf KType b) ->
        LogicalKind sig g L0 t KType ->
        StratSideOk sig g L1 (ETApp f t) (instTy b t)
    SSCoLam ::
        HasKind sig g t1 k ->
        HasKind sig g t2 k ->
        LogicalKind sig (ECoer t1 t2 : g) lvl b KType ->
        StratSideOk sig (ECoer t1 t2 : g) lvl body b ->
        StratSideOk sig g lvl (ECoLam t1 t2 body) (TCoArr t1 t2 b)
    SSCoLamR ::
        LogicalKind sig (ECoerR t1 t2 : g) lvl b KType ->
        StratSideOk sig (ECoerR t1 t2 : g) lvl body b ->
        StratSideOk sig g lvl (ECoLamR t1 t2 body) (TCoArrR t1 t2 b)
    SSCoApp ::
        StratSideOk sig g lvl f (TCoArr t1 t2 b) ->
        StratSideOk sig g lvl (ECoApp f co) (instCo b co)
    SSCoAppR ::
        StratSideOk sig g lvl f (TCoArrR t1 t2 b) ->
        StratSideOk sig g lvl (ECoAppR f rco) (instRCo b rco)
    SSCastPrim ::
        CoHas sig g co t (TPrim p) ->
        StratSideOk sig g L0 e t ->
        StratSideOk sig g L0 (ECast e co) (TPrim p)
    SSCast ::
        CoHas sig g co t1 t2 ->
        LogicalKind sig g L0 t2 KType ->
        StratSideOk sig g L0 e t1 ->
        StratSideOk sig g L0 (ECast e co) t2
    SSCastRPrim ::
        RCoHas sig g rco t (TPrim p) ->
        StratSideOk sig g L0 e t ->
        StratSideOk sig g L0 (ECastR e rco) (TPrim p)
    SSCastR ::
        RCoHas sig g rco t1 t2 ->
        LogicalKind sig g L0 t2 KType ->
        StratSideOk sig g L0 e t1 ->
        StratSideOk sig g L0 (ECastR e rco) t2
    SSCon ::
        Lookup sig d (MkDecl ks cs) ->
        Lookup cs i (MkCon slots) ->
        LogicalKArgs sig g ts ks [] ->
        SlotsStratOk sig g slots xs kos es (tyArgs (revTys ts)) ->
        StratSideOk sig g L0 (ECon d i ts (slotOrder slots) xs kos es) (tConApp d ts)
    SSCaseMatch ::
        StratSideOk sig g L0 e TMatchability ->
        LogicalRuntimeType sig g lvl r ->
        StratSideOk sig g lvl dm r ->
        StratSideOk sig g lvl du r ->
        StratSideOk sig g lvl (ECaseMatch e r dm du) r
    SSCaseLit ::
        StratSideOk sig g L0 e (TPrim p) ->
        LogicalRuntimeType sig g lvl r ->
        LitBranchesStratOk sig (ETerm (TPrim p) : g) lvl arms (shiftTy Zero r) ->
        StratSideOk sig (ETerm (TPrim p) : g) lvl def (shiftTy Zero r) ->
        StratSideOk sig g lvl (ECaseLit e r ks arms def) r
    SSCase ::
        forall sig g d ts q e r alts ks cs.
        Is ts ->
        StratSideOk sig g L0 e (tConApp d ts) ->
        Lookup sig d (MkDecl ks cs) ->
        LogicalKArgs sig g ts ks [] ->
        LogicalRuntimeType sig g L0 r ->
        AltsStratOk sig g alts cs ->
        StratSideOk sig g L0 (ECase q e r alts) r
    SSCaseR ::
        forall sig g d ts q i e co r alts ks cs.
        Is ts ->
        StratSideOk sig g L0 e (tConApp d ts) ->
        Lookup sig d (MkDecl ks cs) ->
        LogicalKArgs sig g ts ks [] ->
        LogicalKind sig g L0 r KType ->
        AltsRStratOk sig g alts cs ->
        StratSideOk sig g L0 (ECaseR q i e co r alts) r
    SSLet ::
        LogicalKind sig g lvl1 a KType ->
        StratSideOk sig g lvl1 e a ->
        StratSideOk sig (ETerm a : g) lvl2 body r ->
        StratSideOk sig g lvl2 (ELet mp a e body) (lowerTy r)
    SSAbsurd ::
        LogicalKind sig g lvl r KType ->
        StratSideOk sig g lvl (EAbsurd r co) r
    SS0To1 ::
        StratSideOk sig g L0 e a ->
        StratSideOk sig g L1 e a

-- ---------------------------------------------------------------------------
-- 2. Unified logical-mode overlay and projections
-- ---------------------------------------------------------------------------

-- | Unified stratified logical-mode overlay pairing 'HasType', 'ModeSideOk' at 'ModeL', and 'StratSideOk'.
type LogicalModeOk :: Sig -> List Entry -> ModeCtx -> Level -> Expr -> Ty -> Type
data LogicalModeOk sig g ms lvl e a where
    MkLogicalModeOk ::
        HasType sig g e a ->
        ModeSideOk sig g ms ModeL e a ->
        StratSideOk sig g lvl e a ->
        LogicalModeOk sig g ms lvl e a

-- | Project the underlying Dependent Core typing derivation.
logicalModeToHasType :: LogicalModeOk sig g ms lvl e a -> HasType sig g e a
logicalModeToHasType (MkLogicalModeOk ht _ _) = ht

-- | Project the 'ModeL' termination-mode side-derivation.
logicalModeToModeSide :: LogicalModeOk sig g ms lvl e a -> ModeSideOk sig g ms ModeL e a
logicalModeToModeSide (MkLogicalModeOk _ ms _) = ms

-- | Project the certified 'ModeOk' derivation at 'ModeL'.
logicalModeToModeOk :: LogicalModeOk sig g ms lvl e a -> ModeOk sig g ms ModeL e a
logicalModeToModeOk (MkLogicalModeOk ht ms _) = MkModeOk ht ms

-- | Project the predicative universe stratification side-derivation.
logicalModeToStrat :: LogicalModeOk sig g ms lvl e a -> StratSideOk sig g lvl e a
logicalModeToStrat (MkLogicalModeOk _ _ st) = st

-- ---------------------------------------------------------------------------
-- 3. Determinacy, level reflection, and L0 regularity
-- ---------------------------------------------------------------------------

-- | Extract the retained position index of a list 'Lookup' witness.
lookupIdx :: Lookup xs i x -> Is i
lookupIdx LHere = Is Zero
lookupIdx (LThere l) = case lookupIdx l of Is n -> Is (Succ n)

-- | Extract the retained declaration index of a 'LookupAlg' witness.
lookupAlgIdx :: LookupAlg sig d ks cs -> Is d
lookupAlgIdx (LookupAlg ld _) = lookupIdx ld

-- | Uniqueness of 'FieldsOf' for a given constructor slot telescope.
fieldsOfUnique :: FieldsOf slots mpis1 fs1 -> FieldsOf slots mpis2 fs2 -> Eq2 mpis1 mpis2 fs1 fs2
fieldsOfUnique FieldsOfNil FieldsOfNil = Eq2 Refl Refl
fieldsOfUnique (FieldsOfCons r1) (FieldsOfCons r2) = case fieldsOfUnique r1 r2 of
    Eq2 Refl Refl -> Eq2 Refl Refl

-- | Injectivity of 'tConApp' in both declaration index and type argument list.
tConAppInj2 ::
    foreach (d1 :: Nat) (ts1 :: List Ty) (d2 :: Nat) (ts2 :: List Ty) ->
    tConApp d1 ts1 :~: tConApp d2 ts2 ->
    Eq2 d1 d2 ts1 ts2
tConAppInj2 d1 ts1 d2 ts2 eq = case tConSpineConApp d1 ts1 of
    Refl -> case tConSpineConApp d2 ts2 of
        Refl -> case eq of Refl -> Eq2 Refl Refl

-- | Unconditional type determinacy between 'HasType' and 'StratSideOk'.
stratSideTyEq :: HasType sig g e a1 -> StratSideOk sig g lvl e a2 -> a1 :~: a2
stratSideTyEq ht s = case s of
    SSVar l2 _ -> case ht of
        TyVar l1 -> case lookupEntryUnique l1 l2 of Refl -> Refl
        TyVarR l1 -> case lookupEntryUnique l1 l2 of {}
        TyVarTR l1 -> case lookupEntryUnique l1 l2 of {}
    SSVarR l2 _ -> case ht of
        TyVar l1 -> case lookupEntryUnique l1 l2 of {}
        TyVarR l1 -> case lookupEntryUnique l1 l2 of Refl -> Refl
        TyVarTR l1 -> case lookupEntryUnique l1 l2 of {}
    SSVarTR l2 _ -> case ht of
        TyVar l1 -> case lookupEntryUnique l1 l2 of {}
        TyVarR l1 -> case lookupEntryUnique l1 l2 of {}
        TyVarTR l1 -> case lookupEntryUnique l1 l2 of Refl -> Refl
    SSMatch -> case ht of TyMatch -> Refl
    SSMultOne -> case ht of TyMultOne -> Refl
    SSMultMany -> case ht of TyMultMany -> Refl
    SSMultMul _ _ -> case ht of TyMultMul _ _ -> Refl
    SSIntAdd _ _ -> case ht of TyIntAdd _ _ -> Refl
    SSLit -> case ht of TyLit -> Refl
    SSLam _ sb2 -> case ht of
        TyLam _ _ db1 _ -> case stratSideTyEq db1 sb2 of Refl -> Refl
    SSLamProg _ _ db2 -> case ht of
        TyLam _ _ db1 _ -> case tyUnique db1 db2 of Refl -> Refl
    SSLamR _ _ sb2 -> case ht of
        TyLamR _ _ _ db1 -> case stratSideTyEq db1 sb2 of Refl -> Refl
    SSLamRProg _ _ db2 -> case ht of
        TyLamR _ _ _ db1 -> case tyUnique db1 db2 of Refl -> Refl
    SSApp sf2 _ -> case ht of
        TyApp df1 _ -> case stratSideTyEq df1 sf2 of Refl -> Refl
        TyAppR df1 _ -> case stratSideTyEq df1 sf2 of {}
    SSAppR sf2 _ -> case ht of
        TyApp df1 _ -> case stratSideTyEq df1 sf2 of {}
        TyAppR df1 _ -> case stratSideTyEq df1 sf2 of Refl -> Refl
    SSTLamIdx _ _ sb2 -> case ht of
        TyTLam _ _ db1 -> case stratSideTyEq db1 sb2 of Refl -> Refl
    SSTAppIdx sf2 -> case ht of
        TyTApp df1 _ -> case stratSideTyEq df1 sf2 of Refl -> Refl
    SSTLamType _ sb2 -> case ht of
        TyTLam _ _ db1 -> case stratSideTyEq db1 sb2 of Refl -> Refl
    SSTAppType sf2 _ -> case ht of
        TyTApp df1 _ -> case stratSideTyEq df1 sf2 of Refl -> Refl
    SSCoLam _ _ _ sb2 -> case ht of
        TyCoLam _ _ _ db1 -> case stratSideTyEq db1 sb2 of Refl -> Refl
    SSCoLamR _ sb2 -> case ht of
        TyCoLamR _ _ _ db1 -> case stratSideTyEq db1 sb2 of Refl -> Refl
    SSCoApp sf2 -> case ht of
        TyCoApp df1 _ -> case stratSideTyEq df1 sf2 of Refl -> Refl
    SSCoAppR sf2 -> case ht of
        TyCoAppR df1 _ -> case stratSideTyEq df1 sf2 of Refl -> Refl
    SSCastPrim co2 _ -> case ht of
        TyCast _ co1 _ -> case coUnique co1 co2 of CoEndsEq _ eq -> eq
        TyCastPrim _ co1 -> case coUnique co1 co2 of CoEndsEq _ eq -> eq
        TyCastSolo _ co1 _ -> case coUnique co1 co2 of CoEndsEq _ eq -> eq
    SSCast co2 _ _ -> case ht of
        TyCast _ co1 _ -> case coUnique co1 co2 of CoEndsEq _ eq -> eq
        TyCastPrim _ co1 -> case coUnique co1 co2 of CoEndsEq _ eq -> eq
        TyCastSolo _ co1 _ -> case coUnique co1 co2 of CoEndsEq _ eq -> eq
    SSCastRPrim rco2 _ -> case ht of
        TyCastR _ rco1 _ -> case rcoUnique rco1 rco2 of CoEndsEq _ eq -> eq
        TyCastRPrim _ rco1 -> case rcoUnique rco1 rco2 of CoEndsEq _ eq -> eq
        TyCastRSolo _ rco1 _ -> case rcoUnique rco1 rco2 of CoEndsEq _ eq -> eq
    SSCastR rco2 _ _ -> case ht of
        TyCastR _ rco1 _ -> case rcoUnique rco1 rco2 of CoEndsEq _ eq -> eq
        TyCastRPrim _ rco1 -> case rcoUnique rco1 rco2 of CoEndsEq _ eq -> eq
        TyCastRSolo _ rco1 _ -> case rcoUnique rco1 rco2 of CoEndsEq _ eq -> eq
    SSCon _ _ _ _ -> case ht of TyCon _ _ _ _ -> Refl
    SSCaseMatch _ _ _ _ -> case ht of TyCaseMatch _ _ _ _ -> Refl
    SSCaseLit _ _ _ _ -> case ht of TyCaseLit _ _ _ _ _ -> Refl
    SSCase _ _ _ _ _ _ -> case ht of TyCase _ _ _ _ _ _ -> Refl
    SSCaseR _ _ _ _ _ _ -> case ht of TyCaseR _ _ _ _ _ _ _ _ -> Refl
    SSLet _ _ sb2 -> case ht of
        TyLet _ _ _ db1 _ _ -> case stratSideTyEq db1 sb2 of Refl -> Refl
    SSAbsurd _ -> case ht of TyAbsurd _ _ _ -> Refl
    SS0To1 s0 -> stratSideTyEq ht s0

-- | Unconditional type determinacy between 'HasType' and 'AltArmStratOk'.
altArmStratTyEq :: HasType sig g alt a1 -> AltArmStratOk sig g slots alt a2 -> a1 :~: a2
altArmStratTyEq ht s = case s of
    AltStratNil s0 -> stratSideTyEq ht s0
    AltStratEx _ _ rest -> case ht of TyTLam _ _ db -> case altArmStratTyEq db rest of Refl -> Refl
    AltStratEq _ _ _ rest -> case ht of TyCoLam _ _ _ db -> case altArmStratTyEq db rest of Refl -> Refl
    AltStratEqR _ rest -> case ht of TyCoLamR _ _ _ db -> case altArmStratTyEq db rest of Refl -> Refl
    AltStratPrim _ rest -> case ht of TyLam _ _ db _ -> case altArmStratTyEq db rest of Refl -> Refl
    AltStratField _ rest -> case ht of TyLam _ _ db _ -> case altArmStratTyEq db rest of Refl -> Refl
    AltStratFieldR _ _ rest -> case ht of TyLamR _ _ _ db -> case altArmStratTyEq db rest of Refl -> Refl

-- | Unconditional type determinacy between 'HasType' and 'AltRArmStratOk'.
altRArmStratTyEq :: HasType sig g alt a1 -> AltRArmStratOk sig g fs alt a2 -> a1 :~: a2
altRArmStratTyEq ht s = case s of
    AltRStratCo _ _ _ sb -> case ht of TyCoLam _ _ _ db -> case stratSideTyEq db sb of Refl -> Refl
    AltRStratField _ _ rest -> case ht of TyLamR _ _ _ db -> case altRArmStratTyEq db rest of Refl -> Refl

-- | Reflect the universe level @lvl@ of a 'StratSideOk' derivation.
isLevelStrat :: StratSideOk sig g lvl e a -> Is lvl
isLevelStrat (SSVar _ lrt) = isLevelRT lrt
isLevelStrat (SSVarR _ _) = Is L0
isLevelStrat (SSVarTR _ _) = Is L0
isLevelStrat SSMatch = Is L0
isLevelStrat SSMultOne = Is L0
isLevelStrat SSMultMany = Is L0
isLevelStrat (SSMultMul _ _) = Is L0
isLevelStrat (SSIntAdd _ _) = Is L0
isLevelStrat SSLit = Is L0
isLevelStrat (SSLam _ sb) = isLevelStrat sb
isLevelStrat (SSLamProg _ lrtB _) = isLevelRT lrtB
isLevelStrat (SSLamR _ kb _) = isLevel kb
isLevelStrat (SSLamRProg _ kb _) = isLevel kb
isLevelStrat (SSApp sf _) = isLevelStrat sf
isLevelStrat (SSAppR sf _) = isLevelStrat sf
isLevelStrat (SSTLamIdx _ kb _) = isLevel kb
isLevelStrat (SSTAppIdx sf) = isLevelStrat sf
isLevelStrat (SSTLamType _ _) = Is L1
isLevelStrat (SSTAppType _ _) = Is L1
isLevelStrat (SSCoLam _ _ kb _) = isLevel kb
isLevelStrat (SSCoLamR kb _) = isLevel kb
isLevelStrat (SSCoApp sf) = isLevelStrat sf
isLevelStrat (SSCoAppR sf) = isLevelStrat sf
isLevelStrat (SSCastPrim _ _) = Is L0
isLevelStrat (SSCast _ _ _) = Is L0
isLevelStrat (SSCastRPrim _ _) = Is L0
isLevelStrat (SSCastR _ _ _) = Is L0
isLevelStrat (SSCon _ _ _ _) = Is L0
isLevelStrat (SSCaseMatch _ lrt _ _) = isLevelRT lrt
isLevelStrat (SSCaseLit _ lrt _ _) = isLevelRT lrt
isLevelStrat (SSCase _ _ _ _ _ _) = Is L0
isLevelStrat (SSCaseR _ _ _ _ _ _) = Is L0
isLevelStrat (SSLet _ _ sb) = isLevelStrat sb
isLevelStrat (SSAbsurd kr) = isLevel kr
isLevelStrat (SS0To1 _) = Is L1

-- | Regularity for 'L0' derivations of 'HasType' + 'StratSideOk'.
stratRegularity0 ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) (a :: Ty) ->
    HasType sig g e a ->
    StratSideOk sig g L0 e a ->
    LogicalRuntimeType sig g L0 a
stratRegularity0 _ _ _ _ _ (SSVar _ lrt) = lrt
stratRegularity0 _ _ _ _ _ (SSVarR _ ka) = LLiftedResult ka
stratRegularity0 _ _ _ _ _ (SSVarTR _ ka) = LLiftedResult ka
stratRegularity0 _ _ _ _ _ SSMatch = LLiftedResult LKMatchability
stratRegularity0 _ _ _ _ _ SSMultOne = LLiftedResult LKMultiplicity
stratRegularity0 _ _ _ _ _ SSMultMany = LLiftedResult LKMultiplicity
stratRegularity0 _ _ _ _ _ (SSMultMul _ _) = LLiftedResult LKMultiplicity
stratRegularity0 _ _ _ _ _ (SSIntAdd _ _) = LPrimitiveResult
stratRegularity0 _ _ _ _ _ SSLit = LPrimitiveResult
stratRegularity0 sig g (ELam ModeL _ a body) _ (TyLam kmp kaH db fr) (SSLam ka sb) =
    case stratSideTyEq db sb of
        Refl -> case typeOfD sig (ETerm a : g) body db of
            Is b -> case lowerFreshLogicalRuntime sig g a b kaH fr (stratRegularity0 sig (ETerm a : g) body b db sb) of
                LLiftedResult lb -> LLiftedResult (LKArr (KTm TyMatch Refl) kmp ka lb)
                LPrimitiveResult -> LLiftedResult (LKArrPrim (KTm TyMatch Refl) kmp ka)
stratRegularity0 sig g (ELam ModeP _ a body) _ (TyLam kmp kaH db1 fr) (SSLamProg ka lrtB db2) =
    case tyUnique db1 db2 of
        Refl -> case typeOfD sig (ETerm a : g) body db1 of
            Is b -> case lowerFreshLogicalRuntime sig g a b kaH fr lrtB of
                LLiftedResult lb -> LLiftedResult (LKArr (KTm TyMatch Refl) kmp ka lb)
                LPrimitiveResult -> LLiftedResult (LKArrPrim (KTm TyMatch Refl) kmp ka)
stratRegularity0 sig g (ELamR ModeL vis mp a body) _ (TyLamR kmp kaH _ db) (SSLamR ka kb sb) =
    case stratSideTyEq db sb of
        Refl -> case typeOfD sig (ERet a : g) body db of
            Is b -> case retFunView ModeL vis mp a b of
                RequiredUnused fr ->
                    LLiftedResult (LKArr (KTm TyMatch Refl) kmp ka (lowerFreshLogicalRetKind sig g a b kaH fr kb))
                KeptRetained ->
                    LLiftedResult (LKPi Refl kmp ka kb)
stratRegularity0 sig g (ELamR ModeP vis mp a body) _ (TyLamR kmp kaH _ db1) (SSLamRProg ka kb db2) =
    case tyUnique db1 db2 of
        Refl -> case typeOfD sig (ERet a : g) body db1 of
            Is b -> case retFunView ModeP vis mp a b of
                RequiredUnused fr ->
                    LLiftedResult (LKArr (KTm TyMatch Refl) kmp ka (lowerFreshLogicalRetKind sig g a b kaH fr kb))
                KeptRetained ->
                    LLiftedResult (LKPi Refl kmp ka kb)
stratRegularity0 sig g (EApp f _) _ (TyApp df _) (SSApp sf _) =
    case stratSideTyEq df sf of
        Refl -> case typeOfD sig g f df of
            Is (TArr tm mf mp a b) -> case stratRegularity0 sig g f (TArr tm mf mp a b) df sf of
                LLiftedResult kFun -> case kFun of
                    LKArr _ _ _ kb -> LLiftedResult kb
                    LKArrPrim _ _ _ -> LPrimitiveResult
                    LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
stratRegularity0 _ _ _ _ (TyApp df _) (SSAppR sf _) = case stratSideTyEq df sf of {}
stratRegularity0 _ _ _ _ (TyAppR df _) (SSApp sf _) = case stratSideTyEq df sf of {}
stratRegularity0 sig g (EApp f u) _ (TyAppR df du) (SSAppR sf _) =
    case stratSideTyEq df sf of
        Refl -> case typeOfD sig g f df of
            Is (TPi tm vis mp a b) -> case stratRegularity0 sig g f (TPi tm vis mp a b) df sf of
                LLiftedResult kFun -> case kFun of
                    LKPi _ _ _ kb ->
                        LLiftedResult
                            ( logicalKindSubst
                                sig
                                Zero
                                (ERet a : g)
                                g
                                (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))))
                                u
                                b
                                (SZ (Is (ERet a)) (HitRet (Is u) du))
                                LTHRet
                                kb
                            )
                    LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
stratRegularity0 _ _ (ETLam ModeL _ _) _ (TyTLam _ _ db) (SSTLamIdx lwik kb sb) =
    case stratSideTyEq db sb of
        Refl -> LLiftedResult (LKAllIdx (KTm TyMatch Refl) lwik kb)
stratRegularity0 sig g (ETApp f t) _ (TyTApp df kt) (SSTAppIdx sf) =
    case stratSideTyEq df sf of
        Refl -> case typeOfD sig g f df of
            Is (TAll tm mf (KTy ka) b) -> case stratRegularity0 sig g f (TAll tm mf (KTy ka) b) df sf of
                LLiftedResult kFun -> case kFun of
                    LKAllIdx _ _ kb -> case kindedCanon t kt of
                        Refl ->
                            LLiftedResult
                                ( logicalKindSubst
                                    sig
                                    Zero
                                    (EType (KTy ka) : g)
                                    g
                                    (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))))
                                    (unreflect t)
                                    b
                                    (SZ (Is (EType (KTy ka))) (HitType (Is t) kt))
                                    LTHIdx
                                    kb
                                )
                    LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
stratRegularity0 _ _ (ECoLam _ _ _) _ (TyCoLam _ _ _ db) (SSCoLam k1 k2 kb sb) =
    case stratSideTyEq db sb of
        Refl -> LLiftedResult (LKCoArr k1 k2 kb)
stratRegularity0 _ _ (ECoLamR _ _ _) _ (TyCoLamR k1 k2 _ db) (SSCoLamR kb sb) =
    case stratSideTyEq db sb of
        Refl -> LLiftedResult (LKCoArrR k1 k2 kb)
stratRegularity0 sig g (ECoApp f co) _ (TyCoApp df hco) (SSCoApp sf) =
    case stratSideTyEq df sf of
        Refl -> case typeOfD sig g f df of
            Is (TCoArr t1 t2 b) -> case stratRegularity0 sig g f (TCoArr t1 t2 b) df sf of
                LLiftedResult kFun -> case kFun of
                    LKCoArr _ _ kb ->
                        LLiftedResult
                            ( logicalKindSubst
                                sig
                                Zero
                                (ECoer t1 t2 : g)
                                g
                                (RANom co)
                                (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))
                                b
                                (SZ (Is (ECoer t1 t2)) (HitCoer (Is co) hco))
                                LTHCoer
                                kb
                            )
                    LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
stratRegularity0 sig g (ECoAppR f rco) _ (TyCoAppR df hrco) (SSCoAppR sf) =
    case stratSideTyEq df sf of
        Refl -> case typeOfD sig g f df of
            Is (TCoArrR t1 t2 b) -> case stratRegularity0 sig g f (TCoArrR t1 t2 b) df sf of
                LLiftedResult kFun -> case kFun of
                    LKCoArrR _ _ kb ->
                        LLiftedResult
                            ( logicalKindSubst
                                sig
                                Zero
                                (ECoerR t1 t2 : g)
                                g
                                (RARep rco)
                                (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))
                                b
                                (SZ (Is (ECoerR t1 t2)) (HitRep (Is rco) hrco))
                                LTHCoerR
                                kb
                            )
                    LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
stratRegularity0 _ _ _ _ _ (SSCastPrim _ _) = LPrimitiveResult
stratRegularity0 _ _ _ _ _ (SSCast _ kt2 _) = LLiftedResult kt2
stratRegularity0 _ _ _ _ _ (SSCastRPrim _ _) = LPrimitiveResult
stratRegularity0 _ _ _ _ _ (SSCastR _ kt2 _) = LLiftedResult kt2
stratRegularity0 _ _ (ECon d _ ts _ _ _ _) _ _ (SSCon ld _ lka _) =
    LLiftedResult (LKConApp (Is d) (Is ts) ld lka)
stratRegularity0 _ _ _ _ _ (SSCaseMatch _ lrt _ _) = lrt
stratRegularity0 _ _ _ _ _ (SSCaseLit _ lrt _ _) = lrt
stratRegularity0 _ _ _ _ _ (SSCase _ _ _ _ lrt _) = lrt
stratRegularity0 _ _ _ _ _ (SSCaseR _ _ _ _ kr _) = LLiftedResult kr
stratRegularity0 sig g (ELet _ a _ body) _ (TyLet _ kaH _ db fr _) (SSLet _ _ sb) =
    case stratSideTyEq db sb of
        Refl -> case typeOfD sig (ETerm a : g) body db of
            Is r -> lowerFreshLogicalRuntime sig g a r kaH fr (stratRegularity0 sig (ETerm a : g) body r db sb)
stratRegularity0 _ _ _ _ _ (SSAbsurd kr) = LLiftedResult kr

-- | Regularity for peeled ordinary case alternatives ('AltArmStratOk').
altArmStratRegularity0 ::
    foreach (sig :: Sig) (g :: List Entry) (alt :: Expr) (a :: Ty) ->
    HasType sig g alt a ->
    AltArmStratOk sig g slots alt a ->
    LogicalRuntimeType sig g L0 a
altArmStratRegularity0 sig g alt a ht (AltStratNil s) = stratRegularity0 sig g alt a ht s
altArmStratRegularity0 _ _ _ _ (TyTLam _ _ db) (AltStratEx lwik kb rest) =
    case altArmStratTyEq db rest of
        Refl -> LLiftedResult (LKAllIdx (KTm TyMatch Refl) lwik kb)
altArmStratRegularity0 _ _ _ _ (TyCoLam _ _ _ db) (AltStratEq k1 k2 kb rest) =
    case altArmStratTyEq db rest of
        Refl -> LLiftedResult (LKCoArr k1 k2 kb)
altArmStratRegularity0 _ _ _ _ (TyCoLamR k1 k2 _ db) (AltStratEqR kb rest) =
    case altArmStratTyEq db rest of
        Refl -> LLiftedResult (LKCoArrR k1 k2 kb)
altArmStratRegularity0 sig g (ELam _ _ a body) _ (TyLam kmp kaH db fr) (AltStratPrim ka rest) =
    case altArmStratTyEq db rest of
        Refl -> case typeOfD sig (ETerm a : g) body db of
            Is b -> case lowerFreshLogicalRuntime sig g a b kaH fr (altArmStratRegularity0 sig (ETerm a : g) body b db rest) of
                LLiftedResult lb -> LLiftedResult (LKArr (KTm TyMatch Refl) kmp ka lb)
                LPrimitiveResult -> LLiftedResult (LKArrPrim (KTm TyMatch Refl) kmp ka)
altArmStratRegularity0 sig g (ELam _ _ a body) _ (TyLam kmp kaH db fr) (AltStratField ka rest) =
    case altArmStratTyEq db rest of
        Refl -> case typeOfD sig (ETerm a : g) body db of
            Is b -> case lowerFreshLogicalRuntime sig g a b kaH fr (altArmStratRegularity0 sig (ETerm a : g) body b db rest) of
                LLiftedResult lb -> LLiftedResult (LKArr (KTm TyMatch Refl) kmp ka lb)
                LPrimitiveResult -> LLiftedResult (LKArrPrim (KTm TyMatch Refl) kmp ka)
altArmStratRegularity0 sig g (ELamR tm vis mp a body) _ (TyLamR kmp kaH _ db) (AltStratFieldR ka kb rest) =
    case altArmStratTyEq db rest of
        Refl -> case typeOfD sig (ERet a : g) body db of
            Is b -> case retFunView tm vis mp a b of
                RequiredUnused fr ->
                    LLiftedResult (LKArr (KTm TyMatch Refl) kmp ka (lowerFreshLogicalRetKind sig g a b kaH fr kb))
                KeptRetained ->
                    LLiftedResult (LKPi Refl kmp ka kb)

-- | Regularity for peeled retained case alternatives ('AltRArmStratOk').
altRArmStratRegularity0 ::
    foreach (sig :: Sig) (g :: List Entry) (alt :: Expr) (a :: Ty) ->
    HasType sig g alt a ->
    AltRArmStratOk sig g fs alt a ->
    LogicalRuntimeType sig g L0 a
altRArmStratRegularity0 _ _ _ _ (TyCoLam _ _ _ db) (AltRStratCo k1 k2 kb sb) =
    case stratSideTyEq db sb of
        Refl -> LLiftedResult (LKCoArr k1 k2 kb)
altRArmStratRegularity0 sig g (ELamR tm vis mp a body) _ (TyLamR kmp kaH _ db) (AltRStratField ka kb rest) =
    case altRArmStratTyEq db rest of
        Refl -> case typeOfD sig (ERet a : g) body db of
            Is b -> case retFunView tm vis mp a b of
                RequiredUnused fr ->
                    LLiftedResult (LKArr (KTm TyMatch Refl) kmp ka (lowerFreshLogicalRetKind sig g a b kaH fr kb))
                KeptRetained ->
                    LLiftedResult (LKPi Refl kmp ka kb)

-- ---------------------------------------------------------------------------
-- 4. Automated single-pass checkers over HasType and ModeSideOk ModeL
-- ---------------------------------------------------------------------------

-- | Result of looking up a term entry in 'StratCtxOk'.
type FoundStratTerm :: Sig -> List Entry -> Ty -> Type
data FoundStratTerm sig g a where
    MkFoundStratTerm :: foreach (lvl :: Level) -> LogicalRuntimeType sig g lvl a -> FoundStratTerm sig g a

-- | Look up a term variable's stratified runtime type in 'StratCtxOk'.
lookupStratTerm ::
    foreach (sig :: Sig) (g :: List Entry) (x :: Nat) (a :: Ty) ->
    StratCtxOk sig g ->
    LookupEntry g x (ETerm a) ->
    FoundStratTerm sig g a
lookupStratTerm sig (ETerm t : g) Zero _ (SCTerm lrt _) EHere =
    case isLevelRT lrt of
        Is lvl -> MkFoundStratTerm lvl (logicalRuntimeWk sig Zero g t InsZ lrt)
lookupStratTerm sig (_ : g) (Succ x) _ ctx (EThere l) =
    case entryAt g l of
        Is (ETerm t') -> case restCtx ctx of
            MkRestCtx rctx -> case lookupStratTerm sig g x t' rctx l of
                MkFoundStratTerm lvl lrt -> MkFoundStratTerm lvl (logicalRuntimeWk sig Zero g t' InsZ lrt)
  where
    restCtx :: StratCtxOk sig (en : g') -> RestCtx sig g'
    restCtx (SCType r) = MkRestCtx r
    restCtx (SCTypeIdx _ r) = MkRestCtx r
    restCtx (SCTerm _ r) = MkRestCtx r
    restCtx (SCRet _ r) = MkRestCtx r
    restCtx (SCTypeR _ r) = MkRestCtx r
    restCtx (SCCoer r) = MkRestCtx r
    restCtx (SCCoerR r) = MkRestCtx r

-- | Existential wrapper for the tail of a 'StratCtxOk'.
type RestCtx :: Sig -> List Entry -> Type
data RestCtx sig g where
    MkRestCtx :: StratCtxOk sig g -> RestCtx sig g

-- | Look up a retained binder's 'L0' logical kind in 'StratCtxOk'.
lookupStratRet ::
    foreach (sig :: Sig) (g :: List Entry) (x :: Nat) (a :: Ty) ->
    StratCtxOk sig g ->
    LookupEntry g x (ERet a) ->
    LogicalKind sig g L0 a KType
lookupStratRet sig (ERet t : g) Zero _ (SCRet ka _) EHere =
    logicalKindWk sig Zero g t InsZ ka
lookupStratRet sig (_ : g) (Succ x) _ ctx (EThere l) =
    case entryAt g l of
        Is (ERet t') -> case restCtx ctx of
            MkRestCtx rctx -> logicalKindWk sig Zero g t' InsZ (lookupStratRet sig g x t' rctx l)
  where
    restCtx :: StratCtxOk sig (en : g') -> RestCtx sig g'
    restCtx (SCType r) = MkRestCtx r
    restCtx (SCTypeIdx _ r) = MkRestCtx r
    restCtx (SCTerm _ r) = MkRestCtx r
    restCtx (SCRet _ r) = MkRestCtx r
    restCtx (SCTypeR _ r) = MkRestCtx r
    restCtx (SCCoer r) = MkRestCtx r
    restCtx (SCCoerR r) = MkRestCtx r

-- | Look up a retained type-level term binder's 'L0' logical kind in 'StratCtxOk'.
lookupStratTypeR ::
    foreach (sig :: Sig) (g :: List Entry) (x :: Nat) (a :: Ty) ->
    StratCtxOk sig g ->
    LookupEntry g x (ETypeR a) ->
    LogicalKind sig g L0 a KType
lookupStratTypeR sig (ETypeR t : g) Zero _ (SCTypeR ka _) EHere =
    logicalKindWk sig Zero g t InsZ ka
lookupStratTypeR sig (_ : g) (Succ x) _ ctx (EThere l) =
    case entryAt g l of
        Is (ETypeR t') -> case restCtx ctx of
            MkRestCtx rctx -> logicalKindWk sig Zero g t' InsZ (lookupStratTypeR sig g x t' rctx l)
  where
    restCtx :: StratCtxOk sig (en : g') -> RestCtx sig g'
    restCtx (SCType r) = MkRestCtx r
    restCtx (SCTypeIdx _ r) = MkRestCtx r
    restCtx (SCTerm _ r) = MkRestCtx r
    restCtx (SCRet _ r) = MkRestCtx r
    restCtx (SCTypeR _ r) = MkRestCtx r
    restCtx (SCCoer r) = MkRestCtx r
    restCtx (SCCoerR r) = MkRestCtx r

-- | Lightweight runtime-sort context used to infer codomain sorts of suspended 'ModeP' lambdas.
type RtCtx :: Sig -> List Entry -> Type
data RtCtx sig g where
    RtNil :: RtCtx sig []
    RtTerm :: RuntimeType sig g a -> RtCtx sig g -> RtCtx sig (ETerm a : g)
    RtRet :: RuntimeType sig g a -> RtCtx sig g -> RtCtx sig (ERet a : g)
    RtRel :: RuntimeType sig g a -> RtCtx sig g -> RtCtx sig (ETypeR a : g)
    RtOther :: RtCtx sig g -> RtCtx sig (en : g)

-- | Convert a 'StratCtxOk' into an 'RtCtx'.
stratToRtCtx :: foreach (sig :: Sig) -> StratCtxOk sig g -> RtCtx sig g
stratToRtCtx _ StratCtxNil = RtNil
stratToRtCtx sig (SCType rest) = RtOther (stratToRtCtx sig rest)
stratToRtCtx sig (SCTypeIdx _ rest) = RtOther (stratToRtCtx sig rest)
stratToRtCtx sig (SCTerm lrt rest) = RtTerm (logicalToRuntimeType sig lrt) (stratToRtCtx sig rest)
stratToRtCtx sig (SCRet ka rest) = RtRet (LiftedResult (logicalToHasKind sig ka)) (stratToRtCtx sig rest)
stratToRtCtx sig (SCTypeR ka rest) = RtRel (LiftedResult (logicalToHasKind sig ka)) (stratToRtCtx sig rest)
stratToRtCtx sig (SCCoer rest) = RtOther (stratToRtCtx sig rest)
stratToRtCtx sig (SCCoerR rest) = RtOther (stratToRtCtx sig rest)

-- | Existential wrapper for the tail of an 'RtCtx'.
type RestRtCtx :: Sig -> List Entry -> Type
data RestRtCtx sig g where
    MkRestRtCtx :: RtCtx sig g -> RestRtCtx sig g

-- | Drop the head entry of an 'RtCtx'.
restRtCtx :: RtCtx sig (en : g) -> RestRtCtx sig g
restRtCtx (RtTerm _ r) = MkRestRtCtx r
restRtCtx (RtRet _ r) = MkRestRtCtx r
restRtCtx (RtRel _ r) = MkRestRtCtx r
restRtCtx (RtOther r) = MkRestRtCtx r

-- | Look up a term variable's 'RuntimeType' in an 'RtCtx'.
lookupRtTerm ::
    foreach (sig :: Sig) (g :: List Entry) (x :: Nat) (a :: Ty) ->
    RtCtx sig g ->
    LookupEntry g x (ETerm a) ->
    Maybe (RuntimeType sig g a)
lookupRtTerm sig (ETerm t : g) Zero _ (RtTerm rt _) EHere = Just (runtimeWk sig Zero g t InsZ rt)
lookupRtTerm _ (ETerm _ : _) Zero _ (RtOther _) EHere = Nothing
lookupRtTerm sig (_ : g) (Succ x) _ ctx (EThere l) = case entryAt g l of
    Is (ETerm t') -> case restRtCtx ctx of
        MkRestRtCtx rctx -> case lookupRtTerm sig g x t' rctx l of
            Nothing -> Nothing
            Just rt -> Just (runtimeWk sig Zero g t' InsZ rt)

-- | Look up a retained term variable's 'RuntimeType' in an 'RtCtx'.
lookupRtRet ::
    foreach (sig :: Sig) (g :: List Entry) (x :: Nat) (a :: Ty) ->
    RtCtx sig g ->
    LookupEntry g x (ERet a) ->
    Maybe (RuntimeType sig g a)
lookupRtRet sig (ERet t : g) Zero _ (RtRet rt _) EHere = Just (runtimeWk sig Zero g t InsZ rt)
lookupRtRet _ (ERet _ : _) Zero _ (RtOther _) EHere = Nothing
lookupRtRet sig (_ : g) (Succ x) _ ctx (EThere l) = case entryAt g l of
    Is (ERet t') -> case restRtCtx ctx of
        MkRestRtCtx rctx -> case lookupRtRet sig g x t' rctx l of
            Nothing -> Nothing
            Just rt -> Just (runtimeWk sig Zero g t' InsZ rt)

-- | Look up a retained type-level term variable's 'RuntimeType' in an 'RtCtx'.
lookupRtRel ::
    foreach (sig :: Sig) (g :: List Entry) (x :: Nat) (a :: Ty) ->
    RtCtx sig g ->
    LookupEntry g x (ETypeR a) ->
    Maybe (RuntimeType sig g a)
lookupRtRel sig (ETypeR t : g) Zero _ (RtRel rt _) EHere = Just (runtimeWk sig Zero g t InsZ rt)
lookupRtRel _ (ETypeR _ : _) Zero _ (RtOther _) EHere = Nothing
lookupRtRel sig (_ : g) (Succ x) _ ctx (EThere l) = case entryAt g l of
    Is (ETypeR t') -> case restRtCtx ctx of
        MkRestRtCtx rctx -> case lookupRtRel sig g x t' rctx l of
            Nothing -> Nothing
            Just rt -> Just (runtimeWk sig Zero g t' InsZ rt)

-- | Infer the target kind of a closed size-subtyping derivation without relying on local size-subtyping entries.
inferSizeSubTarget :: SizeSubHas sig g sc a b -> Maybe (HasKind sig g b KType)
inferSizeSubTarget (SSubVarEv _) = Nothing
inferSizeSubTarget (SSubCast _ _ _ _ kb2) = Just kb2
inferSizeSubTarget (SSubRefl ka) = Just ka
inferSizeSubTarget (SSubTrans _ d2) = inferSizeSubTarget d2
inferSizeSubTarget (SSubFun kmf kmp _ ka2 _ kb2 _ _) = Just (KArr kmf kmp ka2 kb2)
inferSizeSubTarget (SSubDelay _ kk _ kh _ _) = Just (KDelayed kk kh)
inferSizeSubTarget (SSubCov _ _ _ _ ka2 _ _ _ _) = Just ka2
inferSizeSubTarget (SSubContra _ _ _ _ ka2 _ _ _ _) = Just ka2

-- | Infer the 'RuntimeType' of a Dependent Core typing derivation under an 'RtCtx'.
inferRuntimeFromHT ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) (a :: Ty) ->
    RtCtx sig g ->
    HasType sig g e a ->
    Maybe (RuntimeType sig g a)
inferRuntimeFromHT sig g (EVar x) a ctx (TyVar l) = lookupRtTerm sig g x a ctx l
inferRuntimeFromHT sig g (EVar x) a ctx (TyVarR l) = lookupRtRet sig g x a ctx l
inferRuntimeFromHT sig g (EVar x) a ctx (TyVarTR l) = lookupRtRel sig g x a ctx l
inferRuntimeFromHT _ _ (EMatch _) _ _ TyMatch = Just (LiftedResult KMatchability)
inferRuntimeFromHT _ _ EMultOne _ _ TyMultOne = Just (LiftedResult KMultiplicity)
inferRuntimeFromHT _ _ EMultMany _ _ TyMultMany = Just (LiftedResult KMultiplicity)
inferRuntimeFromHT _ _ (EMultMul _ _) _ _ (TyMultMul _ _) = Just (LiftedResult KMultiplicity)
inferRuntimeFromHT _ _ ESize0 _ _ TySize0 = Just (LiftedResult KSize)
inferRuntimeFromHT _ _ (ESizeUp _) _ _ (TySizeUp _) = Just (LiftedResult KSize)
inferRuntimeFromHT _ _ (ESizeMax _ _) _ _ (TySizeMax _ _) = Just (LiftedResult KSize)
inferRuntimeFromHT _ _ (ESizeFin _) _ _ (TySizeFin _) = Just (LiftedResult KExtSize)
inferRuntimeFromHT _ _ ESizeInfty _ _ TySizeInfty = Just (LiftedResult KExtSize)
inferRuntimeFromHT _ _ (ELit _) _ _ TyLit = Just PrimitiveResult
inferRuntimeFromHT sig g (ELam tm mp a e) _ ctx (TyLam kpi ka de fresh) = case typeOfD sig (ETerm a : g) e de of
    Is b -> case inferRuntimeFromHT sig (ETerm a : g) e b (RtTerm (LiftedResult ka) ctx) de of
        Nothing -> Nothing
        Just rtb -> Just (LiftedResult (lambdaResult sig g tm mp a b kpi ka fresh rtb))
inferRuntimeFromHT sig g (ELamR tm vis mp a e) _ _ (TyLamR kpi ka kb de) = case typeOfD sig (ERet a : g) e de of
    Is b -> Just (LiftedResult (retainedResult sig g tm vis mp a b kpi ka kb))
inferRuntimeFromHT sig g (EApp f _) _ ctx (TyApp df _) = case typeOfD sig g f df of
    Is fTy -> case inferRuntimeFromHT sig g f fTy ctx df of
        Nothing -> Nothing
        Just rtf -> Just (appResult rtf)
inferRuntimeFromHT sig g (EApp f e) _ ctx (TyAppR df de) = case typeOfD sig g f df of
    Is fTy -> case piParts (Is fTy) of
        PiParts _ _ a b -> case inferRuntimeFromHT sig g f fTy ctx df of
            Nothing -> Nothing
            Just rtf -> Just (LiftedResult (appRetResult sig g a b e de rtf))
inferRuntimeFromHT _ _ (ETLam _ _ _) _ _ (TyTLam wk kb _) = Just (LiftedResult (KAll (KTm TyMatch Refl) wk kb))
inferRuntimeFromHT sig g (ETApp e t) _ ctx (TyTApp de kt) = case typeOfD sig g e de of
    Is eTy -> case allParts (Is eTy) of
        AllParts _ k b -> case inferRuntimeFromHT sig g e eTy ctx de of
            Nothing -> Nothing
            Just rte -> Just (LiftedResult (appTypeResult sig g k b t kt rte))
inferRuntimeFromHT _ _ (ECoLam _ _ _) _ _ (TyCoLam k1 k2 kb _) = Just (LiftedResult (KCoArr k1 k2 kb))
inferRuntimeFromHT _ _ (ECoLamR _ _ _) _ _ (TyCoLamR k1 k2 kb _) = Just (LiftedResult (KCoArrR k1 k2 kb))
inferRuntimeFromHT _ _ (EPack _ _ _) _ _ (TyPack ks _ _) = Just (LiftedResult ks)
inferRuntimeFromHT sig g (EUnpack _ (TExists _ k b) p r body) _ ctx (TyUnpack _ trk (KExists _ kb) dp db) =
    case inferRuntimeFromHT sig (ETerm b : EType k : g) body (shiftTy Zero (shiftTy Zero r)) (RtTerm (LiftedResult kb) (RtOther ctx)) db of
        Nothing -> Nothing
        Just rtBody -> Just (openResult sig g k b (THidden p) r kb (KHidden trk (relWk g dp)) rtBody)
inferRuntimeFromHT sig g (EPrivateField (TExists _ k b) p _) _ _ (TyPrivateField trk (KExists _ kb) dp _ _) =
    Just (LiftedResult (schemaResult sig g k b (THidden p) kb (KHidden trk (relWk g dp))))
inferRuntimeFromHT _ _ (EObservedCase _ _ _ _ _) _ _ (TyObservedCase _ _ _ _ _ _ _ _ kr _) = Just kr
inferRuntimeFromHT sig g (EObservedField (TExists _ k b) _ terminal) _ _ (TyObservedField witness _ dt _) =
    case witness of
        BareWitness _ -> case terminal of
            EPack _ w _ -> case dt of
                TyPack (KExists _ kb) kw _ -> Just (LiftedResult (schemaResult sig g k b w kb kw))
        CastWitness _ _ -> Nothing
inferRuntimeFromHT _ _ (EUnpackNested _ _ _ _) _ _ (TyUnpackNested _ _ _ _ _ _ kr _) = Just kr
inferRuntimeFromHT _ _ (EUnpackCase _ _ _ _) _ _ (TyUnpackCase _ _ _ _ _ _ kr _) = Just kr
inferRuntimeFromHT sig g (EUnpackPack _ (TExists _ k b) w _ e) _ ctx (TyUnpackPack _ (Is r) (TyPack (KExists _ kb) kw _) de) =
    case inferRuntimeFromHT sig (ETerm b : EType k : g) e (shiftTy Zero (shiftTy Zero r)) (RtTerm (LiftedResult kb) (RtOther ctx)) de of
        Nothing -> Nothing
        Just rtBody -> Just (openResult sig g k b w r kb kw rtBody)
inferRuntimeFromHT sig g (ECoApp e c) _ ctx (TyCoApp de dc) = case typeOfD sig g e de of
    Is eTy -> case coArrParts (Is eTy) of
        CoArrParts a z b -> case inferRuntimeFromHT sig g e eTy ctx de of
            Nothing -> Nothing
            Just rte -> Just (LiftedResult (appCoResult sig g a z b c dc rte))
inferRuntimeFromHT sig g (ECoAppR e c) _ ctx (TyCoAppR de dc) = case typeOfD sig g e de of
    Is eTy -> case rcoArrParts (Is eTy) of
        RCoArrParts a z b -> case inferRuntimeFromHT sig g e eTy ctx de of
            Nothing -> Nothing
            Just rte -> Just (LiftedResult (appRCoResult sig g a z b c dc rte))
inferRuntimeFromHT _ _ (ECast _ _) _ _ (TyCastSolo _ _ kf) = Just (SoloResult kf)
inferRuntimeFromHT _ _ (ECastR _ _) _ _ (TyCastRSolo _ _ kf) = Just (SoloResult kf)
inferRuntimeFromHT _ _ (ECast _ _) _ _ (TyCastPrim _ _) = Just PrimitiveResult
inferRuntimeFromHT _ _ (ECast _ _) _ _ (TyCast _ _ ku) = Just (LiftedResult ku)
inferRuntimeFromHT _ _ (ECastR _ _) _ _ (TyCastRPrim _ _) = Just PrimitiveResult
inferRuntimeFromHT _ _ (ECastR _ _) _ _ (TyCastR _ _ ku) = Just (LiftedResult ku)
inferRuntimeFromHT sig g (ESubMult e sc) _ ctx (TySubMult de dsc) = case typeOfD sig g e de of
    Is eTy -> case inferRuntimeFromHT sig g e eTy ctx de of
        Nothing -> Nothing
        Just rte -> Just (subMultRuntime sig g sc rte dsc)
inferRuntimeFromHT sig _ (ECon d _ ts _ _ _ _) _ _ (TyCon l@(LookupAlg ld alg) _ ka _) = case lookupAlgParams alg of
    Refl -> case lookupAlgRigid alg of
        Refl -> case algKinds sig l of
            Is ks -> Just (LiftedResult (kArgsToKind d ts ks Refl ld ka))
inferRuntimeFromHT _ _ (ECaseMatch _ _ _ _) _ _ (TyCaseMatch _ kr _ _) = Just kr
inferRuntimeFromHT _ _ (ESolo _) _ _ (TySolo ka _) = Just (SoloResult ka)
inferRuntimeFromHT _ _ (ECaseSolo _ _) _ _ (TyCaseSolo _ _ _ kr) = Just (LiftedResult kr)
inferRuntimeFromHT _ _ (EIntAdd _ _ _) _ _ (TyIntAdd _ _) = Just PrimitiveResult
inferRuntimeFromHT _ _ (ECaseLit _ _ _ _ _) _ _ (TyCaseLit _ kr _ _ _) = Just kr
inferRuntimeFromHT _ _ (ECase _ _ _ _) _ _ (TyCase _ _ _ _ kr _) = Just kr
inferRuntimeFromHT _ _ (ECaseR _ _ _ _ _ _) _ _ (TyCaseR _ _ _ _ _ _ kr _) = Just (LiftedResult kr)
inferRuntimeFromHT sig g (ELet _ a _ b) _ ctx (TyLet _ ka _ db fr _) = case typeOfD sig (ETerm a : g) b db of
    Is r -> case inferRuntimeFromHT sig (ETerm a : g) b r (RtTerm (LiftedResult ka) ctx) db of
        Nothing -> Nothing
        Just rtb -> Just (lowerFreshTerm sig g a r ka fr rtb)
inferRuntimeFromHT _ _ (EFix _ _) _ _ (TyFix ka _) = Just (LiftedResult ka)
inferRuntimeFromHT _ _ (EAbsurd _ _) _ _ (TyAbsurd _ _ kr) = Just (LiftedResult kr)
inferRuntimeFromHT _ _ (ESizeOrdLam _ _) _ _ (TySizeOrdLam _ kp _ kr _) = Just (LiftedResult (KSizeArr kp kr))
inferRuntimeFromHT _ _ (ESizeSubLam _ _ _) _ _ (TySizeSubLam ka kb _ kr _) = Just (LiftedResult (KSizeArr (KSizeSub ka kb) kr))
inferRuntimeFromHT sig g (ESizeOrdApp f _) _ ctx (TySizeOrdApp df _) = case typeOfD sig g f df of
    Is fTy -> case inferRuntimeFromHT sig g f fTy ctx df of
        Just (LiftedResult (KSizeArr _ kr)) -> Just (LiftedResult kr)
        _ -> Nothing
inferRuntimeFromHT sig g (ESizeSubApp f _) _ ctx (TySizeSubApp df _) = case typeOfD sig g f df of
    Is fTy -> case inferRuntimeFromHT sig g f fTy ctx df of
        Just (LiftedResult (KSizeArr _ kr)) -> Just (LiftedResult kr)
        _ -> Nothing
inferRuntimeFromHT _ _ (EDelay _ _ _ _) _ _ (TyDelay ki kf _) = Just (LiftedResult (KDelayed ki kf))
inferRuntimeFromHT sig g (EForce _ _ d) _ ctx (TyForce dd kj _) = case typeOfD sig g d dd of
    Is dTy -> case inferRuntimeFromHT sig g d dTy ctx dd of
        Just (LiftedResult (KDelayed _ kf)) -> Just (LiftedResult (KApp kf kj TRKType))
        _ -> Nothing
inferRuntimeFromHT _ _ (ECoerceSize _ _) _ _ (TyCoerceSize _ dsc) = case inferSizeSubTarget dsc of
    Nothing -> Nothing
    Just kb -> Just (LiftedResult kb)
inferRuntimeFromHT _ _ (ECloseCo _ _) _ _ (TyCloseCo dok _) = Just (LiftedResult (closeCoTargetKind dok))
inferRuntimeFromHT _ _ (ETy _) _ _ d = case d of {}

-- | Check constructor argument slots for 'SlotsStratOk'.
checkSlotsStratOk ::
    foreach (sig :: Sig) (g :: List Entry) (ms :: ModeCtx) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (env :: List Arg) ->
    StratCtxOk sig g ->
    SlotsOk sig g slots xs kos es env ->
    SlotsModeOk sig g ms ModeL slots es ->
    Maybe (SlotsStratOk sig g slots xs kos es env)
checkSlotsStratOk _ _ _ [] [] [] [] _ _ SlotsNil SMNil = Just SSlotsNil
checkSlotsStratOk sig g ms (SEx (KTy _) : slots) (x : xs) kos es env ctx (SlotsEx _ restH) (SMEx _ restM) =
    case checkSlotsStratOk sig g ms slots xs kos es (ArgTy x : env) ctx restH restM of
        Nothing -> Nothing
        Just restS -> Just (SSlotsExIdx restS)
checkSlotsStratOk _ _ _ (SEx _ : _) _ _ _ _ _ _ _ = Nothing
checkSlotsStratOk sig g ms (SEq (MkEqn _ _) : slots) xs (RANom ko : kos) es env ctx (SlotsEq _ restH) (SMEq restM) =
    case checkSlotsStratOk sig g ms slots xs kos es (ArgCo ko : env) ctx restH restM of
        Nothing -> Nothing
        Just restS -> Just (SSlotsEq restS)
checkSlotsStratOk sig g ms (SEqR (MkEqn _ _) : slots) xs (RARep _ : kos) es env ctx (SlotsEqR _ restH) (SMEqR restM) =
    case checkSlotsStratOk sig g ms slots xs kos es env ctx restH restM of
        Nothing -> Nothing
        Just restS -> Just (SSlotsEqR restS)
checkSlotsStratOk _ _ _ (SSizeOrd _ _ _ _ : _) _ _ _ _ _ (SlotsSizeOrd _ _) (SMSizeOrd gP _) =
    absurd (notProgGeLogical gP)
checkSlotsStratOk sig g ms (SPrimField p : slots) xs kos (e : es) env ctx (SlotsPrim de restH) (SMPrim me restM) =
    case checkStratSideOk0 sig g ms e (TPrim p) ctx de me of
        Nothing -> Nothing
        Just se -> case checkSlotsStratOk sig g ms slots xs kos es env ctx restH restM of
            Nothing -> Nothing
            Just restS -> Just (SSlotsPrim se restS)
checkSlotsStratOk sig g ms (SField _ f : slots) xs kos (e : es) env ctx (SlotsField de restH) (SMField me restM) =
    case modeSideTyEq de me of
        Refl -> case checkStratSideOk0 sig g ms e (substParamsD Zero env f) ctx de me of
            Nothing -> Nothing
            Just se -> case checkSlotsStratOk sig g ms slots xs kos es (ArgTy (reflect e) : env) ctx restH restM of
                Nothing -> Nothing
                Just restS -> Just (SSlotsField se restS)

-- | Check one ordinary 'ECase' arm for 'AltArmStratOk'.
checkAltArmStratOk ::
    foreach (sig :: Sig) (g :: List Entry) (ms :: ModeCtx) (slots :: List Slot) (alt :: Expr) (a :: Ty) ->
    StratCtxOk sig g ->
    HasType sig g alt a ->
    AltArmModeOk sig g ms ModeL slots alt ->
    Maybe (AltArmStratOk sig g slots alt a)
checkAltArmStratOk sig g ms [] alt a ctx ht (AltArmNil mAlt) =
    case modeSideTyEq ht mAlt of
        Refl -> case checkStratSideOk0 sig g ms alt a ctx ht mAlt of
            Nothing -> Nothing
            Just sAlt -> Just (AltStratNil sAlt)
checkAltArmStratOk sig g ms (SEx _ : slots) (ETLam _ k' body) _ ctx (TyTLam wk kb db) (AltArmEx _ mRest) =
    case checkLogicalWfIdxKind sig g k' wk of
        Nothing -> Nothing
        Just lwik -> case typeOfD sig (EType k' : g) body db of
            Is b -> case checkLogicalKind0 sig (EType k' : g) b kb of
                Nothing -> Nothing
                Just lkb -> case checkAltArmStratOk sig (EType k' : g) (ModeL : ms) slots body b (SCTypeIdx lwik ctx) db mRest of
                    Nothing -> Nothing
                    Just sRest -> Just (AltStratEx lwik lkb sRest)
checkAltArmStratOk sig g ms (SEq (MkEqn _ _) : slots) (ECoLam l' rt' body) _ ctx (TyCoLam k1 k2 kb db) (AltArmEq mRest) =
    case kindOfD sig g l' k1 of
        Is ki1 -> case kindOfD sig g rt' k2 of
            Is ki2 -> case eqKind ki1 ki2 of
                Nothing -> Nothing
                Just Refl -> case typeOfD sig (ECoer l' rt' : g) body db of
                    Is b -> case checkLogicalKind0 sig (ECoer l' rt' : g) b kb of
                        Nothing -> Nothing
                        Just lkb -> case checkAltArmStratOk sig (ECoer l' rt' : g) (ModeL : ms) slots body b (SCCoer ctx) db mRest of
                            Nothing -> Nothing
                            Just sRest -> Just (AltStratEq k1 k2 lkb sRest)
checkAltArmStratOk sig g ms (SEqR (MkEqn _ _) : slots) (ECoLamR l' rt' body) _ ctx (TyCoLamR _ _ kb db) (AltArmEqR mRest) =
    case typeOfD sig (ECoerR l' rt' : g) body db of
        Is b -> case checkLogicalKind0 sig (ECoerR l' rt' : g) b kb of
            Nothing -> Nothing
            Just lkb -> case checkAltArmStratOk sig (ECoerR l' rt' : g) (ModeL : ms) slots body b (SCCoerR ctx) db mRest of
                Nothing -> Nothing
                Just sRest -> Just (AltStratEqR lkb sRest)
checkAltArmStratOk _ _ _ (SSizeOrd _ _ _ _ : _) _ _ _ _ (AltArmSizeOrd gP _) = absurd (notProgGeLogical gP)
checkAltArmStratOk sig g ms (SPrimField _ : slots) (ELam _ _ a body) _ ctx (TyLam _ ka db _) (AltArmPrim mRest) =
    case checkLogicalKind0 sig g a ka of
        Nothing -> Nothing
        Just lka -> case typeOfD sig (ETerm a : g) body db of
            Is b -> case checkAltArmStratOk sig (ETerm a : g) (ModeL : ms) slots body b (SCTerm (LLiftedResult lka) ctx) db mRest of
                Nothing -> Nothing
                Just sRest -> Just (AltStratPrim lka sRest)
checkAltArmStratOk sig g ms (SField _ _ : slots) (ELam _ _ a body) _ ctx (TyLam _ ka db _) (AltArmField mRest) =
    case checkLogicalKind0 sig g a ka of
        Nothing -> Nothing
        Just lka -> case typeOfD sig (ETerm a : g) body db of
            Is b -> case checkAltArmStratOk sig (ETerm a : g) (ModeL : ms) slots body b (SCTerm (LLiftedResult lka) ctx) db mRest of
                Nothing -> Nothing
                Just sRest -> Just (AltStratField lka sRest)
checkAltArmStratOk sig g ms (SField _ _ : slots) (ELamR _ _ _ a body) _ ctx (TyLamR _ ka kb db) (AltArmFieldR mRest) =
    case checkLogicalKind0 sig g a ka of
        Nothing -> Nothing
        Just lka -> case typeOfD sig (ERet a : g) body db of
            Is b -> case checkLogicalKind0 sig (ERet a : g) b kb of
                Nothing -> Nothing
                Just lkb -> case checkAltArmStratOk sig (ERet a : g) (ModeL : ms) slots body b (SCRet lka ctx) db mRest of
                    Nothing -> Nothing
                    Just sRest -> Just (AltStratFieldR lka lkb sRest)
checkAltArmStratOk _ _ _ _ _ _ _ _ (AltArmProg gP _) = absurd (notProgGeLogical gP)

-- | Check ordinary 'ECase' alternatives for 'AltsStratOk'.
checkAltsStratOk ::
    foreach (sig :: Sig) (g :: List Entry) (ms :: ModeCtx) (alts :: List Expr) (cs :: List Con) ->
    StratCtxOk sig g ->
    AltsOk sig g q alts cs ts r ->
    AltsModeOk sig g ms ModeL alts cs ->
    Maybe (AltsStratOk sig g alts cs)
checkAltsStratOk _ _ _ [] [] _ AltsNil AMNil = Just ASNil
checkAltsStratOk sig g ms (alt : alts) (MkCon slots : cs) ctx (AltsCons _ dAlt restH) (AMCons mAlt restM) =
    case typeOfD sig g alt dAlt of
        Is armTy -> case checkAltArmStratOk sig g ms slots alt armTy ctx dAlt mAlt of
            Nothing -> Nothing
            Just sAlt -> case checkAltsStratOk sig g ms alts cs ctx restH restM of
                Nothing -> Nothing
                Just sRest -> Just (ASCons sAlt sRest)

-- | Check one retained 'ECaseR' arm for 'AltRArmStratOk'.
checkAltRArmStratOk ::
    foreach (sig :: Sig) (g :: List Entry) (ms :: ModeCtx) (fs :: List Ty) (alt :: Expr) (a :: Ty) ->
    StratCtxOk sig g ->
    HasType sig g alt a ->
    AltRArmModeOk sig g ms ModeL fs alt ->
    Maybe (AltRArmStratOk sig g fs alt a)
checkAltRArmStratOk sig g ms [] (ECoLam l rt body) _ ctx (TyCoLam k1 k2 kb db) (AltRArmCo mBody) =
    case kindOfD sig g l k1 of
        Is ki1 -> case kindOfD sig g rt k2 of
            Is ki2 -> case eqKind ki1 ki2 of
                Nothing -> Nothing
                Just Refl -> case modeSideTyEq db mBody of
                    Refl -> case typeOfD sig (ECoer l rt : g) body db of
                        Is b -> case checkLogicalKind0 sig (ECoer l rt : g) b kb of
                            Nothing -> Nothing
                            Just lkb -> case checkStratSideOk0 sig (ECoer l rt : g) (ModeL : ms) body b (SCCoer ctx) db mBody of
                                Nothing -> Nothing
                                Just sBody -> Just (AltRStratCo k1 k2 lkb sBody)
checkAltRArmStratOk sig g ms (_ : fs) (ELamR _ _ _ a body) _ ctx (TyLamR _ ka kb db) (AltRArmField mRest) =
    case checkLogicalKind0 sig g a ka of
        Nothing -> Nothing
        Just lka -> case typeOfD sig (ERet a : g) body db of
            Is b -> case checkLogicalKind0 sig (ERet a : g) b kb of
                Nothing -> Nothing
                Just lkb -> case checkAltRArmStratOk sig (ERet a : g) (ModeL : ms) fs body b (SCRet lka ctx) db mRest of
                    Nothing -> Nothing
                    Just sRest -> Just (AltRStratField lka lkb sRest)
checkAltRArmStratOk _ _ _ _ _ _ _ _ (AltRArmProg gP _) = absurd (notProgGeLogical gP)

-- | Check retained 'ECaseR' alternatives for 'AltsRStratOk'.
checkAltsRStratOk ::
    foreach (sig :: Sig) (g :: List Entry) (ms :: ModeCtx) (alts :: List Expr) (cs :: List Con) ->
    StratCtxOk sig g ->
    AltsROk sig g q alts cs ts i d j r ->
    AltsRModeOk sig g ms ModeL alts cs ->
    Maybe (AltsRStratOk sig g alts cs)
checkAltsRStratOk _ _ _ [] [] _ AltsRNil AMRNil = Just ASRNil
checkAltsRStratOk sig g ms (alt : alts) (MkCon slots : cs) ctx (AltsRCons fo1 _ dAlt restH) (AMRCons fo2 mAlt restM) =
    case fieldsOfUnique fo1 fo2 of
        Eq2 Refl Refl -> case fieldsOfVal slots fo1 of
            Is2 _ fs -> case typeOfD sig g alt dAlt of
                Is armTy -> case checkAltRArmStratOk sig g ms fs alt armTy ctx dAlt mAlt of
                    Nothing -> Nothing
                    Just sAlt -> case checkAltsRStratOk sig g ms alts cs ctx restH restM of
                        Nothing -> Nothing
                        Just sRest -> Just (ASRCons fo1 sAlt sRest)

-- | Check literal case branches at level 'L0'.
checkLitBranchesStratOk0 ::
    foreach (sig :: Sig) (g :: List Entry) (ms :: ModeCtx) (arms :: List Expr) (r :: Ty) ->
    StratCtxOk sig g ->
    LitBranches sig g ks arms r ->
    LitBranchesModeOk sig g ms ModeL arms ->
    Maybe (LitBranchesStratOk sig g L0 arms r)
checkLitBranchesStratOk0 _ _ _ [] _ _ LBNil LBMNil = Just LSBNil
checkLitBranchesStratOk0 sig g ms (arm : arms) r ctx (LBCons dArm restH) (LBMCons mArm restM) =
    case modeSideTyEq dArm mArm of
        Refl -> case checkStratSideOk0 sig g ms arm r ctx dArm mArm of
            Nothing -> Nothing
            Just sArm -> case checkLitBranchesStratOk0 sig g ms arms r ctx restH restM of
                Nothing -> Nothing
                Just sRest -> Just (LSBCons sArm sRest)

-- | Check literal case branches at level 'L1'.
checkLitBranchesStratOk1 ::
    foreach (sig :: Sig) (g :: List Entry) (ms :: ModeCtx) (arms :: List Expr) (r :: Ty) ->
    StratCtxOk sig g ->
    LitBranches sig g ks arms r ->
    LitBranchesModeOk sig g ms ModeL arms ->
    Maybe (LitBranchesStratOk sig g L1 arms r)
checkLitBranchesStratOk1 _ _ _ [] _ _ LBNil LBMNil = Just LSBNil
checkLitBranchesStratOk1 sig g ms (arm : arms) r ctx (LBCons dArm restH) (LBMCons mArm restM) =
    case modeSideTyEq dArm mArm of
        Refl -> case checkStratSideOk1 sig g ms arm r ctx dArm mArm of
            Nothing -> Nothing
            Just sArm -> case checkLitBranchesStratOk1 sig g ms arms r ctx restH restM of
                Nothing -> Nothing
                Just sRest -> Just (LSBCons sArm sRest)

-- | Single-pass checker for small ('L0') stratification over 'HasType' and 'ModeSideOk' at 'ModeL'.
checkStratSideOk0 ::
    foreach (sig :: Sig) (g :: List Entry) (ms :: ModeCtx) (e :: Expr) (a :: Ty) ->
    StratCtxOk sig g ->
    HasType sig g e a ->
    ModeSideOk sig g ms ModeL e a ->
    Maybe (StratSideOk sig g L0 e a)
checkStratSideOk0 sig g _ (EVar x) a ctx ht _ = case ht of
    TyVar l -> case lookupStratTerm sig g x a ctx l of
        MkFoundStratTerm L0 lrt -> Just (SSVar l lrt)
        MkFoundStratTerm L1 _ -> Nothing
    TyVarR l -> Just (SSVarR l (lookupStratRet sig g x a ctx l))
    TyVarTR l -> Just (SSVarTR l (lookupStratTypeR sig g x a ctx l))
checkStratSideOk0 _ _ _ (ETy _) _ _ ht _ = case ht of {}
checkStratSideOk0 _ _ _ (EMatch _) _ _ TyMatch MSMatch = Just SSMatch
checkStratSideOk0 _ _ _ EMultOne _ _ TyMultOne MSMultOne = Just SSMultOne
checkStratSideOk0 _ _ _ EMultMany _ _ TyMultMany MSMultMany = Just SSMultMany
checkStratSideOk0 sig g ms (EMultMul p q) _ ctx (TyMultMul dp dq) (MSMultMul mp mq) =
    case checkStratSideOk0 sig g ms p TMultiplicity ctx dp mp of
        Nothing -> Nothing
        Just sp -> case checkStratSideOk0 sig g ms q TMultiplicity ctx dq mq of
            Nothing -> Nothing
            Just sq -> Just (SSMultMul sp sq)
checkStratSideOk0 sig g ms (EIntAdd _ a b) _ ctx (TyIntAdd da db) (MSIntAdd ma mb) =
    case checkStratSideOk0 sig g ms a (TPrim PInt) ctx da ma of
        Nothing -> Nothing
        Just sa -> case checkStratSideOk0 sig g ms b (TPrim PInt) ctx db mb of
            Nothing -> Nothing
            Just sb -> Just (SSIntAdd sa sb)
checkStratSideOk0 _ _ _ (ELit _) _ _ TyLit MSLit = Just SSLit
checkStratSideOk0 _ _ _ ESize0 _ _ _ (MSSize0 gP) = absurd (notProgGeLogical gP)
checkStratSideOk0 _ _ _ (ESizeUp _) _ _ _ (MSSizeUp gP _) = absurd (notProgGeLogical gP)
checkStratSideOk0 _ _ _ (ESizeMax _ _) _ _ _ (MSSizeMax gP _ _) = absurd (notProgGeLogical gP)
checkStratSideOk0 _ _ _ (ESizeFin _) _ _ _ (MSSizeFin gP _) = absurd (notProgGeLogical gP)
checkStratSideOk0 _ _ _ ESizeInfty _ _ _ (MSSizeInfty gP) = absurd (notProgGeLogical gP)
checkStratSideOk0 sig g ms (ELam ModeL _ a body) _ ctx (TyLam _ ka db _) (MSLam mb) =
    case modeSideTyEq db mb of
        Refl -> case checkLogicalKind0 sig g a ka of
            Nothing -> Nothing
            Just lka -> case typeOfD sig (ETerm a : g) body db of
                Is b -> case checkStratSideOk0 sig (ETerm a : g) (ModeL : ms) body b (SCTerm (LLiftedResult lka) ctx) db mb of
                    Nothing -> Nothing
                    Just sb -> Just (SSLam lka sb)
checkStratSideOk0 sig g _ (ELam ModeP _ a body) _ ctx (TyLam _ ka db _) (MSLam _) =
    case checkLogicalKind0 sig g a ka of
        Nothing -> Nothing
        Just lka -> case typeOfD sig (ETerm a : g) body db of
            Is b -> case inferRuntimeFromHT sig (ETerm a : g) body b (RtTerm (LiftedResult ka) (stratToRtCtx sig ctx)) db of
                Nothing -> Nothing
                Just rtb -> case checkLogicalRuntimeType sig (ETerm a : g) L0 b rtb of
                    Nothing -> Nothing
                    Just lrtB -> Just (SSLamProg lka lrtB db)
checkStratSideOk0 sig g ms (ELamR ModeL _ _ a body) _ ctx (TyLamR _ ka kb db) (MSLamR mb) =
    case modeSideTyEq db mb of
        Refl -> case checkLogicalKind0 sig g a ka of
            Nothing -> Nothing
            Just lka -> case typeOfD sig (ERet a : g) body db of
                Is b -> case checkLogicalKind0 sig (ERet a : g) b kb of
                    Nothing -> Nothing
                    Just lkb -> case checkStratSideOk0 sig (ERet a : g) (ModeL : ms) body b (SCRet lka ctx) db mb of
                        Nothing -> Nothing
                        Just sb -> Just (SSLamR lka lkb sb)
checkStratSideOk0 sig g _ (ELamR ModeP _ _ a body) _ _ (TyLamR _ ka kb db) (MSLamR _) =
    case checkLogicalKind0 sig g a ka of
        Nothing -> Nothing
        Just lka -> case typeOfD sig (ERet a : g) body db of
            Is b -> case checkLogicalKind0 sig (ERet a : g) b kb of
                Nothing -> Nothing
                Just lkb -> Just (SSLamRProg lka lkb db)
checkStratSideOk0 sig g ms (ETLam ModeL k body) _ ctx (TyTLam wk kb db) (MSTLam mb) =
    case modeSideTyEq db mb of
        Refl -> case checkLogicalWfIdxKind sig g k wk of
            Nothing -> Nothing
            Just lwik -> case typeOfD sig (EType k : g) body db of
                Is b -> case checkLogicalKind0 sig (EType k : g) b kb of
                    Nothing -> Nothing
                    Just lkb -> case checkStratSideOk0 sig (EType k : g) (ModeL : ms) body b (SCTypeIdx lwik ctx) db mb of
                        Nothing -> Nothing
                        Just sb -> Just (SSTLamIdx lwik lkb sb)
checkStratSideOk0 _ _ _ (ETLam ModeP _ _) _ _ _ _ = Nothing
checkStratSideOk0 sig g ms (EApp f arg) _ ctx ht msApp = case (ht, msApp) of
    (TyApp df da, MSApp gtm mf ma) -> case modeSideTyEq df mf of
        Refl -> case typeOfD sig g f df of
            Is (TArr tm mf0 mp a b) -> case tm of
                ModeP -> absurd (notProgGeLogical gtm)
                ModeL -> case checkStratSideOk0 sig g ms f (TArr ModeL mf0 mp a b) ctx df mf of
                    Nothing -> Nothing
                    Just sf -> case checkStratSideOk0 sig g ms arg a ctx da ma of
                        Nothing -> Nothing
                        Just sa -> Just (SSApp sf sa)
    (TyApp df _, MSAppR _ mf _) -> case modeSideTyEq df mf of {}
    (TyAppR df _, MSApp _ mf _) -> case modeSideTyEq df mf of {}
    (TyAppR df da, MSAppR gtm mf ma) -> case modeSideTyEq df mf of
        Refl -> case typeOfD sig g f df of
            Is (TPi tm vis mp a b) -> case tm of
                ModeP -> absurd (notProgGeLogical gtm)
                ModeL -> case checkStratSideOk0 sig g ms f (TPi ModeL vis mp a b) ctx df mf of
                    Nothing -> Nothing
                    Just sf -> case checkStratSideOk0 sig g ms arg a ctx da ma of
                        Nothing -> Nothing
                        Just sa -> Just (SSAppR sf sa)
checkStratSideOk0 sig g ms (ETApp f _) _ ctx (TyTApp df _) (MSTApp gtm mf _) =
    case modeSideTyEq df mf of
        Refl -> case typeOfD sig g f df of
            Is (TAll tm mf0 k b) -> case tm of
                ModeP -> absurd (notProgGeLogical gtm)
                ModeL -> case k of
                    KTy ka -> case checkStratSideOk0 sig g ms f (TAll ModeL mf0 (KTy ka) b) ctx df mf of
                        Nothing -> Nothing
                        Just sf -> Just (SSTAppIdx sf)
                    _ -> Nothing
checkStratSideOk0 sig g ms (ECoLam t1 t2 body) _ ctx (TyCoLam k1 k2 kb db) (MSCoLam mb) =
    case modeSideTyEq db mb of
        Refl -> case kindOfD sig g t1 k1 of
            Is ki1 -> case kindOfD sig g t2 k2 of
                Is ki2 -> case eqKind ki1 ki2 of
                    Nothing -> Nothing
                    Just Refl -> case typeOfD sig (ECoer t1 t2 : g) body db of
                        Is b -> case checkLogicalKind0 sig (ECoer t1 t2 : g) b kb of
                            Nothing -> Nothing
                            Just lkb -> case checkStratSideOk0 sig (ECoer t1 t2 : g) (ModeL : ms) body b (SCCoer ctx) db mb of
                                Nothing -> Nothing
                                Just sb -> Just (SSCoLam k1 k2 lkb sb)
checkStratSideOk0 sig g ms (ECoLamR t1 t2 body) _ ctx (TyCoLamR _ _ kb db) (MSCoLamR mb) =
    case modeSideTyEq db mb of
        Refl -> case typeOfD sig (ECoerR t1 t2 : g) body db of
            Is b -> case checkLogicalKind0 sig (ECoerR t1 t2 : g) b kb of
                Nothing -> Nothing
                Just lkb -> case checkStratSideOk0 sig (ECoerR t1 t2 : g) (ModeL : ms) body b (SCCoerR ctx) db mb of
                    Nothing -> Nothing
                    Just sb -> Just (SSCoLamR lkb sb)
checkStratSideOk0 sig g ms (ECoApp f _) _ ctx (TyCoApp df _) (MSCoApp mf) =
    case modeSideTyEq df mf of
        Refl -> case typeOfD sig g f df of
            Is (TCoArr t1 t2 b) -> case checkStratSideOk0 sig g ms f (TCoArr t1 t2 b) ctx df mf of
                Nothing -> Nothing
                Just sf -> Just (SSCoApp sf)
checkStratSideOk0 sig g ms (ECoAppR f _) _ ctx (TyCoAppR df _) (MSCoAppR mf) =
    case modeSideTyEq df mf of
        Refl -> case typeOfD sig g f df of
            Is (TCoArrR t1 t2 b) -> case checkStratSideOk0 sig g ms f (TCoArrR t1 t2 b) ctx df mf of
                Nothing -> Nothing
                Just sf -> Just (SSCoAppR sf)
checkStratSideOk0 sig g ms (ECast e0 _) t2 ctx ht (MSCast hco2 me) = case ht of
    TyCast de hco1 kt2 -> case coUnique hco1 hco2 of
        CoEndsEq Refl Refl -> case typeOfD sig g e0 de of
            Is t1 -> case checkLogicalKind0 sig g t2 kt2 of
                Nothing -> Nothing
                Just lkt2 -> case checkStratSideOk0 sig g ms e0 t1 ctx de me of
                    Nothing -> Nothing
                    Just se -> Just (SSCast hco1 lkt2 se)
    TyCastPrim de hco1 -> case coUnique hco1 hco2 of
        CoEndsEq Refl Refl -> case typeOfD sig g e0 de of
            Is t1 -> case checkStratSideOk0 sig g ms e0 t1 ctx de me of
                Nothing -> Nothing
                Just se -> Just (SSCastPrim hco1 se)
    TyCastSolo _ _ _ -> Nothing
checkStratSideOk0 sig g ms (ECastR e0 _) t2 ctx ht (MSCastR hrco2 me) = case ht of
    TyCastR de hrco1 kt2 -> case rcoUnique hrco1 hrco2 of
        CoEndsEq Refl Refl -> case typeOfD sig g e0 de of
            Is t1 -> case checkLogicalKind0 sig g t2 kt2 of
                Nothing -> Nothing
                Just lkt2 -> case checkStratSideOk0 sig g ms e0 t1 ctx de me of
                    Nothing -> Nothing
                    Just se -> Just (SSCastR hrco1 lkt2 se)
    TyCastRPrim de hrco1 -> case rcoUnique hrco1 hrco2 of
        CoEndsEq Refl Refl -> case typeOfD sig g e0 de of
            Is t1 -> case checkStratSideOk0 sig g ms e0 t1 ctx de me of
                Nothing -> Nothing
                Just se -> Just (SSCastRPrim hrco1 se)
    TyCastRSolo _ _ _ -> Nothing
checkStratSideOk0 _ _ _ (ESubMult _ _) _ _ _ _ = Nothing
checkStratSideOk0 sig g ms (ECon _ _ ts _ xs kos es) _ ctx (TyCon (LookupAlg ldH algH) lconH karH slotsH) (MSCon ldM algM gM lconM slotsM) =
    case algM of
        AlgCo -> absurd (notProgGeLogical gM)
        AlgInd -> case lookupUnique ldH ldM of
            Refl -> case algH of
                AlgInd -> case lookupUnique lconH lconM of
                    Refl -> case lookupVal sig ldM of
                        Is (MkDecl ks csCons) -> case lookupVal csCons lconM of
                            Is (MkCon slots) -> case checkLogicalKArgs sig g ts ks [] karH of
                                Nothing -> Nothing
                                Just lka -> case checkSlotsStratOk sig g ms slots xs kos es (tyArgs (revTys ts)) ctx slotsH slotsM of
                                    Nothing -> Nothing
                                    Just sSlots -> Just (SSCon ldM lconM lka sSlots)
checkStratSideOk0 _ _ _ (ESolo _) _ _ _ _ = Nothing
checkStratSideOk0 _ _ _ (ECaseSolo _ _) _ _ _ _ = Nothing
checkStratSideOk0 sig g ms (ECaseMatch e0 r dm du) _ ctx (TyCaseMatch de rt ddm ddu) (MSCaseMatch me mm mu) =
    case checkLogicalRuntimeType sig g L0 r rt of
        Nothing -> Nothing
        Just lrt -> case checkStratSideOk0 sig g ms e0 TMatchability ctx de me of
            Nothing -> Nothing
            Just se -> case checkStratSideOk0 sig g ms dm r ctx ddm mm of
                Nothing -> Nothing
                Just sm -> case checkStratSideOk0 sig g ms du r ctx ddu mu of
                    Nothing -> Nothing
                    Just su -> Just (SSCaseMatch se lrt sm su)
checkStratSideOk0 sig g ms (ECaseLit e0 r _ arms def) _ ctx (TyCaseLit de rt _ lbs ddef) (MSCaseLit me mlbs mdef) =
    case modeSideTyEq de me of
        Refl -> case typeOfD sig g e0 de of
            Is (TPrim p) -> case checkLogicalRuntimeType sig g L0 r rt of
                Nothing -> Nothing
                Just lrt -> case checkStratSideOk0 sig g ms e0 (TPrim p) ctx de me of
                    Nothing -> Nothing
                    Just se -> case checkLitBranchesStratOk0 sig (ETerm (TPrim p) : g) (ModeL : ms) arms (shiftTy Zero r) (SCTerm LPrimitiveResult ctx) lbs mlbs of
                        Nothing -> Nothing
                        Just slbs -> case checkStratSideOk0 sig (ETerm (TPrim p) : g) (ModeL : ms) def (shiftTy Zero r) (SCTerm LPrimitiveResult ctx) ddef mdef of
                            Nothing -> Nothing
                            Just sdef -> Just (SSCaseLit se lrt slbs sdef)
checkStratSideOk0 sig g ms (ECase _ e0 r alts) _ ctx (TyCase _ de ldH karH rt altsH) (MSCase (Is ts2) me ldM altsM) =
    case applyArgsSplit (typeOfD sig g e0 de) karH of
        Is2 (TCon d1) ts1 -> case lookupAlgIdx ldM of
            Is d2 -> case tConAppInj2 d1 ts1 d2 ts2 (modeSideTyEq de me) of
                Eq2 Refl Refl -> case lookupAlgUnique ldH ldM of
                    AlgEq Refl Refl -> case ldH of
                        LookupAlg _ AlgCo -> Nothing
                        LookupAlg ld AlgInd -> case lookupVal sig ld of
                            Is (MkDecl ks cs) -> case checkLogicalKArgs sig g ts1 ks [] karH of
                                Nothing -> Nothing
                                Just lka -> case checkLogicalRuntimeType sig g L0 r rt of
                                    Nothing -> Nothing
                                    Just lrt -> case checkStratSideOk0 sig g ms e0 (tConApp d1 ts1) ctx de me of
                                        Nothing -> Nothing
                                        Just se -> case checkAltsStratOk sig g ms alts cs ctx altsH altsM of
                                            Nothing -> Nothing
                                            Just sAlts -> Just (SSCase (Is ts1) se ld lka lrt sAlts)
checkStratSideOk0 sig g ms (ECaseR _ _ e0 _ r alts) _ ctx (TyCaseR _ de _ _ ldH karH kr altsH) (MSCaseR (Is ts2) me ldM altsM) =
    case applyArgsSplit (typeOfD sig g e0 de) karH of
        Is2 (TCon d1) ts1 -> case lookupAlgIdx ldM of
            Is d2 -> case tConAppInj2 d1 ts1 d2 ts2 (modeSideTyEq de me) of
                Eq2 Refl Refl -> case lookupAlgUnique ldH ldM of
                    AlgEq Refl Refl -> case ldH of
                        LookupAlg _ AlgCo -> Nothing
                        LookupAlg ld AlgInd -> case lookupVal sig ld of
                            Is (MkDecl ks cs) -> case checkLogicalKArgs sig g ts1 ks [] karH of
                                Nothing -> Nothing
                                Just lka -> case checkLogicalKind0 sig g r kr of
                                    Nothing -> Nothing
                                    Just lkr -> case checkStratSideOk0 sig g ms e0 (tConApp d1 ts1) ctx de me of
                                        Nothing -> Nothing
                                        Just se -> case checkAltsRStratOk sig g ms alts cs ctx altsH altsM of
                                            Nothing -> Nothing
                                            Just sAlts -> Just (SSCaseR (Is ts1) se ld lka lkr sAlts)
checkStratSideOk0 sig g ms (ELet _ a e0 body) _ ctx (TyLet _ ka de db _ _) (MSLet me mb) =
    case modeSideTyEq db mb of
        Refl -> case typeOfD sig (ETerm a : g) body db of
            Is r ->
                let tryLetL1 = case checkLogicalKind1 sig g a ka of
                        Nothing -> Nothing
                        Just lka1 -> case checkStratSideOk1 sig g ms e0 a ctx de me of
                            Nothing -> Nothing
                            Just se1 -> case checkStratSideOk0 sig (ETerm a : g) (ModeL : ms) body r (SCTerm (LLiftedResult lka1) ctx) db mb of
                                Nothing -> Nothing
                                Just sb -> Just (SSLet lka1 se1 sb)
                 in case checkLogicalKind0 sig g a ka of
                        Just lka0 -> case checkStratSideOk0 sig g ms e0 a ctx de me of
                            Just se0 -> case checkStratSideOk0 sig (ETerm a : g) (ModeL : ms) body r (SCTerm (LLiftedResult lka0) ctx) db mb of
                                Nothing -> Nothing
                                Just sb -> Just (SSLet lka0 se0 sb)
                            Nothing -> tryLetL1
                        Nothing -> tryLetL1
checkStratSideOk0 _ _ _ (EFix _ _) _ _ _ (MSFix gP _) = absurd (notProgGeLogical gP)
checkStratSideOk0 sig g _ (EAbsurd r _) _ _ (TyAbsurd _ _ kr) (MSAbsurd _ _) =
    case checkLogicalKind0 sig g r kr of
        Nothing -> Nothing
        Just lkr -> Just (SSAbsurd lkr)
checkStratSideOk0 _ _ _ (EPack _ _ _) _ _ _ _ = Nothing
checkStratSideOk0 _ _ _ (EUnpack _ _ _ _ _) _ _ _ _ = Nothing
checkStratSideOk0 _ _ _ (EUnpackPack _ _ _ _ _) _ _ _ _ = Nothing
checkStratSideOk0 _ _ _ (EUnpackCase _ _ _ _) _ _ _ _ = Nothing
checkStratSideOk0 _ _ _ (EUnpackNested _ _ _ _) _ _ _ _ = Nothing
checkStratSideOk0 _ _ _ (EPrivateField _ _ _) _ _ _ _ = Nothing
checkStratSideOk0 _ _ _ (EObservedField _ _ _) _ _ _ _ = Nothing
checkStratSideOk0 _ _ _ (EObservedCase _ _ _ _ _) _ _ _ _ = Nothing
checkStratSideOk0 _ _ _ (EDelay _ _ _ _) _ _ _ (MSDelay gP _) = absurd (notProgGeLogical gP)
checkStratSideOk0 _ _ _ (EForce _ _ _) _ _ _ (MSForce gP _) = absurd (notProgGeLogical gP)
checkStratSideOk0 _ _ _ (ECoerceSize _ _) _ _ _ (MSCoerceSize gP _ _) = absurd (notProgGeLogical gP)
checkStratSideOk0 _ _ _ (ECloseCo _ _) _ _ _ (MSCloseCo gP _) = absurd (notProgGeLogical gP)
checkStratSideOk0 _ _ _ (ESizeOrdLam _ _) _ _ _ (MSSizeOrdLam gP _ _) = absurd (notProgGeLogical gP)
checkStratSideOk0 _ _ _ (ESizeOrdApp _ _) _ _ _ (MSSizeOrdApp gP _) = absurd (notProgGeLogical gP)
checkStratSideOk0 _ _ _ (ESizeSubLam _ _ _) _ _ _ (MSSizeSubLam gP _ _) = absurd (notProgGeLogical gP)
checkStratSideOk0 _ _ _ (ESizeSubApp _ _) _ _ _ (MSSizeSubApp gP _) = absurd (notProgGeLogical gP)

-- | Lift an 'L0' stratification check into 'L1' via 'SS0To1'.
checkLift0To1 ::
    foreach (sig :: Sig) (g :: List Entry) (ms :: ModeCtx) (e :: Expr) (a :: Ty) ->
    StratCtxOk sig g ->
    HasType sig g e a ->
    ModeSideOk sig g ms ModeL e a ->
    Maybe (StratSideOk sig g L1 e a)
checkLift0To1 sig g ms e a ctx ht m = case checkStratSideOk0 sig g ms e a ctx ht m of
    Nothing -> Nothing
    Just s0 -> Just (SS0To1 s0)

-- | Single-pass checker for Rank-1 ('L1') stratification over 'HasType' and 'ModeSideOk' at 'ModeL'.
checkStratSideOk1 ::
    foreach (sig :: Sig) (g :: List Entry) (ms :: ModeCtx) (e :: Expr) (a :: Ty) ->
    StratCtxOk sig g ->
    HasType sig g e a ->
    ModeSideOk sig g ms ModeL e a ->
    Maybe (StratSideOk sig g L1 e a)
checkStratSideOk1 sig g _ (EVar x) a ctx ht _ = case ht of
    TyVar l -> case lookupStratTerm sig g x a ctx l of
        MkFoundStratTerm L1 lrt -> Just (SSVar l lrt)
        MkFoundStratTerm L0 lrt -> Just (SS0To1 (SSVar l lrt))
    TyVarR l -> Just (SS0To1 (SSVarR l (lookupStratRet sig g x a ctx l)))
    TyVarTR l -> Just (SS0To1 (SSVarTR l (lookupStratTypeR sig g x a ctx l)))
checkStratSideOk1 sig g ms (ELam ModeL _ a body) _ ctx (TyLam _ ka db _) (MSLam mb) =
    case modeSideTyEq db mb of
        Refl -> case checkLogicalKind0 sig g a ka of
            Nothing -> Nothing
            Just lka -> case typeOfD sig (ETerm a : g) body db of
                Is b -> case checkStratSideOk1 sig (ETerm a : g) (ModeL : ms) body b (SCTerm (LLiftedResult lka) ctx) db mb of
                    Nothing -> Nothing
                    Just sb -> Just (SSLam lka sb)
checkStratSideOk1 sig g _ (ELam ModeP _ a body) _ ctx (TyLam _ ka db _) (MSLam _) =
    case checkLogicalKind0 sig g a ka of
        Nothing -> Nothing
        Just lka -> case typeOfD sig (ETerm a : g) body db of
            Is b -> case inferRuntimeFromHT sig (ETerm a : g) body b (RtTerm (LiftedResult ka) (stratToRtCtx sig ctx)) db of
                Nothing -> Nothing
                Just rtb -> case checkLogicalRuntimeType sig (ETerm a : g) L1 b rtb of
                    Nothing -> Nothing
                    Just lrtB -> Just (SSLamProg lka lrtB db)
checkStratSideOk1 sig g ms (ELamR ModeL _ _ a body) _ ctx (TyLamR _ ka kb db) (MSLamR mb) =
    case modeSideTyEq db mb of
        Refl -> case checkLogicalKind0 sig g a ka of
            Nothing -> Nothing
            Just lka -> case typeOfD sig (ERet a : g) body db of
                Is b -> case checkLogicalKind1 sig (ERet a : g) b kb of
                    Nothing -> Nothing
                    Just lkb -> case checkStratSideOk1 sig (ERet a : g) (ModeL : ms) body b (SCRet lka ctx) db mb of
                        Nothing -> Nothing
                        Just sb -> Just (SSLamR lka lkb sb)
checkStratSideOk1 sig g _ (ELamR ModeP _ _ a body) _ _ (TyLamR _ ka kb db) (MSLamR _) =
    case checkLogicalKind0 sig g a ka of
        Nothing -> Nothing
        Just lka -> case typeOfD sig (ERet a : g) body db of
            Is b -> case checkLogicalKind1 sig (ERet a : g) b kb of
                Nothing -> Nothing
                Just lkb -> Just (SSLamRProg lka lkb db)
checkStratSideOk1 sig g ms (ETLam ModeL KType body) _ ctx (TyTLam WfKType kb db) (MSTLam mb) =
    case modeSideTyEq db mb of
        Refl -> case typeOfD sig (EType KType : g) body db of
            Is b -> case checkLogicalKind1 sig (EType KType : g) b kb of
                Nothing -> Nothing
                Just lkb -> case checkStratSideOk1 sig (EType KType : g) (ModeL : ms) body b (SCType ctx) db mb of
                    Nothing -> Nothing
                    Just sb -> Just (SSTLamType lkb sb)
checkStratSideOk1 sig g ms (ETLam ModeL k body) _ ctx (TyTLam wk kb db) (MSTLam mb) =
    case modeSideTyEq db mb of
        Refl -> case checkLogicalWfIdxKind sig g k wk of
            Nothing -> Nothing
            Just lwik -> case typeOfD sig (EType k : g) body db of
                Is b -> case checkLogicalKind1 sig (EType k : g) b kb of
                    Nothing -> Nothing
                    Just lkb -> case checkStratSideOk1 sig (EType k : g) (ModeL : ms) body b (SCTypeIdx lwik ctx) db mb of
                        Nothing -> Nothing
                        Just sb -> Just (SSTLamIdx lwik lkb sb)
checkStratSideOk1 _ _ _ (ETLam ModeP _ _) _ _ _ _ = Nothing
checkStratSideOk1 sig g ms (EApp f arg) _ ctx ht msApp = case (ht, msApp) of
    (TyApp df da, MSApp gtm mf ma) -> case modeSideTyEq df mf of
        Refl -> case typeOfD sig g f df of
            Is (TArr tm mf0 mp a b) -> case tm of
                ModeP -> absurd (notProgGeLogical gtm)
                ModeL -> case checkStratSideOk1 sig g ms f (TArr ModeL mf0 mp a b) ctx df mf of
                    Nothing -> Nothing
                    Just sf -> case checkStratSideOk0 sig g ms arg a ctx da ma of
                        Nothing -> Nothing
                        Just sa -> Just (SSApp sf sa)
    (TyApp df _, MSAppR _ mf _) -> case modeSideTyEq df mf of {}
    (TyAppR df _, MSApp _ mf _) -> case modeSideTyEq df mf of {}
    (TyAppR df da, MSAppR gtm mf ma) -> case modeSideTyEq df mf of
        Refl -> case typeOfD sig g f df of
            Is (TPi tm vis mp a b) -> case tm of
                ModeP -> absurd (notProgGeLogical gtm)
                ModeL -> case checkStratSideOk1 sig g ms f (TPi ModeL vis mp a b) ctx df mf of
                    Nothing -> Nothing
                    Just sf -> case checkStratSideOk0 sig g ms arg a ctx da ma of
                        Nothing -> Nothing
                        Just sa -> Just (SSAppR sf sa)
checkStratSideOk1 sig g ms (ETApp f t) _ ctx (TyTApp df kt) (MSTApp gtm mf _) =
    case modeSideTyEq df mf of
        Refl -> case typeOfD sig g f df of
            Is (TAll tm mf0 k b) -> case tm of
                ModeP -> absurd (notProgGeLogical gtm)
                ModeL -> case k of
                    KType -> case checkLogicalKind0 sig g t kt of
                        Nothing -> Nothing
                        Just lkt -> case checkStratSideOk1 sig g ms f (TAll ModeL mf0 KType b) ctx df mf of
                            Nothing -> Nothing
                            Just sf -> Just (SSTAppType sf lkt)
                    KTy ka -> case checkStratSideOk1 sig g ms f (TAll ModeL mf0 (KTy ka) b) ctx df mf of
                        Nothing -> Nothing
                        Just sf -> Just (SSTAppIdx sf)
                    _ -> Nothing
checkStratSideOk1 sig g ms (ECoLam t1 t2 body) _ ctx (TyCoLam k1 k2 kb db) (MSCoLam mb) =
    case modeSideTyEq db mb of
        Refl -> case kindOfD sig g t1 k1 of
            Is ki1 -> case kindOfD sig g t2 k2 of
                Is ki2 -> case eqKind ki1 ki2 of
                    Nothing -> Nothing
                    Just Refl -> case typeOfD sig (ECoer t1 t2 : g) body db of
                        Is b -> case checkLogicalKind1 sig (ECoer t1 t2 : g) b kb of
                            Nothing -> Nothing
                            Just lkb -> case checkStratSideOk1 sig (ECoer t1 t2 : g) (ModeL : ms) body b (SCCoer ctx) db mb of
                                Nothing -> Nothing
                                Just sb -> Just (SSCoLam k1 k2 lkb sb)
checkStratSideOk1 sig g ms (ECoLamR t1 t2 body) _ ctx (TyCoLamR _ _ kb db) (MSCoLamR mb) =
    case modeSideTyEq db mb of
        Refl -> case typeOfD sig (ECoerR t1 t2 : g) body db of
            Is b -> case checkLogicalKind1 sig (ECoerR t1 t2 : g) b kb of
                Nothing -> Nothing
                Just lkb -> case checkStratSideOk1 sig (ECoerR t1 t2 : g) (ModeL : ms) body b (SCCoerR ctx) db mb of
                    Nothing -> Nothing
                    Just sb -> Just (SSCoLamR lkb sb)
checkStratSideOk1 sig g ms (ECoApp f _) _ ctx (TyCoApp df _) (MSCoApp mf) =
    case modeSideTyEq df mf of
        Refl -> case typeOfD sig g f df of
            Is (TCoArr t1 t2 b) -> case checkStratSideOk1 sig g ms f (TCoArr t1 t2 b) ctx df mf of
                Nothing -> Nothing
                Just sf -> Just (SSCoApp sf)
checkStratSideOk1 sig g ms (ECoAppR f _) _ ctx (TyCoAppR df _) (MSCoAppR mf) =
    case modeSideTyEq df mf of
        Refl -> case typeOfD sig g f df of
            Is (TCoArrR t1 t2 b) -> case checkStratSideOk1 sig g ms f (TCoArrR t1 t2 b) ctx df mf of
                Nothing -> Nothing
                Just sf -> Just (SSCoAppR sf)
checkStratSideOk1 sig g ms (ECaseMatch e0 r dm du) _ ctx ht@(TyCaseMatch de rt ddm ddu) m@(MSCaseMatch me mm mu) =
    case checkLogicalRuntimeType sig g L1 r rt of
        Just lrt -> case checkStratSideOk0 sig g ms e0 TMatchability ctx de me of
            Nothing -> Nothing
            Just se -> case checkStratSideOk1 sig g ms dm r ctx ddm mm of
                Nothing -> Nothing
                Just sm -> case checkStratSideOk1 sig g ms du r ctx ddu mu of
                    Nothing -> Nothing
                    Just su -> Just (SSCaseMatch se lrt sm su)
        Nothing -> checkLift0To1 sig g ms (ECaseMatch e0 r dm du) r ctx ht m
checkStratSideOk1 sig g ms (ECaseLit e0 r ks arms def) _ ctx ht@(TyCaseLit de rt _ lbs ddef) m@(MSCaseLit me mlbs mdef) =
    case modeSideTyEq de me of
        Refl -> case typeOfD sig g e0 de of
            Is (TPrim p) -> case checkLogicalRuntimeType sig g L1 r rt of
                Just lrt -> case checkStratSideOk0 sig g ms e0 (TPrim p) ctx de me of
                    Nothing -> Nothing
                    Just se -> case checkLitBranchesStratOk1 sig (ETerm (TPrim p) : g) (ModeL : ms) arms (shiftTy Zero r) (SCTerm LPrimitiveResult ctx) lbs mlbs of
                        Nothing -> Nothing
                        Just slbs -> case checkStratSideOk1 sig (ETerm (TPrim p) : g) (ModeL : ms) def (shiftTy Zero r) (SCTerm LPrimitiveResult ctx) ddef mdef of
                            Nothing -> Nothing
                            Just sdef -> Just (SSCaseLit se lrt slbs sdef)
                Nothing -> checkLift0To1 sig g ms (ECaseLit e0 r ks arms def) r ctx ht m
checkStratSideOk1 sig g ms (ELet _ a e0 body) _ ctx (TyLet _ ka de db _ _) (MSLet me mb) =
    case modeSideTyEq db mb of
        Refl -> case typeOfD sig (ETerm a : g) body db of
            Is r ->
                let tryLetL1 = case checkLogicalKind1 sig g a ka of
                        Nothing -> Nothing
                        Just lka1 -> case checkStratSideOk1 sig g ms e0 a ctx de me of
                            Nothing -> Nothing
                            Just se1 -> case checkStratSideOk1 sig (ETerm a : g) (ModeL : ms) body r (SCTerm (LLiftedResult lka1) ctx) db mb of
                                Nothing -> Nothing
                                Just sb -> Just (SSLet lka1 se1 sb)
                 in case checkLogicalKind0 sig g a ka of
                        Just lka0 -> case checkStratSideOk0 sig g ms e0 a ctx de me of
                            Just se0 -> case checkStratSideOk1 sig (ETerm a : g) (ModeL : ms) body r (SCTerm (LLiftedResult lka0) ctx) db mb of
                                Nothing -> Nothing
                                Just sb -> Just (SSLet lka0 se0 sb)
                            Nothing -> tryLetL1
                        Nothing -> tryLetL1
checkStratSideOk1 sig g _ (EAbsurd r _) _ _ (TyAbsurd _ _ kr) (MSAbsurd _ _) =
    case checkLogicalKind1 sig g r kr of
        Nothing -> Nothing
        Just lkr -> Just (SSAbsurd lkr)
checkStratSideOk1 sig g ms e a ctx ht m = checkLift0To1 sig g ms e a ctx ht m

-- | Check predicative universe stratification at level @lvl@ over 'HasType' and 'ModeSideOk' at 'ModeL'.
checkStratSideOk ::
    foreach (sig :: Sig) (g :: List Entry) (ms :: ModeCtx) (lvl :: Level) (e :: Expr) (a :: Ty) ->
    StratCtxOk sig g ->
    HasType sig g e a ->
    ModeSideOk sig g ms ModeL e a ->
    Maybe (StratSideOk sig g lvl e a)
checkStratSideOk sig g ms L0 e a ctx ht m = checkStratSideOk0 sig g ms e a ctx ht m
checkStratSideOk sig g ms L1 e a ctx ht m = checkStratSideOk1 sig g ms e a ctx ht m

-- | Check both 'ModeSideOk' at 'ModeL' and predicative stratification 'StratSideOk' over 'HasType'.
checkLogicalModeOk ::
    foreach (sig :: Sig) (g :: List Entry) (ms :: ModeCtx) (lvl :: Level) (e :: Expr) (a :: Ty) ->
    StratCtxOk sig g ->
    HasType sig g e a ->
    Maybe (LogicalModeOk sig g ms lvl e a)
checkLogicalModeOk sig g ms lvl e a ctx ht = case checkModeSideOk sig g ms ModeL e ht of
    Nothing -> Nothing
    Just mside -> case checkStratSideOk sig g ms lvl e a ctx ht mside of
        Nothing -> Nothing
        Just sside -> Just (MkLogicalModeOk ht mside sside)

-- | Check a closed Dependent Core expression for unified 'ModeL' + predicative level @lvl@.
checkLogicalModeOkClosed ::
    foreach (sig :: Sig) (lvl :: Level) (e :: Expr) (a :: Ty) ->
    HasType sig [] e a ->
    Maybe (LogicalModeOk sig [] [] lvl e a)
checkLogicalModeOkClosed sig lvl e a ht = checkLogicalModeOk sig [] [] lvl e a StratCtxNil ht

-- ---------------------------------------------------------------------------
-- 5. Fundamental theorem over HasType + ModeSideOk ModeL + StratSideOk
-- ---------------------------------------------------------------------------

-- | Result of evaluating all constructor fields in 'SSCon'.
data EvalModeSlotsRes (sig :: Sig) (rt :: RoleTable) (d :: Nat) (keptArgs :: List SkelTy) (slots :: List Slot) (es :: List Expr) (conCodes :: List PosCode) where
    EvalModeSlotsRes ::
        foreach (esFinal :: List Expr) ->
        FieldSteps sig (slotOrder slots) es esFinal ->
        FieldsReady ELit (slotOrder slots) esFinal ->
        InterpFieldsM ProgOpaque sig (Red0ListM ProgOpaque sig rt (instOpenSkels keptArgs (declBases sig rt d))) (Red0M ProgOpaque sig rt (SKCon d keptArgs)) conCodes esFinal ->
        EvalModeSlotsRes sig rt d keptArgs slots es conCodes

-- | Result of selecting and evaluating the @j@-th alternative in 'SSCase'.
data EvalModeAltRes (sig :: Sig) (rt :: RoleTable) (alts :: List Expr) (j :: Nat) (slots :: List Slot) (ts :: List Ty) (r :: Ty) where
    EvalModeAltRes ::
        foreach (pis :: List Ty) (alt :: Expr) ->
        Lookup alts j alt ->
        HasType sig [] alt (galtTy slots pis (tyArgs (revTys ts)) r) ->
        ValidU sig rt (eraseTy (galtTy slots pis (tyArgs (revTys ts)) r)) ->
        Red0M ProgOpaque sig rt (galtSkel slots (skel0 sig rt (galtTy slots pis (tyArgs (revTys ts)) r))) alt ->
        EvalModeAltRes sig rt alts j slots ts r

-- | Result of selecting and evaluating the @j@-th alternative in 'SSCaseR'.
data EvalModeAltRRes (sig :: Sig) (rt :: RoleTable) (alts :: List Expr) (j :: Nat) (slots :: List Slot) (ts :: List Ty) (i :: Ty) (d :: Nat) (k :: Nat) (r :: Ty) where
    EvalModeAltRRes ::
        foreach (mpis :: List Ty) (fs :: List Ty) (pis :: List Ty) (alt :: Expr) ->
        SameLenTy pis fs ->
        FieldsOf slots mpis fs ->
        Lookup alts j alt ->
        HasType sig [] alt (altTy pis fs (tyArgs (revTys ts)) i d (plus j k) ts r []) ->
        ValidU sig rt (eraseTy (altTy pis fs (tyArgs (revTys ts)) i d (plus j k) ts r [])) ->
        Red0M ProgOpaque sig rt (altRSkel fs (skel0 sig rt (altTy pis fs (tyArgs (revTys ts)) i d (plus j k) ts r []))) alt ->
        EvalModeAltRRes sig rt alts j slots ts i d k r

-- | Commutation of closing substitution with 'EIntAdd'.
closeEAtIntAdd ::
    foreach (c :: Nat) (sl :: SubList) (w :: IntWidth) (a :: Expr) (b :: Expr) ->
    closeEAt c sl (EIntAdd w a b) :~: EIntAdd w (closeEAt c sl a) (closeEAt c sl b)
closeEAtIntAdd _ SLNil _ _ _ = Refl
closeEAtIntAdd c (SLCons _ _ rest) w a b = case closeEAtIntAdd (Succ c) rest w a b of Refl -> Refl

-- | Lift closed reduction steps into the left operand of 'EIntAdd'.
stepsIntAddLeft ::
    ClosedSteps sig a a' ->
    ClosedSteps sig (EIntAdd w a b) (EIntAdd w a' b)
stepsIntAddLeft StarRefl = StarRefl
stepsIntAddLeft (StarStep st rest) = StarStep (SIntAddLeft (FieldReduces st)) (stepsIntAddLeft rest)

-- | Lift closed reduction steps into the right operand of 'EIntAdd' after the left operand is a literal.
stepsIntAddRight ::
    ClosedSteps sig b b' ->
    ClosedSteps sig (EIntAdd w (ELit (LInt n)) b) (EIntAdd w (ELit (LInt n)) b')
stepsIntAddRight StarRefl = StarRefl
stepsIntAddRight (StarStep st rest) = StarStep (SIntAddRight (FieldReduces st)) (stepsIntAddRight rest)

-- | Evaluate all constructor fields in 'SSCon' (mutually structural with 'modeFundamental').
evalModeSlots ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    foreach (g :: List Entry) (ms :: ModeCtx) (sl :: SubList) (d :: Nat) (keptArgs :: List SkelTy) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (env :: List Arg) (conCodes :: List PosCode) ->
    CloseSubM ProgOpaque sig rt g sl ->
    SlotsOk sig g slots xs kos es env ->
    SlotsModeOk sig g ms ModeL slots es ->
    SlotsStratOk sig g slots xs kos es env ->
    SlotsCodeMatch sig rt d keptArgs slots (closeTs sl xs) (closeRArgs sl kos) (closeEs sl es) (closeArgs sl env) conCodes ->
    EvalModeSlotsRes sig rt d keptArgs slots (closeEs sl es) conCodes
evalModeSlots _ _ _ _ _ _ _ sl _ _ [] [] [] [] _ _ _ SlotsNil SMNil SSlotsNil scm =
    case closeEsAtNil Zero sl of
        Refl -> case scm of
            SCMNil -> EvalModeSlotsRes [] FSRefl ReadyEnd IFNil
evalModeSlots sig rt ws ls lr g ms sl d keptArgs (SEx (KTy _) : slots) (x : xs) kos es env conCodes cs (SlotsEx _ restH) (SMEx _ restM) (SSlotsExIdx restS) scm =
    case closeTsAtCons Zero sl x xs of
        Refl -> case scm of
            SCMEx screst ->
                case closeArgsAtConsTy Zero sl x env of
                    Refl -> case evalModeSlots sig rt ws ls lr g ms sl d keptArgs slots xs kos es (ArgTy x : env) conCodes cs restH restM restS screst of
                        EvalModeSlotsRes esFinal fs rdy ifields ->
                            EvalModeSlotsRes esFinal (fieldStepsErased EraseTyK fs) (ReadyErased EraseTyK rdy) ifields
evalModeSlots sig rt ws ls lr g ms sl d keptArgs (SEq _ : slots) xs (RANom co : kos) es env conCodes cs (SlotsEq _ restH) (SMEq restM) (SSlotsEq restS) scm =
    case closeRArgsAtConsNom Zero sl co kos of
        Refl -> case scm of
            SCMEq screst ->
                case closeArgsAtConsCo Zero sl co env of
                    Refl -> case evalModeSlots sig rt ws ls lr g ms sl d keptArgs slots xs kos es (ArgCo co : env) conCodes cs restH restM restS screst of
                        EvalModeSlotsRes esFinal fs rdy ifields ->
                            EvalModeSlotsRes esFinal (fieldStepsErased EraseCo fs) (ReadyErased EraseCo rdy) ifields
evalModeSlots sig rt ws ls lr g ms sl d keptArgs (SEqR _ : slots) xs (RARep rco : kos) es env conCodes cs (SlotsEqR _ restH) (SMEqR restM) (SSlotsEqR restS) scm =
    case closeRArgsAtConsRep Zero sl rco kos of
        Refl -> case scm of
            SCMEqR screst ->
                case evalModeSlots sig rt ws ls lr g ms sl d keptArgs slots xs kos es env conCodes cs restH restM restS screst of
                    EvalModeSlotsRes esFinal fs rdy ifields ->
                        EvalModeSlotsRes esFinal (fieldStepsErased EraseCo fs) (ReadyErased EraseCo rdy) ifields
evalModeSlots sig rt ws ls lr g ms sl d keptArgs (SPrimField p : slots) xs kos (e : es) env conCodes cs (SlotsPrim de restH) (SMPrim me restM) (SSlotsPrim se restS) scm =
    case closeEsAtCons Zero sl e es of
        Refl -> case conCodes of
            [] -> case scm of {}
            _ : conCodes' -> case scm of
                SCMPrim dbpc eqCode screst ->
                    let re0 = modeFundamental sig rt ws ls lr g ms sl L0 e (TPrim p) cs de me se
                     in case closeTAtPrim Zero sl p of
                            Refl -> case primFromTagTag p of
                                Refl -> case evalModeSlots sig rt ws ls lr g ms sl d keptArgs slots xs kos es env conCodes' cs restH restM restS screst of
                                    EvalModeSlotsRes esFinal fsRest rdyRest ifRest ->
                                        case re0 of
                                            PVBare (Is l) eqL st ->
                                                let ipHead = toInterpPos sig rt d keptArgs dbpc (case eqCode of Refl -> PVBare (Is l) eqL StarRefl)
                                                 in EvalModeSlotsRes
                                                        (ELit l : esFinal)
                                                        (fieldStepsTrans (fieldStepsHere st) (fieldStepsPrim fsRest))
                                                        (ReadyPrim rdyRest)
                                                        (IFCons ipHead ifRest)
                                            PVCast (Is l) (Is r0) eqL st ->
                                                let de' = closeHasType sig rt g sl e (TPrim p) cs de
                                                    hrco = case preserveSteps sig ws (closeE sl e) (ECastR (ELit l) r0) de' st of
                                                        TyCastR TyLit h _ -> case eqL of Refl -> h
                                                        TyCastRPrim TyLit h -> case eqL of Refl -> h
                                                    ipHead = toInterpPos sig rt d keptArgs dbpc (case eqCode of Refl -> PVBare (Is l) eqL StarRefl)
                                                 in EvalModeSlotsRes
                                                        (ELit l : esFinal)
                                                        (fieldStepsTrans (fieldStepsTrans (fieldStepsHere st) (fieldStepsDropCast hrco)) (fieldStepsPrim fsRest))
                                                        (ReadyPrim rdyRest)
                                                        (IFCons ipHead ifRest)
evalModeSlots sig rt ws ls lr g ms sl d keptArgs (SField _ f : slots) xs kos (e : es) env conCodes cs (SlotsField de restH) (SMField me restM) (SSlotsField se restS) scm =
    case modeSideTyEq de me of
        Refl -> case closeEsAtCons Zero sl e es of
            Refl -> case conCodes of
                [] -> case scm of {}
                _ : conCodes' -> case scm of
                    SCMField dbpc eqCode screst ->
                        let re0 = modeFundamental sig rt ws ls lr g ms sl L0 e (substParamsD Zero env f) cs de me se
                         in case closeTAtSubstParamsD sig rt g Zero sl env f cs of
                                Refl -> case closeArgsAtConsTy Zero sl (reflect e) env of
                                    Refl -> case closeTAtReflect Zero sl e of
                                        Refl ->
                                            let ipHead = toInterpPos sig rt d keptArgs dbpc (case eqCode of Refl -> re0)
                                             in case evalModeSlots sig rt ws ls lr g ms sl d keptArgs slots xs kos es (ArgTy (reflect e) : env) conCodes' cs restH restM restS screst of
                                                    EvalModeSlotsRes esFinal fsRest rdyRest ifRest ->
                                                        EvalModeSlotsRes
                                                            (closeE sl e : esFinal)
                                                            (fieldStepsLazy LazyTm fsRest)
                                                            (ReadyLazy LazyTm rdyRest)
                                                            (IFCons ipHead ifRest)

-- | Select and evaluate the matching branch of 'SSCaseLit' (mutually structural with 'modeFundamental').
evalModeLitBranch ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    foreach (g :: List Entry) (ms :: ModeCtx) (sl :: SubList) (lvl :: Level) (idx :: Maybe Nat) (ks :: List PrimLit) (arms :: List Expr) (def :: Expr) (r :: Ty) ->
    CloseSubM ProgOpaque sig rt g sl ->
    LitBranches sig g ks arms r ->
    LitBranchesModeOk sig g ms ModeL arms ->
    LitBranchesStratOk sig g lvl arms r ->
    HasType sig g def r ->
    ModeSideOk sig g ms ModeL def r ->
    StratSideOk sig g lvl def r ->
    RedAtM ProgOpaque sig rt lvl (closeT sl r) (closeE sl (branchAt idx arms def))
evalModeLitBranch sig rt ws ls lr g ms sl lvl Nothing _ _ def r cs _ _ _ ddef mdef sdef =
    modeFundamental sig rt ws ls lr g ms sl lvl def r cs ddef mdef sdef
evalModeLitBranch sig rt ws ls lr g ms sl lvl (Just _) [] [] def r cs LBNil LBMNil LSBNil ddef mdef sdef =
    modeFundamental sig rt ws ls lr g ms sl lvl def r cs ddef mdef sdef
evalModeLitBranch sig rt ws ls lr g ms sl lvl (Just Zero) (_ : _) (a : _) _ r cs (LBCons da _) (LBMCons ma _) (LSBCons sa _) _ _ _ =
    case modeSideTyEq da ma of
        Refl -> modeFundamental sig rt ws ls lr g ms sl lvl a r cs da ma sa
evalModeLitBranch sig rt ws ls lr g ms sl lvl (Just (Succ n)) (_ : ks) (_ : arms) def r cs (LBCons _ restH) (LBMCons _ restM) (LSBCons _ restS) ddef mdef sdef =
    evalModeLitBranch sig rt ws ls lr g ms sl lvl (Just n) ks arms def r cs restH restM restS ddef mdef sdef

-- | Evaluate a peeled ordinary 'ECase' arm directly to 'Red0M ProgOpaque' with callable outer spine arrows.
evalModeAltArm ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    foreach (g :: List Entry) (ms :: ModeCtx) (sl :: SubList) (slots :: List Slot) (alt :: Expr) (a :: Ty) ->
    CloseSubM ProgOpaque sig rt g sl ->
    HasType sig g alt a ->
    AltArmModeOk sig g ms ModeL slots alt ->
    AltArmStratOk sig g slots alt a ->
    Red0M ProgOpaque sig rt (galtSkel slots (skel0 sig rt (closeT sl a))) (closeE sl alt)
evalModeAltArm sig rt ws ls lr g ms sl [] alt a cs dAlt (AltArmNil mAlt) (AltStratNil sAlt) =
    case modeSideTyEq dAlt mAlt of
        Refl -> modeFundamental sig rt ws ls lr g ms sl L0 alt a cs dAlt mAlt sAlt
evalModeAltArm sig rt ws ls lr@(MkLeastRoles rsig _) g ms sl (SEx _ : slots) (ETLam tm k' body) _ cs (TyTLam _ _ db) (AltArmEx _ mRest) (AltStratEx lwik kb sRest) =
    case altArmStratTyEq db sRest of
        Refl -> case k' of
            KType -> case lwik of {}
            KUnboxed _ -> case lwik of {}
            KFun _ _ _ -> case lwik of {}
            KCoFun _ _ _ -> case lwik of {}
            KTy ka -> case typeOfD sig (EType (KTy ka) : g) body db of
                Is b -> case closeEAtTLam Zero sl tm (KTy ka) body of
                    Refl -> case closeKAtTy Zero sl ka of
                        Refl -> case closeTAtAll Zero sl tm (TTm (EMatch Unmatchable)) (KTy ka) b of
                            Refl -> case closeEntryAtType Zero sl (KTy ka) of
                                Refl -> case closeKAtType (Succ Zero) sl of
                                    Refl ->
                                        let kb' = closeLogicalKindPre sig rt g sl [EType (KTy ka)] b KType cs kb
                                            vb' = logicalKindToValidU sig rt rsig (closeTAt (Succ Zero) sl b) (NTVTypeIdx NTVNil) kb'
                                         in RedBox
                                                (Is (ETLam tm (KTy (closeT sl ka)) (closeEAt (Succ Zero) sl body)))
                                                (BVBare (Is tm) (Is (closeT sl ka)) (Is (closeEAt (Succ Zero) sl body)) StarRefl)
                                                ( \(Is t) dTApp -> case dTApp of
                                                    TyTApp (TyTLam _ _ _) kt ->
                                                        let cs' = CSCons cs (SHIdx (Is t) kt)
                                                            rBody =
                                                                evalModeAltArm
                                                                    sig
                                                                    rt
                                                                    ws
                                                                    ls
                                                                    lr
                                                                    (EType (KTy ka) : g)
                                                                    (ModeL : ms)
                                                                    (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) (unreflect t) sl)
                                                                    slots
                                                                    body
                                                                    b
                                                                    cs'
                                                                    db
                                                                    mRest
                                                                    sRest
                                                         in case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb' of
                                                                Refl -> case skelSubstIdxTy sig rt rsig t (closeTAt (Succ Zero) sl b) (NTVTypeIdx NTVNil) kb' of
                                                                    Refl -> red0ExpandM @ProgOpaque sig rt (galtSkel slots (skel0 sig rt (instTy (closeTAt (Succ Zero) sl b) t))) (ncsSingle Refl STBeta) rBody
                                                )
evalModeAltArm sig rt ws ls lr@(MkLeastRoles rsig _) g ms sl (SEq _ : slots) (ECoLam l' rt' body) _ cs (TyCoLam _ _ _ db) (AltArmEq mRest) (AltStratEq _ _ kb sRest) =
    case altArmStratTyEq db sRest of
        Refl -> case typeOfD sig (ECoer l' rt' : g) body db of
            Is b -> case closeEAtCoLam Zero sl l' rt' body of
                Refl -> case closeTAtCoArr Zero sl l' rt' b of
                    Refl -> case closeEntryAtCoer Zero sl l' rt' of
                        Refl -> case closeKAtType (Succ Zero) sl of
                            Refl ->
                                let kb' = closeLogicalKindPre sig rt g sl [ECoer l' rt'] b KType cs kb
                                    vb' = logicalKindToValidU sig rt rsig (closeTAt (Succ Zero) sl b) (NTVCoer NTVNil) kb'
                                 in RedCoArr
                                        (Is (ECoLam (closeT sl l') (closeT sl rt') (closeEAt (Succ Zero) sl body)))
                                        (CAVBare (Is (closeT sl l')) (Is (closeT sl rt')) (Is (closeEAt (Succ Zero) sl body)) StarRefl)
                                        ( \(Is co) dCoApp -> case dCoApp of
                                            TyCoApp (TyCoLam _ _ _ _) hco ->
                                                let cs' = CSCons cs (SHCoer (Is co) hco)
                                                    rBody =
                                                        evalModeAltArm
                                                            sig
                                                            rt
                                                            ws
                                                            ls
                                                            lr
                                                            (ECoer l' rt' : g)
                                                            (ModeL : ms)
                                                            (SLCons (RANom co) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))) sl)
                                                            slots
                                                            body
                                                            b
                                                            cs'
                                                            db
                                                            mRest
                                                            sRest
                                                 in case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb' of
                                                        Refl -> case skelSubstCo sig rt rsig co (closeTAt (Succ Zero) sl b) (NTVCoer NTVNil) kb' of
                                                            Refl -> red0ExpandM @ProgOpaque sig rt (galtSkel slots (skel0 sig rt (instCo (closeTAt (Succ Zero) sl b) co))) (ncsSingle Refl SCoBeta) rBody
                                        )
evalModeAltArm sig rt ws ls lr@(MkLeastRoles rsig _) g ms sl (SEqR _ : slots) (ECoLamR l' rt' body) _ cs (TyCoLamR _ _ _ db) (AltArmEqR mRest) (AltStratEqR kb sRest) =
    case altArmStratTyEq db sRest of
        Refl -> case typeOfD sig (ECoerR l' rt' : g) body db of
            Is b -> case closeEAtCoLamR Zero sl l' rt' body of
                Refl -> case closeTAtCoArrR Zero sl l' rt' b of
                    Refl -> case closeEntryAtCoerR Zero sl l' rt' of
                        Refl -> case closeKAtType (Succ Zero) sl of
                            Refl ->
                                let kb' = closeLogicalKindPre sig rt g sl [ECoerR l' rt'] b KType cs kb
                                    vb' = logicalKindToValidU sig rt rsig (closeTAt (Succ Zero) sl b) (NTVCoerR NTVNil) kb'
                                 in RedCoArrR
                                        (Is (ECoLamR (closeT sl l') (closeT sl rt') (closeEAt (Succ Zero) sl body)))
                                        (CARBare (Is (closeT sl l')) (Is (closeT sl rt')) (Is (closeEAt (Succ Zero) sl body)) StarRefl)
                                        ( \(Is rco) dCoAppR -> case dCoAppR of
                                            TyCoAppR (TyCoLamR _ _ _ _) hrco ->
                                                let cs' = CSCons cs (SHCoerR (Is rco) hrco)
                                                    rBody =
                                                        evalModeAltArm
                                                            sig
                                                            rt
                                                            ws
                                                            ls
                                                            lr
                                                            (ECoerR l' rt' : g)
                                                            (ModeL : ms)
                                                            (SLCons (RARep rco) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))) sl)
                                                            slots
                                                            body
                                                            b
                                                            cs'
                                                            db
                                                            mRest
                                                            sRest
                                                 in case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb' of
                                                        Refl -> case skelSubstRCo sig rt rsig rco (closeTAt (Succ Zero) sl b) (NTVCoerR NTVNil) kb' of
                                                            Refl -> red0ExpandM @ProgOpaque sig rt (galtSkel slots (skel0 sig rt (instRCo (closeTAt (Succ Zero) sl b) rco))) (ncsSingle Refl SCoBetaR) rBody
                                        )
evalModeAltArm sig rt ws ls lr g ms sl (SPrimField _ : slots) (ELam tm mp a body) _ cs (TyLam _ _ db fr) (AltArmPrim mRest) (AltStratPrim ka sRest) =
    case altArmStratTyEq db sRest of
        Refl -> case typeOfD sig (ETerm a : g) body db of
            Is b -> case closeEAtLam Zero sl tm mp a body of
                Refl -> case closeTAtArr Zero sl tm (TTm (EMatch Unmatchable)) mp a (lowerTy b) of
                    Refl -> case closeTAtLower Zero sl b of
                        Refl -> case closeKAtType Zero sl of
                            Refl ->
                                let ka' = closeLogicalKind sig rt g sl a KType cs ka
                                    fr' = closeFreshTyZero Zero sl b fr
                                 in case skelUWithDropShift sig rt (lenSig sig) [] SKMatch [] (eraseTy (lowerTy (closeTAt (Succ Zero) sl b))) of
                                        Refl ->
                                            RedArr
                                                (Is (ELam tm (closeT sl mp) (closeT sl a) (closeEAt (Succ Zero) sl body)))
                                                (AVBareLam (Is tm) (Is (closeT sl mp)) (Is (closeT sl a)) (Is (closeEAt (Succ Zero) sl body)) StarRefl)
                                                ( \(Is u) dApp ru -> case dApp of
                                                    TyAppR dLam _ -> case dLam of {}
                                                    TyApp (TyLam _ _ _ _) du ->
                                                        case closeEntryAtTerm Zero sl a of
                                                            Refl ->
                                                                let cs' = CSCons cs (SHTerm (Is u) du (R1Base (LLiftedResult ka') ru))
                                                                    rBody =
                                                                        evalModeAltArm
                                                                            sig
                                                                            rt
                                                                            ws
                                                                            ls
                                                                            lr
                                                                            (ETerm a : g)
                                                                            (ModeL : ms)
                                                                            (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) u sl)
                                                                            slots
                                                                            body
                                                                            b
                                                                            cs'
                                                                            db
                                                                            mRest
                                                                            sRest
                                                                 in case lowerFresh (closeTAt (Succ Zero) sl b) fr' of
                                                                        Refl -> case substShiftTy Zero (termRepl u) (lowerTy (closeTAt (Succ Zero) sl b)) of
                                                                            Refl -> red0ExpandM @ProgOpaque sig rt (galtSkel slots (skel0 sig rt (lowerTy (closeTAt (Succ Zero) sl b)))) (ncsSingle Refl SBeta) rBody
                                                )
evalModeAltArm sig rt ws ls lr g ms sl (SField _ _ : slots) (ELam tm mp a body) _ cs (TyLam _ _ db fr) (AltArmField mRest) (AltStratField ka sRest) =
    case altArmStratTyEq db sRest of
        Refl -> case typeOfD sig (ETerm a : g) body db of
            Is b -> case closeEAtLam Zero sl tm mp a body of
                Refl -> case closeTAtArr Zero sl tm (TTm (EMatch Unmatchable)) mp a (lowerTy b) of
                    Refl -> case closeTAtLower Zero sl b of
                        Refl -> case closeKAtType Zero sl of
                            Refl ->
                                let ka' = closeLogicalKind sig rt g sl a KType cs ka
                                    fr' = closeFreshTyZero Zero sl b fr
                                 in case skelUWithDropShift sig rt (lenSig sig) [] SKMatch [] (eraseTy (lowerTy (closeTAt (Succ Zero) sl b))) of
                                        Refl ->
                                            RedArr
                                                (Is (ELam tm (closeT sl mp) (closeT sl a) (closeEAt (Succ Zero) sl body)))
                                                (AVBareLam (Is tm) (Is (closeT sl mp)) (Is (closeT sl a)) (Is (closeEAt (Succ Zero) sl body)) StarRefl)
                                                ( \(Is u) dApp ru -> case dApp of
                                                    TyAppR dLam _ -> case dLam of {}
                                                    TyApp (TyLam _ _ _ _) du ->
                                                        case closeEntryAtTerm Zero sl a of
                                                            Refl ->
                                                                let cs' = CSCons cs (SHTerm (Is u) du (R1Base (LLiftedResult ka') ru))
                                                                    rBody =
                                                                        evalModeAltArm
                                                                            sig
                                                                            rt
                                                                            ws
                                                                            ls
                                                                            lr
                                                                            (ETerm a : g)
                                                                            (ModeL : ms)
                                                                            (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) u sl)
                                                                            slots
                                                                            body
                                                                            b
                                                                            cs'
                                                                            db
                                                                            mRest
                                                                            sRest
                                                                 in case lowerFresh (closeTAt (Succ Zero) sl b) fr' of
                                                                        Refl -> case substShiftTy Zero (termRepl u) (lowerTy (closeTAt (Succ Zero) sl b)) of
                                                                            Refl -> red0ExpandM @ProgOpaque sig rt (galtSkel slots (skel0 sig rt (lowerTy (closeTAt (Succ Zero) sl b)))) (ncsSingle Refl SBeta) rBody
                                                )
evalModeAltArm sig rt ws ls lr@(MkLeastRoles rsig _) g ms sl (SField _ _ : slots) (ELamR tm vis mp a body) _ cs (TyLamR _ _ _ db) (AltArmFieldR mRest) (AltStratFieldR _ kb sRest) =
    case altArmStratTyEq db sRest of
        Refl -> case typeOfD sig (ERet a : g) body db of
            Is b -> case closeEAtLamR Zero sl tm vis mp a body of
                Refl -> case closeTAtRetFun Zero sl tm vis mp a b of
                    Refl -> case closeKAtType Zero sl of
                        Refl -> case retFunView tm vis (closeT sl mp) (closeT sl a) (closeTAt (Succ Zero) sl b) of
                            RequiredUnused fr' ->
                                case skelUWithDropShift sig rt (lenSig sig) [] SKMatch [] (eraseTy (lowerTy (closeTAt (Succ Zero) sl b))) of
                                    Refl ->
                                        RedArr
                                            (Is (ELamR tm Required (closeT sl mp) (closeT sl a) (closeEAt (Succ Zero) sl body)))
                                            (AVBareLamR (Is tm) (Is Required) (Is (closeT sl mp)) (Is (closeT sl a)) (Is (closeEAt (Succ Zero) sl body)) StarRefl)
                                            ( \(Is u) dApp ru ->
                                                let du = appLamRArg sig tm Required (closeT sl mp) (closeT sl a) (closeEAt (Succ Zero) sl body) dApp
                                                 in case closeEntryAtRet Zero sl a of
                                                        Refl ->
                                                            let cs' = CSCons cs (SHRet (Is u) du ru)
                                                                rBody =
                                                                    evalModeAltArm
                                                                        sig
                                                                        rt
                                                                        ws
                                                                        ls
                                                                        lr
                                                                        (ERet a : g)
                                                                        (ModeL : ms)
                                                                        (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) u sl)
                                                                        slots
                                                                        body
                                                                        b
                                                                        cs'
                                                                        db
                                                                        mRest
                                                                        sRest
                                                             in case lowerFresh (closeTAt (Succ Zero) sl b) fr' of
                                                                    Refl -> case substShiftTy Zero (termRepl u) (lowerTy (closeTAt (Succ Zero) sl b)) of
                                                                        Refl -> red0ExpandM @ProgOpaque sig rt (galtSkel slots (skel0 sig rt (lowerTy (closeTAt (Succ Zero) sl b)))) (ncsSingle Refl SBetaR) rBody
                                            )
                            KeptRetained ->
                                case closeEntryAtRet Zero sl a of
                                    Refl -> case closeKAtType (Succ Zero) sl of
                                        Refl ->
                                            let kb' = closeLogicalKindPre sig rt g sl [ERet a] b KType cs kb
                                                vb' = logicalKindToValidU sig rt rsig (closeTAt (Succ Zero) sl b) (NTVRet NTVNil) kb'
                                             in RedArr
                                                    (Is (ELamR tm vis (closeT sl mp) (closeT sl a) (closeEAt (Succ Zero) sl body)))
                                                    (AVBareLamR (Is tm) (Is vis) (Is (closeT sl mp)) (Is (closeT sl a)) (Is (closeEAt (Succ Zero) sl body)) StarRefl)
                                                    ( \(Is u) dApp ru ->
                                                        let du = appLamRArg sig tm vis (closeT sl mp) (closeT sl a) (closeEAt (Succ Zero) sl body) dApp
                                                            cs' = CSCons cs (SHRet (Is u) du ru)
                                                            rBody =
                                                                evalModeAltArm
                                                                    sig
                                                                    rt
                                                                    ws
                                                                    ls
                                                                    lr
                                                                    (ERet a : g)
                                                                    (ModeL : ms)
                                                                    (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) u sl)
                                                                    slots
                                                                    body
                                                                    b
                                                                    cs'
                                                                    db
                                                                    mRest
                                                                    sRest
                                                         in case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb' of
                                                                Refl -> case skelSubstIndex sig rt rsig u (closeTAt (Succ Zero) sl b) (NTVRet NTVNil) kb' of
                                                                    Refl -> red0ExpandM @ProgOpaque sig rt (galtSkel slots (skel0 sig rt (instTm (closeTAt (Succ Zero) sl b) u))) (ncsSingle Refl SBetaR) rBody
                                                    )
evalModeAltArm _ _ _ _ _ _ _ _ _ _ _ _ _ (AltArmProg gP _) _ = absurd (notProgGeLogical gP)

-- | Select and evaluate the @j@-th alternative of 'SSCase'.
evalModeAlt ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    foreach (g :: List Entry) (ms :: ModeCtx) (sl :: SubList) (q :: Ty) (j :: Nat) (alts :: List Expr) (csCons :: List Con) (slots :: List Slot) (ts :: List Ty) (r :: Ty) ->
    CloseSubM ProgOpaque sig rt g sl ->
    Lookup csCons j (MkCon slots) ->
    AltsOk sig g q alts csCons ts r ->
    AltsModeOk sig g ms ModeL alts csCons ->
    AltsStratOk sig g alts csCons ->
    EvalModeAltRes sig rt (closeEs sl alts) j slots (closeTs sl ts) (closeT sl r)
evalModeAlt sig rt ws ls lr@(MkLeastRoles rsig _) g ms sl q Zero (alt : alts) (MkCon slots : _) _ ts r cs LHere (AltsCons sm dalt _) (AMCons malt _) (ASCons salt _) =
    case altArmStratTyEq dalt salt of
        Refl -> case slotMultsPis q slots (tyArgs (revTys ts)) sm of
            Is pis -> case closeEsAtCons Zero sl alt alts of
                Refl -> case closeTAtGAltTy sig rt g Zero sl slots pis ts r cs of
                    Refl ->
                        let armTy = galtTy slots pis (tyArgs (revTys ts)) r
                            dalt' = closeHasType sig rt g sl alt armTy cs dalt
                            lrtAlt = closeLogicalRuntime sig rt g sl armTy cs (altArmStratRegularity0 sig g alt armTy dalt salt)
                            vAlt = logicalRuntimeToValidU sig rt rsig (galtTy slots (closeSlotPisAt Zero sl slots pis) (tyArgs (revTys (closeTs sl ts))) (closeT sl r)) NTVNil lrtAlt
                            rAlt = evalModeAltArm sig rt ws ls lr g ms sl slots alt armTy cs dalt malt salt
                         in EvalModeAltRes (closeSlotPisAt Zero sl slots pis) (closeE sl alt) LHere dalt' vAlt rAlt
evalModeAlt sig rt ws ls lr g ms sl q (Succ j) (alt : alts) (_ : csCons) slots ts r cs (LThere lcon) (AltsCons _ _ restH) (AMCons _ restM) (ASCons _ restS) =
    case closeEsAtCons Zero sl alt alts of
        Refl -> case evalModeAlt sig rt ws ls lr g ms sl q j alts csCons slots ts r cs lcon restH restM restS of
            EvalModeAltRes pis alt' lalt dalt' vAlt rAlt -> EvalModeAltRes pis alt' (LThere lalt) dalt' vAlt rAlt

-- | Evaluate a peeled retained 'ECaseR' arm directly to 'Red0M ProgOpaque' with callable outer field arrows.
evalModeAltRArm ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    foreach (g :: List Entry) (ms :: ModeCtx) (sl :: SubList) (fs :: List Ty) (alt :: Expr) (a :: Ty) ->
    CloseSubM ProgOpaque sig rt g sl ->
    HasType sig g alt a ->
    AltRArmModeOk sig g ms ModeL fs alt ->
    AltRArmStratOk sig g fs alt a ->
    Red0M ProgOpaque sig rt (altRSkel fs (skel0 sig rt (closeT sl a))) (closeE sl alt)
evalModeAltRArm sig rt ws ls lr@(MkLeastRoles rsig _) g ms sl [] (ECoLam l rt' body) _ cs (TyCoLam _ _ _ db) (AltRArmCo mBody) (AltRStratCo _ _ kb sBody) =
    case modeSideTyEq db mBody of
        Refl -> case stratSideTyEq db sBody of
            Refl -> case typeOfD sig (ECoer l rt' : g) body db of
                Is b -> case closeEAtCoLam Zero sl l rt' body of
                    Refl -> case closeTAtCoArr Zero sl l rt' b of
                        Refl -> case closeEntryAtCoer Zero sl l rt' of
                            Refl -> case closeKAtType (Succ Zero) sl of
                                Refl ->
                                    let kb' = closeLogicalKindPre sig rt g sl [ECoer l rt'] b KType cs kb
                                        vb' = logicalKindToValidU sig rt rsig (closeTAt (Succ Zero) sl b) (NTVCoer NTVNil) kb'
                                     in RedCoArr
                                            (Is (ECoLam (closeT sl l) (closeT sl rt') (closeEAt (Succ Zero) sl body)))
                                            (CAVBare (Is (closeT sl l)) (Is (closeT sl rt')) (Is (closeEAt (Succ Zero) sl body)) StarRefl)
                                            ( \(Is co) dCoApp -> case dCoApp of
                                                TyCoApp (TyCoLam _ _ _ _) hco ->
                                                    let cs' = CSCons cs (SHCoer (Is co) hco)
                                                        rBody =
                                                            modeFundamental
                                                                sig
                                                                rt
                                                                ws
                                                                ls
                                                                lr
                                                                (ECoer l rt' : g)
                                                                (ModeL : ms)
                                                                (SLCons (RANom co) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))) sl)
                                                                L0
                                                                body
                                                                b
                                                                cs'
                                                                db
                                                                mBody
                                                                sBody
                                                     in case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb' of
                                                            Refl -> case skelSubstCo sig rt rsig co (closeTAt (Succ Zero) sl b) (NTVCoer NTVNil) kb' of
                                                                Refl -> red0ExpandM @ProgOpaque sig rt (skel0 sig rt (instCo (closeTAt (Succ Zero) sl b) co)) (ncsSingle Refl SCoBeta) rBody
                                            )
evalModeAltRArm sig rt ws ls lr@(MkLeastRoles rsig _) g ms sl (_ : fs) (ELamR tm vis mp a body) _ cs (TyLamR _ _ _ db) (AltRArmField mRest) (AltRStratField _ kb sRest) =
    case altRArmStratTyEq db sRest of
        Refl -> case typeOfD sig (ERet a : g) body db of
            Is b -> case closeEAtLamR Zero sl tm vis mp a body of
                Refl -> case closeTAtRetFun Zero sl tm vis mp a b of
                    Refl -> case closeKAtType Zero sl of
                        Refl -> case retFunView tm vis (closeT sl mp) (closeT sl a) (closeTAt (Succ Zero) sl b) of
                            RequiredUnused fr' ->
                                case skelUWithDropShift sig rt (lenSig sig) [] SKMatch [] (eraseTy (lowerTy (closeTAt (Succ Zero) sl b))) of
                                    Refl ->
                                        RedArr
                                            (Is (ELamR tm Required (closeT sl mp) (closeT sl a) (closeEAt (Succ Zero) sl body)))
                                            (AVBareLamR (Is tm) (Is Required) (Is (closeT sl mp)) (Is (closeT sl a)) (Is (closeEAt (Succ Zero) sl body)) StarRefl)
                                            ( \(Is u) dApp ru ->
                                                let du = appLamRArg sig tm Required (closeT sl mp) (closeT sl a) (closeEAt (Succ Zero) sl body) dApp
                                                 in case closeEntryAtRet Zero sl a of
                                                        Refl ->
                                                            let cs' = CSCons cs (SHRet (Is u) du ru)
                                                                rBody =
                                                                    evalModeAltRArm
                                                                        sig
                                                                        rt
                                                                        ws
                                                                        ls
                                                                        lr
                                                                        (ERet a : g)
                                                                        (ModeL : ms)
                                                                        (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) u sl)
                                                                        fs
                                                                        body
                                                                        b
                                                                        cs'
                                                                        db
                                                                        mRest
                                                                        sRest
                                                             in case lowerFresh (closeTAt (Succ Zero) sl b) fr' of
                                                                    Refl -> case substShiftTy Zero (termRepl u) (lowerTy (closeTAt (Succ Zero) sl b)) of
                                                                        Refl -> red0ExpandM @ProgOpaque sig rt (altRSkel fs (skel0 sig rt (lowerTy (closeTAt (Succ Zero) sl b)))) (ncsSingle Refl SBetaR) rBody
                                            )
                            KeptRetained ->
                                case closeEntryAtRet Zero sl a of
                                    Refl -> case closeKAtType (Succ Zero) sl of
                                        Refl ->
                                            let kb' = closeLogicalKindPre sig rt g sl [ERet a] b KType cs kb
                                                vb' = logicalKindToValidU sig rt rsig (closeTAt (Succ Zero) sl b) (NTVRet NTVNil) kb'
                                             in RedArr
                                                    (Is (ELamR tm vis (closeT sl mp) (closeT sl a) (closeEAt (Succ Zero) sl body)))
                                                    (AVBareLamR (Is tm) (Is vis) (Is (closeT sl mp)) (Is (closeT sl a)) (Is (closeEAt (Succ Zero) sl body)) StarRefl)
                                                    ( \(Is u) dApp ru ->
                                                        let du = appLamRArg sig tm vis (closeT sl mp) (closeT sl a) (closeEAt (Succ Zero) sl body) dApp
                                                            cs' = CSCons cs (SHRet (Is u) du ru)
                                                            rBody =
                                                                evalModeAltRArm
                                                                    sig
                                                                    rt
                                                                    ws
                                                                    ls
                                                                    lr
                                                                    (ERet a : g)
                                                                    (ModeL : ms)
                                                                    (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) u sl)
                                                                    fs
                                                                    body
                                                                    b
                                                                    cs'
                                                                    db
                                                                    mRest
                                                                    sRest
                                                         in case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb' of
                                                                Refl -> case skelSubstIndex sig rt rsig u (closeTAt (Succ Zero) sl b) (NTVRet NTVNil) kb' of
                                                                    Refl -> red0ExpandM @ProgOpaque sig rt (altRSkel fs (skel0 sig rt (instTm (closeTAt (Succ Zero) sl b) u))) (ncsSingle Refl SBetaR) rBody
                                                    )
evalModeAltRArm _ _ _ _ _ _ _ _ _ _ _ _ _ (AltRArmProg gP _) _ = absurd (notProgGeLogical gP)

-- | Select and evaluate the @j@-th alternative of 'SSCaseR'.
evalModeAltR ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    foreach (g :: List Entry) (ms :: ModeCtx) (sl :: SubList) (q :: Ty) (j :: Nat) (alts :: List Expr) (csCons :: List Con) (slots :: List Slot) (ts :: List Ty) (i :: Ty) (d :: Nat) (k :: Nat) (r :: Ty) ->
    CloseSubM ProgOpaque sig rt g sl ->
    Lookup csCons j (MkCon slots) ->
    AltsROk sig g q alts csCons ts i d k r ->
    AltsRModeOk sig g ms ModeL alts csCons ->
    AltsRStratOk sig g alts csCons ->
    EvalModeAltRRes sig rt (closeEs sl alts) j slots (closeTs sl ts) (closeT sl i) d k (closeT sl r)
evalModeAltR sig rt ws ls lr@(MkLeastRoles rsig _) g ms sl q Zero (alt : alts) (MkCon slots : _) _ ts i d k r cs LHere (AltsRCons fo1 fm dalt _) (AMRCons fo2 malt _) (ASRCons fo3 salt _) =
    case fieldsOfUnique fo1 fo2 of
        Eq2 Refl Refl -> case fieldsOfUnique fo1 fo3 of
            Eq2 Refl Refl -> case altRArmStratTyEq dalt salt of
                Refl -> case closeEsAtCons Zero sl alt alts of
                    Refl -> case fieldsOfVal slots fo1 of
                        Is2 mpis fs -> case fieldMultsPis q mpis (tyArgs (revTys ts)) fm of
                            Is pis -> case closeTAtAltTy @d @k sig rt g Zero sl pis fs (tyArgs (revTys ts)) i ts r [] cs of
                                Refl -> case closeArgsAtTyArgs Zero sl (revTys ts) of
                                    Refl -> case closeTsAtRevTys Zero sl ts of
                                        Refl -> case closeTsAtNil Zero sl of
                                            Refl ->
                                                let armTy = altTy pis fs (tyArgs (revTys ts)) i d k ts r []
                                                    dalt' = closeHasType sig rt g sl alt armTy cs dalt
                                                    lrtAlt = closeLogicalRuntime sig rt g sl armTy cs (altRArmStratRegularity0 sig g alt armTy dalt salt)
                                                    vAlt = logicalRuntimeToValidU sig rt rsig (altTy (closeFieldPisAt Zero sl pis) fs (tyArgs (revTys (closeTs sl ts))) (closeT sl i) d k (closeTs sl ts) (closeT sl r) []) NTVNil lrtAlt
                                                    rAlt = evalModeAltRArm sig rt ws ls lr g ms sl fs alt armTy cs dalt malt salt
                                                 in EvalModeAltRRes mpis fs (closeFieldPisAt Zero sl pis) (closeE sl alt) (sameLenCloseFieldPis Zero sl pis fs (sameLenFieldMults fo1 fm)) fo1 LHere dalt' vAlt rAlt
evalModeAltR sig rt ws ls lr g ms sl q (Succ j) (alt : alts) (_ : csCons) slots ts i d k r cs (LThere lcon) (AltsRCons _ _ _ restH) (AMRCons _ _ restM) (ASRCons _ _ restS) =
    case closeEsAtCons Zero sl alt alts of
        Refl -> case evalModeAltR sig rt ws ls lr g ms sl q j alts csCons slots ts i d (Succ k) r cs lcon restH restM restS of
            EvalModeAltRRes mpis fs pis alt' slen fo lalt dalt' vAlt rAlt ->
                case plusSuccR' j k of
                    Refl -> EvalModeAltRRes mpis fs pis alt' slen fo (LThere lalt) dalt' vAlt rAlt

-- | Fundamental theorem of logical relations directly over 'HasType', 'ModeSideOk' at 'ModeL', and 'StratSideOk'.
modeFundamental ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    foreach (g :: List Entry) (ms :: ModeCtx) (sl :: SubList) (lvl :: Level) (e :: Expr) (a :: Ty) ->
    CloseSubM ProgOpaque sig rt g sl ->
    HasType sig g e a ->
    ModeSideOk sig g ms ModeL e a ->
    StratSideOk sig g lvl e a ->
    RedAtM ProgOpaque sig rt lvl (closeT sl a) (closeE sl e)
modeFundamental sig rt _ _ (MkLeastRoles rsig _) g _ sl lvl (EVar x) a cs _ _ (SSVar l lrt) =
    case closeVar sig rt g sl x cs l of
        CloseVarRes _ hit -> case closeEntryAtTerm Zero sl a of
            Refl -> case hit of
                SHTerm _ _ r1 -> case lvl of
                    L1 -> r1
                    L0 ->
                        red1ToRed0
                            sig
                            rt
                            rsig
                            (closeT sl a)
                            (skel0 sig rt (closeT sl a))
                            (closeE sl (EVar x))
                            Refl
                            (closeLogicalRuntime sig rt g sl a cs lrt)
                            r1
modeFundamental sig rt _ _ _ g _ sl L0 (EVar x) a cs _ _ (SSVarR l _) =
    case closeVar sig rt g sl x cs l of
        CloseVarRes _ hit -> case closeEntryAtRet Zero sl a of
            Refl -> case hit of
                SHRet _ _ r0 -> r0
modeFundamental sig rt _ _ _ g _ sl L0 (EVar x) a cs _ _ (SSVarTR l _) =
    case closeVar sig rt g sl x cs l of
        CloseVarRes _ hit -> case closeEntryAtTypeR Zero sl a of
            Refl -> case hit of
                SHTypeR _ _ _ r0 -> r0
modeFundamental _ _ _ _ _ _ _ sl L0 (EMatch m) TMatchability _ _ _ SSMatch =
    case closeEAtMatch Zero sl m of
        Refl -> case closeTAtMatch Zero sl of
            Refl -> MVBare (Is m) StarRefl
modeFundamental _ _ _ _ _ _ _ sl L0 EMultOne TMultiplicity _ _ _ SSMultOne =
    case closeEAtMultOne Zero sl of
        Refl -> case closeTAtMultiplicity Zero sl of
            Refl -> MLVOneBare StarRefl
modeFundamental _ _ _ _ _ _ _ sl L0 EMultMany TMultiplicity _ _ _ SSMultMany =
    case closeEAtMultMany Zero sl of
        Refl -> case closeTAtMultiplicity Zero sl of
            Refl -> MLVManyBare StarRefl
modeFundamental _ _ _ _ _ _ _ sl L0 (EMultMul p q) TMultiplicity _ _ _ (SSMultMul _ _) =
    case closeEAtMultMul Zero sl p q of
        Refl -> case closeTAtMultiplicity Zero sl of
            Refl -> MLVMulBare (Is (closeE sl p)) (Is (closeE sl q)) StarRefl
modeFundamental sig rt ws ls lr g ms sl L0 (EIntAdd w a b) (TPrim PInt) cs ht m (SSIntAdd sa sb) =
    case (ht, m) of
        (TyIntAdd da db, MSIntAdd ma mb) ->
            case closeEAtIntAdd Zero sl w a b of
                Refl -> case closeTAtPrim Zero sl PInt of
                    Refl -> case primFromTagTag PInt of
                        Refl ->
                            let reA = modeFundamental sig rt ws ls lr g ms sl L0 a (TPrim PInt) cs da ma sa
                                reB = modeFundamental sig rt ws ls lr g ms sl L0 b (TPrim PInt) cs db mb sb
                                da' = closeHasType sig rt g sl a (TPrim PInt) cs da
                                db' = closeHasType sig rt g sl b (TPrim PInt) cs db
                             in case reA of
                                    PVBare (Is lA) eqA stA -> case lA of
                                        LInt nA -> case eqA of
                                            Refl -> finishRight nA (stepsIntAddLeft stA) reB db'
                                        LChar _ -> case eqA of {}
                                        LWord _ -> case eqA of {}
                                        LBigNat _ -> case eqA of {}
                                        LFloat _ -> case eqA of {}
                                        LDouble _ -> case eqA of {}
                                        LUnit -> case eqA of {}
                                    PVCast (Is lA) (Is r0A) eqA stA -> case lA of
                                        LInt nA -> case eqA of
                                            Refl ->
                                                let hrcoA = case preserveSteps sig ws (closeE sl a) (ECastR (ELit (LInt nA)) r0A) da' stA of
                                                        TyCastR TyLit h _ -> h
                                                        TyCastRPrim TyLit h -> h
                                                 in finishRight nA (stepsTrans (stepsIntAddLeft stA) (stepsSingle (SIntAddLeft (FieldDropsCast hrcoA)))) reB db'
                                        LChar _ -> case eqA of {}
                                        LWord _ -> case eqA of {}
                                        LBigNat _ -> case eqA of {}
                                        LFloat _ -> case eqA of {}
                                        LDouble _ -> case eqA of {}
                                        LUnit -> case eqA of {}
  where
    finishRight ::
        foreach (nA :: Signed) ->
        ClosedSteps sig (EIntAdd w (closeE sl a) (closeE sl b)) (EIntAdd w (ELit (LInt nA)) (closeE sl b)) ->
        RedPrim sig PInt (closeE sl b) ->
        HasType sig [] (closeE sl b) (TPrim PInt) ->
        RedPrim sig PInt (EIntAdd w (closeE sl a) (closeE sl b))
    finishRight nA stepL reB db' = case reB of
        PVBare (Is lB) eqB stB -> case lB of
            LInt nB -> case eqB of
                Refl ->
                    let stepAll = stepsTrans (stepsTrans stepL (stepsIntAddRight stB)) (stepsSingle SIntAddValues)
                     in PVBare (Is (LInt (addMachineInt w nA nB))) Refl stepAll
            LChar _ -> case eqB of {}
            LWord _ -> case eqB of {}
            LBigNat _ -> case eqB of {}
            LFloat _ -> case eqB of {}
            LDouble _ -> case eqB of {}
            LUnit -> case eqB of {}
        PVCast (Is lB) (Is r0B) eqB stB -> case lB of
            LInt nB -> case eqB of
                Refl ->
                    let hrcoB = case preserveSteps sig ws (closeE sl b) (ECastR (ELit (LInt nB)) r0B) db' stB of
                            TyCastR TyLit h _ -> h
                            TyCastRPrim TyLit h -> h
                        stepR = stepsTrans (stepsIntAddRight stB) (stepsSingle (SIntAddRight (FieldDropsCast hrcoB)))
                        stepAll = stepsTrans (stepsTrans stepL stepR) (stepsSingle SIntAddValues)
                     in PVBare (Is (LInt (addMachineInt w nA nB))) Refl stepAll
            LChar _ -> case eqB of {}
            LWord _ -> case eqB of {}
            LBigNat _ -> case eqB of {}
            LFloat _ -> case eqB of {}
            LDouble _ -> case eqB of {}
            LUnit -> case eqB of {}
modeFundamental _ _ _ _ _ _ _ sl L0 (ELit l) (TPrim p) _ _ _ SSLit =
    case closeEAtLit Zero sl l of
        Refl -> case closeTAtPrim Zero sl p of
            Refl -> case primFromTagTag p of
                Refl -> PVBare (Is l) Refl StarRefl
modeFundamental sig rt ws ls lr g ms sl lvl (ELam ModeL mp a body) _ cs ht m (SSLam ka sb) =
    case (ht, m) of
        (TyLam _ _ db fr, MSLam mb) ->
            case modeSideTyEq db mb of
                Refl -> case stratSideTyEq db sb of
                    Refl -> case typeOfD sig (ETerm a : g) body db of
                        Is b -> case closeEAtLam Zero sl ModeL mp a body of
                            Refl -> case closeTAtArr Zero sl ModeL (TTm (EMatch Unmatchable)) mp a (lowerTy b) of
                                Refl -> case closeTAtLower Zero sl b of
                                    Refl -> case closeKAtType Zero sl of
                                        Refl ->
                                            let ka' = closeLogicalKind sig rt g sl a KType cs ka
                                                fr' = closeFreshTyZero Zero sl b fr
                                             in case lvl of
                                                    L0 ->
                                                        case skelUWithDropShift sig rt (lenSig sig) [] SKMatch [] (eraseTy (lowerTy (closeTAt (Succ Zero) sl b))) of
                                                            Refl ->
                                                                RedArr
                                                                    (Is (ELam ModeL (closeT sl mp) (closeT sl a) (closeEAt (Succ Zero) sl body)))
                                                                    (AVBareLam (Is ModeL) (Is (closeT sl mp)) (Is (closeT sl a)) (Is (closeEAt (Succ Zero) sl body)) StarRefl)
                                                                    ( \(Is u) dApp ru -> case dApp of
                                                                        TyAppR dLam _ -> case dLam of {}
                                                                        TyApp (TyLam _ _ _ _) du ->
                                                                            case closeEntryAtTerm Zero sl a of
                                                                                Refl ->
                                                                                    let cs' = CSCons cs (SHTerm (Is u) du (R1Base (LLiftedResult ka') ru))
                                                                                        rBody =
                                                                                            modeFundamental
                                                                                                sig
                                                                                                rt
                                                                                                ws
                                                                                                ls
                                                                                                lr
                                                                                                (ETerm a : g)
                                                                                                (ModeL : ms)
                                                                                                (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) u sl)
                                                                                                L0
                                                                                                body
                                                                                                b
                                                                                                cs'
                                                                                                db
                                                                                                mb
                                                                                                sb
                                                                                     in case lowerFresh (closeTAt (Succ Zero) sl b) fr' of
                                                                                            Refl -> case substShiftTy Zero (termRepl u) (lowerTy (closeTAt (Succ Zero) sl b)) of
                                                                                                Refl -> red0ExpandM @ProgOpaque sig rt (skel0 sig rt (lowerTy (closeTAt (Succ Zero) sl b))) (ncsSingle Refl SBeta) rBody
                                                                    )
                                                    L1 ->
                                                        R1Arr
                                                            (Is (ELam ModeL (closeT sl mp) (closeT sl a) (closeEAt (Succ Zero) sl body)))
                                                            (BAVLam (Is ModeL) (Is (closeT sl mp)) (Is (closeT sl a)) (Is (closeEAt (Succ Zero) sl body)) StarRefl)
                                                            ka'
                                                            ( \(Is u) dApp ru -> case dApp of
                                                                TyAppR dLam _ -> case dLam of {}
                                                                TyApp (TyLam _ _ _ _) du ->
                                                                    case closeEntryAtTerm Zero sl a of
                                                                        Refl ->
                                                                            let cs' = CSCons cs (SHTerm (Is u) du (R1Base (LLiftedResult ka') ru))
                                                                                rBody =
                                                                                    modeFundamental
                                                                                        sig
                                                                                        rt
                                                                                        ws
                                                                                        ls
                                                                                        lr
                                                                                        (ETerm a : g)
                                                                                        (ModeL : ms)
                                                                                        (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) u sl)
                                                                                        L1
                                                                                        body
                                                                                        b
                                                                                        cs'
                                                                                        db
                                                                                        mb
                                                                                        sb
                                                                             in case lowerFresh (closeTAt (Succ Zero) sl b) fr' of
                                                                                    Refl -> case substShiftTy Zero (termRepl u) (lowerTy (closeTAt (Succ Zero) sl b)) of
                                                                                        Refl -> red1Expand sig rt (lowerTy (closeTAt (Succ Zero) sl b)) (ncsSingle Refl SBeta) rBody
                                                            )
modeFundamental sig rt _ _ _ g _ sl lvl (ELam ModeP mp a body) _ cs ht m (SSLamProg ka _ db2) =
    case (ht, m) of
        (TyLam _ _ db1 _, MSLam _) ->
            case tyUnique db1 db2 of
                Refl -> case typeOfD sig (ETerm a : g) body db1 of
                    Is b -> case closeEAtLam Zero sl ModeP mp a body of
                        Refl -> case closeTAtArr Zero sl ModeP (TTm (EMatch Unmatchable)) mp a (lowerTy b) of
                            Refl -> case closeTAtLower Zero sl b of
                                Refl -> case closeKAtType Zero sl of
                                    Refl ->
                                        let ka' = closeLogicalKind sig rt g sl a KType cs ka
                                         in case lvl of
                                                L0 ->
                                                    case skelUWithDropShift sig rt (lenSig sig) [] SKMatch [] (eraseTy (lowerTy (closeTAt (Succ Zero) sl b))) of
                                                        Refl ->
                                                            RedThunk
                                                                (Is (ELam ModeP (closeT sl mp) (closeT sl a) (closeEAt (Succ Zero) sl body)))
                                                                (AVBareLam (Is ModeP) (Is (closeT sl mp)) (Is (closeT sl a)) (Is (closeEAt (Succ Zero) sl body)) StarRefl)
                                                L1 ->
                                                    R1ArrThunk
                                                        (Is (ELam ModeP (closeT sl mp) (closeT sl a) (closeEAt (Succ Zero) sl body)))
                                                        (BAVLam (Is ModeP) (Is (closeT sl mp)) (Is (closeT sl a)) (Is (closeEAt (Succ Zero) sl body)) StarRefl)
                                                        ka'
modeFundamental sig rt ws ls lr@(MkLeastRoles rsig _) g ms sl lvl (ELamR ModeL vis mp a body) _ cs ht m (SSLamR ka kb sb) =
    case (ht, m) of
        (TyLamR _ _ _ db, MSLamR mb) ->
            case modeSideTyEq db mb of
                Refl -> case stratSideTyEq db sb of
                    Refl -> case typeOfD sig (ERet a : g) body db of
                        Is b -> case closeEAtLamR Zero sl ModeL vis mp a body of
                            Refl -> case closeTAtRetFun Zero sl ModeL vis mp a b of
                                Refl -> case closeKAtType Zero sl of
                                    Refl ->
                                        let ka' = closeLogicalKind sig rt g sl a KType cs ka
                                         in case retFunView ModeL vis (closeT sl mp) (closeT sl a) (closeTAt (Succ Zero) sl b) of
                                                RequiredUnused fr' -> case lvl of
                                                    L0 ->
                                                        case skelUWithDropShift sig rt (lenSig sig) [] SKMatch [] (eraseTy (lowerTy (closeTAt (Succ Zero) sl b))) of
                                                            Refl ->
                                                                RedArr
                                                                    (Is (ELamR ModeL Required (closeT sl mp) (closeT sl a) (closeEAt (Succ Zero) sl body)))
                                                                    (AVBareLamR (Is ModeL) (Is Required) (Is (closeT sl mp)) (Is (closeT sl a)) (Is (closeEAt (Succ Zero) sl body)) StarRefl)
                                                                    ( \(Is u) dApp ru ->
                                                                        let du = appLamRArg sig ModeL Required (closeT sl mp) (closeT sl a) (closeEAt (Succ Zero) sl body) dApp
                                                                         in case closeEntryAtRet Zero sl a of
                                                                                Refl ->
                                                                                    let cs' = CSCons cs (SHRet (Is u) du ru)
                                                                                        rBody =
                                                                                            modeFundamental
                                                                                                sig
                                                                                                rt
                                                                                                ws
                                                                                                ls
                                                                                                lr
                                                                                                (ERet a : g)
                                                                                                (ModeL : ms)
                                                                                                (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) u sl)
                                                                                                L0
                                                                                                body
                                                                                                b
                                                                                                cs'
                                                                                                db
                                                                                                mb
                                                                                                sb
                                                                                     in case lowerFresh (closeTAt (Succ Zero) sl b) fr' of
                                                                                            Refl -> case substShiftTy Zero (termRepl u) (lowerTy (closeTAt (Succ Zero) sl b)) of
                                                                                                Refl -> red0ExpandM @ProgOpaque sig rt (skel0 sig rt (lowerTy (closeTAt (Succ Zero) sl b))) (ncsSingle Refl SBetaR) rBody
                                                                    )
                                                    L1 ->
                                                        R1Arr
                                                            (Is (ELamR ModeL Required (closeT sl mp) (closeT sl a) (closeEAt (Succ Zero) sl body)))
                                                            (BAVLamR (Is ModeL) (Is Required) (Is (closeT sl mp)) (Is (closeT sl a)) (Is (closeEAt (Succ Zero) sl body)) StarRefl)
                                                            ka'
                                                            ( \(Is u) dApp ru ->
                                                                let du = appLamRArg sig ModeL Required (closeT sl mp) (closeT sl a) (closeEAt (Succ Zero) sl body) dApp
                                                                 in case closeEntryAtRet Zero sl a of
                                                                        Refl ->
                                                                            let cs' = CSCons cs (SHRet (Is u) du ru)
                                                                                rBody =
                                                                                    modeFundamental
                                                                                        sig
                                                                                        rt
                                                                                        ws
                                                                                        ls
                                                                                        lr
                                                                                        (ERet a : g)
                                                                                        (ModeL : ms)
                                                                                        (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) u sl)
                                                                                        L1
                                                                                        body
                                                                                        b
                                                                                        cs'
                                                                                        db
                                                                                        mb
                                                                                        sb
                                                                             in case lowerFresh (closeTAt (Succ Zero) sl b) fr' of
                                                                                    Refl -> case substShiftTy Zero (termRepl u) (lowerTy (closeTAt (Succ Zero) sl b)) of
                                                                                        Refl -> red1Expand sig rt (lowerTy (closeTAt (Succ Zero) sl b)) (ncsSingle Refl SBetaR) rBody
                                                            )
                                                KeptRetained -> case lvl of
                                                    L0 ->
                                                        case closeEntryAtRet Zero sl a of
                                                            Refl -> case closeKAtType (Succ Zero) sl of
                                                                Refl ->
                                                                    let kb' = closeLogicalKindPre sig rt g sl [ERet a] b KType cs kb
                                                                        vb' = logicalKindToValidU sig rt rsig (closeTAt (Succ Zero) sl b) (NTVRet NTVNil) kb'
                                                                     in RedArr
                                                                            (Is (ELamR ModeL vis (closeT sl mp) (closeT sl a) (closeEAt (Succ Zero) sl body)))
                                                                            (AVBareLamR (Is ModeL) (Is vis) (Is (closeT sl mp)) (Is (closeT sl a)) (Is (closeEAt (Succ Zero) sl body)) StarRefl)
                                                                            ( \(Is u) dApp ru ->
                                                                                let du = appLamRArg sig ModeL vis (closeT sl mp) (closeT sl a) (closeEAt (Succ Zero) sl body) dApp
                                                                                    cs' = CSCons cs (SHRet (Is u) du ru)
                                                                                    rBody =
                                                                                        modeFundamental
                                                                                            sig
                                                                                            rt
                                                                                            ws
                                                                                            ls
                                                                                            lr
                                                                                            (ERet a : g)
                                                                                            (ModeL : ms)
                                                                                            (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) u sl)
                                                                                            L0
                                                                                            body
                                                                                            b
                                                                                            cs'
                                                                                            db
                                                                                            mb
                                                                                            sb
                                                                                 in case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb' of
                                                                                        Refl -> case skelSubstIndex sig rt rsig u (closeTAt (Succ Zero) sl b) (NTVRet NTVNil) kb' of
                                                                                            Refl -> red0ExpandM @ProgOpaque sig rt (skel0 sig rt (instTm (closeTAt (Succ Zero) sl b) u)) (ncsSingle Refl SBetaR) rBody
                                                                            )
                                                    L1 ->
                                                        R1Pi
                                                            (Is ModeL)
                                                            (Is (closeEAt (Succ Zero) sl body))
                                                            StarRefl
                                                            ka'
                                                            ( \(Is u) dApp ru ->
                                                                let du = appLamRArg sig ModeL vis (closeT sl mp) (closeT sl a) (closeEAt (Succ Zero) sl body) dApp
                                                                 in case closeEntryAtRet Zero sl a of
                                                                        Refl ->
                                                                            let cs' = CSCons cs (SHRet (Is u) du ru)
                                                                                rBody =
                                                                                    modeFundamental
                                                                                        sig
                                                                                        rt
                                                                                        ws
                                                                                        ls
                                                                                        lr
                                                                                        (ERet a : g)
                                                                                        (ModeL : ms)
                                                                                        (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) u sl)
                                                                                        L1
                                                                                        body
                                                                                        b
                                                                                        cs'
                                                                                        db
                                                                                        mb
                                                                                        sb
                                                                             in red1Expand sig rt (instTm (closeTAt (Succ Zero) sl b) u) (ncsSingle Refl SBetaR) rBody
                                                            )
modeFundamental sig rt _ _ _ g _ sl lvl (ELamR ModeP vis mp a body) _ cs ht m (SSLamRProg ka _ db2) =
    case (ht, m) of
        (TyLamR _ _ _ db1, MSLamR _) ->
            case tyUnique db1 db2 of
                Refl -> case typeOfD sig (ERet a : g) body db1 of
                    Is b -> case closeEAtLamR Zero sl ModeP vis mp a body of
                        Refl -> case closeTAtRetFun Zero sl ModeP vis mp a b of
                            Refl -> case closeKAtType Zero sl of
                                Refl ->
                                    let ka' = closeLogicalKind sig rt g sl a KType cs ka
                                     in case retFunView ModeP vis (closeT sl mp) (closeT sl a) (closeTAt (Succ Zero) sl b) of
                                            RequiredUnused _ -> case lvl of
                                                L0 ->
                                                    case skelUWithDropShift sig rt (lenSig sig) [] SKMatch [] (eraseTy (lowerTy (closeTAt (Succ Zero) sl b))) of
                                                        Refl ->
                                                            RedThunk
                                                                (Is (ELamR ModeP Required (closeT sl mp) (closeT sl a) (closeEAt (Succ Zero) sl body)))
                                                                (AVBareLamR (Is ModeP) (Is Required) (Is (closeT sl mp)) (Is (closeT sl a)) (Is (closeEAt (Succ Zero) sl body)) StarRefl)
                                                L1 ->
                                                    R1ArrThunk
                                                        (Is (ELamR ModeP Required (closeT sl mp) (closeT sl a) (closeEAt (Succ Zero) sl body)))
                                                        (BAVLamR (Is ModeP) (Is Required) (Is (closeT sl mp)) (Is (closeT sl a)) (Is (closeEAt (Succ Zero) sl body)) StarRefl)
                                                        ka'
                                            KeptRetained -> case lvl of
                                                L0 ->
                                                    RedThunk
                                                        (Is (ELamR ModeP vis (closeT sl mp) (closeT sl a) (closeEAt (Succ Zero) sl body)))
                                                        (AVBareLamR (Is ModeP) (Is vis) (Is (closeT sl mp)) (Is (closeT sl a)) (Is (closeEAt (Succ Zero) sl body)) StarRefl)
                                                L1 ->
                                                    R1PiThunk
                                                        (Is (closeEAt (Succ Zero) sl body))
                                                        StarRefl
                                                        ka'
modeFundamental sig rt ws ls lr g ms sl lvl (EApp f u) b cs der m (SSApp sf se) =
    case (der, m) of
        (TyApp df de, MSApp gtm mf me) ->
            case modeSideTyEq df mf of
                Refl -> case stratSideTyEq df sf of
                    Refl -> case typeOfD sig g f df of
                        Is (TArr tm mf0 mp a _) -> case tm of
                            ModeP -> absurd (notProgGeLogical gtm)
                            ModeL -> case closeEAtApp Zero sl f u of
                                Refl -> case closeTAtArr Zero sl ModeL mf0 mp a b of
                                    Refl ->
                                        let ru = modeFundamental sig rt ws ls lr g ms sl L0 u a cs de me se
                                            rf = modeFundamental sig rt ws ls lr g ms sl lvl f (TArr ModeL mf0 mp a b) cs df mf sf
                                            dApp = closeHasType sig rt g sl (EApp f u) b cs der
                                         in case lvl of
                                                L0 ->
                                                    case skelUWithDropShift sig rt (lenSig sig) [] SKMatch [] (eraseTy (closeT sl b)) of
                                                        Refl ->
                                                            elimRedArrM
                                                                sig
                                                                rt
                                                                ws
                                                                ls
                                                                CallLogical
                                                                (skel0 sig rt (closeT sl a))
                                                                (skel0 sig rt (closeT sl b))
                                                                (closeE sl f)
                                                                (closeE sl u)
                                                                (skel0BoundedAny sig rt (closeT sl a))
                                                                (skel0BoundedAny sig rt (closeT sl b))
                                                                dApp
                                                                rf
                                                                ru
                                                L1 -> case rf of
                                                    R1Base lrtFun r0Fun ->
                                                        let lrtB :: LogicalRuntimeType sig [] L0 (closeT sl b)
                                                            lrtB = case lrtFun of
                                                                LLiftedResult kFun -> case kFun of
                                                                    LKArr _ _ _ kb -> LLiftedResult kb
                                                                    LKArrPrim _ _ _ -> LPrimitiveResult
                                                                    LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
                                                         in case skelUWithDropShift sig rt (lenSig sig) [] SKMatch [] (eraseTy (closeT sl b)) of
                                                                Refl ->
                                                                    R1Base
                                                                        lrtB
                                                                        ( elimRedArrM
                                                                            sig
                                                                            rt
                                                                            ws
                                                                            ls
                                                                            CallLogical
                                                                            (skel0 sig rt (closeT sl a))
                                                                            (skel0 sig rt (closeT sl b))
                                                                            (closeE sl f)
                                                                            (closeE sl u)
                                                                            (skel0BoundedAny sig rt (closeT sl a))
                                                                            (skel0BoundedAny sig rt (closeT sl b))
                                                                            dApp
                                                                            r0Fun
                                                                            ru
                                                                        )
                                                    R1Arr (Is lam) bav _ fn ->
                                                        let stepsL = case bav of
                                                                BAVLam _ _ _ _ st -> stepsAppL st
                                                                BAVLamR _ _ _ _ _ st -> stepsAppL st
                                                            dLamApp = preserveNcs sig ws (EApp (closeE sl f) (closeE sl u)) (EApp lam (closeE sl u)) dApp stepsL
                                                         in red1Expand sig rt (closeT sl b) stepsL (fn (Is (closeE sl u)) dLamApp ru)
        (TyApp df _, MSAppR _ mf _) -> case modeSideTyEq df mf of {}
        (TyAppR df _, _) -> case stratSideTyEq df sf of {}
modeFundamental sig rt ws ls lr@(MkLeastRoles rsig _) g ms sl lvl (EApp f u) _ cs der m (SSAppR sf se) =
    case (der, m) of
        (TyAppR df de, MSAppR gtm mf me) ->
            case modeSideTyEq df mf of
                Refl -> case stratSideTyEq df sf of
                    Refl -> case typeOfD sig g f df of
                        Is (TPi tm vis mp a b) -> case tm of
                            ModeP -> absurd (notProgGeLogical gtm)
                            ModeL -> case closeEAtApp Zero sl f u of
                                Refl -> case closeTAtPi Zero sl ModeL vis mp a b of
                                    Refl -> case closeTAtInstTm Zero sl b u of
                                        Refl ->
                                            let ru = modeFundamental sig rt ws ls lr g ms sl L0 u a cs de me se
                                                rf = modeFundamental sig rt ws ls lr g ms sl lvl f (TPi ModeL vis mp a b) cs df mf sf
                                                dApp = closeHasType sig rt g sl (EApp f u) (instTm b u) cs der
                                             in case lvl of
                                                    L0 ->
                                                        case closeLogicalRuntime sig rt g sl (TPi ModeL vis mp a b) cs (stratRegularity0 sig g f (TPi ModeL vis mp a b) df sf) of
                                                            LLiftedResult kFun -> case kFun of
                                                                LKPi _ _ _ kb' ->
                                                                    let vb' = logicalKindToValidU sig rt rsig (closeTAt (Succ Zero) sl b) (NTVRet NTVNil) kb'
                                                                        rRes =
                                                                            elimRedArrM
                                                                                sig
                                                                                rt
                                                                                ws
                                                                                ls
                                                                                CallLogical
                                                                                (skel0 sig rt (closeT sl a))
                                                                                (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy (closeTAt (Succ Zero) sl b)))
                                                                                (closeE sl f)
                                                                                (closeE sl u)
                                                                                (skel0BoundedAny sig rt (closeT sl a))
                                                                                (skelUWithBounded sig rt (lenSig sig) [SKMatch] (eraseTy (closeTAt (Succ Zero) sl b)) (DBSKCons DBSKMatch DBSKNil))
                                                                                dApp
                                                                                rf
                                                                                ru
                                                                     in case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb' of
                                                                            Refl -> case skelSubstIndex sig rt rsig (closeE sl u) (closeTAt (Succ Zero) sl b) (NTVRet NTVNil) kb' of
                                                                                Refl -> rRes
                                                                LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
                                                    L1 -> case rf of
                                                        R1Base lrtFun r0Fun ->
                                                            case lrtFun of
                                                                LLiftedResult kFun -> case kFun of
                                                                    LKPi _ _ _ kb' ->
                                                                        let du = closeHasType sig rt g sl u a cs de
                                                                            vb' = logicalKindToValidU sig rt rsig (closeTAt (Succ Zero) sl b) (NTVRet NTVNil) kb'
                                                                            kbInst =
                                                                                logicalKindSubst
                                                                                    sig
                                                                                    Zero
                                                                                    [ERet (closeT sl a)]
                                                                                    []
                                                                                    (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))))
                                                                                    (closeE sl u)
                                                                                    (closeTAt (Succ Zero) sl b)
                                                                                    (SZ (Is (ERet (closeT sl a))) (HitRet (Is (closeE sl u)) du))
                                                                                    LTHRet
                                                                                    kb'
                                                                            rRes =
                                                                                elimRedArrM
                                                                                    sig
                                                                                    rt
                                                                                    ws
                                                                                    ls
                                                                                    CallLogical
                                                                                    (skel0 sig rt (closeT sl a))
                                                                                    (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy (closeTAt (Succ Zero) sl b)))
                                                                                    (closeE sl f)
                                                                                    (closeE sl u)
                                                                                    (skel0BoundedAny sig rt (closeT sl a))
                                                                                    (skelUWithBounded sig rt (lenSig sig) [SKMatch] (eraseTy (closeTAt (Succ Zero) sl b)) (DBSKCons DBSKMatch DBSKNil))
                                                                                    dApp
                                                                                    r0Fun
                                                                                    ru
                                                                         in case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb' of
                                                                                Refl -> case skelSubstIndex sig rt rsig (closeE sl u) (closeTAt (Succ Zero) sl b) (NTVRet NTVNil) kb' of
                                                                                    Refl -> R1Base (LLiftedResult kbInst) rRes
                                                                    LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
                                                        R1Pi (Is _) (Is body) st _ fn ->
                                                            let stepsL = stepsAppL st
                                                                dLamApp = preserveNcs sig ws (EApp (closeE sl f) (closeE sl u)) (EApp (ELamR ModeL vis (closeT sl mp) (closeT sl a) body) (closeE sl u)) dApp stepsL
                                                             in red1Expand sig rt (instTm (closeTAt (Succ Zero) sl b) (closeE sl u)) stepsL (fn (Is (closeE sl u)) dLamApp ru)
        (TyAppR df _, MSApp _ mf _) -> case modeSideTyEq df mf of {}
        (TyApp df _, _) -> case stratSideTyEq df sf of {}
modeFundamental sig rt ws ls lr@(MkLeastRoles rsig _) g ms sl lvl (ETLam ModeL k body) _ cs ht m (SSTLamIdx lwik kb sb) =
    case (ht, m) of
        (TyTLam _ _ db, MSTLam mb) ->
            case modeSideTyEq db mb of
                Refl -> case stratSideTyEq db sb of
                    Refl -> case k of
                        KType -> case lwik of {}
                        KUnboxed _ -> case lwik of {}
                        KFun _ _ _ -> case lwik of {}
                        KCoFun _ _ _ -> case lwik of {}
                        KTy a -> case typeOfD sig (EType (KTy a) : g) body db of
                            Is b -> case closeEAtTLam Zero sl ModeL (KTy a) body of
                                Refl -> case closeKAtTy Zero sl a of
                                    Refl -> case closeTAtAll Zero sl ModeL (TTm (EMatch Unmatchable)) (KTy a) b of
                                        Refl -> case closeEntryAtType Zero sl (KTy a) of
                                            Refl -> case lvl of
                                                L0 ->
                                                    case closeKAtType (Succ Zero) sl of
                                                        Refl ->
                                                            let kb' = closeLogicalKindPre sig rt g sl [EType (KTy a)] b KType cs kb
                                                                vb' = logicalKindToValidU sig rt rsig (closeTAt (Succ Zero) sl b) (NTVTypeIdx NTVNil) kb'
                                                             in RedBox
                                                                    (Is (ETLam ModeL (KTy (closeT sl a)) (closeEAt (Succ Zero) sl body)))
                                                                    (BVBare (Is ModeL) (Is (closeT sl a)) (Is (closeEAt (Succ Zero) sl body)) StarRefl)
                                                                    ( \(Is t) dTApp -> case dTApp of
                                                                        TyTApp (TyTLam _ _ _) kt ->
                                                                            let cs' = CSCons cs (SHIdx (Is t) kt)
                                                                                rBody =
                                                                                    modeFundamental
                                                                                        sig
                                                                                        rt
                                                                                        ws
                                                                                        ls
                                                                                        lr
                                                                                        (EType (KTy a) : g)
                                                                                        (ModeL : ms)
                                                                                        (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) (unreflect t) sl)
                                                                                        L0
                                                                                        body
                                                                                        b
                                                                                        cs'
                                                                                        db
                                                                                        mb
                                                                                        sb
                                                                             in case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb' of
                                                                                    Refl -> case skelSubstIdxTy sig rt rsig t (closeTAt (Succ Zero) sl b) (NTVTypeIdx NTVNil) kb' of
                                                                                        Refl -> red0ExpandM @ProgOpaque sig rt (skel0 sig rt (instTy (closeTAt (Succ Zero) sl b) t)) (ncsSingle Refl STBeta) rBody
                                                                    )
                                                L1 ->
                                                    R1AllIdx
                                                        (Is ModeL)
                                                        (Is (closeEAt (Succ Zero) sl body))
                                                        StarRefl
                                                        ( \(Is t) kt _ ->
                                                            let cs' = CSCons cs (SHIdx (Is t) kt)
                                                                rBody =
                                                                    modeFundamental
                                                                        sig
                                                                        rt
                                                                        ws
                                                                        ls
                                                                        lr
                                                                        (EType (KTy a) : g)
                                                                        (ModeL : ms)
                                                                        (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) (unreflect t) sl)
                                                                        L1
                                                                        body
                                                                        b
                                                                        cs'
                                                                        db
                                                                        mb
                                                                        sb
                                                             in red1Expand sig rt (instTy (closeTAt (Succ Zero) sl b) t) (ncsSingle Refl STBeta) rBody
                                                        )
modeFundamental sig rt ws ls lr@(MkLeastRoles rsig _) g ms sl lvl (ETApp f t) _ cs der m (SSTAppIdx sf) =
    case (der, m) of
        (TyTApp df kt, MSTApp gtm mf _) ->
            case modeSideTyEq df mf of
                Refl -> case stratSideTyEq df sf of
                    Refl -> case typeOfD sig g f df of
                        Is (TAll tm mf0 (KTy a) b) -> case tm of
                            ModeP -> absurd (notProgGeLogical gtm)
                            ModeL -> case closeEAtTApp Zero sl f t of
                                Refl -> case closeTAtAll Zero sl ModeL mf0 (KTy a) b of
                                    Refl -> case closeKAtTy Zero sl a of
                                        Refl -> case closeTAtInstTy sig rt g Zero sl b t cs of
                                            Refl ->
                                                let rf = modeFundamental sig rt ws ls lr g ms sl lvl f (TAll ModeL mf0 (KTy a) b) cs df mf sf
                                                    dTApp = closeHasType sig rt g sl (ETApp f t) (instTy b t) cs der
                                                    kt' = closeHasKind sig rt g sl t (KTy a) cs kt
                                                 in case lvl of
                                                        L0 ->
                                                            case closeLogicalRuntime sig rt g sl (TAll ModeL mf0 (KTy a) b) cs (stratRegularity0 sig g f (TAll ModeL mf0 (KTy a) b) df sf) of
                                                                LLiftedResult kFun -> case kFun of
                                                                    LKAllIdx _ _ kb' ->
                                                                        let vb' = logicalKindToValidU sig rt rsig (closeTAt (Succ Zero) sl b) (NTVTypeIdx NTVNil) kb'
                                                                            rRes =
                                                                                elimRedBoxM @ProgOpaque
                                                                                    sig
                                                                                    rt
                                                                                    ws
                                                                                    ls
                                                                                    (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy (closeTAt (Succ Zero) sl b)))
                                                                                    (closeE sl f)
                                                                                    (closeT sl t)
                                                                                    (skelUWithBounded sig rt (lenSig sig) [SKMatch] (eraseTy (closeTAt (Succ Zero) sl b)) (DBSKCons DBSKMatch DBSKNil))
                                                                                    dTApp
                                                                                    rf
                                                                         in case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb' of
                                                                                Refl -> case skelSubstIdxTy sig rt rsig (closeT sl t) (closeTAt (Succ Zero) sl b) (NTVTypeIdx NTVNil) kb' of
                                                                                    Refl -> rRes
                                                                    LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
                                                        L1 -> case rf of
                                                            R1Base lrtFun r0Fun ->
                                                                case lrtFun of
                                                                    LLiftedResult kFun -> case kFun of
                                                                        LKAllIdx _ _ kb' ->
                                                                            let vb' = logicalKindToValidU sig rt rsig (closeTAt (Succ Zero) sl b) (NTVTypeIdx NTVNil) kb'
                                                                                kbInst :: LogicalKind sig [] L0 (instTy (closeTAt (Succ Zero) sl b) (closeT sl t)) KType
                                                                                kbInst = case kindedCanon (closeT sl t) kt' of
                                                                                    Refl ->
                                                                                        logicalKindSubst
                                                                                            sig
                                                                                            Zero
                                                                                            [EType (KTy (closeT sl a))]
                                                                                            []
                                                                                            (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))))
                                                                                            (unreflect (closeT sl t))
                                                                                            (closeTAt (Succ Zero) sl b)
                                                                                            (SZ (Is (EType (KTy (closeT sl a)))) (HitType (Is (closeT sl t)) kt'))
                                                                                            LTHIdx
                                                                                            kb'
                                                                                rRes =
                                                                                    elimRedBoxM @ProgOpaque
                                                                                        sig
                                                                                        rt
                                                                                        ws
                                                                                        ls
                                                                                        (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy (closeTAt (Succ Zero) sl b)))
                                                                                        (closeE sl f)
                                                                                        (closeT sl t)
                                                                                        (skelUWithBounded sig rt (lenSig sig) [SKMatch] (eraseTy (closeTAt (Succ Zero) sl b)) (DBSKCons DBSKMatch DBSKNil))
                                                                                        dTApp
                                                                                        r0Fun
                                                                             in case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb' of
                                                                                    Refl -> case skelSubstIdxTy sig rt rsig (closeT sl t) (closeTAt (Succ Zero) sl b) (NTVTypeIdx NTVNil) kb' of
                                                                                        Refl -> R1Base (LLiftedResult kbInst) rRes
                                                                        LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
                                                            R1AllIdx (Is _) (Is body) st fn ->
                                                                let stepsL = stepsTAppL st
                                                                    dLam = preserveNcs sig ws (ETApp (closeE sl f) (closeT sl t)) (ETApp (ETLam ModeL (KTy (closeT sl a)) body) (closeT sl t)) dTApp stepsL
                                                                 in red1Expand sig rt (instTy (closeTAt (Succ Zero) sl b) (closeT sl t)) stepsL (fn (Is (closeT sl t)) kt' dLam)
modeFundamental sig rt ws ls lr g ms sl L1 (ETLam ModeL KType body) _ cs ht m (SSTLamType _ sb) =
    case (ht, m) of
        (TyTLam _ _ db, MSTLam mb) ->
            case modeSideTyEq db mb of
                Refl -> case stratSideTyEq db sb of
                    Refl -> case typeOfD sig (EType KType : g) body db of
                        Is b -> case closeEAtTLam Zero sl ModeL KType body of
                            Refl -> case closeKAtType Zero sl of
                                Refl -> case closeTAtAll Zero sl ModeL (TTm (EMatch Unmatchable)) KType b of
                                    Refl -> case closeEntryAtType Zero sl KType of
                                        Refl ->
                                            R1AllType
                                                (Is ModeL)
                                                (Is (closeEAt (Succ Zero) sl body))
                                                StarRefl
                                                ( \(Is u) ku _ ->
                                                    let cs' = CSCons cs (SHType (Is u) ku)
                                                        rBody =
                                                            modeFundamental
                                                                sig
                                                                rt
                                                                ws
                                                                ls
                                                                lr
                                                                (EType KType : g)
                                                                (ModeL : ms)
                                                                (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) (unreflect u) sl)
                                                                L1
                                                                body
                                                                b
                                                                cs'
                                                                db
                                                                mb
                                                                sb
                                                     in red1Expand sig rt (instTy (closeTAt (Succ Zero) sl b) u) (ncsSingle Refl STBeta) rBody
                                                )
modeFundamental sig rt ws ls lr g ms sl L1 (ETApp f t) _ cs der m (SSTAppType sf kt) =
    case (der, m) of
        (TyTApp df _, MSTApp gtm mf _) ->
            case modeSideTyEq df mf of
                Refl -> case stratSideTyEq df sf of
                    Refl -> case typeOfD sig g f df of
                        Is (TAll tm mf0 KType b) -> case tm of
                            ModeP -> absurd (notProgGeLogical gtm)
                            ModeL -> case closeEAtTApp Zero sl f t of
                                Refl -> case closeTAtAll Zero sl ModeL mf0 KType b of
                                    Refl -> case closeKAtType Zero sl of
                                        Refl -> case closeTAtInstTy sig rt g Zero sl b t cs of
                                            Refl ->
                                                let rf = modeFundamental sig rt ws ls lr g ms sl L1 f (TAll ModeL mf0 KType b) cs df mf sf
                                                    kt' = closeLogicalKind sig rt g sl t KType cs kt
                                                    dTApp = closeHasType sig rt g sl (ETApp f t) (instTy b t) cs der
                                                 in case rf of
                                                        R1Base lrtFun _ -> case lrtFun of
                                                            LLiftedResult kFun -> case kFun of
                                                                LKAllIdx _ wk _ -> case wk of {}
                                                                LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
                                                        R1AllType (Is _) (Is body) st fn ->
                                                            let stepsL = stepsTAppL st
                                                                dLam = preserveNcs sig ws (ETApp (closeE sl f) (closeT sl t)) (ETApp (ETLam ModeL KType body) (closeT sl t)) dTApp stepsL
                                                             in red1Expand sig rt (instTy (closeTAt (Succ Zero) sl b) (closeT sl t)) stepsL (fn (Is (closeT sl t)) kt' dLam)
modeFundamental sig rt ws ls lr@(MkLeastRoles rsig _) g ms sl lvl (ECoLam t1 t2 body) _ cs ht m (SSCoLam _ _ kb sb) =
    case (ht, m) of
        (TyCoLam _ _ _ db, MSCoLam mb) ->
            case modeSideTyEq db mb of
                Refl -> case stratSideTyEq db sb of
                    Refl -> case typeOfD sig (ECoer t1 t2 : g) body db of
                        Is b -> case closeEAtCoLam Zero sl t1 t2 body of
                            Refl -> case closeTAtCoArr Zero sl t1 t2 b of
                                Refl -> case closeEntryAtCoer Zero sl t1 t2 of
                                    Refl -> case lvl of
                                        L0 ->
                                            case closeKAtType (Succ Zero) sl of
                                                Refl ->
                                                    let kb' = closeLogicalKindPre sig rt g sl [ECoer t1 t2] b KType cs kb
                                                        vb' = logicalKindToValidU sig rt rsig (closeTAt (Succ Zero) sl b) (NTVCoer NTVNil) kb'
                                                     in RedCoArr
                                                            (Is (ECoLam (closeT sl t1) (closeT sl t2) (closeEAt (Succ Zero) sl body)))
                                                            (CAVBare (Is (closeT sl t1)) (Is (closeT sl t2)) (Is (closeEAt (Succ Zero) sl body)) StarRefl)
                                                            ( \(Is co) dCoApp -> case dCoApp of
                                                                TyCoApp (TyCoLam _ _ _ _) hco ->
                                                                    let cs' = CSCons cs (SHCoer (Is co) hco)
                                                                        rBody =
                                                                            modeFundamental
                                                                                sig
                                                                                rt
                                                                                ws
                                                                                ls
                                                                                lr
                                                                                (ECoer t1 t2 : g)
                                                                                (ModeL : ms)
                                                                                (SLCons (RANom co) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))) sl)
                                                                                L0
                                                                                body
                                                                                b
                                                                                cs'
                                                                                db
                                                                                mb
                                                                                sb
                                                                     in case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb' of
                                                                            Refl -> case skelSubstCo sig rt rsig co (closeTAt (Succ Zero) sl b) (NTVCoer NTVNil) kb' of
                                                                                Refl -> red0ExpandM @ProgOpaque sig rt (skel0 sig rt (instCo (closeTAt (Succ Zero) sl b) co)) (ncsSingle Refl SCoBeta) rBody
                                                            )
                                        L1 ->
                                            R1CoArr
                                                (Is (closeEAt (Succ Zero) sl body))
                                                StarRefl
                                                ( \(Is co) hco _ ->
                                                    let cs' = CSCons cs (SHCoer (Is co) hco)
                                                        rBody =
                                                            modeFundamental
                                                                sig
                                                                rt
                                                                ws
                                                                ls
                                                                lr
                                                                (ECoer t1 t2 : g)
                                                                (ModeL : ms)
                                                                (SLCons (RANom co) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))) sl)
                                                                L1
                                                                body
                                                                b
                                                                cs'
                                                                db
                                                                mb
                                                                sb
                                                     in red1Expand sig rt (instCo (closeTAt (Succ Zero) sl b) co) (ncsSingle Refl SCoBeta) rBody
                                                )
modeFundamental sig rt ws ls lr@(MkLeastRoles rsig _) g ms sl lvl (ECoLamR t1 t2 body) _ cs ht m (SSCoLamR kb sb) =
    case (ht, m) of
        (TyCoLamR _ _ _ db, MSCoLamR mb) ->
            case modeSideTyEq db mb of
                Refl -> case stratSideTyEq db sb of
                    Refl -> case typeOfD sig (ECoerR t1 t2 : g) body db of
                        Is b -> case closeEAtCoLamR Zero sl t1 t2 body of
                            Refl -> case closeTAtCoArrR Zero sl t1 t2 b of
                                Refl -> case closeEntryAtCoerR Zero sl t1 t2 of
                                    Refl -> case lvl of
                                        L0 ->
                                            case closeKAtType (Succ Zero) sl of
                                                Refl ->
                                                    let kb' = closeLogicalKindPre sig rt g sl [ECoerR t1 t2] b KType cs kb
                                                        vb' = logicalKindToValidU sig rt rsig (closeTAt (Succ Zero) sl b) (NTVCoerR NTVNil) kb'
                                                     in RedCoArrR
                                                            (Is (ECoLamR (closeT sl t1) (closeT sl t2) (closeEAt (Succ Zero) sl body)))
                                                            (CARBare (Is (closeT sl t1)) (Is (closeT sl t2)) (Is (closeEAt (Succ Zero) sl body)) StarRefl)
                                                            ( \(Is rco) dCoAppR -> case dCoAppR of
                                                                TyCoAppR (TyCoLamR _ _ _ _) hrco ->
                                                                    let cs' = CSCons cs (SHCoerR (Is rco) hrco)
                                                                        rBody =
                                                                            modeFundamental
                                                                                sig
                                                                                rt
                                                                                ws
                                                                                ls
                                                                                lr
                                                                                (ECoerR t1 t2 : g)
                                                                                (ModeL : ms)
                                                                                (SLCons (RARep rco) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))) sl)
                                                                                L0
                                                                                body
                                                                                b
                                                                                cs'
                                                                                db
                                                                                mb
                                                                                sb
                                                                     in case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb' of
                                                                            Refl -> case skelSubstRCo sig rt rsig rco (closeTAt (Succ Zero) sl b) (NTVCoerR NTVNil) kb' of
                                                                                Refl -> red0ExpandM @ProgOpaque sig rt (skel0 sig rt (instRCo (closeTAt (Succ Zero) sl b) rco)) (ncsSingle Refl SCoBetaR) rBody
                                                            )
                                        L1 ->
                                            R1CoArrR
                                                (Is (closeEAt (Succ Zero) sl body))
                                                StarRefl
                                                ( \(Is rco) hrco _ ->
                                                    let cs' = CSCons cs (SHCoerR (Is rco) hrco)
                                                        rBody =
                                                            modeFundamental
                                                                sig
                                                                rt
                                                                ws
                                                                ls
                                                                lr
                                                                (ECoerR t1 t2 : g)
                                                                (ModeL : ms)
                                                                (SLCons (RARep rco) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))) sl)
                                                                L1
                                                                body
                                                                b
                                                                cs'
                                                                db
                                                                mb
                                                                sb
                                                     in red1Expand sig rt (instRCo (closeTAt (Succ Zero) sl b) rco) (ncsSingle Refl SCoBetaR) rBody
                                                )
modeFundamental sig rt ws ls lr@(MkLeastRoles rsig _) g ms sl lvl (ECoApp f co) _ cs der m (SSCoApp sf) =
    case (der, m) of
        (TyCoApp df hco, MSCoApp mf) ->
            case modeSideTyEq df mf of
                Refl -> case stratSideTyEq df sf of
                    Refl -> case typeOfD sig g f df of
                        Is (TCoArr t1 t2 b) -> case closeEAtCoApp Zero sl f co of
                            Refl -> case closeTAtCoArr Zero sl t1 t2 b of
                                Refl -> case closeTAtInstCo Zero sl b co of
                                    Refl ->
                                        let rf = modeFundamental sig rt ws ls lr g ms sl lvl f (TCoArr t1 t2 b) cs df mf sf
                                            dCoApp = closeHasType sig rt g sl (ECoApp f co) (instCo b co) cs der
                                            hco' = closeCoHas sig rt g sl co t1 t2 cs hco
                                         in case lvl of
                                                L0 ->
                                                    case closeLogicalRuntime sig rt g sl (TCoArr t1 t2 b) cs (stratRegularity0 sig g f (TCoArr t1 t2 b) df sf) of
                                                        LLiftedResult kFun -> case kFun of
                                                            LKCoArr _ _ kb' ->
                                                                let vb' = logicalKindToValidU sig rt rsig (closeTAt (Succ Zero) sl b) (NTVCoer NTVNil) kb'
                                                                    rRes =
                                                                        elimRedCoArrM @ProgOpaque
                                                                            sig
                                                                            rt
                                                                            ws
                                                                            ls
                                                                            (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy (closeTAt (Succ Zero) sl b)))
                                                                            (closeE sl f)
                                                                            (closeCo sl co)
                                                                            (skelUWithBounded sig rt (lenSig sig) [SKMatch] (eraseTy (closeTAt (Succ Zero) sl b)) (DBSKCons DBSKMatch DBSKNil))
                                                                            dCoApp
                                                                            rf
                                                                 in case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb' of
                                                                        Refl -> case skelSubstCo sig rt rsig (closeCo sl co) (closeTAt (Succ Zero) sl b) (NTVCoer NTVNil) kb' of
                                                                            Refl -> rRes
                                                            LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
                                                L1 -> case rf of
                                                    R1Base lrtFun r0Fun ->
                                                        case lrtFun of
                                                            LLiftedResult kFun -> case kFun of
                                                                LKCoArr _ _ kb' ->
                                                                    let vb' = logicalKindToValidU sig rt rsig (closeTAt (Succ Zero) sl b) (NTVCoer NTVNil) kb'
                                                                        kbInst =
                                                                            logicalKindSubst
                                                                                sig
                                                                                Zero
                                                                                [ECoer (closeT sl t1) (closeT sl t2)]
                                                                                []
                                                                                (RANom (closeCo sl co))
                                                                                (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))
                                                                                (closeTAt (Succ Zero) sl b)
                                                                                (SZ (Is (ECoer (closeT sl t1) (closeT sl t2))) (HitCoer (Is (closeCo sl co)) hco'))
                                                                                LTHCoer
                                                                                kb'
                                                                        rRes =
                                                                            elimRedCoArrM @ProgOpaque
                                                                                sig
                                                                                rt
                                                                                ws
                                                                                ls
                                                                                (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy (closeTAt (Succ Zero) sl b)))
                                                                                (closeE sl f)
                                                                                (closeCo sl co)
                                                                                (skelUWithBounded sig rt (lenSig sig) [SKMatch] (eraseTy (closeTAt (Succ Zero) sl b)) (DBSKCons DBSKMatch DBSKNil))
                                                                                dCoApp
                                                                                r0Fun
                                                                     in case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb' of
                                                                            Refl -> case skelSubstCo sig rt rsig (closeCo sl co) (closeTAt (Succ Zero) sl b) (NTVCoer NTVNil) kb' of
                                                                                Refl -> R1Base (LLiftedResult kbInst) rRes
                                                                LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
                                                    R1CoArr (Is body) st fn ->
                                                        let stepsL = stepsCoAppL st
                                                            dLam = preserveNcs sig ws (ECoApp (closeE sl f) (closeCo sl co)) (ECoApp (ECoLam (closeT sl t1) (closeT sl t2) body) (closeCo sl co)) dCoApp stepsL
                                                         in red1Expand sig rt (instCo (closeTAt (Succ Zero) sl b) (closeCo sl co)) stepsL (fn (Is (closeCo sl co)) hco' dLam)
modeFundamental sig rt ws ls lr@(MkLeastRoles rsig _) g ms sl lvl (ECoAppR f rco) _ cs der m (SSCoAppR sf) =
    case (der, m) of
        (TyCoAppR df hrco, MSCoAppR mf) ->
            case modeSideTyEq df mf of
                Refl -> case stratSideTyEq df sf of
                    Refl -> case typeOfD sig g f df of
                        Is (TCoArrR t1 t2 b) -> case closeEAtCoAppR Zero sl f rco of
                            Refl -> case closeTAtCoArrR Zero sl t1 t2 b of
                                Refl -> case closeTAtInstRCo Zero sl b rco of
                                    Refl ->
                                        let rf = modeFundamental sig rt ws ls lr g ms sl lvl f (TCoArrR t1 t2 b) cs df mf sf
                                            dCoAppR = closeHasType sig rt g sl (ECoAppR f rco) (instRCo b rco) cs der
                                            hrco' = closeRCoHas sig rt g sl rco t1 t2 cs hrco
                                         in case lvl of
                                                L0 ->
                                                    case closeLogicalRuntime sig rt g sl (TCoArrR t1 t2 b) cs (stratRegularity0 sig g f (TCoArrR t1 t2 b) df sf) of
                                                        LLiftedResult kFun -> case kFun of
                                                            LKCoArrR _ _ kb' ->
                                                                let vb' = logicalKindToValidU sig rt rsig (closeTAt (Succ Zero) sl b) (NTVCoerR NTVNil) kb'
                                                                    rRes =
                                                                        elimRedCoArrRM @ProgOpaque
                                                                            sig
                                                                            rt
                                                                            ws
                                                                            ls
                                                                            (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy (closeTAt (Succ Zero) sl b)))
                                                                            (closeE sl f)
                                                                            (closeRCo sl rco)
                                                                            (skelUWithBounded sig rt (lenSig sig) [SKMatch] (eraseTy (closeTAt (Succ Zero) sl b)) (DBSKCons DBSKMatch DBSKNil))
                                                                            dCoAppR
                                                                            rf
                                                                 in case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb' of
                                                                        Refl -> case skelSubstRCo sig rt rsig (closeRCo sl rco) (closeTAt (Succ Zero) sl b) (NTVCoerR NTVNil) kb' of
                                                                            Refl -> rRes
                                                            LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
                                                L1 -> case rf of
                                                    R1Base lrtFun r0Fun ->
                                                        case lrtFun of
                                                            LLiftedResult kFun -> case kFun of
                                                                LKCoArrR _ _ kb' ->
                                                                    let vb' = logicalKindToValidU sig rt rsig (closeTAt (Succ Zero) sl b) (NTVCoerR NTVNil) kb'
                                                                        kbInst =
                                                                            logicalKindSubst
                                                                                sig
                                                                                Zero
                                                                                [ECoerR (closeT sl t1) (closeT sl t2)]
                                                                                []
                                                                                (RARep (closeRCo sl rco))
                                                                                (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))
                                                                                (closeTAt (Succ Zero) sl b)
                                                                                (SZ (Is (ECoerR (closeT sl t1) (closeT sl t2))) (HitRep (Is (closeRCo sl rco)) hrco'))
                                                                                LTHCoerR
                                                                                kb'
                                                                        rRes =
                                                                            elimRedCoArrRM @ProgOpaque
                                                                                sig
                                                                                rt
                                                                                ws
                                                                                ls
                                                                                (skelUWith sig rt (lenSig sig) [SKMatch] (eraseTy (closeTAt (Succ Zero) sl b)))
                                                                                (closeE sl f)
                                                                                (closeRCo sl rco)
                                                                                (skelUWithBounded sig rt (lenSig sig) [SKMatch] (eraseTy (closeTAt (Succ Zero) sl b)) (DBSKCons DBSKMatch DBSKNil))
                                                                                dCoAppR
                                                                                r0Fun
                                                                     in case skelUEnvIndep sig rt (lenSig sig) [SKMatch] [] vb' of
                                                                            Refl -> case skelSubstRCo sig rt rsig (closeRCo sl rco) (closeTAt (Succ Zero) sl b) (NTVCoerR NTVNil) kb' of
                                                                                Refl -> R1Base (LLiftedResult kbInst) rRes
                                                                LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
                                                    R1CoArrR (Is body) st fn ->
                                                        let stepsL = stepsCoAppRL st
                                                            dLam = preserveNcs sig ws (ECoAppR (closeE sl f) (closeRCo sl rco)) (ECoAppR (ECoLamR (closeT sl t1) (closeT sl t2) body) (closeRCo sl rco)) dCoAppR stepsL
                                                         in red1Expand sig rt (instRCo (closeTAt (Succ Zero) sl b) (closeRCo sl rco)) stepsL (fn (Is (closeRCo sl rco)) hrco' dLam)
modeFundamental sig rt ws ls lr g ms sl L0 (ECast e co) (TPrim p) cs ht m (SSCastPrim hco3 se) =
    case m of
        MSCast hco2 me -> case ht of
            TyCast de hco1 _ -> case coUnique hco1 hco2 of
                CoEndsEq Refl Refl -> case coUnique hco1 hco3 of
                    CoEndsEq Refl Refl -> castPrimBody de hco1 me
            TyCastPrim de hco1 -> case coUnique hco1 hco2 of
                CoEndsEq Refl Refl -> case coUnique hco1 hco3 of
                    CoEndsEq Refl Refl -> castPrimBody de hco1 me
  where
    castPrimBody ::
        HasType sig g e t1 ->
        CoHas sig g co t1 (TPrim p) ->
        ModeSideOk sig g ms ModeL e t1 ->
        Red0M ProgOpaque sig rt (skel0 sig rt (closeT sl (TPrim p))) (closeE sl (ECast e co))
    castPrimBody de hco1 me = case typeOfD sig g e de of
        Is t1 -> case modeSideTyEq de me of
            Refl -> case stratSideTyEq de se of
                Refl -> case closeEAtCast Zero sl e co of
                    Refl -> case closeTAtPrim Zero sl p of
                        Refl ->
                            let re = modeFundamental sig rt ws ls lr g ms sl L0 e t1 cs de me se
                                de' = closeHasType sig rt g sl e t1 cs de
                                hco' = closeCoHas sig rt g sl co t1 (TPrim p) cs hco1
                                rCast = applyCastNom (castClosedRed0M @ProgOpaque sig rt ws ls (skel0 sig rt (closeT sl t1)) (skel0BoundedAny sig rt (closeT sl t1))) (closeE sl e) (closeCo sl co) de' hco' (TyCastPrim de' hco') re
                             in case closeLogicalRuntime sig rt g sl t1 cs (stratRegularity0 sig g e t1 de se) of
                                    LLiftedResult kt1 -> case coPreservesSkel sig rt (closeCo sl co) (closeT sl t1) (TPrim p) ws ls lr kt1 LKPrim hco' of
                                        Refl -> rCast
                                    LPrimitiveResult -> case coPreservesSkel sig rt (closeCo sl co) (closeT sl t1) (TPrim p) ws ls lr LKPrim LKPrim hco' of
                                        Refl -> rCast
modeFundamental sig rt ws ls lr g ms sl L0 (ECast e co) t2 cs ht m (SSCast hco3 kt2 se) =
    case m of
        MSCast hco2 me -> case ht of
            TyCast de hco1 _ -> case coUnique hco1 hco2 of
                CoEndsEq Refl Refl -> case coUnique hco1 hco3 of
                    CoEndsEq Refl Refl -> castLiftedBody de hco1 me
            TyCastPrim _ hco1 -> case coUnique hco1 hco3 of
                CoEndsEq Refl Refl -> case kt2 of
                    LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
            TyCastSolo _ hco1 _ -> case coUnique hco1 hco3 of
                CoEndsEq Refl Refl -> case kt2 of
                    LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
  where
    castLiftedBody ::
        HasType sig g e t1 ->
        CoHas sig g co t1 t2 ->
        ModeSideOk sig g ms ModeL e t1 ->
        Red0M ProgOpaque sig rt (skel0 sig rt (closeT sl t2)) (closeE sl (ECast e co))
    castLiftedBody de hco1 me = case typeOfD sig g e de of
        Is t1 -> case modeSideTyEq de me of
            Refl -> case stratSideTyEq de se of
                Refl -> case closeEAtCast Zero sl e co of
                    Refl -> case closeKAtType Zero sl of
                        Refl ->
                            let re = modeFundamental sig rt ws ls lr g ms sl L0 e t1 cs de me se
                                de' = closeHasType sig rt g sl e t1 cs de
                                hco' = closeCoHas sig rt g sl co t1 t2 cs hco1
                                kt2' = closeLogicalKind sig rt g sl t2 KType cs kt2
                                rCast = applyCastNom (castClosedRed0M @ProgOpaque sig rt ws ls (skel0 sig rt (closeT sl t1)) (skel0BoundedAny sig rt (closeT sl t1))) (closeE sl e) (closeCo sl co) de' hco' (TyCast de' hco' (logicalToHasKind sig kt2')) re
                             in case closeLogicalRuntime sig rt g sl t1 cs (stratRegularity0 sig g e t1 de se) of
                                    LLiftedResult kt1 -> case coPreservesSkel sig rt (closeCo sl co) (closeT sl t1) (closeT sl t2) ws ls lr kt1 kt2' hco' of
                                        Refl -> rCast
                                    LPrimitiveResult -> case coPreservesSkel sig rt (closeCo sl co) (closeT sl t1) (closeT sl t2) ws ls lr LKPrim kt2' hco' of
                                        Refl -> rCast
modeFundamental sig rt ws ls lr g ms sl L0 (ECastR e rco) (TPrim p) cs ht m (SSCastRPrim hrco3 se) =
    case m of
        MSCastR hrco2 me -> case ht of
            TyCastR de hrco1 _ -> case rcoUnique hrco1 hrco2 of
                CoEndsEq Refl Refl -> case rcoUnique hrco1 hrco3 of
                    CoEndsEq Refl Refl -> castRPrimBody de hrco1 me
            TyCastRPrim de hrco1 -> case rcoUnique hrco1 hrco2 of
                CoEndsEq Refl Refl -> case rcoUnique hrco1 hrco3 of
                    CoEndsEq Refl Refl -> castRPrimBody de hrco1 me
  where
    castRPrimBody ::
        HasType sig g e t1 ->
        RCoHas sig g rco t1 (TPrim p) ->
        ModeSideOk sig g ms ModeL e t1 ->
        Red0M ProgOpaque sig rt (skel0 sig rt (closeT sl (TPrim p))) (closeE sl (ECastR e rco))
    castRPrimBody de hrco1 me = case typeOfD sig g e de of
        Is t1 -> case modeSideTyEq de me of
            Refl -> case stratSideTyEq de se of
                Refl -> case closeEAtCastR Zero sl e rco of
                    Refl -> case closeTAtPrim Zero sl p of
                        Refl ->
                            let re = modeFundamental sig rt ws ls lr g ms sl L0 e t1 cs de me se
                                de' = closeHasType sig rt g sl e t1 cs de
                                hrco' = closeRCoHas sig rt g sl rco t1 (TPrim p) cs hrco1
                                rCast = applyCastRep (castClosedRed0M @ProgOpaque sig rt ws ls (skel0 sig rt (closeT sl t1)) (skel0BoundedAny sig rt (closeT sl t1))) (closeE sl e) (closeRCo sl rco) de' hrco' (TyCastRPrim de' hrco') re
                             in case closeLogicalRuntime sig rt g sl t1 cs (stratRegularity0 sig g e t1 de se) of
                                    LLiftedResult kt1 -> case rcoPreservesSkel sig rt (closeRCo sl rco) (closeT sl t1) (TPrim p) ws ls lr kt1 LKPrim hrco' of
                                        Refl -> rCast
                                    LPrimitiveResult -> case rcoPreservesSkel sig rt (closeRCo sl rco) (closeT sl t1) (TPrim p) ws ls lr LKPrim LKPrim hrco' of
                                        Refl -> rCast
modeFundamental sig rt ws ls lr g ms sl L0 (ECastR e rco) t2 cs ht m (SSCastR hrco3 kt2 se) =
    case m of
        MSCastR hrco2 me -> case ht of
            TyCastR de hrco1 _ -> case rcoUnique hrco1 hrco2 of
                CoEndsEq Refl Refl -> case rcoUnique hrco1 hrco3 of
                    CoEndsEq Refl Refl -> castRLiftedBody de hrco1 me
            TyCastRPrim _ hrco1 -> case rcoUnique hrco1 hrco3 of
                CoEndsEq Refl Refl -> case kt2 of
                    LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
            TyCastRSolo _ hrco1 _ -> case rcoUnique hrco1 hrco3 of
                CoEndsEq Refl Refl -> case kt2 of
                    LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
  where
    castRLiftedBody ::
        HasType sig g e t1 ->
        RCoHas sig g rco t1 t2 ->
        ModeSideOk sig g ms ModeL e t1 ->
        Red0M ProgOpaque sig rt (skel0 sig rt (closeT sl t2)) (closeE sl (ECastR e rco))
    castRLiftedBody de hrco1 me = case typeOfD sig g e de of
        Is t1 -> case modeSideTyEq de me of
            Refl -> case stratSideTyEq de se of
                Refl -> case closeEAtCastR Zero sl e rco of
                    Refl -> case closeKAtType Zero sl of
                        Refl ->
                            let re = modeFundamental sig rt ws ls lr g ms sl L0 e t1 cs de me se
                                de' = closeHasType sig rt g sl e t1 cs de
                                hrco' = closeRCoHas sig rt g sl rco t1 t2 cs hrco1
                                kt2' = closeLogicalKind sig rt g sl t2 KType cs kt2
                                rCast = applyCastRep (castClosedRed0M @ProgOpaque sig rt ws ls (skel0 sig rt (closeT sl t1)) (skel0BoundedAny sig rt (closeT sl t1))) (closeE sl e) (closeRCo sl rco) de' hrco' (TyCastR de' hrco' (logicalToHasKind sig kt2')) re
                             in case closeLogicalRuntime sig rt g sl t1 cs (stratRegularity0 sig g e t1 de se) of
                                    LLiftedResult kt1 -> case rcoPreservesSkel sig rt (closeRCo sl rco) (closeT sl t1) (closeT sl t2) ws ls lr kt1 kt2' hrco' of
                                        Refl -> rCast
                                    LPrimitiveResult -> case rcoPreservesSkel sig rt (closeRCo sl rco) (closeT sl t1) (closeT sl t2) ws ls lr LKPrim kt2' hrco' of
                                        Refl -> rCast
modeFundamental sig rt ws ls lr@(MkLeastRoles rsig _) g ms sl L0 (ECon d j ts ord xs kos es) _ cs der m (SSCon ldS lconS lkaS slotsS) =
    case (der, m) of
        (TyCon (LookupAlg ldH algH) lconH _ slotsH, MSCon ldM algM gM lconM slotsM) ->
            case algM of
                AlgCo -> absurd (notProgGeLogical gM)
                AlgInd -> case lookupUnique ldH ldS of
                    Refl -> case algH of
                        AlgInd -> case lookupUnique ldM ldS of
                            Refl -> case lookupUnique lconH lconS of
                                Refl -> case lookupUnique lconM lconS of
                                    Refl -> case lookupVal sig ldS of
                                        Is (MkDecl ks csCons) -> case lookupVal csCons lconS of
                                            Is (MkCon slots) -> case closeEAtCon Zero sl d j ts ord xs kos es of
                                                Refl -> case closeTAtConApp Zero sl d ts of
                                                    Refl -> case closeTsAtNil Zero sl of
                                                        Refl ->
                                                            let lka' = closeLogicalKArgs sig rt g sl ts ks [] cs lkaS
                                                                dCon' = closeHasType sig rt g sl (ECon d j ts ord xs kos es) (tConApp d ts) cs der
                                                             in case dCon' of
                                                                    TyCon ld' lcon' _ ok' -> case lookupAlgUnique (lookupAlgInd ldS) ld' of
                                                                        AlgEq Refl Refl -> case lookupUnique lconS lcon' of
                                                                            Refl ->
                                                                                case evalCompiledSlots sig rt d j ks (closeTs sl ts) slots (closeTs sl xs) (closeRArgs sl kos) (closeEs sl es) ws ls rsig ldS lconS lka' ok' of
                                                                                    CompiledSlotsRes conCodes lcode scm ->
                                                                                        case closeArgsAtTyArgs Zero sl (revTys ts) of
                                                                                            Refl -> case closeTsAtRevTys Zero sl ts of
                                                                                                Refl ->
                                                                                                    case evalModeSlots
                                                                                                        sig
                                                                                                        rt
                                                                                                        ws
                                                                                                        ls
                                                                                                        lr
                                                                                                        g
                                                                                                        ms
                                                                                                        sl
                                                                                                        d
                                                                                                        (keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] (eraseTys (closeTs sl ts))))
                                                                                                        slots
                                                                                                        xs
                                                                                                        kos
                                                                                                        es
                                                                                                        (tyArgs (revTys ts))
                                                                                                        conCodes
                                                                                                        cs
                                                                                                        slotsH
                                                                                                        slotsM
                                                                                                        slotsS
                                                                                                        scm of
                                                                                                        EvalModeSlotsRes esFinal fs rdy ifields ->
                                                                                                            case skel0ConAppEq sig rt d (closeTs sl ts) ldS of
                                                                                                                Refl ->
                                                                                                                    MkMuData
                                                                                                                        j
                                                                                                                        (closeTs sl ts)
                                                                                                                        (slotOrder slots)
                                                                                                                        (closeTs sl xs)
                                                                                                                        (closeRArgs sl kos)
                                                                                                                        esFinal
                                                                                                                        conCodes
                                                                                                                        lcode
                                                                                                                        (CVBare (fieldStepsToCon fs) rdy)
                                                                                                                        ifields
modeFundamental sig rt ws ls lr g ms sl lvl (ECaseMatch e r m u) _ cs ht msM (SSCaseMatch se _ sm su) =
    case (ht, msM) of
        (TyCaseMatch de _ dm du, MSCaseMatch me mm mu) ->
            case closeEAtCaseMatch Zero sl e r m u of
                Refl ->
                    let re = modeFundamental sig rt ws ls lr g ms sl L0 e TMatchability cs de me se
                     in case closeTAtMatch Zero sl of
                            Refl -> case re of
                                MVBare (Is mFlag) st -> case mFlag of
                                    Matchable ->
                                        redAtExpandM @ProgOpaque sig rt lvl (closeT sl r) (ncsTrans (stepsCaseMatchScrut st) (ncsSingle Refl SCaseMatchM)) (modeFundamental sig rt ws ls lr g ms sl lvl m r cs dm mm sm)
                                    Unmatchable ->
                                        redAtExpandM @ProgOpaque sig rt lvl (closeT sl r) (ncsTrans (stepsCaseMatchScrut st) (ncsSingle Refl SCaseMatchU)) (modeFundamental sig rt ws ls lr g ms sl lvl u r cs du mu su)
                                MVCast (Is mFlag) _ st -> case mFlag of
                                    Matchable ->
                                        redAtExpandM @ProgOpaque sig rt lvl (closeT sl r) (ncsTrans (stepsCaseMatchScrut st) (ncsSingle Refl SCaseMatchCastM)) (modeFundamental sig rt ws ls lr g ms sl lvl m r cs dm mm sm)
                                    Unmatchable ->
                                        redAtExpandM @ProgOpaque sig rt lvl (closeT sl r) (ncsTrans (stepsCaseMatchScrut st) (ncsSingle Refl SCaseMatchCastU)) (modeFundamental sig rt ws ls lr g ms sl lvl u r cs du mu su)
modeFundamental sig rt ws ls lr g ms sl lvl (ECaseLit e r ks arms def) _ cs ht msL (SSCaseLit se _ slbs sdef) =
    case (ht, msL) of
        (TyCaseLit de _ _ lbs ddef, MSCaseLit me mlbs mdef) ->
            case modeSideTyEq de me of
                Refl -> case stratSideTyEq de se of
                    Refl -> case typeOfD sig g e de of
                        Is (TPrim p) -> case closeEAtCaseLit Zero sl e r ks arms def of
                            Refl ->
                                let re = modeFundamental sig rt ws ls lr g ms sl L0 e (TPrim p) cs de me se
                                    de' = closeHasType sig rt g sl e (TPrim p) cs de
                                 in case closeTAtPrim Zero sl p of
                                        Refl -> case primFromTagTag p of
                                            Refl ->
                                                case (litScrutStep sig ws (closeE sl e) de' re :: LitScrutStep sig p (closeE sl e) (closeT sl r) ks (closeEsAt (Succ Zero) sl arms) (closeEAt (Succ Zero) sl def)) of
                                                    LitScrutStep l eqL stepsCase -> case eqL of
                                                        Refl ->
                                                            let r1Lit :: Red1M ProgOpaque sig rt (TPrim (litType l)) (ELit l)
                                                                r1Lit = R1Base LPrimitiveResult (case primFromTagTag (litType l) of Refl -> PVBare (Is l) Refl StarRefl)
                                                             in case closeEntryAtTerm Zero sl (TPrim (litType l)) of
                                                                    Refl -> case closeTAtPrim Zero sl (litType l) of
                                                                        Refl ->
                                                                            let cs' = CSCons cs (SHTerm (Is (ELit l)) TyLit r1Lit)
                                                                                rBr =
                                                                                    evalModeLitBranch
                                                                                        sig
                                                                                        rt
                                                                                        ws
                                                                                        ls
                                                                                        lr
                                                                                        (ETerm (TPrim (litType l)) : g)
                                                                                        (ModeL : ms)
                                                                                        (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) (ELit l) sl)
                                                                                        lvl
                                                                                        (findLit l ks)
                                                                                        ks
                                                                                        arms
                                                                                        def
                                                                                        (shiftTy Zero r)
                                                                                        cs'
                                                                                        lbs
                                                                                        mlbs
                                                                                        slbs
                                                                                        ddef
                                                                                        mdef
                                                                                        sdef
                                                                             in case closeTAtShift Zero sl r of
                                                                                    Refl -> case substShiftTy Zero (termRepl (ELit l)) (closeT sl r) of
                                                                                        Refl -> case closeBranchAt (Succ Zero) sl (findLit l ks) arms def of
                                                                                            Refl -> redAtExpandM @ProgOpaque sig rt lvl (closeT sl r) stepsCase rBr
modeFundamental sig rt ws ls lr@(MkLeastRoles rsig _) g ms sl L0 (ECase q e r alts) _ cs ht msC (SSCase (Is ts3) se ldS lkaS _ altsS) =
    case (ht, msC) of
        (TyCase _ de ldH karH _ altsH, MSCase (Is ts2) me ldM altsM) ->
            case applyArgsSplit (typeOfD sig g e de) karH of
                Is2 (TCon d1) ts1 -> case lookupAlgIdx ldM of
                    Is d2 -> case lookupIdx ldS of
                        Is d3 -> case tConAppInj2 d1 ts1 d2 ts2 (modeSideTyEq de me) of
                            Eq2 Refl Refl -> case tConAppInj2 d1 ts1 d3 ts3 (stratSideTyEq de se) of
                                Eq2 Refl Refl -> case lookupAlgUnique (lookupAlgInd ldS) ldH of
                                    AlgEq Refl Refl -> case lookupAlgUnique (lookupAlgInd ldS) ldM of
                                        AlgEq Refl Refl -> case lookupVal sig ldS of
                                            Is (MkDecl ks _) -> case closeEAtCase Zero sl q e r alts of
                                                Refl -> case closeTAtConApp Zero sl d1 ts1 of
                                                    Refl -> case closeTsAtNil Zero sl of
                                                        Refl ->
                                                            let re = modeFundamental sig rt ws ls lr g ms sl L0 e (tConApp d1 ts1) cs de me se
                                                                de' = closeHasType sig rt g sl e (tConApp d1 ts1) cs de
                                                                lka' = closeLogicalKArgs sig rt g sl ts1 ks [] cs lkaS
                                                             in case skel0ConAppEq sig rt d1 (closeTs sl ts1) ldS of
                                                                    Refl -> case muDataBareAtConApp sig rt d1 (closeTs sl ts1) (closeE sl e) ws (allCastClosedRed0M @ProgOpaque sig rt (instOpenSkels (keepParamList ks (rolesOf rt d1) (skelUsWith sig rt (lenSig sig) [] (eraseTys (closeTs sl ts1)))) (declBases sig rt d1))) de' re of
                                                                        BareMuData j tsB ord xs kos es conCodes lcode st rdy ifields ->
                                                                            let dCon = preserveSteps sig ws (closeE sl e) (ECon d1 j tsB ord xs kos es) de' st
                                                                             in case dCon of
                                                                                    TyCon ld' lcon _ okCon -> case lookupAlgUnique (lookupAlgInd ldS) ld' of
                                                                                        AlgEq Refl Refl -> case tConAppInj d1 tsB (closeTs sl ts1) Refl of
                                                                                            Refl -> case lookupVal sig ldS of
                                                                                                Is (MkDecl _ csCons) -> case lookupVal csCons lcon of
                                                                                                    Is (MkCon slots) ->
                                                                                                        case evalCompiledSlots sig rt d1 j ks (closeTs sl ts1) slots xs kos es ws ls rsig ldS lcon lka' okCon of
                                                                                                            CompiledSlotsRes _ lcode' scm ->
                                                                                                                case lookupUnique lcode lcode' of
                                                                                                                    Refl ->
                                                                                                                        case evalModeAlt sig rt ws ls lr g ms sl q j alts csCons slots ts1 r cs lcon altsH altsM altsS of
                                                                                                                            EvalModeAltRes pis alt' lalt dalt' vAlt rAlt ->
                                                                                                                                let rApplied =
                                                                                                                                        applyRedGAltM
                                                                                                                                            sig
                                                                                                                                            rt
                                                                                                                                            ws
                                                                                                                                            ls
                                                                                                                                            CallLogical
                                                                                                                                            d1
                                                                                                                                            (keepParamList ks (rolesOf rt d1) (skelUsWith sig rt (lenSig sig) [] (eraseTys (closeTs sl ts1))))
                                                                                                                                            slots
                                                                                                                                            pis
                                                                                                                                            alt'
                                                                                                                                            xs
                                                                                                                                            kos
                                                                                                                                            es
                                                                                                                                            (tyArgs (revTys (closeTs sl ts1)))
                                                                                                                                            (closeT sl r)
                                                                                                                                            conCodes
                                                                                                                                            dalt'
                                                                                                                                            vAlt
                                                                                                                                            okCon
                                                                                                                                            rdy
                                                                                                                                            scm
                                                                                                                                            ifields
                                                                                                                                            rAlt
                                                                                                                                 in case applyOrdSlotOrder slots alt' xs kos es of
                                                                                                                                        Refl ->
                                                                                                                                            red0ExpandM @ProgOpaque
                                                                                                                                                sig
                                                                                                                                                rt
                                                                                                                                                (skel0 sig rt (closeT sl r))
                                                                                                                                                (ncsTrans (stepsCaseScrut st) (ncsSingle Refl (SCase rdy lalt)))
                                                                                                                                                rApplied
modeFundamental sig rt ws ls lr@(MkLeastRoles rsig _) g ms sl L0 (ECaseR q i e co r alts) _ cs der msCR (SSCaseR (Is ts3) se ldS lkaS _ altsS) =
    case (der, msCR) of
        (TyCaseR _ de _ hco ldH karH _ altsH, MSCaseR (Is ts2) me ldM altsM) ->
            case applyArgsSplit (typeOfD sig g e de) karH of
                Is2 (TCon d1) ts1 -> case lookupAlgIdx ldM of
                    Is d2 -> case lookupIdx ldS of
                        Is d3 -> case tConAppInj2 d1 ts1 d2 ts2 (modeSideTyEq de me) of
                            Eq2 Refl Refl -> case tConAppInj2 d1 ts1 d3 ts3 (stratSideTyEq de se) of
                                Eq2 Refl Refl -> case lookupAlgUnique (lookupAlgInd ldS) ldH of
                                    AlgEq Refl Refl -> case lookupAlgUnique (lookupAlgInd ldS) ldM of
                                        AlgEq Refl Refl -> case lookupVal sig ldS of
                                            Is (MkDecl ks _) -> case closeEAtCaseR Zero sl q i e co r alts of
                                                Refl -> case closeTAtConApp Zero sl d1 ts1 of
                                                    Refl -> case closeTsAtNil Zero sl of
                                                        Refl -> case closeTAtReflect Zero sl e of
                                                            Refl ->
                                                                let re = modeFundamental sig rt ws ls lr g ms sl L0 e (tConApp d1 ts1) cs de me se
                                                                    de' = closeHasType sig rt g sl e (tConApp d1 ts1) cs de
                                                                    hco' = closeCoHas sig rt g sl co i (reflect e) cs hco
                                                                    dCase' = closeHasType sig rt g sl (ECaseR q i e co r alts) r cs der
                                                                    lka' = closeLogicalKArgs sig rt g sl ts1 ks [] cs lkaS
                                                                 in case skel0ConAppEq sig rt d1 (closeTs sl ts1) ldS of
                                                                        Refl -> case muDataBareAtConApp sig rt d1 (closeTs sl ts1) (closeE sl e) ws (allCastClosedRed0M @ProgOpaque sig rt (instOpenSkels (keepParamList ks (rolesOf rt d1) (skelUsWith sig rt (lenSig sig) [] (eraseTys (closeTs sl ts1)))) (declBases sig rt d1))) de' re of
                                                                            BareMuData j tsB ord xs kos es conCodes lcode st rdy ifields ->
                                                                                let dCon = preserveSteps sig ws (closeE sl e) (ECon d1 j tsB ord xs kos es) de' st
                                                                                 in case dCon of
                                                                                        TyCon ld' lcon _ okCon -> case lookupAlgUnique (lookupAlgInd ldS) ld' of
                                                                                            AlgEq Refl Refl -> case tConAppInj d1 tsB (closeTs sl ts1) Refl of
                                                                                                Refl -> case lookupVal sig ldS of
                                                                                                    Is (MkDecl _ csCons) -> case lookupVal csCons lcon of
                                                                                                        Is (MkCon slots) ->
                                                                                                            case evalModeAltR sig rt ws ls lr g ms sl q j alts csCons slots ts1 i d1 Zero r cs lcon altsH altsM altsS of
                                                                                                                EvalModeAltRRes _ fs pis alt' slen fo lalt dalt' vAlt rAlt ->
                                                                                                                    case plusZeroR' j of
                                                                                                                        Refl -> case fieldsOfZeroExCo fo okCon of
                                                                                                                            FieldsOfEmpty Refl Refl ->
                                                                                                                                case evalCompiledSlots sig rt d1 j ks (closeTs sl ts1) slots [] [] es ws ls rsig ldS lcon lka' okCon of
                                                                                                                                    CompiledSlotsRes _ lcode' scm ->
                                                                                                                                        case lookupUnique lcode lcode' of
                                                                                                                                            Refl ->
                                                                                                                                                case stepsCaseRScrut sig (closeT sl q) (closeT sl i) (closeE sl e) (ECon d1 j (closeTs sl ts1) (slotOrder slots) [] [] es) (closeCo sl co) (closeT sl r) (closeEs sl alts) ws de' hco' st of
                                                                                                                                                    CaseRScrutSteps coFinal _ stepsScrut ->
                                                                                                                                                        let stepsFull = ncsTrans stepsScrut (ncsSingle Refl (SCaseR rdy lalt))
                                                                                                                                                            dFinal = preserveNcs sig ws (ECaseR (closeT sl q) (closeT sl i) (closeE sl e) (closeCo sl co) (closeT sl r) (closeEs sl alts)) (ECoApp (applyOrd (slotOrder slots) alt' [] [] es) coFinal) dCase' stepsFull
                                                                                                                                                            rApplied =
                                                                                                                                                                applyRedAltM
                                                                                                                                                                    sig
                                                                                                                                                                    rt
                                                                                                                                                                    ws
                                                                                                                                                                    ls
                                                                                                                                                                    CallLogical
                                                                                                                                                                    d1
                                                                                                                                                                    j
                                                                                                                                                                    (keepParamList ks (rolesOf rt d1) (skelUsWith sig rt (lenSig sig) [] (eraseTys (closeTs sl ts1))))
                                                                                                                                                                    slots
                                                                                                                                                                    pis
                                                                                                                                                                    fs
                                                                                                                                                                    (tyArgs (revTys (closeTs sl ts1)))
                                                                                                                                                                    alt'
                                                                                                                                                                    (closeT sl i)
                                                                                                                                                                    (closeTs sl ts1)
                                                                                                                                                                    (closeT sl r)
                                                                                                                                                                    []
                                                                                                                                                                    es
                                                                                                                                                                    conCodes
                                                                                                                                                                    slen
                                                                                                                                                                    fo
                                                                                                                                                                    dalt'
                                                                                                                                                                    vAlt
                                                                                                                                                                    okCon
                                                                                                                                                                    scm
                                                                                                                                                                    ifields
                                                                                                                                                                    rAlt
                                                                                                                                                         in case applyOrdFieldsOf slots alt' es fo okCon of
                                                                                                                                                                Refl ->
                                                                                                                                                                    red0ExpandM @ProgOpaque
                                                                                                                                                                        sig
                                                                                                                                                                        rt
                                                                                                                                                                        (skel0 sig rt (closeT sl r))
                                                                                                                                                                        stepsFull
                                                                                                                                                                        ( elimRedCoArrM @ProgOpaque
                                                                                                                                                                            sig
                                                                                                                                                                            rt
                                                                                                                                                                            ws
                                                                                                                                                                            ls
                                                                                                                                                                            (skel0 sig rt (closeT sl r))
                                                                                                                                                                            (applyArgs alt' es)
                                                                                                                                                                            coFinal
                                                                                                                                                                            (skel0BoundedAny sig rt (closeT sl r))
                                                                                                                                                                            dFinal
                                                                                                                                                                            rApplied
                                                                                                                                                                        )
modeFundamental sig rt ws ls lr g ms sl lvl2 (ELet mp a e body) _ cs ht msL (SSLet ka se sb) =
    case (ht, msL) of
        (TyLet _ _ de db fr _, MSLet me mb) ->
            case modeSideTyEq db mb of
                Refl -> case stratSideTyEq db sb of
                    Refl -> case typeOfD sig (ETerm a : g) body db of
                        Is r -> case closeEAtLet Zero sl mp a e body of
                            Refl -> case closeTAtLower Zero sl r of
                                Refl -> case closeKAtType Zero sl of
                                    Refl -> case closeEntryAtTerm Zero sl a of
                                        Refl ->
                                            let de' = closeHasType sig rt g sl e a cs de
                                                r1e = case isLevel ka of
                                                    Is L0 -> R1Base (LLiftedResult (closeLogicalKind sig rt g sl a KType cs ka)) (modeFundamental sig rt ws ls lr g ms sl L0 e a cs de me se)
                                                    Is L1 -> modeFundamental sig rt ws ls lr g ms sl L1 e a cs de me se
                                                cs' = CSCons cs (SHTerm (Is (closeE sl e)) de' r1e)
                                                rBody =
                                                    modeFundamental
                                                        sig
                                                        rt
                                                        ws
                                                        ls
                                                        lr
                                                        (ETerm a : g)
                                                        (ModeL : ms)
                                                        (SLCons (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) (closeE sl e) sl)
                                                        lvl2
                                                        body
                                                        r
                                                        cs'
                                                        db
                                                        mb
                                                        sb
                                                fr' = closeFreshTyZero Zero sl r fr
                                             in case lowerFresh (closeTAt (Succ Zero) sl r) fr' of
                                                    Refl -> case substShiftTy Zero (termRepl (closeE sl e)) (lowerTy (closeTAt (Succ Zero) sl r)) of
                                                        Refl -> redAtExpandM @ProgOpaque sig rt lvl2 (lowerTy (closeTAt (Succ Zero) sl r)) (ncsSingle Refl SLet) rBody
modeFundamental sig rt ws _ lr g _ sl _ (EAbsurd r co) _ cs der _ (SSAbsurd _) =
    case closeEAtAbsurd Zero sl r co of
        Refl -> case closeHasType sig rt g sl (EAbsurd r co) r cs der of
            TyAbsurd hco' ap' _ -> absurdClosedWith sig rt ws lr (closeCo sl co) hco' ap'
modeFundamental sig rt ws ls lr g ms sl L1 e a cs ht m (SS0To1 s0) =
    R1Base
        (closeLogicalRuntime sig rt g sl a cs (stratRegularity0 sig g e a ht s0))
        (modeFundamental sig rt ws ls lr g ms sl L0 e a cs ht m s0)

-- ---------------------------------------------------------------------------
-- 6. Public closed normalization, canonical forms, and reification theorems
-- ---------------------------------------------------------------------------

-- | Fundamental theorem specialized to a closed 'LogicalModeOk' derivation.
modeFundamentalClosed ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    foreach (lvl :: Level) (e :: Expr) (a :: Ty) ->
    LogicalModeOk sig [] [] lvl e a ->
    RedAtM ProgOpaque sig rt lvl a e
modeFundamentalClosed sig rt ws ls lr lvl e a (MkLogicalModeOk ht m s) =
    modeFundamental sig rt ws ls lr [] [] SLNil lvl e a CSNil ht m s

-- | Weak-head normalization for every closed 'LogicalModeOk' expression (Levels 'L0' and 'L1').
modeNormalize ::
    forall lvl.
    foreach (sig :: Sig) (e :: Expr) (a :: Ty) ->
    LogicalWfSig sig ->
    LogicalModeOk sig [] [] lvl e a ->
    NormalizesTo sig e
modeNormalize sig e a (MkLogicalWfSig rt ws ls lr) d@(MkLogicalModeOk ht _ s) =
    case isLevelStrat s of
        Is L0 -> red0NormM @ProgOpaque sig rt ws (skel0 sig rt a) e ht (modeFundamentalClosed sig rt ws ls lr L0 e a d)
        Is L1 -> red1Norm sig rt ws a e ht (modeFundamentalClosed sig rt ws ls lr L1 e a d)

-- | Call-by-name runtime normalization after full type and coercion erasure.
modeNormalizeRuntime ::
    forall lvl.
    foreach (sig :: Sig) (e :: Expr) (a :: Ty) ->
    LogicalWfSig sig ->
    LogicalModeOk sig [] [] lvl e a ->
    RNormalizes (eraseTerm e)
modeNormalizeRuntime sig e a lws@(MkLogicalWfSig _ ws _ _) d =
    case modeNormalize sig e a lws d of
        NormalizesTo v st val ->
            RNormalizes (eraseTerm v) (eraseSteps sig ws e (logicalModeToHasType d) st) (eraseValue val)

-- | Call-by-need runtime normalization transferring termination to a head-matching 'Answer'.
modeNormalizeNeed ::
    forall lvl.
    foreach (sig :: Sig) (e :: Expr) (a :: Ty) ->
    LogicalWfSig sig ->
    LogicalModeOk sig [] [] lvl e a ->
    NeedNormalizes (eraseTerm e)
modeNormalizeNeed sig e a lws d =
    case modeNormalizeRuntime sig e a lws d of
        RNormalizes rv rsteps rval ->
            NeedNormalizes rv rsteps rval (needCompleteDirect (eraseTerm e) rv rsteps rval)

-- | Canonical constructor value form for every closed 'LogicalModeOk' expression of algebraic datatype @tConApp d ts@.
modeCanonicalData ::
    forall lvl.
    foreach (sig :: Sig) (d :: Nat) (ks :: List Kind) (cs :: List Con) (ts :: List Ty) (e :: Expr) ->
    LogicalWfSig sig ->
    Lookup sig d (MkDecl ks cs) ->
    LogicalModeOk sig [] [] lvl e (tConApp d ts) ->
    CanonicalData sig d cs ts e
modeCanonicalData sig d ks _ ts e (MkLogicalWfSig rt ws ls lr) ld de@(MkLogicalModeOk ht _ s) =
    let r0 :: Red0M ProgOpaque sig rt (skel0 sig rt (tConApp d ts)) e
        r0 = case isLevelStrat s of
            Is L0 -> modeFundamentalClosed sig rt ws ls lr L0 e (tConApp d ts) de
            Is L1 -> case modeFundamentalClosed sig rt ws ls lr L1 e (tConApp d ts) de of
                R1Base _ r -> r
                R1AllType _ _ _ _ -> tConAppAbsurd d ts Refl
                R1AllIdx _ _ _ _ -> tConAppAbsurd d ts Refl
                R1Arr _ _ _ _ -> tConAppAbsurd d ts Refl
                R1ArrThunk _ _ _ -> tConAppAbsurd d ts Refl
                R1Pi _ _ _ _ _ -> tConAppAbsurd d ts Refl
                R1PiThunk _ _ _ -> tConAppAbsurd d ts Refl
                R1CoArr _ _ _ -> tConAppAbsurd d ts Refl
                R1CoArrR _ _ _ -> tConAppAbsurd d ts Refl
     in case skel0ConAppEq sig rt d ts ld of
            Refl -> case muDataBareAtConApp sig rt d ts e ws (allCastClosedRed0M @ProgOpaque sig rt (instOpenSkels (keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] (eraseTys ts))) (declBases sig rt d))) ht r0 of
                BareMuData j ts2 ord xs kos es _ _ st rdy _ ->
                    case preserveSteps sig ws e (ECon d j ts2 ord xs kos es) ht st of
                        TyCon ld' lcon _ _ -> case lookupAlgUnique (lookupAlgInd ld) ld' of
                            AlgEq Refl Refl -> case tConAppInj d ts2 ts Refl of
                                Refl -> CanonicalData j xs kos es lcon st rdy

-- | Canonical matchability value form for every closed 'LogicalModeOk' expression of type 'TMatchability'.
modeCanonicalMatch ::
    forall lvl.
    foreach (sig :: Sig) (e :: Expr) ->
    LogicalWfSig sig ->
    LogicalModeOk sig [] [] lvl e TMatchability ->
    CanonicalMatch sig e
modeCanonicalMatch sig e (MkLogicalWfSig rt ws ls lr) de@(MkLogicalModeOk _ _ s) =
    let r0 :: RedMatch sig e
        r0 = case isLevelStrat s of
            Is L0 -> modeFundamentalClosed sig rt ws ls lr L0 e TMatchability de
            Is L1 -> case modeFundamentalClosed sig rt ws ls lr L1 e TMatchability de of
                R1Base _ r -> r
     in case r0 of
            MVBare (Is m) st -> CanonicalMatch m (NormalizesTo (EMatch m) st VMatch)
            MVCast (Is m) (Is r0c) st -> CanonicalMatch m (NormalizesTo (ECastR (EMatch m) r0c) st (VCastR CRVMatch))

-- | Canonical primitive literal value form for every closed 'LogicalModeOk' expression of type @TPrim p@.
modeCanonicalPrim ::
    forall lvl.
    foreach (sig :: Sig) (p :: PrimTy) (e :: Expr) ->
    LogicalWfSig sig ->
    LogicalModeOk sig [] [] lvl e (TPrim p) ->
    CanonicalPrim sig p e
modeCanonicalPrim sig p e (MkLogicalWfSig rt ws ls lr) de@(MkLogicalModeOk _ _ s) =
    let r0 :: Red0M ProgOpaque sig rt (skel0 sig rt (TPrim p)) e
        r0 = case isLevelStrat s of
            Is L0 -> modeFundamentalClosed sig rt ws ls lr L0 e (TPrim p) de
            Is L1 -> case modeFundamentalClosed sig rt ws ls lr L1 e (TPrim p) de of
                R1Base _ r -> r
     in case primFromTagTag p of
            Refl -> case r0 of
                PVBare (Is l) eq st -> CanonicalPrim l eq (NormalizesTo (ELit l) st VLit)
                PVCast (Is l) (Is r0c) eq st -> CanonicalPrim l eq (NormalizesTo (ECastR (ELit l) r0c) st (VCastR CRVLit))

-- | Reify a closed 'LogicalModeOk' expression to its typed weak-head normal form.
modeReifyClosed ::
    forall lvl.
    foreach (sig :: Sig) (e :: Expr) (a :: Ty) ->
    LogicalWfSig sig ->
    LogicalModeOk sig [] [] lvl e a ->
    LogicalNF sig e
modeReifyClosed sig e a lws@(MkLogicalWfSig _ ws _ _) de =
    case modeNormalize sig e a lws de of
        NormalizesTo v st val ->
            NFValue v st val (preserveSteps sig ws e v (logicalModeToHasType de) st)

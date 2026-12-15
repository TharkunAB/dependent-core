{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Standalone reference presentation of the logical sub-judgment over
'DHCore.Dep.Syntax'.

This module is preserved as a clean, self-contained presentation of the
logical typing rules without 'DHCore.Dep.Adjoint.Mode',
'DHCore.Dep.Linear.TypedUsage', or 'DHCore.Dep.Adjoint.Check' machinery.
It re-exports the single-source-of-truth predicative universe stratification
and signature guard from "DHCore.Dep.Logical.Universe".

The active normalization, canonical forms, and consistency pipeline runs
directly over 'HasType' + 'ModeSideOk' / 'AdjointOk' without depending on
this module ("DHCore.Dep.Logical.ModeCheck",
"DHCore.Dep.Logical.ModeFundamental", "DHCore.Dep.Logical.Consistency",
"DHCore.Dep.Adjoint.Check").

See Note [Standalone reference presentation of LogicalHasType] and
Note [Universe stratification and Godel's incompleteness boundary] in
"DHCore.Dep.Logical.Universe".
-}
module DHCore.Dep.Logical.Typing (
    -- * Predicative universe levels
    Level (..),

    -- * Well-formed logical signatures and contexts
    LogicalWfSig (..),
    mkLogicalWfSig (..),
    logicalToWfSig (..),
    logicalToLogicalSig (..),
    LogicalWfCtx (..),

    -- * Stratified logical kinding
    logicalDecl (..),
    LogicalWfIdxKind (..),
    LogicalKind (..),
    LogicalKArgs (..),
    LogicalRuntimeType (..),
    LogicalRuntimeTypeH (..),
    SomeLogicalRuntimeTypeH (..),
    forgetRuntimeH (..),
    toRuntimeTypeH (..),
    LogicalRuntimeTypeH (..),
    SomeLogicalRuntimeTypeH (..),
    forgetRuntimeH (..),
    toRuntimeTypeH (..),

    -- * Standalone logical typing
    LogicalLitBranches (..),
    LogicalSlotsOk (..),
    LogicalAltsOk (..),
    LogicalAltsROk (..),
    LogicalHasType (..),
    FieldKinds (..),
    LogicalBranch (..),

    -- * Embedding theorems into the full Dependent Core kernel
    logicalIdxToWfKind (..),
    logicalKArgsToKArgs (..),
    logicalToHasKind (..),
    logicalToRuntimeType (..),
    logicalToRuntimeTypeH (..),
    logicalToRuntimeTypeH (..),
    logicalToLitBranches (..),
    logicalToSlotsOk (..),
    logicalToAltsOk (..),
    logicalToAltsROk (..),
    logicalToHasType (..),
    logicalWfCtxToWfCtx (..),
) where

import DHCore.Dep.Fresh (FreshTy, LetIndexOk)
import DHCore.Dep.LocalContext (WfCtx (..), WfEntry (..))
import DHCore.Dep.Logical.FixDataSyntax (DataFixAlt, DataPremises, FixAltsShape, dataFix (..))
import DHCore.Dep.Logical.FixNatSyntax (LamB (..), NatDecl, RetSuccCtx, RetZeroCtx, arrsTy (..), lamsLen (..), natFixN (..), natFixR (..), telCtx (..), telLift (..))
import DHCore.Dep.Logical.Universe (
    Level (..),
    LogicalKArgs (..),
    LogicalKind (..),
    LogicalRuntimeType (..),
    LogicalRuntimeTypeH (..),
    LogicalWfIdxKind (..),
    LogicalWfSig (..),
    SomeLogicalRuntimeTypeH (..),
    forgetRuntimeH (..),
    logicalDecl (..),
    logicalIdxToWfKind (..),
    logicalKArgsToKArgs (..),
    logicalToHasKind (..),
    logicalToLogicalSig (..),
    logicalToRuntimeType (..),
    logicalToRuntimeTypeH (..),
    logicalToWfSig (..),
    mkLogicalWfSig (..),
    toRuntimeTypeH (..),
 )
import DHCore.Dep.Prim (PrimLit, litType (..))
import DHCore.Dep.PrimCase (validKeys (..))
import DHCore.Dep.Retained (mkRetFun (..))
import DHCore.Dep.Sig (
    Con (..),
    Decl (..),
    Eqn (..),
    FieldsOf (..),
    Is (..),
    Lookup (..),
    Sig,
    Slot (..),
    galtTyH (..),
    lookupAlgInd (..),
    slotOrder (..),
 )
import DHCore.Dep.Syntax (
    Arg (..),
    Expr (..),
    KTyClass (..),
    KType,
    KVal,
    Kind (..),
    LevityVal (..),
    MatchFlag (..),
    RArg (..),
    SortTyCon (..),
    Ty (..),
    altTy (..),
    instCo (..),
    instRCo (..),
    instTm (..),
    instTy (..),
    lowerTy (..),
    primRepTy (..),
    reflect (..),
    revTys (..),
    shiftTy (..),
    shiftTyN (..),
    substParamsD (..),
    substParamsKindD (..),
    tConApp (..),
    tyArgs (..),
 )
import DHCore.Dep.Typing (
    AltsOk,
    AltsOkM (..),
    AltsROk,
    AltsROkM (..),
    Apart,
    CoHas,
    Entry (..),
    FieldMultsOk,
    HasKind (..),
    HasType,
    HasTypeM (..),
    IsConcreteLev (..),
    IsConcreteRep (..),
    LitBranches,
    LitBranchesM (..),
    LookupEntry,
    RCoHas,
    SlotMultsOk,
    SlotsOk,
    SlotsOkM (..),
    SomeRuntimeType (..),
    WfKind (..),
    WfKindValHead (..),
    WfResultKind (..),
    liftedResult,
    primitiveResult,
    relCtx (..),
 )
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Standalone reference presentation of LogicalHasType]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
This module defines a standalone logical sub-judgment ('LogicalHasType') over
'DHCore.Dep.Syntax' that reads directly as an inductive typing relation
without wading through adjoint mode theories, linear usage contexts, or
overlay checkers:

  * It reuses the single predicative universe guard ('Level', 'LogicalKind',
    'LogicalWfSig') from "DHCore.Dep.Logical.Universe".
  * Every derivation of 'LogicalHasType' embeds directly into the full kernel
    judgment 'HasType' via 'logicalToHasType'.
  * Active normalization, canonical forms, and logical consistency run
    directly over 'HasType' + 'ModeSideOk ModeL' + 'StratSideOk' in
    "DHCore.Dep.Logical.ModeFundamental", "DHCore.Dep.Logical.Consistency",
    and "DHCore.Dep.Adjoint.Check", which have zero dependency on this module.
  * "DHCore.Dep.Logical.TypingBridge" provides a standalone bridge between
    this reference judgment and the active 'LogicalModeOk' pipeline.
-}

-- | Well-formedness of a context for the logical fragment.
type LogicalWfCtx :: Sig -> List Entry -> Type
data LogicalWfCtx sig g where
    LWCNil :: LogicalWfCtx sig []
    LWCType :: LogicalWfCtx sig g -> LogicalWfCtx sig (EType KType : g)
    LWCTypeIdx ::
        LogicalWfIdxKind sig g k ->
        LogicalWfCtx sig g ->
        LogicalWfCtx sig (EType k : g)
    LWCTerm ::
        LogicalKind sig g lvl a KType ->
        LogicalWfCtx sig g ->
        LogicalWfCtx sig (ETerm a : g)
    LWCTermPrim ::
        Is p ->
        LogicalWfCtx sig g ->
        LogicalWfCtx sig (ETerm (TPrim p) : g)
    LWCRet ::
        LogicalKind sig g L0 a KType ->
        LogicalWfCtx sig g ->
        LogicalWfCtx sig (ERet a : g)
    LWCTypeR ::
        LogicalKind sig g L0 a KType ->
        LogicalWfCtx sig g ->
        LogicalWfCtx sig (ETypeR a : g)
    LWCCoer ::
        HasKind sig g t1 k ->
        HasKind sig g t2 k ->
        LogicalWfCtx sig g ->
        LogicalWfCtx sig (ECoer t1 t2 : g)
    LWCCoerR ::
        HasKind sig g t1 KType ->
        HasKind sig g t2 KType ->
        LogicalWfCtx sig g ->
        LogicalWfCtx sig (ECoerR t1 t2 : g)

-- | Literal case branches in the logical fragment.
type LogicalLitBranches :: Sig -> List Entry -> Level -> List PrimLit -> List Expr -> Ty -> Type
data LogicalLitBranches sig g lvl ks es t where
    LLBNil :: LogicalLitBranches sig g lvl [] [] t
    LLBCons ::
        LogicalHasType sig g lvl e t ->
        LogicalLitBranches sig g lvl ks es t ->
        LogicalLitBranches sig g lvl (l : ks) (e : es) t

{- | Constructor arguments checked in telescope order in the logical fragment.
Existential slots are restricted to index kinds @KTy a@ (enforced by
'LogicalSig' as well as here), and fields are typed at level 'L0'.
-}
type LogicalSlotsOk :: Sig -> List Entry -> List Slot -> List Ty -> List RArg -> List Expr -> List Arg -> Type
data LogicalSlotsOk sig g slots xs kos es env where
    LSlotsNil :: LogicalSlotsOk sig g [] [] [] [] env
    LSlotsExIdx ::
        HasKind sig g x (substParamsKindD Zero env (KTy (KClassVal h) a)) ->
        LogicalSlotsOk sig g slots xs kos es (ArgTy x : env) ->
        LogicalSlotsOk sig g (SEx (KTy (KClassVal h) a) : slots) (x : xs) kos es env
    LSlotsEq ::
        CoHas sig g ko (substParamsD Zero env l) (substParamsD Zero env rt) ->
        LogicalSlotsOk sig g slots xs kos es (ArgCo ko : env) ->
        LogicalSlotsOk sig g (SEq k1 k2 (MkEqn l rt) : slots) xs (RANom ko : kos) es env
    LSlotsEqR ::
        RCoHas sig g ko (substParamsD Zero env l) (substParamsD Zero env rt) ->
        LogicalSlotsOk sig g slots xs kos es env ->
        LogicalSlotsOk sig g (SEqR (MkEqn l rt) : slots) xs (RARep ko : kos) es env
    LSlotsPrim ::
        LogicalHasType sig g L0 e (TPrim p) ->
        LogicalSlotsOk sig g slots xs kos es env ->
        LogicalSlotsOk sig g (SPrimField p : slots) xs kos (e : es) env
    LSlotsField ::
        HasKind sig (relCtx g) (substParamsD Zero env f) KType ->
        LogicalHasType sig g L0 e (substParamsD Zero env f) ->
        LogicalSlotsOk sig g slots xs kos es (ArgTy (reflect e) : env) ->
        LogicalSlotsOk sig g (SField mp f : slots) xs kos (e : es) env

-- | Alternatives of an ordinary logical match.
type LogicalAltsOk :: Sig -> List Entry -> Ty -> List Expr -> List Con -> List Ty -> Ty -> Ty -> Type
data LogicalAltsOk sig g q alts cs ts hr r where
    LAltsNil :: LogicalAltsOk sig g q [] [] ts hr r
    LAltsCons ::
        SlotMultsOk q slots (tyArgs (revTys ts)) pis ->
        LogicalHasType sig g L0 alt (galtTyH slots pis (tyArgs (revTys ts)) hr r) ->
        LogicalAltsOk sig g q alts cs ts hr r ->
        LogicalAltsOk sig g q (alt : alts) (MkCon slots : cs) ts hr r

-- | Alternatives of a retained logical match.
type LogicalAltsROk :: Sig -> List Entry -> Ty -> List Expr -> List Con -> List Ty -> Ty -> Nat -> Nat -> Ty -> Type
data LogicalAltsROk sig g q alts cs ts i d j r where
    LAltsRNil :: LogicalAltsROk sig g q [] [] ts i d j r
    LAltsRCons ::
        FieldsOf slots mpis fs ->
        FieldMultsOk q mpis (tyArgs (revTys ts)) pis ->
        LogicalHasType sig g L0 alt (altTy pis fs (tyArgs (revTys ts)) i d j ts r []) ->
        LogicalAltsROk sig g q alts cs ts i d (Succ j) r ->
        LogicalAltsROk sig g q (alt : alts) (MkCon slots : cs) ts i d j r

-- | Checked kinds for all source field binder annotations in their scopes.
type FieldKinds :: Sig -> List Entry -> List LamB -> Type
data FieldKinds sig g bs where
    FieldKindsEnd :: FieldKinds sig g []
    FieldKindsCons ::
        LogicalRuntimeType sig g L0 a ->
        FieldKinds sig (ETerm a : g) bs ->
        FieldKinds sig g (MkLamB m mp a : bs)

-- | The logical typing premise of one structural alternative.
newtype LogicalBranch sig g e a = LogicalBranch (LogicalHasType sig g L0 e a)

{- | Standalone logical typing judgment over 'DHCore.Dep.Syntax'.
See Note [Standalone logical sub-judgment without System DE].
-}
type LogicalHasType :: Sig -> List Entry -> Level -> Expr -> Ty -> Type
data LogicalHasType sig g lvl e a where
    LTyVar ::
        LookupEntry g x (ETerm a) ->
        LogicalRuntimeType sig g lvl a ->
        LogicalHasType sig g lvl (EVar x) a
    LTyVarR ::
        LookupEntry g x (ERet a) ->
        LogicalKind sig g L0 a KType ->
        LogicalHasType sig g L0 (EVar x) a
    LTyVarTR ::
        LookupEntry g x (ETypeR a) ->
        LogicalKind sig g L0 a KType ->
        LogicalHasType sig g L0 (EVar x) a
    LTyMatch :: LogicalHasType sig g L0 (EMatch m) TMatchability
    LTyMultOne :: LogicalHasType sig g L0 EMultOne TMultiplicity
    LTyMultMany :: LogicalHasType sig g L0 EMultMany TMultiplicity
    LTyMultMul ::
        LogicalHasType sig g L0 p TMultiplicity ->
        LogicalHasType sig g L0 q TMultiplicity ->
        LogicalHasType sig g L0 (EMultMul p q) TMultiplicity
    LTyLit :: LogicalHasType sig g L0 (ELit l) (TPrim (litType l))
    LTyLam ::
        HasKind sig g mp (KVal TMultiplicity) ->
        LogicalKind sig g L0 a KType ->
        LogicalHasType sig (ETerm a : g) lvl e b ->
        FreshTy Zero b ->
        LogicalRuntimeTypeH sig g lvl (TTypeHead s2 r2) (lowerTy b) ->
        LogicalHasType sig g lvl (ELam tm mp a e) (TArr tm (TTm (EMatch Unmatchable)) mp (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead s2 r2) a (lowerTy b))
    LTyLamR ::
        HasKind sig g mp (KVal TMultiplicity) ->
        LogicalKind sig g L0 a KType ->
        LogicalKind sig (ERet a : g) lvl b KType ->
        LogicalHasType sig (ERet a : g) lvl e b ->
        LogicalHasType sig g lvl (ELamR tm vis mp a e) (mkRetFun tm vis mp a b)
    LTyApp ::
        LogicalHasType sig g lvl f (TArr tm mf mp h1 h2 a b) ->
        LogicalHasType sig g L0 e a ->
        LogicalHasType sig g lvl (EApp f e) b
    LTyAppR ::
        LogicalHasType sig g lvl f (TPi tm vis mp a b) ->
        LogicalHasType sig g L0 e a ->
        LogicalHasType sig g lvl (EApp f e) (instTm b e)
    LTyTLamIdx ::
        LogicalWfIdxKind sig g k ->
        LogicalKind sig (EType k : g) lvl b KType ->
        LogicalHasType sig (EType k : g) lvl e b ->
        LogicalHasType sig g lvl (ETLam tm k e) (TAll tm (TTm (EMatch Unmatchable)) k b)
    LTyTAppIdx ::
        LogicalHasType sig g lvl e (TAll tm mf (KTy (KClassVal h) a) b) ->
        HasKind sig g t (KTy (KClassVal h) a) ->
        LogicalHasType sig g lvl (ETApp e t) (instTy b t)
    LTyTLamType ::
        LogicalKind sig (EType KType : g) L1 b KType ->
        LogicalHasType sig (EType KType : g) L1 e b ->
        LogicalHasType sig g L1 (ETLam tm KType e) (TAll tm (TTm (EMatch Unmatchable)) KType b)
    LTyTAppType ::
        LogicalHasType sig g L1 e (TAll tm mf KType b) ->
        LogicalKind sig g L0 t KType ->
        LogicalHasType sig g L1 (ETApp e t) (instTy b t)
    LTyCoLam ::
        WfResultKind sig g k1 ->
        WfResultKind sig g k2 ->
        HasKind sig g t1 k1 ->
        HasKind sig g t2 k2 ->
        LogicalKind sig (ECoer t1 t2 : g) lvl b KType ->
        LogicalHasType sig (ECoer t1 t2 : g) lvl e b ->
        LogicalHasType sig g lvl (ECoLam t1 t2 e) (TCoArr k1 k2 t1 t2 b)
    LTyCoLamR ::
        HasKind sig g t1 KType ->
        HasKind sig g t2 KType ->
        LogicalKind sig (ECoerR t1 t2 : g) lvl b KType ->
        LogicalHasType sig (ECoerR t1 t2 : g) lvl e b ->
        LogicalHasType sig g lvl (ECoLamR t1 t2 e) (TCoArrR t1 t2 b)
    LTyCoApp ::
        LogicalHasType sig g lvl f (TCoArr k1 k2 t1 t2 b) ->
        CoHas sig g co t1 t2 ->
        LogicalHasType sig g lvl (ECoApp f co) (instCo b co)
    LTyCoAppR ::
        LogicalHasType sig g lvl f (TCoArrR t1 t2 b) ->
        RCoHas sig g rco t1 t2 ->
        LogicalHasType sig g lvl (ECoAppR f rco) (instRCo b rco)
    LTyCastPrim ::
        LogicalHasType sig g L0 e t ->
        CoHas sig g co t (TPrim p) ->
        Is p ->
        LogicalHasType sig g L0 (ECast e co) (TPrim p)
    LTyCast ::
        LogicalHasType sig g L0 e t1 ->
        CoHas sig g co t1 t2 ->
        LogicalKind sig g L0 t2 KType ->
        LogicalHasType sig g L0 (ECast e co) t2
    LTyCastRPrim ::
        LogicalHasType sig g L0 e t ->
        RCoHas sig g rco t (TPrim p) ->
        Is p ->
        LogicalHasType sig g L0 (ECastR e rco) (TPrim p)
    LTyCastR ::
        LogicalHasType sig g L0 e t1 ->
        RCoHas sig g rco t1 t2 ->
        LogicalKind sig g L0 t2 KType ->
        LogicalHasType sig g L0 (ECastR e rco) t2
    LTyCon ::
        Lookup sig d (MkDecl ks cs) ->
        Lookup cs i (MkCon slots) ->
        LogicalKArgs sig g ts ks [] ->
        LogicalSlotsOk sig g slots xs kos es (tyArgs (revTys ts)) ->
        LogicalHasType sig g L0 (ECon d i ts (slotOrder slots) xs kos es) (tConApp d ts)
    LTyCaseMatch ::
        LogicalHasType sig g L0 e TMatchability ->
        LogicalRuntimeType sig g lvl r ->
        LogicalHasType sig g lvl m r ->
        LogicalHasType sig g lvl u r ->
        LogicalHasType sig g lvl (ECaseMatch e r m u) r
    LTyCaseLit ::
        LogicalHasType sig g L0 e (TPrim p) ->
        LogicalRuntimeType sig g lvl r ->
        validKeys p ks :~: True ->
        LogicalLitBranches sig (ETerm (TPrim p) : g) lvl ks arms (shiftTy Zero r) ->
        LogicalHasType sig (ETerm (TPrim p) : g) lvl def (shiftTy Zero r) ->
        LogicalHasType sig g lvl (ECaseLit e r ks arms def) r
    LTyCase ::
        HasKind sig g q (KVal TMultiplicity) ->
        LogicalHasType sig g L0 e (tConApp d ts) ->
        Lookup sig d (MkDecl ks cs) ->
        LogicalKArgs sig g ts ks [] ->
        LogicalRuntimeTypeH sig g L0 hr r ->
        LogicalAltsOk sig g q alts cs ts hr r ->
        LogicalHasType sig g L0 (ECase q e r alts) r
    LTyCaseR ::
        HasKind sig g q (KVal TMultiplicity) ->
        LogicalHasType sig g L0 e (tConApp d ts) ->
        HasKind sig g i (KVal (tConApp d ts)) ->
        CoHas sig g co i (reflect e) ->
        Lookup sig d (MkDecl ks cs) ->
        LogicalKArgs sig g ts ks [] ->
        LogicalKind sig g L0 r KType ->
        LogicalAltsROk sig g q alts cs ts i d Zero r ->
        LogicalHasType sig g L0 (ECaseR q i e co r alts) r
    LTyLet ::
        HasKind sig g mp (KVal TMultiplicity) ->
        LogicalKind sig g lvl1 a KType ->
        LogicalHasType sig g lvl1 e a ->
        LogicalHasType sig (ETerm a : g) lvl2 b r ->
        FreshTy Zero r ->
        LetIndexOk mp b ->
        LogicalHasType sig g lvl2 (ELet mp a e b) (lowerTy r)
    LTyAbsurd ::
        CoHas sig g co t1 t2 ->
        Apart t1 t2 ->
        LogicalKind sig g lvl r KType ->
        LogicalHasType sig g lvl (EAbsurd r co) r
    {- | A recursor-shaped fixed point over Peano data (PLAN.md, Slice 15, D1, step 3). See
    Note [Recursor-shaped fixed points over Peano data] in "DHCore.Dep.Logical.FixNat".
    -}
    LTyFixNat ::
        Is d ->
        Is m ->
        Is a ->
        Is tm ->
        Is mp ->
        Is cbs ->
        Is rB ->
        Is q ->
        Is r ->
        Is z ->
        Is tm2 ->
        Is mp2 ->
        Is a2 ->
        Is s ->
        Is tmA ->
        Is mfA ->
        Is mpA ->
        Is h2A ->
        Lookup sig d (NatDecl m d) ->
        HasType sig g (natFixN d a tm mp (telLift (Succ Zero) cbs) q r z tm2 mp2 a2 s) (TArr tmA mfA mpA (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) h2A (TCon d) (arrsTy cbs rB)) ->
        LogicalKind sig g L0 (TArr tmA mfA mpA (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) h2A (TCon d) (arrsTy cbs rB)) KType ->
        LogicalHasType sig (telCtx (telLift (Succ Zero) cbs) (ETerm (TCon d) : g)) L0 z (shiftTyN (Succ (lamsLen Zero cbs)) rB) ->
        LogicalHasType
            sig
            (ETerm (shiftTyN (Succ (Succ (lamsLen Zero cbs))) (arrsTy cbs rB)) : ETerm (TCon d) : telCtx (telLift (Succ Zero) cbs) (ETerm (TCon d) : g))
            L0
            s
            (shiftTyN (Succ (Succ (Succ (lamsLen Zero cbs)))) rB) ->
        LogicalHasType sig g L0 (natFixN d a tm mp (telLift (Succ Zero) cbs) q r z tm2 mp2 a2 s) (TArr tmA mfA mpA (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) h2A (TCon d) (arrsTy cbs rB))
    -- | Peano recursion on a retained argument with a nominal equation in each branch.
    LTyFixNatR ::
        Is d ->
        Is m ->
        Is a ->
        Is tm ->
        Is vis ->
        Is mp ->
        Is cbs ->
        Is rB ->
        Is q ->
        Is i ->
        Is co ->
        Is r ->
        Is z ->
        Is tm2 ->
        Is vis2 ->
        Is mp2 ->
        Is a2 ->
        Is s ->
        Is tmA ->
        Is visA ->
        Is mpA ->
        Lookup sig d (NatDecl m d) ->
        HasType sig g (natFixR d a tm vis mp (telLift Zero cbs) q i co r z tm2 vis2 mp2 a2 s) (TPi tmA visA mpA (TCon d) (arrsTy cbs rB)) ->
        LogicalKind sig g L0 (TPi tmA visA mpA (TCon d) (arrsTy cbs rB)) KType ->
        LogicalHasType sig (RetZeroCtx d cbs i g) L0 z (shiftTyN (Succ (lamsLen Zero cbs)) rB) ->
        LogicalHasType sig (RetSuccCtx d cbs i rB g) L0 s (shiftTyN (Succ (Succ (Succ (lamsLen Zero cbs)))) rB) ->
        LogicalHasType sig g L0 (natFixR d a tm vis mp (telLift Zero cbs) q i co r z tm2 vis2 mp2 a2 s) (TPi tmA visA mpA (TCon d) (arrsTy cbs rB))
    -- | Ordinary recursion on direct fields of a declared datatype.
    LTyFixData ::
        Is d ->
        Is ks ->
        Is ts ->
        Is cbs ->
        Is b ->
        Is a ->
        Is dom ->
        Is tm ->
        Is mp ->
        Is q ->
        Is r ->
        Is alts ->
        Is tmA ->
        Is mfA ->
        Is mpA ->
        Is h2A ->
        Lookup sig d (MkDecl ks cs) ->
        HasType sig g (dataFix a dom tm mp (telLift (Succ Zero) cbs) q r alts) (TArr tmA mfA mpA (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) h2A (tConApp d ts) (arrsTy cbs b)) ->
        LogicalKind sig g L0 (TArr tmA mfA mpA (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) h2A (tConApp d ts) (arrsTy cbs b)) KType ->
        LogicalKArgs sig g ts ks [] ->
        FixAltsShape d (tConApp d ts) (lamsLen Zero cbs) cs alts ->
        DataPremises (FieldKinds sig) (LogicalBranch sig) (lamsLen (Succ Zero) cbs) (arrsTy cbs b) b (telCtx (telLift (Succ Zero) cbs) (ETerm (tConApp d ts) : g)) alts ->
        LogicalHasType sig g L0 (dataFix a dom tm mp (telLift (Succ Zero) cbs) q r alts) (TArr tmA mfA mpA (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) h2A (tConApp d ts) (arrsTy cbs b))
    LTy0To1 ::
        LogicalHasType sig g L0 e a ->
        LogicalHasType sig g L1 e a

-- | Embed logical literal case branches into kernel 'LitBranches'.
logicalToLitBranches ::
    foreach (sig :: Sig) ->
    LogicalLitBranches sig g lvl ks es t ->
    LitBranches sig g ks es t
logicalToLitBranches _ LLBNil = LBNil
logicalToLitBranches sig (LLBCons d rest) =
    LBCons (logicalToHasType sig d) (logicalToLitBranches sig rest)

-- | Embed logical constructor arguments into kernel 'SlotsOk'.
logicalToSlotsOk ::
    foreach (sig :: Sig) ->
    LogicalSlotsOk sig g slots xs kos es env ->
    SlotsOk sig g slots xs kos es env
logicalToSlotsOk _ LSlotsNil = SlotsNil
logicalToSlotsOk sig (LSlotsExIdx kx rest) = SlotsEx kx (logicalToSlotsOk sig rest)
logicalToSlotsOk sig (LSlotsEq kco rest) = SlotsEq kco (logicalToSlotsOk sig rest)
logicalToSlotsOk sig (LSlotsEqR kco rest) = SlotsEqR kco (logicalToSlotsOk sig rest)
logicalToSlotsOk sig (LSlotsPrim de rest) = SlotsPrim (logicalToHasType sig de) (logicalToSlotsOk sig rest)
logicalToSlotsOk sig (LSlotsField kf de rest) = SlotsField kf (logicalToHasType sig de) (logicalToSlotsOk sig rest)

-- | Embed ordinary logical case alternatives into kernel 'AltsOk'.
logicalToAltsOk ::
    foreach (sig :: Sig) ->
    LogicalAltsOk sig g q alts cs ts hr r ->
    AltsOk sig g q alts cs ts hr r
logicalToAltsOk _ LAltsNil = AltsNil
logicalToAltsOk sig (LAltsCons sm d rest) = AltsCons sm (logicalToHasType sig d) (logicalToAltsOk sig rest)

-- | Embed retained logical case alternatives into kernel 'AltsROk'.
logicalToAltsROk ::
    foreach (sig :: Sig) ->
    LogicalAltsROk sig g q alts cs ts i d j r ->
    AltsROk sig g q alts cs ts i d j r
logicalToAltsROk _ LAltsRNil = AltsRNil
logicalToAltsROk sig (LAltsRCons fo fm d rest) =
    AltsRCons fo fm (logicalToHasType sig d) (logicalToAltsROk sig rest)

{- | Every term typed by the standalone logical sub-judgment is a valid
Dependent Core term under 'HasType'.
-}
logicalToHasType ::
    foreach (sig :: Sig) ->
    LogicalHasType sig g lvl e a ->
    HasType sig g e a
logicalToHasType _ (LTyVar l _) = TyVar l
logicalToHasType _ (LTyVarR l _) = TyVarR l
logicalToHasType _ (LTyVarTR l _) = TyVarTR l
logicalToHasType _ LTyMatch = TyMatch
logicalToHasType _ LTyMultOne = TyMultOne
logicalToHasType _ LTyMultMany = TyMultMany
logicalToHasType sig (LTyMultMul dp dq) = TyMultMul (logicalToHasType sig dp) (logicalToHasType sig dq)
logicalToHasType _ LTyLit = TyLit
logicalToHasType sig (LTyLam kmp ka de fr rb) = TyLam kmp (ICRBoxed ICLev) (logicalToHasKind sig ka) (logicalToHasType sig de) fr (logicalToRuntimeTypeH sig rb)
logicalToHasType sig (LTyLamR kmp ka kb de) = TyLamR kmp (logicalToHasKind sig ka) (logicalToHasKind sig kb) (logicalToHasType sig de)
logicalToHasType sig (LTyApp df de) = TyApp (logicalToHasType sig df) (logicalToHasType sig de)
logicalToHasType sig (LTyAppR df de) = TyAppR (logicalToHasType sig df) (logicalToHasType sig de)
logicalToHasType sig (LTyTLamIdx wk kb de) =
    TyTLam (logicalIdxToWfKind sig wk) (logicalToHasKind sig kb) (logicalToHasType sig de)
logicalToHasType sig (LTyTAppIdx de kt) = TyTApp (logicalToHasType sig de) kt
logicalToHasType sig (LTyTLamType kb de) = TyTLam (WfKTypeHead (KRepBoxed KLevVal)) (logicalToHasKind sig kb) (logicalToHasType sig de)
logicalToHasType sig (LTyTAppType de kt) = TyTApp (logicalToHasType sig de) (logicalToHasKind sig kt)
logicalToHasType sig (LTyCoLam wrk1 wrk2 k1 k2 kb de) = TyCoLam wrk1 wrk2 k1 k2 (logicalToHasKind sig kb) (logicalToHasType sig de)
logicalToHasType sig (LTyCoLamR k1 k2 kb de) = TyCoLamR k1 k2 (logicalToHasKind sig kb) (logicalToHasType sig de)
logicalToHasType sig (LTyCoApp df dco) = TyCoApp (logicalToHasType sig df) dco
logicalToHasType sig (LTyCoAppR df drco) = TyCoAppR (logicalToHasType sig df) drco
logicalToHasType sig (LTyCastPrim de dco (Is p)) = TyCast (logicalToHasType sig de) dco (primitiveResult p)
logicalToHasType sig (LTyCast de dco kt) = TyCast (logicalToHasType sig de) dco (liftedResult (logicalToHasKind sig kt))
logicalToHasType sig (LTyCastRPrim de drco (Is p)) = TyCastR (logicalToHasType sig de) drco (primitiveResult p)
logicalToHasType sig (LTyCastR de drco kt) = TyCastR (logicalToHasType sig de) drco (liftedResult (logicalToHasKind sig kt))
logicalToHasType sig (LTyCon ld lc lka lsok) =
    TyCon (lookupAlgInd ld) lc (logicalKArgsToKArgs sig lka) (logicalToSlotsOk sig lsok)
logicalToHasType sig (LTyCaseMatch de lr dm du) = case logicalToRuntimeType sig lr of
    SomeRuntimeType rt -> TyCaseMatch (logicalToHasType sig de) rt (logicalToHasType sig dm) (logicalToHasType sig du)
logicalToHasType sig (LTyCaseLit de lr vk lbs def) = case logicalToRuntimeType sig lr of
    SomeRuntimeType rt -> TyCaseLit (logicalToHasType sig de) rt vk (logicalToLitBranches sig lbs) (logicalToHasType sig def)
logicalToHasType sig (LTyCase kq de ld lka lr lalts) =
    TyCase kq (logicalToHasType sig de) (lookupAlgInd ld) (logicalKArgsToKArgs sig lka) (logicalToRuntimeTypeH sig lr) (logicalToAltsOk sig lalts)
logicalToHasType sig (LTyCaseR kq de ki dco ld lka kr lalts) =
    TyCaseR kq (logicalToHasType sig de) ki dco (lookupAlgInd ld) (logicalKArgsToKArgs sig lka) (logicalToHasKind sig kr) (logicalToAltsROk sig lalts)
logicalToHasType sig (LTyLet kmp ka de db fr li) =
    TyLet kmp (logicalToHasKind sig ka) (logicalToHasType sig de) (logicalToHasType sig db) fr li
logicalToHasType sig (LTyAbsurd dco ap kr) = TyAbsurd dco ap (liftedResult (logicalToHasKind sig kr))
logicalToHasType _ (LTyFixNat _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dF _ _ _) = dF
logicalToHasType _ (LTyFixNatR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dF _ _ _) = dF
logicalToHasType _ (LTyFixData _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dF _ _ _ _) = dF
logicalToHasType sig (LTy0To1 d) = logicalToHasType sig d

-- | Embed a well-formed logical context into kernel 'WfCtx'.
logicalWfCtxToWfCtx ::
    foreach (sig :: Sig) ->
    LogicalWfCtx sig g ->
    WfCtx sig g
logicalWfCtxToWfCtx _ LWCNil = EmptyCtx
logicalWfCtxToWfCtx sig (LWCType w) = ExtendCtx (TypeEntry (WfKTypeHead (KRepBoxed KLevVal))) (logicalWfCtxToWfCtx sig w)
logicalWfCtxToWfCtx sig (LWCTypeIdx wk w) = ExtendCtx (TypeEntry (logicalIdxToWfKind sig wk)) (logicalWfCtxToWfCtx sig w)
logicalWfCtxToWfCtx sig (LWCTerm ka w) = ExtendCtx (TermEntry (SomeRuntimeType (liftedResult (logicalToHasKind sig ka)))) (logicalWfCtxToWfCtx sig w)
logicalWfCtxToWfCtx sig (LWCTermPrim (Is p) w) = ExtendCtx (TermEntry (SomeRuntimeType (primitiveResult p))) (logicalWfCtxToWfCtx sig w)
logicalWfCtxToWfCtx sig (LWCRet ka w) = ExtendCtx (RetEntry (SomeRuntimeType (liftedResult (logicalToHasKind sig ka)))) (logicalWfCtxToWfCtx sig w)
logicalWfCtxToWfCtx sig (LWCTypeR ka w) = ExtendCtx (RelevantEntry (SomeRuntimeType (liftedResult (logicalToHasKind sig ka)))) (logicalWfCtxToWfCtx sig w)
logicalWfCtxToWfCtx sig (LWCCoer k1 k2 w) = ExtendCtx (NomEntry k1 k2) (logicalWfCtxToWfCtx sig w)
logicalWfCtxToWfCtx sig (LWCCoerR k1 k2 w) = ExtendCtx (RepEntry (liftedResult k1) (liftedResult k2)) (logicalWfCtxToWfCtx sig w)

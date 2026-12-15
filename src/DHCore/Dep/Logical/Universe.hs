{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Wall -Werror -Werror=incomplete-patterns #-}

{- | Single source of truth for predicative universe stratification ('Level',
'LogicalKind', 'LogicalKArgs', 'LogicalWfIdxKind', 'LogicalRuntimeType'),
logical signature validation ('LogicalWfSig'), and single-pass universe
checkers ('checkLogicalKind', 'checkLogicalKArgs', 'checkLogicalWfIdxKind',
'checkLogicalRuntimeType') over Dependent Core kinding.

See Note [Universe stratification and Godel's incompleteness boundary].
-}
module DHCore.Dep.Logical.Universe (
    -- * Predicative universe levels
    Level (..),

    -- * Well-formed logical signatures
    LogicalWfSig (..),
    mkLogicalWfSig (..),
    logicalToWfSig (..),
    logicalToLogicalSig (..),
    logicalDecl (..),
    logicalDeclRigid (..),

    -- * Stratified logical kinding
    LogicalWfIdxKind (..),
    LogicalKind (..),
    LogicalKArgs (..),
    LogicalRuntimeType (..),

    -- * Embedding theorems into the Dependent Core kernel
    logicalIdxToWfKind (..),
    logicalKArgsToKArgs (..),
    logicalToHasKind (..),
    logicalToRuntimeType (..),

    -- * Automated single-pass universe checkers over Core kinding
    tySize (..),
    tysSize (..),
    checkLogicalWfIdxKind,
    checkLogicalKArgs,
    checkLogicalKind0,
    checkLogicalKind1,
    checkLogicalKind,
    checkLogicalRuntimeType,
) where

import DHCore.Dep.Context (Is (..), kindOfD, tConSpineSound)
import DHCore.Dep.Eq (eqKind)
import DHCore.Dep.Logical.Positivity (LogicalSig)
import DHCore.Dep.Meta (kArgsToKind, kindToKArgs)
import DHCore.Dep.Prim (primRep (..))
import DHCore.Dep.Retained (mkRetFun (..))
import DHCore.Dep.Roles (HasLeastRoles (..), LeastRoles, inferLeastRoles)
import DHCore.Dep.Sig (
    Decl (..),
    Found (..),
    Lookup (..),
    RoleTable,
    Sig,
    declParams (..),
    lookupAt,
    lookupVal (..),
    rigidDecl (..),
 )
import DHCore.Dep.Syntax (
    ConSpine (..),
    Kind (..),
    Ty (..),
    substParamsKind (..),
    tConApp (..),
    tConSpine (..),
 )
import DHCore.Dep.Typing (
    Entry (..),
    HasKind (..),
    KArgs (..),
    LookupEntry,
    RuntimeType (..),
    WfKind (..),
    WfSig,
 )
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Type.Equality.Dependent (Inspect (..))
import GHC.List (List)

{- Note [Universe stratification and Godel's incompleteness boundary]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
An impredicative @Type :: Type@ universe is logically inconsistent even
without 'EFix' or negative datatypes, by Hurkens' simplification of Girard's
paradox (Hurkens, TLCA 1995). Even while 'DHCore.Dep.Syntax' keeps 'KType'
as a kind rather than a type, impredicative quantification at 'TAll _ KType'
still requires a metatheory strictly stronger than the object language. By
Godel's second incompleteness theorem, a total, strictly positive metatheory
proves normalization and consistency for predicative universe levels strictly
below its own strength without relying on Haskell's @Type :: Type@ loophole.

This module is the single source of truth for predicative universe
stratification and logical signature validation across both the active adjoint
mode and NbE pipeline ("DHCore.Dep.Logical.Skeleton", "DHCore.Dep.Logical.NbE",
"DHCore.Dep.Logical.ModeCheck", "DHCore.Dep.Logical.ModeFundamental",
"DHCore.Dep.Logical.Consistency", "DHCore.Dep.Adjoint.Check") and the
standalone reference presentation ("DHCore.Dep.Logical.Typing"). When
@Type :: Type@ enters Dependent Core, excluding @Type :: Type@ inside the
logical fragment lives in this one module.

Logical types are stratified into two predicative levels ('Level'):

  * 'L0' (small types): 'TMatchability', 'TMultiplicity', 'TPrim', 'TArr',
    'TPi', index quantification @TAll tm mf (KTy a)@, coercion arrows
    'TCoArr'/'TCoArrR', strictly positive algebraic datatypes and GADTs
    ('MkDecl'), and strictly acyclic newtypes ('MkNewDecl').
  * 'L1' (predicative Rank-1 polymorphism): 'L0' types plus @TAll tm mf KType b@
    quantifying over 'L0' types, with arbitrary right-nesting of 'TAll KType',
    'TAll (KTy _)', 'TArr', 'TPi', 'TCoArr', and 'TCoArrR' over 'L0' domains.

Primary references:
  * Richard A. Eisenberg, Dependent Types in Haskell: Theory and Practice,
    PhD thesis, University of Pennsylvania, 2016 (Pico).
  * Stephanie Weirich, Pritam Choudhury, Antoine Voizard, and Richard A.
    Eisenberg, "A Role for Dependent Types in Haskell", ICFP 2019 (System DR).
  * Andreas Abel, Andrea Vezzosi, and Théo Winterhalter, "Normalization by
    Evaluation for Sized Dependent Types", ICFP 2017 (AVW17).
  * Yiyun Liu and Stephanie Weirich, "Dependently-Typed Programming with
    Logical Equality Reflection", ICFP 2023 (System DE).
  * Antonius J. C. Hurkens, "A Simplification of Girard's Paradox",
    TLCA 1995 (Hurkens' paradox).
-}

-- | Predicative universe level of the logical fragment.
data Level
    = -- | Small types: monomorphic, dependent, index-polymorphic, GADTs, acyclic newtypes.
      L0
    | -- | Predicative Rank-1 polymorphism quantifying over 'L0' types.
      L1
    deriving (Eq, Show)

{- | A signature that is well formed for the kernel ('WfSig'), strictly
positive and acyclic-newtype guarded ('LogicalSig'), and paired with its
inferred least sound role table ('LeastRoles').
-}
type LogicalWfSig :: Sig -> Type
data LogicalWfSig sig where
    MkLogicalWfSig ::
        foreach (rt :: RoleTable) ->
        WfSig sig ->
        LogicalSig sig ->
        LeastRoles sig rt ->
        LogicalWfSig sig

-- | Construct a 'LogicalWfSig' by inferring the least sound role table.
mkLogicalWfSig ::
    foreach (sig :: Sig) ->
    WfSig sig ->
    LogicalSig sig ->
    LogicalWfSig sig
mkLogicalWfSig sig ws ls = case inferLeastRoles sig ws of
    HasLeastRoles rt lr -> MkLogicalWfSig rt ws ls lr

-- | Forget strict positivity to recover the kernel 'WfSig'.
logicalToWfSig :: LogicalWfSig sig -> WfSig sig
logicalToWfSig (MkLogicalWfSig _ ws _ _) = ws

-- | Extract the 'LogicalSig' strict positivity witness.
logicalToLogicalSig :: LogicalWfSig sig -> LogicalSig sig
logicalToLogicalSig (MkLogicalWfSig _ _ ls _) = ls

-- | True for inductive datatypes and newtypes allowed in the logical fragment.
logicalDecl :: Decl -> Bool
logicalDecl (MkDecl _ _) = True
logicalDecl (MkNewDecl _ _) = True
logicalDecl (MkCoDecl _ _) = False
logicalDecl (MkFamilyDecl _ _ _) = False
logicalDecl (MkIdxFamilyDecl _ _ _ _) = False

-- | Every 'logicalDecl' declaration is rigid.
logicalDeclRigid :: foreach (decl :: Decl) -> logicalDecl decl :~: True -> rigidDecl decl :~: True
logicalDeclRigid (MkDecl _ _) Refl = Refl
logicalDeclRigid (MkNewDecl _ _) Refl = Refl
logicalDeclRigid (MkCoDecl _ _) eq = case eq of {}
logicalDeclRigid (MkFamilyDecl _ _ _) eq = case eq of {}
logicalDeclRigid (MkIdxFamilyDecl _ _ _ _) eq = case eq of {}

-- | Well-formedness of an index kind @KTy a@ in the logical fragment.
type LogicalWfIdxKind :: Sig -> List Entry -> Kind -> Type
data LogicalWfIdxKind sig g k where
    LWIKPrim :: LogicalWfIdxKind sig g (KTy (TPrim p))
    LWIKTy :: LogicalKind sig g L0 a KType -> LogicalWfIdxKind sig g (KTy a)

-- | Stratified logical kinding judgment. See Note [Universe stratification and Godel's incompleteness boundary].
type LogicalKind :: Sig -> List Entry -> Level -> Ty -> Kind -> Type
data LogicalKind sig g lvl t k where
    LKVarT :: LookupEntry g x (EType KType) -> LogicalKind sig g L0 (TVar x) KType
    LKMatchability :: LogicalKind sig g L0 TMatchability KType
    LKMultiplicity :: LogicalKind sig g L0 TMultiplicity KType
    LKPrim :: LogicalKind sig g L0 (TPrim p) (KUnboxed (primRep p))
    LKArrPrim ::
        HasKind sig g mf (KTy TMatchability) ->
        HasKind sig g mp (KTy TMultiplicity) ->
        LogicalKind sig g L0 a KType ->
        LogicalKind sig g L0 (TArr tm mf mp a (TPrim p)) KType
    LKArr ::
        HasKind sig g mf (KTy TMatchability) ->
        HasKind sig g mp (KTy TMultiplicity) ->
        LogicalKind sig g L0 a KType ->
        LogicalKind sig g lvl b KType ->
        LogicalKind sig g lvl (TArr tm mf mp a b) KType
    LKPi ::
        mkRetFun tm vis mp a b :~: TPi tm vis mp a b ->
        HasKind sig g mp (KTy TMultiplicity) ->
        LogicalKind sig g L0 a KType ->
        LogicalKind sig (ERet a : g) lvl b KType ->
        LogicalKind sig g lvl (TPi tm vis mp a b) KType
    LKAllIdx ::
        HasKind sig g mf (KTy TMatchability) ->
        LogicalWfIdxKind sig g k ->
        LogicalKind sig (EType k : g) lvl b KType ->
        LogicalKind sig g lvl (TAll tm mf k b) KType
    LKAllType ::
        HasKind sig g mf (KTy TMatchability) ->
        LogicalKind sig (EType KType : g) L1 b KType ->
        LogicalKind sig g L1 (TAll tm mf KType b) KType
    LKCoArr ::
        HasKind sig g t1 k ->
        HasKind sig g t2 k ->
        LogicalKind sig (ECoer t1 t2 : g) lvl b KType ->
        LogicalKind sig g lvl (TCoArr t1 t2 b) KType
    LKCoArrR ::
        HasKind sig g t1 KType ->
        HasKind sig g t2 KType ->
        LogicalKind sig (ECoerR t1 t2 : g) lvl b KType ->
        LogicalKind sig g lvl (TCoArrR t1 t2 b) KType
    LKConApp ::
        (logicalDecl decl ~ True) =>
        Is d ->
        Is ts ->
        Lookup sig d decl ->
        LogicalKArgs sig g ts (declParams decl) [] ->
        LogicalKind sig g L0 (tConApp d ts) KType
    LK0To1 ::
        LogicalKind sig g L0 t KType ->
        LogicalKind sig g L1 t KType

{- | Arguments of a logical datatype or newtype against its parameter telescope.
Each 'KType' argument must be a small ('L0') type; each @KTy a@ argument uses
the kernel index kinding judgment 'HasKind'.
-}
type LogicalKArgs :: Sig -> List Entry -> List Ty -> List Kind -> List Ty -> Type
data LogicalKArgs sig g ts ks env where
    LKArgsNil :: LogicalKArgs sig g [] [] env
    LKArgsType ::
        LogicalKind sig g L0 t KType ->
        LogicalKArgs sig g ts ks (t : env) ->
        LogicalKArgs sig g (t : ts) (KType : ks) env
    LKArgsIdx ::
        HasKind sig g t (substParamsKind env (KTy a)) ->
        LogicalKArgs sig g ts ks (t : env) ->
        LogicalKArgs sig g (t : ts) (KTy a : ks) env

-- | Runtime result types admitted by strict logical cases.
type LogicalRuntimeType :: Sig -> List Entry -> Level -> Ty -> Type
data LogicalRuntimeType sig g lvl t where
    LLiftedResult :: LogicalKind sig g lvl t KType -> LogicalRuntimeType sig g lvl t
    LPrimitiveResult :: LogicalRuntimeType sig g L0 (TPrim p)

-- | Embed a logical index kind witness into kernel 'WfKind'.
logicalIdxToWfKind ::
    foreach (sig :: Sig) ->
    LogicalWfIdxKind sig g k ->
    WfKind sig g k
logicalIdxToWfKind _ LWIKPrim = WfKPrimIndex
logicalIdxToWfKind sig (LWIKTy ka) = WfKTy (logicalToHasKind sig ka)

-- | Embed logical datatype arguments into kernel 'KArgs'.
logicalKArgsToKArgs ::
    foreach (sig :: Sig) ->
    LogicalKArgs sig g ts ks env ->
    KArgs sig g ts ks env
logicalKArgsToKArgs _ LKArgsNil = KArgsNil
logicalKArgsToKArgs sig (LKArgsType kt rest) =
    KArgsCons (logicalToHasKind sig kt) (logicalKArgsToKArgs sig rest)
logicalKArgsToKArgs sig (LKArgsIdx ki rest) =
    KArgsCons ki (logicalKArgsToKArgs sig rest)

-- | Embed stratified logical kinding into kernel 'HasKind'.
logicalToHasKind ::
    foreach (sig :: Sig) ->
    LogicalKind sig g lvl t k ->
    HasKind sig g t k
logicalToHasKind _ (LKVarT l) = KVarT l
logicalToHasKind _ LKMatchability = KMatchability
logicalToHasKind _ LKMultiplicity = KMultiplicity
logicalToHasKind _ LKPrim = KPrim
logicalToHasKind sig (LKArrPrim km kmp ka) = KArrPrim km kmp (logicalToHasKind sig ka)
logicalToHasKind sig (LKArr km kmp ka kb) = KArr km kmp (logicalToHasKind sig ka) (logicalToHasKind sig kb)
logicalToHasKind sig (LKPi eq kmp ka kb) = KPi eq kmp (logicalToHasKind sig ka) (logicalToHasKind sig kb)
logicalToHasKind sig (LKAllIdx km wk kb) = KAll km (logicalIdxToWfKind sig wk) (logicalToHasKind sig kb)
logicalToHasKind sig (LKAllType km kb) = KAll km WfKType (logicalToHasKind sig kb)
logicalToHasKind sig (LKCoArr k1 k2 kb) = KCoArr k1 k2 (logicalToHasKind sig kb)
logicalToHasKind sig (LKCoArrR k1 k2 kb) = KCoArrR k1 k2 (logicalToHasKind sig kb)
logicalToHasKind sig (LKConApp (Is d) (Is ts) ld lka) = case lookupVal sig ld of
    Is decl -> case logicalDeclRigid decl Refl of
        Refl -> kArgsToKind d ts (declParams decl) Refl ld (logicalKArgsToKArgs sig lka)
logicalToHasKind sig (LK0To1 k) = logicalToHasKind sig k

-- | Embed a logical runtime result witness into kernel 'RuntimeType'.
logicalToRuntimeType ::
    foreach (sig :: Sig) ->
    LogicalRuntimeType sig g lvl t ->
    RuntimeType sig g t
logicalToRuntimeType sig (LLiftedResult kt) = LiftedResult (logicalToHasKind sig kt)
logicalToRuntimeType _ LPrimitiveResult = PrimitiveResult

-- ---------------------------------------------------------------------------
-- Automated single-pass universe checkers over Core kinding
-- ---------------------------------------------------------------------------

-- | Structural recursion budget for 'checkLogicalKind'.
tySize :: Ty -> Nat
tySize (TApp f a) = Succ (plus (tySize f) (tySize a))
tySize (TArr _ _ _ a b) = Succ (plus (tySize a) (tySize b))
tySize (TPi _ _ _ a b) = Succ (plus (tySize a) (tySize b))
tySize (TAll _ _ (KTy a) b) = Succ (plus (tySize a) (tySize b))
tySize (TAll _ _ _ b) = Succ (tySize b)
tySize (TCoArr _ _ b) = Succ (tySize b)
tySize (TCoArrR _ _ b) = Succ (tySize b)
tySize _ = Succ Zero

-- | Sum of 'tySize' over a list of types.
tysSize :: List Ty -> Nat
tysSize [] = Zero
tysSize (u : us) = plus (tySize u) (tysSize us)

-- | Inspect a retained value alongside a propositional equality witness.
reveal :: forall {a :: Type}. foreach (x :: a) -> Inspect x
reveal x = Reveal x Refl

-- | Structural-budget worker for 'checkLogicalKArgs'.
checkLogicalKArgsAt ::
    Nat ->
    foreach (sig :: Sig) (g :: List Entry) (ts :: List Ty) (ks :: List Kind) (env :: List Ty) ->
    KArgs sig g ts ks env ->
    Maybe (LogicalKArgs sig g ts ks env)
checkLogicalKArgsAt _ _ _ [] [] _ KArgsNil = Just LKArgsNil
checkLogicalKArgsAt fuel sig g (t : ts) (KType : ks) env (KArgsCons kt rest) =
    case checkLogicalKind0At fuel sig g t kt of
        Nothing -> Nothing
        Just lkt -> case checkLogicalKArgsAt fuel sig g ts ks (t : env) rest of
            Nothing -> Nothing
            Just lrest -> Just (LKArgsType lkt lrest)
checkLogicalKArgsAt fuel sig g (t : ts) (KTy _ : ks) env (KArgsCons ki rest) =
    case checkLogicalKArgsAt fuel sig g ts ks (t : env) rest of
        Nothing -> Nothing
        Just lrest -> Just (LKArgsIdx ki lrest)
checkLogicalKArgsAt _ _ _ _ (_ : _) _ _ = Nothing

-- | Structural-budget worker for 'checkLogicalWfIdxKind'.
checkLogicalWfIdxKindAt ::
    Nat ->
    foreach (sig :: Sig) (g :: List Entry) (k :: Kind) ->
    WfKind sig g k ->
    Maybe (LogicalWfIdxKind sig g k)
checkLogicalWfIdxKindAt _ _ _ (KTy (TPrim _)) WfKPrimIndex = Just LWIKPrim
checkLogicalWfIdxKindAt fuel sig g (KTy a) (WfKTy ka) = case checkLogicalKind0At fuel sig g a ka of
    Nothing -> Nothing
    Just lka -> Just (LWIKTy lka)
checkLogicalWfIdxKindAt _ _ _ _ _ = Nothing

-- | Structural-budget worker for 'checkLogicalKind0'.
checkLogicalKind0At ::
    Nat ->
    foreach (sig :: Sig) (g :: List Entry) (t :: Ty) ->
    HasKind sig g t KType ->
    Maybe (LogicalKind sig g L0 t KType)
checkLogicalKind0At Zero _ _ _ _ = Nothing
checkLogicalKind0At _ _ _ (TVar _) (KVarT l) = Just (LKVarT l)
checkLogicalKind0At _ _ _ TMatchability KMatchability = Just LKMatchability
checkLogicalKind0At _ _ _ TMultiplicity KMultiplicity = Just LKMultiplicity
checkLogicalKind0At (Succ fuel) sig g (TArr _ _ _ a (TPrim _)) (KArrPrim km kmp ka) =
    case checkLogicalKind0At fuel sig g a ka of
        Nothing -> Nothing
        Just lka -> Just (LKArrPrim km kmp lka)
checkLogicalKind0At (Succ fuel) sig g (TArr _ _ _ a b) (KArr km kmp ka kb) =
    case checkLogicalKind0At fuel sig g a ka of
        Nothing -> Nothing
        Just lka -> case checkLogicalKind0At fuel sig g b kb of
            Nothing -> Nothing
            Just lkb -> Just (LKArr km kmp lka lkb)
checkLogicalKind0At (Succ fuel) sig g (TPi _ _ _ a b) (KPi eq kmp ka kb) =
    case checkLogicalKind0At fuel sig g a ka of
        Nothing -> Nothing
        Just lka -> case checkLogicalKind0At fuel sig (ERet a : g) b kb of
            Nothing -> Nothing
            Just lkb -> Just (LKPi eq kmp lka lkb)
checkLogicalKind0At (Succ fuel) sig g (TAll _ _ k b) (KAll km wk kb) =
    case checkLogicalWfIdxKindAt fuel sig g k wk of
        Nothing -> Nothing
        Just lwk -> case checkLogicalKind0At fuel sig (EType k : g) b kb of
            Nothing -> Nothing
            Just lkb -> Just (LKAllIdx km lwk lkb)
checkLogicalKind0At (Succ fuel) sig g (TCoArr t1 t2 b) (KCoArr k1 k2 kb) =
    case kindOfD sig g t1 k1 of
        Is ki1 -> case kindOfD sig g t2 k2 of
            Is ki2 -> case eqKind ki1 ki2 of
                Nothing -> Nothing
                Just Refl -> case checkLogicalKind0At fuel sig (ECoer t1 t2 : g) b kb of
                    Nothing -> Nothing
                    Just lkb -> Just (LKCoArr k1 k2 lkb)
checkLogicalKind0At (Succ fuel) sig g (TCoArrR t1 t2 b) (KCoArrR k1 k2 kb) =
    case checkLogicalKind0At fuel sig (ECoerR t1 t2 : g) b kb of
        Nothing -> Nothing
        Just lkb -> Just (LKCoArrR k1 k2 lkb)
checkLogicalKind0At (Succ fuel) sig g t hk =
    case reveal (tConSpine t) of
        Reveal (IsConSpine d ts) eqSp ->
            case lookupAt sig d of
                Nothing -> Nothing
                Just (Found decl ld) ->
                    case decl of
                        MkDecl ks _ ->
                            case tConSpineSound t eqSp of
                                Refl ->
                                    let kar = kindToKArgs t Refl (Is ks) ld hk eqSp
                                     in case checkLogicalKArgsAt fuel sig g ts ks [] kar of
                                            Nothing -> Nothing
                                            Just lkar -> Just (LKConApp (Is d) (Is ts) ld lkar)
                        MkNewDecl ks _ ->
                            case tConSpineSound t eqSp of
                                Refl ->
                                    let kar = kindToKArgs t Refl (Is ks) ld hk eqSp
                                     in case checkLogicalKArgsAt fuel sig g ts ks [] kar of
                                            Nothing -> Nothing
                                            Just lkar -> Just (LKConApp (Is d) (Is ts) ld lkar)
                        MkCoDecl _ _ -> Nothing
                        MkFamilyDecl _ _ _ -> Nothing
                        MkIdxFamilyDecl _ _ _ _ -> Nothing
        Reveal IsCastSpine _ -> Nothing
        Reveal NoConSpine _ -> Nothing

-- | Structural-budget worker for 'checkLogicalKind1'.
checkLogicalKind1At ::
    Nat ->
    foreach (sig :: Sig) (g :: List Entry) (t :: Ty) ->
    HasKind sig g t KType ->
    Maybe (LogicalKind sig g L1 t KType)
checkLogicalKind1At Zero _ _ _ _ = Nothing
checkLogicalKind1At (Succ fuel) sig g (TAll _ _ KType b) (KAll km WfKType kb) =
    case checkLogicalKind1At fuel sig (EType KType : g) b kb of
        Nothing -> Nothing
        Just lkb -> Just (LKAllType km lkb)
checkLogicalKind1At (Succ fuel) sig g (TAll _ _ k b) (KAll km wk kb) =
    case checkLogicalWfIdxKindAt fuel sig g k wk of
        Nothing -> Nothing
        Just lwk -> case checkLogicalKind1At fuel sig (EType k : g) b kb of
            Nothing -> Nothing
            Just lkb -> Just (LKAllIdx km lwk lkb)
checkLogicalKind1At (Succ fuel) sig g (TArr _ _ _ a b) (KArr km kmp ka kb) =
    case checkLogicalKind0At fuel sig g a ka of
        Nothing -> Nothing
        Just lka -> case checkLogicalKind1At fuel sig g b kb of
            Nothing -> Nothing
            Just lkb -> Just (LKArr km kmp lka lkb)
checkLogicalKind1At (Succ fuel) sig g (TPi _ _ _ a b) (KPi eq kmp ka kb) =
    case checkLogicalKind0At fuel sig g a ka of
        Nothing -> Nothing
        Just lka -> case checkLogicalKind1At fuel sig (ERet a : g) b kb of
            Nothing -> Nothing
            Just lkb -> Just (LKPi eq kmp lka lkb)
checkLogicalKind1At (Succ fuel) sig g (TCoArr t1 t2 b) (KCoArr k1 k2 kb) =
    case kindOfD sig g t1 k1 of
        Is ki1 -> case kindOfD sig g t2 k2 of
            Is ki2 -> case eqKind ki1 ki2 of
                Nothing -> Nothing
                Just Refl -> case checkLogicalKind1At fuel sig (ECoer t1 t2 : g) b kb of
                    Nothing -> Nothing
                    Just lkb -> Just (LKCoArr k1 k2 lkb)
checkLogicalKind1At (Succ fuel) sig g (TCoArrR t1 t2 b) (KCoArrR k1 k2 kb) =
    case checkLogicalKind1At fuel sig (ECoerR t1 t2 : g) b kb of
        Nothing -> Nothing
        Just lkb -> Just (LKCoArrR k1 k2 lkb)
checkLogicalKind1At (Succ fuel) sig g t hk =
    case checkLogicalKind0At (Succ fuel) sig g t hk of
        Nothing -> Nothing
        Just lk0 -> Just (LK0To1 lk0)

-- | Check that a kernel 'WfKind' is a valid logical index kind @KTy a@.
checkLogicalWfIdxKind ::
    foreach (sig :: Sig) (g :: List Entry) (k :: Kind) ->
    WfKind sig g k ->
    Maybe (LogicalWfIdxKind sig g k)
checkLogicalWfIdxKind _ _ (KTy (TPrim _)) WfKPrimIndex = Just LWIKPrim
checkLogicalWfIdxKind sig g (KTy a) (WfKTy ka) = checkLogicalWfIdxKindAt (tySize a) sig g (KTy a) (WfKTy ka)
checkLogicalWfIdxKind _ _ _ _ = Nothing

-- | Check that kernel datatype arguments 'KArgs' satisfy 'LogicalKArgs' ('L0' type arguments).
checkLogicalKArgs ::
    foreach (sig :: Sig) (g :: List Entry) (ts :: List Ty) (ks :: List Kind) (env :: List Ty) ->
    KArgs sig g ts ks env ->
    Maybe (LogicalKArgs sig g ts ks env)
checkLogicalKArgs sig g ts ks env kar = checkLogicalKArgsAt (tysSize ts) sig g ts ks env kar

-- | Check that a kernel 'HasKind' derivation is a small ('L0') logical type.
checkLogicalKind0 ::
    foreach (sig :: Sig) (g :: List Entry) (t :: Ty) ->
    HasKind sig g t KType ->
    Maybe (LogicalKind sig g L0 t KType)
checkLogicalKind0 sig g t hk = checkLogicalKind0At (tySize t) sig g t hk

-- | Check that a kernel 'HasKind' derivation is a predicative Rank-1 ('L1') logical type.
checkLogicalKind1 ::
    foreach (sig :: Sig) (g :: List Entry) (t :: Ty) ->
    HasKind sig g t KType ->
    Maybe (LogicalKind sig g L1 t KType)
checkLogicalKind1 sig g t hk = checkLogicalKind1At (tySize t) sig g t hk

-- | Check that a kernel 'HasKind' derivation stays inside predicative universe level @lvl@.
checkLogicalKind ::
    foreach (sig :: Sig) (g :: List Entry) (lvl :: Level) (t :: Ty) ->
    HasKind sig g t KType ->
    Maybe (LogicalKind sig g lvl t KType)
checkLogicalKind sig g L0 t hk = checkLogicalKind0 sig g t hk
checkLogicalKind sig g L1 t hk = checkLogicalKind1 sig g t hk

-- | Check that a kernel 'RuntimeType' derivation stays inside predicative universe level @lvl@.
checkLogicalRuntimeType ::
    foreach (sig :: Sig) (g :: List Entry) (lvl :: Level) (t :: Ty) ->
    RuntimeType sig g t ->
    Maybe (LogicalRuntimeType sig g lvl t)
checkLogicalRuntimeType sig g L0 t (LiftedResult hk) = case checkLogicalKind0 sig g t hk of
    Nothing -> Nothing
    Just lk -> Just (LLiftedResult lk)
checkLogicalRuntimeType _ _ L0 (TPrim _) PrimitiveResult = Just LPrimitiveResult
checkLogicalRuntimeType _ _ L0 _ (SoloResult _) = Nothing
checkLogicalRuntimeType sig g L1 t (LiftedResult hk) = case checkLogicalKind1 sig g t hk of
    Nothing -> Nothing
    Just lk -> Just (LLiftedResult lk)
checkLogicalRuntimeType _ _ L1 _ PrimitiveResult = Nothing
checkLogicalRuntimeType _ _ L1 _ (SoloResult _) = Nothing

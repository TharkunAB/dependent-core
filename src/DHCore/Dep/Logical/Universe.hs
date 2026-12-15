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
    SmallExistsKind (..),
    noSmallExistsKType,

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
    LogicalRuntimeTypeH (..),
    SomeLogicalRuntimeTypeH (..),
    forgetRuntimeH (..),
    toRuntimeTypeH (..),
    LogicalExistsKind (..),

    -- * Embedding theorems into the Dependent Core kernel
    logicalIdxToWfKind (..),
    logicalKArgsToKArgs (..),
    logicalToHasKind (..),
    logicalToRuntimeType (..),
    logicalToRuntimeTypeH (..),
    logicalExistsToHasKind (..),

    -- * Automated single-pass universe checkers over Core kinding
    tySize (..),
    tysSize (..),
    checkLogicalWfIdxKind,
    checkLogicalKArgs,
    checkLogicalKind0,
    checkLogicalKind1,
    checkLogicalKind,
    checkLogicalRuntimeType,
    checkLogicalRuntimeTypeH,
    checkLogicalExistsKind0,
    checkLogicalExistsKind1,
    checkLogicalExistsKind,

    -- * Constructive Hook-Howe existential soundness guards
    noExistsInLogicalKind0,
    noExistsTypeAtL0,
) where

import DHCore.Dep.Context (Is (..), kindOfD, tConSpineConApp, tConSpineSound)
import DHCore.Dep.Eq (eqTy)
import DHCore.Dep.Logical.Positivity (LogicalSig)
import DHCore.Dep.Meta (kArgsToKind, kindToKArgs)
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
    KTyClass (..),
    KType,
    KVal,
    Kind (..),
    LevityVal (..),
    SortTyCon (..),
    Ty (..),
    primRepTy (..),
    substParamsKind (..),
    tConApp (..),
    tConSpine (..),
    typeHeadLifted,
 )
import DHCore.Dep.Typing (
    Entry (..),
    HasKind (..),
    KArgs (..),
    LookupEntry,
    RuntimeType (..),
    SomeRuntimeType (..),
    WfKind (..),
    WfKindValHead (..),
    WfResultKind (..),
    WfSig,
    liftedResult,
    primRepTyKind,
    primitiveResult,
 )
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Type.Equality.Dependent (Inspect (..))
import Data.Void (Void)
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
  * Aram Hăvărneanu, "Adjoint Logic" (manuscript, December 2026),
    Proposition 9.26: universe levels that interact in both directions cannot
    be strict order gaps in a dual mode theory, so stratification into 'L0'
    and 'L1' is enforced grammatically in this module.
-}

{- Note [Predicative strong existentials and the Hook-Howe boundary]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Impredicative strong existential (Sigma) types over 'KType' inside a small
universe collapse the universe hierarchy into @Type :: Type@ and derive
Girard's paradox (Hook and Howe 1986, "Impredicative Strong Existential
Equivalent to Type:Type"; Coquand 1986; Luo 1990, Extended Calculus of
Constructions).

Dependent Core provides strong existential projections ('EPrivateField' via
'THidden' and 'EObservedField') alongside packing and unpacking ('EPack',
'EUnpack'). To preserve predicative soundness:

  * 'SmallExistsKind' admits only index kinds @KTy a@ at 'L0'. Strong
    existentials over 'KType' are rejected by 'noSmallExistsKType', by
    'noExistsInLogicalKind0', and in 'ModeL' packing/unpacking by
    "DHCore.Dep.Logical.ModeCheck".
  * 'LogicalExistsKind' restricts @TExists flag KType b@ strictly to 'L1'
    ('LExistsType'), while permitting small index existentials
    @TExists flag (KTy a) b@ at 'L0' ('LExistsIdx').
-}

-- | Predicative universe level of the logical fragment.
data Level
    = -- | Small types: monomorphic, dependent, index-polymorphic, GADTs, acyclic newtypes.
      L0
    | -- | Predicative Rank-1 polymorphism quantifying over 'L0' types.
      L1
    deriving (Eq, Show)

{- | Witness that an existential binder kind @k@ remains in the small universe
'L0' (an index kind @KTy a@), excluding strong existentials over 'KType' or
higher kinds. See Note [Predicative strong existentials and the Hook-Howe boundary].
-}
type SmallExistsKind :: Kind -> Type
data SmallExistsKind k where
    SmallExistsIdx :: SmallExistsKind (KTy (KClassVal h) a)

-- | Strong existential quantification over 'KType' is forbidden at 'L0'.
noSmallExistsKType :: SmallExistsKind KType -> Void
noSmallExistsKType s = case s of {}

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

-- | Well-formedness of an index kind @KTy (KClassVal h) a@ in the logical fragment.
type LogicalWfIdxKind :: Sig -> List Entry -> Kind -> Type
data LogicalWfIdxKind sig g k where
    LWIKPrim :: Is p -> LogicalWfIdxKind sig g (KTy (KClassVal (TTypeHead SortType (primRepTy p))) (TPrim p))
    LWIKTy :: LogicalKind sig g L0 a KType -> LogicalWfIdxKind sig g (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) a)

-- | Stratified logical kinding judgment. See Note [Universe stratification and Godel's incompleteness boundary].
type LogicalKind :: Sig -> List Entry -> Level -> Ty -> Kind -> Type
data LogicalKind sig g lvl t k where
    LKVarT :: LookupEntry g x (EType KType) -> LogicalKind sig g L0 (TVar x) KType
    LKMatchability :: LogicalKind sig g L0 TMatchability KType
    LKMultiplicity :: LogicalKind sig g L0 TMultiplicity KType
    LKPrim :: LogicalKind sig g L0 (TPrim p) (KTy KClassSort (TTypeHead SortType (primRepTy p)))
    LKArrPrim ::
        HasKind sig g mf (KVal TMatchability) ->
        HasKind sig g mp (KVal TMultiplicity) ->
        LogicalKind sig g L0 a KType ->
        Is p ->
        LogicalKind sig g L0 (TArr tm mf mp (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (primRepTy p)) a (TPrim p)) KType
    LKArr ::
        HasKind sig g mf (KVal TMatchability) ->
        HasKind sig g mp (KVal TMultiplicity) ->
        LogicalKind sig g L0 a KType ->
        LogicalKind sig g lvl b KType ->
        LogicalKind sig g lvl (TArr tm mf mp (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) a b) KType
    LKPi ::
        mkRetFun tm vis mp a b :~: TPi tm vis mp a b ->
        HasKind sig g mp (KVal TMultiplicity) ->
        LogicalKind sig g L0 a KType ->
        LogicalKind sig (ERet a : g) lvl b KType ->
        LogicalKind sig g lvl (TPi tm vis mp a b) KType
    LKAllIdx ::
        HasKind sig g mf (KVal TMatchability) ->
        LogicalWfIdxKind sig g k ->
        LogicalKind sig (EType k : g) lvl b KType ->
        LogicalKind sig g lvl (TAll tm mf k b) KType
    LKAllType ::
        HasKind sig g mf (KVal TMatchability) ->
        LogicalKind sig (EType KType : g) L1 b KType ->
        LogicalKind sig g L1 (TAll tm mf KType b) KType
    LKCoArr ::
        WfResultKind sig g k1 ->
        WfResultKind sig g k2 ->
        HasKind sig g t1 k1 ->
        HasKind sig g t2 k2 ->
        LogicalKind sig (ECoer t1 t2 : g) lvl b KType ->
        LogicalKind sig g lvl (TCoArr k1 k2 t1 t2 b) KType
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
Each 'KType' argument must be a small ('L0') type; each @KTy (KClassVal h) a@
argument uses the kernel index kinding judgment 'HasKind'.
-}
type LogicalKArgs :: Sig -> List Entry -> List Ty -> List Kind -> List Ty -> Type
data LogicalKArgs sig g ts ks env where
    LKArgsNil :: LogicalKArgs sig g [] [] env
    LKArgsType ::
        LogicalKind sig g L0 t KType ->
        LogicalKArgs sig g ts ks (t : env) ->
        LogicalKArgs sig g (t : ts) (KType : ks) env
    LKArgsIdx ::
        HasKind sig g t (substParamsKind env (KTy (KClassVal h) a)) ->
        LogicalKArgs sig g ts ks (t : env) ->
        LogicalKArgs sig g (t : ts) (KTy (KClassVal h) a : ks) env

-- | Runtime result types admitted by strict logical cases and lambda bodies.
type LogicalRuntimeType :: Sig -> List Entry -> Level -> Ty -> Type
data LogicalRuntimeType sig g lvl t where
    LLiftedResult :: LogicalKind sig g lvl t KType -> LogicalRuntimeType sig g lvl t
    LPrimitiveResult :: Is p -> LogicalRuntimeType sig g L0 (TPrim p)

-- | Head-indexed logical runtime result type for 'LTyLam' and 'LTyCase'.
type LogicalRuntimeTypeH :: Sig -> List Entry -> Level -> Ty -> Ty -> Type
data LogicalRuntimeTypeH sig g lvl h t where
    LLiftedResultH :: LogicalKind sig g lvl t KType -> LogicalRuntimeTypeH sig g lvl (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) t
    LPrimitiveResultH :: Is p -> LogicalRuntimeTypeH sig g L0 (TTypeHead SortType (primRepTy p)) (TPrim p)

-- | Existential package of a 'LogicalRuntimeTypeH' with its retained type head.
data SomeLogicalRuntimeTypeH (sig :: Sig) (g :: List Entry) (lvl :: Level) (t :: Ty) where
    SomeLogicalRuntimeTypeH ::
        forall sig g lvl s r t.
        Is (TTypeHead s r) ->
        LogicalRuntimeTypeH sig g lvl (TTypeHead s r) t ->
        SomeLogicalRuntimeTypeH sig g lvl t

-- | Forget the head index of a 'LogicalRuntimeTypeH'.
forgetRuntimeH :: LogicalRuntimeTypeH sig g lvl h t -> LogicalRuntimeType sig g lvl t
forgetRuntimeH (LLiftedResultH kt) = LLiftedResult kt
forgetRuntimeH (LPrimitiveResultH ip) = LPrimitiveResult ip

-- | Recover a head-indexed 'LogicalRuntimeTypeH' from a 'LogicalRuntimeType'.
toRuntimeTypeH :: LogicalRuntimeType sig g lvl t -> SomeLogicalRuntimeTypeH sig g lvl t
toRuntimeTypeH (LLiftedResult kt) =
    SomeLogicalRuntimeTypeH (Is (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (LLiftedResultH kt)
toRuntimeTypeH (LPrimitiveResult (Is p)) =
    SomeLogicalRuntimeTypeH (Is (TTypeHead SortType (primRepTy p))) (LPrimitiveResultH (Is p))

{- | Predicative stratification of strong existential / Sigma types 'TExists'
at universe level @lvl@. See Note [Predicative strong existentials and the Hook-Howe boundary].
-}
type LogicalExistsKind :: Sig -> List Entry -> Level -> Ty -> Type
data LogicalExistsKind sig g lvl t where
    LExistsIdx ::
        LogicalWfIdxKind sig g k ->
        LogicalKind sig (EType k : g) lvl b KType ->
        LogicalExistsKind sig g lvl (TExists flag k b)
    LExistsType ::
        LogicalKind sig (EType KType : g) L1 b KType ->
        LogicalExistsKind sig g L1 (TExists flag KType b)
    LExists0To1 ::
        LogicalExistsKind sig g L0 t ->
        LogicalExistsKind sig g L1 t

-- | Embed a logical index kind witness into kernel 'WfKind'.
logicalIdxToWfKind ::
    foreach (sig :: Sig) ->
    LogicalWfIdxKind sig g k ->
    WfKind sig g k
logicalIdxToWfKind _ (LWIKPrim (Is p)) = WfKTy (primRepTyKind p) KPrim
logicalIdxToWfKind sig (LWIKTy ka) = WfKTy (KRepBoxed KLevVal) (logicalToHasKind sig ka)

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
logicalToHasKind _ (LKVarT l) = KVarT l WKHeadSort
logicalToHasKind _ LKMatchability = KMatchability
logicalToHasKind _ LKMultiplicity = KMultiplicity
logicalToHasKind _ LKPrim = KPrim
logicalToHasKind sig (LKArrPrim km kmp ka (Is p)) = KArr km kmp (KRepBoxed KLevVal) (primRepTyKind p) (logicalToHasKind sig ka) KPrim
logicalToHasKind sig (LKArr km kmp ka kb) = KArr km kmp (KRepBoxed KLevVal) (KRepBoxed KLevVal) (logicalToHasKind sig ka) (logicalToHasKind sig kb)
logicalToHasKind sig (LKPi eq kmp ka kb) = KPi eq kmp (logicalToHasKind sig ka) (logicalToHasKind sig kb)
logicalToHasKind sig (LKAllIdx km wk kb) = KAll km (logicalIdxToWfKind sig wk) (logicalToHasKind sig kb)
logicalToHasKind sig (LKAllType km kb) = KAll km (WfKTypeHead (KRepBoxed KLevVal)) (logicalToHasKind sig kb)
logicalToHasKind sig (LKCoArr wrk1 wrk2 k1 k2 kb) = KCoArr wrk1 wrk2 k1 k2 (logicalToHasKind sig kb)
logicalToHasKind sig (LKCoArrR k1 k2 kb) = KCoArrR k1 k2 (logicalToHasKind sig kb)
logicalToHasKind sig (LKConApp (Is d) (Is ts) ld lka) = case lookupVal sig ld of
    Is decl -> case logicalDeclRigid decl Refl of
        Refl -> kArgsToKind d ts (declParams decl) Refl ld (logicalKArgsToKArgs sig lka)
logicalToHasKind sig (LK0To1 k) = logicalToHasKind sig k

-- | Embed a logical runtime result witness into kernel 'SomeRuntimeType'.
logicalToRuntimeType ::
    foreach (sig :: Sig) ->
    LogicalRuntimeType sig g lvl t ->
    SomeRuntimeType sig g t
logicalToRuntimeType sig (LLiftedResult kt) = SomeRuntimeType (liftedResult (logicalToHasKind sig kt))
logicalToRuntimeType _ (LPrimitiveResult (Is p)) = SomeRuntimeType (primitiveResult p)

-- | Embed a head-indexed logical runtime result witness into kernel 'RuntimeType'.
logicalToRuntimeTypeH ::
    foreach (sig :: Sig) ->
    LogicalRuntimeTypeH sig g lvl h t ->
    RuntimeType sig g h t
logicalToRuntimeTypeH sig (LLiftedResultH kt) = liftedResult (logicalToHasKind sig kt)
logicalToRuntimeTypeH _ (LPrimitiveResultH (Is p)) = primitiveResult p

-- | Embed a stratified existential kinding witness into kernel 'HasKind'.
logicalExistsToHasKind ::
    foreach (sig :: Sig) ->
    LogicalExistsKind sig g lvl t ->
    HasKind sig g t KType
logicalExistsToHasKind sig (LExistsIdx wk kb) = KExists (logicalIdxToWfKind sig wk) (logicalToHasKind sig kb)
logicalExistsToHasKind sig (LExistsType kb) = KExists (WfKTypeHead (KRepBoxed KLevVal)) (logicalToHasKind sig kb)
logicalExistsToHasKind sig (LExists0To1 e0) = logicalExistsToHasKind sig e0

-- ---------------------------------------------------------------------------
-- Automated single-pass universe checkers over Core kinding
-- ---------------------------------------------------------------------------

-- | Structural recursion budget for 'checkLogicalKind'.
tySize :: Ty -> Nat
tySize (TApp f a) = Succ (plus (tySize f) (tySize a))
tySize (TArr _ _ _ _ _ a b) = Succ (plus (tySize a) (tySize b))
tySize (TPi _ _ _ a b) = Succ (plus (tySize a) (tySize b))
tySize (TAll _ _ (KTy (KClassVal _) a) b) = Succ (plus (tySize a) (tySize b))
tySize (TAll _ _ _ b) = Succ (tySize b)
tySize (TExists _ (KTy (KClassVal _) a) b) = Succ (plus (tySize a) (tySize b))
tySize (TExists _ _ b) = Succ (tySize b)
tySize (TCoArr _ _ _ _ b) = Succ (tySize b)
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
checkLogicalKArgsAt fuel sig g (t : ts) (KTy KClassSort h : ks) env (KArgsCons kt rest) =
    case eqTy h typeHeadLifted of
        Nothing -> Nothing
        Just Refl -> case checkLogicalKind0At fuel sig g t kt of
            Nothing -> Nothing
            Just lkt -> case checkLogicalKArgsAt fuel sig g ts ks (t : env) rest of
                Nothing -> Nothing
                Just lrest -> Just (LKArgsType lkt lrest)
checkLogicalKArgsAt fuel sig g (t : ts) (KTy (KClassVal _) _ : ks) env (KArgsCons ki rest) =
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
checkLogicalWfIdxKindAt fuel sig g (KTy (KClassVal h) a) (WfKTy _ ka) =
    case eqTy h typeHeadLifted of
        Just Refl -> case checkLogicalKind0At fuel sig g a ka of
            Nothing -> Nothing
            Just lka -> Just (LWIKTy lka)
        Nothing -> case a of
            TPrim p -> case eqTy h (TTypeHead SortType (primRepTy p)) of
                Just Refl -> Just (LWIKPrim (Is p))
                Nothing -> Nothing
            _ -> Nothing
checkLogicalWfIdxKindAt _ _ _ _ _ = Nothing

-- | Structural-budget worker for 'checkLogicalKind0'.
checkLogicalKind0At ::
    Nat ->
    foreach (sig :: Sig) (g :: List Entry) (t :: Ty) ->
    HasKind sig g t KType ->
    Maybe (LogicalKind sig g L0 t KType)
checkLogicalKind0At Zero _ _ _ _ = Nothing
checkLogicalKind0At _ _ _ (TVar _) (KVarT l _) = Just (LKVarT l)
checkLogicalKind0At _ _ _ TMatchability KMatchability = Just LKMatchability
checkLogicalKind0At _ _ _ TMultiplicity KMultiplicity = Just LKMultiplicity
checkLogicalKind0At (Succ fuel) sig g (TArr _ _ _ h1 h2 a b) (KArr km kmp _ _ ka kb) =
    case eqTy h1 typeHeadLifted of
        Nothing -> Nothing
        Just Refl -> case checkLogicalKind0At fuel sig g a ka of
            Nothing -> Nothing
            Just lka -> case eqTy h2 typeHeadLifted of
                Just Refl -> case checkLogicalKind0At fuel sig g b kb of
                    Nothing -> Nothing
                    Just lkb -> Just (LKArr km kmp lka lkb)
                Nothing -> case b of
                    TPrim p -> case eqTy h2 (TTypeHead SortType (primRepTy p)) of
                        Just Refl -> Just (LKArrPrim km kmp lka (Is p))
                        Nothing -> Nothing
                    _ -> Nothing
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
checkLogicalKind0At (Succ fuel) sig g (TCoArr _ _ t1 t2 b) (KCoArr wrk1 wrk2 k1 k2 kb) =
    case checkLogicalKind0At fuel sig (ECoer t1 t2 : g) b kb of
        Nothing -> Nothing
        Just lkb -> Just (LKCoArr wrk1 wrk2 k1 k2 lkb)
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
checkLogicalKind1At (Succ fuel) sig g (TAll _ _ (KTy KClassSort h) b) (KAll km (WfKTypeHead _) kb) =
    case eqTy h typeHeadLifted of
        Nothing -> Nothing
        Just Refl -> case checkLogicalKind1At fuel sig (EType KType : g) b kb of
            Nothing -> Nothing
            Just lkb -> Just (LKAllType km lkb)
checkLogicalKind1At (Succ fuel) sig g (TAll _ _ k b) (KAll km wk kb) =
    case checkLogicalWfIdxKindAt fuel sig g k wk of
        Nothing -> Nothing
        Just lwk -> case checkLogicalKind1At fuel sig (EType k : g) b kb of
            Nothing -> Nothing
            Just lkb -> Just (LKAllIdx km lwk lkb)
checkLogicalKind1At (Succ fuel) sig g (TArr _ _ _ h1 h2 a b) (KArr km kmp _ _ ka kb) =
    case eqTy h1 typeHeadLifted of
        Nothing -> Nothing
        Just Refl -> case checkLogicalKind0At fuel sig g a ka of
            Nothing -> Nothing
            Just lka -> case eqTy h2 typeHeadLifted of
                Just Refl -> case checkLogicalKind1At fuel sig g b kb of
                    Nothing -> Nothing
                    Just lkb -> Just (LKArr km kmp lka lkb)
                Nothing -> case b of
                    TPrim p -> case eqTy h2 (TTypeHead SortType (primRepTy p)) of
                        Just Refl -> Just (LK0To1 (LKArrPrim km kmp lka (Is p)))
                        Nothing -> Nothing
                    _ -> Nothing
checkLogicalKind1At (Succ fuel) sig g (TPi _ _ _ a b) (KPi eq kmp ka kb) =
    case checkLogicalKind0At fuel sig g a ka of
        Nothing -> Nothing
        Just lka -> case checkLogicalKind1At fuel sig (ERet a : g) b kb of
            Nothing -> Nothing
            Just lkb -> Just (LKPi eq kmp lka lkb)
checkLogicalKind1At (Succ fuel) sig g (TCoArr _ _ t1 t2 b) (KCoArr wrk1 wrk2 k1 k2 kb) =
    case checkLogicalKind1At fuel sig (ECoer t1 t2 : g) b kb of
        Nothing -> Nothing
        Just lkb -> Just (LKCoArr wrk1 wrk2 k1 k2 lkb)
checkLogicalKind1At (Succ fuel) sig g (TCoArrR t1 t2 b) (KCoArrR k1 k2 kb) =
    case checkLogicalKind1At fuel sig (ECoerR t1 t2 : g) b kb of
        Nothing -> Nothing
        Just lkb -> Just (LKCoArrR k1 k2 lkb)
checkLogicalKind1At (Succ fuel) sig g t hk =
    case checkLogicalKind0At (Succ fuel) sig g t hk of
        Nothing -> Nothing
        Just lk0 -> Just (LK0To1 lk0)

-- | Check that a kernel 'WfKind' is a valid logical index kind @KTy (KClassVal h) a@.
checkLogicalWfIdxKind ::
    foreach (sig :: Sig) (g :: List Entry) (k :: Kind) ->
    WfKind sig g k ->
    Maybe (LogicalWfIdxKind sig g k)
checkLogicalWfIdxKind sig g (KTy (KClassVal h) a) wk = checkLogicalWfIdxKindAt (tySize a) sig g (KTy (KClassVal h) a) wk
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
    RuntimeType sig g hr t ->
    Maybe (LogicalRuntimeType sig g lvl t)
checkLogicalRuntimeType sig g lvl t (RuntimeType _ hk) = case kindOfD sig g t hk of
    Is (KTy KClassSort hr) -> case eqTy hr typeHeadLifted of
        Just Refl -> case checkLogicalKind sig g lvl t hk of
            Nothing -> Nothing
            Just lk -> Just (LLiftedResult lk)
        Nothing -> case lvl of
            L0 -> case t of
                TPrim p -> Just (LPrimitiveResult (Is p))
                _ -> Nothing
            L1 -> Nothing

-- | Check that a kernel 'RuntimeType' derivation stays inside predicative universe level @lvl@, keeping its head index.
checkLogicalRuntimeTypeH ::
    foreach (sig :: Sig) (g :: List Entry) (lvl :: Level) (hr :: Ty) (t :: Ty) ->
    RuntimeType sig g hr t ->
    Maybe (LogicalRuntimeTypeH sig g lvl hr t)
checkLogicalRuntimeTypeH sig g lvl hr t (RuntimeType _ hk) = case eqTy hr typeHeadLifted of
    Just Refl -> case checkLogicalKind sig g lvl t hk of
        Nothing -> Nothing
        Just lk -> Just (LLiftedResultH lk)
    Nothing -> case lvl of
        L0 -> case t of
            TPrim p -> case eqTy hr (TTypeHead SortType (primRepTy p)) of
                Just Refl -> Just (LPrimitiveResultH (Is p))
                Nothing -> Nothing
            _ -> Nothing
        L1 -> Nothing

-- | Check that a kernel 'KExists' derivation is a small ('L0') index existential @TExists flag (KTy (KClassVal h) a) b@.
checkLogicalExistsKind0 ::
    foreach (sig :: Sig) (g :: List Entry) (t :: Ty) ->
    HasKind sig g t KType ->
    Maybe (LogicalExistsKind sig g L0 t)
checkLogicalExistsKind0 sig g (TExists _ k b) (KExists wk kb) =
    case checkLogicalWfIdxKind sig g k wk of
        Nothing -> Nothing
        Just lwk -> case checkLogicalKind0 sig (EType k : g) b kb of
            Nothing -> Nothing
            Just lkb -> Just (LExistsIdx lwk lkb)
checkLogicalExistsKind0 _ _ _ _ = Nothing

-- | Check that a kernel 'KExists' derivation stays within predicative 'L1' (admitting @TExists flag KType b@ at 'L1').
checkLogicalExistsKind1 ::
    foreach (sig :: Sig) (g :: List Entry) (t :: Ty) ->
    HasKind sig g t KType ->
    Maybe (LogicalExistsKind sig g L1 t)
checkLogicalExistsKind1 sig g (TExists _ (KTy KClassSort h) b) (KExists (WfKTypeHead _) kb) =
    case eqTy h typeHeadLifted of
        Nothing -> Nothing
        Just Refl -> case checkLogicalKind1 sig (EType KType : g) b kb of
            Nothing -> Nothing
            Just lkb -> Just (LExistsType lkb)
checkLogicalExistsKind1 sig g (TExists _ k b) (KExists wk kb) =
    case checkLogicalWfIdxKind sig g k wk of
        Nothing -> Nothing
        Just lwk -> case checkLogicalKind1 sig (EType k : g) b kb of
            Nothing -> Nothing
            Just lkb -> Just (LExistsIdx lwk lkb)
checkLogicalExistsKind1 _ _ _ _ = Nothing

-- | Check that a kernel 'KExists' derivation stays within predicative universe level @lvl@.
checkLogicalExistsKind ::
    foreach (sig :: Sig) (g :: List Entry) (lvl :: Level) (t :: Ty) ->
    HasKind sig g t KType ->
    Maybe (LogicalExistsKind sig g lvl t)
checkLogicalExistsKind sig g L0 t hk = checkLogicalExistsKind0 sig g t hk
checkLogicalExistsKind sig g L1 t hk = checkLogicalExistsKind1 sig g t hk

-- ---------------------------------------------------------------------------
-- Constructive Hook-Howe existential soundness guards
-- ---------------------------------------------------------------------------

-- | 'NoConSpine' cannot equal 'IsConSpine'.
absurdNoConSpine :: NoConSpine :~: IsConSpine d ts -> Void
absurdNoConSpine eq = case eq of {}

-- | No 'TExists' type inhabits 'LogicalKind' at 'L0' (banned from 'L0' datatypes).
noExistsInLogicalKind0 :: LogicalKind sig g L0 (TExists flag k b) KType -> Void
noExistsInLogicalKind0 (LKConApp (Is d) (Is ts) _ _) = absurdNoConSpine (tConSpineConApp d ts)

-- | Strong existential quantification over 'KType' (@exists (a :: Type). b@) is uninhabited at 'L0'.
noExistsTypeAtL0 :: LogicalExistsKind sig g L0 (TExists flag KType b) -> Void
noExistsTypeAtL0 (LExistsIdx wk _) = case wk of {}

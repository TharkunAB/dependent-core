{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns -Werror=unused-imports #-}

{- | Helper lemmas for type constant kinds shape (Lemma C.60) and unconditional
kind joinability (Lemma C.62 part 2).

This module sits strictly below "DHCore.Dep.Complete" in the import graph so
"DHCore.Dep.Complete" can prove nominal, representational, kind-coercion, and
endpoint-kind completeness mutually without an import cycle.
-}
module DHCore.Dep.Complete.KindHelpers (
    -- * Lemma C.60: type constant kinds shape
    appendKinds (..),
    TConSpineKind (..),
    tConSpineKindShape,
    declKindJoinNom,
    declArgKindJoinNom,

    -- * Local ParNom and function-shape helpers
    joinNomKTySort,
    unJoinNomKTySort,
    joinNomKTyVal,
    joinNomKVal,
    unJoinNomKTyValHead,
    unJoinNomKTyVal,
    eraseMkRetFun,
    sameVisClass,
    funCodHead (..),
    FunBodyJoin (..),
    funBodyJoinNom,
    joinFunNom,
    eraseLowerTy,
    substParamsRevComp,
    hasKindArrKType,
    hasKindMkRetFunKType,

    -- * C.62 helper lemmas
    completeRigidAppL,
    appArgKindFromFunJoin,
    appExprResultJoin,
    applyArgsTypeJoin,
    kfieldsLookupKindJoin,
    wfFamRhsKType,
    wfIdxFamRhsKind,
    fieldsOfVal,
) where

import DHCore.Dep.AppendixC.ContextLemmas (relIdem)
import DHCore.Dep.AppendixC.Determinacy (kindUnique)
import DHCore.Dep.AppendixC.Regularity (
    WfFamilyRuleAt (..),
    WfIdxFamilyRuleAt (..),
    patternKArgsImage,
    typeRegularity,
    wfFamilyRuleAt,
    wfIdxFamilyRuleAt,
 )
import DHCore.Dep.Context (
    Is (..),
    kindOfD,
    lookupVal,
    typeOfD,
 )
import DHCore.Dep.ContextRelevance (relWfCtx)
import DHCore.Dep.Erase (
    eraseInstTm,
    eraseKind (..),
    eraseRevTys,
    eraseShiftTy,
    eraseSubstParamsD,
    eraseSubstParamsKind,
    eraseSubstTy,
    eraseTConApp,
    eraseTy (..),
    eraseTyArgs,
    eraseTys (..),
    eraseUnreflect,
    funFields (..),
    funNode (..),
    retClass (..),
    revUs (..),
 )
import DHCore.Dep.Family.Equation (FamilyRule (..), nextVar (..), patternArgs (..))
import DHCore.Dep.Family.Pattern (FamilyPat)
import DHCore.Dep.Indexed qualified as I
import DHCore.Dep.Indexed.Fixed (fixedBoundTy, fixedTys, recoverTy)
import DHCore.Dep.LocalContext (WfCtx)
import DHCore.Dep.Meta (kindedCanon)
import DHCore.Dep.Par (
    ConAppJoinNom (..),
    JoinArgsNom,
    JoinNom,
    NodeJoinNom (..),
    bindJoinNom,
    conAppJoinNom,
    joinArgsNomRev,
    joinNomBind,
    joinNomNode,
    joinNomNom,
    joinNomRefl,
    joinNomSubst2,
    joinNomSubstParamsU,
    nodeJoinNom,
    nomJoinNom,
 )
import DHCore.Dep.Params qualified as Params
import DHCore.Dep.Preserve (AppChain (..), EnvOkM (..), SplitAppKind (..), kargsToEnvOk, paramsKTyKind, paramsKind, splitAppKind)
import DHCore.Dep.Regularity (appRetResult)
import DHCore.Dep.Retained (
    FunView (..),
    RetFunView (..),
    SameRetVis (..),
    lowerFresh,
    mkRetFun (..),
    retFunView,
 )
import DHCore.Dep.Sig (
    Lookup (..),
    Sig,
    Slot (..),
    lookupUnique,
 )
import DHCore.Dep.Step (Eq2 (..))
import DHCore.Dep.Syntax (
    Arg (..),
    Co (..),
    Expr (..),
    KTyClass (..),
    KType,
    KVal,
    Kind (..),
    LevityVal (..),
    RArg (..),
    RetVis (..),
    SortTyCon (..),
    TermMode (..),
    Ty (..),
    TypeHeadLifted,
    applyArgs (..),
    applyTyArgs (..),
    instTm (..),
    lowerTy (..),
    revAppendTys (..),
    revTys (..),
    shiftArgs (..),
    shiftTy (..),
    substParams (..),
    substParamsArgsD (..),
    substParamsD (..),
    substParamsKind (..),
    substParamsList (..),
    substParamsListD (..),
    tConApp (..),
    termModeTag (..),
    tyArgs (..),
    typeRepl (..),
    unitBody (..),
    unreflect (..),
    unreflects (..),
 )
import DHCore.Dep.Typing (
    Entry (..),
    EvalMode (..),
    FieldsOf (..),
    HasKind (..),
    HasTypeM (..),
    KArgs (..),
    KFields (..),
    RigidHead (..),
    RuntimeType (..),
    SomeRuntimeType (..),
    WfFamilyRules (..),
    WfIdxFamilyRules (..),
    declKind (..),
    declParams (..),
    lenCtx (..),
    paramCtx (..),
    relCtx (..),
    rigidDecl,
    runtimeTypeKind,
 )
import DHCore.Dep.Untyped (
    U (..),
    VisibilityClass (..),
    shiftU (..),
    substShiftU,
    substU (..),
 )
import Data.Kind (Type)
import Data.List.Dependent.All (All2 (..))
import Data.Nat.Dependent (LE (..), Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

--------------------------------------------------------------------------------
-- Part 1: Lemma C.60 (type constant kinds shape)
--------------------------------------------------------------------------------

-- | Append two lists of parameter kinds.
appendKinds :: List Kind -> List Kind -> List Kind
appendKinds [] ys = ys
appendKinds (k : ks) ys = k : appendKinds ks ys

-- | Shape witness for Lemma C.60 on a rigid type constructor spine.
type TConSpineKind :: Sig -> List Entry -> Nat -> List Kind -> List Ty -> Kind -> Type
data TConSpineKind sig g d ks ts k where
    TConSpineKind ::
        foreach (pref :: List Kind) (rem :: List Kind) ->
        appendKinds pref rem :~: ks ->
        KArgs sig g ts pref [] ->
        k :~: substParamsKind (revTys ts) (declKind rem) ->
        TConSpineKind sig g d ks ts k

-- | Intermediate split of an 'AppChain' starting from an instantiated 'declKind'.
type AppChainSplit :: Sig -> List Entry -> List Kind -> List Ty -> List Ty -> Kind -> Type
data AppChainSplit sig g ks ts env k where
    AppChainSplit ::
        foreach (pref :: List Kind) (rem :: List Kind) ->
        appendKinds pref rem :~: ks ->
        KArgs sig g ts pref env ->
        k :~: substParamsKind (revAppendTys ts env) (declKind rem) ->
        AppChainSplit sig g ks ts env k

-- | Walk an 'AppChain' over @substParamsKind env (declKind ks)@.
appChainSplitDeclKind ::
    forall sig g k.
    foreach (f :: Ty) (ts :: List Ty) (ks :: List Kind) (env :: List Ty) ->
    AppChain sig g f (substParamsKind env (declKind ks)) ts k ->
    AppChainSplit sig g ks ts env k
appChainSplitDeclKind _ [] ks _ ACNil = AppChainSplit [] ks Refl KArgsNil Refl
appChainSplitDeclKind _ (_ : _) [] _ chain = case chain of {}
appChainSplitDeclKind f (t : ts) (k0 : ks) env (ACCons ka _ rest) =
    case kindedCanon t ka of
        Refl -> case Params.substParamsInstDK Zero (unreflect t) Refl (ArgTy (TVar Zero) : shiftArgs Zero (tyArgs env)) Refl (declKind ks) of
            Refl -> case Params.substShiftArgs Zero (typeRepl t) (tyArgs env) of
                Refl -> case appChainSplitDeclKind (TApp f t) ts ks (t : env) rest of
                    AppChainSplit pref rem eqApp kargs eqK ->
                        case eqApp of
                            Refl -> AppChainSplit (k0 : pref) rem Refl (KArgsCons ka kargs) eqK

-- | Lemma C.60: a kinded spine @tConApp d ts@ splits @declParams decl@ into applied arguments and remaining parameter kinds.
tConSpineKindShape ::
    forall g decl k.
    (rigidDecl decl ~ True) =>
    foreach (sig :: Sig) (d :: Nat) (ts :: List Ty) ->
    Lookup sig d decl ->
    HasKind sig g (tConApp d ts) k ->
    TConSpineKind sig g d (declParams decl) ts k
tConSpineKindShape sig d ts ld hk = case splitAppKind (TCon d) ts hk of
    SplitAppKind kcon chain -> case kcon of
        KCon ld' -> case lookupUnique ld ld' of
            Refl -> case lookupVal sig ld of
                Is decl0 -> case appChainSplitDeclKind (TCon d) ts (declParams decl0) [] chain of
                    AppChainSplit pref rem eqApp kargs eqK -> TConSpineKind pref rem eqApp kargs eqK

-- | Two prefixes of the same telescope with equal-length argument lists agree with their remainders.
kargsPrefixEq ::
    forall sig g env1 env2.
    foreach (ts1 :: List Ty) (ts2 :: List Ty) (pref1 :: List Kind) (pref2 :: List Kind) (rem1 :: List Kind) (rem2 :: List Kind) ->
    KArgs sig g ts1 pref1 env1 ->
    KArgs sig g ts2 pref2 env2 ->
    JoinArgsNom sig (eraseTys ts1) (eraseTys ts2) ->
    appendKinds pref1 rem1 :~: appendKinds pref2 rem2 ->
    Eq2 pref1 pref2 rem1 rem2
kargsPrefixEq [] [] [] [] _ _ KArgsNil KArgsNil ANil2 Refl = Eq2 Refl Refl
kargsPrefixEq (_ : ts1) (_ : ts2) (_ : p1) (_ : p2) rem1 rem2 (KArgsCons _ r1) (KArgsCons _ r2) (ACons2 _ ja) Refl =
    case kargsPrefixEq ts1 ts2 p1 p2 rem1 rem2 r1 r2 ja Refl of
        Eq2 Refl Refl -> Eq2 Refl Refl
kargsPrefixEq [] (_ : _) [] (_ : _) _ _ KArgsNil (KArgsCons _ _) ja _ = case ja of {}
kargsPrefixEq (_ : _) [] (_ : _) [] _ _ (KArgsCons _ _) KArgsNil ja _ = case ja of {}

-- | Corollary of Lemma C.60: two spines of the same rigid constructor with joinable arguments have joinable kinds.
declKindJoinNom ::
    forall sig g d ks k1 k2.
    foreach (ts1 :: List Ty) (ts2 :: List Ty) ->
    TConSpineKind sig g d ks ts1 k1 ->
    TConSpineKind sig g d ks ts2 k2 ->
    JoinArgsNom sig (eraseTys ts1) (eraseTys ts2) ->
    JoinNom sig (eraseKind k1) (eraseKind k2)
declKindJoinNom ts1 ts2 (TConSpineKind pref1 rem1 Refl ka1 Refl) (TConSpineKind pref2 rem2 eqApp2 ka2 Refl) ja =
    case eqApp2 of
        Refl -> case kargsPrefixEq ts1 ts2 pref1 pref2 rem1 rem2 ka1 ka2 ja Refl of
            Eq2 Refl Refl ->
                case eraseSubstParamsKind (revTys ts1) (declKind rem1) of
                    Refl -> case eraseSubstParamsKind (revTys ts2) (declKind rem1) of
                        Refl -> case eraseRevTys ts1 of
                            Refl -> case eraseRevTys ts2 of
                                Refl -> joinNomSubstParamsU (revUs (eraseTys ts1)) (revUs (eraseTys ts2)) (eraseKind (declKind rem1)) (joinArgsNomRev ja)

-- | Helper for 'declArgKindJoinNom' tracking the reversed argument environment.
kargsLookupKindJoin ::
    forall sig g i t1 t2 ka1 ka2.
    foreach (ts1 :: List Ty) (ts2 :: List Ty) (ks :: List Kind) (env1 :: List Ty) (env2 :: List Ty) ->
    KArgs sig g ts1 ks env1 ->
    KArgs sig g ts2 ks env2 ->
    JoinArgsNom sig (eraseTys ts1) (eraseTys ts2) ->
    JoinArgsNom sig (eraseTys env1) (eraseTys env2) ->
    Lookup ts1 i t1 ->
    Lookup ts2 i t2 ->
    HasKind sig g t1 ka1 ->
    HasKind sig g t2 ka2 ->
    JoinNom sig (eraseKind ka1) (eraseKind ka2)
kargsLookupKindJoin (t1 : _) (t2 : _) (k0 : _) env1 env2 (KArgsCons h1 _) (KArgsCons h2 _) (ACons2 _ _) jEnv LHere LHere ka1 ka2 =
    case kindUnique ka1 h1 of
        Refl -> case kindUnique ka2 h2 of
            Refl -> case eraseSubstParamsKind env1 k0 of
                Refl -> case eraseSubstParamsKind env2 k0 of
                    Refl -> joinNomSubstParamsU (eraseTys env1) (eraseTys env2) (eraseKind k0) jEnv
kargsLookupKindJoin (t1 : ts1) (t2 : ts2) (_ : ks) env1 env2 (KArgsCons _ r1) (KArgsCons _ r2) (ACons2 j ja) jEnv (LThere l1) (LThere l2) ka1 ka2 =
    kargsLookupKindJoin ts1 ts2 ks (t1 : env1) (t2 : env2) r1 r2 ja (ACons2 j jEnv) l1 l2 ka1 ka2
kargsLookupKindJoin [] _ [] _ _ KArgsNil _ _ _ l1 _ _ _ = case l1 of {}

-- | Corollary of Lemma C.60: corresponding arguments of joinable rigid spines have joinable kinds.
declArgKindJoinNom ::
    forall sig g d ks k1 k2 i t1 t2 ka1 ka2.
    foreach (ts1 :: List Ty) (ts2 :: List Ty) ->
    TConSpineKind sig g d ks ts1 k1 ->
    TConSpineKind sig g d ks ts2 k2 ->
    JoinArgsNom sig (eraseTys ts1) (eraseTys ts2) ->
    Lookup ts1 i t1 ->
    Lookup ts2 i t2 ->
    HasKind sig g t1 ka1 ->
    HasKind sig g t2 ka2 ->
    JoinNom sig (eraseKind ka1) (eraseKind ka2)
declArgKindJoinNom ts1 ts2 (TConSpineKind pref1 rem1 Refl kargs1 _) (TConSpineKind pref2 rem2 eqApp2 kargs2 _) ja l1 l2 ka1 ka2 =
    case eqApp2 of
        Refl -> case kargsPrefixEq ts1 ts2 pref1 pref2 rem1 rem2 kargs1 kargs2 ja Refl of
            Eq2 Refl Refl -> kargsLookupKindJoin ts1 ts2 pref1 [] [] kargs1 kargs2 ja ANil2 l1 l2 ka1 ka2

--------------------------------------------------------------------------------
-- Part 2: Local ParNom and erased-function helpers
--------------------------------------------------------------------------------

-- | Wrap an erased sort-head join into an erased sort-kind join.
joinNomKTySort ::
    foreach (h1 :: Ty) (h2 :: Ty) ->
    JoinNom sig (eraseTy h1) (eraseTy h2) ->
    JoinNom sig (eraseKind (KTy KClassSort h1)) (eraseKind (KTy KClassSort h2))
joinNomKTySort h1 h2 jh =
    joinNomNode
        (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))
        Zero
        [UNom (eraseTy h1)]
        [UNom (eraseTy h2)]
        (ACons2 (joinNomNom jh) ANil2)

-- | Extract an erased sort-head join from an erased sort-kind join.
unJoinNomKTySort ::
    foreach (h1 :: Ty) (h2 :: Ty) ->
    JoinNom sig (eraseKind (KTy KClassSort h1)) (eraseKind (KTy KClassSort h2)) ->
    JoinNom sig (eraseTy h1) (eraseTy h2)
unJoinNomKTySort h1 h2 jk =
    case nodeJoinNom [UNom (eraseTy h1)] [UNom (eraseTy h2)] jk of
        NodeJoinNom (ACons2 jh _) -> nomJoinNom jh

-- | Wrap erased head and type joins into an erased value-index kind join.
joinNomKTyVal ::
    foreach (h1 :: Ty) (h2 :: Ty) (a1 :: Ty) (a2 :: Ty) ->
    JoinNom sig (eraseTy h1) (eraseTy h2) ->
    JoinNom sig (eraseTy a1) (eraseTy a2) ->
    JoinNom sig (eraseKind (KTy (KClassVal h1) a1)) (eraseKind (KTy (KClassVal h2) a2))
joinNomKTyVal h1 h2 a1 a2 jh ja =
    joinNomNode
        (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))
        (Succ Zero)
        [UNom (eraseTy h1), UNom (eraseTy a1)]
        [UNom (eraseTy h2), UNom (eraseTy a2)]
        (ACons2 (joinNomNom jh) (ACons2 (joinNomNom ja) ANil2))

-- | Wrap an erased lifted-type join into an erased 'KVal' kind join.
joinNomKVal ::
    foreach (a1 :: Ty) (a2 :: Ty) ->
    JoinNom sig (eraseTy a1) (eraseTy a2) ->
    JoinNom sig (eraseKind (KVal a1)) (eraseKind (KVal a2))
joinNomKVal a1 a2 = joinNomKTyVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) a1 a2 joinNomRefl

-- | Extract the erased sort-head join from an erased value-index kind join.
unJoinNomKTyValHead ::
    foreach (h1 :: Ty) (h2 :: Ty) (a1 :: Ty) (a2 :: Ty) ->
    JoinNom sig (eraseKind (KTy (KClassVal h1) a1)) (eraseKind (KTy (KClassVal h2) a2)) ->
    JoinNom sig (eraseTy h1) (eraseTy h2)
unJoinNomKTyValHead h1 h2 a1 a2 jk =
    case nodeJoinNom [UNom (eraseTy h1), UNom (eraseTy a1)] [UNom (eraseTy h2), UNom (eraseTy a2)] jk of
        NodeJoinNom (ACons2 jh _) -> nomJoinNom jh

-- | Extract the erased type join from an erased value-index kind join.
unJoinNomKTyVal ::
    foreach (h1 :: Ty) (h2 :: Ty) (a1 :: Ty) (a2 :: Ty) ->
    JoinNom sig (eraseKind (KTy (KClassVal h1) a1)) (eraseKind (KTy (KClassVal h2) a2)) ->
    JoinNom sig (eraseTy a1) (eraseTy a2)
unJoinNomKTyVal h1 h2 a1 a2 jk =
    case nodeJoinNom [UNom (eraseTy h1), UNom (eraseTy a1)] [UNom (eraseTy h2), UNom (eraseTy a2)] jk of
        NodeJoinNom (ACons2 _ (ACons2 ja _)) -> nomJoinNom ja

-- | The erased type of a normalized retained function has one scoped body.
eraseMkRetFun ::
    foreach (tm :: TermMode) (vis :: RetVis) (mp :: Ty) (a :: Ty) (b :: Ty) ->
    eraseTy (mkRetFun tm vis mp a b) :~: funNode tm (retClass vis) (UCon Zero (Succ Zero) []) (eraseTy mp) (eraseTy TypeHeadLifted) (eraseTy TypeHeadLifted) (eraseTy a) (eraseTy b)
eraseMkRetFun tm vis mp a b = case retFunView tm vis mp a b of
    RequiredUnused fresh -> case lowerFresh b fresh of
        Refl -> case eraseShiftTy Zero (lowerTy b) of Refl -> Refl
    KeptRetained -> Refl

-- | A nominally compatible annotation has the same erased visibility marker.
sameVisClass :: SameRetVis v w -> retClass v :~: retClass w
sameVisClass BothRequired = Refl
sameVisClass BothDictionary = Refl
sameVisClass BothSpecified = Refl
sameVisClass BothInferred = Refl
sameVisClass SpecifiedInferred = Refl
sameVisClass InferredSpecified = Refl

-- | Codomain sort classifier of a function type.
funCodHead :: Ty -> Ty
funCodHead (TArr _ _ _ _ h2 _ _) = h2
funCodHead (TPi _ _ _ _ _) = TTypeHead SortType (TRepBoxed (TLevVal LevLifted))
funCodHead _ = TTypeHead SortType (TRepBoxed (TLevVal LevLifted))

-- | Reify a function node and its scoped codomain body.
type ErasedFun :: Ty -> TermMode -> Ty -> Ty -> Ty -> Type
data ErasedFun t tm mp dom body where
    ErasedFun ::
        Is v ->
        Is m ->
        Is mp ->
        Is h1 ->
        Is (funCodHead t) ->
        Is a ->
        Is b ->
        eraseTy t :~: funNode tm v m (eraseTy mp) (eraseTy h1) (eraseTy (funCodHead t)) (eraseTy a) (eraseTy b) ->
        ErasedFun t tm mp a b

-- | Recover the erased components of an ordinary or retained function type.
erasedFun :: foreach (t :: Ty) -> FunView t tm mp a b -> ErasedFun t tm mp a b
erasedFun (TArr _ m mp h1 h2 a b) OrdinaryFun = case eraseShiftTy Zero b of
    Refl -> ErasedFun (Is VisibleClass) (Is (eraseTy m)) (Is mp) (Is h1) (Is h2) (Is a) (Is (shiftTy Zero b)) Refl
erasedFun (TPi _ vis mp a b) RetainedFun =
    ErasedFun
        (Is (retClass vis))
        (Is (UCon Zero (Succ Zero) []))
        (Is mp)
        (Is (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))
        (Is (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))
        (Is a)
        (Is b)
        Refl

-- | Invert nominal joinability of ordinary or retained function types.
type FunBodyJoin :: Sig -> Ty -> Ty -> Ty -> Ty -> Type
data FunBodyJoin sig h1 h2 b1 b2 where
    FunBodyJoin ::
        Is b1 ->
        Is b2 ->
        JoinNom sig (eraseTy h1) (eraseTy h2) ->
        JoinNom sig (eraseTy b1) (eraseTy b2) ->
        FunBodyJoin sig h1 h2 b1 b2

-- | Extract the codomain head join and scoped body join from a nominal join between function types.
funBodyJoinNom ::
    foreach (t1 :: Ty) (t2 :: Ty) ->
    FunView t1 tm1 mp1 a1 b1 ->
    FunView t2 tm2 mp2 a2 b2 ->
    JoinNom sig (eraseTy t1) (eraseTy t2) ->
    FunBodyJoin sig (funCodHead t1) (funCodHead t2) b1 b2
funBodyJoinNom t1 t2 v1 v2 j = case erasedFun t1 v1 of
    ErasedFun (Is vis1) (Is m1) (Is mp1) (Is h1a) (Is h1b) (Is a1) (Is b1) Refl -> case erasedFun t2 v2 of
        ErasedFun (Is vis2) (Is m2) (Is mp2) (Is h2a) (Is h2b) (Is a2) (Is b2) Refl ->
            case nodeJoinNom
                (funFields vis1 m1 (eraseTy mp1) (eraseTy h1a) (eraseTy h1b) (eraseTy a1) (eraseTy b1))
                (funFields vis2 m2 (eraseTy mp2) (eraseTy h2a) (eraseTy h2b) (eraseTy a2) (eraseTy b2))
                j of
                NodeJoinNom (ACons2 _ (ACons2 _ (ACons2 _ (ACons2 _ (ACons2 jh2 (ACons2 _ (ACons2 jb _))))))) ->
                    FunBodyJoin (Is b1) (Is b2) (nomJoinNom jh2) (bindJoinNom jb)

-- | Build a nominal join between two erased function nodes.
joinFunNom ::
    foreach (tm :: TermMode) (vis :: VisibilityClass) (m1 :: U) (m2 :: U) (p1 :: U) (p2 :: U) (h1a :: U) (h1b :: U) (h2a :: U) (h2b :: U) (a1 :: U) (a2 :: U) (b1 :: U) (b2 :: U) ->
    JoinNom sig m1 m2 ->
    JoinNom sig p1 p2 ->
    JoinNom sig h1a h2a ->
    JoinNom sig h1b h2b ->
    JoinNom sig a1 a2 ->
    JoinNom sig b1 b2 ->
    JoinNom sig (funNode tm vis m1 p1 h1a h1b a1 b1) (funNode tm vis m2 p2 h2a h2b a2 b2)
joinFunNom tm vis m1 m2 p1 p2 h1a h1b h2a h2b a1 a2 b1 b2 jm jp jh1 jh2 ja jb =
    joinNomNode
        (Succ Zero)
        (termModeTag tm)
        (funFields vis m1 p1 h1a h1b a1 b1)
        (funFields vis m2 p2 h2a h2b a2 b2)
        ( ACons2
            joinNomRefl
            ( ACons2
                (joinNomNom jm)
                ( ACons2
                    (joinNomNom jp)
                    ( ACons2
                        (joinNomNom jh1)
                        ( ACons2
                            (joinNomNom jh2)
                            (ACons2 ja (ACons2 (joinNomBind jb) ANil2))
                        )
                    )
                )
            )
        )

-- | Erasure of 'lowerTy' substitutes 'unitBody' at index 0.
eraseLowerTy :: foreach (b :: Ty) -> eraseTy (lowerTy b) :~: substU Zero (eraseTy unitBody) (eraseTy b)
eraseLowerTy b =
    eraseSubstTy Zero (RANom (CoRefl unitBody)) (ETy unitBody) b

-- | Applying a 'substParamsD' to 'tyArgs' maps 'substParamsListD'.
substParamsArgsTyArgs ::
    foreach (d :: Nat) (env :: List Arg) (ts :: List Ty) ->
    substParamsArgsD d env (tyArgs ts) :~: tyArgs (substParamsListD d env ts)
substParamsArgsTyArgs _ _ [] = Refl
substParamsArgsTyArgs d env (t : ts) = case substParamsArgsTyArgs d env ts of
    Refl -> Refl

-- | Parameter substitution commutes with 'revAppendTys'.
substParamsRevAppend ::
    foreach (d :: Nat) (env :: List Arg) (ts :: List Ty) (acc :: List Ty) ->
    substParamsListD d env (revAppendTys ts acc) :~: revAppendTys (substParamsListD d env ts) (substParamsListD d env acc)
substParamsRevAppend _ _ [] _ = Refl
substParamsRevAppend d env (t : ts) acc = substParamsRevAppend d env ts (t : acc)

-- | Parameter substitution commutes with 'revTys'.
substParamsRevTys ::
    foreach (d :: Nat) (env :: List Arg) (ts :: List Ty) ->
    substParamsListD d env (revTys ts) :~: revTys (substParamsListD d env ts)
substParamsRevTys d env ts = substParamsRevAppend d env ts []

-- | Composing two 'substParams' substitutions equals substituting into the argument list first.
substParamsRevComp ::
    foreach (ts :: List Ty) (us :: List Ty) (res :: Ty) ->
    substParams (revTys ts) (substParams (revTys us) res) :~: substParams (revTys (substParamsList (revTys ts) us)) res
substParamsRevComp ts us res =
    case Params.substParamsComp (tyArgs (revTys ts)) (tyArgs (revTys us)) res of
        Refl -> case substParamsArgsTyArgs Zero (tyArgs (revTys ts)) (revTys us) of
            Refl -> case substParamsRevTys Zero (tyArgs (revTys ts)) us of
                Refl -> Refl

-- | An arrow type always has kind 'KType'.
hasKindArrKType :: HasKind sig g (TArr tm m mp h1 h2 a b) k -> k :~: KType
hasKindArrKType (KArr _ _ _ _ _ _) = Refl

-- | A canonical retained function endpoint always has kind 'KType'.
hasKindMkRetFunKType ::
    foreach (tm :: TermMode) (v :: RetVis) (mp :: Ty) (a :: Ty) (b :: Ty) ->
    HasKind sig g (mkRetFun tm v mp a b) k ->
    k :~: KType
hasKindMkRetFunKType tm v mp a b h = case retFunView tm v mp a b of
    RequiredUnused _ -> hasKindArrKType h
    KeptRetained -> case h of KPi _ _ _ _ -> Refl

--------------------------------------------------------------------------------
-- Part 3: Lemma C.62 helper lemmas
--------------------------------------------------------------------------------

-- | Extract the head and argument list from a 'RigidHead'.
type RigidSpine :: Ty -> Type
data RigidSpine f where
    RigidSpine :: foreach (d :: Nat) (ts :: List Ty) -> f :~: tConApp d ts -> RigidSpine f

-- | Append one type at the right end of a list.
snocTy :: List Ty -> Ty -> List Ty
snocTy [] a = [a]
snocTy (t : ts) a = t : snocTy ts a

-- | Adding one argument on the right extends 'applyTyArgs'.
applyTyArgsSnoc :: foreach (h :: Ty) (ts :: List Ty) (a :: Ty) -> TApp (applyTyArgs h ts) a :~: applyTyArgs h (snocTy ts a)
applyTyArgsSnoc _ [] _ = Refl
applyTyArgsSnoc h (t : ts) a = applyTyArgsSnoc (TApp h t) ts a

-- | Specialize 'applyTyArgsSnoc' to 'tConApp'.
appendTysRig :: foreach (d :: Nat) (ts :: List Ty) (a :: Ty) -> TApp (tConApp d ts) a :~: tConApp d (snocTy ts a)
appendTysRig d = applyTyArgsSnoc (TCon d)

-- | Reify a 'RigidHead' as a curried constructor spine @tConApp d ts@.
rigidSpine :: foreach (f :: Ty) -> RigidHead f -> RigidSpine f
rigidSpine (TCon d) RigidCon = RigidSpine d [] Refl
rigidSpine (TApp g a) (RigidApp rh) = case rigidSpine g rh of
    RigidSpine d ts Refl -> case appendTysRig d ts a of
        Refl -> RigidSpine d (snocTy ts a) Refl

-- | Helper for rigid 'CAppL' using Lemma C.60.
completeRigidAppL ::
    foreach (sig :: Sig) (g :: List Entry) (f1 :: Ty) (f2 :: Ty) ->
    RigidHead f1 ->
    RigidHead f2 ->
    HasKind sig g f1 kf1 ->
    HasKind sig g f2 kf2 ->
    JoinNom sig (eraseTy f1) (eraseTy f2) ->
    JoinNom sig (eraseKind kf1) (eraseKind kf2)
completeRigidAppL sig _ f1 f2 rh1 rh2 kf1 kf2 jf =
    case rigidSpine f1 rh1 of
        RigidSpine d1 ts1 Refl -> case rigidSpine f2 rh2 of
            RigidSpine d2 ts2 Refl ->
                case eraseTConApp d1 ts1 of
                    Refl -> case eraseTConApp d2 ts2 of
                        Refl -> case conAppJoinNom d1 d2 (eraseTys ts1) (eraseTys ts2) jf of
                            ConAppJoinNom ja ->
                                case splitAppKind (TCon d1) ts1 kf1 of
                                    SplitAppKind (KCon ld) _ ->
                                        declKindJoinNom
                                            ts1
                                            ts2
                                            (tConSpineKindShape sig d1 ts1 ld kf1)
                                            (tConSpineKindShape sig d1 ts2 ld kf2)
                                            ja

-- | Extract the kind join of a 'TApp' argument from its function-head kind join.
appArgKindFromFunJoin ::
    forall m1 m2 k1a k2a k1b k2b.
    foreach (sig :: Sig) (g :: List Entry) (f1 :: Ty) (f2 :: Ty) ->
    HasKind sig g f1 (KFun m1 k1a k1b) ->
    HasKind sig g f2 (KFun m2 k2a k2b) ->
    JoinNom sig (eraseKind (KFun m1 k1a k1b)) (eraseKind (KFun m2 k2a k2b)) ->
    JoinNom sig (eraseKind k1a) (eraseKind k2a)
appArgKindFromFunJoin sig g f1 f2 hf1 hf2 jkf =
    case kindOfD sig g f1 hf1 of
        Is (KFun m1' k1a' k1b') -> case kindOfD sig g f2 hf2 of
            Is (KFun m2' k2a' k2b') ->
                case nodeJoinNom
                    [UNom (eraseTy m1'), eraseKind k1a', UBind (eraseKind k1b')]
                    [UNom (eraseTy m2'), eraseKind k2a', UBind (eraseKind k2b')]
                    jkf of
                    NodeJoinNom (ACons2 _ (ACons2 jka _)) -> jka

-- | Step a function value-index kind join across one expression application 'EApp'.
appExprResultJoin ::
    forall h1 h2 r1 r2.
    foreach (sig :: Sig) (g :: List Entry) (f1 :: Expr) (f2 :: Expr) (a1 :: Ty) (a2 :: Ty) ->
    WfCtx sig g ->
    HasTypeM Irrel sig (relCtx g) (EApp f1 (unreflect a1)) r1 ->
    HasTypeM Irrel sig (relCtx g) (EApp f2 (unreflect a2)) r2 ->
    RuntimeType sig (relCtx g) h1 r1 ->
    RuntimeType sig (relCtx g) h2 r2 ->
    ( forall fn1 fn2 hf1 hf2.
      HasTypeM Irrel sig (relCtx g) f1 fn1 ->
      HasTypeM Irrel sig (relCtx g) f2 fn2 ->
      RuntimeType sig (relCtx g) hf1 fn1 ->
      RuntimeType sig (relCtx g) hf2 fn2 ->
      JoinNom sig (eraseKind (KTy (KClassVal hf1) fn1)) (eraseKind (KTy (KClassVal hf2) fn2))
    ) ->
    JoinNom sig (eraseTy a1) (eraseTy a2) ->
    JoinNom sig (eraseKind (KTy (KClassVal h1) r1)) (eraseKind (KTy (KClassVal h2) r2))
appExprResultJoin sig g f1 f2 a1 a2 wg de1 de2 rt1 rt2 kFn jArg = case relIdem g of
    Refl ->
        let wgr = relWfCtx g wg
         in case de1 of
                TyApp df1 _ -> case typeOfD sig (relCtx g) f1 df1 of
                    Is fn1@(TArr _ _ _ _ h1b _ b1) -> case typeRegularity sig (relCtx g) wgr f1 df1 of
                        SomeRuntimeType rf1@(RuntimeType _ (KArr _ _ _ _ _ kb1)) ->
                            case kindUnique (runtimeTypeKind rt1) kb1 of
                                Refl -> case de2 of
                                    TyApp df2 _ -> case typeOfD sig (relCtx g) f2 df2 of
                                        Is fn2@(TArr _ _ _ _ h2b _ b2) -> case typeRegularity sig (relCtx g) wgr f2 df2 of
                                            SomeRuntimeType rf2@(RuntimeType _ (KArr _ _ _ _ _ kb2)) ->
                                                case kindUnique (runtimeTypeKind rt2) kb2 of
                                                    Refl ->
                                                        case funBodyJoinNom fn1 fn2 OrdinaryFun OrdinaryFun (unJoinNomKTyVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) fn1 fn2 (kFn df1 df2 rf1 rf2)) of
                                                            FunBodyJoin _ _ jh jb ->
                                                                case eraseShiftTy Zero b1 of
                                                                    Refl -> case eraseShiftTy Zero b2 of
                                                                        Refl -> case substShiftU Zero (eraseTy a1) (eraseTy b1) of
                                                                            Refl -> case substShiftU Zero (eraseTy a2) (eraseTy b2) of
                                                                                Refl ->
                                                                                    joinNomKTyVal
                                                                                        h1b
                                                                                        h2b
                                                                                        b1
                                                                                        b2
                                                                                        jh
                                                                                        (joinNomSubst2 Zero (eraseTy a1) (eraseTy a2) (shiftU Zero (eraseTy b1)) (shiftU Zero (eraseTy b2)) jArg jb)
                                    TyAppR df2 de2a -> case typeOfD sig (relCtx g) f2 df2 of
                                        Is fn2@(TPi _ _ _ a2' b2) -> case typeRegularity sig (relCtx g) wgr f2 df2 of
                                            SomeRuntimeType rf2@(RuntimeType _ (KPi _ _ _ _)) ->
                                                case kindUnique (runtimeTypeKind rt2) (appRetResult sig (relCtx g) a2' b2 (unreflect a2) de2a rf2) of
                                                    Refl ->
                                                        case funBodyJoinNom fn1 fn2 OrdinaryFun RetainedFun (unJoinNomKTyVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) fn1 fn2 (kFn df1 df2 rf1 rf2)) of
                                                            FunBodyJoin _ _ jh jb ->
                                                                case eraseShiftTy Zero b1 of
                                                                    Refl -> case substShiftU Zero (eraseTy a1) (eraseTy b1) of
                                                                        Refl -> case eraseInstTm b2 (unreflect a2) of
                                                                            Refl -> case eraseUnreflect a2 of
                                                                                Refl ->
                                                                                    joinNomKTyVal
                                                                                        h1b
                                                                                        (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))
                                                                                        b1
                                                                                        (instTm b2 (unreflect a2))
                                                                                        jh
                                                                                        (joinNomSubst2 Zero (eraseTy a1) (eraseTy a2) (shiftU Zero (eraseTy b1)) (eraseTy b2) jArg jb)
                TyAppR df1 de1a -> case typeOfD sig (relCtx g) f1 df1 of
                    Is fn1@(TPi _ _ _ a1' b1) -> case typeRegularity sig (relCtx g) wgr f1 df1 of
                        SomeRuntimeType rf1@(RuntimeType _ (KPi _ _ _ _)) ->
                            case kindUnique (runtimeTypeKind rt1) (appRetResult sig (relCtx g) a1' b1 (unreflect a1) de1a rf1) of
                                Refl -> case de2 of
                                    TyApp df2 _ -> case typeOfD sig (relCtx g) f2 df2 of
                                        Is fn2@(TArr _ _ _ _ h2b _ b2) -> case typeRegularity sig (relCtx g) wgr f2 df2 of
                                            SomeRuntimeType rf2@(RuntimeType _ (KArr _ _ _ _ _ kb2)) ->
                                                case kindUnique (runtimeTypeKind rt2) kb2 of
                                                    Refl ->
                                                        case funBodyJoinNom fn1 fn2 RetainedFun OrdinaryFun (unJoinNomKTyVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) fn1 fn2 (kFn df1 df2 rf1 rf2)) of
                                                            FunBodyJoin _ _ jh jb ->
                                                                case eraseInstTm b1 (unreflect a1) of
                                                                    Refl -> case eraseUnreflect a1 of
                                                                        Refl -> case eraseShiftTy Zero b2 of
                                                                            Refl -> case substShiftU Zero (eraseTy a2) (eraseTy b2) of
                                                                                Refl ->
                                                                                    joinNomKTyVal
                                                                                        (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))
                                                                                        h2b
                                                                                        (instTm b1 (unreflect a1))
                                                                                        b2
                                                                                        jh
                                                                                        (joinNomSubst2 Zero (eraseTy a1) (eraseTy a2) (eraseTy b1) (shiftU Zero (eraseTy b2)) jArg jb)
                                    TyAppR df2 de2a -> case typeOfD sig (relCtx g) f2 df2 of
                                        Is fn2@(TPi _ _ _ a2' b2) -> case typeRegularity sig (relCtx g) wgr f2 df2 of
                                            SomeRuntimeType rf2@(RuntimeType _ (KPi _ _ _ _)) ->
                                                case kindUnique (runtimeTypeKind rt2) (appRetResult sig (relCtx g) a2' b2 (unreflect a2) de2a rf2) of
                                                    Refl ->
                                                        case funBodyJoinNom fn1 fn2 RetainedFun RetainedFun (unJoinNomKTyVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) fn1 fn2 (kFn df1 df2 rf1 rf2)) of
                                                            FunBodyJoin _ _ jh jb ->
                                                                case eraseInstTm b1 (unreflect a1) of
                                                                    Refl -> case eraseUnreflect a1 of
                                                                        Refl -> case eraseInstTm b2 (unreflect a2) of
                                                                            Refl -> case eraseUnreflect a2 of
                                                                                Refl ->
                                                                                    joinNomKTyVal
                                                                                        (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))
                                                                                        (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))
                                                                                        (instTm b1 (unreflect a1))
                                                                                        (instTm b2 (unreflect a2))
                                                                                        jh
                                                                                        (joinNomSubst2 Zero (eraseTy a1) (eraseTy a2) (eraseTy b1) (eraseTy b2) jArg jb)

-- | Iterate 'appExprResultJoin' across an 'applyArgs' spine of unreflected arguments.
applyArgsTypeJoin ::
    forall h1 h2 r1 r2.
    foreach (sig :: Sig) (g :: List Entry) (f1 :: Expr) (f2 :: Expr) (ts1 :: List Ty) (ts2 :: List Ty) ->
    WfCtx sig g ->
    HasTypeM Irrel sig (relCtx g) (applyArgs f1 (unreflects ts1)) r1 ->
    HasTypeM Irrel sig (relCtx g) (applyArgs f2 (unreflects ts2)) r2 ->
    RuntimeType sig (relCtx g) h1 r1 ->
    RuntimeType sig (relCtx g) h2 r2 ->
    ( forall fn1 fn2 hf1 hf2.
      HasTypeM Irrel sig (relCtx g) f1 fn1 ->
      HasTypeM Irrel sig (relCtx g) f2 fn2 ->
      RuntimeType sig (relCtx g) hf1 fn1 ->
      RuntimeType sig (relCtx g) hf2 fn2 ->
      JoinNom sig (eraseKind (KTy (KClassVal hf1) fn1)) (eraseKind (KTy (KClassVal hf2) fn2))
    ) ->
    JoinArgsNom sig (eraseTys ts1) (eraseTys ts2) ->
    JoinNom sig (eraseKind (KTy (KClassVal h1) r1)) (eraseKind (KTy (KClassVal h2) r2))
applyArgsTypeJoin _ _ _ _ [] [] _ de1 de2 rt1 rt2 kBase ANil2 = kBase de1 de2 rt1 rt2
applyArgsTypeJoin sig g f1 f2 (t1 : ts1) (t2 : ts2) wg de1 de2 rt1 rt2 kBase (ACons2 jArg jRest) =
    applyArgsTypeJoin
        sig
        g
        (EApp f1 (unreflect t1))
        (EApp f2 (unreflect t2))
        ts1
        ts2
        wg
        de1
        de2
        rt1
        rt2
        (\da1 da2 rta1 rta2 -> appExprResultJoin sig g f1 f2 t1 t2 wg da1 da2 rta1 rta2 kBase jArg)
        jRest
applyArgsTypeJoin _ _ _ _ [] (_ : _) _ _ _ _ _ _ ja = case ja of {}
applyArgsTypeJoin _ _ _ _ (_ : _) [] _ _ _ _ _ _ ja = case ja of {}

-- | Lookup the field kind join along two matching 'KFields' derivations.
kfieldsLookupKindJoin ::
    forall sig g i f1 f2 ka1 ka2.
    foreach (fs1 :: List Ty) (fs2 :: List Ty) (fts :: List Ty) (env1 :: List Ty) (env2 :: List Ty) ->
    KFields sig g fs1 fts (tyArgs env1) ->
    KFields sig g fs2 fts (tyArgs env2) ->
    JoinArgsNom sig (eraseTys fs1) (eraseTys fs2) ->
    JoinArgsNom sig (eraseTys env1) (eraseTys env2) ->
    Lookup fs1 i f1 ->
    Lookup fs2 i f2 ->
    HasKind sig g f1 ka1 ->
    HasKind sig g f2 ka2 ->
    JoinNom sig (eraseKind ka1) (eraseKind ka2)
kfieldsLookupKindJoin (f1 : _) (f2 : _) (ft : _) env1 env2 (KFieldsCons _ h1 _) (KFieldsCons _ h2 _) (ACons2 _ _) jEnv LHere LHere ka1 ka2 =
    case kindUnique ka1 h1 of
        Refl -> case kindUnique ka2 h2 of
            Refl -> case eraseSubstParamsD Zero (tyArgs env1) ft of
                Refl -> case eraseSubstParamsD Zero (tyArgs env2) ft of
                    Refl -> case eraseTyArgs env1 of
                        Refl -> case eraseTyArgs env2 of
                            Refl ->
                                joinNomKVal
                                    (substParamsD Zero (tyArgs env1) ft)
                                    (substParamsD Zero (tyArgs env2) ft)
                                    (joinNomSubstParamsU (eraseTys env1) (eraseTys env2) (eraseTy ft) jEnv)
kfieldsLookupKindJoin (f1 : fs1) (f2 : fs2) (_ : fts) env1 env2 (KFieldsCons _ _ r1) (KFieldsCons _ _ r2) (ACons2 j ja) jEnv (LThere l1) (LThere l2) ka1 ka2 =
    kfieldsLookupKindJoin fs1 fs2 fts (f1 : env1) (f2 : env2) r1 r2 ja (ACons2 j jEnv) l1 l2 ka1 ka2
kfieldsLookupKindJoin [] _ [] _ _ KFieldsNil _ _ _ l1 _ _ _ = case l1 of {}

-- | Widen a zero-coercion-bound type image to a symmetric bound.
widenImageTy ::
    foreach (n :: Nat) (t :: Ty) ->
    I.ImageTy (I.Bounds Zero n) t ->
    I.ImageTy (I.Bounds n n) t
widenImageTy n _ (I.ImageTy (Is t0) Refl) = recoverTy n (I.forgetTy t0) (fixedBoundTy Zero n LEZero t0)

-- | Reverse-append two scoped type lists.
revAppendTysImage ::
    foreach (d :: Nat) (n :: Nat) (ts :: List Ty) (acc :: List Ty) ->
    I.ImageTys (I.Bounds d n) ts ->
    I.ImageTys (I.Bounds d n) acc ->
    I.ImageTys (I.Bounds d n) (revAppendTys ts acc)
revAppendTysImage _ _ [] _ (I.ImageTys (Is []) Refl) imgAcc = imgAcc
revAppendTysImage _ _ [] _ (I.ImageTys (Is (_ : _)) eq) _ = case eq of {}
revAppendTysImage _ _ (_ : _) _ (I.ImageTys (Is []) eq) _ = case eq of {}
revAppendTysImage d n (t : ts) acc (I.ImageTys (Is (t0 : ts0)) Refl) (I.ImageTys (Is acc0) Refl) =
    revAppendTysImage d n ts (t : acc) (I.ImageTys (Is ts0) Refl) (I.ImageTys (Is (t0 : acc0)) Refl)

-- | Reverse a scoped type list.
revTysImage ::
    foreach (d :: Nat) (n :: Nat) (ts :: List Ty) ->
    I.ImageTys (I.Bounds d n) ts ->
    I.ImageTys (I.Bounds d n) (revTys ts)
revTysImage d n ts img = revAppendTysImage d n ts [] img (I.ImageTys (Is []) Refl)

-- | Extract the right-hand side kinding of an ordinary family rule in @g@.
wfFamRhsKType ::
    foreach (sig :: Sig) (g :: List Entry) (ts :: List Ty) (binds :: List Kind) (rhs :: Ty) ->
    WfFamilyRules sig ks rules ->
    Lookup rules i (MkFamilyRule binds ps rhs) ->
    KArgs sig g ts binds [] ->
    HasKind sig g (substParams (revTys ts) rhs) KType
wfFamRhsKType sig g ts binds rhs wr li ka = case wfFamilyRuleAt wr li of
    WfFamilyRuleAt wb _ hr scRhs ->
        let eok = kargsToEnvOk @Irrel @sig @g [] binds wb EnvNil ka
         in paramsKind sig g (paramCtx binds) (tyArgs (revTys ts)) rhs eok (widenImageTy (lenCtx (paramCtx binds)) rhs scRhs) hr

-- | Extract the right-hand side kinding of an index-valued family rule in @g@.
wfIdxFamRhsKind ::
    foreach (sig :: Sig) (g :: List Entry) (ts :: List Ty) (res :: Ty) (binds :: List Kind) (ps :: List FamilyPat) (rhs :: Ty) ->
    WfIdxFamilyRules sig ks res rules ->
    Lookup rules i (MkFamilyRule binds ps rhs) ->
    KArgs sig g ts binds [] ->
    HasKind sig g (substParams (revTys ts) rhs) (KVal (substParams (revTys ts) (substParams (revTys (patternArgs Zero ps)) res)))
wfIdxFamRhsKind sig g ts res binds ps rhs wr li ka = case wfIdxFamilyRuleAt wr li of
    WfIdxFamilyRuleAt wb kaPat hr scRhs ->
        let pCtx = paramCtx binds
            n = lenCtx pCtx
            patArgs = patternArgs Zero ps
            idxPat = substParams (revTys patArgs) res
            eok = kargsToEnvOk @Irrel @sig @g [] binds wb EnvNil ka
            scRhsW = widenImageTy n rhs scRhs
            scPat = revTysImage n n patArgs (patternKArgsImage sig pCtx (nextVar Zero ps) ps kaPat)
         in case scPat of
                I.ImageTys (Is revPat0) Refl ->
                    let eqShiftIdx =
                            case Params.shiftParamsDTy Zero n (tyArgs (revTys patArgs)) res of
                                Refl -> case Params.shiftTyArgs n (revTys patArgs) of
                                    Refl -> case fixedTys n revPat0 of
                                        Refl -> Refl
                        scIdx = recoverTy n idxPat eqShiftIdx
                     in paramsKTyKind sig g pCtx (tyArgs (revTys ts)) rhs idxPat eok scRhsW scIdx hr

-- | Recover the retained field-type list from a 'FieldsOf' derivation.
fieldsOfVal :: foreach (slots :: List Slot) -> FieldsOf slots mpis fts -> Is fts
fieldsOfVal [] FieldsOfNil = Is []
fieldsOfVal (SField _ f : slots) (FieldsOfCons rest) = case fieldsOfVal slots rest of
    Is fs -> Is (f : fs)
fieldsOfVal (SEx _ : _) fo = case fo of {}
fieldsOfVal (SEq _ _ _ : _) fo = case fo of {}
fieldsOfVal (SEqR _ : _) fo = case fo of {}
fieldsOfVal (SSizeOrd _ _ _ _ : _) fo = case fo of {}
fieldsOfVal (SPrimField _ : _) fo = case fo of {}

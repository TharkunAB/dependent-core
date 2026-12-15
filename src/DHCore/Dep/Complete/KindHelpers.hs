{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns -Werror=unused-imports #-}

{- | Helper lemmas for type constant kinds shape (Lemma C.60), unconditional
kind joinability (Lemma C.62 part 2), and lifted-vs-primitive head
disjointness under nominal parallel reduction ('NoTopPrim').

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
    joinNomKTy,
    unJoinNomKTy,
    eraseMkRetFun,
    sameVisClass,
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

    -- * Lifted-vs-primitive head disjointness
    isPrimNodeTag (..),
    NoTopPrim (..),
    NoTopPrims (..),
    NotUnboxedKind (..),
    noTopPrimTy,
    noTopPrimExpr,
    noTopPrimNotPrim,
) where

import DHCore.Dep.AppendixC.Determinacy (kindUnique)
import DHCore.Dep.AppendixC.Regularity (
    WfFamilyRuleAt (..),
    WfIdxFamilyRuleAt (..),
    WfResultKind (..),
    algConsVal,
    kindRegularity,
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
    wfAlgAt,
    wfConAt,
 )
import DHCore.Dep.ContextRelevance (relWfCtx)
import DHCore.Dep.Erase (
    bulletAlts (..),
    closeCoAltArgs (..),
    closeCoCaseAlts (..),
    conArgsUOrd (..),
    eraseCloseCoU (..),
    eraseE (..),
    eraseEs (..),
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
    lenPlan (..),
    planLengths (..),
    projAlts (..),
    retClass (..),
    revUs (..),
    shiftUN (..),
    wrapULams (..),
 )
import DHCore.Dep.Family.Equation (FamilyRule (..), nextVar (..), patternArgs (..))
import DHCore.Dep.Family.Match (MatchGadtSlotsU (..), MatchU (..), MatchesU (..))
import DHCore.Dep.Family.Pattern (FamilyMode (..), FamilyPat (..), GadtSlotPat (..))
import DHCore.Dep.Family.Select (OrderedMatch (..))
import DHCore.Dep.Indexed qualified as I
import DHCore.Dep.Indexed.Fixed (fixedBoundTy, fixedTys, recoverTy)
import DHCore.Dep.LocalContext (WfCtx (..), WfEntry (..))
import DHCore.Dep.Meta (kindedCanon)
import DHCore.Dep.Par (
    ConAppJoinNom (..),
    JoinArgsNom,
    JoinNom,
    NodeJoinNom (..),
    ParNom (..),
    ParNomStar,
    ParsNom (..),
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
    parNomTarget,
    parNomTargets,
 )
import DHCore.Dep.Params qualified as Params
import DHCore.Dep.Preserve (AppChain (..), EnvOkM (..), SplitAppKind (..), kargsToEnvOk, paramsKTyKind, paramsKind, splitAppKind)
import DHCore.Dep.Prim (PrimTy (..))
import DHCore.Dep.PrimCase (branchAt (..), findLit (..))
import DHCore.Dep.Retained (
    FunView (..),
    RetFunView (..),
    SameRetVis (..),
    lowerFresh,
    mkRetFun (..),
    retFunView,
 )
import DHCore.Dep.Sig (
    Con (..),
    Decl (..),
    Lookup (..),
    Sig,
    Slot (..),
    familyRules (..),
    lookupUnique,
    slotOrder (..),
 )
import DHCore.Dep.Step (Eq2 (..))
import DHCore.Dep.Syntax (
    Arg (..),
    CloseCoSlot (..),
    CloseCoTarget (..),
    Co (..),
    Expr (..),
    Kind (..),
    MatchFlag (..),
    RArg (..),
    RetVis (..),
    TermMode (..),
    Ty (..),
    applyArgs (..),
    applyTyArgs (..),
    lowerTy (..),
    revAppendTys (..),
    revTys (..),
    shiftArgs (..),
    shiftTy (..),
    substParams (..),
    substParamsArgsD (..),
    substParamsD (..),
    substParamsKind (..),
    substParamsKindD (..),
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
    AltsOkM (..),
    AltsROkM (..),
    Entry (..),
    EvalMode (..),
    FieldsOf (..),
    HasKind (..),
    HasTypeM (..),
    KArgs (..),
    KFields (..),
    LitBranchesM (..),
    RigidHead (..),
    RuntimeType (..),
    SameHigherKind (..),
    SlotsOkM (..),
    WfCon (..),
    WfDecls (..),
    WfFamilyRules (..),
    WfIdxFamilyRules (..),
    WfKind (..),
    WfKinds (..),
    WfSig,
    WfSlots (..),
    declKind (..),
    declParams (..),
    lenCtx (..),
    paramCtx (..),
    paramCtxAcc (..),
    relCtx (..),
    rigidDecl,
 )
import DHCore.Dep.Untyped (
    U (..),
    UConSpine (..),
    VisibilityClass (..),
    applyU (..),
    nthU (..),
    openU (..),
    shiftU (..),
    shiftUs (..),
    substParamsU (..),
    substParamsUs (..),
    substShiftU,
    substU (..),
    substUs (..),
    substVarU (..),
    uConSpineAcc (..),
 )
import DHCore.Type (thick (..))
import Data.Kind (Type)
import Data.List.Dependent.All (All2 (..))
import Data.Nat.Dependent (LE (..), Nat (..))
import Data.Relation.Rewriting.Dependent (Join (..), Star (..))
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

-- | Wrap an erased type join into an erased 'KTy' kind join.
joinNomKTy ::
    foreach (a1 :: Ty) (a2 :: Ty) ->
    JoinNom sig (eraseTy a1) (eraseTy a2) ->
    JoinNom sig (eraseKind (KTy a1)) (eraseKind (KTy a2))
joinNomKTy a1 a2 ja =
    joinNomNode
        (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))
        (Succ Zero)
        [UNom (eraseTy a1)]
        [UNom (eraseTy a2)]
        (ACons2 (joinNomNom ja) ANil2)

-- | Extract an erased type join from an erased 'KTy' kind join.
unJoinNomKTy ::
    foreach (a1 :: Ty) (a2 :: Ty) ->
    JoinNom sig (eraseKind (KTy a1)) (eraseKind (KTy a2)) ->
    JoinNom sig (eraseTy a1) (eraseTy a2)
unJoinNomKTy a1 a2 jk =
    case nodeJoinNom [UNom (eraseTy a1)] [UNom (eraseTy a2)] jk of
        NodeJoinNom (ACons2 ja _) -> nomJoinNom ja

-- | The erased type of a normalized retained function has one scoped body.
eraseMkRetFun ::
    foreach (tm :: TermMode) (vis :: RetVis) (mp :: Ty) (a :: Ty) (b :: Ty) ->
    eraseTy (mkRetFun tm vis mp a b) :~: funNode tm (retClass vis) (UCon Zero (Succ Zero) []) (eraseTy mp) (eraseTy a) (eraseTy b)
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

-- | Reify a function node and its scoped codomain body.
type ErasedFun :: Ty -> TermMode -> Ty -> Ty -> Ty -> Type
data ErasedFun t tm mp dom body where
    ErasedFun ::
        Is v ->
        Is m ->
        Is mp ->
        Is a ->
        Is b ->
        eraseTy t :~: funNode tm v m (eraseTy mp) (eraseTy a) (eraseTy b) ->
        ErasedFun t tm mp a b

-- | Recover the erased components of an ordinary or retained function type.
erasedFun :: foreach (t :: Ty) -> FunView t tm mp a b -> ErasedFun t tm mp a b
erasedFun (TArr _ m mp a b) OrdinaryFun = case eraseShiftTy Zero b of
    Refl -> ErasedFun (Is VisibleClass) (Is (eraseTy m)) (Is mp) (Is a) (Is (shiftTy Zero b)) Refl
erasedFun (TPi _ vis mp a b) RetainedFun = ErasedFun (Is (retClass vis)) (Is (UCon Zero (Succ Zero) [])) (Is mp) (Is a) (Is b) Refl

-- | Invert nominal joinability of ordinary or retained function types.
type FunBodyJoin :: Sig -> Ty -> Ty -> Type
data FunBodyJoin sig b1 b2 where
    FunBodyJoin :: Is b1 -> Is b2 -> JoinNom sig (eraseTy b1) (eraseTy b2) -> FunBodyJoin sig b1 b2

-- | Extract the scoped body join from a nominal join between function types.
funBodyJoinNom ::
    foreach (t1 :: Ty) (t2 :: Ty) ->
    FunView t1 tm1 mp1 a1 b1 ->
    FunView t2 tm2 mp2 a2 b2 ->
    JoinNom sig (eraseTy t1) (eraseTy t2) ->
    FunBodyJoin sig b1 b2
funBodyJoinNom t1 t2 v1 v2 j = case erasedFun t1 v1 of
    ErasedFun (Is vis1) (Is m1) (Is mp1) (Is a1) (Is b1) Refl -> case erasedFun t2 v2 of
        ErasedFun (Is vis2) (Is m2) (Is mp2) (Is a2) (Is b2) Refl ->
            case nodeJoinNom
                (funFields vis1 m1 (eraseTy mp1) (eraseTy a1) (eraseTy b1))
                (funFields vis2 m2 (eraseTy mp2) (eraseTy a2) (eraseTy b2))
                j of
                NodeJoinNom (ACons2 _ (ACons2 _ (ACons2 _ (ACons2 _ (ACons2 jb _))))) ->
                    FunBodyJoin (Is b1) (Is b2) (bindJoinNom jb)

-- | Build a nominal join between two erased function nodes.
joinFunNom ::
    foreach (tm :: TermMode) (vis :: VisibilityClass) (m1 :: U) (m2 :: U) (p1 :: U) (p2 :: U) (a1 :: U) (a2 :: U) (b1 :: U) (b2 :: U) ->
    JoinNom sig m1 m2 ->
    JoinNom sig p1 p2 ->
    JoinNom sig a1 a2 ->
    JoinNom sig b1 b2 ->
    JoinNom sig (funNode tm vis m1 p1 a1 b1) (funNode tm vis m2 p2 a2 b2)
joinFunNom tm vis m1 m2 p1 p2 a1 a2 b1 b2 jm jp ja jb =
    joinNomNode
        (Succ Zero)
        (termModeTag tm)
        (funFields vis m1 p1 a1 b1)
        (funFields vis m2 p2 a2 b2)
        (ACons2 joinNomRefl (ACons2 (joinNomNom jm) (ACons2 (joinNomNom jp) (ACons2 ja (ACons2 (joinNomBind jb) ANil2)))))

-- | Erasure of 'lowerTy' substitutes 'unitBody' at index 0.
eraseLowerTy :: foreach (b :: Ty) -> eraseTy (lowerTy b) :~: substU Zero (eraseTy unitBody) (eraseTy b)
eraseLowerTy b =
    eraseSubstTy
        Zero
        (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))))
        (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))
        b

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
hasKindArrKType :: HasKind sig g (TArr tm m mp a b) k -> k :~: KType
hasKindArrKType (KArr _ _ _ _) = Refl
hasKindArrKType (KArrSolo _ _ _ _) = Refl
hasKindArrKType (KArrPrim _ _ _) = Refl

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

-- | Step a function-type join across one expression application 'EApp'.
appExprResultJoin ::
    foreach (sig :: Sig) (g :: List Entry) (f1 :: Expr) (f2 :: Expr) (a1 :: Ty) (a2 :: Ty) ->
    HasTypeM Irrel sig g (EApp f1 (unreflect a1)) r1 ->
    HasTypeM Irrel sig g (EApp f2 (unreflect a2)) r2 ->
    (forall fn1 fn2. HasTypeM Irrel sig g f1 fn1 -> HasTypeM Irrel sig g f2 fn2 -> JoinNom sig (eraseTy fn1) (eraseTy fn2)) ->
    JoinNom sig (eraseTy a1) (eraseTy a2) ->
    JoinNom sig (eraseTy r1) (eraseTy r2)
appExprResultJoin sig g f1 f2 a1 a2 de1 de2 kFn jArg =
    case de1 of
        TyApp df1 _ -> case typeOfD sig g f1 df1 of
            Is fn1@(TArr _ _ _ _ b1) -> case de2 of
                TyApp df2 _ -> case typeOfD sig g f2 df2 of
                    Is fn2@(TArr _ _ _ _ b2) ->
                        case funBodyJoinNom fn1 fn2 OrdinaryFun OrdinaryFun (kFn df1 df2) of
                            FunBodyJoin _ _ jb ->
                                case eraseShiftTy Zero b1 of
                                    Refl -> case eraseShiftTy Zero b2 of
                                        Refl -> case substShiftU Zero (eraseTy a1) (eraseTy b1) of
                                            Refl -> case substShiftU Zero (eraseTy a2) (eraseTy b2) of
                                                Refl -> joinNomSubst2 Zero (eraseTy a1) (eraseTy a2) (shiftU Zero (eraseTy b1)) (shiftU Zero (eraseTy b2)) jArg jb
                TyAppR df2 _ -> case typeOfD sig g f2 df2 of
                    Is fn2@(TPi _ _ _ _ b2) ->
                        case funBodyJoinNom fn1 fn2 OrdinaryFun RetainedFun (kFn df1 df2) of
                            FunBodyJoin _ _ jb ->
                                case eraseShiftTy Zero b1 of
                                    Refl -> case substShiftU Zero (eraseTy a1) (eraseTy b1) of
                                        Refl -> case eraseInstTm b2 (unreflect a2) of
                                            Refl -> case eraseUnreflect a2 of
                                                Refl -> joinNomSubst2 Zero (eraseTy a1) (eraseTy a2) (shiftU Zero (eraseTy b1)) (eraseTy b2) jArg jb
        TyAppR df1 _ -> case typeOfD sig g f1 df1 of
            Is fn1@(TPi _ _ _ _ b1) -> case de2 of
                TyApp df2 _ -> case typeOfD sig g f2 df2 of
                    Is fn2@(TArr _ _ _ _ b2) ->
                        case funBodyJoinNom fn1 fn2 RetainedFun OrdinaryFun (kFn df1 df2) of
                            FunBodyJoin _ _ jb ->
                                case eraseInstTm b1 (unreflect a1) of
                                    Refl -> case eraseUnreflect a1 of
                                        Refl -> case eraseShiftTy Zero b2 of
                                            Refl -> case substShiftU Zero (eraseTy a2) (eraseTy b2) of
                                                Refl -> joinNomSubst2 Zero (eraseTy a1) (eraseTy a2) (eraseTy b1) (shiftU Zero (eraseTy b2)) jArg jb
                TyAppR df2 _ -> case typeOfD sig g f2 df2 of
                    Is fn2@(TPi _ _ _ _ b2) ->
                        case funBodyJoinNom fn1 fn2 RetainedFun RetainedFun (kFn df1 df2) of
                            FunBodyJoin _ _ jb ->
                                case eraseInstTm b1 (unreflect a1) of
                                    Refl -> case eraseUnreflect a1 of
                                        Refl -> case eraseInstTm b2 (unreflect a2) of
                                            Refl -> case eraseUnreflect a2 of
                                                Refl -> joinNomSubst2 Zero (eraseTy a1) (eraseTy a2) (eraseTy b1) (eraseTy b2) jArg jb

-- | Iterate 'appExprResultJoin' across an 'applyArgs' spine of unreflected arguments.
applyArgsTypeJoin ::
    foreach (sig :: Sig) (g :: List Entry) (f1 :: Expr) (f2 :: Expr) (ts1 :: List Ty) (ts2 :: List Ty) ->
    HasTypeM Irrel sig g (applyArgs f1 (unreflects ts1)) r1 ->
    HasTypeM Irrel sig g (applyArgs f2 (unreflects ts2)) r2 ->
    (forall fn1 fn2. HasTypeM Irrel sig g f1 fn1 -> HasTypeM Irrel sig g f2 fn2 -> JoinNom sig (eraseTy fn1) (eraseTy fn2)) ->
    JoinArgsNom sig (eraseTys ts1) (eraseTys ts2) ->
    JoinNom sig (eraseTy r1) (eraseTy r2)
applyArgsTypeJoin _ _ _ _ [] [] de1 de2 kBase ANil2 = kBase de1 de2
applyArgsTypeJoin sig g f1 f2 (t1 : ts1) (t2 : ts2) de1 de2 kBase (ACons2 jArg jRest) =
    applyArgsTypeJoin
        sig
        g
        (EApp f1 (unreflect t1))
        (EApp f2 (unreflect t2))
        ts1
        ts2
        de1
        de2
        (\da1 da2 -> appExprResultJoin sig g f1 f2 t1 t2 da1 da2 kBase jArg)
        jRest
applyArgsTypeJoin _ _ _ _ [] (_ : _) _ _ _ ja = case ja of {}
applyArgsTypeJoin _ _ _ _ (_ : _) [] _ _ _ ja = case ja of {}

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
kfieldsLookupKindJoin (f1 : _) (f2 : _) (ft : _) env1 env2 (KFieldsCons h1 _) (KFieldsCons h2 _) (ACons2 _ _) jEnv LHere LHere ka1 ka2 =
    case kindUnique ka1 h1 of
        Refl -> case kindUnique ka2 h2 of
            Refl -> case eraseSubstParamsD Zero (tyArgs env1) ft of
                Refl -> case eraseSubstParamsD Zero (tyArgs env2) ft of
                    Refl -> case eraseTyArgs env1 of
                        Refl -> case eraseTyArgs env2 of
                            Refl ->
                                joinNomKTy
                                    (substParamsD Zero (tyArgs env1) ft)
                                    (substParamsD Zero (tyArgs env2) ft)
                                    (joinNomSubstParamsU (eraseTys env1) (eraseTys env2) (eraseTy ft) jEnv)
kfieldsLookupKindJoin (f1 : fs1) (f2 : fs2) (_ : fts) env1 env2 (KFieldsCons _ r1) (KFieldsCons _ r2) (ACons2 j ja) jEnv (LThere l1) (LThere l2) ka1 ka2 =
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
    HasKind sig g (substParams (revTys ts) rhs) (KTy (substParams (revTys ts) (substParams (revTys (patternArgs Zero ps)) res)))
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

--------------------------------------------------------------------------------
-- Part 4: Lifted-vs-primitive head disjointness under ParNom
--------------------------------------------------------------------------------

{- Note [Lifted-vs-primitive head disjointness]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
In 'WfKind', primitive index kinds use @WfKPrimIndex :: WfKind (KTy (TPrim p))@
while lifted index kinds use @WfKTy :: HasKind a KType -> WfKind (KTy a)@.
Both share the outer kind constructor 'KTy' and erase to @UNode 6 1 [UNom ...]@.

To refute a nominal coercion @CoKindDom kco :: a1 ~N TPrim p2@ where
@HasKind a1 KType@ (needed for unconditional Lemma C.62 part 2 on 'CKindDom'),
we observe that 'TPrim p' has kind @KUnboxed (primRep p)@, which is not a
bindable 'WfKind'. Consequently, 'TPrim p' can never appear in any reducible
head, argument, existential witness, package witness, or family-rule RHS
position of a well-typed term or non-unboxed type; occurrences of 'TPrim p'
inside arrows or quantifiers stay trapped beneath a rigid @UNode t@ with
@t /= 9@ and never surface under 'ParNom'.

'NoTopPrim' captures this purely syntactic invariant on 'U'. It is preserved
by 'shiftU', 'substU', 'substParamsU', and 'ParNom' (hence 'ParNomStar'),
holds for every well-typed 'Expr' and every 'HasKind' at a non-unboxed kind,
and contradicts @UNode 9 (primTypeTag p) []@.
-}

-- | Detect the erased node tag @9@ reserved exclusively for 'TPrim'.
isPrimNodeTag :: Nat -> Bool
isPrimNodeTag (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) = True
isPrimNodeTag _ = False

-- | Syntactic invariant: no primitive type node @UNode 9@ occurs in any reducible position.
type NoTopPrim :: U -> Type
data NoTopPrim u where
    NTPVis :: NoTopPrim (UVisibility l)
    NTPLit :: NoTopPrim (ULit l)
    NTPVar :: NoTopPrim (UVar x)
    NTPLam :: NoTopPrim b -> NoTopPrim (ULam b)
    NTPPack :: NoTopPrim w -> NoTopPrim x -> NoTopPrim (UPack w x)
    NTPOpen :: NoTopPrim p -> NoTopPrim b -> NoTopPrim (UOpen p b)
    NTPApp :: NoTopPrim f -> NoTopPrim a -> NoTopPrim (UApp f a)
    NTPCon :: NoTopPrims as -> NoTopPrim (UCon d i as)
    NTPNode :: isPrimNodeTag t :~: False -> NoTopPrim (UNode t d as)
    NTPTyApp :: NoTopPrim f -> NoTopPrim a -> NoTopPrim (UTyApp f a)
    NTPBind :: NoTopPrim (UBind b)
    NTPNom :: NoTopPrim (UNom u)
    NTPCase :: NoTopPrim s -> NoTopPrims alts -> NoTopPrim (UCase s alts)
    NTPIntAdd :: NoTopPrim a -> NoTopPrim b -> NoTopPrim (UIntAdd w a b)
    NTPCaseLit :: NoTopPrim s -> NoTopPrims arms -> NoTopPrim def -> NoTopPrim (UCaseLit s keys arms def)
    NTPCaseR :: NoTopPrim s -> NoTopPrims alts -> NoTopPrim (UCaseR s alts)
    NTPFam :: NoTopPrims args -> NoTopPrim (UFam f args)
    NTPFix :: NoTopPrim b -> NoTopPrim (UFix b)

-- | List lifting of 'NoTopPrim'.
type NoTopPrims :: List U -> Type
data NoTopPrims us where
    NTPsNil :: NoTopPrims []
    NTPsCons :: NoTopPrim u -> NoTopPrims us -> NoTopPrims (u : us)

-- | Witness that a kind is not 'KUnboxed'.
type NotUnboxedKind :: Kind -> Type
data NotUnboxedKind k where
    NUKType :: NotUnboxedKind KType
    NUKTy :: NotUnboxedKind (KTy a)
    NUKFun :: NotUnboxedKind (KFun m k1 k2)
    NUKCoFun :: NotUnboxedKind (KCoFun t1 t2 k)

-- | Every bindable 'WfKind' is non-unboxed.
wfKindNotUnboxed :: WfKind sig g k -> NotUnboxedKind k
wfKindNotUnboxed WfKType = NUKType
wfKindNotUnboxed WfKPrimIndex = NUKTy
wfKindNotUnboxed (WfKTy _) = NUKTy
wfKindNotUnboxed (WfKFun _ _ _ _) = NUKFun
wfKindNotUnboxed (WfKCoFun _ _ _ _) = NUKCoFun

-- | Simultaneous parameter substitution preserves 'NotUnboxedKind'.
substParamsKindNotUnboxed ::
    forall d env.
    foreach (k :: Kind) ->
    NotUnboxedKind k ->
    NotUnboxedKind (substParamsKindD d env k)
substParamsKindNotUnboxed KType NUKType = NUKType
substParamsKindNotUnboxed (KTy _) NUKTy = NUKTy
substParamsKindNotUnboxed (KFun _ _ _) NUKFun = NUKFun
substParamsKindNotUnboxed (KCoFun _ _ _) NUKCoFun = NUKCoFun

-- | 'shiftU' preserves 'NoTopPrim'.
noTopPrimShift :: forall c u. NoTopPrim u -> NoTopPrim (shiftU c u)
noTopPrimShift NTPVis = NTPVis
noTopPrimShift NTPLit = NTPLit
noTopPrimShift NTPVar = NTPVar
noTopPrimShift (NTPLam nb) = NTPLam (noTopPrimShift @(Succ c) nb)
noTopPrimShift (NTPPack nw nx) = NTPPack (noTopPrimShift @c nw) (noTopPrimShift @c nx)
noTopPrimShift (NTPOpen np nb) = NTPOpen (noTopPrimShift @c np) (noTopPrimShift @(Succ (Succ c)) nb)
noTopPrimShift (NTPApp nf na) = NTPApp (noTopPrimShift @c nf) (noTopPrimShift @c na)
noTopPrimShift (NTPCon nas) = NTPCon (noTopPrimShifts @c nas)
noTopPrimShift (NTPNode eq) = NTPNode eq
noTopPrimShift (NTPTyApp nf na) = NTPTyApp (noTopPrimShift @c nf) (noTopPrimShift @c na)
noTopPrimShift NTPBind = NTPBind
noTopPrimShift NTPNom = NTPNom
noTopPrimShift (NTPCase ns nalts) = NTPCase (noTopPrimShift @c ns) (noTopPrimShifts @c nalts)
noTopPrimShift (NTPIntAdd na nb) = NTPIntAdd (noTopPrimShift @c na) (noTopPrimShift @c nb)
noTopPrimShift (NTPCaseLit ns narms ndef) =
    NTPCaseLit (noTopPrimShift @c ns) (noTopPrimShifts @(Succ c) narms) (noTopPrimShift @(Succ c) ndef)
noTopPrimShift (NTPCaseR ns nalts) = NTPCaseR (noTopPrimShift @c ns) (noTopPrimShifts @c nalts)
noTopPrimShift (NTPFam nargs) = NTPFam (noTopPrimShifts @c nargs)
noTopPrimShift (NTPFix nb) = NTPFix (noTopPrimShift @(Succ c) nb)

-- | 'shiftUs' preserves 'NoTopPrims'.
noTopPrimShifts :: forall c us. NoTopPrims us -> NoTopPrims (shiftUs c us)
noTopPrimShifts NTPsNil = NTPsNil
noTopPrimShifts (NTPsCons nu nus) = NTPsCons (noTopPrimShift @c nu) (noTopPrimShifts @c nus)

-- | 'substVarU' preserves 'NoTopPrim'.
noTopPrimSubstVar :: forall s. foreach (m :: Maybe Nat) -> NoTopPrim s -> NoTopPrim (substVarU s m)
noTopPrimSubstVar Nothing ns = ns
noTopPrimSubstVar (Just _) _ = NTPVar

-- | 'substU' preserves 'NoTopPrim'.
noTopPrimSubst :: forall s. foreach (c :: Nat) (u :: U) -> NoTopPrim s -> NoTopPrim u -> NoTopPrim (substU c s u)
noTopPrimSubst _ _ _ NTPVis = NTPVis
noTopPrimSubst _ _ _ NTPLit = NTPLit
noTopPrimSubst c (UVar x) ns NTPVar = noTopPrimSubstVar @s (thick c x) ns
noTopPrimSubst c (ULam b) ns (NTPLam nb) = NTPLam (noTopPrimSubst @(shiftU Zero s) (Succ c) b (noTopPrimShift @Zero ns) nb)
noTopPrimSubst c (UPack w x) ns (NTPPack nw nx) = NTPPack (noTopPrimSubst @s c w ns nw) (noTopPrimSubst @s c x ns nx)
noTopPrimSubst c (UOpen p b) ns (NTPOpen np nb) =
    NTPOpen (noTopPrimSubst @s c p ns np) (noTopPrimSubst @(shiftU Zero (shiftU Zero s)) (Succ (Succ c)) b (noTopPrimShift @Zero (noTopPrimShift @Zero ns)) nb)
noTopPrimSubst c (UApp f a) ns (NTPApp nf na) = NTPApp (noTopPrimSubst @s c f ns nf) (noTopPrimSubst @s c a ns na)
noTopPrimSubst c (UCon _ _ as) ns (NTPCon nas) = NTPCon (noTopPrimSubsts @s c as ns nas)
noTopPrimSubst _ (UNode _ _ _) _ (NTPNode eq) = NTPNode eq
noTopPrimSubst c (UTyApp f a) ns (NTPTyApp nf na) = NTPTyApp (noTopPrimSubst @s c f ns nf) (noTopPrimSubst @s c a ns na)
noTopPrimSubst _ (UBind _) _ NTPBind = NTPBind
noTopPrimSubst _ (UNom _) _ NTPNom = NTPNom
noTopPrimSubst c (UCase sc alts) ns (NTPCase nsc nalts) = NTPCase (noTopPrimSubst @s c sc ns nsc) (noTopPrimSubsts @s c alts ns nalts)
noTopPrimSubst c (UIntAdd _ a b) ns (NTPIntAdd na nb) = NTPIntAdd (noTopPrimSubst @s c a ns na) (noTopPrimSubst @s c b ns nb)
noTopPrimSubst c (UCaseLit sc _ arms def) ns (NTPCaseLit nsc narms ndef) =
    let ns1 = noTopPrimShift @Zero ns
     in NTPCaseLit (noTopPrimSubst @s c sc ns nsc) (noTopPrimSubsts @(shiftU Zero s) (Succ c) arms ns1 narms) (noTopPrimSubst @(shiftU Zero s) (Succ c) def ns1 ndef)
noTopPrimSubst c (UCaseR sc alts) ns (NTPCaseR nsc nalts) = NTPCaseR (noTopPrimSubst @s c sc ns nsc) (noTopPrimSubsts @s c alts ns nalts)
noTopPrimSubst c (UFam _ args) ns (NTPFam nargs) = NTPFam (noTopPrimSubsts @s c args ns nargs)
noTopPrimSubst c (UFix b) ns (NTPFix nb) = NTPFix (noTopPrimSubst @(shiftU Zero s) (Succ c) b (noTopPrimShift @Zero ns) nb)

-- | 'substUs' preserves 'NoTopPrims'.
noTopPrimSubsts :: forall s. foreach (c :: Nat) (us :: List U) -> NoTopPrim s -> NoTopPrims us -> NoTopPrims (substUs c s us)
noTopPrimSubsts _ [] _ NTPsNil = NTPsNil
noTopPrimSubsts c (u : us) ns (NTPsCons nu nus) = NTPsCons (noTopPrimSubst @s c u ns nu) (noTopPrimSubsts @s c us ns nus)

-- | 'nthU' yields a 'NoTopPrim' element (or 'uBullet', which has tag 2).
noTopPrimNth :: forall us. foreach (i :: Nat) -> NoTopPrims us -> NoTopPrim (nthU us i)
noTopPrimNth _ NTPsNil = NTPNode Refl
noTopPrimNth Zero (NTPsCons nu _) = nu
noTopPrimNth (Succ i) (NTPsCons _ nus) = noTopPrimNth i nus

-- | 'applyU' preserves 'NoTopPrim'.
noTopPrimApply :: forall f as. NoTopPrim f -> NoTopPrims as -> NoTopPrim (applyU f as)
noTopPrimApply nf NTPsNil = nf
noTopPrimApply nf (NTPsCons na nas) = noTopPrimApply (NTPApp nf na) nas

-- | 'branchAt' preserves 'NoTopPrim'.
noTopPrimBranchAt ::
    forall arms def.
    foreach (i :: Maybe Nat) ->
    NoTopPrims arms ->
    NoTopPrim def ->
    NoTopPrim (branchAt i arms def)
noTopPrimBranchAt Nothing _ ndef = ndef
noTopPrimBranchAt (Just _) NTPsNil ndef = ndef
noTopPrimBranchAt (Just Zero) (NTPsCons na _) _ = na
noTopPrimBranchAt (Just (Succ i)) (NTPsCons _ narms) ndef = noTopPrimBranchAt (Just i) narms ndef

-- | 'substParamsU' preserves 'NoTopPrim'.
noTopPrimSubstParams :: forall env. foreach (u :: U) -> NoTopPrims env -> NoTopPrim u -> NoTopPrim (substParamsU env u)
noTopPrimSubstParams (UVisibility _) _ NTPVis = NTPVis
noTopPrimSubstParams (ULit _) _ NTPLit = NTPLit
noTopPrimSubstParams (UVar x) nenv NTPVar = noTopPrimNth x nenv
noTopPrimSubstParams (ULam b) nenv (NTPLam nb) =
    NTPLam (noTopPrimSubstParams @(UVar Zero : shiftUs Zero env) b (NTPsCons NTPVar (noTopPrimShifts @Zero nenv)) nb)
noTopPrimSubstParams (UPack w x) nenv (NTPPack nw nx) =
    NTPPack (noTopPrimSubstParams @env w nenv nw) (noTopPrimSubstParams @env x nenv nx)
noTopPrimSubstParams (UOpen p b) nenv (NTPOpen np nb) =
    let nenv1 = NTPsCons NTPVar (noTopPrimShifts @Zero nenv)
        nenv2 = NTPsCons NTPVar (noTopPrimShifts @Zero nenv1)
     in NTPOpen (noTopPrimSubstParams @env p nenv np) (noTopPrimSubstParams @(UVar Zero : shiftUs Zero (UVar Zero : shiftUs Zero env)) b nenv2 nb)
noTopPrimSubstParams (UApp f a) nenv (NTPApp nf na) =
    NTPApp (noTopPrimSubstParams @env f nenv nf) (noTopPrimSubstParams @env a nenv na)
noTopPrimSubstParams (UCon _ _ as) nenv (NTPCon nas) = NTPCon (noTopPrimSubstParamss @env as nenv nas)
noTopPrimSubstParams (UNode _ _ _) _ (NTPNode eq) = NTPNode eq
noTopPrimSubstParams (UTyApp f a) nenv (NTPTyApp nf na) =
    NTPTyApp (noTopPrimSubstParams @env f nenv nf) (noTopPrimSubstParams @env a nenv na)
noTopPrimSubstParams (UBind _) _ NTPBind = NTPBind
noTopPrimSubstParams (UNom _) _ NTPNom = NTPNom
noTopPrimSubstParams (UCase s alts) nenv (NTPCase ns nalts) =
    NTPCase (noTopPrimSubstParams @env s nenv ns) (noTopPrimSubstParamss @env alts nenv nalts)
noTopPrimSubstParams (UIntAdd _ a b) nenv (NTPIntAdd na nb) =
    NTPIntAdd (noTopPrimSubstParams @env a nenv na) (noTopPrimSubstParams @env b nenv nb)
noTopPrimSubstParams (UCaseLit s _ arms def) nenv (NTPCaseLit ns narms ndef) =
    let nenv1 = NTPsCons NTPVar (noTopPrimShifts @Zero nenv)
     in NTPCaseLit (noTopPrimSubstParams @env s nenv ns) (noTopPrimSubstParamss @(UVar Zero : shiftUs Zero env) arms nenv1 narms) (noTopPrimSubstParams @(UVar Zero : shiftUs Zero env) def nenv1 ndef)
noTopPrimSubstParams (UCaseR s alts) nenv (NTPCaseR ns nalts) =
    NTPCaseR (noTopPrimSubstParams @env s nenv ns) (noTopPrimSubstParamss @env alts nenv nalts)
noTopPrimSubstParams (UFam _ args) nenv (NTPFam nargs) = NTPFam (noTopPrimSubstParamss @env args nenv nargs)
noTopPrimSubstParams (UFix b) nenv (NTPFix nb) =
    NTPFix (noTopPrimSubstParams @(UVar Zero : shiftUs Zero env) b (NTPsCons NTPVar (noTopPrimShifts @Zero nenv)) nb)

-- | 'substParamsUs' preserves 'NoTopPrims'.
noTopPrimSubstParamss :: forall env. foreach (us :: List U) -> NoTopPrims env -> NoTopPrims us -> NoTopPrims (substParamsUs env us)
noTopPrimSubstParamss [] _ NTPsNil = NTPsNil
noTopPrimSubstParamss (u : us) nenv (NTPsCons nu nus) =
    NTPsCons (noTopPrimSubstParams @env u nenv nu) (noTopPrimSubstParamss @env us nenv nus)

-- | 'openU' preserves 'NoTopPrim'.
noTopPrimOpen :: forall x. foreach (w :: U) (b :: U) -> NoTopPrim w -> NoTopPrim x -> NoTopPrim b -> NoTopPrim (openU w x b)
noTopPrimOpen w b nw nx nb =
    case Is (substU (Succ Zero) (shiftU Zero w) b) of
        Is b1 -> noTopPrimSubst @x Zero b1 nx (noTopPrimSubst @(shiftU Zero w) (Succ Zero) b (noTopPrimShift @Zero nw) nb)

-- | 'shiftUN' preserves 'NoTopPrim'.
noTopPrimShiftUN :: forall c u. foreach (n :: Nat) -> NoTopPrim u -> NoTopPrim (shiftUN c n u)
noTopPrimShiftUN Zero nu = nu
noTopPrimShiftUN (Succ n) nu = noTopPrimShift @c (noTopPrimShiftUN @c n nu)

-- | 'wrapULams' preserves 'NoTopPrim'.
noTopPrimWrapULams :: forall u. foreach (n :: Nat) -> NoTopPrim u -> NoTopPrim (wrapULams n u)
noTopPrimWrapULams Zero nu = nu
noTopPrimWrapULams (Succ n) nu = NTPLam (noTopPrimWrapULams n nu)

-- | 'bulletAlts' satisfies 'NoTopPrims'.
noTopPrimBulletAlts :: foreach (ms :: List Nat) -> NoTopPrims (bulletAlts ms)
noTopPrimBulletAlts [] = NTPsNil
noTopPrimBulletAlts (_ : ms) = NTPsCons (NTPNode Refl) (noTopPrimBulletAlts ms)

-- | 'projAlts' satisfies 'NoTopPrims'.
noTopPrimProjAlts :: foreach (ms :: List Nat) (c :: Nat) (idx :: Nat) -> NoTopPrims (projAlts ms c idx)
noTopPrimProjAlts [] _ _ = NTPsNil
noTopPrimProjAlts (m : ms) Zero idx = NTPsCons (noTopPrimWrapULams @(UVar idx) m NTPVar) (noTopPrimBulletAlts ms)
noTopPrimProjAlts (_ : ms) (Succ c) idx = NTPsCons (NTPNode Refl) (noTopPrimProjAlts ms c idx)

-- | 'closeCoAltArgs' preserves 'NoTopPrim'.
noTopPrimCloseCoAltArgs ::
    forall u.
    foreach (arities :: List Nat) (m :: Nat) (c :: Nat) (plan :: List CloseCoSlot) ->
    NoTopPrim u ->
    NoTopPrims (closeCoAltArgs arities m c u plan)
noTopPrimCloseCoAltArgs _ _ _ [] _ = NTPsNil
noTopPrimCloseCoAltArgs arities m c (CCSlotFresh : rest) nu =
    NTPsCons NTPVar (noTopPrimCloseCoAltArgs @u arities m c rest nu)
noTopPrimCloseCoAltArgs arities m c (CCSlotClose tgt : rest) nu =
    NTPsCons
        ( noTopPrimCloseCoU
            tgt
            (NTPCase (noTopPrimShiftUN @(Succ Zero) m nu) (noTopPrimProjAlts arities c (lenPlan rest)))
        )
        (noTopPrimCloseCoAltArgs @u arities m c rest nu)

-- | 'closeCoCaseAlts' preserves 'NoTopPrim'.
noTopPrimCloseCoCaseAlts ::
    forall u.
    foreach (d :: Nat) (arities :: List Nat) (c :: Nat) (plans :: List (List CloseCoSlot)) ->
    NoTopPrim u ->
    NoTopPrims (closeCoCaseAlts d arities c u plans)
noTopPrimCloseCoCaseAlts _ _ _ [] _ = NTPsNil
noTopPrimCloseCoCaseAlts d arities c (plan : plans) nu =
    NTPsCons
        (noTopPrimWrapULams @(UCon (Succ d) c (closeCoAltArgs arities (lenPlan plan) c u plan)) (lenPlan plan) (NTPCon (noTopPrimCloseCoAltArgs @u arities (lenPlan plan) c plan nu)))
        (noTopPrimCloseCoCaseAlts @u d arities (Succ c) plans nu)

-- | 'eraseCloseCoU' preserves 'NoTopPrim'.
noTopPrimCloseCoU :: forall u. foreach (tgt :: CloseCoTarget) -> NoTopPrim u -> NoTopPrim (eraseCloseCoU tgt u)
noTopPrimCloseCoU (CCTDelay _ _) nu =
    NTPLam (NTPApp (NTPApp (NTPLam (noTopPrimShift @(Succ Zero) nu)) (NTPNode Refl)) NTPVar)
noTopPrimCloseCoU (CCTArr _ _ _ _ tgt) nu =
    NTPLam (noTopPrimCloseCoU @(UApp (shiftU (Succ Zero) u) (UVar (Succ Zero))) tgt (NTPApp (noTopPrimShift @(Succ Zero) nu) NTPVar))
noTopPrimCloseCoU (CCTCon d _ _ plans) nu =
    NTPCase (NTPApp (NTPLam nu) (NTPNode Refl)) (noTopPrimCloseCoCaseAlts @u d (planLengths plans) Zero plans nu)

-- | Build a 'WfCtx' from a well-formed parameter telescope 'WfKinds'.
wfKindsToWfCtx :: WfCtx sig ps -> WfKinds sig ps ks -> WfCtx sig (paramCtxAcc ps ks)
wfKindsToWfCtx wg WfKindsNil = wg
wfKindsToWfCtx wg (WfKindsCons wk _ rest) = wfKindsToWfCtx (ExtendCtx (TypeEntry wk) wg) rest

-- | Extract 'WfCtx sig (paramCtx ks)' from 'WfKinds sig [] ks'.
paramCtxWf :: foreach (ks :: List Kind) -> WfKinds sig [] ks -> WfCtx sig (paramCtx ks)
paramCtxWf _ wks = wfKindsToWfCtx EmptyCtx wks

-- | Every 'KArgs' argument against a 'WfKinds' telescope satisfies 'NoTopPrims'.
noTopPrimKArgs ::
    forall ps env.
    foreach (sig :: Sig) (g :: List Entry) (ts :: List Ty) (ks :: List Kind) ->
    WfSig sig ->
    WfCtx sig g ->
    WfKinds sig ps ks ->
    KArgs sig g ts ks env ->
    NoTopPrims (eraseTys ts)
noTopPrimKArgs _ _ [] [] _ _ WfKindsNil KArgsNil = NTPsNil
noTopPrimKArgs sig g (t : ts) (k : ks) ws wg (WfKindsCons wk _ restWks) (KArgsCons kt rest) =
    NTPsCons
        (noTopPrimTy sig g t ws wg kt (substParamsKindNotUnboxed @Zero @(tyArgs env) k (wfKindNotUnboxed wk)))
        (noTopPrimKArgs sig g ts ks ws wg restWks rest)

-- | Every promoted constructor field satisfies 'NoTopPrims'.
noTopPrimKFields ::
    forall fts env.
    foreach (sig :: Sig) (g :: List Entry) (fs :: List Ty) ->
    WfSig sig ->
    WfCtx sig g ->
    KFields sig g fs fts env ->
    NoTopPrims (eraseTys fs)
noTopPrimKFields _ _ [] _ _ KFieldsNil = NTPsNil
noTopPrimKFields sig g (f : fs) ws wg (KFieldsCons kf rest) =
    NTPsCons (noTopPrimTy sig g f ws wg kf NUKTy) (noTopPrimKFields sig g fs ws wg rest)

-- | Every constructor argument in 'conArgsUOrd' satisfies 'NoTopPrims'.
noTopPrimSlots ::
    forall em ps env.
    foreach (sig :: Sig) (g :: List Entry) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    WfSig sig ->
    WfCtx sig g ->
    WfSlots sig ps slots ->
    SlotsOkM em sig g slots xs kos es env ->
    NoTopPrims (conArgsUOrd (slotOrder slots) xs kos es)
noTopPrimSlots _ _ [] [] [] [] _ _ WfSlotsNil SlotsNil = NTPsNil
noTopPrimSlots sig g (SEx k : slots) (x : xs) kos es ws wg (WfSlotsEx wk _ wfRest) (SlotsEx kx rest) =
    case k of
        KType -> NTPsCons (noTopPrimTy sig g x ws wg kx (substParamsKindNotUnboxed @Zero @env KType NUKType)) (noTopPrimSlots sig g slots xs kos es ws wg wfRest rest)
        KUnboxed _ -> case wk of {}
        KTy _ -> NTPsCons (noTopPrimTy sig g x ws wg kx (substParamsKindNotUnboxed @Zero @env k NUKTy)) (noTopPrimSlots sig g slots xs kos es ws wg wfRest rest)
        KFun _ _ _ -> NTPsCons (noTopPrimTy sig g x ws wg kx (substParamsKindNotUnboxed @Zero @env k NUKFun)) (noTopPrimSlots sig g slots xs kos es ws wg wfRest rest)
        KCoFun _ _ _ -> NTPsCons (noTopPrimTy sig g x ws wg kx (substParamsKindNotUnboxed @Zero @env k NUKCoFun)) (noTopPrimSlots sig g slots xs kos es ws wg wfRest rest)
noTopPrimSlots sig g (SEq _ _ _ : slots) xs (_ : kos) es ws wg (WfSlotsEq _ _ _ _ _ _ _ _ wfRest) (SlotsEq _ rest) =
    NTPsCons (NTPNode Refl) (noTopPrimSlots sig g slots xs kos es ws wg wfRest rest)
noTopPrimSlots sig g (SEqR _ : slots) xs (_ : kos) es ws wg (WfSlotsEqR _ _ _ _ wfRest) (SlotsEqR _ rest) =
    NTPsCons (NTPNode Refl) (noTopPrimSlots sig g slots xs kos es ws wg wfRest rest)
noTopPrimSlots sig g (SSizeOrd _ _ _ _ : slots) xs (_ : kos) es ws wg (WfSlotsSizeOrd _ _ _ _ wfRest) (SlotsSizeOrd _ rest) =
    NTPsCons (NTPNode Refl) (noTopPrimSlots sig g slots xs kos es ws wg wfRest rest)
noTopPrimSlots sig g (SField _ _ : slots) xs kos (e : es) ws wg (WfSlotsField _ _ _ _ wfRest) (SlotsField de rest) =
    NTPsCons (noTopPrimExpr sig g e ws wg de) (noTopPrimSlots sig g slots xs kos es ws wg wfRest rest)
noTopPrimSlots sig g (SPrimField _ : slots) xs kos (e : es) ws wg (WfSlotsPrim wfRest) (SlotsPrim de rest) =
    NTPsCons (NTPLam (noTopPrimShift @Zero (noTopPrimExpr sig g e ws wg de))) (noTopPrimSlots sig g slots xs kos es ws wg wfRest rest)

-- | Every case alternative in 'AltsOkM' satisfies 'NoTopPrims'.
noTopPrimAlts ::
    forall em q cs ts r.
    foreach (sig :: Sig) (g :: List Entry) (alts :: List Expr) ->
    WfSig sig ->
    WfCtx sig g ->
    AltsOkM em sig g q alts cs ts r ->
    NoTopPrims (eraseEs alts)
noTopPrimAlts _ _ [] _ _ AltsNil = NTPsNil
noTopPrimAlts sig g (alt : alts) ws wg (AltsCons _ dalt rest) =
    NTPsCons (noTopPrimExpr sig g alt ws wg dalt) (noTopPrimAlts sig g alts ws wg rest)

-- | Every retained case alternative in 'AltsROkM' satisfies 'NoTopPrims'.
noTopPrimAltsR ::
    forall em q cs ts i d j r.
    foreach (sig :: Sig) (g :: List Entry) (alts :: List Expr) ->
    WfSig sig ->
    WfCtx sig g ->
    AltsROkM em sig g q alts cs ts i d j r ->
    NoTopPrims (eraseEs alts)
noTopPrimAltsR _ _ [] _ _ AltsRNil = NTPsNil
noTopPrimAltsR sig g (alt : alts) ws wg (AltsRCons _ _ dalt rest) =
    NTPsCons (noTopPrimExpr sig g alt ws wg dalt) (noTopPrimAltsR sig g alts ws wg rest)
noTopPrimAltsR sig g (alt : alts) ws wg (AltsRConsGadt _ _ dalt rest) =
    NTPsCons (noTopPrimExpr sig g alt ws wg dalt) (noTopPrimAltsR sig g alts ws wg rest)

-- | Every literal case branch satisfies 'NoTopPrims'.
noTopPrimLitBranches ::
    forall em ks r.
    foreach (sig :: Sig) (g :: List Entry) (arms :: List Expr) ->
    WfSig sig ->
    WfCtx sig g ->
    LitBranchesM em sig g ks arms r ->
    NoTopPrims (eraseEs arms)
noTopPrimLitBranches _ _ [] _ _ LBNil = NTPsNil
noTopPrimLitBranches sig g (arm : arms) ws wg (LBCons darm rest) =
    NTPsCons (noTopPrimExpr sig g arm ws wg darm) (noTopPrimLitBranches sig g arms ws wg rest)

-- | Extract 'WfKinds' for an ordinary type-family declaration.
wfFamKindsAt :: WfDecls sig ds -> Lookup ds f (MkFamilyDecl ks mode rules) -> WfKinds sig [] ks
wfFamKindsAt WfDeclsNil l = case l of {}
wfFamKindsAt (WfDeclsFamily wks _ _ _) LHere = wks
wfFamKindsAt (WfDeclsCons _ _ rest) (LThere l) = wfFamKindsAt rest l
wfFamKindsAt (WfDeclsCoCons _ _ rest) (LThere l) = wfFamKindsAt rest l
wfFamKindsAt (WfDeclsNew _ rest) (LThere l) = wfFamKindsAt rest l
wfFamKindsAt (WfDeclsFamily _ _ _ rest) (LThere l) = wfFamKindsAt rest l
wfFamKindsAt (WfDeclsIdxFamily _ _ _ _ _ rest) (LThere l) = wfFamKindsAt rest l

-- | Extract 'WfKinds' for an index-valued type-family declaration.
wfIdxFamKindsAt :: WfDecls sig ds -> Lookup ds f (MkIdxFamilyDecl ks res mode rules) -> WfKinds sig [] ks
wfIdxFamKindsAt WfDeclsNil l = case l of {}
wfIdxFamKindsAt (WfDeclsIdxFamily wks _ _ _ _ _) LHere = wks
wfIdxFamKindsAt (WfDeclsCons _ _ rest) (LThere l) = wfIdxFamKindsAt rest l
wfIdxFamKindsAt (WfDeclsCoCons _ _ rest) (LThere l) = wfIdxFamKindsAt rest l
wfIdxFamKindsAt (WfDeclsNew _ rest) (LThere l) = wfIdxFamKindsAt rest l
wfIdxFamKindsAt (WfDeclsFamily _ _ _ rest) (LThere l) = wfIdxFamKindsAt rest l
wfIdxFamKindsAt (WfDeclsIdxFamily _ _ _ _ _ rest) (LThere l) = wfIdxFamKindsAt rest l

-- | Every well-kinded type at a non-unboxed kind satisfies 'NoTopPrim'.
noTopPrimTy ::
    forall k.
    foreach (sig :: Sig) (g :: List Entry) (t :: Ty) ->
    WfSig sig ->
    WfCtx sig g ->
    HasKind sig g t k ->
    NotUnboxedKind k ->
    NoTopPrim (eraseTy t)
noTopPrimTy _ _ (TVar _) _ _ (KVarT _) _ = NTPVar
noTopPrimTy _ _ (TVar _) _ _ (KVarTR _) _ = NTPVar
noTopPrimTy _ _ (TVar _) _ _ (KVarR _) _ = NTPVar
noTopPrimTy _ _ (TVar _) _ _ (KVarO _) _ = NTPVar
noTopPrimTy _ _ (TPrim _) _ _ KPrim nuk = case nuk of {}
noTopPrimTy _ _ (TSolo _) _ _ (KSolo _) nuk = case nuk of {}
noTopPrimTy _ _ TMatchability _ _ KMatchability _ = NTPNode Refl
noTopPrimTy _ _ TMultiplicity _ _ KMultiplicity _ = NTPNode Refl
noTopPrimTy _ _ TMultOne _ _ KMultOne _ = NTPNode Refl
noTopPrimTy _ _ TMultMany _ _ KMultMany _ = NTPNode Refl
noTopPrimTy _ _ (TMultMul _ _) _ _ (KMultMul _ _) _ = NTPNode Refl
noTopPrimTy _ _ TSize _ _ KSize _ = NTPNode Refl
noTopPrimTy _ _ TExtSize _ _ KExtSize _ = NTPNode Refl
noTopPrimTy _ _ TSize0 _ _ KSize0 _ = NTPNode Refl
noTopPrimTy _ _ (TSizeUp _) _ _ (KSizeUp _) _ = NTPNode Refl
noTopPrimTy _ _ (TSizeMax _ _) _ _ (KSizeMax _ _) _ = NTPNode Refl
noTopPrimTy _ _ (TSizeFin _) _ _ (KSizeFin _) _ = NTPNode Refl
noTopPrimTy _ _ TSizeInfty _ _ KSizeInfty _ = NTPNode Refl
noTopPrimTy _ _ (TSizeLt _ _ _) _ _ (KSizeLt _ _) nuk = case nuk of {}
noTopPrimTy _ _ (TSizeLe _ _ _) _ _ (KSizeLe _ _) nuk = case nuk of {}
noTopPrimTy _ _ (TSizeSub _ _) _ _ (KSizeSub _ _) nuk = case nuk of {}
noTopPrimTy _ _ (TDelayed _ _ _ _) _ _ (KDelayed _ _ _) _ = NTPNode Refl
noTopPrimTy _ _ (TSizeArr _ _) _ _ (KSizeArr _ _) _ = NTPNode Refl
noTopPrimTy _ _ (TArr _ _ _ _ _) _ _ (KArr _ _ _ _) _ = NTPNode Refl
noTopPrimTy _ _ (TArr _ _ _ _ _) _ _ (KArrSolo _ _ _ _) _ = NTPNode Refl
noTopPrimTy _ _ (TArr _ _ _ _ _) _ _ (KArrPrim _ _ _) _ = NTPNode Refl
noTopPrimTy _ _ (TAll _ _ _ _) _ _ (KAll _ _ _) _ = NTPNode Refl
noTopPrimTy _ _ (TExists _ _ _) _ _ (KExists _ _) _ = NTPNode Refl
noTopPrimTy _ _ (TPi _ _ _ _ _) _ _ (KPi _ _ _ _) _ = NTPNode Refl
noTopPrimTy _ _ (TCoArr _ _ _ _ _) _ _ (KCoArr _ _ _ _ _) _ = NTPNode Refl
noTopPrimTy _ _ (TCoArrR _ _ _) _ _ (KCoArrR _ _ _) _ = NTPNode Refl
noTopPrimTy _ _ (TCon _) _ _ (KCon _) _ = NTPNode Refl
noTopPrimTy sig g (TFam _ args) ws wg (KFamily ld kargs) _ =
    case lookupVal sig ld of
        Is (MkFamilyDecl ks _ _) -> NTPFam (noTopPrimKArgs sig g args ks ws wg (wfFamKindsAt ws ld) kargs)
noTopPrimTy sig g (TFam _ args) ws wg (KIdxFamily ld kargs _) _ =
    case lookupVal sig ld of
        Is (MkIdxFamilyDecl ks _ _ _) -> NTPFam (noTopPrimKArgs sig g args ks ws wg (wfIdxFamKindsAt ws ld) kargs)
noTopPrimTy sig g (TApp f a) ws wg (KApp kf ka _) _ =
    case kindRegularity sig g f ws wg kf of
        WRKBind (WfKFun _ wk1 _ _) ->
            NTPTyApp (noTopPrimTy sig g f ws wg kf NUKFun) (noTopPrimTy sig g a ws wg ka (wfKindNotUnboxed wk1))
noTopPrimTy sig g (TCApp f _) ws wg (KCApp kf _ _) _ =
    NTPTyApp (noTopPrimTy sig g f ws wg kf NUKCoFun) (NTPNode Refl)
noTopPrimTy sig g (TCast t _) ws wg (KCast shk ht _) _ =
    let nukT = case shk of
            SHKFun -> NUKFun
            SHKCoFun -> NUKCoFun
     in noTopPrimTy sig g t ws wg ht nukT
noTopPrimTy sig g (TPro _ _ _ fs) ws wg (KPro _ _ _ _ kfs) _ =
    NTPCon (noTopPrimKFields sig g fs ws wg kfs)
noTopPrimTy sig g (THidden pkg) ws wg (KHidden _ dp) _ =
    NTPOpen (noTopPrimExpr sig (relCtx g) pkg ws (relWfCtx g wg) dp) NTPVar
noTopPrimTy sig g (TTm e) ws wg (KTm de _) _ =
    noTopPrimExpr sig (relCtx g) e ws (relWfCtx g wg) de

-- | Every well-typed expression satisfies 'NoTopPrim'.
noTopPrimExpr ::
    forall em a.
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) ->
    WfSig sig ->
    WfCtx sig g ->
    HasTypeM em sig g e a ->
    NoTopPrim (eraseE e)
noTopPrimExpr _ _ (EVar _) _ _ (TyVar _) = NTPVar
noTopPrimExpr _ _ (EVar _) _ _ (TyVarR _) = NTPVar
noTopPrimExpr _ _ (EVar _) _ _ (TyVarTR _) = NTPVar
noTopPrimExpr sig g (ETy (TFam _ args)) ws wg (TyIdxFamily ld kargs _) =
    case lookupVal sig ld of
        Is (MkIdxFamilyDecl ks _ _ _) -> NTPFam (noTopPrimKArgs sig g args ks ws wg (wfIdxFamKindsAt ws ld) kargs)
noTopPrimExpr _ _ (EMatch _) _ _ TyMatch = NTPCon NTPsNil
noTopPrimExpr _ _ EMultOne _ _ TyMultOne = NTPNode Refl
noTopPrimExpr _ _ EMultMany _ _ TyMultMany = NTPNode Refl
noTopPrimExpr _ _ (EMultMul _ _) _ _ (TyMultMul _ _) = NTPNode Refl
noTopPrimExpr _ _ ESize0 _ _ TySize0 = NTPNode Refl
noTopPrimExpr _ _ (ESizeUp _) _ _ (TySizeUp _) = NTPNode Refl
noTopPrimExpr _ _ (ESizeMax _ _) _ _ (TySizeMax _ _) = NTPNode Refl
noTopPrimExpr _ _ (ESizeFin _) _ _ (TySizeFin _) = NTPNode Refl
noTopPrimExpr _ _ ESizeInfty _ _ TySizeInfty = NTPNode Refl
noTopPrimExpr _ _ (ELit _) _ _ TyLit = NTPLit
noTopPrimExpr sig g (ELam _ _ a body) ws wg (TyLam _ ka dbody _) =
    NTPLam (noTopPrimExpr sig (ETerm a : g) body ws (ExtendCtx (TermEntry (LiftedResult ka)) wg) dbody)
noTopPrimExpr sig g (ELamR _ _ _ a body) ws wg (TyLamR _ ka _ dbody) =
    NTPLam (noTopPrimExpr sig (ERet a : g) body ws (ExtendCtx (RetEntry (LiftedResult ka)) wg) dbody)
noTopPrimExpr sig g (EApp f arg) ws wg (TyApp df da) =
    NTPApp (noTopPrimExpr sig g f ws wg df) (noTopPrimExpr sig g arg ws wg da)
noTopPrimExpr sig g (EApp f arg) ws wg (TyAppR df da) =
    NTPApp (noTopPrimExpr sig g f ws wg df) (noTopPrimExpr sig g arg ws wg da)
noTopPrimExpr sig g (ETLam _ k body) ws wg (TyTLam wk _ dbody) =
    NTPLam (noTopPrimExpr sig (EType k : g) body ws (ExtendCtx (TypeEntry wk) wg) dbody)
noTopPrimExpr sig g (ETApp f t) ws wg (TyTApp df kt) =
    case typeRegularity sig g wg f df of
        LiftedResult (KAll _ wk _) ->
            NTPApp (noTopPrimExpr sig g f ws wg df) (noTopPrimTy sig g t ws wg kt (wfKindNotUnboxed wk))
noTopPrimExpr sig g (ECoLam t1 t2 body) ws wg (TyCoLam _ _ ht1 ht2 _ dbody) =
    NTPLam (noTopPrimExpr sig (ECoer t1 t2 : g) body ws (ExtendCtx (NomEntry ht1 ht2) wg) dbody)
noTopPrimExpr sig g (ECoLamR t1 t2 body) ws wg (TyCoLamR ht1 ht2 _ dbody) =
    NTPLam (noTopPrimExpr sig (ECoerR t1 t2 : g) body ws (ExtendCtx (RepEntry ht1 ht2) wg) dbody)
noTopPrimExpr sig g (EPack _ w payload) ws wg (TyPack (KExists wk _) kw dpay) =
    NTPPack (noTopPrimTy sig g w ws wg kw (wfKindNotUnboxed wk)) (noTopPrimExpr sig g payload ws wg dpay)
noTopPrimExpr sig g (EUnpack _ (TExists _ k b) pkg _ body) ws wg (TyUnpack _ _ (KExists wk kb) dpkg dbody) =
    let npkg = noTopPrimExpr sig g pkg ws wg dpkg
        wg' = ExtendCtx (TermEntry (LiftedResult kb)) (ExtendCtx (TypeEntry wk) wg)
        nbody = noTopPrimExpr sig (ETerm b : EType k : g) body ws wg' dbody
     in NTPApp (NTPLam (noTopPrimSubst @(shiftU Zero (UOpen (eraseE pkg) (UVar (Succ Zero)))) (Succ Zero) (eraseE body) (noTopPrimShift @Zero (NTPOpen npkg NTPVar)) nbody)) (NTPOpen npkg NTPVar)
noTopPrimExpr sig g (EPrivateField _ _ cur) ws wg (TyPrivateField _ _ _ dcur _) =
    NTPOpen (noTopPrimExpr sig g cur ws wg dcur) NTPVar
noTopPrimExpr sig g (EObservedCase (TExists _ k b) orig cur _ arms) ws wg (TyObservedCase _ _ (KExists wk kb) dorig dcur _ _ _ _ dalts) =
    let norig = noTopPrimExpr sig g orig ws wg dorig
        ncur = noTopPrimExpr sig g cur ws wg dcur
        wg' = ExtendCtx (TermEntry (LiftedResult kb)) (ExtendCtx (TypeEntry wk) wg)
        narms = noTopPrimAlts sig (ETerm b : EType k : g) arms ws wg' dalts
     in NTPCase
            (NTPOpen ncur NTPVar)
            ( noTopPrimSubsts @(UOpen (eraseE orig) (UVar Zero))
                Zero
                (substUs (Succ Zero) (shiftU Zero (UOpen (eraseE cur) (UVar (Succ Zero)))) (eraseEs arms))
                (NTPOpen norig NTPVar)
                (noTopPrimSubsts @(shiftU Zero (UOpen (eraseE cur) (UVar (Succ Zero)))) (Succ Zero) (eraseEs arms) (noTopPrimShift @Zero (NTPOpen ncur NTPVar)) narms)
            )
noTopPrimExpr sig g (EObservedField _ cur _) ws wg (TyObservedField _ dcur _ _) =
    NTPOpen (noTopPrimExpr sig g cur ws wg dcur) NTPVar
noTopPrimExpr sig g (EUnpackNested (TExists _ k1 (TExists _ k2 _)) pkg _ arms) ws wg (TyUnpackNested _ _ (KExists wk1 (KExists wk2 _)) dpkg _ _ _ dalts) =
    let npkg = noTopPrimExpr sig g pkg ws wg dpkg
        wg' = ExtendCtx (TypeEntry wk2) (ExtendCtx (TypeEntry wk1) wg)
        narms = noTopPrimAlts sig (EType k2 : EType k1 : g) arms ws wg' dalts
     in NTPOpen npkg (NTPOpen NTPVar (NTPCase NTPVar (noTopPrimShifts @Zero (noTopPrimShifts @(Succ Zero) narms))))
noTopPrimExpr sig g (EUnpackCase (TExists _ k _) pkg _ arms) ws wg (TyUnpackCase _ _ (KExists wk _) dpkg _ _ _ dalts) =
    let npkg = noTopPrimExpr sig g pkg ws wg dpkg
        wg' = ExtendCtx (TypeEntry wk) wg
        narms = noTopPrimAlts sig (EType k : g) arms ws wg' dalts
     in NTPOpen npkg (NTPCase NTPVar (noTopPrimShifts @Zero narms))
noTopPrimExpr sig g (EUnpackPack _ (TExists _ k schema) w payload body) ws wg (TyUnpackPack _ _ (TyPack (KExists wk kb) kw dpay) dbody) =
    let nw = noTopPrimTy sig g w ws wg kw (wfKindNotUnboxed wk)
        npay = noTopPrimExpr sig g payload ws wg dpay
        wg' = ExtendCtx (TermEntry (LiftedResult kb)) (ExtendCtx (TypeEntry wk) wg)
        nbody = noTopPrimExpr sig (ETerm schema : EType k : g) body ws wg' dbody
     in NTPApp (NTPLam (noTopPrimSubst @(shiftU Zero (eraseTy w)) (Succ Zero) (eraseE body) (noTopPrimShift @Zero nw) nbody)) npay
noTopPrimExpr sig g (ECoApp f _) ws wg (TyCoApp df _) = NTPApp (noTopPrimExpr sig g f ws wg df) (NTPNode Refl)
noTopPrimExpr sig g (ECoAppR f _) ws wg (TyCoAppR df _) = NTPApp (noTopPrimExpr sig g f ws wg df) (NTPNode Refl)
noTopPrimExpr sig g (ECast e _) ws wg (TyCastPrim de _) = noTopPrimExpr sig g e ws wg de
noTopPrimExpr sig g (ECast e _) ws wg (TyCast de _ _) = noTopPrimExpr sig g e ws wg de
noTopPrimExpr sig g (ECast e _) ws wg (TyCastSolo de _ _) = noTopPrimExpr sig g e ws wg de
noTopPrimExpr sig g (ECastR e _) ws wg (TyCastRSolo de _ _) = noTopPrimExpr sig g e ws wg de
noTopPrimExpr sig g (ECastR e _) ws wg (TyCastRPrim de _) = noTopPrimExpr sig g e ws wg de
noTopPrimExpr sig g (ECastR e _) ws wg (TyCastR de _ _) = noTopPrimExpr sig g e ws wg de
noTopPrimExpr sig g (ESubMult e _) ws wg (TySubMult de _) = noTopPrimExpr sig g e ws wg de
noTopPrimExpr sig g (ECon _ _ _ _ xs kos es) ws wg (TyCon ld lc _ slotsOk) =
    case algConsVal sig ld of
        Is cs -> case lookupVal cs lc of
            Is (MkCon slots) -> case wfConAt (wfAlgAt ws ld) lc of
                WfCon wfSlots -> NTPCon (noTopPrimSlots sig g slots xs kos es ws wg wfSlots slotsOk)
noTopPrimExpr sig g (ECaseMatch sc _ m u) ws wg (TyCaseMatch dsc _ dm du) =
    NTPCase (noTopPrimExpr sig g sc ws wg dsc) (NTPsCons (noTopPrimExpr sig g m ws wg dm) (NTPsCons (noTopPrimExpr sig g u ws wg du) NTPsNil))
noTopPrimExpr sig g (ESolo e) ws wg (TySolo _ de) =
    NTPLam (NTPApp NTPVar (noTopPrimShift @Zero (noTopPrimExpr sig g e ws wg de)))
noTopPrimExpr sig g (ECaseSolo e arm) ws wg (TyCaseSolo _ de darm _) =
    NTPApp (noTopPrimExpr sig g e ws wg de) (noTopPrimExpr sig g arm ws wg darm)
noTopPrimExpr sig g (EIntAdd _ a b) ws wg (TyIntAdd da db) =
    NTPIntAdd (noTopPrimExpr sig g a ws wg da) (noTopPrimExpr sig g b ws wg db)
noTopPrimExpr sig g (ECaseLit sc _ _ arms def) ws wg (TyCaseLit dsc _ _ darms ddef) =
    case typeOfD sig g sc dsc of
        Is tp -> case tp of
            TPrim _ ->
                NTPCaseLit
                    (noTopPrimExpr sig g sc ws wg dsc)
                    (noTopPrimLitBranches sig (ETerm tp : g) arms ws (ExtendCtx (TermEntry PrimitiveResult) wg) darms)
                    (noTopPrimExpr sig (ETerm tp : g) def ws (ExtendCtx (TermEntry PrimitiveResult) wg) ddef)
noTopPrimExpr sig g (ECase _ sc _ alts) ws wg (TyCase _ dsc _ _ _ dalts) =
    NTPCase (noTopPrimExpr sig g sc ws wg dsc) (noTopPrimAlts sig g alts ws wg dalts)
noTopPrimExpr sig g (ECaseR _ _ sc _ _ alts) ws wg (TyCaseR _ dsc _ _ _ _ _ dalts) =
    NTPCaseR (noTopPrimExpr sig g sc ws wg dsc) (noTopPrimAltsR sig g alts ws wg dalts)
noTopPrimExpr sig g (ELet _ a rhs body) ws wg (TyLet _ ka da db _ _) =
    NTPApp (NTPLam (noTopPrimExpr sig (ETerm a : g) body ws (ExtendCtx (TermEntry (LiftedResult ka)) wg) db)) (noTopPrimExpr sig g rhs ws wg da)
noTopPrimExpr sig g (EFix a b) ws wg (TyFix ka db) =
    NTPFix (noTopPrimExpr sig (ETerm a : g) b ws (ExtendCtx (TermEntry (LiftedResult ka)) wg) db)
noTopPrimExpr _ _ (EAbsurd _ _) _ _ (TyAbsurd _ _ _) = NTPNode Refl
noTopPrimExpr sig g (ESizeOrdLam p b) ws wg (TySizeOrdLam isp hp _ _ db) =
    NTPLam (noTopPrimExpr sig (ESizeOrd p : g) b ws (ExtendCtx (SizeOrdEntry isp hp) wg) db)
noTopPrimExpr sig g (ESizeSubLam a b body) ws wg (TySizeSubLam ha hb _ _ db) =
    NTPLam (noTopPrimExpr sig (ESizeSub a b : g) body ws (ExtendCtx (SizeSubEntry ha hb) wg) db)
noTopPrimExpr sig g (ESizeOrdApp f _) ws wg (TySizeOrdApp df _) = NTPApp (noTopPrimExpr sig g f ws wg df) (NTPNode Refl)
noTopPrimExpr sig g (ESizeSubApp f _) ws wg (TySizeSubApp df _) = NTPApp (noTopPrimExpr sig g f ws wg df) (NTPNode Refl)
noTopPrimExpr sig g (EDelay _ _ _ body) ws wg (TyDelay _ _ _ dbody) = noTopPrimExpr sig g body ws wg dbody
noTopPrimExpr sig g (EForce j _ d) ws wg (TyForce dd kj _) =
    NTPApp (NTPApp (noTopPrimExpr sig g d ws wg dd) (noTopPrimTy sig g j ws wg kj NUKTy)) (NTPNode Refl)
noTopPrimExpr sig g (ECoerceSize e _) ws wg (TyCoerceSize de _) = noTopPrimExpr sig g e ws wg de
noTopPrimExpr sig g (ECloseCo tgt body) ws wg (TyCloseCo _ dbody) =
    noTopPrimCloseCoU tgt (noTopPrimExpr sig (EType (KTy TSize) : g) body ws (ExtendCtx (TypeEntry (WfKTy KSize)) wg) dbody)

-- | Extract 'NoTopPrims' for every argument of a curried type-constructor spine.
uConSpineAccNoTopPrim ::
    forall d args.
    foreach (u :: U) (acc :: List U) ->
    NoTopPrim u ->
    NoTopPrims acc ->
    uConSpineAcc u acc :~: IsUConSpine d args ->
    NoTopPrims args
uConSpineAccNoTopPrim (UNode Zero _ []) _ _ nacc Refl = nacc
uConSpineAccNoTopPrim (UTyApp f a) acc (NTPTyApp nf na) nacc eq =
    uConSpineAccNoTopPrim f (a : acc) nf (NTPsCons na nacc) eq
uConSpineAccNoTopPrim (UNode Zero _ (_ : _)) _ _ _ eq = case eq of {}
uConSpineAccNoTopPrim (UNode (Succ _) _ _) _ _ _ eq = case eq of {}
uConSpineAccNoTopPrim (UVisibility _) _ _ _ eq = case eq of {}
uConSpineAccNoTopPrim (ULit _) _ _ _ eq = case eq of {}
uConSpineAccNoTopPrim (UVar _) _ _ _ eq = case eq of {}
uConSpineAccNoTopPrim (ULam _) _ _ _ eq = case eq of {}
uConSpineAccNoTopPrim (UIntAdd _ _ _) _ _ _ eq = case eq of {}
uConSpineAccNoTopPrim (UApp _ _) _ _ _ eq = case eq of {}
uConSpineAccNoTopPrim (UPack _ _) _ _ _ eq = case eq of {}
uConSpineAccNoTopPrim (UOpen _ _) _ _ _ eq = case eq of {}
uConSpineAccNoTopPrim (UCon _ _ _) _ _ _ eq = case eq of {}
uConSpineAccNoTopPrim (UBind _) _ _ _ eq = case eq of {}
uConSpineAccNoTopPrim (UNom _) _ _ _ eq = case eq of {}
uConSpineAccNoTopPrim (UCase _ _) _ _ _ eq = case eq of {}
uConSpineAccNoTopPrim (UCaseLit _ _ _ _) _ _ _ eq = case eq of {}
uConSpineAccNoTopPrim (UCaseR _ _) _ _ _ eq = case eq of {}
uConSpineAccNoTopPrim (UFam _ _) _ _ _ eq = case eq of {}
uConSpineAccNoTopPrim (UFix _) _ _ _ eq = case eq of {}

-- | Every pattern capture in 'MatchU' preserves 'NoTopPrim'.
matchUNoTopPrim ::
    forall suf env.
    foreach (p :: FamilyPat) (u :: U) ->
    NoTopPrim u ->
    NoTopPrims suf ->
    MatchU p u suf env ->
    NoTopPrims env
matchUNoTopPrim Capture _ nu nsuf MatchCapture = NTPsCons nu nsuf
matchUNoTopPrim (Repeat _) _ _ nsuf MatchRepeat = nsuf
matchUNoTopPrim (Constructor _ ps) u nu nsuf (MatchCon (Is args) eq ms) =
    matchesUNoTopPrim ps args (uConSpineAccNoTopPrim u [] nu NTPsNil eq) nsuf ms
matchUNoTopPrim (Promoted _ _ _ ps) (UCon _ _ args) (NTPCon nargs) nsuf (MatchPromoted ms) =
    matchesUNoTopPrim ps args nargs nsuf ms
matchUNoTopPrim (PromotedGadt _ _ _ ss) (UCon _ _ args) (NTPCon nargs) nsuf (MatchPromotedGadt ms) =
    matchGadtSlotsUNoTopPrim ss args nargs nsuf ms

-- | List lifting of 'matchUNoTopPrim'.
matchesUNoTopPrim ::
    forall suf env.
    foreach (ps :: List FamilyPat) (us :: List U) ->
    NoTopPrims us ->
    NoTopPrims suf ->
    MatchesU ps us suf env ->
    NoTopPrims env
matchesUNoTopPrim [] [] NTPsNil nsuf MatchNil = nsuf
matchesUNoTopPrim (p : ps) (u : us) (NTPsCons nu nus) nsuf (MatchCons _ m ms) =
    matchesUNoTopPrim ps us nus (matchUNoTopPrim p u nu nsuf m) ms

-- | Promoted GADT slot lifting of 'matchUNoTopPrim'.
matchGadtSlotsUNoTopPrim ::
    forall suf env.
    foreach (ss :: List GadtSlotPat) (us :: List U) ->
    NoTopPrims us ->
    NoTopPrims suf ->
    MatchGadtSlotsU ss us suf env ->
    NoTopPrims env
matchGadtSlotsUNoTopPrim [] [] NTPsNil nsuf MatchGadtNil = nsuf
matchGadtSlotsUNoTopPrim (GSlotEx _ p : ss) (u : us) (NTPsCons nu nus) nsuf (MatchGadtEx _ m ms) =
    matchGadtSlotsUNoTopPrim ss us nus (matchUNoTopPrim p u nu nsuf m) ms
matchGadtSlotsUNoTopPrim (GSlotEq _ : ss) (_ : us) (NTPsCons _ nus) nsuf (MatchGadtEq ms) =
    matchGadtSlotsUNoTopPrim ss us nus nsuf ms
matchGadtSlotsUNoTopPrim (GSlotField p : ss) (u : us) (NTPsCons nu nus) nsuf (MatchGadtField _ m ms) =
    matchGadtSlotsUNoTopPrim ss us nus (matchUNoTopPrim p u nu nsuf m) ms

-- | 'OrderedMatch' over well-formed ordinary family rules produces 'NoTopPrim' RHS and captures.
orderedMatchFamNoTopPrim ::
    forall ks rhs env.
    foreach (sig :: Sig) (rules :: List FamilyRule) (args :: List U) ->
    WfSig sig ->
    WfFamilyRules sig ks rules ->
    NoTopPrims args ->
    OrderedMatch rules args rhs env ->
    NoTopPrim (substParamsU env (eraseTy rhs))
orderedMatchFamNoTopPrim _ [] _ _ WfRulesNil _ om = case om of {}
orderedMatchFamNoTopPrim sig (MkFamilyRule binds ps rhs : _) args ws (WfRulesCons wb _ _ hrhs _ _) nargs (MatchHere ms) =
    noTopPrimSubstParams @env
        (eraseTy rhs)
        (matchesUNoTopPrim ps args nargs NTPsNil ms)
        (noTopPrimTy sig (paramCtx binds) rhs ws (paramCtxWf binds wb) hrhs NUKType)
orderedMatchFamNoTopPrim sig (_ : rs) args ws (WfRulesCons _ _ _ _ _ rest) nargs (SkipMiss _ om) =
    orderedMatchFamNoTopPrim sig rs args ws rest nargs om

-- | 'OrderedMatch' over well-formed index-valued family rules produces 'NoTopPrim' RHS and captures.
orderedMatchIdxFamNoTopPrim ::
    forall ks res rhs env.
    foreach (sig :: Sig) (rules :: List FamilyRule) (args :: List U) ->
    WfSig sig ->
    WfIdxFamilyRules sig ks res rules ->
    NoTopPrims args ->
    OrderedMatch rules args rhs env ->
    NoTopPrim (substParamsU env (eraseTy rhs))
orderedMatchIdxFamNoTopPrim _ [] _ _ WfIdxRulesNil _ om = case om of {}
orderedMatchIdxFamNoTopPrim sig (MkFamilyRule binds ps rhs : _) args ws (WfIdxRulesCons wb _ _ hrhs _ _) nargs (MatchHere ms) =
    noTopPrimSubstParams @env
        (eraseTy rhs)
        (matchesUNoTopPrim ps args nargs NTPsNil ms)
        (noTopPrimTy sig (paramCtx binds) rhs ws (paramCtxWf binds wb) hrhs NUKTy)
orderedMatchIdxFamNoTopPrim sig (_ : rs) args ws (WfIdxRulesCons _ _ _ _ _ rest) nargs (SkipMiss _ om) =
    orderedMatchIdxFamNoTopPrim sig rs args ws rest nargs om

-- | Dispatch 'OrderedMatch' across the signature declarations of 'WfDecls'.
familyRulesNoTopPrim ::
    forall rhs env.
    foreach (sig :: Sig) (ds :: Sig) (f :: Nat) (args :: List U) ->
    WfSig sig ->
    WfDecls sig ds ->
    NoTopPrims args ->
    OrderedMatch (familyRules ds f) args rhs env ->
    NoTopPrim (substParamsU env (eraseTy rhs))
familyRulesNoTopPrim _ [] _ _ _ WfDeclsNil _ om = case om of {}
familyRulesNoTopPrim _ (_ : _) Zero _ _ (WfDeclsCons _ _ _) _ om = case om of {}
familyRulesNoTopPrim _ (_ : _) Zero _ _ (WfDeclsCoCons _ _ _) _ om = case om of {}
familyRulesNoTopPrim _ (_ : _) Zero _ _ (WfDeclsNew _ _) _ om = case om of {}
familyRulesNoTopPrim sig (MkFamilyDecl _ mode rules : _) Zero args ws (WfDeclsFamily _ _ wr _) nargs om =
    case mode of
        RegisteredNeutral _ -> case om of {}
        OpenEquations -> orderedMatchFamNoTopPrim sig rules args ws wr nargs om
        ClosedEquations -> orderedMatchFamNoTopPrim sig rules args ws wr nargs om
familyRulesNoTopPrim sig (MkIdxFamilyDecl _ _ mode rules : _) Zero args ws (WfDeclsIdxFamily _ _ _ _ wr _) nargs om =
    case mode of
        RegisteredNeutral _ -> case om of {}
        OpenEquations -> orderedMatchIdxFamNoTopPrim sig rules args ws wr nargs om
        ClosedEquations -> orderedMatchIdxFamNoTopPrim sig rules args ws wr nargs om
familyRulesNoTopPrim sig (_ : ds) (Succ f) args ws (WfDeclsCons _ _ rest) nargs om =
    familyRulesNoTopPrim sig ds f args ws rest nargs om
familyRulesNoTopPrim sig (_ : ds) (Succ f) args ws (WfDeclsCoCons _ _ rest) nargs om =
    familyRulesNoTopPrim sig ds f args ws rest nargs om
familyRulesNoTopPrim sig (_ : ds) (Succ f) args ws (WfDeclsNew _ rest) nargs om =
    familyRulesNoTopPrim sig ds f args ws rest nargs om
familyRulesNoTopPrim sig (_ : ds) (Succ f) args ws (WfDeclsFamily _ _ _ rest) nargs om =
    familyRulesNoTopPrim sig ds f args ws rest nargs om
familyRulesNoTopPrim sig (_ : ds) (Succ f) args ws (WfDeclsIdxFamily _ _ _ _ _ rest) nargs om =
    familyRulesNoTopPrim sig ds f args ws rest nargs om

-- | Nominal parallel reduction 'ParNom' preserves 'NoTopPrim'.
parNomNoTopPrim ::
    forall v.
    foreach (sig :: Sig) (u :: U) ->
    WfSig sig ->
    NoTopPrim u ->
    ParNom sig u v ->
    NoTopPrim v
parNomNoTopPrim _ _ _ NTPVis PNVisibility = NTPVis
parNomNoTopPrim _ _ _ NTPLit PNLit = NTPLit
parNomNoTopPrim _ _ _ NTPVar PNVar = NTPVar
parNomNoTopPrim sig (ULam b) ws (NTPLam nb) (PNLam pb) =
    NTPLam (parNomNoTopPrim sig b ws nb pb)
parNomNoTopPrim sig (UApp f a) ws (NTPApp nf na) (PNApp pf pa) =
    NTPApp (parNomNoTopPrim sig f ws nf pf) (parNomNoTopPrim sig a ws na pa)
parNomNoTopPrim sig (UApp (ULam b) a) ws (NTPApp (NTPLam nb) na) (PNBeta pb pa) =
    case parNomTarget b pb of
        Is b' -> case parNomTarget a pa of
            Is a' -> noTopPrimSubst @a' Zero b' (parNomNoTopPrim sig a ws na pa) (parNomNoTopPrim sig b ws nb pb)
parNomNoTopPrim sig (UPack w x) ws (NTPPack nw nx) (PNPack pw px) =
    NTPPack (parNomNoTopPrim sig w ws nw pw) (parNomNoTopPrim sig x ws nx px)
parNomNoTopPrim sig (UOpen p b) ws (NTPOpen np nb) (PNOpen pp pb) =
    NTPOpen (parNomNoTopPrim sig p ws np pp) (parNomNoTopPrim sig b ws nb pb)
parNomNoTopPrim sig (UOpen (UPack w x) b) ws (NTPOpen (NTPPack nw nx) nb) (PNUnpack pw px pb) =
    case parNomTarget w pw of
        Is w' -> case parNomTarget b pb of
            Is b' -> noTopPrimOpen w' b' (parNomNoTopPrim sig w ws nw pw) (parNomNoTopPrim sig x ws nx px) (parNomNoTopPrim sig b ws nb pb)
parNomNoTopPrim sig (UCon _ _ as) ws (NTPCon nas) (PNCon pas) =
    NTPCon (parsNomNoTopPrim sig as ws nas pas)
parNomNoTopPrim _ (UNode _ _ _) _ (NTPNode eq) (PNNode _) = NTPNode eq
parNomNoTopPrim sig (UTyApp f a) ws (NTPTyApp nf na) (PNTyApp pf pa) =
    NTPTyApp (parNomNoTopPrim sig f ws nf pf) (parNomNoTopPrim sig a ws na pa)
parNomNoTopPrim _ (UBind _) _ NTPBind (PNBind _) = NTPBind
parNomNoTopPrim _ (UNom _) _ NTPNom (PNNom _) = NTPNom
parNomNoTopPrim sig (UCase s alts) ws (NTPCase ns nalts) (PNCase ps palts) =
    NTPCase (parNomNoTopPrim sig s ws ns ps) (parsNomNoTopPrim sig alts ws nalts palts)
parNomNoTopPrim sig (UCase (UCon _ i as) alts) ws (NTPCase (NTPCon nas) nalts) (PNMatch pas palts) =
    noTopPrimApply (noTopPrimNth i (parsNomNoTopPrim sig alts ws nalts palts)) (parsNomNoTopPrim sig as ws nas pas)
parNomNoTopPrim sig (UIntAdd _ a b) ws (NTPIntAdd na nb) (PNIntAdd pa pb) =
    NTPIntAdd (parNomNoTopPrim sig a ws na pa) (parNomNoTopPrim sig b ws nb pb)
parNomNoTopPrim _ (UIntAdd _ _ _) _ _ PNIntAddValues = NTPLit
parNomNoTopPrim sig (UCaseLit s _ arms def) ws (NTPCaseLit ns narms ndef) (PNCaseLit ps parms pdef) =
    NTPCaseLit (parNomNoTopPrim sig s ws ns ps) (parsNomNoTopPrim sig arms ws narms parms) (parNomNoTopPrim sig def ws ndef pdef)
parNomNoTopPrim sig (UCaseLit (ULit l) keys arms def) ws (NTPCaseLit _ narms ndef) (PNMatchLit parms pdef) =
    case parNomTargets arms parms of
        Is arms' -> case parNomTarget def pdef of
            Is def' ->
                noTopPrimSubst @(ULit l)
                    Zero
                    (branchAt (findLit l keys) arms' def')
                    NTPLit
                    (noTopPrimBranchAt (findLit l keys) (parsNomNoTopPrim sig arms ws narms parms) (parNomNoTopPrim sig def ws ndef pdef))
parNomNoTopPrim sig (UCaseR s alts) ws (NTPCaseR ns nalts) (PNCaseR ps palts) =
    NTPCaseR (parNomNoTopPrim sig s ws ns ps) (parsNomNoTopPrim sig alts ws nalts palts)
parNomNoTopPrim sig (UCaseR (UCon _ i as) alts) ws (NTPCaseR (NTPCon nas) nalts) (PNMatchR pas palts) =
    NTPApp
        (noTopPrimApply (noTopPrimNth i (parsNomNoTopPrim sig alts ws nalts palts)) (parsNomNoTopPrim sig as ws nas pas))
        (NTPNode Refl)
parNomNoTopPrim sig (UFam _ args) ws (NTPFam nargs) (PNFamily pargs) =
    NTPFam (parsNomNoTopPrim sig args ws nargs pargs)
parNomNoTopPrim sig (UFam f args) ws (NTPFam nargs) (PNFamilyBeta _ _ _ _ pargs om2) =
    case parNomTargets args pargs of
        Is args2 -> familyRulesNoTopPrim sig sig f args2 ws ws (parsNomNoTopPrim sig args ws nargs pargs) om2
parNomNoTopPrim sig (UFix b) ws (NTPFix nb) (PNFix pb) =
    NTPFix (parNomNoTopPrim sig b ws nb pb)
parNomNoTopPrim sig (UFix b) ws (NTPFix nb) (PNUnroll pb) =
    case parNomTarget b pb of
        Is b' ->
            let nb' = parNomNoTopPrim sig b ws nb pb
             in noTopPrimSubst @(UFix b') Zero b' (NTPFix nb') nb'

-- | List lifting of 'parNomNoTopPrim'.
parsNomNoTopPrim ::
    forall vs.
    foreach (sig :: Sig) (us :: List U) ->
    WfSig sig ->
    NoTopPrims us ->
    ParsNom sig us vs ->
    NoTopPrims vs
parsNomNoTopPrim _ [] _ NTPsNil PNNil = NTPsNil
parsNomNoTopPrim sig (u : us) ws (NTPsCons nu nus) (PNCons pu pus) =
    NTPsCons (parNomNoTopPrim sig u ws nu pu) (parsNomNoTopPrim sig us ws nus pus)

-- | Multi-step nominal parallel reduction preserves 'NoTopPrim'.
parNomStarNoTopPrim ::
    forall v.
    foreach (sig :: Sig) (u :: U) ->
    WfSig sig ->
    NoTopPrim u ->
    ParNomStar sig u v ->
    NoTopPrim v
parNomStarNoTopPrim _ _ _ nu StarRefl = nu
parNomStarNoTopPrim sig u ws nu (StarStep p rest) =
    case parNomTarget u p of
        Is mid -> parNomStarNoTopPrim sig mid ws (parNomNoTopPrim sig u ws nu p) rest

-- | A nullary 'UNode' reduces only to itself under 'ParNomStar'.
nodeStarEmpty :: ParNomStar sig (UNode t d []) v -> v :~: UNode t d []
nodeStarEmpty StarRefl = Refl
nodeStarEmpty (StarStep (PNNode PNNil) rest) = nodeStarEmpty rest

-- | No term satisfying 'NoTopPrim' can nominally join a primitive type 'TPrim p'.
noTopPrimNotPrim ::
    foreach (sig :: Sig) (p :: PrimTy) (u :: U) ->
    WfSig sig ->
    NoTopPrim u ->
    JoinNom sig u (eraseTy (TPrim p)) ->
    r
noTopPrimNotPrim sig _ u ws nu (MkJoin s1 s2) =
    case nodeStarEmpty s2 of
        Refl -> case parNomStarNoTopPrim sig u ws nu s1 of
            NTPNode eq -> case eq of {}

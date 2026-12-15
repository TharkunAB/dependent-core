{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns -Werror=unused-imports #-}

{- | Type constant kinds shape (Lemma C.60), kind joinability for nominal
coercions (Lemma C.62 part 2), and role-soundness proofs for dependent fields
('RSField') and type-level expression annotations and representational casts
('RoleExpr', 'RoleRCo').

See Note [Type constant kinds shape (Lemma C.60)] and
Note [Dependent field roles and C.62 part 2].
-}
module DHCore.Dep.AppendixC.KindComplete (
    -- * Lemma C.60: type constant kinds shape
    appendKinds (..),
    TConSpineKind (..),
    tConSpineKindShape,
    declKindJoinNom,
    declArgKindJoinNom,

    -- * Non-hidden higher-kind joinability
    NoHiddenSpine (..),
    rigidToNoHidden,
    joinNomHigherKind,

    -- * Lemma C.62 part 2: kind joinability on the sound fragment
    KindCompleteCo (..),
    KindCompleteKCo (..),
    completeCoKindDevoid,
    completeCoKind,
    completeAppLKind,
    completeAppRKind,
    completeDelayedFnKind,

    -- * Dependent field role soundness (Box rejects [RRep] under strengthened RSField)
    c62UnitVal (..),
    c62BoxSig (..),
    c62BoxRT (..),
    c62BoxWfSig,
    c62BoxRolesSig,
    c62BoxRepUnsound,
    c62BoxLeastRoles,
    c62BoxUnitRCo (..),
    c62BoxUnitFieldCoTerm (..),
    c62BoxUnitFieldCo,
    c62BoxUnitKind,

    -- * Expression annotation and cast role soundness (LamBox and CastRBox reject [RPhant]/[RRep])
    c62LamBoxSig (..),
    c62LamBoxRT (..),
    c62LamBoxWfSig,
    c62LamBoxRolesSig,
    c62LamBoxPhantUnsound,
    c62LamBoxRepUnsound,
    c62LamBoxLeastRoles,
    c62CastRBoxExpr (..),
    c62CastRBoxSig (..),
    c62CastRBoxRT (..),
    c62CastRBoxWfSig,
    c62CastRBoxRolesSig,
    c62CastRBoxPhantUnsound,
    c62CastRBoxRepUnsound,
    c62CastRBoxLeastRoles,
) where

import DHCore.Dep.AlmostDevoid (DevoidCo (..), DevoidCos (..), DevoidKCo (..), devoidUnion)
import DHCore.Dep.AppendixC.ContextLemmas (relIdem)
import DHCore.Dep.AppendixC.Determinacy (CoEndsEq (..), coUnique, kcoUnique, kindUnique, rcoUnique, tyUnique)
import DHCore.Dep.AppendixC.Regularity (CoEndKinds (..), KCoEndWfs (..), coRegularity, kcoRegularity, patternKArgsImage, rcoRegularity)
import DHCore.Dep.Complete (
    completeKCo,
    completeKCoDevoid,
    completeNDevoid,
    completeRDevoid,
    sizeSortTagInj,
 )
import DHCore.Dep.Context (
    AllAlmostDevoid,
    AllAlmostDevoidK,
    DelayedParts (..),
    Is (..),
    Is2 (..),
    NoCoer (..),
    coEnds,
    coEndsArgs,
    coerMask (..),
    delayedParts,
    devoidLookup,
    isConSpineVal,
    kcoEnds,
    kindOfD,
    noCoerDevoid,
    rcoEnds,
    tConSpineSound,
    typeOfD,
 )
import DHCore.Dep.Erase (
    eraseAdjustAllBody,
    eraseInstCo,
    eraseInstKind,
    eraseInstKindCo,
    eraseInstTm,
    eraseKind (..),
    eraseRevTys,
    eraseShiftTy,
    eraseSubstParams,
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
    primTypeTag (..),
    retClass (..),
    revUs (..),
    substSelfShiftU,
 )
import DHCore.Dep.EraseCoerFree (CoerAt (..), coerUnusedKind)
import DHCore.Dep.Family.Equation (FamilyRule (..), executableRules (..), nextVar (..), patternArgs (..))
import DHCore.Dep.Family.Pattern (FamilyMode (..), FamilyPat (..))
import DHCore.Dep.Fresh (FreshTy (..))
import DHCore.Dep.Indexed qualified as I
import DHCore.Dep.Indexed.Fixed (fixedBoundTy, fixedTys, recoverTy)
import DHCore.Dep.LocalContext (WfCtx (..), WfEntry (..))
import DHCore.Dep.Meta (kindedCanon, reflectKind, unreflectTyping)
import DHCore.Dep.Par (
    ConAppJoinNom (..),
    ConJoinNom (..),
    JoinArgsNom,
    JoinNom,
    NodeJoinNom (..),
    NodeJoinRepSucc (..),
    ParNom (..),
    ParNomStar,
    TyAppJoinNom (..),
    bindJoinNom,
    conAppJoinNom,
    conJoinNom,
    joinArgsNomRev,
    joinNomBind,
    joinNomNode,
    joinNomNom,
    joinNomRefl,
    joinNomShift,
    joinNomSubst,
    joinNomSubst2,
    joinNomSubstParamsU,
    joinNomSym,
    joinNomTrans,
    nodeJoinNom,
    nodeJoinRepSucc,
    nomJoinFromRep,
    nomJoinNom,
    tyAppJoinNom,
    tyAppNotNodeNom,
 )
import DHCore.Dep.Params qualified as Params
import DHCore.Dep.Preserve (AppChain (..), EnvOkM (..), SplitAppKind (..), kargsToEnvOk, paramsKTyKind, paramsKind, splitAppKind)
import DHCore.Dep.Prim (PrimTy (..), primRep (..))
import DHCore.Dep.Regularity (schemaResult)
import DHCore.Dep.Rel (relWkCo, relWkKArgs, relWkKCo, relWkKind, relWkWfKind)
import DHCore.Dep.Retained (
    FunView (..),
    RetFunView (..),
    SameRetVis (..),
    lowerFresh,
    mkRetFun (..),
    retFunView,
 )
import DHCore.Dep.Roles (LeastRoles (..), ListLE (..), RoleLe (..))
import DHCore.Dep.Sig (
    AlgDecl (..),
    AlgEq (..),
    Con (..),
    Decl (..),
    Eqn (..),
    Lookup (..),
    LookupAlg (..),
    Role (..),
    RoleTable,
    Sig,
    Slot (..),
    fieldsOfUnique,
    lookupAlgUnique,
    lookupUnique,
    lookupVal,
 )
import DHCore.Dep.Step (Eq2 (..))
import DHCore.Dep.Subst (
    HitM (..),
    SubstAtM (..),
    adjustCoLamBodyTy,
    adjustLamBodyTyFresh,
    adjustLamRBodyTy,
    adjustTLamBodyTy,
    kindSubst,
 )
import DHCore.Dep.Syntax (
    Arg (..),
    Co (..),
    ConSpine (..),
    Expr (..),
    KCo (..),
    Kind (..),
    MatchFlag (..),
    RArg (..),
    RCo (..),
    RetVis (..),
    TermMode (..),
    Ty (..),
    adjustAllBody (..),
    applyArgs (..),
    applyTyArgs (..),
    instCo (..),
    instTm (..),
    lowerTy (..),
    revAppendTys (..),
    revTys (..),
    shiftArgs (..),
    shiftCo (..),
    shiftTy (..),
    substParams (..),
    substParamsArgsD (..),
    substParamsD (..),
    substParamsKind (..),
    substParamsList (..),
    substParamsListD (..),
    tConApp (..),
    tConSpine (..),
    termModeTag (..),
    tyArgs (..),
    typeRepl (..),
    unitBody (..),
    unreflect (..),
    unreflects (..),
 )
import DHCore.Dep.Typing (
    CoArgs (..),
    CoHas (..),
    Entry (..),
    EvalMode (..),
    FieldsOf (..),
    HasKind (..),
    HasTypeM (..),
    KArgs (..),
    KCoHas (..),
    KFields (..),
    LookupEntry (..),
    RCoArgs (..),
    RCoHas (..),
    RigidHead (..),
    RoleArgs (..),
    RoleCons (..),
    RoleExpr (..),
    RoleExprs (..),
    RoleGe (..),
    RoleKind (..),
    RoleKinds (..),
    RoleRArgs (..),
    RoleRCo (..),
    RoleSlots (..),
    RoleTy (..),
    RoleTys (..),
    RolesOk (..),
    RolesSig,
    RuntimeType (..),
    SlotAt (..),
    SlotsOkM (..),
    TypeRetKind (..),
    WfCon (..),
    WfCons (..),
    WfDecls (..),
    WfFamilyRules (..),
    WfIdxFamilyRules (..),
    WfKind (..),
    WfKinds (..),
    WfNew (..),
    WfSig,
    WfSlots (..),
    declKind (..),
    declParams (..),
    lenCtx (..),
    paramCtx (..),
    relCtx (..),
    rigidDecl,
 )
import DHCore.Dep.Untyped (
    U (..),
    VisibilityClass (..),
    nthU (..),
    shiftU (..),
    substShiftU,
    substU (..),
 )
import Data.Fin.Dependent (Fin (..))
import Data.Kind (Type)
import Data.List.Dependent.All (All2 (..))
import Data.Nat.Dependent (LE (..), Nat (..))
import Data.Relation.Rewriting.Dependent (Join (..), Star (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Type constant kinds shape (Lemma C.60)]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Lemma C.60 of Eisenberg's thesis characterizes the kind of a bare or
partially applied rigid type constructor @tConApp d ts@. Given
@Lookup sig d decl@ with @rigidDecl decl ~ True@ and
@HasKind sig g (tConApp d ts) k@, 'tConSpineKindShape' splits the parameter
telescope @declParams decl@ into a prefix @pref@ matched by
@KArgs sig g ts pref []@ and a remaining suffix @rem@ such that
@k :~: substParamsKind (revTys ts) (declKind rem)@.

Two corollaries follow directly from 'tConSpineKindShape' and
'joinNomSubstParamsU':

  1. 'declKindJoinNom': two spines @tConApp d ts1@ and @tConApp d ts2@ with
     nominally joinable arguments have nominally joinable kinds.
  2. 'declArgKindJoinNom': corresponding arguments @ts1[i]@ and @ts2[i]@ of
     two nominally joinable spines have nominally joinable kinds.
-}

{- Note [Dependent field roles and C.62 part 2]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Unrestricted Lemma C.62 part 2 asserts that in a coercion-free context
@NoCoer g@, any nominal coercion @CoHas sig g co t1 t2@ between
@HasKind sig g t1 k1@ and @HasKind sig g t2 k2@ implies
@JoinNom sig (eraseKind k1) (eraseKind k2)@.

This module proves Lemma C.62 part 2 ('completeCoKindDevoid' and
'completeCoKind') across the sound nominal fragment 'KindCompleteCo' (all
pure nominal constructors, 'CCon', 'CNthCon' via C.60, 'CNthPro', 'CApp',
'CAppE', 'CCApp', rigid and non-hidden 'CAppL'/'CAppR', 'CCall',
'CGRefl', 'CGReflFun', 'CLam', 'CLamR', 'CTLam', 'CCoLam', 'CFix', 'CLet',
'CAbsurd', size formers, and non-hidden 'CDelayedFn').

Both role-soundness prerequisites discovered by closed counterexamples to
unrestricted C.62 part 2 are now closed, matching GHC's role inference:

  1. Strengthened 'RSField' ('fieldSlotRole' in "DHCore.Dep.Typing")
     demands 'RNom' on any constructor field whose binder occurs free in a
     later slot. The dependent-field signature 'c62BoxSig' now rejects
     @[RRep]@ ('c62BoxRepUnsound') and receives least role @[RNom]@
     ('c62BoxLeastRoles').
  2. Strengthened 'RoleExpr' (with 'RoleRCo', 'RoleRArgs', 'RoleSubMultCo',
     'RoleSizeSubEv', and 'RoleCloseCoTarget') demands 'RNom' on every
     type, kind, representational cast, sub-multiplicity, size-subtyping,
     and continuity annotation inside type-level expressions. Both
     'c62LamBoxSig' (lambda domain annotation) and 'c62CastRBoxSig'
     (representational phantom cast @RCoCon Phant [RAPhant Unit a]@) now
     reject @[RPhant]@ and @[RRep]@ ('c62LamBoxPhantUnsound',
     'c62LamBoxRepUnsound', 'c62CastRBoxPhantUnsound',
     'c62CastRBoxRepUnsound') and receive least role @[RNom]@
     ('c62LamBoxLeastRoles', 'c62CastRBoxLeastRoles').

Only one syntax-level prerequisite remains for Stage 11c-4 Part 2 (adding
irreducible @KCoKind :: CoHas co t1 t2 -> KCoHas (KCoKind co) k1 k2@):
recording endpoint kinds on 'TCoArr' (so representational unfolding preserves
endpoint kinds across 'CCoArrL'/'CCoArrR'), together with proving 'CFieldR'
kind joinability over the strengthened 'RoleSlots'/'RoleExpr' judgments.
-}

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

-- | A variable reduces only to itself under 'ParNomStar'.
varStepsTo :: ParNomStar sig (UVar x) u -> u :~: UVar x
varStepsTo StarRefl = Refl
varStepsTo (StarStep PNVar rest) = varStepsTo rest

-- | Two nominally joinable erased variables are identical.
varJoinEq :: JoinNom sig (UVar x) (UVar y) -> x :~: y
varJoinEq (MkJoin sx sy) = case varStepsTo sx of
    Refl -> case varStepsTo sy of
        Refl -> Refl

-- | A variable cannot join a former node under 'ParNom'.
varNotNodeNom :: JoinNom sig (UVar x) (UNode t d bs) -> r
varNotNodeNom (MkJoin sx sy) = case varStepsTo sx of
    Refl -> case sy of
        StarStep (PNNode _) rest -> varNotNodeNom (MkJoin StarRefl rest)

-- | A variable cannot join a curried type application under 'ParNom'.
varNotTyAppNom :: JoinNom sig (UVar x) (UTyApp f a) -> r
varNotTyAppNom (MkJoin sx sy) = case varStepsTo sx of
    Refl -> case sy of
        StarStep (PNTyApp _ _) rest -> varNotTyAppNom (MkJoin StarRefl rest)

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

--------------------------------------------------------------------------------
-- Part 3: Non-hidden higher-kind joinability
--------------------------------------------------------------------------------

-- | A type head built from variables, constructors, applications, and casts (without 'THidden').
type NoHiddenSpine :: Ty -> Type
data NoHiddenSpine t where
    NHSVar :: NoHiddenSpine (TVar x)
    NHSCon :: NoHiddenSpine (TCon d)
    NHSApp :: NoHiddenSpine f -> NoHiddenSpine (TApp f a)
    NHSCApp :: NoHiddenSpine f -> NoHiddenSpine (TCApp f co)
    NHSCast :: NoHiddenSpine t -> NoHiddenSpine (TCast t kco)

-- | Every 'RigidHead' is a 'NoHiddenSpine'.
rigidToNoHidden :: RigidHead f -> NoHiddenSpine f
rigidToNoHidden RigidCon = NHSCon
rigidToNoHidden (RigidApp rh) = NHSApp (rigidToNoHidden rh)

-- | Nominally joinable non-hidden spine heads have nominally joinable kinds in any coercion-free context.
joinNomHigherKind ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (t1 :: Ty) (t2 :: Ty) ->
    WfSig sig ->
    LeastRoles sig rt ->
    NoCoer g ->
    NoHiddenSpine t1 ->
    NoHiddenSpine t2 ->
    HasKind sig g t1 k1 ->
    HasKind sig g t2 k2 ->
    JoinNom sig (eraseTy t1) (eraseTy t2) ->
    JoinNom sig (eraseKind k1) (eraseKind k2)
joinNomHigherKind sig rt g (TCast u1 kc1) t2 ws lr nc (NHSCast nh1) nh2 (KCast _ hu1 dkc1) h2 j =
    case kcoEnds sig g kc1 dkc1 of
        Is2 k1' _ ->
            joinNomTrans
                sig
                (eraseKind k1')
                (joinNomSym (completeKCo sig rt g kc1 ws lr nc dkc1))
                (joinNomHigherKind sig rt g u1 t2 ws lr nc nh1 nh2 hu1 h2 j)
joinNomHigherKind sig rt g t1 (TCast u2 kc2) ws lr nc nh1 (NHSCast nh2) h1 (KCast _ hu2 dkc2) j =
    case kcoEnds sig g kc2 dkc2 of
        Is2 k2' _ ->
            joinNomTrans
                sig
                (eraseKind k2')
                (joinNomHigherKind sig rt g t1 u2 ws lr nc nh1 nh2 h1 hu2 j)
                (completeKCo sig rt g kc2 ws lr nc dkc2)
joinNomHigherKind _ _ _ (TVar _) (TVar _) _ _ _ NHSVar NHSVar h1 h2 j =
    case varJoinEq j of
        Refl -> case kindUnique h1 h2 of
            Refl -> joinNomRefl
joinNomHigherKind _ _ _ (TVar _) (TCon _) _ _ _ NHSVar NHSCon _ _ j = varNotNodeNom j
joinNomHigherKind _ _ _ (TVar _) (TApp _ _) _ _ _ NHSVar (NHSApp _) _ _ j = varNotTyAppNom j
joinNomHigherKind _ _ _ (TVar _) (TCApp _ _) _ _ _ NHSVar (NHSCApp _) _ _ j = varNotTyAppNom j
joinNomHigherKind _ _ _ (TCon _) (TVar _) _ _ _ NHSCon NHSVar _ _ j = varNotNodeNom (joinNomSym j)
joinNomHigherKind _ _ _ (TCon _) (TCon _) _ _ _ NHSCon NHSCon (KCon ld1) (KCon ld2) j =
    case nodeJoinNom [] [] j of
        NodeJoinNom ANil2 -> case lookupUnique ld1 ld2 of
            Refl -> joinNomRefl
joinNomHigherKind _ _ _ (TCon _) (TApp _ _) _ _ _ NHSCon (NHSApp _) _ _ j = tyAppNotNodeNom [] (joinNomSym j)
joinNomHigherKind _ _ _ (TCon _) (TCApp _ _) _ _ _ NHSCon (NHSCApp _) _ _ j = tyAppNotNodeNom [] (joinNomSym j)
joinNomHigherKind _ _ _ (TApp _ _) (TVar _) _ _ _ (NHSApp _) NHSVar _ _ j = varNotTyAppNom (joinNomSym j)
joinNomHigherKind _ _ _ (TApp _ _) (TCon _) _ _ _ (NHSApp _) NHSCon _ _ j = tyAppNotNodeNom [] j
joinNomHigherKind sig rt g (TApp f1 a1) (TApp f2 a2) ws lr nc (NHSApp nf1) (NHSApp nf2) h1 h2 j =
    case (h1, h2) of
        (KApp hf1 _ _, KApp hf2 _ _) -> case tyAppJoinNom j of
            TyAppJoinNom jf ja ->
                case kindOfD sig g f1 hf1 of
                    Is (KFun m1 k1a k1b) -> case kindOfD sig g f2 hf2 of
                        Is (KFun m2 k2a k2b) ->
                            case nodeJoinNom
                                [UNom (eraseTy m1), eraseKind k1a, UBind (eraseKind k1b)]
                                [UNom (eraseTy m2), eraseKind k2a, UBind (eraseKind k2b)]
                                (joinNomHigherKind sig rt g f1 f2 ws lr nc nf1 nf2 hf1 hf2 jf) of
                                NodeJoinNom (ACons2 _ (ACons2 _ (ACons2 jb _))) ->
                                    case eraseInstKind k1b a1 of
                                        Refl -> case eraseInstKind k2b a2 of
                                            Refl -> joinNomSubst2 Zero (eraseTy a1) (eraseTy a2) (eraseKind k1b) (eraseKind k2b) ja (bindJoinNom jb)
joinNomHigherKind sig rt g (TApp f1 _) (TCApp f2 _) ws lr nc (NHSApp nf1) (NHSCApp nf2) h1 h2 j =
    case (h1, h2) of
        (KApp hf1 _ _, KCApp hf2 _ _) -> case tyAppJoinNom j of
            TyAppJoinNom jf _ ->
                case kindOfD sig g f1 hf1 of
                    Is (KFun m1 k1a k1b) -> case kindOfD sig g f2 hf2 of
                        Is (KCoFun l2 r2 k2b) ->
                            case nodeJoinNom
                                [UNom (eraseTy m1), eraseKind k1a, UBind (eraseKind k1b)]
                                [UNom (eraseTy l2), UNom (eraseTy r2), UBind (eraseKind k2b)]
                                (joinNomHigherKind sig rt g f1 f2 ws lr nc nf1 nf2 hf1 hf2 jf) of

joinNomHigherKind _ _ _ (TCApp _ _) (TVar _) _ _ _ (NHSCApp _) NHSVar _ _ j = varNotTyAppNom (joinNomSym j)
joinNomHigherKind _ _ _ (TCApp _ _) (TCon _) _ _ _ (NHSCApp _) NHSCon _ _ j = tyAppNotNodeNom [] j
joinNomHigherKind sig rt g (TCApp f1 _) (TApp f2 _) ws lr nc (NHSCApp nf1) (NHSApp nf2) h1 h2 j =
    case (h1, h2) of
        (KCApp hf1 _ _, KApp hf2 _ _) -> case tyAppJoinNom j of
            TyAppJoinNom jf _ ->
                case kindOfD sig g f1 hf1 of
                    Is (KCoFun l1 r1 k1b) -> case kindOfD sig g f2 hf2 of
                        Is (KFun m2 k2a k2b) ->
                            case nodeJoinNom
                                [UNom (eraseTy l1), UNom (eraseTy r1), UBind (eraseKind k1b)]
                                [UNom (eraseTy m2), eraseKind k2a, UBind (eraseKind k2b)]
                                (joinNomHigherKind sig rt g f1 f2 ws lr nc nf1 nf2 hf1 hf2 jf) of

joinNomHigherKind sig rt g (TCApp f1 c1) (TCApp f2 c2) ws lr nc (NHSCApp nf1) (NHSCApp nf2) h1 h2 j =
    case (h1, h2) of
        (KCApp hf1 _ _, KCApp hf2 _ _) -> case tyAppJoinNom j of
            TyAppJoinNom jf _ ->
                case kindOfD sig g f1 hf1 of
                    Is (KCoFun l1 r1 k1b) -> case kindOfD sig g f2 hf2 of
                        Is (KCoFun l2 r2 k2b) ->
                            case nodeJoinNom
                                [UNom (eraseTy l1), UNom (eraseTy r1), UBind (eraseKind k1b)]
                                [UNom (eraseTy l2), UNom (eraseTy r2), UBind (eraseKind k2b)]
                                (joinNomHigherKind sig rt g f1 f2 ws lr nc nf1 nf2 hf1 hf2 jf) of
                                NodeJoinNom (ACons2 _ (ACons2 _ (ACons2 jb _))) ->
                                    case eraseInstKindCo k1b c1 of
                                        Refl -> case eraseInstKindCo k2b c2 of
                                            Refl -> joinNomSubst Zero (nthU [] Zero) (eraseKind k1b) (eraseKind k2b) (bindJoinNom jb)

--------------------------------------------------------------------------------
-- Part 4: Lemma C.62 part 2 (sound nominal kind-joinability fragment)
--------------------------------------------------------------------------------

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

-- | Extract the head and argument list from a 'RigidHead'.
type RigidSpine :: Ty -> Type
data RigidSpine f where
    RigidSpine :: foreach (d :: Nat) (ts :: List Ty) -> f :~: tConApp d ts -> RigidSpine f

-- | Reify a 'RigidHead' as a curried constructor spine @tConApp d ts@.
rigidSpine :: foreach (f :: Ty) -> RigidHead f -> RigidSpine f
rigidSpine (TCon d) RigidCon = RigidSpine d [] Refl
rigidSpine (TApp g a) (RigidApp rh) = case rigidSpine g rh of
    RigidSpine d ts Refl -> case appendTysRig d ts a of
        Refl -> RigidSpine d (snocTy ts a) Refl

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

-- | Witness that a 'KCoHas' derivation lies in the pure nominal kind-coercion fragment (excluding 'KCAllDom').
type KindCompleteKCo :: Sig -> List Entry -> KCo -> Type
data KindCompleteKCo sig g kco where
    KCKCRefl :: KindCompleteKCo sig g (KCoRefl k)
    KCKCSym :: KindCompleteKCo sig g kc -> KindCompleteKCo sig g (KCoSym kc)
    KCKCTrans :: KindCompleteKCo sig g kc1 -> KindCompleteKCo sig g kc2 -> KindCompleteKCo sig g (KCoTrans kc1 kc2)
    KCKCTy :: KindCompleteCo sig g co -> KindCompleteKCo sig g (KCoTy co)

-- | Witness that a nominal coercion lies in the sound Lemma C.62 part 2 fragment.
type KindCompleteCo :: Sig -> List Entry -> Co -> Type
data KindCompleteCo sig g co where
    KCCRefl :: KindCompleteCo sig g (CoRefl t)
    KCCSym :: KindCompleteCo sig g co -> KindCompleteCo sig g (CoSym co)
    KCCTrans :: KindCompleteCo sig g c1 -> KindCompleteCo sig g c2 -> KindCompleteCo sig g (CoTrans c1 c2)
    KCCVar :: KindCompleteCo sig g (CoVar x)
    KCCFamily :: KindCompleteCo sig g (CoFamily f i ts pats)
    KCCFamilyCong :: KindCompleteCo sig g (CoFamilyCong f cs)
    KCCCon :: KindCompleteCo sig g (CoCon d kos)
    KCCApp :: KindCompleteCo sig g c1 -> KindCompleteCo sig g (CoApp c1 c2)
    KCCAppE :: KindCompleteCo sig g cf -> KindCompleteCo sig g (CoAppE cf ca)
    KCCCApp :: KindCompleteCo sig g c0 -> KindCompleteCo sig g (CoCApp c0 c1 c2)
    KCCAppLRigid :: CoHas sig g co (TApp f1 a1) (TApp f2 a2) -> RigidHead f1 -> RigidHead f2 -> KindCompleteCo sig g (CoAppL co)
    KCCAppRRigid :: CoHas sig g co (TApp f1 a1) (TApp f2 a2) -> RigidHead f1 -> RigidHead f2 -> KindCompleteCo sig g (CoAppR co)
    KCCAppLNoHidden :: NoCoer (relCtx g) -> CoHas sig g co (TApp f1 a1) (TApp f2 a2) -> NoHiddenSpine f1 -> NoHiddenSpine f2 -> KindCompleteCo sig g (CoAppL co)
    KCCAppRNoHidden :: NoCoer (relCtx g) -> CoHas sig g co (TApp f1 a1) (TApp f2 a2) -> NoHiddenSpine f1 -> NoHiddenSpine f2 -> KindCompleteCo sig g (CoAppR co)
    KCCPro :: KindCompleteCo sig g (CoPro d i ts kos)
    KCCStep :: KindCompleteCo sig g (CoStep e e')
    KCCNthCon :: CoHas sig g co u1 u2 -> tConSpine u1 :~: IsConSpine d ts -> KindCompleteCo sig g (CoNth k co)
    KCCNthPro :: KindCompleteCo sig g co -> KindCompleteCo sig g (CoNth k co)
    KCCCaseR :: KindCompleteCo sig g (CoCaseR q i k1 k2 r s ks)
    KCCCase :: KindCompleteCo sig g (CoCase q r s ks)
    KCCCall :: KindCompleteCo sig g (CoCall f kos)
    KCCMultMul :: KindCompleteCo sig g (CoMultMul c1 c2)
    KCCSelMult :: KindCompleteCo sig g (CoSelMult co)
    KCCSelMultR :: KindCompleteCo sig g (CoSelMultR rco)
    KCCArr :: KindCompleteCo sig g (CoArr tm mf cpi c1 c2)
    KCCAll :: KindCompleteCo sig g (CoAll tm mf k c)
    KCCAllD :: KindCompleteCo sig g (CoAllD tm cm kco cb)
    KCCExists :: KindCompleteCo sig g (CoExists flag c)
    KCCPi :: KindCompleteCo sig g (CoPi tm vl vr mp a c)
    KCCPiD :: KindCompleteCo sig g (CoPiD tm vl vr cpi c1 c2)
    KCCCoArr :: KindCompleteCo sig g (CoCoArr e1 e2 b)
    KCCPiDom :: KindCompleteCo sig g (CoPiDom co)
    KCCDom :: KindCompleteCo sig g (CoDom co)
    KCCCodLifted :: CoHas sig g co (TArr tm1 mf1 mp1 a1 b1) (TArr tm2 mf2 mp2 a2 b2) -> HasKind sig (relCtx g) b1 KType -> HasKind sig (relCtx g) b2 KType -> KindCompleteCo sig g (CoCod co)
    KCCCodPrim :: CoHas sig g co (TArr tm1 mf1 mp1 a1 (TPrim p1)) (TArr tm2 mf2 mp2 a2 (TPrim p2)) -> KindCompleteCo sig g (CoCod co)
    KCCCodSolo :: CoHas sig g co (TArr tm1 mf1 mp1 a1 (TSolo f1)) (TArr tm2 mf2 mp2 a2 (TSolo f2)) -> KindCompleteCo sig g (CoCod co)
    KCCInst :: KindCompleteCo sig g (CoInst co arg)
    KCCInstR :: KindCompleteCo sig g (CoInstR co arg)
    KCCCoInst :: KindCompleteCo sig g (CoCoInst co c1 c2)
    KCCGReflFun :: KindCompleteCo sig g (CoGReflFun h kco)
    KCCGRefl :: KindCompleteCo sig g (CoGRefl t co)
    KCCKindDom :: KindCompleteKCo sig g kco -> KindCompleteCo sig g (CoKindDom kco)
    KCCLam :: CoHas sig g ca a1 a2 -> KindCompleteCo sig (ETerm a1 : g) cb -> KindCompleteCo sig g (CoLam tm mp ca cb)
    KCCLamR :: CoHas sig g ca a1 a2 -> KindCompleteCo sig (ERet a1 : g) cb -> KindCompleteCo sig g (CoLamR tm vl vr mp ca cb)
    KCCTLam :: KCoHas sig g kco k1 k2 -> KindCompleteCo sig (EType k1 : g) cb -> KindCompleteCo sig g (CoTLam tm kco cb)
    KCCCoLam :: CoHas sig g e1 t1 t2 -> CoHas sig g e2 s1 s2 -> KindCompleteCo sig (ECoer t1 s1 : g) cb -> KindCompleteCo sig g (CoCoLam e1 e2 cb)
    KCCFix :: KindCompleteCo sig g (CoFix ca cb)
    KCCLet :: CoHas sig g ca a1 a2 -> KindCompleteCo sig (ETerm a1 : g) cb -> KindCompleteCo sig g (CoLet mp ca ce cb)
    KCCAbsurd :: KindCompleteCo sig g (CoAbsurd dr c1 c2)
    KCCSizeUp :: KindCompleteCo sig g (CoSizeUp co)
    KCCSizeUpDom :: KindCompleteCo sig g (CoSizeUpDom co)
    KCCSizeMax :: KindCompleteCo sig g (CoSizeMax c1 c2)
    KCCSizeFin :: KindCompleteCo sig g (CoSizeFin co)
    KCCSizeFinDom :: KindCompleteCo sig g (CoSizeFinDom co)
    KCCSizeLt :: KindCompleteCo sig g (CoSizeLt s c1 c2)
    KCCSizeLe :: KindCompleteCo sig g (CoSizeLe s c1 c2)
    KCCSizeOrdL :: KindCompleteCo sig g (CoSizeOrdL co)
    KCCSizeOrdR :: KindCompleteCo sig g (CoSizeOrdR co)
    KCCSizeSub :: KindCompleteCo sig g (CoSizeSub c1 c2)
    KCCSizeSubL :: KindCompleteCo sig g (CoSizeSubL co)
    KCCSizeSubR :: KindCompleteCo sig g (CoSizeSubR co)
    KCCDelayed :: KindCompleteCo sig g (CoDelayed s c1 c2)
    KCCDelayedSize :: KindCompleteCo sig g (CoDelayedSize rco)
    KCCDelayedFn :: NoCoer (relCtx g) -> RCoHas sig g rco (TDelayed s1 i1 f1) (TDelayed s2 i2 f2) -> NoHiddenSpine f1 -> NoHiddenSpine f2 -> KindCompleteCo sig g (CoDelayedFn rco)
    KCCSizeArr :: KindCompleteCo sig g (CoSizeArr c1 c2)
    KCCSizeArrDom :: KindCompleteCo sig g (CoSizeArrDom rco)
    KCCSizeArrCod :: KindCompleteCo sig g (CoSizeArrCod co)

-- | Local helper lifting 'completeNDevoid' across 'CoArgs'.
completeNArgsDevoid ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (kos :: List Co) ->
    WfSig sig ->
    LeastRoles sig rt ->
    DevoidCos (coerMask g) kos ->
    CoArgs sig g kos ts1 ts2 ->
    JoinArgsNom sig (eraseTys ts1) (eraseTys ts2)
completeNArgsDevoid _ _ _ [] _ _ DCsNil CoArgsNil = ANil2
completeNArgsDevoid sig rt g (co : kos) ws lr (DCsCons ad ads) (CoArgsCons c cs) =
    ACons2 (completeNDevoid sig rt g co ws lr ad c) (completeNArgsDevoid sig rt g kos ws lr ads cs)

-- | Extract the domain kinding of a well-formed 'KTy' kind.
type ExistsDomKind :: Sig -> List Entry -> Ty -> Type
data ExistsDomKind sig g a where
    ExistsDomKind :: foreach (k :: Kind) -> HasKind sig g a k -> ExistsDomKind sig g a

-- | Injectivity of 'primTypeTag'.
primTypeTagInj :: foreach (p1 :: PrimTy) (p2 :: PrimTy) -> primTypeTag p1 :~: primTypeTag p2 -> p1 :~: p2
primTypeTagInj PInt PInt Refl = Refl
primTypeTagInj PChar PChar Refl = Refl
primTypeTagInj PWord PWord Refl = Refl
primTypeTagInj PFloat PFloat Refl = Refl
primTypeTagInj PDouble PDouble Refl = Refl
primTypeTagInj PByteArray PByteArray Refl = Refl
primTypeTagInj PUnit PUnit Refl = Refl

-- | Widen a zero-coercion-bound type image to a symmetric bound.
widenImageTy ::
    foreach (n :: Nat) (t :: Ty) ->
    I.ImageTy (I.Bounds Zero n) t ->
    I.ImageTy (I.Bounds n n) t
widenImageTy n _ (I.ImageTy (Is t0) Refl) = recoverTy n (I.forgetTy t0) (fixedBoundTy Zero n LEZero t0)

-- | Extract the well-formed rule list of an ordinary family declaration.
wfFamRulesAt ::
    foreach (mode :: FamilyMode) ->
    WfDecls sig ds ->
    Lookup ds f (MkFamilyDecl ks mode rules) ->
    WfFamilyRules sig ks (executableRules mode rules)
wfFamRulesAt _ WfDeclsNil l = case l of {}
wfFamRulesAt mode (WfDeclsFamily _ _ wr _) LHere = case mode of
    RegisteredNeutral _ -> WfRulesNil
    OpenEquations -> wr
    ClosedEquations -> wr
wfFamRulesAt mode (WfDeclsCons _ _ rest) (LThere l) = wfFamRulesAt mode rest l
wfFamRulesAt mode (WfDeclsCoCons _ _ rest) (LThere l) = wfFamRulesAt mode rest l
wfFamRulesAt mode (WfDeclsNew _ rest) (LThere l) = wfFamRulesAt mode rest l
wfFamRulesAt mode (WfDeclsFamily _ _ _ rest) (LThere l) = wfFamRulesAt mode rest l
wfFamRulesAt mode (WfDeclsIdxFamily _ _ _ _ _ rest) (LThere l) = wfFamRulesAt mode rest l

-- | Extract the right-hand side kinding of an ordinary family rule in @g@.
wfFamRhsKType ::
    foreach (sig :: Sig) (g :: List Entry) (ts :: List Ty) (binds :: List Kind) (rhs :: Ty) ->
    WfFamilyRules sig ks rules ->
    Lookup rules i (MkFamilyRule binds ps rhs) ->
    KArgs sig g ts binds [] ->
    HasKind sig g (substParams (revTys ts) rhs) KType
wfFamRhsKType _ _ _ _ _ WfRulesNil l _ = case l of {}
wfFamRhsKType sig g ts binds rhs (WfRulesCons wb _ _ hr scRhs _) LHere ka =
    let eok = kargsToEnvOk @Irrel @sig @g [] binds wb EnvNil ka
     in paramsKind sig g (paramCtx binds) (tyArgs (revTys ts)) rhs eok (widenImageTy (lenCtx (paramCtx binds)) rhs scRhs) hr
wfFamRhsKType sig g ts binds rhs (WfRulesCons _ _ _ _ _ rest) (LThere l) ka = wfFamRhsKType sig g ts binds rhs rest l ka

-- | Extract the well-formed rule list of an index-valued family declaration.
wfIdxFamRulesAt ::
    foreach (mode :: FamilyMode) ->
    WfDecls sig ds ->
    Lookup ds f (MkIdxFamilyDecl ks res mode rules) ->
    WfIdxFamilyRules sig ks res (executableRules mode rules)
wfIdxFamRulesAt _ WfDeclsNil l = case l of {}
wfIdxFamRulesAt mode (WfDeclsIdxFamily _ _ _ _ wr _) LHere = case mode of
    RegisteredNeutral _ -> WfIdxRulesNil
    OpenEquations -> wr
    ClosedEquations -> wr
wfIdxFamRulesAt mode (WfDeclsCons _ _ rest) (LThere l) = wfIdxFamRulesAt mode rest l
wfIdxFamRulesAt mode (WfDeclsCoCons _ _ rest) (LThere l) = wfIdxFamRulesAt mode rest l
wfIdxFamRulesAt mode (WfDeclsNew _ rest) (LThere l) = wfIdxFamRulesAt mode rest l
wfIdxFamRulesAt mode (WfDeclsFamily _ _ _ rest) (LThere l) = wfIdxFamRulesAt mode rest l
wfIdxFamRulesAt mode (WfDeclsIdxFamily _ _ _ _ _ rest) (LThere l) = wfIdxFamRulesAt mode rest l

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

-- | Extract the right-hand side kinding of an index-valued family rule in @g@.
wfIdxFamRhsKind ::
    foreach (sig :: Sig) (g :: List Entry) (ts :: List Ty) (res :: Ty) (binds :: List Kind) (ps :: List FamilyPat) (rhs :: Ty) ->
    WfIdxFamilyRules sig ks res rules ->
    Lookup rules i (MkFamilyRule binds ps rhs) ->
    KArgs sig g ts binds [] ->
    HasKind sig g (substParams (revTys ts) rhs) (KTy (substParams (revTys ts) (substParams (revTys (patternArgs Zero ps)) res)))
wfIdxFamRhsKind _ _ _ _ _ _ _ WfIdxRulesNil l _ = case l of {}
wfIdxFamRhsKind sig g ts res binds ps rhs (WfIdxRulesCons wb _ kaPat hr scRhs _) LHere ka =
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
wfIdxFamRhsKind sig g ts res binds ps rhs (WfIdxRulesCons _ _ _ _ _ rest) (LThere l) ka = wfIdxFamRhsKind sig g ts res binds ps rhs rest l ka

-- | Recover the retained field-type list from a 'FieldsOf' derivation.
fieldsOfVal :: foreach (slots :: List Slot) -> FieldsOf slots mpis fts -> Is fts
fieldsOfVal [] FieldsOfNil = Is []
fieldsOfVal (SField _ f : slots) (FieldsOfCons rest) = case fieldsOfVal slots rest of
    Is fs -> Is (f : fs)
fieldsOfVal (SEx _ : _) fo = case fo of {}
fieldsOfVal (SEq _ : _) fo = case fo of {}
fieldsOfVal (SEqR _ : _) fo = case fo of {}
fieldsOfVal (SSizeOrd _ _ _ _ : _) fo = case fo of {}
fieldsOfVal (SPrimField _ : _) fo = case fo of {}

-- | Extract the constructor list of an algebraic declaration.
algConsVal :: foreach (sig :: Sig) -> LookupAlg sig d ks cs -> Is cs
algConsVal sig (LookupAlg ld alg) = case lookupVal sig ld of
    Is decl -> case alg of
        AlgInd -> case decl of MkDecl _ cs -> Is cs
        AlgCo -> case decl of MkCoDecl _ cs -> Is cs

-- | Extract the multiplicity kinding from a kinded function type.
funMultKind :: FunView t tm mp a b -> HasKind sig g t k -> HasKind sig g mp (KTy TMultiplicity)
funMultKind OrdinaryFun (KArr _ kmp _ _) = kmp
funMultKind OrdinaryFun (KArrSolo _ kmp _ _) = kmp
funMultKind OrdinaryFun (KArrPrim _ kmp _) = kmp
funMultKind RetainedFun (KPi _ kmp _ _) = kmp

-- | Recover a domain kinding from @WfKind sig g (KTy a)@.
wfKTyDomKind :: foreach (a :: Ty) -> WfKind sig g (KTy a) -> ExistsDomKind sig g a
wfKTyDomKind _ (WfKTy ka) = ExistsDomKind KType ka
wfKTyDomKind (TPrim p) WfKPrimIndex = ExistsDomKind (KUnboxed (primRep p)) KPrim

-- | Complete kind joinability for the domain endpoints of a 'KCoHas' in 'KindCompleteKCo'.
completeKCoDomDevoid ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (kco :: KCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    AllAlmostDevoidK g kco ->
    KCoHas sig g kco (KTy a1) (KTy a2) ->
    KindCompleteKCo sig g kco ->
    HasKind sig (relCtx g) a1 ka1 ->
    HasKind sig (relCtx g) a2 ka2 ->
    JoinNom sig (eraseKind ka1) (eraseKind ka2)
completeKCoDomDevoid _ _ _ (KCoRefl _) _ _ _ _ (KCRefl _) KCKCRefl h1 h2 =
    case kindUnique h1 h2 of Refl -> joinNomRefl
completeKCoDomDevoid sig rt g (KCoSym kc) ws lr wg (DKCSym ad) (KCSym dk) (KCKCSym ok) h1 h2 =
    joinNomSym (completeKCoDomDevoid sig rt g kc ws lr wg ad dk ok h2 h1)
completeKCoDomDevoid sig rt g (KCoTrans kc1 kc2) ws lr wg (DKCTrans ad1 ad2) (KCTrans d1 d2) (KCKCTrans ok1 ok2) h1 h2 =
    case kcoEnds sig g kc1 d1 of
        Is2 (KTy a1') km -> case km of
            KTy am -> case kcoRegularity sig g kc1 ws wg d1 of
                KCoEndWfs _ wm -> case wfKTyDomKind am wm of
                    ExistsDomKind kmDom hmid ->
                        joinNomTrans
                            sig
                            (eraseKind kmDom)
                            (completeKCoDomDevoid sig rt g kc1 ws lr wg ad1 d1 ok1 h1 hmid)
                            (completeKCoDomDevoid sig rt g kc2 ws lr wg ad2 d2 ok2 hmid h2)
            KType -> case nodeJoinNom [UNom (eraseTy a1')] [] (completeKCoDevoid sig rt g kc1 ws lr ad1 d1) of {}
            KUnboxed _ -> case nodeJoinNom [UNom (eraseTy a1')] [] (completeKCoDevoid sig rt g kc1 ws lr ad1 d1) of {}
            KFun m ka kb -> case nodeJoinNom [UNom (eraseTy a1')] [UNom (eraseTy m), eraseKind ka, UBind (eraseKind kb)] (completeKCoDevoid sig rt g kc1 ws lr ad1 d1) of {}
            KCoFun l r kb -> case nodeJoinNom [UNom (eraseTy a1')] [UNom (eraseTy l), UNom (eraseTy r), UBind (eraseKind kb)] (completeKCoDevoid sig rt g kc1 ws lr ad1 d1) of {}
completeKCoDomDevoid sig rt g (KCoTy co) ws lr wg (DKCTy ad) (KCTy _ _ d) (KCKCTy ok) h1 h2 =
    completeCoKindDevoid sig rt g co ws lr wg ad d ok h1 h2

-- | Helper for rigid 'CAppL' using Lemma C.60.
completeRigidAppL ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (f1 :: Ty) (f2 :: Ty) ->
    RigidHead f1 ->
    RigidHead f2 ->
    HasKind sig g f1 kf1 ->
    HasKind sig g f2 kf2 ->
    JoinNom sig (eraseTy f1) (eraseTy f2) ->
    JoinNom sig (eraseKind kf1) (eraseKind kf2)
completeRigidAppL sig _ _ f1 f2 rh1 rh2 kf1 kf2 jf =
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

-- | Lemma C.62 part 2 (almost-devoid form): endpoints of a nominal coercion in 'KindCompleteCo' have nominally joinable kinds.
completeCoKindDevoid ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (co :: Co) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    AllAlmostDevoid g co ->
    CoHas sig g co t1 t2 ->
    KindCompleteCo sig g co ->
    HasKind sig (relCtx g) t1 k1 ->
    HasKind sig (relCtx g) t2 k2 ->
    JoinNom sig (eraseKind k1) (eraseKind k2)
completeCoKindDevoid _ _ _ (CoRefl _) _ _ _ _ (CRefl _) KCCRefl h1 h2 =
    case kindUnique h1 h2 of Refl -> joinNomRefl
completeCoKindDevoid sig rt g (CoSym c) ws lr wg (DCSym ad) (CSym d) (KCCSym ok) h1 h2 =
    joinNomSym (completeCoKindDevoid sig rt g c ws lr wg ad d ok h2 h1)
completeCoKindDevoid sig rt g (CoTrans c1 c2) ws lr wg (DCTrans ad1 ad2) (CTrans d1 d2) (KCCTrans ok1 ok2) h1 h2 =
    case coEnds sig g c1 d1 of
        Is2 _ tm -> case coRegularity sig g c1 ws wg d1 of
            CoEndKinds _ hm -> case kindOfD sig (relCtx g) tm hm of
                Is km ->
                    joinNomTrans
                        sig
                        (eraseKind km)
                        (completeCoKindDevoid sig rt g c1 ws lr wg ad1 d1 ok1 h1 hm)
                        (completeCoKindDevoid sig rt g c2 ws lr wg ad2 d2 ok2 hm h2)
completeCoKindDevoid _ _ g (CoVar _) _ _ _ (DCVar eq) (CVar l) KCCVar _ _ = devoidLookup g l eq
completeCoKindDevoid sig _ g (CoFamily _ _ ts _) ws _ _ _ (CFamily ld li ka _) KCCFamily h1 h2 =
    case h1 of
        KFamily _ _ -> case lookupVal sig ld of
            Is (MkFamilyDecl _ mode rules) -> case lookupVal (executableRules mode rules) li of
                Is (MkFamilyRule binds _ rhs) ->
                    let hr = wfFamRhsKType sig (relCtx g) ts binds rhs (wfFamRulesAt mode ws ld) li (relWkKArgs g ka)
                     in case kindUnique h2 hr of
                            Refl -> joinNomRefl
        KIdxFamily ld1 _ _ -> case lookupUnique ld ld1 of {}
completeCoKindDevoid _ _ _ (CoFamilyCong _ _) _ _ _ _ (CFamilyCong ld _ _ _) KCCFamilyCong h1 h2 =
    case (h1, h2) of
        (KFamily _ _, KFamily _ _) -> joinNomRefl
        (KIdxFamily ld1 _ _, _) -> case lookupUnique ld ld1 of {}
        (_, KIdxFamily ld2 _ _) -> case lookupUnique ld ld2 of {}
completeCoKindDevoid sig _ g (CoFamily _ _ ts _) ws _ _ _ (CFamilyIdx ld li ka _) KCCFamily h1 h2 =
    case h1 of
        KIdxFamily ld1 _ _ -> case lookupUnique ld ld1 of
            Refl -> case lookupVal sig ld of
                Is (MkIdxFamilyDecl _ res mode rules) -> case lookupVal (executableRules mode rules) li of
                    Is (MkFamilyRule binds ps rhs) ->
                        let hr = wfIdxFamRhsKind sig (relCtx g) ts res binds ps rhs (wfIdxFamRulesAt mode ws ld) li (relWkKArgs g ka)
                         in case kindUnique h2 hr of
                                Refl -> case substParamsRevComp ts (patternArgs Zero ps) res of
                                    Refl -> joinNomRefl
        KFamily ld1 _ -> case lookupUnique ld ld1 of {}
completeCoKindDevoid sig rt g (CoFamilyCong _ cs) ws lr _ (DCFamilyCong ads) (CFamilyIdxCong ld dcs _ _ _ _) KCCFamilyCong h1 h2 =
    case (h1, h2) of
        (KIdxFamily ld1 _ _, KIdxFamily ld2 _ _) -> case lookupUnique ld ld1 of
            Refl -> case lookupUnique ld ld2 of
                Refl -> case lookupVal sig ld of
                    Is (MkIdxFamilyDecl _ res _ _) -> case coEndsArgs sig g cs dcs of
                        Is2 as bs ->
                            let ja = completeNArgsDevoid sig rt g cs ws lr ads dcs
                             in case eraseSubstParams (revTys as) res of
                                    Refl -> case eraseSubstParams (revTys bs) res of
                                        Refl -> case eraseRevTys as of
                                            Refl -> case eraseRevTys bs of
                                                Refl ->
                                                    joinNomKTy
                                                        (substParams (revTys as) res)
                                                        (substParams (revTys bs) res)
                                                        (joinNomSubstParamsU (revUs (eraseTys as)) (revUs (eraseTys bs)) (eraseTy res) (joinArgsNomRev ja))
        (KFamily ld1 _, _) -> case lookupUnique ld ld1 of {}
        (_, KFamily ld2 _) -> case lookupUnique ld ld2 of {}
completeCoKindDevoid sig rt g (CoCon d kos) ws lr _ (DCCon ads) (CCon cs _ _) KCCCon h1 h2 =
    case coEndsArgs sig g kos cs of
        Is2 ts1 ts2 -> case splitAppKind (TCon d) ts1 h1 of
            SplitAppKind (KCon ld) _ ->
                declKindJoinNom
                    ts1
                    ts2
                    (tConSpineKindShape sig d ts1 ld h1)
                    (tConSpineKindShape sig d ts2 ld h2)
                    (completeNArgsDevoid sig rt g kos ws lr ads cs)
completeCoKindDevoid sig rt g (CoApp c1 c2) ws lr wg (DCApp ad1 ad2) (CApp d1 d2 _ _) (KCCApp ok1) h1 h2 =
    case (h1, h2) of
        (KApp hf1 _ _, KApp hf2 _ _) -> case coEnds sig g c1 d1 of
            Is2 f1 f2 -> case coEnds sig g c2 d2 of
                Is2 a1 a2 -> case kindOfD sig (relCtx g) f1 hf1 of
                    Is (KFun m1 k1a k1b) -> case kindOfD sig (relCtx g) f2 hf2 of
                        Is (KFun m2 k2a k2b) ->
                            case nodeJoinNom
                                [UNom (eraseTy m1), eraseKind k1a, UBind (eraseKind k1b)]
                                [UNom (eraseTy m2), eraseKind k2a, UBind (eraseKind k2b)]
                                (completeCoKindDevoid sig rt g c1 ws lr wg ad1 d1 ok1 hf1 hf2) of
                                NodeJoinNom (ACons2 _ (ACons2 _ (ACons2 jb _))) ->
                                    case eraseInstKind k1b a1 of
                                        Refl -> case eraseInstKind k2b a2 of
                                            Refl ->
                                                joinNomSubst2
                                                    Zero
                                                    (eraseTy a1)
                                                    (eraseTy a2)
                                                    (eraseKind k1b)
                                                    (eraseKind k2b)
                                                    (completeNDevoid sig rt g c2 ws lr ad2 d2)
                                                    (bindJoinNom jb)
completeCoKindDevoid sig rt g (CoAppE cf ca) ws lr wg (DCAppE adf ada) (CAppE df da _ _) (KCCAppE okf) (KTm de1 _) (KTm de2 _) =
    case coEnds sig g cf df of
        Is2 f1 f2 -> case coEnds sig g ca da of
            Is2 a1 a2 -> case coRegularity sig g cf ws wg df of
                CoEndKinds hf1 hf2 ->
                    case kindedCanon f1 hf1 of
                        Refl -> case kindedCanon f2 hf2 of
                            Refl -> case relIdem g of
                                Refl -> case typeOfD sig (relCtx g) (EApp (unreflect f1) (unreflect a1)) de1 of
                                    Is r1 -> case typeOfD sig (relCtx g) (EApp (unreflect f2) (unreflect a2)) de2 of
                                        Is r2 ->
                                            joinNomKTy
                                                r1
                                                r2
                                                ( appExprResultJoin
                                                    sig
                                                    (relCtx g)
                                                    (unreflect f1)
                                                    (unreflect f2)
                                                    a1
                                                    a2
                                                    de1
                                                    de2
                                                    ( \df1 df2 ->
                                                        case typeOfD sig (relCtx g) (unreflect f1) df1 of
                                                            Is fn1 -> case typeOfD sig (relCtx g) (unreflect f2) df2 of
                                                                Is fn2 ->
                                                                    unJoinNomKTy
                                                                        fn1
                                                                        fn2
                                                                        ( completeCoKindDevoid
                                                                            sig
                                                                            rt
                                                                            g
                                                                            cf
                                                                            ws
                                                                            lr
                                                                            wg
                                                                            adf
                                                                            df
                                                                            okf
                                                                            (reflectKind sig (relCtx g) (unreflect f1) df1)
                                                                            (reflectKind sig (relCtx g) (unreflect f2) df2)
                                                                        )
                                                    )
                                                    (completeNDevoid sig rt g ca ws lr ada da)
                                                )
completeCoKindDevoid sig rt g (CoCApp c0 c1 c2) ws lr wg (DCCApp ad0 _ _) (CCApp d0 _ _) (KCCCApp ok0) (KCApp hf1 _ _) (KCApp hf2 _ _) =
    case coEnds sig g c0 d0 of
        Is2 f1 f2 -> case kindOfD sig (relCtx g) f1 hf1 of
            Is (KCoFun l1 r1 k1b) -> case kindOfD sig (relCtx g) f2 hf2 of
                Is (KCoFun l2 r2 k2b) ->
                    case nodeJoinNom
                        [UNom (eraseTy l1), UNom (eraseTy r1), UBind (eraseKind k1b)]
                        [UNom (eraseTy l2), UNom (eraseTy r2), UBind (eraseKind k2b)]
                        (completeCoKindDevoid sig rt g c0 ws lr wg ad0 d0 ok0 hf1 hf2) of
                        NodeJoinNom (ACons2 _ (ACons2 _ (ACons2 jb _))) ->
                            case eraseInstKindCo k1b c1 of
                                Refl -> case eraseInstKindCo k2b c2 of
                                    Refl -> joinNomSubst Zero (nthU [] Zero) (eraseKind k1b) (eraseKind k2b) (bindJoinNom jb)
completeCoKindDevoid sig rt g (CoAppL c) ws lr _ (DCAppL ad) (CAppL _ _ d) (KCCAppLRigid d' rh1 rh2) h1 h2 =
    case coUnique d d' of
        CoEndsEq Refl Refl -> case coEnds sig g c d of
            Is2 (TApp f1 _) (TApp f2 _) ->
                case tyAppJoinNom (completeNDevoid sig rt g c ws lr ad d) of
                    TyAppJoinNom jf _ -> completeRigidAppL sig rt (relCtx g) f1 f2 rh1 rh2 h1 h2 jf
completeCoKindDevoid sig rt g (CoAppL c) ws lr _ (DCAppL ad) (CAppL _ _ d) (KCCAppLNoHidden nc d' nh1 nh2) h1 h2 =
    case coUnique d d' of
        CoEndsEq Refl Refl -> case coEnds sig g c d of
            Is2 (TApp f1 _) (TApp f2 _) ->
                case tyAppJoinNom (completeNDevoid sig rt g c ws lr ad d) of
                    TyAppJoinNom jf _ -> joinNomHigherKind sig rt (relCtx g) f1 f2 ws lr nc nh1 nh2 h1 h2 jf
completeCoKindDevoid sig rt g (CoAppR c) ws lr wg (DCAppR ad) (CAppR _ _ d) (KCCAppRRigid d' rh1 rh2) h1 h2 =
    case coUnique d d' of
        CoEndsEq Refl Refl -> case coEnds sig g c d of
            Is2 (TApp f1 _) (TApp f2 _) ->
                case coRegularity sig g c ws wg d of
                    CoEndKinds (KApp kf1 ka1 _) (KApp kf2 ka2 _) ->
                        case kindUnique h1 ka1 of
                            Refl -> case kindUnique h2 ka2 of
                                Refl -> case tyAppJoinNom (completeNDevoid sig rt g c ws lr ad d) of
                                    TyAppJoinNom jf _ ->
                                        appArgKindFromFunJoin sig (relCtx g) f1 f2 kf1 kf2 (completeRigidAppL sig rt (relCtx g) f1 f2 rh1 rh2 kf1 kf2 jf)
completeCoKindDevoid sig rt g (CoAppR c) ws lr wg (DCAppR ad) (CAppR _ _ d) (KCCAppRNoHidden nc d' nh1 nh2) h1 h2 =
    case coUnique d d' of
        CoEndsEq Refl Refl -> case coEnds sig g c d of
            Is2 (TApp f1 _) (TApp f2 _) ->
                case coRegularity sig g c ws wg d of
                    CoEndKinds (KApp kf1 ka1 _) (KApp kf2 ka2 _) ->
                        case kindUnique h1 ka1 of
                            Refl -> case kindUnique h2 ka2 of
                                Refl -> case tyAppJoinNom (completeNDevoid sig rt g c ws lr ad d) of
                                    TyAppJoinNom jf _ ->
                                        appArgKindFromFunJoin sig (relCtx g) f1 f2 kf1 kf2 (joinNomHigherKind sig rt (relCtx g) f1 f2 ws lr nc nh1 nh2 kf1 kf2 jf)
completeCoKindDevoid _ _ _ (CoPro _ _ _ _) _ _ _ _ (CPro _ _ _) KCCPro (KPro _ _ _ _ _) (KPro _ _ _ _ _) = joinNomRefl
completeCoKindDevoid sig _ g (CoStep _ e') _ _ _ _ (CStep _ de' de) KCCStep (KTm de1 _) h2 =
    case relIdem g of
        Refl -> case tyUnique de1 de of
            Refl -> case kindUnique h2 (reflectKind sig (relCtx g) e' de') of
                Refl -> joinNomRefl
completeCoKindDevoid sig rt g (CoNth _ c) ws lr wg (DCNth ad) (CNthCon d eq1 eq2 l1 l2) _ h1 h2 =
    case coEnds sig g c d of
        Is2 u1 u2 -> case isConSpineVal (tConSpine u1) eq1 of
            Is2 d1 ts1 -> case isConSpineVal (tConSpine u2) eq2 of
                Is2 d2 ts2 -> case tConSpineSound u1 eq1 of
                    Refl -> case tConSpineSound u2 eq2 of
                        Refl -> case eraseTConApp d1 ts1 of
                            Refl -> case eraseTConApp d2 ts2 of
                                Refl -> case conAppJoinNom d1 d2 (eraseTys ts1) (eraseTys ts2) (completeNDevoid sig rt g c ws lr ad d) of
                                    ConAppJoinNom ja -> case coRegularity sig g c ws wg d of
                                        CoEndKinds hu1 hu2 -> case splitAppKind (TCon d1) ts1 hu1 of
                                            SplitAppKind (KCon ld) _ ->
                                                declArgKindJoinNom
                                                    ts1
                                                    ts2
                                                    (tConSpineKindShape sig d1 ts1 ld hu1)
                                                    (tConSpineKindShape sig d1 ts2 ld hu2)
                                                    ja
                                                    l1
                                                    l2
                                                    h1
                                                    h2
completeCoKindDevoid _ _ _ (CoNth _ _) _ _ _ _ (CNthPro d _ _) (KCCNthCon d' eq1) _ _ =
    case coUnique d d' of
        CoEndsEq Refl Refl -> case eq1 of {}
completeCoKindDevoid sig rt g (CoNth _ c) ws lr wg (DCNth ad) (CNthPro d l1 l2) (KCCNthPro ok) h1 h2 =
    case coEnds sig g c d of
        Is2 (TPro d1 _ ts1 fs1) (TPro d2 _ ts2 fs2) ->
            case conJoinNom (eraseTys fs1) (eraseTys fs2) (completeNDevoid sig rt g c ws lr ad d) of
                ConJoinNom jFs -> case coRegularity sig g c ws wg d of
                    CoEndKinds hu1@(KPro ld1 _ lc1 fo1 kfs1) hu2@(KPro ld2 _ lc2 fo2 kfs2) ->
                        case lookupAlgUnique ld1 ld2 of
                            AlgEq Refl Refl -> case lookupUnique lc1 lc2 of
                                Refl -> case fieldsOfUnique fo1 fo2 of
                                    Refl -> case algConsVal sig ld1 of
                                        Is cs -> case lookupVal cs lc1 of
                                            Is (MkCon slots) -> case fieldsOfVal slots fo1 of
                                                Is fts ->
                                                    let jCon = unJoinNomKTy (tConApp d1 ts1) (tConApp d1 ts2) (completeCoKindDevoid sig rt g c ws lr wg ad d ok hu1 hu2)
                                                     in case eraseTConApp d1 ts1 of
                                                            Refl -> case eraseTConApp d1 ts2 of
                                                                Refl -> case conAppJoinNom d1 d1 (eraseTys ts1) (eraseTys ts2) jCon of
                                                                    ConAppJoinNom jTs -> case eraseRevTys ts1 of
                                                                        Refl -> case eraseRevTys ts2 of
                                                                            Refl ->
                                                                                kfieldsLookupKindJoin
                                                                                    fs1
                                                                                    fs2
                                                                                    fts
                                                                                    (revTys ts1)
                                                                                    (revTys ts2)
                                                                                    kfs1
                                                                                    kfs2
                                                                                    jFs
                                                                                    (joinArgsNomRev jTs)
                                                                                    l1
                                                                                    l2
                                                                                    h1
                                                                                    h2
completeCoKindDevoid sig rt g (CoCaseR _ _ _ _ r _ _) ws lr _ (DCCaseR _ _ _ adr _ _) (CCaseR _ dr _ _ de1 de2) KCCCaseR (KTm d1 _) (KTm d2 _) =
    case coEnds sig g r dr of
        Is2 r1 r2 -> case relIdem g of
            Refl -> case tyUnique d1 de1 of
                Refl -> case tyUnique d2 de2 of
                    Refl -> joinNomKTy r1 r2 (completeNDevoid sig rt g r ws lr adr dr)
completeCoKindDevoid sig rt g (CoCase _ r _ _) ws lr _ (DCCase adr _ _) (CCase dr _ _ de1 de2) KCCCase (KTm d1 _) (KTm d2 _) =
    case coEnds sig g r dr of
        Is2 r1 r2 -> case relIdem g of
            Refl -> case tyUnique d1 de1 of
                Refl -> case tyUnique d2 de2 of
                    Refl -> joinNomKTy r1 r2 (completeNDevoid sig rt g r ws lr adr dr)
completeCoKindDevoid sig rt g (CoCall f kos) ws lr _ (DCCall ads) (CCall cs de1 de2) KCCCall h1 h2 =
    case coEndsArgs sig g kos cs of
        Is2 ts1 ts2 -> case relIdem g of
            Refl -> case kindUnique h1 (reflectKind sig (relCtx g) (applyArgs f (unreflects ts1)) de1) of
                Refl -> case kindUnique h2 (reflectKind sig (relCtx g) (applyArgs f (unreflects ts2)) de2) of
                    Refl ->
                        case typeOfD sig (relCtx g) (applyArgs f (unreflects ts1)) de1 of
                            Is a1 -> case typeOfD sig (relCtx g) (applyArgs f (unreflects ts2)) de2 of
                                Is a2 ->
                                    joinNomKTy
                                        a1
                                        a2
                                        ( applyArgsTypeJoin
                                            sig
                                            (relCtx g)
                                            f
                                            f
                                            ts1
                                            ts2
                                            de1
                                            de2
                                            (\df1 df2 -> case tyUnique df1 df2 of Refl -> joinNomRefl)
                                            (completeNArgsDevoid sig rt g kos ws lr ads cs)
                                        )
completeCoKindDevoid _ _ _ (CoMultMul _ _) _ _ _ _ (CMultMul _ _ _ _ _ _) KCCMultMul (KMultMul _ _) (KMultMul _ _) = joinNomRefl
completeCoKindDevoid sig _ g (CoSelMult c) ws _ wg _ (CSelMult v1 v2 d) KCCSelMult h1 h2 =
    case coRegularity sig g c ws wg d of
        CoEndKinds hf1 hf2 ->
            case (kindUnique h1 (funMultKind v1 hf1), kindUnique h2 (funMultKind v2 hf2)) of
                (Refl, Refl) -> joinNomRefl
completeCoKindDevoid sig _ g (CoSelMultR r) ws _ wg _ (CSelMultR v1 v2 d) KCCSelMultR h1 h2 =
    case rcoRegularity sig g r ws wg d of
        CoEndKinds hf1 hf2 ->
            case (kindUnique h1 (funMultKind v1 hf1), kindUnique h2 (funMultKind v2 hf2)) of
                (Refl, Refl) -> joinNomRefl
completeCoKindDevoid _ _ _ (CoArr _ _ _ _ _) _ _ _ _ (CArr _ _ _ _ _ _ _ _ _ _) KCCArr h1 h2 =
    case (hasKindArrKType h1, hasKindArrKType h2) of
        (Refl, Refl) -> joinNomRefl
completeCoKindDevoid _ _ _ (CoAll _ _ _ _) _ _ _ _ (CAll _ _ _ _ _) KCCAll (KAll _ _ _) (KAll _ _ _) = joinNomRefl
completeCoKindDevoid _ _ _ (CoAllD _ _ _ _) _ _ _ _ (CAllD _ _ _ _ _ _ _ _ _ _) KCCAllD (KAll _ _ _) (KAll _ _ _) = joinNomRefl
completeCoKindDevoid _ _ _ (CoExists _ _) _ _ _ _ (CExists _ _ _) KCCExists (KExists _ _) (KExists _ _) = joinNomRefl
completeCoKindDevoid sig _ g (CoPi tm vl vr mp a c) _ _ _ _ (CPi _ _ _ _ _ dc) KCCPi h1 h2 =
    case coEnds sig (ERet a : g) c dc of
        Is2 b1 b2 -> case (hasKindMkRetFunKType tm vl mp a b1 h1, hasKindMkRetFunKType tm vr mp a b2 h2) of
            (Refl, Refl) -> joinNomRefl
completeCoKindDevoid sig _ g (CoPiD tm vl vr cpi c1 c2) _ _ _ _ (CPiD _ dcpi _ _ dc1 _ _ _ _ dc2) KCCPiD h1 h2 =
    case coEnds sig g cpi dcpi of
        Is2 mp1 mp2 -> case coEnds sig g c1 dc1 of
            Is2 a1 a2 -> case coEnds sig (ERet a1 : g) c2 dc2 of
                Is2 b1 b2 ->
                    case ( hasKindMkRetFunKType tm vl mp1 a1 b1 h1
                         , hasKindMkRetFunKType tm vr mp2 a2 (instTm (shiftTy (Succ Zero) b2) (ECast (EVar Zero) (CoSym (shiftCo Zero c1)))) h2
                         ) of
                        (Refl, Refl) -> joinNomRefl
completeCoKindDevoid _ _ _ (CoCoArr _ _ _) _ _ _ _ (CCoArr _ _ _ _ _ _ _ _ _ _) KCCCoArr (KCoArr _ _ _) (KCoArr _ _ _) = joinNomRefl
completeCoKindDevoid sig _ g (CoPiDom c) ws _ wg _ (CPiDom d) KCCPiDom h1 h2 =
    case coRegularity sig g c ws wg d of
        CoEndKinds (KPi _ _ ka1 _) (KPi _ _ ka2 _) -> case kindUnique h1 ka1 of
            Refl -> case kindUnique h2 ka2 of
                Refl -> joinNomRefl
completeCoKindDevoid sig _ g (CoDom c) ws _ wg _ (CDom v1 v2 d) KCCDom h1 h2 =
    case coRegularity sig g c ws wg d of
        CoEndKinds hf1 hf2 ->
            case (v1, v2) of
                (OrdinaryFun, OrdinaryFun) -> case (hf1, hf2) of
                    (KArr _ _ ka1 _, KArr _ _ ka2 _) -> case (kindUnique h1 ka1, kindUnique h2 ka2) of (Refl, Refl) -> joinNomRefl
                    (KArr _ _ ka1 _, KArrSolo _ _ ka2 _) -> case (kindUnique h1 ka1, kindUnique h2 ka2) of (Refl, Refl) -> joinNomRefl
                    (KArr _ _ ka1 _, KArrPrim _ _ ka2) -> case (kindUnique h1 ka1, kindUnique h2 ka2) of (Refl, Refl) -> joinNomRefl
                    (KArrSolo _ _ ka1 _, KArr _ _ ka2 _) -> case (kindUnique h1 ka1, kindUnique h2 ka2) of (Refl, Refl) -> joinNomRefl
                    (KArrSolo _ _ ka1 _, KArrSolo _ _ ka2 _) -> case (kindUnique h1 ka1, kindUnique h2 ka2) of (Refl, Refl) -> joinNomRefl
                    (KArrSolo _ _ ka1 _, KArrPrim _ _ ka2) -> case (kindUnique h1 ka1, kindUnique h2 ka2) of (Refl, Refl) -> joinNomRefl
                    (KArrPrim _ _ ka1, KArr _ _ ka2 _) -> case (kindUnique h1 ka1, kindUnique h2 ka2) of (Refl, Refl) -> joinNomRefl
                    (KArrPrim _ _ ka1, KArrSolo _ _ ka2 _) -> case (kindUnique h1 ka1, kindUnique h2 ka2) of (Refl, Refl) -> joinNomRefl
                    (KArrPrim _ _ ka1, KArrPrim _ _ ka2) -> case (kindUnique h1 ka1, kindUnique h2 ka2) of (Refl, Refl) -> joinNomRefl
                (OrdinaryFun, RetainedFun) -> case (hf1, hf2) of
                    (KArr _ _ ka1 _, KPi _ _ ka2 _) -> case (kindUnique h1 ka1, kindUnique h2 ka2) of (Refl, Refl) -> joinNomRefl
                    (KArrSolo _ _ ka1 _, KPi _ _ ka2 _) -> case (kindUnique h1 ka1, kindUnique h2 ka2) of (Refl, Refl) -> joinNomRefl
                    (KArrPrim _ _ ka1, KPi _ _ ka2 _) -> case (kindUnique h1 ka1, kindUnique h2 ka2) of (Refl, Refl) -> joinNomRefl
                (RetainedFun, OrdinaryFun) -> case (hf1, hf2) of
                    (KPi _ _ ka1 _, KArr _ _ ka2 _) -> case (kindUnique h1 ka1, kindUnique h2 ka2) of (Refl, Refl) -> joinNomRefl
                    (KPi _ _ ka1 _, KArrSolo _ _ ka2 _) -> case (kindUnique h1 ka1, kindUnique h2 ka2) of (Refl, Refl) -> joinNomRefl
                    (KPi _ _ ka1 _, KArrPrim _ _ ka2) -> case (kindUnique h1 ka1, kindUnique h2 ka2) of (Refl, Refl) -> joinNomRefl
                (RetainedFun, RetainedFun) -> case (hf1, hf2) of
                    (KPi _ _ ka1 _, KPi _ _ ka2 _) -> case (kindUnique h1 ka1, kindUnique h2 ka2) of (Refl, Refl) -> joinNomRefl
completeCoKindDevoid _ _ _ (CoCod _) _ _ _ _ (CCod d) (KCCCodLifted d' kb1 kb2) h1 h2 =
    case coUnique d d' of
        CoEndsEq Refl Refl -> case (kindUnique h1 kb1, kindUnique h2 kb2) of (Refl, Refl) -> joinNomRefl
completeCoKindDevoid sig rt g (CoCod c) ws lr _ (DCCod ad) (CCod d) (KCCCodPrim d') h1 h2 =
    case coUnique d d' of
        CoEndsEq Refl Refl -> case (h1, h2) of
            (KPrim, KPrim) -> case coEnds sig g c d of
                Is2 (TArr _ _ _ _ (TPrim p1)) (TArr _ _ _ _ (TPrim p2)) ->
                    case nodeJoinNom [] [] (completeNDevoid sig rt g (CoCod c) ws lr (DCCod ad) (CCod d)) of
                        NodeJoinNom ANil2 -> case primTypeTagInj p1 p2 Refl of
                            Refl -> joinNomRefl
completeCoKindDevoid _ _ _ (CoCod _) _ _ _ _ (CCod d) (KCCCodSolo d') h1 h2 =
    case coUnique d d' of
        CoEndsEq Refl Refl -> case (h1, h2) of (KSolo _, KSolo _) -> joinNomRefl
completeCoKindDevoid sig _ g (CoInst c arg) ws _ wg _ (CInst d darg kt1 kt2) KCCInst h1 h2 =
    case coEnds sig g c d of
        Is2 (TAll _ _ k1 b1) (TAll _ _ k2 b2) -> case coEnds sig g arg darg of
            Is2 t1 t2 -> case coRegularity sig g c ws wg d of
                CoEndKinds (KAll _ _ kb1) (KAll _ _ kb2) ->
                    case kindUnique h1 (schemaResult sig (relCtx g) k1 b1 t1 kb1 (relWkKind g kt1)) of
                        Refl -> case kindUnique h2 (schemaResult sig (relCtx g) k2 b2 t2 kb2 (relWkKind g kt2)) of
                            Refl -> joinNomRefl
completeCoKindDevoid sig _ g (CoInstR c arg) ws _ wg _ (CInstR d darg kt1 kt2) KCCInstR h1 h2 =
    case coEnds sig g c d of
        Is2 (TPi _ _ _ a1 b1) (TPi _ _ _ a2 b2) -> case coEnds sig g arg darg of
            Is2 t1 t2 -> case coRegularity sig g c ws wg d of
                CoEndKinds (KPi _ _ _ kb1) (KPi _ _ _ kb2) ->
                    let kt1' = relWkKind g kt1
                        kt2' = relWkKind g kt2
                     in case (kindedCanon t1 kt1', kindedCanon t2 kt2', relIdem g) of
                            (Refl, Refl, Refl) ->
                                let hb1 = kindSubst sig Zero (ERet a1 : relCtx g) (relCtx g) (RANom (CoRefl unitBody)) (unreflect t1) b1 (SZ (Is (ERet a1)) (HitRet (Is (unreflect t1)) (unreflectTyping (relCtx g) t1 kt1'))) kb1
                                    hb2 = kindSubst sig Zero (ERet a2 : relCtx g) (relCtx g) (RANom (CoRefl unitBody)) (unreflect t2) b2 (SZ (Is (ERet a2)) (HitRet (Is (unreflect t2)) (unreflectTyping (relCtx g) t2 kt2'))) kb2
                                 in case (kindUnique h1 hb1, kindUnique h2 hb2) of
                                        (Refl, Refl) -> joinNomRefl
completeCoKindDevoid sig _ g (CoCoInst c c1 c2) ws _ wg _ (CCoInst d dc1 dc2) KCCCoInst h1 h2 =
    case coEnds sig g c d of
        Is2 (TCoArr l1 r1 b1) (TCoArr l2 r2 b2) -> case coRegularity sig g c ws wg d of
            CoEndKinds (KCoArr _ _ kb1) (KCoArr _ _ kb2) ->
                let hb1 = kindSubst sig Zero (ECoer l1 r1 : relCtx g) (relCtx g) (RANom c1) (ETy unitBody) b1 (SZ (Is (ECoer l1 r1)) (HitCoer (Is c1) (relWkCo g dc1))) kb1
                    hb2 = kindSubst sig Zero (ECoer l2 r2 : relCtx g) (relCtx g) (RANom c2) (ETy unitBody) b2 (SZ (Is (ECoer l2 r2)) (HitCoer (Is c2) (relWkCo g dc2))) kb2
                 in case (kindUnique h1 hb1, kindUnique h2 hb2) of
                        (Refl, Refl) -> joinNomRefl
completeCoKindDevoid sig rt g (CoGReflFun _ kco) ws lr _ (DCGReflFun adk) (CGReflFun hc@(KCast _ hu dk)) KCCGReflFun h1 h2 =
    case kindUnique h1 (relWkKind g hu) of
        Refl -> case kindUnique h2 (relWkKind g hc) of
            Refl -> completeKCoDevoid sig rt g kco ws lr adk dk
completeCoKindDevoid sig rt g (CoGRefl _ co) ws lr _ (DCGRefl adc) (CGRefl ht dco hcast) KCCGRefl h1 h2 =
    case coEnds sig g co dco of
        Is2 a1 a2 -> case kindUnique h1 (relWkKind g ht) of
            Refl -> case kindUnique h2 (relWkKind g hcast) of
                Refl -> joinNomKTy a1 a2 (completeNDevoid sig rt g co ws lr adc dco)
completeCoKindDevoid sig rt g (CoKindDom kco) ws lr wg (DCKindDom adk) (CKindDom dk) (KCCKindDom ok) h1 h2 =
    completeKCoDomDevoid sig rt g kco ws lr wg adk dk ok h1 h2
completeCoKindDevoid sig rt g (CoLam tm mp ca cb) ws lr wg (DCLam ada adb) (CLam _ da ka1 _ db du1 _ du2 fr2) (KCCLam da' okb) (KTm d1 _) (KTm d2 _) =
    case coUnique da da' of
        CoEndsEq Refl Refl -> case coEnds sig g ca da of
            Is2 a1 a2 -> case coEnds sig (ETerm a1 : g) cb db of
                Is2 u1 u2 -> case typeOfD sig (ETerm a1 : relCtx g) (unreflect u1) du1 of
                    Is r1 -> case typeOfD sig (ETerm a1 : relCtx g) (unreflect u2) du2 of
                        Is r2 -> case relIdem g of
                            Refl -> case d1 of
                                TyLam _ _ du1' _ -> case tyUnique du1' du1 of
                                    Refl -> case d2 of
                                        TyLam _ _ du2' _ ->
                                            let du2Adj = adjustLamBodyTyFresh sig (relCtx g) a1 a2 ca (unreflect u2) r2 (relWkCo g da) (relWkKind g ka1) du2 fr2
                                             in case tyUnique du2' du2Adj of
                                                    Refl ->
                                                        let wg' = ExtendCtx (TermEntry (LiftedResult ka1)) wg
                                                            h1' = reflectKind sig (ETerm a1 : relCtx g) (unreflect u1) du1
                                                            h2' = reflectKind sig (ETerm a1 : relCtx g) (unreflect u2) du2
                                                         in case coRegularity sig (ETerm a1 : g) cb ws wg' db of
                                                                CoEndKinds hu1 hu2 -> case (kindedCanon u1 hu1, kindedCanon u2 hu2) of
                                                                    (Refl, Refl) ->
                                                                        let jr = unJoinNomKTy r1 r2 (completeCoKindDevoid sig rt (ETerm a1 : g) cb ws lr wg' adb db okb h1' h2')
                                                                            ja = completeNDevoid sig rt g ca ws lr ada da
                                                                         in case eraseLowerTy r1 of
                                                                                Refl -> case eraseLowerTy r2 of
                                                                                    Refl -> case eraseShiftTy Zero (lowerTy r1) of
                                                                                        Refl -> case eraseShiftTy Zero (lowerTy r2) of
                                                                                            Refl ->
                                                                                                joinNomKTy
                                                                                                    (TArr tm (TTm (EMatch Unmatchable)) mp a1 (lowerTy r1))
                                                                                                    (TArr tm (TTm (EMatch Unmatchable)) mp a2 (lowerTy r2))
                                                                                                    ( joinFunNom
                                                                                                        tm
                                                                                                        VisibleClass
                                                                                                        (UCon Zero (Succ Zero) [])
                                                                                                        (UCon Zero (Succ Zero) [])
                                                                                                        (eraseTy mp)
                                                                                                        (eraseTy mp)
                                                                                                        (eraseTy a1)
                                                                                                        (eraseTy a2)
                                                                                                        (shiftU Zero (eraseTy (lowerTy r1)))
                                                                                                        (shiftU Zero (eraseTy (lowerTy r2)))
                                                                                                        joinNomRefl
                                                                                                        joinNomRefl
                                                                                                        ja
                                                                                                        (joinNomShift Zero (eraseTy (lowerTy r1)) (eraseTy (lowerTy r2)) (joinNomSubst Zero (eraseTy unitBody) (eraseTy r1) (eraseTy r2) jr))
                                                                                                    )
completeCoKindDevoid sig rt g (CoLamR tm vl vr mp ca cb) ws lr wg (DCLamR ada adb) (CLamR sameVis _ da ka1 _ db _ du1 _ du2) (KCCLamR da' okb) (KTm d1 _) (KTm d2 _) =
    case coUnique da da' of
        CoEndsEq Refl Refl -> case coEnds sig g ca da of
            Is2 a1 a2 -> case coEnds sig (ERet a1 : g) cb db of
                Is2 u1 u2 -> case typeOfD sig (ERet a1 : relCtx g) (unreflect u1) du1 of
                    Is r1 -> case typeOfD sig (ERet a1 : relCtx g) (unreflect u2) du2 of
                        Is r2 -> case relIdem g of
                            Refl -> case d1 of
                                TyLamR _ _ _ du1' -> case tyUnique du1' du1 of
                                    Refl -> case d2 of
                                        TyLamR _ _ _ du2' ->
                                            let du2Adj = adjustLamRBodyTy sig (relCtx g) a1 a2 ca (unreflect u2) r2 (relWkCo g da) (relWkKind g ka1) du2
                                             in case tyUnique du2' du2Adj of
                                                    Refl ->
                                                        let wg' = ExtendCtx (RetEntry (LiftedResult ka1)) wg
                                                            h1' = reflectKind sig (ERet a1 : relCtx g) (unreflect u1) du1
                                                            h2' = reflectKind sig (ERet a1 : relCtx g) (unreflect u2) du2
                                                            arg = ECast (EVar Zero) (CoSym (shiftCo Zero ca))
                                                            r2' = instTm (shiftTy (Succ Zero) r2) arg
                                                         in case coRegularity sig (ERet a1 : g) cb ws wg' db of
                                                                CoEndKinds hu1 hu2 -> case (kindedCanon u1 hu1, kindedCanon u2 hu2) of
                                                                    (Refl, Refl) ->
                                                                        let jr = unJoinNomKTy r1 r2 (completeCoKindDevoid sig rt (ERet a1 : g) cb ws lr wg' adb db okb h1' h2')
                                                                            ja = completeNDevoid sig rt g ca ws lr ada da
                                                                         in case eraseMkRetFun tm vl mp a1 r1 of
                                                                                Refl -> case eraseMkRetFun tm vr mp a2 r2' of
                                                                                    Refl -> case eraseInstTm (shiftTy (Succ Zero) r2) arg of
                                                                                        Refl -> case eraseShiftTy (Succ Zero) r2 of
                                                                                            Refl -> case substSelfShiftU Zero (eraseTy r2) of
                                                                                                Refl -> case sameVisClass sameVis of
                                                                                                    Refl ->
                                                                                                        joinNomKTy
                                                                                                            (mkRetFun tm vl mp a1 r1)
                                                                                                            (mkRetFun tm vr mp a2 r2')
                                                                                                            ( joinFunNom
                                                                                                                tm
                                                                                                                (retClass vl)
                                                                                                                (UCon Zero (Succ Zero) [])
                                                                                                                (UCon Zero (Succ Zero) [])
                                                                                                                (eraseTy mp)
                                                                                                                (eraseTy mp)
                                                                                                                (eraseTy a1)
                                                                                                                (eraseTy a2)
                                                                                                                (eraseTy r1)
                                                                                                                (eraseTy r2)
                                                                                                                joinNomRefl
                                                                                                                joinNomRefl
                                                                                                                ja
                                                                                                                jr
                                                                                                            )
completeCoKindDevoid sig rt g (CoTLam tm kco cb) ws lr wg (DCTLam adk adb) (CTLam skt dk wk1 _ db _ du1 _ du2) (KCCTLam dk' okb) (KTm d1 _) (KTm d2 _) =
    case kcoUnique dk dk' of
        CoEndsEq Refl Refl -> case kcoEnds sig g kco dk of
            Is2 k1 k2 -> case coEnds sig (EType k1 : g) cb db of
                Is2 u1 u2 -> case typeOfD sig (EType k1 : relCtx g) (unreflect u1) du1 of
                    Is r1 -> case typeOfD sig (EType k1 : relCtx g) (unreflect u2) du2 of
                        Is r2 -> case relIdem g of
                            Refl -> case d1 of
                                TyTLam _ _ du1' -> case tyUnique du1' du1 of
                                    Refl -> case d2 of
                                        TyTLam _ _ du2' ->
                                            let du2Adj = adjustTLamBodyTy sig (relCtx g) k1 k2 kco (unreflect u2) r2 skt (relWkWfKind g wk1) (relWkKCo g dk) du2
                                             in case tyUnique du2' du2Adj of
                                                    Refl ->
                                                        let wg' = ExtendCtx (TypeEntry wk1) wg
                                                            h1' = relWkKind (EType k1 : relCtx g) (reflectKind sig (EType k1 : relCtx g) (unreflect u1) du1)
                                                            h2' = relWkKind (EType k1 : relCtx g) (reflectKind sig (EType k1 : relCtx g) (unreflect u2) du2)
                                                         in case coRegularity sig (EType k1 : g) cb ws wg' db of
                                                                CoEndKinds hu1 hu2 -> case (kindedCanon u1 hu1, kindedCanon u2 hu2) of
                                                                    (Refl, Refl) ->
                                                                        let jr = unJoinNomKTy r1 r2 (completeCoKindDevoid sig rt (EType k1 : g) cb ws lr wg' adb db okb h1' h2')
                                                                            jk = completeKCoDevoid sig rt g kco ws lr adk dk
                                                                         in case eraseAdjustAllBody k1 kco r2 of
                                                                                Refl ->
                                                                                    joinNomKTy
                                                                                        (TAll tm (TTm (EMatch Unmatchable)) k1 r1)
                                                                                        (TAll tm (TTm (EMatch Unmatchable)) k2 (adjustAllBody k1 kco r2))
                                                                                        ( joinNomNode
                                                                                            (Succ (Succ Zero))
                                                                                            (termModeTag tm)
                                                                                            [UNom (UCon Zero (Succ Zero) []), eraseKind k1, UBind (eraseTy r1)]
                                                                                            [UNom (UCon Zero (Succ Zero) []), eraseKind k2, UBind (eraseTy r2)]
                                                                                            (ACons2 joinNomRefl (ACons2 jk (ACons2 (joinNomBind jr) ANil2)))
                                                                                        )
completeCoKindDevoid sig rt g (CoCoLam e1 e2 cb) ws lr wg (DCCoLam ad1 ad2 adb) (CCoLam kt1 ks1 _ _ d1 d2 db adZero _ du1 kr2 du2) (KCCCoLam d1' d2' okb) (KTm dt1 _) (KTm dt2 _) =
    case coUnique d1 d1' of
        CoEndsEq Refl Refl -> case coUnique d2 d2' of
            CoEndsEq Refl Refl -> case coEnds sig g e1 d1 of
                Is2 t1 t2 -> case coEnds sig g e2 d2 of
                    Is2 s1 s2 -> case coEnds sig (ECoer t1 s1 : g) cb db of
                        Is2 u1 u2 -> case typeOfD sig (ECoer t1 s1 : relCtx g) (unreflect u1) du1 of
                            Is r1 -> case typeOfD sig (ECoer t1 s1 : relCtx g) (unreflect u2) du2 of
                                Is r2 -> case relIdem g of
                                    Refl -> case dt1 of
                                        TyCoLam _ _ _ du1' -> case tyUnique du1' du1 of
                                            Refl -> case dt2 of
                                                TyCoLam _ _ _ du2' ->
                                                    let du2Adj = adjustCoLamBodyTy sig (relCtx g) t1 s1 t2 s2 e1 e2 (unreflect u2) r2 (relWkCo g d1) (relWkCo g d2) du2
                                                     in case tyUnique du2' du2Adj of
                                                            Refl ->
                                                                let wg' = ExtendCtx (NomEntry kt1 ks1) wg
                                                                    h1' = reflectKind sig (ECoer t1 s1 : relCtx g) (unreflect u1) du1
                                                                    h2' = reflectKind sig (ECoer t1 s1 : relCtx g) (unreflect u2) du2
                                                                    eta = CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2))
                                                                    adb' = devoidUnion (True : []) (False : coerMask g) cb adZero adb
                                                                 in case coRegularity sig (ECoer t1 s1 : g) cb ws wg' db of
                                                                        CoEndKinds hu1 hu2 -> case (kindedCanon u1 hu1, kindedCanon u2 hu2) of
                                                                            (Refl, Refl) ->
                                                                                let jr = unJoinNomKTy r1 r2 (completeCoKindDevoid sig rt (ECoer t1 s1 : g) cb ws lr wg' adb' db okb h1' h2')
                                                                                    j1 = completeNDevoid sig rt g e1 ws lr ad1 d1
                                                                                    j2 = completeNDevoid sig rt g e2 ws lr ad2 d2
                                                                                 in case eraseInstCo (shiftTy (Succ Zero) r2) eta of
                                                                                        Refl -> case eraseShiftTy (Succ Zero) r2 of
                                                                                            Refl -> case coerUnusedKind @_ @_ @_ @(nthU [] Zero) sig Zero CAHere kr2 of
                                                                                                Refl ->
                                                                                                    joinNomKTy
                                                                                                        (TCoArr t1 s1 r1)
                                                                                                        (TCoArr t2 s2 (instCo (shiftTy (Succ Zero) r2) eta))
                                                                                                        ( joinNomNode
                                                                                                            (Succ (Succ (Succ (Succ Zero))))
                                                                                                            Zero
                                                                                                            [UNom (eraseTy t1), UNom (eraseTy s1), UBind (eraseTy r1)]
                                                                                                            [UNom (eraseTy t2), UNom (eraseTy s2), UBind (eraseTy r2)]
                                                                                                            (ACons2 (joinNomNom j1) (ACons2 (joinNomNom j2) (ACons2 (joinNomBind jr) ANil2)))
                                                                                                        )
completeCoKindDevoid sig rt g (CoFix ca _) ws lr _ (DCFix ada _) (CFix da _ _ _ _ _) KCCFix (KTm (TyFix _ _) _) (KTm (TyFix _ _) _) =
    case coEnds sig g ca da of
        Is2 a1 a2 -> joinNomKTy a1 a2 (completeNDevoid sig rt g ca ws lr ada da)
completeCoKindDevoid sig rt g (CoLet _ ca _ cb) ws lr wg (DCLet _ _ adb) (CLet _ da ka1 _ _ _ _ db du1 _ _ du2 fr2 _) (KCCLet da' okb) (KTm d1 _) (KTm d2 _) =
    case coUnique da da' of
        CoEndsEq Refl Refl -> case coEnds sig g ca da of
            Is2 a1 a2 -> case coEnds sig (ETerm a1 : g) cb db of
                Is2 u1 u2 -> case typeOfD sig (ETerm a1 : relCtx g) (unreflect u1) du1 of
                    Is r1 -> case typeOfD sig (ETerm a1 : relCtx g) (unreflect u2) du2 of
                        Is r2 -> case relIdem g of
                            Refl -> case d1 of
                                TyLet _ _ _ du1' _ _ -> case tyUnique du1' du1 of
                                    Refl -> case d2 of
                                        TyLet _ _ _ du2' _ _ ->
                                            let du2Adj = adjustLamBodyTyFresh sig (relCtx g) a1 a2 ca (unreflect u2) r2 (relWkCo g da) (relWkKind g ka1) du2 fr2
                                             in case tyUnique du2' du2Adj of
                                                    Refl ->
                                                        let wg' = ExtendCtx (TermEntry (LiftedResult ka1)) wg
                                                            h1' = reflectKind sig (ETerm a1 : relCtx g) (unreflect u1) du1
                                                            h2' = reflectKind sig (ETerm a1 : relCtx g) (unreflect u2) du2
                                                         in case coRegularity sig (ETerm a1 : g) cb ws wg' db of
                                                                CoEndKinds hu1 hu2 -> case (kindedCanon u1 hu1, kindedCanon u2 hu2) of
                                                                    (Refl, Refl) ->
                                                                        let jr = unJoinNomKTy r1 r2 (completeCoKindDevoid sig rt (ETerm a1 : g) cb ws lr wg' adb db okb h1' h2')
                                                                         in case eraseLowerTy r1 of
                                                                                Refl -> case eraseLowerTy r2 of
                                                                                    Refl ->
                                                                                        joinNomKTy
                                                                                            (lowerTy r1)
                                                                                            (lowerTy r2)
                                                                                            (joinNomSubst Zero (eraseTy unitBody) (eraseTy r1) (eraseTy r2) jr)
completeCoKindDevoid sig rt g (CoAbsurd dr _ _) ws lr _ (DCAbsurd adr _ _) (CAbsurd ddr _ _ _ _ _ _) KCCAbsurd (KTm (TyAbsurd _ _ _) _) (KTm (TyAbsurd _ _ _) _) =
    case coEnds sig g dr ddr of
        Is2 r1 r2 -> joinNomKTy r1 r2 (completeNDevoid sig rt g dr ws lr adr ddr)
completeCoKindDevoid _ _ _ (CoSizeUp _) _ _ _ _ (CSizeUp _ _ _) KCCSizeUp (KSizeUp _) (KSizeUp _) = joinNomRefl
completeCoKindDevoid sig _ g (CoSizeUpDom c) ws _ wg _ (CSizeUpDom d) KCCSizeUpDom h1 h2 =
    case coRegularity sig g c ws wg d of
        CoEndKinds (KSizeUp hi1) (KSizeUp hi2) -> case (kindUnique h1 hi1, kindUnique h2 hi2) of (Refl, Refl) -> joinNomRefl
completeCoKindDevoid _ _ _ (CoSizeMax _ _) _ _ _ _ (CSizeMax _ _ _ _ _ _) KCCSizeMax (KSizeMax _ _) (KSizeMax _ _) = joinNomRefl
completeCoKindDevoid _ _ _ (CoSizeFin _) _ _ _ _ (CSizeFin _ _ _) KCCSizeFin (KSizeFin _) (KSizeFin _) = joinNomRefl
completeCoKindDevoid sig _ g (CoSizeFinDom c) ws _ wg _ (CSizeFinDom d) KCCSizeFinDom h1 h2 =
    case coRegularity sig g c ws wg d of
        CoEndKinds (KSizeFin hi1) (KSizeFin hi2) -> case (kindUnique h1 hi1, kindUnique h2 hi2) of (Refl, Refl) -> joinNomRefl
completeCoKindDevoid _ _ _ (CoSizeLt _ _ _) _ _ _ _ (CSizeLt _ _ _ _ _ _) KCCSizeLt (KSizeLt _ _) (KSizeLt _ _) = joinNomRefl
completeCoKindDevoid _ _ _ (CoSizeLe _ _ _) _ _ _ _ (CSizeLe _ _ _ _ _ _) KCCSizeLe (KSizeLe _ _) (KSizeLe _ _) = joinNomRefl
completeCoKindDevoid sig _ g (CoSizeOrdL c) ws _ wg _ (CSizeOrdLtL d) KCCSizeOrdL h1 h2 =
    case coRegularity sig g c ws wg d of
        CoEndKinds (KSizeLt hi1 _) (KSizeLt hi2 _) -> case (kindUnique h1 hi1, kindUnique h2 hi2) of (Refl, Refl) -> joinNomRefl
completeCoKindDevoid sig rt g (CoSizeOrdL c) ws lr wg (DCSizeOrdL ad) (CSizeOrdLeL d) KCCSizeOrdL h1 h2 =
    case coEnds sig g c d of
        Is2 (TSizeLe s1 i1 j1) (TSizeLe s2 i2 j2) ->
            case nodeJoinNom [UNom (eraseTy i1), UNom (eraseTy j1)] [UNom (eraseTy i2), UNom (eraseTy j2)] (completeNDevoid sig rt g c ws lr ad d) of
                NodeJoinNom _ -> case sizeSortTagInj s1 s2 Refl of
                    Refl -> case coRegularity sig g c ws wg d of
                        CoEndKinds (KSizeLe hi1 _) (KSizeLe hi2 _) ->
                            case (kindUnique h1 hi1, kindUnique h2 hi2) of (Refl, Refl) -> joinNomRefl
completeCoKindDevoid sig rt g (CoSizeOrdR c) ws lr wg (DCSizeOrdR ad) (CSizeOrdLtR d) KCCSizeOrdR h1 h2 =
    case coEnds sig g c d of
        Is2 (TSizeLt s1 i1 j1) (TSizeLt s2 i2 j2) ->
            case nodeJoinNom [UNom (eraseTy i1), UNom (eraseTy j1)] [UNom (eraseTy i2), UNom (eraseTy j2)] (completeNDevoid sig rt g c ws lr ad d) of
                NodeJoinNom _ -> case sizeSortTagInj s1 s2 Refl of
                    Refl -> case coRegularity sig g c ws wg d of
                        CoEndKinds (KSizeLt _ hj1) (KSizeLt _ hj2) ->
                            case (kindUnique h1 hj1, kindUnique h2 hj2) of (Refl, Refl) -> joinNomRefl
completeCoKindDevoid sig rt g (CoSizeOrdR c) ws lr wg (DCSizeOrdR ad) (CSizeOrdLeR d) KCCSizeOrdR h1 h2 =
    case coEnds sig g c d of
        Is2 (TSizeLe s1 i1 j1) (TSizeLe s2 i2 j2) ->
            case nodeJoinNom [UNom (eraseTy i1), UNom (eraseTy j1)] [UNom (eraseTy i2), UNom (eraseTy j2)] (completeNDevoid sig rt g c ws lr ad d) of
                NodeJoinNom _ -> case sizeSortTagInj s1 s2 Refl of
                    Refl -> case coRegularity sig g c ws wg d of
                        CoEndKinds (KSizeLe _ hj1) (KSizeLe _ hj2) ->
                            case (kindUnique h1 hj1, kindUnique h2 hj2) of (Refl, Refl) -> joinNomRefl
completeCoKindDevoid _ _ _ (CoSizeSub _ _) _ _ _ _ (CSizeSub _ _ _ _ _ _) KCCSizeSub (KSizeSub _ _) (KSizeSub _ _) = joinNomRefl
completeCoKindDevoid sig _ g (CoSizeSubL c) ws _ wg _ (CSizeSubL d) KCCSizeSubL h1 h2 =
    case coRegularity sig g c ws wg d of
        CoEndKinds (KSizeSub ha1 _) (KSizeSub ha2 _) -> case (kindUnique h1 ha1, kindUnique h2 ha2) of (Refl, Refl) -> joinNomRefl
completeCoKindDevoid sig _ g (CoSizeSubR c) ws _ wg _ (CSizeSubR d) KCCSizeSubR h1 h2 =
    case coRegularity sig g c ws wg d of
        CoEndKinds (KSizeSub _ hb1) (KSizeSub _ hb2) -> case (kindUnique h1 hb1, kindUnique h2 hb2) of (Refl, Refl) -> joinNomRefl
completeCoKindDevoid _ _ _ (CoDelayed _ _ _) _ _ _ _ (CDelayed _ _ _ _ _ _) KCCDelayed (KDelayed _ _) (KDelayed _ _) = joinNomRefl
completeCoKindDevoid sig rt g (CoDelayedSize r) ws lr wg (DCDelayedSize ad) (CDelayedSize d) KCCDelayedSize h1 h2 =
    case rcoEnds sig g r d of
        Is2 u1 u2 -> case delayedParts (Is u1) of
            DelayedParts s1 i1 f1 -> case delayedParts (Is u2) of
                DelayedParts s2 i2 f2 ->
                    case nodeJoinRepSucc sig rt [UNom (eraseTy i1), UNom (eraseTy f1)] [UNom (eraseTy i2), UNom (eraseTy f2)] (completeRDevoid sig rt g r ws lr ad d) of
                        NodeJoinRepSucc _ -> case sizeSortTagInj s1 s2 Refl of
                            Refl -> case rcoRegularity sig g r ws wg d of
                                CoEndKinds (KDelayed hi1 _) (KDelayed hi2 _) ->
                                    case (kindUnique h1 hi1, kindUnique h2 hi2) of (Refl, Refl) -> joinNomRefl
completeCoKindDevoid sig rt g (CoDelayedFn r) ws lr _ (DCDelayedFn ad) (CDelayedFn d) (KCCDelayedFn nc d' nh1 nh2) h1 h2 =
    case rcoUnique d d' of
        CoEndsEq Refl Refl -> case rcoEnds sig g r d of
            Is2 u1 u2 -> case delayedParts (Is u1) of
                DelayedParts _ i1 f1 -> case delayedParts (Is u2) of
                    DelayedParts _ i2 f2 ->
                        case nodeJoinRepSucc sig rt [UNom (eraseTy i1), UNom (eraseTy f1)] [UNom (eraseTy i2), UNom (eraseTy f2)] (completeRDevoid sig rt g r ws lr ad d) of
                            NodeJoinRepSucc (ACons2 _ (ACons2 jf _)) ->
                                joinNomHigherKind sig rt (relCtx g) f1 f2 ws lr nc nh1 nh2 h1 h2 (nomJoinFromRep jf)
completeCoKindDevoid _ _ _ (CoSizeArr _ _) _ _ _ _ (CSizeArr _ _ _ _ _ _) KCCSizeArr (KSizeArr _ _) (KSizeArr _ _) = joinNomRefl
completeCoKindDevoid sig _ g (CoSizeArrDom r) ws _ wg _ (CSizeArrDom d) KCCSizeArrDom h1 h2 =
    case rcoRegularity sig g r ws wg d of
        CoEndKinds (KSizeArr hp1 _) (KSizeArr hp2 _) -> case (kindUnique h1 hp1, kindUnique h2 hp2) of (Refl, Refl) -> joinNomRefl
completeCoKindDevoid sig _ g (CoSizeArrCod c) ws _ wg _ (CSizeArrCod d) KCCSizeArrCod h1 h2 =
    case coRegularity sig g c ws wg d of
        CoEndKinds (KSizeArr _ hb1) (KSizeArr _ hb2) -> case (kindUnique h1 hb1, kindUnique h2 hb2) of (Refl, Refl) -> joinNomRefl

-- | Coercion-free wrapper for 'completeCoKindDevoid' (Lemma C.62 part 2).
completeCoKind ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (co :: Co) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    NoCoer g ->
    CoHas sig g co t1 t2 ->
    KindCompleteCo sig g co ->
    HasKind sig (relCtx g) t1 k1 ->
    HasKind sig (relCtx g) t2 k2 ->
    JoinNom sig (eraseKind k1) (eraseKind k2)
completeCoKind sig rt g co ws lr wg nc =
    completeCoKindDevoid sig rt g co ws lr wg (noCoerDevoid g nc co)

-- | Standalone kind joinability for 'CAppL' on any non-hidden spine heads.
completeAppLKind ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (co :: Co) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    NoCoer g ->
    NoCoer (relCtx g) ->
    CoHas sig g (CoAppL co) f1 f2 ->
    NoHiddenSpine f1 ->
    NoHiddenSpine f2 ->
    HasKind sig (relCtx g) f1 k1 ->
    HasKind sig (relCtx g) f2 k2 ->
    JoinNom sig (eraseKind k1) (eraseKind k2)
completeAppLKind sig rt g co ws lr wg nc ncRel d@(CAppL _ _ dInner) nh1 nh2 =
    completeCoKind sig rt g (CoAppL co) ws lr wg nc d (KCCAppLNoHidden ncRel dInner nh1 nh2)

-- | Standalone kind joinability for 'CAppR' on any non-hidden spine heads.
completeAppRKind ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (co :: Co) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    NoCoer g ->
    NoCoer (relCtx g) ->
    CoHas sig g co (TApp f1 a1) (TApp f2 a2) ->
    CoHas sig g (CoAppR co) a1 a2 ->
    NoHiddenSpine f1 ->
    NoHiddenSpine f2 ->
    HasKind sig (relCtx g) a1 k1 ->
    HasKind sig (relCtx g) a2 k2 ->
    JoinNom sig (eraseKind k1) (eraseKind k2)
completeAppRKind sig rt g co ws lr wg nc ncRel dInner d nh1 nh2 =
    completeCoKind sig rt g (CoAppR co) ws lr wg nc d (KCCAppRNoHidden ncRel dInner nh1 nh2)

-- | Standalone kind joinability for 'CDelayedFn' on any non-hidden size-indexed families.
completeDelayedFnKind ::
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (rco :: RCo) ->
    WfSig sig ->
    LeastRoles sig rt ->
    WfCtx sig g ->
    NoCoer g ->
    NoCoer (relCtx g) ->
    CoHas sig g (CoDelayedFn rco) f1 f2 ->
    NoHiddenSpine f1 ->
    NoHiddenSpine f2 ->
    HasKind sig (relCtx g) f1 k1 ->
    HasKind sig (relCtx g) f2 k2 ->
    JoinNom sig (eraseKind k1) (eraseKind k2)
completeDelayedFnKind sig rt g rco ws lr wg nc ncRel d@(CDelayedFn dInner) nh1 nh2 =
    completeCoKind sig rt g (CoDelayedFn rco) ws lr wg nc d (KCCDelayedFn ncRel dInner nh1 nh2)

--------------------------------------------------------------------------------
-- Part 5: Machine-checked counterexample to unrestricted Lemma C.62 part 2
--------------------------------------------------------------------------------

{- | Dependent-field signature:
  * 0: @data Unit = MkUnit@
  * 1: @newtype Age = MkAge Unit@
  * 2: @data Box (a :: Type) = MkBox (x :: a) (c :: x ~N x)@
-}
c62BoxSig :: Sig
c62BoxSig =
    [ MkDecl [] [MkCon []]
    , MkNewDecl [] (TCon Zero)
    , MkDecl [KType] [MkCon [SField TMultMany (TVar Zero), SEq (MkEqn (TVar Zero) (TVar Zero))]]
    ]

-- | Least sound role table of 'c62BoxSig': @Box@ receives @[RNom]@ under strengthened 'RSField'.
c62BoxRT :: RoleTable
c62BoxRT = [[], [], [RNom]]

-- | Well-formedness proof for 'c62BoxSig'.
c62BoxWfSig :: WfSig c62BoxSig
c62BoxWfSig =
    WfDeclsCons
        WfKindsNil
        (WfConsCons (WfCon WfSlotsNil) WfConsNil)
        ( WfDeclsNew
            (WfNew WfKindsNil (KCon LHere) (I.ImageTy (Is (I.TCon Zero :: I.Ty (I.Bounds Zero Zero))) Refl))
            ( WfDeclsCons
                (WfKindsCons WfKType (I.ImageK (Is (I.KType :: I.Kind (I.Bounds Zero Zero))) Refl) WfKindsNil)
                ( WfConsCons
                    ( WfCon
                        ( WfSlotsField
                            KMultMany
                            (I.ImageTy (Is (I.TMultMany :: I.Ty (I.Bounds (Succ Zero) (Succ Zero)))) Refl)
                            (KVarT EHere)
                            (I.ImageTy (Is (I.TVar FZ :: I.Ty (I.Bounds (Succ Zero) (Succ Zero)))) Refl)
                            ( WfSlotsEq
                                (KVarR EHere)
                                (KVarR EHere)
                                (I.ImageTy (Is (I.TVar FZ :: I.Ty (I.Bounds (Succ (Succ Zero)) (Succ (Succ Zero))))) Refl)
                                (I.ImageTy (Is (I.TVar FZ :: I.Ty (I.Bounds (Succ (Succ Zero)) (Succ (Succ Zero))))) Refl)
                                WfSlotsNil
                            )
                        )
                    )
                    WfConsNil
                )
                WfDeclsNil
            )
        )

-- | Soundness of 'c62BoxRT' for 'c62BoxSig' under strengthened 'RSField'.
c62BoxRolesSig :: RolesSig c62BoxSig c62BoxRT
c62BoxRolesSig =
    RolesDecl
        RKNil
        (RCCons RSNil RCNil)
        ( RolesNew
            RKNil
            RTCon
            ( RolesDecl
                (RKCons RKType RKNil)
                ( RCCons
                    ( RSField
                        RTMultMany
                        (RTVar LHere RGNom)
                        (RSEq (RTVar LHere RGNom) (RTVar LHere RGNom) RSNil)
                    )
                    RCNil
                )
                RolesNil
            )
        )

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

-- | A constructor application spine cannot equal a type variable.
roleArgsAppNotVar :: forall f u x a rt rs us drs req r'. RoleTy rt rs u r' -> RoleArgs rt rs us drs req -> applyTyArgs (TApp f u) us :~: TVar x -> a
roleArgsAppNotVar _ RANil eq = case eq of {}
roleArgsAppNotVar _ (RACons rtv rest) eq = roleArgsAppNotVar @(TApp f u) @_ @x rtv rest eq

-- | A constructor spine cannot equal a type variable.
roleArgsConNotVar :: forall d x a rt rs us drs req. Lookup rt d drs -> RoleArgs rt rs us drs req -> applyTyArgs (TCon d) us :~: TVar x -> a
roleArgsConNotVar _ RANil eq = case eq of {}
roleArgsConNotVar _ (RACons rtv rest) eq = roleArgsAppNotVar @(TCon d) @_ @x rtv rest eq

-- | Under strengthened 'RSField', @Box@ cannot accept representational role @[RRep]@.
c62BoxRepUnsound :: RolesSig c62BoxSig [[], [], [RRep]] -> r
c62BoxRepUnsound rs = case rs of
    RolesDecl RKNil _ (RolesNew RKNil _ (RolesDecl (RKCons RKType RKNil) (RCCons (RSField _ (RTVar LHere rge) _) RCNil) RolesNil)) ->
        case rge of {}
    RolesDecl RKNil _ (RolesNew RKNil _ (RolesDecl (RKCons RKType RKNil) (RCCons (RSField _ (RTDApp ld ra) _) RCNil) RolesNil)) ->
        roleArgsConNotVar ld ra Refl

-- | 'c62BoxRT' (@[[], [], [RNom]]@) is the least sound role table of 'c62BoxSig'.
c62BoxLeastRoles :: LeastRoles c62BoxSig c62BoxRT
c62BoxLeastRoles = MkLeastRoles c62BoxRolesSig $ \rs' -> case rs' of
    RolesDecl RKNil _ (RolesNew RKNil _ (RolesDecl (RKCons RKType RKNil) (RCCons (RSField _ (RTVar LHere rge) _) RCNil) RolesNil)) ->
        ListLECons ListLENil (ListLECons ListLENil (ListLECons (ListLECons (MkRoleLe rge) ListLENil) ListLENil))
    RolesDecl RKNil _ (RolesNew RKNil _ (RolesDecl (RKCons RKType RKNil) (RCCons (RSField _ (RTDApp ld ra) _) RCNil) RolesNil)) ->
        roleArgsConNotVar ld ra Refl

-- | Value @MkUnit :: Unit@.
c62UnitVal :: Expr
c62UnitVal = ECon Zero Zero [] [] [] [] []

-- | Closed representational coercion @Box Unit ~R Box Unit@ at nominal argument role.
c62BoxUnitRCo :: RCo
c62BoxUnitRCo = RCoCon (Succ (Succ Zero)) [RANom (CoRefl (TCon Zero))]

-- | Closed nominal coercion term produced by 'CFieldR' at 'SAEqL' of @Box Unit@.
c62BoxUnitFieldCoTerm :: Co
c62BoxUnitFieldCoTerm = CoFieldR Zero (Succ Zero) [] [RANom (CoRefl (TPro Zero Zero [] []))] [c62UnitVal] c62BoxUnitRCo

-- | Closed kinding @TPro Zero Zero [] [] :: KTy Unit@ in 'c62BoxSig'.
c62BoxUnitKind :: HasKind c62BoxSig [] (TPro Zero Zero [] []) (KTy (TCon Zero))
c62BoxUnitKind = KPro (LookupAlg LHere AlgInd) KArgsNil LHere FieldsOfNil KFieldsNil

-- | Closed 'CFieldR' derivation on @Box Unit@ in 'c62BoxSig'.
c62BoxUnitFieldCo :: CoHas c62BoxSig [] c62BoxUnitFieldCoTerm (TPro Zero Zero [] []) (TTm (ECastR c62UnitVal (RCoField Zero Zero [] [RANom (CoRefl (TPro Zero Zero [] []))] [c62UnitVal] c62BoxUnitRCo)))
c62BoxUnitFieldCo =
    let dUnit :: HasTypeM Irrel c62BoxSig [] c62UnitVal (TCon Zero)
        dUnit = TyCon (LookupAlg LHere AlgInd) LHere KArgsNil SlotsNil
        dBoxUnit :: HasKind c62BoxSig [] (TApp (TCon (Succ (Succ Zero))) (TCon Zero)) KType
        dBoxUnit = KApp (KCon (LThere (LThere LHere))) (KCon LHere) TRKType
        dBoxRCo :: RCoHas c62BoxSig [] c62BoxUnitRCo (TApp (TCon (Succ (Succ Zero))) (TCon Zero)) (TApp (TCon (Succ (Succ Zero))) (TCon Zero))
        dBoxRCo = RCCon c62BoxRolesSig (LThere (LThere LHere)) (RCoArgsNom (CRefl (KCon LHere)) RCoArgsNil) dBoxUnit dBoxUnit
        dSlots ::
            SlotsOkM
                Irrel
                c62BoxSig
                []
                [SField TMultMany (TVar Zero), SEq (MkEqn (TVar Zero) (TVar Zero))]
                []
                [RANom (CoRefl (TPro Zero Zero [] []))]
                [c62UnitVal]
                [ArgTy (TCon Zero)]
        dSlots = SlotsField dUnit (SlotsEq (CRefl c62BoxUnitKind) SlotsNil)
     in CFieldR
            dBoxRCo
            Refl
            Refl
            (LookupAlg (LThere (LThere LHere)) AlgInd)
            LHere
            Refl
            Refl
            (SAFieldThere SAEqL)
            dSlots
            Refl
            Refl

{- | Lambda-annotation signature:
  * 0: @data Unit = MkUnit@
  * 1: @newtype Age = MkAge Unit@
  * 2: @data LamBox (a :: Type) = MkLamBox (c :: (\(_ :: a) -> MkUnit) ~N (\(_ :: a) -> MkUnit))@
-}
c62LamBoxSig :: Sig
c62LamBoxSig =
    [ MkDecl [] [MkCon []]
    , MkNewDecl [] (TCon Zero)
    , MkDecl
        [KType]
        [ MkCon
            [ SEq
                ( MkEqn
                    (TTm (ELam ModeP TMultMany (TVar Zero) c62UnitVal))
                    (TTm (ELam ModeP TMultMany (TVar Zero) c62UnitVal))
                )
            ]
        ]
    ]

-- | Least sound role table of 'c62LamBoxSig': @LamBox@ receives @[RNom]@ under strengthened 'RELam'.
c62LamBoxRT :: RoleTable
c62LamBoxRT = [[], [], [RNom]]

-- | Well-formedness proof for 'c62LamBoxSig'.
c62LamBoxWfSig :: WfSig c62LamBoxSig
c62LamBoxWfSig =
    let hkLam ::
            HasKind
                c62LamBoxSig
                [EType KType]
                (TTm (ELam ModeP TMultMany (TVar Zero) c62UnitVal))
                (KTy (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TCon Zero)))
        hkLam =
            KTm
                ( TyLam
                    KMultMany
                    (KVarT EHere)
                    (TyCon (LookupAlg LHere AlgInd) LHere KArgsNil SlotsNil)
                    (FreshTyFlag Zero (TCon Zero) Refl)
                )
                Refl
        lamImg :: I.ImageTy (I.Bounds (Succ Zero) (Succ Zero)) (TTm (ELam ModeP TMultMany (TVar Zero) c62UnitVal))
        lamImg = I.ImageTy (Is (I.TTm (I.ELam ModeP I.TMultMany (I.TVar FZ) (I.ECon Zero Zero [] [] [] [] [])))) Refl
     in WfDeclsCons
            WfKindsNil
            (WfConsCons (WfCon WfSlotsNil) WfConsNil)
            ( WfDeclsNew
                (WfNew WfKindsNil (KCon LHere) (I.ImageTy (Is (I.TCon Zero :: I.Ty (I.Bounds Zero Zero))) Refl))
                ( WfDeclsCons
                    (WfKindsCons WfKType (I.ImageK (Is (I.KType :: I.Kind (I.Bounds Zero Zero))) Refl) WfKindsNil)
                    ( WfConsCons
                        (WfCon (WfSlotsEq hkLam hkLam lamImg lamImg WfSlotsNil))
                        WfConsNil
                    )
                    WfDeclsNil
                )
            )

-- | Soundness of 'c62LamBoxRT' for 'c62LamBoxSig' under strengthened 'RELam'.
c62LamBoxRolesSig :: RolesSig c62LamBoxSig c62LamBoxRT
c62LamBoxRolesSig =
    RolesDecl
        RKNil
        (RCCons RSNil RCNil)
        ( RolesNew
            RKNil
            RTCon
            ( RolesDecl
                (RKCons RKType RKNil)
                ( RCCons
                    ( RSEq
                        (RTTm (RELam RTMultMany (RTVar LHere RGNom) (RECon RTysNil RTysNil REsNil)))
                        (RTTm (RELam RTMultMany (RTVar LHere RGNom) (RECon RTysNil RTysNil REsNil)))
                        RSNil
                    )
                    RCNil
                )
                RolesNil
            )
        )

-- | Under strengthened 'RELam', @LamBox@ cannot accept phantom role @[RPhant]@.
c62LamBoxPhantUnsound :: RolesSig c62LamBoxSig [[], [], [RPhant]] -> r
c62LamBoxPhantUnsound rs = case rs of
    RolesDecl RKNil _ (RolesNew RKNil _ (RolesDecl (RKCons RKType RKNil) (RCCons (RSEq (RTTm (RELam _ (RTVar LHere rge) _)) _ _) RCNil) RolesNil)) ->
        case rge of {}
    RolesDecl RKNil _ (RolesNew RKNil _ (RolesDecl (RKCons RKType RKNil) (RCCons (RSEq (RTTm (RELam _ (RTDApp ld ra) _)) _ _) RCNil) RolesNil)) ->
        roleArgsConNotVar ld ra Refl
    RolesDecl RKNil _ (RolesNew RKNil _ (RolesDecl (RKCons RKType RKNil) (RCCons (RSEq (RTDApp ld ra) _ _) RCNil) RolesNil)) ->
        roleArgsConNotTm ld ra Refl

-- | Under strengthened 'RELam', @LamBox@ cannot accept representational role @[RRep]@.
c62LamBoxRepUnsound :: RolesSig c62LamBoxSig [[], [], [RRep]] -> r
c62LamBoxRepUnsound rs = case rs of
    RolesDecl RKNil _ (RolesNew RKNil _ (RolesDecl (RKCons RKType RKNil) (RCCons (RSEq (RTTm (RELam _ (RTVar LHere rge) _)) _ _) RCNil) RolesNil)) ->
        case rge of {}
    RolesDecl RKNil _ (RolesNew RKNil _ (RolesDecl (RKCons RKType RKNil) (RCCons (RSEq (RTTm (RELam _ (RTDApp ld ra) _)) _ _) RCNil) RolesNil)) ->
        roleArgsConNotVar ld ra Refl
    RolesDecl RKNil _ (RolesNew RKNil _ (RolesDecl (RKCons RKType RKNil) (RCCons (RSEq (RTDApp ld ra) _ _) RCNil) RolesNil)) ->
        roleArgsConNotTm ld ra Refl

-- | A constructor application spine cannot equal a 'TTm' expression type.
roleArgsAppNotTm :: forall f u e a rt rs us drs req r'. RoleTy rt rs u r' -> RoleArgs rt rs us drs req -> applyTyArgs (TApp f u) us :~: TTm e -> a
roleArgsAppNotTm _ RANil eq = case eq of {}
roleArgsAppNotTm _ (RACons rtv rest) eq = roleArgsAppNotTm @(TApp f u) @_ @e rtv rest eq

-- | A constructor spine cannot equal a 'TTm' expression type.
roleArgsConNotTm :: forall d e a rt rs us drs req. Lookup rt d drs -> RoleArgs rt rs us drs req -> applyTyArgs (TCon d) us :~: TTm e -> a
roleArgsConNotTm _ RANil eq = case eq of {}
roleArgsConNotTm _ (RACons rtv rest) eq = roleArgsAppNotTm @(TCon d) @_ @e rtv rest eq

-- | 'c62LamBoxRT' (@[[], [], [RNom]]@) is the least sound role table of 'c62LamBoxSig'.
c62LamBoxLeastRoles :: LeastRoles c62LamBoxSig c62LamBoxRT
c62LamBoxLeastRoles = MkLeastRoles c62LamBoxRolesSig $ \rs' -> case rs' of
    RolesDecl RKNil _ (RolesNew RKNil _ (RolesDecl (RKCons RKType RKNil) (RCCons (RSEq (RTTm (RELam _ (RTVar LHere rge) _)) _ _) RCNil) RolesNil)) ->
        ListLECons ListLENil (ListLECons ListLENil (ListLECons (ListLECons (MkRoleLe rge) ListLENil) ListLENil))
    RolesDecl RKNil _ (RolesNew RKNil _ (RolesDecl (RKCons RKType RKNil) (RCCons (RSEq (RTTm (RELam _ (RTDApp ld ra) _)) _ _) RCNil) RolesNil)) ->
        roleArgsConNotVar ld ra Refl
    RolesDecl RKNil _ (RolesNew RKNil _ (RolesDecl (RKCons RKType RKNil) (RCCons (RSEq (RTDApp ld ra) _ _) RCNil) RolesNil)) ->
        roleArgsConNotTm ld ra Refl

-- | Representational cast expression used in 'c62CastRBoxSig'.
c62CastRBoxExpr :: Expr
c62CastRBoxExpr =
    ECastR
        (ECon Zero Zero (TMatchability : []) [] [] [] [])
        (RCoCon Zero (RAPhant TMatchability (TVar Zero) : []))

{- | Representational-cast signature:
  * 0: @data Phant (x :: Type) = MkPhant@
  * 1: @data CastRBox (a :: Type) = MkCRB (c :: TTm (ECastR (MkPhant @Matchability) (RCoCon Phant [RAPhant Matchability a])) ~N ...)@
-}
c62CastRBoxSig :: Sig
c62CastRBoxSig =
    MkDecl (KType : []) (MkCon [] : [])
        : MkDecl (KType : []) (MkCon (SEq (MkEqn (TTm c62CastRBoxExpr) (TTm c62CastRBoxExpr)) : []) : [])
        : []

-- | Least sound role table of 'c62CastRBoxSig': @Phant@ is @[RPhant]@ and @CastRBox@ is @[RNom]@.
c62CastRBoxRT :: RoleTable
c62CastRBoxRT = [[RPhant], [RNom]]

-- | Soundness of 'c62CastRBoxRT' for 'c62CastRBoxSig' under strengthened 'RECastR'/'RoleRCo'.
c62CastRBoxRolesSig :: RolesSig c62CastRBoxSig c62CastRBoxRT
c62CastRBoxRolesSig =
    let rCast =
            RTTm
                ( RECastR
                    (RECon (RTysCons RTMatchability RTysNil) RTysNil REsNil)
                    (RRCCon (RRAPhant RTMatchability (RTVar LHere RGNom) RRANil))
                )
     in RolesDecl
            (RKCons RKType RKNil)
            (RCCons RSNil RCNil)
            ( RolesDecl
                (RKCons RKType RKNil)
                (RCCons (RSEq rCast rCast RSNil) RCNil)
                RolesNil
            )

-- | Well-formedness proof for 'c62CastRBoxSig'.
c62CastRBoxWfSig :: WfSig c62CastRBoxSig
c62CastRBoxWfSig =
    let hkPhantMatch :: HasKind c62CastRBoxSig [EType KType] (TApp (TCon Zero) TMatchability) KType
        hkPhantMatch = KApp (KCon LHere) KMatchability TRKType
        hkPhantA :: HasKind c62CastRBoxSig [EType KType] (TApp (TCon Zero) (TVar Zero)) KType
        hkPhantA = KApp (KCon LHere) (KVarT EHere) TRKType
        dPhantRCo ::
            RCoHas
                c62CastRBoxSig
                [EType KType]
                (RCoCon Zero [RAPhant TMatchability (TVar Zero)])
                (TApp (TCon Zero) TMatchability)
                (TApp (TCon Zero) (TVar Zero))
        dPhantRCo =
            RCCon
                c62CastRBoxRolesSig
                LHere
                (RCoArgsPhant RCoArgsNil)
                hkPhantMatch
                hkPhantA
        dMkPhant :: HasTypeM Irrel c62CastRBoxSig [EType KType] (ECon Zero Zero [TMatchability] [] [] [] []) (TApp (TCon Zero) TMatchability)
        dMkPhant = TyCon (LookupAlg LHere AlgInd) LHere (KArgsCons KMatchability KArgsNil) SlotsNil
        hkCast ::
            HasKind
                c62CastRBoxSig
                [EType KType]
                (TTm c62CastRBoxExpr)
                (KTy (TApp (TCon Zero) (TVar Zero)))
        hkCast = KTm (TyCastR dMkPhant dPhantRCo hkPhantA) Refl
        castImg ::
            I.ImageTy
                (I.Bounds (Succ Zero) (Succ Zero))
                (TTm c62CastRBoxExpr)
        castImg =
            I.ImageTy
                ( Is
                    ( I.TTm
                        ( I.ECastR
                            (I.ECon Zero Zero [I.TMatchability] [] [] [] [])
                            (I.RCoCon Zero [I.RAPhant I.TMatchability (I.TVar FZ)])
                        )
                    )
                )
                Refl
     in WfDeclsCons
            (WfKindsCons WfKType (I.ImageK (Is (I.KType :: I.Kind (I.Bounds Zero Zero))) Refl) WfKindsNil)
            (WfConsCons (WfCon WfSlotsNil) WfConsNil)
            ( WfDeclsCons
                (WfKindsCons WfKType (I.ImageK (Is (I.KType :: I.Kind (I.Bounds Zero Zero))) Refl) WfKindsNil)
                ( WfConsCons
                    (WfCon (WfSlotsEq hkCast hkCast castImg castImg WfSlotsNil))
                    WfConsNil
                )
                WfDeclsNil
            )

-- | Under strengthened 'RECastR'/'RoleRCo', @CastRBox@ cannot accept phantom role @[RPhant]@.
c62CastRBoxPhantUnsound :: RolesSig c62CastRBoxSig [[RPhant], [RPhant]] -> r
c62CastRBoxPhantUnsound rs = case rs of
    RolesDecl (RKCons RKType RKNil) _ (RolesDecl (RKCons RKType RKNil) (RCCons (RSEq (RTTm (RECastR _ (RRCCon (RRAPhant _ (RTVar LHere rge) RRANil)))) _ _) RCNil) RolesNil) ->
        case rge of {}
    RolesDecl (RKCons RKType RKNil) _ (RolesDecl (RKCons RKType RKNil) (RCCons (RSEq (RTTm (RECastR _ (RRCCon (RRAPhant _ (RTDApp ld ra) RRANil)))) _ _) RCNil) RolesNil) ->
        roleArgsConNotVar ld ra Refl
    RolesDecl (RKCons RKType RKNil) _ (RolesDecl (RKCons RKType RKNil) (RCCons (RSEq (RTDApp ld ra) _ _) RCNil) RolesNil) ->
        roleArgsConNotTm ld ra Refl

-- | Under strengthened 'RECastR'/'RoleRCo', @CastRBox@ cannot accept representational role @[RRep]@.
c62CastRBoxRepUnsound :: RolesSig c62CastRBoxSig [[RPhant], [RRep]] -> r
c62CastRBoxRepUnsound rs = case rs of
    RolesDecl (RKCons RKType RKNil) _ (RolesDecl (RKCons RKType RKNil) (RCCons (RSEq (RTTm (RECastR _ (RRCCon (RRAPhant _ (RTVar LHere rge) RRANil)))) _ _) RCNil) RolesNil) ->
        case rge of {}
    RolesDecl (RKCons RKType RKNil) _ (RolesDecl (RKCons RKType RKNil) (RCCons (RSEq (RTTm (RECastR _ (RRCCon (RRAPhant _ (RTDApp ld ra) RRANil)))) _ _) RCNil) RolesNil) ->
        roleArgsConNotVar ld ra Refl
    RolesDecl (RKCons RKType RKNil) _ (RolesDecl (RKCons RKType RKNil) (RCCons (RSEq (RTDApp ld ra) _ _) RCNil) RolesNil) ->
        roleArgsConNotTm ld ra Refl

-- | 'c62CastRBoxRT' (@[[RPhant], [RNom]]@) is the least sound role table of 'c62CastRBoxSig'.
c62CastRBoxLeastRoles :: LeastRoles c62CastRBoxSig c62CastRBoxRT
c62CastRBoxLeastRoles = MkLeastRoles c62CastRBoxRolesSig $ \rs' -> case rs' of
    RolesDecl (RKCons RKType RKNil) _ (RolesDecl (RKCons RKType RKNil) (RCCons (RSEq (RTTm (RECastR _ (RRCCon (RRAPhant _ (RTVar LHere rge) RRANil)))) _ _) RCNil) RolesNil) ->
        ListLECons
            (ListLECons (MkRoleLe RGPhant) ListLENil)
            (ListLECons (ListLECons (MkRoleLe rge) ListLENil) ListLENil)
    RolesDecl (RKCons RKType RKNil) _ (RolesDecl (RKCons RKType RKNil) (RCCons (RSEq (RTTm (RECastR _ (RRCCon (RRAPhant _ (RTDApp ld ra) RRANil)))) _ _) RCNil) RolesNil) ->
        roleArgsConNotVar ld ra Refl
    RolesDecl (RKCons RKType RKNil) _ (RolesDecl (RKCons RKType RKNil) (RCCons (RSEq (RTDApp ld ra) _ _) RCNil) RolesNil) ->
        roleArgsConNotTm ld ra Refl

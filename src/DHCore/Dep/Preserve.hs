{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns -fmax-pmcheck-models=100 #-}

{- | Preservation for the second kernel (Pico Theorem C.46): a contextual step
keeps the type of an expression in every context @g@, without a coercion-free
assumption and without depending on consistency ("DHCore.Dep.Complete").
See Note [Preservation of the push].
-}
module DHCore.Dep.Preserve (
    SplitAppKind (..),
    AppChain (..),
    splitAppKind (..),
    wfKindsAt (..),
    EnvOkM (..),
    EnvOk,
    widenImageK (..),
    kargsToEnvOk (..),
    envLenEq (..),
    envAllCanon (..),
    paramsKind (..),
    paramsWfKind (..),
    paramsKTyKind (..),
    paramsIndexKind (..),
    paramsSizeSortKind (..),
    paramsSizeOrdLeftKind (..),
    SlotPrefix (..),
    spSlotAt (..),
    spInst (..),
    appChainToKArgs (..),
    kargsSameLenKinds (..),
    pushSlotsOkR (..),
    stepReflect (..),
    preserveOpen (..),
    preserve (..),
    observeCase,
    observeCaseR,
) where

import DHCore.Arith (LE (..), invNeqSucc)
import DHCore.Dep.Context
import DHCore.Dep.Desc (Arg4 (..), FreshArg4 (..), FreshArgs4 (..), FreshTm4 (..), FreshTms4 (..), Tm4 (..), VarSort (..))
import DHCore.Dep.Ends
import DHCore.Dep.Fresh (FreshK (..), FreshTy (..), FreshTyView (..), FreshTys (..), Neq (..), freshFlagTy (..), freshFlagTys (..), freshIndepTy, freshTyView, neqIrrefl, refuteFreshTy)
import DHCore.Dep.Indexed (indexTypeScope)
import DHCore.Dep.Indexed qualified as I
import DHCore.Dep.Indexed.Fixed (fixedBoundK, fixedK, fixedTy, recoverK)
import DHCore.Dep.Lemmas (shiftSubstTy, substAppendTys, substShiftTy, substShiftTys, substTConApp)
import DHCore.Dep.Meta (applyAlt, applyFunction, applyGAltH, applyGAltR, fieldsOfAllTagTm, fieldsOfNoExCo, kindedCanon, reflectKind, typedCanon, unreflectTyping)
import DHCore.Dep.Params (
    AllCanonArgs,
    addNatSuccR,
    addNatZeroR,
    shiftReplNCoh,
    substParamsDUTy,
    substParamsDUTys,
    substParamsEqIterKind,
    substParamsEqIterTy,
    substParamsInstDK,
    substShiftArgs,
    substTyArgs,
 )
import DHCore.Dep.Params qualified as Params
import DHCore.Dep.Preserve.Inversion (
    AppChain (..),
    SplitAppKind (..),
    splitAppKind (..),
 )
import DHCore.Dep.Preserve.Open (openVisible, pushedPackageTypingOpen)
import DHCore.Dep.Preserve.PackageCase (openCaseAtWitness, openNestedAtWitness, openObserved)
import DHCore.Dep.Prim.Ops (Op1LitEval (..), Op2LitEval (..), evalPrimOp1LitOk, evalPrimOp2LitOk)
import DHCore.Dep.PrimCase (branchAt (..), findLit (..))
import DHCore.Dep.Reflect (shiftCohRepl)
import DHCore.Dep.Rel (relWk, relWkCo, relWkKind, relWkRCo, relWkStep, relWkWfKind, toIrrel, toIrrelSlots)
import DHCore.Dep.Retained (RetFunView (..), retFunView, retFunction)
import DHCore.Dep.Sig (
    AlgDecl (..),
    AlgEq (..),
    LookupAlg (..),
    NonVanillaRetSlots (..),
    galtRTy,
    galtTyH,
    instSlotAt (..),
    lookupAlgUnique,
    lookupUnique,
    slotOrder (..),
 )
import DHCore.Dep.Step
import DHCore.Dep.StepLemmas (
    applyOrdSlotOrder,
    applySlotsFields,
    pushEsOrdRSlotOrder,
    pushKosOrdRSlotOrder,
    pushXsOrdRSlotOrder,
    substRevTys,
 )
import DHCore.Dep.StrictFields
import DHCore.Dep.Subst
import DHCore.Dep.Syntax
import DHCore.Dep.Syntax.Desc (
    SynTag,
    substParamsArg4 (..),
    substParamsArgs4 (..),
    substParamsTm4 (..),
    substParamsTms4 (..),
    substParamsVar4 (..),
    toDescK (..),
    toDescKInj,
    toDescTy (..),
    toDescTyInj,
    toDescTys (..),
    toDescTysInj,
 )
import DHCore.Dep.Syntax.DescLaws (toSubstParamsDK, toSubstParamsDTy, toSubstParamsDTys)
import DHCore.Dep.Trace (observedTerminal, remainingTrace)
import DHCore.Dep.Typing
import DHCore.Dep.Weaken (kindWk, tyWk, wfKindWk)
import Data.Bool (Bool (..))
import Data.Kind (Type)
import Data.Maybe (Maybe (..))
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Star (..), starSingle, starTrans)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Preservation of the push]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The step 'SPush' takes a nominal cast with a coercion @co@ (typed in @g@ by
the premise of 'SPush') from a constructor @ECon d j ts (slotOrder slots) xs
kos es@ to the constructor at the right type of @co@ (Note [The push into a
GADT constructor] in "DHCore.Dep.Step"). Unconditional endpoint uniqueness
('coUnique' / 'rcoUnique') identifies the target datatype spine @TCon d ts2@
directly from the coercion typing premise in any context @g@, without
consistency or @NoCoer g@.

For nominal 'SPush', 'kpushParamsOk' instantiates @CoRefl (conPushTy ks
slots)@ across the universal parameters via @CoInst@ and @CoNth@, producing a
coercion between the left and right 'slotsPushTy' telescopes. 'pushSlotsOk'
then walks @slots@ left to right, projecting each slot's coercion ('CoKindDom',
'KCoAllDom', 'CoCoArrL', 'CoCoArrR', 'CoDom', 'CoPiDom'), casting dependent existentials,
equations, and fields, and advancing the coercion with 'CoInst', 'CoInstR',
'CoCoInst', 'CoCod', 'CoGRefl', and 'CoGReflFun' (Pico Figure 5.14).

For representational 'SPushRCon', 'pushSlotsOkR' walks the telescope with a
'SlotPrefix' for each side and 'CFieldR'/'RCField', because representational
and phantom parameters cannot instantiate through 'CoNth' and 'CoInst'.
'paramsKind' instantiates each slot type by iterating 'kindSubst' over the
'EnvOk' telescope and bridging to 'substParams' through 'substParamsEqIterTy'
in "DHCore.Dep.Params".
-}

-- | Extract the parameter-kind well-formedness of an algebraic declaration from 'WfSig'.
wfKindsAt :: WfDecls sig ds -> LookupAlg ds d ks cs -> WfKinds sig [] ks
wfKindsAt wd (LookupAlg LHere alg) = case alg of
    AlgInd -> case wd of
        WfDeclsCons wk _ _ -> wk
    AlgCo -> case wd of
        WfDeclsCoCons wk _ _ -> wk
wfKindsAt wd (LookupAlg (LThere l) alg) = case wd of
    WfDeclsCons _ _ wd' -> wfKindsAt wd' (LookupAlg l alg)
    WfDeclsCoCons _ _ wd' -> wfKindsAt wd' (LookupAlg l alg)
    WfDeclsNew _ wd' -> wfKindsAt wd' (LookupAlg l alg)
    WfDeclsFamily _ _ _ wd' -> wfKindsAt wd' (LookupAlg l alg)
    WfDeclsIdxFamily _ _ _ _ _ wd' -> wfKindsAt wd' (LookupAlg l alg)

-- | Well-kinded/well-typed parameter and slot environment against a reversed telescope context.
type EnvOkM :: EvalMode -> Sig -> List Entry -> List Entry -> List Arg -> Type
data EnvOkM m sig g ps env where
    EnvNil :: EnvOkM m sig g [] []
    EnvType ::
        HasKind sig g t (substParamsKindD Zero env k) ->
        I.ImageK (I.Bounds (lenCtx ps) (lenCtx ps)) k ->
        EnvOkM m sig g ps env ->
        EnvOkM m sig g (EType k : ps) (ArgTy t : env)
    EnvRet ::
        Is e ->
        HasTypeM m sig g e (substParamsD Zero env f) ->
        I.ImageTy (I.Bounds (lenCtx ps) (lenCtx ps)) f ->
        EnvOkM m sig g ps env ->
        EnvOkM m sig g (ERet f : ps) (ArgTy (reflect e) : env)
    EnvCo ::
        Is co ->
        CoHas sig g co (substParamsD Zero env l) (substParamsD Zero env r) ->
        I.ImageTy (I.Bounds (lenCtx ps) (lenCtx ps)) l ->
        I.ImageTy (I.Bounds (lenCtx ps) (lenCtx ps)) r ->
        EnvOkM m sig g ps env ->
        EnvOkM m sig g (ECoer l r : ps) (ArgCo co : env)

-- | Runtime specialization of 'EnvOkM'.
type EnvOk :: Sig -> List Entry -> List Entry -> List Arg -> Type
type EnvOk = EnvOkM Runtime

-- | Widen a kind scoped with zero coercion variables to allow up to @n@ coercion variables.
widenImageK ::
    foreach (n :: Nat) (k :: Kind) ->
    I.ImageK (I.Bounds Zero n) k ->
    I.ImageK (I.Bounds n n) k
widenImageK n _ (I.ImageK (Is k0) Refl) = recoverK n (I.forgetK k0) (fixedBoundK Zero n LEZero k0)

-- | Accumulate 'KArgs' and 'WfKinds' into an 'EnvOkM' over 'paramCtxAcc' and 'revAppendTys'.
kargsToEnvOk ::
    forall m sig g ts env.
    foreach (ps :: List Entry) (ks :: List Kind) ->
    WfKinds sig ps ks ->
    EnvOkM m sig g ps (tyArgs env) ->
    KArgs sig g ts ks env ->
    EnvOkM m sig g (paramCtxAcc ps ks) (tyArgs (revAppendTys ts env))
kargsToEnvOk _ [] WfKindsNil eok KArgsNil = eok
kargsToEnvOk ps (k : ks) (WfKindsCons _ scK restWf) eok (KArgsCons kt rest) =
    kargsToEnvOk @m @sig @g (EType k : ps) ks restWf (EnvType kt (widenImageK (lenCtx ps) k scK) eok) rest

-- | The lengths of the telescope context and environment in 'EnvOkM' match.
envLenEq :: EnvOkM m sig g ps env -> lenCtx ps :~: lenArgs env
envLenEq EnvNil = Refl
envLenEq (EnvType _ _ eok) = case envLenEq eok of Refl -> Refl
envLenEq (EnvRet _ _ _ eok) = case envLenEq eok of Refl -> Refl
envLenEq (EnvCo _ _ _ _ eok) = case envLenEq eok of Refl -> Refl

-- | Every type in an 'EnvOkM' environment is canonical.
envAllCanon :: foreach (sig :: Sig) (g :: List Entry) (ps :: List Entry) (env :: List Arg) -> EnvOkM m sig g ps env -> AllCanonArgs env
envAllCanon _ _ [] [] EnvNil = Params.ACANil
envAllCanon sig g (_ : ps) (ArgTy t : env) (EnvType kt _ eok) = Params.ACATy (kindedCanon t kt) (envAllCanon sig g ps env eok)
envAllCanon sig g (_ : ps) (ArgTy _ : env) (EnvRet (Is e) de _ eok) = case typedCanon sig e de of
    Refl -> Params.ACATy Refl (envAllCanon sig g ps env eok)
envAllCanon sig g (_ : ps) (ArgCo _ : env) (EnvCo _ _ _ _ eok) = Params.ACACo (envAllCanon sig g ps env eok)

-- | Append two contexts.
appendCtx :: List Entry -> List Entry -> List Entry
appendCtx [] ps = ps
appendCtx (en : loc) ps = en : appendCtx loc ps

-- | Append an empty context on the right.
appendCtxNil :: foreach (loc :: List Entry) -> appendCtx loc [] :~: loc
appendCtxNil [] = Refl
appendCtxNil (_ : loc) = case appendCtxNil loc of Refl -> Refl

-- | Append one entry to the end of a context.
snocCtx :: List Entry -> Entry -> List Entry
snocCtx [] b = [b]
snocCtx (en : loc) b = en : snocCtx loc b

-- | Length of 'snocCtx'.
lenCtxSnoc :: foreach (loc :: List Entry) (b :: Entry) -> lenCtx (snocCtx loc b) :~: Succ (lenCtx loc)
lenCtxSnoc [] _ = Refl
lenCtxSnoc (_ : loc) b = case lenCtxSnoc loc b of Refl -> Refl

-- | Associativity of 'snocCtx' and 'appendCtx'.
appendCtxSnoc :: foreach (loc :: List Entry) (b :: Entry) (ps :: List Entry) -> appendCtx (snocCtx loc b) ps :~: appendCtx loc (b : ps)
appendCtxSnoc [] _ _ = Refl
appendCtxSnoc (_ : loc) b ps = case appendCtxSnoc loc b ps of Refl -> Refl

-- | Shift a context entry @n@ times at position 0.
shiftEntryN :: Nat -> Entry -> Entry
shiftEntryN Zero en = en
shiftEntryN (Succ n) en = shiftEntry Zero (shiftEntryN n en)

-- | Substitute @s@ for the entry immediately below @loc@.
substCtx :: List Entry -> Repl -> List Entry
substCtx [] _ = []
substCtx (en : loc) s = substEntry (lenCtx loc) (shiftReplN (lenCtx loc) s) en : substCtx loc s

-- | Iterated single-variable substitution on a context entry.
iterSubstEntry :: Nat -> List Arg -> Entry -> Entry
iterSubstEntry d ts (EType k) = EType (iterSubstKind d ts k)
iterSubstEntry d ts (ETerm a) = ETerm (iterSubstTy d ts a)
iterSubstEntry d ts (ERet a) = ERet (iterSubstTy d ts a)
iterSubstEntry d ts (ECoer t1 t2) = ECoer (iterSubstTy d ts t1) (iterSubstTy d ts t2)
iterSubstEntry d ts (ECoerR t1 t2) = ECoerR (iterSubstTy d ts t1) (iterSubstTy d ts t2)
iterSubstEntry d ts (ETypeR a) = ETypeR (iterSubstTy d ts a)
iterSubstEntry d ts (ESizeOrd p) = ESizeOrd (iterSubstTy d ts p)
iterSubstEntry d ts (ESizeSub a b) = ESizeSub (iterSubstTy d ts a) (iterSubstTy d ts b)

-- | Empty list leaves 'iterSubstEntry' unchanged.
iterSubstEntryNil :: foreach (d :: Nat) (en :: Entry) -> iterSubstEntry d [] en :~: en
iterSubstEntryNil _ (EType _) = Refl
iterSubstEntryNil _ (ETerm _) = Refl
iterSubstEntryNil _ (ERet _) = Refl
iterSubstEntryNil _ (ECoer _ _) = Refl
iterSubstEntryNil _ (ECoerR _ _) = Refl
iterSubstEntryNil _ (ETypeR _) = Refl
iterSubstEntryNil _ (ESizeOrd _) = Refl
iterSubstEntryNil _ (ESizeSub _ _) = Refl

-- | One step of 'iterSubstEntry'.
substEntryIter ::
    foreach (d :: Nat) (u :: Arg) (us :: List Arg) (en :: Entry) ->
    substEntry d (shiftReplN d (argRepl u)) (iterSubstEntry (Succ d) us en) :~: iterSubstEntry d (u : us) en
substEntryIter _ _ _ (EType _) = Refl
substEntryIter _ _ _ (ETerm _) = Refl
substEntryIter _ _ _ (ERet _) = Refl
substEntryIter _ _ _ (ECoer _ _) = Refl
substEntryIter _ _ _ (ECoerR _ _) = Refl
substEntryIter _ _ _ (ETypeR _) = Refl
substEntryIter _ _ _ (ESizeOrd _) = Refl
substEntryIter _ _ _ (ESizeSub _ _) = Refl

-- | Iterated single-variable substitution on a local context prefix at base depth @d@.
iterSubstCtx :: Nat -> List Entry -> List Arg -> List Entry
iterSubstCtx _ [] _ = []
iterSubstCtx d (en : loc) ts = iterSubstEntry (addNat (lenCtx loc) d) ts en : iterSubstCtx d loc ts

-- | Empty list leaves 'iterSubstCtx' unchanged.
iterSubstCtxNil :: foreach (d :: Nat) (loc :: List Entry) -> iterSubstCtx d loc [] :~: loc
iterSubstCtxNil _ [] = Refl
iterSubstCtxNil d (en : loc) = case iterSubstEntryNil (addNat (lenCtx loc) d) en of
    Refl -> case iterSubstCtxNil d loc of Refl -> Refl

-- | 'iterSubstCtx' preserves context length.
lenIterSubstCtx :: foreach (d :: Nat) (loc :: List Entry) (ts :: List Arg) -> lenCtx (iterSubstCtx d loc ts) :~: lenCtx loc
lenIterSubstCtx _ [] _ = Refl
lenIterSubstCtx d (_ : loc) ts = case lenIterSubstCtx d loc ts of Refl -> Refl

-- | 'iterSubstCtx' distributes over 'snocCtx'.
iterSubstSnocCtx ::
    foreach (d :: Nat) (loc :: List Entry) (b :: Entry) (ts :: List Arg) ->
    iterSubstCtx d (snocCtx loc b) ts :~: snocCtx (iterSubstCtx (Succ d) loc ts) (iterSubstEntry d ts b)
iterSubstSnocCtx _ [] _ _ = Refl
iterSubstSnocCtx d (_ : loc) b ts = case lenCtxSnoc loc b of
    Refl -> case addNatSuccR (lenCtx loc) d of
        Refl -> case iterSubstSnocCtx d loc b ts of Refl -> Refl

-- | One 'substCtx' step advances 'iterSubstCtx' by one environment entry.
substCtxIter ::
    foreach (loc :: List Entry) (u :: Arg) (us :: List Arg) ->
    substCtx (iterSubstCtx (Succ Zero) loc us) (argRepl u) :~: iterSubstCtx Zero loc (u : us)
substCtxIter [] _ _ = Refl
substCtxIter (en : loc) u us = case lenIterSubstCtx (Succ Zero) loc us of
    Refl -> case addNatZeroR (lenCtx loc) of
        Refl -> case addNatSuccR (lenCtx loc) Zero of
            Refl -> case substEntryIter (lenCtx loc) u us en of
                Refl -> case substCtxIter loc u us of Refl -> Refl

-- | 'iterSubstKind' leaves 'KType' unchanged.
iterSubstKindKType :: foreach (d :: Nat) (ts :: List Arg) -> iterSubstKind d ts KType :~: KType
iterSubstKindKType _ [] = Refl
iterSubstKindKType d (_ : ts) = case iterSubstKindKType (Succ d) ts of Refl -> Refl

-- | 'iterSubstKind' leaves a closed size-sort kind unchanged.
iterSubstKindSizeSort :: foreach (d :: Nat) (ts :: List Arg) (s :: SizeSort) -> iterSubstKind d ts (sizeSortKind s) :~: sizeSortKind s
iterSubstKindSizeSort _ [] _ = Refl
iterSubstKindSizeSort d (_ : ts) SortSize = case iterSubstKindSizeSort (Succ d) ts SortSize of Refl -> Refl
iterSubstKindSizeSort d (_ : ts) SortExtSize = case iterSubstKindSizeSort (Succ d) ts SortExtSize of Refl -> Refl

-- | 'iterSubstKind' leaves a closed size-order left kind unchanged.
iterSubstKindSizeOrdLeft ::
    foreach (d :: Nat) (ts :: List Arg) (rel :: SizeOrdRel) (s :: SizeSort) ->
    iterSubstKind d ts (sizeOrdLeftKind rel s) :~: sizeOrdLeftKind rel s
iterSubstKindSizeOrdLeft d ts SizeLt _ = iterSubstKindSizeSort d ts SortSize
iterSubstKindSizeOrdLeft d ts SizeLe s = iterSubstKindSizeSort d ts s

-- | Insert an entry at the bottom of a scoped telescope prefix without shifting any prefix entry.
insertBottom ::
    forall m sig g tail e.
    foreach (ps :: List Entry) (env :: List Arg) ->
    EnvOkM m sig g ps env ->
    Insert (lenCtx ps) e (appendCtx ps tail) (appendCtx ps (e : tail))
insertBottom [] [] EnvNil = InsZ
insertBottom (_ : ps) (_ : env) (EnvType _ (I.ImageK (Is k0) Refl) eok) =
    case fixedK (lenCtx ps) k0 of
        Refl -> InsS (insertBottom @m @sig @g @tail @e ps env eok)
insertBottom (_ : ps) (_ : env) (EnvRet _ _ (I.ImageTy (Is f0) Refl) eok) =
    case fixedTy (lenCtx ps) f0 of
        Refl -> InsS (insertBottom @m @sig @g @tail @e ps env eok)
insertBottom (_ : ps) (_ : env) (EnvCo _ _ (I.ImageTy (Is l0) Refl) (I.ImageTy (Is r0) Refl) eok) =
    case fixedTy (lenCtx ps) l0 of
        Refl -> case fixedTy (lenCtx ps) r0 of
            Refl -> InsS (insertBottom @m @sig @g @tail @e ps env eok)

-- | Weaken a scoped declaration kinding derivation by appending a base context @tail@ at the bottom.
wkBottomKind ::
    forall m.
    foreach (sig :: Sig) (g :: List Entry) (tail :: List Entry) (ps :: List Entry) (env :: List Arg) (f :: Ty) ->
    EnvOkM m sig g ps env ->
    I.ImageTy (I.Bounds (lenCtx ps) (lenCtx ps)) f ->
    HasKind sig ps f KType ->
    HasKind sig (appendCtx ps tail) f KType
wkBottomKind _ _ [] ps _ _ _ _ hk = case appendCtxNil ps of Refl -> hk
wkBottomKind sig g (e : tail') ps env f eok sc@(I.ImageTy (Is f0) Refl) hk =
    let hk' = wkBottomKind sig g tail' ps env f eok sc hk
     in case fixedTy (lenCtx ps) f0 of
            Refl -> kindWk @e sig (lenCtx ps) (appendCtx ps tail') f (insertBottom @m @sig @g @tail' @e ps env eok) hk'

-- | Weaken a scoped size-sort kinding derivation by appending a base context @tail@ at the bottom.
wkBottomSizeSortKind ::
    forall m.
    foreach (sig :: Sig) (g :: List Entry) (tail :: List Entry) (ps :: List Entry) (env :: List Arg) (f :: Ty) (s :: SizeSort) ->
    EnvOkM m sig g ps env ->
    I.ImageTy (I.Bounds (lenCtx ps) (lenCtx ps)) f ->
    HasKind sig ps f (sizeSortKind s) ->
    HasKind sig (appendCtx ps tail) f (sizeSortKind s)
wkBottomSizeSortKind _ _ [] ps _ _ _ _ _ hk = case appendCtxNil ps of Refl -> hk
wkBottomSizeSortKind sig g (e : tail') ps env f s eok sc@(I.ImageTy (Is f0) Refl) hk =
    let hk' = wkBottomSizeSortKind sig g tail' ps env f s eok sc hk
     in case fixedTy (lenCtx ps) f0 of
            Refl -> case s of
                SortSize -> kindWk @e sig (lenCtx ps) (appendCtx ps tail') f (insertBottom @m @sig @g @tail' @e ps env eok) hk'
                SortExtSize -> kindWk @e sig (lenCtx ps) (appendCtx ps tail') f (insertBottom @m @sig @g @tail' @e ps env eok) hk'

-- | Lift a base substitution 'HitM' across a local prefix @loc@.
liftSub ::
    forall m h0.
    foreach (sig :: Sig) (g :: List Entry) (k0 :: RArg) (e0 :: Expr) (loc :: List Entry) ->
    Is h0 ->
    HitM m sig g k0 e0 h0 ->
    SubstAtM
        m
        sig
        (lenCtx loc)
        (appendCtx loc (h0 : g))
        (appendCtx (substCtx loc (cohEvidence k0 e0)) g)
        (shiftEvidenceN (lenCtx loc) k0)
        (shiftEN (lenCtx loc) e0)
        (shiftEntryN (lenCtx loc) h0)
liftSub _ _ _ _ [] ih hit = SZ ih hit
liftSub sig g k0 e0 (_ : loc) ih hit = case shiftReplNCoh (lenCtx loc) k0 e0 of
    Refl -> under sig (lenCtx loc) (appendCtx (substCtx loc (cohEvidence k0 e0)) g) (liftSub sig g k0 e0 loc ih hit)

-- | Instantiate a kinding derivation across a telescope environment 'EnvOkM' over base context @g@.
envSubstKind ::
    forall m k.
    foreach (sig :: Sig) (g :: List Entry) (ps :: List Entry) (env :: List Arg) (loc :: List Entry) (f :: Ty) ->
    EnvOkM m sig g ps env ->
    HasKind sig (appendCtx loc (appendCtx ps g)) f k ->
    HasKind sig (appendCtx (iterSubstCtx Zero loc env) g) (iterSubstTy (lenCtx loc) env f) (iterSubstKind (lenCtx loc) env k)
envSubstKind _ _ [] [] loc _ EnvNil hk = case iterSubstCtxNil Zero loc of
    Refl -> hk
envSubstKind sig g (EType k0 : ps) (ArgTy t0 : env) loc f (EnvType kt scK eok) hk =
    case appendCtxSnoc loc (EType k0) (appendCtx ps g) of
        Refl ->
            let hk1 = envSubstKind sig g ps env (snocCtx loc (EType k0)) f eok hk
             in case lenCtxSnoc loc (EType k0) of
                    Refl -> case iterSubstSnocCtx Zero loc (EType k0) env of
                        Refl -> case envLenEq eok of
                            Refl -> case substParamsEqIterKind env k0 (envAllCanon sig g ps env eok) scK of
                                Refl ->
                                    let loc1 = iterSubstCtx (Succ Zero) loc env
                                        sub =
                                            liftSub
                                                sig
                                                g
                                                (RANom (CoRefl unitBody))
                                                (unreflect t0)
                                                loc1
                                                (Is (EType (substParamsKindD Zero env k0)))
                                                (HitType (Is t0) kt)
                                     in case appendCtxSnoc loc1 (EType (substParamsKindD Zero env k0)) g of
                                            Refl -> case lenIterSubstCtx (Succ Zero) loc env of
                                                Refl -> case shiftReplNCoh (lenCtx loc) (RANom (CoRefl unitBody)) (unreflect t0) of
                                                    Refl -> case substCtxIter loc (ArgTy t0) env of
                                                        Refl ->
                                                            kindSubst
                                                                sig
                                                                (lenCtx loc)
                                                                (appendCtx loc1 (EType (substParamsKindD Zero env k0) : g))
                                                                (appendCtx (substCtx loc1 (typeRepl t0)) g)
                                                                (shiftEvidenceN (lenCtx loc) (RANom (CoRefl unitBody)))
                                                                (shiftEN (lenCtx loc) (unreflect t0))
                                                                (iterSubstTy (Succ (lenCtx loc)) env f)
                                                                sub
                                                                hk1
envSubstKind sig g (ERet f0 : ps) (ArgTy _ : env) loc f (EnvRet (Is e0) de scF eok) hk =
    case appendCtxSnoc loc (ERet f0) (appendCtx ps g) of
        Refl ->
            let hk1 = envSubstKind sig g ps env (snocCtx loc (ERet f0)) f eok hk
             in case lenCtxSnoc loc (ERet f0) of
                    Refl -> case iterSubstSnocCtx Zero loc (ERet f0) env of
                        Refl -> case envLenEq eok of
                            Refl -> case substParamsEqIterTy env f0 (envAllCanon sig g ps env eok) scF of
                                Refl -> case typedCanon sig e0 de of
                                    Refl ->
                                        let loc1 = iterSubstCtx (Succ Zero) loc env
                                            sub =
                                                liftSub
                                                    sig
                                                    g
                                                    (RANom (CoRefl unitBody))
                                                    e0
                                                    loc1
                                                    (Is (ERet (substParamsD Zero env f0)))
                                                    (HitRet (Is e0) de)
                                         in case appendCtxSnoc loc1 (ERet (substParamsD Zero env f0)) g of
                                                Refl -> case lenIterSubstCtx (Succ Zero) loc env of
                                                    Refl -> case shiftReplNCoh (lenCtx loc) (RANom (CoRefl unitBody)) e0 of
                                                        Refl -> case substCtxIter loc (ArgTy (reflect e0)) env of
                                                            Refl ->
                                                                kindSubst
                                                                    sig
                                                                    (lenCtx loc)
                                                                    (appendCtx loc1 (ERet (substParamsD Zero env f0) : g))
                                                                    (appendCtx (substCtx loc1 (termRepl e0)) g)
                                                                    (shiftEvidenceN (lenCtx loc) (RANom (CoRefl unitBody)))
                                                                    (shiftEN (lenCtx loc) e0)
                                                                    (iterSubstTy (Succ (lenCtx loc)) env f)
                                                                    sub
                                                                    hk1
envSubstKind sig g (ECoer l0 r0 : ps) (ArgCo c0 : env) loc f (EnvCo (Is _) dc scL scR eok) hk =
    case appendCtxSnoc loc (ECoer l0 r0) (appendCtx ps g) of
        Refl ->
            let hk1 = envSubstKind sig g ps env (snocCtx loc (ECoer l0 r0)) f eok hk
             in case lenCtxSnoc loc (ECoer l0 r0) of
                    Refl -> case iterSubstSnocCtx Zero loc (ECoer l0 r0) env of
                        Refl -> case envLenEq eok of
                            Refl -> case substParamsEqIterTy env l0 (envAllCanon sig g ps env eok) scL of
                                Refl -> case substParamsEqIterTy env r0 (envAllCanon sig g ps env eok) scR of
                                    Refl ->
                                        let loc1 = iterSubstCtx (Succ Zero) loc env
                                            sub =
                                                liftSub
                                                    sig
                                                    g
                                                    (RANom c0)
                                                    (ETy unitBody)
                                                    loc1
                                                    (Is (ECoer (substParamsD Zero env l0) (substParamsD Zero env r0)))
                                                    (HitCoer (Is c0) dc)
                                         in case appendCtxSnoc loc1 (ECoer (substParamsD Zero env l0) (substParamsD Zero env r0)) g of
                                                Refl -> case lenIterSubstCtx (Succ Zero) loc env of
                                                    Refl -> case shiftReplNCoh (lenCtx loc) (RANom c0) (ETy unitBody) of
                                                        Refl -> case substCtxIter loc (ArgCo c0) env of
                                                            Refl ->
                                                                kindSubst
                                                                    sig
                                                                    (lenCtx loc)
                                                                    (appendCtx loc1 (ECoer (substParamsD Zero env l0) (substParamsD Zero env r0) : g))
                                                                    (appendCtx (substCtx loc1 (coerRepl c0)) g)
                                                                    (shiftEvidenceN (lenCtx loc) (RANom c0))
                                                                    (shiftEN (lenCtx loc) (ETy unitBody))
                                                                    (iterSubstTy (Succ (lenCtx loc)) env f)
                                                                    sub
                                                                    hk1

{- | A scoped slot type at well-kinded/well-typed arguments in @g@ is well
kinded. See Note [Preservation of the push].
-}
paramsKind ::
    forall m.
    foreach (sig :: Sig) (g :: List Entry) (ps :: List Entry) (ts :: List Arg) (f :: Ty) ->
    EnvOkM m sig g ps ts ->
    I.ImageTy (I.Bounds (lenCtx ps) (lenCtx ps)) f ->
    HasKind sig ps f KType ->
    HasKind sig g (substParamsD Zero ts f) KType
paramsKind sig g ps ts f eok scF hk =
    case envLenEq eok of
        Refl -> case substParamsEqIterTy ts f (envAllCanon sig g ps ts eok) scF of
            Refl -> case iterSubstKindKType Zero ts of
                Refl -> envSubstKind sig g ps ts [] f eok (wkBottomKind sig g g ps ts f eok scF hk)

-- | Weaken a scoped kind well-formedness derivation by appending a base context @tail@ at the bottom.
wkBottomWfKind ::
    forall m.
    foreach (sig :: Sig) (g :: List Entry) (tail :: List Entry) (ps :: List Entry) (env :: List Arg) (k :: Kind) ->
    EnvOkM m sig g ps env ->
    I.ImageK (I.Bounds (lenCtx ps) (lenCtx ps)) k ->
    WfKind sig ps k ->
    WfKind sig (appendCtx ps tail) k
wkBottomWfKind _ _ [] ps _ _ _ _ wk = case appendCtxNil ps of Refl -> wk
wkBottomWfKind sig g (e : tail') ps env k eok sc@(I.ImageK (Is k0) Refl) wk =
    let wk' = wkBottomWfKind sig g tail' ps env k eok sc wk
     in case fixedK (lenCtx ps) k0 of
            Refl -> wfKindWk @e sig (lenCtx ps) (appendCtx ps tail') k (insertBottom @m @sig @g @tail' @e ps env eok) wk'

-- | Instantiate a kind well-formedness derivation across a telescope environment 'EnvOkM' over base context @g@.
envSubstWfKind ::
    forall m.
    foreach (sig :: Sig) (g :: List Entry) (ps :: List Entry) (env :: List Arg) (loc :: List Entry) (k :: Kind) ->
    EnvOkM m sig g ps env ->
    WfKind sig (appendCtx loc (appendCtx ps g)) k ->
    WfKind sig (appendCtx (iterSubstCtx Zero loc env) g) (iterSubstKind (lenCtx loc) env k)
envSubstWfKind _ _ [] [] loc _ EnvNil wk = case iterSubstCtxNil Zero loc of
    Refl -> wk
envSubstWfKind sig g (EType k0 : ps) (ArgTy t0 : env) loc k (EnvType kt scK eok) wk =
    case appendCtxSnoc loc (EType k0) (appendCtx ps g) of
        Refl ->
            let wk1 = envSubstWfKind sig g ps env (snocCtx loc (EType k0)) k eok wk
             in case lenCtxSnoc loc (EType k0) of
                    Refl -> case iterSubstSnocCtx Zero loc (EType k0) env of
                        Refl -> case envLenEq eok of
                            Refl -> case substParamsEqIterKind env k0 (envAllCanon sig g ps env eok) scK of
                                Refl ->
                                    let loc1 = iterSubstCtx (Succ Zero) loc env
                                        sub =
                                            liftSub
                                                sig
                                                g
                                                (RANom (CoRefl unitBody))
                                                (unreflect t0)
                                                loc1
                                                (Is (EType (substParamsKindD Zero env k0)))
                                                (HitType (Is t0) kt)
                                     in case appendCtxSnoc loc1 (EType (substParamsKindD Zero env k0)) g of
                                            Refl -> case lenIterSubstCtx (Succ Zero) loc env of
                                                Refl -> case shiftReplNCoh (lenCtx loc) (RANom (CoRefl unitBody)) (unreflect t0) of
                                                    Refl -> case substCtxIter loc (ArgTy t0) env of
                                                        Refl ->
                                                            wfKindSubst
                                                                sig
                                                                (lenCtx loc)
                                                                (appendCtx loc1 (EType (substParamsKindD Zero env k0) : g))
                                                                (appendCtx (substCtx loc1 (typeRepl t0)) g)
                                                                (shiftEvidenceN (lenCtx loc) (RANom (CoRefl unitBody)))
                                                                (shiftEN (lenCtx loc) (unreflect t0))
                                                                (iterSubstKind (Succ (lenCtx loc)) env k)
                                                                sub
                                                                wk1
envSubstWfKind sig g (ERet f0 : ps) (ArgTy _ : env) loc k (EnvRet (Is e0) de scF eok) wk =
    case appendCtxSnoc loc (ERet f0) (appendCtx ps g) of
        Refl ->
            let wk1 = envSubstWfKind sig g ps env (snocCtx loc (ERet f0)) k eok wk
             in case lenCtxSnoc loc (ERet f0) of
                    Refl -> case iterSubstSnocCtx Zero loc (ERet f0) env of
                        Refl -> case envLenEq eok of
                            Refl -> case substParamsEqIterTy env f0 (envAllCanon sig g ps env eok) scF of
                                Refl -> case typedCanon sig e0 de of
                                    Refl ->
                                        let loc1 = iterSubstCtx (Succ Zero) loc env
                                            sub =
                                                liftSub
                                                    sig
                                                    g
                                                    (RANom (CoRefl unitBody))
                                                    e0
                                                    loc1
                                                    (Is (ERet (substParamsD Zero env f0)))
                                                    (HitRet (Is e0) de)
                                         in case appendCtxSnoc loc1 (ERet (substParamsD Zero env f0)) g of
                                                Refl -> case lenIterSubstCtx (Succ Zero) loc env of
                                                    Refl -> case shiftReplNCoh (lenCtx loc) (RANom (CoRefl unitBody)) e0 of
                                                        Refl -> case substCtxIter loc (ArgTy (reflect e0)) env of
                                                            Refl ->
                                                                wfKindSubst
                                                                    sig
                                                                    (lenCtx loc)
                                                                    (appendCtx loc1 (ERet (substParamsD Zero env f0) : g))
                                                                    (appendCtx (substCtx loc1 (termRepl e0)) g)
                                                                    (shiftEvidenceN (lenCtx loc) (RANom (CoRefl unitBody)))
                                                                    (shiftEN (lenCtx loc) e0)
                                                                    (iterSubstKind (Succ (lenCtx loc)) env k)
                                                                    sub
                                                                    wk1
envSubstWfKind sig g (ECoer l0 r0 : ps) (ArgCo c0 : env) loc k (EnvCo (Is _) dc scL scR eok) wk =
    case appendCtxSnoc loc (ECoer l0 r0) (appendCtx ps g) of
        Refl ->
            let wk1 = envSubstWfKind sig g ps env (snocCtx loc (ECoer l0 r0)) k eok wk
             in case lenCtxSnoc loc (ECoer l0 r0) of
                    Refl -> case iterSubstSnocCtx Zero loc (ECoer l0 r0) env of
                        Refl -> case envLenEq eok of
                            Refl -> case substParamsEqIterTy env l0 (envAllCanon sig g ps env eok) scL of
                                Refl -> case substParamsEqIterTy env r0 (envAllCanon sig g ps env eok) scR of
                                    Refl ->
                                        let loc1 = iterSubstCtx (Succ Zero) loc env
                                            sub =
                                                liftSub
                                                    sig
                                                    g
                                                    (RANom c0)
                                                    (ETy unitBody)
                                                    loc1
                                                    (Is (ECoer (substParamsD Zero env l0) (substParamsD Zero env r0)))
                                                    (HitCoer (Is c0) dc)
                                         in case appendCtxSnoc loc1 (ECoer (substParamsD Zero env l0) (substParamsD Zero env r0)) g of
                                                Refl -> case lenIterSubstCtx (Succ Zero) loc env of
                                                    Refl -> case shiftReplNCoh (lenCtx loc) (RANom c0) (ETy unitBody) of
                                                        Refl -> case substCtxIter loc (ArgCo c0) env of
                                                            Refl ->
                                                                wfKindSubst
                                                                    sig
                                                                    (lenCtx loc)
                                                                    (appendCtx loc1 (ECoer (substParamsD Zero env l0) (substParamsD Zero env r0) : g))
                                                                    (appendCtx (substCtx loc1 (coerRepl c0)) g)
                                                                    (shiftEvidenceN (lenCtx loc) (RANom c0))
                                                                    (shiftEN (lenCtx loc) (ETy unitBody))
                                                                    (iterSubstKind (Succ (lenCtx loc)) env k)
                                                                    sub
                                                                    wk1

-- | Instantiate a scoped kind well-formedness derivation across a telescope environment.
paramsWfKind ::
    forall m.
    foreach (sig :: Sig) (g :: List Entry) (ps :: List Entry) (ts :: List Arg) (k :: Kind) ->
    EnvOkM m sig g ps ts ->
    I.ImageK (I.Bounds (lenCtx ps) (lenCtx ps)) k ->
    WfKind sig ps k ->
    WfKind sig g (substParamsKindD Zero ts k)
paramsWfKind sig g ps ts k eok scK wk =
    case envLenEq eok of
        Refl -> case substParamsEqIterKind ts k (envAllCanon sig g ps ts eok) scK of
            Refl -> envSubstWfKind sig g ps ts [] k eok (wkBottomWfKind sig g g ps ts k eok scK wk)

-- | Weaken a scoped @KVal@-kinded derivation by appending a base context at the bottom.
wkBottomKTy ::
    forall m.
    foreach (sig :: Sig) (g :: List Entry) (tail :: List Entry) (ps :: List Entry) (env :: List Arg) (f :: Ty) (a :: Ty) ->
    EnvOkM m sig g ps env ->
    I.ImageTy (I.Bounds (lenCtx ps) (lenCtx ps)) f ->
    I.ImageTy (I.Bounds (lenCtx ps) (lenCtx ps)) a ->
    HasKind sig ps f (KVal a) ->
    HasKind sig (appendCtx ps tail) f (KVal a)
wkBottomKTy _ _ [] ps _ _ _ _ _ _ hk = case appendCtxNil ps of Refl -> hk
wkBottomKTy sig g (e : tail') ps env f a eok scF@(I.ImageTy (Is f0) Refl) scA@(I.ImageTy (Is a0) Refl) hk =
    let hk' = wkBottomKTy sig g tail' ps env f a eok scF scA hk
     in case fixedTy (lenCtx ps) f0 of
            Refl -> case fixedTy (lenCtx ps) a0 of
                Refl -> kindWk @e sig (lenCtx ps) (appendCtx ps tail') f (insertBottom @m @sig @g @tail' @e ps env eok) hk'

-- | Instantiate a scoped @KVal@-kinded derivation across a telescope environment.
paramsKTyKind ::
    forall m.
    foreach (sig :: Sig) (g :: List Entry) (ps :: List Entry) (ts :: List Arg) (f :: Ty) (a :: Ty) ->
    EnvOkM m sig g ps ts ->
    I.ImageTy (I.Bounds (lenCtx ps) (lenCtx ps)) f ->
    I.ImageTy (I.Bounds (lenCtx ps) (lenCtx ps)) a ->
    HasKind sig ps f (KVal a) ->
    HasKind sig g (substParamsD Zero ts f) (KVal (substParamsD Zero ts a))
paramsKTyKind sig g ps ts f a eok scF scA hk =
    case envLenEq eok of
        Refl -> case substParamsEqIterTy ts f (envAllCanon sig g ps ts eok) scF of
            Refl -> case substParamsEqIterTy ts a (envAllCanon sig g ps ts eok) scA of
                Refl -> case iterSubstKindKVal Zero ts a of
                    Refl -> envSubstKind sig g ps ts [] f eok (wkBottomKTy sig g g ps ts f a eok scF scA hk)

-- | Instantiate the kind of an erased existential value index in a constructor slot.
paramsIndexKind ::
    forall m.
    foreach (sig :: Sig) (g :: List Entry) (ps :: List Entry) (ts :: List Arg) (h :: Ty) (f :: Ty) ->
    EnvOkM m sig g ps ts ->
    I.ImageK (I.Bounds (lenCtx ps) (lenCtx ps)) (KTy (KClassVal h) f) ->
    WfKind sig ps (KTy (KClassVal h) f) ->
    WfKind sig g (KTy (KClassVal (substParamsD Zero ts h)) (substParamsD Zero ts f))
paramsIndexKind sig g ps ts h f eok sc wk = paramsWfKind sig g ps ts (KTy (KClassVal h) f) eok sc wk

-- | Instantiate a scoped size-sort kinding derivation across a telescope environment.
paramsSizeSortKind ::
    forall m.
    foreach (sig :: Sig) (g :: List Entry) (ps :: List Entry) (ts :: List Arg) (f :: Ty) (s :: SizeSort) ->
    EnvOkM m sig g ps ts ->
    I.ImageTy (I.Bounds (lenCtx ps) (lenCtx ps)) f ->
    HasKind sig ps f (sizeSortKind s) ->
    HasKind sig g (substParamsD Zero ts f) (sizeSortKind s)
paramsSizeSortKind sig g ps ts f s eok scF hk =
    case envLenEq eok of
        Refl -> case substParamsEqIterTy ts f (envAllCanon sig g ps ts eok) scF of
            Refl -> case iterSubstKindSizeSort Zero ts s of
                Refl -> envSubstKind sig g ps ts [] f eok (wkBottomSizeSortKind sig g g ps ts f s eok scF hk)

-- | Instantiate a scoped size-order left-operand kinding derivation across a telescope environment.
paramsSizeOrdLeftKind ::
    forall m.
    foreach (sig :: Sig) (g :: List Entry) (ps :: List Entry) (ts :: List Arg) (f :: Ty) (rel :: SizeOrdRel) (s :: SizeSort) ->
    EnvOkM m sig g ps ts ->
    I.ImageTy (I.Bounds (lenCtx ps) (lenCtx ps)) f ->
    HasKind sig ps f (sizeOrdLeftKind rel s) ->
    HasKind sig g (substParamsD Zero ts f) (sizeOrdLeftKind rel s)
paramsSizeOrdLeftKind sig g ps ts f SizeLt _ eok scF hk = paramsSizeSortKind sig g ps ts f SortSize eok scF hk
paramsSizeOrdLeftKind sig g ps ts f SizeLe s eok scF hk = paramsSizeSortKind sig g ps ts f s eok scF hk

-- | Tail-recursive addition of a prefix slot-type offset @k@ and a local offset @m@.
plusR :: Nat -> Nat -> Nat
plusR Zero m = m
plusR (Succ k) m = plusR k (Succ m)

-- | A successor on the second argument of 'plusR' moves to the result.
plusRSuccR :: foreach (k :: Nat) (m :: Nat) -> plusR k (Succ m) :~: Succ (plusR k m)
plusRSuccR Zero _ = Refl
plusRSuccR (Succ k) m = plusRSuccR k (Succ m)

-- | Zero is a right unit of 'plusR'.
plusRZero :: foreach (k :: Nat) -> plusR k Zero :~: k
plusRZero Zero = Refl
plusRZero (Succ k) = case plusRSuccR k Zero of
    Refl -> case plusRZero k of
        Refl -> Refl

{- | Witness that @(slots, env, xs, kos, es)@ is reached from @(allSlots, env0, xs0, kos0, es0)@
after consuming a prefix of slots occupying @k@ slot-type indices.
-}
type SlotPrefix :: Nat -> List Slot -> List Arg -> List Ty -> List RArg -> List Expr -> List Slot -> List Arg -> List Ty -> List RArg -> List Expr -> Type
data SlotPrefix k allSlots env0 xs0 kos0 es0 slots env xs kos es where
    SPZ :: SlotPrefix Zero slots env xs kos es slots env xs kos es
    SPExT ::
        SlotPrefix k allSlots env0 xs0 kos0 es0 (SEx KType : slots) env (x : xs) kos es ->
        SlotPrefix k allSlots env0 xs0 kos0 es0 slots (ArgTy x : env) xs kos es
    SPExK ::
        SlotPrefix k allSlots env0 xs0 kos0 es0 (SEx (KTy (KClassVal h) a) : slots) env (x : xs) kos es ->
        SlotPrefix (Succ k) allSlots env0 xs0 kos0 es0 slots (ArgTy x : env) xs kos es
    SPExArr ::
        HigherKind k0 ->
        SlotPrefix k allSlots env0 xs0 kos0 es0 (SEx k0 : slots) env (x : xs) kos es ->
        SlotPrefix (Succ k) allSlots env0 xs0 kos0 es0 slots (ArgTy x : env) xs kos es
    SPEq ::
        SlotPrefix k allSlots env0 xs0 kos0 es0 (SEq k1 k2 (MkEqn l r) : slots) env xs (RANom c : kos) es ->
        SlotPrefix (Succ (Succ k)) allSlots env0 xs0 kos0 es0 slots (ArgCo c : env) xs kos es
    SPEqRep ::
        SlotPrefix k allSlots env0 xs0 kos0 es0 (SEqR (MkEqn l r) : slots) env xs (c : kos) es ->
        SlotPrefix (Succ (Succ k)) allSlots env0 xs0 kos0 es0 slots env xs kos es
    SPField ::
        SlotPrefix k allSlots env0 xs0 kos0 es0 (SField mp f : slots) env xs kos (e : es) ->
        SlotPrefix (Succ k) allSlots env0 xs0 kos0 es0 slots (ArgTy (reflect e) : env) xs kos es
    SPPrim ::
        SlotPrefix k allSlots env0 xs0 kos0 es0 (SPrimField p : slots) env xs kos (e : es) ->
        SlotPrefix (Succ k) allSlots env0 xs0 kos0 es0 slots env xs kos es
    SPSizeOrd ::
        SlotPrefix k allSlots env0 xs0 kos0 es0 (SSizeOrd rel s l r : slots) env xs (c : kos) es ->
        SlotPrefix (Succ (Succ k)) allSlots env0 xs0 kos0 es0 slots env xs kos es

-- | Lift a local 'SlotAt' across a consumed 'SlotPrefix'.
spSlotAt ::
    SlotPrefix k allSlots env0 xs0 kos0 es0 slots env xs kos es ->
    SlotAt slots m f r ->
    SlotAt allSlots (plusR k m) f r
spSlotAt SPZ sa = sa
spSlotAt (SPExT sp) sa = spSlotAt sp (SAExTThere sa)
spSlotAt (SPExK sp) sa = spSlotAt sp (SAExKThere sa)
spSlotAt (SPExArr hk sp) sa = spSlotAt sp (SAExArrThere hk sa)
spSlotAt (SPEq sp) sa = spSlotAt sp (SAEqThere sa)
spSlotAt (SPEqRep sp) sa = spSlotAt sp (SAEqThereRep sa)
spSlotAt (SPField sp) sa = spSlotAt sp (SAFieldThere sa)
spSlotAt (SPPrim sp) sa = spSlotAt sp (SAPrimThere sa)
spSlotAt (SPSizeOrd sp) sa = spSlotAt sp (SASizeOrdThere sa)

-- | 'instSlotAt' at offset @plusR k m@ of the full telescope agrees with local offset @m@.
spInst ::
    SlotPrefix k allSlots env0 xs0 kos0 es0 slots env xs kos es ->
    foreach (m :: Nat) ->
    instSlotAt allSlots (plusR k m) env0 xs0 kos0 es0 :~: instSlotAt slots m env xs kos es
spInst SPZ _ = Refl
spInst (SPExT sp) m = spInst sp m
spInst (SPExK sp) m = spInst sp (Succ m)
spInst (SPExArr (HKType Refl) sp) m = spInst sp (Succ m)
spInst (SPExArr HKFun sp) m = spInst sp (Succ m)
spInst (SPExArr HKCoFun sp) m = spInst sp (Succ m)
spInst (SPEq sp) m = spInst sp (Succ (Succ m))
spInst (SPEqRep sp) m = spInst sp (Succ (Succ m))
spInst (SPField sp) m = spInst sp (Succ m)
spInst (SPPrim sp) m = spInst sp (Succ m)
spInst (SPSizeOrd sp) m = spInst sp (Succ (Succ m))

-- | Convert an 'AppChain' over @substParamsKind env (declKind ks)@ into 'KArgs'.
appChainToKArgs ::
    forall sig g h.
    foreach (f :: Ty) (ts :: List Ty) (ks :: List Kind) (env :: List Ty) ->
    AppChain sig g f (substParamsKind env (declKind ks)) ts (KTy KClassSort h) ->
    KArgs sig g ts ks env
appChainToKArgs _ [] [] _ ACNil = KArgsNil
appChainToKArgs f (t : ts) (k0 : ks) env (ACCons ka _ rest) =
    case kindedCanon t ka of
        Refl -> case substParamsInstDK Zero (unreflect t) Refl (ArgTy (TVar Zero) : shiftArgs Zero (tyArgs env)) Refl (declKind ks) of
            Refl -> case substShiftArgs Zero (typeRepl t) (tyArgs env) of
                Refl -> KArgsCons ka (appChainToKArgs (TApp f t) ts ks (t : env) rest)
appChainToKArgs _ (_ : _) [] _ ac = case ac of {}
appChainToKArgs _ [] (_ : _) _ ac = case ac of {}

-- | 'tConSpineAcc' on 'applyTyArgs' driven by 'KArgs' (needs no retained argument list).
tConSpineAccKArgs ::
    forall sig g f ts ks env acc.
    KArgs sig g ts ks env ->
    tConSpineAcc (applyTyArgs f ts) acc :~: tConSpineAcc f (appendTys ts acc)
tConSpineAccKArgs KArgsNil = Refl
tConSpineAccKArgs (KArgsCons (_ :: HasKind sig g t kt) rest) =
    tConSpineAccKArgs @_ @_ @(TApp f t) @_ @_ @_ @acc rest

-- | Right identity of 'appendTys' driven by 'KArgs'.
appendTysNilKArgs ::
    forall sig g ts ks env.
    KArgs sig g ts ks env ->
    appendTys ts [] :~: ts
appendTysNilKArgs KArgsNil = Refl
appendTysNilKArgs (KArgsCons _ rest) = case appendTysNilKArgs rest of Refl -> Refl

-- | Injectivity witness for 'tConApp'.
data ConAppEq (d1 :: Nat) (ts1 :: List Ty) (d2 :: Nat) (ts2 :: List Ty) where
    ConAppEq :: ConAppEq d ts d ts

-- | Injectivity of 'tConApp', driven by 'LookupAlg' and 'KArgs' for the second head and argument list.
tConAppInjKArgs ::
    forall sig g d1 ts1 d2 ks2 cs2 ts2 env2.
    foreach (d1 :: Nat) (ts1 :: List Ty) ->
    LookupAlg sig d2 ks2 cs2 ->
    KArgs sig g ts2 ks2 env2 ->
    tConApp d1 ts1 :~: tConApp d2 ts2 ->
    ConAppEq d1 ts1 d2 ts2
tConAppInjKArgs d1 ts1 _ ka2 eq = case tConSpineConApp d1 ts1 of
    Refl -> case tConSpineAccKArgs @_ @_ @(TCon d2) @_ @_ @_ @[] ka2 of
        Refl -> case appendTysNilKArgs ka2 of
            Refl -> case eq of
                Refl -> ConAppEq

-- | 'KArgs' witnesses 'sameLenKinds'.
kargsSameLenKinds :: KArgs sig g ts ks env -> sameLenKinds ks ts :~: True
kargsSameLenKinds KArgsNil = Refl
kargsSameLenKinds (KArgsCons _ rest) = kargsSameLenKinds rest

-- | 'iterSubstKind' distributes over 'KVal'.
iterSubstKindKVal :: foreach (d :: Nat) (ts :: List Arg) (f :: Ty) -> iterSubstKind d ts (KVal f) :~: KVal (iterSubstTy d ts f)
iterSubstKindKVal _ [] _ = Refl
iterSubstKindKVal d (_ : ts) f = case iterSubstKindKVal (Succ d) ts f of Refl -> Refl

-- | 'iterSubstKind' distributes over 'KFun'.
iterSubstKindKFun ::
    foreach (d :: Nat) (ts :: List Arg) (m :: Ty) (k1 :: Kind) (k2 :: Kind) ->
    iterSubstKind d ts (KFun m k1 k2) :~: KFun (iterSubstTy d ts m) (iterSubstKind d ts k1) (iterSubstKind (Succ d) ts k2)
iterSubstKindKFun _ [] _ _ _ = Refl
iterSubstKindKFun d (_ : ts) m k1 k2 = case iterSubstKindKFun (Succ d) ts m k1 k2 of Refl -> Refl

-- | 'iterSubstKind' distributes over 'KCoFun'.
iterSubstKindKCoFun ::
    foreach (d :: Nat) (ts :: List Arg) (t1 :: Ty) (t2 :: Ty) (k :: Kind) ->
    iterSubstKind d ts (KCoFun t1 t2 k) :~: KCoFun (iterSubstTy d ts t1) (iterSubstTy d ts t2) (iterSubstKind (Succ d) ts k)
iterSubstKindKCoFun _ [] _ _ _ = Refl
iterSubstKindKCoFun d (_ : ts) t1 t2 k = case iterSubstKindKCoFun (Succ d) ts t1 t2 k of Refl -> Refl

-- | 'iterSubstTy' leaves the closed unmatchable flag unchanged.
iterSubstUnm :: foreach (d :: Nat) (ts :: List Arg) -> iterSubstTy d ts (TTm (EMatch Unmatchable)) :~: TTm (EMatch Unmatchable)
iterSubstUnm _ [] = Refl
iterSubstUnm d (_ : ts) = case iterSubstUnm (Succ d) ts of Refl -> Refl

-- | 'iterSubstTy' leaves 'TypeHeadLifted' unchanged.
iterSubstTypeHeadLifted :: foreach (d :: Nat) (ts :: List Arg) -> iterSubstTy d ts TypeHeadLifted :~: TypeHeadLifted
iterSubstTypeHeadLifted _ [] = Refl
iterSubstTypeHeadLifted d (_ : ts) = case iterSubstTypeHeadLifted (Succ d) ts of Refl -> Refl

-- | 'iterSubstTy' distributes over 'TAll'.
iterSubstTAll ::
    forall (tm :: TermMode).
    foreach (d :: Nat) (ts :: List Arg) (m :: Ty) (k :: Kind) (b :: Ty) ->
    iterSubstTy d ts (TAll tm m k b) :~: TAll tm (iterSubstTy d ts m) (iterSubstKind d ts k) (iterSubstTy (Succ d) ts b)
iterSubstTAll _ [] _ _ _ = Refl
iterSubstTAll d (_ : ts) m k b = case iterSubstTAll @tm (Succ d) ts m k b of Refl -> Refl

-- | 'iterSubstTy' distributes over 'TArr'.
iterSubstTArr ::
    forall (tm :: TermMode).
    foreach (d :: Nat) (ts :: List Arg) (m :: Ty) (mp :: Ty) (h1 :: Ty) (h2 :: Ty) (a :: Ty) (b :: Ty) ->
    iterSubstTy d ts (TArr tm m mp h1 h2 a b)
        :~: TArr tm (iterSubstTy d ts m) (iterSubstTy d ts mp) (iterSubstTy d ts h1) (iterSubstTy d ts h2) (iterSubstTy d ts a) (iterSubstTy d ts b)
iterSubstTArr _ [] _ _ _ _ _ _ = Refl
iterSubstTArr d (_ : ts) m mp h1 h2 a b = case iterSubstTArr @tm (Succ d) ts m mp h1 h2 a b of Refl -> Refl

-- | 'iterSubstTy' distributes over 'TPi'.
iterSubstTPi ::
    forall (tm :: TermMode).
    foreach (d :: Nat) (ts :: List Arg) (vis :: RetVis) (mp :: Ty) (a :: Ty) (b :: Ty) ->
    iterSubstTy d ts (TPi tm vis mp a b) :~: TPi tm vis (iterSubstTy d ts mp) (iterSubstTy d ts a) (iterSubstTy (Succ d) ts b)
iterSubstTPi _ [] _ _ _ _ = Refl
iterSubstTPi d (_ : ts) vis mp a b = case iterSubstTPi @tm (Succ d) ts vis mp a b of Refl -> Refl

-- | 'iterSubstTy' distributes over 'TCoArr'.
iterSubstTCoArr ::
    foreach (d :: Nat) (ts :: List Arg) (k1 :: Kind) (k2 :: Kind) (l :: Ty) (r :: Ty) (b :: Ty) ->
    iterSubstTy d ts (TCoArr k1 k2 l r b) :~: TCoArr (iterSubstKind d ts k1) (iterSubstKind d ts k2) (iterSubstTy d ts l) (iterSubstTy d ts r) (iterSubstTy (Succ d) ts b)
iterSubstTCoArr _ [] _ _ _ _ _ = Refl
iterSubstTCoArr d (_ : ts) k1 k2 l r b = case iterSubstTCoArr (Succ d) ts k1 k2 l r b of Refl -> Refl

-- | 'iterSubstTy' distributes over 'TSizeArr'.
iterSubstTSizeArr ::
    foreach (d :: Nat) (ts :: List Arg) (p :: Ty) (b :: Ty) ->
    iterSubstTy d ts (TSizeArr p b) :~: TSizeArr (iterSubstTy d ts p) (iterSubstTy d ts b)
iterSubstTSizeArr _ [] _ _ = Refl
iterSubstTSizeArr d (_ : ts) p b = case iterSubstTSizeArr (Succ d) ts p b of Refl -> Refl

-- | 'iterSubstTy' distributes over 'sizeOrdPred'.
iterSubstSizeOrdPred ::
    foreach (d :: Nat) (ts :: List Arg) (rel :: SizeOrdRel) (s :: SizeSort) (l :: Ty) (r :: Ty) ->
    iterSubstTy d ts (sizeOrdPred rel s l r) :~: sizeOrdPred rel s (iterSubstTy d ts l) (iterSubstTy d ts r)
iterSubstSizeOrdPred _ [] _ _ _ _ = Refl
iterSubstSizeOrdPred d (_ : ts) SizeLt s l r = case iterSubstSizeOrdPred (Succ d) ts SizeLt s l r of Refl -> Refl
iterSubstSizeOrdPred d (_ : ts) SizeLe s l r = case iterSubstSizeOrdPred (Succ d) ts SizeLe s l r of Refl -> Refl

-- | A well-formed slot telescope produces a scoped 'slotsPushTy'.
slotsPushTyImage ::
    foreach (sig :: Sig) (ps :: List Entry) (slots :: List Slot) ->
    WfSlots sig ps slots ->
    I.ImageTy (I.Bounds (lenCtx ps) (lenCtx ps)) (slotsPushTy slots)
slotsPushTyImage _ _ [] WfSlotsNil = I.ImageTy (Is I.TMatchability) Refl
slotsPushTyImage sig ps (SEx k : slots) (WfSlotsEx _ (I.ImageK (Is k0) Refl) wf) =
    case slotsPushTyImage sig (EType k : ps) slots wf of
        I.ImageTy (Is b0) Refl -> I.ImageTy (Is (I.TAll ModeP (I.TTm (I.EMatch Unmatchable)) k0 b0)) Refl
slotsPushTyImage sig ps (SEq _ _ (MkEqn l rt) : slots) (WfSlotsEq _ _ _ _ (I.ImageK (Is k10) Refl) (I.ImageK (Is k20) Refl) (I.ImageTy (Is l0) Refl) (I.ImageTy (Is r0) Refl) wf) =
    case slotsPushTyImage sig (ECoer l rt : ps) slots wf of
        I.ImageTy (Is b0) Refl -> I.ImageTy (Is (I.TCoArr k10 k20 l0 r0 b0)) Refl
slotsPushTyImage sig ps (SEqR _ : slots) (WfSlotsEqR _ _ (I.ImageTy (Is l0) Refl) (I.ImageTy (Is r0) Refl) wf) =
    case slotsPushTyImage sig ps slots wf of
        I.ImageTy (Is b0) Refl ->
            I.ImageTy
                ( Is
                    ( I.TArr
                        ModeP
                        (I.TTm (I.EMatch Unmatchable))
                        I.TMultMany
                        (I.TTypeHead SortType (I.TRepBoxed (I.TLevVal LevLifted)))
                        (I.TTypeHead SortType (I.TRepBoxed (I.TLevVal LevLifted)))
                        l0
                        ( I.TArr
                            ModeP
                            (I.TTm (I.EMatch Unmatchable))
                            I.TMultMany
                            (I.TTypeHead SortType (I.TRepBoxed (I.TLevVal LevLifted)))
                            (I.TTypeHead SortType (I.TRepBoxed (I.TLevVal LevLifted)))
                            r0
                            b0
                        )
                    )
                )
                Refl
slotsPushTyImage sig ps (SPrimField _ : slots) (WfSlotsPrim wf) =
    slotsPushTyImage sig ps slots wf
slotsPushTyImage sig ps (SSizeOrd rel s _ _ : slots) (WfSlotsSizeOrd _ _ (I.ImageTy (Is l0) Refl) (I.ImageTy (Is r0) Refl) wf) =
    case slotsPushTyImage sig ps slots wf of
        I.ImageTy (Is b0) Refl -> case rel of
            SizeLt -> I.ImageTy (Is (I.TSizeArr (I.TSizeLt s l0 r0) b0)) Refl
            SizeLe -> I.ImageTy (Is (I.TSizeArr (I.TSizeLe s l0 r0) b0)) Refl
slotsPushTyImage sig ps (SField _ f : slots) (WfSlotsField _ (I.ImageTy (Is mp0) Refl) _ (I.ImageTy (Is f0) Refl) wf) =
    case slotsPushTyImage sig (ERet f : ps) slots wf of
        I.ImageTy (Is b0) Refl -> I.ImageTy (Is (I.TPi ModeP Specified mp0 f0 b0)) Refl

-- | A well-formed constructor declaration produces a scoped 'conPushTy'.
conPushTyImage ::
    foreach (sig :: Sig) (ps :: List Entry) (ks :: List Kind) (slots :: List Slot) ->
    WfKinds sig ps ks ->
    WfSlots sig (paramCtxAcc ps ks) slots ->
    I.ImageTy (I.Bounds (lenCtx ps) (lenCtx ps)) (conPushTy ks slots)
conPushTyImage sig ps [] slots WfKindsNil wf = slotsPushTyImage sig ps slots wf
conPushTyImage sig ps (k : ks) slots (WfKindsCons _ scK wfKs) wfSlots =
    case widenImageK (lenCtx ps) k scK of
        I.ImageK (Is k0) Refl -> case conPushTyImage sig (EType k : ps) ks slots wfKs wfSlots of
            I.ImageTy (Is b0) Refl -> I.ImageTy (Is (I.TAll ModeP (I.TTm (I.EMatch Unmatchable)) k0 b0)) Refl

-- | A well-formed slot telescope produces a well-kinded 'slotsPushTy'.
slotsPushTyKind ::
    foreach (sig :: Sig) (ps :: List Entry) (slots :: List Slot) ->
    WfSlots sig ps slots ->
    HasKind sig ps (slotsPushTy slots) KType
slotsPushTyKind _ _ [] WfSlotsNil = KMatchability
slotsPushTyKind sig ps (SEx k : slots) (WfSlotsEx wk _ wf) =
    KAll (KTm TyMatch (liftedResult KMatchability) Refl) wk (slotsPushTyKind sig (EType k : ps) slots wf)
slotsPushTyKind sig ps (SEq _ _ (MkEqn l rt) : slots) (WfSlotsEq wrk1 wrk2 hl hr _ _ _ _ wf) =
    KCoArr wrk1 wrk2 hl hr (slotsPushTyKind sig (ECoer l rt : ps) slots wf)
slotsPushTyKind sig ps (SEqR _ : slots) (WfSlotsEqR hl hr _ _ wf) =
    kArrLifted
        (KTm TyMatch (liftedResult KMatchability) Refl)
        KMultMany
        hl
        (kArrLifted (KTm TyMatch (liftedResult KMatchability) Refl) KMultMany hr (slotsPushTyKind sig ps slots wf))
slotsPushTyKind sig ps (SPrimField _ : slots) (WfSlotsPrim wf) = slotsPushTyKind sig ps slots wf
slotsPushTyKind sig ps (SSizeOrd rel _ _ _ : slots) (WfSlotsSizeOrd hl hr _ _ wf) = case rel of
    SizeLt -> KSizeArr (KSizeLt hl hr) (slotsPushTyKind sig ps slots wf)
    SizeLe -> KSizeArr (KSizeLe hl hr) (slotsPushTyKind sig ps slots wf)
slotsPushTyKind sig ps (SField _ f : slots) (WfSlotsField hm _ hf _ wf) =
    KPi Refl hm hf (slotsPushTyKind sig (ERet f : ps) slots wf)

-- | A well-formed constructor declaration produces a well-kinded 'conPushTy'.
conPushTyKind ::
    foreach (sig :: Sig) (ps :: List Entry) (ks :: List Kind) (slots :: List Slot) ->
    WfKinds sig ps ks ->
    WfSlots sig (paramCtxAcc ps ks) slots ->
    HasKind sig ps (conPushTy ks slots) KType
conPushTyKind sig ps [] slots WfKindsNil wf = slotsPushTyKind sig ps slots wf
conPushTyKind sig ps (k : ks) slots (WfKindsCons wk _ wfKs) wfSlots =
    KAll (KTm TyMatch (liftedResult KMatchability) Refl) wk (conPushTyKind sig (EType k : ps) ks slots wfKs wfSlots)

-- | Witness that @suf@ is the suffix of @ts@ starting at position @i@.
type SuffixLookup :: List Ty -> Nat -> List Ty -> Type
data SuffixLookup ts i suf where
    SLNil :: SuffixLookup ts i []
    SLCons :: Lookup ts i t -> SuffixLookup ts (Succ i) suf -> SuffixLookup ts i (t : suf)

-- | Shift a 'SuffixLookup' under one cons cell.
liftSuffixLookup :: SuffixLookup ts i suf -> SuffixLookup (x : ts) (Succ i) suf
liftSuffixLookup SLNil = SLNil
liftSuffixLookup (SLCons l rest) = SLCons (LThere l) (liftSuffixLookup rest)

-- | Build the full 'SuffixLookup' for a list starting at @Zero@.
mkSuffixLookup :: foreach (ts :: List Ty) -> SuffixLookup ts Zero ts
mkSuffixLookup [] = SLNil
mkSuffixLookup (_ : ts) = SLCons LHere (liftSuffixLookup (mkSuffixLookup ts))

-- | Instantiate the nominal constructor push coercion across universal parameters.
kpushParamsOk ::
    forall d ts1 ts2 u1 u2.
    foreach (sig :: Sig) (g :: List Entry) (ps :: List Entry) (ks :: List Kind) (slots :: List Slot) (co :: Co) (c :: Co) (i :: Nat) (rem1 :: List Ty) (rem2 :: List Ty) (env1 :: List Ty) (env2 :: List Ty) ->
    CoHas sig g co u1 u2 ->
    tConSpine u1 :~: IsConSpine d ts1 ->
    tConSpine u2 :~: IsConSpine d ts2 ->
    SuffixLookup ts1 i rem1 ->
    SuffixLookup ts2 i rem2 ->
    WfKinds sig ps ks ->
    EnvOk sig g ps (tyArgs env1) ->
    EnvOk sig g ps (tyArgs env2) ->
    KArgs sig g rem1 ks env1 ->
    KArgs sig g rem2 ks env2 ->
    CoHas sig g c (iterSubstTy Zero (tyArgs env1) (conPushTy ks slots)) (iterSubstTy Zero (tyArgs env2) (conPushTy ks slots)) ->
    CoHas
        sig
        g
        (kpushParams ks co c i)
        (iterSubstTy Zero (tyArgs (revAppendTys rem1 env1)) (slotsPushTy slots))
        (iterSubstTy Zero (tyArgs (revAppendTys rem2 env2)) (slotsPushTy slots))
kpushParamsOk _ _ _ [] _ _ _ _ [] [] _ _ _ _ _ SLNil SLNil WfKindsNil _ _ KArgsNil KArgsNil dc = dc
kpushParamsOk sig g ps (k : ks) slots co c i (t1 : rem1) (t2 : rem2) env1 env2 dco eqSp1 eqSp2 (SLCons l1 sl1) (SLCons l2 sl2) (WfKindsCons _ scK wfKs) eok1 eok2 (KArgsCons hk1 ka1) (KArgsCons hk2 ka2) dc =
    let scKw = widenImageK (lenCtx ps) k scK
     in case iterSubstTAll @ModeP Zero (tyArgs env1) (TTm (EMatch Unmatchable)) k (conPushTy ks slots) of
            Refl -> case iterSubstTAll @ModeP Zero (tyArgs env2) (TTm (EMatch Unmatchable)) k (conPushTy ks slots) of
                Refl -> case iterSubstUnm Zero (tyArgs env1) of
                    Refl -> case iterSubstUnm Zero (tyArgs env2) of
                        Refl -> case envLenEq eok1 of
                            Refl -> case envLenEq eok2 of
                                Refl -> case substParamsEqIterKind (tyArgs env1) k (envAllCanon sig g ps (tyArgs env1) eok1) scKw of
                                    Refl -> case substParamsEqIterKind (tyArgs env2) k (envAllCanon sig g ps (tyArgs env2) eok2) scKw of
                                        Refl ->
                                            kpushParamsOk
                                                sig
                                                g
                                                (EType k : ps)
                                                ks
                                                slots
                                                co
                                                (CoInst c (CoNth i co))
                                                (Succ i)
                                                rem1
                                                rem2
                                                (t1 : env1)
                                                (t2 : env2)
                                                dco
                                                eqSp1
                                                eqSp2
                                                sl1
                                                sl2
                                                wfKs
                                                (EnvType hk1 scKw eok1)
                                                (EnvType hk2 scKw eok2)
                                                ka1
                                                ka2
                                                (CInst dc (CNthCon dco eqSp1 eqSp2 l1 l2) hk1 hk2)

-- | Case split on whether a type head is the closed lifted 'TypeHeadLifted'.
type LiftedHeadView :: Ty -> Type
data LiftedHeadView h where
    IsLiftedHead :: LiftedHeadView TypeHeadLifted
    NotLiftedHead :: isLiftedTypeHead h :~: False -> LiftedHeadView h

-- | Decide whether a type head is the closed lifted 'TypeHeadLifted'.
liftedHeadView :: foreach (h :: Ty) -> LiftedHeadView h
liftedHeadView h = case isLiftedTypeHead h of
    False -> NotLiftedHead Refl
    True -> case h of
        TTypeHead SortType (TRepBoxed (TLevVal LevLifted)) -> IsLiftedHead

{- | The pushed arguments of a constructor under a nominal coercion via Pico's
@build_kpush_co@ (thesis, Section 5.9, Figure 5.14). See Note [Preservation of the push].
-}
pushSlotsOk ::
    foreach (sig :: Sig) (g :: List Entry) (slots :: List Slot) (c :: Co) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (env1 :: List Arg) (env2 :: List Arg) (ps :: List Entry) ->
    EnvOk sig g ps env1 ->
    EnvOk sig g ps env2 ->
    CoHas sig g c (iterSubstTy Zero env1 (slotsPushTy slots)) (iterSubstTy Zero env2 (slotsPushTy slots)) ->
    WfSlots sig ps slots ->
    SlotsOk sig g slots xs kos es env1 ->
    SlotsOk sig g slots (kpushXs slots c xs kos es) (kpushKos slots c xs kos es) (kpushEs slots c xs kos es) env2
pushSlotsOk _ _ [] _ [] [] [] _ _ _ _ _ _ WfSlotsNil SlotsNil = SlotsNil
pushSlotsOk sig g (SEx (KTy KClassSort h) : slots) c (x : xs) kos es env1 env2 ps eok1 eok2 dc (WfSlotsEx (WfKTypeHead _) scK wf) (SlotsEx kx rest) =
    case liftedHeadView h of
        IsLiftedHead ->
            case iterSubstTAll @ModeP Zero env1 (TTm (EMatch Unmatchable)) KType (slotsPushTy slots) of
                Refl -> case iterSubstTAll @ModeP Zero env2 (TTm (EMatch Unmatchable)) KType (slotsPushTy slots) of
                    Refl -> case iterSubstKindKType Zero env1 of
                        Refl -> case iterSubstKindKType Zero env2 of
                            Refl ->
                                SlotsEx
                                    kx
                                    ( pushSlotsOk
                                        sig
                                        g
                                        slots
                                        (CoInst c (CoRefl x))
                                        xs
                                        kos
                                        es
                                        (ArgTy x : env1)
                                        (ArgTy x : env2)
                                        (EType kType : ps)
                                        (EnvType kx scK eok1)
                                        (EnvType kx scK eok2)
                                        (CInst dc (CRefl kx) kx kx)
                                        wf
                                        rest
                                    )
        NotLiftedHead eqFalse -> case eqFalse of
            Refl -> case iterSubstTAll @ModeP Zero env1 (TTm (EMatch Unmatchable)) (KTy KClassSort h) (slotsPushTy slots) of
                Refl -> case iterSubstTAll @ModeP Zero env2 (TTm (EMatch Unmatchable)) (KTy KClassSort h) (slotsPushTy slots) of
                    Refl -> case envLenEq eok1 of
                        Refl -> case envLenEq eok2 of
                            Refl -> case substParamsEqIterKind env1 (KTy KClassSort h) (envAllCanon sig g ps env1 eok1) scK of
                                Refl -> case substParamsEqIterKind env2 (KTy KClassSort h) (envAllCanon sig g ps env2 eok2) scK of
                                    Refl ->
                                        let kx' = KCast SHKType kx (KCAllDom (RCSub dc))
                                            x' = TCast x (KCoAllDom (RCoSub c))
                                         in SlotsEx
                                                kx'
                                                ( pushSlotsOk
                                                    sig
                                                    g
                                                    slots
                                                    (CoInst c (CoGReflFun x (KCoAllDom (RCoSub c))))
                                                    xs
                                                    kos
                                                    es
                                                    (ArgTy x : env1)
                                                    (ArgTy x' : env2)
                                                    (EType (KTy KClassSort h) : ps)
                                                    (EnvType kx scK eok1)
                                                    (EnvType kx' scK eok2)
                                                    (CInst dc (CGReflFun kx') kx kx')
                                                    wf
                                                    rest
                                                )
pushSlotsOk sig g (SEx (KTy (KClassVal h) f) : slots) c (x : xs) kos es env1 env2 ps eok1 eok2 dc (WfSlotsEx wk sc wf) (SlotsEx kx rest) =
    case iterSubstTAll @ModeP Zero env1 (TTm (EMatch Unmatchable)) (KTy (KClassVal h) f) (slotsPushTy slots) of
        Refl -> case iterSubstTAll @ModeP Zero env2 (TTm (EMatch Unmatchable)) (KTy (KClassVal h) f) (slotsPushTy slots) of
            Refl -> case envLenEq eok1 of
                Refl -> case envLenEq eok2 of
                    Refl -> case substParamsEqIterKind env1 (KTy (KClassVal h) f) (envAllCanon sig g ps env1 eok1) sc of
                        Refl -> case substParamsEqIterKind env2 (KTy (KClassVal h) f) (envAllCanon sig g ps env2 eok2) sc of
                            Refl -> case paramsWfKind sig g ps env2 (KTy (KClassVal h) f) eok2 sc wk of
                                WfKTy kr2 kf2 ->
                                    let kco = CKindDom (KCAllDom (RCSub dc))
                                        rt2 = RuntimeType (relWkKind g kr2) (relWkKind g kf2)
                                        kx' = KTm (TyCast (unreflectTyping g x kx) (relWkCo g kco) rt2) rt2 Refl
                                        x' = TTm (ECast (unreflect x) (CoKindDom (KCoAllDom (RCoSub c))))
                                     in SlotsEx
                                            kx'
                                            ( pushSlotsOk
                                                sig
                                                g
                                                slots
                                                (CoInst c (CoGRefl x (CoKindDom (KCoAllDom (RCoSub c)))))
                                                xs
                                                kos
                                                es
                                                (ArgTy x : env1)
                                                (ArgTy x' : env2)
                                                (EType (KTy (KClassVal h) f) : ps)
                                                (EnvType kx sc eok1)
                                                (EnvType kx' sc eok2)
                                                (CInst dc (CGRefl kx kco kx') kx kx')
                                                wf
                                                rest
                                            )
pushSlotsOk sig g (SEx (KFun m k1 k2) : slots) c (x : xs) kos es env1 env2 ps eok1 eok2 dc (WfSlotsEx (WfKFun _ _ _ _) scK wf) (SlotsEx kx rest) =
    case iterSubstTAll @ModeP Zero env1 (TTm (EMatch Unmatchable)) (KFun m k1 k2) (slotsPushTy slots) of
        Refl -> case iterSubstTAll @ModeP Zero env2 (TTm (EMatch Unmatchable)) (KFun m k1 k2) (slotsPushTy slots) of
            Refl -> case iterSubstKindKFun Zero env1 m k1 k2 of
                Refl -> case iterSubstKindKFun Zero env2 m k1 k2 of
                    Refl -> case envLenEq eok1 of
                        Refl -> case envLenEq eok2 of
                            Refl -> case substParamsEqIterKind env1 (KFun m k1 k2) (envAllCanon sig g ps env1 eok1) scK of
                                Refl -> case substParamsEqIterKind env2 (KFun m k1 k2) (envAllCanon sig g ps env2 eok2) scK of
                                    Refl ->
                                        let kx' = KCast SHKFun kx (KCAllDom (RCSub dc))
                                            x' = TCast x (KCoAllDom (RCoSub c))
                                         in SlotsEx
                                                kx'
                                                ( pushSlotsOk
                                                    sig
                                                    g
                                                    slots
                                                    (CoInst c (CoGReflFun x (KCoAllDom (RCoSub c))))
                                                    xs
                                                    kos
                                                    es
                                                    (ArgTy x : env1)
                                                    (ArgTy x' : env2)
                                                    (EType (KFun m k1 k2) : ps)
                                                    (EnvType kx scK eok1)
                                                    (EnvType kx' scK eok2)
                                                    (CInst dc (CGReflFun kx') kx kx')
                                                    wf
                                                    rest
                                                )
pushSlotsOk sig g (SEx (KCoFun t1 t2 k) : slots) c (x : xs) kos es env1 env2 ps eok1 eok2 dc (WfSlotsEx (WfKCoFun _ _ _ _) scK wf) (SlotsEx kx rest) =
    case iterSubstTAll @ModeP Zero env1 (TTm (EMatch Unmatchable)) (KCoFun t1 t2 k) (slotsPushTy slots) of
        Refl -> case iterSubstTAll @ModeP Zero env2 (TTm (EMatch Unmatchable)) (KCoFun t1 t2 k) (slotsPushTy slots) of
            Refl -> case iterSubstKindKCoFun Zero env1 t1 t2 k of
                Refl -> case iterSubstKindKCoFun Zero env2 t1 t2 k of
                    Refl -> case envLenEq eok1 of
                        Refl -> case envLenEq eok2 of
                            Refl -> case substParamsEqIterKind env1 (KCoFun t1 t2 k) (envAllCanon sig g ps env1 eok1) scK of
                                Refl -> case substParamsEqIterKind env2 (KCoFun t1 t2 k) (envAllCanon sig g ps env2 eok2) scK of
                                    Refl ->
                                        let kx' = KCast SHKCoFun kx (KCAllDom (RCSub dc))
                                            x' = TCast x (KCoAllDom (RCoSub c))
                                         in SlotsEx
                                                kx'
                                                ( pushSlotsOk
                                                    sig
                                                    g
                                                    slots
                                                    (CoInst c (CoGReflFun x (KCoAllDom (RCoSub c))))
                                                    xs
                                                    kos
                                                    es
                                                    (ArgTy x : env1)
                                                    (ArgTy x' : env2)
                                                    (EType (KCoFun t1 t2 k) : ps)
                                                    (EnvType kx scK eok1)
                                                    (EnvType kx' scK eok2)
                                                    (CInst dc (CGReflFun kx') kx kx')
                                                    wf
                                                    rest
                                                )
pushSlotsOk sig g (SEq k1 k2 (MkEqn l rt) : slots) c xs (RANom ko : kos) es env1 env2 ps eok1 eok2 dc (WfSlotsEq _ _ _ _ _ _ scL scR wf) (SlotsEq dk rest) =
    case iterSubstTCoArr Zero env1 k1 k2 l rt (slotsPushTy slots) of
        Refl -> case iterSubstTCoArr Zero env2 k1 k2 l rt (slotsPushTy slots) of
            Refl -> case envLenEq eok1 of
                Refl -> case envLenEq eok2 of
                    Refl -> case substParamsEqIterTy env1 l (envAllCanon sig g ps env1 eok1) scL of
                        Refl -> case substParamsEqIterTy env1 rt (envAllCanon sig g ps env1 eok1) scR of
                            Refl -> case substParamsEqIterTy env2 l (envAllCanon sig g ps env2 eok2) scL of
                                Refl -> case substParamsEqIterTy env2 rt (envAllCanon sig g ps env2 eok2) scR of
                                    Refl ->
                                        let cL = CCoArrL (RCSub dc)
                                            cR = CCoArrR (RCSub dc)
                                            ko' = CoTrans (CoSym (CoCoArrL (RCoSub c))) (CoTrans ko (CoCoArrR (RCoSub c)))
                                            dk' = CTrans (CSym cL) (CTrans dk cR)
                                         in SlotsEq
                                                dk'
                                                ( pushSlotsOk
                                                    sig
                                                    g
                                                    slots
                                                    (CoCoInst c ko ko')
                                                    xs
                                                    kos
                                                    es
                                                    (ArgCo ko : env1)
                                                    (ArgCo ko' : env2)
                                                    (ECoer l rt : ps)
                                                    (EnvCo (Is ko) dk scL scR eok1)
                                                    (EnvCo (Is ko') dk' scL scR eok2)
                                                    (CCoInst dc dk dk')
                                                    wf
                                                    rest
                                                )
pushSlotsOk sig g (SEqR (MkEqn l rt) : slots) c xs (RARep _ : kos) es env1 env2 ps eok1 eok2 dc (WfSlotsEqR _ _ scL scR wf) (SlotsEqR dk rest) =
    let iterSubstUnmatch :: foreach (n :: Nat) (ev :: List Arg) -> iterSubstTy n ev (TTm (EMatch Unmatchable)) :~: TTm (EMatch Unmatchable)
        iterSubstUnmatch _ [] = Refl
        iterSubstUnmatch n (_ : ev) = case iterSubstUnmatch (Succ n) ev of Refl -> Refl
        iterSubstMultMany :: foreach (n :: Nat) (ev :: List Arg) -> iterSubstTy n ev TMultMany :~: TMultMany
        iterSubstMultMany _ [] = Refl
        iterSubstMultMany n (_ : ev) = case iterSubstMultMany (Succ n) ev of Refl -> Refl
     in case (iterSubstUnmatch Zero env1, iterSubstUnmatch Zero env2, iterSubstMultMany Zero env1, iterSubstMultMany Zero env2) of
            (Refl, Refl, Refl, Refl) ->
                case (iterSubstTypeHeadLifted Zero env1, iterSubstTypeHeadLifted Zero env2) of
                    (Refl, Refl) ->
                        case iterSubstTArr @ModeP Zero env1 (TTm (EMatch Unmatchable)) TMultMany typeHeadLifted typeHeadLifted l (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany typeHeadLifted typeHeadLifted rt (slotsPushTy slots)) of
                            Refl -> case iterSubstTArr @ModeP Zero env2 (TTm (EMatch Unmatchable)) TMultMany typeHeadLifted typeHeadLifted l (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany typeHeadLifted typeHeadLifted rt (slotsPushTy slots)) of
                                Refl -> case iterSubstTArr @ModeP Zero env1 (TTm (EMatch Unmatchable)) TMultMany typeHeadLifted typeHeadLifted rt (slotsPushTy slots) of
                                    Refl -> case iterSubstTArr @ModeP Zero env2 (TTm (EMatch Unmatchable)) TMultMany typeHeadLifted typeHeadLifted rt (slotsPushTy slots) of
                                        Refl -> case envLenEq eok1 of
                                            Refl -> case envLenEq eok2 of
                                                Refl -> case substParamsEqIterTy env1 l (envAllCanon sig g ps env1 eok1) scL of
                                                    Refl -> case substParamsEqIterTy env1 rt (envAllCanon sig g ps env1 eok1) scR of
                                                        Refl -> case substParamsEqIterTy env2 l (envAllCanon sig g ps env2 eok2) scL of
                                                            Refl -> case substParamsEqIterTy env2 rt (envAllCanon sig g ps env2 eok2) scR of
                                                                Refl ->
                                                                    let dc1 = CCod dc
                                                                        dc2 = CCod dc1
                                                                        cL = CDom OrdinaryFun OrdinaryFun dc
                                                                        cR = CDom OrdinaryFun OrdinaryFun dc1
                                                                     in SlotsEqR
                                                                            (RCTrans (RCSym (RCSub cL)) (RCTrans dk (RCSub cR)))
                                                                            (pushSlotsOk sig g slots (CoCod (CoCod c)) xs kos es env1 env2 ps eok1 eok2 dc2 wf rest)
pushSlotsOk sig g (SPrimField _ : slots) c xs kos (_ : es) env1 env2 ps eok1 eok2 dc (WfSlotsPrim wf) (SlotsPrim de rest) =
    SlotsPrim de (pushSlotsOk sig g slots c xs kos es env1 env2 ps eok1 eok2 dc wf rest)
pushSlotsOk sig g (SSizeOrd rel s l rt : slots) c xs (RASizeOrd _ : kos) es env1 env2 ps eok1 eok2 dc (WfSlotsSizeOrd kl kr scL scR wf) (SlotsSizeOrd dev rest) =
    case iterSubstTSizeArr Zero env1 (sizeOrdPred rel s l rt) (slotsPushTy slots) of
        Refl -> case iterSubstTSizeArr Zero env2 (sizeOrdPred rel s l rt) (slotsPushTy slots) of
            Refl -> case iterSubstSizeOrdPred Zero env1 rel s l rt of
                Refl -> case iterSubstSizeOrdPred Zero env2 rel s l rt of
                    Refl -> case envLenEq eok1 of
                        Refl -> case envLenEq eok2 of
                            Refl -> case substParamsEqIterTy env1 l (envAllCanon sig g ps env1 eok1) scL of
                                Refl -> case substParamsEqIterTy env1 rt (envAllCanon sig g ps env1 eok1) scR of
                                    Refl -> case substParamsEqIterTy env2 l (envAllCanon sig g ps env2 eok2) scL of
                                        Refl -> case substParamsEqIterTy env2 rt (envAllCanon sig g ps env2 eok2) scR of
                                            Refl ->
                                                let kl2 = paramsSizeOrdLeftKind sig g ps env2 l rel s eok2 scL kl
                                                    kr2 = paramsSizeSortKind sig g ps env2 rt s eok2 scR kr
                                                 in case rel of
                                                        SizeLt ->
                                                            let cPred = CSizeArrDom (RCSub dc)
                                                             in SlotsSizeOrd
                                                                    (SO_CastLt dev (CSizeOrdLtL cPred) (CSizeOrdLtR cPred) kl2 kr2)
                                                                    (pushSlotsOk sig g slots (CoSizeArrCod c) xs kos es env1 env2 ps eok1 eok2 (CSizeArrCod dc) wf rest)
                                                        SizeLe ->
                                                            let cPred = CSizeArrDom (RCSub dc)
                                                             in SlotsSizeOrd
                                                                    (SO_CastLe dev (CSizeOrdLeL cPred) (CSizeOrdLeR cPred) kl2 kr2)
                                                                    (pushSlotsOk sig g slots (CoSizeArrCod c) xs kos es env1 env2 ps eok1 eok2 (CSizeArrCod dc) wf rest)
pushSlotsOk sig g (SField mp f : slots) c xs kos (e : es) env1 env2 ps eok1 eok2 dc (WfSlotsField _ _ kf scF wf) (SlotsField _ de rest) =
    case iterSubstTPi @ModeP Zero env1 Specified mp f (slotsPushTy slots) of
        Refl -> case iterSubstTPi @ModeP Zero env2 Specified mp f (slotsPushTy slots) of
            Refl -> case envLenEq eok1 of
                Refl -> case envLenEq eok2 of
                    Refl -> case substParamsEqIterTy env1 f (envAllCanon sig g ps env1 eok1) scF of
                        Refl -> case substParamsEqIterTy env2 f (envAllCanon sig g ps env2 eok2) scF of
                            Refl ->
                                let fco = CPiDom dc
                                    kf1 = paramsKind sig g ps env1 f eok1 scF kf
                                    kf2 = paramsKind sig g ps env2 f eok2 scF kf
                                    de' = TyCast de fco (liftedResult kf2)
                                    e' = ECast e (CoPiDom c)
                                    hk1 = reflectKind sig g e de (liftedResult (relWkKind g kf1))
                                    hk2 = reflectKind sig g e' de' (liftedResult (relWkKind g kf2))
                                 in case typedCanon sig e de of
                                        Refl ->
                                            SlotsField
                                                (relWkKind g kf2)
                                                de'
                                                ( pushSlotsOk
                                                    sig
                                                    g
                                                    slots
                                                    (CoInstR c (CoGRefl (reflect e) (CoPiDom c)))
                                                    xs
                                                    kos
                                                    es
                                                    (ArgTy (reflect e) : env1)
                                                    (ArgTy (reflect e') : env2)
                                                    (ERet f : ps)
                                                    (EnvRet (Is e) de scF eok1)
                                                    (EnvRet (Is e') de' scF eok2)
                                                    (CInstR dc (CGRefl hk1 fco hk2) hk1 hk2)
                                                    wf
                                                    rest
                                                )

-- | The representationally pushed arguments of a constructor.
pushSlotsOkR ::
    forall m d ks cs.
    foreach (sig :: Sig) (g :: List Entry) (allSlots :: List Slot) (slots :: List Slot) (xsAll :: List Ty) (kosAll :: List RArg) (esAll :: List Expr) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (env :: List Arg) (env2 :: List Arg) (ps :: List Entry) (k :: Nat) (ts :: List Ty) (ts2 :: List Ty) (rco :: RCo) (j :: Nat) ->
    SlotsOkM Irrel sig g allSlots xsAll kosAll esAll (tyArgs (revTys ts)) ->
    RCoHas sig g rco (tConApp d ts) (tConApp d ts2) ->
    tConSpine (tConApp d ts) :~: IsConSpine d ts ->
    tConSpine (tConApp d ts2) :~: IsConSpine d ts2 ->
    LookupAlg sig d ks cs ->
    Lookup cs j (MkCon allSlots) ->
    sameLenKinds ks ts :~: True ->
    sameLenKinds ks ts2 :~: True ->
    SlotPrefix k allSlots (tyArgs (revTys ts)) xsAll kosAll esAll slots env xs kos es ->
    SlotPrefix
        k
        allSlots
        (tyArgs (revTys ts2))
        (pushXsOrdR (slotOrder allSlots) j rco xsAll Zero xsAll kosAll esAll)
        (pushKosOrdR (slotOrder allSlots) j rco xsAll Zero kosAll esAll kosAll esAll)
        (pushEsOrdR (slotOrder allSlots) j rco xsAll Zero kosAll esAll kosAll esAll)
        slots
        env2
        (pushXsR slots j rco xs k xsAll kosAll esAll)
        (pushKosR slots j rco xsAll k kos es kosAll esAll)
        (pushEsR slots j rco xsAll k kos es kosAll esAll) ->
    EnvOkM m sig g ps env2 ->
    WfSlots sig ps slots ->
    SlotsOkM m sig g slots xs kos es env ->
    SlotsOkM
        m
        sig
        g
        slots
        (pushXsR slots j rco xs k xsAll kosAll esAll)
        (pushKosR slots j rco xsAll k kos es kosAll esAll)
        (pushEsR slots j rco xsAll k kos es kosAll esAll)
        env2
pushSlotsOkR _ _ _ [] _ _ _ [] [] [] _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ WfSlotsNil SlotsNil = SlotsNil
pushSlotsOkR sig g allSlots (SEx (KTy KClassSort h) : slots) xsAll kosAll esAll (x : xs) kos es env env2 ps k ts ts2 rco j okAll drco eqSp1 eqSp2 ld lc slK slK2 sp1 sp2 eok2 (WfSlotsEx (WfKTypeHead _) sc wf) (SlotsEx kx rest) =
    case liftedHeadView h of
        IsLiftedHead ->
            SlotsEx
                kx
                ( pushSlotsOkR
                    sig
                    g
                    allSlots
                    slots
                    xsAll
                    kosAll
                    esAll
                    xs
                    kos
                    es
                    (ArgTy x : env)
                    (ArgTy x : env2)
                    (EType kType : ps)
                    k
                    ts
                    ts2
                    rco
                    j
                    okAll
                    drco
                    eqSp1
                    eqSp2
                    ld
                    lc
                    slK
                    slK2
                    (SPExT sp1)
                    (SPExT sp2)
                    (EnvType kx sc eok2)
                    wf
                    rest
                )
        NotLiftedHead eqFalse -> case eqFalse of
            Refl -> case plusRZero k of
                Refl ->
                    let hk = HKType Refl
                        cf =
                            CFieldR
                                drco
                                eqSp1
                                eqSp2
                                ld
                                lc
                                slK
                                slK2
                                (spSlotAt sp1 (SAExArrHere hk))
                                okAll
                                (spInst sp1 Zero)
                                (spInst sp2 Zero)
                        kx' = KCast SHKType kx (KCAllDom (RCSub cf))
                     in SlotsEx
                            kx'
                            ( pushSlotsOkR
                                sig
                                g
                                allSlots
                                slots
                                xsAll
                                kosAll
                                esAll
                                xs
                                kos
                                es
                                (ArgTy x : env)
                                (ArgTy (TCast x (KCoAllDom (RCoSub (CoFieldR j k xsAll kosAll esAll rco)))) : env2)
                                (EType (KTy KClassSort h) : ps)
                                (Succ k)
                                ts
                                ts2
                                rco
                                j
                                okAll
                                drco
                                eqSp1
                                eqSp2
                                ld
                                lc
                                slK
                                slK2
                                (SPExArr hk sp1)
                                (SPExArr hk sp2)
                                (EnvType kx' sc eok2)
                                wf
                                rest
                            )
pushSlotsOkR sig g allSlots (SEx (KTy (KClassVal h) f) : slots) xsAll kosAll esAll (x : xs) kos es env env2 ps k ts ts2 rco j okAll drco eqSp1 eqSp2 ld lc slK slK2 sp1 sp2 eok2 (WfSlotsEx wk sc wf) (SlotsEx kx rest) =
    case plusRZero k of
        Refl -> case paramsWfKind sig g ps env2 (KTy (KClassVal h) f) eok2 sc wk of
            WfKTy kr2 kf2 ->
                let cf = CFieldR drco eqSp1 eqSp2 ld lc slK slK2 (spSlotAt sp1 SAExKHere) okAll (spInst sp1 Zero) (spInst sp2 Zero)
                    rt2 = RuntimeType (relWkKind g kr2) (relWkKind g kf2)
                    kx' = KTm (TyCast (unreflectTyping g x kx) (relWkCo g cf) rt2) rt2 Refl
                 in SlotsEx
                        kx'
                        ( pushSlotsOkR
                            sig
                            g
                            allSlots
                            slots
                            xsAll
                            kosAll
                            esAll
                            xs
                            kos
                            es
                            (ArgTy x : env)
                            (ArgTy (TTm (ECast (unreflect x) (CoFieldR j k xsAll kosAll esAll rco))) : env2)
                            (EType (KTy (KClassVal h) f) : ps)
                            (Succ k)
                            ts
                            ts2
                            rco
                            j
                            okAll
                            drco
                            eqSp1
                            eqSp2
                            ld
                            lc
                            slK
                            slK2
                            (SPExK sp1)
                            (SPExK sp2)
                            (EnvType kx' sc eok2)
                            wf
                            rest
                        )
pushSlotsOkR sig g allSlots (SEx (KFun m k1 k2) : slots) xsAll kosAll esAll (x : xs) kos es env env2 ps k ts ts2 rco j okAll drco eqSp1 eqSp2 ld lc slK slK2 sp1 sp2 eok2 (WfSlotsEx (WfKFun _ _ _ _) scK wf) (SlotsEx kx rest) =
    case plusRZero k of
        Refl ->
            let cf =
                    CFieldR
                        drco
                        eqSp1
                        eqSp2
                        ld
                        lc
                        slK
                        slK2
                        (spSlotAt sp1 (SAExArrHere HKFun))
                        okAll
                        (spInst sp1 Zero)
                        (spInst sp2 Zero)
                kx' = KCast SHKFun kx (KCAllDom (RCSub cf))
             in SlotsEx
                    kx'
                    ( pushSlotsOkR
                        sig
                        g
                        allSlots
                        slots
                        xsAll
                        kosAll
                        esAll
                        xs
                        kos
                        es
                        (ArgTy x : env)
                        (ArgTy (TCast x (KCoAllDom (RCoSub (CoFieldR j k xsAll kosAll esAll rco)))) : env2)
                        (EType (KFun m k1 k2) : ps)
                        (Succ k)
                        ts
                        ts2
                        rco
                        j
                        okAll
                        drco
                        eqSp1
                        eqSp2
                        ld
                        lc
                        slK
                        slK2
                        (SPExArr HKFun sp1)
                        (SPExArr HKFun sp2)
                        (EnvType kx' scK eok2)
                        wf
                        rest
                    )
pushSlotsOkR sig g allSlots (SEx (KCoFun t1 t2 k0) : slots) xsAll kosAll esAll (x : xs) kos es env env2 ps k ts ts2 rco j okAll drco eqSp1 eqSp2 ld lc slK slK2 sp1 sp2 eok2 (WfSlotsEx (WfKCoFun _ _ _ _) scK wf) (SlotsEx kx rest) =
    case plusRZero k of
        Refl ->
            let cf =
                    CFieldR
                        drco
                        eqSp1
                        eqSp2
                        ld
                        lc
                        slK
                        slK2
                        (spSlotAt sp1 (SAExArrHere HKCoFun))
                        okAll
                        (spInst sp1 Zero)
                        (spInst sp2 Zero)
                kx' = KCast SHKCoFun kx (KCAllDom (RCSub cf))
             in SlotsEx
                    kx'
                    ( pushSlotsOkR
                        sig
                        g
                        allSlots
                        slots
                        xsAll
                        kosAll
                        esAll
                        xs
                        kos
                        es
                        (ArgTy x : env)
                        (ArgTy (TCast x (KCoAllDom (RCoSub (CoFieldR j k xsAll kosAll esAll rco)))) : env2)
                        (EType (KCoFun t1 t2 k0) : ps)
                        (Succ k)
                        ts
                        ts2
                        rco
                        j
                        okAll
                        drco
                        eqSp1
                        eqSp2
                        ld
                        lc
                        slK
                        slK2
                        (SPExArr HKCoFun sp1)
                        (SPExArr HKCoFun sp2)
                        (EnvType kx' scK eok2)
                        wf
                        rest
                    )
pushSlotsOkR sig g allSlots (SEq _ _ (MkEqn l rt) : slots) xsAll kosAll esAll xs (RANom c : kos) es env env2 ps k ts ts2 rco j okAll drco eqSp1 eqSp2 ld lc slK slK2 sp1 sp2 eok2 (WfSlotsEq _ _ _ _ _ _ scL scR wf) (SlotsEq dk rest) =
    case plusRZero k of
        Refl -> case plusRSuccR k Zero of
            Refl ->
                let cL = CFieldR drco eqSp1 eqSp2 ld lc slK slK2 (spSlotAt sp1 SAEqL) okAll (spInst sp1 Zero) (spInst sp2 Zero)
                    cR = CFieldR drco eqSp1 eqSp2 ld lc slK slK2 (spSlotAt sp1 SAEqR) okAll (spInst sp1 (Succ Zero)) (spInst sp2 (Succ Zero))
                    c' = CoTrans (CoSym (CoFieldR j k xsAll kosAll esAll rco)) (CoTrans c (CoFieldR j (Succ k) xsAll kosAll esAll rco))
                    dk' = CTrans (CSym cL) (CTrans dk cR)
                 in SlotsEq
                        dk'
                        ( pushSlotsOkR
                            sig
                            g
                            allSlots
                            slots
                            xsAll
                            kosAll
                            esAll
                            xs
                            kos
                            es
                            (ArgCo c : env)
                            (ArgCo c' : env2)
                            (ECoer l rt : ps)
                            (Succ (Succ k))
                            ts
                            ts2
                            rco
                            j
                            okAll
                            drco
                            eqSp1
                            eqSp2
                            ld
                            lc
                            slK
                            slK2
                            (SPEq sp1)
                            (SPEq sp2)
                            (EnvCo (Is c') dk' scL scR eok2)
                            wf
                            rest
                        )
pushSlotsOkR sig g allSlots (SEqR (MkEqn l rt) : slots) xsAll kosAll esAll xs (RARep _ : kos) es env env2 ps k ts ts2 rco j okAll drco eqSp1 eqSp2 ld lc slK slK2 sp1 sp2 eok2 (WfSlotsEqR _ _ _ _ wf) (SlotsEqR dk rest) =
    case plusRZero k of
        Refl -> case plusRSuccR k Zero of
            Refl ->
                let cL = RCField drco eqSp1 eqSp2 ld lc slK slK2 (spSlotAt sp1 SAEqLRep) okAll (spInst sp1 Zero) (spInst sp2 Zero)
                    cR = RCField drco eqSp1 eqSp2 ld lc slK slK2 (spSlotAt sp1 SAEqRRep) okAll (spInst sp1 (Succ Zero)) (spInst sp2 (Succ Zero))
                 in SlotsEqR
                        (RCTrans (RCSym cL) (RCTrans dk cR))
                        (pushSlotsOkR sig g allSlots slots xsAll kosAll esAll xs kos es env env2 ps (Succ (Succ k)) ts ts2 rco j okAll drco eqSp1 eqSp2 ld lc slK slK2 (SPEqRep sp1) (SPEqRep sp2) eok2 wf rest)
pushSlotsOkR sig g allSlots (SPrimField _ : slots) xsAll kosAll esAll xs kos (_ : es) env env2 ps k ts ts2 rco j okAll drco eqSp1 eqSp2 ld lc slK slK2 sp1 sp2 eok2 (WfSlotsPrim wf) (SlotsPrim de rest) =
    SlotsPrim
        de
        (pushSlotsOkR sig g allSlots slots xsAll kosAll esAll xs kos es env env2 ps (Succ k) ts ts2 rco j okAll drco eqSp1 eqSp2 ld lc slK slK2 (SPPrim sp1) (SPPrim sp2) eok2 wf rest)
pushSlotsOkR sig g allSlots (SSizeOrd rel s l rt : slots) xsAll kosAll esAll xs (RASizeOrd _ : kos) es env env2 ps k ts ts2 rco j okAll drco eqSp1 eqSp2 ld lc slK slK2 sp1 sp2 eok2 (WfSlotsSizeOrd kl kr scL scR wf) (SlotsSizeOrd dev rest) =
    case plusRZero k of
        Refl -> case plusRSuccR k Zero of
            Refl ->
                let cL = CFieldR drco eqSp1 eqSp2 ld lc slK slK2 (spSlotAt sp1 SASizeOrdL) okAll (spInst sp1 Zero) (spInst sp2 Zero)
                    cR = CFieldR drco eqSp1 eqSp2 ld lc slK slK2 (spSlotAt sp1 SASizeOrdR) okAll (spInst sp1 (Succ Zero)) (spInst sp2 (Succ Zero))
                    kl2 = paramsSizeOrdLeftKind sig g ps env2 l rel s eok2 scL kl
                    kr2 = paramsSizeSortKind sig g ps env2 rt s eok2 scR kr
                 in case rel of
                        SizeLt ->
                            SlotsSizeOrd
                                (SO_CastLt dev cL cR kl2 kr2)
                                (pushSlotsOkR sig g allSlots slots xsAll kosAll esAll xs kos es env env2 ps (Succ (Succ k)) ts ts2 rco j okAll drco eqSp1 eqSp2 ld lc slK slK2 (SPSizeOrd sp1) (SPSizeOrd sp2) eok2 wf rest)
                        SizeLe ->
                            SlotsSizeOrd
                                (SO_CastLe dev cL cR kl2 kr2)
                                (pushSlotsOkR sig g allSlots slots xsAll kosAll esAll xs kos es env env2 ps (Succ (Succ k)) ts ts2 rco j okAll drco eqSp1 eqSp2 ld lc slK slK2 (SPSizeOrd sp1) (SPSizeOrd sp2) eok2 wf rest)
pushSlotsOkR sig g allSlots (SField _ f : slots) xsAll kosAll esAll xs kos (e : es) env env2 ps k ts ts2 rco j okAll drco eqSp1 eqSp2 ld lc slK slK2 sp1 sp2 eok2 (WfSlotsField _ _ kf scF wf) (SlotsField _ de rest) =
    case plusRZero k of
        Refl ->
            let rf = RCField drco eqSp1 eqSp2 ld lc slK slK2 (spSlotAt sp1 SAFieldHere) okAll (spInst sp1 Zero) (spInst sp2 Zero)
                kf2 = paramsKind sig g ps env2 f eok2 scF kf
                de' = TyCastR de rf (liftedResult kf2)
                e' = ECastR e (RCoField j k xsAll kosAll esAll rco)
             in SlotsField
                    (relWkKind g kf2)
                    de'
                    ( pushSlotsOkR
                        sig
                        g
                        allSlots
                        slots
                        xsAll
                        kosAll
                        esAll
                        xs
                        kos
                        es
                        (ArgTy (reflect e) : env)
                        (ArgTy (reflect e') : env2)
                        (ERet f : ps)
                        (Succ k)
                        ts
                        ts2
                        rco
                        j
                        okAll
                        drco
                        eqSp1
                        eqSp2
                        ld
                        lc
                        slK
                        slK2
                        (SPField sp1)
                        (SPField sp2)
                        (EnvRet (Is e') de' scF eok2)
                        wf
                        rest
                    )

-- | Every algebraic declaration has parameter kinds equal to @declParams decl@.
algDeclParamsEq :: AlgDecl decl ks cs -> declParams decl :~: ks
algDeclParamsEq AlgInd = Refl
algDeclParamsEq AlgCo = Refl

-- | The parameter kinds of an algebraic declaration, as a retained value.
kindsVal :: forall d ks cs. foreach (sig :: Sig) -> LookupAlg sig d ks cs -> Is ks
kindsVal = algKinds

{- | An expression that steps is not a variable, a constructor or a type, so
its type form is 'TTm'.
-}

-- | A constructor that steps in a primitive slot cannot promote all its fields.
fieldNotPromoted ::
    foreach (ord :: List SlotTag) (es :: List Expr) ->
    FieldStep ELit red ord es fs -> allTagTmLen ord es :~: False
fieldNotPromoted [] _ s = case s of {}
fieldNotPromoted (TagTm : ord) es s = case s of
    FieldPastLazy LazyTm q -> case es of _ : rest -> fieldNotPromoted ord rest q
    FieldPastErased t _ -> case t of {}
fieldNotPromoted (TagPrim : _) _ _ = Refl
fieldNotPromoted (TagTy : _) _ _ = Refl
fieldNotPromoted (TagTyK : _) _ _ = Refl
fieldNotPromoted (TagTyArr : _) _ _ = Refl
fieldNotPromoted (TagCo : _) _ _ = Refl

-- | A stepping expression has the embedded term form.
stepReflect :: forall sig g e'. foreach (e :: Expr) -> Step sig g e e' -> reflect e :~: TTm e
stepReflect (EMatch _) st = case st of {}
stepReflect EMultOne st = case st of {}
stepReflect EMultMany st = case st of {}
stepReflect (EMultMul _ _) st = case st of {}
stepReflect ESize0 st = case st of {}
stepReflect (ESizeUp _) st = case st of {}
stepReflect (ESizeMax _ _) st = case st of {}
stepReflect (ESizeFin _) st = case st of {}
stepReflect ESizeInfty st = case st of {}
stepReflect (ELit _) st = case st of {}
stepReflect (EVar _) st = case st of {}
stepReflect (ECon _ _ _ ord xs kos es) (SConField st) = case xs of
    _ : _ -> Refl
    [] -> case kos of
        _ : _ -> Refl
        [] -> case fieldNotPromoted ord es st of Refl -> Refl
stepReflect (EAbsurd _ _) st = absurdNoStep st
stepReflect (ETy _) st = case st of {}
stepReflect (ELam _ _ _ _) _ = Refl
stepReflect (ELamR _ _ _ _ _) _ = Refl
stepReflect (EApp _ _) _ = Refl
stepReflect (ETLam _ _ _) _ = Refl
stepReflect (ETApp _ _) _ = Refl
stepReflect (ECoLam _ _ _) _ = Refl
stepReflect (ECoLamR _ _ _) _ = Refl
stepReflect (ECoApp _ _) _ = Refl
stepReflect (ECoAppR _ _) _ = Refl
stepReflect (ECast _ _) _ = Refl
stepReflect (ECastR _ _) _ = Refl
stepReflect (ESubMult _ _) _ = Refl
stepReflect (EPack _ _ _) _ = Refl
stepReflect (EUnpack _ _ _ _ _) _ = Refl
stepReflect (EPrivateField _ _ _) _ = Refl
stepReflect (EObservedCase _ _ _ _ _) _ = Refl
stepReflect (EObservedField _ _ _) _ = Refl
stepReflect (EUnpackNested _ _ _ _) _ = Refl
stepReflect (EUnpackCase _ _ _ _) _ = Refl
stepReflect (EUnpackPack _ _ _ _ _) _ = Refl
stepReflect (ECaseMatch _ _ _ _) _ = Refl
stepReflect (ESolo _) st = case st of {}
stepReflect (ECaseSolo _ _) _ = Refl
stepReflect (EIntAdd _ _ _) _ = Refl
stepReflect (EPrimOp1 _ _ _) _ = Refl
stepReflect (EPrimOp2 _ _ _ _) _ = Refl
stepReflect (EUTuple _ _ _) st = case st of {}
stepReflect (ECaseUTuple _ _ _) _ = Refl
stepReflect (EUSum _ _ _ _) st = case st of {}
stepReflect (ECaseUSum _ _ _) _ = Refl
stepReflect (ECaseLit _ _ _ _ _) _ = Refl
stepReflect (ECase _ _ _ _) _ = Refl
stepReflect (ECaseR _ _ _ _ _ _) _ = Refl
stepReflect (ELet _ _ _ _) _ = Refl
stepReflect (EFix _ _) _ = Refl
stepReflect (ESizeOrdLam _ _) _ = Refl
stepReflect (ESizeSubLam _ _ _) _ = Refl
stepReflect (ESizeOrdApp _ _) _ = Refl
stepReflect (ESizeSubApp _ _) _ = Refl
stepReflect (EDelay _ _ _ _) _ = Refl
stepReflect (EForce _ _ _) _ = Refl
stepReflect (ECoerceSize _ _) _ = Refl
stepReflect (ECloseCo _ _) _ = Refl

-- | @Plus n m k@: @n + m = k@.
type Plus :: Nat -> Nat -> Nat -> Type
data Plus n m k where
    PlusZ :: Plus Zero m m
    PlusS :: Plus n (Succ m) k -> Plus (Succ n) m k

-- | A successor on the second argument moves to the result.
plusSuccR :: Plus n m k -> Plus n (Succ m) (Succ k)
plusSuccR PlusZ = PlusZ
plusSuccR (PlusS p) = PlusS (plusSuccR p)

-- | Zero is a right unit, for the position of a lookup.
plusZeroR :: Lookup xs n x -> Plus n Zero n
plusZeroR LHere = PlusZ
plusZeroR (LThere l) = PlusS (plusSuccR (plusZeroR l))

-- | The alternative of an ordinary match, with its checked field multiplicities.
type AltHit :: Sig -> List Entry -> Ty -> Expr -> List Ty -> Ty -> Ty -> List Slot -> Type
data AltHit sig g q alt ts hr r slots where
    AltHit ::
        SlotMultsOk q slots (tyArgs (revTys ts)) pis ->
        HasType sig g alt (galtTyH slots pis (tyArgs (revTys ts)) hr r) ->
        AltHit sig g q alt ts hr r slots

-- | The alternative of constructor @i@ of an ordinary match.
altAt ::
    AltsOk sig g q alts cs ts hr r ->
    Lookup cs i (MkCon slots) ->
    Lookup alts i alt ->
    AltHit sig g q alt ts hr r slots
altAt ok LHere la = case ok of
    AltsCons sm d _ -> case la of
        LHere -> AltHit sm d
altAt ok (LThere lc) la = case ok of
    AltsCons _ _ ok' -> case la of
        LThere la' -> altAt ok' lc la'

-- | The alternative of a retained match, with the fields and multiplicities of its constructor.
type AltRHit :: Sig -> List Entry -> Ty -> Expr -> List Ty -> Ty -> Nat -> Nat -> Ty -> List Slot -> Type
data AltRHit sig g q alt ts i d j r slots where
    AltRHit ::
        FieldsOf slots mpis fs ->
        FieldMultsOk q mpis (tyArgs (revTys ts)) pis ->
        HasType sig g alt (altTy pis fs (tyArgs (revTys ts)) i d j ts r []) ->
        AltRHit sig g q alt ts i d j r slots
    AltRGadtHit ::
        NonVanillaRetSlots slots ->
        SlotMultsOk q slots (tyArgs (revTys ts)) pis ->
        HasType sig g alt (galtRTy slots pis (tyArgs (revTys ts)) i d j ts (slotOrder slots) r [] [] []) ->
        AltRHit sig g q alt ts i d j r slots

{- | The alternative at position @n@ of a retained match whose alternatives
start at constructor @j0@: it is the alternative of constructor @n + j0@.
-}
altRAt ::
    AltsROk sig g q alts cs ts i d j0 r ->
    Lookup alts n alt ->
    Lookup cs n (MkCon slots) ->
    Plus n j0 j ->
    AltRHit sig g q alt ts i d j r slots
altRAt ok LHere lc p = case ok of
    AltsRCons fo fm d _ -> case lc of
        LHere -> case p of
            PlusZ -> AltRHit fo fm d
    AltsRConsGadt grs sm d _ -> case lc of
        LHere -> case p of
            PlusZ -> AltRGadtHit grs sm d
altRAt ok (LThere la) lc p = case ok of
    AltsRCons _ _ _ ok' -> case lc of
        LThere lc' -> case p of
            PlusS p' -> altRAt ok' la lc' p'
    AltsRConsGadt _ _ _ ok' -> case lc of
        LThere lc' -> case p of
            PlusS p' -> altRAt ok' la lc' p'

-- | 'EAbsurd' does not step. See Note [Omitted alternatives] in "DHCore.Dep.Typing".
absurdNoStep :: Step sig g (EAbsurd r co) e' -> a
absurdNoStep st = case st of {}

-- | A constructor of an algebraic declaration, as a retained value.
conVal :: forall d ks cs j con. foreach (sig :: Sig) -> LookupAlg sig d ks cs -> Lookup cs j con -> Is con
conVal sig (LookupAlg ld alg) lc = case lookupVal sig ld of
    Is decl -> case alg of
        AlgInd -> case decl of
            MkDecl _ cs' -> lookupVal cs' lc
        AlgCo -> case decl of
            MkCoDecl _ cs' -> lookupVal cs' lc

-- | The constructors of an algebraic declaration, as a retained value.
consVal :: forall d ks cs. foreach (sig :: Sig) -> LookupAlg sig d ks cs -> Is cs
consVal sig (LookupAlg ld alg) = case lookupVal sig ld of
    Is decl -> case alg of
        AlgInd -> case decl of
            MkDecl _ cs' -> Is cs'
        AlgCo -> case decl of
            MkCoDecl _ cs' -> Is cs'

-- | Instantiate the pointwise subtyping witness of 'SubDelay' at size @j@ and evidence @ev@.
instSizeSubDelayHas ::
    foreach (sig :: Sig) (g :: List Entry) (s :: SizeSort) (k :: Ty) (f :: Ty) (h :: Ty) (j :: Ty) (ev :: SizeOrdEv) (pw :: SizeSubEv) ->
    HasKind sig g j (KVal TSize) ->
    SizeOrdHas sig g ev (TSizeLt s j k) ->
    SizeSubHas
        sig
        (ESizeOrd (TSizeLt s (TVar Zero) (shiftTy Zero k)) : EType (KVal TSize) : g)
        pw
        (TApp (shiftTy Zero (shiftTy Zero f)) (TVar (Succ Zero)))
        (TApp (shiftTy Zero (shiftTy Zero h)) (TVar (Succ Zero))) ->
    SizeSubHas sig g (instSizeSubDelay pw j ev) (TApp f j) (TApp h j)
instSizeSubDelayHas sig g s k f h j ev pw kj dev dpw =
    case kindedCanon j kj of
        Refl -> case shiftCohRepl Zero (CoRefl unitBody) (unreflect j) of
            Refl -> case substShiftTy Zero (typeRepl j) k of
                Refl -> case shiftSubstTy Zero Zero LEZero (typeRepl j) (shiftTy Zero f) of
                    Refl -> case substShiftTy Zero (typeRepl j) f of
                        Refl -> case shiftSubstTy Zero Zero LEZero (typeRepl j) (shiftTy Zero h) of
                            Refl -> case substShiftTy Zero (typeRepl j) h of
                                Refl -> case substShiftTy Zero (sizeOrdRepl ev) f of
                                    Refl -> case substShiftTy Zero (sizeOrdRepl ev) h of
                                        Refl -> case substShiftTy Zero (sizeOrdRepl ev) j of
                                            Refl ->
                                                let d1 =
                                                        sizeSubSubst
                                                            sig
                                                            (Succ Zero)
                                                            (ESizeOrd (TSizeLt s (TVar Zero) (shiftTy Zero k)) : EType (kVal TSize) : g)
                                                            (ESizeOrd (TSizeLt s j k) : g)
                                                            (RANom (shiftCo Zero (CoRefl unitBody)))
                                                            (shiftE Zero (unreflect j))
                                                            pw
                                                            (under @(ESizeOrd (TSizeLt s (TVar Zero) (shiftTy Zero k))) sig Zero g (SZ (Is (EType (kVal TSize))) (HitType (Is j) kj)))
                                                            dpw
                                                 in sizeSubSubst
                                                        sig
                                                        Zero
                                                        (ESizeOrd (TSizeLt s j k) : g)
                                                        g
                                                        (RASizeOrd ev)
                                                        (ETy unitBody)
                                                        (substSizeSub (Succ Zero) (shiftRepl Zero (typeRepl j)) pw)
                                                        (SZ (Is (ESizeOrd (TSizeLt s j k))) (HitSizeOrd (Is ev) dev))
                                                        d1

-- ---------------------------------------------------------------------------
-- Polarized size subtyping and coinductive closing preservation helpers
-- ---------------------------------------------------------------------------

-- | Two argument environments agree at every index except @x@, where they hold @a@ and @b@.
type EnvDiffAt :: Nat -> Arg -> Arg -> List Arg -> List Arg -> Type
data EnvDiffAt x a b envA envB where
    EDHere :: EnvDiffAt Zero a b (a : env) (b : env)
    EDThere :: EnvDiffAt x a b envA envB -> EnvDiffAt (Succ x) a b (u : envA) (u : envB)

-- | Symmetry of 'EnvDiffAt'.
envDiffSym :: EnvDiffAt x a b envA envB -> EnvDiffAt x b a envB envA
envDiffSym EDHere = EDHere
envDiffSym (EDThere ed) = EDThere (envDiffSym ed)

-- | Shifting both environments preserves 'EnvDiffAt'.
envDiffShift :: foreach (c :: Nat) -> EnvDiffAt x a b envA envB -> EnvDiffAt x (shiftArg c a) (shiftArg c b) (shiftArgs c envA) (shiftArgs c envB)
envDiffShift _ EDHere = EDHere
envDiffShift c (EDThere ed) = EDThere (envDiffShift c ed)

-- | Lookup at the differing index recovers the left argument.
argAtEnvDiffL :: foreach (x :: Nat) -> EnvDiffAt x a b envA envB -> argAt envA x :~: a
argAtEnvDiffL Zero EDHere = Refl
argAtEnvDiffL (Succ x) (EDThere ed) = argAtEnvDiffL x ed

-- | Lookup at the differing index recovers the right argument.
argAtEnvDiffR :: foreach (x :: Nat) -> EnvDiffAt x a b envA envB -> argAt envB x :~: b
argAtEnvDiffR Zero EDHere = Refl
argAtEnvDiffR (Succ x) (EDThere ed) = argAtEnvDiffR x ed

-- | Lookup at any other index agrees between both environments.
argAtEnvDiffNeq :: foreach (x :: Nat) (y :: Nat) -> Neq x y -> EnvDiffAt x a b envA envB -> argAt envA y :~: argAt envB y
argAtEnvDiffNeq Zero Zero neq _ = neqIrrefl neq
argAtEnvDiffNeq Zero (Succ _) _ EDHere = Refl
argAtEnvDiffNeq (Succ _) Zero _ (EDThere _) = Refl
argAtEnvDiffNeq (Succ x) (Succ y) neq (EDThere ed) = argAtEnvDiffNeq x y (invNeqSucc neq) ed

-- | Generic 'substParamsTm4' agrees on environments differing only at a fresh index.
freshTm4EnvDiff ::
    foreach (d :: Nat) (x :: Nat) (envA :: List Arg) (envB :: List Arg) (t :: Tm4 SynTag) ->
    FreshTm4 x t ->
    EnvDiffAt x a b envA envB ->
    substParamsTm4 d envA t :~: substParamsTm4 d envB t
freshTm4EnvDiff d x envA envB (DVar v y) (FrVar4 neq) ed =
    case argAtEnvDiffNeq x y neq ed of
        Refl -> case v of
            VTy -> Refl
            VCo -> case ltNat y d of
                True -> Refl
                False -> Refl
            VRCo -> case ltNat y d of
                True -> Refl
                False -> Refl
            VEx -> Refl
            VSizeOrd -> Refl
            VSizeSub -> Refl
freshTm4EnvDiff d x envA envB (DCon _ args) (FrCon4 fa) ed =
    case freshArgs4EnvDiff d x envA envB args fa ed of Refl -> Refl

freshTms4EnvDiff ::
    foreach (d :: Nat) (x :: Nat) (envA :: List Arg) (envB :: List Arg) (ts :: List (Tm4 SynTag)) ->
    FreshTms4 x ts ->
    EnvDiffAt x a b envA envB ->
    substParamsTms4 d envA ts :~: substParamsTms4 d envB ts
freshTms4EnvDiff _ _ _ _ [] FrTmsNil4 _ = Refl
freshTms4EnvDiff d x envA envB (t : ts) (FrTmsCons4 ft fts) ed =
    case freshTm4EnvDiff d x envA envB t ft ed of
        Refl -> case freshTms4EnvDiff d x envA envB ts fts ed of Refl -> Refl

freshArg4EnvDiff ::
    foreach (d :: Nat) (x :: Nat) (envA :: List Arg) (envB :: List Arg) (ar :: Arg4 SynTag) ->
    FreshArg4 x ar ->
    EnvDiffAt x a b envA envB ->
    substParamsArg4 d envA ar :~: substParamsArg4 d envB ar
freshArg4EnvDiff d x envA envB (AOne t) (FrOne4 ft) ed =
    case freshTm4EnvDiff d x envA envB t ft ed of Refl -> Refl
freshArg4EnvDiff d x envA envB (AMany ts) (FrMany4 fts) ed =
    case freshTms4EnvDiff d x envA envB ts fts ed of Refl -> Refl
freshArg4EnvDiff d x envA envB (AUnder ar) (FrUnder4 far) ed =
    case freshArg4EnvDiff (Succ d) (Succ x) (ArgTy (TVar Zero) : shiftArgs Zero envA) (ArgTy (TVar Zero) : shiftArgs Zero envB) ar far (EDThere (envDiffShift Zero ed)) of
        Refl -> Refl

freshArgs4EnvDiff ::
    foreach (d :: Nat) (x :: Nat) (envA :: List Arg) (envB :: List Arg) (ars :: List (Arg4 SynTag)) ->
    FreshArgs4 x ars ->
    EnvDiffAt x a b envA envB ->
    substParamsArgs4 d envA ars :~: substParamsArgs4 d envB ars
freshArgs4EnvDiff _ _ _ _ [] FrArgsNil4 _ = Refl
freshArgs4EnvDiff d x envA envB (ar : ars) (FrArgsCons4 far fars) ed =
    case freshArg4EnvDiff d x envA envB ar far ed of
        Refl -> case freshArgs4EnvDiff d x envA envB ars fars ed of Refl -> Refl

-- | Parameter substitution on a type ignores an index that is fresh in the type.
freshEnvDiffTy ::
    foreach (x :: Nat) (envA :: List Arg) (envB :: List Arg) ->
    FreshTy x t ->
    EnvDiffAt x a b envA envB ->
    substParamsD Zero envA t :~: substParamsD Zero envB t
freshEnvDiffTy x envA envB fr ed = case freshTyView fr of
    FreshTyView t ft ->
        toDescTyInj
            (substParamsD Zero envA t)
            (substParamsD Zero envB t)
            ( case toSubstParamsDTy Zero envA t of
                Refl -> case toSubstParamsDTy Zero envB t of
                    Refl -> freshTm4EnvDiff Zero x envA envB (toDescTy t) ft ed
            )

-- | Parameter substitution on a kind ignores an index that is fresh in the kind.
freshEnvDiffK ::
    foreach (x :: Nat) (envA :: List Arg) (envB :: List Arg) ->
    FreshK x k ->
    EnvDiffAt x a b envA envB ->
    substParamsKindD Zero envA k :~: substParamsKindD Zero envB k
freshEnvDiffK x envA envB (FreshK k fk) ed =
    toDescKInj
        (substParamsKindD Zero envA k)
        (substParamsKindD Zero envB k)
        ( case toSubstParamsDK Zero envA k of
            Refl -> case toSubstParamsDK Zero envB k of
                Refl -> freshTm4EnvDiff Zero x envA envB (toDescK k) fk ed
        )

-- | Parameter substitution on a type list ignores an index that is fresh in the list.
freshEnvDiffTys ::
    foreach (x :: Nat) (envA :: List Arg) (envB :: List Arg) ->
    FreshTys x ts ->
    EnvDiffAt x a b envA envB ->
    substParamsListD Zero envA ts :~: substParamsListD Zero envB ts
freshEnvDiffTys x envA envB (FreshTys ts fts) ed =
    toDescTysInj
        (substParamsListD Zero envA ts)
        (substParamsListD Zero envB ts)
        ( case toSubstParamsDTys Zero envA ts of
            Refl -> case toSubstParamsDTys Zero envB ts of
                Refl -> freshTms4EnvDiff Zero x envA envB (toDescTys ts) fts ed
        )

-- | Mask tracking which positions may differ between two environments.
type EnvMask :: List Bool -> List Arg -> List Arg -> Type
data EnvMask m env1 env2 where
    EMNil :: EnvMask [] env env
    EMSame :: EnvMask m env1 env2 -> EnvMask (False : m) (u : env1) (u : env2)
    EMDiff :: EnvMask m env1 env2 -> EnvMask (True : m) (u1 : env1) (u2 : env2)

-- | Every position marked 'True' in mask @m@ is fresh in type @t@.
type FreshMaskTy :: Nat -> List Bool -> Ty -> Type
data FreshMaskTy k m t where
    FMTNil :: FreshMaskTy k [] t
    FMTFalse :: FreshMaskTy (Succ k) m t -> FreshMaskTy k (False : m) t
    FMTTrue :: FreshTy k t -> FreshMaskTy (Succ k) m t -> FreshMaskTy k (True : m) t

-- | Every position marked 'True' in mask @m@ is fresh in slot list @slots@.
type FreshMaskSlots :: Nat -> List Bool -> List Slot -> Type
data FreshMaskSlots k m slots where
    FMSNil :: FreshMaskSlots k [] slots
    FMSFalse :: FreshMaskSlots (Succ k) m slots -> FreshMaskSlots k (False : m) slots
    FMSTrue :: FreshSlots k slots -> FreshMaskSlots (Succ k) m slots -> FreshMaskSlots k (True : m) slots

-- | Parameter substitution on a type agrees across any masked environment pair.
freshMaskEqTyAux ::
    foreach (k :: Nat) (pre :: List Arg) (env1 :: List Arg) (env2 :: List Arg) (t :: Ty) ->
    lenArgs pre :~: k ->
    FreshMaskTy k m t ->
    EnvMask m env1 env2 ->
    substParamsD Zero (appendArgs pre env1) t :~: substParamsD Zero (appendArgs pre env2) t
freshMaskEqTyAux k pre env1 env2 t eq fm em = case fm of
    FMTNil -> case em of
        EMNil -> Refl
    FMTFalse fm' -> case em of
        EMSame em' -> case env1 of
            u : env1' -> case env2 of
                _ : env2' -> case appendArgsSnoc pre u env1' of
                    Refl -> case appendArgsSnoc pre u env2' of
                        Refl -> case lenArgsSnoc pre u of
                            Refl -> case eq of
                                Refl -> freshMaskEqTyAux (Succ k) (appendArgs pre [u]) env1' env2' t Refl fm' em'
    FMTTrue fr fm' -> case em of
        EMDiff em' -> case env1 of
            u1 : env1' -> case env2 of
                u2 : env2' -> case eq of
                    Refl -> case freshEnvDiffTy (lenArgs pre) (appendArgs pre (u1 : env1')) (appendArgs pre (u2 : env1')) fr (envDiffAtPre pre u1 u2 env1') of
                        Refl -> case appendArgsSnoc pre u2 env1' of
                            Refl -> case appendArgsSnoc pre u2 env2' of
                                Refl -> case lenArgsSnoc pre u2 of
                                    Refl -> freshMaskEqTyAux (Succ (lenArgs pre)) (appendArgs pre [u2]) env1' env2' t Refl fm' em'

appendArgs :: List Arg -> List Arg -> List Arg
appendArgs [] ys = ys
appendArgs (x : xs) ys = x : appendArgs xs ys

appendArgsSnoc :: foreach (pre :: List Arg) (u :: Arg) (post :: List Arg) -> appendArgs (appendArgs pre [u]) post :~: appendArgs pre (u : post)
appendArgsSnoc [] _ _ = Refl
appendArgsSnoc (_ : pre) u post = case appendArgsSnoc pre u post of Refl -> Refl

lenArgsSnoc :: foreach (pre :: List Arg) (u :: Arg) -> lenArgs (appendArgs pre [u]) :~: Succ (lenArgs pre)
lenArgsSnoc [] _ = Refl
lenArgsSnoc (_ : pre) u = case lenArgsSnoc pre u of Refl -> Refl

envDiffAtPre :: foreach (pre :: List Arg) (u1 :: Arg) (u2 :: Arg) (post :: List Arg) -> EnvDiffAt (lenArgs pre) u1 u2 (appendArgs pre (u1 : post)) (appendArgs pre (u2 : post))
envDiffAtPre [] _ _ _ = EDHere
envDiffAtPre (_ : pre) u1 u2 post = EDThere (envDiffAtPre pre u1 u2 post)

-- | Masked environment agreement at offset zero.
freshMaskEqTy ::
    foreach (env1 :: List Arg) (env2 :: List Arg) (t :: Ty) ->
    FreshMaskTy Zero m t ->
    EnvMask m env1 env2 ->
    substParamsD Zero env1 t :~: substParamsD Zero env2 t
freshMaskEqTy env1 env2 t = freshMaskEqTyAux Zero [] env1 env2 t Refl

-- | Project 'FreshMaskTy' on the field type and tail from 'FreshMaskSlots' on 'SField'.
freshMaskSlotsField ::
    FreshMaskSlots k m (SField mp f : slots) ->
    FreshMaskTy k m f
freshMaskSlotsField FMSNil = FMTNil
freshMaskSlotsField (FMSFalse rest) = FMTFalse (freshMaskSlotsField rest)
freshMaskSlotsField (FMSTrue (FSField _ frF _) rest) = FMTTrue frF (freshMaskSlotsField rest)

freshMaskSlotsFieldTail ::
    FreshMaskSlots k m (SField mp f : slots) ->
    FreshMaskSlots (Succ k) m slots
freshMaskSlotsFieldTail FMSNil = FMSNil
freshMaskSlotsFieldTail (FMSFalse rest) = FMSFalse (freshMaskSlotsFieldTail rest)
freshMaskSlotsFieldTail (FMSTrue (FSField _ _ fs) rest) = FMSTrue fs (freshMaskSlotsFieldTail rest)

freshMaskSlotsExTail ::
    FreshMaskSlots k m (SEx k0 : slots) ->
    FreshMaskSlots (Succ k) m slots
freshMaskSlotsExTail FMSNil = FMSNil
freshMaskSlotsExTail (FMSFalse rest) = FMSFalse (freshMaskSlotsExTail rest)
freshMaskSlotsExTail (FMSTrue (FSEx _ fs) rest) = FMSTrue fs (freshMaskSlotsExTail rest)

freshMaskSlotsEqTail ::
    FreshMaskSlots k m (SEq k1 k2 (MkEqn l r) : slots) ->
    FreshMaskSlots (Succ k) m slots
freshMaskSlotsEqTail FMSNil = FMSNil
freshMaskSlotsEqTail (FMSFalse rest) = FMSFalse (freshMaskSlotsEqTail rest)
freshMaskSlotsEqTail (FMSTrue (FSEq _ _ _ _ fs) rest) = FMSTrue fs (freshMaskSlotsEqTail rest)

freshMaskSlotsEqRTail ::
    FreshMaskSlots k m (SEqR (MkEqn l r) : slots) ->
    FreshMaskSlots k m slots
freshMaskSlotsEqRTail FMSNil = FMSNil
freshMaskSlotsEqRTail (FMSFalse rest) = FMSFalse (freshMaskSlotsEqRTail rest)
freshMaskSlotsEqRTail (FMSTrue (FSEqR _ _ fs) rest) = FMSTrue fs (freshMaskSlotsEqRTail rest)

freshMaskSlotsPrimTail ::
    FreshMaskSlots k m (SPrimField p : slots) ->
    FreshMaskSlots k m slots
freshMaskSlotsPrimTail FMSNil = FMSNil
freshMaskSlotsPrimTail (FMSFalse rest) = FMSFalse (freshMaskSlotsPrimTail rest)
freshMaskSlotsPrimTail (FMSTrue (FSPrim fs) rest) = FMSTrue fs (freshMaskSlotsPrimTail rest)

freshMaskSlotsSizeOrdL ::
    FreshMaskSlots k m (SSizeOrd rel s l r : slots) ->
    FreshMaskTy k m l
freshMaskSlotsSizeOrdL FMSNil = FMTNil
freshMaskSlotsSizeOrdL (FMSFalse rest) = FMTFalse (freshMaskSlotsSizeOrdL rest)
freshMaskSlotsSizeOrdL (FMSTrue (FSSizeOrd frL _ _) rest) = FMTTrue frL (freshMaskSlotsSizeOrdL rest)

freshMaskSlotsSizeOrdR ::
    FreshMaskSlots k m (SSizeOrd rel s l r : slots) ->
    FreshMaskTy k m r
freshMaskSlotsSizeOrdR FMSNil = FMTNil
freshMaskSlotsSizeOrdR (FMSFalse rest) = FMTFalse (freshMaskSlotsSizeOrdR rest)
freshMaskSlotsSizeOrdR (FMSTrue (FSSizeOrd _ frR _) rest) = FMTTrue frR (freshMaskSlotsSizeOrdR rest)

freshMaskSlotsSizeOrdTail ::
    FreshMaskSlots k m (SSizeOrd rel s l r : slots) ->
    FreshMaskSlots k m slots
freshMaskSlotsSizeOrdTail FMSNil = FMSNil
freshMaskSlotsSizeOrdTail (FMSFalse rest) = FMSFalse (freshMaskSlotsSizeOrdTail rest)
freshMaskSlotsSizeOrdTail (FMSTrue (FSSizeOrd _ _ fs) rest) = FMSTrue fs (freshMaskSlotsSizeOrdTail rest)

-- | Split 'FreshMaskTy' across an ordinary arrow into domain and codomain masks.
freshMaskTyArrDom :: FreshMaskTy k m (TArr tm mf mp h1 h2 a b) -> FreshMaskTy k m a
freshMaskTyArrDom FMTNil = FMTNil
freshMaskTyArrDom (FMTFalse rest) = FMTFalse (freshMaskTyArrDom rest)
freshMaskTyArrDom (FMTTrue fr rest) = case freshTyView fr of
    FreshTyView (TArr _ _ _ _ _ a _) (FrCon4 (FrArgsCons4 _ (FrArgsCons4 _ (FrArgsCons4 _ (FrArgsCons4 _ (FrArgsCons4 (FrOne4 pa) (FrArgsCons4 _ FrArgsNil4))))))) ->
        FMTTrue (FreshTy a pa) (freshMaskTyArrDom rest)

freshMaskTyArrCod :: FreshMaskTy k m (TArr tm mf mp h1 h2 a b) -> FreshMaskTy k m b
freshMaskTyArrCod FMTNil = FMTNil
freshMaskTyArrCod (FMTFalse rest) = FMTFalse (freshMaskTyArrCod rest)
freshMaskTyArrCod (FMTTrue fr rest) = case freshTyView fr of
    FreshTyView (TArr _ _ _ _ _ _ b) (FrCon4 (FrArgsCons4 _ (FrArgsCons4 _ (FrArgsCons4 _ (FrArgsCons4 _ (FrArgsCons4 _ (FrArgsCons4 (FrOne4 pb) FrArgsNil4))))))) ->
        FMTTrue (FreshTy b pb) (freshMaskTyArrCod rest)

-- | Transport 'SlotsOk' across two environments differing only at an index fresh in all slots.
slotsOkEnvDiff ::
    foreach (sig :: Sig) (g :: List Entry) (x :: Nat) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (env1 :: List Arg) (env2 :: List Arg) ->
    FreshSlots x slots ->
    EnvDiffAt x a b env1 env2 ->
    SlotsOk sig g slots xs kos es env1 ->
    SlotsOk sig g slots xs kos es env2
slotsOkEnvDiff _ _ _ [] [] [] [] _ _ FSNil _ SlotsNil = SlotsNil
slotsOkEnvDiff sig g x (SEx _ : slots) (ty : xs) kos es env1 env2 (FSEx frK fs) ed (SlotsEx kx rest) =
    case freshEnvDiffK x env1 env2 frK ed of
        Refl -> SlotsEx kx (slotsOkEnvDiff sig g (Succ x) slots xs kos es (ArgTy ty : env1) (ArgTy ty : env2) fs (EDThere ed) rest)
slotsOkEnvDiff sig g x (SEq _ _ (MkEqn _ _) : slots) xs (RANom co : kos) es env1 env2 (FSEq _ _ frL frR fs) ed (SlotsEq dco rest) =
    case freshEnvDiffTy x env1 env2 frL ed of
        Refl -> case freshEnvDiffTy x env1 env2 frR ed of
            Refl -> SlotsEq dco (slotsOkEnvDiff sig g (Succ x) slots xs kos es (ArgCo co : env1) (ArgCo co : env2) fs (EDThere ed) rest)
slotsOkEnvDiff sig g x (SEqR (MkEqn _ _) : slots) xs (RARep _ : kos) es env1 env2 (FSEqR frL frR fs) ed (SlotsEqR drco rest) =
    case freshEnvDiffTy x env1 env2 frL ed of
        Refl -> case freshEnvDiffTy x env1 env2 frR ed of
            Refl -> SlotsEqR drco (slotsOkEnvDiff sig g x slots xs kos es env1 env2 fs ed rest)
slotsOkEnvDiff sig g x (SPrimField _ : slots) xs kos (_ : es) env1 env2 (FSPrim fs) ed (SlotsPrim de rest) =
    SlotsPrim de (slotsOkEnvDiff sig g x slots xs kos es env1 env2 fs ed rest)
slotsOkEnvDiff sig g x (SSizeOrd _ _ _ _ : slots) xs (RASizeOrd _ : kos) es env1 env2 (FSSizeOrd frL frR fs) ed (SlotsSizeOrd dord rest) =
    case freshEnvDiffTy x env1 env2 frL ed of
        Refl -> case freshEnvDiffTy x env1 env2 frR ed of
            Refl -> SlotsSizeOrd dord (slotsOkEnvDiff sig g x slots xs kos es env1 env2 fs ed rest)
slotsOkEnvDiff sig g x (SField _ _ : slots) xs kos (e : es) env1 env2 (FSField _ frF fs) ed (SlotsField kf de rest) =
    case freshEnvDiffTy x env1 env2 frF ed of
        Refl -> SlotsField kf de (slotsOkEnvDiff sig g (Succ x) slots xs kos es (ArgTy (reflect e) : env1) (ArgTy (reflect e) : env2) fs (EDThere ed) rest)

-- | Masked kind instantiation.
paramsKindMasked ::
    foreach (sig :: Sig) (g :: List Entry) (ps :: List Entry) (env :: List Arg) (envReal :: List Arg) (f :: Ty) ->
    EnvOk sig g ps envReal ->
    EnvMask m env envReal ->
    FreshMaskTy Zero m f ->
    I.ImageTy (I.Bounds (lenCtx ps) (lenCtx ps)) f ->
    HasKind sig ps f KType ->
    HasKind sig g (substParamsD Zero env f) KType
paramsKindMasked sig g ps env envReal f eok em fm scF hk =
    case freshMaskEqTy env envReal f fm em of
        Refl -> paramsKind sig g ps envReal f eok scF hk

-- | Masked size-sort kind instantiation.
paramsSizeSortKindMasked ::
    foreach (sig :: Sig) (g :: List Entry) (ps :: List Entry) (env :: List Arg) (envReal :: List Arg) (f :: Ty) (s :: SizeSort) ->
    EnvOk sig g ps envReal ->
    EnvMask m env envReal ->
    FreshMaskTy Zero m f ->
    I.ImageTy (I.Bounds (lenCtx ps) (lenCtx ps)) f ->
    HasKind sig ps f (sizeSortKind s) ->
    HasKind sig g (substParamsD Zero env f) (sizeSortKind s)
paramsSizeSortKindMasked sig g ps env envReal f s eok em fm scF hk =
    case freshMaskEqTy env envReal f fm em of
        Refl -> paramsSizeSortKind sig g ps envReal f s eok scF hk

-- | Masked size-order left-operand kind instantiation.
paramsSizeOrdLeftKindMasked ::
    foreach (sig :: Sig) (g :: List Entry) (ps :: List Entry) (env :: List Arg) (envReal :: List Arg) (f :: Ty) (rel :: SizeOrdRel) (s :: SizeSort) ->
    EnvOk sig g ps envReal ->
    EnvMask m env envReal ->
    FreshMaskTy Zero m f ->
    I.ImageTy (I.Bounds (lenCtx ps) (lenCtx ps)) f ->
    HasKind sig ps f (sizeOrdLeftKind rel s) ->
    HasKind sig g (substParamsD Zero env f) (sizeOrdLeftKind rel s)
paramsSizeOrdLeftKindMasked sig g ps env envReal f SizeLt _ eok em fm scF hk =
    paramsSizeSortKindMasked sig g ps env envReal f SortSize eok em fm scF hk
paramsSizeOrdLeftKindMasked sig g ps env envReal f SizeLe s eok em fm scF hk =
    paramsSizeSortKindMasked sig g ps env envReal f s eok em fm scF hk

-- | Reverse-append expresses reversal followed by list append.
revAppendIsAppend :: foreach (xs :: List Ty) (ys :: List Ty) -> revAppendTys xs ys :~: appendTys (revTys xs) ys
revAppendIsAppend xs ys = revAppendIsAppendAcc xs [] ys

revAppendIsAppendAcc :: foreach (xs :: List Ty) (acc :: List Ty) (ys :: List Ty) -> revAppendTys xs (appendTys acc ys) :~: appendTys (revAppendTys xs acc) ys
revAppendIsAppendAcc [] _ _ = Refl
revAppendIsAppendAcc (x : xs) acc ys = revAppendIsAppendAcc xs (x : acc) ys

-- | Reversing a type list preserves its length.
lenRevAppendTys :: foreach (xs :: List Ty) (acc :: List Ty) -> lenTys (revAppendTys xs acc) :~: addNat (lenTys xs) (lenTys acc)
lenRevAppendTys [] _ = Refl
lenRevAppendTys (x : xs) acc = case lenRevAppendTys xs (x : acc) of
    Refl -> case addNatSuccR (lenTys xs) (lenTys acc) of Refl -> Refl

lenRevTys :: foreach (xs :: List Ty) -> lenTys (revTys xs) :~: lenTys xs
lenRevTys xs = case lenRevAppendTys xs [] of
    Refl -> addNatZeroR (lenTys xs)

-- | Reverse-append splits over 'appendTys'.
revAppendAppendTys :: foreach (xs :: List Ty) (ys :: List Ty) (acc :: List Ty) -> revAppendTys (appendTys xs ys) acc :~: revAppendTys ys (revAppendTys xs acc)
revAppendAppendTys [] _ _ = Refl
revAppendAppendTys (x : xs) ys acc = revAppendAppendTys xs ys (x : acc)

-- | 'tyArgs' distributes over 'appendTys'.
tyArgsAppend :: foreach (xs :: List Ty) (ys :: List Ty) -> tyArgs (appendTys xs ys) :~: appendArgs (tyArgs xs) (tyArgs ys)
tyArgsAppend [] _ = Refl
tyArgsAppend (_ : xs) ys = case tyArgsAppend xs ys of Refl -> Refl

-- | Length of 'tyArgs' equals length of the type list.
lenTyArgs :: foreach (xs :: List Ty) -> lenArgs (tyArgs xs) :~: lenTys xs
lenTyArgs [] = Refl
lenTyArgs (_ : xs) = case lenTyArgs xs of Refl -> Refl

-- | Environments for @appendTys pre (i : post)@ and @appendTys pre (j : post)@ differ only at @lenTys post@.
envDiffConParams ::
    foreach (pre :: List Ty) (post :: List Ty) (i :: Ty) (j :: Ty) ->
    EnvDiffAt
        (lenTys post)
        (ArgTy i)
        (ArgTy j)
        (tyArgs (revTys (appendTys pre (i : post))))
        (tyArgs (revTys (appendTys pre (j : post))))
envDiffConParams pre post i j =
    case revAppendAppendTys pre (i : post) [] of
        Refl -> case revAppendAppendTys pre (j : post) [] of
            Refl -> case revAppendIsAppend post (i : revTys pre) of
                Refl -> case revAppendIsAppend post (j : revTys pre) of
                    Refl -> case tyArgsAppend (revTys post) (i : revTys pre) of
                        Refl -> case tyArgsAppend (revTys post) (j : revTys pre) of
                            Refl -> case lenTyArgs (revTys post) of
                                Refl -> case lenRevTys post of
                                    Refl -> envDiffAtPre (tyArgs (revTys post)) (ArgTy i) (ArgTy j) (tyArgs (revTys pre))

-- | Size ordering predicate oriented by 'VarianceDir'.
sizeLeByDir :: VarianceDir -> SizeSort -> Ty -> Ty -> Ty
sizeLeByDir VarCov s a b = TSizeLe s a b
sizeLeByDir VarContra s a b = TSizeLe s b a

-- | Self-freshness of a variable is always 'False'.
freshFlagSelfVar :: foreach (x :: Nat) -> freshFlagTy x (TVar x) :~: False
freshFlagSelfVar Zero = Refl
freshFlagSelfVar (Succ x) = freshFlagSelfVar x

-- | 'FreshTy' forces 'freshFlagTy' to 'True'.
freshFlagTyOf :: foreach (x :: Nat) (t :: Ty) -> FreshTy x t -> freshFlagTy x t :~: True
freshFlagTyOf x t fr = case freshFlagTy x t of
    True -> Refl
    False -> case refuteFreshTy x t Refl fr of {}

-- | 'FreshTys' forces 'freshFlagTys' to 'True'.
freshFlagTysOf :: foreach (x :: Nat) (ts :: List Ty) -> FreshTys x ts -> freshFlagTys x ts :~: True
freshFlagTysOf _ [] _ = Refl
freshFlagTysOf x (t : ts) (FreshTys _ (FrTmsCons4 ft fts)) =
    case freshFlagTyOf x t (FreshTy t ft) of
        Refl -> freshFlagTysOf x ts (FreshTys ts fts)

-- | 'splitVaryingArg' finds the exact triple witnessed by 'FreshTys' and non-freshness.
splitVaryingArgHit ::
    foreach (x :: Nat) (pre :: List Ty) (mid :: Ty) (post :: List Ty) ->
    FreshTys x pre ->
    freshFlagTy x mid :~: False ->
    FreshTys x post ->
    splitVaryingArg x (appendTys pre (mid : post)) :~: Just ('VaryingArgSplit pre mid post)
splitVaryingArgHit x [] mid post _ midNF frPost =
    case midNF of
        Refl -> case freshFlagTysOf x post frPost of Refl -> Refl
splitVaryingArgHit x (a : pre) mid post (FreshTys _ (FrTmsCons4 fa fpre)) midNF frPost =
    case freshFlagTyOf x a (FreshTy a fa) of
        Refl -> case splitVaryingArgHit x pre mid post (FreshTys pre fpre) midNF frPost of Refl -> Refl

-- | 'declSizeSortAt' recovers @Just s@ from a declaration lookup and size parameter lookup.
declSizeSortAtInd ::
    foreach (sig :: Sig) (d :: Nat) (ks :: List Kind) (cs :: List Con) (k :: Nat) (s :: SizeSort) ->
    Lookup sig d (MkDecl ks cs) ->
    Lookup ks k (sizeSortKind s) ->
    declSizeSortAt sig d k :~: Just s
declSizeSortAtInd _ _ _ _ _ s ld lk = case s of
    SortSize -> case lookupNthMay ld of
        Refl -> case lookupNthMay lk of Refl -> Refl
    SortExtSize -> case lookupNthMay ld of
        Refl -> case lookupNthMay lk of Refl -> Refl

declSizeSortAtCo ::
    foreach (sig :: Sig) (d :: Nat) (ks :: List Kind) (cs :: List Con) (k :: Nat) (s :: SizeSort) ->
    Lookup sig d (MkCoDecl ks cs) ->
    Lookup ks k (sizeSortKind s) ->
    declSizeSortAt sig d k :~: Just s
declSizeSortAtCo _ _ _ _ _ s ld lk = case s of
    SortSize -> case lookupNthMay ld of
        Refl -> case lookupNthMay lk of Refl -> Refl
    SortExtSize -> case lookupNthMay ld of
        Refl -> case lookupNthMay lk of Refl -> Refl

-- | Witness that a non-empty 'tConApp' is a curried 'TApp'.
type IsTApp :: Ty -> Type
data IsTApp t where
    MkIsTApp :: foreach (f1 :: Ty) (f2 :: Ty) -> IsTApp (TApp f1 f2)

applyTyArgsIsTApp :: foreach (f1 :: Ty) (f2 :: Ty) (as :: List Ty) -> IsTApp (applyTyArgs (TApp f1 f2) as)
applyTyArgsIsTApp f1 f2 [] = MkIsTApp f1 f2
applyTyArgsIsTApp f1 f2 (a : as) = applyTyArgsIsTApp (TApp f1 f2) a as

tConAppNonEmptyIsTApp :: foreach (d :: Nat) (pre :: List Ty) (mid :: Ty) (post :: List Ty) -> IsTApp (tConApp d (appendTys pre (mid : post)))
tConAppNonEmptyIsTApp d [] mid post = applyTyArgsIsTApp (TCon d) mid post
tConAppNonEmptyIsTApp d (a : pre) mid post = applyTyArgsIsTApp (TCon d) a (appendTys pre (mid : post))

-- | Parameter substitution commutes with 'applyTyArgs'.
substParamsApplyTyArgs ::
    foreach (d :: Nat) (env :: List Arg) (f :: Ty) (as :: List Ty) ->
    substParamsD d env (applyTyArgs f as) :~: applyTyArgs (substParamsD d env f) (substParamsListD d env as)
substParamsApplyTyArgs _ _ _ [] = Refl
substParamsApplyTyArgs d env f (a : as) = substParamsApplyTyArgs d env (TApp f a) as

-- | Parameter substitution commutes with 'tConApp'.
substParamsTConApp ::
    foreach (d :: Nat) (env :: List Arg) (con :: Nat) (as :: List Ty) ->
    substParamsD d env (tConApp con as) :~: tConApp con (substParamsListD d env as)
substParamsTConApp d env con as = substParamsApplyTyArgs d env (TCon con) as

-- | Parameter substitution commutes with 'appendTys'.
substParamsAppendTys ::
    foreach (d :: Nat) (env :: List Arg) (as :: List Ty) (bs :: List Ty) ->
    substParamsListD d env (appendTys as bs) :~: appendTys (substParamsListD d env as) (substParamsListD d env bs)
substParamsAppendTys _ _ [] _ = Refl
substParamsAppendTys d env (_ : as) bs = case substParamsAppendTys d env as bs of Refl -> Refl

-- | Parameter substitution preserves 'lenTys'.
lenTysSubstParams :: foreach (d :: Nat) (env :: List Arg) (ts :: List Ty) -> lenTys (substParamsListD d env ts) :~: lenTys ts
lenTysSubstParams _ _ [] = Refl
lenTysSubstParams d env (_ : ts) = case lenTysSubstParams d env ts of Refl -> Refl

-- | Parameter substitution preserves 'sameLenKinds'.
sameLenKindsSubstParams ::
    foreach (d :: Nat) (env :: List Arg) (ks :: List Kind) (ts :: List Ty) ->
    sameLenKinds ks (substParamsListD d env ts) :~: sameLenKinds ks ts
sameLenKindsSubstParams _ _ [] [] = Refl
sameLenKindsSubstParams _ _ [] (_ : _) = Refl
sameLenKindsSubstParams _ _ (_ : _) [] = Refl
sameLenKindsSubstParams d env (_ : ks) (_ : ts) = sameLenKindsSubstParams d env ks ts

-- | Extract the kind derivation of the varying size argument from 'KArgs'.
kargsAtSize ::
    foreach (pre :: List Ty) (mid :: Ty) (post :: List Ty) (ks :: List Kind) (env :: List Ty) (s :: SizeSort) ->
    KArgs sig g (appendTys pre (mid : post)) ks env ->
    Lookup ks (lenTys pre) (sizeSortKind s) ->
    HasKind sig g mid (sizeSortKind s)
kargsAtSize [] _ _ (_ : _) _ s (KArgsCons km _) LHere = case s of
    SortSize -> km
    SortExtSize -> km
kargsAtSize (a : pre) mid post (_ : ks) env s (KArgsCons _ rest) (LThere l) =
    kargsAtSize pre mid post ks (a : env) s rest l

-- | 'liftSizeMonoEv' produces a valid 'SizeOrdHas' derivation from a 'SizeMono' witness.
liftSizeMonoSound ::
    foreach (sig :: Sig) (g :: List Entry) (x :: Nat) (sIn :: SizeSort) (sOut :: SizeSort) (lo :: Ty) (hi :: Ty) (envLo :: List Arg) (envHi :: List Arg) (ev :: SizeOrdEv) (t :: Ty) ->
    EnvDiffAt x (ArgTy lo) (ArgTy hi) envLo envHi ->
    SizeOrdHas sig g ev (TSizeLe sIn lo hi) ->
    SizeMono x sIn sOut t ->
    HasKind sig g (substParamsD Zero envLo t) (sizeSortKind sOut) ->
    HasKind sig g (substParamsD Zero envHi t) (sizeSortKind sOut) ->
    SizeOrdHas sig g (liftSizeMonoEv x sOut envLo envHi ev t) (TSizeLe sOut (substParamsD Zero envLo t) (substParamsD Zero envHi t))
liftSizeMonoSound _ _ x _ sOut _ _ envLo envHi _ t ed _ (SMFresh fr) kLo _ =
    case freshEnvDiffTy x envLo envHi fr ed of
        Refl -> case freshFlagTyOf x t fr of
            Refl -> case t of
                TVar _ -> SO_ReflLe kLo
                TSizeUp _ -> case sOut of
                    SortSize -> SO_ReflLe kLo
                    SortExtSize -> case kLo of {}
                TSizeFin _ -> case sOut of
                    SortSize -> case kLo of {}
                    SortExtSize -> SO_ReflLe kLo
                TSizeMax _ _ -> case sOut of
                    SortSize -> SO_ReflLe kLo
                    SortExtSize -> case kLo of {}
                TMatchability -> SO_ReflLe kLo
                TMultiplicity -> SO_ReflLe kLo
                TMultOne -> SO_ReflLe kLo
                TMultMany -> SO_ReflLe kLo
                TMultMul _ _ -> SO_ReflLe kLo
                TSize -> SO_ReflLe kLo
                TExtSize -> SO_ReflLe kLo
                TSize0 -> SO_ReflLe kLo
                TSizeInfty -> SO_ReflLe kLo
                TSizeLt _ _ _ -> SO_ReflLe kLo
                TSizeLe _ _ _ -> SO_ReflLe kLo
                TSizeSub _ _ -> SO_ReflLe kLo
                TDelayed _ _ _ _ -> SO_ReflLe kLo
                TSizeArr _ _ -> SO_ReflLe kLo
                TArr _ _ _ _ _ _ _ -> SO_ReflLe kLo
                TAll _ _ _ _ -> SO_ReflLe kLo
                TExists _ _ _ -> SO_ReflLe kLo
                TPi _ _ _ _ _ -> SO_ReflLe kLo
                TCoArr _ _ _ _ _ -> SO_ReflLe kLo
                TCoArrR _ _ _ -> SO_ReflLe kLo
                TCon _ -> SO_ReflLe kLo
                TFam _ _ -> SO_ReflLe kLo
                THidden _ -> SO_ReflLe kLo
                TPrim _ -> SO_ReflLe kLo
                TSolo _ -> SO_ReflLe kLo
                TTypeHead _ _ -> SO_ReflLe kLo
                TLevity -> SO_ReflLe kLo
                TLevVal _ -> SO_ReflLe kLo
                TRuntimeRep -> SO_ReflLe kLo
                TRepBoxed _ -> SO_ReflLe kLo
                TRepScalar _ -> SO_ReflLe kLo
                TRepTuple _ -> SO_ReflLe kLo
                TRepSum _ -> SO_ReflLe kLo
                TStatePrim _ -> SO_ReflLe kLo
                TSort -> SO_ReflLe kLo
                TUnboxedTuple _ _ -> SO_ReflLe kLo
                TUnboxedSum _ _ -> SO_ReflLe kLo
                TApp _ _ -> SO_ReflLe kLo
                TCast _ _ -> SO_ReflLe kLo
                TCApp _ _ -> SO_ReflLe kLo
                TPro _ _ _ _ -> SO_ReflLe kLo
                TTm _ -> SO_ReflLe kLo
liftSizeMonoSound _ _ x _ _ _ _ envLo envHi _ (TVar _) ed dev SMVar _ _ =
    case freshFlagSelfVar x of
        Refl -> case argAtEnvDiffL x ed of
            Refl -> case argAtEnvDiffR x ed of
                Refl -> dev
liftSizeMonoSound sig g x sIn _ lo hi envLo envHi ev (TSizeUp t0) ed dev (SMUp m0) kLo kHi =
    case freshFlagTy x (TSizeUp t0) of
        True -> case freshEnvDiffTy x envLo envHi (FreshTyFlag x (TSizeUp t0) Refl) ed of
            Refl -> SO_ReflLe kLo
        False -> case kLo of
            KSizeUp kLo0 -> case kHi of
                KSizeUp kHi0 -> SO_UpMonoLe (liftSizeMonoSound sig g x sIn SortSize lo hi envLo envHi ev t0 ed dev m0 kLo0 kHi0)
liftSizeMonoSound sig g x sIn _ lo hi envLo envHi ev (TSizeFin t0) ed dev (SMFin m0) kLo kHi =
    case freshFlagTy x (TSizeFin t0) of
        True -> case freshEnvDiffTy x envLo envHi (FreshTyFlag x (TSizeFin t0) Refl) ed of
            Refl -> SO_ReflLe kLo
        False -> case kLo of
            KSizeFin kLo0 -> case kHi of
                KSizeFin kHi0 -> SO_FinMonoLe (liftSizeMonoSound sig g x sIn SortSize lo hi envLo envHi ev t0 ed dev m0 kLo0 kHi0)
liftSizeMonoSound sig g x sIn _ lo hi envLo envHi ev (TSizeMax t1 t2) ed dev (SMMax m1 m2) kLo kHi =
    case freshFlagTy x (TSizeMax t1 t2) of
        True -> case freshEnvDiffTy x envLo envHi (FreshTyFlag x (TSizeMax t1 t2) Refl) ed of
            Refl -> SO_ReflLe kLo
        False -> case kLo of
            KSizeMax kLo1 kLo2 -> case kHi of
                KSizeMax kHi1 kHi2 ->
                    SO_MaxLubLe
                        (SO_TransLe (liftSizeMonoSound sig g x sIn SortSize lo hi envLo envHi ev t1 ed dev m1 kLo1 kHi1) (SO_MaxL kHi1 kHi2))
                        (SO_TransLe (liftSizeMonoSound sig g x sIn SortSize lo hi envLo envHi ev t2 ed dev m2 kLo2 kHi2) (SO_MaxR kHi1 kHi2))

-- | Flipping 'VarianceDir' swaps the endpoints of 'sizeLeByDir'.
sizeLeFlipDir :: foreach (dir :: VarianceDir) (s :: SizeSort) (a :: Ty) (b :: Ty) -> sizeLeByDir (flipVarDir dir) s b a :~: sizeLeByDir dir s a b
sizeLeFlipDir VarCov _ _ _ = Refl
sizeLeFlipDir VarContra _ _ _ = Refl

-- | Recover the runtime index of a 'Lookup' witness.
lookupIdx :: Lookup xs i a -> Is i
lookupIdx LHere = Is Zero
lookupIdx (LThere l) = case lookupIdx l of Is i -> Is (Succ i)

-- | Recover the runtime size sort of a non-fresh 'SizeMono' witness.
sizeMonoNonFreshSort ::
    foreach (x :: Nat) (sIn :: SizeSort) (t :: Ty) ->
    SizeMono x sIn sOut t ->
    freshFlagTy x t :~: False ->
    Is sOut
sizeMonoNonFreshSort x _ t (SMFresh fr) nf = case freshFlagTyOf x t fr of
    Refl -> case nf of {}
sizeMonoNonFreshSort _ sIn _ SMVar _ = Is sIn
sizeMonoNonFreshSort _ _ _ (SMUp _) _ = Is SortSize
sizeMonoNonFreshSort _ _ _ (SMFin _) _ = Is SortExtSize
sizeMonoNonFreshSort _ _ _ (SMMax _ _) _ = Is SortSize

-- | Recover the runtime type of a 'SizeMono' witness.
sizeMonoVal :: foreach (x :: Nat) -> SizeMono x sIn sOut t -> Is t
sizeMonoVal _ (SMFresh fr) = case freshTyView fr of FreshTyView t _ -> Is t
sizeMonoVal x SMVar = Is (TVar x)
sizeMonoVal x (SMUp m) = case sizeMonoVal x m of Is t -> Is (TSizeUp t)
sizeMonoVal x (SMFin m) = case sizeMonoVal x m of Is t -> Is (TSizeFin t)
sizeMonoVal x (SMMax m1 m2) = case sizeMonoVal x m1 of
    Is t1 -> case sizeMonoVal x m2 of Is t2 -> Is (TSizeMax t1 t2)

-- | Split a scoped image of an ordinary arrow into domain and codomain images.
type ImageArrSplit :: I.Scope -> Ty -> Ty -> Type
data ImageArrSplit sc a b where
    ImageArrSplit :: I.ImageTy sc a -> I.ImageTy sc b -> ImageArrSplit sc a b

imageTyArrSplitGo ::
    foreach (d :: Nat) (n :: Nat) (v :: I.Ty (I.Bounds d n)) ->
    I.forgetTy v :~: TArr tm mf mp h1 h2 a b ->
    ImageArrSplit (I.Bounds d n) a b
imageTyArrSplitGo _ _ (I.TArr _ _ _ _ _ scA scB) Refl =
    ImageArrSplit (I.ImageTy (Is scA) Refl) (I.ImageTy (Is scB) Refl)
imageTyArrSplitGo _ _ (I.TVar _) eq = case eq of {}
imageTyArrSplitGo _ _ I.TMatchability eq = case eq of {}
imageTyArrSplitGo _ _ I.TMultiplicity eq = case eq of {}
imageTyArrSplitGo _ _ I.TMultOne eq = case eq of {}
imageTyArrSplitGo _ _ I.TMultMany eq = case eq of {}
imageTyArrSplitGo _ _ (I.TMultMul _ _) eq = case eq of {}
imageTyArrSplitGo _ _ I.TSize eq = case eq of {}
imageTyArrSplitGo _ _ I.TExtSize eq = case eq of {}
imageTyArrSplitGo _ _ I.TSize0 eq = case eq of {}
imageTyArrSplitGo _ _ (I.TSizeUp _) eq = case eq of {}
imageTyArrSplitGo _ _ (I.TSolo _) eq = case eq of {}
imageTyArrSplitGo _ _ (I.TTypeHead _ _) eq = case eq of {}
imageTyArrSplitGo _ _ I.TSort eq = case eq of {}
imageTyArrSplitGo _ _ I.TLevity eq = case eq of {}
imageTyArrSplitGo _ _ (I.TLevVal _) eq = case eq of {}
imageTyArrSplitGo _ _ I.TRuntimeRep eq = case eq of {}
imageTyArrSplitGo _ _ (I.TRepBoxed _) eq = case eq of {}
imageTyArrSplitGo _ _ (I.TRepScalar _) eq = case eq of {}
imageTyArrSplitGo _ _ (I.TRepTuple _) eq = case eq of {}
imageTyArrSplitGo _ _ (I.TRepSum _) eq = case eq of {}
imageTyArrSplitGo _ _ (I.TStatePrim _) eq = case eq of {}
imageTyArrSplitGo _ _ (I.TUnboxedTuple _ _) eq = case eq of {}
imageTyArrSplitGo _ _ (I.TUnboxedSum _ _) eq = case eq of {}
imageTyArrSplitGo _ _ (I.TSizeMax _ _) eq = case eq of {}
imageTyArrSplitGo _ _ (I.TSizeFin _) eq = case eq of {}
imageTyArrSplitGo _ _ I.TSizeInfty eq = case eq of {}
imageTyArrSplitGo _ _ (I.TSizeLt _ _ _) eq = case eq of {}
imageTyArrSplitGo _ _ (I.TSizeLe _ _ _) eq = case eq of {}
imageTyArrSplitGo _ _ (I.TSizeSub _ _) eq = case eq of {}
imageTyArrSplitGo _ _ (I.TDelayed _ _ _ _) eq = case eq of {}
imageTyArrSplitGo _ _ (I.TSizeArr _ _) eq = case eq of {}
imageTyArrSplitGo _ _ (I.THidden _) eq = case eq of {}
imageTyArrSplitGo _ _ (I.TAll _ _ _ _) eq = case eq of {}
imageTyArrSplitGo _ _ (I.TExists _ _ _) eq = case eq of {}
imageTyArrSplitGo _ _ (I.TPi _ _ _ _ _) eq = case eq of {}
imageTyArrSplitGo _ _ (I.TCoArr _ _ _ _ _) eq = case eq of {}
imageTyArrSplitGo _ _ (I.TCoArrR _ _ _) eq = case eq of {}
imageTyArrSplitGo _ _ (I.TCon _) eq = case eq of {}
imageTyArrSplitGo _ _ (I.TFam _ _) eq = case eq of {}
imageTyArrSplitGo _ _ (I.TPrim _) eq = case eq of {}
imageTyArrSplitGo _ _ (I.TApp _ _) eq = case eq of {}
imageTyArrSplitGo _ _ (I.TCast _ _) eq = case eq of {}
imageTyArrSplitGo _ _ (I.TCApp _ _) eq = case eq of {}
imageTyArrSplitGo _ _ (I.TPro _ _ _ _) eq = case eq of {}
imageTyArrSplitGo _ _ (I.TTm _) eq = case eq of {}

imageTyArrSplit ::
    foreach (d :: Nat) (n :: Nat) ->
    I.ImageTy (I.Bounds d n) (TArr tm mf mp h1 h2 a b) ->
    ImageArrSplit (I.Bounds d n) a b
imageTyArrSplit d n (I.ImageTy (Is sc) eq) = imageTyArrSplitGo d n sc eq

-- | 'pushSizeSubTy' produces a valid 'SizeSubHas' derivation from a 'PolarField' witness.
pushSizeSubTySound ::
    forall mA mB.
    foreach (sig :: Sig) (g :: List Entry) (ps :: List Entry) (x :: Nat) (sIn :: SizeSort) (dir :: VarianceDir) (a :: Ty) (b :: Ty) (envA :: List Arg) (envAReal :: List Arg) (envB :: List Arg) (envBReal :: List Arg) (ev :: SizeOrdEv) (f :: Ty) ->
    EnvOk sig g ps envAReal ->
    EnvMask mA envA envAReal ->
    FreshMaskTy Zero mA f ->
    EnvOk sig g ps envBReal ->
    EnvMask mB envB envBReal ->
    FreshMaskTy Zero mB f ->
    EnvDiffAt x (ArgTy a) (ArgTy b) envA envB ->
    SizeOrdHas sig g ev (sizeLeByDir dir sIn a b) ->
    I.ImageTy (I.Bounds (lenCtx ps) (lenCtx ps)) f ->
    HasKind sig ps f KType ->
    PolarField sig x sIn dir f ->
    SizeSubHas sig g (pushSizeSubTy sig x dir envA envB ev f) (substParamsD Zero envA f) (substParamsD Zero envB f)
pushSizeSubTySound sig g ps x sIn dir a b envA envAReal envB envBReal ev f eokA emA fmA eokB emB fmB ed dev scF wfF pf =
    let kA = paramsKindMasked sig g ps envA envAReal f eokA emA fmA scF wfF
        kB = paramsKindMasked sig g ps envB envBReal f eokB emB fmB scF wfF
     in case pf of
            PFFresh fr ->
                case freshEnvDiffTy x envA envB fr ed of
                    Refl -> case freshFlagTyOf x f fr of
                        Refl -> case f of
                            TArr _ _ _ _ _ _ _ -> SSubRefl kA
                            TDelayed _ _ _ _ -> SSubRefl kA
                            TApp _ _ -> SSubRefl kA
                            TVar _ -> SSubRefl kA
                            TMatchability -> SSubRefl kA
                            TMultiplicity -> SSubRefl kA
                            TMultOne -> SSubRefl kA
                            TMultMany -> SSubRefl kA
                            TMultMul _ _ -> SSubRefl kA
                            TSize -> SSubRefl kA
                            TExtSize -> SSubRefl kA
                            TSize0 -> SSubRefl kA
                            TSizeUp _ -> SSubRefl kA
                            TSizeMax _ _ -> SSubRefl kA
                            TSizeFin _ -> SSubRefl kA
                            TSizeInfty -> SSubRefl kA
                            TSizeLt _ _ _ -> SSubRefl kA
                            TSizeLe _ _ _ -> SSubRefl kA
                            TSizeSub _ _ -> SSubRefl kA
                            TSizeArr _ _ -> SSubRefl kA
                            TAll _ _ _ _ -> SSubRefl kA
                            TExists _ _ _ -> SSubRefl kA
                            TPi _ _ _ _ _ -> SSubRefl kA
                            TCoArr _ _ _ _ _ -> SSubRefl kA
                            TCoArrR _ _ _ -> SSubRefl kA
                            TCon _ -> SSubRefl kA
                            TFam _ _ -> SSubRefl kA
                            THidden _ -> SSubRefl kA
                            TPrim _ -> SSubRefl kA
                            TSolo _ -> SSubRefl kA
                            TTypeHead _ _ -> SSubRefl kA
                            TLevity -> SSubRefl kA
                            TLevVal _ -> SSubRefl kA
                            TRuntimeRep -> SSubRefl kA
                            TRepBoxed _ -> SSubRefl kA
                            TRepScalar _ -> SSubRefl kA
                            TRepTuple _ -> SSubRefl kA
                            TRepSum _ -> SSubRefl kA
                            TStatePrim _ -> SSubRefl kA
                            TSort -> SSubRefl kA
                            TUnboxedTuple _ _ -> SSubRefl kA
                            TUnboxedSum _ _ -> SSubRefl kA
                            TCast _ _ -> SSubRefl kA
                            TCApp _ _ -> SSubRefl kA
                            TPro _ _ _ _ -> SSubRefl kA
                            TTm _ -> SSubRefl kA
            PFArr _ frMf frMp pa pb -> case wfF of
                KArr _ _ _ _ wfA wfB -> case f of
                    TArr tm mf mp (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) a0 b0 ->
                        case freshFlagTy x f of
                            True -> case freshEnvDiffTy x envA envB (FreshTyFlag x f Refl) ed of
                                Refl -> SSubRefl kA
                            False -> case imageTyArrSplit (lenCtx ps) (lenCtx ps) scF of
                                ImageArrSplit scA0 scB0 ->
                                    let kA0A = paramsKindMasked sig g ps envA envAReal a0 eokA emA (freshMaskTyArrDom fmA) scA0 wfA
                                        kA0B = paramsKindMasked sig g ps envB envBReal a0 eokB emB (freshMaskTyArrDom fmB) scA0 wfA
                                        kB0A = paramsKindMasked sig g ps envA envAReal b0 eokA emA (freshMaskTyArrCod fmA) scB0 wfB
                                        kB0B = paramsKindMasked sig g ps envB envBReal b0 eokB emB (freshMaskTyArrCod fmB) scB0 wfB
                                     in case kA of
                                            KArr kmfA kmpA _ _ _ _ -> case freshEnvDiffTy x envA envB frMf ed of
                                                Refl -> case freshEnvDiffTy x envA envB frMp ed of
                                                    Refl -> case sizeLeFlipDir dir sIn a b of
                                                        Refl ->
                                                            SSubFun
                                                                kmfA
                                                                kmpA
                                                                kA0A
                                                                kA0B
                                                                kB0A
                                                                kB0B
                                                                (pushSizeSubTySound sig g ps x sIn (flipVarDir dir) b a envB envBReal envA envAReal ev a0 eokB emB (freshMaskTyArrDom fmB) eokA emA (freshMaskTyArrDom fmA) (envDiffSym ed) dev scA0 wfA pa)
                                                                (pushSizeSubTySound sig g ps x sIn dir a b envA envAReal envB envBReal ev b0 eokA emA (freshMaskTyArrCod fmA) eokB emB (freshMaskTyArrCod fmB) ed dev scB0 wfB pb)
            PFDelay frMf monoB frFn -> case f of
                TDelayed s mf bound fn ->
                    case freshFlagTy x f of
                        True -> case freshEnvDiffTy x envA envB (FreshTyFlag x f Refl) ed of
                            Refl -> SSubRefl kA
                        False -> case kA of
                            KDelayed kmfA kBoundA kFnA -> case kB of
                                KDelayed _ kBoundB _ -> case freshEnvDiffTy x envA envB frMf ed of
                                    Refl -> case freshEnvDiffTy x envA envB frFn ed of
                                        Refl ->
                                            let fnA = substParamsD Zero envA fn
                                                kFnW = kindWk @(ESizeOrd (TSizeLt s (TVar Zero) (shiftTy Zero (substParamsD Zero envB bound)))) sig Zero (EType (kVal TSize) : g) (shiftTy Zero fnA) InsZ (kindWk @(EType (KVal TSize)) sig Zero g fnA InsZ kFnA)
                                                kPw = KApp kFnW (KVarT (EThere EHere) (WKHeadVal (liftedResult KSize))) TRKType
                                             in SSubDelay
                                                    kmfA
                                                    kmfA
                                                    kBoundA
                                                    kBoundB
                                                    kFnA
                                                    kFnA
                                                    (liftSizeMonoSound sig g x sIn s b a envB envA ev bound (envDiffSym ed) dev monoB kBoundB kBoundA)
                                                    (SSubRefl kPw)
            PFConCov ld' lk' sl' frPre'@(FreshTys pre' _) frPost'@(FreshTys post' _) monoMid' midNF pcons' ->
                case lookupIdx ld' of
                    Is d' -> case lookupVal sig ld' of
                        Is (MkDecl ks' cs') -> case sizeMonoVal x monoMid' of
                            Is mid' -> case sizeMonoNonFreshSort x sIn mid' monoMid' midNF of
                                Is s' -> case tConAppNonEmptyIsTApp d' pre' mid' post' of
                                    MkIsTApp f1 f2 -> case freshFlagTy x (TApp f1 f2) of
                                        True -> case freshEnvDiffTy x envA envB (FreshTyFlag x (TApp f1 f2) Refl) ed of
                                            Refl -> SSubRefl kA
                                        False -> case tConSpineConApp d' (appendTys pre' (mid' : post')) of
                                            Refl -> case splitVaryingArgHit x pre' mid' post' frPre' midNF frPost' of
                                                Refl -> case declSizeSortAtInd sig d' ks' cs' (lenTys pre') s' ld' lk' of
                                                    Refl -> case substParamsTConApp Zero envA d' (appendTys pre' (mid' : post')) of
                                                        Refl -> case substParamsTConApp Zero envB d' (appendTys pre' (mid' : post')) of
                                                            Refl -> case substParamsAppendTys Zero envA pre' (mid' : post') of
                                                                Refl -> case substParamsAppendTys Zero envB pre' (mid' : post') of
                                                                    Refl -> case freshEnvDiffTys x envA envB frPre' ed of
                                                                        Refl -> case freshEnvDiffTys x envA envB frPost' ed of
                                                                            Refl -> case lenTysSubstParams Zero envA pre' of
                                                                                Refl -> case lenTysSubstParams Zero envA post' of
                                                                                    Refl -> case sameLenKindsSubstParams Zero envA ks' (appendTys pre' (mid' : post')) of
                                                                                        Refl -> case splitAppKind (TCon d') (appendTys (substParamsListD Zero envA pre') (substParamsD Zero envA mid' : substParamsListD Zero envA post')) kA of
                                                                                            SplitAppKind (KCon ldA) chainA -> case lookupUnique ld' ldA of
                                                                                                Refl -> case splitAppKind (TCon d') (appendTys (substParamsListD Zero envA pre') (substParamsD Zero envB mid' : substParamsListD Zero envA post')) kB of
                                                                                                    SplitAppKind (KCon ldB) chainB -> case lookupUnique ld' ldB of
                                                                                                        Refl ->
                                                                                                            let kaA = appChainToKArgs (TCon d') (appendTys (substParamsListD Zero envA pre') (substParamsD Zero envA mid' : substParamsListD Zero envA post')) ks' [] chainA
                                                                                                                kaB = appChainToKArgs (TCon d') (appendTys (substParamsListD Zero envA pre') (substParamsD Zero envB mid' : substParamsListD Zero envA post')) ks' [] chainB
                                                                                                                kMidA = kargsAtSize (substParamsListD Zero envA pre') (substParamsD Zero envA mid') (substParamsListD Zero envA post') ks' [] s' kaA lk'
                                                                                                                kMidB = kargsAtSize (substParamsListD Zero envA pre') (substParamsD Zero envB mid') (substParamsListD Zero envA post') ks' [] s' kaB lk'
                                                                                                             in SSubCov
                                                                                                                    ld'
                                                                                                                    lk'
                                                                                                                    sl'
                                                                                                                    kA
                                                                                                                    kB
                                                                                                                    kMidA
                                                                                                                    kMidB
                                                                                                                    pcons'
                                                                                                                    (liftSizeMonoSound sig g x sIn s' a b envA envB ev mid' ed dev monoMid' kMidA kMidB)
            PFConContra ld' lk' sl' frPre'@(FreshTys pre' _) frPost'@(FreshTys post' _) monoMid' midNF pcons' ->
                case lookupIdx ld' of
                    Is d' -> case lookupVal sig ld' of
                        Is (MkCoDecl ks' cs') -> case sizeMonoVal x monoMid' of
                            Is mid' -> case sizeMonoNonFreshSort x sIn mid' monoMid' midNF of
                                Is s' -> case tConAppNonEmptyIsTApp d' pre' mid' post' of
                                    MkIsTApp f1 f2 -> case freshFlagTy x (TApp f1 f2) of
                                        True -> case freshEnvDiffTy x envA envB (FreshTyFlag x (TApp f1 f2) Refl) ed of
                                            Refl -> SSubRefl kA
                                        False -> case tConSpineConApp d' (appendTys pre' (mid' : post')) of
                                            Refl -> case splitVaryingArgHit x pre' mid' post' frPre' midNF frPost' of
                                                Refl -> case declSizeSortAtCo sig d' ks' cs' (lenTys pre') s' ld' lk' of
                                                    Refl -> case substParamsTConApp Zero envA d' (appendTys pre' (mid' : post')) of
                                                        Refl -> case substParamsTConApp Zero envB d' (appendTys pre' (mid' : post')) of
                                                            Refl -> case substParamsAppendTys Zero envA pre' (mid' : post') of
                                                                Refl -> case substParamsAppendTys Zero envB pre' (mid' : post') of
                                                                    Refl -> case freshEnvDiffTys x envA envB frPre' ed of
                                                                        Refl -> case freshEnvDiffTys x envA envB frPost' ed of
                                                                            Refl -> case lenTysSubstParams Zero envA pre' of
                                                                                Refl -> case lenTysSubstParams Zero envA post' of
                                                                                    Refl -> case sameLenKindsSubstParams Zero envA ks' (appendTys pre' (mid' : post')) of
                                                                                        Refl -> case splitAppKind (TCon d') (appendTys (substParamsListD Zero envA pre') (substParamsD Zero envA mid' : substParamsListD Zero envA post')) kA of
                                                                                            SplitAppKind (KCon ldA) chainA -> case lookupUnique ld' ldA of
                                                                                                Refl -> case splitAppKind (TCon d') (appendTys (substParamsListD Zero envA pre') (substParamsD Zero envB mid' : substParamsListD Zero envA post')) kB of
                                                                                                    SplitAppKind (KCon ldB) chainB -> case lookupUnique ld' ldB of
                                                                                                        Refl ->
                                                                                                            let kaA = appChainToKArgs (TCon d') (appendTys (substParamsListD Zero envA pre') (substParamsD Zero envA mid' : substParamsListD Zero envA post')) ks' [] chainA
                                                                                                                kaB = appChainToKArgs (TCon d') (appendTys (substParamsListD Zero envA pre') (substParamsD Zero envB mid' : substParamsListD Zero envA post')) ks' [] chainB
                                                                                                                kMidA = kargsAtSize (substParamsListD Zero envA pre') (substParamsD Zero envA mid') (substParamsListD Zero envA post') ks' [] s' kaA lk'
                                                                                                                kMidB = kargsAtSize (substParamsListD Zero envA pre') (substParamsD Zero envB mid') (substParamsListD Zero envA post') ks' [] s' kaB lk'
                                                                                                             in SSubContra
                                                                                                                    ld'
                                                                                                                    lk'
                                                                                                                    sl'
                                                                                                                    kA
                                                                                                                    kB
                                                                                                                    kMidA
                                                                                                                    kMidB
                                                                                                                    pcons'
                                                                                                                    (liftSizeMonoSound sig g x sIn s' b a envB envA ev mid' (envDiffSym ed) dev monoMid' kMidB kMidA)

-- | Extract 'PolarSlots' for constructor @c@ from 'PolarCons'.
polarConsAt ::
    Lookup cs c (MkCon slots) ->
    PolarCons sig x sIn dir cs ->
    PolarSlots sig x sIn dir slots
polarConsAt LHere (PCCons ps _) = ps
polarConsAt (LThere l) (PCCons _ rest) = polarConsAt l rest

-- | 'pushSizeSubKos' and 'pushSizeSubEs' preserve 'SlotsOk' along a 'PolarSlots' derivation.
pushSizeSubSlotsSound ::
    forall mB.
    foreach (sig :: Sig) (g :: List Entry) (ps :: List Entry) (x :: Nat) (sIn :: SizeSort) (dir :: VarianceDir) (a :: Ty) (b :: Ty) (envA :: List Arg) (envB :: List Arg) (envBReal :: List Arg) (ev :: SizeOrdEv) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    EnvOk sig g ps envA ->
    EnvOk sig g ps envBReal ->
    EnvMask mB envB envBReal ->
    FreshMaskSlots Zero mB slots ->
    EnvDiffAt x (ArgTy a) (ArgTy b) envA envB ->
    SizeOrdHas sig g ev (sizeLeByDir dir sIn a b) ->
    WfSlots sig ps slots ->
    PolarSlots sig x sIn dir slots ->
    SlotsOk sig g slots xs kos es envA ->
    SlotsOk
        sig
        g
        slots
        xs
        (pushSizeSubKos dir x envA envB ev slots xs kos es)
        (pushSizeSubEs sig dir x envA envB ev slots xs kos es)
        envBReal
pushSizeSubSlotsSound _ _ _ _ _ _ _ _ _ _ _ _ [] [] [] [] _ _ _ _ _ _ WfSlotsNil PSNil SlotsNil = SlotsNil
pushSizeSubSlotsSound sig g ps x sIn dir a b envA envB envBReal ev (SEx k : slots) (ty : xs) kos es eokA eokB em fm ed dev (WfSlotsEx _ scK wfRest) (PSEx frK pRest) (SlotsEx kx sRest) =
    case freshEnvDiffK x envA envB frK ed of
        Refl -> case freshMaskEqK envB envBReal k (freshMaskSlotsExK fm) em of
            Refl ->
                SlotsEx
                    kx
                    ( pushSizeSubSlotsSound
                        sig
                        g
                        (EType k : ps)
                        (Succ x)
                        sIn
                        dir
                        a
                        b
                        (ArgTy ty : envA)
                        (ArgTy ty : envB)
                        (ArgTy ty : envBReal)
                        ev
                        slots
                        xs
                        kos
                        es
                        (EnvType kx scK eokA)
                        (EnvType kx scK eokB)
                        (EMSame em)
                        (FMSFalse (freshMaskSlotsExTail fm))
                        (EDThere ed)
                        dev
                        wfRest
                        pRest
                        sRest
                    )
pushSizeSubSlotsSound sig g ps x sIn dir a b envA envB envBReal ev (SEq _ _ (MkEqn l r) : slots) xs (RANom co : kos) es eokA eokB em fm ed dev (WfSlotsEq _ _ _ _ _ _ scL scR wfRest) (PSEq _ _ frL frR pRest) (SlotsEq dco sRest) =
    case freshEnvDiffTy x envA envB frL ed of
        Refl -> case freshEnvDiffTy x envA envB frR ed of
            Refl -> case freshMaskEqTy envB envBReal l (freshMaskSlotsEqL fm) em of
                Refl -> case freshMaskEqTy envB envBReal r (freshMaskSlotsEqR fm) em of
                    Refl ->
                        SlotsEq
                            dco
                            ( pushSizeSubSlotsSound
                                sig
                                g
                                (ECoer l r : ps)
                                (Succ x)
                                sIn
                                dir
                                a
                                b
                                (ArgCo co : envA)
                                (ArgCo co : envB)
                                (ArgCo co : envBReal)
                                ev
                                slots
                                xs
                                kos
                                es
                                (EnvCo (Is co) dco scL scR eokA)
                                (EnvCo (Is co) dco scL scR eokB)
                                (EMSame em)
                                (FMSFalse (freshMaskSlotsEqTail fm))
                                (EDThere ed)
                                dev
                                wfRest
                                pRest
                                sRest
                            )
pushSizeSubSlotsSound sig g ps x sIn dir a b envA envB envBReal ev (SEqR (MkEqn l r) : slots) xs (RARep _ : kos) es eokA eokB em fm ed dev (WfSlotsEqR _ _ _ _ wfRest) (PSEqR frL frR pRest) (SlotsEqR drco sRest) =
    case freshEnvDiffTy x envA envB frL ed of
        Refl -> case freshEnvDiffTy x envA envB frR ed of
            Refl -> case freshMaskEqTy envB envBReal l (freshMaskSlotsEqRL fm) em of
                Refl -> case freshMaskEqTy envB envBReal r (freshMaskSlotsEqRR fm) em of
                    Refl ->
                        SlotsEqR
                            drco
                            (pushSizeSubSlotsSound sig g ps x sIn dir a b envA envB envBReal ev slots xs kos es eokA eokB em (freshMaskSlotsEqRTail fm) ed dev wfRest pRest sRest)
pushSizeSubSlotsSound sig g ps x sIn dir a b envA envB envBReal ev (SPrimField _ : slots) xs kos (_ : es) eokA eokB em fm ed dev (WfSlotsPrim wfRest) (PSPrim pRest) (SlotsPrim de sRest) =
    SlotsPrim
        de
        (pushSizeSubSlotsSound sig g ps x sIn dir a b envA envB envBReal ev slots xs kos es eokA eokB em (freshMaskSlotsPrimTail fm) ed dev wfRest pRest sRest)
pushSizeSubSlotsSound sig g ps x sIn VarCov a b envA envB envBReal ev (SSizeOrd rel s l r : slots) xs (RASizeOrd _ : kos) es eokA eokB em fm ed dev (WfSlotsSizeOrd _ kr _ scR wfRest) (PSSizeOrdCov frL monoR pRest) (SlotsSizeOrd dord sRest) =
    let kRA = paramsSizeSortKind sig g ps envA r s eokA scR kr
        kRB = paramsSizeSortKindMasked sig g ps envB envBReal r s eokB em (freshMaskSlotsSizeOrdR fm) scR kr
        dle = liftSizeMonoSound sig g x sIn s a b envA envB ev r ed dev monoR kRA kRB
     in case freshEnvDiffTy x envA envB frL ed of
            Refl -> case freshMaskEqTy envB envBReal l (freshMaskSlotsSizeOrdL fm) em of
                Refl -> case freshMaskEqTy envB envBReal r (freshMaskSlotsSizeOrdR fm) em of
                    Refl -> case rel of
                        SizeLt ->
                            SlotsSizeOrd
                                (SO_TransLtLe dord dle)
                                (pushSizeSubSlotsSound sig g ps x sIn VarCov a b envA envB envBReal ev slots xs kos es eokA eokB em (freshMaskSlotsSizeOrdTail fm) ed dev wfRest pRest sRest)
                        SizeLe ->
                            SlotsSizeOrd
                                (SO_TransLe dord dle)
                                (pushSizeSubSlotsSound sig g ps x sIn VarCov a b envA envB envBReal ev slots xs kos es eokA eokB em (freshMaskSlotsSizeOrdTail fm) ed dev wfRest pRest sRest)
pushSizeSubSlotsSound sig g ps x sIn VarContra a b envA envB envBReal ev (SSizeOrd rel s l r : slots) xs (RASizeOrd _ : kos) es eokA eokB em fm ed dev (WfSlotsSizeOrd kl _ scL _ wfRest) (PSSizeOrdContra monoL frR pRest) (SlotsSizeOrd dord sRest) =
    case freshEnvDiffTy x envA envB frR ed of
        Refl -> case freshMaskEqTy envB envBReal l (freshMaskSlotsSizeOrdL fm) em of
            Refl -> case freshMaskEqTy envB envBReal r (freshMaskSlotsSizeOrdR fm) em of
                Refl -> case rel of
                    SizeLt ->
                        let kLA = paramsSizeSortKind sig g ps envA l SortSize eokA scL kl
                            kLB = paramsSizeSortKindMasked sig g ps envB envBReal l SortSize eokB em (freshMaskSlotsSizeOrdL fm) scL kl
                         in SlotsSizeOrd
                                (SO_TransLeLt (liftSizeMonoSound sig g x sIn SortSize b a envB envA ev l (envDiffSym ed) dev monoL kLB kLA) dord)
                                (pushSizeSubSlotsSound sig g ps x sIn VarContra a b envA envB envBReal ev slots xs kos es eokA eokB em (freshMaskSlotsSizeOrdTail fm) ed dev wfRest pRest sRest)
                    SizeLe ->
                        let kLA = paramsSizeSortKind sig g ps envA l s eokA scL kl
                            kLB = paramsSizeSortKindMasked sig g ps envB envBReal l s eokB em (freshMaskSlotsSizeOrdL fm) scL kl
                         in SlotsSizeOrd
                                (SO_TransLe (liftSizeMonoSound sig g x sIn s b a envB envA ev l (envDiffSym ed) dev monoL kLB kLA) dord)
                                (pushSizeSubSlotsSound sig g ps x sIn VarContra a b envA envB envBReal ev slots xs kos es eokA eokB em (freshMaskSlotsSizeOrdTail fm) ed dev wfRest pRest sRest)
pushSizeSubSlotsSound sig g ps x sIn dir a b envA envB envBReal ev (SField _ f : slots) xs kos (e : es) eokA eokB em fm ed dev (WfSlotsField _ _ _ scF wfRest) (PSFieldFresh _ frF pRest) (SlotsField kf de sRest) =
    case freshFlagTyOf x f frF of
        Refl -> case freshEnvDiffTy x envA envB frF ed of
            Refl -> case freshMaskEqTy envB envBReal f (freshMaskSlotsField fm) em of
                Refl ->
                    SlotsField
                        kf
                        de
                        ( pushSizeSubSlotsSound
                            sig
                            g
                            (ERet f : ps)
                            (Succ x)
                            sIn
                            dir
                            a
                            b
                            (ArgTy (reflect e) : envA)
                            (ArgTy (reflect e) : envB)
                            (ArgTy (reflect e) : envBReal)
                            ev
                            slots
                            xs
                            kos
                            es
                            (EnvRet (Is e) de scF eokA)
                            (EnvRet (Is e) de scF eokB)
                            (EMSame em)
                            (FMSFalse (freshMaskSlotsFieldTail fm))
                            (EDThere ed)
                            dev
                            wfRest
                            pRest
                            sRest
                        )
pushSizeSubSlotsSound sig g ps x sIn dir a b envA envB envBReal ev (SField _ f : slots) xs kos (e : es) eokA eokB em fm ed dev (WfSlotsField _ _ wfF scF wfRest) (PSFieldCoerce _ pf fslots pRest) (SlotsField kf de sRest) =
    case freshMaskEqTy envB envBReal f (freshMaskSlotsField fm) em of
        Refl -> case freshFlagTy x f of
            True -> case freshEnvDiffTy x envA envB (FreshTyFlag x f Refl) ed of
                Refl ->
                    SlotsField
                        kf
                        de
                        ( pushSizeSubSlotsSound
                            sig
                            g
                            (ERet f : ps)
                            (Succ x)
                            sIn
                            dir
                            a
                            b
                            (ArgTy (reflect e) : envA)
                            (ArgTy (reflect e) : envB)
                            (ArgTy (reflect e) : envBReal)
                            ev
                            slots
                            xs
                            kos
                            es
                            (EnvRet (Is e) de scF eokA)
                            (EnvRet (Is e) de scF eokB)
                            (EMSame em)
                            (FMSFalse (freshMaskSlotsFieldTail fm))
                            (EDThere ed)
                            dev
                            wfRest
                            pRest
                            sRest
                        )
            False ->
                let dsc = pushSizeSubTySound sig g ps x sIn dir a b envA envA envB envBReal ev f eokA EMNil FMTNil eokB em (freshMaskSlotsField fm) ed dev scF wfF pf
                    kfB = paramsKindMasked sig g ps envB envBReal f eokB em (freshMaskSlotsField fm) scF wfF
                    e' = ECoerceSize e (pushSizeSubTy sig x dir envA envB ev f)
                    de' = TyCoerceSize de dsc
                 in SlotsField
                        (relWkKind g kfB)
                        de'
                        ( pushSizeSubSlotsSound
                            sig
                            g
                            (ERet f : ps)
                            (Succ x)
                            sIn
                            dir
                            a
                            b
                            (ArgTy (reflect e) : envA)
                            (ArgTy (reflect e) : envB)
                            (ArgTy (reflect e') : envBReal)
                            ev
                            slots
                            xs
                            kos
                            es
                            (EnvRet (Is e) de scF eokA)
                            (EnvRet (Is e') de' scF eokB)
                            (EMDiff em)
                            (FMSTrue fslots (freshMaskSlotsFieldTail fm))
                            (EDThere ed)
                            dev
                            wfRest
                            pRest
                            sRest
                        )

-- | Masked kind agreement helper for 'SEx'.
type FreshMaskK :: Nat -> List Bool -> Kind -> Type
data FreshMaskK k m k0 where
    FMKNil :: FreshMaskK k [] k0
    FMKFalse :: FreshMaskK (Succ k) m k0 -> FreshMaskK k (False : m) k0
    FMKTrue :: FreshK k k0 -> FreshMaskK (Succ k) m k0 -> FreshMaskK k (True : m) k0

freshMaskEqKAux ::
    foreach (k :: Nat) (pre :: List Arg) (env1 :: List Arg) (env2 :: List Arg) (k0 :: Kind) ->
    lenArgs pre :~: k ->
    FreshMaskK k m k0 ->
    EnvMask m env1 env2 ->
    substParamsKindD Zero (appendArgs pre env1) k0 :~: substParamsKindD Zero (appendArgs pre env2) k0
freshMaskEqKAux k pre env1 env2 k0 eq fm em = case fm of
    FMKNil -> case em of
        EMNil -> Refl
    FMKFalse fm' -> case em of
        EMSame em' -> case env1 of
            u : env1' -> case env2 of
                _ : env2' -> case appendArgsSnoc pre u env1' of
                    Refl -> case appendArgsSnoc pre u env2' of
                        Refl -> case lenArgsSnoc pre u of
                            Refl -> case eq of
                                Refl -> freshMaskEqKAux (Succ k) (appendArgs pre [u]) env1' env2' k0 Refl fm' em'
    FMKTrue fr fm' -> case em of
        EMDiff em' -> case env1 of
            u1 : env1' -> case env2 of
                u2 : env2' -> case eq of
                    Refl -> case freshEnvDiffK (lenArgs pre) (appendArgs pre (u1 : env1')) (appendArgs pre (u2 : env1')) fr (envDiffAtPre pre u1 u2 env1') of
                        Refl -> case appendArgsSnoc pre u2 env1' of
                            Refl -> case appendArgsSnoc pre u2 env2' of
                                Refl -> case lenArgsSnoc pre u2 of
                                    Refl -> freshMaskEqKAux (Succ (lenArgs pre)) (appendArgs pre [u2]) env1' env2' k0 Refl fm' em'

freshMaskEqK ::
    foreach (env1 :: List Arg) (env2 :: List Arg) (k0 :: Kind) ->
    FreshMaskK Zero m k0 ->
    EnvMask m env1 env2 ->
    substParamsKindD Zero env1 k0 :~: substParamsKindD Zero env2 k0
freshMaskEqK env1 env2 k0 = freshMaskEqKAux Zero [] env1 env2 k0 Refl

freshMaskSlotsExK :: FreshMaskSlots k m (SEx k0 : slots) -> FreshMaskK k m k0
freshMaskSlotsExK FMSNil = FMKNil
freshMaskSlotsExK (FMSFalse rest) = FMKFalse (freshMaskSlotsExK rest)
freshMaskSlotsExK (FMSTrue (FSEx frK _) rest) = FMKTrue frK (freshMaskSlotsExK rest)

freshMaskSlotsEqL :: FreshMaskSlots k m (SEq k1 k2 (MkEqn l r) : slots) -> FreshMaskTy k m l
freshMaskSlotsEqL FMSNil = FMTNil
freshMaskSlotsEqL (FMSFalse rest) = FMTFalse (freshMaskSlotsEqL rest)
freshMaskSlotsEqL (FMSTrue (FSEq _ _ frL _ _) rest) = FMTTrue frL (freshMaskSlotsEqL rest)

freshMaskSlotsEqR :: FreshMaskSlots k m (SEq k1 k2 (MkEqn l r) : slots) -> FreshMaskTy k m r
freshMaskSlotsEqR FMSNil = FMTNil
freshMaskSlotsEqR (FMSFalse rest) = FMTFalse (freshMaskSlotsEqR rest)
freshMaskSlotsEqR (FMSTrue (FSEq _ _ _ frR _) rest) = FMTTrue frR (freshMaskSlotsEqR rest)

freshMaskSlotsEqRL :: FreshMaskSlots k m (SEqR (MkEqn l r) : slots) -> FreshMaskTy k m l
freshMaskSlotsEqRL FMSNil = FMTNil
freshMaskSlotsEqRL (FMSFalse rest) = FMTFalse (freshMaskSlotsEqRL rest)
freshMaskSlotsEqRL (FMSTrue (FSEqR frL _ _) rest) = FMTTrue frL (freshMaskSlotsEqRL rest)

freshMaskSlotsEqRR :: FreshMaskSlots k m (SEqR (MkEqn l r) : slots) -> FreshMaskTy k m r
freshMaskSlotsEqRR FMSNil = FMTNil
freshMaskSlotsEqRR (FMSFalse rest) = FMTFalse (freshMaskSlotsEqRR rest)
freshMaskSlotsEqRR (FMSTrue (FSEqR _ frR _) rest) = FMTTrue frR (freshMaskSlotsEqRR rest)

-- | Lookup result pairing a constructor in @cs@ with its plan in @plans@ under 'CloseCoConsOk'.
type CloseCoConHit :: Sig -> List Entry -> Nat -> List Ty -> List Ty -> List Slot -> List CloseCoSlot -> Type
data CloseCoConHit sig g x pre post slots plan where
    CCCHitFresh :: FreshSlots x slots -> CloseCoConHit sig g x pre post slots (allFreshPlan slots)
    CCCHitFields :: CloseCoSlotsOk sig g Zero x pre post slots plan -> CloseCoConHit sig g x pre post slots plan

closeCoConsAt ::
    Lookup cs c (MkCon slots) ->
    Lookup plans c plan ->
    CloseCoConsOk sig g x pre post cs plans ->
    CloseCoConHit sig g x pre post slots plan
closeCoConsAt LHere LHere (CCCConsFresh fs _) = CCCHitFresh fs
closeCoConsAt LHere LHere (CCCConsFields cs _) = CCCHitFields cs
closeCoConsAt (LThere lc) (LThere lp) (CCCConsFresh _ rest) = closeCoConsAt lc lp rest
closeCoConsAt (LThere lc) (LThere lp) (CCCConsFields _ rest) = closeCoConsAt lc lp rest

-- | Triple of propositional equalities (avoids tuple puns under NoListTuplePuns).
data Eq3 a1 b1 a2 b2 a3 b3 where
    Eq3 :: a1 :~: b1 -> a2 :~: b2 -> a3 :~: b3 -> Eq3 a1 b1 a2 b2 a3 b3

-- | Pushing 'ECloseCo' with an all-fresh plan equals substituting @TSize0@.
pushCloseCoFreshEq ::
    foreach (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    SlotsOk sig g slots xs kos es env ->
    Eq3
        (pushCloseCoXs (allFreshPlan slots) (slotOrder slots) xs)
        (substTys Zero (typeRepl TSize0) xs)
        (pushCloseCoKos (allFreshPlan slots) (slotOrder slots) kos)
        (substRArgs Zero (typeRepl TSize0) kos)
        (pushCloseCoEs (allFreshPlan slots) (slotOrder slots) es)
        (substEs Zero (typeRepl TSize0) es)
pushCloseCoFreshEq [] [] [] [] SlotsNil = Eq3 Refl Refl Refl
pushCloseCoFreshEq (SEx k : slots) (_ : xs) kos es (SlotsEx _ rest) = case k of
    KTy KClassSort h -> case isLiftedTypeHead h of
        True -> case pushCloseCoFreshEq slots xs kos es rest of Eq3 Refl Refl Refl -> Eq3 Refl Refl Refl
        False -> case pushCloseCoFreshEq slots xs kos es rest of Eq3 Refl Refl Refl -> Eq3 Refl Refl Refl
    KTy (KClassVal _) _ -> case pushCloseCoFreshEq slots xs kos es rest of Eq3 Refl Refl Refl -> Eq3 Refl Refl Refl
    KFun _ _ _ -> case pushCloseCoFreshEq slots xs kos es rest of Eq3 Refl Refl Refl -> Eq3 Refl Refl Refl
    KCoFun _ _ _ -> case pushCloseCoFreshEq slots xs kos es rest of Eq3 Refl Refl Refl -> Eq3 Refl Refl Refl
pushCloseCoFreshEq (SEq _ _ _ : slots) xs (_ : kos) es (SlotsEq _ rest) =
    case pushCloseCoFreshEq slots xs kos es rest of Eq3 Refl Refl Refl -> Eq3 Refl Refl Refl
pushCloseCoFreshEq (SEqR _ : slots) xs (_ : kos) es (SlotsEqR _ rest) =
    case pushCloseCoFreshEq slots xs kos es rest of Eq3 Refl Refl Refl -> Eq3 Refl Refl Refl
pushCloseCoFreshEq (SPrimField _ : slots) xs kos (_ : es) (SlotsPrim _ rest) =
    case pushCloseCoFreshEq slots xs kos es rest of Eq3 Refl Refl Refl -> Eq3 Refl Refl Refl
pushCloseCoFreshEq (SSizeOrd _ _ _ _ : slots) xs (_ : kos) es (SlotsSizeOrd _ rest) =
    case pushCloseCoFreshEq slots xs kos es rest of Eq3 Refl Refl Refl -> Eq3 Refl Refl Refl
pushCloseCoFreshEq (SField _ _ : slots) xs kos (_ : es) (SlotsField _ _ rest) =
    case pushCloseCoFreshEq slots xs kos es rest of Eq3 Refl Refl Refl -> Eq3 Refl Refl Refl

-- | Helper: any two environments agreeing after index @k@ agree on a 'FreshBelowTy k' type.
freshBelowEqDirect ::
    foreach (k :: Nat) (pre1 :: List Arg) (pre2 :: List Arg) (base :: List Arg) (t :: Ty) ->
    lenArgs pre1 :~: k ->
    lenArgs pre2 :~: k ->
    FreshBelowTy k t ->
    substParamsD Zero (appendArgs pre1 base) t :~: substParamsD Zero (appendArgs pre2 base) t
freshBelowEqDirect k pre1 pre2 base t eq1 eq2 fb =
    freshBelowBuildMask k Zero [] pre1 pre2 base t Refl eq1 eq2 fb

freshBelowBuildMask ::
    foreach (k :: Nat) (off :: Nat) (acc :: List Arg) (pre1 :: List Arg) (pre2 :: List Arg) (base :: List Arg) (t :: Ty) ->
    lenArgs acc :~: off ->
    lenArgs pre1 :~: k ->
    lenArgs pre2 :~: k ->
    FreshBelowTy (addNat off k) t ->
    substParamsD Zero (appendArgs acc (appendArgs pre1 base)) t :~: substParamsD Zero (appendArgs acc (appendArgs pre2 base)) t
freshBelowBuildMask Zero _ _ [] [] _ _ _ _ _ _ = Refl
freshBelowBuildMask Zero _ _ (_ : _) _ _ _ _ eq1 _ _ = case eq1 of {}
freshBelowBuildMask Zero _ _ [] (_ : _) _ _ _ _ eq2 _ = case eq2 of {}
freshBelowBuildMask (Succ _) _ _ [] _ _ _ _ eq1 _ _ = case eq1 of {}
freshBelowBuildMask (Succ _) _ _ (_ : _) [] _ _ _ _ eq2 _ = case eq2 of {}
freshBelowBuildMask (Succ k) off acc (u1 : pre1) (u2 : pre2) base t eqAcc eq1 eq2 fb =
    case addNatSuccR off k of
        Refl ->
            let frOff = freshBelowAt off (addNat off (Succ k)) (leAddRight off k) fb
             in case eqAcc of
                    Refl -> case freshEnvDiffTy (lenArgs acc) (appendArgs acc (u1 : appendArgs pre1 base)) (appendArgs acc (u2 : appendArgs pre1 base)) frOff (envDiffAtPre acc u1 u2 (appendArgs pre1 base)) of
                        Refl -> case appendArgsSnoc acc u2 (appendArgs pre1 base) of
                            Refl -> case appendArgsSnoc acc u2 (appendArgs pre2 base) of
                                Refl -> case lenArgsSnoc acc u2 of
                                    Refl -> case eq1 of
                                        Refl -> case eq2 of
                                            Refl -> freshBelowBuildMask k (Succ (lenArgs acc)) (appendArgs acc [u2]) pre1 pre2 base t Refl Refl Refl fb

leAddRight :: foreach (off :: Nat) (k :: Nat) -> LE (Succ off) (addNat off (Succ k))
leAddRight Zero _ = LESucc LEZero
leAddRight (Succ off) k = LESucc (leAddRight off k)

leCases :: foreach (a :: Nat) (b :: Nat) -> LE a b -> Either (a :~: b) (LE (Succ a) b)
leCases Zero Zero LEZero = Left Refl
leCases Zero (Succ _) LEZero = Right (LESucc LEZero)
leCases (Succ a) (Succ b) (LESucc le) = case leCases a b le of
    Left Refl -> Left Refl
    Right lt -> Right (LESucc lt)

freshBelowAt :: foreach (i :: Nat) (n :: Nat) -> LE (Succ i) n -> FreshBelowTy n t -> FreshTy i t
freshBelowAt _ Zero le _ = case le of {}
freshBelowAt i (Succ n) (LESucc le) (FBTSucc fr fb) = case leCases i n le of
    Left Refl -> fr
    Right lt -> freshBelowAt i n lt fb

-- | 'dummyArgs k base' is @appendArgs (dummyPrefix k) base@ with prefix length @k@.
dummyPrefix :: Nat -> List Arg
dummyPrefix Zero = []
dummyPrefix (Succ k) = ArgTy TSize0 : dummyPrefix k

dummyArgsAsAppend :: foreach (k :: Nat) (base :: List Arg) -> dummyArgs k base :~: appendArgs (dummyPrefix k) base
dummyArgsAsAppend Zero _ = Refl
dummyArgsAsAppend (Succ k) base = case dummyArgsAsAppend k base of Refl -> Refl

lenDummyPrefix :: foreach (k :: Nat) -> lenArgs (dummyPrefix k) :~: k
lenDummyPrefix Zero = Refl
lenDummyPrefix (Succ k) = case lenDummyPrefix k of Refl -> Refl

-- | Extract the kinding derivation for @closeCoInftyTy tgt@ from 'CloseCoTargetOk'.
closeCoTargetInfKind :: CloseCoTargetOk sig g tgt -> HasKind sig g (closeCoInftyTy tgt) KType
closeCoTargetInfKind (CCTOkCon _ _ _ kInf _ _) = kInf
closeCoTargetInfKind (CCTOkDelay kmf kfn) = KDelayed kmf KSizeInfty kfn
closeCoTargetInfKind (CCTOkArr kmf kmp ka rest) = kArrLifted kmf kmp ka (closeCoTargetInfKind rest)

-- | Build 'SlotsOk' for a 'CCCConsFields' constructor under 'SCloseCoCon'.
closeCoFieldsSlotsSound ::
    foreach (sig :: Sig) (g :: List Entry) (k :: Nat) (pre :: List Ty) (post :: List Ty) (slots :: List Slot) (plan :: List CloseCoSlot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (preFin :: List Arg) (preInf :: List Arg) ->
    lenArgs preFin :~: k ->
    lenArgs preInf :~: k ->
    CloseCoSlotsOk sig g k (lenTys post) pre post slots plan ->
    SlotsOk
        sig
        (EType (KVal TSize) : g)
        slots
        xs
        kos
        es
        (appendArgs preFin (tyArgs (revTys (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post))))) ->
    SlotsOk
        sig
        g
        slots
        (pushCloseCoXs plan (slotOrder slots) xs)
        (pushCloseCoKos plan (slotOrder slots) kos)
        (pushCloseCoEs plan (slotOrder slots) es)
        (appendArgs preInf (tyArgs (revTys (appendTys pre (TSizeInfty : post)))))
closeCoFieldsSlotsSound _ _ _ _ _ [] [] [] [] [] _ _ _ _ CCSNil SlotsNil = SlotsNil
closeCoFieldsSlotsSound sig g k pre post (SPrimField _ : slots) (CCSlotFresh : plan) xs kos (e : es) preFin preInf lenF lenI (CCSPrim rest) (SlotsPrim de sRest) =
    let de' = tySubst sig Zero (EType (kVal TSize) : g) g (RANom (CoRefl unitBody)) (unreflect TSize0) e (SZ (Is (EType (kVal TSize))) (HitType (Is TSize0) KSize0)) de
     in SlotsPrim de' (closeCoFieldsSlotsSound sig g k pre post slots plan xs kos es preFin preInf lenF lenI rest sRest)
closeCoFieldsSlotsSound sig g k pre post (SField _ f : slots) (CCSlotFresh : plan) xs kos (e : es) preFin preInf lenF lenI (CCSFieldFresh _ fbF _ frF rest) (SlotsField kf de sRest) =
    let baseFin = tyArgs (revTys (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post)))
        base0 = tyArgs (revTys (appendTys pre (TSizeFin TSize0 : post)))
        baseInf = tyArgs (revTys (appendTys pre (TSizeInfty : post)))
        kf0 = kindSubst sig Zero (ETypeR TSize : relCtx g) (relCtx g) (RANom (CoRefl unitBody)) (unreflect TSize0) (substParamsD Zero (appendArgs preFin baseFin) f) (SZ (Is (ETypeR TSize)) (HitTypeR (Is TSize0) KSize0 (toIrrel TySize0))) kf
        de0 = tySubst sig Zero (EType (kVal TSize) : g) g (RANom (CoRefl unitBody)) (unreflect TSize0) e (SZ (Is (EType (kVal TSize))) (HitType (Is TSize0) KSize0)) de
        e0 = substE Zero (typeRepl TSize0) e
        preFin0 = substArgs Zero (typeRepl TSize0) preFin
     in case substParamsDUTy Zero Zero (RANom (CoRefl unitBody)) (unreflect TSize0) Refl (appendArgs preFin baseFin) f of
            Refl -> case substArgsAppend Zero (typeRepl TSize0) preFin baseFin of
                Refl -> case substBaseFinTo0 pre post of
                    Refl -> case lenArgsSubst Zero (typeRepl TSize0) preFin of
                        Refl -> case freshBelowEqDirect k preFin0 preInf base0 f (case lenF of Refl -> Refl) lenI fbF of
                            Refl -> case freshEnvDiffTy (addNat k (lenTys post)) (appendArgs preInf base0) (appendArgs preInf baseInf) frF (envDiffUnderPre preInf pre post (TSizeFin TSize0) TSizeInfty lenI) of
                                Refl ->
                                    SlotsField
                                        kf0
                                        de0
                                        (closeCoFieldsSlotsSound sig g (Succ k) pre post slots plan xs kos es (ArgTy (reflect e) : preFin) (ArgTy (reflect e0) : preInf) (case lenF of Refl -> Refl) (case lenI of Refl -> Refl) rest sRest)
closeCoFieldsSlotsSound sig g k pre post (SField _ f : slots) (CCSlotClose tgt : plan) xs kos (e : es) preFin preInf lenF lenI (CCSFieldClose _ fbF _ dok eqB eqI rest) (SlotsField _ de sRest) =
    let baseFin = tyArgs (revTys (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post)))
        baseInf = tyArgs (revTys (appendTys pre (TSizeInfty : post)))
     in case dummyArgsAsAppend k baseFin of
            Refl -> case dummyArgsAsAppend k baseInf of
                Refl -> case freshBelowEqDirect k preFin (dummyPrefix k) baseFin f lenF (lenDummyPrefix k) fbF of
                    Refl -> case freshBelowEqDirect k preInf (dummyPrefix k) baseInf f lenI (lenDummyPrefix k) fbF of
                        Refl -> case eqB of
                            Refl -> case eqI of
                                Refl ->
                                    let de' = TyCloseCo dok de
                                        kfInf = relWkKind g (closeCoTargetInfKind dok)
                                     in SlotsField
                                            kfInf
                                            de'
                                            (closeCoFieldsSlotsSound sig g (Succ k) pre post slots plan xs kos es (ArgTy (reflect e) : preFin) (ArgTy (reflect (ECloseCo tgt e)) : preInf) (case lenF of Refl -> Refl) (case lenI of Refl -> Refl) rest sRest)

substArgsAppend :: foreach (c :: Nat) (s :: Repl) (xs :: List Arg) (ys :: List Arg) -> substArgs c s (appendArgs xs ys) :~: appendArgs (substArgs c s xs) (substArgs c s ys)
substArgsAppend _ _ [] _ = Refl
substArgsAppend c s (_ : xs) ys = case substArgsAppend c s xs ys of Refl -> Refl

lenArgsSubst :: foreach (c :: Nat) (s :: Repl) (xs :: List Arg) -> lenArgs (substArgs c s xs) :~: lenArgs xs
lenArgsSubst _ _ [] = Refl
lenArgsSubst c s (_ : xs) = case lenArgsSubst c s xs of Refl -> Refl

substBaseFinTo0 ::
    foreach (pre :: List Ty) (post :: List Ty) ->
    substArgs Zero (typeRepl TSize0) (tyArgs (revTys (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post))))
        :~: tyArgs (revTys (appendTys pre (TSizeFin TSize0 : post)))
substBaseFinTo0 pre post =
    case substTyArgs Zero (typeRepl TSize0) (revTys (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post))) of
        Refl -> case substRevTys Zero (typeRepl TSize0) (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post)) of
            Refl -> case substAppendTys Zero (typeRepl TSize0) (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post) of
                Refl -> case substShiftTys Zero (typeRepl TSize0) pre of
                    Refl -> case substShiftTys Zero (typeRepl TSize0) post of Refl -> Refl

envDiffUnderPre ::
    foreach (preInf :: List Arg) (pre :: List Ty) (post :: List Ty) (i :: Ty) (j :: Ty) ->
    lenArgs preInf :~: k ->
    EnvDiffAt
        (addNat k (lenTys post))
        (ArgTy i)
        (ArgTy j)
        (appendArgs preInf (tyArgs (revTys (appendTys pre (i : post)))))
        (appendArgs preInf (tyArgs (revTys (appendTys pre (j : post)))))
envDiffUnderPre [] pre post i j Refl = envDiffConParams pre post i j
envDiffUnderPre (_ : preInf) pre post i j Refl = EDThere (envDiffUnderPre preInf pre post i j Refl)

-- | Extract the size and function kind derivations of a 'DelayValue'.
type DelayKinds :: Sig -> List Entry -> SizeSort -> Ty -> Ty -> Ty -> Type
data DelayKinds sig g s mf i f where
    DelayKinds :: HasKind sig g i (sizeSortKind s) -> HasKind sig g f (KFun mf (KVal TSize) KType) -> DelayKinds sig g s mf i f

delayValueKinds ::
    DelayValue sig g v ->
    HasType sig g v (TDelayed s mf i f) ->
    DelayKinds sig g s mf i f
delayValueKinds DVDelay (TyDelay _ ki kf _) = DelayKinds ki kf
delayValueKinds (DVCoerceDelay _) (TyCoerceSize _ (SSubDelay _ _ _ kk _ kh _ _)) = DelayKinds kk kh
delayValueKinds (DVCloseCoDelay _) (TyCloseCo (CCTOkDelay _ kf) _) = DelayKinds KSizeInfty kf

-- | Apply an unboxed-tuple case arm to its element expressions.
applyUTupleArgs ::
    forall hr.
    foreach (sig :: Sig) (g :: List Entry) (rs :: List Ty) (ts :: List Ty) (es :: List Expr) (arm :: Expr) (r :: Ty) ->
    RuntimeType sig g hr r ->
    HasType sig g arm (utupleAltTy rs ts hr r) ->
    UTupleExprsOk sig g rs ts es ->
    HasType sig g (applyArgs arm es) r
applyUTupleArgs _ _ [] [] [] _ _ _ darm UTupleNil = darm
applyUTupleArgs sig g (_ : rs) (_ : ts) (e : es) arm r kr darm (UTupleCons _ _ de rest) =
    applyUTupleArgs sig g rs ts es (EApp arm e) r kr (TyApp darm de) rest

-- | Apply an unboxed-tuple case arm to representationally cast element expressions.
applyUTupleArgsCast ::
    forall rs1All ts1All rs2All ts2All hr.
    foreach (sig :: Sig) (g :: List Entry) (i :: Nat) (rco :: RCo) (rs1 :: List Ty) (ts1 :: List Ty) (es :: List Expr) (rs2 :: List Ty) (ts2 :: List Ty) (arm :: Expr) (r :: Ty) ->
    RuntimeType sig g hr r ->
    RCoHas sig g rco (TUnboxedTuple rs1All ts1All) (TUnboxedTuple rs2All ts2All) ->
    SuffixLookup ts1All i ts1 ->
    SuffixLookup ts2All i ts2 ->
    SameLenTys ts1 ts2 ->
    UTupleExprsOk sig g rs1 ts1 es ->
    KUTupleTys sig g rs2 ts2 ->
    HasType sig g arm (utupleAltTy rs2 ts2 hr r) ->
    HasType sig g (applyArgs arm (castUTupleElems i rco es)) r
applyUTupleArgsCast _ _ _ _ [] [] [] [] [] _ _ _ _ SLNil SLNil SLTNil UTupleNil KUTupleTysNil darm = darm
applyUTupleArgsCast sig g i rco (_ : rs1) (_ : ts1) (e : es) (_ : rs2) (_ : ts2) arm r kr drco (SLCons l1 sl1) (SLCons l2 sl2) (SLTCons slt) (UTupleCons _ _ de restEs) (KUTupleTysCons kr2 kt2 restK2) darm =
    let de' = TyCastR de (RCUTupleElem drco l1 l2) (RuntimeType kr2 kt2)
     in applyUTupleArgsCast @rs1All @ts1All @rs2All @ts2All sig g (Succ i) rco rs1 ts1 es rs2 ts2 (EApp arm (ECastR e (RCoUTupleElem i rco))) r kr drco sl1 sl2 slt restEs restK2 (TyApp darm de')

-- | Selected alternative of an unboxed-sum match with its target type lookup and kinding.
type USumAltHitByArm :: Sig -> List Entry -> List Ty -> Ty -> Ty -> Nat -> Expr -> Type
data USumAltHitByArm sig g ts hr r i arm where
    MkUSumAltHitByArm ::
        Lookup ts i t ->
        HasKind sig g rep (KVal TRuntimeRep) ->
        HasKind sig g t (KTy KClassSort (TTypeHead SortType rep)) ->
        HasType sig g arm (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TTypeHead SortType rep) hr t r) ->
        USumAltHitByArm sig g ts hr r i arm

-- | Look up the typed arm and target branch type of an unboxed-sum match.
usumAltAt ::
    USumAltsOk sig g rs ts hr r arms ->
    KUTupleTys sig g rs ts ->
    Lookup arms i arm ->
    USumAltHitByArm sig g ts hr r i arm
usumAltAt USumAltsNil KUTupleTysNil l = case l of {}
usumAltAt (USumAltsCons darm _) (KUTupleTysCons kr kt _) LHere = MkUSumAltHitByArm LHere kr kt darm
usumAltAt (USumAltsCons _ restA) (KUTupleTysCons _ _ restK) (LThere la) = case usumAltAt restA restK la of
    MkUSumAltHitByArm lt kr kt darm -> MkUSumAltHitByArm (LThere lt) kr kt darm

-- | Preservation (Pico Theorem C.46): a contextual step keeps the type of an expression in every context @g@.
preserveOpen ::
    forall a e'.
    foreach (sig :: Sig) (g :: List Entry) ->
    WfSig sig ->
    foreach (e :: Expr) ->
    HasType sig g e a ->
    Step sig g e e' ->
    HasType sig g e' a
preserveOpen sig g ws (ECon _ _ _ _ _ _ es) (TyCon ld lc ka ok) (SConField field) = case conVal sig ld lc of
    Is (MkCon slots) -> TyCon ld lc ka (preserveFields sig g ws slots es ok field)
preserveOpen sig g _ (EApp (ELam _ _ a body) e) (TyApp (TyLam _ _ _ db fr _) de) SBeta =
    case freshIndepTy @(termRepl e) @('Repl unitBody (RANom (CoRefl unitBody)) (ETy unitBody)) fr of
        Refl -> tySubst sig Zero (ETerm a : g) g (RANom (CoRefl unitBody)) e body (SZ (Is (ETerm a)) (HitTerm (Is e) de)) db
preserveOpen _ _ _ (EApp (ELam _ _ _ _) _) (TyAppR df _) SBeta = case df of {}
preserveOpen sig g _ (EApp (ELamR tm vis mp a body) e) (TyAppR (TyLamR _ _ _ db) de) SBetaR =
    case typeOfD sig (ERet a : g) body db of
        Is b -> case retFunView tm vis mp a b of
            KeptRetained -> tySubst sig Zero (ERet a : g) g (RANom (CoRefl unitBody)) e body (SZ (Is (ERet a)) (HitRet (Is e) de)) db
preserveOpen sig g _ (EApp (ELamR tm vis mp a body) e) (TyApp (TyLamR _ _ _ db) de) SBetaR =
    case typeOfD sig (ERet a : g) body db of
        Is b -> case retFunView tm vis mp a b of
            RequiredUnused fresh -> case freshIndepTy @(termRepl e) @('Repl unitBody (RANom (CoRefl unitBody)) (ETy unitBody)) fresh of
                Refl -> tySubst sig Zero (ERet a : g) g (RANom (CoRefl unitBody)) e body (SZ (Is (ERet a)) (HitRet (Is e) de)) db
preserveOpen sig g _ (EApp (ECastR (ELam _ _ _ _) rco) e) (TyApp (TyCastR df@(TyLam _ icr ka _ _ _) dc (RuntimeType _ kf@KArr{})) de) SPushRApp =
    pushOrdinary sig g rco e OrdinaryFun (RuntimeType (isConcreteRepKind icr) ka) df dc kf de
preserveOpen sig g _ (EApp (ECastR (ELam _ _ _ _) rco) e) (TyAppR (TyCastR df@(TyLam _ icr ka _ _ _) dc (RuntimeType _ kf@KPi{})) de) SPushRApp =
    pushRetained sig g rco e OrdinaryFun (RuntimeType (isConcreteRepKind icr) ka) df dc kf de
preserveOpen sig g _ (EApp (ECastR (ELamR tm vis mp a body) rco) e) (TyApp (TyCastR df@(TyLamR _ ka _ db) dc (RuntimeType _ kf@KArr{})) de) SPushRAppR =
    case typeOfD sig (ERet a : g) body db of
        Is b -> pushOrdinary sig g rco e (retFunction tm vis mp a b) (liftedResult ka) df dc kf de
preserveOpen sig g _ (EApp (ECastR (ELamR tm vis mp a body) rco) e) (TyAppR (TyCastR df@(TyLamR _ ka _ db) dc (RuntimeType _ kf@KPi{})) de) SPushRAppR =
    case typeOfD sig (ERet a : g) body db of
        Is b -> pushRetained sig g rco e (retFunction tm vis mp a b) (liftedResult ka) df dc kf de
preserveOpen sig g _ (EApp (ECastR (ESubMult _ _) rco) e) (TyApp (TyCastR df@(TySubMult _ dsc) dc (RuntimeType _ kf@KArr{})) de) (SPushRAppSM fsm _) = case fsm of
    FSMOne -> case dsc of SMOne _ _ rta _ -> pushOrdinary sig g rco e OrdinaryFun rta df dc kf de
    FSMArr -> case dsc of SMArr _ _ _ rta _ _ _ _ -> pushOrdinary sig g rco e OrdinaryFun rta df dc kf de
    FSMPi -> case dsc of SMPi _ _ _ ka _ _ _ -> pushOrdinary sig g rco e RetainedFun (liftedResult ka) df dc kf de
preserveOpen sig g _ (EApp (ECastR (ESubMult _ _) rco) e) (TyAppR (TyCastR df@(TySubMult _ dsc) dc (RuntimeType _ kf@KPi{})) de) (SPushRAppSM fsm _) = case fsm of
    FSMOne -> case dsc of SMOne _ _ rta _ -> pushRetained sig g rco e OrdinaryFun rta df dc kf de
    FSMArr -> case dsc of SMArr _ _ _ rta _ _ _ _ -> pushRetained sig g rco e OrdinaryFun rta df dc kf de
    FSMPi -> case dsc of SMPi _ _ _ ka _ _ _ -> pushRetained sig g rco e RetainedFun (liftedResult ka) df dc kf de
preserveOpen sig g _ (EApp (ECastR (ECoerceSize _ (SubFun _ _ _ _ _)) rco) e) (TyApp (TyCastR df@(TyCoerceSize _ (SSubFun _ _ _ ka _ _ _ _)) dc (RuntimeType _ kf@KArr{})) de) (SPushRAppCS _) =
    pushOrdinary sig g rco e OrdinaryFun (liftedResult ka) df dc kf de
preserveOpen sig g _ (EApp (ECastR (ECoerceSize _ (SubFun _ _ _ _ _)) rco) e) (TyAppR (TyCastR df@(TyCoerceSize _ (SSubFun _ _ _ ka _ _ _ _)) dc (RuntimeType _ kf@KPi{})) de) (SPushRAppCS _) =
    pushRetained sig g rco e OrdinaryFun (liftedResult ka) df dc kf de
preserveOpen sig g _ (EApp (ECastR (ECloseCo (CCTArr _ _ _ _ _) _) rco) e) (TyApp (TyCastR df@(TyCloseCo (CCTOkArr _ _ ka _) _) dc (RuntimeType _ kf@KArr{})) de) (SPushRAppCloseCo _) =
    pushOrdinary sig g rco e OrdinaryFun (liftedResult ka) df dc kf de
preserveOpen sig g _ (EApp (ECastR (ECloseCo (CCTArr _ _ _ _ _) _) rco) e) (TyAppR (TyCastR df@(TyCloseCo (CCTOkArr _ _ ka _) _) dc (RuntimeType _ kf@KPi{})) de) (SPushRAppCloseCo _) =
    pushRetained sig g rco e OrdinaryFun (liftedResult ka) df dc kf de
preserveOpen sig g _ (EApp (ECloseCo (CCTArr _ _ _ _ _) _) arg) (TyApp (TyCloseCo (CCTOkArr _ _ _ dok) dv) de) (SAppCloseCo _) =
    TyCloseCo dok (TyApp dv (tyWk @(EType (KVal TSize)) sig Zero g arg InsZ de))
preserveOpen _ _ _ (EApp (ECloseCo (CCTArr _ _ _ _ _) _) _) (TyAppR df _) (SAppCloseCo _) = case df of {}
preserveOpen _ _ _ (EApp (ECoerceSize _ (SubFun _ _ _ _ _)) _) (TyApp (TyCoerceSize dv (SSubFun _ _ _ _ _ _ d1 d2)) de) (SCoerceSizeAppFun _) =
    TyCoerceSize (TyApp dv (TyCoerceSize de d1)) d2
preserveOpen _ _ _ (EApp (ECoerceSize _ (SubFun _ _ _ _ _)) _) (TyAppR (TyCoerceSize _ dsc) _) (SCoerceSizeAppFun _) = case dsc of {}
preserveOpen _ _ _ (EApp (ESubMult _ (SMCoOne _ _ _ _ _ _ _)) _) (TyApp (TySubMult dv (SMOne _ _ _ _)) de) (SSubMultAppOne _) = TyApp dv de
preserveOpen _ _ _ (EApp (ESubMult _ (SMCoOne _ _ _ _ _ _ _)) _) (TyAppR (TySubMult _ dsc) _) (SSubMultAppOne _) = case dsc of {}
preserveOpen _ _ _ (EApp (ESubMult _ (SMCoArr _ _ _ _ _ _ _)) _) (TyApp (TySubMult dv (SMArr _ _ _ _ _ _ d1 d2)) de) (SSubMultAppArr _) =
    TySubMult (TyApp dv (TySubMult de d1)) d2
preserveOpen _ _ _ (EApp (ESubMult _ (SMCoArr _ _ _ _ _ _ _)) _) (TyAppR (TySubMult _ dsc) _) (SSubMultAppArr _) = case dsc of {}
preserveOpen sig g _ (EApp (ESubMult _ (SMCoPi _ _ _ a sc)) e) (TyAppR (TySubMult dv (SMPi _ _ _ _ _ _ dsc)) de) (SSubMultAppPi _) =
    TySubMult (TyAppR dv de) (subMultSubst sig Zero (ERet a : g) g (RANom (CoRefl unitBody)) e sc (SZ (Is (ERet a)) (HitRet (Is e) de)) dsc)
preserveOpen _ _ _ (EApp (ESubMult _ (SMCoPi _ _ _ _ _)) _) (TyApp (TySubMult _ dsc) _) (SSubMultAppPi _) = case dsc of {}
preserveOpen sig g ws (EApp f _) (TyApp df de) (SAppL st) = TyApp (preserveOpen sig g ws f df st) de
preserveOpen sig g ws (EApp f _) (TyAppR df de) (SAppL st) = TyAppR (preserveOpen sig g ws f df st) de
preserveOpen sig g _ (ETApp (ETLam _ k body) t) (TyTApp (TyTLam _ _ db) kt) STBeta =
    tySubst sig Zero (EType k : g) g (RANom (CoRefl unitBody)) (unreflect t) body (SZ (Is (EType k)) (HitType (Is t) kt)) db
preserveOpen sig g _ (ETApp (ESubMult _ (SMCoAll _ _ k sc)) t) (TyTApp (TySubMult dv (SMAll _ _ _ _ dsc)) kt) (SSubMultTApp _) =
    TySubMult (TyTApp dv kt) (subMultSubst sig Zero (EType k : g) g (RANom (CoRefl unitBody)) (unreflect t) sc (SZ (Is (EType k)) (HitType (Is t) kt)) dsc)
preserveOpen sig g _ (ETApp (ECastR (ETLam _ (KTy (KClassVal _) _) _) rco) t) (TyTApp (TyCastR (TyTLam (WfKTy kr1 ka1) kb db) drco (RuntimeType _ (KAll _ _ kb2))) kt) (SPushRTAppK drcoStep) =
    case rcoUnique drco drcoStep of
        Eq2 Refl Refl -> case rcoEnds sig g rco drco of
            Is2 _ u2 -> case allParts (Is u2) of
                AllParts _ k2 b2 -> case k2 of
                    KTy (KClassVal _) _ ->
                        let rt1 = RuntimeType (relWkKind g kr1) (relWkKind g ka1)
                            kCast = KTm (TyCast (unreflectTyping g t kt) (CSym (CKindDom (KCAllDom (relWkRCo g drco)))) rt1) rt1 Refl
                         in TyCastR
                                (TyTApp (TyTLam (WfKTy kr1 ka1) kb db) kCast)
                                (RCInstK drco kt)
                                (liftedResult (kindSubst sig Zero (EType k2 : g) g (RANom (CoRefl unitBody)) (unreflect t) b2 (SZ (Is (EType k2)) (HitType (Is t) kt)) kb2))
preserveOpen sig g _ (ETApp (ECastR (ETLam _ _ _) rco) t) (TyTApp (TyCastR (TyTLam wk kb db) drco (RuntimeType _ (KAll _ _ kb2))) kt) (SPushRTAppArr shk drcoStep) =
    case rcoUnique drco drcoStep of
        Eq2 Refl Refl -> case rcoEnds sig g rco drco of
            Is2 _ u2 -> case allParts (Is u2) of
                AllParts _ k2 b2 ->
                    let kCast = KCast (symSameHigherKind shk) kt (KCSym (KCAllDom drco))
                     in TyCastR
                            (TyTApp (TyTLam wk kb db) kCast)
                            (RCInstArr shk drco kt)
                            (liftedResult (kindSubst sig Zero (EType k2 : g) g (RANom (CoRefl unitBody)) (unreflect t) b2 (SZ (Is (EType k2)) (HitType (Is t) kt)) kb2))
preserveOpen sig g _ (ETApp (ECastR (ESubMult _ (SMCoAll _ _ (KTy (KClassVal _) _) _)) rco) t) (TyTApp (TyCastR dv@(TySubMult _ (SMAll _ (WfKTy kr1 ka1) _ _ _)) drco (RuntimeType _ (KAll _ _ kb2))) kt) (SPushRTAppKSM _ drcoStep) =
    case rcoUnique drco drcoStep of
        Eq2 Refl Refl -> case rcoEnds sig g rco drco of
            Is2 _ u2 -> case allParts (Is u2) of
                AllParts _ k2 b2 -> case k2 of
                    KTy (KClassVal _) _ ->
                        let rt1 = RuntimeType (relWkKind g kr1) (relWkKind g ka1)
                            kCast = KTm (TyCast (unreflectTyping g t kt) (CSym (CKindDom (KCAllDom (relWkRCo g drco)))) rt1) rt1 Refl
                         in TyCastR
                                (TyTApp dv kCast)
                                (RCInstK drco kt)
                                (liftedResult (kindSubst sig Zero (EType k2 : g) g (RANom (CoRefl unitBody)) (unreflect t) b2 (SZ (Is (EType k2)) (HitType (Is t) kt)) kb2))
preserveOpen sig g _ (ETApp (ECastR (ESubMult _ (SMCoAll _ _ _ _)) rco) t) (TyTApp (TyCastR dv@(TySubMult _ (SMAll _ _ _ _ _)) drco (RuntimeType _ (KAll _ _ kb2))) kt) (SPushRTAppArrSM _ shk drcoStep) =
    case rcoUnique drco drcoStep of
        Eq2 Refl Refl -> case rcoEnds sig g rco drco of
            Is2 _ u2 -> case allParts (Is u2) of
                AllParts _ k2 b2 ->
                    let kCast = KCast (symSameHigherKind shk) kt (KCSym (KCAllDom drco))
                     in TyCastR
                            (TyTApp dv kCast)
                            (RCInstArr shk drco kt)
                            (liftedResult (kindSubst sig Zero (EType k2 : g) g (RANom (CoRefl unitBody)) (unreflect t) b2 (SZ (Is (EType k2)) (HitType (Is t) kt)) kb2))
preserveOpen sig g ws (ETApp e _) (TyTApp de kt) (STAppL st) = TyTApp (preserveOpen sig g ws e de st) kt
preserveOpen sig g _ (ECoApp (ECoLam t1 t2 body) co) (TyCoApp (TyCoLam _ _ _ _ _ db) dco) SCoBeta =
    tySubst
        sig
        Zero
        (ECoer t1 t2 : g)
        g
        (RANom co)
        (ETy unitBody)
        body
        (SZ (Is (ECoer t1 t2)) (HitCoer (Is co) dco))
        db
preserveOpen sig g _ (ECoAppR (ECoLamR t1 t2 body) co) (TyCoAppR (TyCoLamR _ _ _ db) dco) SCoBetaR =
    tySubst
        sig
        Zero
        (ECoerR t1 t2 : g)
        g
        (RARep co)
        (ETy unitBody)
        body
        (SZ (Is (ECoerR t1 t2)) (HitRep (Is co) dco))
        db
preserveOpen sig g _ (ECoApp (ECastR (ECoLam _ _ _) rco) co) (TyCoApp (TyCastR (TyCoLam wrk1 wrk2 k1 k2 kb db) drco (RuntimeType _ (KCoArr _ _ _ _ kb2))) dco) SPushRCoApp =
    case rcoEnds sig g rco drco of
        Is2 _ u2 -> case coArrParts (Is u2) of
            CoArrParts v1 v2 b2 ->
                TyCastR
                    (TyCoApp (TyCoLam wrk1 wrk2 k1 k2 kb db) (CTrans (CCoArrL drco) (CTrans dco (CSym (CCoArrR drco)))))
                    (RCCoInst drco dco)
                    (liftedResult (kindSubst sig Zero (ECoer v1 v2 : g) g (RANom co) (ETy unitBody) b2 (SZ (Is (ECoer v1 v2)) (HitCoer (Is co) dco)) kb2))
preserveOpen sig g _ (ECoAppR (ECastR (ECoLamR _ _ _) rco) co) (TyCoAppR (TyCastR (TyCoLamR k1 k2 kb db) drco (RuntimeType _ (KCoArrR _ _ kb2))) dco) SPushRCoAppR =
    case rcoEnds sig g rco drco of
        Is2 _ u2 -> case rcoArrParts (Is u2) of
            RCoArrParts v1 v2 b2 ->
                TyCastR
                    (TyCoAppR (TyCoLamR k1 k2 kb db) (RCTrans (RCCoArrLR drco) (RCTrans dco (RCSym (RCCoArrRR drco)))))
                    (RCCoInstR drco dco)
                    (liftedResult (kindSubst sig Zero (ECoerR v1 v2 : g) g (RARep co) (ETy unitBody) b2 (SZ (Is (ECoerR v1 v2)) (HitRep (Is co) dco)) kb2))
preserveOpen sig g ws (ECoApp f _) (TyCoApp df dco) (SCoAppL st) = TyCoApp (preserveOpen sig g ws f df st) dco
preserveOpen sig g ws (ECoAppR f _) (TyCoAppR df dco) (SCoAppLR st) = TyCoAppR (preserveOpen sig g ws f df st) dco
preserveOpen _ _ _ (ESubMult _ _) (TySubMult de SMRefl) SSubMultRefl = de
preserveOpen _ _ _ (ESubMult _ _) (TySubMult de (SMTrans d1 d2)) SSubMultTrans = TySubMult (TySubMult de d1) d2
preserveOpen sig g ws (ESubMult e _) (TySubMult de dsc) (SSubMultCong _ st) = TySubMult (preserveOpen sig g ws e de st) dsc
preserveOpen sig g ws (ECast e _) (TyCast de dco rt) (SCastCong _ st) = TyCast (preserveOpen sig g ws e de st) dco rt
preserveOpen _ _ _ (ECast _ _) (TyCast dv dco rt) SCastMatch = TyCastR dv (RCSub dco) rt
preserveOpen _ _ _ (ECast _ _) (TyCast dv dco rt) SCastMultOne = TyCastR dv (RCSub dco) rt
preserveOpen _ _ _ (ECast _ _) (TyCast dv dco rt) SCastMultMany = TyCastR dv (RCSub dco) rt
preserveOpen _ _ _ (ECast _ _) (TyCast dv dco rt) SCastMultMul = TyCastR dv (RCSub dco) rt
preserveOpen _ _ _ (ECast _ _) (TyCast dv dco rt) SCastSize0 = TyCastR dv (RCSub dco) rt
preserveOpen _ _ _ (ECast _ _) (TyCast dv dco rt) SCastSizeUp = TyCastR dv (RCSub dco) rt
preserveOpen _ _ _ (ECast _ _) (TyCast dv dco rt) SCastSizeMax = TyCastR dv (RCSub dco) rt
preserveOpen _ _ _ (ECast _ _) (TyCast dv dco rt) SCastSizeFin = TyCastR dv (RCSub dco) rt
preserveOpen _ _ _ (ECast _ _) (TyCast dv dco rt) SCastSizeInfty = TyCastR dv (RCSub dco) rt
preserveOpen _ _ _ (ECast _ _) (TyCast dv dco rt) SCastSolo = TyCastR dv (RCSub dco) rt
preserveOpen _ _ _ (ECast _ _) (TyCast dv dco rt) SCastUTuple = TyCastR dv (RCSub dco) rt
preserveOpen _ _ _ (ECast _ _) (TyCast dv dco rt) SCastUSum = TyCastR dv (RCSub dco) rt
preserveOpen _ _ _ (ECast _ _) (TyCast dv dco rt) SCastLit = TyCastR dv (RCSub dco) rt
preserveOpen _ _ _ (ECast _ _) (TyCast dv dco rt) (SCastLam _) = TyCastR dv (RCSub dco) rt
preserveOpen _ _ _ (ECast _ _) (TyCast dv dco rt) (SCastPack _) = TyCastR dv (RCSub dco) rt
preserveOpen _ _ _ (ECast _ _) (TyCast dv dco rt) (SCastSubMult _ _) = TyCastR dv (RCSub dco) rt
preserveOpen _ _ _ (ECast _ _) (TyCast dv dco rt) SCastDelay = TyCastR dv (RCSub dco) rt
preserveOpen _ _ _ (ECast _ _) (TyCast dv dco rt) (SCastCoerceSize _ _) = TyCastR dv (RCSub dco) rt
preserveOpen _ _ _ (ECast _ _) (TyCast dv dco rt) (SCastCloseCo _ _) = TyCastR dv (RCSub dco) rt
preserveOpen _ _ _ (ECast _ _) (TyCast dv dco rt) (SCastCon _ _ _) = TyCastR dv (RCSub dco) rt
preserveOpen _ _ _ (ECast (ECast _ _) _) (TyCast (TyCast dv dc1 _) dc2 rt) SCastTrans = TyCast dv (CTrans dc1 dc2) rt
preserveOpen _ _ _ (ECast (ECastR _ _) _) (TyCast (TyCastR dv drco _) dco rt) SCastNomR = TyCastR dv (RCTrans drco (RCSub dco)) rt
preserveOpen sig g _ (EUnpack _ schema@(TExists _ k b) p r body) (TyUnpack _ trk ks dp db) (SUnpack _) =
    openVisible sig g k b (THidden p) (EPrivateField schema p p) body r (KHidden trk (relWk g dp)) (TyPrivateField trk ks dp dp StarRefl) db
preserveOpen sig g ws (EPrivateField _ _ cur) (TyPrivateField trk ks dp dq tr) (SSuspendScrut st) =
    TyPrivateField trk ks dp (preserveOpen sig g ws cur dq st) (starTrans tr (starSingle st))
preserveOpen sig g _ (EPrivateField (TExists _ k b) orig _) (TyPrivateField trk (KExists _ kb) dp dq@(TyPack _ kw de) tr) (SSuspendPack _ v) =
    let token = THidden orig
        kr = kindSubst sig Zero (EType k : g) g (RANom (CoRefl unitBody)) (unreflect token) b (SZ (Is (EType k)) (HitType (Is token) (KHidden trk (relWk g dp)))) kb
     in TyCastR de (RCReplay trk (BareWitness v) (toIrrel dp) (toIrrel dq) kw tr) (liftedResult kr)
preserveOpen sig g _ (EPrivateField (TExists _ k b) orig (ECastR (EPack (TExists f k1 b1) w e) gamma)) (TyPrivateField trk target@(KExists _ kb) dp dq@(TyCastR src@TyPack{} dc _) tr) (SSuspendCast _ v tags) =
    let token = THidden orig
        kr = kindSubst sig Zero (EType k : g) g (RANom (CoRefl unitBody)) (unreflect token) b (SZ (Is (EType k)) (HitType (Is token) (KHidden trk (relWk g dp)))) kb
     in case pushedPackageTypingOpen sig g f k1 b1 k b w e gamma v tags src target dc of
            (kw, de) -> TyCastR de (RCReplay trk (CastWitness v tags) (toIrrel dp) (toIrrel dq) kw tr) (liftedResult kr)
preserveOpen sig g ws (EObservedCase _ _ p _ _) (TyObservedCase d ts ks orig dp tr l ka kr da) (SObservedScrut st) =
    TyObservedCase d ts ks orig (preserveOpen sig g ws p dp st) (starTrans tr (starSingle st)) l ka kr da
preserveOpen sig g _ (EObservedCase schema@(TExists _ k _) orig cur@(EPack _ w e) r arms) (TyObservedCase (Is d) (Is ts) _ dorig dp@(TyPack _ kw df) tr l ka kr@(RuntimeType _ hkr) da) (SObservedPack v) =
    case algKinds sig l of
        Is kinds -> case consVal sig l of
            Is cs -> case kindOfD sig g r hkr of
                Is (KTy KClassSort hr) -> openObserved sig g k d ts kinds cs w e (EObservedField schema orig cur) hr r arms kw df (TyObservedField (BareWitness v) dorig dp tr) l ka kr da
preserveOpen sig g _ (EObservedCase schema@(TExists _ k2 b2) orig cur@(ECastR (EPack (TExists f k1 b1) w e) gamma) r arms) (TyObservedCase (Is d) (Is ts) target dorig dp@(TyCastR src@TyPack{} dc _) tr l ka kr@(RuntimeType _ hkr) da) (SObservedCast v tags) =
    case pushedParts f k1 b1 k2 b2 w e gamma of
        Is2 w2 e2 -> case pushedPackageTypingOpen sig g f k1 b1 k2 b2 w e gamma v tags src target dc of
            (kw, df) -> case algKinds sig l of
                Is kinds -> case consVal sig l of
                    Is cs -> case kindOfD sig g r hkr of
                        Is (KTy KClassSort hr) -> openObserved sig g k2 d ts kinds cs w2 e2 (EObservedField schema orig cur) hr r arms kw df (TyObservedField (CastWitness v tags) dorig dp tr) l ka kr da
preserveOpen sig g ws (EObservedField _ cur _) (TyObservedField obs dq dz tr) (SObservedFieldScrut st) =
    TyObservedField obs (preserveOpen sig g ws cur dq st) dz (remainingTrace st tr obs)
preserveOpen _ _ _ (EObservedField _ _ _) (TyObservedField obs dq _ tr) (SObservedFieldPack v) =
    case observedTerminal tr obs (VPack v) of Refl -> case obs of BareWitness _ -> case dq of TyPack _ _ df -> df
preserveOpen sig g _ (EObservedField (TExists _ k2 b2) (ECastR (EPack (TExists f k1 b1) w e) gamma) _) (TyObservedField obs dq _ tr) (SObservedFieldCast v tags) =
    case observedTerminal tr obs (VCastR (CRVPack v)) of
        Refl -> case obs of
            CastWitness _ _ -> case dq of
                TyCastR src@TyPack{} dc (RuntimeType _ target@KExists{}) -> case pushedPackageTypingOpen sig g f k1 b1 k2 b2 w e gamma v tags src target dc of (_, df) -> df
preserveOpen sig g ws (EUnpackNested _ p _ _) (TyUnpackNested d ts ks dp l ka kr da) (SNestedScrut st) = TyUnpackNested d ts ks (preserveOpen sig g ws p dp st) l ka kr da
preserveOpen sig g _ (EUnpackNested (TExists _ k1 (TExists h k2 _)) (EPack _ w e) r arms) (TyUnpackNested (Is d) (Is ts) (KExists _ ki) (TyPack _ kw de) l ka kr@(RuntimeType _ hkr) da) (SNestedPack _) =
    case algKinds sig l of
        Is kinds -> case consVal sig l of
            Is cs -> case kindOfD sig g r hkr of
                Is (KTy KClassSort hr) -> openNestedAtWitness sig g k1 h k2 d ts kinds cs w e hr r arms ki kw de l ka kr da
preserveOpen sig g _ (EUnpackNested (TExists _ k2 inner@(TExists h ki _)) (ECastR (EPack (TExists f k1 b1) w e) co) r arms) (TyUnpackNested (Is d) (Is ts) target@(KExists _ kd) (TyCastR dp@TyPack{} dc _) l ka kr@(RuntimeType _ hkr) da) (SNestedCast v tags) =
    case pushedParts f k1 b1 k2 inner w e co of
        Is2 w2 e2 -> case pushedPackageTypingOpen sig g f k1 b1 k2 inner w e co v tags dp target dc of
            (kw, de) -> case algKinds sig l of
                Is kinds -> case consVal sig l of
                    Is cs -> case kindOfD sig g r hkr of
                        Is (KTy KClassSort hr) -> openNestedAtWitness sig g k2 h ki d ts kinds cs w2 e2 hr r arms kd kw de l ka kr da
preserveOpen sig g ws (EUnpackCase _ p _ _) (TyUnpackCase d ts ks dp l ka kr da) (SOpenCaseScrut st) = TyUnpackCase d ts ks (preserveOpen sig g ws p dp st) l ka kr da
preserveOpen sig g _ (EUnpackCase (TExists _ k _) (EPack _ w e) r arms) (TyUnpackCase (Is d) (Is ts) _ (TyPack _ kw de) l ka kr@(RuntimeType _ hkr) da) (SOpenCasePack _) =
    case algKinds sig l of
        Is kinds -> case consVal sig l of
            Is cs -> case kindOfD sig g r hkr of
                Is (KTy KClassSort hr) -> openCaseAtWitness sig g k d ts kinds cs w e hr r arms kw de l ka kr da
preserveOpen sig g _ (EUnpackCase (TExists _ k2 b2) (ECastR (EPack (TExists f k1 b1) w e) co) r arms) (TyUnpackCase (Is d) (Is ts) target (TyCastR dp@TyPack{} dc _) l ka kr@(RuntimeType _ hkr) da) (SOpenCaseCast v tags) =
    case pushedParts f k1 b1 k2 b2 w e co of
        Is2 w2 e2 -> case pushedPackageTypingOpen sig g f k1 b1 k2 b2 w e co v tags dp target dc of
            (kw, de) -> case algKinds sig l of
                Is kinds -> case consVal sig l of
                    Is cs -> case kindOfD sig g r hkr of
                        Is (KTy KClassSort hr) -> openCaseAtWitness sig g k2 d ts kinds cs w2 e2 hr r arms kw de l ka kr da
preserveOpen sig g _ (EUnpackPack _ (TExists _ k schema) w payload body) (TyUnpackPack _ (Is r) (TyPack _ kw dp) db) SUnpackPack =
    openVisible sig g k schema w payload body r kw dp db
preserveOpen sig g ws (EPack _ _ payload) (TyPack kd kw dp) (SPackCong st) =
    TyPack kd kw (preserveOpen sig g ws payload dp st)
preserveOpen sig g ws (ECast (ECon d j ts _ xs kos es) co) (TyCast (TyCon l lc ka1 slotsOk) dco (RuntimeType _ kt)) (SPush ldStep lcStep _ dcoStep eq) =
    case lookupAlgUnique l ldStep of
        AlgEq Refl Refl -> case lookupUnique lc lcStep of
            Refl -> case coUnique dco dcoStep of
                Eq2 _ Refl -> case coEnds sig g co dco of
                    Is2 _ u2 -> case isConSpineVal (tConSpine u2) eq of
                        Is2 _ ts2 -> case tConSpineSound u2 eq of
                            Refl -> case splitAppKind (TCon d) ts2 kt of
                                SplitAppKind (KCon l') chain -> case l of
                                    LookupAlg ld alg -> case lookupUnique ld l' of
                                        Refl -> case algDeclParamsEq alg of
                                            Refl -> case kindsVal sig l of
                                                Is ks -> case conVal sig l lc of
                                                    Is con -> case con of
                                                        MkCon slots -> case wfConAt (wfAlgAt ws l) lc of
                                                            WfCon wf ->
                                                                let wfKs = wfKindsAt ws l
                                                                    ka2 = appChainToKArgs (TCon d) ts2 ks [] chain
                                                                    eok1 = kargsToEnvOk [] ks wfKs EnvNil ka1
                                                                    eok2 = kargsToEnvOk [] ks wfKs EnvNil ka2
                                                                    seed = CoRefl (substParams [] (conPushTy ks slots))
                                                                    seedKind = wkBottomKind sig g g [] [] (conPushTy ks slots) EnvNil (conPushTyImage sig [] ks slots wfKs wf) (conPushTyKind sig [] ks slots wfKs wf)
                                                                    c0 = kpushParams ks co seed Zero
                                                                 in case substParamsEqIterTy [] (conPushTy ks slots) Params.ACANil (conPushTyImage sig [] ks slots wfKs wf) of
                                                                        Refl ->
                                                                            let dc0 =
                                                                                    kpushParamsOk
                                                                                        sig
                                                                                        g
                                                                                        []
                                                                                        ks
                                                                                        slots
                                                                                        co
                                                                                        seed
                                                                                        Zero
                                                                                        ts
                                                                                        ts2
                                                                                        []
                                                                                        []
                                                                                        dco
                                                                                        (tConSpineConApp d ts)
                                                                                        (tConSpineConApp d ts2)
                                                                                        (mkSuffixLookup ts)
                                                                                        (mkSuffixLookup ts2)
                                                                                        wfKs
                                                                                        EnvNil
                                                                                        EnvNil
                                                                                        ka1
                                                                                        ka2
                                                                                        (CRefl seedKind)
                                                                             in TyCon
                                                                                    l
                                                                                    lc
                                                                                    ka2
                                                                                    (pushSlotsOk sig g slots c0 xs kos es (tyArgs (revTys ts)) (tyArgs (revTys ts2)) (paramCtx ks) eok1 eok2 dc0 wf slotsOk)
preserveOpen sig g ws (ECastR e _) (TyCastR de drco rt) (SCastRCong _ st) = TyCastR (preserveOpen sig g ws e de st) drco rt
preserveOpen _ _ _ (ECastR (ECast _ _) _) (TyCastR (TyCast dv dc1 _) dr2 rt) SCastRNom = TyCastR dv (RCTrans (RCSub dc1) dr2) rt
preserveOpen _ _ _ (ECastR (ECastR _ _) _) (TyCastR (TyCastR dv dr1 _) dr2 rt) SCastRTrans =
    TyCastR dv (RCTrans dr1 dr2) rt
preserveOpen sig g ws (ECastR (ECon d j ts ord xs kos es) rco) (TyCastR (TyCon l lc ka1 slotsOk) drco (RuntimeType _ kt)) (SPushRCon _ drcoStep eq) =
    case rcoUnique drco drcoStep of
        Eq2 _ Refl -> case rcoEnds sig g rco drco of
            Is2 _ u2 -> case isConSpineVal (tConSpine u2) eq of
                Is2 _ ts2 -> case tConSpineSound u2 eq of
                    Refl -> case splitAppKind (TCon d) ts2 kt of
                        SplitAppKind (KCon l') chain -> case l of
                            LookupAlg ld alg -> case lookupUnique ld l' of
                                Refl -> case algDeclParamsEq alg of
                                    Refl -> case kindsVal sig l of
                                        Is ks -> case conVal sig l lc of
                                            Is con -> case con of
                                                MkCon slots -> case pushXsOrdRSlotOrder slots j rco xs Zero xs kos es of
                                                    Refl -> case pushKosOrdRSlotOrder slots j rco xs Zero kos es kos es of
                                                        Refl -> case pushEsOrdRSlotOrder slots j rco xs Zero kos es kos es of
                                                            Refl -> case wfConAt (wfAlgAt ws l) lc of
                                                                WfCon wf ->
                                                                    let ka2 = appChainToKArgs (TCon d) ts2 ks [] chain
                                                                     in TyCon
                                                                            l
                                                                            lc
                                                                            ka2
                                                                            ( pushSlotsOkR
                                                                                sig
                                                                                g
                                                                                slots
                                                                                slots
                                                                                xs
                                                                                kos
                                                                                es
                                                                                xs
                                                                                kos
                                                                                es
                                                                                (tyArgs (revTys ts))
                                                                                (tyArgs (revTys ts2))
                                                                                (paramCtx ks)
                                                                                Zero
                                                                                ts
                                                                                ts2
                                                                                rco
                                                                                j
                                                                                (toIrrelSlots slotsOk)
                                                                                drco
                                                                                (tConSpineConApp d ts)
                                                                                (tConSpineConApp d ts2)
                                                                                l
                                                                                lc
                                                                                (kargsSameLenKinds ka1)
                                                                                (kargsSameLenKinds ka2)
                                                                                SPZ
                                                                                SPZ
                                                                                (kargsToEnvOk [] ks (wfKindsAt ws l) EnvNil ka2)
                                                                                wf
                                                                                slotsOk
                                                                            )
preserveOpen sig g ws (ECaseMatch e _ _ _) (TyCaseMatch de kr dm du) (SCaseMatchScrut st) = TyCaseMatch (preserveOpen sig g ws e de st) kr dm du
preserveOpen _ _ _ (ECaseMatch _ _ _ _) (TyCaseMatch _ _ dm _) SCaseMatchM = dm
preserveOpen _ _ _ (ECaseMatch _ _ _ _) (TyCaseMatch _ _ _ du) SCaseMatchU = du
preserveOpen _ _ _ (ECaseMatch _ _ _ _) (TyCaseMatch _ _ dm _) SCaseMatchCastM = dm
preserveOpen _ _ _ (ECaseMatch _ _ _ _) (TyCaseMatch _ _ _ du) SCaseMatchCastU = du
preserveOpen sig g ws (ECaseSolo e _) (TyCaseSolo mult de da kr) (SCaseSoloScrut s) =
    TyCaseSolo mult (preserveOpen sig g ws e de s) da kr
preserveOpen _ _ _ (ECaseSolo (ESolo _) _) (TyCaseSolo _ (TySolo _ de) da _) SCaseSolo = TyApp da de
preserveOpen _ _ _ (ECaseSolo (ECastR (ESolo _) _) _) (TyCaseSolo _ (TyCastR (TySolo ka de) dc (RuntimeType _ (KSolo kb))) da _) (SCaseSoloCast endpoint) =
    case rcoUnique dc endpoint of
        Eq2 Refl Refl -> TyApp da (TyCastR de (RCSoloField ka kb dc) (liftedResult kb))
preserveOpen sig g ws (EIntAdd _ a _) (TyIntAdd da db) (SIntAddLeft s) =
    TyIntAdd (preservePrimitive sig g ws a da s) db
preserveOpen sig g ws (EIntAdd _ _ b) (TyIntAdd da db) (SIntAddRight s) =
    TyIntAdd da (preservePrimitive sig g ws b db s)
preserveOpen _ _ _ (EIntAdd _ _ _) TyIntAdd{} SIntAddValues = TyLit
preserveOpen sig g ws (EPrimOp1 _ _ a) (TyPrimOp1 da) (SPrimOp1Arg s) =
    TyPrimOp1 (preservePrimitive sig g ws a da s)
preserveOpen _ _ _ (EPrimOp1 w op (ELit l)) (TyPrimOp1 TyLit) (SPrimOp1Val eq) =
    case evalPrimOp1LitOk w op l Refl of
        MkOp1LitEval eqEval eqRes -> case eq of
            Refl -> case eqEval of
                Refl -> case eqRes of
                    Refl -> TyLit
preserveOpen sig g ws (EPrimOp2 _ _ a _) (TyPrimOp2 da db) (SPrimOp2Left s) =
    TyPrimOp2 (preservePrimitive sig g ws a da s) db
preserveOpen sig g ws (EPrimOp2 _ _ _ b) (TyPrimOp2 da db) (SPrimOp2Right s) =
    TyPrimOp2 da (preservePrimitive sig g ws b db s)
preserveOpen _ _ _ (EPrimOp2 w op (ELit l1) (ELit l2)) (TyPrimOp2 TyLit TyLit) (SPrimOp2Val eq) =
    case evalPrimOp2LitOk w op l1 l2 Refl Refl of
        MkOp2LitEval eqEval eqRes -> case eq of
            Refl -> case eqEval of
                Refl -> case eqRes of
                    Refl -> TyLit
preserveOpen _ _ _ (EUTuple _ _ _) _ st = case st of {}
preserveOpen sig g ws (ECaseUTuple e _ _) (TyCaseUTuple de kut kr darm) (SCaseUTupleScrut st) =
    TyCaseUTuple (preserveOpen sig g ws e de st) kut kr darm
preserveOpen sig g _ (ECaseUTuple (EUTuple rs ts es) r arm) (TyCaseUTuple (TyUTuple okEs) _ kr darm) SCaseUTuple =
    applyUTupleArgs sig g rs ts es arm r kr darm okEs
preserveOpen sig g _ (ECaseUTuple (ECastR (EUTuple rs1 ts1 es) rco) r arm) (TyCaseUTuple (TyCastR (TyUTuple okEs) drco _) kut2 kr darm) (SCaseUTupleCast drcoStep slt) =
    case rcoUnique drco drcoStep of
        Eq2 Refl Refl -> case rcoEnds sig g rco drco of
            Is2 _ (TUnboxedTuple rs2 ts2) ->
                applyUTupleArgsCast sig g Zero rco rs1 ts1 es rs2 ts2 arm r kr drco (mkSuffixLookup ts1) (mkSuffixLookup ts2) slt okEs kut2 darm
preserveOpen _ _ _ (EUSum _ _ _ _) _ st = case st of {}
preserveOpen sig g ws (ECaseUSum e _ _) (TyCaseUSum de kut kr darms) (SCaseUSumScrut st) =
    TyCaseUSum (preserveOpen sig g ws e de st) kut kr darms
preserveOpen _ _ _ (ECaseUSum (EUSum _ _ _ _) _ _) (TyCaseUSum (TyUSum _ lt1 dv) kut _ darms) (SCaseUSum la) =
    case usumAltAt darms kut la of
        MkUSumAltHitByArm lt2 _ _ darm -> case lookupUnique lt1 lt2 of
            Refl -> TyApp darm dv
preserveOpen _ _ _ (ECaseUSum (ECastR (EUSum _ _ _ _) _) _ _) (TyCaseUSum (TyCastR (TyUSum _ lt1 dv) drco _) kut2 _ darms) (SCaseUSumCast drcoStep la) =
    case rcoUnique drco drcoStep of
        Eq2 Refl Refl -> case usumAltAt darms kut2 la of
            MkUSumAltHitByArm lt2 kr2 kt2 darm ->
                TyApp darm (TyCastR dv (RCUSumElem drco lt1 lt2) (RuntimeType kr2 kt2))
preserveOpen sig g ws (ECaseLit e _ _ _ _) (TyCaseLit de result valid ds df) (SCaseLitScrut st) =
    TyCaseLit (preserveOpen sig g ws e de st) result valid ds df
preserveOpen sig g _ (ECaseLit (ELit l) r keys arms def) (TyCaseLit TyLit _ _ ds df) SLitCase =
    openLiteral sig g l r keys arms def ds df
preserveOpen sig g _ (ECaseLit (ECastR (ELit l) _) r keys arms def) (TyCaseLit (TyCastR TyLit dco _) _ _ ds df) (SLitCaseCast dcoStep) =
    case rcoUnique dco dcoStep of
        Eq2 _ Refl -> openLiteral sig g l r keys arms def ds df
preserveOpen sig g _ (ECase q (ECon d i ts ord xs kos es) r alts) derivation (SCase _ la) =
    observeCase sig g q d i ts ord xs kos es r alts derivation la
preserveOpen sig g ws (ECase _ e _ _) (TyCase kq de l ka kr ok) (SCaseScrut st) =
    TyCase kq (preserveOpen sig g ws e de st) l ka kr ok
preserveOpen sig g _ (ECaseR q i (ECon d j ts ord xs kos es) co r alts) derivation (SCaseR _ la) =
    observeCaseR sig g q i d j ts ord xs kos es co r alts derivation la
preserveOpen sig g ws (ECaseR _ _ e _ _ _) (TyCaseR kq de ki dco l ka kr ok) (SCaseRScrut st) =
    case stepReflect e st of
        Refl ->
            let de' = preserveOpen sig g ws e de st
             in TyCaseR kq de' ki (CTrans dco (CStep (relWkStep g st) (relWk g de') (relWk g de))) l ka kr ok
preserveOpen sig g _ (ELet _ a e b) (TyLet _ _ de db fr _) SLet =
    case freshIndepTy @(termRepl e) @('Repl unitBody (RANom (CoRefl unitBody)) (ETy unitBody)) fr of
        Refl -> tySubst sig Zero (ETerm a : g) g (RANom (CoRefl unitBody)) e b (SZ (Is (ETerm a)) (HitTerm (Is e) de)) db
preserveOpen sig g _ (EFix a e) (TyFix ka de) SFix = case substShiftTy Zero (termRepl (EFix a e)) a of
    Refl ->
        tySubst
            sig
            Zero
            (ETerm a : g)
            g
            (RANom (CoRefl unitBody))
            (EFix a e)
            e
            (SZ (Is (ETerm a)) (HitTerm (Is (EFix a e)) (TyFix ka de)))
            de
preserveOpen _ _ _ (EVar _) _ st = case st of {}
preserveOpen _ _ _ EMultOne _ st = case st of {}
preserveOpen _ _ _ EMultMany _ st = case st of {}
preserveOpen _ _ _ (EMultMul _ _) _ st = case st of {}
preserveOpen _ _ _ ESize0 _ st = case st of {}
preserveOpen _ _ _ (ESizeUp _) _ st = case st of {}
preserveOpen _ _ _ (ESizeMax _ _) _ st = case st of {}
preserveOpen _ _ _ (ESizeFin _) _ st = case st of {}
preserveOpen _ _ _ ESizeInfty _ st = case st of {}
preserveOpen _ _ _ (ELam _ _ _ _) _ st = case st of {}
preserveOpen _ _ _ (ELamR _ _ _ _ _) _ st = case st of {}
preserveOpen _ _ _ (ETLam _ _ _) _ st = case st of {}
preserveOpen _ _ _ (ECoLam _ _ _) _ st = case st of {}
preserveOpen _ _ _ (ECoLamR _ _ _) _ st = case st of {}
preserveOpen _ _ _ (ESizeOrdLam _ _) _ st = case st of {}
preserveOpen _ _ _ (ESizeSubLam _ _ _) _ st = case st of {}
preserveOpen _ _ _ (EDelay _ _ _ _) _ st = case st of {}
preserveOpen sig g _ (ESizeOrdApp (ESizeOrdLam p body) ev) (TySizeOrdApp (TySizeOrdLam _ _ (Is r) _ db) dev) SSizeOrdBeta =
    case substShiftTy Zero (sizeOrdRepl ev) r of
        Refl -> tySubst sig Zero (ESizeOrd p : g) g (RASizeOrd ev) (ETy unitBody) body (SZ (Is (ESizeOrd p)) (HitSizeOrd (Is ev) dev)) db
preserveOpen sig g _ (ESizeSubApp (ESizeSubLam a1 b1 body) sc) (TySizeSubApp (TySizeSubLam _ _ (Is r) _ db) dsc) SSizeSubBeta =
    case substShiftTy Zero (sizeSubRepl sc) r of
        Refl -> tySubst sig Zero (ESizeSub a1 b1 : g) g (RASizeSub sc) (ETy unitBody) body (SZ (Is (ESizeSub a1 b1)) (HitSizeSub (Is sc) dsc)) db
preserveOpen sig g ws (ESizeOrdApp f _) (TySizeOrdApp df dev) (SSizeOrdAppL st) =
    TySizeOrdApp (preserveOpen sig g ws f df st) dev
preserveOpen sig g ws (ESizeSubApp f _) (TySizeSubApp df dsc) (SSizeSubAppL st) =
    TySizeSubApp (preserveOpen sig g ws f df st) dsc
preserveOpen sig g _ (ESizeOrdApp (ECastR (ESizeOrdLam (TSizeLt _ _ _) _) _) _) (TySizeOrdApp (TyCastR df@(TySizeOrdLam _ (KSizeLt ki1 kj1) _ _ _) drco (RuntimeType _ (KSizeArr _ kr2))) dev) (SPushRSizeOrdAppLt drcoStep) =
    case rcoUnique drco drcoStep of
        Eq2 Refl Refl ->
            TyCastR
                (TySizeOrdApp df (SO_CastLt dev (CSizeOrdLtL (CSym (CSizeArrDom drco))) (CSizeOrdLtR (CSym (CSizeArrDom drco))) ki1 kj1))
                (RCSizeArrCod drco)
                (liftedResult kr2)
preserveOpen sig g _ (ESizeOrdApp (ECastR (ESizeOrdLam (TSizeLe _ _ _) _) _) _) (TySizeOrdApp (TyCastR df@(TySizeOrdLam _ (KSizeLe ki1 kj1) _ _ _) drco (RuntimeType _ (KSizeArr _ kr2))) dev) (SPushRSizeOrdAppLe drcoStep) =
    case rcoUnique drco drcoStep of
        Eq2 Refl Refl ->
            TyCastR
                (TySizeOrdApp df (SO_CastLe dev (CSizeOrdLeL (CSym (CSizeArrDom drco))) (CSizeOrdLeR (CSym (CSizeArrDom drco))) ki1 kj1))
                (RCSizeArrCod drco)
                (liftedResult kr2)
preserveOpen sig g _ (ESizeSubApp (ECastR (ESizeSubLam _ _ _) _) _) (TySizeSubApp (TyCastR df@(TySizeSubLam ka1 kb1 _ _ _) drco (RuntimeType _ (KSizeArr (KSizeSub ka2 _) kr2))) dsc) (SPushRSizeSubApp drcoStep) =
    case rcoUnique drco drcoStep of
        Eq2 Refl Refl ->
            TyCastR
                (TySizeSubApp df (SSubCast dsc (CSym (CSizeArrDom drco)) ka2 ka1 kb1))
                (RCSizeArrCod drco)
                (liftedResult kr2)
preserveOpen sig g ws (EForce _ _ d0) (TyForce dd kj dev) (SForceCong st) =
    TyForce (preserveOpen sig g ws d0 dd st) kj dev
preserveOpen sig g _ (EForce j _ (EDelay _ i f _)) (TyForce (TyDelay _ _ _ dbody) kj dev) SForceBeta =
    case kindedCanon j kj of
        Refl -> case substShiftTy Zero (typeRepl j) i of
            Refl -> case substShiftTy Zero (typeRepl j) f of
                Refl -> TySizeOrdApp (TyTApp dbody kj) dev
preserveOpen sig g _ (EForce j ev (ECoerceSize _ (SubDelay s _ k f h _ pw))) (TyForce (TyCoerceSize dv (SSubDelay _ _ _ _ _ _ dle dpw)) kj dev) (SForceSubDelay _) =
    TyCoerceSize
        (TyForce dv kj (SO_TransLtLe dev dle))
        (instSizeSubDelayHas sig g s k f h j ev pw kj dev dpw)
preserveOpen sig g _ (EForce j _ (ECloseCo (CCTDelay _ fn) v)) (TyForce (TyCloseCo (CCTOkDelay _ _) dv) kj _) (SForceCloseCo _) =
    case kindedCanon j kj of
        Refl -> case substShiftTy Zero (typeRepl (TSizeUp j)) fn of
            Refl ->
                TyForce
                    (tySubst sig Zero (EType (kVal TSize) : g) g (RANom (CoRefl unitBody)) (unreflect (TSizeUp j)) v (SZ (Is (EType (kVal TSize))) (HitType (Is (TSizeUp j)) (KSizeUp kj))) dv)
                    kj
                    (SO_FinLt (SO_UpLt kj))
preserveOpen sig g _ (EForce _ _ (ECastR _ _)) (TyForce (TyCastR dv drco (RuntimeType _ (KDelayed _ _ kf2))) kj dev) (SPushRForce dvVal drcoStep) =
    case rcoUnique drco drcoStep of
        Eq2 Refl Refl -> case delayValueKinds dvVal dv of
            DelayKinds ki1 kf1 ->
                let kf1j = KApp kf1 kj TRKType
                    kf2j = KApp kf2 kj TRKType
                 in TyCastR
                        (TyForce dv kj (SO_CastLt dev (CRefl kj) (CSym (CDelayedSize drco)) kj ki1))
                        (RCApp (RCSub (CDelayedFn drco)) (CRefl kj) kf1j kf2j)
                        (liftedResult kf2j)
preserveOpen _ _ _ (ECoerceSize _ _) (TyCoerceSize de (SSubRefl _)) SCoerceSizeRefl = de
preserveOpen _ _ _ (ECoerceSize _ _) (TyCoerceSize de (SSubTrans d1 d2)) SCoerceSizeTrans =
    TyCoerceSize (TyCoerceSize de d1) d2
preserveOpen _ _ _ (ECoerceSize _ _) (TyCoerceSize de (SSubCast dsc dco ka1 _ kb2)) SCoerceSizeCast =
    TyCast (TyCoerceSize (TyCast de (CSym (CSizeSubL dco)) (liftedResult ka1)) dsc) (CSizeSubR dco) (liftedResult kb2)
preserveOpen sig g ws (ECoerceSize e0 _) (TyCoerceSize de dsc) (SCoerceSizeCong _ st) =
    TyCoerceSize (preserveOpen sig g ws e0 de st) dsc
preserveOpen sig g ws (ECoerceSize (ECon d _ _ _ xs kos es) (SubCov s _ pre post i j ev)) (TyCoerceSize (TyCon ld' lc' ka1 slotsOk1) (SSubCov ld _ _ _ kt2 _ _ pcons dev)) (SCoerceSizeConCov _ ldStep lcStep) =
    case lookupUnique ld ldStep of
        Refl -> case lookupAlgUnique (LookupAlg ld AlgInd) ld' of
            AlgEq Refl Refl -> case lookupUnique lc' lcStep of
                Refl -> case lookupVal sig ld of
                    Is (MkDecl ks cs) -> case lookupVal cs lc' of
                        Is (MkCon slots) -> case splitAppKind (TCon d) (appendTys pre (j : post)) kt2 of
                            SplitAppKind (KCon ld2) chain2 -> case lookupUnique ld ld2 of
                                Refl ->
                                    let lAlg = LookupAlg ld AlgInd
                                        wfKs = wfKindsAt ws lAlg
                                        ka2 = appChainToKArgs (TCon d) (appendTys pre (j : post)) ks [] chain2
                                        eok1 = kargsToEnvOk [] ks wfKs EnvNil ka1
                                        eok2 = kargsToEnvOk [] ks wfKs EnvNil ka2
                                        ps = paramCtx ks
                                     in case wfConAt (wfAlgAt ws lAlg) lc' of
                                            WfCon wfSlots ->
                                                TyCon
                                                    lAlg
                                                    lc'
                                                    ka2
                                                    ( pushSizeSubSlotsSound
                                                        sig
                                                        g
                                                        ps
                                                        (lenTys post)
                                                        s
                                                        VarCov
                                                        i
                                                        j
                                                        (tyArgs (revTys (appendTys pre (i : post))))
                                                        (tyArgs (revTys (appendTys pre (j : post))))
                                                        (tyArgs (revTys (appendTys pre (j : post))))
                                                        ev
                                                        slots
                                                        xs
                                                        kos
                                                        es
                                                        eok1
                                                        eok2
                                                        EMNil
                                                        FMSNil
                                                        (envDiffConParams pre post i j)
                                                        dev
                                                        wfSlots
                                                        (polarConsAt lc' pcons)
                                                        slotsOk1
                                                    )
preserveOpen sig g ws (ECoerceSize (ECon d _ _ _ xs kos es) (SubContra s _ pre post i j ev)) (TyCoerceSize (TyCon ld' lc' ka1 slotsOk1) (SSubContra ld _ _ _ kt2 _ _ pcons dev)) (SCoerceSizeConContra _ ldStep lcStep) =
    case lookupUnique ld ldStep of
        Refl -> case lookupAlgUnique (LookupAlg ld AlgCo) ld' of
            AlgEq Refl Refl -> case lookupUnique lc' lcStep of
                Refl -> case lookupVal sig ld of
                    Is (MkCoDecl ks cs) -> case lookupVal cs lc' of
                        Is (MkCon slots) -> case splitAppKind (TCon d) (appendTys pre (j : post)) kt2 of
                            SplitAppKind (KCon ld2) chain2 -> case lookupUnique ld ld2 of
                                Refl ->
                                    let lAlg = LookupAlg ld AlgCo
                                        wfKs = wfKindsAt ws lAlg
                                        ka2 = appChainToKArgs (TCon d) (appendTys pre (j : post)) ks [] chain2
                                        eok1 = kargsToEnvOk [] ks wfKs EnvNil ka1
                                        eok2 = kargsToEnvOk [] ks wfKs EnvNil ka2
                                        ps = paramCtx ks
                                     in case wfConAt (wfAlgAt ws lAlg) lc' of
                                            WfCon wfSlots ->
                                                TyCon
                                                    lAlg
                                                    lc'
                                                    ka2
                                                    ( pushSizeSubSlotsSound
                                                        sig
                                                        g
                                                        ps
                                                        (lenTys post)
                                                        s
                                                        VarContra
                                                        i
                                                        j
                                                        (tyArgs (revTys (appendTys pre (i : post))))
                                                        (tyArgs (revTys (appendTys pre (j : post))))
                                                        (tyArgs (revTys (appendTys pre (j : post))))
                                                        ev
                                                        slots
                                                        xs
                                                        kos
                                                        es
                                                        eok1
                                                        eok2
                                                        EMNil
                                                        FMSNil
                                                        (envDiffConParams pre post i j)
                                                        dev
                                                        wfSlots
                                                        (polarConsAt lc' pcons)
                                                        slotsOk1
                                                    )
preserveOpen sig g ws (ECloseCo _ body) (TyCloseCo dok dbody) (SCloseCoCong st) =
    TyCloseCo dok (preserveOpen sig (EType (kVal TSize) : g) ws body dbody st)
preserveOpen sig g _ (ECloseCo (CCTCon d pre post plans) eCon@(ECon _ _ args _ xs kos es)) (TyCloseCo (CCTOkCon ld _ _ kInf _ ccons) dcon@(TyCon ld' lc' _ slotsOkFin)) (SCloseCoCon _ lplan _) =
    let lAlg = LookupAlg ld AlgCo
     in case lookupAlgUnique lAlg ld' of
            AlgEq Refl Refl -> case tConSpineConApp d args of
                Refl -> case tConSpineConApp d (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post)) of
                    Refl -> case lookupVal sig ld of
                        Is (MkCoDecl ks cs) -> case lookupVal cs lc' of
                            Is (MkCon slots) -> case lookupVal plans lplan of
                                Is plan -> case splitAppKind (TCon d) (appendTys pre (TSizeInfty : post)) kInf of
                                    SplitAppKind (KCon ld2) chainInf -> case lookupUnique ld ld2 of
                                        Refl ->
                                            let kaInf = appChainToKArgs (TCon d) (appendTys pre (TSizeInfty : post)) ks [] chainInf
                                             in case closeCoConsAt lc' lplan ccons of
                                                    CCCHitFresh fslots ->
                                                        case pushCloseCoFreshEq slots xs kos es slotsOkFin of
                                                            Eq3 Refl Refl Refl ->
                                                                case substTConApp Zero (typeRepl TSize0) d (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post)) of
                                                                    Refl -> case substAppendTys Zero (typeRepl TSize0) (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post) of
                                                                        Refl -> case substShiftTys Zero (typeRepl TSize0) pre of
                                                                            Refl -> case substShiftTys Zero (typeRepl TSize0) post of
                                                                                Refl ->
                                                                                    case tySubst sig Zero (EType (kVal TSize) : g) g (RANom (CoRefl unitBody)) (unreflect TSize0) eCon (SZ (Is (EType (kVal TSize))) (HitType (Is TSize0) KSize0)) dcon of
                                                                                        TyCon ld0 lc0 _ slotsOk0 -> case lookupAlgUnique lAlg ld0 of
                                                                                            AlgEq Refl Refl -> case lookupUnique lc' lc0 of
                                                                                                Refl ->
                                                                                                    TyCon
                                                                                                        lAlg
                                                                                                        lc'
                                                                                                        kaInf
                                                                                                        ( slotsOkEnvDiff
                                                                                                            sig
                                                                                                            g
                                                                                                            (lenTys post)
                                                                                                            slots
                                                                                                            (substTys Zero (typeRepl TSize0) xs)
                                                                                                            (substRArgs Zero (typeRepl TSize0) kos)
                                                                                                            (substEs Zero (typeRepl TSize0) es)
                                                                                                            (tyArgs (revTys (appendTys pre (TSizeFin TSize0 : post))))
                                                                                                            (tyArgs (revTys (appendTys pre (TSizeInfty : post))))
                                                                                                            fslots
                                                                                                            (envDiffConParams pre post (TSizeFin TSize0) TSizeInfty)
                                                                                                            slotsOk0
                                                                                                        )
                                                    CCCHitFields cslots ->
                                                        TyCon
                                                            lAlg
                                                            lc'
                                                            kaInf
                                                            (closeCoFieldsSlotsSound sig g Zero pre post slots plan xs kos es [] [] Refl Refl cslots slotsOkFin)
preserveOpen _ _ _ (EAbsurd _ _) _ st = absurdNoStep st
preserveOpen _ _ _ (ETy _) d _ = case d of {}

-- | Preservation: a step keeps the type of a closed expression.
preserve ::
    forall a e'.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (e :: Expr) ->
    HasType sig [] e a ->
    Step sig [] e e' ->
    HasType sig [] e' a
preserve sig ws = preserveOpen sig [] ws

-- | Replacing a strict primitive field preserves the constructor telescope.
preserveFields ::
    foreach (sig :: Sig) (g :: List Entry) ->
    WfSig sig ->
    foreach (slots :: List Slot) (es :: List Expr) ->
    SlotsOk sig g slots xs kos es env ->
    FieldStep ELit (PrimFieldReduction sig g) (slotOrder slots) es fs ->
    SlotsOk sig g slots xs kos fs env
preserveFields _ _ _ [] [] SlotsNil st = case st of {}
preserveFields sig g ws (SEx k : slots) es (SlotsEx kx rest) st = case k of
    KTy KClassSort h -> case isLiftedTypeHead h of
        True -> SlotsEx kx (preserveFields sig g ws slots es rest (pastErased EraseTy st))
        False -> SlotsEx kx (preserveFields sig g ws slots es rest (pastErased EraseTyArr st))
    KTy (KClassVal _) _ -> SlotsEx kx (preserveFields sig g ws slots es rest (pastErased EraseTyK st))
    KFun _ _ _ -> SlotsEx kx (preserveFields sig g ws slots es rest (pastErased EraseTyArr st))
    KCoFun _ _ _ -> SlotsEx kx (preserveFields sig g ws slots es rest (pastErased EraseTyArr st))
preserveFields sig g ws (SEq _ _ _ : slots) es (SlotsEq k rest) st = SlotsEq k (preserveFields sig g ws slots es rest (pastErased EraseCo st))
preserveFields sig g ws (SEqR _ : slots) es (SlotsEqR k rest) st = SlotsEqR k (preserveFields sig g ws slots es rest (pastErased EraseCo st))
preserveFields sig g ws (SSizeOrd _ _ _ _ : slots) es (SlotsSizeOrd dev rest) st = SlotsSizeOrd dev (preserveFields sig g ws slots es rest (pastErased EraseCo st))
preserveFields sig g ws (SField _ _ : slots) (_ : es) (SlotsField kf d rest) st = case pastLazy LazyTm st of
    LazyTail s -> SlotsField kf d (preserveFields sig g ws slots es rest s)
preserveFields sig g ws (SPrimField _ : slots) (e : es) (SlotsPrim d rest) st = case st of
    FieldHere (FieldReduces s) -> SlotsPrim (preserveOpen sig g ws e d s) rest
    FieldHere (FieldDropsCast dcStep) -> case e of
        ECastR (ELit _) _ -> case d of
            TyCastR TyLit dc _ -> case rcoUnique dc dcStep of
                Eq2 _ Refl -> SlotsPrim TyLit rest
    FieldPastPrim s -> SlotsPrim d (preserveFields sig g ws slots es rest s)
    FieldPastLazy l _ -> case l of {}
    FieldPastErased n _ -> case n of {}

-- | A primitive observation preserves its primitive type.
preservePrimitive ::
    foreach (sig :: Sig) (g :: List Entry) ->
    WfSig sig ->
    foreach (e :: Expr) ->
    HasType sig g e (TPrim p) ->
    PrimFieldReduction sig g e e' ->
    HasType sig g e' (TPrim p)
preservePrimitive sig g ws e d (FieldReduces s) = preserveOpen sig g ws e d s
preservePrimitive _ _ _ (ECastR (ELit _) _) (TyCastR TyLit dc _) (FieldDropsCast s) =
    case rcoUnique dc s of Eq2 _ Refl -> TyLit

-- | Preservation for the match step of a retained match.
caseRPres ::
    forall ks cs alt.
    foreach (sig :: Sig) (g :: List Entry) (q :: Ty) (i :: Ty) (d :: Nat) (j :: Nat) (ts :: List Ty) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (co :: Co) (r :: Ty) (alts :: List Expr) ->
    SlotsOk sig g slots xs kos es (tyArgs (revTys ts)) ->
    CoHas sig g co i (reflect (ECon d j ts (slotOrder slots) xs kos es)) ->
    LookupAlg sig d ks cs ->
    Lookup cs j (MkCon slots) ->
    AltsROk sig g q alts cs ts i d Zero r ->
    Lookup alts j alt ->
    HasType sig g (ECoApp (applyOrd (slotOrder slots) alt xs kos es) co) r
caseRPres sig g q i d j ts slots xs kos es co r alts slotsOk dco _ lc ok la =
    case altRAt ok la lc (plusZeroR la) of
        AltRHit fo fm dalt -> case fieldsOfNoExCo fo slotsOk of
            Eq2 Refl Refl -> case fieldsOfAllTagTm fo slotsOk of
                Refl -> case lookupVal alts la of
                    Is alt -> case fieldsMultsVal slots fo of
                        Is2 mpis fts -> case fieldMultsPis q mpis (tyArgs (revTys ts)) fm of
                            Is pis -> case applyOrdSlotOrder slots alt [] [] es of
                                Refl -> case applySlotsFields slots alt es fo slotsOk of
                                    Refl -> case substShiftTy Zero (coerRepl co) r of
                                        Refl ->
                                            TyCoApp
                                                (applyAlt sig q mpis pis fts fo alt (tyArgs (revTys ts)) i d j ts r [] es fm dalt slotsOk)
                                                dco
        AltRGadtHit (NonVanillaRetSlots grs _) sm dalt -> case lookupVal alts la of
            Is alt -> case slotMultsPis q slots (tyArgs (revTys ts)) sm of
                Is pis -> case applyOrdSlotOrder slots alt xs kos es of
                    Refl -> case substShiftTy Zero (coerRepl co) r of
                        Refl ->
                            TyCoApp
                                (applyGAltR sig g alt slots pis xs kos es (tyArgs (revTys ts)) i d j ts (slotOrder slots) r [] [] [] grs dalt slotsOk)
                                dco

-- | Select one typed branch or its typed default.
typedBranchAt :: foreach (i :: Maybe Nat) (es :: List Expr) -> LitBranches sig g ks es t -> HasType sig g def t -> HasType sig g (branchAt i es def) t
typedBranchAt Nothing _ _ df = df
typedBranchAt (Just _) [] LBNil df = df
typedBranchAt (Just Zero) (_ : _) (LBCons de _) _ = de
typedBranchAt (Just (Succ i)) (_ : es) (LBCons _ ds) df = typedBranchAt (Just i) es ds df

-- | Substitute the observed literal for the whole-scrutinee binder.
openLiteral :: foreach (sig :: Sig) (g :: List Entry) (l :: PrimLit) (r :: Ty) (ks :: List PrimLit) (es :: List Expr) (def :: Expr) -> LitBranches sig (ETerm (TPrim (litType l)) : g) ks es (shiftTy Zero r) -> HasType sig (ETerm (TPrim (litType l)) : g) def (shiftTy Zero r) -> HasType sig g (substE Zero (termRepl (ELit l)) (branchAt (findLit l ks) es def)) r
openLiteral sig g l r ks es def ds df = case substShiftTy Zero (termRepl (ELit l)) r of
    Refl -> tySubst sig Zero (ETerm (TPrim (litType l)) : g) g (RANom (CoRefl unitBody)) (ELit l) (branchAt (findLit l ks) es def) (SZ (Is (ETerm (TPrim (litType l)))) (HitTerm (Is (ELit l)) TyLit)) (typedBranchAt (findLit l ks) es ds df)

-- | Push a function cast through application at a concrete result representation.
pushFunction ::
    foreach (src :: Ty) (rco :: RCo) (e :: Expr) ->
    FunView src tm1 mp a b ->
    FunView dst tm2 mp' a' b' ->
    RuntimeType sig g ha a ->
    HasType sig g f src ->
    RCoHas sig g rco src dst ->
    HasType sig g e a' ->
    RuntimeType sig g hr (instTm b' e) ->
    HasType sig g (ECastR (EApp f (ECastR e (RCoSym (RCoFunDom rco)))) (RCoFunInst rco e)) (instTm b' e)
pushFunction src rco e source target rta df dc de result =
    let argument = ECastR e (RCoSym (RCoFunDom rco))
        darg = TyCastR de (RCSym (RCFunDom source target dc)) rta
        applied = applyFunction src argument source df darg
        codomain = RCFunInst source target dc (toIrrel de)
     in TyCastR applied codomain result

-- | An ordinary target's codomain does not depend on the argument.
pushOrdinary ::
    foreach (sig :: Sig) (g :: List Entry) (rco :: RCo) (e :: Expr) ->
    FunView src tm1 mp a b ->
    RuntimeType sig g ha a ->
    HasType sig g f src ->
    RCoHas sig g rco src (TArr tm2 m mp' h1' h2' a' b') ->
    HasKind sig g (TArr tm2 m mp' h1' h2' a' b') KType ->
    HasType sig g e a' ->
    HasType sig g (ECastR (EApp f (ECastR e (RCoSym (RCoFunDom rco)))) (RCoFunInst rco e)) b'
pushOrdinary sig g rco e source rta df dc (KArr _ _ _ kr2 _ kb) de = case rcoEnds sig g rco dc of
    Is2 src (TArr _ _ _ _ _ _ b) -> case substShiftTy Zero (termRepl e) b of
        Refl -> pushFunction src rco e source OrdinaryFun rta df dc de (RuntimeType kr2 kb)

-- | A retained target's codomain is instantiated at the actual argument.
pushRetained ::
    foreach (sig :: Sig) (g :: List Entry) (rco :: RCo) (e :: Expr) ->
    FunView src tm1 mp a b ->
    RuntimeType sig g ha a ->
    HasType sig g f src ->
    RCoHas sig g rco src (TPi tm2 v mp' a' b') ->
    HasKind sig g (TPi tm2 v mp' a' b') KType ->
    HasType sig g e a' ->
    HasType sig g (ECastR (EApp f (ECastR e (RCoSym (RCoFunDom rco)))) (RCoFunInst rco e)) (instTm b' e)
pushRetained sig g rco e source rta df dc (KPi _ _ _ kb) de = case rcoEnds sig g rco dc of
    Is2 src (TPi _ _ _ a b) ->
        let result = kindSubst sig Zero (ERet a : g) g (RANom (CoRefl unitBody)) e b (SZ (Is (ERet a)) (HitRet (Is e) de)) kb
         in pushFunction src rco e source RetainedFun rta df dc de (liftedResult result)

-- | Type the selected constructor alternative in its original open context.
observeCase ::
    foreach (sig :: Sig) (g :: List Entry) (q :: Ty) (d :: Nat) (i :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (r :: Ty) (alts :: List Expr) ->
    HasType sig g (ECase q (ECon d i ts ord xs kos es) r alts) t -> Lookup alts i alt -> HasType sig g (applyOrd ord alt xs kos es) t
observeCase sig g q d i ts ord xs kos es r alts (TyCase _ (TyCon l' lc _ slotsOk) l ka (RuntimeType _ hkr) ok) la =
    case tConAppInjKArgs d ts l ka Refl of
        ConAppEq -> case lookupAlgUnique l l' of
            AlgEq Refl Refl -> case lookupVal alts la of
                Is alt -> case conVal sig l lc of
                    Is con -> case con of
                        MkCon slots -> case applyOrdSlotOrder slots alt xs kos es of
                            Refl -> case kindOfD sig g r hkr of
                                Is (KTy KClassSort hr) -> case altAt ok lc la of
                                    AltHit sm dalt -> case slotMultsPis q slots (tyArgs (revTys ts)) sm of
                                        Is pis -> applyGAltH sig g alt slots pis xs kos es (tyArgs (revTys ts)) hr r dalt slotsOk

-- | Type the selected constructor alternative in its original open context.
observeCaseR ::
    foreach (sig :: Sig) (g :: List Entry) (q :: Ty) (i :: Ty) (d :: Nat) (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (co :: Co) (r :: Ty) (alts :: List Expr) ->
    HasType sig g (ECaseR q i (ECon d j ts ord xs kos es) co r alts) t -> Lookup alts j alt -> HasType sig g (ECoApp (applyOrd ord alt xs kos es) co) t
observeCaseR sig g q i d j ts _ xs kos es co r alts (TyCaseR _ (TyCon l' lc _ slotsOk) _ dco l ka _ ok) la =
    case tConAppInjKArgs d ts l ka Refl of
        ConAppEq -> case lookupAlgUnique l l' of
            AlgEq Refl Refl -> case conVal sig l lc of
                Is con -> case con of
                    MkCon slots -> caseRPres sig g q i d j ts slots xs kos es co r alts slotsOk dco l lc ok la

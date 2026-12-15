{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns -Werror=unused-imports #-}

{- | Kind regularity (Eisenberg's thesis, Appendix C, Lemma C.43), typing
regularity, and unconditional proposition regularity for kind, nominal, and
representational coercions (Appendix C, Lemmas C.44 and C.89).

Every theorem outputs into @Rel(Γ)@ ('relCtx') so that erased term indices
and relevant binders match Pico's regularity statement in arbitrary open
contexts. See Note [Result kinds and regularity].
-}
module DHCore.Dep.AppendixC.Regularity (
    WfResultKind (..),
    ExistsKind (..),
    CoEndKinds (..),
    KCoEndWfs (..),
    SizeSubEndKinds (..),
    runtimeToResultKind (..),
    relWkRuntime (..),
    paramsAnyKindExact (..),
    kArgsFromSameLen,
    unitBodyImage,
    unitBodyKind,
    algConsVal,
    wfFamilyRulesAt,
    WfFamilyRuleAt (..),
    wfFamilyRuleAt,
    WfIdxFamilyDeclAt (..),
    wfIdxFamilyDeclAt,
    WfIdxFamilyRuleAt (..),
    wfIdxFamilyRuleAt,
    declKindWf (..),
    patternKArgsImage,
    sizeOrdRegularity (..),
    sizeSubRegularity (..),
    closeCoInftyKind (..),
    typeRegularity (..),
    kcoRegularity (..),
    coRegularity (..),
    rcoRegularity (..),
    kindRegularity (..),
) where

import DHCore.Arith (LE (..))
import DHCore.Dep.AppendixC.ContextLemmas (relIdem, rxRuntime)
import DHCore.Dep.AppendixC.Strengthen (runtimeStrengthenShift)
import DHCore.Dep.Check.RetainedKinds (castBodyKind, castCoArrBodyKind, domainKind, multKind, retainedKind)
import DHCore.Dep.Context (
    Insert (..),
    Is (..),
    Is2 (..),
    Relax (..),
    algKinds,
    coEnds,
    isConSpineVal,
    kcoEnds,
    kindOfD,
    lookupVal,
    rcoEnds,
    relaxAll,
    relaxRel,
    tConSpineConApp,
    tConSpineSound,
    typeOfD,
    wfAlgAt,
    wfConAt,
 )
import DHCore.Dep.ContextRelevance (relWfCtx)
import DHCore.Dep.Ends (pushEsOrdR (..), pushKosOrdR (..), pushXsOrdR (..))
import DHCore.Dep.Family.Equation (
    FamilyRule (..),
    executableRules (..),
    gadtCoArgs (..),
    gadtExArgsFrom (..),
    gadtFieldArgsFrom (..),
    nextVar (..),
    paramPatTy (..),
    paramPatTys (..),
    patternArgs (..),
    patternArgsFrom (..),
    patternTy (..),
    remainingVars (..),
 )
import DHCore.Dep.Family.Pattern (ExSlotTag (..), FamilyMode (..), FamilyPat (..), GadtSlotPat (..), ParamPat (..), exSlotTag (..), gadtSlotOrder (..))
import DHCore.Dep.Fresh (letIndexAdjustLamBody)
import DHCore.Dep.Indexed (indexTypeScope)
import DHCore.Dep.Indexed qualified as I
import DHCore.Dep.Indexed.Fixed (fixedBoundTy, fixedK, recoverTy)
import DHCore.Dep.Indexed.Params qualified as IParams
import DHCore.Dep.Lemmas (substShiftTy)
import DHCore.Dep.LocalContext (WfCtx (..), WfEntry (..), lookupEntryWf, lookupRelRuntime, lookupRetRuntime, lookupTermRuntime)
import DHCore.Dep.Meta (kArgsToKind, kindedCanon, reflectKind, unreflectTyping)
import DHCore.Dep.Params qualified as Params
import DHCore.Dep.Preserve (
    AppChain (..),
    EnvOkM (..),
    SlotPrefix (..),
    SplitAppKind (..),
    kargsToEnvOk,
    paramsKind,
    paramsSizeOrdLeftKind,
    paramsSizeSortKind,
    pushSlotsOkR,
    splitAppKind,
    stepReflect,
    wfKindsAt,
    widenImageK,
 )
import DHCore.Dep.Preserve.Open (knownPackWitnessOpen)
import DHCore.Dep.Prim (UnliftedRep (ZeroBitRep))
import DHCore.Dep.Regularity (
    appCoResult,
    appRCoResult,
    appResult,
    appRetResult,
    appTypeResult,
    cappKindWf,
    lambdaResult,
    lowerFreshTerm,
    retainedResult,
    schemaResult,
    subMultRuntime,
 )
import DHCore.Dep.Rel (
    relWk,
    relWkCo,
    relWkKArgs,
    relWkKCo,
    relWkKind,
    relWkRCo,
    relWkSubMult,
    relWkValue,
    relWkWfKind,
    rxCo,
    rxKind,
    rxRCo,
    rxSizeOrd,
    rxTy,
 )
import DHCore.Dep.Retained (FunView (..))
import DHCore.Dep.Sig (AlgDecl (..), Con (..), Decl (..), Eqn (..), Lookup (..), LookupAlg (..), Slot (..), instSlotAt (..), lookupUnique, slotOrder (..))
import DHCore.Dep.Step (PackedWitness (..), pushedParts, witnessOfPack)
import DHCore.Dep.StepLemmas (pushEsOrdRSlotOrder, pushKosOrdRSlotOrder, pushXsOrdRSlotOrder)
import DHCore.Dep.Subst (
    HitM (..),
    SubstAtM (..),
    adjustAllBodyKind,
    adjustCoFunBodyWfKind,
    adjustCoLamBodyTy,
    adjustFixBodyTy,
    adjustFunBodyWfKind,
    adjustLamBodyTyFresh,
    adjustLamRBodyTy,
    adjustTLamBodyTy,
    kindSubst,
    wfKindSubst,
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
    SlotTag (..),
    TermMode (..),
    Ty (..),
    applyArgs (..),
    applyTyArgs (..),
    closeCoInftyTy (..),
    instTm (..),
    reflect (..),
    revTys (..),
    shiftArgs (..),
    shiftCo (..),
    shiftTy (..),
    substParams (..),
    substParamsD (..),
    substParamsKind (..),
    substParamsKindD (..),
    substParamsList (..),
    tConApp (..),
    tConSpine (..),
    tagsTmTys (..),
    termRepl (..),
    tyArgs (..),
    typeRepl (..),
    unitBody (..),
    unreflect (..),
    unreflects (..),
 )
import DHCore.Dep.Typing (
    CloseCoTargetOk (..),
    CoArgs (..),
    CoHas (..),
    Entry (..),
    EvalMode (..),
    HasKind (..),
    HasTypeM (..),
    HigherKind (..),
    KArgs (..),
    KCoHas (..),
    KFields (..),
    LookupEntry (..),
    RCoHas (..),
    RuntimeType (..),
    Sig,
    SizeOrdHas (..),
    SizeSubHas (..),
    SlotAt (..),
    SlotsOkM (..),
    TypeRetKind (..),
    WfCon (..),
    WfDecls (..),
    WfFamilyRules (..),
    WfIdxFamilyRules (..),
    WfKind (..),
    WfKinds (..),
    WfNew (..),
    WfResultKind (..),
    WfSig,
    WfSlots (..),
    castIndex,
    declKind (..),
    declKindTRK,
    declParams (..),
    lenCtx (..),
    paramCtx (..),
    relCtx (..),
    sameLenKinds (..),
    symSameHigherKind,
    typeRetKindAdjust,
    typeRetKindInstCo,
 )
import DHCore.Dep.Weaken (wfKindWk)
import Data.Fin.Dependent (Fin (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Result kinds and regularity]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'WfKind' classifies binder kinds (kinds allowed on 'EType', 'TAll', 'TExists',
'KFun', and 'KCoFun'): 'KType', lifted or primitive index kinds 'KTy a', and
higher kinds 'KFun'/'KCoFun'. 'HasKind' can also produce two non-binder result
kinds: unboxed representation kinds 'KUnboxed rep' (from 'KPrim', 'KSolo',
'KSizeLt', 'KSizeLe', 'KSizeSub') and solo-typed term indices 'KTy (TSolo a)'
(from 'KTm' applied to a solo-typed expression).

'WfResultKind' (defined in "DHCore.Dep.Typing" and re-exported here) captures
this exact classification so that 'kindRegularity' (Lemma C.43) holds
unconditionally for every constructor of 'HasKind'. 'typeRegularity' depends
only on 'WfCtx', 'sizeSubRegularity', and 'closeCoInftyKind'; then
'(kcoRegularity, coRegularity, rcoRegularity, kindRegularity)' are mutually
structurally recursive on their derivation argument.
-}

-- | Existential kinding witness for one type.
type ExistsKind :: Sig -> List Entry -> Ty -> Type
data ExistsKind sig g t where
    ExistsKind :: HasKind sig g t k -> ExistsKind sig g t

-- | Endpoint kinding witnesses for a nominal or representational coercion.
type CoEndKinds :: Sig -> List Entry -> Ty -> Ty -> Type
data CoEndKinds sig g t1 t2 where
    CoEndKinds :: HasKind sig g t1 k1 -> HasKind sig g t2 k2 -> CoEndKinds sig g t1 t2

-- | Endpoint kind well-formedness witnesses for a kind coercion.
type KCoEndWfs :: Sig -> List Entry -> Kind -> Kind -> Type
data KCoEndWfs sig g k1 k2 where
    KCoEndWfs :: WfKind sig g k1 -> WfKind sig g k2 -> KCoEndWfs sig g k1 k2

-- | Endpoint kinding witnesses for a directed size subtyping judgment.
type SizeSubEndKinds :: Sig -> List Entry -> Ty -> Ty -> Type
data SizeSubEndKinds sig g a b where
    SizeSubEndKinds :: HasKind sig g a KType -> HasKind sig g b KType -> SizeSubEndKinds sig g a b

-- | Convert a runtime sort into the corresponding 'KTy' result-kind witness.
runtimeToResultKind :: RuntimeType sig g a -> WfResultKind sig g (KTy a)
runtimeToResultKind (LiftedResult ka) = WRKBind (WfKTy ka)
runtimeToResultKind PrimitiveResult = WRKBind WfKPrimIndex
runtimeToResultKind (SoloResult kf) = WRKSoloIndex kf

-- | Lift a runtime sort into the relevant context @relCtx g@.
relWkRuntime :: foreach (g :: List Entry) -> RuntimeType sig g t -> RuntimeType sig (relCtx g) t
relWkRuntime g r = case relaxRel (relaxAll g) of
    Refl -> rxRuntime (relaxAll g) r

-- | Lift a 'RuntimeType' into 'HasKind' of a lifted arrow type.
arrowRuntimeKind ::
    HasKind sig g mf (KTy TMatchability) ->
    HasKind sig g mp (KTy TMultiplicity) ->
    HasKind sig g a KType ->
    RuntimeType sig g b ->
    HasKind sig g (TArr tm mf mp a b) KType
arrowRuntimeKind km kmp ka (LiftedResult kb) = KArr km kmp ka kb
arrowRuntimeKind km kmp ka (SoloResult kf) = KArrSolo km kmp ka kf
arrowRuntimeKind km kmp ka PrimitiveResult = KArrPrim km kmp ka

-- | Extract the codomain 'HasKind' from a well-kinded ordinary arrow type.
arrCodKind :: HasKind sig g (TArr tm mf mp a b) k -> ExistsKind sig g b
arrCodKind (KArr _ _ _ kb) = ExistsKind kb
arrCodKind (KArrSolo _ _ _ kf) = ExistsKind (KSolo kf)
arrCodKind (KArrPrim _ _ _) = ExistsKind KPrim

-- | Relax a 'SlotsOkM' derivation along a partial 'Relax'.
rxSlotsOkM :: Relax g g' -> SlotsOkM m sig g slots xs kos es env -> SlotsOkM m sig g' slots xs kos es env
rxSlotsOkM _ SlotsNil = SlotsNil
rxSlotsOkM r (SlotsEx kx rest) = SlotsEx (rxKind r kx) (rxSlotsOkM r rest)
rxSlotsOkM r (SlotsEq dc rest) = SlotsEq (rxCo r dc) (rxSlotsOkM r rest)
rxSlotsOkM r (SlotsEqR dr rest) = SlotsEqR (rxRCo r dr) (rxSlotsOkM r rest)
rxSlotsOkM r (SlotsPrim de rest) = SlotsPrim (rxTy r de) (rxSlotsOkM r rest)
rxSlotsOkM r (SlotsSizeOrd dev rest) = SlotsSizeOrd (rxSizeOrd r dev) (rxSlotsOkM r rest)
rxSlotsOkM r (SlotsField de rest) = SlotsField (rxTy r de) (rxSlotsOkM r rest)

-- | Lift a 'SlotsOkM' derivation into @relCtx g@.
relWkSlotsOkM :: foreach (g :: List Entry) -> SlotsOkM m sig g slots xs kos es env -> SlotsOkM m sig (relCtx g) slots xs kos es env
relWkSlotsOkM g ok = case relaxRel (relaxAll g) of
    Refl -> rxSlotsOkM (relaxAll g) ok

-- | Widen a type scoped with zero coercion variables to allow up to @n@ coercion variables.
widenImageTy ::
    foreach (n :: Nat) (t :: Ty) ->
    I.ImageTy (I.Bounds Zero n) t ->
    I.ImageTy (I.Bounds n n) t
widenImageTy n _ (I.ImageTy (Is t0) Refl) = recoverTy n (I.forgetTy t0) (fixedBoundTy Zero n LEZero t0)

-- | Instantiate a scoped kinding derivation at its exact substituted result kind.
paramsAnyKindExact ::
    forall m.
    foreach (sig :: Sig) (g :: List Entry) (ps :: List Entry) (ts :: List Arg) (f :: Ty) (k0 :: Kind) ->
    EnvOkM m sig g ps ts ->
    I.ImageK (I.Bounds (lenCtx ps) (lenCtx ps)) k0 ->
    I.ImageTy (I.Bounds (lenCtx ps) (lenCtx ps)) f ->
    WfResultKind sig ps k0 ->
    HasKind sig ps f k0 ->
    HasKind sig g (substParamsD Zero ts f) (substParamsKindD Zero ts k0)
paramsAnyKindExact sig g ps ts f k0 eok (I.ImageK (Is k0I) Refl) (I.ImageTy (Is f0) Refl) wrk hk =
    case paramsKind sig g ps ts (TCoArr k0 k0 f f TMatchability) eok (I.ImageTy (Is (I.TCoArr k0I k0I f0 f0 I.TMatchability)) Refl) (KCoArr wrk wrk hk hk KMatchability) of
        KCoArr _ _ hk' _ _ -> hk'

-- | Instantiate a scoped kinding derivation of arbitrary result kind across an 'EnvOkM' telescope.
paramsAnyKind ::
    forall m.
    foreach (sig :: Sig) (g :: List Entry) (ps :: List Entry) (ts :: List Arg) (f :: Ty) (k0 :: Kind) ->
    EnvOkM m sig g ps ts ->
    I.ImageK (I.Bounds (lenCtx ps) (lenCtx ps)) k0 ->
    I.ImageTy (I.Bounds (lenCtx ps) (lenCtx ps)) f ->
    WfResultKind sig ps k0 ->
    HasKind sig ps f k0 ->
    ExistsKind sig g (substParamsD Zero ts f)
paramsAnyKind sig g ps ts f k0 eok scK scF wrk hk =
    ExistsKind (paramsAnyKindExact sig g ps ts f k0 eok scK scF wrk hk)

-- | Build the well-formedness of 'declKind' from 'WfKinds'.
declKindWfIn :: foreach (ks :: List Kind) -> WfKinds sig ps ks -> WfKind sig ps (declKind ks)
declKindWfIn [] WfKindsNil = WfKType
declKindWfIn (_ : ks) (WfKindsCons wk _ rest) = WfKFun (KTm TyMatch Refl) wk (declKindWfIn ks rest) (declKindTRK ks)

-- | Build the scoped image of 'declKind' from 'WfKinds'.
declKindImage :: foreach (ps :: List Entry) (ks :: List Kind) -> WfKinds sig ps ks -> I.ImageK (I.Bounds (lenCtx ps) (lenCtx ps)) (declKind ks)
declKindImage _ [] WfKindsNil = I.ImageK (Is I.KType) Refl
declKindImage ps (k : ks) (WfKindsCons _ scK rest) =
    case widenImageK (lenCtx ps) k scK of
        I.ImageK (Is k0) Refl -> case declKindImage (EType k : ps) ks rest of
            I.ImageK (Is dk0) Refl -> I.ImageK (Is (I.KFun (I.TTm (I.EMatch Matchable)) k0 dk0)) Refl

-- | Weaken a closed well-formed kind to an arbitrary context @g@.
weakenClosedWfKind ::
    foreach (sig :: Sig) (g :: List Entry) (k :: Kind) ->
    I.ImageK (I.Bounds Zero Zero) k ->
    WfKind sig [] k ->
    WfKind sig g k
weakenClosedWfKind _ [] _ _ wk = wk
weakenClosedWfKind sig (_ : g) k sc@(I.ImageK (Is k0) Refl) wk =
    case fixedK Zero k0 of
        Refl -> wfKindWk sig Zero g k InsZ (weakenClosedWfKind sig g k sc wk)

-- | Extract 'WfKinds' for any declaration from 'WfDecls'.
wfDeclParamsAt :: WfDecls sig ds -> Lookup ds d decl -> WfKinds sig [] (declParams decl)
wfDeclParamsAt WfDeclsNil l = case l of {}
wfDeclParamsAt (WfDeclsCons wks _ _) LHere = wks
wfDeclParamsAt (WfDeclsCoCons wks _ _) LHere = wks
wfDeclParamsAt (WfDeclsNew (WfNew wks _ _) _) LHere = wks
wfDeclParamsAt (WfDeclsFamily wks _ _ _) LHere = wks
wfDeclParamsAt (WfDeclsIdxFamily wks _ _ _ _ _) LHere = wks
wfDeclParamsAt (WfDeclsCons _ _ rest) (LThere l) = wfDeclParamsAt rest l
wfDeclParamsAt (WfDeclsCoCons _ _ rest) (LThere l) = wfDeclParamsAt rest l
wfDeclParamsAt (WfDeclsNew _ rest) (LThere l) = wfDeclParamsAt rest l
wfDeclParamsAt (WfDeclsFamily _ _ _ rest) (LThere l) = wfDeclParamsAt rest l
wfDeclParamsAt (WfDeclsIdxFamily _ _ _ _ _ rest) (LThere l) = wfDeclParamsAt rest l

-- | Well-formedness of the kind assigned by 'KCon' to any declaration in a well-formed signature.
declKindWf ::
    foreach (sig :: Sig) (g :: List Entry) ->
    WfSig sig ->
    Lookup sig d decl ->
    WfKind sig g (substParamsKind [] (declKind (declParams decl)))
declKindWf sig g ws ld = case lookupVal sig ld of
    Is decl ->
        let ks = declParams decl
            wks = wfDeclParamsAt ws ld
            sc = declKindImage [] ks wks
            wk0 = declKindWfIn ks wks
         in case Params.substParamsEqIterKind [] (declKind ks) Params.ACANil (widenImageK Zero (declKind ks) sc) of
                Refl -> weakenClosedWfKind sig g (declKind ks) sc wk0

-- | Extract a finite de Bruijn position from a context lookup witness.
lookupEntryFin :: LookupEntry g x en -> I.Position (lenCtx g) x
lookupEntryFin EHere = I.Position FZ
lookupEntryFin (EThere l) = case lookupEntryFin l of
    I.Position i -> I.Position (FS i)

-- | Extract the scoped image of a kinded variable.
varKindImage :: foreach (ps :: List Entry) -> HasKind sig ps (TVar x) k -> I.ImageTy (I.Bounds (lenCtx ps) (lenCtx ps)) (TVar x)
varKindImage _ (KVarT l) = case lookupEntryFin l of I.Position i -> I.ImageTy (Is (I.TVar i)) Refl
varKindImage _ (KVarTR l) = case lookupEntryFin l of I.Position i -> I.ImageTy (Is (I.TVar i)) Refl
varKindImage _ (KVarR l) = case lookupEntryFin l of I.Position i -> I.ImageTy (Is (I.TVar i)) Refl
varKindImage _ (KVarO l) = case lookupEntryFin l of I.Position i -> I.ImageTy (Is (I.TVar i)) Refl

-- | Context length is preserved by 'relCtx'.
relCtxLen :: foreach (g :: List Entry) -> lenCtx (relCtx g) :~: lenCtx g
relCtxLen [] = Refl
relCtxLen (_ : g) = case relCtxLen g of Refl -> Refl

-- | Build the scoped image of a curried type application from head and argument images.
applyTyArgsImage ::
    foreach (d :: Nat) (n :: Nat) (f :: Ty) (ts :: List Ty) ->
    I.ImageTy (I.Bounds d n) f ->
    I.ImageTys (I.Bounds d n) ts ->
    I.ImageTy (I.Bounds d n) (applyTyArgs f ts)
applyTyArgsImage _ _ _ [] imgF (I.ImageTys (Is []) Refl) = imgF
applyTyArgsImage _ _ _ [] _ (I.ImageTys (Is (_ : _)) eq) = case eq of {}
applyTyArgsImage _ _ _ (_ : _) _ (I.ImageTys (Is []) eq) = case eq of {}
applyTyArgsImage d n f (t : ts) (I.ImageTy (Is f0) Refl) (I.ImageTys (Is (t0 : ts0)) Refl) =
    applyTyArgsImage d n (TApp f t) ts (I.ImageTy (Is (I.TApp f0 t0)) Refl) (I.ImageTys (Is ts0) Refl)

-- | A constructor spine @applyTyArgs f ts@ starting at 'TCon' or 'TApp' is never 'TSolo'.
conHeadNotSolo :: foreach (f :: Ty) (ts :: List Ty) -> ConOrApp f -> applyTyArgs f ts :~: TSolo field -> a
conHeadNotSolo _ [] IsConHead eq = case eq of {}
conHeadNotSolo _ [] IsAppHead eq = case eq of {}
conHeadNotSolo f (u : us) _ eq = conHeadNotSolo (TApp f u) us IsAppHead eq

-- | A constructor spine @applyTyArgs f ts@ starting at 'TCon' or 'TApp' is never 'TPrim'.
conHeadNotPrim :: foreach (f :: Ty) (ts :: List Ty) -> ConOrApp f -> applyTyArgs f ts :~: TPrim p -> a
conHeadNotPrim _ [] IsConHead eq = case eq of {}
conHeadNotPrim _ [] IsAppHead eq = case eq of {}
conHeadNotPrim f (u : us) _ eq = conHeadNotPrim (TApp f u) us IsAppHead eq

-- | No 'ParamPat' reconstructs a 'TSolo' type.
paramPatNotSolo :: foreach (p :: ParamPat) -> paramPatTy p :~: TSolo field -> a
paramPatNotSolo (PVar _) eq = case eq of {}
paramPatNotSolo (PCon d args) eq = conHeadNotSolo (TCon d) (paramPatTys args) IsConHead eq
paramPatNotSolo (PApp _ _) eq = case eq of {}
paramPatNotSolo (PArr _ _ _ _ _) eq = case eq of {}
paramPatNotSolo (PMatch _) eq = case eq of {}
paramPatNotSolo PMultOne eq = case eq of {}
paramPatNotSolo PMultMany eq = case eq of {}
paramPatNotSolo (PFam _ _) eq = case eq of {}
paramPatNotSolo (PPromoted _ _ _ _) eq = case eq of {}

-- | No 'ParamPat' reconstructs a 'TPrim' type.
paramPatNotPrim :: foreach (p :: ParamPat) -> paramPatTy p :~: TPrim pt -> a
paramPatNotPrim (PVar _) eq = case eq of {}
paramPatNotPrim (PCon d args) eq = conHeadNotPrim (TCon d) (paramPatTys args) IsConHead eq
paramPatNotPrim (PApp _ _) eq = case eq of {}
paramPatNotPrim (PArr _ _ _ _ _) eq = case eq of {}
paramPatNotPrim (PMatch _) eq = case eq of {}
paramPatNotPrim PMultOne eq = case eq of {}
paramPatNotPrim PMultMany eq = case eq of {}
paramPatNotPrim (PFam _ _) eq = case eq of {}
paramPatNotPrim (PPromoted _ _ _ _) eq = case eq of {}

-- | Extract the scoped image of a binder-free parameter type pattern.
paramPatImage ::
    foreach (sig :: Sig) (ps :: List Entry) (p :: ParamPat) ->
    HasKind sig ps (paramPatTy p) k ->
    I.ImageTy (I.Bounds (lenCtx ps) (lenCtx ps)) (paramPatTy p)
paramPatImage _ ps (PVar _) hk = varKindImage ps hk
paramPatImage sig ps (PCon d args) hk =
    case splitAppKind (TCon d) (paramPatTys args) hk of
        SplitAppKind _ chain ->
            applyTyArgsImage (lenCtx ps) (lenCtx ps) (TCon d) (paramPatTys args) (I.ImageTy (Is (I.TCon d)) Refl) (paramPatAppChainImage sig ps args chain)
paramPatImage sig ps (PApp f a) (KApp hf ha _) =
    case paramPatImage sig ps f hf of
        I.ImageTy (Is f0) Refl -> case paramPatImage sig ps a ha of
            I.ImageTy (Is a0) Refl -> I.ImageTy (Is (I.TApp f0 a0)) Refl
paramPatImage sig ps (PArr tm mf mp a b) (KArr hmf hmp ha hb) =
    case paramPatImage sig ps mf hmf of
        I.ImageTy (Is mf0) Refl -> case paramPatImage sig ps mp hmp of
            I.ImageTy (Is mp0) Refl -> case paramPatImage sig ps a ha of
                I.ImageTy (Is a0) Refl -> case paramPatImage sig ps b hb of
                    I.ImageTy (Is b0) Refl -> I.ImageTy (Is (I.TArr tm mf0 mp0 a0 b0)) Refl
paramPatImage _ _ (PArr _ _ _ _ b) (KArrSolo _ _ _ _) = paramPatNotSolo b Refl
paramPatImage _ _ (PArr _ _ _ _ b) (KArrPrim _ _ _) = paramPatNotPrim b Refl
paramPatImage _ _ (PMatch flag) _ = I.ImageTy (Is (I.TTm (I.EMatch flag))) Refl
paramPatImage _ _ PMultOne _ = I.ImageTy (Is I.TMultOne) Refl
paramPatImage _ _ PMultMany _ = I.ImageTy (Is I.TMultMany) Refl
paramPatImage sig ps (PFam f args) (KFamily _ ka) =
    case paramPatKArgsImage sig ps args ka of
        I.ImageTys (Is args0) Refl -> I.ImageTy (Is (I.TFam f args0)) Refl
paramPatImage sig ps (PFam f args) (KIdxFamily _ ka _) =
    case paramPatKArgsImage sig ps args ka of
        I.ImageTys (Is args0) Refl -> I.ImageTy (Is (I.TFam f args0)) Refl
paramPatImage sig ps (PPromoted d i ts fs) (KPro _ kts _ _ kfs) =
    case paramPatKArgsImage sig ps ts kts of
        I.ImageTys (Is ts0) Refl -> case paramPatKFieldsImage sig ps fs kfs of
            I.ImageTys (Is fs0) Refl -> I.ImageTy (Is (I.TPro d i ts0 fs0)) Refl

-- | Extract scoped images along an 'AppChain' of parameter type patterns.
paramPatAppChainImage ::
    foreach (sig :: Sig) (ps :: List Entry) (args :: List ParamPat) ->
    AppChain sig ps f kf (paramPatTys args) k ->
    I.ImageTys (I.Bounds (lenCtx ps) (lenCtx ps)) (paramPatTys args)
paramPatAppChainImage _ _ [] ACNil = I.ImageTys (Is []) Refl
paramPatAppChainImage sig ps (p : args) (ACCons hp _ rest) =
    case paramPatImage sig ps p hp of
        I.ImageTy (Is p0) Refl -> case paramPatAppChainImage sig ps args rest of
            I.ImageTys (Is args0) Refl -> I.ImageTys (Is (p0 : args0)) Refl

-- | Extract scoped images along 'KArgs' of parameter type patterns.
paramPatKArgsImage ::
    foreach (sig :: Sig) (ps :: List Entry) (args :: List ParamPat) ->
    KArgs sig ps (paramPatTys args) ks env ->
    I.ImageTys (I.Bounds (lenCtx ps) (lenCtx ps)) (paramPatTys args)
paramPatKArgsImage _ _ [] KArgsNil = I.ImageTys (Is []) Refl
paramPatKArgsImage sig ps (p : args) (KArgsCons hp rest) =
    case paramPatImage sig ps p hp of
        I.ImageTy (Is p0) Refl -> case paramPatKArgsImage sig ps args rest of
            I.ImageTys (Is args0) Refl -> I.ImageTys (Is (p0 : args0)) Refl

-- | Extract scoped images along 'KFields' of parameter type patterns.
paramPatKFieldsImage ::
    foreach (sig :: Sig) (ps :: List Entry) (fs :: List ParamPat) ->
    KFields sig ps (paramPatTys fs) fts env ->
    I.ImageTys (I.Bounds (lenCtx ps) (lenCtx ps)) (paramPatTys fs)
paramPatKFieldsImage _ _ [] KFieldsNil = I.ImageTys (Is []) Refl
paramPatKFieldsImage sig ps (p : fs) (KFieldsCons hp rest) =
    case paramPatImage sig ps p hp of
        I.ImageTy (Is p0) Refl -> case paramPatKFieldsImage sig ps fs rest of
            I.ImageTys (Is fs0) Refl -> I.ImageTys (Is (p0 : fs0)) Refl

-- | Scoped images of the existential, coercion, and field arguments of a GADT pattern.
type GadtSlotImages :: Nat -> List Ty -> List RArg -> List Expr -> Type
data GadtSlotImages n xs kos es where
    GadtSlotImages ::
        I.ImageTys (I.Bounds n n) xs ->
        I.ImageRArgs (I.Bounds n n) kos ->
        I.ImageEs (I.Bounds n n) es ->
        GadtSlotImages n xs kos es

-- | Peel the head existential slot tag from a 'slotOrder' equality.
slotOrderExTail ::
    foreach (k :: Kind) (slots :: List Slot) ->
    slotOrder (SEx k : slots) :~: tag : rest ->
    slotOrder slots :~: rest
slotOrderExTail KType _ Refl = Refl
slotOrderExTail (KUnboxed _) _ Refl = Refl
slotOrderExTail (KTy _) _ Refl = Refl
slotOrderExTail (KFun _ _ _) _ Refl = Refl
slotOrderExTail (KCoFun _ _ _) _ Refl = Refl

-- | An 'ExSlotTag' never produces 'TagCo', 'TagPrim', or 'TagTm'.
exSlotTagNotCo :: foreach (tag :: ExSlotTag) -> TagCo : rest1 :~: exSlotTag tag : rest2 -> a
exSlotTagNotCo ExTagTy eq = case eq of {}
exSlotTagNotCo ExTagTyK eq = case eq of {}
exSlotTagNotCo ExTagTyArr eq = case eq of {}

exSlotTagNotPrim :: foreach (tag :: ExSlotTag) -> TagPrim : rest1 :~: exSlotTag tag : rest2 -> a
exSlotTagNotPrim ExTagTy eq = case eq of {}
exSlotTagNotPrim ExTagTyK eq = case eq of {}
exSlotTagNotPrim ExTagTyArr eq = case eq of {}

exSlotTagNotTm :: foreach (tag :: ExSlotTag) -> TagTm : rest1 :~: exSlotTag tag : rest2 -> a
exSlotTagNotTm ExTagTy eq = case eq of {}
exSlotTagNotTm ExTagTyK eq = case eq of {}
exSlotTagNotTm ExTagTyArr eq = case eq of {}

exSlotTagNonEmpty :: foreach (tag :: ExSlotTag) -> [] :~: exSlotTag tag : rest -> a
exSlotTagNonEmpty ExTagTy eq = case eq of {}
exSlotTagNonEmpty ExTagTyK eq = case eq of {}
exSlotTagNonEmpty ExTagTyArr eq = case eq of {}

-- | Witness that a type head is either 'TCon' or 'TApp'.
type ConOrApp :: Ty -> Type
data ConOrApp f where
    IsConHead :: ConOrApp (TCon d)
    IsAppHead :: ConOrApp (TApp h x)

-- | @HasTypeM Irrel _ _ (unreflect (applyTyArgs f ts)) _@ is uninhabited when @f@ is 'TCon' or 'TApp'.
unreflectConHeadEmpty ::
    foreach (f :: Ty) (ts :: List Ty) ->
    ConOrApp f ->
    HasTypeM Irrel sig g (unreflect (applyTyArgs f ts)) a ->
    r
unreflectConHeadEmpty _ [] IsConHead de = case de of {}
unreflectConHeadEmpty _ [] IsAppHead de = case de of {}
unreflectConHeadEmpty f (u : us) _ de = unreflectConHeadEmpty (TApp f u) us IsAppHead de

-- | Extract the scoped image of @unreflect (patternTy n p)@ from its typing derivation.
unreflectPatternImage ::
    foreach (sig :: Sig) (g :: List Entry) (n :: Nat) (p :: FamilyPat) ->
    HasTypeM Irrel sig g (unreflect (patternTy n p)) a ->
    I.ImageE (I.Bounds (lenCtx g) (lenCtx g)) (unreflect (patternTy n p))
unreflectPatternImage _ _ _ Capture (TyVar l) = case lookupEntryFin l of I.Position i -> I.ImageE (Is (I.EVar i)) Refl
unreflectPatternImage _ _ _ Capture (TyVarR l) = case lookupEntryFin l of I.Position i -> I.ImageE (Is (I.EVar i)) Refl
unreflectPatternImage _ _ _ Capture (TyVarTR l) = case lookupEntryFin l of I.Position i -> I.ImageE (Is (I.EVar i)) Refl
unreflectPatternImage _ _ _ (Repeat _) (TyVar l) = case lookupEntryFin l of I.Position i -> I.ImageE (Is (I.EVar i)) Refl
unreflectPatternImage _ _ _ (Repeat _) (TyVarR l) = case lookupEntryFin l of I.Position i -> I.ImageE (Is (I.EVar i)) Refl
unreflectPatternImage _ _ _ (Repeat _) (TyVarTR l) = case lookupEntryFin l of I.Position i -> I.ImageE (Is (I.EVar i)) Refl
unreflectPatternImage _ _ n (Constructor d sub) de =
    unreflectConHeadEmpty (TCon d) (patternArgsFrom n sub) IsConHead de
unreflectPatternImage sig g n (Promoted d i ts sub) (TyCon ld lc kts dSlots) =
    case algConsVal sig ld of
        Is cs -> case lookupVal cs lc of
            Is (MkCon slots) ->
                case paramPatKArgsImage sig g ts kts of
                    I.ImageTys (Is ts0) Refl -> case unreflectFieldsImage sig g n sub slots Refl dSlots of
                        I.ImageEs (Is es0) Refl ->
                            I.ImageE (Is (I.ECon d i ts0 (tagsTmTys (patternArgsFrom n sub)) [] [] es0)) Refl
unreflectPatternImage sig g n (PromotedGadt d i ts ss) (TyCon ld lc kts dSlots) =
    case algConsVal sig ld of
        Is cs -> case lookupVal cs lc of
            Is (MkCon slots) ->
                case paramPatKArgsImage sig g ts kts of
                    I.ImageTys (Is ts0) Refl -> case gadtSlotsImage sig g n ss slots Refl dSlots of
                        GadtSlotImages (I.ImageTys (Is xs0) Refl) (I.ImageRArgs (Is kos0) Refl) (I.ImageEs (Is es0) Refl) ->
                            I.ImageE (Is (I.ECon d i ts0 (gadtSlotOrder ss) xs0 kos0 es0)) Refl

-- | Extract scoped images for unreflected promoted fields along 'SlotsOkM'.
unreflectFieldsImage ::
    foreach (sig :: Sig) (g :: List Entry) (n :: Nat) (fps :: List FamilyPat) (slots :: List Slot) ->
    slotOrder slots :~: tagsTmTys (patternArgsFrom n fps) ->
    SlotsOkM Irrel sig g slots [] [] (unreflects (patternArgsFrom n fps)) env ->
    I.ImageEs (I.Bounds (lenCtx g) (lenCtx g)) (unreflects (patternArgsFrom n fps))
unreflectFieldsImage _ _ _ [] [] _ SlotsNil = I.ImageEs (Is []) Refl
unreflectFieldsImage _ _ _ [] (SEx k : _) eq _ = case k of
    KType -> case eq of {}
    KUnboxed _ -> case eq of {}
    KTy _ -> case eq of {}
    KFun _ _ _ -> case eq of {}
    KCoFun _ _ _ -> case eq of {}
unreflectFieldsImage _ _ _ [] (SEq _ _ _ : _) eq _ = case eq of {}
unreflectFieldsImage _ _ _ [] (SEqR _ : _) eq _ = case eq of {}
unreflectFieldsImage _ _ _ [] (SSizeOrd _ _ _ _ : _) eq _ = case eq of {}
unreflectFieldsImage _ _ _ [] (SPrimField _ : _) eq _ = case eq of {}
unreflectFieldsImage _ _ _ [] (SField _ _ : _) eq _ = case eq of {}
unreflectFieldsImage _ _ _ (_ : _) [] eq _ = case eq of {}
unreflectFieldsImage _ _ _ (_ : _) (SEx k : _) eq _ = case k of
    KType -> case eq of {}
    KUnboxed _ -> case eq of {}
    KTy _ -> case eq of {}
    KFun _ _ _ -> case eq of {}
    KCoFun _ _ _ -> case eq of {}
unreflectFieldsImage _ _ _ (_ : _) (SEq _ _ _ : _) eq _ = case eq of {}
unreflectFieldsImage _ _ _ (_ : _) (SEqR _ : _) eq _ = case eq of {}
unreflectFieldsImage _ _ _ (_ : _) (SSizeOrd _ _ _ _ : _) eq _ = case eq of {}
unreflectFieldsImage _ _ _ (_ : _) (SPrimField _ : _) eq _ = case eq of {}
unreflectFieldsImage sig g n (p : fps) (SField _ _ : slots) Refl (SlotsField de rest) =
    case unreflectPatternImage sig g n p de of
        I.ImageE (Is e0) Refl -> case unreflectFieldsImage sig g (remainingVars n p) fps slots Refl rest of
            I.ImageEs (Is es0) Refl -> I.ImageEs (Is (e0 : es0)) Refl

-- | Extract scoped images for all slot arguments of a promoted GADT pattern.
gadtSlotsImage ::
    foreach (sig :: Sig) (g :: List Entry) (n :: Nat) (ss :: List GadtSlotPat) (slots :: List Slot) ->
    slotOrder slots :~: gadtSlotOrder ss ->
    SlotsOkM Irrel sig g slots (gadtExArgsFrom n ss) (gadtCoArgs ss) (gadtFieldArgsFrom n ss) env ->
    GadtSlotImages (lenCtx g) (gadtExArgsFrom n ss) (gadtCoArgs ss) (gadtFieldArgsFrom n ss)
gadtSlotsImage _ _ _ [] [] _ SlotsNil =
    GadtSlotImages (I.ImageTys (Is []) Refl) (I.ImageRArgs (Is []) Refl) (I.ImageEs (Is []) Refl)
gadtSlotsImage _ _ _ [] (SEx k : _) eq _ = case k of
    KType -> case eq of {}
    KUnboxed _ -> case eq of {}
    KTy _ -> case eq of {}
    KFun _ _ _ -> case eq of {}
    KCoFun _ _ _ -> case eq of {}
gadtSlotsImage _ _ _ [] (SEq _ _ _ : _) eq _ = case eq of {}
gadtSlotsImage _ _ _ [] (SEqR _ : _) eq _ = case eq of {}
gadtSlotsImage _ _ _ [] (SSizeOrd _ _ _ _ : _) eq _ = case eq of {}
gadtSlotsImage _ _ _ [] (SPrimField _ : _) eq _ = case eq of {}
gadtSlotsImage _ _ _ [] (SField _ _ : _) eq _ = case eq of {}
gadtSlotsImage _ _ _ (GSlotEx tag _ : _) [] eq _ = exSlotTagNonEmpty tag eq
gadtSlotsImage _ _ _ (GSlotEq _ : _) [] eq _ = case eq of {}
gadtSlotsImage _ _ _ (GSlotField _ : _) [] eq _ = case eq of {}
gadtSlotsImage sig g n (GSlotEx _ p : ss) (SEx k : slots) eq (SlotsEx kp rest) =
    case slotOrderExTail k slots eq of
        Refl -> case patternTyImage sig g n p kp of
            I.ImageTy (Is x0) Refl -> case gadtSlotsImage sig g (remainingVars n p) ss slots Refl rest of
                GadtSlotImages (I.ImageTys (Is xs0) Refl) kosImg esImg ->
                    GadtSlotImages (I.ImageTys (Is (x0 : xs0)) Refl) kosImg esImg
gadtSlotsImage _ _ _ (GSlotEx tag _ : _) (SEq _ _ _ : _) eq _ = exSlotTagNotCo tag eq
gadtSlotsImage _ _ _ (GSlotEx tag _ : _) (SEqR _ : _) eq _ = exSlotTagNotCo tag eq
gadtSlotsImage _ _ _ (GSlotEx tag _ : _) (SSizeOrd _ _ _ _ : _) eq _ = exSlotTagNotCo tag eq
gadtSlotsImage _ _ _ (GSlotEx tag _ : _) (SPrimField _ : _) eq _ = exSlotTagNotPrim tag eq
gadtSlotsImage _ _ _ (GSlotEx tag _ : _) (SField _ _ : _) eq _ = exSlotTagNotTm tag eq
gadtSlotsImage _ _ _ (GSlotEq _ : _) (SEx k : _) eq _ = case k of
    KType -> case eq of {}
    KUnboxed _ -> case eq of {}
    KTy _ -> case eq of {}
    KFun _ _ _ -> case eq of {}
    KCoFun _ _ _ -> case eq of {}
gadtSlotsImage sig g n (GSlotEq ep : ss) (SEq _ _ _ : slots) Refl (SlotsEq (CRefl kep) rest) =
    case paramPatImage sig g ep kep of
        I.ImageTy (Is ep0) Refl -> case gadtSlotsImage sig g n ss slots Refl rest of
            GadtSlotImages xsImg (I.ImageRArgs (Is kos0) Refl) esImg ->
                GadtSlotImages xsImg (I.ImageRArgs (Is (I.RANom (I.CoRefl ep0) : kos0)) Refl) esImg
gadtSlotsImage _ _ _ (GSlotEq _ : _) (SPrimField _ : _) eq _ = case eq of {}
gadtSlotsImage _ _ _ (GSlotEq _ : _) (SField _ _ : _) eq _ = case eq of {}
gadtSlotsImage _ _ _ (GSlotField _ : _) (SEx k : _) eq _ = case k of
    KType -> case eq of {}
    KUnboxed _ -> case eq of {}
    KTy _ -> case eq of {}
    KFun _ _ _ -> case eq of {}
    KCoFun _ _ _ -> case eq of {}
gadtSlotsImage _ _ _ (GSlotField _ : _) (SEq _ _ _ : _) eq _ = case eq of {}
gadtSlotsImage _ _ _ (GSlotField _ : _) (SEqR _ : _) eq _ = case eq of {}
gadtSlotsImage _ _ _ (GSlotField _ : _) (SSizeOrd _ _ _ _ : _) eq _ = case eq of {}
gadtSlotsImage _ _ _ (GSlotField _ : _) (SPrimField _ : _) eq _ = case eq of {}
gadtSlotsImage sig g n (GSlotField p : ss) (SField _ _ : slots) Refl (SlotsField de rest) =
    case unreflectPatternImage sig g n p de of
        I.ImageE (Is e0) Refl -> case gadtSlotsImage sig g (remainingVars n p) ss slots Refl rest of
            GadtSlotImages xsImg kosImg (I.ImageEs (Is es0) Refl) ->
                GadtSlotImages xsImg kosImg (I.ImageEs (Is (e0 : es0)) Refl)

-- | Extract the scoped image of one family pattern from its kinding derivation.
patternTyImage ::
    foreach (sig :: Sig) (ps :: List Entry) (n :: Nat) (p :: FamilyPat) ->
    HasKind sig ps (patternTy n p) k ->
    I.ImageTy (I.Bounds (lenCtx ps) (lenCtx ps)) (patternTy n p)
patternTyImage _ ps _ Capture kt = varKindImage ps kt
patternTyImage _ ps _ (Repeat _) kt = varKindImage ps kt
patternTyImage sig ps n (Constructor d sub) kt =
    case splitAppKind (TCon d) (patternArgsFrom n sub) kt of
        SplitAppKind _ chain ->
            applyTyArgsImage (lenCtx ps) (lenCtx ps) (TCon d) (patternArgsFrom n sub) (I.ImageTy (Is (I.TCon d)) Refl) (patternAppChainImage sig ps n sub chain)
patternTyImage sig ps n (Promoted d i ts sub) (KPro _ kts _ _ kfs) =
    case paramPatKArgsImage sig ps ts kts of
        I.ImageTys (Is ts0) Refl -> case patternFieldsImage sig ps n sub kfs of
            I.ImageTys (Is fs0) Refl -> I.ImageTy (Is (I.TPro d i ts0 fs0)) Refl
patternTyImage sig ps n (PromotedGadt d i ts ss) (KTm (TyCon ld lc kts dSlots) _) =
    case relCtxLen ps of
        Refl -> case algConsVal sig ld of
            Is cs -> case lookupVal cs lc of
                Is (MkCon slots) ->
                    case paramPatKArgsImage sig (relCtx ps) ts kts of
                        I.ImageTys (Is ts0) Refl -> case gadtSlotsImage sig (relCtx ps) n ss slots Refl dSlots of
                            GadtSlotImages (I.ImageTys (Is xs0) Refl) (I.ImageRArgs (Is kos0) Refl) (I.ImageEs (Is es0) Refl) ->
                                I.ImageTy (Is (I.TTm (I.ECon d i ts0 (gadtSlotOrder ss) xs0 kos0 es0))) Refl

-- | Extract scoped images along an 'AppChain' of family pattern arguments.
patternAppChainImage ::
    foreach (sig :: Sig) (ps :: List Entry) (n :: Nat) (fps :: List FamilyPat) ->
    AppChain sig ps f kf (patternArgsFrom n fps) k ->
    I.ImageTys (I.Bounds (lenCtx ps) (lenCtx ps)) (patternArgsFrom n fps)
patternAppChainImage _ _ _ [] ACNil = I.ImageTys (Is []) Refl
patternAppChainImage sig ps n (p : fps) (ACCons kt _ rest) =
    case patternTyImage sig ps n p kt of
        I.ImageTy (Is t0) Refl -> case patternAppChainImage sig ps (remainingVars n p) fps rest of
            I.ImageTys (Is ts0) Refl -> I.ImageTys (Is (t0 : ts0)) Refl

-- | Extract scoped images along 'KFields' of promoted family pattern fields.
patternFieldsImage ::
    foreach (sig :: Sig) (ps :: List Entry) (n :: Nat) (fps :: List FamilyPat) ->
    KFields sig ps (patternArgsFrom n fps) fts env ->
    I.ImageTys (I.Bounds (lenCtx ps) (lenCtx ps)) (patternArgsFrom n fps)
patternFieldsImage _ _ _ [] KFieldsNil = I.ImageTys (Is []) Refl
patternFieldsImage sig ps n (p : fps) (KFieldsCons kt rest) =
    case patternTyImage sig ps n p kt of
        I.ImageTy (Is t0) Refl -> case patternFieldsImage sig ps (remainingVars n p) fps rest of
            I.ImageTys (Is ts0) Refl -> I.ImageTys (Is (t0 : ts0)) Refl

-- | Extract scoped images along 'KArgs' of top-level family pattern arguments.
patternKArgsImage ::
    foreach (sig :: Sig) (ps :: List Entry) (n :: Nat) (fps :: List FamilyPat) ->
    KArgs sig ps (patternArgsFrom n fps) ks env ->
    I.ImageTys (I.Bounds (lenCtx ps) (lenCtx ps)) (patternArgsFrom n fps)
patternKArgsImage _ _ _ [] KArgsNil = I.ImageTys (Is []) Refl
patternKArgsImage sig ps n (p : fps) (KArgsCons kt rest) =
    case patternTyImage sig ps n p kt of
        I.ImageTy (Is t0) Refl -> case patternKArgsImage sig ps (remainingVars n p) fps rest of
            I.ImageTys (Is ts0) Refl -> I.ImageTys (Is (t0 : ts0)) Refl

-- | Extract the well-formed rule list of an ordinary family declaration.
wfFamilyRulesAt ::
    foreach (mode :: FamilyMode) ->
    WfDecls sig ds ->
    Lookup ds f (MkFamilyDecl ks mode rules) ->
    WfFamilyRules sig ks (executableRules mode rules)
wfFamilyRulesAt _ WfDeclsNil l = case l of {}
wfFamilyRulesAt mode (WfDeclsFamily _ _ wr _) LHere = case mode of
    RegisteredNeutral _ -> WfRulesNil
    OpenEquations -> wr
    ClosedEquations -> wr
wfFamilyRulesAt mode (WfDeclsCons _ _ rest) (LThere l) = wfFamilyRulesAt mode rest l
wfFamilyRulesAt mode (WfDeclsCoCons _ _ rest) (LThere l) = wfFamilyRulesAt mode rest l
wfFamilyRulesAt mode (WfDeclsNew _ rest) (LThere l) = wfFamilyRulesAt mode rest l
wfFamilyRulesAt mode (WfDeclsFamily _ _ _ rest) (LThere l) = wfFamilyRulesAt mode rest l
wfFamilyRulesAt mode (WfDeclsIdxFamily _ _ _ _ _ rest) (LThere l) = wfFamilyRulesAt mode rest l

-- | One well-formed ordinary family rule.
type WfFamilyRuleAt :: Sig -> List Kind -> List Kind -> List FamilyPat -> Ty -> Type
data WfFamilyRuleAt sig ks binds ps rhs where
    WfFamilyRuleAt ::
        WfKinds sig [] binds ->
        KArgs sig (paramCtx binds) (patternArgs Zero ps) ks [] ->
        HasKind sig (paramCtx binds) rhs KType ->
        I.ImageTy (I.Bounds Zero (lenCtx (paramCtx binds))) rhs ->
        WfFamilyRuleAt sig ks binds ps rhs

-- | Select one well-formed rule from 'WfFamilyRules'.
wfFamilyRuleAt :: WfFamilyRules sig ks rules -> Lookup rules i (MkFamilyRule binds ps rhs) -> WfFamilyRuleAt sig ks binds ps rhs
wfFamilyRuleAt WfRulesNil l = case l of {}
wfFamilyRuleAt (WfRulesCons wb _ ka hr sc _) LHere = WfFamilyRuleAt wb ka hr sc
wfFamilyRuleAt (WfRulesCons _ _ _ _ _ rest) (LThere l) = wfFamilyRuleAt rest l

-- | Well-formedness payload for an index-valued family declaration.
type WfIdxFamilyDeclAt :: Sig -> List Kind -> Ty -> FamilyMode -> List FamilyRule -> Type
data WfIdxFamilyDeclAt sig ks res mode rules where
    WfIdxFamilyDeclAt ::
        WfKinds sig [] ks ->
        HasKind sig (paramCtx ks) res KType ->
        I.ImageTy (I.Bounds Zero (lenCtx (paramCtx ks))) res ->
        WfIdxFamilyRules sig ks res (executableRules mode rules) ->
        WfIdxFamilyDeclAt sig ks res mode rules

-- | Extract the well-formedness payload of an index-valued family declaration.
wfIdxFamilyDeclAt ::
    foreach (mode :: FamilyMode) ->
    WfDecls sig ds ->
    Lookup ds f (MkIdxFamilyDecl ks res mode rules) ->
    WfIdxFamilyDeclAt sig ks res mode rules
wfIdxFamilyDeclAt _ WfDeclsNil l = case l of {}
wfIdxFamilyDeclAt mode (WfDeclsIdxFamily wks hres scRes _ wr _) LHere = case mode of
    RegisteredNeutral _ -> WfIdxFamilyDeclAt wks hres scRes WfIdxRulesNil
    OpenEquations -> WfIdxFamilyDeclAt wks hres scRes wr
    ClosedEquations -> WfIdxFamilyDeclAt wks hres scRes wr
wfIdxFamilyDeclAt mode (WfDeclsCons _ _ rest) (LThere l) = wfIdxFamilyDeclAt mode rest l
wfIdxFamilyDeclAt mode (WfDeclsCoCons _ _ rest) (LThere l) = wfIdxFamilyDeclAt mode rest l
wfIdxFamilyDeclAt mode (WfDeclsNew _ rest) (LThere l) = wfIdxFamilyDeclAt mode rest l
wfIdxFamilyDeclAt mode (WfDeclsFamily _ _ _ rest) (LThere l) = wfIdxFamilyDeclAt mode rest l
wfIdxFamilyDeclAt mode (WfDeclsIdxFamily _ _ _ _ _ rest) (LThere l) = wfIdxFamilyDeclAt mode rest l

-- | One well-formed index-valued family rule.
type WfIdxFamilyRuleAt :: Sig -> List Kind -> Ty -> List Kind -> List FamilyPat -> Ty -> Type
data WfIdxFamilyRuleAt sig ks res binds ps rhs where
    WfIdxFamilyRuleAt ::
        WfKinds sig [] binds ->
        KArgs sig (paramCtx binds) (patternArgs Zero ps) ks [] ->
        HasKind sig (paramCtx binds) rhs (KTy (substParams (revTys (patternArgs Zero ps)) res)) ->
        I.ImageTy (I.Bounds Zero (lenCtx (paramCtx binds))) rhs ->
        WfIdxFamilyRuleAt sig ks res binds ps rhs

-- | Select one well-formed rule from 'WfIdxFamilyRules'.
wfIdxFamilyRuleAt :: WfIdxFamilyRules sig ks res rules -> Lookup rules i (MkFamilyRule binds ps rhs) -> WfIdxFamilyRuleAt sig ks res binds ps rhs
wfIdxFamilyRuleAt WfIdxRulesNil l = case l of {}
wfIdxFamilyRuleAt (WfIdxRulesCons wb _ ka hr sc _) LHere = WfIdxFamilyRuleAt wb ka hr sc
wfIdxFamilyRuleAt (WfIdxRulesCons _ _ _ _ _ rest) (LThere l) = wfIdxFamilyRuleAt rest l

-- | Extract 'WfNew' for a newtype declaration.
wfNewAt :: WfDecls sig ds -> Lookup ds d (MkNewDecl ks rep) -> WfNew sig ks rep
wfNewAt WfDeclsNil l = case l of {}
wfNewAt (WfDeclsNew wn _) LHere = wn
wfNewAt (WfDeclsCons _ _ rest) (LThere l) = wfNewAt rest l
wfNewAt (WfDeclsCoCons _ _ rest) (LThere l) = wfNewAt rest l
wfNewAt (WfDeclsNew _ rest) (LThere l) = wfNewAt rest l
wfNewAt (WfDeclsFamily _ _ _ rest) (LThere l) = wfNewAt rest l
wfNewAt (WfDeclsIdxFamily _ _ _ _ _ rest) (LThere l) = wfNewAt rest l

-- | Instantiate both endpoints of 'CFamily' totally in @g@.
familyEndKinds ::
    foreach (sig :: Sig) (g :: List Entry) (f :: Nat) (ts :: List Ty) ->
    WfSig sig ->
    Lookup sig f (MkFamilyDecl ks mode rules) ->
    Lookup (executableRules mode rules) i (MkFamilyRule binds ps rhs) ->
    KArgs sig g ts binds [] ->
    CoEndKinds sig g (TFam f (substParamsList (revTys ts) (patternArgs Zero ps))) (substParams (revTys ts) rhs)
familyEndKinds sig g f ts ws ld li ka = case lookupVal sig ld of
    Is (MkFamilyDecl _ mode rules) -> case lookupVal (executableRules mode rules) li of
        Is (MkFamilyRule binds ps rhs) -> case wfFamilyRuleAt (wfFamilyRulesAt mode ws ld) li of
            WfFamilyRuleAt wb kaPat hrhs scRhs ->
                let eok = kargsToEnvOk @Irrel @sig @g [] binds wb EnvNil ka
                 in case patternKArgsImage sig (paramCtx binds) (nextVar Zero ps) ps kaPat of
                        I.ImageTys (Is ps0) Refl ->
                            let kl = paramsKind sig g (paramCtx binds) (tyArgs (revTys ts)) (TFam f (patternArgs Zero ps)) eok (I.ImageTy (Is (I.TFam f ps0)) Refl) (KFamily ld kaPat)
                                kr = paramsKind sig g (paramCtx binds) (tyArgs (revTys ts)) rhs eok (widenImageTy (lenCtx (paramCtx binds)) rhs scRhs) hrhs
                             in CoEndKinds kl kr

-- | Instantiate both endpoints of 'CFamilyIdx' totally in @g@.
idxFamilyEndKinds ::
    foreach (sig :: Sig) (g :: List Entry) (f :: Nat) (ts :: List Ty) ->
    WfSig sig ->
    Lookup sig f (MkIdxFamilyDecl ks res mode rules) ->
    Lookup (executableRules mode rules) i (MkFamilyRule binds ps rhs) ->
    KArgs sig g ts binds [] ->
    CoEndKinds sig g (TFam f (substParamsList (revTys ts) (patternArgs Zero ps))) (substParams (revTys ts) rhs)
idxFamilyEndKinds sig g f ts ws ld li ka = case lookupVal sig ld of
    Is (MkIdxFamilyDecl ks res mode rules) -> case lookupVal (executableRules mode rules) li of
        Is (MkFamilyRule binds ps rhs) -> case wfIdxFamilyDeclAt mode ws ld of
            WfIdxFamilyDeclAt wksFam hres scRes wr -> case wfIdxFamilyRuleAt wr li of
                WfIdxFamilyRuleAt wb kaPat hrhs scRhs ->
                    let eokPat = kargsToEnvOk @Irrel @sig @(paramCtx binds) [] ks wksFam EnvNil kaPat
                        hresPat = paramsKind sig (paramCtx binds) (paramCtx ks) (tyArgs (revTys (patternArgs Zero ps))) res eokPat (widenImageTy (lenCtx (paramCtx ks)) res scRes) hres
                        eok = kargsToEnvOk @Irrel @sig @g [] binds wb EnvNil ka
                     in case patternKArgsImage sig (paramCtx binds) (nextVar Zero ps) ps kaPat of
                            I.ImageTys (Is ps0) Refl -> case IParams.reverseInto ps0 [] of
                                I.ImageTys (Is rps0) Refl -> case IParams.instantiateTy Zero IParams.Root rps0 res of
                                    I.ImageTy (Is resPat0) Refl ->
                                        let kPat = KTy (substParams (revTys (patternArgs Zero ps)) res)
                                            scKPat = I.ImageK (Is (I.KTy resPat0)) Refl
                                            wrkPat = WRKBind (WfKTy hresPat)
                                         in case paramsAnyKind sig g (paramCtx binds) (tyArgs (revTys ts)) (TFam f (patternArgs Zero ps)) kPat eok scKPat (I.ImageTy (Is (I.TFam f ps0)) Refl) wrkPat (KIdxFamily ld kaPat hresPat) of
                                                ExistsKind kl ->
                                                    case paramsAnyKind sig g (paramCtx binds) (tyArgs (revTys ts)) rhs kPat eok scKPat (widenImageTy (lenCtx (paramCtx binds)) rhs scRhs) wrkPat hrhs of
                                                        ExistsKind kr -> CoEndKinds kl kr

-- | Instantiate both endpoints of 'RCNew' totally in @g@.
newtypeEndKinds ::
    foreach (sig :: Sig) (g :: List Entry) (d :: Nat) (ts :: List Ty) ->
    WfSig sig ->
    Lookup sig d (MkNewDecl ks rep) ->
    KArgs sig g ts ks [] ->
    CoEndKinds sig g (tConApp d ts) (substParams (revTys ts) rep)
newtypeEndKinds sig g d ts ws ld ka = case lookupVal sig ld of
    Is (MkNewDecl ks rep) -> case wfNewAt ws ld of
        WfNew wks hrep scRep ->
            let kl = kArgsToKind d ts ks Refl ld ka
                eok = kargsToEnvOk @Irrel @sig @g [] ks wks EnvNil ka
                kr = paramsKind sig g (paramCtx ks) (tyArgs (revTys ts)) rep eok (widenImageTy (lenCtx (paramCtx ks)) rep scRep) hrep
             in CoEndKinds kl kr

-- | Extract 'KArgs' from an 'AppChain' whose length matches the parameter telescope.
appChainToKArgsSameLen ::
    forall sig g k.
    foreach (f :: Ty) (ts :: List Ty) (ks :: List Kind) (env :: List Ty) ->
    sameLenKinds ks ts :~: True ->
    AppChain sig g f (substParamsKind env (declKind ks)) ts k ->
    KArgs sig g ts ks env
appChainToKArgsSameLen _ [] [] _ Refl ACNil = KArgsNil
appChainToKArgsSameLen f (t : ts) (k0 : ks) env sl (ACCons ka _ rest) =
    case kindedCanon t ka of
        Refl -> case Params.substParamsInstDK Zero (unreflect t) Refl (ArgTy (TVar Zero) : shiftArgs Zero (tyArgs env)) Refl (declKind ks) of
            Refl -> case Params.substShiftArgs Zero (typeRepl t) (tyArgs env) of
                Refl -> KArgsCons ka (appChainToKArgsSameLen (TApp f t) ts ks (t : env) sl rest)
appChainToKArgsSameLen _ (_ : _) [] _ sl _ = case sl of {}
appChainToKArgsSameLen _ [] (_ : _) _ sl _ = case sl of {}

-- | Extract 'KArgs' from a kinded saturated algebraic datatype application.
kArgsFromSameLen ::
    forall sig g k cs.
    foreach (d :: Nat) (ks :: List Kind) (ts :: List Ty) ->
    LookupAlg sig d ks cs ->
    sameLenKinds ks ts :~: True ->
    HasKind sig g (tConApp d ts) k ->
    KArgs sig g ts ks []
kArgsFromSameLen d ks ts (LookupAlg ld alg) sl hk = case splitAppKind (TCon d) ts hk of
    SplitAppKind (KCon ld') chain -> case lookupUnique ld ld' of
        Refl -> case alg of
            AlgInd -> appChainToKArgsSameLen (TCon d) ts ks [] sl chain
            AlgCo -> appChainToKArgsSameLen (TCon d) ts ks [] sl chain

-- | Scoped image of 'unitBody' at any bound.
unitBodyImage :: foreach (d :: Nat) (n :: Nat) -> I.ImageTy (I.Bounds (Succ d) (Succ n)) unitBody
unitBodyImage _ _ =
    I.ImageTy (Is (I.TAll ModeP (I.TTm (I.EMatch Unmatchable)) I.KType (I.TArr ModeP (I.TTm (I.EMatch Unmatchable)) I.TMultMany (I.TVar FZ) (I.TVar FZ)))) Refl

-- | Kinding of 'unitBody' in any context.
unitBodyKind :: HasKind sig g unitBody KType
unitBodyKind = KAll (KTm TyMatch Refl) WfKType (KArr (KTm TyMatch Refl) KMultMany (KVarT EHere) (KVarT EHere))

-- | Extract the kinding of a selected slot from 'WfSlots', 'EnvOkM', and 'SlotsOkM'.
slotAtEndKind ::
    forall k f r t.
    foreach (sig :: Sig) (g :: List Entry) (ps :: List Entry) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (env :: List Arg) ->
    WfSlots sig ps slots ->
    EnvOkM Irrel sig g ps env ->
    SlotsOkM Irrel sig g slots xs kos es env ->
    SlotAt slots k f r ->
    instSlotAt slots k env xs kos es :~: Just t ->
    ExistsKind sig g t
slotAtEndKind _ _ _ [] _ _ _ _ WfSlotsNil _ SlotsNil sa _ = case sa of {}
slotAtEndKind _ _ _ (SEx (KUnboxed _) : _) _ _ _ _ (WfSlotsEx wk _ _) _ _ _ _ = case wk of {}
slotAtEndKind sig g ps (SEx (KTy a) : _) _ _ _ env (WfSlotsEx wk scK _) eok (SlotsEx _ _) SAExKHere Refl =
    case wk of
        WfKPrimIndex -> case a of TPrim _ -> ExistsKind KPrim
        WfKTy ka -> ExistsKind (paramsKind sig g ps env a eok (indexTypeScope scK) ka)
slotAtEndKind sig g ps (SEx k0 : _) _ _ _ env (WfSlotsEx wk scK@(I.ImageK (Is k0I) Refl) _) eok (SlotsEx _ _) (SAExArrHere hk) eq =
    case unitBodyImage (lenCtx ps) (lenCtx ps) of
        I.ImageTy (Is ub0) Refl -> case hk of
            HKFun -> case eq of
                Refl ->
                    ExistsKind
                        ( paramsKind
                            sig
                            g
                            ps
                            env
                            (TAll ModeP (TTm (EMatch Unmatchable)) k0 unitBody)
                            eok
                            (I.ImageTy (Is (I.TAll ModeP (I.TTm (I.EMatch Unmatchable)) k0I ub0)) Refl)
                            (KAll (KTm TyMatch Refl) wk unitBodyKind)
                        )
            HKCoFun -> case eq of
                Refl ->
                    ExistsKind
                        ( paramsKind
                            sig
                            g
                            ps
                            env
                            (TAll ModeP (TTm (EMatch Unmatchable)) k0 unitBody)
                            eok
                            (I.ImageTy (Is (I.TAll ModeP (I.TTm (I.EMatch Unmatchable)) k0I ub0)) Refl)
                            (KAll (KTm TyMatch Refl) wk unitBodyKind)
                        )
slotAtEndKind sig g ps (SEx KType : slots) (x : xs) kos es env (WfSlotsEx _ scK wf) eok (SlotsEx kx rest) (SAExTThere sa) eq =
    slotAtEndKind sig g (EType KType : ps) slots xs kos es (ArgTy x : env) wf (EnvType kx scK eok) rest sa eq
slotAtEndKind sig g ps (SEx (KTy a) : slots) (x : xs) kos es env (WfSlotsEx _ scK wf) eok (SlotsEx kx rest) (SAExKThere sa) eq =
    slotAtEndKind sig g (EType (KTy a) : ps) slots xs kos es (ArgTy x : env) wf (EnvType kx scK eok) rest sa eq
slotAtEndKind sig g ps (SEx k0 : slots) (x : xs) kos es env (WfSlotsEx _ scK wf) eok (SlotsEx kx rest) (SAExArrThere hk sa) eq =
    case hk of
        HKFun -> slotAtEndKind sig g (EType k0 : ps) slots xs kos es (ArgTy x : env) wf (EnvType kx scK eok) rest sa eq
        HKCoFun -> slotAtEndKind sig g (EType k0 : ps) slots xs kos es (ArgTy x : env) wf (EnvType kx scK eok) rest sa eq
slotAtEndKind sig g ps (SEq k1 _ (MkEqn l _) : _) _ _ _ env (WfSlotsEq wrk1 _ kl _ scK1 _ scL _ _) eok (SlotsEq _ _) SAEqL Refl =
    paramsAnyKind sig g ps env l k1 eok scK1 scL wrk1 kl
slotAtEndKind sig g ps (SEq _ k2 (MkEqn _ rt) : _) _ _ _ env (WfSlotsEq _ wrk2 _ kr _ scK2 _ scR _) eok (SlotsEq _ _) SAEqR Refl =
    paramsAnyKind sig g ps env rt k2 eok scK2 scR wrk2 kr
slotAtEndKind sig g ps (SEq _ _ (MkEqn l rt) : slots) xs (RANom c : kos) es env (WfSlotsEq _ _ _ _ _ _ scL scR wf) eok (SlotsEq dc rest) (SAEqThere sa) eq =
    slotAtEndKind sig g (ECoer l rt : ps) slots xs kos es (ArgCo c : env) wf (EnvCo (Is c) dc scL scR eok) rest sa eq
slotAtEndKind sig g ps (SEqR (MkEqn l _) : _) _ _ _ env (WfSlotsEqR kl _ scL _ _) eok (SlotsEqR _ _) SAEqLRep Refl =
    ExistsKind (paramsKind sig g ps env l eok scL kl)
slotAtEndKind sig g ps (SEqR (MkEqn _ rt) : _) _ _ _ env (WfSlotsEqR _ kr _ scR _) eok (SlotsEqR _ _) SAEqRRep Refl =
    ExistsKind (paramsKind sig g ps env rt eok scR kr)
slotAtEndKind sig g ps (SEqR _ : slots) xs (_ : kos) es env (WfSlotsEqR _ _ _ _ wf) eok (SlotsEqR _ rest) (SAEqThereRep sa) eq =
    slotAtEndKind sig g ps slots xs kos es env wf eok rest sa eq
slotAtEndKind sig g ps (SPrimField _ : slots) xs kos (_ : es) env (WfSlotsPrim wf) eok (SlotsPrim _ rest) (SAPrimThere sa) eq =
    slotAtEndKind sig g ps slots xs kos es env wf eok rest sa eq
slotAtEndKind sig g ps (SSizeOrd rel s l _ : _) _ _ _ env (WfSlotsSizeOrd kl _ scL _ _) eok (SlotsSizeOrd _ _) SASizeOrdL Refl =
    ExistsKind (paramsSizeOrdLeftKind sig g ps env l rel s eok scL kl)
slotAtEndKind sig g ps (SSizeOrd _ s _ rt : _) _ _ _ env (WfSlotsSizeOrd _ kr _ scR _) eok (SlotsSizeOrd _ _) SASizeOrdR Refl =
    ExistsKind (paramsSizeSortKind sig g ps env rt s eok scR kr)
slotAtEndKind sig g ps (SSizeOrd _ _ _ _ : slots) xs (_ : kos) es env (WfSlotsSizeOrd _ _ _ _ wf) eok (SlotsSizeOrd _ rest) (SASizeOrdThere sa) eq =
    slotAtEndKind sig g ps slots xs kos es env wf eok rest sa eq
slotAtEndKind sig g ps (SField _ f : _) _ _ _ env (WfSlotsField _ _ kf scF _) eok (SlotsField _ _) SAFieldHere Refl =
    ExistsKind (paramsKind sig g ps env f eok scF kf)
slotAtEndKind sig g ps (SField _ f : slots) xs kos (e : es) env (WfSlotsField _ _ _ scF wf) eok (SlotsField de rest) (SAFieldThere sa) eq =
    slotAtEndKind sig g (ERet f : ps) slots xs kos es (ArgTy (reflect e) : env) wf (EnvRet (Is e) de scF eok) rest sa eq

-- | Recover the constructor list of an algebraic declaration as a retained value.
algConsVal :: foreach (sig :: Sig) -> LookupAlg sig d ks cs -> Is cs
algConsVal sig (LookupAlg ld alg) = case lookupVal sig ld of
    Is decl -> case alg of
        AlgInd -> case decl of MkDecl _ cs -> Is cs
        AlgCo -> case decl of MkCoDecl _ cs -> Is cs

-- | Compute both endpoint kindings for 'CFieldR' and 'RCField' in @relCtx g@.
fieldEndKinds ::
    forall d ks cs slots k f r u1 u2 ts1 ts2 t1 t2.
    foreach (sig :: Sig) (g :: List Entry) (j :: Nat) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (rco :: RCo) ->
    WfSig sig ->
    RCoHas sig g rco u1 u2 ->
    CoEndKinds sig (relCtx g) u1 u2 ->
    tConSpine u1 :~: IsConSpine d ts1 ->
    tConSpine u2 :~: IsConSpine d ts2 ->
    LookupAlg sig d ks cs ->
    Lookup cs j (MkCon slots) ->
    sameLenKinds ks ts1 :~: True ->
    sameLenKinds ks ts2 :~: True ->
    SlotAt slots k f r ->
    SlotsOkM Irrel sig g slots xs kos es (tyArgs (revTys ts1)) ->
    instSlotAt slots k (tyArgs (revTys ts1)) xs kos es :~: Just t1 ->
    instSlotAt
        slots
        k
        (tyArgs (revTys ts2))
        (pushXsOrdR (slotOrder slots) j rco xs Zero xs kos es)
        (pushKosOrdR (slotOrder slots) j rco xs Zero kos es kos es)
        (pushEsOrdR (slotOrder slots) j rco xs Zero kos es kos es)
        :~: Just t2 ->
    CoEndKinds sig (relCtx g) t1 t2
fieldEndKinds sig g j xs kos es rco ws drco (CoEndKinds hu1 hu2) eqSp1 eqSp2 ld lc sl1 sl2 sa okAll eq1 eq2 =
    case rcoEnds sig g rco drco of
        Is2 u1 u2 -> case isConSpineVal (tConSpine u1) eqSp1 of
            Is2 d' ts1 -> case isConSpineVal (tConSpine u2) eqSp2 of
                Is2 _ ts2 -> case tConSpineSound u1 eqSp1 of
                    Refl -> case tConSpineSound u2 eqSp2 of
                        Refl -> case algKinds sig ld of
                            Is ks' -> case wfConAt (wfAlgAt ws ld) lc of
                                WfCon wfSlots ->
                                    let wfKs = wfKindsAt ws ld
                                        ka1 = kArgsFromSameLen d' ks' ts1 ld sl1 hu1
                                        ka2 = kArgsFromSameLen d' ks' ts2 ld sl2 hu2
                                        eok1 = kargsToEnvOk @Irrel @sig @(relCtx g) [] ks' wfKs EnvNil ka1
                                        eok2 = kargsToEnvOk @Irrel @sig @(relCtx g) [] ks' wfKs EnvNil ka2
                                        okRel = relWkSlotsOkM g okAll
                                        drcoRel = relWkRCo g drco
                                     in case algConsVal sig ld of
                                            Is cs' -> case lookupVal cs' lc of
                                                Is (MkCon slots') ->
                                                    case pushXsOrdRSlotOrder slots' j rco xs Zero xs kos es of
                                                        Refl -> case pushKosOrdRSlotOrder slots' j rco xs Zero kos es kos es of
                                                            Refl -> case pushEsOrdRSlotOrder slots' j rco xs Zero kos es kos es of
                                                                Refl ->
                                                                    let ok2 =
                                                                            pushSlotsOkR
                                                                                sig
                                                                                (relCtx g)
                                                                                slots'
                                                                                slots'
                                                                                xs
                                                                                kos
                                                                                es
                                                                                xs
                                                                                kos
                                                                                es
                                                                                (tyArgs (revTys ts1))
                                                                                (tyArgs (revTys ts2))
                                                                                (paramCtx ks')
                                                                                Zero
                                                                                ts1
                                                                                ts2
                                                                                rco
                                                                                j
                                                                                okRel
                                                                                drcoRel
                                                                                (tConSpineConApp d' ts1)
                                                                                (tConSpineConApp d' ts2)
                                                                                ld
                                                                                lc
                                                                                sl1
                                                                                sl2
                                                                                SPZ
                                                                                SPZ
                                                                                eok2
                                                                                wfSlots
                                                                                okRel
                                                                     in case slotAtEndKind sig (relCtx g) (paramCtx ks') slots' xs kos es (tyArgs (revTys ts1)) wfSlots eok1 okRel sa eq1 of
                                                                            ExistsKind ht1 ->
                                                                                case slotAtEndKind
                                                                                    sig
                                                                                    (relCtx g)
                                                                                    (paramCtx ks')
                                                                                    slots'
                                                                                    (pushXsOrdR (slotOrder slots') j rco xs Zero xs kos es)
                                                                                    (pushKosOrdR (slotOrder slots') j rco xs Zero kos es kos es)
                                                                                    (pushEsOrdR (slotOrder slots') j rco xs Zero kos es kos es)
                                                                                    (tyArgs (revTys ts2))
                                                                                    wfSlots
                                                                                    eok2
                                                                                    ok2
                                                                                    sa
                                                                                    eq2 of
                                                                                    ExistsKind ht2 -> CoEndKinds ht1 ht2

-- | Regularity for 'SizeOrdHas': every derived size ordering predicate has kind @KUnboxed ZeroBitRep@.
sizeOrdRegularity ::
    foreach (sig :: Sig) (g :: List Entry) ->
    WfCtx sig g ->
    SizeOrdHas sig g ev p ->
    HasKind sig (relCtx g) p (KUnboxed ZeroBitRep)
sizeOrdRegularity sig g wg (SO_Var l) = case lookupEntryWf sig g wg l of
    SizeOrdEntry _ kp -> relWkKind g kp
sizeOrdRegularity _ g _ (SO_CastLt _ _ _ ki2 kj2) = KSizeLt (relWkKind g ki2) (relWkKind g kj2)
sizeOrdRegularity _ g _ (SO_CastLe _ _ _ ki2 kj2) = KSizeLe (relWkKind g ki2) (relWkKind g kj2)
sizeOrdRegularity _ g _ (SO_ReflLe ki) = let ki' = relWkKind g ki in KSizeLe ki' ki'
sizeOrdRegularity _ g _ (SO_ZeroLe ki) = KSizeLe KSize0 (relWkKind g ki)
sizeOrdRegularity _ g _ (SO_UpLt ki) = let ki' = relWkKind g ki in KSizeLt ki' (KSizeUp ki')
sizeOrdRegularity sig g wg (SO_TransLe e1 e2) = case (sizeOrdRegularity sig g wg e1, sizeOrdRegularity sig g wg e2) of
    (KSizeLe ki _, KSizeLe _ km) -> KSizeLe ki km
sizeOrdRegularity sig g wg (SO_TransLt e1 e2) = case (sizeOrdRegularity sig g wg e1, sizeOrdRegularity sig g wg e2) of
    (KSizeLt ki _, KSizeLt _ km) -> KSizeLt ki km
sizeOrdRegularity sig g wg (SO_TransLtLe e1 e2) = case (sizeOrdRegularity sig g wg e1, sizeOrdRegularity sig g wg e2) of
    (KSizeLt ki _, KSizeLe _ km) -> KSizeLt ki km
sizeOrdRegularity sig g wg (SO_TransLeLt e1 e2) = case (sizeOrdRegularity sig g wg e1, sizeOrdRegularity sig g wg e2) of
    (KSizeLe ki _, KSizeLt _ km) -> KSizeLt ki km
sizeOrdRegularity sig g wg (SO_LtToLe e) = case sizeOrdRegularity sig g wg e of
    KSizeLt ki kj -> KSizeLe ki kj
sizeOrdRegularity sig g wg (SO_UpMonoLe e) = case sizeOrdRegularity sig g wg e of
    KSizeLe ki kj -> KSizeLe (KSizeUp ki) (KSizeUp kj)
sizeOrdRegularity sig g wg (SO_UpMonoLt e) = case sizeOrdRegularity sig g wg e of
    KSizeLt ki kj -> KSizeLt (KSizeUp ki) (KSizeUp kj)
sizeOrdRegularity sig g wg (SO_LtUp e) = case sizeOrdRegularity sig g wg e of
    KSizeLt ki (KSizeUp kj) -> KSizeLe ki kj
sizeOrdRegularity sig g wg (SO_UpLe e) = case sizeOrdRegularity sig g wg e of
    KSizeLe (KSizeUp ki) kj -> KSizeLt ki kj
sizeOrdRegularity _ g _ (SO_MaxL ki kj) = let ki' = relWkKind g ki; kj' = relWkKind g kj in KSizeLe ki' (KSizeMax ki' kj')
sizeOrdRegularity _ g _ (SO_MaxR ki kj) = let ki' = relWkKind g ki; kj' = relWkKind g kj in KSizeLe kj' (KSizeMax ki' kj')
sizeOrdRegularity sig g wg (SO_MaxLubLe e1 e2) = case (sizeOrdRegularity sig g wg e1, sizeOrdRegularity sig g wg e2) of
    (KSizeLe ki km, KSizeLe kj _) -> KSizeLe (KSizeMax ki kj) km
sizeOrdRegularity sig g wg (SO_MaxLubLt e1 e2) = case (sizeOrdRegularity sig g wg e1, sizeOrdRegularity sig g wg e2) of
    (KSizeLt ki km, KSizeLt kj _) -> KSizeLt (KSizeMax ki kj) km
sizeOrdRegularity _ g _ (SO_FinInf ki) = KSizeLt (relWkKind g ki) KSizeInfty
sizeOrdRegularity _ g _ (SO_LeInf kx) = KSizeLe (relWkKind g kx) KSizeInfty
sizeOrdRegularity _ g _ (SO_ExtZeroLe kx) = KSizeLe (KSizeFin KSize0) (relWkKind g kx)
sizeOrdRegularity sig g wg (SO_FinMonoLe e) = case sizeOrdRegularity sig g wg e of
    KSizeLe ki kj -> KSizeLe (KSizeFin ki) (KSizeFin kj)
sizeOrdRegularity sig g wg (SO_FinUnpackLe e) = case sizeOrdRegularity sig g wg e of
    KSizeLe (KSizeFin ki) (KSizeFin kj) -> KSizeLe ki kj
sizeOrdRegularity sig g wg (SO_FinLt e) = case sizeOrdRegularity sig g wg e of
    KSizeLt ki kj -> KSizeLt ki (KSizeFin kj)
sizeOrdRegularity sig g wg (SO_FinUnpackLt e) = case sizeOrdRegularity sig g wg e of
    KSizeLt ki (KSizeFin kj) -> KSizeLt ki kj
sizeOrdRegularity sig g wg (SO_ExtLtToLe e) = case sizeOrdRegularity sig g wg e of
    KSizeLt ki kx -> KSizeLe (KSizeFin ki) kx
sizeOrdRegularity sig g wg (SO_ExtUpLe e) = case sizeOrdRegularity sig g wg e of
    KSizeLe (KSizeFin (KSizeUp ki)) kx -> KSizeLt ki kx
sizeOrdRegularity sig g wg (SO_ExtLtToUpLe e) = case sizeOrdRegularity sig g wg e of
    KSizeLt ki kx -> KSizeLe (KSizeFin (KSizeUp ki)) kx
sizeOrdRegularity sig g wg (SO_ExtMaxLubLe e1 e2) = case (sizeOrdRegularity sig g wg e1, sizeOrdRegularity sig g wg e2) of
    (KSizeLe (KSizeFin ki) kx, KSizeLe (KSizeFin kj) _) -> KSizeLe (KSizeFin (KSizeMax ki kj)) kx

-- | Regularity for 'SizeSubHas': both endpoints of a directed size subtyping witness have kind 'KType'.
sizeSubRegularity ::
    foreach (sig :: Sig) (g :: List Entry) ->
    WfCtx sig g ->
    SizeSubHas sig g sc a b ->
    SizeSubEndKinds sig (relCtx g) a b
sizeSubRegularity sig g wg (SSubVarEv l) = case lookupEntryWf sig g wg l of
    SizeSubEntry ka kb -> SizeSubEndKinds (relWkKind g ka) (relWkKind g kb)
sizeSubRegularity _ g _ (SSubCast _ _ _ ka2 kb2) = SizeSubEndKinds (relWkKind g ka2) (relWkKind g kb2)
sizeSubRegularity _ g _ (SSubRefl ka) = let ka' = relWkKind g ka in SizeSubEndKinds ka' ka'
sizeSubRegularity sig g wg (SSubTrans s1 s2) = case (sizeSubRegularity sig g wg s1, sizeSubRegularity sig g wg s2) of
    (SizeSubEndKinds ka _, SizeSubEndKinds _ kc) -> SizeSubEndKinds ka kc
sizeSubRegularity _ g _ (SSubFun km kmp ka1 ka2 kb1 kb2 _ _) =
    SizeSubEndKinds
        (KArr (relWkKind g km) (relWkKind g kmp) (relWkKind g ka1) (relWkKind g kb1))
        (KArr (relWkKind g km) (relWkKind g kmp) (relWkKind g ka2) (relWkKind g kb2))
sizeSubRegularity _ g _ (SSubDelay hmf1 hmf2 hi hk hf hh _ _) =
    SizeSubEndKinds
        (KDelayed (relWkKind g hmf1) (relWkKind g hi) (relWkKind g hf))
        (KDelayed (relWkKind g hmf2) (relWkKind g hk) (relWkKind g hh))
sizeSubRegularity _ g _ (SSubCov _ _ _ h1 h2 _ _ _ _) = SizeSubEndKinds (relWkKind g h1) (relWkKind g h2)
sizeSubRegularity _ g _ (SSubContra _ _ _ h1 h2 _ _ _ _) = SizeSubEndKinds (relWkKind g h1) (relWkKind g h2)

-- | Regularity for 'CloseCoTargetOk': the closed @∞@-indexed target type has kind 'KType'.
closeCoInftyKind ::
    foreach (sig :: Sig) (g :: List Entry) ->
    CloseCoTargetOk sig g tgt ->
    HasKind sig (relCtx g) (closeCoInftyTy tgt) KType
closeCoInftyKind _ g (CCTOkCon _ _ _ hk _ _) = relWkKind g hk
closeCoInftyKind _ g (CCTOkDelay hmf hf) = KDelayed (relWkKind g hmf) KSizeInfty (relWkKind g hf)
closeCoInftyKind sig g (CCTOkArr km kmp ka rest) =
    KArr (relWkKind g km) (relWkKind g kmp) (relWkKind g ka) (closeCoInftyKind sig g rest)

-- | Typing regularity: every well-typed expression has a well-formed 'RuntimeType' in @relCtx g@.
typeRegularity ::
    forall em a.
    foreach (sig :: Sig) (g :: List Entry) ->
    WfCtx sig g ->
    foreach (e :: Expr) ->
    HasTypeM em sig g e a ->
    RuntimeType sig (relCtx g) a
typeRegularity sig g wg _ (TyVar l) = relWkRuntime g (lookupTermRuntime sig g wg l)
typeRegularity sig g wg _ (TyVarR l) = relWkRuntime g (lookupRetRuntime sig g wg l)
typeRegularity sig g wg _ (TyVarTR l) = relWkRuntime g (lookupRelRuntime sig g wg l)
typeRegularity _ g _ _ (TyIdxFamily _ _ kr) = LiftedResult (relWkKind g kr)
typeRegularity _ _ _ _ TyMatch = LiftedResult KMatchability
typeRegularity _ _ _ _ TyMultOne = LiftedResult KMultiplicity
typeRegularity _ _ _ _ TyMultMany = LiftedResult KMultiplicity
typeRegularity _ _ _ _ (TyMultMul _ _) = LiftedResult KMultiplicity
typeRegularity _ _ _ _ TySize0 = LiftedResult KSize
typeRegularity _ _ _ _ (TySizeUp _) = LiftedResult KSize
typeRegularity _ _ _ _ (TySizeMax _ _) = LiftedResult KSize
typeRegularity _ _ _ _ (TySizeFin _) = LiftedResult KExtSize
typeRegularity _ _ _ _ TySizeInfty = LiftedResult KExtSize
typeRegularity _ _ _ _ TyLit = PrimitiveResult
typeRegularity sig g wg (ELam tm mp a body) (TyLam kmp ka dbody fr) =
    case typeOfD sig (ETerm a : g) body dbody of
        Is b ->
            LiftedResult
                ( lambdaResult
                    sig
                    (relCtx g)
                    tm
                    mp
                    a
                    b
                    (relWkKind g kmp)
                    (relWkKind g ka)
                    fr
                    (typeRegularity sig (ETerm a : g) (ExtendCtx (TermEntry (LiftedResult ka)) wg) body dbody)
                )
typeRegularity sig g _ (ELamR tm vis mp a body) (TyLamR kmp ka kb dbody) =
    case typeOfD sig (ERet a : g) body dbody of
        Is b -> LiftedResult (relWkKind g (retainedResult sig g tm vis mp a b kmp ka kb))
typeRegularity sig g wg (EApp f _) (TyApp df _) = appResult (typeRegularity sig g wg f df)
typeRegularity sig g wg (EApp f arg) (TyAppR df de) =
    case typeOfD sig g f df of
        Is (TPi _ _ _ a b) ->
            LiftedResult (appRetResult sig (relCtx g) a b arg (relWk g de) (typeRegularity sig g wg f df))
typeRegularity _ g _ _ (TyTLam wk kb _) = LiftedResult (relWkKind g (KAll (KTm TyMatch Refl) wk kb))
typeRegularity sig g wg (ETApp f t) (TyTApp df kt) =
    case typeOfD sig g f df of
        Is (TAll _ _ k b) ->
            LiftedResult (appTypeResult sig (relCtx g) k b t (relWkKind g kt) (typeRegularity sig g wg f df))
typeRegularity _ g _ _ (TyCoLam wrk1 wrk2 kt1 kt2 kb _) = LiftedResult (relWkKind g (KCoArr wrk1 wrk2 kt1 kt2 kb))
typeRegularity _ g _ _ (TyCoLamR kt1 kt2 kb _) = LiftedResult (relWkKind g (KCoArrR kt1 kt2 kb))
typeRegularity _ g _ _ (TyPack ks _ _) = LiftedResult (relWkKind g ks)
typeRegularity sig g wg (EUnpack _ (TExists _ k b) _ r body) (TyUnpack _ _ (KExists wk kb) _ dbody) =
    let rb = typeRegularity sig (ETerm b : EType k : g) (ExtendCtx (TermEntry (LiftedResult kb)) (ExtendCtx (TypeEntry wk) wg)) body dbody
     in runtimeStrengthenShift
            sig
            Zero
            (relCtx g)
            r
            InsZ
            (runtimeStrengthenShift sig Zero (relCtx (EType k : g)) (shiftTy Zero r) InsZ rb)
typeRegularity sig g _ (EPrivateField (TExists _ k b) orig _) (TyPrivateField trk ks dorig _ _) =
    case relIdem g of
        Refl -> case relWkKind g ks of
            KExists _ kb ->
                LiftedResult
                    ( schemaResult
                        sig
                        (relCtx g)
                        k
                        b
                        (THidden orig)
                        kb
                        (KHidden trk (relWk g dorig))
                    )
typeRegularity _ g _ _ (TyObservedCase _ _ _ _ _ _ _ _ r _) = relWkRuntime g r
typeRegularity sig g _ (EObservedField (TExists _ k b) _ terminal) (TyObservedField pw _ dterm _) =
    case pw of
        BareWitness _ -> case terminal of
            EPack _ w _ -> case dterm of
                TyPack ks kw _ -> case relWkKind g ks of
                    KExists _ kb -> LiftedResult (schemaResult sig (relCtx g) k b w kb (relWkKind g kw))
        CastWitness val tags -> case terminal of
            ECastR (EPack (TExists f1 k1 b1) w e) co -> case dterm of
                TyCastR dp@(TyPack _ kw _) drco ks2 ->
                    case relWkKind g ks2 of
                        ks2'@(KExists wk2 kb2) ->
                            case pushedParts f1 k1 b1 k b w e co of
                                Is2 w2 _ ->
                                    let dm = RCPackKind (relWkValue g val) (relWk g dp) ks2' (relWkRCo g drco)
                                        marker = RCoPackPush (TAll ModeP (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll ModeP (TTm (EMatch Unmatchable)) k TMatchability) (EPack (TExists f1 k1 b1) w e) co
                                        kw2 = knownPackWitnessOpen (relCtx g) k w marker wk2 tags (relWkKind g kw) dm
                                     in LiftedResult (schemaResult sig (relCtx g) k b w2 kb2 kw2)
typeRegularity _ g _ _ (TyUnpackNested _ _ _ _ _ _ r _) = relWkRuntime g r
typeRegularity _ g _ _ (TyUnpackCase _ _ _ _ _ _ r _) = relWkRuntime g r
typeRegularity sig g wg (EUnpackPack _ (TExists _ k schema) _ _ body) (TyUnpackPack _ (Is r) (TyPack (KExists wk kb) _ _) dbody) =
    let rb = typeRegularity sig (ETerm schema : EType k : g) (ExtendCtx (TermEntry (LiftedResult kb)) (ExtendCtx (TypeEntry wk) wg)) body dbody
     in runtimeStrengthenShift
            sig
            Zero
            (relCtx g)
            r
            InsZ
            (runtimeStrengthenShift sig Zero (relCtx (EType k : g)) (shiftTy Zero r) InsZ rb)
typeRegularity sig g wg (ECoApp f co) (TyCoApp df dc) =
    case typeOfD sig g f df of
        Is (TCoArr _ _ t1 t2 b) ->
            LiftedResult (appCoResult sig (relCtx g) t1 t2 b co (relWkCo g dc) (typeRegularity sig g wg f df))
typeRegularity sig g wg (ECoAppR f co) (TyCoAppR df dc) =
    case typeOfD sig g f df of
        Is (TCoArrR t1 t2 b) ->
            LiftedResult (appRCoResult sig (relCtx g) t1 t2 b co (relWkRCo g dc) (typeRegularity sig g wg f df))
typeRegularity _ _ _ _ (TyCastPrim _ _) = PrimitiveResult
typeRegularity _ g _ _ (TyCast _ _ kt2) = LiftedResult (relWkKind g kt2)
typeRegularity _ g _ _ (TyCastSolo _ _ kf) = SoloResult (relWkKind g kf)
typeRegularity _ g _ _ (TyCastRSolo _ _ kf) = SoloResult (relWkKind g kf)
typeRegularity _ _ _ _ (TyCastRPrim _ _) = PrimitiveResult
typeRegularity _ g _ _ (TyCastR _ _ kt2) = LiftedResult (relWkKind g kt2)
typeRegularity sig g wg (ESubMult e sc) (TySubMult de dsc) =
    subMultRuntime sig (relCtx g) sc (typeRegularity sig g wg e de) (relWkSubMult g dsc)
typeRegularity sig g _ (ECon d _ ts _ _ _ _) (TyCon ld _ kts _) = case ld of
    LookupAlg ld0 alg -> case lookupVal sig ld0 of
        Is decl -> case alg of
            AlgInd -> case decl of MkDecl ks _ -> LiftedResult (kArgsToKind d ts ks Refl ld0 (relWkKArgs g kts))
            AlgCo -> case decl of MkCoDecl ks _ -> LiftedResult (kArgsToKind d ts ks Refl ld0 (relWkKArgs g kts))
typeRegularity _ g _ _ (TyCaseMatch _ r _ _) = relWkRuntime g r
typeRegularity _ g _ _ (TySolo kf _) = SoloResult (relWkKind g kf)
typeRegularity _ g _ _ (TyCaseSolo _ _ _ kr) = LiftedResult (relWkKind g kr)
typeRegularity _ _ _ _ (TyIntAdd _ _) = PrimitiveResult
typeRegularity _ g _ _ (TyCaseLit _ r _ _ _) = relWkRuntime g r
typeRegularity _ g _ _ (TyCase _ _ _ _ r _) = relWkRuntime g r
typeRegularity _ g _ _ (TyCaseR _ _ _ _ _ _ kr _) = LiftedResult (relWkKind g kr)
typeRegularity sig g wg (ELet _ a _ body) (TyLet _ ka _ dbody fr _) =
    case typeOfD sig (ETerm a : g) body dbody of
        Is r ->
            lowerFreshTerm
                sig
                (relCtx g)
                a
                r
                (relWkKind g ka)
                fr
                (typeRegularity sig (ETerm a : g) (ExtendCtx (TermEntry (LiftedResult ka)) wg) body dbody)
typeRegularity _ g _ _ (TyFix ka _) = LiftedResult (relWkKind g ka)
typeRegularity _ g _ _ (TyAbsurd _ _ kr) = LiftedResult (relWkKind g kr)
typeRegularity _ g _ _ (TySizeOrdLam _ kp _ kr _) = LiftedResult (KSizeArr (relWkKind g kp) (relWkKind g kr))
typeRegularity _ g _ _ (TySizeSubLam ka kb _ kr _) = LiftedResult (KSizeArr (KSizeSub (relWkKind g ka) (relWkKind g kb)) (relWkKind g kr))
typeRegularity sig g wg (ESizeOrdApp f _) (TySizeOrdApp df _) = case typeRegularity sig g wg f df of
    LiftedResult (KSizeArr _ kr) -> LiftedResult kr
typeRegularity sig g wg (ESizeSubApp f _) (TySizeSubApp df _) = case typeRegularity sig g wg f df of
    LiftedResult (KSizeArr _ kr) -> LiftedResult kr
typeRegularity _ g _ _ (TyDelay hmf hi hf _) = LiftedResult (KDelayed (relWkKind g hmf) (relWkKind g hi) (relWkKind g hf))
typeRegularity sig g wg (EForce j _ d) (TyForce dd hj _) = case typeRegularity sig g wg d dd of
    LiftedResult (KDelayed _ _ hf) -> LiftedResult (KApp hf (relWkKind g hj) TRKType)
typeRegularity sig g wg _ (TyCoerceSize _ dsc) = case sizeSubRegularity sig g wg dsc of
    SizeSubEndKinds _ kb -> LiftedResult kb
typeRegularity sig g _ _ (TyCloseCo ct _) = LiftedResult (closeCoInftyKind sig g ct)

-- | Lemmas C.44 and C.89 (kind coercions): both endpoints of a kind coercion are well formed in @relCtx g@.
kcoRegularity ::
    foreach (sig :: Sig) (g :: List Entry) (kco :: KCo) ->
    WfSig sig ->
    WfCtx sig g ->
    KCoHas sig g kco k1 k2 ->
    KCoEndWfs sig (relCtx g) k1 k2
kcoRegularity _ g _ _ _ (KCRefl wk) = let wk' = relWkWfKind g wk in KCoEndWfs wk' wk'
kcoRegularity sig g (KCoSym kc) ws wg (KCSym dk) = case kcoRegularity sig g kc ws wg dk of
    KCoEndWfs w1 w2 -> KCoEndWfs w2 w1
kcoRegularity sig g (KCoTrans kc1 kc2) ws wg (KCTrans d1 d2) =
    case (kcoRegularity sig g kc1 ws wg d1, kcoRegularity sig g kc2 ws wg d2) of
        (KCoEndWfs w1 _, KCoEndWfs _ w3) -> KCoEndWfs w1 w3
kcoRegularity _ g _ _ _ (KCTy w1 w2 _) = KCoEndWfs (relWkWfKind g w1) (relWkWfKind g w2)
kcoRegularity sig g (KCoFunK _ kc1 kc2) _ _ (KCFun skt _ km1 km2 d1 wk1 wk2 wkb1 wkb2 trk1 trk2 d2) =
    case kcoEnds sig g kc1 d1 of
        Is2 k1a k2a -> case kcoEnds sig (EType k1a : g) kc2 d2 of
            Is2 _ k2b ->
                KCoEndWfs
                    (relWkWfKind g (WfKFun km1 wk1 wkb1 trk1))
                    ( relWkWfKind
                        g
                        (WfKFun km2 wk2 (adjustFunBodyWfKind sig g k1a k2a kc1 k2b skt wk1 d1 wkb2) (typeRetKindAdjust k1a kc1 k2b trk2))
                    )
kcoRegularity sig g (KCoCoFun e1 e2 kc) _ _ (KCCoFun kt1 ks1 kt2 ks2 wkb1 wkb2 trk1 trk2 d1 d2 dk _) =
    case coEnds sig g e1 d1 of
        Is2 t1 t2 -> case coEnds sig g e2 d2 of
            Is2 s1 s2 -> case kcoEnds sig (ECoer t1 s1 : g) kc dk of
                Is2 _ kb2 ->
                    KCoEndWfs
                        (relWkWfKind g (WfKCoFun kt1 ks1 wkb1 trk1))
                        ( relWkWfKind
                            g
                            ( WfKCoFun
                                kt2
                                ks2
                                (adjustCoFunBodyWfKind sig g t1 s1 t2 s2 e1 e2 kb2 d1 d2 wkb2)
                                (typeRetKindInstCo kb2 (CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2))) trk2)
                            )
                        )
kcoRegularity sig g (KCoAllDom rco) ws wg (KCAllDom dr) = case rcoRegularity sig g rco ws wg dr of
    CoEndKinds (KAll _ wk1 _) (KAll _ wk2 _) -> KCoEndWfs wk1 wk2
kcoRegularity _ g _ _ _ (KCKind _ _ wk1 wk2 _) = KCoEndWfs (relWkWfKind g wk1) (relWkWfKind g wk2)

-- | Project one argument kind from a kinded curried application spine.
spineArgKind ::
    foreach (f :: Ty) (ts :: List Ty) ->
    Lookup ts i a ->
    HasKind sig g (applyTyArgs f ts) k ->
    ExistsKind sig g a
spineArgKind _ [] l _ = case l of {}
spineArgKind f (a : as) LHere hk = case splitAppKind (TApp f a) as hk of
    SplitAppKind (KApp _ ka _) _ -> ExistsKind ka
spineArgKind f (a : as) (LThere l) hk = spineArgKind (TApp f a) as l hk

-- | Project one field kind from 'KFields'.
kfieldsArgKind ::
    foreach (fs :: List Ty) ->
    Lookup fs i a ->
    KFields sig g fs fts env ->
    ExistsKind sig g a
kfieldsArgKind [] l _ = case l of {}
kfieldsArgKind (_ : _) LHere (KFieldsCons ka _) = ExistsKind ka
kfieldsArgKind (_ : fs) (LThere l) (KFieldsCons _ rest) = kfieldsArgKind fs l rest

-- | Lemmas C.44 and C.89 (nominal coercions): both endpoints of a nominal coercion are well kinded in @relCtx g@.
coRegularity ::
    foreach (sig :: Sig) (g :: List Entry) (co :: Co) ->
    WfSig sig ->
    WfCtx sig g ->
    CoHas sig g co t1 t2 ->
    CoEndKinds sig (relCtx g) t1 t2
coRegularity _ g _ _ _ (CRefl kt) = let kt' = relWkKind g kt in CoEndKinds kt' kt'
coRegularity sig g (CoSym c) ws wg (CSym d) = case coRegularity sig g c ws wg d of
    CoEndKinds k1 k2 -> CoEndKinds k2 k1
coRegularity sig g (CoTrans c1 c2) ws wg (CTrans d1 d2) =
    case (coRegularity sig g c1 ws wg d1, coRegularity sig g c2 ws wg d2) of
        (CoEndKinds k1 _, CoEndKinds _ k3) -> CoEndKinds k1 k3
coRegularity sig g _ _ wg (CVar l) = case lookupEntryWf sig g wg l of
    NomEntry ka kb -> CoEndKinds (relWkKind g ka) (relWkKind g kb)
coRegularity sig g (CoFamily f _ ts _) ws _ (CFamily ld li ka _) =
    familyEndKinds sig (relCtx g) f ts ws ld li (relWkKArgs g ka)
coRegularity _ g _ _ _ (CFamilyCong ld _ ka kb) =
    CoEndKinds (KFamily ld (relWkKArgs g ka)) (KFamily ld (relWkKArgs g kb))
coRegularity sig g (CoFamily f _ ts _) ws _ (CFamilyIdx ld li ka _) =
    idxFamilyEndKinds sig (relCtx g) f ts ws ld li (relWkKArgs g ka)
coRegularity _ g _ _ _ (CFamilyIdxCong ld _ ka kb kra krb) =
    CoEndKinds
        (KIdxFamily ld (relWkKArgs g ka) (relWkKind g kra))
        (KIdxFamily ld (relWkKArgs g kb) (relWkKind g krb))
coRegularity _ g _ _ _ (CCon _ h1 h2) = CoEndKinds (relWkKind g h1) (relWkKind g h2)
coRegularity _ g _ _ _ (CApp _ _ h1 h2) = CoEndKinds (relWkKind g h1) (relWkKind g h2)
coRegularity _ g _ _ _ (CAppE _ _ d1 d2) = case relIdem g of
    Refl -> CoEndKinds (KTm d1 Refl) (KTm d2 Refl)
coRegularity _ g _ _ _ (CCApp _ h1 h2) = CoEndKinds (relWkKind g h1) (relWkKind g h2)
coRegularity sig g (CoAppL c) ws wg (CAppL _ d) = case coRegularity sig g c ws wg d of
    CoEndKinds (KApp kf1 _ _) (KApp kf2 _ _) -> CoEndKinds kf1 kf2
coRegularity sig g (CoAppR c) ws wg (CAppR _ d) = case coRegularity sig g c ws wg d of
    CoEndKinds (KApp _ ka1 _) (KApp _ ka2 _) -> CoEndKinds ka1 ka2
coRegularity _ g _ _ _ (CPro _ h1 h2) = CoEndKinds (relWkKind g h1) (relWkKind g h2)
coRegularity sig g (CoStep e e') _ _ (CStep st de' de) = case relIdem g of
    Refl -> CoEndKinds (KTm de (stepReflect e st)) (reflectKind sig (relCtx g) e' de')
coRegularity sig g (CoNth _ c) ws wg (CNthCon d eq1 eq2 l1 l2) =
    case coEnds sig g c d of
        Is2 u1 u2 -> case isConSpineVal (tConSpine u1) eq1 of
            Is2 d1 ts1 -> case isConSpineVal (tConSpine u2) eq2 of
                Is2 d2 ts2 -> case (tConSpineSound u1 eq1, tConSpineSound u2 eq2) of
                    (Refl, Refl) -> case coRegularity sig g c ws wg d of
                        CoEndKinds hu1 hu2 ->
                            case (spineArgKind (TCon d1) ts1 l1 hu1, spineArgKind (TCon d2) ts2 l2 hu2) of
                                (ExistsKind ht1, ExistsKind ht2) -> CoEndKinds ht1 ht2
coRegularity sig g (CoNth _ c) ws wg (CNthPro d l1 l2) =
    case coEnds sig g c d of
        Is2 (TPro _ _ _ fs1) (TPro _ _ _ fs2) -> case coRegularity sig g c ws wg d of
            CoEndKinds (KPro _ _ _ _ kfs1) (KPro _ _ _ _ kfs2) ->
                case (kfieldsArgKind fs1 l1 kfs1, kfieldsArgKind fs2 l2 kfs2) of
                    (ExistsKind hf1, ExistsKind hf2) -> CoEndKinds hf1 hf2
coRegularity _ g _ _ _ (CCaseR _ _ _ _ d1 d2) = case relIdem g of
    Refl -> CoEndKinds (KTm d1 Refl) (KTm d2 Refl)
coRegularity _ g _ _ _ (CCase _ _ _ d1 d2) = case relIdem g of
    Refl -> CoEndKinds (KTm d1 Refl) (KTm d2 Refl)
coRegularity sig g (CoCall f cs) _ _ (CCall ds d1 d2) =
    case coEndsArgsVal sig g cs ds of
        Is2 ts1 ts2 ->
            CoEndKinds
                (reflectKind sig (relCtx g) (applyArgs f (unreflects ts1)) d1)
                (reflectKind sig (relCtx g) (applyArgs f (unreflects ts2)) d2)
coRegularity _ g _ _ _ (CMultMul _ _ kp1 kp2 kq1 kq2) =
    CoEndKinds (KMultMul (relWkKind g kp1) (relWkKind g kq1)) (KMultMul (relWkKind g kp2) (relWkKind g kq2))
coRegularity sig g (CoSelMult c) ws wg (CSelMult v1 v2 d) = case coRegularity sig g c ws wg d of
    CoEndKinds h1 h2 -> CoEndKinds (multKind v1 h1) (multKind v2 h2)
coRegularity sig g (CoSelMultR r) ws wg (CSelMultR v1 v2 d) = case rcoRegularity sig g r ws wg d of
    CoEndKinds h1 h2 -> CoEndKinds (multKind v1 h1) (multKind v2 h2)
coRegularity _ g _ _ _ (CArr km _ kmp1 kmp2 _ ka1 ka2 _ rb1 rb2) =
    let km' = relWkKind g km
     in CoEndKinds
            (arrowRuntimeKind km' (relWkKind g kmp1) (relWkKind g ka1) (relWkRuntime g rb1))
            (arrowRuntimeKind km' (relWkKind g kmp2) (relWkKind g ka2) (relWkRuntime g rb2))
coRegularity _ g _ _ _ (CAll km wk kb1 kb2 _) =
    CoEndKinds (relWkKind g (KAll km wk kb1)) (relWkKind g (KAll km wk kb2))
coRegularity sig g (CoAllD _ _ kco cb) _ _ (CAllD skt _ km1 km2 dk wk1 wk2 kb1 kb2 db) =
    case kcoEnds sig g kco dk of
        Is2 k1 k2 -> case coEnds sig (EType k1 : g) cb db of
            Is2 _ b2 ->
                CoEndKinds
                    (relWkKind g (KAll km1 wk1 kb1))
                    (relWkKind g (KAll km2 wk2 (adjustAllBodyKind sig g k1 k2 kco b2 skt wk1 dk kb2)))
coRegularity _ g _ _ _ (CExists _ (KAll _ wk1 kb1) (KAll _ wk2 kb2)) =
    CoEndKinds (relWkKind g (KExists wk1 kb1)) (relWkKind g (KExists wk2 kb2))
coRegularity sig g (CoPi tm vl vr mp a c) _ _ (CPi _ kmp ka kb1 kb2 d) =
    case coEnds sig (ERet a : g) c d of
        Is2 b1 b2 ->
            CoEndKinds
                (relWkKind g (retainedKind sig g tm vl mp a b1 kmp ka kb1))
                (relWkKind g (retainedKind sig g tm vr mp a b2 kmp ka kb2))
coRegularity sig g (CoPiD tm vl vr cpi ca cb) _ _ (CPiD _ dcpi kmp1 kmp2 dca ka1 ka2 kb1 kb2 dcb) =
    case coEnds sig g cpi dcpi of
        Is2 mp1 mp2 -> case coEnds sig g ca dca of
            Is2 a1 a2 -> case coEnds sig (ERet a1 : g) cb dcb of
                Is2 b1 b2 ->
                    CoEndKinds
                        (relWkKind g (retainedKind sig g tm vl mp1 a1 b1 kmp1 ka1 kb1))
                        ( relWkKind
                            g
                            ( retainedKind
                                sig
                                g
                                tm
                                vr
                                mp2
                                a2
                                (instTm (shiftTy (Succ Zero) b2) (ECast (EVar Zero) (CoSym (shiftCo Zero ca))))
                                kmp2
                                ka2
                                (castBodyKind sig g a1 a2 ca b2 dca ka1 kb2)
                            )
                        )
coRegularity sig g (CoCoArr e1 e2 cb) ws wg (CCoArr kt1 ks1 kt2 ks2 kb1 kb2 d1 d2 db _) =
    case coEnds sig g e1 d1 of
        Is2 t1 t2 -> case coEnds sig g e2 d2 of
            Is2 s1 s2 -> case coEnds sig (ECoer t1 s1 : g) cb db of
                Is2 _ b2 ->
                    CoEndKinds
                        ( KCoArr
                            (kindRegularity sig g t1 ws wg kt1)
                            (kindRegularity sig g s1 ws wg ks1)
                            (relWkKind g kt1)
                            (relWkKind g ks1)
                            (relWkKind (ECoer t1 s1 : g) kb1)
                        )
                        ( KCoArr
                            (kindRegularity sig g t2 ws wg kt2)
                            (kindRegularity sig g s2 ws wg ks2)
                            (relWkKind g kt2)
                            (relWkKind g ks2)
                            (relWkKind (ECoer t2 s2 : g) (castCoArrBodyKind sig g t1 s1 t2 s2 e1 e2 b2 d1 d2 kb2))
                        )
coRegularity sig g (CoPiDom c) ws wg (CPiDom d) = case coRegularity sig g c ws wg d of
    CoEndKinds (KPi _ _ ka1 _) (KPi _ _ ka2 _) -> CoEndKinds ka1 ka2
coRegularity sig g (CoDom c) ws wg (CDom v1 v2 d) = case coRegularity sig g c ws wg d of
    CoEndKinds h1 h2 -> CoEndKinds (domainKind v1 h1) (domainKind v2 h2)
coRegularity _ g _ _ _ (CCod _ kb1 kb2 _) = CoEndKinds (relWkKind g kb1) (relWkKind g kb2)
coRegularity sig g (CoInst c arg) ws wg (CInst d darg kt1 kt2) =
    case coEnds sig g c d of
        Is2 (TAll _ _ k1 b1) (TAll _ _ k2 b2) -> case coEnds sig g arg darg of
            Is2 t1 t2 -> case coRegularity sig g c ws wg d of
                CoEndKinds (KAll _ _ kb1) (KAll _ _ kb2) ->
                    CoEndKinds
                        (schemaResult sig (relCtx g) k1 b1 t1 kb1 (relWkKind g kt1))
                        (schemaResult sig (relCtx g) k2 b2 t2 kb2 (relWkKind g kt2))
coRegularity sig g (CoInstR c arg) ws wg (CInstR d darg kt1 kt2) =
    case coEnds sig g c d of
        Is2 (TPi _ _ _ a1 b1) (TPi _ _ _ a2 b2) -> case coEnds sig g arg darg of
            Is2 t1 t2 -> case coRegularity sig g c ws wg d of
                CoEndKinds (KPi _ _ _ kb1) (KPi _ _ _ kb2) ->
                    let kt1' = relWkKind g kt1
                        kt2' = relWkKind g kt2
                     in case (relIdem g, kindedCanon t1 kt1', kindedCanon t2 kt2') of
                            (Refl, Refl, Refl) ->
                                CoEndKinds
                                    (kindSubst sig Zero (ERet a1 : relCtx g) (relCtx g) (RANom (CoRefl unitBody)) (unreflect t1) b1 (SZ (Is (ERet a1)) (HitRet (Is (unreflect t1)) (unreflectTyping (relCtx g) t1 kt1'))) kb1)
                                    (kindSubst sig Zero (ERet a2 : relCtx g) (relCtx g) (RANom (CoRefl unitBody)) (unreflect t2) b2 (SZ (Is (ERet a2)) (HitRet (Is (unreflect t2)) (unreflectTyping (relCtx g) t2 kt2'))) kb2)
coRegularity sig g (CoCoInst c c1 c2) ws wg (CCoInst d d1 d2) =
    case coEnds sig g c d of
        Is2 (TCoArr _ _ l1 r1 b1) (TCoArr _ _ l2 r2 b2) -> case coRegularity sig g c ws wg d of
            CoEndKinds (KCoArr _ _ _ _ kb1) (KCoArr _ _ _ _ kb2) ->
                CoEndKinds
                    (kindSubst sig Zero (ECoer l1 r1 : relCtx g) (relCtx g) (RANom c1) (ETy unitBody) b1 (SZ (Is (ECoer l1 r1)) (HitCoer (Is c1) (relWkCo g d1))) kb1)
                    (kindSubst sig Zero (ECoer l2 r2 : relCtx g) (relCtx g) (RANom c2) (ETy unitBody) b2 (SZ (Is (ECoer l2 r2)) (HitCoer (Is c2) (relWkCo g d2))) kb2)
coRegularity _ g _ _ _ (CGReflFun h@(KCast _ kh _)) = CoEndKinds (relWkKind g kh) (relWkKind g h)
coRegularity _ g _ _ _ (CGRefl kt1 _ kt2) = CoEndKinds (relWkKind g kt1) (relWkKind g kt2)
coRegularity sig g (CoFieldR j _ xs kos es rco) ws wg (CFieldR drco eq1 eq2 ld lc sl1 sl2 sa ok eqL eqR) =
    fieldEndKinds sig g j xs kos es rco ws drco (rcoRegularity sig g rco ws wg drco) eq1 eq2 ld lc sl1 sl2 sa ok eqL eqR
coRegularity sig g (CoCoArrL rco) ws wg (CCoArrL d) = case rcoRegularity sig g rco ws wg d of
    CoEndKinds (KCoArr _ _ kt1 _ _) (KCoArr _ _ ku1 _ _) -> CoEndKinds kt1 ku1
coRegularity sig g (CoCoArrR rco) ws wg (CCoArrR d) = case rcoRegularity sig g rco ws wg d of
    CoEndKinds (KCoArr _ _ _ kt2 _) (KCoArr _ _ _ ku2 _) -> CoEndKinds kt2 ku2
coRegularity sig g (CoKindDom kco) ws wg (CKindDom dk) = case kcoEnds sig g kco dk of
    Is2 (KTy _) (KTy _) -> case kcoRegularity sig g kco ws wg dk of
        KCoEndWfs w1 w2 ->
            let h1 = case w1 of
                    WfKTy ka1 -> ExistsKind ka1
                    WfKPrimIndex -> ExistsKind KPrim
                h2 = case w2 of
                    WfKTy ka2 -> ExistsKind ka2
                    WfKPrimIndex -> ExistsKind KPrim
             in case (h1, h2) of
                    (ExistsKind ka1, ExistsKind ka2) -> CoEndKinds ka1 ka2
coRegularity sig g (CoLam _ _ ca cb) _ _ (CLam kmp da ka1 ka2 db du1 fr1 du2 fr2) =
    case coEnds sig g ca da of
        Is2 a1 a2 -> case coEnds sig (ETerm a1 : g) cb db of
            Is2 _ u2 -> case typeOfD sig (ETerm a1 : relCtx g) (unreflect u2) du2 of
                Is r2 -> case relIdem g of
                    Refl ->
                        CoEndKinds
                            (KTm (TyLam (relWkKind g kmp) (relWkKind g ka1) du1 fr1) Refl)
                            (KTm (TyLam (relWkKind g kmp) (relWkKind g ka2) (adjustLamBodyTyFresh sig g a1 a2 ca (unreflect u2) r2 da ka1 du2 fr2) fr2) Refl)
coRegularity sig g (CoLamR _ _ _ _ ca cb) _ _ (CLamR _ kmp da ka1 ka2 db kr1 du1 kr2 du2) =
    case coEnds sig g ca da of
        Is2 a1 a2 -> case coEnds sig (ERet a1 : g) cb db of
            Is2 _ u2 -> case typeOfD sig (ERet a1 : relCtx g) (unreflect u2) du2 of
                Is r2 -> case relIdem g of
                    Refl ->
                        let kr2' = castBodyKind sig (relCtx g) a1 a2 ca r2 (relWkCo g da) (relWkKind g ka1) kr2
                            du2' = adjustLamRBodyTy sig g a1 a2 ca (unreflect u2) r2 da ka1 du2
                         in CoEndKinds
                                (KTm (TyLamR (relWkKind g kmp) (relWkKind g ka1) kr1 du1) Refl)
                                (KTm (TyLamR (relWkKind g kmp) (relWkKind g ka2) kr2' du2') Refl)
coRegularity sig g (CoTLam _ kco cb) _ _ (CTLam skt dk wk1 wk2 db kr1 du1 kr2 du2) =
    case kcoEnds sig g kco dk of
        Is2 k1 k2 -> case coEnds sig (EType k1 : g) cb db of
            Is2 _ u2 -> case typeOfD sig (EType k1 : relCtx g) (unreflect u2) du2 of
                Is r2 -> case relIdem g of
                    Refl ->
                        let kr2' = adjustAllBodyKind sig (relCtx g) k1 k2 kco r2 skt (relWkWfKind g wk1) (relWkKCo g dk) kr2
                            du2' = adjustTLamBodyTy sig g k1 k2 kco (unreflect u2) r2 skt wk1 dk du2
                         in CoEndKinds
                                (KTm (TyTLam (relWkWfKind g wk1) kr1 du1) Refl)
                                (KTm (TyTLam (relWkWfKind g wk2) kr2' du2') Refl)
coRegularity sig g (CoCoLam e1 e2 cb) ws wg (CCoLam kt1 ks1 kt2 ks2 d1 d2 db _ kr1 du1 kr2 du2) =
    case coEnds sig g e1 d1 of
        Is2 t1 t2 -> case coEnds sig g e2 d2 of
            Is2 s1 s2 -> case coEnds sig (ECoer t1 s1 : g) cb db of
                Is2 _ u2 -> case typeOfD sig (ECoer t1 s1 : relCtx g) (unreflect u2) du2 of
                    Is r2 -> case relIdem g of
                        Refl ->
                            let kr2' = castCoArrBodyKind sig (relCtx g) t1 s1 t2 s2 e1 e2 r2 (relWkCo g d1) (relWkCo g d2) kr2
                                du2' = adjustCoLamBodyTy sig g t1 s1 t2 s2 e1 e2 (unreflect u2) r2 d1 d2 du2
                             in CoEndKinds
                                    (KTm (TyCoLam (kindRegularity sig g t1 ws wg kt1) (kindRegularity sig g s1 ws wg ks1) (relWkKind g kt1) (relWkKind g ks1) kr1 du1) Refl)
                                    (KTm (TyCoLam (kindRegularity sig g t2 ws wg kt2) (kindRegularity sig g s2 ws wg ks2) (relWkKind g kt2) (relWkKind g ks2) kr2' du2') Refl)
coRegularity sig g (CoFix ca cb) _ _ (CFix da ka1 ka2 db du1 du2) =
    case coEnds sig g ca da of
        Is2 a1 a2 -> case coEnds sig (ETerm a1 : g) cb db of
            Is2 _ u2 -> case relIdem g of
                Refl ->
                    CoEndKinds
                        (KTm (TyFix (relWkKind g ka1) du1) Refl)
                        (KTm (TyFix (relWkKind g ka2) (adjustFixBodyTy sig g a1 a2 ca (unreflect u2) da ka1 ka2 du2)) Refl)
coRegularity sig g (CoLet mp ca _ cb) _ _ (CLet kmp da ka1 ka2 _ dv1 dv2 db du1 fr1 li1 du2 fr2 li2) =
    case coEnds sig g ca da of
        Is2 a1 a2 -> case coEnds sig (ETerm a1 : g) cb db of
            Is2 _ u2 -> case typeOfD sig (ETerm a1 : relCtx g) (unreflect u2) du2 of
                Is r2 -> case relIdem g of
                    Refl ->
                        CoEndKinds
                            (KTm (TyLet (relWkKind g kmp) (relWkKind g ka1) dv1 du1 fr1 li1) Refl)
                            (KTm (TyLet (relWkKind g kmp) (relWkKind g ka2) dv2 (adjustLamBodyTyFresh sig g a1 a2 ca (unreflect u2) r2 da ka1 du2 fr2) fr2 (letIndexAdjustLamBody ca mp (unreflect u2) li2)) Refl)
coRegularity _ g _ _ _ (CAbsurd _ kr1 kr2 dc1 ap1 dc2 ap2) = case relIdem g of
    Refl ->
        CoEndKinds
            (KTm (TyAbsurd dc1 ap1 (relWkKind g kr1)) Refl)
            (KTm (TyAbsurd dc2 ap2 (relWkKind g kr2)) Refl)
coRegularity _ g _ _ _ (CSizeUp _ ki1 ki2) = CoEndKinds (KSizeUp (relWkKind g ki1)) (KSizeUp (relWkKind g ki2))
coRegularity sig g (CoSizeUpDom c) ws wg (CSizeUpDom d) = case coRegularity sig g c ws wg d of
    CoEndKinds (KSizeUp ki1) (KSizeUp ki2) -> CoEndKinds ki1 ki2
coRegularity _ g _ _ _ (CSizeMax _ _ ki1 ki2 kj1 kj2) =
    CoEndKinds (KSizeMax (relWkKind g ki1) (relWkKind g kj1)) (KSizeMax (relWkKind g ki2) (relWkKind g kj2))
coRegularity _ g _ _ _ (CSizeFin _ ki1 ki2) = CoEndKinds (KSizeFin (relWkKind g ki1)) (KSizeFin (relWkKind g ki2))
coRegularity sig g (CoSizeFinDom c) ws wg (CSizeFinDom d) = case coRegularity sig g c ws wg d of
    CoEndKinds (KSizeFin ki1) (KSizeFin ki2) -> CoEndKinds ki1 ki2
coRegularity _ g _ _ _ (CSizeLt _ _ ki1 ki2 kj1 kj2) =
    CoEndKinds (KSizeLt (relWkKind g ki1) (relWkKind g kj1)) (KSizeLt (relWkKind g ki2) (relWkKind g kj2))
coRegularity _ g _ _ _ (CSizeLe _ _ ki1 ki2 kj1 kj2) =
    CoEndKinds (KSizeLe (relWkKind g ki1) (relWkKind g kj1)) (KSizeLe (relWkKind g ki2) (relWkKind g kj2))
coRegularity sig g (CoSizeOrdL c) ws wg (CSizeOrdLtL d) = case coRegularity sig g c ws wg d of
    CoEndKinds (KSizeLt ki1 _) (KSizeLt ki2 _) -> CoEndKinds ki1 ki2
coRegularity sig g (CoSizeOrdR c) ws wg (CSizeOrdLtR d) = case coRegularity sig g c ws wg d of
    CoEndKinds (KSizeLt _ kj1) (KSizeLt _ kj2) -> CoEndKinds kj1 kj2
coRegularity sig g (CoSizeOrdL c) ws wg (CSizeOrdLeL d) = case coRegularity sig g c ws wg d of
    CoEndKinds (KSizeLe ki1 _) (KSizeLe ki2 _) -> CoEndKinds ki1 ki2
coRegularity sig g (CoSizeOrdR c) ws wg (CSizeOrdLeR d) = case coRegularity sig g c ws wg d of
    CoEndKinds (KSizeLe _ kj1) (KSizeLe _ kj2) -> CoEndKinds kj1 kj2
coRegularity _ g _ _ _ (CSizeSub _ _ ka1 ka2 kb1 kb2) =
    CoEndKinds (KSizeSub (relWkKind g ka1) (relWkKind g kb1)) (KSizeSub (relWkKind g ka2) (relWkKind g kb2))
coRegularity sig g (CoSizeSubL c) ws wg (CSizeSubL d) = case coRegularity sig g c ws wg d of
    CoEndKinds (KSizeSub ka1 _) (KSizeSub ka2 _) -> CoEndKinds ka1 ka2
coRegularity sig g (CoSizeSubR c) ws wg (CSizeSubR d) = case coRegularity sig g c ws wg d of
    CoEndKinds (KSizeSub _ kb1) (KSizeSub _ kb2) -> CoEndKinds kb1 kb2
coRegularity _ g _ _ _ (CDelayed _ _ hmf1 hmf2 ki1 ki2 kf1 kf2) =
    CoEndKinds
        (KDelayed (relWkKind g hmf1) (relWkKind g ki1) (relWkKind g kf1))
        (KDelayed (relWkKind g hmf2) (relWkKind g ki2) (relWkKind g kf2))
coRegularity sig g (CoDelayedSize r) ws wg (CDelayedSize d) = case rcoRegularity sig g r ws wg d of
    CoEndKinds (KDelayed _ ki1 _) (KDelayed _ ki2 _) -> CoEndKinds ki1 ki2
coRegularity sig g (CoDelayedFn r) ws wg (CDelayedFn d) = case rcoRegularity sig g r ws wg d of
    CoEndKinds (KDelayed _ _ kf1) (KDelayed _ _ kf2) -> CoEndKinds kf1 kf2
coRegularity _ g _ _ _ (CSizeArr _ _ kp1 kp2 kb1 kb2) =
    CoEndKinds (KSizeArr (relWkKind g kp1) (relWkKind g kb1)) (KSizeArr (relWkKind g kp2) (relWkKind g kb2))
coRegularity sig g (CoSizeArrDom r) ws wg (CSizeArrDom d) = case rcoRegularity sig g r ws wg d of
    CoEndKinds (KSizeArr kp1 _) (KSizeArr kp2 _) -> CoEndKinds kp1 kp2
coRegularity sig g (CoSizeArrCod c) ws wg (CSizeArrCod d) = case coRegularity sig g c ws wg d of
    CoEndKinds (KSizeArr _ kb1) (KSizeArr _ kb2) -> CoEndKinds kb1 kb2

-- | Recover both endpoint lists of 'CoArgs'.
coEndsArgsVal :: foreach (sig :: Sig) (g :: List Entry) (cs :: List Co) -> CoArgs sig g cs as bs -> Is2 as bs
coEndsArgsVal _ _ [] CoArgsNil = Is2 [] []
coEndsArgsVal sig g (c : cs) (CoArgsCons h rest) = case coEnds sig g c h of
    Is2 a b -> case coEndsArgsVal sig g cs rest of
        Is2 as bs -> Is2 (a : as) (b : bs)

-- | Type the representationally cast argument for the left endpoint of 'RCFunInst'.
rcFunInstArgLeft ::
    forall t1 t2 tm1 tm2 mp1 mp2 a1 a2 b1 b2 k1 rco e.
    foreach (sig :: Sig) (g :: List Entry) ->
    FunView t1 tm1 mp1 a1 b1 ->
    FunView t2 tm2 mp2 a2 b2 ->
    RCoHas sig g rco t1 t2 ->
    HasTypeM Irrel sig g e a2 ->
    HasKind sig (relCtx g) t1 k1 ->
    HasTypeM Irrel sig (relCtx g) (ECastR e (RCoSym (RCoFunDom rco))) a1
rcFunInstArgLeft _ g v1 v2 d de hf1 =
    TyCastR (relWk g de) (RCSym (RCFunDom v1 v2 (relWkRCo g d))) (domainKind v1 hf1)

-- | Instantiate one codomain endpoint of 'RCFunInst'.
rcFunInstEnd ::
    forall tm mp a b k.
    foreach (sig :: Sig) (g :: List Entry) (f :: Ty) (e :: Expr) ->
    FunView f tm mp a b ->
    HasKind sig (relCtx g) f k ->
    HasTypeM Irrel sig (relCtx g) e a ->
    ExistsKind sig (relCtx g) (instTm b e)
rcFunInstEnd _ _ (TArr _ _ _ _ b) e OrdinaryFun hf _ =
    case substShiftTy Zero (termRepl e) b of
        Refl -> arrCodKind hf
rcFunInstEnd sig g (TPi _ _ _ a b) e RetainedFun (KPi _ _ _ kb) de =
    ExistsKind (kindSubst sig Zero (ERet a : relCtx g) (relCtx g) (RANom (CoRefl unitBody)) e b (SZ (Is (ERet a)) (HitRet (Is e) de)) kb)

-- | Lemmas C.44 and C.89 (representational coercions): both endpoints of an 'RCoHas' derivation are well kinded in @relCtx g@.
rcoRegularity ::
    foreach (sig :: Sig) (g :: List Entry) (rco :: RCo) ->
    WfSig sig ->
    WfCtx sig g ->
    RCoHas sig g rco t1 t2 ->
    CoEndKinds sig (relCtx g) t1 t2
rcoRegularity _ g _ _ _ (RCRefl kt) = let kt' = relWkKind g kt in CoEndKinds kt' kt'
rcoRegularity sig g _ _ wg (RCVar l) = case lookupEntryWf sig g wg l of
    RepEntry ka kb -> CoEndKinds (relWkKind g ka) (relWkKind g kb)
    RepPrimEntry _ -> CoEndKinds KPrim KPrim
rcoRegularity sig g (RCoRCoArrR r) ws wg (RCCoArrRR d) = case rcoRegularity sig g r ws wg d of
    CoEndKinds (KCoArrR _ kt2 _) (KCoArrR _ ku2 _) -> CoEndKinds kt2 ku2
rcoRegularity sig g (RCoRCoArrL r) ws wg (RCCoArrLR d) = case rcoRegularity sig g r ws wg d of
    CoEndKinds (KCoArrR kt1 _ _) (KCoArrR ku1 _ _) -> CoEndKinds kt1 ku1
rcoRegularity sig g (RCoSym r) ws wg (RCSym d) = case rcoRegularity sig g r ws wg d of
    CoEndKinds k1 k2 -> CoEndKinds k2 k1
rcoRegularity sig g (RCoTrans r1 r2) ws wg (RCTrans d1 d2) =
    case (rcoRegularity sig g r1 ws wg d1, rcoRegularity sig g r2 ws wg d2) of
        (CoEndKinds k1 _, CoEndKinds _ k3) -> CoEndKinds k1 k3
rcoRegularity sig g (RCoSub c) ws wg (RCSub d) = coRegularity sig g c ws wg d
rcoRegularity sig g (RCoNew d ts) ws _ (RCNew ld ka) =
    newtypeEndKinds sig (relCtx g) d ts ws ld (relWkKArgs g ka)
rcoRegularity _ g _ _ _ (RCArr km _ kmp1 kmp2 _ ka1 ka2 _ rb1 rb2) =
    let km' = relWkKind g km
     in CoEndKinds
            (arrowRuntimeKind km' (relWkKind g kmp1) (relWkKind g ka1) (relWkRuntime g rb1))
            (arrowRuntimeKind km' (relWkKind g kmp2) (relWkKind g ka2) (relWkRuntime g rb2))
rcoRegularity _ g _ _ _ (RCAll km wk kb1 kb2 _) =
    CoEndKinds (relWkKind g (KAll km wk kb1)) (relWkKind g (KAll km wk kb2))
rcoRegularity sig g (RCoAllD _ _ kco rb) _ _ (RCAllD skt _ km1 km2 dk wk1 wk2 kb1 kb2 db) =
    case kcoEnds sig g kco dk of
        Is2 k1 k2 -> case rcoEnds sig (EType k1 : g) rb db of
            Is2 _ b2 ->
                CoEndKinds
                    (relWkKind g (KAll km1 wk1 kb1))
                    (relWkKind g (KAll km2 wk2 (adjustAllBodyKind sig g k1 k2 kco b2 skt wk1 dk kb2)))
rcoRegularity _ g _ _ _ (RCExists _ (KAll _ wk1 kb1) (KAll _ wk2 kb2)) =
    CoEndKinds (relWkKind g (KExists wk1 kb1)) (relWkKind g (KExists wk2 kb2))
rcoRegularity sig g (RCoReplay _ _ orig cur) _ wg (RCReplay trk pw dorig _ kw _) =
    case relIdem g of
        Refl -> case typeOfD sig g orig dorig of
            Is schema@(TExists _ k b) -> case witnessOfPack cur schema pw of
                Is w -> case typeRegularity sig g wg orig dorig of
                    LiftedResult (KExists _ kb) ->
                        CoEndKinds
                            (schemaResult sig (relCtx g) k b w kb (relWkKind g kw))
                            (schemaResult sig (relCtx g) k b (THidden orig) kb (KHidden trk (relWk g dorig)))
rcoRegularity _ g _ _ _ (RCPackKind _ (TyPack ks1 _ _) ks2 _) =
    case (relWkKind g ks1, relWkKind g ks2) of
        (KExists wk1 _, KExists wk2 _) ->
            CoEndKinds
                (KAll (KTm TyMatch Refl) wk1 KMatchability)
                (KAll (KTm TyMatch Refl) wk2 KMatchability)
rcoRegularity sig g (RCoPackPush _ _ (EPack (TExists f1 k1 b1) w e) co) _ _ (RCPackField val tags dp@(TyPack ks1 kw _) ks2 drco) =
    case rcoEnds sig g co drco of
        Is2 _ (TExists _ k2 b2) -> case pushedParts f1 k1 b1 k2 b2 w e co of
            Is2 w2 _ -> case (relWkKind g ks1, relWkKind g ks2) of
                (KExists _ kb1, ks2'@(KExists wk2 kb2)) ->
                    let kw1' = relWkKind g kw
                        dm = RCPackKind (relWkValue g val) (relWk g dp) ks2' (relWkRCo g drco)
                        marker = RCoPackPush (TAll ModeP (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll ModeP (TTm (EMatch Unmatchable)) k2 TMatchability) (EPack (TExists f1 k1 b1) w e) co
                        kw2 = knownPackWitnessOpen (relCtx g) k2 w marker wk2 tags kw1' dm
                     in CoEndKinds
                            (schemaResult sig (relCtx g) k1 b1 w kb1 kw1')
                            (schemaResult sig (relCtx g) k2 b2 w2 kb2 kw2)
rcoRegularity sig g (RCoPi tm vl vr mp a r) _ _ (RCPi _ kmp ka kb1 kb2 d) =
    case rcoEnds sig (ERet a : g) r d of
        Is2 b1 b2 ->
            CoEndKinds
                (relWkKind g (retainedKind sig g tm vl mp a b1 kmp ka kb1))
                (relWkKind g (retainedKind sig g tm vr mp a b2 kmp ka kb2))
rcoRegularity sig g (RCoPiD tm vl vr cpi ca rb) _ _ (RCPiD _ dcpi kmp1 kmp2 dca ka1 ka2 kb1 kb2 drb) =
    case coEnds sig g cpi dcpi of
        Is2 mp1 mp2 -> case coEnds sig g ca dca of
            Is2 a1 a2 -> case rcoEnds sig (ERet a1 : g) rb drb of
                Is2 b1 b2 ->
                    CoEndKinds
                        (relWkKind g (retainedKind sig g tm vl mp1 a1 b1 kmp1 ka1 kb1))
                        ( relWkKind
                            g
                            ( retainedKind
                                sig
                                g
                                tm
                                vr
                                mp2
                                a2
                                (instTm (shiftTy (Succ Zero) b2) (ECast (EVar Zero) (CoSym (shiftCo Zero ca))))
                                kmp2
                                ka2
                                (castBodyKind sig g a1 a2 ca b2 dca ka1 kb2)
                            )
                        )
rcoRegularity _ g _ _ _ (RCCon _ _ _ h1 h2) = CoEndKinds (relWkKind g h1) (relWkKind g h2)
rcoRegularity _ g _ _ _ (RCApp _ _ h1 h2) = CoEndKinds (relWkKind g h1) (relWkKind g h2)
rcoRegularity sig g (RCoFunDom r) ws wg (RCFunDom v1 v2 d) = case rcoRegularity sig g r ws wg d of
    CoEndKinds h1 h2 -> CoEndKinds (domainKind v1 h1) (domainKind v2 h2)
rcoRegularity sig g (RCoFunInst r e) ws wg (RCFunInst v1 v2 d de) =
    case rcoEnds sig g r d of
        Is2 f1 f2 -> case rcoRegularity sig g r ws wg d of
            CoEndKinds hf1 hf2 ->
                let e1 = ECastR e (RCoSym (RCoFunDom r))
                 in case (rcFunInstEnd sig g f1 e1 v1 hf1 (rcFunInstArgLeft sig g v1 v2 d de hf1), rcFunInstEnd sig g f2 e v2 hf2 (relWk g de)) of
                        (ExistsKind kl, ExistsKind kr) -> CoEndKinds kl kr
rcoRegularity sig g (RCoDom r) ws wg (RCDom d) = case rcoRegularity sig g r ws wg d of
    CoEndKinds h1 h2 -> CoEndKinds (domainKind OrdinaryFun h1) (domainKind OrdinaryFun h2)
rcoRegularity sig g (RCoCod r) ws wg (RCCod d) = case rcoRegularity sig g r ws wg d of
    CoEndKinds h1 h2 -> case (arrCodKind h1, arrCodKind h2) of
        (ExistsKind kb1, ExistsKind kb2) -> CoEndKinds kb1 kb2
rcoRegularity _ g _ _ _ (RCSoloField ka kb _) = CoEndKinds (relWkKind g ka) (relWkKind g kb)
rcoRegularity sig g (RCoInst r t) ws wg (RCInst d kt) =
    case rcoEnds sig g r d of
        Is2 (TAll _ _ k b1) (TAll _ _ _ b2) -> case rcoRegularity sig g r ws wg d of
            CoEndKinds (KAll _ _ kb1) (KAll _ _ kb2) ->
                let kt' = relWkKind g kt
                 in CoEndKinds
                        (schemaResult sig (relCtx g) k b1 t kb1 kt')
                        (schemaResult sig (relCtx g) k b2 t kb2 kt')
rcoRegularity sig g (RCoInstK r t) ws wg (RCInstK d kt) =
    case rcoEnds sig g r d of
        Is2 (TAll _ _ (KTy a1) b1) (TAll _ _ (KTy a2) b2) -> case rcoRegularity sig g r ws wg d of
            CoEndKinds (KAll _ wk1 kb1) (KAll _ _ kb2) ->
                let kt' = relWkKind g kt
                    d' = relWkRCo g d
                 in case relIdem g of
                        Refl ->
                            let kcast = KTm (castIndex wk1 (unreflectTyping (relCtx g) t kt') (CSym (CKindDom (KCAllDom d')))) Refl
                             in CoEndKinds
                                    (schemaResult sig (relCtx g) (KTy a1) b1 (TTm (ECast (unreflect t) (CoSym (CoKindDom (KCoAllDom r))))) kb1 kcast)
                                    (schemaResult sig (relCtx g) (KTy a2) b2 t kb2 kt')
rcoRegularity sig g (RCoInstArr r t) ws wg (RCInstArr shk d kt) =
    case rcoEnds sig g r d of
        Is2 (TAll _ _ k1 b1) (TAll _ _ k2 b2) -> case rcoRegularity sig g r ws wg d of
            CoEndKinds (KAll _ _ kb1) (KAll _ _ kb2) ->
                let kt' = relWkKind g kt
                    kcast = KCast (symSameHigherKind shk) kt' (KCSym (KCAllDom (relWkRCo g d)))
                 in CoEndKinds
                        (schemaResult sig (relCtx g) k1 b1 (TCast t (KCoSym (KCoAllDom r))) kb1 kcast)
                        (schemaResult sig (relCtx g) k2 b2 t kb2 kt')
rcoRegularity sig g (RCoPiDom r) ws wg (RCPiDom d) = case rcoRegularity sig g r ws wg d of
    CoEndKinds (KPi _ _ ka1 _) (KPi _ _ ka2 _) -> CoEndKinds ka1 ka2
rcoRegularity sig g (RCoInstR r e) ws wg (RCInstR d de) =
    case rcoEnds sig g r d of
        Is2 (TPi _ _ _ a1 b1) (TPi _ _ _ a2 b2) -> case rcoRegularity sig g r ws wg d of
            CoEndKinds (KPi _ _ ka1 kb1) (KPi _ _ _ kb2) ->
                let e1 = ECastR e (RCoSym (RCoPiDom r))
                    de1 = TyCastR (relWk g de) (RCSym (RCPiDom (relWkRCo g d))) ka1
                 in CoEndKinds
                        (kindSubst sig Zero (ERet a1 : relCtx g) (relCtx g) (RANom (CoRefl unitBody)) e1 b1 (SZ (Is (ERet a1)) (HitRet (Is e1) de1)) kb1)
                        (kindSubst sig Zero (ERet a2 : relCtx g) (relCtx g) (RANom (CoRefl unitBody)) e b2 (SZ (Is (ERet a2)) (HitRet (Is e) (relWk g de))) kb2)
rcoRegularity sig g (RCoCoInst r co) ws wg (RCCoInst d dc) =
    case rcoEnds sig g r d of
        Is2 (TCoArr _ _ t1 t2 b1) (TCoArr _ _ u1 u2 b2) -> case rcoRegularity sig g r ws wg d of
            CoEndKinds (KCoArr _ _ _ _ kb1) (KCoArr _ _ _ _ kb2) ->
                let c1 = CoTrans (CoCoArrL r) (CoTrans co (CoSym (CoCoArrR r)))
                    dc1 = CTrans (CCoArrL (relWkRCo g d)) (CTrans (relWkCo g dc) (CSym (CCoArrR (relWkRCo g d))))
                 in CoEndKinds
                        (kindSubst sig Zero (ECoer t1 t2 : relCtx g) (relCtx g) (RANom c1) (ETy unitBody) b1 (SZ (Is (ECoer t1 t2)) (HitCoer (Is c1) dc1)) kb1)
                        (kindSubst sig Zero (ECoer u1 u2 : relCtx g) (relCtx g) (RANom co) (ETy unitBody) b2 (SZ (Is (ECoer u1 u2)) (HitCoer (Is co) (relWkCo g dc))) kb2)
rcoRegularity sig g (RCoRCoInst r co) ws wg (RCCoInstR d dc) =
    case rcoEnds sig g r d of
        Is2 (TCoArrR t1 t2 b1) (TCoArrR u1 u2 b2) -> case rcoRegularity sig g r ws wg d of
            CoEndKinds (KCoArrR _ _ kb1) (KCoArrR _ _ kb2) ->
                let c1 = RCoTrans (RCoRCoArrL r) (RCoTrans co (RCoSym (RCoRCoArrR r)))
                    dc1 = RCTrans (RCCoArrLR (relWkRCo g d)) (RCTrans (relWkRCo g dc) (RCSym (RCCoArrRR (relWkRCo g d))))
                 in CoEndKinds
                        (kindSubst sig Zero (ECoerR t1 t2 : relCtx g) (relCtx g) (RARep c1) (ETy unitBody) b1 (SZ (Is (ECoerR t1 t2)) (HitRep (Is c1) dc1)) kb1)
                        (kindSubst sig Zero (ECoerR u1 u2 : relCtx g) (relCtx g) (RARep co) (ETy unitBody) b2 (SZ (Is (ECoerR u1 u2)) (HitRep (Is co) (relWkRCo g dc))) kb2)
rcoRegularity sig g (RCoField j _ xs kos es rco) ws wg (RCField drco eq1 eq2 ld lc sl1 sl2 sa ok eqL eqR) =
    fieldEndKinds sig g j xs kos es rco ws drco (rcoRegularity sig g rco ws wg drco) eq1 eq2 ld lc sl1 sl2 sa ok eqL eqR
rcoRegularity _ g _ _ _ (RCSizeArr _ _ kp1 kp2 kb1 kb2) =
    CoEndKinds (KSizeArr (relWkKind g kp1) (relWkKind g kb1)) (KSizeArr (relWkKind g kp2) (relWkKind g kb2))
rcoRegularity sig g (RCoSizeArrCod r) ws wg (RCSizeArrCod d) = case rcoRegularity sig g r ws wg d of
    CoEndKinds (KSizeArr _ kb1) (KSizeArr _ kb2) -> CoEndKinds kb1 kb2

-- | Lemma C.43 (kind regularity): every well-kinded type has a well-formed result kind in @relCtx g@.
kindRegularity ::
    foreach (sig :: Sig) (g :: List Entry) (t :: Ty) ->
    WfSig sig ->
    WfCtx sig g ->
    HasKind sig g t k ->
    WfResultKind sig (relCtx g) k
kindRegularity sig g _ _ wg (KVarT l) = case lookupEntryWf sig g wg l of
    TypeEntry wk -> WRKBind (relWkWfKind g wk)
kindRegularity sig g _ _ wg (KVarTR l) = runtimeToResultKind (relWkRuntime g (lookupRelRuntime sig g wg l))
kindRegularity sig g _ _ wg (KVarR l) = runtimeToResultKind (relWkRuntime g (lookupRetRuntime sig g wg l))
kindRegularity sig g _ _ wg (KVarO l) = runtimeToResultKind (relWkRuntime g (lookupTermRuntime sig g wg l))
kindRegularity sig g (THidden pkg) _ wg (KHidden _ dp) =
    case relIdem g of
        Refl -> case typeRegularity sig (relCtx g) (relWfCtx g wg) pkg dp of
            LiftedResult (KExists wk _) -> WRKBind wk
kindRegularity _ _ _ _ _ (KFamily _ _) = WRKBind WfKType
kindRegularity _ g _ _ _ (KIdxFamily _ _ kr) = WRKBind (WfKTy (relWkKind g kr))
kindRegularity _ _ _ _ _ KPrim = WRKUnboxed
kindRegularity _ _ _ _ _ (KSolo _) = WRKUnboxed
kindRegularity _ _ _ _ _ (KArrSolo _ _ _ _) = WRKBind WfKType
kindRegularity _ _ _ _ _ (KArrPrim _ _ _) = WRKBind WfKType
kindRegularity _ _ _ _ _ KMatchability = WRKBind WfKType
kindRegularity _ _ _ _ _ KMultiplicity = WRKBind WfKType
kindRegularity _ _ _ _ _ KMultOne = WRKBind (WfKTy KMultiplicity)
kindRegularity _ _ _ _ _ KMultMany = WRKBind (WfKTy KMultiplicity)
kindRegularity _ _ _ _ _ (KMultMul _ _) = WRKBind (WfKTy KMultiplicity)
kindRegularity _ _ _ _ _ KSize = WRKBind WfKType
kindRegularity _ _ _ _ _ KExtSize = WRKBind WfKType
kindRegularity _ _ _ _ _ KSize0 = WRKBind (WfKTy KSize)
kindRegularity _ _ _ _ _ (KSizeUp _) = WRKBind (WfKTy KSize)
kindRegularity _ _ _ _ _ (KSizeMax _ _) = WRKBind (WfKTy KSize)
kindRegularity _ _ _ _ _ (KSizeFin _) = WRKBind (WfKTy KExtSize)
kindRegularity _ _ _ _ _ KSizeInfty = WRKBind (WfKTy KExtSize)
kindRegularity _ _ _ _ _ (KSizeLt _ _) = WRKUnboxed
kindRegularity _ _ _ _ _ (KSizeLe _ _) = WRKUnboxed
kindRegularity _ _ _ _ _ (KSizeSub _ _) = WRKUnboxed
kindRegularity _ _ _ _ _ (KDelayed _ _ _) = WRKBind WfKType
kindRegularity _ _ _ _ _ (KSizeArr _ _) = WRKBind WfKType
kindRegularity _ _ _ _ _ (KArr _ _ _ _) = WRKBind WfKType
kindRegularity _ _ _ _ _ (KAll _ _ _) = WRKBind WfKType
kindRegularity _ _ _ _ _ (KExists _ _) = WRKBind WfKType
kindRegularity _ _ _ _ _ (KPi _ _ _ _) = WRKBind WfKType
kindRegularity _ _ _ _ _ (KCoArr _ _ _ _ _) = WRKBind WfKType
kindRegularity _ _ _ _ _ (KCoArrR _ _ _) = WRKBind WfKType
kindRegularity sig g _ ws _ (KCon ld) = WRKBind (declKindWf sig (relCtx g) ws ld)
kindRegularity sig g (TApp f a) ws wg (KApp kf ka _) =
    case kindOfD sig g f kf of
        Is (KFun _ k1 k2) -> case kindRegularity sig g f ws wg kf of
            WRKBind (WfKFun _ _ wk2 _) -> case kindedCanon a ka of
                Refl ->
                    WRKBind
                        ( wfKindSubst
                            sig
                            Zero
                            (EType k1 : relCtx g)
                            (relCtx g)
                            (RANom (CoRefl unitBody))
                            (unreflect a)
                            k2
                            (SZ (Is (EType k1)) (HitType (Is a) (relWkKind g ka)))
                            wk2
                        )
kindRegularity sig g (TCApp f co) ws wg (KCApp kf dc _) =
    case kindOfD sig g f kf of
        Is (KCoFun t1 t2 k) -> case kindRegularity sig g f ws wg kf of
            WRKBind wk@(WfKCoFun _ _ _ _) -> case relIdem g of
                Refl -> WRKBind (cappKindWf sig (relCtx g) t1 t2 k co wk dc)
kindRegularity sig g (TCast _ kco) ws wg (KCast _ _ dkco) =
    case kcoRegularity sig g kco ws wg dkco of
        KCoEndWfs _ wk2 -> WRKBind wk2
kindRegularity sig g (TPro d _ ts _) _ _ (KPro ld kts _ _ _) = case ld of
    LookupAlg ld0 alg -> case lookupVal sig ld0 of
        Is decl -> case alg of
            AlgInd -> case decl of MkDecl ks _ -> WRKBind (WfKTy (kArgsToKind d ts ks Refl ld0 (relWkKArgs g kts)))
            AlgCo -> case decl of MkCoDecl ks _ -> WRKBind (WfKTy (kArgsToKind d ts ks Refl ld0 (relWkKArgs g kts)))
kindRegularity sig g (TTm e) _ wg (KTm de Refl) =
    case relIdem g of
        Refl -> runtimeToResultKind (typeRegularity sig (relCtx g) (relWfCtx g wg) e de)

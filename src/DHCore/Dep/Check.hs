{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The checker of the second kernel. It is sound by construction: a
success carries a derivation of "DHCore.Dep.Typing". It is not complete:
a failure carries no refutation. See Note [A sound checker].
-}
module DHCore.Dep.Check (
    Found (..),
    lookupAt,
    FoundEntry (..),
    lookupEntry (..),
    CheckRoles (NoRoles, WithRoles),
    checkRolesOf (..),
    checkedRolesOf (..),
    typeRetKindDec (..),
    wfKind (..),
    validatedContext (..),
    checkKind (..),
    matchHeads (..),
    TyHeadOf (..),
    tyHeadOf (..),
    apartDec (..),
    CoSynth (..),
    coSynth (..),
    KCoSynth (..),
    kcoSynth (..),
    RCoSynth (..),
    rcoSynth (..),
    SubMultSynth (..),
    subMultSynth (..),
    SizeOrdSynth (..),
    sizeOrdSynth (..),
    SizeSubSynth (..),
    sizeSubSynth (..),
    RCoChecked (..),
    checkRCoClosed (..),
    Stepped (..),
    stepOf (..),
    stepOfIn (..),
    stepOfWithContext (..),
    stepPure (..),
    Synth (..),
    synth (..),
    InferredIn (..),
    synthIn (..),
    synthInContext (..),
    checkRuntimeTypeIn (..),
    extendTermContext (..),
    checkIn (..),
    check (..),
    wfSig (..),
    wfSigPlan (..),
    DeclarationRequest (..),
    Checked (..),
    checkClosed (..),
) where

import Control.Applicative ((<|>))
import Control.Monad.Chain.Dependent (bindDecMaybe, bindMaybeDep2, (>>=?))
import DHCore.Dep.AlmostDevoid (devoidDec, devoidKDec)
import DHCore.Dep.AppendixC.ContextLemmas (relIdem)
import DHCore.Dep.AppendixC.Strengthen (StrengthenRuntime (..), kindStrengthenShiftEq, runtimeStrengthenShift)
import DHCore.Dep.Check.DeclarationOrder (DeclarationRequest (..), Resolver (..), bootstrap)
import DHCore.Dep.Check.Declarations (idxFamilyResKind, instantiateKind)
import DHCore.Dep.Check.EndpointKinds (End (..), FoundEntry (..), SynthKind (..), arrCodomain, canonical, fromField, funDomain, funMultKind, functionKind, hasKindWfKind, hasKindWfResultKind, instKind, instantiateForall, instantiateForallBody, instantiateFun, instantiateNomCo, kcoEnd, kindFromEntry, localEnd, nominalEnd, projectPromoted, projectSpine, repEnd, rightField, termFromKind)
import DHCore.Dep.Check.FieldKinds (repProjection)
import DHCore.Dep.Check.KnownSchemes (Candidate (..), Generic (..), KnownScheme (..), Use, Uses (..), candidates, findScheme, lookupScheme, nominalUses, projectedUse, reprUses, resolveUse)
import DHCore.Dep.Check.RetainedKinds (castCoArrBodyKind)
import DHCore.Dep.Check.Slots (CoArgChecks (..), TermChecksM (..), TypeChecks (..), TypedCheckM (..), checkSlots)
import DHCore.Dep.Context (Insert (InsZ), Relax (RSame), coEnds, coEndsArgs, kcoEnds, kindOfD, rcoEnds, relaxAll, tConSpineConApp, tConSpineSound, typeOfD)
import DHCore.Dep.ContextRelevance (relWfCtx)
import DHCore.Dep.Ends (allFreshPlan (..), conPushTy (..), kpushEs (..), kpushKos (..), kpushParams (..), kpushXs (..), planMatchesArgs (..), pushCloseCoEs (..), pushCloseCoKos (..), pushCloseCoXs (..), pushEsOrdR (..), pushKosOrdR (..), pushSizeSubEs (..), pushSizeSubKos (..), pushXsOrdR (..))
import DHCore.Dep.Eq
import DHCore.Dep.Erase (eraseTys (..))
import DHCore.Dep.Family.Equation
import DHCore.Dep.Family.Pattern (FamilyMode (..))
import DHCore.Dep.Family.RegistryToken (linkedParameters (..), sameRegistryParameters)
import DHCore.Dep.Family.Select (selectAt)
import DHCore.Dep.Fresh (FreshK (..), FreshTy (..), FreshTys (..), freshDecK, freshDecTy, freshDecTys, freshFlagTy (..), letIndexDec, neqDec)
import DHCore.Dep.Indexed qualified as I
import DHCore.Dep.Indexed.Context qualified as IC
import DHCore.Dep.Indexed.Params qualified as IP
import DHCore.Dep.LocalContext
import DHCore.Dep.Meta (kArgsToKind, kindToKArgs, typedCanon, unreflectTyping)
import DHCore.Dep.Prim (eqPrimTy (..), litLT (..))
import DHCore.Dep.Prim.IntAdd (addMachineInt (..))
import DHCore.Dep.Prim.Ops (evalPrimOp1Lit (..), evalPrimOp2Lit (..), primOp1ArgTy (..), primOp1ResTy (..), primOp2Arg1Ty (..), primOp2Arg2Ty (..), primOp2ResTy (..))
import DHCore.Dep.PrimCase (branchAt (..), findLit (..), validKeys (..))
import DHCore.Dep.Regularity
import DHCore.Dep.Rel (relWkCo, relWkKRepTys, relWkKind, relWkRuntime, relWkWfKind, relWkWfResultKind, rxCo)
import DHCore.Dep.Retained
import DHCore.Dep.Roles (HasLeastRoles (..), LeastRoles (..), inferLeastRoles)
import DHCore.Dep.Sig (AlgDecl (..), Found (..), LookupAlg (..), MultProd (..), NatTable (..), NonVanillaRetSlots (..), buildFoundTable, caseFieldMult (..), caseFieldMultOk, galtRTy (..), galtTy (..), galtTyH (..), instSlotAt (..), lookupAt, lookupNT, lookupNTWith, mapNT, nonVanillaRetSlotsDec, shiftSlotPis (..), slotOrder (..), typeRetKindDec (..))
import DHCore.Dep.SourceRegularity
import DHCore.Dep.Step
import DHCore.Dep.StrictFields
import DHCore.Dep.Subst (adjustAllBodyKind, adjustCoFunBodyWfKind, adjustCoLamBodyTy, adjustFunBodyWfKind)
import DHCore.Dep.Syntax hiding (instKind)
import DHCore.Dep.Typing
import DHCore.Dep.Weaken (kindWk, wfKindWk)
import DHCore.Type (decEqNat)
import Data.Bool (Bool (..))
import Data.Fin.Dependent (Fin (..), finToNat (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.Internal.Tuple (Unit)
import GHC.List (List)

{- Note [A sound checker]
~~~~~~~~~~~~~~~~~~~~~~~~~
The checker of the first kernel decides its judgment: a failure carries a
refutation of every derivation. For the second kernel, a refutation needs
uniqueness lemmas for each judgment and adds no trust: a success carries a
derivation, and the derivation is what the proofs use. A wrong rejection is
a completeness bug, not a soundness bug. The checker therefore returns
'Maybe'.

'CoStep' needs the step of its expression: 'stepOf' computes it with its
derivation, and the checker compares the result with the second
expression of the coercion.
-}

-- | Every entry of a local typing context may occur in syntax.
type LocalScope g = I.Bounds (lenCtx g) (lenCtx g)

-- | Look up a position of a context.
lookupEntry :: foreach (g :: List Entry) (x :: Nat) -> Maybe (FoundEntry g x)
lookupEntry g x = I.position (lenCtx g) x >>=? \(I.Position i) -> Just (lookupFinite g i)

-- | A finite position always denotes a context entry.
lookupFinite :: foreach (g :: List Entry) (i :: Fin (lenCtx g)) -> FoundEntry g (finToNat i)
lookupFinite [] i = case i of {}
lookupFinite (b : g) i = lookupFiniteCons b g i

lookupFiniteCons :: foreach (b :: Entry) (g :: List Entry) (i :: Fin (Succ (lenCtx g))) -> FoundEntry (b : g) (finToNat i)
lookupFiniteCons b _ FZ = FoundEntry (shiftEntry Zero b) EHere
lookupFiniteCons _ g (FS i) = case lookupFinite g i of
    FoundEntry en l -> FoundEntry (shiftEntry Zero en) (EThere l)

-- | Precomputed constructor lookup table for an algebraic datatype declaration.
data DeclCons (decl :: Decl) where
    DeclCons :: foreach (ks :: List Kind) (cs :: List Con) -> AlgDecl decl ks cs -> NatTable (Found cs) -> DeclCons decl
    NoDeclCons :: DeclCons decl

-- | Look up a constructor using a precomputed table when available.
lookupConTable :: forall decl ks. foreach (cs :: List Con) -> AlgDecl decl ks cs -> DeclCons decl -> foreach (i :: Nat) -> Maybe (Found cs i)
lookupConTable _ AlgInd (DeclCons _ _ AlgInd ctbl) i = lookupNT ctbl i
lookupConTable _ AlgCo (DeclCons _ _ AlgCo ctbl) i = lookupNT ctbl i
lookupConTable cs _ NoDeclCons i = lookupAt cs i

-- | A looked-up inductive or coinductive declaration with its constructor table.
data FoundAlg (sig :: Sig) (d :: Nat) where
    FoundAlg ::
        foreach (decl :: Decl) (ks :: List Kind) (cs :: List Con) ->
        Lookup sig d decl ->
        AlgDecl decl ks cs ->
        DeclCons decl ->
        FoundAlg sig d

-- | Look up an algebraic (inductive or coinductive) declaration entry.
lookupAlgEntry :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (d :: Nat) -> Maybe (FoundAlg sig d)
lookupAlgEntry sig cr d =
    lookupDeclEntry sig cr d >>=? \(SigEntry decl ld _ _ ctbl) -> case decl of
        MkDecl ks cs -> Just (FoundAlg decl ks cs ld AlgInd ctbl)
        MkCoDecl ks cs -> Just (FoundAlg decl ks cs ld AlgCo ctbl)
        MkNewDecl _ _ -> Nothing
        MkFamilyDecl _ _ _ -> Nothing
        MkIdxFamilyDecl _ _ _ _ -> Nothing

-- | Build @HasKind@ for an algebraic datatype application from checked arguments.
algKArgsToKind :: foreach (d :: Nat) (ts :: List Ty) (ks :: List Kind) -> LookupAlg sig d ks cs -> KArgs sig g ts ks [] -> HasKind sig g (tConApp d ts) KType
algKArgsToKind d ts ks (LookupAlg ld AlgInd) ka = kArgsToKind d ts ks Refl ld ka
algKArgsToKind d ts ks (LookupAlg ld AlgCo) ka = kArgsToKind d ts ks Refl ld ka

-- | Extract 'KArgs' from a checked algebraic datatype application.
algKindToKArgs :: foreach (u :: Ty) (ks :: List Kind) -> LookupAlg sig d ks cs -> HasKind sig g u KType -> tConSpine u :~: IsConSpine d ts -> KArgs sig g ts ks []
algKindToKArgs u ks (LookupAlg ld AlgInd) hk sp = kindToKArgs u Refl (Is ks) ld hk sp
algKindToKArgs u ks (LookupAlg ld AlgCo) hk sp = kindToKArgs u Refl (Is ks) ld hk sp

-- | Precomputed signature declaration entry with cached rigid kind and constructor table.
data SigEntry (sig :: Sig) (d :: Nat) where
    SigEntry ::
        foreach (decl :: Decl) ->
        Lookup sig d decl ->
        Maybe (rigidDecl decl :~: True) ->
        Is (substParamsKind [] (declKind (declParams decl))) ->
        DeclCons decl ->
        SigEntry sig d

-- | Precompute constructor lookup table for a declaration when it is algebraic.
buildDeclCons :: foreach (decl :: Decl) -> DeclCons decl
buildDeclCons (MkDecl ks cs) = DeclCons ks cs AlgInd (buildFoundTable cs)
buildDeclCons (MkCoDecl ks cs) = DeclCons ks cs AlgCo (buildFoundTable cs)
buildDeclCons (MkNewDecl _ _) = NoDeclCons
buildDeclCons (MkFamilyDecl _ _ _) = NoDeclCons
buildDeclCons (MkIdxFamilyDecl _ _ _ _) = NoDeclCons

-- | Precompute shared lookup proofs, rigid kinds, and constructor tables for a signature.
buildSigTable :: foreach (sig :: Sig) -> NatTable (SigEntry sig)
buildSigTable sig = mapNT toEntry (buildFoundTable sig)
  where
    toEntry :: forall d. Found sig d -> SigEntry sig d
    toEntry (Found decl l) =
        SigEntry
            decl
            l
            (isTrue (rigidDecl decl) Refl)
            (Is (substParamsKind [] (declKind (declParams decl))))
            (buildDeclCons decl)

-- | Precomputed role-table lookup cache paired with its soundness proof.
data CachedRoles (sig :: Sig) where
    NoCachedRoles :: CachedRoles sig
    CachedRoles :: foreach (rt :: RoleTable) -> RolesSig sig rt -> NatTable (Found rt) -> CachedRoles sig

-- | Build a cached role table from a 'CheckRoles' value.
cacheRoles :: CheckRoles sig -> CachedRoles sig
cacheRoles NoRoles = NoCachedRoles
cacheRoles (DuringValidation _ _ _) = NoCachedRoles
cacheRoles (WithRoles rt rsig) = CachedRoles rt rsig (buildFoundTable rt)
cacheRoles (InSignature _ _ cached) = cached

-- | Optional role table for checking representational coercions.
data CheckRoles (sig :: Sig) where
    NoRoles :: CheckRoles sig
    WithRoles :: foreach (rt :: RoleTable) -> RolesSig sig rt -> CheckRoles sig
    InSignature :: Maybe (WfSig sig) -> NatTable (SigEntry sig) -> CachedRoles sig -> CheckRoles sig
    DuringValidation :: NatTable (SigEntry sig) -> Resolver sig -> List (KnownScheme sig) -> CheckRoles sig

-- | Look up a declaration entry from the cached table when available.
lookupDeclEntry :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (d :: Nat) -> Maybe (SigEntry sig d)
lookupDeclEntry _ (InSignature _ tbl _) d = lookupNT tbl d
lookupDeclEntry _ (DuringValidation tbl _ _) d = lookupNT tbl d
lookupDeclEntry sig _ d =
    lookupAt sig d >>=? \(Found decl l) ->
        Just (SigEntry decl l (isTrue (rigidDecl decl) Refl) (Is (substParamsKind [] (declKind (declParams decl)))) NoDeclCons)

-- | Look up a declaration from the cached signature table when available.
lookupDecl :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (d :: Nat) -> Maybe (Found sig d)
lookupDecl _ (InSignature _ tbl _) d = lookupNTWith tbl d Nothing (\(SigEntry decl l _ _ _) -> Just (Found decl l))
lookupDecl _ (DuringValidation tbl _ _) d = lookupNTWith tbl d Nothing (\(SigEntry decl l _ _ _) -> Just (Found decl l))
lookupDecl sig _ d = lookupAt sig d

-- | Infer the least sound role table for checking expressions in a well-formed signature.
checkRolesOf :: foreach (sig :: Sig) -> WfSig sig -> CheckRoles sig
checkRolesOf sig ws = case inferLeastRoles sig ws of
    HasLeastRoles rt (MkLeastRoles rsig _) -> WithRoles rt rsig

-- | Reuse the validated signature and its roles across a sequence of checks.
checkedRolesOf :: foreach (sig :: Sig) -> WfSig sig -> CheckRoles sig
checkedRolesOf sig ws = InSignature (Just ws) (buildSigTable sig) (cacheRoles (checkRolesOf sig ws))

-- | A raw caller needs a generic signature proof only if it demands an axiom endpoint.
prepareRoles :: foreach (sig :: Sig) -> CheckRoles sig -> CheckRoles sig
prepareRoles sig NoRoles = InSignature (wfSig sig) (buildSigTable sig) NoCachedRoles
prepareRoles sig (WithRoles rt rsig) = InSignature (wfSig sig) (buildSigTable sig) (CachedRoles rt rsig (buildFoundTable rt))
prepareRoles _ cr = cr

-- | Run a role check with the same role table inside a validated signature.
withRoleTable :: CheckRoles sig -> (foreach (rt :: RoleTable) -> RolesSig sig rt -> Maybe (NatTable (Found rt)) -> Maybe a) -> Maybe a
withRoleTable NoRoles _ = Nothing
withRoleTable (DuringValidation _ _ _) _ = Nothing
withRoleTable (WithRoles rt evidence) k = k rt evidence Nothing
withRoleTable (InSignature _ _ NoCachedRoles) _ = Nothing
withRoleTable (InSignature _ _ (CachedRoles rt evidence rtbl)) k = k rt evidence (Just rtbl)

-- | Decide whether a kind telescope and type-argument list have equal length.
checkSameLenKinds :: foreach (ks :: List Kind) (ts :: List Ty) -> Maybe (sameLenKinds ks ts :~: True)
checkSameLenKinds [] [] = Just Refl
checkSameLenKinds (_ : ks) (_ : ts) = checkSameLenKinds ks ts
checkSameLenKinds [] (_ : _) = Nothing
checkSameLenKinds (_ : _) [] = Nothing

-- | Check that a kind is well formed in context @g@.
wfKind :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) (k :: Kind) -> Maybe (WfKind sig g k)
wfKind sig roles g k = let cr = prepareRoles sig roles in validatedContext sig cr g >>=? \wg -> wfKindWithContext sig cr g wg k

wfKindWithContext :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (k :: Kind) -> Maybe (WfKind sig g k)
wfKindWithContext sig cr g wg k =
    I.elaborateK (lenCtx g) (lenCtx g) k >>=? \(I.ImageK (Is scoped) Refl) ->
        wfFiniteKind sig cr g wg scoped

-- | Extract the type-level sort head from a runtime type witness.
runtimeHeadOf :: foreach (sig :: Sig) (g :: List Entry) (t :: Ty) -> RuntimeType sig g h t -> Is h
runtimeHeadOf sig g t (RuntimeType _ kt) = case kindOfD sig g t kt of
    Is (KTy KClassSort h) -> Is h

-- | Extract the representation list kinding from 'KUTupleTys'.
kUTupleRepsOf :: KUTupleTys sig g rs ts -> KRepTys sig g rs
kUTupleRepsOf KUTupleTysNil = KRepTysNil
kUTupleRepsOf (KUTupleTysCons kr _ rest) = KRepTysCons kr (kUTupleRepsOf rest)

-- | Extract the 'KUTupleTys' witness from 'UTupleExprsOkM'.
uTupleKindsOf :: UTupleExprsOkM em sig g rs ts es -> KUTupleTys sig g rs ts
uTupleKindsOf UTupleNil = KUTupleTysNil
uTupleKindsOf (UTupleCons kr kt _ rest) = KUTupleTysCons kr kt (uTupleKindsOf rest)

-- | Check scope-indexed kind syntax.
wfFiniteKind :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (k :: I.Kind (LocalScope g)) -> Maybe (WfKind sig g (I.forgetK k))
wfFiniteKind sig cr g wg (I.KTy I.IKClassSort (I.TTypeHead _ r)) =
    checkFiniteKind sig cr g wg r (kVal TRuntimeRep) >>=? \kr -> Just (WfKTypeHead kr)
wfFiniteKind _ _ _ _ (I.KTy I.IKClassSort _) = Nothing
wfFiniteKind sig cr g wg (I.KTy (I.IKClassVal (I.TTypeHead s r)) a) =
    checkFiniteKind sig cr g wg r (kVal TRuntimeRep) >>=? \kr ->
        checkFiniteKind sig cr g wg a (KTy KClassSort (TTypeHead s (I.forgetTy r))) >>=? \ka ->
            Just (WfKTy kr ka)
wfFiniteKind _ _ _ _ (I.KTy (I.IKClassVal _) _) = Nothing
wfFiniteKind sig cr g wg (I.KFun m k1 k2) =
    checkFiniteKind sig cr g wg m (kVal TMatchability) >>=? \km ->
        wfFiniteKind sig cr g wg k1 >>=? \wk1 ->
            wfFiniteKind sig cr (EType (I.forgetK k1) : g) (ExtendCtx (TypeEntry wk1) wg) k2 >>=? \wk2 ->
                typeRetKindDec (I.forgetK k2) >>=? \trk -> Just (WfKFun km wk1 wk2 trk)
wfFiniteKind sig cr g wg (I.KCoFun t1 t2 k) =
    synthFiniteKind sig cr g wg t1 >>=? \(SynthKind _ k1) ->
        synthFiniteKind sig cr g wg t2 >>=? \(SynthKind _ k2) ->
            wfFiniteKind sig cr (ECoer (I.forgetTy t1) (I.forgetTy t2) : g) (ExtendCtx (NomEntry k1 k2) wg) k >>=? \wk ->
                typeRetKindDec (I.forgetK k) >>=? \trk -> Just (WfKCoFun k1 k2 wk trk)

wfResultKindWithContext :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (k :: Kind) -> Maybe (WfResultKind sig g k)
wfResultKindWithContext sig cr g wg k =
    I.elaborateK (lenCtx g) (lenCtx g) k >>=? \(I.ImageK (Is scoped) Refl) ->
        wfFiniteResultKind sig cr g wg scoped

wfFiniteResultKind :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (k :: I.Kind (LocalScope g)) -> Maybe (WfResultKind sig g (I.forgetK k))
wfFiniteResultKind _ _ _ _ (I.KTy I.IKClassSort I.TSort) = Just WRKSort
wfFiniteResultKind sig cr g wg k = WRKBind <$> wfFiniteKind sig cr g wg k

-- | Check a list of scope-indexed @RuntimeRep@ arguments.
checkFiniteKRepTys ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (rs :: List (I.Ty (LocalScope g))) ->
    Maybe (KRepTys sig g (I.forgetTys rs))
checkFiniteKRepTys _ _ _ _ [] = Just KRepTysNil
checkFiniteKRepTys sig cr g wg (r : rs) =
    checkFiniteKind sig cr g wg r (kVal TRuntimeRep) >>=? \kr ->
        checkFiniteKRepTys sig cr g wg rs >>=? \krs ->
            Just (KRepTysCons kr krs)

-- | Check element types of an unboxed tuple or sum against already-checked representations.
checkFiniteKUTupleTys ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (rs :: List Ty) ->
    KRepTys sig g rs ->
    foreach (ts :: List (I.Ty (LocalScope g))) ->
    Maybe (KUTupleTys sig g rs (I.forgetTys ts))
checkFiniteKUTupleTys _ _ _ _ [] KRepTysNil [] = Just KUTupleTysNil
checkFiniteKUTupleTys sig cr g wg (r : rs) (KRepTysCons kr krs) (t : ts) =
    checkFiniteKind sig cr g wg t (KTy KClassSort (TTypeHead SortType r)) >>=? \kt ->
        checkFiniteKUTupleTys sig cr g wg rs krs ts >>=? \rest ->
            Just (KUTupleTysCons kr kt rest)
checkFiniteKUTupleTys _ _ _ _ _ _ _ = Nothing

-- | The field multiplicities and types of a telescope, when every slot is a field.
data ConFields (slots :: List Slot) where
    ConFields :: foreach (mpis :: List Ty) (fs :: List Ty) -> FieldsOf slots mpis fs -> ConFields slots

-- | Check that every slot of a telescope is a field.
fieldsOfCheck :: foreach (slots :: List Slot) -> Maybe (ConFields slots)
fieldsOfCheck (SPrimField _ : _) = Nothing
fieldsOfCheck [] = Just (ConFields [] [] FieldsOfNil)
fieldsOfCheck (SField mp f : slots) = fieldsOfCheck slots >>=? \(ConFields mpis fs fo) -> Just (ConFields (mp : mpis) (f : fs) (FieldsOfCons fo))
fieldsOfCheck (SEx _ : _) = Nothing
fieldsOfCheck (SEq _ _ _ : _) = Nothing
fieldsOfCheck (SEqR _ : _) = Nothing
fieldsOfCheck (SSizeOrd _ _ _ _ : _) = Nothing

-- | The kind of a promoted constructor.
proKind ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (d :: Nat) (i :: Nat) (ts :: List (I.Ty (LocalScope g))) (fs :: List (I.Ty (LocalScope g))) ->
    Maybe (HasKind sig g (TPro d i (I.forgetTys ts) (I.forgetTys fs)) (KVal (tConApp d (I.forgetTys ts))))
proKind sig cr g wg d i ts fs =
    lookupAlgEntry sig cr d >>=? \(FoundAlg _ ks cs l alg ctbl) ->
        lookupConTable cs alg ctbl i >>=? \(Found con lc) ->
            case con of
                MkCon slots ->
                    fieldsOfCheck slots >>=? \(ConFields _ fts fo) ->
                        bindMaybeDep2
                            (checkFiniteKArgs (checksForTypes sig cr g wg ts) ks [])
                            (checkFiniteKFields sig cr g wg (checksForTypes sig cr g wg fs) fts (tyArgs (revTys (I.forgetTys ts))))
                            (\kts kf -> Just (KPro (LookupAlg l alg) kts lc fo kf))

-- | Synthesize the kind of a type.
synthKind :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (t :: Ty) -> Maybe (SynthKind sig g t)
synthKind sig cr g wg t =
    I.elaborateTy (lenCtx g) (lenCtx g) t >>=? \(I.ImageTy (Is scoped) Refl) ->
        synthFiniteKind sig cr g wg scoped

-- | Check scope-indexed type syntax.
synthFiniteKind :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (t :: I.Ty (LocalScope g)) -> Maybe (SynthKind sig g (I.forgetTy t))
synthFiniteKind _ _ _ _ (I.THidden _) = Nothing
synthFiniteKind _ _ _ _ I.TSort = Nothing
synthFiniteKind sig cr g wg (I.TTypeHead _ r) =
    checkFiniteKind sig cr g wg r (kVal TRuntimeRep) >>=? \kr ->
        Just (SynthKind (KTy KClassSort TSort) (KTypeHead kr))
synthFiniteKind _ _ _ _ I.TLevity = Just (SynthKind kType KLevity)
synthFiniteKind _ _ _ _ (I.TLevVal _) = Just (SynthKind (kVal TLevity) KLevVal)
synthFiniteKind _ _ _ _ I.TRuntimeRep = Just (SynthKind kType KRuntimeRep)
synthFiniteKind sig cr g wg (I.TRepBoxed l) =
    checkFiniteKind sig cr g wg l (kVal TLevity) >>=? \kl ->
        Just (SynthKind (kVal TRuntimeRep) (KRepBoxed kl))
synthFiniteKind _ _ _ _ (I.TRepScalar _) = Just (SynthKind (kVal TRuntimeRep) KRepScalar)
synthFiniteKind sig cr g wg (I.TRepTuple rs) =
    checkFiniteKRepTys sig cr g wg rs >>=? \krs ->
        Just (SynthKind (kVal TRuntimeRep) (KRepTuple krs))
synthFiniteKind sig cr g wg (I.TRepSum rs) =
    checkFiniteKRepTys sig cr g wg rs >>=? \krs ->
        Just (SynthKind (kVal TRuntimeRep) (KRepSum krs))
synthFiniteKind sig cr g wg (I.TStatePrim s) =
    checkFiniteKind sig cr g wg s kType >>=? \ks ->
        Just (SynthKind (KTy KClassSort (TTypeHead SortType (TRepTuple []))) (KStatePrim ks))
synthFiniteKind sig cr g wg (I.TUnboxedTuple rs ts) =
    checkFiniteKRepTys sig cr g wg rs >>=? \krs ->
        checkFiniteKUTupleTys sig cr g wg (I.forgetTys rs) krs ts >>=? \kuts ->
            Just (SynthKind (KTy KClassSort (TTypeHead SortType (TRepTuple (I.forgetTys rs)))) (KUTuple kuts))
synthFiniteKind sig cr g wg (I.TUnboxedSum rs ts) =
    checkFiniteKRepTys sig cr g wg rs >>=? \krs ->
        checkFiniteKUTupleTys sig cr g wg (I.forgetTys rs) krs ts >>=? \kuts ->
            Just (SynthKind (KTy KClassSort (TTypeHead SortType (TRepSum (I.forgetTys rs)))) (KUSum kuts))
synthFiniteKind _ _ _ _ I.TMatchability = Just (SynthKind kType KMatchability)
synthFiniteKind _ _ _ _ I.TMultiplicity = Just (SynthKind kType KMultiplicity)
synthFiniteKind _ _ _ _ I.TMultOne = Just (SynthKind (kVal TMultiplicity) KMultOne)
synthFiniteKind _ _ _ _ I.TMultMany = Just (SynthKind (kVal TMultiplicity) KMultMany)
synthFiniteKind sig cr g wg (I.TMultMul p q) =
    bindMaybeDep2 (checkFiniteKind sig cr g wg p (kVal TMultiplicity)) (checkFiniteKind sig cr g wg q (kVal TMultiplicity)) $ \kp kq ->
        Just (SynthKind (kVal TMultiplicity) (KMultMul kp kq))
synthFiniteKind _ _ _ _ I.TSize = Just (SynthKind kType KSize)
synthFiniteKind _ _ _ _ I.TExtSize = Just (SynthKind kType KExtSize)
synthFiniteKind _ _ _ _ I.TSize0 = Just (SynthKind (kVal TSize) KSize0)
synthFiniteKind sig cr g wg (I.TSizeUp i) =
    checkFiniteKind sig cr g wg i (kVal TSize) >>=? \ki -> Just (SynthKind (kVal TSize) (KSizeUp ki))
synthFiniteKind sig cr g wg (I.TSizeMax i j) =
    bindMaybeDep2 (checkFiniteKind sig cr g wg i (kVal TSize)) (checkFiniteKind sig cr g wg j (kVal TSize)) $ \ki kj ->
        Just (SynthKind (kVal TSize) (KSizeMax ki kj))
synthFiniteKind sig cr g wg (I.TSizeFin i) =
    checkFiniteKind sig cr g wg i (kVal TSize) >>=? \ki -> Just (SynthKind (kVal TExtSize) (KSizeFin ki))
synthFiniteKind _ _ _ _ I.TSizeInfty = Just (SynthKind (kVal TExtSize) KSizeInfty)
synthFiniteKind sig cr g wg (I.TSizeLt s i j) =
    bindMaybeDep2 (checkFiniteKind sig cr g wg i (kVal TSize)) (checkFiniteKind sig cr g wg j (sizeSortKind s)) $ \ki kj ->
        Just (SynthKind (KTy KClassSort (TTypeHead SortConstraint (TRepTuple []))) (KSizeLt ki kj))
synthFiniteKind sig cr g wg (I.TSizeLe s i j) =
    bindMaybeDep2 (checkFiniteKind sig cr g wg i (sizeSortKind s)) (checkFiniteKind sig cr g wg j (sizeSortKind s)) $ \ki kj ->
        Just (SynthKind (KTy KClassSort (TTypeHead SortConstraint (TRepTuple []))) (KSizeLe ki kj))
synthFiniteKind sig cr g wg (I.TSizeSub a b) =
    bindMaybeDep2 (checkFiniteKind sig cr g wg a kType) (checkFiniteKind sig cr g wg b kType) $ \ka kb ->
        Just (SynthKind (KTy KClassSort (TTypeHead SortConstraint (TRepTuple []))) (KSizeSub ka kb))
synthFiniteKind sig cr g wg (I.TDelayed s mf i f) =
    checkFiniteKind sig cr g wg mf (kVal TMatchability) >>=? \kmf ->
        checkFiniteKind sig cr g wg i (sizeSortKind s) >>=? \ki ->
            checkFiniteKind sig cr g wg f (KFun (I.forgetTy mf) (kVal TSize) kType) >>=? \kf ->
                Just (SynthKind kType (KDelayed kmf ki kf))
synthFiniteKind sig cr g wg (I.TSizeArr p b) =
    bindMaybeDep2 (checkFiniteKind sig cr g wg p (KTy KClassSort (TTypeHead SortConstraint (TRepTuple [])))) (checkFiniteKind sig cr g wg b kType) $ \kp kb ->
        Just (SynthKind kType (KSizeArr kp kb))
synthFiniteKind sig _ g wg (I.TVar x) = kindFromEntry sig g wg (lookupFinite g x)
synthFiniteKind sig cr g wg (I.TArr _ mf mp (I.TTypeHead s1 r1) (I.TTypeHead s2 r2) a b) =
    bindMaybeDep2 (checkFiniteKind sig cr g wg mf (kVal TMatchability)) (checkFiniteKind sig cr g wg mp (kVal TMultiplicity)) $ \km kmp ->
        bindMaybeDep2 (checkFiniteKind sig cr g wg r1 (kVal TRuntimeRep)) (checkFiniteKind sig cr g wg r2 (kVal TRuntimeRep)) $ \kr1 kr2 ->
            bindMaybeDep2 (checkFiniteKind sig cr g wg a (KTy KClassSort (TTypeHead s1 (I.forgetTy r1)))) (checkFiniteKind sig cr g wg b (KTy KClassSort (TTypeHead s2 (I.forgetTy r2)))) $ \ka kb ->
                Just (SynthKind kType (KArr km kmp kr1 kr2 ka kb))
synthFiniteKind _ _ _ _ (I.TArr _ _ _ _ _ _ _) = Nothing
synthFiniteKind sig cr g wg (I.TAll _ mf k b) =
    checkFiniteKind sig cr g wg mf (kVal TMatchability) >>=? \km ->
        wfFiniteKind sig cr g wg k >>=? \wk ->
            checkFiniteKind sig cr (EType (I.forgetK k) : g) (ExtendCtx (TypeEntry wk) wg) b kType >>=? \kb -> Just (SynthKind kType (KAll km wk kb))
synthFiniteKind sig cr g wg (I.TExists _ k b) =
    wfFiniteKind sig cr g wg k >>=? \wk ->
        checkFiniteKind sig cr (EType (I.forgetK k) : g) (ExtendCtx (TypeEntry wk) wg) b kType >>=? \kb -> Just (SynthKind kType (KExists wk kb))
synthFiniteKind sig cr g wg (I.TPi tm vis mp a b) =
    canonicalRetained tm vis (I.forgetTy mp) (I.forgetTy a) (I.forgetTy b) >>=? \canonical ->
        checkFiniteKind sig cr g wg mp (kVal TMultiplicity) >>=? \kmp ->
            checkFiniteKind sig cr g wg a kType >>=? \ka ->
                checkFiniteKind sig cr (ERet (I.forgetTy a) : g) (ExtendCtx (RetEntry (SomeRuntimeType (liftedResult ka))) wg) b kType >>=? \kb -> Just (SynthKind kType (KPi canonical kmp ka kb))
synthFiniteKind sig cr g wg (I.TCoArr k1 k2 t1 t2 b) =
    wfFiniteResultKind sig cr g wg k1 >>=? \wrk1 ->
        wfFiniteResultKind sig cr g wg k2 >>=? \wrk2 ->
            checkFiniteKind sig cr g wg t1 (I.forgetK k1) >>=? \kt1 ->
                checkFiniteKind sig cr g wg t2 (I.forgetK k2) >>=? \kt2 ->
                    checkFiniteKind sig cr (ECoer (I.forgetTy t1) (I.forgetTy t2) : g) (ExtendCtx (NomEntry kt1 kt2) wg) b kType >>=? \kb ->
                        Just (SynthKind kType (KCoArr wrk1 wrk2 kt1 kt2 kb))
synthFiniteKind sig cr g wg (I.TCoArrR t1 t2 b) =
    checkFiniteKind sig cr g wg t1 kType >>=? \k1 ->
        checkFiniteKind sig cr g wg t2 kType >>=? \k2 ->
            checkFiniteKind sig cr (ECoerR (I.forgetTy t1) (I.forgetTy t2) : g) (ExtendCtx (RepEntry (liftedResult k1) (liftedResult k2)) wg) b kType >>=? \kb -> Just (SynthKind kType (KCoArrR k1 k2 kb))
synthFiniteKind sig cr g wg (I.TSolo a) =
    checkFiniteKind sig cr g wg a kType >>=? \ka -> Just (SynthKind (KTy KClassSort (TTypeHead SortType (TRepTuple (liftedRepTy : [])))) (KSolo ka))
synthFiniteKind _ _ _ _ (I.TPrim p) = Just (SynthKind (KTy KClassSort (TTypeHead SortType (primRepTy p))) KPrim)
synthFiniteKind sig cr g wg (I.TFam f args) =
    lookupDecl sig cr f >>=? \(Found decl l) -> case decl of
        MkFamilyDecl ks _ _ -> checkFiniteKArgs (checksForTypes sig cr g wg args) ks [] >>=? \ka -> Just (SynthKind kType (KFamily l ka))
        MkIdxFamilyDecl ks res _ _ ->
            checkFiniteKArgs (checksForTypes sig cr g wg args) ks [] >>=? \ka ->
                idxFamilyResKindIn sig cr g (I.forgetTys args) l ka >>=? \kr ->
                    Just (SynthKind (kVal (substParams (revTys (I.forgetTys args)) res)) (KIdxFamily l ka kr))
        MkDecl _ _ -> Nothing
        MkCoDecl _ _ -> Nothing
        MkNewDecl _ _ -> Nothing
synthFiniteKind sig cr _ _ (I.TCon d) =
    lookupDeclEntry sig cr d >>=? \(SigEntry _ l rigid (Is k) _) ->
        rigid >>=? \Refl -> Just (SynthKind k (KCon l))
synthFiniteKind sig cr g wg (I.TApp f a) =
    synthFiniteKind sig cr g wg f >>=? \(SynthKind kf df) ->
        case kf of
            KFun _ k1 k2 ->
                checkFiniteKind sig cr g wg a k1 >>=? \da ->
                    typeRetKindDec k2 >>=? \trk ->
                        Just (SynthKind (substKind Zero (typeRepl (I.forgetTy a)) k2) (KApp df da trk))
            KTy _ _ -> Nothing
            KCoFun _ _ _ -> Nothing
synthFiniteKind sig cr g wg (I.TCast t kco) =
    kcoSynthFinite sig cr g wg kco >>=? \(KCoSynth k1 k2 dkco) ->
        tcastKindSynth sig cr g wg t k1 k2 dkco
synthFiniteKind sig cr g wg (I.TCApp f co) =
    synthFiniteKind sig cr g wg f >>=? \(SynthKind kf df) ->
        case kf of
            KCoFun t1 t2 k -> case relCtxLength g of
                Refl ->
                    coSynthFinite sig cr (relCtx g) (relWfCtx g wg) co >>=? \(CoSynth u1 u2 dco) ->
                        eqTy t1 u1 >>=? \Refl ->
                            eqTy t2 u2 >>=? \Refl ->
                                typeRetKindDec k >>=? \trk ->
                                    Just (SynthKind (substKind Zero (coerRepl (I.forgetCo co)) k) (KCApp df dco trk))
            KTy _ _ -> Nothing
            KFun _ _ _ -> Nothing
synthFiniteKind sig cr g wg (I.TPro d i ts fs) = proKind sig cr g wg d i ts fs >>=? \kt -> Just (SynthKind (kVal (tConApp d (I.forgetTys ts))) kt)
synthFiniteKind sig cr g wg (I.TTm e) =
    synthRelevantScoped sig cr g wg e >>=? \(TypedSynth h a de rt) ->
        eqTy (reflect (I.forgetE e)) (TTm (I.forgetE e)) >>=? \eq ->
            Just (SynthKind (KTy (KClassVal h) a) (KTm de rt eq))

-- | Instantiate the declared lifted result type of an index-valued family from the checked signature or known schemes.
idxFamilyResKindIn ::
    forall {f} {ks} {res} {mode} {rules}.
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) (ts :: List Ty) ->
    Lookup sig f (MkIdxFamilyDecl ks res mode rules) ->
    KArgs sig g ts ks [] ->
    Maybe (HasKind sig g (substParams (revTys ts) res) KType)
idxFamilyResKindIn sig cr g ts l ka = case cr of
    InSignature (Just ws) _ _ -> idxFamilyResKind sig g ts ws l ka
    DuringValidation _ _ facts -> case lookupVal sig l of
        Is (MkIdxFamilyDecl ks res _ _) ->
            lookupScheme facts ks res kType >>=? \(Generic wk _ hk) ->
                instantiateKind sig g ks ts res wk hk ka
    _ -> Nothing

-- | Reuse a checked declaration only when checking supplied a well-formed signature.
knownSignature :: CheckRoles sig -> Maybe (WfSig sig)
knownSignature (InSignature ws _ _) = ws
knownSignature _ = Nothing

-- | Build an arrow kinding derivation from its checked runtime domain and codomain.
arrKindFromRuntime ::
    HasKind sig g mf (KVal TMatchability) ->
    HasKind sig g mp (KVal TMultiplicity) ->
    RuntimeType sig g (TTypeHead s1 r1) a ->
    RuntimeType sig g (TTypeHead s2 r2) b ->
    HasKind sig g (TArr tm mf mp (TTypeHead s1 r1) (TTypeHead s2 r2) a b) KType
arrKindFromRuntime km kmp (RuntimeType kr1 ka) (RuntimeType kr2 kb) = KArr km kmp kr1 kr2 ka kb

-- | Recover the runtime sort of one endpoint of a checked nominal coercion.
nominalRuntime ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (co :: I.Co (LocalScope g)) (t :: Ty) ->
    CoHas sig g (I.forgetCo co) a b ->
    End a b t ->
    Maybe (SomeRuntimeType sig g t)
nominalRuntime sig cr g wg co t d side =
    nominalKind sig cr g wg co t d side >>=? \case
        SynthKind k@(KTy KClassSort (TTypeHead _ _)) kt ->
            hasKindWfKind sig lookupEntry (knownSignature cr) g t k wg kt >>=? \case
                WfKTypeHead kr -> Just (SomeRuntimeType (RuntimeType kr kt))
        _ -> Nothing

-- | Recover the runtime sort of one endpoint of a checked representational coercion.
representationalRuntime ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (co :: I.RCo (LocalScope g)) (t :: Ty) ->
    RCoHas sig g (I.forgetRCo co) a b ->
    End a b t ->
    Maybe (SomeRuntimeType sig g t)
representationalRuntime sig cr g wg co t d side =
    representationalKind sig cr g wg co t d side >>=? \case
        SynthKind k@(KTy KClassSort (TTypeHead _ _)) kt ->
            hasKindWfKind sig lookupEntry (knownSignature cr) g t k wg kt >>=? \case
                WfKTypeHead kr -> Just (SomeRuntimeType (RuntimeType kr kt))
        _ -> Nothing

-- | Use an existing context declaration or the demanded type of a coercion.
nominalKind ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (co :: I.Co (LocalScope g)) (t :: Ty) ->
    CoHas sig g (I.forgetCo co) a b ->
    End a b t ->
    Maybe (SynthKind sig g t)
nominalKind _ _ _ _ (I.CoAll _ _ _ _) _ (CAll km wk kb1 _ _) LeftEnd = Just (SynthKind kType (KAll km wk kb1))
nominalKind _ _ _ _ (I.CoMultMul _ _) _ (CMultMul _ _ kp1 _ kq1 _) LeftEnd = Just (SynthKind (kVal TMultiplicity) (KMultMul kp1 kq1))
nominalKind _ _ _ _ (I.CoMultMul _ _) _ (CMultMul _ _ _ kp2 _ kq2) RightEnd = Just (SynthKind (kVal TMultiplicity) (KMultMul kp2 kq2))
nominalKind _ _ _ _ (I.CoArr _ _ _ _ _) _ (CArr km _ kmp1 _ _ ra1 _ _ rb1 _) LeftEnd = Just (SynthKind kType (arrKindFromRuntime km kmp1 ra1 rb1))
nominalKind _ _ _ _ (I.CoAll _ _ _ _) _ (CAll km wk _ kb2 _) RightEnd = Just (SynthKind kType (KAll km wk kb2))
nominalKind _ _ _ _ (I.CoArr _ _ _ _ _) _ (CArr km _ _ kmp2 _ _ ra2 _ _ rb2) RightEnd = Just (SynthKind kType (arrKindFromRuntime km kmp2 ra2 rb2))
nominalKind sig cr g wg (I.CoSym c) t (CSym d) LeftEnd = nominalKind sig cr g wg c t d RightEnd
nominalKind sig cr g wg (I.CoTrans c _) t (CTrans d _) LeftEnd = nominalKind sig cr g wg c t d LeftEnd
nominalKind sig cr g wg (I.CoCon d cs) _ (CCon ds _ _) LeftEnd = constructorKind sig cr d >>=? \kf -> constructorArguments sig cr g wg cs ds (TCon d) kf LeftEnd
nominalKind sig cr g wg (I.CoPro d i ts cs) _ (CPro ds _ _) LeftEnd = promotedEnd sig cr g wg d i ts cs ds LeftEnd
nominalKind sig cr g wg (I.CoSym c) t (CSym d) RightEnd = nominalKind sig cr g wg c t d LeftEnd
nominalKind sig cr g wg (I.CoTrans _ c) t (CTrans _ d) RightEnd = nominalKind sig cr g wg c t d RightEnd
nominalKind sig cr g wg (I.CoCon d cs) _ (CCon ds _ _) RightEnd = constructorKind sig cr d >>=? \kf -> constructorArguments sig cr g wg cs ds (TCon d) kf RightEnd
nominalKind sig cr g wg (I.CoPro d i ts cs) _ (CPro ds _ _) RightEnd = promotedEnd sig cr g wg d i ts cs ds RightEnd
nominalKind sig cr g wg (I.CoRefl raw) _ (CRefl _) side = case sameEndpoint side of
    Refl -> synthFiniteKind sig cr g wg raw
nominalKind sig _ g wg (I.CoVar _) t (CVar l) LeftEnd = case lookupEntryWf sig g wg l of
    NomEntry ka _ -> case kindOfD sig g t ka of Is k -> Just (SynthKind k ka)
nominalKind sig _ g wg (I.CoVar _) t (CVar l) RightEnd = case lookupEntryWf sig g wg l of
    NomEntry _ kb -> case kindOfD sig g t kb of Is k -> Just (SynthKind k kb)
nominalKind sig cr g wg (I.CoStep e _) _ (CStep _ _ de) LeftEnd = case typeOfD sig (relCtx g) (I.forgetE e) de of
    Is a -> case Is (sourceResultForm (I.forgetE e)) of
        Is True -> case sourceRuntime sig (relCtx g) (I.forgetE e) (relWfCtx g wg) Refl de of
            SomeRuntimeType rt -> case runtimeHeadOf sig (relCtx g) a rt of
                Is h -> canonicalTermKind (I.forgetE e) (TypedSynth h a de rt)
        Is False -> synthRelevantScoped sig cr g wg e >>=? canonicalTermKind (I.forgetE e)
nominalKind sig cr g wg (I.CoStep _ e) _ (CStep _ de _) RightEnd = case typeOfD sig (relCtx g) (I.forgetE e) de of
    Is a -> case Is (sourceResultForm (I.forgetE e)) of
        Is False -> Nothing
        Is True -> case sourceRuntime sig (relCtx g) (I.forgetE e) (relWfCtx g wg) Refl de of
            SomeRuntimeType rt -> case runtimeHeadOf sig (relCtx g) a rt of
                Is h -> reflectedKind sig cr g wg e de rt >>=? \k -> Just (SynthKind (KTy (KClassVal h) a) k)
nominalKind sig cr g wg (I.CoCall f cs) _ (CCall ds d1 _) LeftEnd = case coEndsArgs sig g (I.forgetCos cs) ds of
    Is2 as _ -> callKind sig cr g wg f cs as ds LeftEnd d1
nominalKind sig cr g wg (I.CoCall f cs) _ (CCall ds _ d2) RightEnd = case coEndsArgs sig g (I.forgetCos cs) ds of
    Is2 _ bs -> callKind sig cr g wg f cs bs ds RightEnd d2
nominalKind sig _ g _ (I.CoGRefl t _) _ (CGRefl kt _ _) LeftEnd = case kindOfD sig g (I.forgetTy t) kt of
    Is k -> Just (SynthKind k kt)
nominalKind sig cr g wg (I.CoGRefl t c) _ (CGRefl kt dc _) RightEnd = coherentTerm sig cr g wg t c kt dc >>=? \(TypedSynth h a de rt) -> Just (SynthKind (KTy (KClassVal h) a) (KTm de rt Refl))
nominalKind sig _ g wg (I.CoAppE _ _) (TTm e) (CAppE _ _ de1 _) LeftEnd = case typeOfD sig (relCtx g) e de1 of
    Is a -> case Is (sourceResultForm e) of
        Is False -> Nothing
        Is True -> case sourceRuntime sig (relCtx g) e (relWfCtx g wg) Refl de1 of
            SomeRuntimeType rt -> case runtimeHeadOf sig (relCtx g) a rt of
                Is h -> Just (SynthKind (KTy (KClassVal h) a) (KTm de1 rt Refl))
nominalKind sig _ g wg (I.CoAppE _ _) (TTm e) (CAppE _ _ _ de2) RightEnd = case typeOfD sig (relCtx g) e de2 of
    Is a -> case Is (sourceResultForm e) of
        Is False -> Nothing
        Is True -> case sourceRuntime sig (relCtx g) e (relWfCtx g wg) Refl de2 of
            SomeRuntimeType rt -> case runtimeHeadOf sig (relCtx g) a rt of
                Is h -> Just (SynthKind (KTy (KClassVal h) a) (KTm de2 rt Refl))
nominalKind sig cr g wg co t dc side = case co of
    I.CoFieldR j _ xs kos es c -> case dc of
        CFieldR d le re ld lc sl1 sl2 sa ok _ _ ->
            knownSignature cr >>=? \ws -> case rcoEnds sig g (I.forgetRCo c) d of
                Is2 src dst -> case side of
                    LeftEnd -> fromField sig g src src (I.forgetTys xs) (I.forgetRArgs kos) (I.forgetEs es) t ws le le ld lc sa ok (representationalKind sig cr g wg c src d LeftEnd)
                    RightEnd ->
                        rightField
                            sig
                            g
                            src
                            dst
                            (I.forgetTys xs)
                            (I.forgetRArgs kos)
                            (I.forgetEs es)
                            t
                            ws
                            le
                            re
                            ld
                            lc
                            sa
                            ok
                            (representationalKind sig cr g wg c src d LeftEnd)
                            (representationalKind sig cr g wg c dst d RightEnd)
                            (\(Is slots) (Is as) (Is bs) -> repProjection slots j (I.forgetRCo c) as bs (I.forgetTys xs) (I.forgetRArgs kos) (I.forgetEs es) d le re ld lc sl1 sl2 ok)
    I.CoInst (I.CoAll _ _ kk body) arg -> case dc of
        CInst (CAll _ _ kb1 kb2 db) darg kt1 kt2 -> case coEnds sig (EType (I.forgetK kk) : g) (I.forgetCo body) db of
            Is2 b1 b2 -> case coEnds sig g (I.forgetCo arg) darg of
                Is2 t1 t2 -> case side of
                    LeftEnd -> instantiateForallBody sig lookupEntry g wg (I.forgetK kk) b1 t1 (Just kt1) (Just (SynthKind kType kb1)) <|> existing
                    RightEnd -> instantiateForallBody sig lookupEntry g wg (I.forgetK kk) b2 t2 (Just kt2) (Just (SynthKind kType kb2)) <|> existing
    I.CoInst c arg -> case dc of
        CInst d darg kt1 kt2 -> case coEnds sig g (I.forgetCo c) d of
            Is2 left@(TAll _ _ k1 b1) right@(TAll _ _ k2 b2) -> case coEnds sig g (I.forgetCo arg) darg of
                Is2 t1 t2 -> case side of
                    LeftEnd -> instantiateForall sig lookupEntry g wg k1 b1 t1 (Just kt1) (nominalKind sig cr g wg c left d LeftEnd) <|> existing
                    RightEnd -> instantiateForall sig lookupEntry g wg k2 b2 t2 (Just kt2) (nominalKind sig cr g wg c right d RightEnd) <|> existing
    I.CoInstR c arg -> case dc of
        CInstR d darg kt1 kt2 -> case coEnds sig g (I.forgetCo c) d of
            Is2 left@(TPi _ _ _ a1 _) right@(TPi _ _ _ a2 _) -> case coEnds sig g (I.forgetCo arg) darg of
                Is2 t1 t2 -> case side of
                    LeftEnd -> instantiateFun sig lookupEntry g wg left RetainedFun (unreflect t1) (nominalKind sig cr g wg c left d LeftEnd) (\_ -> endTermIn sig cr g wg arg t1 a1 darg kt1 LeftEnd) <|> existing
                    RightEnd -> instantiateFun sig lookupEntry g wg right RetainedFun (unreflect t2) (nominalKind sig cr g wg c right d RightEnd) (\_ -> endTermIn sig cr g wg arg t2 a2 darg kt2 RightEnd) <|> existing
    I.CoCoArr e1 e2 b -> case dc of
        CCoArr kt1 ks1 kt2 ks2 kb1 kb2 d1 d2 db _ -> case coEnds sig g (I.forgetCo e1) d1 of
            Is2 t1 t2 -> case coEnds sig g (I.forgetCo e2) d2 of
                Is2 s1 s2 -> case coEnds sig (ECoer t1 s1 : g) (I.forgetCo b) db of
                    Is2 _ b2 -> case side of
                        LeftEnd -> case kindOfD sig g t1 kt1 of
                            Is k1 -> case kindOfD sig g s1 ks1 of
                                Is k1' ->
                                    ( hasKindWfResultKind sig lookupEntry (knownSignature cr) g t1 k1 wg kt1 >>=? \wrk1 ->
                                        hasKindWfResultKind sig lookupEntry (knownSignature cr) g s1 k1' wg ks1 >>=? \wrk1' ->
                                            Just (SynthKind kType (KCoArr wrk1 wrk1' kt1 ks1 kb1))
                                    )
                                        <|> existing
                        RightEnd -> case kindOfD sig g t2 kt2 of
                            Is k2 -> case kindOfD sig g s2 ks2 of
                                Is k2' ->
                                    ( hasKindWfResultKind sig lookupEntry (knownSignature cr) g t2 k2 wg kt2 >>=? \wrk2 ->
                                        hasKindWfResultKind sig lookupEntry (knownSignature cr) g s2 k2' wg ks2 >>=? \wrk2' ->
                                            Just (SynthKind kType (KCoArr wrk2 wrk2' kt2 ks2 (castCoArrBodyKind sig g t1 s1 t2 s2 (I.forgetCo e1) (I.forgetCo e2) b2 d1 d2 kb2)))
                                    )
                                        <|> existing
    I.CoCoLam e1 e2 cb -> case dc of
        CCoLam kt1 ks1 kt2 ks2 d1 d2 db _ kr1 du1 kr2 du2 -> case coEnds sig g (I.forgetCo e1) d1 of
            Is2 t1 t2 -> case coEnds sig g (I.forgetCo e2) d2 of
                Is2 s1 s2 -> case coEnds sig (ECoer t1 s1 : g) (I.forgetCo cb) db of
                    Is2 u1 u2 -> case side of
                        LeftEnd -> case typeOfD sig (ECoer t1 s1 : relCtx g) (unreflect u1) du1 of
                            Is r1 -> case kindOfD sig g t1 kt1 of
                                Is k1 -> case kindOfD sig g s1 ks1 of
                                    Is k1' ->
                                        ( hasKindWfResultKind sig lookupEntry (knownSignature cr) g t1 k1 wg kt1 >>=? \wrk1 ->
                                            hasKindWfResultKind sig lookupEntry (knownSignature cr) g s1 k1' wg ks1 >>=? \wrk1' ->
                                                let kd = KCoArr (relWkWfResultKind g wrk1) (relWkWfResultKind g wrk1') (relWkKind g kt1) (relWkKind g ks1) kr1
                                                 in Just (SynthKind (kVal (TCoArr k1 k1' t1 s1 r1)) (KTm (TyCoLam (relWkWfResultKind g wrk1) (relWkWfResultKind g wrk1') (relWkKind g kt1) (relWkKind g ks1) kr1 du1) (liftedResult kd) Refl))
                                        )
                                            <|> existing
                        RightEnd -> case typeOfD sig (ECoer t1 s1 : relCtx g) (unreflect u2) du2 of
                            Is r2 -> case kindOfD sig g t2 kt2 of
                                Is k2 -> case kindOfD sig g s2 ks2 of
                                    Is k2' ->
                                        ( hasKindWfResultKind sig lookupEntry (knownSignature cr) g t2 k2 wg kt2 >>=? \wrk2 ->
                                            hasKindWfResultKind sig lookupEntry (knownSignature cr) g s2 k2' wg ks2 >>=? \wrk2' ->
                                                let eta = CoTrans (CoTrans (shiftCo Zero (I.forgetCo e1)) (CoVar Zero)) (CoSym (shiftCo Zero (I.forgetCo e2)))
                                                    kr2' = castCoArrBodyKind sig (relCtx g) t1 s1 t2 s2 (I.forgetCo e1) (I.forgetCo e2) r2 (relWkCo g d1) (relWkCo g d2) kr2
                                                    du2' = adjustCoLamBodyTy sig g t1 s1 t2 s2 (I.forgetCo e1) (I.forgetCo e2) (unreflect u2) r2 d1 d2 du2
                                                    kd = KCoArr (relWkWfResultKind g wrk2) (relWkWfResultKind g wrk2') (relWkKind g kt2) (relWkKind g ks2) kr2'
                                                 in Just (SynthKind (kVal (TCoArr k2 k2' t2 s2 (instCo (shiftTy (Succ Zero) r2) eta))) (KTm (TyCoLam (relWkWfResultKind g wrk2) (relWkWfResultKind g wrk2') (relWkKind g kt2) (relWkKind g ks2) kr2' du2') (liftedResult kd) Refl))
                                        )
                                            <|> existing
    I.CoCoInst c c1 c2 -> case dc of
        CCoInst d d1 d2 -> case coEnds sig g (I.forgetCo c) d of
            Is2 left@(TCoArr _ _ l1 r1 b1) right@(TCoArr _ _ l2 r2 b2) -> case side of
                LeftEnd -> instantiateNomCo sig lookupEntry g wg l1 r1 b1 (I.forgetCo c1) d1 (nominalKind sig cr g wg c left d LeftEnd) <|> existing
                RightEnd -> instantiateNomCo sig lookupEntry g wg l2 r2 b2 (I.forgetCo c2) d2 (nominalKind sig cr g wg c right d RightEnd) <|> existing
    I.CoPiDom c -> case dc of
        CPiDom d -> case coEnds sig g (I.forgetCo c) d of
            Is2 a b -> case side of
                LeftEnd -> (funDomain a RetainedFun <$> nominalKind sig cr g wg c a d LeftEnd) <|> existing
                RightEnd -> (funDomain b RetainedFun <$> nominalKind sig cr g wg c b d RightEnd) <|> existing
    I.CoKindDom kc -> case dc of
        CKindDom d -> case kcoEnds sig g (I.forgetKCo kc) d of
            Is2 k1@(KTy (KClassVal h1) _) k2@(KTy (KClassVal h2) _) -> case side of
                LeftEnd ->
                    (kcoWfKind sig cr g wg kc k1 d LeftEnd >>=? \(WfKTy _ kx) -> Just (SynthKind (KTy KClassSort h1) kx))
                        <|> existing
                RightEnd ->
                    (kcoWfKind sig cr g wg kc k2 d RightEnd >>=? \(WfKTy _ ky) -> Just (SynthKind (KTy KClassSort h2) ky))
                        <|> existing
        CKindDomSort d -> case kcoEnds sig g (I.forgetKCo kc) d of
            Is2 k1@(KTy KClassSort _) k2@(KTy KClassSort _) -> case side of
                LeftEnd ->
                    (kcoWfKind sig cr g wg kc k1 d LeftEnd >>=? \(WfKTypeHead kr) -> Just (SynthKind (KTy KClassSort TSort) (KTypeHead kr)))
                        <|> existing
                RightEnd ->
                    (kcoWfKind sig cr g wg kc k2 d RightEnd >>=? \(WfKTypeHead kr) -> Just (SynthKind (KTy KClassSort TSort) (KTypeHead kr)))
                        <|> existing
    I.CoCoArrL r -> case dc of
        CCoArrL d -> case rcoEnds sig g (I.forgetRCo r) d of
            Is2 a@(TCoArr _ _ x _ _) b@(TCoArr _ _ y _ _) -> case side of
                LeftEnd -> (representationalKind sig cr g wg r a d LeftEnd >>=? \(SynthKind _ (KCoArr _ _ kx _ _)) -> case kindOfD sig g x kx of Is k -> Just (SynthKind k kx)) <|> existing
                RightEnd -> (representationalKind sig cr g wg r b d RightEnd >>=? \(SynthKind _ (KCoArr _ _ ky _ _)) -> case kindOfD sig g y ky of Is k -> Just (SynthKind k ky)) <|> existing
    I.CoCoArrR r -> case dc of
        CCoArrR d -> case rcoEnds sig g (I.forgetRCo r) d of
            Is2 a@(TCoArr _ _ _ x _) b@(TCoArr _ _ _ y _) -> case side of
                LeftEnd -> (representationalKind sig cr g wg r a d LeftEnd >>=? \(SynthKind _ (KCoArr _ _ _ kx _)) -> case kindOfD sig g x kx of Is k -> Just (SynthKind k kx)) <|> existing
                RightEnd -> (representationalKind sig cr g wg r b d RightEnd >>=? \(SynthKind _ (KCoArr _ _ _ ky _)) -> case kindOfD sig g y ky of Is k -> Just (SynthKind k ky)) <|> existing
    I.CoSelMult c -> case dc of
        CSelMult left right d -> case coEnds sig g (I.forgetCo c) d of
            Is2 a b -> case side of
                LeftEnd -> (funMultKind left <$> nominalKind sig cr g wg c a d LeftEnd) <|> existing
                RightEnd -> (funMultKind right <$> nominalKind sig cr g wg c b d RightEnd) <|> existing
    I.CoSelMultR r -> case dc of
        CSelMultR left right d -> case rcoEnds sig g (I.forgetRCo r) d of
            Is2 a b -> case side of
                LeftEnd -> (funMultKind left <$> representationalKind sig cr g wg r a d LeftEnd) <|> existing
                RightEnd -> (funMultKind right <$> representationalKind sig cr g wg r b d RightEnd) <|> existing
    I.CoDom c -> case dc of
        CDom left right d -> case coEnds sig g (I.forgetCo c) d of
            Is2 a b -> case side of
                LeftEnd -> (funDomain a left <$> nominalKind sig cr g wg c a d LeftEnd) <|> existing
                RightEnd -> (funDomain b right <$> nominalKind sig cr g wg c b d RightEnd) <|> existing
    I.CoCod c -> case dc of
        CCod d -> case coEnds sig g (I.forgetCo c) d of
            Is2 a@(TArr _ _ _ _ h2a _ x) b@(TArr _ _ _ _ h2b _ y) -> case side of
                LeftEnd -> (arrCodomain h2a x <$> nominalKind sig cr g wg c a d LeftEnd) <|> existing
                RightEnd -> (arrCodomain h2b y <$> nominalKind sig cr g wg c b d RightEnd) <|> existing
    I.CoNth i c -> case scopedNth i c dc side of
        Just k -> Just k
        Nothing -> existing
    _ -> existing
  where
    existing = case nominalEnd sig lookupEntry (knownSignature cr) g wg (I.forgetCo co) dc side of
        Just k -> Just k
        Nothing -> case localEnd sig g wg (I.forgetCo co) t dc side of
            Just k -> Just k
            Nothing -> fromNominalDeclaration sig cr g wg co t dc side $
                case sourceFamilyHead sig cr g wg co t side of
                    Just k -> Just k
                    Nothing -> canonical sig lookupEntry g wg t
    scopedNth :: foreach (i :: Nat) (child :: I.Co (LocalScope g)) -> CoHas sig g (CoNth i (I.forgetCo child)) a b -> End a b t -> Maybe (SynthKind sig g t)
    scopedNth i child (CNthCon d le _ l _) LeftEnd = case coEnds sig g (I.forgetCo child) d of
        Is2 u _ -> selectedSource sig cr g wg i child t d LeftEnd <|> projectSpine sig lookupEntry g wg u le l (nominalKind sig cr g wg child u d LeftEnd)
    scopedNth i child (CNthCon d _ re _ l) RightEnd = case coEnds sig g (I.forgetCo child) d of
        Is2 _ u -> selectedSource sig cr g wg i child t d RightEnd <|> projectSpine sig lookupEntry g wg u re l (nominalKind sig cr g wg child u d RightEnd)
    scopedNth i child (CNthPro d l _) LeftEnd = case coEnds sig g (I.forgetCo child) d of
        Is2 u@(TPro _ _ _ fs) _ -> selectedSource sig cr g wg i child t d LeftEnd <|> projectPromoted sig lookupEntry g wg fs l (nominalKind sig cr g wg child u d LeftEnd)
    scopedNth i child (CNthPro d _ l) RightEnd = case coEnds sig g (I.forgetCo child) d of
        Is2 _ u@(TPro _ _ _ fs) -> selectedSource sig cr g wg i child t d RightEnd <|> projectPromoted sig lookupEntry g wg fs l (nominalKind sig cr g wg child u d RightEnd)

-- | Follow the chosen side of a projection to its original scoped constructor argument.
selectedSource ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (i :: Nat) (c :: I.Co (LocalScope g)) (want :: Ty) -> CoHas sig g (I.forgetCo c) a b -> End a b chosen -> Maybe (SynthKind sig g want)
selectedSource sig cr g wg i (I.CoSym c) want (CSym h) LeftEnd = selectedSource sig cr g wg i c want h RightEnd
selectedSource sig cr g wg i (I.CoSym c) want (CSym h) RightEnd = selectedSource sig cr g wg i c want h LeftEnd
selectedSource sig cr g wg i (I.CoTrans c _) want (CTrans h _) LeftEnd = selectedSource sig cr g wg i c want h LeftEnd
selectedSource sig cr g wg i (I.CoTrans _ c) want (CTrans _ h) RightEnd = selectedSource sig cr g wg i c want h RightEnd
selectedSource sig cr g wg i (I.CoCon _ cs) want (CCon hs _ _) LeftEnd = selectedArgument sig cr g wg i cs want hs LeftEnd
selectedSource sig cr g wg i (I.CoCon _ cs) want (CCon hs _ _) RightEnd = selectedArgument sig cr g wg i cs want hs RightEnd
selectedSource sig cr g wg i (I.CoPro _ _ _ cs) want (CPro hs _ _) LeftEnd = selectedArgument sig cr g wg i cs want hs LeftEnd
selectedSource sig cr g wg i (I.CoPro _ _ _ cs) want (CPro hs _ _) RightEnd = selectedArgument sig cr g wg i cs want hs RightEnd
selectedSource _ _ _ _ _ _ _ _ _ = Nothing

-- | Recover the kind of the selected original argument on the requested side.
selectedArgument ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (i :: Nat) (cs :: List (I.Co (LocalScope g))) (want :: Ty) -> CoArgs sig g (I.forgetCos cs) as bs -> End as bs chosen -> Maybe (SynthKind sig g want)
selectedArgument _ _ _ _ _ [] _ CoArgsNil _ = Nothing
selectedArgument sig cr g wg Zero (c : _) want (CoArgsCons h _) LeftEnd = case coEnds sig g (I.forgetCo c) h of
    Is2 a _ -> eqTy a want >>=? \Refl -> nominalKind sig cr g wg c want h LeftEnd
selectedArgument sig cr g wg Zero (c : _) want (CoArgsCons h _) RightEnd = case coEnds sig g (I.forgetCo c) h of
    Is2 _ b -> eqTy b want >>=? \Refl -> nominalKind sig cr g wg c want h RightEnd
selectedArgument sig cr g wg (Succ i) (_ : cs) want (CoArgsCons _ hs) LeftEnd = selectedArgument sig cr g wg i cs want hs LeftEnd
selectedArgument sig cr g wg (Succ i) (_ : cs) want (CoArgsCons _ hs) RightEnd = selectedArgument sig cr g wg i cs want hs RightEnd

-- | These projections preserve the context of their source coercion.
data FamilySelection = FamilyNth Nat | FamilyFunction | FamilyArgument

-- | A family application has a lifted kind when its original finite arguments check.
sourceFamilyHead ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (co :: I.Co (LocalScope g)) (t :: Ty) -> End a b t -> Maybe (SynthKind sig g t)
sourceFamilyHead sig cr g wg co t side = case side of
    LeftEnd -> selectedFamilyHead sig cr g wg co t [] True
    RightEnd -> selectedFamilyHead sig cr g wg co t [] False

-- | Follow the selected side to its original equation input. Each call consumes a coercion node.
selectedFamilyHead ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (co :: I.Co (LocalScope g)) (t :: Ty) -> List FamilySelection -> Bool -> Maybe (SynthKind sig g t)
selectedFamilyHead sig cr g wg co t path left = case co of
    I.CoSym c -> selectedFamilyHead sig cr g wg c t path (not left)
    I.CoTrans c d -> if left then selectedFamilyHead sig cr g wg c t path left else selectedFamilyHead sig cr g wg d t path left
    I.CoNth i c -> selectedFamilyHead sig cr g wg c t (FamilyNth i : path) left
    I.CoAppL c -> selectedFamilyHead sig cr g wg c t (FamilyFunction : path) left
    I.CoAppR c -> selectedFamilyHead sig cr g wg c t (FamilyArgument : path) left
    I.CoCon _ cs -> selectedFamilyArg sig cr g wg cs t path left
    I.CoPro _ _ _ cs -> selectedFamilyArg sig cr g wg cs t path left
    I.CoApp c d -> case path of
        FamilyFunction : rest -> selectedFamilyHead sig cr g wg c t rest left
        FamilyArgument : rest -> selectedFamilyHead sig cr g wg d t rest left
        _ -> Nothing
    I.CoFamily f _ _ actual -> case (left, path) of
        (True, []) ->
            eqTy t (TFam f (I.forgetTys actual)) >>=? \Refl ->
                lookupDecl sig cr f >>=? \(Found decl l) -> case decl of
                    MkFamilyDecl ks _ _ -> checkFiniteKArgs (checksForTypes sig cr g wg actual) ks [] >>=? \ka -> Just (SynthKind kType (KFamily l ka))
                    MkIdxFamilyDecl ks res _ _ ->
                        checkFiniteKArgs (checksForTypes sig cr g wg actual) ks [] >>=? \ka ->
                            idxFamilyResKindIn sig cr g (I.forgetTys actual) l ka >>=? \kr ->
                                Just (SynthKind (kVal (substParams (revTys (I.forgetTys actual)) res)) (KIdxFamily l ka kr))
                    _ -> Nothing
        _ -> Nothing
    _ -> Nothing

-- | A constructor projection selects its original argument. An application projection selects the last one.
selectedFamilyArg ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (cs :: List (I.Co (LocalScope g))) (t :: Ty) -> List FamilySelection -> Bool -> Maybe (SynthKind sig g t)
selectedFamilyArg sig cr g wg cs t path side = case cs of
    [] -> Nothing
    c : rest -> case path of
        FamilyNth Zero : ps -> selectedFamilyHead sig cr g wg c t ps side
        FamilyNth (Succ i) : ps -> selectedFamilyArg sig cr g wg rest t (FamilyNth i : ps) side
        FamilyArgument : ps -> case rest of
            [] -> selectedFamilyHead sig cr g wg c t ps side
            _ : _ -> selectedFamilyArg sig cr g wg rest t path side
        _ -> Nothing

-- | Recover the well-formedness of one endpoint of a kind coercion in @g@.
kcoWfKind ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (kco :: I.KCo (LocalScope g)) (k :: Kind) ->
    KCoHas sig g (I.forgetKCo kco) k1 k2 ->
    End k1 k2 k ->
    Maybe (WfKind sig g k)
kcoWfKind sig cr g wg (I.KCoRefl k) _ (KCRefl _) side = case sameEndpoint side of
    Refl -> wfFiniteKind sig cr g wg k
kcoWfKind sig cr g wg (I.KCoSym kc) k (KCSym d) LeftEnd = kcoWfKind sig cr g wg kc k d RightEnd
kcoWfKind sig cr g wg (I.KCoSym kc) k (KCSym d) RightEnd = kcoWfKind sig cr g wg kc k d LeftEnd
kcoWfKind sig cr g wg (I.KCoTrans a _) k (KCTrans da _) LeftEnd = kcoWfKind sig cr g wg a k da LeftEnd
kcoWfKind sig cr g wg (I.KCoTrans _ b) k (KCTrans _ db) RightEnd = kcoWfKind sig cr g wg b k db RightEnd
kcoWfKind _ _ _ _ (I.KCoTy _) _ (KCTy wk1 _ _) LeftEnd = Just wk1
kcoWfKind _ _ _ _ (I.KCoTy _) _ (KCTy _ wk2 _) RightEnd = Just wk2
kcoWfKind _ _ _ _ (I.KCoTy _) _ (KCTySort wk1 _ _) LeftEnd = Just wk1
kcoWfKind _ _ _ _ (I.KCoTy _) _ (KCTySort _ wk2 _) RightEnd = Just wk2
kcoWfKind _ _ _ _ (I.KCoFunK _ _ _) _ (KCFun _ _ km1 _ _ wk1 _ wkb1 _ trk1 _ _) LeftEnd = Just (WfKFun km1 wk1 wkb1 trk1)
kcoWfKind sig _ g _ (I.KCoFunK _ kc1 kc2) _ (KCFun skt _ _ km2 d1 wk1 wk2 _ wkb2 _ trk2 d2) RightEnd = case kcoEnds sig g (I.forgetKCo kc1) d1 of
    Is2 k1a k2a -> case kcoEnds sig (EType k1a : g) (I.forgetKCo kc2) d2 of
        Is2 _ k2b -> Just (WfKFun km2 wk2 (adjustFunBodyWfKind sig g k1a k2a (I.forgetKCo kc1) k2b skt wk1 d1 wkb2) (typeRetKindAdjust k1a (I.forgetKCo kc1) k2b trk2))
kcoWfKind _ _ _ _ (I.KCoCoFun _ _ _) _ (KCCoFun kt1 ks1 _ _ wkb1 _ trk1 _ _ _ _ _) LeftEnd = Just (WfKCoFun kt1 ks1 wkb1 trk1)
kcoWfKind sig _ g _ (I.KCoCoFun e1 e2 kc) _ (KCCoFun _ _ kt2 ks2 _ wkb2 _ trk2 d1 d2 dk _) RightEnd = case coEnds sig g (I.forgetCo e1) d1 of
    Is2 t1 t2 -> case coEnds sig g (I.forgetCo e2) d2 of
        Is2 s1 s2 -> case kcoEnds sig (ECoer t1 s1 : g) (I.forgetKCo kc) dk of
            Is2 _ kb2 ->
                Just
                    ( WfKCoFun
                        kt2
                        ks2
                        (adjustCoFunBodyWfKind sig g t1 s1 t2 s2 (I.forgetCo e1) (I.forgetCo e2) kb2 d1 d2 wkb2)
                        (typeRetKindInstCo kb2 (CoTrans (CoTrans (shiftCo Zero (I.forgetCo e1)) (CoVar Zero)) (CoSym (shiftCo Zero (I.forgetCo e2)))) trk2)
                    )
kcoWfKind sig cr g wg (I.KCoAllDom r) _ (KCAllDom d) LeftEnd = case rcoEnds sig g (I.forgetRCo r) d of
    Is2 a _ -> (representationalKind sig cr g wg r a d LeftEnd >>=? \(SynthKind _ (KAll _ wk _)) -> Just wk) <|> kcoEnd sig lookupEntry (knownSignature cr) g wg (KCoAllDom (I.forgetRCo r)) (KCAllDom d) LeftEnd
kcoWfKind sig cr g wg (I.KCoAllDom r) _ (KCAllDom d) RightEnd = case rcoEnds sig g (I.forgetRCo r) d of
    Is2 _ b -> (representationalKind sig cr g wg r b d RightEnd >>=? \(SynthKind _ (KAll _ wk _)) -> Just wk) <|> kcoEnd sig lookupEntry (knownSignature cr) g wg (KCoAllDom (I.forgetRCo r)) (KCAllDom d) RightEnd
kcoWfKind _ _ _ _ (I.KCoKind _) _ (KCKind _ _ wk1 _ _) LeftEnd = Just wk1
kcoWfKind _ _ _ _ (I.KCoKind _) _ (KCKind _ _ _ wk2 _) RightEnd = Just wk2

-- | A primitive representational declaration supplies both concrete kinds.
representationalKind ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (co :: I.RCo (LocalScope g)) (t :: Ty) ->
    RCoHas sig g (I.forgetRCo co) a b ->
    End a b t ->
    Maybe (SynthKind sig g t)
representationalKind _ _ _ _ (I.RCoAll _ _ _ _) _ (RCAll km wk kb1 _ _) LeftEnd = Just (SynthKind kType (KAll km wk kb1))
representationalKind _ _ _ _ (I.RCoArr _ _ _ _ _) _ (RCArr km _ kmp1 _ _ ka1 _ _ rb1 _) LeftEnd = Just (SynthKind kType (arrKindFromRuntime km kmp1 ka1 rb1))
representationalKind sig cr g wg (I.RCoCon d cs) _ (RCCon _ _ ds _ _) LeftEnd = constructorKind sig cr d >>=? \k -> representationArguments sig cr g wg cs ds (TCon d) k LeftEnd
representationalKind _ _ _ _ (I.RCoAll _ _ _ _) _ (RCAll km wk _ kb2 _) RightEnd = Just (SynthKind kType (KAll km wk kb2))
representationalKind _ _ _ _ (I.RCoArr _ _ _ _ _) _ (RCArr km _ _ kmp2 _ _ ka2 _ _ rb2) RightEnd = Just (SynthKind kType (arrKindFromRuntime km kmp2 ka2 rb2))
representationalKind sig cr g wg (I.RCoCon d cs) _ (RCCon _ _ ds _ _) RightEnd = constructorKind sig cr d >>=? \k -> representationArguments sig cr g wg cs ds (TCon d) k RightEnd
representationalKind sig cr g wg (I.RCoSym c) t (RCSym d) LeftEnd = representationalKind sig cr g wg c t d RightEnd
representationalKind sig cr g wg (I.RCoTrans c _) t (RCTrans d _) LeftEnd = representationalKind sig cr g wg c t d LeftEnd
representationalKind sig cr g wg (I.RCoSym c) t (RCSym d) RightEnd = representationalKind sig cr g wg c t d LeftEnd
representationalKind sig cr g wg (I.RCoTrans _ c) t (RCTrans _ d) RightEnd = representationalKind sig cr g wg c t d RightEnd
representationalKind sig cr g wg (I.RCoInst c x) _ (RCInst d kx) LeftEnd = case rcoEnds sig g (I.forgetRCo c) d of
    Is2 (TAll tm flag k body) _ -> representationalKind sig cr g wg c (TAll tm flag k body) d LeftEnd >>=? \outer -> Just (instKind sig g k body (I.forgetTy x) kx outer)
representationalKind sig cr g wg (I.RCoInst c x) _ (RCInst d kx) RightEnd = case rcoEnds sig g (I.forgetRCo c) d of
    Is2 _ (TAll tm flag k body) -> representationalKind sig cr g wg c (TAll tm flag k body) d RightEnd >>=? \outer -> Just (instKind sig g k body (I.forgetTy x) kx outer)
representationalKind sig cr g wg (I.RCoRefl raw) _ (RCRefl _) side = case sameEndpoint side of
    Refl -> synthFiniteKind sig cr g wg raw
representationalKind sig cr g wg (I.RCoSub co) t (RCSub dc) side = nominalKind sig cr g wg co t dc side
representationalKind _ _ _ _ (I.RCoSoloField _) _ (RCSoloField ka _ _) LeftEnd = Just (SynthKind kType ka)
representationalKind _ _ _ _ (I.RCoSoloField _) _ (RCSoloField _ kb _) RightEnd = Just (SynthKind kType kb)
representationalKind _ _ _ _ (I.RCoUTuple rs _) _ (RCUTuple _ ku1 _) LeftEnd = Just (SynthKind (KTy KClassSort (TTypeHead SortType (TRepTuple (I.forgetTys rs)))) (KUTuple ku1))
representationalKind _ _ _ _ (I.RCoUTuple rs _) _ (RCUTuple _ _ ku2) RightEnd = Just (SynthKind (KTy KClassSort (TTypeHead SortType (TRepTuple (I.forgetTys rs)))) (KUTuple ku2))
representationalKind _ _ _ _ (I.RCoUSum rs _) _ (RCUSum _ ku1 _) LeftEnd = Just (SynthKind (KTy KClassSort (TTypeHead SortType (TRepSum (I.forgetTys rs)))) (KUSum ku1))
representationalKind _ _ _ _ (I.RCoUSum rs _) _ (RCUSum _ _ ku2) RightEnd = Just (SynthKind (KTy KClassSort (TTypeHead SortType (TRepSum (I.forgetTys rs)))) (KUSum ku2))
representationalKind sig _ g wg (I.RCoVar _) t (RCVar l) LeftEnd = case lookupEntryWf sig g wg l of
    RepEntry rt@(RuntimeType _ ka) _ -> case runtimeHeadOf sig g t rt of
        Is h -> Just (SynthKind (KTy KClassSort h) ka)
representationalKind sig _ g wg (I.RCoVar _) t (RCVar l) RightEnd = case lookupEntryWf sig g wg l of
    RepEntry _ rt@(RuntimeType _ kb) -> case runtimeHeadOf sig g t rt of
        Is h -> Just (SynthKind (KTy KClassSort h) kb)
representationalKind sig cr g wg co t dc side = case co of
    I.RCoField j _ xs kos es c -> case dc of
        RCField d le re ld lc sl1 sl2 sa ok _ _ ->
            knownSignature cr >>=? \ws -> case rcoEnds sig g (I.forgetRCo c) d of
                Is2 src dst -> case side of
                    LeftEnd -> fromField sig g src src (I.forgetTys xs) (I.forgetRArgs kos) (I.forgetEs es) t ws le le ld lc sa ok (representationalKind sig cr g wg c src d LeftEnd)
                    RightEnd ->
                        rightField
                            sig
                            g
                            src
                            dst
                            (I.forgetTys xs)
                            (I.forgetRArgs kos)
                            (I.forgetEs es)
                            t
                            ws
                            le
                            re
                            ld
                            lc
                            sa
                            ok
                            (representationalKind sig cr g wg c src d LeftEnd)
                            (representationalKind sig cr g wg c dst d RightEnd)
                            (\(Is slots) (Is as) (Is bs) -> repProjection slots j (I.forgetRCo c) as bs (I.forgetTys xs) (I.forgetRArgs kos) (I.forgetEs es) d le re ld lc sl1 sl2 ok)
    I.RCoFunDom c -> case dc of
        RCFunDom left right d -> case rcoEnds sig g (I.forgetRCo c) d of
            Is2 a b -> case side of
                LeftEnd -> (funDomain a left <$> representationalKind sig cr g wg c a d LeftEnd) <|> existing
                RightEnd -> (funDomain b right <$> representationalKind sig cr g wg c b d RightEnd) <|> existing
    I.RCoDom c -> case dc of
        RCDom d -> case rcoEnds sig g (I.forgetRCo c) d of
            Is2 a@(TArr _ _ _ _ _ _ _) b@(TArr _ _ _ _ _ _ _) -> case side of
                LeftEnd -> (funDomain a OrdinaryFun <$> representationalKind sig cr g wg c a d LeftEnd) <|> existing
                RightEnd -> (funDomain b OrdinaryFun <$> representationalKind sig cr g wg c b d RightEnd) <|> existing
    I.RCoCod c -> case dc of
        RCCod d -> case rcoEnds sig g (I.forgetRCo c) d of
            Is2 a@(TArr _ _ _ _ h2a _ x) b@(TArr _ _ _ _ h2b _ y) -> case side of
                LeftEnd -> (arrCodomain h2a x <$> representationalKind sig cr g wg c a d LeftEnd) <|> existing
                RightEnd -> (arrCodomain h2b y <$> representationalKind sig cr g wg c b d RightEnd) <|> existing
    _ -> existing
  where
    existing = case repEnd sig lookupEntry (knownSignature cr) g wg (I.forgetRCo co) dc side of
        Just k -> Just k
        Nothing -> fromRepDeclaration sig cr g wg co t dc side (canonical sig lookupEntry g wg t)

-- | Demand the argument at the domain of the function's checked kind.
applicationKind ::
    foreach (x :: Ty) ->
    Maybe (SynthKind sig g f) ->
    (foreach (k :: Kind) -> Maybe (HasKind sig g x k)) ->
    Maybe (SynthKind sig g (TApp f x))
applicationKind x (Just (SynthKind (KFun _ dom cod) hf)) atDomain =
    atDomain dom >>=? \ha ->
        typeRetKindDec cod >>=? \trk ->
            Just (SynthKind (substKind Zero (typeRepl x) cod) (KApp hf ha trk))
applicationKind _ _ _ = Nothing

-- | Demand a coercion argument in @relCtx g@ at the domain of a coercion-arrow kind.
coApplicationKind ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (co :: I.Co (LocalScope g)) ->
    Maybe (SynthKind sig g f) ->
    Maybe (SynthKind sig g (TCApp f (I.forgetCo co)))
coApplicationKind sig cr g wg co (Just (SynthKind (KCoFun t1 t2 cod) hf)) = case relCtxLength g of
    Refl ->
        coSynthFinite sig cr (relCtx g) (relWfCtx g wg) co >>=? \(CoSynth u1 u2 dco) ->
            eqTy t1 u1 >>=? \Refl ->
                eqTy t2 u2 >>=? \Refl ->
                    typeRetKindDec cod >>=? \trk ->
                        Just (SynthKind (substKind Zero (coerRepl (I.forgetCo co)) cod) (KCApp hf dco trk))
coApplicationKind _ _ _ _ _ _ = Nothing

fromNominalDeclaration ::
    forall a b.
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (co :: I.Co (LocalScope g)) (t :: Ty) ->
    CoHas sig g (I.forgetCo co) a b ->
    End a b t ->
    Maybe (SynthKind sig g t) ->
    Maybe (SynthKind sig g t)
fromNominalDeclaration sig cr g wg co t d LeftEnd other = case nominalUses sig g (I.forgetCo co) d of
    Uses l _ -> withDeclaredKind sig cr g wg t l other
fromNominalDeclaration sig cr g wg co t d RightEnd other = case nominalUses sig g (I.forgetCo co) d of
    Uses _ r -> withDeclaredKind sig cr g wg t r other

fromRepDeclaration ::
    forall a b.
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (co :: I.RCo (LocalScope g)) (t :: Ty) ->
    RCoHas sig g (I.forgetRCo co) a b ->
    End a b t ->
    Maybe (SynthKind sig g t) ->
    Maybe (SynthKind sig g t)
fromRepDeclaration sig cr g wg co t d LeftEnd other = case reprUses sig g (I.forgetRCo co) d of
    Uses l _ -> withDeclaredKind sig cr g wg t l other
fromRepDeclaration sig cr g wg co t d RightEnd other = case reprUses sig g (I.forgetRCo co) d of
    Uses _ r -> withDeclaredKind sig cr g wg t r other

-- | Check the selected constructor arguments at the domains supplied by their preceding arguments.
constructorArguments ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (cs :: List (I.Co (LocalScope g))) ->
    CoArgs sig g (I.forgetCos cs) as bs ->
    foreach (f :: Ty) -> SynthKind sig g f -> End as bs ts -> Maybe (SynthKind sig g (applyTyArgs f ts))
constructorArguments _ _ _ _ [] CoArgsNil _ k LeftEnd = Just k
constructorArguments _ _ _ _ [] CoArgsNil _ k RightEnd = Just k
constructorArguments sig cr g wg (c : cs) (CoArgsCons d ds) f k LeftEnd = case coEnds sig g (I.forgetCo c) d of
    Is2 a _ -> applicationKind a (Just k) (\dom -> nominalAt sig cr g wg c a dom d LeftEnd) >>=? \j -> constructorArguments sig cr g wg cs ds (TApp f a) j LeftEnd
constructorArguments sig cr g wg (c : cs) (CoArgsCons d ds) f k RightEnd = case coEnds sig g (I.forgetCo c) d of
    Is2 _ b -> applicationKind b (Just k) (\dom -> nominalAt sig cr g wg c b dom d RightEnd) >>=? \j -> constructorArguments sig cr g wg cs ds (TApp f b) j RightEnd

-- | Only the selected side of a phantom argument is required.
representationArguments ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (cs :: List (I.RArg (LocalScope g))) ->
    RCoArgs sig g (I.forgetRArgs cs) rs as bs ->
    foreach (f :: Ty) -> SynthKind sig g f -> End as bs ts -> Maybe (SynthKind sig g (applyTyArgs f ts))
representationArguments sig cr g wg operands evidence f k side = case operands of
    [] -> case evidence of
        RCoArgsNil -> case side of
            LeftEnd -> Just k
            RightEnd -> Just k
    arg : cs -> case arg of
        I.RANom c -> case evidence of
            RCoArgsNom d ds -> case side of
                LeftEnd -> case coEnds sig g (I.forgetCo c) d of
                    Is2 a _ -> applicationKind a (Just k) (\dom -> nominalAt sig cr g wg c a dom d LeftEnd) >>=? \next -> representationArguments sig cr g wg cs ds (TApp f a) next LeftEnd
                RightEnd -> case coEnds sig g (I.forgetCo c) d of
                    Is2 _ a -> applicationKind a (Just k) (\dom -> nominalAt sig cr g wg c a dom d RightEnd) >>=? \next -> representationArguments sig cr g wg cs ds (TApp f a) next RightEnd
        I.RARep c -> case evidence of
            RCoArgsRep d ds -> case side of
                LeftEnd -> case rcoEnds sig g (I.forgetRCo c) d of
                    Is2 a _ -> applicationKind a (Just k) (\dom -> representationalAt sig cr g wg c a dom d LeftEnd) >>=? \next -> representationArguments sig cr g wg cs ds (TApp f a) next LeftEnd
                RightEnd -> case rcoEnds sig g (I.forgetRCo c) d of
                    Is2 _ a -> applicationKind a (Just k) (\dom -> representationalAt sig cr g wg c a dom d RightEnd) >>=? \next -> representationArguments sig cr g wg cs ds (TApp f a) next RightEnd
        I.RAPhant l r -> case evidence of
            RCoArgsPhant ds -> case side of
                LeftEnd -> applicationKind (I.forgetTy l) (Just k) (\dom -> checkFiniteKind sig cr g wg l dom) >>=? \next -> representationArguments sig cr g wg cs ds (TApp f (I.forgetTy l)) next LeftEnd
                RightEnd -> applicationKind (I.forgetTy r) (Just k) (\dom -> checkFiniteKind sig cr g wg r dom) >>=? \next -> representationArguments sig cr g wg cs ds (TApp f (I.forgetTy r)) next RightEnd
        I.RASizeOrd _ -> Nothing
        I.RASizeSub _ -> Nothing

-- | The checked head of a rigid datatype application.
constructorKind :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (d :: Nat) -> Maybe (SynthKind sig g (TCon d))
constructorKind sig cr d =
    lookupDeclEntry sig cr d >>=? \(SigEntry _ ld rigid (Is k) _) ->
        rigid >>=? \Refl -> Just (SynthKind k (KCon ld))

-- | Match an inferred endpoint against its demanded kind.
atKind :: foreach (k :: Kind) -> Maybe (SynthKind sig g t) -> Maybe (HasKind sig g t k)
atKind k value = value >>=? \(SynthKind j h) -> eqKind k j >>=? \Refl -> Just h

-- | A promoted constructor uses the selected endpoints of its field coercions.
promotedFields ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (cs :: List (I.Co (LocalScope g))) (fts :: List Ty) (env :: List Arg) ->
    CoArgs sig g (I.forgetCos cs) as bs ->
    End as bs ts ->
    Maybe (KFields sig g ts fts env)
promotedFields _ _ _ _ [] [] _ CoArgsNil LeftEnd = Just KFieldsNil
promotedFields _ _ _ _ [] [] _ CoArgsNil RightEnd = Just KFieldsNil
promotedFields sig cr g wg (c : cs) (ft : fts) env (CoArgsCons d ds) LeftEnd = case coEnds sig g (I.forgetCo c) d of
    Is2 a _ ->
        nominalAt sig cr g wg c a (kVal (substParamsD Zero env ft)) d LeftEnd >>=? \ha ->
            hasKindWfKind sig lookupEntry (knownSignature cr) (relCtx g) a (kVal (substParamsD Zero env ft)) (relWfCtx g wg) (relWkKind g ha) >>=? \case
                WfKTy _ kft ->
                    promotedFields sig cr g wg cs fts (ArgTy a : env) ds LeftEnd >>=? \hs -> Just (KFieldsCons kft ha hs)
promotedFields sig cr g wg (c : cs) (ft : fts) env (CoArgsCons d ds) RightEnd = case coEnds sig g (I.forgetCo c) d of
    Is2 _ b ->
        nominalAt sig cr g wg c b (kVal (substParamsD Zero env ft)) d RightEnd >>=? \hb ->
            hasKindWfKind sig lookupEntry (knownSignature cr) (relCtx g) b (kVal (substParamsD Zero env ft)) (relWfCtx g wg) (relWkKind g hb) >>=? \case
                WfKTy _ kft ->
                    promotedFields sig cr g wg cs fts (ArgTy b : env) ds RightEnd >>=? \hs -> Just (KFieldsCons kft hb hs)
promotedFields _ _ _ _ _ _ _ _ _ = Nothing

promotedEnd ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (d :: Nat) (i :: Nat) (ts :: List (I.Ty (LocalScope g))) (cs :: List (I.Co (LocalScope g))) ->
    CoArgs sig g (I.forgetCos cs) as bs -> End as bs fs -> Maybe (SynthKind sig g (TPro d i (I.forgetTys ts) fs))
promotedEnd sig cr g wg d i ts cs ds side =
    lookupAlgEntry sig cr d >>=? \(FoundAlg _ ks cons ld alg ctbl) ->
        lookupConTable cons alg ctbl i >>=? \(Found (MkCon slots) lc) ->
            fieldsOfCheck slots >>=? \(ConFields _ fts fo) ->
                checkFiniteKArgs (checksForTypes sig cr g wg ts) ks [] >>=? \ka ->
                    promotedFields sig cr g wg cs fts (tyArgs (revTys (I.forgetTys ts))) ds side >>=? \kf ->
                        Just (SynthKind (kVal (tConApp d (I.forgetTys ts))) (KPro (LookupAlg ld alg) ka lc fo kf))

-- | Apply a checked function to one checked endpoint of a call argument.
callArgument :: foreach (sig :: Sig) (g :: List Entry) (e :: Expr) -> TypedSynthM m sig g f -> SynthM m sig g e -> Maybe (TypedSynthM m sig g (EApp f e))
callArgument _ _ _ (TypedSynth h (TArr _ _ _ _ h2 a b) f rt) (SynthM t x) =
    eqTy a t >>=? \Refl -> eqTy h typeHeadLifted >>=? \Refl -> Just (TypedSynth h2 b (TyApp f x) (appResult rt))
callArgument sig g e (TypedSynth h (TPi _ _ _ a b) f rt) (SynthM t x) =
    eqTy a t >>=? \Refl -> eqTy h typeHeadLifted >>=? \Refl -> Just (TypedSynth typeHeadLifted (instTm b e) (TyAppR f x) (liftedResult (appRetResult sig g a b e x rt)))
callArgument _ _ _ _ _ = Nothing

callArguments ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (cs :: List (I.Co (LocalScope g))) ->
    CoArgs sig g (I.forgetCos cs) as bs ->
    foreach (f :: Expr) ->
    TypedSynthM Irrel sig (relCtx g) f ->
    End as bs args ->
    Maybe (TypedSynthM Irrel sig (relCtx g) (applyArgs f (unreflects args)))
callArguments _ _ _ _ [] CoArgsNil _ f LeftEnd = Just f
callArguments _ _ _ _ [] CoArgsNil _ f RightEnd = Just f
callArguments sig cr g wg (c : cs) (CoArgsCons d ds) f hf LeftEnd = case coEnds sig g (I.forgetCo c) d of
    Is2 a _ ->
        endTerm sig cr g wg c a d LeftEnd >>=? callArgument sig (relCtx g) (unreflect a) hf >>=? \app ->
            callArguments sig cr g wg cs ds (EApp f (unreflect a)) app LeftEnd
callArguments sig cr g wg (c : cs) (CoArgsCons d ds) f hf RightEnd = case coEnds sig g (I.forgetCo c) d of
    Is2 _ b ->
        endTerm sig cr g wg c b d RightEnd >>=? callArgument sig (relCtx g) (unreflect b) hf >>=? \app ->
            callArguments sig cr g wg cs ds (EApp f (unreflect b)) app RightEnd

-- | A typed term is the canonical unreflection of its reflected index.
reflectTerm :: foreach (sig :: Sig) (e :: Expr) -> TypedSynthM m sig g e -> Maybe (SynthM m sig g (unreflect (reflect e)))
reflectTerm sig e (TypedSynth _ t de _) = case typedCanon sig e de of Refl -> Just (SynthM t de)

-- | A term is its own type representation only when reflection preserves its syntax.
canonicalTermKind :: foreach (e :: Expr) -> TypedSynthM Irrel sig (relCtx g) e -> Maybe (SynthKind sig g (TTm e))
canonicalTermKind e (TypedSynth h a de rt) = eqTy (reflect e) (TTm e) >>=? \eq -> Just (SynthKind (KTy (KClassVal h) a) (KTm de rt eq))

-- | Reflect a checked term using the original finite arguments of its constructor.
reflectedKind ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (e :: I.Expr (LocalScope g)) ->
    HasTypeM Irrel sig (relCtx g) (I.forgetE e) a ->
    RuntimeType sig (relCtx g) h a ->
    Maybe (HasKind sig g (reflect (I.forgetE e)) (KTy (KClassVal h) a))
reflectedKind sig _ g wg (I.EVar x) de rt = case typeOfD sig (relCtx g) (EVar (finToNat x)) de of
    Is a -> case runtimeHeadOf sig (relCtx g) a rt of
        Is h -> atKind (KTy (KClassVal h) a) (kindFromEntry sig g wg (lookupFinite g x))
reflectedKind sig cr g wg (I.ETy t) de rt = case typeOfD sig (relCtx g) (ETy (I.forgetTy t)) de of
    Is a -> case runtimeHeadOf sig (relCtx g) a rt of
        Is h -> checkFiniteKind sig cr g wg t (KTy (KClassVal h) a)
reflectedKind sig cr g wg e@(I.ECon d _ ts ord xs cs es) de@(TyCon ldAlg@(LookupAlg ld alg) lc _ oks) rt =
    case canonicalReflection (I.forgetE e) de rt of
        Just k -> Just k
        Nothing -> case runtimeHeadOf sig (relCtx g) (tConApp d (I.forgetTys ts)) rt of
            Is h ->
                eqTy h typeHeadLifted >>=? \Refl ->
                    eqTys (I.forgetTys xs) [] >>=? \Refl ->
                        eqRArgs (I.forgetRArgs cs) [] >>=? \Refl ->
                            isTrue (allTagTmLen ord (I.forgetEs es)) Refl >>=? \Refl ->
                                case lookupVal sig ld of
                                    Is decl -> case alg of
                                        AlgInd -> case decl of
                                            MkDecl ks cons -> case lookupVal cons lc of
                                                Is (MkCon slots) ->
                                                    fieldsOfCheck slots >>=? \(ConFields _ _ fo) ->
                                                        checkFiniteKArgs (checksForTypes sig cr g wg ts) ks [] >>=? \ka ->
                                                            reflectedFields sig cr g wg es (tyArgs (revTys (I.forgetTys ts))) fo oks >>=? \fs -> Just (KPro ldAlg ka lc fo fs)
                                        AlgCo -> case decl of
                                            MkCoDecl ks cons -> case lookupVal cons lc of
                                                Is (MkCon slots) ->
                                                    fieldsOfCheck slots >>=? \(ConFields _ _ fo) ->
                                                        checkFiniteKArgs (checksForTypes sig cr g wg ts) ks [] >>=? \ka ->
                                                            reflectedFields sig cr g wg es (tyArgs (revTys (I.forgetTys ts))) fo oks >>=? \fs -> Just (KPro ldAlg ka lc fo fs)
reflectedKind _ _ _ _ e de rt = canonicalReflection (I.forgetE e) de rt

-- | Use an existing term derivation at its canonical embedded index.
canonicalReflection :: foreach (e :: Expr) -> HasTypeM Irrel sig (relCtx g) e a -> RuntimeType sig (relCtx g) h a -> Maybe (HasKind sig g (reflect e) (KTy (KClassVal h) a))
canonicalReflection e de rt = eqTy (reflect e) (TTm e) >>=? \Refl -> Just (KTm de rt Refl)

-- | Each promoted field uses its original term typing and its declared field type.
reflectedFields ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (es :: List (I.Expr (LocalScope g))) (env :: List Arg) ->
    FieldsOf slots mpis fts ->
    SlotsOkM Irrel sig (relCtx g) slots [] [] (I.forgetEs es) env ->
    Maybe (KFields sig g (reflects (I.forgetEs es)) fts env)
reflectedFields _ _ _ _ [] _ FieldsOfNil SlotsNil = Just KFieldsNil
reflectedFields sig cr g wg (e : es) env (FieldsOfCons fs) (SlotsField kt d ds) = case relIdem g of
    Refl ->
        bindMaybeDep2
            (reflectedKind sig cr g wg e d (liftedResult kt))
            (reflectedFields sig cr g wg es (ArgTy (reflect (I.forgetE e)) : env) fs ds)
            (\k ks -> Just (KFieldsCons kt k ks))
reflectedFields _ _ _ _ _ _ _ _ = Nothing

-- | Recover a call endpoint using its typed application spine or its original nullary head.
callKind ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (f :: I.Expr (LocalScope g)) (cs :: List (I.Co (LocalScope g))) (args :: List Ty) ->
    CoArgs sig g (I.forgetCos cs) as bs ->
    End as bs args ->
    HasTypeM Irrel sig (relCtx g) (applyArgs (I.forgetE f) (unreflects args)) a ->
    Maybe (SynthKind sig g (reflect (applyArgs (I.forgetE f) (unreflects args))))
callKind sig cr g wg f [] [] CoArgsNil _ de = case typeOfD sig (relCtx g) (I.forgetE f) de of
    Is a -> case Is (sourceResultForm (I.forgetE f)) of
        Is True -> case sourceRuntime sig (relCtx g) (I.forgetE f) (relWfCtx g wg) Refl de of
            SomeRuntimeType rt -> case runtimeHeadOf sig (relCtx g) a rt of
                Is h -> reflectedKind sig cr g wg f de rt >>=? \k -> Just (SynthKind (KTy (KClassVal h) a) k)
        Is False ->
            synthRelevantScoped sig cr g wg f >>=? \(TypedSynth h' a' de' rt') ->
                reflectedKind sig cr g wg f de' rt' >>=? \k -> Just (SynthKind (KTy (KClassVal h') a') k)
callKind sig cr g wg f cs args ds side de = case typeOfD sig (relCtx g) (applyArgs (I.forgetE f) (unreflects args)) de of
    Is a -> case Is (sourceResultForm (applyArgs (I.forgetE f) (unreflects args))) of
        Is True -> case sourceRuntime sig (relCtx g) (applyArgs (I.forgetE f) (unreflects args)) (relWfCtx g wg) Refl de of
            SomeRuntimeType rt -> case runtimeHeadOf sig (relCtx g) a rt of
                Is h -> canonicalReflection (applyArgs (I.forgetE f) (unreflects args)) de rt >>=? \k -> Just (SynthKind (KTy (KClassVal h) a) k)
        Is False ->
            synthRelevantScoped sig cr g wg f >>=? \hf ->
                callArguments sig cr g wg cs ds (I.forgetE f) hf side >>=? \(TypedSynth h' a' de' rt') ->
                    canonicalReflection (applyArgs (I.forgetE f) (unreflects args)) de' rt' >>=? \k -> Just (SynthKind (KTy (KClassVal h') a') k)

-- | Type the coherence cast from the stored source kind and the child coercion.
coherentTerm ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (t :: I.Ty (LocalScope g)) (c :: I.Co (LocalScope g)) ->
    HasKind sig g (I.forgetTy t) (KTy (KClassVal h1) a) ->
    CoHas sig g (I.forgetCo c) a b ->
    Maybe (TypedSynthM Irrel sig (relCtx g) (ECast (unreflect (I.forgetTy t)) (I.forgetCo c)))
coherentTerm sig cr g wg t c kt dc = case coEnds sig g (I.forgetCo c) dc of
    Is2 a b -> case relCtxLength g of
        Refl ->
            let de = unreflectTyping g (I.forgetTy t) kt
                scope = relWfCtx g wg
                lifted = relWkCo g dc
             in nominalRuntime sig cr (relCtx g) scope c b lifted RightEnd >>=? \(SomeRuntimeType rt2) ->
                    case runtimeHeadOf sig (relCtx g) b rt2 of
                        Is h2 -> Just (TypedSynth h2 b (TyCast de lifted rt2) rt2)

-- | Synthesize the kind of @TCast t kco@ from the endpoints of @kco@.
tcastKindSynth ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (t :: I.Ty (LocalScope g)) (k1 :: Kind) (k2 :: Kind) ->
    KCoHas sig g kco k1 k2 ->
    Maybe (SynthKind sig g (TCast (I.forgetTy t) kco))
tcastKindSynth sig cr g wg t k1@(KTy KClassSort _) k2@(KTy KClassSort _) dkco =
    checkFiniteKind sig cr g wg t k1 >>=? \dt ->
        Just (SynthKind k2 (KCast SHKType dt dkco))
tcastKindSynth sig cr g wg t k1@(KFun _ _ _) k2@(KFun _ _ _) dkco =
    checkFiniteKind sig cr g wg t k1 >>=? \dt ->
        Just (SynthKind k2 (KCast SHKFun dt dkco))
tcastKindSynth sig cr g wg t k1@(KCoFun _ _ _) k2@(KCoFun _ _ _) dkco =
    checkFiniteKind sig cr g wg t k1 >>=? \dt ->
        Just (SynthKind k2 (KCast SHKCoFun dt dkco))
tcastKindSynth _ _ _ _ _ _ _ _ = Nothing

-- | Check the kind of a type.
checkKind ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) (t :: Ty) (k :: Kind) ->
    Maybe (HasKind sig g t k)
checkKind sig roles g t k = let cr = prepareRoles sig roles in validatedContext sig cr g >>=? \wg -> checkKindWithContext sig cr g wg t k

checkKindWithContext ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (t :: Ty) (k :: Kind) ->
    Maybe (HasKind sig g t k)
checkKindWithContext sig cr g wg t k =
    I.elaborateTy (lenCtx g) (lenCtx g) t >>=? \(I.ImageTy (Is scoped) Refl) ->
        checkFiniteKind sig cr g wg scoped k

{- Note [Check term indices against the expected kind]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A term index has kind KTy (KClassVal h) a. Reject other expected kinds before checking
its expression. An ill-formed family rule can put a cast by its own
axiom in the result. Synthesizing that cast before checking the expected
kind would call back into the same result. When the expected kind is
KTy (KClassVal h) a, compare the computed cast endpoint with a before kinding it.
-}

-- | Check the expected kind of a type in its existing scope.
checkFiniteKind :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (t :: I.Ty (LocalScope g)) (k :: Kind) -> Maybe (HasKind sig g (I.forgetTy t) k)
checkFiniteKind sig cr g wg (I.TTm e) k = case k of
    KTy (KClassVal h) a -> case relCtxLength g of
        Refl ->
            checkFiniteWithRuntime SIrrel sig cr (relCtx g) (relWfCtx g wg) e a >>=? \(TypedCheck h' de rt) ->
                eqTy h h' >>=? \Refl ->
                    eqTy (reflect (I.forgetE e)) (TTm (I.forgetE e)) >>=? \eq -> Just (KTm de rt eq)
    _ -> Nothing
checkFiniteKind sig cr g wg t k =
    synthFiniteKind sig cr g wg t >>=? \(SynthKind k' hk) ->
        eqKind k k' >>=? \Refl -> Just hk

-- | Check the arguments of a datatype against its parameter telescope.
checkKArgs ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (ts :: List Ty) (ks :: List Kind) (env :: List Ty) ->
    Maybe (KArgs sig g ts ks env)
checkKArgs sig cr g wg ts ks env =
    I.elaborateTys (lenCtx g) (lenCtx g) ts >>=? \(I.ImageTys (Is trees) Refl) ->
        checkFiniteKArgs (checksForTypes sig cr g wg trees) ks env

-- | Check type arguments at the kinds instantiated by the preceding arguments.
checkFiniteKArgs :: TypeChecks sig g ts -> foreach (ks :: List Kind) (env :: List Ty) -> Maybe (KArgs sig g ts ks env)
checkFiniteKArgs NoTypeChecks [] _ = Just KArgsNil
checkFiniteKArgs (CheckType (Is t) atKind rest) (k : ks) env =
    bindMaybeDep2 (atKind (substParamsKind env k)) (checkFiniteKArgs rest ks (t : env)) (\kt ka -> Just (KArgsCons kt ka))
checkFiniteKArgs _ _ _ = Nothing

-- | Check each promoted constructor field at its declared value kind.
checkFiniteKFields ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    TypeChecks sig g fs ->
    foreach (fts :: List Ty) (env :: List Arg) ->
    Maybe (KFields sig g fs fts env)
checkFiniteKFields _ _ _ _ NoTypeChecks [] _ = Just KFieldsNil
checkFiniteKFields sig cr g wg (CheckType (Is f) atKind rest) (ft : fts) env =
    atKind (kVal (substParamsD Zero env ft)) >>=? \kf ->
        hasKindWfKind sig lookupEntry (knownSignature cr) (relCtx g) f (kVal (substParamsD Zero env ft)) (relWfCtx g wg) (relWkKind g kf) >>=? \case
            WfKTy _ kft ->
                checkFiniteKFields sig cr g wg rest fts (ArgTy f : env) >>=? \ks -> Just (KFieldsCons kft kf ks)
checkFiniteKFields _ _ _ _ _ _ _ = Nothing

-- | Capture each finite type child before traversing the declaration's telescope.
checksForTypes ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (ts :: List (I.Ty (LocalScope g))) -> TypeChecks sig g (I.forgetTys ts)
checksForTypes _ _ _ _ [] = NoTypeChecks
checksForTypes sig cr g wg (t : ts) =
    CheckType (Is (I.forgetTy t)) (\k -> checkFiniteKind sig cr g wg t k) (checksForTypes sig cr g wg ts)

-- | An expression after one step in context @g@, with the derivation of the step.
data Stepped (sig :: Sig) (g :: List Entry) (e :: Expr) where
    Stepped :: foreach (e' :: Expr) -> Step sig g e e' -> Stepped sig g e

-- | Choose the ordinary fallback only when this endpoint has no declaration request.
withDeclaredKind :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (t :: Ty) -> Maybe (Use sig g t) -> Maybe (SynthKind sig g t) -> Maybe (SynthKind sig g t)
withDeclaredKind sig (DuringValidation _ (Resolver resolve) facts) g wg t (Just use) _ =
    case independent of
        Just sk -> Just sk
        Nothing -> resolveUse sig g facts (\p whole k -> resolve p g wg whole k) use
  where
    independent = if projectedUse use then canonical sig lookupEntry g wg t else Nothing
withDeclaredKind _ _ _ _ _ _ fallback = fallback

-- | Check that every strict constructor field contains a bare literal.
fieldsReady :: foreach (ord :: List SlotTag) (es :: List Expr) -> Maybe (FieldsReady ELit ord es)
fieldsReady ord es = case scanFields onlyLiteral ord es of
    Just (AllReady ready) -> Just ready
    _ -> Nothing
  where
    onlyLiteral :: foreach (e :: Expr) -> Maybe (Observation ELit (PrimFieldReduction [] []) e)
    onlyLiteral (ELit l) = Just (Observed (Is l))
    onlyLiteral _ = Nothing

-- | Scan constructor fields in strict evaluation order without coercion premises.
scanPureFields ::
    forall g.
    foreach (sig :: Sig) (ord :: List SlotTag) (es :: List Expr) ->
    Maybe (FieldProgress ELit (PrimFieldReduction sig g) ord es)
scanPureFields _ [] [] = Just (AllReady ReadyEnd)
scanPureFields _ [] (_ : _) = Nothing
scanPureFields sig (TagTy : ord) es = scanPureFields sig ord es >>=? \res -> Just (skipErased EraseTy res)
scanPureFields sig (TagTyK : ord) es = scanPureFields sig ord es >>=? \res -> Just (skipErased EraseTyK res)
scanPureFields sig (TagTyArr : ord) es = scanPureFields sig ord es >>=? \res -> Just (skipErased EraseTyArr res)
scanPureFields sig (TagCo : ord) es = scanPureFields sig ord es >>=? \res -> Just (skipErased EraseCo res)
scanPureFields sig (TagTm : ord) (e : es) = scanPureFields sig ord es >>=? \res -> Just (skipLazy e LazyTm res)
scanPureFields sig (TagPrim : ord) (e : es) = case e of
    ELit l -> scanPureFields sig ord es >>=? \res -> Just (skipLiteral l e Refl res)
    _ -> stepPureIn sig e >>=? \(Stepped v st) -> Just (NextField (Is (v : es)) (FieldHere (FieldReduces st)))
scanPureFields _ (TagTm : _) [] = Nothing
scanPureFields _ (TagPrim : _) [] = Nothing

-- | Decide whether a 'CloseCoTarget' yields a value when wrapping a value.
isCloseCoValDec :: foreach (tgt :: CloseCoTarget) -> Maybe (IsCloseCoVal tgt)
isCloseCoValDec (CCTDelay _ _) = Just ICCVDelay
isCloseCoValDec (CCTArr _ _ _ _ _) = Just ICCVArr
isCloseCoValDec (CCTCon _ _ _ _) = Nothing

-- | Recognize premise-free values polymorphically in any context @g@.
valuePure :: forall g. foreach (sig :: Sig) (e :: Expr) -> Maybe (Value sig g e)
valuePure _ (EMatch _) = Just VMatch
valuePure _ EMultOne = Just VMultOne
valuePure _ EMultMany = Just VMultMany
valuePure _ (EMultMul _ _) = Just VMultMul
valuePure _ ESize0 = Just VSize0
valuePure _ (ESizeUp _) = Just VSizeUp
valuePure _ (ESizeMax _ _) = Just VSizeMax
valuePure _ (ESizeFin _) = Just VSizeFin
valuePure _ ESizeInfty = Just VSizeInfty
valuePure _ (ELam _ _ _ _) = Just VLam
valuePure _ (ELamR _ _ _ _ _) = Just VLamR
valuePure _ (ETLam _ _ _) = Just VTLam
valuePure _ (ECoLam _ _ _) = Just VCoLam
valuePure _ (ECoLamR _ _ _) = Just VCoLamR
valuePure _ (ESizeOrdLam _ _) = Just VSizeOrdLam
valuePure _ (ESizeSubLam _ _ _) = Just VSizeSubLam
valuePure _ (EDelay _ _ _ _) = Just VDelay
valuePure sig (ECoerceSize v sc) = isTrue (isAtomSizeSub sc) Refl >>=? \eq -> valuePure sig v >>=? \vv -> Just (VCoerceSize eq vv)
valuePure sig (ECloseCo tgt v) = isCloseCoValDec tgt >>=? \iccv -> valuePure sig v >>=? \vv -> Just (VCloseCo iccv vv)
valuePure _ (ECon _ _ _ ord _ _ es) = VCon <$> fieldsReady ord es
valuePure _ (ESolo _) = Just VSolo
valuePure _ (EUTuple _ _ _) = Just VUTuple
valuePure _ (EUSum _ _ _ _) = Just VUSum
valuePure _ (ELit _) = Just VLit
valuePure sig (ECastR v rco) = castRValPure sig v rco >>=? \cv -> Just (VCastR cv)
valuePure sig (EPack _ _ payload) = valuePure sig payload >>=? \vp -> Just (VPack vp)
valuePure sig (ESubMult v sc) = isTrue (isAtomSubMult sc) Refl >>=? \eq -> valuePure sig v >>=? \vv -> Just (VSubMult eq vv)
valuePure _ _ = Nothing

-- | Premise-free representational-cast values polymorphically in any context @g@.
castRValPure :: forall g. foreach (sig :: Sig) (v :: Expr) (rco :: RCo) -> Maybe (CastRValue sig g v rco)
castRValPure _ (EMatch _) _ = Just CRVMatch
castRValPure _ EMultOne _ = Just CRVMultOne
castRValPure _ EMultMany _ = Just CRVMultMany
castRValPure _ (EMultMul _ _) _ = Just CRVMultMul
castRValPure _ ESize0 _ = Just CRVSize0
castRValPure _ (ESizeUp _) _ = Just CRVSizeUp
castRValPure _ (ESizeMax _ _) _ = Just CRVSizeMax
castRValPure _ (ESizeFin _) _ = Just CRVSizeFin
castRValPure _ ESizeInfty _ = Just CRVSizeInfty
castRValPure _ (ESolo _) _ = Just CRVSolo
castRValPure _ (EUTuple _ _ _) _ = Just CRVUTuple
castRValPure _ (EUSum _ _ _ _) _ = Just CRVUSum
castRValPure _ (ELit _) _ = Just CRVLit
castRValPure _ (ELam _ _ _ _) _ = Just (CRVLam LVLam)
castRValPure _ (ELamR _ _ _ _ _) _ = Just (CRVLam LVLamR)
castRValPure _ (ETLam _ _ _) _ = Just (CRVLam LVTLam)
castRValPure _ (ECoLam _ _ _) _ = Just (CRVLam LVCoLam)
castRValPure _ (ECoLamR _ _ _) _ = Just (CRVLam LVCoLamR)
castRValPure _ (ESizeOrdLam _ _) _ = Just (CRVLam LVSizeOrdLam)
castRValPure _ (ESizeSubLam _ _ _) _ = Just (CRVLam LVSizeSubLam)
castRValPure _ (EDelay _ _ _ _) _ = Just CRVDelay
castRValPure sig (ECoerceSize v sc) _ = isTrue (isAtomSizeSub sc) Refl >>=? \eq -> valuePure sig v >>=? \vv -> Just (CRVCoerceSize eq vv)
castRValPure sig (ECloseCo tgt v) _ = isCloseCoValDec tgt >>=? \iccv -> valuePure sig v >>=? \vv -> Just (CRVCloseCo iccv vv)
castRValPure sig (EPack _ _ payload) _ = valuePure sig payload >>=? \vp -> Just (CRVPack vp)
castRValPure sig (ESubMult v sc) _ = isTrue (isAtomSubMult sc) Refl >>=? \eq -> valuePure sig v >>=? \vv -> Just (CRVSubMult eq vv)
castRValPure _ _ _ = Nothing

-- | Decide whether a sub-multiplicity coercion is an atomic term-function coercion.
funSubMultDec :: foreach (sc :: SubMultCo) -> Maybe (FunSubMult sc)
funSubMultDec (SMCoOne _ _ _ _ _ _ _) = Just FSMOne
funSubMultDec (SMCoArr _ _ _ _ _ _ _) = Just FSMArr
funSubMultDec (SMCoPi _ _ _ _ _) = Just FSMPi
funSubMultDec _ = Nothing

-- | Decide whether two type lists have the same length.
sameLenTysDec :: foreach (ts1 :: List Ty) (ts2 :: List Ty) -> Maybe (SameLenTys ts1 ts2)
sameLenTysDec [] [] = Just SLTNil
sameLenTysDec (_ : ts1) (_ : ts2) = SLTCons <$> sameLenTysDec ts1 ts2
sameLenTysDec _ _ = Nothing

-- | Step a unary primop applied to a literal when total evaluation succeeds.
stepPurePrimOp1 ::
    forall sig g.
    foreach (w :: IntWidth) (op :: PrimOp1) (l :: PrimLit) (m :: Maybe PrimLit) ->
    evalPrimOp1Lit w op l :~: m ->
    Maybe (Stepped sig g (EPrimOp1 w op (ELit l)))
stepPurePrimOp1 _ _ _ Nothing _ = Nothing
stepPurePrimOp1 _ _ _ (Just res) eq = Just (Stepped (ELit res) (SPrimOp1Val eq))

-- | Step a binary primop applied to two literals when total evaluation succeeds.
stepPurePrimOp2 ::
    forall sig g.
    foreach (w :: IntWidth) (op :: PrimOp2) (l1 :: PrimLit) (l2 :: PrimLit) (m :: Maybe PrimLit) ->
    evalPrimOp2Lit w op l1 l2 :~: m ->
    Maybe (Stepped sig g (EPrimOp2 w op (ELit l1) (ELit l2)))
stepPurePrimOp2 _ _ _ _ Nothing _ = Nothing
stepPurePrimOp2 _ _ _ _ (Just res) eq = Just (Stepped (ELit res) (SPrimOp2Val eq))

{- | Premise-free single-step reduction on raw syntax. Rules that require a
coercion typing premise use 'stepOf' or 'stepOfIn'.
-}
stepPure :: foreach (sig :: Sig) (e :: Expr) -> Maybe (Stepped sig [] e)
stepPure = stepPureIn @[]

-- | Context-polymorphic premise-free single-step reduction on raw syntax.
stepPureIn :: forall g. foreach (sig :: Sig) (e :: Expr) -> Maybe (Stepped sig g e)
stepPureIn _ (EMatch _) = Nothing
stepPureIn _ EMultOne = Nothing
stepPureIn _ EMultMany = Nothing
stepPureIn _ (EMultMul _ _) = Nothing
stepPureIn _ ESize0 = Nothing
stepPureIn _ (ESizeUp _) = Nothing
stepPureIn _ (ESizeMax _ _) = Nothing
stepPureIn _ (ESizeFin _) = Nothing
stepPureIn _ ESizeInfty = Nothing
stepPureIn _ (ELit _) = Nothing
stepPureIn _ (ESolo _) = Nothing
stepPureIn _ (EUTuple _ _ _) = Nothing
stepPureIn _ (EUSum _ _ _ _) = Nothing
stepPureIn _ (EApp (ELam _ _ _ b) x) = Just (Stepped (substE Zero (termRepl x) b) SBeta)
stepPureIn _ (EApp (ELamR _ _ _ _ b) x) = Just (Stepped (substE Zero (termRepl x) b) SBetaR)
stepPureIn sig (EApp f@(ESubMult v sc) x) = case sc of
    SMCoOne _ _ _ _ _ _ _ -> case valuePure sig v of
        Just vv -> Just (Stepped (EApp v x) (SSubMultAppOne vv))
        Nothing -> stepPureIn sig f >>=? \(Stepped f' st) -> Just (Stepped (EApp f' x) (SAppL st))
    SMCoArr _ _ _ _ _ sc1 sc2 -> case valuePure sig v of
        Just vv -> Just (Stepped (ESubMult (EApp v (ESubMult x sc1)) sc2) (SSubMultAppArr vv))
        Nothing -> stepPureIn sig f >>=? \(Stepped f' st) -> Just (Stepped (EApp f' x) (SAppL st))
    SMCoPi _ _ _ _ scb -> case valuePure sig v of
        Just vv -> Just (Stepped (ESubMult (EApp v x) (substSubMultCo Zero (termRepl x) scb)) (SSubMultAppPi vv))
        Nothing -> stepPureIn sig f >>=? \(Stepped f' st) -> Just (Stepped (EApp f' x) (SAppL st))
    _ -> stepPureIn sig f >>=? \(Stepped f' st) -> Just (Stepped (EApp f' x) (SAppL st))
stepPureIn _ (EApp (ECastR (ELam tm mp a b) rco) x) =
    Just (Stepped (ECastR (EApp (ELam tm mp a b) (ECastR x (RCoSym (RCoFunDom rco)))) (RCoFunInst rco x)) SPushRApp)
stepPureIn _ (EApp (ECastR (ELamR tm vis mp a b) rco) x) =
    Just (Stepped (ECastR (EApp (ELamR tm vis mp a b) (ECastR x (RCoSym (RCoFunDom rco)))) (RCoFunInst rco x)) SPushRAppR)
stepPureIn sig (EApp f@(ECastR (ESubMult v sc) rco) x) = case (funSubMultDec sc, valuePure sig v) of
    (Just fsm, Just vv) ->
        Just (Stepped (ECastR (EApp (ESubMult v sc) (ECastR x (RCoSym (RCoFunDom rco)))) (RCoFunInst rco x)) (SPushRAppSM fsm vv))
    _ -> stepPureIn sig f >>=? \(Stepped f' st) -> Just (Stepped (EApp f' x) (SAppL st))
stepPureIn sig (EApp f@(ECastR (ECoerceSize v (SubFun tm mf mp s1 s2)) rco) x) = case valuePure sig v of
    Just vv -> Just (Stepped (ECastR (EApp (ECoerceSize v (SubFun tm mf mp s1 s2)) (ECastR x (RCoSym (RCoFunDom rco)))) (RCoFunInst rco x)) (SPushRAppCS vv))
    Nothing -> stepPureIn sig f >>=? \(Stepped f' st) -> Just (Stepped (EApp f' x) (SAppL st))
stepPureIn sig (EApp f@(ECastR (ECloseCo (CCTArr tm mf mp a tgt) v) rco) x) = case valuePure sig v of
    Just vv -> Just (Stepped (ECastR (EApp (ECloseCo (CCTArr tm mf mp a tgt) v) (ECastR x (RCoSym (RCoFunDom rco)))) (RCoFunInst rco x)) (SPushRAppCloseCo vv))
    Nothing -> stepPureIn sig f >>=? \(Stepped f' st) -> Just (Stepped (EApp f' x) (SAppL st))
stepPureIn sig (EApp f@(ECoerceSize v (SubFun _ _ _ s1 s2)) x) = case valuePure sig v of
    Just vv -> Just (Stepped (ECoerceSize (EApp v (ECoerceSize x s1)) s2) (SCoerceSizeAppFun vv))
    Nothing -> stepPureIn sig f >>=? \(Stepped f' st) -> Just (Stepped (EApp f' x) (SAppL st))
stepPureIn sig (EApp f@(ECloseCo (CCTArr _ _ _ _ tgt) v) x) = case valuePure sig v of
    Just vv -> Just (Stepped (ECloseCo tgt (EApp v (shiftE Zero x))) (SAppCloseCo vv))
    Nothing -> stepPureIn sig f >>=? \(Stepped f' st) -> Just (Stepped (EApp f' x) (SAppL st))
stepPureIn sig (EApp f x) = stepPureIn sig f >>=? \(Stepped f' st) -> Just (Stepped (EApp f' x) (SAppL st))
stepPureIn _ (ETApp (ETLam _ _ b) t) = Just (Stepped (substE Zero (typeRepl t) b) STBeta)
stepPureIn sig (ETApp e@(ESubMult v (SMCoAll _ _ _ sc)) t) = case valuePure sig v of
    Just vv -> Just (Stepped (ESubMult (ETApp v t) (substSubMultCo Zero (typeRepl t) sc)) (SSubMultTApp vv))
    Nothing -> stepPureIn sig e >>=? \(Stepped e' st) -> Just (Stepped (ETApp e' t) (STAppL st))
stepPureIn sig (ETApp e t) = stepPureIn sig e >>=? \(Stepped e' st) -> Just (Stepped (ETApp e' t) (STAppL st))
stepPureIn _ (ECoApp (ECoLam _ _ b) co) = Just (Stepped (substE Zero (coerRepl co) b) SCoBeta)
stepPureIn _ (ECoAppR (ECoLamR _ _ b) co) = Just (Stepped (substE Zero (repRepl co) b) SCoBetaR)
stepPureIn _ (ECoApp (ECastR (ECoLam t1 t2 b) rco) co) =
    Just
        ( Stepped
            (ECastR (ECoApp (ECoLam t1 t2 b) (CoTrans (CoCoArrL rco) (CoTrans co (CoSym (CoCoArrR rco))))) (RCoCoInst rco co))
            SPushRCoApp
        )
stepPureIn _ (ECoAppR (ECastR (ECoLamR t1 t2 b) rco) co) =
    Just
        ( Stepped
            (ECastR (ECoAppR (ECoLamR t1 t2 b) (RCoTrans (RCoRCoArrL rco) (RCoTrans co (RCoSym (RCoRCoArrR rco))))) (RCoRCoInst rco co))
            SPushRCoAppR
        )
stepPureIn sig (ECoApp f co) = stepPureIn sig f >>=? \(Stepped f' st) -> Just (Stepped (ECoApp f' co) (SCoAppL st))
stepPureIn sig (ECoAppR f co) = stepPureIn sig f >>=? \(Stepped f' st) -> Just (Stepped (ECoAppR f' co) (SCoAppLR st))
stepPureIn _ (ESubMult e (SMCoRefl _)) = Just (Stepped e SSubMultRefl)
stepPureIn _ (ESubMult e (SMCoTrans c1 c2)) = Just (Stepped (ESubMult (ESubMult e c1) c2) SSubMultTrans)
stepPureIn sig (ESubMult e sc) = isTrue (isAtomSubMult sc) Refl >>=? \eq -> stepPureIn sig e >>=? \(Stepped e' st) -> Just (Stepped (ESubMult e' sc) (SSubMultCong eq st))
stepPureIn _ (ECast (EMatch m) co) = Just (Stepped (ECastR (EMatch m) (RCoSub co)) SCastMatch)
stepPureIn _ (ECast EMultOne co) = Just (Stepped (ECastR EMultOne (RCoSub co)) SCastMultOne)
stepPureIn _ (ECast EMultMany co) = Just (Stepped (ECastR EMultMany (RCoSub co)) SCastMultMany)
stepPureIn _ (ECast (EMultMul p q) co) = Just (Stepped (ECastR (EMultMul p q) (RCoSub co)) SCastMultMul)
stepPureIn _ (ECast ESize0 co) = Just (Stepped (ECastR ESize0 (RCoSub co)) SCastSize0)
stepPureIn _ (ECast (ESizeUp i) co) = Just (Stepped (ECastR (ESizeUp i) (RCoSub co)) SCastSizeUp)
stepPureIn _ (ECast (ESizeMax i j) co) = Just (Stepped (ECastR (ESizeMax i j) (RCoSub co)) SCastSizeMax)
stepPureIn _ (ECast (ESizeFin i) co) = Just (Stepped (ECastR (ESizeFin i) (RCoSub co)) SCastSizeFin)
stepPureIn _ (ECast ESizeInfty co) = Just (Stepped (ECastR ESizeInfty (RCoSub co)) SCastSizeInfty)
stepPureIn _ (ECast (ELit l) co) = Just (Stepped (ECastR (ELit l) (RCoSub co)) SCastLit)
stepPureIn _ (ECast (ESolo l) co) = Just (Stepped (ECastR (ESolo l) (RCoSub co)) SCastSolo)
stepPureIn _ (ECast (EUTuple rs ts es) co) = Just (Stepped (ECastR (EUTuple rs ts es) (RCoSub co)) SCastUTuple)
stepPureIn _ (ECast (EUSum rs ts i e) co) = Just (Stepped (ECastR (EUSum rs ts i e) (RCoSub co)) SCastUSum)
stepPureIn _ (ECast (ELam tm mp a b) co) = Just (Stepped (ECastR (ELam tm mp a b) (RCoSub co)) (SCastLam LVLam))
stepPureIn _ (ECast (ELamR tm vis mp a b) co) = Just (Stepped (ECastR (ELamR tm vis mp a b) (RCoSub co)) (SCastLam LVLamR))
stepPureIn _ (ECast (ETLam tm k b) co) = Just (Stepped (ECastR (ETLam tm k b) (RCoSub co)) (SCastLam LVTLam))
stepPureIn _ (ECast (ECoLam t1 t2 b) co) = Just (Stepped (ECastR (ECoLam t1 t2 b) (RCoSub co)) (SCastLam LVCoLam))
stepPureIn _ (ECast (ECoLamR t1 t2 b) co) = Just (Stepped (ECastR (ECoLamR t1 t2 b) (RCoSub co)) (SCastLam LVCoLamR))
stepPureIn _ (ECast (ESizeOrdLam p b) co) = Just (Stepped (ECastR (ESizeOrdLam p b) (RCoSub co)) (SCastLam LVSizeOrdLam))
stepPureIn _ (ECast (ESizeSubLam a b e) co) = Just (Stepped (ECastR (ESizeSubLam a b e) (RCoSub co)) (SCastLam LVSizeSubLam))
stepPureIn _ (ECast (EDelay s i f b) co) = Just (Stepped (ECastR (EDelay s i f b) (RCoSub co)) SCastDelay)
stepPureIn sig (ECast e@(ECoerceSize v sc) co) = case (isTrue (isAtomSizeSub sc) Refl, valuePure sig v) of
    (Just eq, Just vv) -> Just (Stepped (ECastR (ECoerceSize v sc) (RCoSub co)) (SCastCoerceSize eq vv))
    _ -> stepPureIn sig e >>=? \(Stepped e' st) -> Just (Stepped (ECast e' co) (SCastCong Refl st))
stepPureIn sig (ECast e@(ECloseCo tgt v) co) = case (isCloseCoValDec tgt, valuePure sig v) of
    (Just iccv, Just vv) -> Just (Stepped (ECastR (ECloseCo tgt v) (RCoSub co)) (SCastCloseCo iccv vv))
    _ -> stepPureIn sig e >>=? \(Stepped e' st) -> Just (Stepped (ECast e' co) (SCastCong Refl st))
stepPureIn sig (ECast (EPack schema w payload) co) = case valuePure sig payload of
    Just vp -> Just (Stepped (ECastR (EPack schema w payload) (RCoSub co)) (SCastPack vp))
    Nothing -> stepPureIn sig payload >>=? \(Stepped e' st) -> Just (Stepped (ECast (EPack schema w e') co) (SCastCong Refl (SPackCong st)))
stepPureIn sig (ECast e@(ESubMult v sc) co) = case (isTrue (isAtomSubMult sc) Refl, valuePure sig v) of
    (Just eq, Just vv) -> Just (Stepped (ECastR (ESubMult v sc) (RCoSub co)) (SCastSubMult eq vv))
    _ -> stepPureIn sig e >>=? \(Stepped e' st) -> Just (Stepped (ECast e' co) (SCastCong Refl st))
stepPureIn _ (ECast (ECast v c1) c2) = Just (Stepped (ECast v (CoTrans c1 c2)) SCastTrans)
stepPureIn _ (ECast (ECastR v rco) co) = Just (Stepped (ECastR v (RCoTrans rco (RCoSub co))) SCastNomR)
stepPureIn sig (ECast (ECon d j ts ord xs kos es) co) =
    scanPureFields sig ord es >>=? \case
        AllReady _ -> Nothing
        NextField (Is fs) st -> Just (Stepped (ECast (ECon d j ts ord xs kos fs) co) (SCastCong Refl (SConField st)))
stepPureIn sig (ECast e co) = isCastNot e >>=? \eq -> stepPureIn sig e >>=? \(Stepped e' st) -> Just (Stepped (ECast e' co) (SCastCong eq st))
stepPureIn sig (ECastR (ECon d j ts ord xs kos es) rco) =
    scanPureFields sig ord es >>=? \case
        AllReady _ -> Nothing
        NextField (Is fs) st -> Just (Stepped (ECastR (ECon d j ts ord xs kos fs) rco) (SCastRCong Refl (SConField st)))
stepPureIn _ (ECastR (ECast v c1) r2) = Just (Stepped (ECastR v (RCoTrans (RCoSub c1) r2)) SCastRNom)
stepPureIn _ (ECastR (ECastR v r1) r2) = Just (Stepped (ECastR v (RCoTrans r1 r2)) SCastRTrans)
stepPureIn sig (ECastR e rco) = isCastNot e >>=? \eq -> stepPureIn sig e >>=? \(Stepped e' st) -> Just (Stepped (ECastR e' rco) (SCastRCong eq st))
stepPureIn _ (ECaseMatch (EMatch Matchable) _ m _) = Just (Stepped m SCaseMatchM)
stepPureIn _ (ECaseMatch (EMatch Unmatchable) _ _ u) = Just (Stepped u SCaseMatchU)
stepPureIn _ (ECaseMatch (ECastR (EMatch Matchable) _) _ m _) = Just (Stepped m SCaseMatchCastM)
stepPureIn _ (ECaseMatch (ECastR (EMatch Unmatchable) _) _ _ u) = Just (Stepped u SCaseMatchCastU)
stepPureIn sig (ECaseMatch e r m u) = stepPureIn sig e >>=? \(Stepped e' st) -> Just (Stepped (ECaseMatch e' r m u) (SCaseMatchScrut st))
stepPureIn _ (ECaseSolo (ESolo e) arm) = Just (Stepped (EApp arm e) SCaseSolo)
stepPureIn sig (ECaseSolo e arm) =
    stepPureIn sig e >>=? \(Stepped e' st) -> Just (Stepped (ECaseSolo e' arm) (SCaseSoloScrut st))
stepPureIn _ (EIntAdd w (ELit (LInt a)) (ELit (LInt b))) = Just (Stepped (ELit (LInt (addMachineInt w a b))) SIntAddValues)
stepPureIn sig (EIntAdd w (ELit (LInt a)) b) =
    stepPureIn sig b >>=? \(Stepped b' s) -> Just (Stepped (EIntAdd w (ELit (LInt a)) b') (SIntAddRight (FieldReduces s)))
stepPureIn sig (EIntAdd w a b) =
    stepPureIn sig a >>=? \(Stepped a' s) -> Just (Stepped (EIntAdd w a' b) (SIntAddLeft (FieldReduces s)))
stepPureIn _ (EPrimOp1 w op (ELit l)) = stepPurePrimOp1 w op l (evalPrimOp1Lit w op l) Refl
stepPureIn sig (EPrimOp1 w op a) =
    stepPureIn sig a >>=? \(Stepped a' s) -> Just (Stepped (EPrimOp1 w op a') (SPrimOp1Arg (FieldReduces s)))
stepPureIn _ (EPrimOp2 w op (ELit l1) (ELit l2)) = stepPurePrimOp2 w op l1 l2 (evalPrimOp2Lit w op l1 l2) Refl
stepPureIn sig (EPrimOp2 w op (ELit l1) b) =
    stepPureIn sig b >>=? \(Stepped b' s) -> Just (Stepped (EPrimOp2 w op (ELit l1) b') (SPrimOp2Right (FieldReduces s)))
stepPureIn sig (EPrimOp2 w op a b) =
    stepPureIn sig a >>=? \(Stepped a' s) -> Just (Stepped (EPrimOp2 w op a' b) (SPrimOp2Left (FieldReduces s)))
stepPureIn _ (ECaseUTuple (EUTuple _ _ es) _ arm) = Just (Stepped (applyArgs arm es) SCaseUTuple)
stepPureIn sig (ECaseUTuple e r arm) =
    stepPureIn sig e >>=? \(Stepped e' st) -> Just (Stepped (ECaseUTuple e' r arm) (SCaseUTupleScrut st))
stepPureIn _ (ECaseUSum (EUSum _ _ i v) _ arms) =
    lookupAt arms i >>=? \(Found arm l) -> Just (Stepped (EApp arm v) (SCaseUSum l))
stepPureIn sig (ECaseUSum e r arms) =
    stepPureIn sig e >>=? \(Stepped e' st) -> Just (Stepped (ECaseUSum e' r arms) (SCaseUSumScrut st))
stepPureIn _ (ECaseLit (ELit l) _ keys alts def) = Just (Stepped (substE Zero (termRepl (ELit l)) (branchAt (findLit l keys) alts def)) SLitCase)
stepPureIn sig (ECaseLit e r keys alts def) = stepPureIn sig e >>=? \(Stepped e' st) -> Just (Stepped (ECaseLit e' r keys alts def) (SCaseLitScrut st))
stepPureIn sig (ECase q (ECon d i ts ord xs kos es) r alts) =
    scanPureFields sig ord es >>=? \case
        AllReady ready -> lookupAt alts i >>=? \(Found alt la) -> Just (Stepped (applyOrd ord alt xs kos es) (SCase ready la))
        NextField (Is fs) st -> Just (Stepped (ECase q (ECon d i ts ord xs kos fs) r alts) (SCaseScrut (SConField st)))
stepPureIn sig (ECase q e r alts) = stepPureIn sig e >>=? \(Stepped e' st) -> Just (Stepped (ECase q e' r alts) (SCaseScrut st))
stepPureIn sig (ECaseR q i e@(ECon d j ts ord xs kos es) co r alts) =
    scanPureFields sig ord es >>=? \case
        AllReady ready -> lookupAt alts j >>=? \(Found alt la) -> Just (Stepped (ECoApp (applyOrd ord alt xs kos es) co) (SCaseR ready la))
        NextField (Is fs) st ->
            let e' = ECon d j ts ord xs kos fs
             in Just (Stepped (ECaseR q i e' (CoTrans co (CoStep e e')) r alts) (SCaseRScrut (SConField st)))
stepPureIn sig (ECaseR q i e co r alts) =
    stepPureIn sig e >>=? \(Stepped e' st) -> Just (Stepped (ECaseR q i e' (CoTrans co (CoStep e e')) r alts) (SCaseRScrut st))
stepPureIn sig (EPack schema w payload) =
    stepPureIn sig payload >>=? \(Stepped e' st) -> Just (Stepped (EPack schema w e') (SPackCong st))
stepPureIn _ (EUnpack _ schema@(TExists _ k _) p _ body) = typeRetKindDec k >>=? \trk -> Just (Stepped (openPackBody (THidden p) (EPrivateField schema p p) body) (SUnpack trk))
stepPureIn _ (EUnpack _ _ _ _ _) = Nothing
stepPureIn sig (EPrivateField schema orig cur) = case valuePure sig cur of
    Nothing -> stepPureIn sig cur >>=? \(Stepped q st) -> Just (Stepped (EPrivateField schema orig q) (SSuspendScrut st))
    Just (VPack v) -> case schema of
        TExists _ k b ->
            typeRetKindDec k >>=? \trk -> case cur of
                EPack _ w field -> Just (Stepped (ECastR field (RCoReplay (instTy b w) (instTy b (THidden orig)) orig cur)) (SSuspendPack trk v))
        _ -> Nothing
    Just (VCastR (CRVPack v)) -> case schema of
        TExists _ k b ->
            typeRetKindDec k >>=? \trk -> case cur of
                ECastR (EPack source w field) gamma -> case source of
                    TExists f k1 b1 ->
                        sameKindTagDec k1 k >>=? \tags -> case pushedParts f k1 b1 k b w field gamma of
                            Is2 w2 e2 -> Just (Stepped (ECastR e2 (RCoReplay (instTy b w2) (instTy b (THidden orig)) orig cur)) (SSuspendCast trk v tags))
                    _ -> Nothing
        _ -> Nothing
    Just _ -> Nothing
stepPureIn sig (EObservedCase schema orig cur r arms) = case valuePure sig cur of
    Just (VPack v) -> case cur of EPack _ w e -> Just (Stepped (ECase TMultMany e r (openPackArms w (EObservedField schema orig cur) arms)) (SObservedPack v))
    Just (VCastR (CRVPack v)) -> case schema of
        TExists _ k2 b2 -> case cur of
            ECastR (EPack source w e) gamma -> case source of
                TExists f k1 b1 ->
                    sameKindTagDec k1 k2 >>=? \tags -> case pushedParts f k1 b1 k2 b2 w e gamma of
                        Is2 w2 e2 -> Just (Stepped (ECase TMultMany e2 r (openPackArms w2 (EObservedField schema orig cur) arms)) (SObservedCast v tags))
                _ -> Nothing
        _ -> Nothing
    Just _ -> Nothing
    Nothing -> stepPureIn sig cur >>=? \(Stepped q st) -> Just (Stepped (EObservedCase schema orig q r arms) (SObservedScrut st))
stepPureIn sig (EObservedField schema cur end) = case valuePure sig cur of
    Just (VPack v) -> case cur of EPack _ _ e -> Just (Stepped e (SObservedFieldPack v))
    Just (VCastR (CRVPack v)) -> case schema of
        TExists _ k2 b2 -> case cur of
            ECastR (EPack source w e) gamma -> case source of
                TExists f k1 b1 ->
                    sameKindTagDec k1 k2 >>=? \tags -> case pushedParts f k1 b1 k2 b2 w e gamma of
                        Is2 _ e2 -> Just (Stepped e2 (SObservedFieldCast v tags))
                _ -> Nothing
        _ -> Nothing
    Just _ -> Nothing
    Nothing -> stepPureIn sig cur >>=? \(Stepped q st) -> Just (Stepped (EObservedField schema q end) (SObservedFieldScrut st))
stepPureIn sig (EUnpackNested schema p r arms) = case valuePure sig p of
    Just (VPack v) -> case schema of
        TExists _ _ inner -> case p of EPack _ w e -> Just (Stepped (EUnpackCase (instTy inner w) e r (substEs (Succ Zero) (shiftRepl Zero (typeRepl w)) arms)) (SNestedPack v))
        _ -> Nothing
    Just (VCastR (CRVPack v)) -> case schema of
        TExists _ k2 b2 -> case p of
            ECastR (EPack source w e) co -> case source of
                TExists f k1 b1 ->
                    sameKindTagDec k1 k2 >>=? \tags -> case pushedParts f k1 b1 k2 b2 w e co of
                        Is2 w2 e2 -> Just (Stepped (EUnpackCase (instTy b2 w2) e2 r (substEs (Succ Zero) (shiftRepl Zero (typeRepl w2)) arms)) (SNestedCast v tags))
                _ -> Nothing
        _ -> Nothing
    Just _ -> Nothing
    Nothing -> stepPureIn sig p >>=? \(Stepped p' st) -> Just (Stepped (EUnpackNested schema p' r arms) (SNestedScrut st))
stepPureIn sig (EUnpackCase schema p r arms) = case valuePure sig p of
    Just (VPack v) -> case p of EPack _ w e -> Just (Stepped (ECase TMultMany e r (substEs Zero (typeRepl w) arms)) (SOpenCasePack v))
    Just (VCastR (CRVPack v)) -> case schema of
        TExists _ k2 b2 -> case p of
            ECastR (EPack source w e) co -> case source of
                TExists f k1 b1 ->
                    sameKindTagDec k1 k2 >>=? \tags -> case pushedParts f k1 b1 k2 b2 w e co of
                        Is2 w2 e2 -> Just (Stepped (ECase TMultMany e2 r (substEs Zero (typeRepl w2) arms)) (SOpenCaseCast v tags))
                _ -> Nothing
        _ -> Nothing
    Just _ -> Nothing
    Nothing -> stepPureIn sig p >>=? \(Stepped p' st) -> Just (Stepped (EUnpackCase schema p' r arms) (SOpenCaseScrut st))
stepPureIn _ (EUnpackPack _ _ w payload body) = Just (Stepped (openPackBody w payload body) SUnpackPack)
stepPureIn _ (ELet _ _ e b) = Just (Stepped (substE Zero (termRepl e) b) SLet)
stepPureIn _ (EFix a e) = Just (Stepped (substE Zero (termRepl (EFix a e)) e) SFix)
stepPureIn _ (EVar _) = Nothing
stepPureIn _ (ELam _ _ _ _) = Nothing
stepPureIn _ (ELamR _ _ _ _ _) = Nothing
stepPureIn _ (ETLam _ _ _) = Nothing
stepPureIn _ (ECoLam _ _ _) = Nothing
stepPureIn _ (ECoLamR _ _ _) = Nothing
stepPureIn sig (ECon d i ts ord xs kos es) =
    scanPureFields sig ord es >>=? \case
        AllReady _ -> Nothing
        NextField (Is fs) st -> Just (Stepped (ECon d i ts ord xs kos fs) (SConField st))
stepPureIn _ (ETy _) = Nothing
stepPureIn _ (EAbsurd _ _) = Nothing
stepPureIn _ (ESizeOrdLam _ _) = Nothing
stepPureIn _ (ESizeSubLam _ _ _) = Nothing
stepPureIn _ (ESizeOrdApp (ESizeOrdLam _ b) ev) = Just (Stepped (substE Zero (sizeOrdRepl ev) b) SSizeOrdBeta)
stepPureIn sig (ESizeOrdApp f ev) = stepPureIn sig f >>=? \(Stepped f' st) -> Just (Stepped (ESizeOrdApp f' ev) (SSizeOrdAppL st))
stepPureIn _ (ESizeSubApp (ESizeSubLam _ _ b) sc) = Just (Stepped (substE Zero (sizeSubRepl sc) b) SSizeSubBeta)
stepPureIn sig (ESizeSubApp f sc) = stepPureIn sig f >>=? \(Stepped f' st) -> Just (Stepped (ESizeSubApp f' sc) (SSizeSubAppL st))
stepPureIn _ (EDelay _ _ _ _) = Nothing
stepPureIn _ (EForce j ev (EDelay _ _ _ body)) = Just (Stepped (ESizeOrdApp (ETApp body j) ev) SForceBeta)
stepPureIn sig (EForce j ev d@(ECoerceSize v (SubDelay s _ _ _ _ le pw))) = case valuePure sig v of
    Just vv -> Just (Stepped (ECoerceSize (EForce j (SOrdTransLtLe s ev le) v) (instSizeSubDelay pw j ev)) (SForceSubDelay vv))
    Nothing -> stepPureIn sig d >>=? \(Stepped d' st) -> Just (Stepped (EForce j ev d') (SForceCong st))
stepPureIn sig (EForce j ev d@(ECloseCo (CCTDelay _ _) v)) = case valuePure sig v of
    Just vv -> Just (Stepped (EForce j (SOrdFinLt (SOrdUpLt j)) (substE Zero (typeRepl (TSizeUp j)) v)) (SForceCloseCo vv))
    Nothing -> stepPureIn sig d >>=? \(Stepped d' st) -> Just (Stepped (EForce j ev d') (SForceCong st))
stepPureIn sig (EForce j ev d) = stepPureIn sig d >>=? \(Stepped d' st) -> Just (Stepped (EForce j ev d') (SForceCong st))
stepPureIn _ (ECoerceSize e (SubRefl _)) = Just (Stepped e SCoerceSizeRefl)
stepPureIn _ (ECoerceSize e (SubTrans s1 s2)) = Just (Stepped (ECoerceSize (ECoerceSize e s1) s2) SCoerceSizeTrans)
stepPureIn _ (ECoerceSize e (SubCast sc co)) = Just (Stepped (ECast (ECoerceSize (ECast e (CoSym (CoSizeSubL co))) sc) (CoSizeSubR co)) SCoerceSizeCast)
stepPureIn sig (ECoerceSize (ECon d c ts ord xs kos es) sc@(SubCov _ d' pre post i j ev)) =
    scanPureFields sig ord es >>=? \case
        AllReady ready ->
            bindDecMaybe (decEqNat d d') $ \Refl ->
                eqTys ts (appendTys pre (i : post)) >>=? \Refl ->
                    lookupAt sig d >>=? \case
                        Found (MkDecl _ cs) ld ->
                            lookupAt cs c >>=? \(Found (MkCon slots) lc) ->
                                eqTags ord (slotOrder slots) >>=? \Refl ->
                                    Just
                                        ( Stepped
                                            ( ECon
                                                d
                                                c
                                                (appendTys pre (j : post))
                                                (slotOrder slots)
                                                xs
                                                (pushSizeSubKos VarCov (lenTys post) (tyArgs (revTys (appendTys pre (i : post)))) (tyArgs (revTys (appendTys pre (j : post)))) ev slots xs kos es)
                                                (pushSizeSubEs sig VarCov (lenTys post) (tyArgs (revTys (appendTys pre (i : post)))) (tyArgs (revTys (appendTys pre (j : post)))) ev slots xs kos es)
                                            )
                                            (SCoerceSizeConCov ready ld lc)
                                        )
                        _ -> Nothing
        NextField (Is fs) st -> Just (Stepped (ECoerceSize (ECon d c ts ord xs kos fs) sc) (SCoerceSizeCong Refl (SConField st)))
stepPureIn sig (ECoerceSize (ECon d c ts ord xs kos es) sc@(SubContra _ d' pre post i j ev)) =
    scanPureFields sig ord es >>=? \case
        AllReady ready ->
            bindDecMaybe (decEqNat d d') $ \Refl ->
                eqTys ts (appendTys pre (i : post)) >>=? \Refl ->
                    lookupAt sig d >>=? \case
                        Found (MkCoDecl _ cs) ld ->
                            lookupAt cs c >>=? \(Found (MkCon slots) lc) ->
                                eqTags ord (slotOrder slots) >>=? \Refl ->
                                    Just
                                        ( Stepped
                                            ( ECon
                                                d
                                                c
                                                (appendTys pre (j : post))
                                                (slotOrder slots)
                                                xs
                                                (pushSizeSubKos VarContra (lenTys post) (tyArgs (revTys (appendTys pre (i : post)))) (tyArgs (revTys (appendTys pre (j : post)))) ev slots xs kos es)
                                                (pushSizeSubEs sig VarContra (lenTys post) (tyArgs (revTys (appendTys pre (i : post)))) (tyArgs (revTys (appendTys pre (j : post)))) ev slots xs kos es)
                                            )
                                            (SCoerceSizeConContra ready ld lc)
                                        )
                        _ -> Nothing
        NextField (Is fs) st -> Just (Stepped (ECoerceSize (ECon d c ts ord xs kos fs) sc) (SCoerceSizeCong Refl (SConField st)))
stepPureIn sig (ECoerceSize e sc) = isTrue (needsEvalSizeSub sc) Refl >>=? \eq -> stepPureIn sig e >>=? \(Stepped e' st) -> Just (Stepped (ECoerceSize e' sc) (SCoerceSizeCong eq st))
stepPureIn sig (ECloseCo tgt@(CCTCon d pre post plans) (ECon d' c args ord xs kos es)) =
    scanPureFields sig ord es >>=? \case
        AllReady ready ->
            bindDecMaybe (decEqNat d d') $ \Refl ->
                lookupAt plans c >>=? \(Found plan lp) ->
                    isTrue (planMatchesArgs plan ord xs kos es) Refl >>=? \pm ->
                        Just
                            ( Stepped
                                (ECon d c (appendTys pre (TSizeInfty : post)) ord (pushCloseCoXs plan ord xs) (pushCloseCoKos plan ord kos) (pushCloseCoEs plan ord es))
                                (SCloseCoCon ready lp pm)
                            )
        NextField (Is fs) st -> Just (Stepped (ECloseCo tgt (ECon d' c args ord xs kos fs)) (SCloseCoCong (SConField st)))
stepPureIn sig (ECloseCo tgt body) =
    stepPureIn sig body >>=? \(Stepped body' st) -> Just (Stepped (ECloseCo tgt body') (SCloseCoCong st))

-- | Full contextual single-step reduction in a closed context.
stepOf :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (e :: Expr) -> Maybe (Stepped sig [] e)
stepOf sig roles e = stepOfWithContext sig (prepareRoles sig roles) [] EmptyCtx e

-- | Full contextual single-step reduction in an arbitrary context @g@.
stepOfIn :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) (e :: Expr) -> Maybe (Stepped sig g e)
stepOfIn sig roles g e = let cr = prepareRoles sig roles in validatedContext sig cr g >>=? \wg -> stepOfWithContext sig cr g wg e

-- | Full contextual single-step reduction with a validated context @g@.
stepOfWithContext :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (e :: Expr) -> Maybe (Stepped sig g e)
stepOfWithContext sig cr g wg e =
    I.elaborateE (lenCtx g) (lenCtx g) e >>=? \(I.ImageE (Is scoped) Refl) ->
        stepFiniteIn sig cr g wg scoped

-- | Scan constructor fields in strict evaluation order in context @g@.
scanFiniteFieldsIn ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (ord :: List SlotTag) (es :: List (I.Expr (LocalScope g))) ->
    Maybe (FieldProgress ELit (PrimFieldReduction sig g) ord (I.forgetEs es))
scanFiniteFieldsIn _ _ _ _ [] [] = Just (AllReady ReadyEnd)
scanFiniteFieldsIn _ _ _ _ [] (_ : _) = Nothing
scanFiniteFieldsIn sig cr g wg (TagTy : ord) es =
    scanFiniteFieldsIn sig cr g wg ord es >>=? \res -> Just (skipErased EraseTy res)
scanFiniteFieldsIn sig cr g wg (TagTyK : ord) es =
    scanFiniteFieldsIn sig cr g wg ord es >>=? \res -> Just (skipErased EraseTyK res)
scanFiniteFieldsIn sig cr g wg (TagTyArr : ord) es =
    scanFiniteFieldsIn sig cr g wg ord es >>=? \res -> Just (skipErased EraseTyArr res)
scanFiniteFieldsIn sig cr g wg (TagCo : ord) es =
    scanFiniteFieldsIn sig cr g wg ord es >>=? \res -> Just (skipErased EraseCo res)
scanFiniteFieldsIn sig cr g wg (TagTm : ord) (e : es) =
    scanFiniteFieldsIn sig cr g wg ord es >>=? \res -> Just (skipLazy (I.forgetE e) LazyTm res)
scanFiniteFieldsIn sig cr g wg (TagPrim : ord) (e : es) = case e of
    I.ELit l ->
        scanFiniteFieldsIn sig cr g wg ord es >>=? \res -> Just (skipLiteral l (I.forgetE e) Refl res)
    I.ECastR (I.ELit l) rco ->
        rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth u1 u2 dr) ->
            eqTy u1 (TPrim (litType l)) >>=? \Refl ->
                eqTy u2 (TPrim (litType l)) >>=? \Refl ->
                    Just (NextField (Is (ELit l : I.forgetEs es)) (FieldHere (FieldDropsCast dr)))
    _ ->
        stepFiniteIn sig cr g wg e >>=? \(Stepped v st) ->
            Just (NextField (Is (v : I.forgetEs es)) (FieldHere (FieldReduces st)))
scanFiniteFieldsIn _ _ _ _ (TagTm : _) [] = Nothing
scanFiniteFieldsIn _ _ _ _ (TagPrim : _) [] = Nothing

-- | One reduction in a primitive observation.
data PrimitiveStepped sig g e where
    PrimitiveStepped :: foreach (e' :: Expr) -> PrimFieldReduction sig g e e' -> PrimitiveStepped sig g e

-- | Take an operand step, including an observation through a primitive cast.
observePrimitiveIn ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (e :: I.Expr (LocalScope g)) ->
    Maybe (PrimitiveStepped sig g (I.forgetE e))
observePrimitiveIn sig cr g wg (I.ECastR (I.ELit l) rco) =
    rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth u1 u2 dr) ->
        eqTy u1 (TPrim (litType l)) >>=? \Refl ->
            eqTy u2 (TPrim (litType l)) >>=? \Refl ->
                Just (PrimitiveStepped (ELit l) (FieldDropsCast dr))
observePrimitiveIn sig cr g wg e =
    stepFiniteIn sig cr g wg e >>=? \(Stepped e' s) ->
        Just (PrimitiveStepped e' (FieldReduces s))

-- | Recognize values in a validated context @g@.
valueFiniteIn ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (e :: I.Expr (LocalScope g)) ->
    Maybe (Value sig g (I.forgetE e))
valueFiniteIn _ _ _ _ (I.EMatch _) = Just VMatch
valueFiniteIn _ _ _ _ I.EMultOne = Just VMultOne
valueFiniteIn _ _ _ _ I.EMultMany = Just VMultMany
valueFiniteIn _ _ _ _ (I.EMultMul _ _) = Just VMultMul
valueFiniteIn _ _ _ _ I.ESize0 = Just VSize0
valueFiniteIn _ _ _ _ (I.ESizeUp _) = Just VSizeUp
valueFiniteIn _ _ _ _ (I.ESizeMax _ _) = Just VSizeMax
valueFiniteIn _ _ _ _ (I.ESizeFin _) = Just VSizeFin
valueFiniteIn _ _ _ _ I.ESizeInfty = Just VSizeInfty
valueFiniteIn _ _ _ _ (I.ELam _ _ _ _) = Just VLam
valueFiniteIn _ _ _ _ (I.ELamR _ _ _ _ _) = Just VLamR
valueFiniteIn _ _ _ _ (I.ETLam _ _ _) = Just VTLam
valueFiniteIn _ _ _ _ (I.ECoLam _ _ _) = Just VCoLam
valueFiniteIn _ _ _ _ (I.ECoLamR _ _ _) = Just VCoLamR
valueFiniteIn _ _ _ _ (I.ESizeOrdLam _ _) = Just VSizeOrdLam
valueFiniteIn _ _ _ _ (I.ESizeSubLam _ _ _) = Just VSizeSubLam
valueFiniteIn _ _ _ _ (I.EDelay _ _ _ _) = Just VDelay
valueFiniteIn sig cr g wg (I.ECoerceSize v sc) = isTrue (isAtomSizeSub (I.forgetSizeSub sc)) Refl >>=? \eq -> valueFiniteIn sig cr g wg v >>=? \vv -> Just (VCoerceSize eq vv)
valueFiniteIn sig cr g wg (I.ECloseCo tgt v) =
    isCloseCoValDec (I.forgetCloseCoTarget tgt) >>=? \iccv ->
        valueFiniteIn sig cr (EType (kVal TSize) : g) (ExtendCtx (TypeEntry (wfKTyLifted KSize)) wg) v >>=? \vv ->
            Just (VCloseCo iccv vv)
valueFiniteIn _ _ _ _ (I.ECon _ _ _ ord _ _ es) = VCon <$> fieldsReady ord (I.forgetEs es)
valueFiniteIn _ _ _ _ (I.ESolo _) = Just VSolo
valueFiniteIn _ _ _ _ (I.EUTuple _ _ _) = Just VUTuple
valueFiniteIn _ _ _ _ (I.EUSum _ _ _ _) = Just VUSum
valueFiniteIn _ _ _ _ (I.ELit _) = Just VLit
valueFiniteIn sig cr g wg (I.ECastR v rco) = castRValFiniteIn sig cr g wg v rco >>=? \cv -> Just (VCastR cv)
valueFiniteIn sig cr g wg (I.EPack _ _ payload) = valueFiniteIn sig cr g wg payload >>=? \vp -> Just (VPack vp)
valueFiniteIn sig cr g wg (I.ESubMult v sc) = isTrue (isAtomSubMult (I.forgetSubMultCo sc)) Refl >>=? \eq -> valueFiniteIn sig cr g wg v >>=? \vv -> Just (VSubMult eq vv)
valueFiniteIn _ _ _ _ _ = Nothing

-- | Check whether @ECastR v rco@ is a representational-cast value in context @g@.
castRValFiniteIn ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (v :: I.Expr (LocalScope g)) (rco :: I.RCo (LocalScope g)) ->
    Maybe (CastRValue sig g (I.forgetE v) (I.forgetRCo rco))
castRValFiniteIn _ _ _ _ (I.EMatch _) _ = Just CRVMatch
castRValFiniteIn _ _ _ _ I.EMultOne _ = Just CRVMultOne
castRValFiniteIn _ _ _ _ I.EMultMany _ = Just CRVMultMany
castRValFiniteIn _ _ _ _ (I.EMultMul _ _) _ = Just CRVMultMul
castRValFiniteIn _ _ _ _ I.ESize0 _ = Just CRVSize0
castRValFiniteIn _ _ _ _ (I.ESizeUp _) _ = Just CRVSizeUp
castRValFiniteIn _ _ _ _ (I.ESizeMax _ _) _ = Just CRVSizeMax
castRValFiniteIn _ _ _ _ (I.ESizeFin _) _ = Just CRVSizeFin
castRValFiniteIn _ _ _ _ I.ESizeInfty _ = Just CRVSizeInfty
castRValFiniteIn _ _ _ _ (I.ESolo _) _ = Just CRVSolo
castRValFiniteIn _ _ _ _ (I.EUTuple _ _ _) _ = Just CRVUTuple
castRValFiniteIn _ _ _ _ (I.EUSum _ _ _ _) _ = Just CRVUSum
castRValFiniteIn _ _ _ _ (I.ELit _) _ = Just CRVLit
castRValFiniteIn _ _ _ _ (I.ELam _ _ _ _) _ = Just (CRVLam LVLam)
castRValFiniteIn _ _ _ _ (I.ELamR _ _ _ _ _) _ = Just (CRVLam LVLamR)
castRValFiniteIn _ _ _ _ (I.ETLam _ _ _) _ = Just (CRVLam LVTLam)
castRValFiniteIn _ _ _ _ (I.ECoLam _ _ _) _ = Just (CRVLam LVCoLam)
castRValFiniteIn _ _ _ _ (I.ECoLamR _ _ _) _ = Just (CRVLam LVCoLamR)
castRValFiniteIn _ _ _ _ (I.ESizeOrdLam _ _) _ = Just (CRVLam LVSizeOrdLam)
castRValFiniteIn _ _ _ _ (I.ESizeSubLam _ _ _) _ = Just (CRVLam LVSizeSubLam)
castRValFiniteIn _ _ _ _ (I.EDelay _ _ _ _) _ = Just CRVDelay
castRValFiniteIn sig cr g wg (I.ECoerceSize v sc) _ = isTrue (isAtomSizeSub (I.forgetSizeSub sc)) Refl >>=? \eq -> valueFiniteIn sig cr g wg v >>=? \vv -> Just (CRVCoerceSize eq vv)
castRValFiniteIn sig cr g wg (I.ECloseCo tgt v) _ =
    isCloseCoValDec (I.forgetCloseCoTarget tgt) >>=? \iccv ->
        valueFiniteIn sig cr (EType (kVal TSize) : g) (ExtendCtx (TypeEntry (wfKTyLifted KSize)) wg) v >>=? \vv ->
            Just (CRVCloseCo iccv vv)
castRValFiniteIn sig cr g wg (I.EPack _ _ payload) _ = valueFiniteIn sig cr g wg payload >>=? \vp -> Just (CRVPack vp)
castRValFiniteIn sig cr g wg (I.ESubMult v sc) _ = isTrue (isAtomSubMult (I.forgetSubMultCo sc)) Refl >>=? \eq -> valueFiniteIn sig cr g wg v >>=? \vv -> Just (CRVSubMult eq vv)
castRValFiniteIn sig cr g wg (I.ECon d _ _ ord _ _ es) rco =
    fieldsReady ord (I.forgetEs es) >>=? \ready ->
        rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth _ u2 dr) ->
            castRValSpineIn d u2 dr (tConSpine u2) Refl ready
castRValFiniteIn _ _ _ _ _ _ = Nothing

-- | See 'castRValFiniteIn'.
castRValSpineIn ::
    forall sig g u1 j ts ord xs kos es rco.
    foreach (d :: Nat) (u2 :: Ty) ->
    RCoHas sig g rco u1 u2 ->
    foreach (sp :: ConSpine) ->
    sp :~: tConSpine u2 ->
    FieldsReady ELit ord es ->
    Maybe (CastRValue sig g (ECon d j ts ord xs kos es) rco)
castRValSpineIn d _ dr (IsConSpine d' _) Refl ready = neqDec d d' >>=? \neq -> Just (CRVNew ready neq dr Refl)
castRValSpineIn _ _ dr IsCastSpine Refl ready = Just (CRVCast ready dr Refl)
castRValSpineIn _ _ _ NoConSpine _ _ = Nothing

-- | Push or downgrade a nominal cast on a constructor using its checked coercion.
pushFiniteIn ::
    forall g u1.
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (d :: Nat) (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (co :: Co) (u2 :: Ty) ->
    CoHas sig g co u1 u2 ->
    foreach (sp :: ConSpine) ->
    sp :~: tConSpine u2 ->
    FieldsReady ELit ord es ->
    Maybe (Stepped sig g (ECast (ECon d j ts ord xs kos es) co))
pushFiniteIn sig cr d j _ ord xs kos es co _ dc (IsConSpine d' ts') Refl ready =
    bindDecMaybe (decEqNat d d') $ \Refl ->
        lookupAlgEntry sig cr d >>=? \(FoundAlg _ ks cs ld alg ctbl) ->
            lookupConTable cs alg ctbl j >>=? \(Found con lc) -> case con of
                MkCon slots ->
                    eqTags ord (slotOrder slots) >>=? \Refl ->
                        let c0 = kpushParams ks co (CoRefl (substParams [] (conPushTy ks slots))) Zero
                         in Just
                                ( Stepped
                                    (ECon d j ts' (slotOrder slots) (kpushXs slots c0 xs kos es) (kpushKos slots c0 xs kos es) (kpushEs slots c0 xs kos es))
                                    (SPush (LookupAlg ld alg) lc ready dc Refl)
                                )
pushFiniteIn _ _ d j ts ord xs kos es co _ dc IsCastSpine Refl ready =
    Just (Stepped (ECastR (ECon d j ts ord xs kos es) (RCoSub co)) (SCastCon ready dc Refl))
pushFiniteIn _ _ _ _ _ _ _ _ _ _ _ _ NoConSpine _ _ = Nothing

-- | Push a representational cast into a constructor using its checked coercion.
pushRFiniteIn ::
    forall sig g u1 ts.
    foreach (d :: Nat) (j :: Nat) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (rco :: RCo) (u2 :: Ty) ->
    RCoHas sig g rco u1 u2 ->
    foreach (sp :: ConSpine) ->
    sp :~: tConSpine u2 ->
    FieldsReady ELit ord es ->
    Maybe (Stepped sig g (ECastR (ECon d j ts ord xs kos es) rco))
pushRFiniteIn d j ord xs kos es rco _ dr (IsConSpine d' ts') Refl ready =
    bindDecMaybe (decEqNat d d') $ \Refl ->
        Just
            ( Stepped
                (ECon d j ts' ord (pushXsOrdR ord j rco xs Zero xs kos es) (pushKosOrdR ord j rco xs Zero kos es kos es) (pushEsOrdR ord j rco xs Zero kos es kos es))
                (SPushRCon ready dr Refl)
            )
pushRFiniteIn _ _ _ _ _ _ _ _ _ IsCastSpine _ _ = Nothing
pushRFiniteIn _ _ _ _ _ _ _ _ _ NoConSpine _ _ = Nothing

{- | Contextual single-step reduction on scope-indexed syntax. Structurally
recursive on the finite AST together with 'coSynthFinite' and 'rcoSynthFinite'.
-}
stepFiniteIn ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (e :: I.Expr (LocalScope g)) ->
    Maybe (Stepped sig g (I.forgetE e))
stepFiniteIn _ _ _ _ (I.EMatch _) = Nothing
stepFiniteIn _ _ _ _ I.EMultOne = Nothing
stepFiniteIn _ _ _ _ I.EMultMany = Nothing
stepFiniteIn _ _ _ _ (I.EMultMul _ _) = Nothing
stepFiniteIn _ _ _ _ I.ESize0 = Nothing
stepFiniteIn _ _ _ _ (I.ESizeUp _) = Nothing
stepFiniteIn _ _ _ _ (I.ESizeMax _ _) = Nothing
stepFiniteIn _ _ _ _ (I.ESizeFin _) = Nothing
stepFiniteIn _ _ _ _ I.ESizeInfty = Nothing
stepFiniteIn _ _ _ _ (I.ELit _) = Nothing
stepFiniteIn _ _ _ _ (I.ESolo _) = Nothing
stepFiniteIn _ _ _ _ (I.EUTuple _ _ _) = Nothing
stepFiniteIn _ _ _ _ (I.EUSum _ _ _ _) = Nothing
stepFiniteIn _ _ _ _ (I.EApp (I.ELam _ _ _ b) x) = Just (Stepped (substE Zero (termRepl (I.forgetE x)) (I.forgetE b)) SBeta)
stepFiniteIn _ _ _ _ (I.EApp (I.ELamR _ _ _ _ b) x) = Just (Stepped (substE Zero (termRepl (I.forgetE x)) (I.forgetE b)) SBetaR)
stepFiniteIn sig cr g wg (I.EApp f@(I.ESubMult v sc) x) = case sc of
    I.SMCoOne _ _ _ _ _ _ _ -> case valueFiniteIn sig cr g wg v of
        Just vv -> Just (Stepped (EApp (I.forgetE v) (I.forgetE x)) (SSubMultAppOne vv))
        Nothing -> stepFiniteIn sig cr g wg f >>=? \(Stepped f' st) -> Just (Stepped (EApp f' (I.forgetE x)) (SAppL st))
    I.SMCoArr _ _ _ _ _ sc1 sc2 -> case valueFiniteIn sig cr g wg v of
        Just vv -> Just (Stepped (ESubMult (EApp (I.forgetE v) (ESubMult (I.forgetE x) (I.forgetSubMultCo sc1))) (I.forgetSubMultCo sc2)) (SSubMultAppArr vv))
        Nothing -> stepFiniteIn sig cr g wg f >>=? \(Stepped f' st) -> Just (Stepped (EApp f' (I.forgetE x)) (SAppL st))
    I.SMCoPi _ _ _ _ scb -> case valueFiniteIn sig cr g wg v of
        Just vv -> Just (Stepped (ESubMult (EApp (I.forgetE v) (I.forgetE x)) (substSubMultCo Zero (termRepl (I.forgetE x)) (I.forgetSubMultCo scb))) (SSubMultAppPi vv))
        Nothing -> stepFiniteIn sig cr g wg f >>=? \(Stepped f' st) -> Just (Stepped (EApp f' (I.forgetE x)) (SAppL st))
    _ -> stepFiniteIn sig cr g wg f >>=? \(Stepped f' st) -> Just (Stepped (EApp f' (I.forgetE x)) (SAppL st))
stepFiniteIn _ _ _ _ (I.EApp (I.ECastR (I.ELam tm mp a b) rco) x) =
    Just (Stepped (ECastR (EApp (ELam tm (I.forgetTy mp) (I.forgetTy a) (I.forgetE b)) (ECastR (I.forgetE x) (RCoSym (RCoFunDom (I.forgetRCo rco))))) (RCoFunInst (I.forgetRCo rco) (I.forgetE x))) SPushRApp)
stepFiniteIn _ _ _ _ (I.EApp (I.ECastR (I.ELamR tm vis mp a b) rco) x) =
    Just (Stepped (ECastR (EApp (ELamR tm vis (I.forgetTy mp) (I.forgetTy a) (I.forgetE b)) (ECastR (I.forgetE x) (RCoSym (RCoFunDom (I.forgetRCo rco))))) (RCoFunInst (I.forgetRCo rco) (I.forgetE x))) SPushRAppR)
stepFiniteIn sig cr g wg (I.EApp f@(I.ECastR (I.ESubMult v sc) rco) x) = case (funSubMultDec (I.forgetSubMultCo sc), valueFiniteIn sig cr g wg v) of
    (Just fsm, Just vv) ->
        Just (Stepped (ECastR (EApp (ESubMult (I.forgetE v) (I.forgetSubMultCo sc)) (ECastR (I.forgetE x) (RCoSym (RCoFunDom (I.forgetRCo rco))))) (RCoFunInst (I.forgetRCo rco) (I.forgetE x))) (SPushRAppSM fsm vv))
    _ -> stepFiniteIn sig cr g wg f >>=? \(Stepped f' st) -> Just (Stepped (EApp f' (I.forgetE x)) (SAppL st))
stepFiniteIn sig cr g wg (I.EApp f@(I.ECastR (I.ECoerceSize v (I.SubFun tm mf mp s1 s2)) rco) x) = case valueFiniteIn sig cr g wg v of
    Just vv ->
        Just (Stepped (ECastR (EApp (ECoerceSize (I.forgetE v) (SubFun tm (I.forgetTy mf) (I.forgetTy mp) (I.forgetSizeSub s1) (I.forgetSizeSub s2))) (ECastR (I.forgetE x) (RCoSym (RCoFunDom (I.forgetRCo rco))))) (RCoFunInst (I.forgetRCo rco) (I.forgetE x))) (SPushRAppCS vv))
    Nothing -> stepFiniteIn sig cr g wg f >>=? \(Stepped f' st) -> Just (Stepped (EApp f' (I.forgetE x)) (SAppL st))
stepFiniteIn sig cr g wg (I.EApp f@(I.ECastR (I.ECloseCo (I.CCTArr tm mf mp a tgt) v) rco) x) =
    case valueFiniteIn sig cr (EType (kVal TSize) : g) (ExtendCtx (TypeEntry (wfKTyLifted KSize)) wg) v of
        Just vv ->
            Just (Stepped (ECastR (EApp (ECloseCo (CCTArr tm (I.forgetTy mf) (I.forgetTy mp) (I.forgetTy a) (I.forgetCloseCoTarget tgt)) (I.forgetE v)) (ECastR (I.forgetE x) (RCoSym (RCoFunDom (I.forgetRCo rco))))) (RCoFunInst (I.forgetRCo rco) (I.forgetE x))) (SPushRAppCloseCo vv))
        Nothing -> stepFiniteIn sig cr g wg f >>=? \(Stepped f' st) -> Just (Stepped (EApp f' (I.forgetE x)) (SAppL st))
stepFiniteIn sig cr g wg (I.EApp f@(I.ECoerceSize v (I.SubFun _ _ _ s1 s2)) x) = case valueFiniteIn sig cr g wg v of
    Just vv ->
        Just (Stepped (ECoerceSize (EApp (I.forgetE v) (ECoerceSize (I.forgetE x) (I.forgetSizeSub s1))) (I.forgetSizeSub s2)) (SCoerceSizeAppFun vv))
    Nothing -> stepFiniteIn sig cr g wg f >>=? \(Stepped f' st) -> Just (Stepped (EApp f' (I.forgetE x)) (SAppL st))
stepFiniteIn sig cr g wg (I.EApp f@(I.ECloseCo (I.CCTArr _ _ _ _ tgt) v) x) =
    case valueFiniteIn sig cr (EType (kVal TSize) : g) (ExtendCtx (TypeEntry (wfKTyLifted KSize)) wg) v of
        Just vv ->
            Just (Stepped (ECloseCo (I.forgetCloseCoTarget tgt) (EApp (I.forgetE v) (shiftE Zero (I.forgetE x)))) (SAppCloseCo vv))
        Nothing -> stepFiniteIn sig cr g wg f >>=? \(Stepped f' st) -> Just (Stepped (EApp f' (I.forgetE x)) (SAppL st))
stepFiniteIn sig cr g wg (I.EApp f x) =
    stepFiniteIn sig cr g wg f >>=? \(Stepped f' st) -> Just (Stepped (EApp f' (I.forgetE x)) (SAppL st))
stepFiniteIn _ _ _ _ (I.ETApp (I.ETLam _ _ b) t) = Just (Stepped (substE Zero (typeRepl (I.forgetTy t)) (I.forgetE b)) STBeta)
stepFiniteIn sig cr g wg (I.ETApp e@(I.ESubMult v (I.SMCoAll _ _ _ sc)) t) = case valueFiniteIn sig cr g wg v of
    Just vv -> Just (Stepped (ESubMult (ETApp (I.forgetE v) (I.forgetTy t)) (substSubMultCo Zero (typeRepl (I.forgetTy t)) (I.forgetSubMultCo sc))) (SSubMultTApp vv))
    Nothing -> stepFiniteIn sig cr g wg e >>=? \(Stepped e' st) -> Just (Stepped (ETApp e' (I.forgetTy t)) (STAppL st))
stepFiniteIn sig cr g wg (I.ETApp (I.ECastR (I.ETLam tm (I.KTy I.IKClassSort h) b) rco) t) =
    rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth u1 u2 dr) -> case u1 of
        TAll _ _ (KTy KClassSort h1) _ -> case u2 of
            TAll _ _ (KTy KClassSort _) _ ->
                eqTy h1 (I.forgetTy h) >>=? \Refl ->
                    Just (Stepped (ECastR (ETApp (ETLam tm (KTy KClassSort (I.forgetTy h)) (I.forgetE b)) (TCast (I.forgetTy t) (KCoSym (KCoAllDom (I.forgetRCo rco))))) (RCoInstArr (I.forgetRCo rco) (I.forgetTy t))) (SPushRTAppArr SHKType dr))
            _ -> Nothing
        _ -> Nothing
stepFiniteIn sig cr g wg (I.ETApp (I.ECastR (I.ETLam tm (I.KTy (I.IKClassVal h) a) b) rco) t) =
    rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth u1 u2 dr) -> case u1 of
        TAll _ _ (KTy (KClassVal h1) a1) _ -> case u2 of
            TAll _ _ (KTy (KClassVal _) _) _ ->
                eqTy h1 (I.forgetTy h) >>=? \Refl ->
                    eqTy a1 (I.forgetTy a) >>=? \Refl ->
                        Just (Stepped (ECastR (ETApp (ETLam tm (KTy (KClassVal (I.forgetTy h)) (I.forgetTy a)) (I.forgetE b)) (TTm (ECast (unreflect (I.forgetTy t)) (CoSym (CoKindDom (KCoAllDom (I.forgetRCo rco))))))) (RCoInstK (I.forgetRCo rco) (I.forgetTy t))) (SPushRTAppK dr))
            _ -> Nothing
        _ -> Nothing
stepFiniteIn sig cr g wg (I.ETApp (I.ECastR (I.ETLam tm (I.KFun m k1 k2) b) rco) t) =
    rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth u1 u2 dr) -> case u1 of
        TAll _ _ (KFun m1 k1a k1b) _ -> case u2 of
            TAll _ _ (KFun _ _ _) _ ->
                eqTy m1 (I.forgetTy m) >>=? \Refl ->
                    eqKind k1a (I.forgetK k1) >>=? \Refl ->
                        eqKind k1b (I.forgetK k2) >>=? \Refl ->
                            Just (Stepped (ECastR (ETApp (ETLam tm (KFun (I.forgetTy m) (I.forgetK k1) (I.forgetK k2)) (I.forgetE b)) (TCast (I.forgetTy t) (KCoSym (KCoAllDom (I.forgetRCo rco))))) (RCoInstArr (I.forgetRCo rco) (I.forgetTy t))) (SPushRTAppArr SHKFun dr))
            _ -> Nothing
        _ -> Nothing
stepFiniteIn sig cr g wg (I.ETApp (I.ECastR (I.ETLam tm (I.KCoFun t1 s1 k) b) rco) t) =
    rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth u1 u2 dr) -> case u1 of
        TAll _ _ (KCoFun t1' s1' k1') _ -> case u2 of
            TAll _ _ (KCoFun _ _ _) _ ->
                eqTy t1' (I.forgetTy t1) >>=? \Refl ->
                    eqTy s1' (I.forgetTy s1) >>=? \Refl ->
                        eqKind k1' (I.forgetK k) >>=? \Refl ->
                            Just (Stepped (ECastR (ETApp (ETLam tm (KCoFun (I.forgetTy t1) (I.forgetTy s1) (I.forgetK k)) (I.forgetE b)) (TCast (I.forgetTy t) (KCoSym (KCoAllDom (I.forgetRCo rco))))) (RCoInstArr (I.forgetRCo rco) (I.forgetTy t))) (SPushRTAppArr SHKCoFun dr))
            _ -> Nothing
        _ -> Nothing
stepFiniteIn sig cr g wg (I.ETApp e@(I.ECastR (I.ESubMult v (I.SMCoAll tm mf k sc)) rco) t) = case valueFiniteIn sig cr g wg v of
    Nothing -> stepFiniteIn sig cr g wg e >>=? \(Stepped e' st) -> Just (Stepped (ETApp e' (I.forgetTy t)) (STAppL st))
    Just vv ->
        rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth u1 u2 dr) -> case k of
            I.KTy I.IKClassSort h -> case u1 of
                TAll _ _ (KTy KClassSort h1) _ -> case u2 of
                    TAll _ _ (KTy KClassSort _) _ ->
                        eqTy h1 (I.forgetTy h) >>=? \Refl ->
                            Just (Stepped (ECastR (ETApp (ESubMult (I.forgetE v) (SMCoAll tm (I.forgetTy mf) (KTy KClassSort (I.forgetTy h)) (I.forgetSubMultCo sc))) (TCast (I.forgetTy t) (KCoSym (KCoAllDom (I.forgetRCo rco))))) (RCoInstArr (I.forgetRCo rco) (I.forgetTy t))) (SPushRTAppArrSM vv SHKType dr))
                    _ -> Nothing
                _ -> Nothing
            I.KTy (I.IKClassVal h) a -> case u1 of
                TAll _ _ (KTy (KClassVal h1) a1) _ -> case u2 of
                    TAll _ _ (KTy (KClassVal _) _) _ ->
                        eqTy h1 (I.forgetTy h) >>=? \Refl ->
                            eqTy a1 (I.forgetTy a) >>=? \Refl ->
                                Just (Stepped (ECastR (ETApp (ESubMult (I.forgetE v) (SMCoAll tm (I.forgetTy mf) (KTy (KClassVal (I.forgetTy h)) (I.forgetTy a)) (I.forgetSubMultCo sc))) (TTm (ECast (unreflect (I.forgetTy t)) (CoSym (CoKindDom (KCoAllDom (I.forgetRCo rco))))))) (RCoInstK (I.forgetRCo rco) (I.forgetTy t))) (SPushRTAppKSM vv dr))
                    _ -> Nothing
                _ -> Nothing
            I.KFun m k1 k2 -> case u1 of
                TAll _ _ (KFun m1 k1a k1b) _ -> case u2 of
                    TAll _ _ (KFun _ _ _) _ ->
                        eqTy m1 (I.forgetTy m) >>=? \Refl ->
                            eqKind k1a (I.forgetK k1) >>=? \Refl ->
                                eqKind k1b (I.forgetK k2) >>=? \Refl ->
                                    Just (Stepped (ECastR (ETApp (ESubMult (I.forgetE v) (SMCoAll tm (I.forgetTy mf) (KFun (I.forgetTy m) (I.forgetK k1) (I.forgetK k2)) (I.forgetSubMultCo sc))) (TCast (I.forgetTy t) (KCoSym (KCoAllDom (I.forgetRCo rco))))) (RCoInstArr (I.forgetRCo rco) (I.forgetTy t))) (SPushRTAppArrSM vv SHKFun dr))
                    _ -> Nothing
                _ -> Nothing
            I.KCoFun t1 s1 k1 -> case u1 of
                TAll _ _ (KCoFun t1' s1' k1') _ -> case u2 of
                    TAll _ _ (KCoFun _ _ _) _ ->
                        eqTy t1' (I.forgetTy t1) >>=? \Refl ->
                            eqTy s1' (I.forgetTy s1) >>=? \Refl ->
                                eqKind k1' (I.forgetK k1) >>=? \Refl ->
                                    Just (Stepped (ECastR (ETApp (ESubMult (I.forgetE v) (SMCoAll tm (I.forgetTy mf) (KCoFun (I.forgetTy t1) (I.forgetTy s1) (I.forgetK k1)) (I.forgetSubMultCo sc))) (TCast (I.forgetTy t) (KCoSym (KCoAllDom (I.forgetRCo rco))))) (RCoInstArr (I.forgetRCo rco) (I.forgetTy t))) (SPushRTAppArrSM vv SHKCoFun dr))
                    _ -> Nothing
                _ -> Nothing
stepFiniteIn sig cr g wg (I.ETApp e t) =
    stepFiniteIn sig cr g wg e >>=? \(Stepped e' st) -> Just (Stepped (ETApp e' (I.forgetTy t)) (STAppL st))
stepFiniteIn _ _ _ _ (I.ECoApp (I.ECoLam _ _ b) co) = Just (Stepped (substE Zero (coerRepl (I.forgetCo co)) (I.forgetE b)) SCoBeta)
stepFiniteIn _ _ _ _ (I.ECoAppR (I.ECoLamR _ _ b) co) = Just (Stepped (substE Zero (repRepl (I.forgetRCo co)) (I.forgetE b)) SCoBetaR)
stepFiniteIn _ _ _ _ (I.ECoApp (I.ECastR (I.ECoLam t1 t2 b) rco) co) =
    Just
        ( Stepped
            (ECastR (ECoApp (ECoLam (I.forgetTy t1) (I.forgetTy t2) (I.forgetE b)) (CoTrans (CoCoArrL (I.forgetRCo rco)) (CoTrans (I.forgetCo co) (CoSym (CoCoArrR (I.forgetRCo rco)))))) (RCoCoInst (I.forgetRCo rco) (I.forgetCo co)))
            SPushRCoApp
        )
stepFiniteIn _ _ _ _ (I.ECoAppR (I.ECastR (I.ECoLamR t1 t2 b) rco) co) =
    Just
        ( Stepped
            (ECastR (ECoAppR (ECoLamR (I.forgetTy t1) (I.forgetTy t2) (I.forgetE b)) (RCoTrans (RCoRCoArrL (I.forgetRCo rco)) (RCoTrans (I.forgetRCo co) (RCoSym (RCoRCoArrR (I.forgetRCo rco)))))) (RCoRCoInst (I.forgetRCo rco) (I.forgetRCo co)))
            SPushRCoAppR
        )
stepFiniteIn sig cr g wg (I.ECoApp f co) =
    stepFiniteIn sig cr g wg f >>=? \(Stepped f' st) -> Just (Stepped (ECoApp f' (I.forgetCo co)) (SCoAppL st))
stepFiniteIn sig cr g wg (I.ECoAppR f co) =
    stepFiniteIn sig cr g wg f >>=? \(Stepped f' st) -> Just (Stepped (ECoAppR f' (I.forgetRCo co)) (SCoAppLR st))
stepFiniteIn sig cr g wg (I.ESubMult e sc) = case sc of
    I.SMCoRefl _ -> Just (Stepped (I.forgetE e) SSubMultRefl)
    I.SMCoTrans c1 c2 -> Just (Stepped (ESubMult (ESubMult (I.forgetE e) (I.forgetSubMultCo c1)) (I.forgetSubMultCo c2)) SSubMultTrans)
    I.SMCoOne _ _ _ _ _ _ _ -> stepFiniteIn sig cr g wg e >>=? \(Stepped e' st) -> Just (Stepped (ESubMult e' (I.forgetSubMultCo sc)) (SSubMultCong Refl st))
    I.SMCoArr _ _ _ _ _ _ _ -> stepFiniteIn sig cr g wg e >>=? \(Stepped e' st) -> Just (Stepped (ESubMult e' (I.forgetSubMultCo sc)) (SSubMultCong Refl st))
    I.SMCoAll _ _ _ _ -> stepFiniteIn sig cr g wg e >>=? \(Stepped e' st) -> Just (Stepped (ESubMult e' (I.forgetSubMultCo sc)) (SSubMultCong Refl st))
    I.SMCoPi _ _ _ _ _ -> stepFiniteIn sig cr g wg e >>=? \(Stepped e' st) -> Just (Stepped (ESubMult e' (I.forgetSubMultCo sc)) (SSubMultCong Refl st))
stepFiniteIn _ _ _ _ (I.ECast (I.EMatch m) co) = Just (Stepped (ECastR (EMatch m) (RCoSub (I.forgetCo co))) SCastMatch)
stepFiniteIn _ _ _ _ (I.ECast I.EMultOne co) = Just (Stepped (ECastR EMultOne (RCoSub (I.forgetCo co))) SCastMultOne)
stepFiniteIn _ _ _ _ (I.ECast I.EMultMany co) = Just (Stepped (ECastR EMultMany (RCoSub (I.forgetCo co))) SCastMultMany)
stepFiniteIn _ _ _ _ (I.ECast (I.EMultMul p q) co) = Just (Stepped (ECastR (EMultMul (I.forgetE p) (I.forgetE q)) (RCoSub (I.forgetCo co))) SCastMultMul)
stepFiniteIn _ _ _ _ (I.ECast I.ESize0 co) = Just (Stepped (ECastR ESize0 (RCoSub (I.forgetCo co))) SCastSize0)
stepFiniteIn _ _ _ _ (I.ECast (I.ESizeUp i) co) = Just (Stepped (ECastR (ESizeUp (I.forgetE i)) (RCoSub (I.forgetCo co))) SCastSizeUp)
stepFiniteIn _ _ _ _ (I.ECast (I.ESizeMax i j) co) = Just (Stepped (ECastR (ESizeMax (I.forgetE i) (I.forgetE j)) (RCoSub (I.forgetCo co))) SCastSizeMax)
stepFiniteIn _ _ _ _ (I.ECast (I.ESizeFin i) co) = Just (Stepped (ECastR (ESizeFin (I.forgetE i)) (RCoSub (I.forgetCo co))) SCastSizeFin)
stepFiniteIn _ _ _ _ (I.ECast I.ESizeInfty co) = Just (Stepped (ECastR ESizeInfty (RCoSub (I.forgetCo co))) SCastSizeInfty)
stepFiniteIn _ _ _ _ (I.ECast (I.ELit l) co) = Just (Stepped (ECastR (ELit l) (RCoSub (I.forgetCo co))) SCastLit)
stepFiniteIn _ _ _ _ (I.ECast (I.ESolo e) co) = Just (Stepped (ECastR (ESolo (I.forgetE e)) (RCoSub (I.forgetCo co))) SCastSolo)
stepFiniteIn _ _ _ _ (I.ECast (I.EUTuple rs ts es) co) = Just (Stepped (ECastR (EUTuple (I.forgetTys rs) (I.forgetTys ts) (I.forgetEs es)) (RCoSub (I.forgetCo co))) SCastUTuple)
stepFiniteIn _ _ _ _ (I.ECast (I.EUSum rs ts i e) co) = Just (Stepped (ECastR (EUSum (I.forgetTys rs) (I.forgetTys ts) i (I.forgetE e)) (RCoSub (I.forgetCo co))) SCastUSum)
stepFiniteIn _ _ _ _ (I.ECast (I.ELam tm mp a b) co) = Just (Stepped (ECastR (ELam tm (I.forgetTy mp) (I.forgetTy a) (I.forgetE b)) (RCoSub (I.forgetCo co))) (SCastLam LVLam))
stepFiniteIn _ _ _ _ (I.ECast (I.ELamR tm vis mp a b) co) = Just (Stepped (ECastR (ELamR tm vis (I.forgetTy mp) (I.forgetTy a) (I.forgetE b)) (RCoSub (I.forgetCo co))) (SCastLam LVLamR))
stepFiniteIn _ _ _ _ (I.ECast (I.ETLam tm k b) co) = Just (Stepped (ECastR (ETLam tm (I.forgetK k) (I.forgetE b)) (RCoSub (I.forgetCo co))) (SCastLam LVTLam))
stepFiniteIn _ _ _ _ (I.ECast (I.ECoLam t1 t2 b) co) = Just (Stepped (ECastR (ECoLam (I.forgetTy t1) (I.forgetTy t2) (I.forgetE b)) (RCoSub (I.forgetCo co))) (SCastLam LVCoLam))
stepFiniteIn _ _ _ _ (I.ECast (I.ECoLamR t1 t2 b) co) = Just (Stepped (ECastR (ECoLamR (I.forgetTy t1) (I.forgetTy t2) (I.forgetE b)) (RCoSub (I.forgetCo co))) (SCastLam LVCoLamR))
stepFiniteIn _ _ _ _ (I.ECast (I.ESizeOrdLam p b) co) = Just (Stepped (ECastR (ESizeOrdLam (I.forgetTy p) (I.forgetE b)) (RCoSub (I.forgetCo co))) (SCastLam LVSizeOrdLam))
stepFiniteIn _ _ _ _ (I.ECast (I.ESizeSubLam a b e) co) = Just (Stepped (ECastR (ESizeSubLam (I.forgetTy a) (I.forgetTy b) (I.forgetE e)) (RCoSub (I.forgetCo co))) (SCastLam LVSizeSubLam))
stepFiniteIn _ _ _ _ (I.ECast (I.EDelay s i f b) co) = Just (Stepped (ECastR (EDelay s (I.forgetTy i) (I.forgetTy f) (I.forgetE b)) (RCoSub (I.forgetCo co))) SCastDelay)
stepFiniteIn sig cr g wg (I.ECast e@(I.ECoerceSize v sc) co) = case (isTrue (isAtomSizeSub (I.forgetSizeSub sc)) Refl, valueFiniteIn sig cr g wg v) of
    (Just eq, Just vv) -> Just (Stepped (ECastR (ECoerceSize (I.forgetE v) (I.forgetSizeSub sc)) (RCoSub (I.forgetCo co))) (SCastCoerceSize eq vv))
    _ -> stepFiniteIn sig cr g wg e >>=? \(Stepped e' st) -> Just (Stepped (ECast e' (I.forgetCo co)) (SCastCong Refl st))
stepFiniteIn sig cr g wg (I.ECast e@(I.ECloseCo tgt v) co) =
    case (isCloseCoValDec (I.forgetCloseCoTarget tgt), valueFiniteIn sig cr (EType (kVal TSize) : g) (ExtendCtx (TypeEntry (wfKTyLifted KSize)) wg) v) of
        (Just iccv, Just vv) -> Just (Stepped (ECastR (ECloseCo (I.forgetCloseCoTarget tgt) (I.forgetE v)) (RCoSub (I.forgetCo co))) (SCastCloseCo iccv vv))
        _ -> stepFiniteIn sig cr g wg e >>=? \(Stepped e' st) -> Just (Stepped (ECast e' (I.forgetCo co)) (SCastCong Refl st))
stepFiniteIn sig cr g wg (I.ECast (I.EPack schema w payload) co) = case valueFiniteIn sig cr g wg payload of
    Just vp -> Just (Stepped (ECastR (EPack (I.forgetTy schema) (I.forgetTy w) (I.forgetE payload)) (RCoSub (I.forgetCo co))) (SCastPack vp))
    Nothing -> stepFiniteIn sig cr g wg payload >>=? \(Stepped e' st) -> Just (Stepped (ECast (EPack (I.forgetTy schema) (I.forgetTy w) e') (I.forgetCo co)) (SCastCong Refl (SPackCong st)))
stepFiniteIn sig cr g wg (I.ECast e@(I.ESubMult v sc) co) = case (isTrue (isAtomSubMult (I.forgetSubMultCo sc)) Refl, valueFiniteIn sig cr g wg v) of
    (Just eq, Just vv) -> Just (Stepped (ECastR (ESubMult (I.forgetE v) (I.forgetSubMultCo sc)) (RCoSub (I.forgetCo co))) (SCastSubMult eq vv))
    _ -> stepFiniteIn sig cr g wg e >>=? \(Stepped e' st) -> Just (Stepped (ECast e' (I.forgetCo co)) (SCastCong Refl st))
stepFiniteIn _ _ _ _ (I.ECast (I.ECast v c1) c2) =
    Just (Stepped (ECast (I.forgetE v) (CoTrans (I.forgetCo c1) (I.forgetCo c2))) SCastTrans)
stepFiniteIn _ _ _ _ (I.ECast (I.ECastR v rco) co) =
    Just (Stepped (ECastR (I.forgetE v) (RCoTrans (I.forgetRCo rco) (RCoSub (I.forgetCo co)))) SCastNomR)
stepFiniteIn sig cr g wg (I.ECast (I.ECon d j ts ord xs kos es) co) =
    scanFiniteFieldsIn sig cr g wg ord es >>=? \case
        AllReady ready ->
            coSynthFinite sig cr g wg co >>=? \(CoSynth _ u2 dc) ->
                pushFiniteIn sig cr d j (I.forgetTys ts) ord (I.forgetTys xs) (I.forgetRArgs kos) (I.forgetEs es) (I.forgetCo co) u2 dc (tConSpine u2) Refl ready
        NextField (Is fs) st -> Just (Stepped (ECast (ECon d j (I.forgetTys ts) ord (I.forgetTys xs) (I.forgetRArgs kos) fs) (I.forgetCo co)) (SCastCong Refl (SConField st)))
stepFiniteIn sig cr g wg (I.ECast e co) =
    isCastNot (I.forgetE e) >>=? \eq ->
        stepFiniteIn sig cr g wg e >>=? \(Stepped e' st) -> Just (Stepped (ECast e' (I.forgetCo co)) (SCastCong eq st))
stepFiniteIn sig cr g wg (I.ECastR (I.ECon d j ts ord xs kos es) rco) =
    scanFiniteFieldsIn sig cr g wg ord es >>=? \case
        AllReady ready ->
            rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth _ u2 dr) ->
                pushRFiniteIn d j ord (I.forgetTys xs) (I.forgetRArgs kos) (I.forgetEs es) (I.forgetRCo rco) u2 dr (tConSpine u2) Refl ready
        NextField (Is fs) st -> Just (Stepped (ECastR (ECon d j (I.forgetTys ts) ord (I.forgetTys xs) (I.forgetRArgs kos) fs) (I.forgetRCo rco)) (SCastRCong Refl (SConField st)))
stepFiniteIn _ _ _ _ (I.ECastR (I.ECast v c1) r2) =
    Just (Stepped (ECastR (I.forgetE v) (RCoTrans (RCoSub (I.forgetCo c1)) (I.forgetRCo r2))) SCastRNom)
stepFiniteIn _ _ _ _ (I.ECastR (I.ECastR v r1) r2) =
    Just (Stepped (ECastR (I.forgetE v) (RCoTrans (I.forgetRCo r1) (I.forgetRCo r2))) SCastRTrans)
stepFiniteIn sig cr g wg (I.ECastR e rco) =
    isCastNot (I.forgetE e) >>=? \eq ->
        stepFiniteIn sig cr g wg e >>=? \(Stepped e' st) -> Just (Stepped (ECastR e' (I.forgetRCo rco)) (SCastRCong eq st))
stepFiniteIn _ _ _ _ (I.ECaseMatch (I.EMatch Matchable) _ m _) = Just (Stepped (I.forgetE m) SCaseMatchM)
stepFiniteIn _ _ _ _ (I.ECaseMatch (I.EMatch Unmatchable) _ _ u) = Just (Stepped (I.forgetE u) SCaseMatchU)
stepFiniteIn _ _ _ _ (I.ECaseMatch (I.ECastR (I.EMatch Matchable) _) _ m _) = Just (Stepped (I.forgetE m) SCaseMatchCastM)
stepFiniteIn _ _ _ _ (I.ECaseMatch (I.ECastR (I.EMatch Unmatchable) _) _ _ u) = Just (Stepped (I.forgetE u) SCaseMatchCastU)
stepFiniteIn sig cr g wg (I.ECaseMatch e r m u) =
    stepFiniteIn sig cr g wg e >>=? \(Stepped e' st) -> Just (Stepped (ECaseMatch e' (I.forgetTy r) (I.forgetE m) (I.forgetE u)) (SCaseMatchScrut st))
stepFiniteIn _ _ _ _ (I.ECaseSolo (I.ESolo e) arm) = Just (Stepped (EApp (I.forgetE arm) (I.forgetE e)) SCaseSolo)
stepFiniteIn sig cr g wg (I.ECaseSolo (I.ECastR (I.ESolo e) rco) arm) =
    rcoSynthFinite sig cr g wg rco >>=? \case
        RCoSynth (TSolo _) (TSolo _) d ->
            Just (Stepped (EApp (I.forgetE arm) (ECastR (I.forgetE e) (RCoSoloField (I.forgetRCo rco)))) (SCaseSoloCast d))
        _ -> Nothing
stepFiniteIn sig cr g wg (I.ECaseSolo e arm) =
    stepFiniteIn sig cr g wg e >>=? \(Stepped e' st) -> Just (Stepped (ECaseSolo e' (I.forgetE arm)) (SCaseSoloScrut st))
stepFiniteIn _ _ _ _ (I.EIntAdd w (I.ELit (LInt a)) (I.ELit (LInt b))) =
    Just (Stepped (ELit (LInt (addMachineInt w a b))) SIntAddValues)
stepFiniteIn sig cr g wg (I.EIntAdd w (I.ELit (LInt a)) b) =
    observePrimitiveIn sig cr g wg b >>=? \(PrimitiveStepped b' s) ->
        Just (Stepped (EIntAdd w (ELit (LInt a)) b') (SIntAddRight s))
stepFiniteIn sig cr g wg (I.EIntAdd w a b) =
    observePrimitiveIn sig cr g wg a >>=? \(PrimitiveStepped a' s) ->
        Just (Stepped (EIntAdd w a' (I.forgetE b)) (SIntAddLeft s))
stepFiniteIn sig cr g wg (I.EPrimOp1 w op a) = case a of
    I.ELit l -> stepPurePrimOp1 w op l (evalPrimOp1Lit w op l) Refl
    _ ->
        observePrimitiveIn sig cr g wg a >>=? \(PrimitiveStepped a' s) ->
            Just (Stepped (EPrimOp1 w op a') (SPrimOp1Arg s))
stepFiniteIn sig cr g wg (I.EPrimOp2 w op a b) = case a of
    I.ELit l1 -> case b of
        I.ELit l2 -> stepPurePrimOp2 w op l1 l2 (evalPrimOp2Lit w op l1 l2) Refl
        _ ->
            observePrimitiveIn sig cr g wg b >>=? \(PrimitiveStepped b' s) ->
                Just (Stepped (EPrimOp2 w op (ELit l1) b') (SPrimOp2Right s))
    _ ->
        observePrimitiveIn sig cr g wg a >>=? \(PrimitiveStepped a' s) ->
            Just (Stepped (EPrimOp2 w op a' (I.forgetE b)) (SPrimOp2Left s))
stepFiniteIn _ _ _ _ (I.ECaseUTuple (I.EUTuple _ _ es) _ arm) =
    Just (Stepped (applyArgs (I.forgetE arm) (I.forgetEs es)) SCaseUTuple)
stepFiniteIn sig cr g wg (I.ECaseUTuple (I.ECastR (I.EUTuple rs1 ts1 es) rco) _ arm) =
    rcoSynthFinite sig cr g wg rco >>=? \case
        RCoSynth (TUnboxedTuple rs1' ts1') (TUnboxedTuple _ ts2) d ->
            eqTys (I.forgetTys rs1) rs1' >>=? \Refl ->
                eqTys (I.forgetTys ts1) ts1' >>=? \Refl ->
                    sameLenTysDec ts1' ts2 >>=? \slt ->
                        Just (Stepped (applyArgs (I.forgetE arm) (castUTupleElems Zero (I.forgetRCo rco) (I.forgetEs es))) (SCaseUTupleCast d slt))
        _ -> Nothing
stepFiniteIn sig cr g wg (I.ECaseUTuple e r arm) =
    stepFiniteIn sig cr g wg e >>=? \(Stepped e' st) -> Just (Stepped (ECaseUTuple e' (I.forgetTy r) (I.forgetE arm)) (SCaseUTupleScrut st))
stepFiniteIn _ _ _ _ (I.ECaseUSum (I.EUSum _ _ i v) _ arms) =
    lookupAt (I.forgetEs arms) i >>=? \(Found arm l) -> Just (Stepped (EApp arm (I.forgetE v)) (SCaseUSum l))
stepFiniteIn sig cr g wg (I.ECaseUSum (I.ECastR (I.EUSum rs1 ts1 i v) rco) _ arms) =
    rcoSynthFinite sig cr g wg rco >>=? \case
        RCoSynth (TUnboxedSum rs1' ts1') (TUnboxedSum _ _) d ->
            eqTys (I.forgetTys rs1) rs1' >>=? \Refl ->
                eqTys (I.forgetTys ts1) ts1' >>=? \Refl ->
                    lookupAt (I.forgetEs arms) i >>=? \(Found arm l) ->
                        Just (Stepped (EApp arm (ECastR (I.forgetE v) (RCoUSumElem i (I.forgetRCo rco)))) (SCaseUSumCast d l))
        _ -> Nothing
stepFiniteIn sig cr g wg (I.ECaseUSum e r arms) =
    stepFiniteIn sig cr g wg e >>=? \(Stepped e' st) -> Just (Stepped (ECaseUSum e' (I.forgetTy r) (I.forgetEs arms)) (SCaseUSumScrut st))
stepFiniteIn _ _ _ _ (I.ECaseLit (I.ELit l) _ keys alts def) =
    Just (Stepped (substE Zero (termRepl (ELit l)) (branchAt (findLit l keys) (I.forgetEs alts) (I.forgetE def))) SLitCase)
stepFiniteIn sig cr g wg (I.ECaseLit (I.ECastR (I.ELit l) rco) _ keys alts def) =
    rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth u1 u2 dr) ->
        eqTy u1 (TPrim (litType l)) >>=? \Refl ->
            eqTy u2 (TPrim (litType l)) >>=? \Refl ->
                Just (Stepped (substE Zero (termRepl (ELit l)) (branchAt (findLit l keys) (I.forgetEs alts) (I.forgetE def))) (SLitCaseCast dr))
stepFiniteIn sig cr g wg (I.ECaseLit e r keys alts def) =
    stepFiniteIn sig cr g wg e >>=? \(Stepped e' st) -> Just (Stepped (ECaseLit e' (I.forgetTy r) keys (I.forgetEs alts) (I.forgetE def)) (SCaseLitScrut st))
stepFiniteIn sig cr g wg (I.ECase q (I.ECon d i ts ord xs kos es) r alts) =
    scanFiniteFieldsIn sig cr g wg ord es >>=? \case
        AllReady ready -> lookupAt (I.forgetEs alts) i >>=? \(Found alt la) -> Just (Stepped (applyOrd ord alt (I.forgetTys xs) (I.forgetRArgs kos) (I.forgetEs es)) (SCase ready la))
        NextField (Is fs) st -> Just (Stepped (ECase (I.forgetTy q) (ECon d i (I.forgetTys ts) ord (I.forgetTys xs) (I.forgetRArgs kos) fs) (I.forgetTy r) (I.forgetEs alts)) (SCaseScrut (SConField st)))
stepFiniteIn sig cr g wg (I.ECase q e r alts) =
    stepFiniteIn sig cr g wg e >>=? \(Stepped e' st) -> Just (Stepped (ECase (I.forgetTy q) e' (I.forgetTy r) (I.forgetEs alts)) (SCaseScrut st))
stepFiniteIn sig cr g wg (I.ECaseR q i (I.ECon d j ts ord xs kos es) co r alts) =
    scanFiniteFieldsIn sig cr g wg ord es >>=? \case
        AllReady ready -> lookupAt (I.forgetEs alts) j >>=? \(Found alt la) -> Just (Stepped (ECoApp (applyOrd ord alt (I.forgetTys xs) (I.forgetRArgs kos) (I.forgetEs es)) (I.forgetCo co)) (SCaseR ready la))
        NextField (Is fs) st ->
            let e0 = ECon d j (I.forgetTys ts) ord (I.forgetTys xs) (I.forgetRArgs kos) (I.forgetEs es)
                e' = ECon d j (I.forgetTys ts) ord (I.forgetTys xs) (I.forgetRArgs kos) fs
             in Just (Stepped (ECaseR (I.forgetTy q) (I.forgetTy i) e' (CoTrans (I.forgetCo co) (CoStep e0 e')) (I.forgetTy r) (I.forgetEs alts)) (SCaseRScrut (SConField st)))
stepFiniteIn sig cr g wg (I.ECaseR q i e co r alts) =
    stepFiniteIn sig cr g wg e >>=? \(Stepped e' st) -> Just (Stepped (ECaseR (I.forgetTy q) (I.forgetTy i) e' (CoTrans (I.forgetCo co) (CoStep (I.forgetE e) e')) (I.forgetTy r) (I.forgetEs alts)) (SCaseRScrut st))
stepFiniteIn sig cr g wg (I.EPack schema w payload) =
    stepFiniteIn sig cr g wg payload >>=? \(Stepped e' st) -> Just (Stepped (EPack (I.forgetTy schema) (I.forgetTy w) e') (SPackCong st))
stepFiniteIn _ _ _ _ (I.EUnpack _ schema@(I.TExists _ k _) p _ body) =
    typeRetKindDec (I.forgetK k) >>=? \trk ->
        Just (Stepped (openPackBody (THidden (I.forgetE p)) (EPrivateField (I.forgetTy schema) (I.forgetE p) (I.forgetE p)) (I.forgetE body)) (SUnpack trk))
stepFiniteIn _ _ _ _ (I.EUnpack _ _ _ _ _) = Nothing
stepFiniteIn sig cr g wg (I.EPrivateField schema orig cur) = case cur of
    I.EPack _ w field -> case valueFiniteIn sig cr g wg field of
        Just v -> case schema of
            I.TExists _ k b ->
                typeRetKindDec (I.forgetK k) >>=? \trk ->
                    Just (Stepped (ECastR (I.forgetE field) (RCoReplay (instTy (I.forgetTy b) (I.forgetTy w)) (instTy (I.forgetTy b) (THidden (I.forgetE orig))) (I.forgetE orig) (I.forgetE cur))) (SSuspendPack trk v))
            _ -> Nothing
        Nothing -> stepFiniteIn sig cr g wg cur >>=? \(Stepped q st) -> Just (Stepped (EPrivateField (I.forgetTy schema) (I.forgetE orig) q) (SSuspendScrut st))
    I.ECastR (I.EPack source w field) gamma -> case valueFiniteIn sig cr g wg field of
        Just v -> case schema of
            I.TExists _ k b ->
                typeRetKindDec (I.forgetK k) >>=? \trk -> case source of
                    I.TExists f k1 b1 ->
                        sameKindTagDec (I.forgetK k1) (I.forgetK k) >>=? \tags ->
                            case pushedParts f (I.forgetK k1) (I.forgetTy b1) (I.forgetK k) (I.forgetTy b) (I.forgetTy w) (I.forgetE field) (I.forgetRCo gamma) of
                                Is2 w2 e2 -> Just (Stepped (ECastR e2 (RCoReplay (instTy (I.forgetTy b) w2) (instTy (I.forgetTy b) (THidden (I.forgetE orig))) (I.forgetE orig) (I.forgetE cur))) (SSuspendCast trk v tags))
                    _ -> Nothing
            _ -> Nothing
        Nothing -> stepFiniteIn sig cr g wg cur >>=? \(Stepped q st) -> Just (Stepped (EPrivateField (I.forgetTy schema) (I.forgetE orig) q) (SSuspendScrut st))
    _ -> stepFiniteIn sig cr g wg cur >>=? \(Stepped q st) -> Just (Stepped (EPrivateField (I.forgetTy schema) (I.forgetE orig) q) (SSuspendScrut st))
stepFiniteIn sig cr g wg (I.EObservedCase schema orig cur r arms) = case cur of
    I.EPack _ w e -> case valueFiniteIn sig cr g wg e of
        Just v -> Just (Stepped (ECase TMultMany (I.forgetE e) (I.forgetTy r) (openPackArms (I.forgetTy w) (EObservedField (I.forgetTy schema) (I.forgetE orig) (I.forgetE cur)) (I.forgetEs arms))) (SObservedPack v))
        Nothing -> stepFiniteIn sig cr g wg cur >>=? \(Stepped q st) -> Just (Stepped (EObservedCase (I.forgetTy schema) (I.forgetE orig) q (I.forgetTy r) (I.forgetEs arms)) (SObservedScrut st))
    I.ECastR (I.EPack source w e) gamma -> case valueFiniteIn sig cr g wg e of
        Just v -> case schema of
            I.TExists _ k2 b2 -> case source of
                I.TExists f k1 b1 ->
                    sameKindTagDec (I.forgetK k1) (I.forgetK k2) >>=? \tags ->
                        case pushedParts f (I.forgetK k1) (I.forgetTy b1) (I.forgetK k2) (I.forgetTy b2) (I.forgetTy w) (I.forgetE e) (I.forgetRCo gamma) of
                            Is2 w2 e2 -> Just (Stepped (ECase TMultMany e2 (I.forgetTy r) (openPackArms w2 (EObservedField (I.forgetTy schema) (I.forgetE orig) (I.forgetE cur)) (I.forgetEs arms))) (SObservedCast v tags))
                _ -> Nothing
            _ -> Nothing
        Nothing -> stepFiniteIn sig cr g wg cur >>=? \(Stepped q st) -> Just (Stepped (EObservedCase (I.forgetTy schema) (I.forgetE orig) q (I.forgetTy r) (I.forgetEs arms)) (SObservedScrut st))
    _ -> stepFiniteIn sig cr g wg cur >>=? \(Stepped q st) -> Just (Stepped (EObservedCase (I.forgetTy schema) (I.forgetE orig) q (I.forgetTy r) (I.forgetEs arms)) (SObservedScrut st))
stepFiniteIn sig cr g wg (I.EObservedField schema cur end) = case cur of
    I.EPack _ _ e -> case valueFiniteIn sig cr g wg e of
        Just v -> Just (Stepped (I.forgetE e) (SObservedFieldPack v))
        Nothing -> stepFiniteIn sig cr g wg cur >>=? \(Stepped q st) -> Just (Stepped (EObservedField (I.forgetTy schema) q (I.forgetE end)) (SObservedFieldScrut st))
    I.ECastR (I.EPack source w e) gamma -> case valueFiniteIn sig cr g wg e of
        Just v -> case schema of
            I.TExists _ k2 b2 -> case source of
                I.TExists f k1 b1 ->
                    sameKindTagDec (I.forgetK k1) (I.forgetK k2) >>=? \tags ->
                        case pushedParts f (I.forgetK k1) (I.forgetTy b1) (I.forgetK k2) (I.forgetTy b2) (I.forgetTy w) (I.forgetE e) (I.forgetRCo gamma) of
                            Is2 _ e2 -> Just (Stepped e2 (SObservedFieldCast v tags))
                _ -> Nothing
            _ -> Nothing
        Nothing -> stepFiniteIn sig cr g wg cur >>=? \(Stepped q st) -> Just (Stepped (EObservedField (I.forgetTy schema) q (I.forgetE end)) (SObservedFieldScrut st))
    _ -> stepFiniteIn sig cr g wg cur >>=? \(Stepped q st) -> Just (Stepped (EObservedField (I.forgetTy schema) q (I.forgetE end)) (SObservedFieldScrut st))
stepFiniteIn sig cr g wg (I.EUnpackNested schema p r arms) = case p of
    I.EPack _ w e -> case valueFiniteIn sig cr g wg e of
        Just v -> case schema of
            I.TExists _ _ inner -> Just (Stepped (EUnpackCase (instTy (I.forgetTy inner) (I.forgetTy w)) (I.forgetE e) (I.forgetTy r) (substEs (Succ Zero) (shiftRepl Zero (typeRepl (I.forgetTy w))) (I.forgetEs arms))) (SNestedPack v))
            _ -> Nothing
        Nothing -> stepFiniteIn sig cr g wg p >>=? \(Stepped p' st) -> Just (Stepped (EUnpackNested (I.forgetTy schema) p' (I.forgetTy r) (I.forgetEs arms)) (SNestedScrut st))
    I.ECastR (I.EPack source w e) co -> case valueFiniteIn sig cr g wg e of
        Just v -> case schema of
            I.TExists _ k2 b2 -> case source of
                I.TExists f k1 b1 ->
                    sameKindTagDec (I.forgetK k1) (I.forgetK k2) >>=? \tags ->
                        case pushedParts f (I.forgetK k1) (I.forgetTy b1) (I.forgetK k2) (I.forgetTy b2) (I.forgetTy w) (I.forgetE e) (I.forgetRCo co) of
                            Is2 w2 e2 -> Just (Stepped (EUnpackCase (instTy (I.forgetTy b2) w2) e2 (I.forgetTy r) (substEs (Succ Zero) (shiftRepl Zero (typeRepl w2)) (I.forgetEs arms))) (SNestedCast v tags))
                _ -> Nothing
            _ -> Nothing
        Nothing -> stepFiniteIn sig cr g wg p >>=? \(Stepped p' st) -> Just (Stepped (EUnpackNested (I.forgetTy schema) p' (I.forgetTy r) (I.forgetEs arms)) (SNestedScrut st))
    _ -> stepFiniteIn sig cr g wg p >>=? \(Stepped p' st) -> Just (Stepped (EUnpackNested (I.forgetTy schema) p' (I.forgetTy r) (I.forgetEs arms)) (SNestedScrut st))
stepFiniteIn sig cr g wg (I.EUnpackCase schema p r arms) = case p of
    I.EPack _ w e -> case valueFiniteIn sig cr g wg e of
        Just v -> Just (Stepped (ECase TMultMany (I.forgetE e) (I.forgetTy r) (substEs Zero (typeRepl (I.forgetTy w)) (I.forgetEs arms))) (SOpenCasePack v))
        Nothing -> stepFiniteIn sig cr g wg p >>=? \(Stepped p' st) -> Just (Stepped (EUnpackCase (I.forgetTy schema) p' (I.forgetTy r) (I.forgetEs arms)) (SOpenCaseScrut st))
    I.ECastR (I.EPack source w e) co -> case valueFiniteIn sig cr g wg e of
        Just v -> case schema of
            I.TExists _ k2 b2 -> case source of
                I.TExists f k1 b1 ->
                    sameKindTagDec (I.forgetK k1) (I.forgetK k2) >>=? \tags ->
                        case pushedParts f (I.forgetK k1) (I.forgetTy b1) (I.forgetK k2) (I.forgetTy b2) (I.forgetTy w) (I.forgetE e) (I.forgetRCo co) of
                            Is2 w2 e2 -> Just (Stepped (ECase TMultMany e2 (I.forgetTy r) (substEs Zero (typeRepl w2) (I.forgetEs arms))) (SOpenCaseCast v tags))
                _ -> Nothing
            _ -> Nothing
        Nothing -> stepFiniteIn sig cr g wg p >>=? \(Stepped p' st) -> Just (Stepped (EUnpackCase (I.forgetTy schema) p' (I.forgetTy r) (I.forgetEs arms)) (SOpenCaseScrut st))
    _ -> stepFiniteIn sig cr g wg p >>=? \(Stepped p' st) -> Just (Stepped (EUnpackCase (I.forgetTy schema) p' (I.forgetTy r) (I.forgetEs arms)) (SOpenCaseScrut st))
stepFiniteIn _ _ _ _ (I.EUnpackPack _ _ w payload body) = Just (Stepped (openPackBody (I.forgetTy w) (I.forgetE payload) (I.forgetE body)) SUnpackPack)
stepFiniteIn _ _ _ _ (I.ELet _ _ e b) = Just (Stepped (substE Zero (termRepl (I.forgetE e)) (I.forgetE b)) SLet)
stepFiniteIn _ _ _ _ (I.EFix a e) = Just (Stepped (substE Zero (termRepl (EFix (I.forgetTy a) (I.forgetE e))) (I.forgetE e)) SFix)
stepFiniteIn _ _ _ _ (I.EVar _) = Nothing
stepFiniteIn _ _ _ _ (I.ELam _ _ _ _) = Nothing
stepFiniteIn _ _ _ _ (I.ELamR _ _ _ _ _) = Nothing
stepFiniteIn _ _ _ _ (I.ETLam _ _ _) = Nothing
stepFiniteIn _ _ _ _ (I.ECoLam _ _ _) = Nothing
stepFiniteIn _ _ _ _ (I.ECoLamR _ _ _) = Nothing
stepFiniteIn sig cr g wg (I.ECon d i ts ord xs kos es) =
    scanFiniteFieldsIn sig cr g wg ord es >>=? \case
        AllReady _ -> Nothing
        NextField (Is fs) st -> Just (Stepped (ECon d i (I.forgetTys ts) ord (I.forgetTys xs) (I.forgetRArgs kos) fs) (SConField st))
stepFiniteIn _ _ _ _ (I.ETy _) = Nothing
stepFiniteIn _ _ _ _ (I.EAbsurd _ _) = Nothing
stepFiniteIn _ _ _ _ (I.ESizeOrdLam _ _) = Nothing
stepFiniteIn _ _ _ _ (I.ESizeSubLam _ _ _) = Nothing
stepFiniteIn _ _ _ _ (I.ESizeOrdApp (I.ESizeOrdLam _ b) ev) = Just (Stepped (substE Zero (sizeOrdRepl (I.forgetSizeOrd ev)) (I.forgetE b)) SSizeOrdBeta)
stepFiniteIn sig cr g wg (I.ESizeOrdApp (I.ECastR (I.ESizeOrdLam (I.TSizeLt s i1 j1) b) rco) ev) =
    rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth u1 u2 dr) -> case u1 of
        TSizeArr (TSizeLt s1 i1' j1') _ -> case u2 of
            TSizeArr (TSizeLt s2 _ _) _ ->
                eqSizeSort s s1 >>=? \Refl ->
                    eqSizeSort s s2 >>=? \Refl ->
                        eqTy (I.forgetTy i1) i1' >>=? \Refl ->
                            eqTy (I.forgetTy j1) j1' >>=? \Refl ->
                                Just (Stepped (ECastR (ESizeOrdApp (ESizeOrdLam (TSizeLt s (I.forgetTy i1) (I.forgetTy j1)) (I.forgetE b)) (SOrdCast (I.forgetSizeOrd ev) (CoSizeOrdL (CoSym (CoSizeArrDom (I.forgetRCo rco)))) (CoSizeOrdR (CoSym (CoSizeArrDom (I.forgetRCo rco)))))) (RCoSizeArrCod (I.forgetRCo rco))) (SPushRSizeOrdAppLt dr))
            _ -> Nothing
        _ -> Nothing
stepFiniteIn sig cr g wg (I.ESizeOrdApp (I.ECastR (I.ESizeOrdLam (I.TSizeLe s i1 j1) b) rco) ev) =
    rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth u1 u2 dr) -> case u1 of
        TSizeArr (TSizeLe s1 i1' j1') _ -> case u2 of
            TSizeArr (TSizeLe s2 _ _) _ ->
                eqSizeSort s s1 >>=? \Refl ->
                    eqSizeSort s s2 >>=? \Refl ->
                        eqTy (I.forgetTy i1) i1' >>=? \Refl ->
                            eqTy (I.forgetTy j1) j1' >>=? \Refl ->
                                Just (Stepped (ECastR (ESizeOrdApp (ESizeOrdLam (TSizeLe s (I.forgetTy i1) (I.forgetTy j1)) (I.forgetE b)) (SOrdCast (I.forgetSizeOrd ev) (CoSizeOrdL (CoSym (CoSizeArrDom (I.forgetRCo rco)))) (CoSizeOrdR (CoSym (CoSizeArrDom (I.forgetRCo rco)))))) (RCoSizeArrCod (I.forgetRCo rco))) (SPushRSizeOrdAppLe dr))
            _ -> Nothing
        _ -> Nothing
stepFiniteIn sig cr g wg (I.ESizeOrdApp f ev) =
    stepFiniteIn sig cr g wg f >>=? \(Stepped f' st) -> Just (Stepped (ESizeOrdApp f' (I.forgetSizeOrd ev)) (SSizeOrdAppL st))
stepFiniteIn _ _ _ _ (I.ESizeSubApp (I.ESizeSubLam _ _ b) sc) = Just (Stepped (substE Zero (sizeSubRepl (I.forgetSizeSub sc)) (I.forgetE b)) SSizeSubBeta)
stepFiniteIn sig cr g wg (I.ESizeSubApp (I.ECastR (I.ESizeSubLam a1 b1 e) rco) sc) =
    rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth u1 u2 dr) -> case u1 of
        TSizeArr (TSizeSub a1' b1') _ -> case u2 of
            TSizeArr (TSizeSub _ _) _ ->
                eqTy (I.forgetTy a1) a1' >>=? \Refl ->
                    eqTy (I.forgetTy b1) b1' >>=? \Refl ->
                        Just (Stepped (ECastR (ESizeSubApp (ESizeSubLam (I.forgetTy a1) (I.forgetTy b1) (I.forgetE e)) (SubCast (I.forgetSizeSub sc) (CoSym (CoSizeArrDom (I.forgetRCo rco))))) (RCoSizeArrCod (I.forgetRCo rco))) (SPushRSizeSubApp dr))
            _ -> Nothing
        _ -> Nothing
stepFiniteIn sig cr g wg (I.ESizeSubApp f sc) =
    stepFiniteIn sig cr g wg f >>=? \(Stepped f' st) -> Just (Stepped (ESizeSubApp f' (I.forgetSizeSub sc)) (SSizeSubAppL st))
stepFiniteIn _ _ _ _ (I.EDelay _ _ _ _) = Nothing
stepFiniteIn _ _ _ _ (I.EForce j ev (I.EDelay _ _ _ body)) = Just (Stepped (ESizeOrdApp (ETApp (I.forgetE body) (I.forgetTy j)) (I.forgetSizeOrd ev)) SForceBeta)
stepFiniteIn sig cr g wg (I.EForce j ev d@(I.ECoerceSize v (I.SubDelay s _ _ _ _ le pw))) = case valueFiniteIn sig cr g wg v of
    Just vv -> Just (Stepped (ECoerceSize (EForce (I.forgetTy j) (SOrdTransLtLe s (I.forgetSizeOrd ev) (I.forgetSizeOrd le)) (I.forgetE v)) (instSizeSubDelay (I.forgetSizeSub pw) (I.forgetTy j) (I.forgetSizeOrd ev))) (SForceSubDelay vv))
    Nothing -> stepFiniteIn sig cr g wg d >>=? \(Stepped d' st) -> Just (Stepped (EForce (I.forgetTy j) (I.forgetSizeOrd ev) d') (SForceCong st))
stepFiniteIn sig cr g wg (I.EForce j ev d@(I.ECloseCo (I.CCTDelay _ _) v)) =
    case valueFiniteIn sig cr (EType (kVal TSize) : g) (ExtendCtx (TypeEntry (wfKTyLifted KSize)) wg) v of
        Just vv -> Just (Stepped (EForce (I.forgetTy j) (SOrdFinLt (SOrdUpLt (I.forgetTy j))) (substE Zero (typeRepl (TSizeUp (I.forgetTy j))) (I.forgetE v))) (SForceCloseCo vv))
        Nothing -> stepFiniteIn sig cr g wg d >>=? \(Stepped d' st) -> Just (Stepped (EForce (I.forgetTy j) (I.forgetSizeOrd ev) d') (SForceCong st))
stepFiniteIn sig cr g wg (I.EForce j ev d@(I.ECastR v rco)) = case delayValueFiniteIn sig cr g wg v of
    Just dv ->
        rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth u1 u2 dr) -> case u1 of
            TDelayed s1 _ _ _ -> case u2 of
                TDelayed s2 _ _ _ ->
                    eqSizeSort s1 s2 >>=? \Refl ->
                        Just (Stepped (ECastR (EForce (I.forgetTy j) (SOrdCast (I.forgetSizeOrd ev) (CoRefl (I.forgetTy j)) (CoSym (CoDelayedSize (I.forgetRCo rco)))) (I.forgetE v)) (RCoApp (RCoSub (CoDelayedFn (I.forgetRCo rco))) (CoRefl (I.forgetTy j)))) (SPushRForce dv dr))
                _ -> Nothing
            _ -> Nothing
    Nothing -> stepFiniteIn sig cr g wg d >>=? \(Stepped d' st) -> Just (Stepped (EForce (I.forgetTy j) (I.forgetSizeOrd ev) d') (SForceCong st))
stepFiniteIn sig cr g wg (I.EForce j ev d) =
    stepFiniteIn sig cr g wg d >>=? \(Stepped d' st) -> Just (Stepped (EForce (I.forgetTy j) (I.forgetSizeOrd ev) d') (SForceCong st))
stepFiniteIn sig cr g wg (I.ECoerceSize e sc) = case sc of
    I.SubRefl _ -> Just (Stepped (I.forgetE e) SCoerceSizeRefl)
    I.SubTrans s1 s2 -> Just (Stepped (ECoerceSize (ECoerceSize (I.forgetE e) (I.forgetSizeSub s1)) (I.forgetSizeSub s2)) SCoerceSizeTrans)
    I.SubCast sc0 co -> Just (Stepped (ECast (ECoerceSize (ECast (I.forgetE e) (CoSym (CoSizeSubL (I.forgetCo co)))) (I.forgetSizeSub sc0)) (CoSizeSubR (I.forgetCo co))) SCoerceSizeCast)
    I.SubFun _ _ _ _ _ -> stepFiniteIn sig cr g wg e >>=? \(Stepped e' st) -> Just (Stepped (ECoerceSize e' (I.forgetSizeSub sc)) (SCoerceSizeCong Refl st))
    I.SubDelay _ _ _ _ _ _ _ -> stepFiniteIn sig cr g wg e >>=? \(Stepped e' st) -> Just (Stepped (ECoerceSize e' (I.forgetSizeSub sc)) (SCoerceSizeCong Refl st))
    I.SubCov _ d' pre post i j ev -> case e of
        I.ECon d c ts ord xs kos es ->
            scanFiniteFieldsIn sig cr g wg ord es >>=? \case
                AllReady ready ->
                    bindDecMaybe (decEqNat d d') $ \Refl ->
                        eqTys (I.forgetTys ts) (appendTys (I.forgetTys pre) (I.forgetTy i : I.forgetTys post)) >>=? \Refl ->
                            lookupAt sig d >>=? \case
                                Found (MkDecl _ cs) ld ->
                                    lookupAt cs c >>=? \(Found (MkCon slots) lc) ->
                                        eqTags ord (slotOrder slots) >>=? \Refl ->
                                            Just
                                                ( Stepped
                                                    ( ECon
                                                        d
                                                        c
                                                        (appendTys (I.forgetTys pre) (I.forgetTy j : I.forgetTys post))
                                                        (slotOrder slots)
                                                        (I.forgetTys xs)
                                                        (pushSizeSubKos VarCov (lenTys (I.forgetTys post)) (tyArgs (revTys (appendTys (I.forgetTys pre) (I.forgetTy i : I.forgetTys post)))) (tyArgs (revTys (appendTys (I.forgetTys pre) (I.forgetTy j : I.forgetTys post)))) (I.forgetSizeOrd ev) slots (I.forgetTys xs) (I.forgetRArgs kos) (I.forgetEs es))
                                                        (pushSizeSubEs sig VarCov (lenTys (I.forgetTys post)) (tyArgs (revTys (appendTys (I.forgetTys pre) (I.forgetTy i : I.forgetTys post)))) (tyArgs (revTys (appendTys (I.forgetTys pre) (I.forgetTy j : I.forgetTys post)))) (I.forgetSizeOrd ev) slots (I.forgetTys xs) (I.forgetRArgs kos) (I.forgetEs es))
                                                    )
                                                    (SCoerceSizeConCov ready ld lc)
                                                )
                                _ -> Nothing
                NextField (Is fs) st -> Just (Stepped (ECoerceSize (ECon d c (I.forgetTys ts) ord (I.forgetTys xs) (I.forgetRArgs kos) fs) (I.forgetSizeSub sc)) (SCoerceSizeCong Refl (SConField st)))
        _ -> stepFiniteIn sig cr g wg e >>=? \(Stepped e' st) -> Just (Stepped (ECoerceSize e' (I.forgetSizeSub sc)) (SCoerceSizeCong Refl st))
    I.SubContra _ d' pre post i j ev -> case e of
        I.ECon d c ts ord xs kos es ->
            scanFiniteFieldsIn sig cr g wg ord es >>=? \case
                AllReady ready ->
                    bindDecMaybe (decEqNat d d') $ \Refl ->
                        eqTys (I.forgetTys ts) (appendTys (I.forgetTys pre) (I.forgetTy i : I.forgetTys post)) >>=? \Refl ->
                            lookupAt sig d >>=? \case
                                Found (MkCoDecl _ cs) ld ->
                                    lookupAt cs c >>=? \(Found (MkCon slots) lc) ->
                                        eqTags ord (slotOrder slots) >>=? \Refl ->
                                            Just
                                                ( Stepped
                                                    ( ECon
                                                        d
                                                        c
                                                        (appendTys (I.forgetTys pre) (I.forgetTy j : I.forgetTys post))
                                                        (slotOrder slots)
                                                        (I.forgetTys xs)
                                                        (pushSizeSubKos VarContra (lenTys (I.forgetTys post)) (tyArgs (revTys (appendTys (I.forgetTys pre) (I.forgetTy i : I.forgetTys post)))) (tyArgs (revTys (appendTys (I.forgetTys pre) (I.forgetTy j : I.forgetTys post)))) (I.forgetSizeOrd ev) slots (I.forgetTys xs) (I.forgetRArgs kos) (I.forgetEs es))
                                                        (pushSizeSubEs sig VarContra (lenTys (I.forgetTys post)) (tyArgs (revTys (appendTys (I.forgetTys pre) (I.forgetTy i : I.forgetTys post)))) (tyArgs (revTys (appendTys (I.forgetTys pre) (I.forgetTy j : I.forgetTys post)))) (I.forgetSizeOrd ev) slots (I.forgetTys xs) (I.forgetRArgs kos) (I.forgetEs es))
                                                    )
                                                    (SCoerceSizeConContra ready ld lc)
                                                )
                                _ -> Nothing
                NextField (Is fs) st -> Just (Stepped (ECoerceSize (ECon d c (I.forgetTys ts) ord (I.forgetTys xs) (I.forgetRArgs kos) fs) (I.forgetSizeSub sc)) (SCoerceSizeCong Refl (SConField st)))
        _ -> stepFiniteIn sig cr g wg e >>=? \(Stepped e' st) -> Just (Stepped (ECoerceSize e' (I.forgetSizeSub sc)) (SCoerceSizeCong Refl st))
    I.SSubVar _ -> Nothing
stepFiniteIn sig cr g wg (I.ECloseCo tgt body) =
    let g1 = EType (kVal TSize) : g
        wg1 = ExtendCtx (TypeEntry (wfKTyLifted KSize)) wg
     in case tgt of
            I.CCTCon d pre post plans -> case body of
                I.ECon d' c args ord xs kos es ->
                    scanFiniteFieldsIn sig cr g1 wg1 ord es >>=? \case
                        AllReady ready ->
                            bindDecMaybe (decEqNat d d') $ \Refl ->
                                lookupAt (I.forgetCloseCoPlans plans) c >>=? \(Found plan lp) ->
                                    isTrue (planMatchesArgs plan ord (I.forgetTys xs) (I.forgetRArgs kos) (I.forgetEs es)) Refl >>=? \pm ->
                                        Just
                                            ( Stepped
                                                (ECon d c (appendTys (I.forgetTys pre) (TSizeInfty : I.forgetTys post)) ord (pushCloseCoXs plan ord (I.forgetTys xs)) (pushCloseCoKos plan ord (I.forgetRArgs kos)) (pushCloseCoEs plan ord (I.forgetEs es)))
                                                (SCloseCoCon ready lp pm)
                                            )
                        NextField (Is fs) st ->
                            Just (Stepped (ECloseCo (I.forgetCloseCoTarget tgt) (ECon d' c (I.forgetTys args) ord (I.forgetTys xs) (I.forgetRArgs kos) fs)) (SCloseCoCong (SConField st)))
                _ -> stepFiniteIn sig cr g1 wg1 body >>=? \(Stepped body' st) -> Just (Stepped (ECloseCo (I.forgetCloseCoTarget tgt) body') (SCloseCoCong st))
            _ -> stepFiniteIn sig cr g1 wg1 body >>=? \(Stepped body' st) -> Just (Stepped (ECloseCo (I.forgetCloseCoTarget tgt) body') (SCloseCoCong st))

-- | Recognize a 'DelayValue' in a validated context @g@.
delayValueFiniteIn ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (v :: I.Expr (LocalScope g)) ->
    Maybe (DelayValue sig g (I.forgetE v))
delayValueFiniteIn _ _ _ _ (I.EDelay _ _ _ _) = Just DVDelay
delayValueFiniteIn sig cr g wg (I.ECoerceSize v (I.SubDelay _ _ _ _ _ _ _)) = DVCoerceDelay <$> valueFiniteIn sig cr g wg v
delayValueFiniteIn sig cr g wg (I.ECloseCo (I.CCTDelay _ _) v) =
    DVCloseCoDelay <$> valueFiniteIn sig cr (EType (kVal TSize) : g) (ExtendCtx (TypeEntry (wfKTyLifted KSize)) wg) v
delayValueFiniteIn _ _ _ _ _ = Nothing

-- | Apply a checked function to an argument without tracking runtime sort.
callArgumentApp :: foreach (e :: Expr) -> SynthM m sig g f -> SynthM m sig g e -> Maybe (SynthM m sig g (EApp f e))
callArgumentApp _ (SynthM (TArr _ _ _ _ _ a b) f) (SynthM t x) = eqTy a t >>=? \Refl -> Just (SynthM b (TyApp f x))
callArgumentApp e (SynthM (TPi _ _ _ a b) f) (SynthM t x) = eqTy a t >>=? \Refl -> Just (SynthM (instTm b e) (TyAppR f x))
callArgumentApp _ _ _ = Nothing

-- | Check a list of runtime-rep coercions on one side.
nominalRepTys ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (cs :: List (I.Co (LocalScope g))) (as :: List Ty) (bs :: List Ty) (rs :: List Ty) ->
    CoArgs sig g (I.forgetCos cs) as bs ->
    End as bs rs ->
    Maybe (KRepTys sig g rs)
nominalRepTys _ _ _ _ [] [] [] _ CoArgsNil LeftEnd = Just KRepTysNil
nominalRepTys _ _ _ _ [] [] [] _ CoArgsNil RightEnd = Just KRepTysNil
nominalRepTys sig cr g wg (c : cs) (a : as) (b : bs) _ (CoArgsCons d ds) LeftEnd =
    nominalAt sig cr g wg c a (kVal TRuntimeRep) d LeftEnd >>=? \kr ->
        nominalRepTys sig cr g wg cs as bs as ds LeftEnd >>=? \rest -> Just (KRepTysCons kr rest)
nominalRepTys sig cr g wg (c : cs) (a : as) (b : bs) _ (CoArgsCons d ds) RightEnd =
    nominalAt sig cr g wg c b (kVal TRuntimeRep) d RightEnd >>=? \kr ->
        nominalRepTys sig cr g wg cs as bs bs ds RightEnd >>=? \rest -> Just (KRepTysCons kr rest)
nominalRepTys _ _ _ _ _ _ _ _ _ _ = Nothing

-- | Check element-type coercions for an unboxed tuple or sum against checked representations on one side.
nominalUTupleTys ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (rs :: List Ty) ->
    KRepTys sig g rs ->
    foreach (cts :: List (I.Co (LocalScope g))) (ts1 :: List Ty) (ts2 :: List Ty) (ts :: List Ty) ->
    CoArgs sig g (I.forgetCos cts) ts1 ts2 ->
    End ts1 ts2 ts ->
    Maybe (KUTupleTys sig g rs ts)
nominalUTupleTys _ _ _ _ [] KRepTysNil [] [] [] _ CoArgsNil LeftEnd = Just KUTupleTysNil
nominalUTupleTys _ _ _ _ [] KRepTysNil [] [] [] _ CoArgsNil RightEnd = Just KUTupleTysNil
nominalUTupleTys sig cr g wg (r : rs) (KRepTysCons kr krs) (ct0 : cts) (t1 : ts1) (t2 : ts2) _ (CoArgsCons dt dts) LeftEnd =
    nominalAt sig cr g wg ct0 t1 (KTy KClassSort (TTypeHead SortType r)) dt LeftEnd >>=? \kt ->
        nominalUTupleTys sig cr g wg rs krs cts ts1 ts2 ts1 dts LeftEnd >>=? \rest ->
            Just (KUTupleTysCons kr kt rest)
nominalUTupleTys sig cr g wg (r : rs) (KRepTysCons kr krs) (ct0 : cts) (t1 : ts1) (t2 : ts2) _ (CoArgsCons dt dts) RightEnd =
    nominalAt sig cr g wg ct0 t2 (KTy KClassSort (TTypeHead SortType r)) dt RightEnd >>=? \kt ->
        nominalUTupleTys sig cr g wg rs krs cts ts1 ts2 ts2 dts RightEnd >>=? \rest ->
            Just (KUTupleTysCons kr kt rest)
nominalUTupleTys _ _ _ _ _ _ _ _ _ _ _ _ = Nothing

-- | A coercion with its two types.
data CoSynth (sig :: Sig) (g :: List Entry) (co :: Co) where
    CoSynth :: foreach (t1 :: Ty) (t2 :: Ty) -> CoHas sig g co t1 t2 -> CoSynth sig g co

-- | Synthesize the two types of a coercion.
coSynth :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) (co :: Co) -> Maybe (CoSynth sig g co)
coSynth sig roles g co = let cr = prepareRoles sig roles in validatedContext sig cr g >>=? \wg -> coSynthWithContext sig cr g wg co

coSynthWithContext :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (co :: Co) -> Maybe (CoSynth sig g co)
coSynthWithContext sig cr g wg co =
    I.elaborateCo (lenCtx g) (lenCtx g) co >>=? \(I.ImageCo (Is scoped) Refl) ->
        coSynthFinite sig cr g wg scoped

{- Note [Reuse the fixed-point argument]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The step from @fix self. w self@ puts the original fixed point in
the argument of the resulting application. The checked application
already contains its typing proof. 'checkFiniteWithRuntime' checks
an 'EFix' argument by synthesis in the same mode and context.
Only reuse the argument after the step and the complete reduct match.
'TyFix' determines the source type. Keep the comparison of this type
with the result type. 'CStep' still stores both derivations.
-}

-- | Recover the source typing from the reduct of a fixed-point application.
fixArgument :: HasTypeM m sig g (EApp f (EFix a body)) b -> HasTypeM m sig g (EFix a body) a
fixArgument (TyApp _ d@TyFix{}) = d
fixArgument (TyAppR _ d@TyFix{}) = d

-- | Check scope-indexed nominal coercion syntax.
coSynthFinite :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (co :: I.Co (LocalScope g)) -> Maybe (CoSynth sig g (I.forgetCo co))
coSynthFinite sig cr g wg (I.CoRefl t) = synthFiniteKind sig cr g wg t >>=? \(SynthKind _ h) -> Just (CoSynth (I.forgetTy t) (I.forgetTy t) (CRefl h))
coSynthFinite sig cr g wg (I.CoSym co) = coSynthFinite sig cr g wg co >>=? \(CoSynth t1 t2 k) -> Just (CoSynth t2 t1 (CSym k))
coSynthFinite sig cr g wg (I.CoTrans co1 co2) =
    bindMaybeDep2
        (coSynthFinite sig cr g wg co1)
        (coSynthFinite sig cr g wg co2)
        (\(CoSynth t1 t2 k1) (CoSynth u1 u2 k2) -> eqTy t2 u1 >>=? \Refl -> Just (CoSynth t1 u2 (CTrans k1 k2)))
coSynthFinite _ _ g wg (I.CoVar x) =
    case lookupFinite g x of
        FoundEntry en l ->
            case en of
                ECoer t1 t2 -> Just (CoSynth t1 t2 (CVar l))
                ECoerR _ _ -> Nothing
                EType _ -> Nothing
                ETerm _ -> Nothing
                ERet _ -> Nothing
                ETypeR _ -> Nothing
                ESizeOrd _ -> Nothing
                ESizeSub _ _ -> Nothing
coSynthFinite sig cr g wg (I.CoFamily f i ts actual) =
    lookupDecl sig cr f >>=? \(Found decl l) -> case decl of
        MkFamilyDecl _ mode rawRules ->
            let rules = executableRules mode rawRules
             in lookupAt rules i >>=? \(Found rule li) -> case rule of
                    MkFamilyRule binds ps rhs ->
                        checkFiniteKArgs (checksForTypes sig cr g wg ts) binds [] >>=? \ka ->
                            case IP.reverseArguments ts of
                                I.ImageTys (Is env) Refl -> case IP.instantiateTys Zero IP.Root env (patternArgs Zero ps) of
                                    I.ImageTys (Is lhs) Refl ->
                                        selectAt rules i (eraseTys (I.forgetTys lhs)) (eraseTys (I.forgetTys env)) li >>=? \chosen ->
                                            eqTys (I.forgetTys actual) (I.forgetTys lhs) >>=? \Refl ->
                                                case IP.instantiateTy Zero IP.Root env rhs of
                                                    I.ImageTy (Is t) Refl -> Just (CoSynth (TFam f (I.forgetTys lhs)) (I.forgetTy t) (CFamily l li ka chosen))
        MkIdxFamilyDecl _ _ mode rawRules ->
            let rules = executableRules mode rawRules
             in lookupAt rules i >>=? \(Found rule li) -> case rule of
                    MkFamilyRule binds ps rhs ->
                        checkFiniteKArgs (checksForTypes sig cr g wg ts) binds [] >>=? \ka ->
                            case IP.reverseArguments ts of
                                I.ImageTys (Is env) Refl -> case IP.instantiateTys Zero IP.Root env (patternArgs Zero ps) of
                                    I.ImageTys (Is lhs) Refl ->
                                        selectAt rules i (eraseTys (I.forgetTys lhs)) (eraseTys (I.forgetTys env)) li >>=? \chosen ->
                                            eqTys (I.forgetTys actual) (I.forgetTys lhs) >>=? \Refl ->
                                                case IP.instantiateTy Zero IP.Root env rhs of
                                                    I.ImageTy (Is t) Refl -> Just (CoSynth (TFam f (I.forgetTys lhs)) (I.forgetTy t) (CFamilyIdx l li ka chosen))
        MkDecl _ _ -> Nothing
        MkCoDecl _ _ -> Nothing
        MkNewDecl _ _ -> Nothing
coSynthFinite sig cr g wg (I.CoFamilyCong f cs) =
    lookupDecl sig cr f >>=? \(Found decl l) -> case decl of
        MkFamilyDecl ks _ _ ->
            coArgsSynth sig cr g wg cs >>=? \(CoArgsSynth as bs es) ->
                kindCoArgs sig cr g wg cs as bs ks [] [] es >>=? \(KindedArgs ka kb) ->
                    Just (CoSynth (TFam f as) (TFam f bs) (CFamilyCong l es ka kb))
        MkIdxFamilyDecl ks _ _ _ ->
            coArgsSynth sig cr g wg cs >>=? \(CoArgsSynth as bs es) ->
                kindCoArgs sig cr g wg cs as bs ks [] [] es >>=? \(KindedArgs ka kb) ->
                    idxFamilyResKindIn sig cr g as l ka >>=? \kra ->
                        idxFamilyResKindIn sig cr g bs l kb >>=? \krb ->
                            Just (CoSynth (TFam f as) (TFam f bs) (CFamilyIdxCong l es ka kb kra krb))
        MkDecl _ _ -> Nothing
        MkCoDecl _ _ -> Nothing
        MkNewDecl _ _ -> Nothing
coSynthFinite sig cr g wg (I.CoCon d kos) =
    coArgsSynth sig cr g wg kos >>=? \(CoArgsSynth ts1 ts2 ks) ->
        constructorKind sig cr d >>=? \kf ->
            constructorArguments sig cr g wg kos ks (TCon d) kf LeftEnd >>=? \(SynthKind _ h1) ->
                constructorArguments sig cr g wg kos ks (TCon d) kf RightEnd >>=? \(SynthKind _ h2) ->
                    Just (CoSynth (tConApp d ts1) (tConApp d ts2) (CCon ks h1 h2))
coSynthFinite sig cr g wg (I.CoApp c1 c2) =
    bindMaybeDep2 (coSynthFinite sig cr g wg c1) (coSynthFinite sig cr g wg c2) $ \(CoSynth f1 f2 d1) (CoSynth a1 a2 d2) ->
        bindMaybeDep2 (applicationKind a1 (nominalKind sig cr g wg c1 f1 d1 LeftEnd) (\dom -> nominalAt sig cr g wg c2 a1 dom d2 LeftEnd)) (applicationKind a2 (nominalKind sig cr g wg c1 f2 d1 RightEnd) (\dom -> nominalAt sig cr g wg c2 a2 dom d2 RightEnd)) $ \(SynthKind _ hk1) (SynthKind _ hk2) ->
            Just (CoSynth (TApp f1 a1) (TApp f2 a2) (CApp d1 d2 hk1 hk2))
coSynthFinite sig cr g wg (I.CoAppE cf ca) =
    bindMaybeDep2 (coSynthFinite sig cr g wg cf) (coSynthFinite sig cr g wg ca) $ \(CoSynth f1 f2 df) (CoSynth a1 a2 da) ->
        bindMaybeDep2
            (endTerm sig cr g wg cf f1 df LeftEnd >>=? \hf1 -> endTerm sig cr g wg ca a1 da LeftEnd >>=? callArgumentApp (unreflect a1) hf1)
            (endTerm sig cr g wg cf f2 df RightEnd >>=? \hf2 -> endTerm sig cr g wg ca a2 da RightEnd >>=? callArgumentApp (unreflect a2) hf2)
            $ \(SynthM _ de1) (SynthM _ de2) ->
                Just (CoSynth (TTm (EApp (unreflect f1) (unreflect a1))) (TTm (EApp (unreflect f2) (unreflect a2))) (CAppE df da de1 de2))
coSynthFinite sig cr g wg (I.CoCApp c0 c1 c2) =
    coSynthFinite sig cr g wg c0 >>=? \(CoSynth f1 f2 d0) ->
        bindMaybeDep2
            (coApplicationKind sig cr g wg c1 (nominalKind sig cr g wg c0 f1 d0 LeftEnd))
            (coApplicationKind sig cr g wg c2 (nominalKind sig cr g wg c0 f2 d0 RightEnd))
            $ \(SynthKind _ hk1) (SynthKind _ hk2) ->
                Just (CoSynth (TCApp f1 (I.forgetCo c1)) (TCApp f2 (I.forgetCo c2)) (CCApp d0 hk1 hk2))
coSynthFinite sig cr g wg (I.CoAppL co) = coSynthFinite sig cr g wg co >>=? \(CoSynth t1 t2 d) -> coAppLSynth sig cr g wg co t1 t2 d
coSynthFinite sig cr g wg (I.CoAppR co) = coSynthFinite sig cr g wg co >>=? \(CoSynth t1 t2 d) -> coAppRSynth sig cr g wg co t1 t2 d
coSynthFinite sig cr g wg (I.CoPro d i ts kos) =
    coArgsSynth sig cr g wg kos >>=? \(CoArgsSynth fs1 fs2 ks) ->
        promotedEnd sig cr g wg d i ts kos ks LeftEnd >>=? \(SynthKind _ h1) ->
            promotedEnd sig cr g wg d i ts kos ks RightEnd >>=? \(SynthKind _ h2) ->
                Just (CoSynth (TPro d i (I.forgetTys ts) fs1) (TPro d i (I.forgetTys ts) fs2) (CPro ks h1 h2))
coSynthFinite sig cr g wg (I.CoStep e e') =
    case relCtxLength g of
        Refl ->
            stepFiniteIn sig cr (relCtx g) (relWfCtx g wg) e >>=? \(Stepped e'' st) ->
                eqE e'' (I.forgetE e') >>=? \Refl ->
                    synthFinite SIrrel sig cr (relCtx g) (relWfCtx g wg) e' >>=? \(SynthM t' de') ->
                        let source = case Is (I.forgetE e) of
                                Is (EFix a (EApp _ (EVar Zero))) -> case st of
                                    SFix -> Just (SynthM a (fixArgument de'))
                                _ -> synthFinite SIrrel sig cr (relCtx g) (relWfCtx g wg) e
                         in source >>=? \(SynthM t de) ->
                                eqTy t t' >>=? \Refl ->
                                    Just (CoSynth (TTm (I.forgetE e)) (reflect (I.forgetE e')) (CStep st de' de))
coSynthFinite sig cr g wg (I.CoNth k co) = coSynthFinite sig cr g wg co >>=? \(CoSynth t1 t2 dco) -> nthSynth k t1 t2 dco
coSynthFinite sig cr g wg (I.CoCaseR q i k1 k2 r s ks) =
    coSynthFinite sig cr g wg i >>=? \(CoSynth i1 i2 di) ->
        coSynthFinite sig cr g wg r >>=? \(CoSynth r1 r2 dr) ->
            coSynthFinite sig cr g wg s >>=? \(CoSynth s1 s2 ds) ->
                coArgsSynth sig cr g wg ks >>=? \(CoArgsSynth as bs dks) ->
                    synthEndArms sig cr g wg ks as bs dks >>=? \(ArmsPair left right) ->
                        retainedEnd sig cr g wg q i i1 di LeftEnd k1 r r1 dr LeftEnd s s1 ds LeftEnd as left >>=? \dl ->
                            retainedEnd sig cr g wg q i i2 di RightEnd k2 r r2 dr RightEnd s s2 ds RightEnd bs right >>=? \du ->
                                Just (CoSynth (TTm (retainedCaseTerm (I.forgetTy q) i1 (I.forgetCo k1) r1 s1 as)) (TTm (retainedCaseTerm (I.forgetTy q) i2 (I.forgetCo k2) r2 s2 bs)) (CCaseR di dr ds dks dl du))
coSynthFinite sig cr g wg (I.CoCase q r s ks) =
    coSynthFinite sig cr g wg r >>=? \(CoSynth r1 r2 dr) ->
        coSynthFinite sig cr g wg s >>=? \(CoSynth s1 s2 ds) ->
            coArgsSynth sig cr g wg ks >>=? \(CoArgsSynth as bs dks) ->
                synthEndArms sig cr g wg ks as bs dks >>=? \(ArmsPair left right) ->
                    ordinaryEnd sig cr g wg q r r1 dr LeftEnd s s1 ds LeftEnd as left >>=? \dl ->
                        ordinaryEnd sig cr g wg q r r2 dr RightEnd s s2 ds RightEnd bs right >>=? \du ->
                            Just (CoSynth (TTm (caseTerm (I.forgetTy q) r1 s1 as)) (TTm (caseTerm (I.forgetTy q) r2 s2 bs)) (CCase dr ds dks dl du))
coSynthFinite sig cr g wg (I.CoCall f kos) =
    coArgsSynth sig cr g wg kos >>=? \(CoArgsSynth ts1 ts2 ks) ->
        synthRelevantScoped sig cr g wg f >>=? \hf ->
            callArguments sig cr g wg kos ks (I.forgetE f) hf LeftEnd >>=? \(TypedSynth _ _ d1 _) ->
                callArguments sig cr g wg kos ks (I.forgetE f) hf RightEnd >>=? \(TypedSynth _ _ d2 _) ->
                    Just (CoSynth (reflect (applyArgs (I.forgetE f) (unreflects ts1))) (reflect (applyArgs (I.forgetE f) (unreflects ts2))) (CCall ks d1 d2))
coSynthFinite _ _ _ _ (I.CoFunExt _ _ _ _) = Nothing
coSynthFinite sig cr g wg (I.CoMultMul c1 c2) =
    bindMaybeDep2
        (coSynthFinite sig cr g wg c1)
        (coSynthFinite sig cr g wg c2)
        $ \(CoSynth p1 p2 d1) (CoSynth q1 q2 d2) ->
            nominalAt sig cr g wg c1 p1 (kVal TMultiplicity) d1 LeftEnd >>=? \kp1 ->
                nominalAt sig cr g wg c1 p2 (kVal TMultiplicity) d1 RightEnd >>=? \kp2 ->
                    nominalAt sig cr g wg c2 q1 (kVal TMultiplicity) d2 LeftEnd >>=? \kq1 ->
                        nominalAt sig cr g wg c2 q2 (kVal TMultiplicity) d2 RightEnd >>=? \kq2 ->
                            Just (CoSynth (TMultMul p1 q1) (TMultMul p2 q2) (CMultMul d1 d2 kp1 kp2 kq1 kq2))
coSynthFinite sig cr g wg (I.CoSelMult co) = coSynthFinite sig cr g wg co >>=? \(CoSynth t1 t2 d) -> coSelMultSynth t1 t2 d
coSynthFinite sig cr g wg (I.CoSelMultR rco) = rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth t1 t2 d) -> coSelMultRSynth t1 t2 d
coSynthFinite sig cr g wg (I.CoArr tm mf cpi c1 c2) =
    checkFiniteKind sig cr g wg mf (kVal TMatchability) >>=? \km ->
        coSynthFinite sig cr g wg cpi >>=? \(CoSynth mp1 mp2 dp) ->
            nominalAt sig cr g wg cpi mp1 (kVal TMultiplicity) dp LeftEnd >>=? \kmp1 ->
                nominalAt sig cr g wg cpi mp2 (kVal TMultiplicity) dp RightEnd >>=? \kmp2 ->
                    bindMaybeDep2
                        (coSynthFinite sig cr g wg c1)
                        (coSynthFinite sig cr g wg c2)
                        $ \(CoSynth a1 a2 d1) (CoSynth b1 b2 d2) ->
                            nominalRuntime sig cr g wg c1 a1 d1 LeftEnd >>=? \(SomeRuntimeType ra1@(RuntimeType _ _)) ->
                                nominalRuntime sig cr g wg c1 a2 d1 RightEnd >>=? \(SomeRuntimeType ra2@(RuntimeType _ _)) ->
                                    nominalRuntime sig cr g wg c2 b1 d2 LeftEnd >>=? \(SomeRuntimeType rb1@(RuntimeType _ _)) ->
                                        nominalRuntime sig cr g wg c2 b2 d2 RightEnd >>=? \(SomeRuntimeType rb2@(RuntimeType _ _)) ->
                                            case (runtimeHeadOf sig g a1 ra1, runtimeHeadOf sig g a2 ra2, runtimeHeadOf sig g b1 rb1, runtimeHeadOf sig g b2 rb2) of
                                                (Is h1a, Is h1b, Is h2a, Is h2b) ->
                                                    Just (CoSynth (TArr tm (I.forgetTy mf) mp1 h1a h2a a1 b1) (TArr tm (I.forgetTy mf) mp2 h1b h2b a2 b2) (CArr km dp kmp1 kmp2 d1 ra1 ra2 d2 rb1 rb2))
coSynthFinite sig cr g wg (I.CoAllD tm cm kco cb) =
    coSynthFinite sig cr g wg cm >>=? \(CoSynth mf1 mf2 dm) ->
        nominalAt sig cr g wg cm mf1 (kVal TMatchability) dm LeftEnd >>=? \km1 ->
            nominalAt sig cr g wg cm mf2 (kVal TMatchability) dm RightEnd >>=? \km2 ->
                kcoSynthFinite sig cr g wg kco >>=? \(KCoSynth k1 k2 dk) ->
                    sameKindTagDec k1 k2 >>=? \skt ->
                        kcoWfKind sig cr g wg kco k1 dk LeftEnd >>=? \wk1 ->
                            kcoWfKind sig cr g wg kco k2 dk RightEnd >>=? \wk2 ->
                                let g' = EType k1 : g
                                    wg' = ExtendCtx (TypeEntry wk1) wg
                                 in coSynthFinite sig cr g' wg' cb >>=? \(CoSynth b1 b2 db) ->
                                        nominalAt sig cr g' wg' cb b1 kType db LeftEnd >>=? \kb1 ->
                                            nominalAt sig cr g' wg' cb b2 kType db RightEnd >>=? \kb2 ->
                                                Just (CoSynth (TAll tm mf1 k1 b1) (TAll tm mf2 k2 (adjustAllBody k1 (I.forgetKCo kco) b2)) (CAllD skt dm km1 km2 dk wk1 wk2 kb1 kb2 db))
coSynthFinite sig cr g wg (I.CoAll tm mf k co) =
    checkFiniteKind sig cr g wg mf (kVal TMatchability) >>=? \km ->
        wfFiniteKind sig cr g wg k >>=? \wk ->
            let g' = EType (I.forgetK k) : g
                wg' = ExtendCtx (TypeEntry wk) wg
             in coSynthFinite sig cr g' wg' co >>=? \(CoSynth b1 b2 d) ->
                    nominalAt sig cr g' wg' co b1 kType d LeftEnd >>=? \kb1 ->
                        nominalAt sig cr g' wg' co b2 kType d RightEnd >>=? \kb2 ->
                            Just (CoSynth (TAll tm (I.forgetTy mf) (I.forgetK k) b1) (TAll tm (I.forgetTy mf) (I.forgetK k) b2) (CAll km wk kb1 kb2 d))
coSynthFinite sig cr g wg (I.CoExists flag scoped) =
    coSynthFinite sig cr g wg scoped >>=? \(CoSynth t1 t2 d) -> coExistsSynth sig cr g wg flag scoped t1 t2 d
coSynthFinite sig cr g wg (I.CoPi tm vl vr mp a co) =
    sameRetVis vl vr >>=? \compat ->
        checkFiniteKind sig cr g wg mp (kVal TMultiplicity) >>=? \kmp ->
            checkFiniteKind sig cr g wg a kType >>=? \ka ->
                coSynthFinite sig cr (ERet (I.forgetTy a) : g) (ExtendCtx (RetEntry (SomeRuntimeType (liftedResult ka))) wg) co >>=? \(CoSynth b1 b2 d) ->
                    nominalAt sig cr (ERet (I.forgetTy a) : g) (ExtendCtx (RetEntry (SomeRuntimeType (liftedResult ka))) wg) co b1 kType d LeftEnd >>=? \kb1 ->
                        nominalAt sig cr (ERet (I.forgetTy a) : g) (ExtendCtx (RetEntry (SomeRuntimeType (liftedResult ka))) wg) co b2 kType d RightEnd >>=? \kb2 ->
                            Just (CoSynth (mkRetFun tm vl (I.forgetTy mp) (I.forgetTy a) b1) (mkRetFun tm vr (I.forgetTy mp) (I.forgetTy a) b2) (CPi compat kmp ka kb1 kb2 d))
coSynthFinite sig cr g wg (I.CoPiD tm vl vr cpi c1 c2) =
    sameRetVis vl vr >>=? \compat ->
        coSynthFinite sig cr g wg cpi >>=? \(CoSynth mp1 mp2 dp) ->
            nominalAt sig cr g wg cpi mp1 (kVal TMultiplicity) dp LeftEnd >>=? \kmp1 ->
                nominalAt sig cr g wg cpi mp2 (kVal TMultiplicity) dp RightEnd >>=? \kmp2 ->
                    coSynthFinite sig cr g wg c1 >>=? \(CoSynth a1 a2 d1) ->
                        nominalAt sig cr g wg c1 a1 kType d1 LeftEnd >>=? \ka1 ->
                            nominalAt sig cr g wg c1 a2 kType d1 RightEnd >>=? \ka2 ->
                                coSynthFinite sig cr (ERet a1 : g) (ExtendCtx (RetEntry (SomeRuntimeType (liftedResult ka1))) wg) c2 >>=? \(CoSynth b1 b2 d2) ->
                                    nominalAt sig cr (ERet a1 : g) (ExtendCtx (RetEntry (SomeRuntimeType (liftedResult ka1))) wg) c2 b1 kType d2 LeftEnd >>=? \kb1 ->
                                        nominalAt sig cr (ERet a1 : g) (ExtendCtx (RetEntry (SomeRuntimeType (liftedResult ka1))) wg) c2 b2 kType d2 RightEnd >>=? \kb2 ->
                                            Just (CoSynth (mkRetFun tm vl mp1 a1 b1) (mkRetFun tm vr mp2 a2 (instTm (shiftTy (Succ Zero) b2) (ECast (EVar Zero) (CoSym (shiftCo Zero (I.forgetCo c1)))))) (CPiD compat dp kmp1 kmp2 d1 ka1 ka2 kb1 kb2 d2))
coSynthFinite sig cr g wg (I.CoCoArr e1 e2 b) =
    coSynthFinite sig cr g wg e1 >>=? \(CoSynth t1 t2 d1) ->
        coSynthFinite sig cr g wg e2 >>=? \(CoSynth s1 s2 d2) ->
            nominalKind sig cr g wg e1 t1 d1 LeftEnd >>=? \(SynthKind k1 kt1) ->
                nominalKind sig cr g wg e2 s1 d2 LeftEnd >>=? \(SynthKind k1' ks1) ->
                    nominalKind sig cr g wg e1 t2 d1 RightEnd >>=? \(SynthKind k2 kt2) ->
                        nominalKind sig cr g wg e2 s2 d2 RightEnd >>=? \(SynthKind k2' ks2) ->
                            let g' = ECoer t1 s1 : g
                                wg' = ExtendCtx (NomEntry kt1 ks1) wg
                             in coSynthFinite sig cr g' wg' b >>=? \(CoSynth b1 b2 db) ->
                                    nominalAt sig cr g' wg' b b1 kType db LeftEnd >>=? \kb1 ->
                                        nominalAt sig cr g' wg' b b2 kType db RightEnd >>=? \kb2 ->
                                            devoidDec (True : []) (I.forgetCo b) >>=? \ad ->
                                                let eta = CoTrans (CoTrans (shiftCo Zero (I.forgetCo e1)) (CoVar Zero)) (CoSym (shiftCo Zero (I.forgetCo e2)))
                                                 in Just (CoSynth (TCoArr k1 k1' t1 s1 b1) (TCoArr k2 k2' t2 s2 (instCo (shiftTy (Succ Zero) b2) eta)) (CCoArr kt1 ks1 kt2 ks2 kb1 kb2 d1 d2 db ad))
coSynthFinite sig cr g wg (I.CoPiDom co) = coSynthFinite sig cr g wg co >>=? \(CoSynth t1 t2 d) -> coPiDomSynth t1 t2 d
coSynthFinite sig cr g wg (I.CoDom co) = coSynthFinite sig cr g wg co >>=? \(CoSynth t1 t2 d) -> coDomSynth t1 t2 d
coSynthFinite sig cr g wg (I.CoCod co) = coSynthFinite sig cr g wg co >>=? \(CoSynth t1 t2 d) -> coCodSynth t1 t2 d
coSynthFinite sig cr g wg (I.CoInst co arg) =
    coSynthFinite sig cr g wg co >>=? \(CoSynth t1 t2 d) ->
        coSynthFinite sig cr g wg arg >>=? \(CoSynth a1 a2 darg) ->
            coInstSynth sig cr g wg arg t1 t2 a1 a2 d darg
coSynthFinite sig cr g wg (I.CoInstR co arg) =
    coSynthFinite sig cr g wg co >>=? \(CoSynth t1 t2 d) ->
        coSynthFinite sig cr g wg arg >>=? \(CoSynth a1 a2 darg) ->
            coInstRSynth sig cr g wg arg t1 t2 a1 a2 d darg
coSynthFinite sig cr g wg (I.CoCoInst co c1 c2) =
    coSynthFinite sig cr g wg co >>=? \(CoSynth t1 t2 d) ->
        coSynthFinite sig cr g wg c1 >>=? \(CoSynth u1 v1 d1) ->
            coSynthFinite sig cr g wg c2 >>=? \(CoSynth u2 v2 d2) ->
                coCoInstSynth (I.forgetCo c1) (I.forgetCo c2) t1 t2 u1 v1 u2 v2 d d1 d2
coSynthFinite sig cr g wg (I.CoGReflFun h kco) =
    kcoSynthFinite sig cr g wg kco >>=? \(KCoSynth k1 k2 d) ->
        tcastKindSynth sig cr g wg h k1 k2 d >>=? \(SynthKind _ kt) -> case kt of
            KCast{} -> Just (CoSynth (I.forgetTy h) (TCast (I.forgetTy h) (I.forgetKCo kco)) (CGReflFun kt))
coSynthFinite sig cr g wg (I.CoGRefl t co) = synthFiniteKind sig cr g wg t >>=? \(SynthKind k kt) -> coGReflSynth sig cr g wg t co k kt (coSynthFinite sig cr g wg co)
coSynthFinite sig cr g wg (I.CoFieldR j k xs kos es rco) =
    rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth t1 t2 drco) -> fieldRSynth sig cr j k (I.forgetTys xs) (I.forgetRArgs kos) (I.forgetEs es) (I.forgetRCo rco) t1 t2 drco (\ss env -> checkFiniteSlots SIrrel sig cr g wg ss xs kos es env)
coSynthFinite sig cr g wg (I.CoCoArrL rco) = rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth t1 t2 drco) -> coArrLSynth t1 t2 drco
coSynthFinite sig cr g wg (I.CoCoArrR rco) = rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth t1 t2 drco) -> coArrRSynth t1 t2 drco
coSynthFinite sig cr g wg (I.CoKindDom kco) = kcoSynthFinite sig cr g wg kco >>=? \(KCoSynth k1 k2 dk) -> coKindDomSynth k1 k2 dk
coSynthFinite sig cr g wg (I.CoLam tm mp ca cb) =
    checkFiniteKind sig cr g wg mp (kVal TMultiplicity) >>=? \kmp ->
        coSynthFinite sig cr g wg ca >>=? \(CoSynth a1 a2 da) ->
            nominalRuntime sig cr g wg ca a1 da LeftEnd >>=? \(SomeRuntimeType rt1@(RuntimeType _ ka1)) ->
                nominalRuntime sig cr g wg ca a2 da RightEnd >>=? \(SomeRuntimeType rt2@(RuntimeType _ ka2)) ->
                    case (runtimeHeadOf sig g a1 rt1, runtimeHeadOf sig g a2 rt2) of
                        (Is (TTypeHead _ rep1), Is (TTypeHead _ rep2)) ->
                            isConcreteRepDec rep1 >>=? \cr1 ->
                                isConcreteRepDec rep2 >>=? \cr2 ->
                                    let g1 = ETerm a1 : g
                                        wg1 = ExtendCtx (TermEntry (SomeRuntimeType rt1)) wg
                                     in coSynthFinite sig cr g1 wg1 cb >>=? \(CoSynth u1 u2 db) ->
                                            endTerm sig cr g1 wg1 cb u1 db LeftEnd >>=? \(SynthM b1 du1) ->
                                                freshDecTy Zero b1 >>=? \fr1 ->
                                                    nominalKind sig cr g1 wg1 cb u1 db LeftEnd >>=? \case
                                                        SynthKind k1@(KTy (KClassVal _) b1') ku1 ->
                                                            eqTy b1 b1' >>=? \Refl ->
                                                                hasKindWfKind sig lookupEntry (knownSignature cr) g1 u1 k1 wg1 ku1 >>=? \case
                                                                    WfKTy krb1 kb1 ->
                                                                        lowerFreshRuntime sig g a1 b1 rt1 fr1 (RuntimeType krb1 kb1) >>=? \(SomeRuntimeType rb1@(RuntimeType _ _)) ->
                                                                            endTerm sig cr g1 wg1 cb u2 db RightEnd >>=? \(SynthM b2 du2) ->
                                                                                freshDecTy Zero b2 >>=? \fr2 ->
                                                                                    nominalKind sig cr g1 wg1 cb u2 db RightEnd >>=? \case
                                                                                        SynthKind k2@(KTy (KClassVal _) b2') ku2 ->
                                                                                            eqTy b2 b2' >>=? \Refl ->
                                                                                                hasKindWfKind sig lookupEntry (knownSignature cr) g1 u2 k2 wg1 ku2 >>=? \case
                                                                                                    WfKTy krb2 kb2 ->
                                                                                                        lowerFreshRuntime sig g a1 b2 rt1 fr2 (RuntimeType krb2 kb2) >>=? \(SomeRuntimeType rb2@(RuntimeType _ _)) ->
                                                                                                            case (runtimeHeadOf sig g (lowerTy b1) rb1, runtimeHeadOf sig g (lowerTy b2) rb2) of
                                                                                                                (Is hr1, Is hr2) ->
                                                                                                                    eqTy hr1 hr2 >>=? \Refl ->
                                                                                                                        Just (CoSynth (TTm (ELam tm (I.forgetTy mp) a1 (unreflect u1))) (TTm (ELam tm (I.forgetTy mp) a2 (adjustLamBody (I.forgetCo ca) (unreflect u2)))) (CLam kmp da cr1 cr2 ka1 ka2 db du1 fr1 rb1 du2 fr2 rb2))
                                                                                        _ -> Nothing
                                                        _ -> Nothing
coSynthFinite sig cr g wg (I.CoLamR tm vl vr mp ca cb) =
    sameRetVis vl vr >>=? \compat ->
        checkFiniteKind sig cr g wg mp (kVal TMultiplicity) >>=? \kmp ->
            coSynthFinite sig cr g wg ca >>=? \(CoSynth a1 a2 da) ->
                nominalAt sig cr g wg ca a1 kType da LeftEnd >>=? \ka1 ->
                    nominalAt sig cr g wg ca a2 kType da RightEnd >>=? \ka2 ->
                        let g1 = ERet a1 : g
                            wg1 = ExtendCtx (RetEntry (SomeRuntimeType (liftedResult ka1))) wg
                            g1Rel = ERet a1 : relCtx g
                            wg1Rel = relWfCtx g1 wg1
                         in coSynthFinite sig cr g1 wg1 cb >>=? \(CoSynth u1 u2 db) ->
                                endTerm sig cr g1 wg1 cb u1 db LeftEnd >>=? \(SynthM r1 du1) ->
                                    liftedEndKind sig g1Rel (unreflect u1) r1 wg1Rel du1 >>=? \kr1 ->
                                        endTerm sig cr g1 wg1 cb u2 db RightEnd >>=? \(SynthM r2 du2) ->
                                            liftedEndKind sig g1Rel (unreflect u2) r2 wg1Rel du2 >>=? \kr2 ->
                                                Just (CoSynth (TTm (ELamR tm vl (I.forgetTy mp) a1 (unreflect u1))) (TTm (ELamR tm vr (I.forgetTy mp) a2 (adjustLamBody (I.forgetCo ca) (unreflect u2)))) (CLamR compat kmp da ka1 ka2 db kr1 du1 kr2 du2))
coSynthFinite sig cr g wg (I.CoTLam tm kco cb) =
    kcoSynthFinite sig cr g wg kco >>=? \(KCoSynth k1 k2 dk) ->
        sameKindTagDec k1 k2 >>=? \skt ->
            kcoWfKind sig cr g wg kco k1 dk LeftEnd >>=? \wk1 ->
                kcoWfKind sig cr g wg kco k2 dk RightEnd >>=? \wk2 ->
                    let g1 = EType k1 : g
                        wg1 = ExtendCtx (TypeEntry wk1) wg
                        g1Rel = EType k1 : relCtx g
                        wg1Rel = ExtendCtx (TypeEntry (relWkWfKind g wk1)) (relWfCtx g wg)
                     in coSynthFinite sig cr g1 wg1 cb >>=? \(CoSynth u1 u2 db) ->
                            case relCtxLength g of
                                Refl ->
                                    let dbRel = rxCo (RSame (relaxAll g)) db
                                     in nominalKind sig cr g1Rel wg1Rel cb u1 dbRel LeftEnd >>=? \case
                                            SynthKind (KTy (KClassVal _) r1) ku1 ->
                                                endTermIn sig cr g1Rel wg1Rel cb u1 r1 dbRel ku1 LeftEnd >>=? \du1 ->
                                                    liftedEndKind sig g1Rel (unreflect u1) r1 wg1Rel du1 >>=? \kr1 ->
                                                        nominalKind sig cr g1Rel wg1Rel cb u2 dbRel RightEnd >>=? \case
                                                            SynthKind (KTy (KClassVal _) r2) ku2 ->
                                                                endTermIn sig cr g1Rel wg1Rel cb u2 r2 dbRel ku2 RightEnd >>=? \du2 ->
                                                                    liftedEndKind sig g1Rel (unreflect u2) r2 wg1Rel du2 >>=? \kr2 ->
                                                                        Just (CoSynth (TTm (ETLam tm k1 (unreflect u1))) (TTm (ETLam tm k2 (adjustTLamBody k1 (I.forgetKCo kco) (unreflect u2)))) (CTLam skt dk wk1 wk2 db kr1 du1 kr2 du2))
                                                            _ -> Nothing
                                            _ -> Nothing
coSynthFinite sig cr g wg (I.CoCoLam e1 e2 cb) =
    coSynthFinite sig cr g wg e1 >>=? \(CoSynth t1 t2 d1) ->
        coSynthFinite sig cr g wg e2 >>=? \(CoSynth s1 s2 d2) ->
            nominalKind sig cr g wg e1 t1 d1 LeftEnd >>=? \(SynthKind _ kt1) ->
                nominalKind sig cr g wg e2 s1 d2 LeftEnd >>=? \(SynthKind _ ks1) ->
                    nominalKind sig cr g wg e1 t2 d1 RightEnd >>=? \(SynthKind _ kt2) ->
                        nominalKind sig cr g wg e2 s2 d2 RightEnd >>=? \(SynthKind _ ks2) ->
                            let g1 = ECoer t1 s1 : g
                                wg1 = ExtendCtx (NomEntry kt1 ks1) wg
                                g1Rel = ECoer t1 s1 : relCtx g
                                wg1Rel = relWfCtx g1 wg1
                             in coSynthFinite sig cr g1 wg1 cb >>=? \(CoSynth u1 u2 db) ->
                                    devoidDec (True : []) (I.forgetCo cb) >>=? \ad ->
                                        endTerm sig cr g1 wg1 cb u1 db LeftEnd >>=? \(SynthM r1 du1) ->
                                            liftedEndKind sig g1Rel (unreflect u1) r1 wg1Rel du1 >>=? \kr1 ->
                                                endTerm sig cr g1 wg1 cb u2 db RightEnd >>=? \(SynthM r2 du2) ->
                                                    liftedEndKind sig g1Rel (unreflect u2) r2 wg1Rel du2 >>=? \kr2 ->
                                                        Just (CoSynth (TTm (ECoLam t1 s1 (unreflect u1))) (TTm (ECoLam t2 s2 (adjustCoLamBody (I.forgetCo e1) (I.forgetCo e2) (unreflect u2)))) (CCoLam kt1 ks1 kt2 ks2 d1 d2 db ad kr1 du1 kr2 du2))
coSynthFinite sig cr g wg (I.CoFix ca cb) =
    coSynthFinite sig cr g wg ca >>=? \(CoSynth a1 a2 da) ->
        nominalAt sig cr g wg ca a1 kType da LeftEnd >>=? \ka1 ->
            nominalAt sig cr g wg ca a2 kType da RightEnd >>=? \ka2 ->
                let g1 = ETerm a1 : g
                    wg1 = ExtendCtx (TermEntry (SomeRuntimeType (liftedResult ka1))) wg
                 in coSynthFinite sig cr g1 wg1 cb >>=? \(CoSynth u1 u2 db) ->
                        endTerm sig cr g1 wg1 cb u1 db LeftEnd >>=? \(SynthM r1 du1) ->
                            eqTy r1 (shiftTy Zero a1) >>=? \Refl ->
                                endTerm sig cr g1 wg1 cb u2 db RightEnd >>=? \(SynthM r2 du2) ->
                                    eqTy r2 (shiftTy Zero a1) >>=? \Refl ->
                                        Just (CoSynth (TTm (EFix a1 (unreflect u1))) (TTm (EFix a2 (adjustFixBody (I.forgetCo ca) (unreflect u2)))) (CFix da ka1 ka2 db du1 du2))
coSynthFinite sig cr g wg (I.CoLet mp ca ce cb) =
    checkFiniteKind sig cr g wg mp (kVal TMultiplicity) >>=? \kmp ->
        coSynthFinite sig cr g wg ca >>=? \(CoSynth a1 a2 da) ->
            nominalAt sig cr g wg ca a1 kType da LeftEnd >>=? \ka1 ->
                nominalAt sig cr g wg ca a2 kType da RightEnd >>=? \ka2 ->
                    coSynthFinite sig cr g wg ce >>=? \(CoSynth v1 v2 de) ->
                        endTerm sig cr g wg ce v1 de LeftEnd >>=? \(SynthM tv1 dv1) ->
                            eqTy tv1 a1 >>=? \Refl ->
                                endTerm sig cr g wg ce v2 de RightEnd >>=? \(SynthM tv2 dv2) ->
                                    eqTy tv2 a2 >>=? \Refl ->
                                        let g1 = ETerm a1 : g
                                            wg1 = ExtendCtx (TermEntry (SomeRuntimeType (liftedResult ka1))) wg
                                         in coSynthFinite sig cr g1 wg1 cb >>=? \(CoSynth u1 u2 db) ->
                                                endTerm sig cr g1 wg1 cb u1 db LeftEnd >>=? \(SynthM r1 du1) ->
                                                    freshDecTy Zero r1 >>=? \fr1 ->
                                                        letIndexDec (I.forgetTy mp) (unreflect u1) >>=? \li1 ->
                                                            endTerm sig cr g1 wg1 cb u2 db RightEnd >>=? \(SynthM r2 du2) ->
                                                                freshDecTy Zero r2 >>=? \fr2 ->
                                                                    letIndexDec (I.forgetTy mp) (unreflect u2) >>=? \li2 ->
                                                                        Just (CoSynth (TTm (ELet (I.forgetTy mp) a1 (unreflect v1) (unreflect u1))) (TTm (ELet (I.forgetTy mp) a2 (unreflect v2) (adjustLamBody (I.forgetCo ca) (unreflect u2)))) (CLet kmp da ka1 ka2 de dv1 dv2 db du1 fr1 li1 du2 fr2 li2))
coSynthFinite sig cr g wg (I.CoAbsurd dr c1 c2) =
    coSynthFinite sig cr g wg dr >>=? \(CoSynth r1 r2 ddr) ->
        nominalRuntime sig cr g wg dr r1 ddr LeftEnd >>=? \(SomeRuntimeType kr1@(RuntimeType _ _)) ->
            nominalRuntime sig cr g wg dr r2 ddr RightEnd >>=? \(SomeRuntimeType kr2@(RuntimeType _ _)) ->
                case relCtxLength g of
                    Refl ->
                        coSynthFinite sig cr (relCtx g) (relWfCtx g wg) c1 >>=? \(CoSynth t1 s1 dc1) ->
                            apartDec t1 s1 >>=? \ap1 ->
                                coSynthFinite sig cr (relCtx g) (relWfCtx g wg) c2 >>=? \(CoSynth t2 s2 dc2) ->
                                    apartDec t2 s2 >>=? \ap2 ->
                                        Just (CoSynth (TTm (EAbsurd r1 (I.forgetCo c1))) (TTm (EAbsurd r2 (I.forgetCo c2))) (CAbsurd ddr kr1 kr2 dc1 ap1 dc2 ap2))
coSynthFinite sig cr g wg (I.CoTypeHead s cr0) =
    coSynthFinite sig cr g wg cr0 >>=? \(CoSynth r1 r2 d) ->
        nominalAt sig cr g wg cr0 r1 (kVal TRuntimeRep) d LeftEnd >>=? \kr1 ->
            nominalAt sig cr g wg cr0 r2 (kVal TRuntimeRep) d RightEnd >>=? \kr2 ->
                Just (CoSynth (TTypeHead s r1) (TTypeHead s r2) (CTypeHead d kr1 kr2))
coSynthFinite sig cr g wg (I.CoTypeHeadRep c) =
    coSynthFinite sig cr g wg c >>=? \case
        CoSynth (TTypeHead _ r1) (TTypeHead _ r2) d -> Just (CoSynth r1 r2 (CTypeHeadRep d))
        _ -> Nothing
coSynthFinite sig cr g wg (I.CoRepBoxed cl) =
    coSynthFinite sig cr g wg cl >>=? \(CoSynth l1 l2 d) ->
        nominalAt sig cr g wg cl l1 (kVal TLevity) d LeftEnd >>=? \kl1 ->
            nominalAt sig cr g wg cl l2 (kVal TLevity) d RightEnd >>=? \kl2 ->
                Just (CoSynth (TRepBoxed l1) (TRepBoxed l2) (CRepBoxed d kl1 kl2))
coSynthFinite sig cr g wg (I.CoRepBoxedLev c) =
    coSynthFinite sig cr g wg c >>=? \case
        CoSynth (TRepBoxed l1) (TRepBoxed l2) d -> Just (CoSynth l1 l2 (CRepBoxedLev d))
        _ -> Nothing
coSynthFinite sig cr g wg (I.CoRepTuple cs) =
    coArgsSynth sig cr g wg cs >>=? \(CoArgsSynth rs1 rs2 ds) ->
        nominalRepTys sig cr g wg cs rs1 rs2 rs1 ds LeftEnd >>=? \krs1 ->
            nominalRepTys sig cr g wg cs rs1 rs2 rs2 ds RightEnd >>=? \krs2 ->
                Just (CoSynth (TRepTuple rs1) (TRepTuple rs2) (CRepTuple ds krs1 krs2))
coSynthFinite sig cr g wg (I.CoRepTupleNth k c) =
    coSynthFinite sig cr g wg c >>=? \case
        CoSynth (TRepTuple rs1) (TRepTuple rs2) d ->
            lookupAt rs1 k >>=? \(Found r1 l1) ->
                lookupAt rs2 k >>=? \(Found r2 l2) ->
                    Just (CoSynth r1 r2 (CRepTupleNth d l1 l2))
        _ -> Nothing
coSynthFinite sig cr g wg (I.CoRepSum cs) =
    coArgsSynth sig cr g wg cs >>=? \(CoArgsSynth rs1 rs2 ds) ->
        nominalRepTys sig cr g wg cs rs1 rs2 rs1 ds LeftEnd >>=? \krs1 ->
            nominalRepTys sig cr g wg cs rs1 rs2 rs2 ds RightEnd >>=? \krs2 ->
                Just (CoSynth (TRepSum rs1) (TRepSum rs2) (CRepSum ds krs1 krs2))
coSynthFinite sig cr g wg (I.CoRepSumNth k c) =
    coSynthFinite sig cr g wg c >>=? \case
        CoSynth (TRepSum rs1) (TRepSum rs2) d ->
            lookupAt rs1 k >>=? \(Found r1 l1) ->
                lookupAt rs2 k >>=? \(Found r2 l2) ->
                    Just (CoSynth r1 r2 (CRepSumNth d l1 l2))
        _ -> Nothing
coSynthFinite sig cr g wg (I.CoStatePrim cs) =
    coSynthFinite sig cr g wg cs >>=? \(CoSynth s1 s2 d) ->
        nominalAt sig cr g wg cs s1 kType d LeftEnd >>=? \ks1 ->
            nominalAt sig cr g wg cs s2 kType d RightEnd >>=? \ks2 ->
                Just (CoSynth (TStatePrim s1) (TStatePrim s2) (CStatePrim d ks1 ks2))
coSynthFinite sig cr g wg (I.CoStatePrimDom c) =
    coSynthFinite sig cr g wg c >>=? \case
        CoSynth (TStatePrim s1) (TStatePrim s2) d -> Just (CoSynth s1 s2 (CStatePrimDom d))
        _ -> Nothing
coSynthFinite sig cr g wg (I.CoUTuple crs cts) =
    coArgsSynth sig cr g wg crs >>=? \(CoArgsSynth rs1 rs2 drs) ->
        coArgsSynth sig cr g wg cts >>=? \(CoArgsSynth ts1 ts2 dts) ->
            nominalRepTys sig cr g wg crs rs1 rs2 rs1 drs LeftEnd >>=? \krs1 ->
                nominalRepTys sig cr g wg crs rs1 rs2 rs2 drs RightEnd >>=? \krs2 ->
                    nominalUTupleTys sig cr g wg rs1 krs1 cts ts1 ts2 ts1 dts LeftEnd >>=? \ku1 ->
                        nominalUTupleTys sig cr g wg rs2 krs2 cts ts1 ts2 ts2 dts RightEnd >>=? \ku2 ->
                            Just (CoSynth (TUnboxedTuple rs1 ts1) (TUnboxedTuple rs2 ts2) (CUTuple drs dts ku1 ku2))
coSynthFinite sig cr g wg (I.CoUTupleRepNth k c) =
    coSynthFinite sig cr g wg c >>=? \case
        CoSynth (TUnboxedTuple rs1 _) (TUnboxedTuple rs2 _) d ->
            lookupAt rs1 k >>=? \(Found r1 l1) ->
                lookupAt rs2 k >>=? \(Found r2 l2) ->
                    Just (CoSynth r1 r2 (CUTupleRepNth d l1 l2))
        _ -> Nothing
coSynthFinite sig cr g wg (I.CoUTupleElemNth k c) =
    coSynthFinite sig cr g wg c >>=? \case
        CoSynth (TUnboxedTuple _ ts1) (TUnboxedTuple _ ts2) d ->
            lookupAt ts1 k >>=? \(Found t1 l1) ->
                lookupAt ts2 k >>=? \(Found t2 l2) ->
                    Just (CoSynth t1 t2 (CUTupleElemNth d l1 l2))
        _ -> Nothing
coSynthFinite sig cr g wg (I.CoUSum crs cts) =
    coArgsSynth sig cr g wg crs >>=? \(CoArgsSynth rs1 rs2 drs) ->
        coArgsSynth sig cr g wg cts >>=? \(CoArgsSynth ts1 ts2 dts) ->
            nominalRepTys sig cr g wg crs rs1 rs2 rs1 drs LeftEnd >>=? \krs1 ->
                nominalRepTys sig cr g wg crs rs1 rs2 rs2 drs RightEnd >>=? \krs2 ->
                    nominalUTupleTys sig cr g wg rs1 krs1 cts ts1 ts2 ts1 dts LeftEnd >>=? \ku1 ->
                        nominalUTupleTys sig cr g wg rs2 krs2 cts ts1 ts2 ts2 dts RightEnd >>=? \ku2 ->
                            Just (CoSynth (TUnboxedSum rs1 ts1) (TUnboxedSum rs2 ts2) (CUSum drs dts ku1 ku2))
coSynthFinite sig cr g wg (I.CoUSumRepNth k c) =
    coSynthFinite sig cr g wg c >>=? \case
        CoSynth (TUnboxedSum rs1 _) (TUnboxedSum rs2 _) d ->
            lookupAt rs1 k >>=? \(Found r1 l1) ->
                lookupAt rs2 k >>=? \(Found r2 l2) ->
                    Just (CoSynth r1 r2 (CUSumRepNth d l1 l2))
        _ -> Nothing
coSynthFinite sig cr g wg (I.CoUSumElemNth k c) =
    coSynthFinite sig cr g wg c >>=? \case
        CoSynth (TUnboxedSum _ ts1) (TUnboxedSum _ ts2) d ->
            lookupAt ts1 k >>=? \(Found t1 l1) ->
                lookupAt ts2 k >>=? \(Found t2 l2) ->
                    Just (CoSynth t1 t2 (CUSumElemNth d l1 l2))
        _ -> Nothing
coSynthFinite sig cr g wg (I.CoSizeUp c) =
    coSynthFinite sig cr g wg c >>=? \(CoSynth i1 i2 d) ->
        nominalAt sig cr g wg c i1 (kVal TSize) d LeftEnd >>=? \ki1 ->
            nominalAt sig cr g wg c i2 (kVal TSize) d RightEnd >>=? \ki2 ->
                Just (CoSynth (TSizeUp i1) (TSizeUp i2) (CSizeUp d ki1 ki2))
coSynthFinite sig cr g wg (I.CoSizeUpDom c) =
    coSynthFinite sig cr g wg c >>=? \case
        CoSynth (TSizeUp i1) (TSizeUp i2) d -> Just (CoSynth i1 i2 (CSizeUpDom d))
        _ -> Nothing
coSynthFinite sig cr g wg (I.CoSizeMax c1 c2) =
    bindMaybeDep2 (coSynthFinite sig cr g wg c1) (coSynthFinite sig cr g wg c2) $ \(CoSynth i1 i2 d1) (CoSynth j1 j2 d2) ->
        nominalAt sig cr g wg c1 i1 (kVal TSize) d1 LeftEnd >>=? \ki1 ->
            nominalAt sig cr g wg c1 i2 (kVal TSize) d1 RightEnd >>=? \ki2 ->
                nominalAt sig cr g wg c2 j1 (kVal TSize) d2 LeftEnd >>=? \kj1 ->
                    nominalAt sig cr g wg c2 j2 (kVal TSize) d2 RightEnd >>=? \kj2 ->
                        Just (CoSynth (TSizeMax i1 j1) (TSizeMax i2 j2) (CSizeMax d1 d2 ki1 ki2 kj1 kj2))
coSynthFinite sig cr g wg (I.CoSizeFin c) =
    coSynthFinite sig cr g wg c >>=? \(CoSynth i1 i2 d) ->
        nominalAt sig cr g wg c i1 (kVal TSize) d LeftEnd >>=? \ki1 ->
            nominalAt sig cr g wg c i2 (kVal TSize) d RightEnd >>=? \ki2 ->
                Just (CoSynth (TSizeFin i1) (TSizeFin i2) (CSizeFin d ki1 ki2))
coSynthFinite sig cr g wg (I.CoSizeFinDom c) =
    coSynthFinite sig cr g wg c >>=? \case
        CoSynth (TSizeFin i1) (TSizeFin i2) d -> Just (CoSynth i1 i2 (CSizeFinDom d))
        _ -> Nothing
coSynthFinite sig cr g wg (I.CoSizeLt s c1 c2) =
    bindMaybeDep2 (coSynthFinite sig cr g wg c1) (coSynthFinite sig cr g wg c2) $ \(CoSynth i1 i2 d1) (CoSynth j1 j2 d2) ->
        nominalAt sig cr g wg c1 i1 (kVal TSize) d1 LeftEnd >>=? \ki1 ->
            nominalAt sig cr g wg c1 i2 (kVal TSize) d1 RightEnd >>=? \ki2 ->
                nominalAt sig cr g wg c2 j1 (sizeSortKind s) d2 LeftEnd >>=? \kj1 ->
                    nominalAt sig cr g wg c2 j2 (sizeSortKind s) d2 RightEnd >>=? \kj2 ->
                        Just (CoSynth (TSizeLt s i1 j1) (TSizeLt s i2 j2) (CSizeLt d1 d2 ki1 ki2 kj1 kj2))
coSynthFinite sig cr g wg (I.CoSizeLe s c1 c2) =
    bindMaybeDep2 (coSynthFinite sig cr g wg c1) (coSynthFinite sig cr g wg c2) $ \(CoSynth i1 i2 d1) (CoSynth j1 j2 d2) ->
        nominalAt sig cr g wg c1 i1 (sizeSortKind s) d1 LeftEnd >>=? \ki1 ->
            nominalAt sig cr g wg c1 i2 (sizeSortKind s) d1 RightEnd >>=? \ki2 ->
                nominalAt sig cr g wg c2 j1 (sizeSortKind s) d2 LeftEnd >>=? \kj1 ->
                    nominalAt sig cr g wg c2 j2 (sizeSortKind s) d2 RightEnd >>=? \kj2 ->
                        Just (CoSynth (TSizeLe s i1 j1) (TSizeLe s i2 j2) (CSizeLe d1 d2 ki1 ki2 kj1 kj2))
coSynthFinite sig cr g wg (I.CoSizeOrdL c) =
    coSynthFinite sig cr g wg c >>=? \case
        CoSynth (TSizeLt _ i1 _) (TSizeLt _ i2 _) d -> Just (CoSynth i1 i2 (CSizeOrdLtL d))
        CoSynth (TSizeLe _ i1 _) (TSizeLe _ i2 _) d -> Just (CoSynth i1 i2 (CSizeOrdLeL d))
        _ -> Nothing
coSynthFinite sig cr g wg (I.CoSizeOrdR c) =
    coSynthFinite sig cr g wg c >>=? \case
        CoSynth (TSizeLt _ _ j1) (TSizeLt _ _ j2) d -> Just (CoSynth j1 j2 (CSizeOrdLtR d))
        CoSynth (TSizeLe _ _ j1) (TSizeLe _ _ j2) d -> Just (CoSynth j1 j2 (CSizeOrdLeR d))
        _ -> Nothing
coSynthFinite sig cr g wg (I.CoSizeSub c1 c2) =
    bindMaybeDep2 (coSynthFinite sig cr g wg c1) (coSynthFinite sig cr g wg c2) $ \(CoSynth a1 a2 d1) (CoSynth b1 b2 d2) ->
        nominalAt sig cr g wg c1 a1 kType d1 LeftEnd >>=? \ka1 ->
            nominalAt sig cr g wg c1 a2 kType d1 RightEnd >>=? \ka2 ->
                nominalAt sig cr g wg c2 b1 kType d2 LeftEnd >>=? \kb1 ->
                    nominalAt sig cr g wg c2 b2 kType d2 RightEnd >>=? \kb2 ->
                        Just (CoSynth (TSizeSub a1 b1) (TSizeSub a2 b2) (CSizeSub d1 d2 ka1 ka2 kb1 kb2))
coSynthFinite sig cr g wg (I.CoSizeSubL c) =
    coSynthFinite sig cr g wg c >>=? \case
        CoSynth (TSizeSub a1 _) (TSizeSub a2 _) d -> Just (CoSynth a1 a2 (CSizeSubL d))
        _ -> Nothing
coSynthFinite sig cr g wg (I.CoSizeSubR c) =
    coSynthFinite sig cr g wg c >>=? \case
        CoSynth (TSizeSub _ b1) (TSizeSub _ b2) d -> Just (CoSynth b1 b2 (CSizeSubR d))
        _ -> Nothing
coSynthFinite sig cr g wg (I.CoDelayed s c1 c2) =
    bindMaybeDep2 (coSynthFinite sig cr g wg c1) (coSynthFinite sig cr g wg c2) $ \(CoSynth i1 i2 d1) (CoSynth f1 f2 d2) ->
        nominalAt sig cr g wg c1 i1 (sizeSortKind s) d1 LeftEnd >>=? \ki1 ->
            nominalAt sig cr g wg c1 i2 (sizeSortKind s) d1 RightEnd >>=? \ki2 ->
                nominalKind sig cr g wg c2 f1 d2 LeftEnd >>=? \case
                    SynthKind (KFun mf1 (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TSize) (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))) kf1 ->
                        hasKindWfKind sig lookupEntry (knownSignature cr) g f1 (KFun mf1 (kVal TSize) kType) wg kf1 >>=? \case
                            WfKFun kmf1 _ _ _ ->
                                nominalKind sig cr g wg c2 f2 d2 RightEnd >>=? \case
                                    SynthKind (KFun mf2 (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TSize) (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))) kf2 ->
                                        hasKindWfKind sig lookupEntry (knownSignature cr) g f2 (KFun mf2 (kVal TSize) kType) wg kf2 >>=? \case
                                            WfKFun kmf2 _ _ _ ->
                                                Just (CoSynth (TDelayed s mf1 i1 f1) (TDelayed s mf2 i2 f2) (CDelayed d1 d2 kmf1 kmf2 ki1 ki2 kf1 kf2))
                                    _ -> Nothing
                    _ -> Nothing
coSynthFinite sig cr g wg (I.CoDelayedSize r) =
    rcoSynthFinite sig cr g wg r >>=? \case
        RCoSynth (TDelayed _ _ i1 _) (TDelayed _ _ i2 _) d -> Just (CoSynth i1 i2 (CDelayedSize d))
        _ -> Nothing
coSynthFinite sig cr g wg (I.CoDelayedFn r) =
    rcoSynthFinite sig cr g wg r >>=? \case
        RCoSynth (TDelayed _ _ _ f1) (TDelayed _ _ _ f2) d -> Just (CoSynth f1 f2 (CDelayedFn d))
        _ -> Nothing
coSynthFinite sig cr g wg (I.CoSizeArr c1 c2) =
    bindMaybeDep2 (coSynthFinite sig cr g wg c1) (coSynthFinite sig cr g wg c2) $ \(CoSynth p1 p2 d1) (CoSynth b1 b2 d2) ->
        nominalAt sig cr g wg c1 p1 (KTy KClassSort (TTypeHead SortConstraint (TRepTuple []))) d1 LeftEnd >>=? \kp1 ->
            nominalAt sig cr g wg c1 p2 (KTy KClassSort (TTypeHead SortConstraint (TRepTuple []))) d1 RightEnd >>=? \kp2 ->
                nominalAt sig cr g wg c2 b1 kType d2 LeftEnd >>=? \kb1 ->
                    nominalAt sig cr g wg c2 b2 kType d2 RightEnd >>=? \kb2 ->
                        Just (CoSynth (TSizeArr p1 b1) (TSizeArr p2 b2) (CSizeArr d1 d2 kp1 kp2 kb1 kb2))
coSynthFinite sig cr g wg (I.CoSizeArrDom r) =
    rcoSynthFinite sig cr g wg r >>=? \case
        RCoSynth (TSizeArr p1 _) (TSizeArr p2 _) d -> Just (CoSynth p1 p2 (CSizeArrDom d))
        _ -> Nothing
coSynthFinite sig cr g wg (I.CoSizeArrCod c) =
    coSynthFinite sig cr g wg c >>=? \case
        CoSynth (TSizeArr _ b1) (TSizeArr _ b2) d -> Just (CoSynth b1 b2 (CSizeArrCod d))
        _ -> Nothing

-- | Recover the lifted result kind of an expression endpoint without re-entering 'Check'.
liftedEndKind :: foreach (sig :: Sig) (g :: List Entry) (e :: Expr) (r :: Ty) -> WfCtx sig g -> HasTypeM m sig g e r -> Maybe (HasKind sig g r KType)
liftedEndKind sig g e r wg de =
    isTrue (sourceResultForm e) Refl >>=? \Refl -> case sourceRuntime sig g e wg Refl de of
        SomeRuntimeType rt@(RuntimeType _ kr) -> case runtimeHeadOf sig g r rt of
            Is h -> eqTy h typeHeadLifted >>=? \Refl -> Just kr

-- | The two kinds of a kind coercion, with its derivation.
data KCoSynth (sig :: Sig) (g :: List Entry) (kco :: KCo) where
    KCoSynth :: foreach (k1 :: Kind) (k2 :: Kind) -> KCoHas sig g kco k1 k2 -> KCoSynth sig g kco

-- | Synthesize the endpoints of a kind coercion.
kcoSynth ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) (kco :: KCo) ->
    Maybe (KCoSynth sig g kco)
kcoSynth sig roles g kco = let cr = prepareRoles sig roles in validatedContext sig cr g >>=? \wg -> kcoSynthWithContext sig cr g wg kco

kcoSynthWithContext ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (kco :: KCo) ->
    Maybe (KCoSynth sig g kco)
kcoSynthWithContext sig cr g wg kco =
    I.elaborateKCo (lenCtx g) (lenCtx g) kco >>=? \(I.ImageKCo (Is scoped) Refl) ->
        kcoSynthFinite sig cr g wg scoped

-- | Check scope-indexed kind coercion syntax.
kcoSynthFinite :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (kco :: I.KCo (LocalScope g)) -> Maybe (KCoSynth sig g (I.forgetKCo kco))
kcoSynthFinite sig cr g wg (I.KCoRefl k) = wfFiniteKind sig cr g wg k >>=? \wk -> Just (KCoSynth (I.forgetK k) (I.forgetK k) (KCRefl wk))
kcoSynthFinite sig cr g wg (I.KCoSym kc) = kcoSynthFinite sig cr g wg kc >>=? \(KCoSynth k1 k2 d) -> Just (KCoSynth k2 k1 (KCSym d))
kcoSynthFinite sig cr g wg (I.KCoTrans kc1 kc2) =
    bindMaybeDep2
        (kcoSynthFinite sig cr g wg kc1)
        (kcoSynthFinite sig cr g wg kc2)
        (\(KCoSynth k1 k2 d1) (KCoSynth u1 u2 d2) -> eqKind k2 u1 >>=? \Refl -> Just (KCoSynth k1 u2 (KCTrans d1 d2)))
kcoSynthFinite sig cr g wg (I.KCoTy co) =
    coSynthFinite sig cr g wg co >>=? \(CoSynth a1 a2 d) ->
        ( indexDomainSort sig cr g wg co a1 d LeftEnd >>=? \wk1 ->
            indexDomainSort sig cr g wg co a2 d RightEnd >>=? \wk2 ->
                Just (KCoSynth (KTy KClassSort a1) (KTy KClassSort a2) (KCTySort wk1 wk2 d))
        )
            <|> ( indexDomain sig cr g wg co a1 d LeftEnd >>=? \(IndexDomain h1 wk1) ->
                    indexDomain sig cr g wg co a2 d RightEnd >>=? \(IndexDomain h2 wk2) ->
                        Just (KCoSynth (KTy (KClassVal h1) a1) (KTy (KClassVal h2) a2) (KCTy wk1 wk2 d))
                )
kcoSynthFinite sig cr g wg (I.KCoFunK cm kc1 kc2) =
    coSynthFinite sig cr g wg cm >>=? \(CoSynth m1 m2 dm) ->
        nominalAt sig cr g wg cm m1 (kVal TMatchability) dm LeftEnd >>=? \km1 ->
            nominalAt sig cr g wg cm m2 (kVal TMatchability) dm RightEnd >>=? \km2 ->
                kcoSynthFinite sig cr g wg kc1 >>=? \(KCoSynth k1a k2a d1) ->
                    sameKindTagDec k1a k2a >>=? \skt ->
                        kcoWfKind sig cr g wg kc1 k1a d1 LeftEnd >>=? \wk1 ->
                            kcoWfKind sig cr g wg kc1 k2a d1 RightEnd >>=? \wk2 ->
                                let g' = EType k1a : g
                                    wg' = ExtendCtx (TypeEntry wk1) wg
                                 in kcoSynthFinite sig cr g' wg' kc2 >>=? \(KCoSynth k1b k2b d2) ->
                                        kcoWfKind sig cr g' wg' kc2 k1b d2 LeftEnd >>=? \wkb1 ->
                                            kcoWfKind sig cr g' wg' kc2 k2b d2 RightEnd >>=? \wkb2 ->
                                                typeRetKindDec k1b >>=? \trk1 ->
                                                    typeRetKindDec k2b >>=? \trk2 ->
                                                        Just (KCoSynth (KFun m1 k1a k1b) (KFun m2 k2a (adjustFunBody k1a (I.forgetKCo kc1) k2b)) (KCFun skt dm km1 km2 d1 wk1 wk2 wkb1 wkb2 trk1 trk2 d2))
kcoSynthFinite sig cr g wg (I.KCoCoFun e1 e2 kc) =
    coSynthFinite sig cr g wg e1 >>=? \(CoSynth t1 t2 d1) ->
        coSynthFinite sig cr g wg e2 >>=? \(CoSynth s1 s2 d2) ->
            nominalKind sig cr g wg e1 t1 d1 LeftEnd >>=? \(SynthKind _ kt1) ->
                nominalKind sig cr g wg e2 s1 d2 LeftEnd >>=? \(SynthKind _ ks1) ->
                    nominalKind sig cr g wg e1 t2 d1 RightEnd >>=? \(SynthKind _ kt2) ->
                        nominalKind sig cr g wg e2 s2 d2 RightEnd >>=? \(SynthKind _ ks2) ->
                            let g' = ECoer t1 s1 : g
                                wg' = ExtendCtx (NomEntry kt1 ks1) wg
                             in kcoSynthFinite sig cr g' wg' kc >>=? \(KCoSynth kb1 kb2 dk) ->
                                    kcoWfKind sig cr g' wg' kc kb1 dk LeftEnd >>=? \wkb1 ->
                                        kcoWfKind sig cr g' wg' kc kb2 dk RightEnd >>=? \wkb2 ->
                                            typeRetKindDec kb1 >>=? \trk1 ->
                                                typeRetKindDec kb2 >>=? \trk2 ->
                                                    devoidKDec (True : []) (I.forgetKCo kc) >>=? \ad ->
                                                        let eta = CoTrans (CoTrans (shiftCo Zero (I.forgetCo e1)) (CoVar Zero)) (CoSym (shiftCo Zero (I.forgetCo e2)))
                                                         in Just (KCoSynth (KCoFun t1 s1 kb1) (KCoFun t2 s2 (instKindCo (shiftKind (Succ Zero) kb2) eta)) (KCCoFun kt1 ks1 kt2 ks2 wkb1 wkb2 trk1 trk2 d1 d2 dk ad))
kcoSynthFinite sig cr g wg (I.KCoAllDom rco) =
    rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth u1 u2 dr) ->
        kcoAllDomSynth u1 u2 dr
kcoSynthFinite sig cr g wg (I.KCoKind co) =
    coSynthFinite sig cr g wg co >>=? \(CoSynth t1 t2 d) ->
        nominalKind sig cr g wg co t1 d LeftEnd >>=? \(SynthKind k1 kt1) ->
            nominalKind sig cr g wg co t2 d RightEnd >>=? \(SynthKind k2 kt2) ->
                hasKindWfKind sig lookupEntry (knownSignature cr) g t1 k1 wg kt1 >>=? \wk1 ->
                    hasKindWfKind sig lookupEntry (knownSignature cr) g t2 k2 wg kt2 >>=? \wk2 ->
                        Just (KCoSynth k1 k2 (KCKind kt1 kt2 wk1 wk2 d))

-- | Check whether nominal application equality can be projected at two heads.
matchHeads :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) (f1 :: Ty) (f2 :: Ty) -> Maybe (MatchHeads sig g f1 f2)
matchHeads sig roles g f1 f2 =
    let cr = prepareRoles sig roles
     in validatedContext sig cr g >>=? \wg ->
            (rigidHead f1 >>=? \h1 -> rigidHead f2 >>=? \h2 -> Just (MHsRigid h1 h2))
                <|> ( synthKind sig cr g wg f1 >>=? \case
                        SynthKind (KFun (TTm (EMatch Matchable)) k1 k2) hk1 ->
                            synthKind sig cr g wg f2 >>=? \case
                                SynthKind (KFun (TTm (EMatch Matchable)) k1' k2') hk2 ->
                                    eqKind k1 k1' >>=? \Refl ->
                                        eqKind k2 k2' >>=? \Refl ->
                                            Just (MHsSameKind hk1 hk2)
                                _ -> Nothing
                        _ -> Nothing
                    )

-- | A projection decides rigid head pairs before inspecting arguments.
projectedHeads ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (co :: I.Co (LocalScope g)) (f1 :: Ty) (a1 :: Ty) (f2 :: Ty) (a2 :: Ty) ->
    CoHas sig g (I.forgetCo co) (TApp f1 a1) (TApp f2 a2) ->
    Maybe (MatchHeads sig g f1 f2)
projectedHeads sig cr g wg c f1 a1 f2 a2 dc =
    (rigidHead f1 >>=? \h1 -> rigidHead f2 >>=? \h2 -> Just (MHsRigid h1 h2))
        <|> ( projectedFunction sig cr g wg c f1 a1 dc LeftEnd >>=? \case
                SynthKind (KFun (TTm (EMatch Matchable)) k1 k2) hk1 ->
                    projectedFunction sig cr g wg c f2 a2 dc RightEnd >>=? \case
                        SynthKind (KFun (TTm (EMatch Matchable)) k1' k2') hk2 ->
                            eqKind k1 k1' >>=? \Refl ->
                                eqKind k2 k2' >>=? \Refl ->
                                    Just (MHsSameKind hk1 hk2)
                        _ -> Nothing
                _ -> Nothing
            )

-- | Reflexivity exposes the function operand without a demand for its argument.
projectedFunction ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (co :: I.Co (LocalScope g)) (f :: Ty) (x :: Ty) -> CoHas sig g (I.forgetCo co) a b -> End a b (TApp f x) -> Maybe (SynthKind sig g f)
projectedFunction sig cr g wg (I.CoRefl raw) f _ (CRefl _) side = case sameEndpoint side of
    Refl -> case raw of
        I.TApp h _ -> eqTy f (I.forgetTy h) >>=? \Refl -> synthFiniteKind sig cr g wg h
        _ -> Nothing
projectedFunction sig cr g wg (I.CoSym c) f x (CSym d) LeftEnd = projectedFunction sig cr g wg c f x d RightEnd
projectedFunction sig cr g wg (I.CoSym c) f x (CSym d) RightEnd = projectedFunction sig cr g wg c f x d LeftEnd
projectedFunction sig cr g wg (I.CoTrans c _) f x (CTrans d _) LeftEnd = projectedFunction sig cr g wg c f x d LeftEnd
projectedFunction sig cr g wg (I.CoTrans _ c) f x (CTrans _ d) RightEnd = projectedFunction sig cr g wg c f x d RightEnd
projectedFunction sig cr g wg c f x d side = functionKind sig g f <$> nominalKind sig cr g wg c (TApp f x) d side

-- | Left function decomposition of an application coercion.
coAppLSynth :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (c :: I.Co (LocalScope g)) (t1 :: Ty) (t2 :: Ty) -> CoHas sig g (I.forgetCo c) t1 t2 -> Maybe (CoSynth sig g (CoAppL (I.forgetCo c)))
coAppLSynth sig cr g wg c (TApp f1 a1) (TApp f2 a2) d =
    projectedHeads sig cr g wg c f1 a1 f2 a2 d >>=? \hs -> Just (CoSynth f1 f2 (CAppL hs d))
coAppLSynth _ _ _ _ _ _ _ _ = Nothing

-- | Right argument decomposition of an application coercion.
coAppRSynth :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (c :: I.Co (LocalScope g)) (t1 :: Ty) (t2 :: Ty) -> CoHas sig g (I.forgetCo c) t1 t2 -> Maybe (CoSynth sig g (CoAppR (I.forgetCo c)))
coAppRSynth sig cr g wg c (TApp f1 a1) (TApp f2 a2) d =
    projectedHeads sig cr g wg c f1 a1 f2 a2 d >>=? \hs -> Just (CoSynth a1 a2 (CAppR hs d))
coAppRSynth _ _ _ _ _ _ _ _ = Nothing

-- | Multiplicity decomposition of a nominal function coercion.
coSelMultSynth :: foreach (t1 :: Ty) (t2 :: Ty) -> CoHas sig g co t1 t2 -> Maybe (CoSynth sig g (CoSelMult co))
coSelMultSynth t1 t2 d =
    someFun t1 >>=? \(SomeFun _ mp1 _ _ v1) ->
        someFun t2 >>=? \(SomeFun _ mp2 _ _ v2) -> Just (CoSynth mp1 mp2 (CSelMult v1 v2 d))

-- | Multiplicity decomposition of a representational function coercion.
coSelMultRSynth :: foreach (t1 :: Ty) (t2 :: Ty) -> RCoHas sig g rco t1 t2 -> Maybe (CoSynth sig g (CoSelMultR rco))
coSelMultRSynth t1 t2 d =
    someFun t1 >>=? \(SomeFun _ mp1 _ _ v1) ->
        someFun t2 >>=? \(SomeFun _ mp2 _ _ v2) -> Just (CoSynth mp1 mp2 (CSelMultR v1 v2 d))

-- | Domain decomposition of a nominal dependent function coercion.
coPiDomSynth :: foreach (t1 :: Ty) (t2 :: Ty) -> CoHas sig g co t1 t2 -> Maybe (CoSynth sig g (CoPiDom co))
coPiDomSynth (TPi _ _ _ a1 _) (TPi _ _ _ a2 _) d = Just (CoSynth a1 a2 (CPiDom d))
coPiDomSynth _ _ _ = Nothing

-- | Domain decomposition of a nominal arrow coercion.
coDomSynth :: foreach (t1 :: Ty) (t2 :: Ty) -> CoHas sig g co t1 t2 -> Maybe (CoSynth sig g (CoDom co))
coDomSynth t1 t2 d =
    someFun t1 >>=? \(SomeFun _ _ a1 _ v1) ->
        someFun t2 >>=? \(SomeFun _ _ a2 _ v2) -> Just (CoSynth a1 a2 (CDom v1 v2 d))

-- | Codomain decomposition of a nominal arrow coercion.
coCodSynth ::
    foreach (t1 :: Ty) (t2 :: Ty) ->
    CoHas sig g co t1 t2 ->
    Maybe (CoSynth sig g (CoCod co))
coCodSynth (TArr _ _ _ _ _ _ b1) (TArr _ _ _ _ _ _ b2) d = Just (CoSynth b1 b2 (CCod d))
coCodSynth _ _ _ = Nothing

-- | Lift a nominal equality between well-kinded universal types.
coExistsSynth ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (flag :: ExistsFlag) (scoped :: I.Co (LocalScope g)) (t1 :: Ty) (t2 :: Ty) ->
    CoHas sig g (I.forgetCo scoped) t1 t2 ->
    Maybe (CoSynth sig g (CoExists flag (I.forgetCo scoped)))
coExistsSynth sig cr g wg flag scoped (TAll ModeP (TTm (EMatch Unmatchable)) k1 b1) (TAll ModeP (TTm (EMatch Unmatchable)) k2 b2) d =
    bindMaybeDep2
        (nominalAt sig cr g wg scoped (TAll ModeP (TTm (EMatch Unmatchable)) k1 b1) kType d LeftEnd)
        (nominalAt sig cr g wg scoped (TAll ModeP (TTm (EMatch Unmatchable)) k2 b2) kType d RightEnd)
        (\h1 h2 -> Just (CoSynth (TExists flag k1 b1) (TExists flag k2 b2) (CExists d h1 h2)))
coExistsSynth _ _ _ _ _ _ _ _ _ = Nothing

-- | Instantiation of a nominal universal coercion at a nominal argument coercion.
coInstSynth ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (arg :: I.Co (LocalScope g)) (t1 :: Ty) (t2 :: Ty) (a1 :: Ty) (a2 :: Ty) ->
    CoHas sig g co t1 t2 ->
    CoHas sig g (I.forgetCo arg) a1 a2 ->
    Maybe (CoSynth sig g (CoInst co (I.forgetCo arg)))
coInstSynth sig cr g wg arg (TAll _ _ k1 b1) (TAll _ _ k2 b2) a1 a2 d darg = case arg of
    I.CoRefl raw -> case darg of
        CRefl hk -> case eqKind k1 k2 of
            Just Refl ->
                -- These term forms use synthesis in checkFiniteWithRuntime.
                let reuse = case raw of
                        I.TTm (I.EApp _ _) -> True
                        I.TTm (I.EFix _ _) -> True
                        _ -> False
                    checked = checkFiniteKind sig cr g wg raw k1
                    kindAt =
                        if reuse
                            then case kindOfD sig g (I.forgetTy raw) hk of
                                Is k -> case eqKind k1 k of
                                    Just Refl -> Just hk
                                    Nothing -> checked
                            else checked
                 in kindAt >>=? \kt ->
                        Just (CoSynth (instTy b1 a1) (instTy b2 a2) (CInst d darg kt kt))
            Nothing ->
                bindMaybeDep2
                    (checkFiniteKind sig cr g wg raw k1)
                    (checkFiniteKind sig cr g wg raw k2)
                    (\kt1 kt2 -> Just (CoSynth (instTy b1 a1) (instTy b2 a2) (CInst d darg kt1 kt2)))
    _ ->
        bindMaybeDep2
            (nominalAt sig cr g wg arg a1 k1 darg LeftEnd)
            (nominalAt sig cr g wg arg a2 k2 darg RightEnd)
            (\kt1 kt2 -> Just (CoSynth (instTy b1 a1) (instTy b2 a2) (CInst d darg kt1 kt2)))
coInstSynth _ _ _ _ _ _ _ _ _ _ _ = Nothing

-- | Instantiation of a nominal retained function coercion at a nominal argument coercion.
coInstRSynth ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (arg :: I.Co (LocalScope g)) (t1 :: Ty) (t2 :: Ty) (a1 :: Ty) (a2 :: Ty) ->
    CoHas sig g co t1 t2 ->
    CoHas sig g (I.forgetCo arg) a1 a2 ->
    Maybe (CoSynth sig g (CoInstR co (I.forgetCo arg)))
coInstRSynth sig cr g wg arg (TPi _ _ _ d1 b1) (TPi _ _ _ d2 b2) a1 a2 d darg = case arg of
    I.CoRefl raw -> case darg of
        CRefl _ -> case eqTy d1 d2 of
            Just Refl ->
                checkFiniteKind sig cr g wg raw (kVal d1) >>=? \kt ->
                    Just (CoSynth (instTy b1 a1) (instTy b2 a2) (CInstR d darg kt kt))
            Nothing ->
                bindMaybeDep2
                    (checkFiniteKind sig cr g wg raw (kVal d1))
                    (checkFiniteKind sig cr g wg raw (kVal d2))
                    (\kt1 kt2 -> Just (CoSynth (instTy b1 a1) (instTy b2 a2) (CInstR d darg kt1 kt2)))
    _ ->
        bindMaybeDep2
            (nominalAt sig cr g wg arg a1 (kVal d1) darg LeftEnd)
            (nominalAt sig cr g wg arg a2 (kVal d2) darg RightEnd)
            (\kt1 kt2 -> Just (CoSynth (instTy b1 a1) (instTy b2 a2) (CInstR d darg kt1 kt2)))
coInstRSynth _ _ _ _ _ _ _ _ _ _ _ = Nothing

-- | Instantiation of a nominal coercion-arrow coercion at two evidence coercions.
coCoInstSynth ::
    foreach (c1 :: Co) (c2 :: Co) (t1 :: Ty) (t2 :: Ty) (u1 :: Ty) (v1 :: Ty) (u2 :: Ty) (v2 :: Ty) ->
    CoHas sig g co t1 t2 ->
    CoHas sig g c1 u1 v1 ->
    CoHas sig g c2 u2 v2 ->
    Maybe (CoSynth sig g (CoCoInst co c1 c2))
coCoInstSynth c1 c2 (TCoArr _ _ l1 r1 b1) (TCoArr _ _ l2 r2 b2) u1 v1 u2 v2 d d1 d2 =
    eqTy u1 l1 >>=? \Refl ->
        eqTy v1 r1 >>=? \Refl ->
            eqTy u2 l2 >>=? \Refl ->
                eqTy v2 r2 >>=? \Refl ->
                    Just (CoSynth (instCo b1 c1) (instCo b2 c2) (CCoInst d d1 d2))
coCoInstSynth _ _ _ _ _ _ _ _ _ _ _ = Nothing

-- | Heterogeneous nominal coherence coercion on a value-kinded type.
coGReflSynth ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (t :: I.Ty (LocalScope g)) (co :: I.Co (LocalScope g)) (k :: Kind) ->
    HasKind sig g (I.forgetTy t) k ->
    Maybe (CoSynth sig g (I.forgetCo co)) ->
    Maybe (CoSynth sig g (CoGRefl (I.forgetTy t) (I.forgetCo co)))
coGReflSynth sig cr g wg t co (KTy (KClassVal _) a1) kt child =
    child >>=? \(CoSynth u1 u2 dco) ->
        eqTy a1 u1 >>=? \Refl ->
            coherentTerm sig cr g wg t co kt dco >>=? \(TypedSynth _ a2 de rt2) ->
                eqTy a2 u2 >>=? \Refl ->
                    Just (CoSynth (I.forgetTy t) (TTm (ECast (unreflect (I.forgetTy t)) (I.forgetCo co))) (CGRefl kt dco (KTm de rt2 Refl)))
coGReflSynth _ _ _ _ _ _ _ _ _ = Nothing

-- | The types of a decomposition: the arguments at a position.
nthSynth :: foreach (k :: Nat) (t1 :: Ty) (t2 :: Ty) -> CoHas sig g co t1 t2 -> Maybe (CoSynth sig g (CoNth k co))
nthSynth k (TPro _ _ _ fs1) (TPro _ _ _ fs2) dco =
    bindMaybeDep2
        (lookupAt fs1 k)
        (lookupAt fs2 k)
        (\(Found u1 l1) (Found u2 l2) -> Just (CoSynth u1 u2 (CNthPro dco l1 l2)))
nthSynth k t1 t2 dco = nthConSynth k dco (tConSpine t1) Refl (tConSpine t2) Refl

-- | See 'nthSynth'.
nthConSynth ::
    foreach (k :: Nat) ->
    CoHas sig g co t1 t2 ->
    foreach (sp1 :: ConSpine) ->
    sp1 :~: tConSpine t1 ->
    foreach (sp2 :: ConSpine) ->
    sp2 :~: tConSpine t2 ->
    Maybe (CoSynth sig g (CoNth k co))
nthConSynth k dco (IsConSpine _ ts1) Refl (IsConSpine _ ts2) Refl =
    bindMaybeDep2
        (lookupAt ts1 k)
        (lookupAt ts2 k)
        (\(Found u1 l1) (Found u2 l2) -> Just (CoSynth u1 u2 (CNthCon dco Refl Refl l1 l2)))
nthConSynth _ _ _ _ _ _ = Nothing

-- | A looked-up slot type at position @k@, with its 'SlotAt' witness.
data FoundSlot (slots :: List Slot) (k :: Nat) where
    FoundSlot :: foreach (f :: Ty) (r :: Role) -> SlotAt slots k f r -> FoundSlot slots k

-- | Locate slot type @k@ in a constructor telescope.
findSlot :: foreach (slots :: List Slot) (k :: Nat) -> Maybe (FoundSlot slots k)
findSlot [] _ = Nothing
findSlot (SEx (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) : slots) k =
    findSlot slots k >>=? \(FoundSlot f r sa) -> Just (FoundSlot f r (SAExTThere sa))
findSlot (SEx (KTy KClassSort h) : slots) k =
    isFalse (isLiftedTypeHead h) Refl >>=? \notL -> case k of
        Zero -> Just (FoundSlot (TAll ModeP (TTm (EMatch Unmatchable)) (KTy KClassSort h) unitBody) RNom (SAExArrHere (HKType notL)))
        Succ k' -> findSlot slots k' >>=? \(FoundSlot f r sa) -> Just (FoundSlot f r (SAExArrThere (HKType notL) sa))
findSlot (SEx (KTy (KClassVal _) f) : _) Zero = Just (FoundSlot f RNom SAExKHere)
findSlot (SEx (KTy (KClassVal _) _) : slots) (Succ k) = findSlot slots k >>=? \(FoundSlot f r sa) -> Just (FoundSlot f r (SAExKThere sa))
findSlot (SEx (KFun m k1 k2) : _) Zero =
    Just (FoundSlot (TAll ModeP (TTm (EMatch Unmatchable)) (KFun m k1 k2) unitBody) RNom (SAExArrHere HKFun))
findSlot (SEx (KFun _ _ _) : slots) (Succ k) = findSlot slots k >>=? \(FoundSlot f r sa) -> Just (FoundSlot f r (SAExArrThere HKFun sa))
findSlot (SEx (KCoFun t1 t2 k2) : _) Zero =
    Just (FoundSlot (TAll ModeP (TTm (EMatch Unmatchable)) (KCoFun t1 t2 k2) unitBody) RNom (SAExArrHere HKCoFun))
findSlot (SEx (KCoFun _ _ _) : slots) (Succ k) = findSlot slots k >>=? \(FoundSlot f r sa) -> Just (FoundSlot f r (SAExArrThere HKCoFun sa))
findSlot (SEq _ _ (MkEqn l _) : _) Zero = Just (FoundSlot l RNom SAEqL)
findSlot (SEqR (MkEqn l _) : _) Zero = Just (FoundSlot l RRep SAEqLRep)
findSlot (SEq _ _ (MkEqn _ rt) : _) (Succ Zero) = Just (FoundSlot rt RNom SAEqR)
findSlot (SEqR (MkEqn _ rt) : _) (Succ Zero) = Just (FoundSlot rt RRep SAEqRRep)
findSlot (SEq _ _ (MkEqn _ _) : slots) (Succ (Succ k)) = findSlot slots k >>=? \(FoundSlot f r sa) -> Just (FoundSlot f r (SAEqThere sa))
findSlot (SEqR (MkEqn _ _) : slots) (Succ (Succ k)) = findSlot slots k >>=? \(FoundSlot f r sa) -> Just (FoundSlot f r (SAEqThereRep sa))
findSlot (SPrimField _ : _) Zero = Nothing
findSlot (SField _ f : _) Zero = Just (FoundSlot f RRep SAFieldHere)
findSlot (SField _ _ : slots) (Succ k) = findSlot slots k >>=? \(FoundSlot f r sa) -> Just (FoundSlot f r (SAFieldThere sa))
findSlot (SPrimField _ : slots) (Succ k) = findSlot slots k >>=? \(FoundSlot f r sa) -> Just (FoundSlot f r (SAPrimThere sa))
findSlot (SSizeOrd _ _ l _ : _) Zero = Just (FoundSlot l RNom SASizeOrdL)
findSlot (SSizeOrd _ _ _ rt : _) (Succ Zero) = Just (FoundSlot rt RNom SASizeOrdR)
findSlot (SSizeOrd _ _ _ _ : slots) (Succ (Succ k)) = findSlot slots k >>=? \(FoundSlot f r sa) -> Just (FoundSlot f r (SASizeOrdThere sa))

-- | Match a retained @Maybe Ty@ against @Just@, retaining the equality.
data IsJust (m :: Maybe Ty) where
    IsJust :: foreach (t :: Ty) -> m :~: Just t -> IsJust m

-- | See 'IsJust'.
isJust :: foreach (m :: Maybe Ty) -> Maybe (IsJust m)
isJust Nothing = Nothing
isJust (Just t) = Just (IsJust t Refl)

-- | The field declaration shared by the two datatype endpoints.
data FieldSlot sig j k a b where
    FieldSlot ::
        Is as ->
        Is bs ->
        Is ks ->
        Is slots ->
        Is r ->
        tConSpine a :~: IsConSpine d as ->
        tConSpine b :~: IsConSpine d bs ->
        LookupAlg sig d ks cs ->
        Lookup cs j (MkCon slots) ->
        SlotAt slots k f r ->
        FieldSlot sig j k a b

-- | Look up one slot after checking both endpoints have the same datatype head.
fieldSlot :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (j :: Nat) (k :: Nat) (a :: Ty) (b :: Ty) -> Maybe (FieldSlot sig j k a b)
fieldSlot sig cr j k a b = case Is (tConSpine a) of
    Is (IsConSpine d as) -> case Is (tConSpine b) of
        Is (IsConSpine e bs) -> bindDecMaybe (decEqNat d e) $ \Refl ->
            lookupAlgEntry sig cr d >>=? \(FoundAlg _ ks cs ld alg ctbl) ->
                lookupConTable cs alg ctbl j >>=? \(Found (MkCon slots) lc) ->
                    findSlot slots k >>=? \(FoundSlot _ r sa) ->
                        Just (FieldSlot (Is as) (Is bs) (Is ks) (Is slots) (Is r) Refl Refl (LookupAlg ld alg) lc sa)
        _ -> Nothing
    _ -> Nothing

-- | The types of a nominal slot coercion extracted from a representational coercion.
fieldRSynth ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (j :: Nat) (k :: Nat) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (rco :: RCo) (t1 :: Ty) (t2 :: Ty) ->
    RCoHas sig g rco t1 t2 ->
    (foreach (ss :: List Slot) (env :: List Arg) -> Maybe (SlotsOkM Irrel sig g ss xs kos es env)) ->
    Maybe (CoSynth sig g (CoFieldR j k xs kos es rco))
fieldRSynth sig cr j k xs kos es rco t1 t2 dc arguments =
    fieldSlot sig cr j k t1 t2 >>=? \(FieldSlot (Is as) (Is bs) (Is ks) (Is slots) (Is role) le re ld lc sa) -> case role of
        RNom ->
            checkSameLenKinds ks as >>=? \sl1 ->
                checkSameLenKinds ks bs >>=? \sl2 ->
                    arguments slots (tyArgs (revTys as)) >>=? \ok ->
                        isJust (instSlotAt slots k (tyArgs (revTys as)) xs kos es) >>=? \(IsJust a left) ->
                            let pushedTypes = pushXsOrdR (slotOrder slots) j rco xs Zero xs kos es
                                pushedCos = pushKosOrdR (slotOrder slots) j rco xs Zero kos es kos es
                                pushedTerms = pushEsOrdR (slotOrder slots) j rco xs Zero kos es kos es
                             in isJust (instSlotAt slots k (tyArgs (revTys bs)) pushedTypes pushedCos pushedTerms) >>=? \(IsJust b right) ->
                                    Just (CoSynth a b (CFieldR dc le re ld lc sl1 sl2 sa ok left right))
        _ -> Nothing

-- | Left nominal endpoint decomposition of a coercion-arrow representational coercion.
coArrLSynth ::
    foreach (t1 :: Ty) (t2 :: Ty) ->
    RCoHas sig g rco t1 t2 ->
    Maybe (CoSynth sig g (CoCoArrL rco))
coArrLSynth (TCoArr _ _ a1 _ _) (TCoArr _ _ b1 _ _) drco = Just (CoSynth a1 b1 (CCoArrL drco))
coArrLSynth _ _ _ = Nothing

rcoArrLSynth ::
    foreach (t1 :: Ty) (t2 :: Ty) ->
    RCoHas sig g rco t1 t2 ->
    Maybe (RCoSynth sig g (RCoRCoArrL rco))
rcoArrLSynth (TCoArrR a1 _ _) (TCoArrR b1 _ _) drco = Just (RCoSynth a1 b1 (RCCoArrLR drco))
rcoArrLSynth _ _ _ = Nothing

-- | Right nominal endpoint decomposition of a coercion-arrow representational coercion.
coArrRSynth ::
    foreach (t1 :: Ty) (t2 :: Ty) ->
    RCoHas sig g rco t1 t2 ->
    Maybe (CoSynth sig g (CoCoArrR rco))
coArrRSynth (TCoArr _ _ _ a2 _) (TCoArr _ _ _ b2 _) drco = Just (CoSynth a2 b2 (CCoArrR drco))
coArrRSynth _ _ _ = Nothing

rcoArrRSynth ::
    foreach (t1 :: Ty) (t2 :: Ty) ->
    RCoHas sig g rco t1 t2 ->
    Maybe (RCoSynth sig g (RCoRCoArrR rco))
rcoArrRSynth (TCoArrR _ a2 _) (TCoArrR _ b2 _) drco = Just (RCoSynth a2 b2 (RCCoArrRR drco))
rcoArrRSynth _ _ _ = Nothing

-- | Term-kinded or sort-kinded domain extraction from a kind coercion.
coKindDomSynth ::
    foreach (k1 :: Kind) (k2 :: Kind) ->
    KCoHas sig g kco k1 k2 ->
    Maybe (CoSynth sig g (CoKindDom kco))
coKindDomSynth (KTy (KClassVal _) a1) (KTy (KClassVal _) a2) dk = Just (CoSynth a1 a2 (CKindDom dk))
coKindDomSynth (KTy KClassSort h1) (KTy KClassSort h2) dk = Just (CoSynth h1 h2 (CKindDomSort dk))
coKindDomSynth _ _ _ = Nothing

-- | Binder-kind extraction from a universal representational coercion.
kcoAllDomSynth ::
    foreach (t1 :: Ty) (t2 :: Ty) ->
    RCoHas sig g rco t1 t2 ->
    Maybe (KCoSynth sig g (KCoAllDom rco))
kcoAllDomSynth (TAll _ _ k1 _) (TAll _ _ k2 _) drco = Just (KCoSynth k1 k2 (KCAllDom drco))
kcoAllDomSynth _ _ _ = Nothing

-- | A list of coercions with their types.
data CoArgsSynth (sig :: Sig) (g :: List Entry) (kos :: List Co) where
    CoArgsSynth :: foreach (ts1 :: List Ty) (ts2 :: List Ty) -> CoArgs sig g kos ts1 ts2 -> CoArgsSynth sig g kos

-- | 'coSynth' on each coercion of a list.
coArgsSynth :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (kos :: List (I.Co (LocalScope g))) -> Maybe (CoArgsSynth sig g (I.forgetCos kos))
coArgsSynth _ _ _ _ [] = Just (CoArgsSynth [] [] CoArgsNil)
coArgsSynth sig cr g wg (co : kos) =
    bindMaybeDep2
        (coSynthFinite sig cr g wg co)
        (coArgsSynth sig cr g wg kos)
        (\(CoSynth t1 t2 k) (CoArgsSynth ts1 ts2 ks) -> Just (CoArgsSynth (t1 : ts1) (t2 : ts2) (CoArgsCons k ks)))

-- | A type with a derivation.
data Synth (sig :: Sig) (g :: List Entry) (e :: Expr) where
    Synth :: foreach (a :: Ty) -> HasType sig g e a -> Synth sig g e

-- | A type with a derivation at evaluation mode @m@.
data SynthM (m :: EvalMode) (sig :: Sig) (g :: List Entry) (e :: Expr) where
    SynthM :: foreach (a :: Ty) -> HasTypeM m sig g e a -> SynthM m sig g e

-- | Check raw scope before synthesizing the type of an expression.
synth :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) (e :: Expr) -> Maybe (Synth sig g e)
synth sig roles g e = let cr = prepareRoles sig roles in validatedContext sig cr g >>=? \wg -> synthWithContext sig cr g wg e

synthWithContext :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (e :: Expr) -> Maybe (Synth sig g e)
synthWithContext sig cr g wg e =
    I.elaborateE (lenCtx g) (lenCtx g) e >>=? \(I.ImageE (Is scoped) Refl) ->
        synthFinite SRuntime sig cr g wg scoped >>=? \(SynthM a d) -> Just (Synth a d)

-- | Relevance preserves the length of the context.
relCtxLength :: foreach (g :: List Entry) -> lenCtx (relCtx g) :~: lenCtx g
relCtxLength [] = Refl
relCtxLength (_ : g) = case relCtxLength g of Refl -> Refl

-- | Check an index expression with all term variables available.
synthRelevant :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (e :: I.Expr (LocalScope g)) -> Maybe (SynthM Irrel sig (relCtx g) (I.forgetE e))
synthRelevant sig cr g wg e = case relCtxLength g of
    Refl -> synthFinite SIrrel sig cr (relCtx g) (relWfCtx g wg) e

-- | Check an index expression with its runtime sort in the relevant context.
synthRelevantScoped :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (e :: I.Expr (LocalScope g)) -> Maybe (TypedSynthM Irrel sig (relCtx g) (I.forgetE e))
synthRelevantScoped sig cr g wg e = case relCtxLength g of
    Refl -> synthScoped SIrrel sig cr (relCtx g) (relWfCtx g wg) e

-- | A term and the runtime sort of its synthesized type.
data TypedSynthM (m :: EvalMode) sig g e where
    TypedSynth :: foreach (h :: Ty) (a :: Ty) -> HasTypeM m sig g e a -> RuntimeType sig g h a -> TypedSynthM m sig g e

-- | Establish local declaration regularity in telescope order.
validatedContext :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) -> Maybe (WfCtx sig g)
validatedContext _ _ [] = Just EmptyCtx
validatedContext sig cr (en : g) =
    validatedContext sig cr g >>=? \wg -> case en of
        EType k -> wfKindWithContext sig cr g wg k >>=? \wk -> Just (ExtendCtx (TypeEntry wk) wg)
        ETerm a -> rawRuntime sig cr g wg a >>=? \ka -> Just (ExtendCtx (TermEntry ka) wg)
        ERet a -> rawRuntime sig cr g wg a >>=? \ka -> Just (ExtendCtx (RetEntry ka) wg)
        ETypeR a -> rawRuntime sig cr g wg a >>=? \ka -> Just (ExtendCtx (RelevantEntry ka) wg)
        ECoer a b -> synthKind sig cr g wg a >>=? \(SynthKind _ ka) -> synthKind sig cr g wg b >>=? \(SynthKind _ kb) -> Just (ExtendCtx (NomEntry ka kb) wg)
        ECoerR a b ->
            rawRuntime sig cr g wg a >>=? \(SomeRuntimeType ra@(RuntimeType _ _)) ->
                rawRuntime sig cr g wg b >>=? \(SomeRuntimeType rb@(RuntimeType _ _)) ->
                    case (runtimeHeadOf sig g a ra, runtimeHeadOf sig g b rb) of
                        (Is h1, Is h2) -> eqTy h1 h2 >>=? \Refl -> Just (ExtendCtx (RepEntry ra rb) wg)
        ESizeOrd p -> isSizeOrdPredDec p >>=? \isp -> checkKindWithContext sig cr g wg p (KTy KClassSort (TTypeHead SortConstraint (TRepTuple []))) >>=? \kp -> Just (ExtendCtx (SizeOrdEntry isp kp) wg)
        ESizeSub a b -> bindMaybeDep2 (checkKindWithContext sig cr g wg a kType) (checkKindWithContext sig cr g wg b kType) (\ka kb -> Just (ExtendCtx (SizeSubEntry ka kb) wg))

rawRuntime :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (a :: Ty) -> Maybe (SomeRuntimeType sig g a)
rawRuntime sig cr g wg a =
    I.elaborateTy (lenCtx g) (lenCtx g) a >>=? \(I.ImageTy (Is scoped) Refl) ->
        checkRuntimeType sig cr g wg scoped

-- | Project the checked body of an existential schema under its witness binder.
schemaBodyKind :: HasKind sig g (TExists f k b) KType -> HasKind sig (EType k : g) b KType
schemaBodyKind (KExists _ body) = body

-- | Extend the context with the witness and field of a known existential schema.
packageContext :: WfCtx sig g -> HasKind sig g (TExists f k b) KType -> WfCtx sig (ETerm b : EType k : g)
packageContext wg (KExists wk kb) = ExtendCtx (TermEntry (SomeRuntimeType (liftedResult kb))) (ExtendCtx (TypeEntry wk) wg)

-- | Enter the witness scope of an existential schema.
witnessContext :: WfCtx sig g -> HasKind sig g (TExists f k b) KType -> WfCtx sig (EType k : g)
witnessContext wg (KExists wk _) = ExtendCtx (TypeEntry wk) wg

-- | Enter both witness scopes of a nested opening.
nestedContext :: WfCtx sig g -> HasKind sig g (TExists f k1 (TExists h k2 b)) KType -> WfCtx sig (EType k2 : EType k1 : g)
nestedContext wg (KExists wk1 (KExists wk2 _)) = ExtendCtx (TypeEntry wk2) (ExtendCtx (TypeEntry wk1) wg)

-- | Form a package only after checking its schema, witness, and payload in order.
formPack ::
    Maybe (HasKind sig g (TExists f k b) KType) ->
    Maybe (HasKind sig g w k) ->
    Maybe (HasTypeM m sig g e (instTy b w)) ->
    (HasKind sig g (TExists f k b) KType -> HasKind sig g w k -> HasTypeM m sig g (EPack (TExists f k b) w e) (TExists f k b) -> Maybe a) ->
    Maybe a
formPack schema witness payload use = schema >>=? \ks -> witness >>=? \kw -> payload >>=? \de -> use ks kw (TyPack ks kw de)

-- | A datatype scrutinee and the kind proof for its actual arguments.
data ConScrutineeM (m :: EvalMode) sig g e where
    ConScrutinee :: foreach (d :: Nat) (ts :: List Ty) -> HasTypeM m sig g e (tConApp d ts) -> HasKind sig g (tConApp d ts) KType -> ConScrutineeM m sig g e

conScrutinee :: foreach (sig :: Sig) (g :: List Entry) (t :: Ty) -> HasTypeM m sig g e t -> RuntimeType sig g h t -> Maybe (ConScrutineeM m sig g e)
conScrutinee sig g t de rt@(RuntimeType _ kt) = case runtimeHeadOf sig g t rt of
    Is h ->
        eqTy h typeHeadLifted >>=? \Refl -> case Is (tConSpine t) of
            Is (IsConSpine d ts) -> case tConSpineSound t Refl of Refl -> Just (ConScrutinee d ts de kt)
            _ -> Nothing

{- | Drop a fresh term binder from a runtime sort without re-entering the checker.
Use 'lowerFreshTerm' when the domain is lifted so ordinary lambdas avoid
strengthening large derivations through 'runtimeStrengthenShift'.
-}
lowerFreshRuntime ::
    foreach (sig :: Sig) (g :: List Entry) (a :: Ty) (b :: Ty) ->
    RuntimeType sig g ha a ->
    FreshTy Zero b ->
    RuntimeType sig (ETerm a : g) hb b ->
    Maybe (SomeRuntimeType sig g (lowerTy b))
lowerFreshRuntime sig g a b rta@(RuntimeType _ ka) fr rtb = case runtimeHeadOf sig g a rta of
    Is h -> case eqTy h typeHeadLifted of
        Just Refl -> Just (lowerFreshTerm sig g a b ka fr rtb)
        Nothing ->
            eqTy b (shiftTy Zero (lowerTy b)) >>=? \Refl ->
                case runtimeStrengthenShift sig Zero g (lowerTy b) InsZ rtb of
                    StrengthenRuntime _ _ _ rb' -> Just (SomeRuntimeType rb')

-- | Check the elements of an unboxed tuple against already-checked representations and types.
checkFiniteUTupleExprs ::
    SMode m ->
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (rs :: List Ty) (ts :: List Ty) ->
    KUTupleTys sig g rs ts ->
    foreach (es :: List (I.Expr (LocalScope g))) ->
    Maybe (UTupleExprsOkM m sig g rs ts (I.forgetEs es))
checkFiniteUTupleExprs _ _ _ _ _ [] [] KUTupleTysNil [] = Just UTupleNil
checkFiniteUTupleExprs mode sig cr g wg (_ : rs) (t : ts) (KUTupleTysCons kr kt kuts) (e : es) =
    checkFinite mode sig cr g wg e t >>=? \de ->
        checkFiniteUTupleExprs mode sig cr g wg rs ts kuts es >>=? \rest ->
            Just (UTupleCons kr kt de rest)
checkFiniteUTupleExprs _ _ _ _ _ _ _ _ _ = Nothing

-- | Check each branch of an unboxed sum case at its corresponding alternative representation and type.
checkFiniteUSumAlts ::
    SMode m ->
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (rs :: List Ty) (ts :: List Ty) (hr :: Ty) (r :: Ty) (arms :: List (I.Expr (LocalScope g))) ->
    Maybe (USumAltsOkM m sig g rs ts hr r (I.forgetEs arms))
checkFiniteUSumAlts _ _ _ _ _ [] [] _ _ [] = Just USumAltsNil
checkFiniteUSumAlts mode sig cr g wg (rep : rs) (t : ts) hr r (arm : arms) =
    checkFinite mode sig cr g wg arm (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TTypeHead SortType rep) hr t r) >>=? \darm ->
        checkFiniteUSumAlts mode sig cr g wg rs ts hr r arms >>=? \rest ->
            Just (USumAltsCons darm rest)
checkFiniteUSumAlts _ _ _ _ _ _ _ _ _ _ = Nothing

-- | Check raw context entries before starting inference.
synthFinite :: SMode m -> foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (e :: I.Expr (LocalScope g)) -> Maybe (SynthM m sig g (I.forgetE e))
synthFinite mode sig cr g wg e = synthScoped mode sig cr g wg e >>=? \(TypedSynth _ t d _) -> Just (SynthM t d)

-- | Infer a term type and its runtime sort in a checked telescope.
synthScoped :: SMode m -> foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (e :: I.Expr (LocalScope g)) -> Maybe (TypedSynthM m sig g (I.forgetE e))
synthScoped _ _ _ _ _ (I.EMatch _) = Just (TypedSynth typeHeadLifted TMatchability TyMatch (liftedResult KMatchability))
synthScoped _ _ _ _ _ I.EMultOne = Just (TypedSynth typeHeadLifted TMultiplicity TyMultOne (liftedResult KMultiplicity))
synthScoped _ _ _ _ _ I.EMultMany = Just (TypedSynth typeHeadLifted TMultiplicity TyMultMany (liftedResult KMultiplicity))
synthScoped mode sig cr g wg (I.EMultMul p q) =
    bindMaybeDep2 (checkFinite mode sig cr g wg p TMultiplicity) (checkFinite mode sig cr g wg q TMultiplicity) $ \dp dq ->
        Just (TypedSynth typeHeadLifted TMultiplicity (TyMultMul dp dq) (liftedResult KMultiplicity))
synthScoped _ _ _ _ _ I.ESize0 = Just (TypedSynth typeHeadLifted TSize TySize0 (liftedResult KSize))
synthScoped mode sig cr g wg (I.ESizeUp i) =
    checkFinite mode sig cr g wg i TSize >>=? \di -> Just (TypedSynth typeHeadLifted TSize (TySizeUp di) (liftedResult KSize))
synthScoped mode sig cr g wg (I.ESizeMax i j) =
    bindMaybeDep2 (checkFinite mode sig cr g wg i TSize) (checkFinite mode sig cr g wg j TSize) $ \di dj ->
        Just (TypedSynth typeHeadLifted TSize (TySizeMax di dj) (liftedResult KSize))
synthScoped mode sig cr g wg (I.ESizeFin i) =
    checkFinite mode sig cr g wg i TSize >>=? \di -> Just (TypedSynth typeHeadLifted TExtSize (TySizeFin di) (liftedResult KExtSize))
synthScoped _ _ _ _ _ I.ESizeInfty = Just (TypedSynth typeHeadLifted TExtSize TySizeInfty (liftedResult KExtSize))
synthScoped _ sig _ g wg (I.EVar x) =
    case lookupFinite g x of
        FoundEntry en l ->
            case en of
                ETerm a -> case lookupTermRuntime sig g wg l of
                    SomeRuntimeType rt -> case runtimeHeadOf sig g a rt of
                        Is h -> Just (TypedSynth h a (TyVar l) rt)
                ERet a -> case lookupRetRuntime sig g wg l of
                    SomeRuntimeType rt -> case runtimeHeadOf sig g a rt of
                        Is h -> Just (TypedSynth h a (TyVarR l) rt)
                ETypeR a -> case lookupRelRuntime sig g wg l of
                    SomeRuntimeType rt -> case runtimeHeadOf sig g a rt of
                        Is h -> Just (TypedSynth h a (TyVarTR l) rt)
                EType _ -> Nothing
                ECoer _ _ -> Nothing
                ECoerR _ _ -> Nothing
                ESizeOrd _ -> Nothing
                ESizeSub _ _ -> Nothing
synthScoped _ _ _ _ _ (I.ELit l) = Just (TypedSynth (TTypeHead SortType (primRepTy (litType l))) (TPrim (litType l)) TyLit (primitiveResult (litType l)))
synthScoped mode sig cr g wg (I.ELam tm mp a body) =
    checkFiniteKind sig cr g wg mp (kVal TMultiplicity) >>=? \kmp ->
        checkRuntimeType sig cr g wg a >>=? \(SomeRuntimeType rt1@(RuntimeType _ ka)) ->
            case runtimeHeadOf sig g (I.forgetTy a) rt1 of
                Is h1@(TTypeHead _ r1) ->
                    isConcreteRepDec r1 >>=? \cr1 ->
                        synthScoped mode sig cr (ETerm (I.forgetTy a) : g) (ExtendCtx (TermEntry (SomeRuntimeType rt1)) wg) body >>=? \(TypedSynth _ b db rb) ->
                            freshDecTy Zero b >>=? \fr ->
                                lowerFreshRuntime sig g (I.forgetTy a) b rt1 fr rb >>=? \(SomeRuntimeType rb'@(RuntimeType _ _)) ->
                                    case runtimeHeadOf sig g (lowerTy b) rb' of
                                        Is h2' ->
                                            Just
                                                ( TypedSynth
                                                    typeHeadLifted
                                                    (TArr tm (TTm (EMatch Unmatchable)) (I.forgetTy mp) h1 h2' (I.forgetTy a) (lowerTy b))
                                                    (TyLam kmp cr1 ka db fr rb')
                                                    (liftedResult (lambdaResult sig g tm (I.forgetTy mp) (I.forgetTy a) b kmp cr1 ka rb'))
                                                )
synthScoped mode sig cr g wg (I.ELamR tm vis mp a body) =
    checkFiniteKind sig cr g wg mp (kVal TMultiplicity) >>=? \kmp ->
        checkFiniteKind sig cr g wg a kType >>=? \ka ->
            synthScoped mode sig cr (ERet (I.forgetTy a) : g) (ExtendCtx (RetEntry (SomeRuntimeType (liftedResult ka))) wg) body >>=? \(TypedSynth hb b db (RuntimeType _ kb)) ->
                eqTy hb typeHeadLifted >>=? \Refl ->
                    Just (TypedSynth typeHeadLifted (mkRetFun tm vis (I.forgetTy mp) (I.forgetTy a) b) (TyLamR kmp ka kb db) (liftedResult (retainedResult sig g tm vis (I.forgetTy mp) (I.forgetTy a) b kmp ka kb)))
synthScoped mode sig cr g wg (I.EApp f e) =
    synthScoped mode sig cr g wg f >>=? \(TypedSynth hf tf df kf) -> case tf of
        TArr _ _ _ _ h2 a b ->
            eqTy hf typeHeadLifted >>=? \Refl ->
                checkFinite mode sig cr g wg e a >>=? \de -> Just (TypedSynth h2 b (TyApp df de) (appResult kf))
        TPi _ _ _ a b ->
            eqTy hf typeHeadLifted >>=? \Refl ->
                checkFinite mode sig cr g wg e a >>=? \de -> Just (TypedSynth typeHeadLifted (instTm b (I.forgetE e)) (TyAppR df de) (liftedResult (appRetResult sig g a b (I.forgetE e) de kf)))
        _ -> Nothing
synthScoped mode sig cr g wg (I.ETLam tm k body) =
    wfFiniteKind sig cr g wg k >>=? \wk ->
        synthScoped mode sig cr (EType (I.forgetK k) : g) (ExtendCtx (TypeEntry wk) wg) body >>=? \(TypedSynth hb b db (RuntimeType _ kb)) ->
            eqTy hb typeHeadLifted >>=? \Refl ->
                Just (TypedSynth typeHeadLifted (TAll tm (TTm (EMatch Unmatchable)) (I.forgetK k) b) (TyTLam wk kb db) (liftedResult (KAll (KTm TyMatch (liftedResult KMatchability) Refl) wk kb)))
synthScoped mode sig cr g wg (I.ETApp e t) =
    synthScoped mode sig cr g wg e >>=? \(TypedSynth he te de ke) ->
        case te of
            TAll _ _ k b ->
                eqTy he typeHeadLifted >>=? \Refl ->
                    checkFiniteKind sig cr g wg t k >>=? \kt -> Just (TypedSynth typeHeadLifted (instTy b (I.forgetTy t)) (TyTApp de kt) (liftedResult (appTypeResult sig g k b (I.forgetTy t) kt ke)))
            _ -> Nothing
synthScoped mode sig cr g wg (I.EPack declared w payload) = case declared of
    I.TExists flag k schema ->
        formPack
            (checkFiniteKind sig cr g wg declared kType)
            (checkFiniteKind sig cr g wg w (I.forgetK k))
            (checkFinite mode sig cr g wg payload (instTy (I.forgetTy schema) (I.forgetTy w)))
            $ \ks _ dp ->
                Just (TypedSynth typeHeadLifted (TExists flag (I.forgetK k) (I.forgetTy schema)) dp (liftedResult ks))
    _ -> Nothing
synthScoped _ _ _ _ _ (I.EPrivateField _ _ _) = Nothing
synthScoped mode sig cr g wg (I.EUnpack mp schema p r body) = case schema of
    I.TExists _ k b ->
        checkFiniteKind sig cr g wg mp (kVal TMultiplicity) >>=? \kmp ->
            typeRetKindDec (I.forgetK k) >>=? \trk ->
                checkFiniteKind sig cr g wg schema kType >>=? \ks ->
                    checkFinite mode sig cr g wg p (I.forgetTy schema) >>=? \dp ->
                        let bg = ETerm (I.forgetTy b) : EType (I.forgetK k) : g
                            wb = packageContext wg ks
                         in checkFinite mode sig cr bg wb body (shiftTy Zero (shiftTy Zero (I.forgetTy r))) >>=? \db ->
                                checkRuntimeType sig cr g wg r >>=? \(SomeRuntimeType kr) ->
                                    case runtimeHeadOf sig g (I.forgetTy r) kr of
                                        Is hr -> Just (TypedSynth hr (I.forgetTy r) (TyUnpack kmp trk ks dp db) kr)
    _ -> Nothing
synthScoped mode sig cr g wg (I.EUnpackNested schema pkg r arms) = case schema of
    I.TExists _ k1 (I.TExists _ k2 body) -> case Is (tConSpine (I.forgetTy body)) of
        Is (IsConSpine d ts) -> case tConSpineSound (I.forgetTy body) Refl of
            Refl ->
                lookupAlgEntry sig cr d >>=? \(FoundAlg _ kinds cs l alg _) ->
                    checkFiniteKind sig cr g wg schema kType >>=? \ks ->
                        checkFinite mode sig cr g wg pkg (I.forgetTy schema) >>=? \dp ->
                            let lAlg = LookupAlg l alg
                                ka = algKindToKArgs (tConApp d ts) kinds lAlg (schemaBodyKind (schemaBodyKind ks)) (tConSpineConApp d ts)
                             in checkRuntimeType sig cr g wg r >>=? \(SomeRuntimeType kr) ->
                                    case runtimeHeadOf sig g (I.forgetTy r) kr of
                                        Is hr ->
                                            checkAltsFinite mode sig cr (EType (I.forgetK k2) : EType (I.forgetK k1) : g) (nestedContext wg ks) TMultMany arms cs ts (shiftTy Zero (shiftTy Zero hr)) (shiftTy Zero (shiftTy Zero (I.forgetTy r))) >>=? \da ->
                                                Just (TypedSynth hr (I.forgetTy r) (TyUnpackNested (Is d) (Is ts) ks dp lAlg ka kr da) kr)
        _ -> Nothing
    _ -> Nothing
synthScoped _ _ _ _ _ (I.EObservedField _ _ _) = Nothing
synthScoped mode sig cr g wg (I.EObservedCase schema orig pkg r arms) =
    eqE (I.forgetE orig) (I.forgetE pkg) >>=? \Refl -> case schema of
        I.TExists _ ki body -> case Is (tConSpine (I.forgetTy body)) of
            Is (IsConSpine d ts) -> case tConSpineSound (I.forgetTy body) Refl of
                Refl ->
                    lookupAlgEntry sig cr d >>=? \(FoundAlg _ kinds cs l alg _) ->
                        checkFiniteKind sig cr g wg schema kType >>=? \ks ->
                            checkFinite mode sig cr g wg pkg (I.forgetTy schema) >>=? \dp ->
                                let lAlg = LookupAlg l alg
                                    ka = algKindToKArgs (tConApp d ts) kinds lAlg (schemaBodyKind ks) (tConSpineConApp d ts)
                                 in checkRuntimeType sig cr g wg r >>=? \(SomeRuntimeType kr) ->
                                        case runtimeHeadOf sig g (I.forgetTy r) kr of
                                            Is hr ->
                                                checkAltsFinite mode sig cr (ETerm (I.forgetTy body) : EType (I.forgetK ki) : g) (packageContext wg ks) TMultMany arms cs (shiftTys Zero ts) (shiftTy Zero (shiftTy Zero hr)) (shiftTy Zero (shiftTy Zero (I.forgetTy r))) >>=? \da ->
                                                    Just (TypedSynth hr (I.forgetTy r) (TyObservedCase (Is d) (Is ts) ks dp dp StarRefl lAlg ka kr da) kr)
            _ -> Nothing
        _ -> Nothing
synthScoped mode sig cr g wg (I.EUnpackCase schema pkg r arms) = case schema of
    I.TExists _ ki body -> case Is (tConSpine (I.forgetTy body)) of
        Is (IsConSpine d ts) -> case tConSpineSound (I.forgetTy body) Refl of
            Refl ->
                lookupAlgEntry sig cr d >>=? \(FoundAlg _ kinds cs l alg _) ->
                    checkFiniteKind sig cr g wg schema kType >>=? \ks ->
                        checkFinite mode sig cr g wg pkg (I.forgetTy schema) >>=? \dp ->
                            let lAlg = LookupAlg l alg
                                ka = algKindToKArgs (tConApp d ts) kinds lAlg (schemaBodyKind ks) (tConSpineConApp d ts)
                             in checkRuntimeType sig cr g wg r >>=? \(SomeRuntimeType kr) ->
                                    case runtimeHeadOf sig g (I.forgetTy r) kr of
                                        Is hr ->
                                            checkAltsFinite mode sig cr (EType (I.forgetK ki) : g) (witnessContext wg ks) TMultMany arms cs ts (shiftTy Zero hr) (shiftTy Zero (I.forgetTy r)) >>=? \da ->
                                                Just (TypedSynth hr (I.forgetTy r) (TyUnpackCase (Is d) (Is ts) ks dp lAlg ka kr da) kr)
        _ -> Nothing
    _ -> Nothing
synthScoped mode sig cr g wg (I.EUnpackPack mp declared w payload body) = case declared of
    I.TExists _ k schema ->
        checkFiniteKind sig cr g wg mp (kVal TMultiplicity) >>=? \kmp ->
            formPack
                (checkFiniteKind sig cr g wg declared kType)
                (checkFiniteKind sig cr g wg w (I.forgetK k))
                (checkFinite mode sig cr g wg payload (instTy (I.forgetTy schema) (I.forgetTy w)))
                $ \ks kw dp ->
                    synthScoped mode sig cr (ETerm (I.forgetTy schema) : EType (I.forgetK k) : g) (packageContext wg ks) body >>=? \(TypedSynth _ rb db bodySort) ->
                        let r = lowerTy (lowerTy rb)
                         in eqTy rb (shiftTy Zero (shiftTy Zero r)) >>=? \Refl ->
                                case openSomeResult sig g (I.forgetK k) (I.forgetTy schema) (I.forgetTy w) r (schemaBodyKind ks) kw (SomeRuntimeType bodySort) of
                                    SomeRuntimeType rSort -> case runtimeHeadOf sig g r rSort of
                                        Is hr -> Just (TypedSynth hr r (TyUnpackPack kmp (Is r) dp db) rSort)
    _ -> Nothing
synthScoped mode sig cr g wg (I.ECoLam t1 t2 body) =
    synthFiniteKind sig cr g wg t1 >>=? \(SynthKind k1 kt1) ->
        synthFiniteKind sig cr g wg t2 >>=? \(SynthKind k2 kt2) ->
            hasKindWfResultKind sig lookupEntry (knownSignature cr) g (I.forgetTy t1) k1 wg kt1 >>=? \wrk1 ->
                hasKindWfResultKind sig lookupEntry (knownSignature cr) g (I.forgetTy t2) k2 wg kt2 >>=? \wrk2 ->
                    synthScoped mode sig cr (ECoer (I.forgetTy t1) (I.forgetTy t2) : g) (ExtendCtx (NomEntry kt1 kt2) wg) body >>=? \(TypedSynth hb b db (RuntimeType _ kb)) ->
                        eqTy hb typeHeadLifted >>=? \Refl ->
                            Just (TypedSynth typeHeadLifted (TCoArr k1 k2 (I.forgetTy t1) (I.forgetTy t2) b) (TyCoLam wrk1 wrk2 kt1 kt2 kb db) (liftedResult (KCoArr wrk1 wrk2 kt1 kt2 kb)))
synthScoped mode sig cr g wg (I.ECoLamR t1 t2 body) =
    checkFiniteKind sig cr g wg t1 kType >>=? \k1 ->
        checkFiniteKind sig cr g wg t2 kType >>=? \k2 ->
            synthScoped mode sig cr (ECoerR (I.forgetTy t1) (I.forgetTy t2) : g) (ExtendCtx (RepEntry (liftedResult k1) (liftedResult k2)) wg) body >>=? \(TypedSynth hb b db (RuntimeType _ kb)) ->
                eqTy hb typeHeadLifted >>=? \Refl ->
                    Just (TypedSynth typeHeadLifted (TCoArrR (I.forgetTy t1) (I.forgetTy t2) b) (TyCoLamR k1 k2 kb db) (liftedResult (KCoArrR k1 k2 kb)))
synthScoped mode sig cr g wg (I.ECoApp f co) =
    synthScoped mode sig cr g wg f >>=? \(TypedSynth hf tf df kf) ->
        case tf of
            TCoArr _ _ t1 t2 b ->
                eqTy hf typeHeadLifted >>=? \Refl ->
                    coSynthFinite sig cr g wg co >>=? \(CoSynth u1 u2 dco) ->
                        eqTy t1 u1 >>=? \Refl ->
                            eqTy t2 u2 >>=? \Refl ->
                                Just (TypedSynth typeHeadLifted (instCo b (I.forgetCo co)) (TyCoApp df dco) (liftedResult (appCoResult sig g t1 t2 b (I.forgetCo co) dco kf)))
            _ -> Nothing
synthScoped mode sig cr g wg (I.ECoAppR f co) =
    synthScoped mode sig cr g wg f >>=? \(TypedSynth hf tf df kf) ->
        case tf of
            TCoArrR t1 t2 b ->
                eqTy hf typeHeadLifted >>=? \Refl ->
                    rcoSynthFinite sig cr g wg co >>=? \(RCoSynth u1 u2 dco) ->
                        eqTy t1 u1 >>=? \Refl ->
                            eqTy t2 u2 >>=? \Refl ->
                                Just (TypedSynth typeHeadLifted (instRCo b (I.forgetRCo co)) (TyCoAppR df dco) (liftedResult (appRCoResult sig g t1 t2 b (I.forgetRCo co) dco kf)))
            _ -> Nothing
synthScoped mode sig cr g wg (I.ECast e co) =
    bindMaybeDep2 (synthScoped mode sig cr g wg e) (coSynthFinite sig cr g wg co) $ \(TypedSynth h1 t1 de _) (CoSynth u1 u2 dco) ->
        eqTy t1 u1 >>=? \Refl ->
            nominalRuntime sig cr g wg co u2 dco RightEnd >>=? \(SomeRuntimeType rt2) ->
                case runtimeHeadOf sig g u2 rt2 of
                    Is h2 ->
                        eqTy h1 h2 >>=? \Refl ->
                            Just (TypedSynth h2 u2 (TyCast de dco rt2) rt2)
synthScoped mode sig cr g wg (I.ECastR e rco) =
    bindMaybeDep2 (synthScoped mode sig cr g wg e) (rcoSynthFinite sig cr g wg rco) $ \(TypedSynth h1 t1 de _) (RCoSynth u1 u2 drco) ->
        eqTy t1 u1 >>=? \Refl ->
            representationalRuntime sig cr g wg rco u2 drco RightEnd >>=? \(SomeRuntimeType rt2) ->
                case runtimeHeadOf sig g u2 rt2 of
                    Is h2 ->
                        eqTy h1 h2 >>=? \Refl ->
                            Just (TypedSynth h2 u2 (TyCastR de drco rt2) rt2)
synthScoped mode sig cr g wg (I.ESubMult e sc) =
    bindMaybeDep2 (synthScoped mode sig cr g wg e) (subMultSynthFinite sig cr g wg sc) $ \(TypedSynth _ t1 de sourceSort) (SubMultSynth u1 u2 dsc) ->
        eqTy t1 u1 >>=? \Refl ->
            case subMultRuntime sig g (I.forgetSubMultCo sc) (SomeRuntimeType sourceSort) dsc of
                SomeRuntimeType rt2 -> case runtimeHeadOf sig g u2 rt2 of
                    Is h2 -> Just (TypedSynth h2 u2 (TySubMult de dsc) rt2)
synthScoped mode sig cr g wg (I.ECon d i ts ord xs kos es) =
    lookupAlgEntry sig cr d >>=? \(FoundAlg _ ks cs l alg ctbl) ->
        lookupConTable cs alg ctbl i >>=? \(Found con lc) ->
            case con of
                MkCon slots ->
                    bindMaybeDep2 (checkFiniteKArgs (checksForTypes sig cr g wg ts) ks []) (checkFiniteSlots mode sig cr g wg slots xs kos es (tyArgs (revTys (I.forgetTys ts)))) $ \ka slotsOk ->
                        eqTags ord (slotOrder slots) >>=? \Refl ->
                            let lAlg = LookupAlg l alg
                             in Just (TypedSynth typeHeadLifted (tConApp d (I.forgetTys ts)) (TyCon lAlg lc ka slotsOk) (liftedResult (algKArgsToKind d (I.forgetTys ts) ks lAlg ka)))
synthScoped mode sig cr g wg (I.ECaseMatch e r m u) =
    bindMaybeDep2 (checkFinite mode sig cr g wg e TMatchability) (checkRuntimeType sig cr g wg r) $ \de (SomeRuntimeType kr) ->
        case runtimeHeadOf sig g (I.forgetTy r) kr of
            Is hr ->
                bindMaybeDep2 (checkFinite mode sig cr g wg m (I.forgetTy r)) (checkFinite mode sig cr g wg u (I.forgetTy r)) $ \dm du ->
                    Just (TypedSynth hr (I.forgetTy r) (TyCaseMatch de kr dm du) kr)
synthScoped mode sig cr g wg (I.ESolo e) =
    synthScoped mode sig cr g wg e >>=? \(TypedSynth h a de (RuntimeType _ ka)) ->
        eqTy h typeHeadLifted >>=? \Refl ->
            Just (TypedSynth (TTypeHead SortType (TRepTuple [liftedRepTy])) (TSolo a) (TySolo ka de) (soloResult ka))
synthScoped mode sig cr g wg (I.ECaseSolo e arm) =
    bindMaybeDep2 (synthScoped mode sig cr g wg e) (synthScoped mode sig cr g wg arm) $ \scrutinee branch ->
        case (scrutinee, branch) of
            (TypedSynth _ (TSolo field) de _, TypedSynth hArm (TArr ModeP (TTm (EMatch Unmatchable)) q h1 h2 a r) darm (RuntimeType _ (KArr _ _ _ kr2 _ kr))) ->
                eqTy hArm typeHeadLifted >>=? \Refl ->
                    eqTy h1 typeHeadLifted >>=? \Refl ->
                        eqTy field a >>=? \Refl ->
                            checkSoloArmMult q >>=? \mult ->
                                Just (TypedSynth h2 r (TyCaseSolo mult de darm (RuntimeType kr2 kr)) (RuntimeType kr2 kr))
            _ -> Nothing
synthScoped mode sig cr g wg (I.EIntAdd _ a b) =
    bindMaybeDep2 (checkFinite mode sig cr g wg a (TPrim PInt)) (checkFinite mode sig cr g wg b (TPrim PInt)) $ \da db ->
        Just (TypedSynth (TTypeHead SortType (primRepTy PInt)) (TPrim PInt) (TyIntAdd da db) (primitiveResult PInt))
synthScoped mode sig cr g wg (I.EPrimOp1 _ op a) =
    checkFinite mode sig cr g wg a (TPrim (primOp1ArgTy op)) >>=? \da ->
        Just (TypedSynth (TTypeHead SortType (primRepTy (primOp1ResTy op))) (TPrim (primOp1ResTy op)) (TyPrimOp1 da) (primitiveResult (primOp1ResTy op)))
synthScoped mode sig cr g wg (I.EPrimOp2 _ op a b) =
    bindMaybeDep2
        (checkFinite mode sig cr g wg a (TPrim (primOp2Arg1Ty op)))
        (checkFinite mode sig cr g wg b (TPrim (primOp2Arg2Ty op)))
        $ \da db ->
            Just (TypedSynth (TTypeHead SortType (primRepTy (primOp2ResTy op))) (TPrim (primOp2ResTy op)) (TyPrimOp2 da db) (primitiveResult (primOp2ResTy op)))
synthScoped mode sig cr g wg (I.EUTuple rs ts es) =
    checkFiniteKRepTys sig cr g wg rs >>=? \krs ->
        checkFiniteKUTupleTys sig cr g wg (I.forgetTys rs) krs ts >>=? \kuts ->
            checkFiniteUTupleExprs mode sig cr g wg (I.forgetTys rs) (I.forgetTys ts) kuts es >>=? \dues ->
                Just
                    ( TypedSynth
                        (TTypeHead SortType (TRepTuple (I.forgetTys rs)))
                        (TUnboxedTuple (I.forgetTys rs) (I.forgetTys ts))
                        (TyUTuple dues)
                        (RuntimeType (KRepTuple (utupleExprsRepsKind dues)) (KUTuple (utupleExprsTypes dues)))
                    )
synthScoped mode sig cr g wg (I.ECaseUTuple e r arm) =
    synthScoped mode sig cr g wg e >>=? \case
        TypedSynth _ (TUnboxedTuple rs ts) de (RuntimeType _ (KUTuple ku)) ->
            checkRuntimeType sig cr g wg r >>=? \(SomeRuntimeType kr) ->
                case runtimeHeadOf sig g (I.forgetTy r) kr of
                    Is hr ->
                        checkFinite mode sig cr g wg arm (utupleAltTy rs ts hr (I.forgetTy r)) >>=? \darm ->
                            Just (TypedSynth hr (I.forgetTy r) (TyCaseUTuple de ku kr darm) kr)
        _ -> Nothing
synthScoped mode sig cr g wg (I.EUSum rs ts i e) =
    checkFiniteKRepTys sig cr g wg rs >>=? \krs ->
        checkFiniteKUTupleTys sig cr g wg (I.forgetTys rs) krs ts >>=? \ku ->
            lookupAt (I.forgetTys ts) i >>=? \(Found t l) ->
                checkFinite mode sig cr g wg e t >>=? \de ->
                    Just
                        ( TypedSynth
                            (TTypeHead SortType (TRepSum (I.forgetTys rs)))
                            (TUnboxedSum (I.forgetTys rs) (I.forgetTys ts))
                            (TyUSum ku l de)
                            (RuntimeType (KRepSum (kutupleRepsKind ku)) (KUSum ku))
                        )
synthScoped mode sig cr g wg (I.ECaseUSum e r arms) =
    synthScoped mode sig cr g wg e >>=? \case
        TypedSynth _ (TUnboxedSum rs ts) de (RuntimeType _ (KUSum ku)) ->
            checkRuntimeType sig cr g wg r >>=? \(SomeRuntimeType kr) ->
                case runtimeHeadOf sig g (I.forgetTy r) kr of
                    Is hr ->
                        checkFiniteUSumAlts mode sig cr g wg rs ts hr (I.forgetTy r) arms >>=? \darms ->
                            Just (TypedSynth hr (I.forgetTy r) (TyCaseUSum de ku kr darms) kr)
        _ -> Nothing
synthScoped mode sig cr g wg (I.ECaseLit e r ks arms def) =
    synthScoped mode sig cr g wg e >>=? \(TypedSynth _ t de _) -> case t of
        TPrim p ->
            isTrue (validKeys p ks) Refl >>=? \valid ->
                checkRuntimeType sig cr g wg r >>=? \(SomeRuntimeType result) ->
                    case runtimeHeadOf sig g (I.forgetTy r) result of
                        Is hr ->
                            bindMaybeDep2 (checkLitBranches ks (checksForTerms mode sig cr (ETerm (TPrim p) : g) (ExtendCtx (TermEntry (SomeRuntimeType (primitiveResult p))) wg) arms) (shiftTy Zero (I.forgetTy r))) (checkFinite mode sig cr (ETerm (TPrim p) : g) (ExtendCtx (TermEntry (SomeRuntimeType (primitiveResult p))) wg) def (shiftTy Zero (I.forgetTy r))) $ \ds df ->
                                Just (TypedSynth hr (I.forgetTy r) (TyCaseLit de result valid ds df) result)
        _ -> Nothing
synthScoped mode sig cr g wg (I.ECase q e r alts) =
    checkFiniteKind sig cr g wg q (kVal TMultiplicity) >>=? \kq ->
        synthScoped mode sig cr g wg e >>=? \(TypedSynth _ te de0 kt) ->
            conScrutinee sig g te de0 kt >>=? \(ConScrutinee d ts de kd) ->
                lookupAlgEntry sig cr d >>=? \(FoundAlg _ ks cs l alg _) ->
                    let lAlg = LookupAlg l alg
                        ka = algKindToKArgs (tConApp d ts) ks lAlg kd (tConSpineConApp d ts)
                     in checkRuntimeType sig cr g wg r >>=? \(SomeRuntimeType kr) ->
                            case runtimeHeadOf sig g (I.forgetTy r) kr of
                                Is hr ->
                                    checkAltsFinite mode sig cr g wg (I.forgetTy q) alts cs ts hr (I.forgetTy r) >>=? \ok ->
                                        Just (TypedSynth hr (I.forgetTy r) (TyCase kq de lAlg ka kr ok) kr)
synthScoped mode sig cr g wg (I.ECaseR q i e co r alts) =
    checkFiniteKind sig cr g wg q (kVal TMultiplicity) >>=? \kq ->
        synthScoped mode sig cr g wg e >>=? \(TypedSynth _ te de0 kt) ->
            conScrutinee sig g te de0 kt >>=? \(ConScrutinee d ts de kd) ->
                lookupAlgEntry sig cr d >>=? \(FoundAlg _ ks cs l alg _) ->
                    let lAlg = LookupAlg l alg
                        ka = algKindToKArgs (tConApp d ts) ks lAlg kd (tConSpineConApp d ts)
                     in checkFiniteKind sig cr g wg i (kVal (tConApp d ts)) >>=? \ki ->
                            coSynthFinite sig cr g wg co >>=? \(CoSynth u1 u2 dco) ->
                                eqTy u1 (I.forgetTy i) >>=? \Refl ->
                                    eqTy u2 (reflect (I.forgetE e)) >>=? \Refl ->
                                        bindMaybeDep2
                                            (checkFiniteKind sig cr g wg r kType)
                                            (checkAltsRFinite mode sig cr g wg (I.forgetTy q) alts cs ts (I.forgetTy i) d Zero (I.forgetTy r))
                                            (\kr ok -> Just (TypedSynth typeHeadLifted (I.forgetTy r) (TyCaseR kq de ki dco lAlg ka kr ok) (liftedResult kr)))
synthScoped mode sig cr g wg (I.ELet mp a e b) =
    checkFiniteKind sig cr g wg mp (kVal TMultiplicity) >>=? \kmp ->
        bindMaybeDep2 (checkFiniteKind sig cr g wg a kType) (checkFinite mode sig cr g wg e (I.forgetTy a)) $ \ka de ->
            synthScoped mode sig cr (ETerm (I.forgetTy a) : g) (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult ka))) wg) b >>=? \(TypedSynth _ r db kr) ->
                freshDecTy Zero r >>=? \fr ->
                    letIndexDec (I.forgetTy mp) (I.forgetE b) >>=? \li ->
                        case lowerFreshTerm sig g (I.forgetTy a) r ka fr kr of
                            SomeRuntimeType rt' -> case runtimeHeadOf sig g (lowerTy r) rt' of
                                Is hr -> Just (TypedSynth hr (lowerTy r) (TyLet kmp ka de db fr li) rt')
synthScoped mode sig cr g wg (I.EFix a e) =
    checkFiniteKind sig cr g wg a kType >>=? \ka ->
        checkFinite mode sig cr (ETerm (I.forgetTy a) : g) (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult ka))) wg) e (shiftTy Zero (I.forgetTy a)) >>=? \de ->
            Just (TypedSynth typeHeadLifted (I.forgetTy a) (TyFix ka de) (liftedResult ka))
synthScoped _ sig cr g wg (I.EAbsurd r co) =
    coSynthFinite sig cr g wg co >>=? \(CoSynth t1 t2 dco) ->
        bindMaybeDep2
            (apartDec t1 t2)
            (checkRuntimeType sig cr g wg r)
            $ \ap (SomeRuntimeType kr) -> case runtimeHeadOf sig g (I.forgetTy r) kr of
                Is hr -> Just (TypedSynth hr (I.forgetTy r) (TyAbsurd dco ap kr) kr)
synthScoped SIrrel sig cr g wg (I.ETy t) = case t of
    I.TFam f args ->
        lookupDecl sig cr f >>=? \(Found decl l) -> case decl of
            MkIdxFamilyDecl ks res _ _ ->
                checkFiniteKArgs (checksForTypes sig cr g wg args) ks [] >>=? \ka ->
                    idxFamilyResKindIn sig cr g (I.forgetTys args) l ka >>=? \kr ->
                        Just (TypedSynth typeHeadLifted (substParams (revTys (I.forgetTys args)) res) (TyIdxFamily l ka kr) (liftedResult kr))
            _ -> Nothing
    I.TLevVal _ -> Just (TypedSynth typeHeadLifted TLevity (TyRepIndex IRILevVal KLevVal) (liftedResult KLevity))
    I.TRepBoxed lv ->
        checkFiniteKind sig cr g wg lv (kVal TLevity) >>=? \klv ->
            Just (TypedSynth typeHeadLifted TRuntimeRep (TyRepIndex IRIRepBoxed (KRepBoxed klv)) (liftedResult KRuntimeRep))
    I.TRepScalar _ -> Just (TypedSynth typeHeadLifted TRuntimeRep (TyRepIndex IRIRepScalar KRepScalar) (liftedResult KRuntimeRep))
    I.TRepTuple rs ->
        checkFiniteKRepTys sig cr g wg rs >>=? \krs ->
            Just (TypedSynth typeHeadLifted TRuntimeRep (TyRepIndex IRIRepTuple (KRepTuple krs)) (liftedResult KRuntimeRep))
    I.TRepSum rs ->
        checkFiniteKRepTys sig cr g wg rs >>=? \krs ->
            Just (TypedSynth typeHeadLifted TRuntimeRep (TyRepIndex IRIRepSum (KRepSum krs)) (liftedResult KRuntimeRep))
    _ -> Nothing
synthScoped SRuntime _ _ _ _ (I.ETy _) = Nothing
synthScoped mode sig cr g wg (I.ESizeOrdLam p body) =
    isSizeOrdPredDec (I.forgetTy p) >>=? \isp ->
        checkFiniteKind sig cr g wg p (KTy KClassSort (TTypeHead SortConstraint (TRepTuple []))) >>=? \kp ->
            synthScoped mode sig cr (ESizeOrd (I.forgetTy p) : g) (ExtendCtx (SizeOrdEntry isp kp) wg) body >>=? \(TypedSynth hb rb db (RuntimeType _ krb)) ->
                eqTy hb typeHeadLifted >>=? \Refl ->
                    let r = lowerTy rb
                     in eqTy rb (shiftTy Zero r) >>=? \Refl ->
                            let kr = kindStrengthenShiftEq sig Zero g r kType InsZ krb
                             in Just (TypedSynth typeHeadLifted (TSizeArr (I.forgetTy p) r) (TySizeOrdLam isp kp (Is r) kr db) (liftedResult (KSizeArr kp kr)))
synthScoped mode sig cr g wg (I.ESizeSubLam a b body) =
    checkFiniteKind sig cr g wg a kType >>=? \ka ->
        checkFiniteKind sig cr g wg b kType >>=? \kb ->
            synthScoped mode sig cr (ESizeSub (I.forgetTy a) (I.forgetTy b) : g) (ExtendCtx (SizeSubEntry ka kb) wg) body >>=? \(TypedSynth hb rb db (RuntimeType _ krb)) ->
                eqTy hb typeHeadLifted >>=? \Refl ->
                    let r = lowerTy rb
                     in eqTy rb (shiftTy Zero r) >>=? \Refl ->
                            let kr = kindStrengthenShiftEq sig Zero g r kType InsZ krb
                             in Just (TypedSynth typeHeadLifted (TSizeArr (TSizeSub (I.forgetTy a) (I.forgetTy b)) r) (TySizeSubLam ka kb (Is r) kr db) (liftedResult (KSizeArr (KSizeSub ka kb) kr)))
synthScoped mode sig cr g wg (I.ESizeOrdApp f ev) =
    synthScoped mode sig cr g wg f >>=? \(TypedSynth hf tf df kf) -> case tf of
        TSizeArr p r ->
            eqTy hf typeHeadLifted >>=? \Refl ->
                sizeOrdSynthFinite sig cr g wg ev >>=? \(SizeOrdSynth p' dev) ->
                    eqTy p p' >>=? \Refl -> case kf of
                        RuntimeType _ (KSizeArr _ kr) -> Just (TypedSynth typeHeadLifted r (TySizeOrdApp df dev) (liftedResult kr))
        _ -> Nothing
synthScoped mode sig cr g wg (I.ESizeSubApp f sc) =
    synthScoped mode sig cr g wg f >>=? \(TypedSynth hf tf df kf) -> case tf of
        TSizeArr (TSizeSub a b) r ->
            eqTy hf typeHeadLifted >>=? \Refl ->
                sizeSubSynthFinite sig cr g wg sc >>=? \(SizeSubSynth a' b' dsc) ->
                    eqTy a a' >>=? \Refl ->
                        eqTy b b' >>=? \Refl -> case kf of
                            RuntimeType _ (KSizeArr _ kr) -> Just (TypedSynth typeHeadLifted r (TySizeSubApp df dsc) (liftedResult kr))
        _ -> Nothing
synthScoped mode sig cr g wg (I.EDelay s i f body) =
    checkFiniteKind sig cr g wg i (sizeSortKind s) >>=? \ki ->
        synthFiniteKind sig cr g wg f >>=? \case
            SynthKind (KFun mf (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TSize) (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))) kf ->
                hasKindWfKind sig lookupEntry (knownSignature cr) g (I.forgetTy f) (KFun mf (kVal TSize) kType) wg kf >>=? \case
                    WfKFun kmf _ _ _ ->
                        synthScoped mode sig cr g wg body >>=? \case
                            TypedSynth _ (TAll _ _ (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TSize) (TSizeArr (TSizeLt s' (TVar Zero) i') (TApp f' (TVar Zero)))) dbody _ ->
                                eqSizeSort s s' >>=? \Refl ->
                                    eqTy i' (shiftTy Zero (I.forgetTy i)) >>=? \Refl ->
                                        eqTy f' (shiftTy Zero (I.forgetTy f)) >>=? \Refl ->
                                            Just (TypedSynth typeHeadLifted (TDelayed s mf (I.forgetTy i) (I.forgetTy f)) (TyDelay kmf ki kf dbody) (liftedResult (KDelayed kmf ki kf)))
                            _ -> Nothing
            _ -> Nothing
synthScoped mode sig cr g wg (I.EForce j ev d) =
    synthScoped mode sig cr g wg d >>=? \case
        TypedSynth hd (TDelayed s _ i f) dd (RuntimeType _ (KDelayed _ _ kf)) ->
            eqTy hd typeHeadLifted >>=? \Refl ->
                checkFiniteKind sig cr g wg j (kVal TSize) >>=? \kj ->
                    sizeOrdSynthFinite sig cr g wg ev >>=? \(SizeOrdSynth p dev) ->
                        eqTy p (TSizeLt s (I.forgetTy j) i) >>=? \Refl ->
                            Just (TypedSynth typeHeadLifted (TApp f (I.forgetTy j)) (TyForce dd kj dev) (liftedResult (KApp kf kj TRKType)))
        _ -> Nothing
synthScoped mode sig cr g wg (I.ECoerceSize e sc) =
    bindMaybeDep2 (synthScoped mode sig cr g wg e) (sizeSubSynthFinite sig cr g wg sc) $ \(TypedSynth _ t1 de _) (SizeSubSynth u1 u2 dsc) ->
        eqTy t1 u1 >>=? \Refl ->
            sizeSubEndKind sig g wg (I.forgetSizeSub sc) dsc RightEnd >>=? \ku2 ->
                Just (TypedSynth typeHeadLifted u2 (TyCoerceSize de dsc) (liftedResult ku2))
synthScoped mode sig cr g wg (I.ECloseCo tgt body) =
    closeCoTargetOkDec sig cr g wg tgt >>=? \dok ->
        let g1 = EType (kVal TSize) : g
            wg1 = ExtendCtx (TypeEntry (wfKTyLifted KSize)) wg
         in synthScoped mode sig cr g1 wg1 body >>=? \(TypedSynth _ tBody dbody _) ->
                eqTy tBody (closeCoBodyTy (I.forgetCloseCoTarget tgt)) >>=? \Refl ->
                    Just (TypedSynth typeHeadLifted (closeCoInftyTy (I.forgetCloseCoTarget tgt)) (TyCloseCo dok dbody) (liftedResult (closeCoTargetInftyKind dok)))

-- | Accept the two multiplicities supported by the singleton branch rule.
checkSoloArmMult :: foreach (q :: Ty) -> Maybe (SoloArmMult q)
checkSoloArmMult TMultOne = Just SoloOne
checkSoloArmMult TMultMany = Just SoloMany
checkSoloArmMult _ = Nothing

-- | Keep evidence that a computed condition holds.
isTrue :: foreach (b :: Bool) -> b :~: ok -> Maybe (ok :~: True)
isTrue True Refl = Just Refl
isTrue False _ = Nothing

-- | Keep evidence that a computed condition is false.
isFalse :: foreach (b :: Bool) -> b :~: ok -> Maybe (ok :~: False)
isFalse False Refl = Just Refl
isFalse True _ = Nothing

-- | Check a runtime value type at any @TYPE r@ or @CONSTRAINT r@ head.
checkRuntimeType :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (r :: I.Ty (LocalScope g)) -> Maybe (SomeRuntimeType sig g (I.forgetTy r))
checkRuntimeType sig cr g wg r =
    synthFiniteKind sig cr g wg r >>=? \case
        SynthKind k@(KTy KClassSort (TTypeHead _ _)) kt ->
            hasKindWfKind sig lookupEntry (knownSignature cr) g (I.forgetTy r) k wg kt >>=? \case
                WfKTypeHead kr -> Just (SomeRuntimeType (RuntimeType kr kt))
        _ -> Nothing

-- | Check each literal alternative at the same result type.
checkLitBranches :: foreach (ks :: List PrimLit) -> TermChecksM m sig g es -> foreach (t :: Ty) -> Maybe (LitBranchesM m sig g ks es t)
checkLitBranches [] NoTermChecks _ = Just LBNil
checkLitBranches (_ : ks) (CheckTerm _ atType es) t =
    bindMaybeDep2 (atType t) (checkLitBranches ks es t) (\(TypedCheck _ de _) ds -> Just (LBCons de ds))
checkLitBranches _ _ _ = Nothing

-- | Decide whether @r@ is a valid multiplicity product of @p@ and @q@.
decMultProd :: foreach (p :: Ty) (q :: Ty) (r :: Ty) -> Maybe (MultProd p q r)
decMultProd p q r =
    (eqTy p TMultOne >>=? \Refl -> eqTy q r >>=? \Refl -> Just MPOneL)
        <|> (eqTy q TMultOne >>=? \Refl -> eqTy p r >>=? \Refl -> Just MPOneR)
        <|> (eqTy p TMultMany >>=? \Refl -> eqTy r TMultMany >>=? \Refl -> Just MPManyL)
        <|> (eqTy q TMultMany >>=? \Refl -> eqTy r TMultMany >>=? \Refl -> Just MPManyR)
        <|> (eqTy (TMultMul p q) r >>=? \Refl -> Just MPMul)

-- | Canonical telescope-scoped multiplicities for an ordinary match alternative.
data SlotMultsCanon (q :: Ty) (slots :: List Slot) (env :: List Arg) where
    SlotMultsCanon :: foreach (pis :: List Ty) -> SlotMultsOk q slots env pis -> SlotMultsCanon q slots env

slotMultsCanonical :: foreach (q :: Ty) (slots :: List Slot) (env :: List Arg) -> SlotMultsCanon q slots env
slotMultsCanonical _ [] _ = SlotMultsCanon [] SlotMultsNil
slotMultsCanonical q (SEx _ : slots) env = case slotMultsCanonical (shiftTy Zero q) slots (ArgTy (TVar Zero) : shiftArgs Zero env) of
    SlotMultsCanon pis rest -> SlotMultsCanon pis (SlotMultsEx rest)
slotMultsCanonical q (SEq _ _ (MkEqn _ _) : slots) env = case slotMultsCanonical (shiftTy Zero q) slots (ArgCo (CoVar Zero) : shiftArgs Zero env) of
    SlotMultsCanon pis rest -> SlotMultsCanon pis (SlotMultsEq rest)
slotMultsCanonical q (SEqR (MkEqn _ _) : slots) env = case slotMultsCanonical (shiftTy Zero q) slots (shiftArgs Zero env) of
    SlotMultsCanon pis rest -> SlotMultsCanon pis (SlotMultsEqR rest)
slotMultsCanonical q (SPrimField _ : slots) env = case slotMultsCanonical q slots env of
    SlotMultsCanon pis rest -> SlotMultsCanon pis (SlotMultsPrim rest)
slotMultsCanonical q (SSizeOrd _ _ _ _ : slots) env = case slotMultsCanonical q slots env of
    SlotMultsCanon pis rest -> SlotMultsCanon pis (SlotMultsSizeOrd rest)
slotMultsCanonical q (SField fieldPi _ : slots) env =
    let mp = caseFieldMultOk q (substParamsD Zero env fieldPi)
     in case slotMultsCanonical (shiftTy Zero q) slots (ArgTy (TVar Zero) : shiftArgs Zero env) of
            SlotMultsCanon pis rest -> SlotMultsCanon (caseFieldMult q (substParamsD Zero env fieldPi) : pis) (SlotMultsField mp rest)

-- | Canonical telescope-scoped multiplicities for a retained match alternative.
data FieldMultsCanon (q :: Ty) (mpis :: List Ty) (env :: List Arg) where
    FieldMultsCanon :: foreach (pis :: List Ty) -> FieldMultsOk q mpis env pis -> FieldMultsCanon q mpis env

fieldMultsCanonical :: foreach (q :: Ty) (mpis :: List Ty) (env :: List Arg) -> FieldMultsCanon q mpis env
fieldMultsCanonical _ [] _ = FieldMultsCanon [] FieldMultsNil
fieldMultsCanonical q (fieldPi : mpis) env =
    let mp = caseFieldMultOk q (substParamsD Zero env fieldPi)
     in case fieldMultsCanonical (shiftTy Zero q) mpis (ArgTy (TVar Zero) : shiftArgs Zero env) of
            FieldMultsCanon pis rest -> FieldMultsCanon (caseFieldMult q (substParamsD Zero env fieldPi) : pis) (FieldMultsCons mp rest)

-- | Extract telescope-scoped field multiplicities from an ordinary alternative's type.
extractSlotPis :: List Slot -> Ty -> Maybe (List Ty)
extractSlotPis [] _ = Just []
extractSlotPis (SEx _ : slots) (TAll _ _ _ body) = extractSlotPis slots body
extractSlotPis (SEq _ _ _ : slots) (TCoArr _ _ _ _ body) = extractSlotPis slots body
extractSlotPis (SEqR _ : slots) (TCoArrR _ _ body) = extractSlotPis slots body
extractSlotPis (SPrimField _ : slots) (TArr _ _ _ _ _ _ body) = extractSlotPis slots body
extractSlotPis (SSizeOrd _ _ _ _ : slots) (TSizeArr _ body) = extractSlotPis slots body
extractSlotPis (SField _ _ : slots) (TPi _ _ altPi _ body) = (altPi :) <$> extractSlotPis slots body
extractSlotPis (SField _ _ : slots) (TArr _ _ altPi _ _ _ body) = (\rest -> altPi : shiftSlotPis Zero slots rest) <$> extractSlotPis slots body
extractSlotPis _ _ = Nothing

-- | Extract telescope-scoped field multiplicities from a retained alternative's type.
extractFieldPis :: List Ty -> Ty -> Maybe (List Ty)
extractFieldPis [] _ = Just []
extractFieldPis (_ : mpis) (TPi _ _ altPi _ body) = (altPi :) <$> extractFieldPis mpis body
extractFieldPis _ _ = Nothing

-- | Check that candidate alternative multiplicities satisfy 'SlotMultsOk'.
decSlotMults :: foreach (q :: Ty) (slots :: List Slot) (env :: List Arg) (pis :: List Ty) -> Maybe (SlotMultsOk q slots env pis)
decSlotMults _ [] _ [] = Just SlotMultsNil
decSlotMults q (SEx _ : slots) env pis = SlotMultsEx <$> decSlotMults (shiftTy Zero q) slots (ArgTy (TVar Zero) : shiftArgs Zero env) pis
decSlotMults q (SEq _ _ (MkEqn _ _) : slots) env pis = SlotMultsEq <$> decSlotMults (shiftTy Zero q) slots (ArgCo (CoVar Zero) : shiftArgs Zero env) pis
decSlotMults q (SEqR (MkEqn _ _) : slots) env pis = SlotMultsEqR <$> decSlotMults (shiftTy Zero q) slots (shiftArgs Zero env) pis
decSlotMults q (SPrimField _ : slots) env pis = SlotMultsPrim <$> decSlotMults q slots env pis
decSlotMults q (SSizeOrd _ _ _ _ : slots) env pis = SlotMultsSizeOrd <$> decSlotMults q slots env pis
decSlotMults q (SField fieldPi _ : slots) env (altPi : pis) =
    decMultProd q (substParamsD Zero env fieldPi) altPi >>=? \mp ->
        decSlotMults (shiftTy Zero q) slots (ArgTy (TVar Zero) : shiftArgs Zero env) pis >>=? \rest ->
            Just (SlotMultsField mp rest)
decSlotMults _ _ _ _ = Nothing

-- | Check that candidate retained alternative multiplicities satisfy 'FieldMultsOk'.
decFieldMults :: foreach (q :: Ty) (mpis :: List Ty) (env :: List Arg) (pis :: List Ty) -> Maybe (FieldMultsOk q mpis env pis)
decFieldMults _ [] _ [] = Just FieldMultsNil
decFieldMults q (fieldPi : mpis) env (altPi : pis) =
    decMultProd q (substParamsD Zero env fieldPi) altPi >>=? \mp ->
        decFieldMults (shiftTy Zero q) mpis (ArgTy (TVar Zero) : shiftArgs Zero env) pis >>=? \rest ->
            Just (FieldMultsCons mp rest)
decFieldMults _ _ _ _ = Nothing

{- Note [Share ordinary alternative synthesis]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The canonical check for a non-cast arm synthesizes the arm and compares its
type with the canonical alternative type. Reuse that derivation when the
canonical comparison fails and we check the inferred multiplicities.
If synthesis fails, trying it again can repeat work at each enclosing case.

For a nominal or representational cast, keep checkFinite's expected-endpoint
check before computing the runtime kind of the result.
-}

-- | Check each ordinary alternative at its canonical or inferred product multiplicities.
checkAltsFinite ::
    forall {m}.
    SMode m ->
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (q :: Ty) (alts :: List (I.Expr (LocalScope g))) (cs :: List Con) (ts :: List Ty) (hr :: Ty) (r :: Ty) ->
    Maybe (AltsOkM m sig g q (I.forgetEs alts) cs ts hr r)
checkAltsFinite _ _ _ _ _ _ [] [] _ _ _ = Just AltsNil
checkAltsFinite mode sig cr g wg q (alt : alts) (MkCon slots : cs) ts hr r =
    let env = tyArgs (revTys ts)
     in checkAltsFinite mode sig cr g wg q alts cs ts hr r >>=? \rest ->
            case slotMultsCanonical q slots env of
                SlotMultsCanon canonPis smCanon ->
                    let synthesized = synthFinite mode sig cr g wg alt
                        fallback :: SynthM m sig g (I.forgetE alt) -> Maybe (AltsOkM m sig g q (I.forgetE alt : I.forgetEs alts) (MkCon slots : cs) ts hr r)
                        fallback (SynthM altT d) = case Is (extractSlotPis slots altT) of
                            Is (Just pis) ->
                                decSlotMults q slots env pis >>=? \sm ->
                                    eqTy altT (galtTyH slots pis env hr r) >>=? \Refl ->
                                        Just (AltsCons sm d rest)
                            Is Nothing -> Nothing
                        checkCast = case checkFinite mode sig cr g wg alt (galtTyH slots canonPis env hr r) of
                            Just d -> Just (AltsCons smCanon d rest)
                            Nothing -> synthesized >>=? fallback
                     in case alt of
                            I.ECast{} -> checkCast
                            I.ECastR{} -> checkCast
                            _ ->
                                synthesized >>=? \inferred@(SynthM altT d) ->
                                    case eqTy (galtTyH slots canonPis env hr r) altT of
                                        Just Refl -> Just (AltsCons smCanon d rest)
                                        Nothing -> fallback inferred
checkAltsFinite _ _ _ _ _ _ _ _ _ _ _ = Nothing

-- | Check each retained alternative with the constructor number and scrutinee index.
checkAltsRFinite ::
    SMode m ->
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (q :: Ty) (alts :: List (I.Expr (LocalScope g))) (cs :: List Con) (ts :: List Ty) (i :: Ty) (d :: Nat) (j :: Nat) (r :: Ty) ->
    Maybe (AltsROkM m sig g q (I.forgetEs alts) cs ts i d j r)
checkAltsRFinite _ _ _ _ _ _ [] [] _ _ _ _ _ = Just AltsRNil
checkAltsRFinite mode sig cr g wg q (alt : alts) (MkCon slots : cs) ts i d j r =
    let env = tyArgs (revTys ts)
     in checkAltsRFinite mode sig cr g wg q alts cs ts i d (Succ j) r >>=? \rest ->
            case fieldsOfCheck slots of
                Just (ConFields mpis fs fo) ->
                    case fieldMultsCanonical q mpis env of
                        FieldMultsCanon canonPis fmCanon ->
                            case checkFinite mode sig cr g wg alt (altTy canonPis fs env i d j ts r []) of
                                Just da -> Just (AltsRCons fo fmCanon da rest)
                                Nothing ->
                                    synthFinite mode sig cr g wg alt >>=? \(SynthM altT da) ->
                                        case Is (extractFieldPis mpis altT) of
                                            Is (Just pis) ->
                                                decFieldMults q mpis env pis >>=? \fm ->
                                                    eqTy altT (altTy pis fs env i d j ts r []) >>=? \Refl ->
                                                        Just (AltsRCons fo fm da rest)
                                            Is Nothing -> Nothing
                Nothing ->
                    nonVanillaRetSlotsDec slots >>=? \grs ->
                        case slotMultsCanonical q slots env of
                            SlotMultsCanon canonPis smCanon ->
                                case checkFinite mode sig cr g wg alt (galtRTy slots canonPis env i d j ts (slotOrder slots) r [] [] []) of
                                    Just da -> Just (AltsRConsGadt grs smCanon da rest)
                                    Nothing ->
                                        synthFinite mode sig cr g wg alt >>=? \(SynthM altT da) ->
                                            case Is (extractSlotPis slots altT) of
                                                Is (Just pis) ->
                                                    decSlotMults q slots env pis >>=? \sm ->
                                                        eqTy altT (galtRTy slots pis env i d j ts (slotOrder slots) r [] [] []) >>=? \Refl ->
                                                            Just (AltsRConsGadt grs sm da rest)
                                                Is Nothing -> Nothing
checkAltsRFinite _ _ _ _ _ _ _ _ _ _ _ _ _ = Nothing

-- | Capture each expression in the context of its field or alternative.
checksForTerms ::
    SMode m ->
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (es :: List (I.Expr (LocalScope g))) -> TermChecksM m sig g (I.forgetEs es)
checksForTerms _ _ _ _ _ [] = NoTermChecks
checksForTerms mode sig cr g wg (e : es) = CheckTerm (Is (I.forgetE e)) (\t -> checkFiniteWithRuntime mode sig cr g wg e t) (checksForTerms mode sig cr g wg es)

-- | Check a finite expression against the supplied result type and retain its runtime sort.
checkFiniteWithRuntime :: SMode m -> foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (e :: I.Expr (LocalScope g)) (a :: Ty) -> Maybe (TypedCheckM m sig g (I.forgetE e) a)
checkFiniteWithRuntime mode sig cr g wg e a = case e of
    I.ECast source co ->
        bindMaybeDep2 (synthScoped mode sig cr g wg source) (coSynthFinite sig cr g wg co) $ \(TypedSynth h1 t de _) (CoSynth u v dc) ->
            eqTy t u >>=? \Refl ->
                eqTy a v >>=? \Refl ->
                    nominalRuntime sig cr g wg co v dc RightEnd >>=? \(SomeRuntimeType rt2) ->
                        case runtimeHeadOf sig g v rt2 of
                            Is h2 ->
                                eqTy h1 h2 >>=? \Refl ->
                                    Just (TypedCheck h2 (TyCast de dc rt2) rt2)
    I.ECastR source co ->
        bindMaybeDep2 (synthScoped mode sig cr g wg source) (rcoSynthFinite sig cr g wg co) $ \(TypedSynth h1 t de _) (RCoSynth u v dc) ->
            eqTy t u >>=? \Refl ->
                eqTy a v >>=? \Refl ->
                    representationalRuntime sig cr g wg co v dc RightEnd >>=? \(SomeRuntimeType rt2) ->
                        case runtimeHeadOf sig g v rt2 of
                            Is h2 ->
                                eqTy h1 h2 >>=? \Refl ->
                                    Just (TypedCheck h2 (TyCastR de dc rt2) rt2)
    _ -> synthScoped mode sig cr g wg e >>=? \(TypedSynth h b d rt) -> eqTy a b >>=? \Refl -> Just (TypedCheck h d rt)

-- | Check a finite expression against the supplied result type.
checkFinite :: SMode m -> foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (e :: I.Expr (LocalScope g)) (a :: Ty) -> Maybe (HasTypeM m sig g (I.forgetE e) a)
checkFinite mode sig cr g wg e a = checkFiniteWithRuntime mode sig cr g wg e a >>=? \(TypedCheck _ d _) -> Just d

{- | Return the derivation at its expected type.
| Check a selected endpoint at the required kind. Reflexivity exposes its input directly.
-}
nominalAt ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (co :: I.Co (LocalScope g)) (t :: Ty) (k :: Kind) ->
    CoHas sig g (I.forgetCo co) a b ->
    End a b t ->
    Maybe (HasKind sig g t k)
nominalAt sig cr g wg (I.CoRefl raw) _ k (CRefl _) side = case sameEndpoint side of
    Refl -> checkFiniteKind sig cr g wg raw k
nominalAt sig cr g wg co t k dc side = atKind k (nominalKind sig cr g wg co t dc side)

-- | Check the selected representational endpoint using its nominal evidence when available.
representationalAt ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (co :: I.RCo (LocalScope g)) (t :: Ty) (k :: Kind) ->
    RCoHas sig g (I.forgetRCo co) a b ->
    End a b t ->
    Maybe (HasKind sig g t k)
representationalAt sig cr g wg (I.RCoRefl raw) _ k (RCRefl _) side = case sameEndpoint side of
    Refl -> checkFiniteKind sig cr g wg raw k
representationalAt sig cr g wg (I.RCoSub co) t k (RCSub dc) side = nominalAt sig cr g wg co t k dc side
representationalAt sig cr g wg co t k dc side = atKind k (representationalKind sig cr g wg co t dc side)

-- | The two argument sequences meet their respective dependent parameter telescopes.
data KindedArgs sig g as bs ks left right where
    KindedArgs :: KArgs sig g as ks left -> KArgs sig g bs ks right -> KindedArgs sig g as bs ks left right

kindCoArgs ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (cs :: List (I.Co (LocalScope g))) (as :: List Ty) (bs :: List Ty) (ks :: List Kind) (left :: List Ty) (right :: List Ty) ->
    CoArgs sig g (I.forgetCos cs) as bs -> Maybe (KindedArgs sig g as bs ks left right)
kindCoArgs _ _ _ _ [] [] [] [] _ _ CoArgsNil = Just (KindedArgs KArgsNil KArgsNil)
kindCoArgs sig cr g wg (c : cs) (a : as) (b : bs) (k : ks) left right (CoArgsCons d ds) =
    nominalAt sig cr g wg c a (substParamsKind left k) d LeftEnd >>=? \ka ->
        nominalAt sig cr g wg c b (substParamsKind right k) d RightEnd >>=? \kb ->
            kindCoArgs sig cr g wg cs as bs ks (a : left) (b : right) ds >>=? \(KindedArgs xs ys) ->
                Just (KindedArgs (KArgsCons ka xs) (KArgsCons kb ys))
kindCoArgs _ _ _ _ _ _ _ _ _ _ _ = Nothing

-- | Well-formed value-index domain together with its runtime classifier head.
data IndexDomain sig g t where
    IndexDomain :: foreach (h :: Ty) -> WfKind sig g (KTy (KClassVal h) t) -> IndexDomain sig g t

-- | Recover the value-index kind domain of a coercion endpoint.
indexDomain ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (co :: I.Co (LocalScope g)) (t :: Ty) ->
    CoHas sig g (I.forgetCo co) a b -> End a b t -> Maybe (IndexDomain sig g t)
indexDomain sig cr g wg co t dc side =
    nominalRuntime sig cr g wg co t dc side >>=? \(SomeRuntimeType rt@(RuntimeType kr kt)) ->
        case runtimeHeadOf sig g t rt of
            Is h -> Just (IndexDomain h (WfKTy kr kt))

-- | Recover the sort-level kind domain of a coercion endpoint between @TTypeHead@s.
indexDomainSort ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (co :: I.Co (LocalScope g)) (t :: Ty) ->
    CoHas sig g (I.forgetCo co) a b -> End a b t -> Maybe (WfKind sig g (KTy KClassSort t))
indexDomainSort sig cr g wg co t@(TTypeHead _ _) dc side =
    nominalAt sig cr g wg co t (KTy KClassSort TSort) dc side >>=? \(KTypeHead kr) -> Just (WfKTypeHead kr)
indexDomainSort _ _ _ _ _ _ _ _ = Nothing

sameEndpoint :: End a a t -> a :~: t
sameEndpoint LeftEnd = Refl
sameEndpoint RightEnd = Refl

-- | Type an unreflected index by descending through the original type syntax.
unreflectedTerm ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (t :: I.Ty (LocalScope g)) -> Maybe (SynthM Irrel sig (relCtx g) (unreflect (I.forgetTy t)))
unreflectedTerm sig _ g wg (I.TVar x) = case (kindFromEntry sig g wg (lookupFinite g x) :: Maybe (SynthKind sig g (TVar (finToNat x)))) of
    Just (SynthKind (KTy (KClassVal _) a) k) -> Just (SynthM a (unreflectTyping g (TVar (finToNat x)) k))
    _ -> Nothing
unreflectedTerm _ _ _ _ I.TMultOne = Just (SynthM TMultiplicity TyMultOne)
unreflectedTerm _ _ _ _ I.TMultMany = Just (SynthM TMultiplicity TyMultMany)
unreflectedTerm sig cr g wg (I.TMultMul p q) =
    unreflectedTerm sig cr g wg p >>=? \(SynthM tp dp) ->
        eqTy tp TMultiplicity >>=? \Refl ->
            unreflectedTerm sig cr g wg q >>=? \(SynthM tq dq) ->
                eqTy tq TMultiplicity >>=? \Refl ->
                    Just (SynthM TMultiplicity (TyMultMul dp dq))
unreflectedTerm _ _ _ _ I.TSize0 = Just (SynthM TSize TySize0)
unreflectedTerm sig cr g wg (I.TSizeUp i) =
    unreflectedTerm sig cr g wg i >>=? \(SynthM ti di) ->
        eqTy ti TSize >>=? \Refl -> Just (SynthM TSize (TySizeUp di))
unreflectedTerm sig cr g wg (I.TSizeMax i j) =
    unreflectedTerm sig cr g wg i >>=? \(SynthM ti di) ->
        eqTy ti TSize >>=? \Refl ->
            unreflectedTerm sig cr g wg j >>=? \(SynthM tj dj) ->
                eqTy tj TSize >>=? \Refl -> Just (SynthM TSize (TySizeMax di dj))
unreflectedTerm sig cr g wg (I.TSizeFin i) =
    unreflectedTerm sig cr g wg i >>=? \(SynthM ti di) ->
        eqTy ti TSize >>=? \Refl -> Just (SynthM TExtSize (TySizeFin di))
unreflectedTerm _ _ _ _ I.TSizeInfty = Just (SynthM TExtSize TySizeInfty)
unreflectedTerm sig cr g wg (I.TTm e) = synthRelevant sig cr g wg e
unreflectedTerm sig cr g wg (I.TFam f args) = case relCtxLength g of
    Refl ->
        lookupDecl sig cr f >>=? \(Found decl l) -> case decl of
            MkIdxFamilyDecl ks res _ _ ->
                checkFiniteKArgs (checksForTypes sig cr (relCtx g) (relWfCtx g wg) args) ks [] >>=? \ka ->
                    idxFamilyResKindIn sig cr (relCtx g) (I.forgetTys args) l ka >>=? \kr ->
                        Just (SynthM (substParams (revTys (I.forgetTys args)) res) (TyIdxFamily l ka kr))
            _ -> Nothing
unreflectedTerm sig cr g wg (I.TPro d i ts fs) = case relCtxLength g of
    Refl ->
        lookupAlgEntry sig cr d >>=? \(FoundAlg _ ks cons ld alg ctbl) ->
            lookupConTable cons alg ctbl i >>=? \(Found (MkCon slots) lc) ->
                fieldsOfCheck slots >>=? \(ConFields _ fts fo) ->
                    eqTags (tagsTmTys (I.forgetTys fs)) (slotOrder slots) >>=? \Refl ->
                        checkFiniteKArgs (checksForTypes sig cr (relCtx g) (relWfCtx g wg) ts) ks [] >>=? \ka ->
                            unreflectedFields sig cr g wg fs (tyArgs (revTys (I.forgetTys ts))) fts fo >>=? \ok ->
                                Just (SynthM (tConApp d (I.forgetTys ts)) (TyCon (LookupAlg ld alg) lc ka ok))
unreflectedTerm _ _ _ _ (I.TLevVal _) = Just (SynthM TLevity (TyRepIndex IRILevVal KLevVal))
unreflectedTerm sig cr g wg (I.TRepBoxed lv) =
    checkFiniteKind sig cr g wg lv (kVal TLevity) >>=? \klv ->
        Just (SynthM TRuntimeRep (TyRepIndex IRIRepBoxed (KRepBoxed (relWkKind g klv))))
unreflectedTerm _ _ _ _ (I.TRepScalar _) = Just (SynthM TRuntimeRep (TyRepIndex IRIRepScalar KRepScalar))
unreflectedTerm sig cr g wg (I.TRepTuple rs) =
    checkFiniteKRepTys sig cr g wg rs >>=? \krs ->
        Just (SynthM TRuntimeRep (TyRepIndex IRIRepTuple (KRepTuple (relWkKRepTys g krs))))
unreflectedTerm sig cr g wg (I.TRepSum rs) =
    checkFiniteKRepTys sig cr g wg rs >>=? \krs ->
        Just (SynthM TRuntimeRep (TyRepIndex IRIRepSum (KRepSum (relWkKRepTys g krs))))
unreflectedTerm _ _ _ _ _ = Nothing

-- | Only ordinary fields have the tags emitted by unreflection.
unreflectedFields ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (fs :: List (I.Ty (LocalScope g))) (env :: List Arg) (fts :: List Ty) ->
    FieldsOf slots mpis fts ->
    Maybe (SlotsOkM Irrel sig (relCtx g) slots [] [] (unreflects (I.forgetTys fs)) env)
unreflectedFields _ _ _ _ [] _ [] FieldsOfNil = Just SlotsNil
unreflectedFields sig cr g wg (f : fs) env (a : as) (FieldsOfCons fo) =
    unreflectedTerm sig cr g wg f >>=? \(SynthM ty value) ->
        eqTy ty (substParamsD Zero env a) >>=? \Refl ->
            case Is (sourceResultForm (unreflect (I.forgetTy f))) of
                Is False -> Nothing
                Is True -> case sourceRuntime sig (relCtx g) (unreflect (I.forgetTy f)) (relWfCtx g wg) Refl value of
                    SomeRuntimeType rt@(RuntimeType _ ka) -> case runtimeHeadOf sig (relCtx g) (substParamsD Zero env a) rt of
                        Is h ->
                            eqTy h typeHeadLifted >>=? \Refl ->
                                case relIdem g of
                                    Refl ->
                                        unreflectedFields sig cr g wg fs (ArgTy (reflect (unreflect (I.forgetTy f))) : env) as fo >>=? \rest ->
                                            Just (SlotsField ka value rest)
unreflectedFields _ _ _ _ _ _ _ _ = Nothing

-- | Synthesize an expression endpoint in the relevant context under its original coercion.
endTerm ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (co :: I.Co (LocalScope g)) (t :: Ty) ->
    CoHas sig g (I.forgetCo co) a b ->
    End a b t ->
    Maybe (SynthM Irrel sig (relCtx g) (unreflect t))
endTerm sig _ g _ (I.CoRefl (I.TTm e)) _ (CRefl (KTm de _ _)) side = case sameEndpoint side of
    Refl -> case typeOfD sig (relCtx g) (I.forgetE e) de of
        Is a -> Just (SynthM a de)
endTerm sig cr g wg (I.CoRefl raw) _ (CRefl _) side = case sameEndpoint side of
    Refl -> unreflectedTerm sig cr g wg raw
endTerm sig cr g wg (I.CoSym c) t (CSym d) LeftEnd = endTerm sig cr g wg c t d RightEnd
endTerm sig cr g wg (I.CoSym c) t (CSym d) RightEnd = endTerm sig cr g wg c t d LeftEnd
endTerm sig cr g wg (I.CoTrans c _) t (CTrans d _) LeftEnd = endTerm sig cr g wg c t d LeftEnd
endTerm sig cr g wg (I.CoTrans _ c) t (CTrans _ d) RightEnd = endTerm sig cr g wg c t d RightEnd
endTerm sig _ g _ (I.CoStep e _) _ (CStep _ _ de) LeftEnd = case typeOfD sig (relCtx g) (I.forgetE e) de of
    Is a -> Just (SynthM a de)
endTerm sig _ g _ (I.CoStep _ e) _ (CStep _ de _) RightEnd = case typedCanon sig (I.forgetE e) de of
    Refl -> case typeOfD sig (relCtx g) (I.forgetE e) de of
        Is a -> Just (SynthM a de)
endTerm sig _ g _ (I.CoCall f cs) _ (CCall ds d1 _) LeftEnd = case coEndsArgs sig g (I.forgetCos cs) ds of
    Is2 as _ -> case typedCanon sig (applyArgs (I.forgetE f) (unreflects as)) d1 of
        Refl -> case typeOfD sig (relCtx g) (applyArgs (I.forgetE f) (unreflects as)) d1 of
            Is a -> Just (SynthM a d1)
endTerm sig _ g _ (I.CoCall f cs) _ (CCall ds _ d2) RightEnd = case coEndsArgs sig g (I.forgetCos cs) ds of
    Is2 _ as -> case typedCanon sig (applyArgs (I.forgetE f) (unreflects as)) d2 of
        Refl -> case typeOfD sig (relCtx g) (applyArgs (I.forgetE f) (unreflects as)) d2 of
            Is a -> Just (SynthM a d2)
endTerm sig _ g _ (I.CoGRefl t _) _ (CGRefl kt _ _) LeftEnd = case kindOfD sig g (I.forgetTy t) kt of
    Is (KTy (KClassVal _) a) -> Just (SynthM a (unreflectTyping g (I.forgetTy t) kt))
endTerm sig cr g wg (I.CoGRefl t c) _ (CGRefl kt dc _) RightEnd = coherentTerm sig cr g wg t c kt dc >>=? \(TypedSynth _ b de _) -> Just (SynthM b de)
endTerm sig _ g _ (I.CoAppE _ _) (TTm e) (CAppE _ _ de1 _) LeftEnd = case typeOfD sig (relCtx g) e de1 of
    Is a -> Just (SynthM a de1)
endTerm sig _ g _ (I.CoAppE _ _) (TTm e) (CAppE _ _ _ de2) RightEnd = case typeOfD sig (relCtx g) e de2 of
    Is a -> Just (SynthM a de2)
endTerm sig cr g wg co t dc side = case nominalKind sig cr g wg co t dc side of
    Just (SynthKind (KTy (KClassVal _) a) hk) -> Just (SynthM a (unreflectTyping g t hk))
    _ -> Nothing

-- | Type an unreflected index in the current context @g@.
unreflectedTermIn ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (t :: I.Ty (LocalScope g)) (a :: Ty) -> Maybe (HasTypeM Irrel sig g (unreflect (I.forgetTy t)) a)
unreflectedTermIn _ _ g _ (I.TVar x) a = case lookupFinite g x of
    FoundEntry (ETerm b) l -> eqTy b a >>=? \Refl -> Just (TyVar l)
    FoundEntry (ERet b) l -> eqTy b a >>=? \Refl -> Just (TyVarR l)
    FoundEntry (ETypeR b) l -> eqTy b a >>=? \Refl -> Just (TyVarTR l)
    _ -> Nothing
unreflectedTermIn _ _ _ _ I.TMultOne a = eqTy TMultiplicity a >>=? \Refl -> Just TyMultOne
unreflectedTermIn _ _ _ _ I.TMultMany a = eqTy TMultiplicity a >>=? \Refl -> Just TyMultMany
unreflectedTermIn sig cr g wg (I.TMultMul p q) a =
    eqTy TMultiplicity a >>=? \Refl ->
        unreflectedTermIn sig cr g wg p TMultiplicity >>=? \dp ->
            unreflectedTermIn sig cr g wg q TMultiplicity >>=? \dq ->
                Just (TyMultMul dp dq)
unreflectedTermIn _ _ _ _ I.TSize0 a = eqTy TSize a >>=? \Refl -> Just TySize0
unreflectedTermIn sig cr g wg (I.TSizeUp i) a =
    eqTy TSize a >>=? \Refl -> unreflectedTermIn sig cr g wg i TSize >>=? \di -> Just (TySizeUp di)
unreflectedTermIn sig cr g wg (I.TSizeMax i j) a =
    eqTy TSize a >>=? \Refl ->
        unreflectedTermIn sig cr g wg i TSize >>=? \di ->
            unreflectedTermIn sig cr g wg j TSize >>=? \dj -> Just (TySizeMax di dj)
unreflectedTermIn sig cr g wg (I.TSizeFin i) a =
    eqTy TExtSize a >>=? \Refl -> unreflectedTermIn sig cr g wg i TSize >>=? \di -> Just (TySizeFin di)
unreflectedTermIn _ _ _ _ I.TSizeInfty a = eqTy TExtSize a >>=? \Refl -> Just TySizeInfty
unreflectedTermIn sig cr g wg (I.TTm e) a = checkFinite SIrrel sig cr g wg e a
unreflectedTermIn sig cr g wg (I.TFam f args) a =
    lookupDecl sig cr f >>=? \(Found decl l) -> case decl of
        MkIdxFamilyDecl ks res _ _ ->
            checkFiniteKArgs (checksForTypes sig cr g wg args) ks [] >>=? \ka ->
                eqTy (substParams (revTys (I.forgetTys args)) res) a >>=? \Refl ->
                    idxFamilyResKindIn sig cr g (I.forgetTys args) l ka >>=? \kr ->
                        Just (TyIdxFamily l ka kr)
        _ -> Nothing
unreflectedTermIn sig cr g wg (I.TPro d i ts fs) a =
    lookupAlgEntry sig cr d >>=? \(FoundAlg _ ks cons ld alg ctbl) ->
        eqTy (tConApp d (I.forgetTys ts)) a >>=? \Refl ->
            lookupConTable cons alg ctbl i >>=? \(Found (MkCon slots) lc) ->
                fieldsOfCheck slots >>=? \(ConFields _ fts fo) ->
                    eqTags (tagsTmTys (I.forgetTys fs)) (slotOrder slots) >>=? \Refl ->
                        checkFiniteKArgs (checksForTypes sig cr g wg ts) ks [] >>=? \ka ->
                            unreflectedFieldsIn sig cr g wg fs (tyArgs (revTys (I.forgetTys ts))) fts fo >>=? \ok ->
                                Just (TyCon (LookupAlg ld alg) lc ka ok)
unreflectedTermIn _ _ _ _ (I.TLevVal _) a = eqTy TLevity a >>=? \Refl -> Just (TyRepIndex IRILevVal KLevVal)
unreflectedTermIn sig cr g wg (I.TRepBoxed lv) a =
    eqTy TRuntimeRep a >>=? \Refl ->
        checkFiniteKind sig cr g wg lv (kVal TLevity) >>=? \klv ->
            Just (TyRepIndex IRIRepBoxed (KRepBoxed klv))
unreflectedTermIn _ _ _ _ (I.TRepScalar _) a = eqTy TRuntimeRep a >>=? \Refl -> Just (TyRepIndex IRIRepScalar KRepScalar)
unreflectedTermIn sig cr g wg (I.TRepTuple rs) a =
    eqTy TRuntimeRep a >>=? \Refl ->
        checkFiniteKRepTys sig cr g wg rs >>=? \krs ->
            Just (TyRepIndex IRIRepTuple (KRepTuple krs))
unreflectedTermIn sig cr g wg (I.TRepSum rs) a =
    eqTy TRuntimeRep a >>=? \Refl ->
        checkFiniteKRepTys sig cr g wg rs >>=? \krs ->
            Just (TyRepIndex IRIRepSum (KRepSum krs))
unreflectedTermIn _ _ _ _ _ _ = Nothing

-- | Type the ordinary fields of a promoted constructor in @g@.
unreflectedFieldsIn ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (fs :: List (I.Ty (LocalScope g))) (env :: List Arg) (fts :: List Ty) ->
    FieldsOf slots mpis fts ->
    Maybe (SlotsOkM Irrel sig g slots [] [] (unreflects (I.forgetTys fs)) env)
unreflectedFieldsIn _ _ _ _ [] _ [] FieldsOfNil = Just SlotsNil
unreflectedFieldsIn sig cr g wg (f : fs) env (a : as) (FieldsOfCons fo) =
    unreflectedTermIn sig cr g wg f (substParamsD Zero env a) >>=? \value ->
        case Is (sourceResultForm (unreflect (I.forgetTy f))) of
            Is False -> Nothing
            Is True -> case sourceRuntime sig g (unreflect (I.forgetTy f)) wg Refl value of
                SomeRuntimeType rt@(RuntimeType _ ka) -> case runtimeHeadOf sig g (substParamsD Zero env a) rt of
                    Is h ->
                        eqTy h typeHeadLifted >>=? \Refl ->
                            unreflectedFieldsIn sig cr g wg fs (ArgTy (reflect (unreflect (I.forgetTy f))) : env) as fo >>=? \rest ->
                                Just (SlotsField (relWkKind g ka) value rest)
unreflectedFieldsIn _ _ _ _ _ _ _ _ = Nothing

-- | Recover a term derivation in @g@ for an endpoint of an argument coercion.
endTermIn ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (co :: I.Co (LocalScope g)) (t :: Ty) (a :: Ty) ->
    CoHas sig g (I.forgetCo co) u v ->
    HasKind sig g t (KTy (KClassVal h) a) ->
    End u v t ->
    Maybe (HasTypeM Irrel sig g (unreflect t) a)
endTermIn sig cr g wg (I.CoRefl raw) _ a (CRefl _) _ side = case sameEndpoint side of
    Refl -> unreflectedTermIn sig cr g wg raw a
endTermIn sig cr g wg (I.CoSym c) t a (CSym d) kt LeftEnd =
    endTermIn sig cr g wg c t a d kt RightEnd
endTermIn sig cr g wg (I.CoSym c) t a (CSym d) kt RightEnd =
    endTermIn sig cr g wg c t a d kt LeftEnd
endTermIn sig cr g wg (I.CoTrans c _) t a (CTrans d _) kt LeftEnd =
    endTermIn sig cr g wg c t a d kt LeftEnd
endTermIn sig cr g wg (I.CoTrans _ c) t a (CTrans _ d) kt RightEnd =
    endTermIn sig cr g wg c t a d kt RightEnd
endTermIn sig cr g wg (I.CoGRefl t _) _ a (CGRefl _ _ _) _ LeftEnd =
    unreflectedTermIn sig cr g wg t a
endTermIn sig cr g wg (I.CoGRefl t c) _ b (CGRefl _ dc _) _ RightEnd = case coEnds sig g (I.forgetCo c) dc of
    Is2 a a2 ->
        eqTy a2 b >>=? \Refl ->
            unreflectedTermIn sig cr g wg t a >>=? \de ->
                nominalRuntime sig cr g wg c b dc RightEnd >>=? \(SomeRuntimeType rt2) ->
                    Just (TyCast de dc rt2)
endTermIn sig cr g wg (I.CoStep e _) _ a (CStep _ _ _) _ LeftEnd =
    checkFinite SIrrel sig cr g wg e a >>=? \de -> case typedCanon sig (I.forgetE e) de of
        Refl -> Just de
endTermIn sig cr g wg (I.CoStep _ e) _ a (CStep _ _ _) _ RightEnd =
    checkFinite SIrrel sig cr g wg e a >>=? \de -> case typedCanon sig (I.forgetE e) de of
        Refl -> Just de
endTermIn sig _ g _ _ t a _ kt _ = termFromKind sig g t a kt

-- | Check the type at this endpoint in the context in which its case is typed.
endAnnotation ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (co :: I.Co (LocalScope g)) (t :: Ty) (k :: Kind) ->
    CoHas sig g (I.forgetCo co) a b ->
    End a b t ->
    Maybe (HasKind sig (relCtx g) t k)
endAnnotation sig cr g wg (I.CoRefl raw) _ k (CRefl _) side = case sameEndpoint side of
    Refl -> case relCtxLength g of
        Refl -> checkFiniteKind sig cr (relCtx g) (relWfCtx g wg) raw k
endAnnotation sig cr g wg co t k dc side = relWkKind g <$> nominalAt sig cr g wg co t k dc side

-- | The inferred type and proof of each arm in one case endpoint.
data TypedArms (m :: EvalMode) sig g ts where
    NoArms :: TypedArms m sig g []
    NextArm :: SynthM m sig g (unreflect t) -> TypedArms m sig g ts -> TypedArms m sig g (t : ts)

data ArmsPair (m :: EvalMode) sig g as bs where
    ArmsPair :: TypedArms m sig g as -> TypedArms m sig g bs -> ArmsPair m sig g as bs

synthEndArms ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (ks :: List (I.Co (LocalScope g))) (as :: List Ty) (bs :: List Ty) ->
    CoArgs sig g (I.forgetCos ks) as bs -> Maybe (ArmsPair Irrel sig (relCtx g) as bs)
synthEndArms _ _ _ _ [] [] [] CoArgsNil = Just (ArmsPair NoArms NoArms)
synthEndArms sig cr g wg (co : ks) (a : as) (b : bs) (CoArgsCons dc rest) =
    endTerm sig cr g wg co a dc LeftEnd >>=? \(SynthM u left) ->
        endTerm sig cr g wg co b dc RightEnd >>=? \(SynthM v right) ->
            synthEndArms sig cr g wg ks as bs rest >>=? \(ArmsPair ls rs) ->
                Just (ArmsPair (NextArm (SynthM u left) ls) (NextArm (SynthM v right) rs))
synthEndArms _ _ _ _ _ _ _ _ = Nothing

ordinaryArms ::
    foreach (q :: Ty) (arms :: List Ty) (cs :: List Con) (ts :: List Ty) (hr :: Ty) (r :: Ty) ->
    TypedArms m sig g arms -> Maybe (AltsOkM m sig g q (unreflects arms) cs ts hr r)
ordinaryArms _ [] [] _ _ _ NoArms = Just AltsNil
ordinaryArms q (_ : arms) (MkCon slots : cs) ts hr r (NextArm (SynthM a h) hs) =
    let env = tyArgs (revTys ts)
     in case Is (extractSlotPis slots a) of
            Is (Just pis) ->
                decSlotMults q slots env pis >>=? \sm ->
                    eqTy a (galtTyH slots pis env hr r) >>=? \Refl ->
                        ordinaryArms q arms cs ts hr r hs >>=? \rest -> Just (AltsCons sm h rest)
            Is Nothing -> Nothing
ordinaryArms _ _ _ _ _ _ _ = Nothing

retainedArmsAt ::
    foreach (q :: Ty) (arms :: List Ty) (cs :: List Con) (ts :: List Ty) (i :: Ty) (d :: Nat) (j :: Nat) (r :: Ty) ->
    TypedArms m sig g arms -> Maybe (AltsROkM m sig g q (unreflects arms) cs ts i d j r)
retainedArmsAt _ [] [] _ _ _ _ _ NoArms = Just AltsRNil
retainedArmsAt q (_ : arms) (MkCon slots : cs) ts i d j r (NextArm (SynthM a h) hs) =
    let env = tyArgs (revTys ts)
     in retainedArmsAt q arms cs ts i d (Succ j) r hs >>=? \rest ->
            case fieldsOfCheck slots of
                Just (ConFields mpis fs fo) ->
                    case Is (extractFieldPis mpis a) of
                        Is (Just pis) ->
                            decFieldMults q mpis env pis >>=? \fm ->
                                eqTy a (altTy pis fs env i d j ts r []) >>=? \Refl ->
                                    Just (AltsRCons fo fm h rest)
                        Is Nothing -> Nothing
                Nothing ->
                    nonVanillaRetSlotsDec slots >>=? \grs ->
                        case Is (extractSlotPis slots a) of
                            Is (Just pis) ->
                                decSlotMults q slots env pis >>=? \sm ->
                                    eqTy a (galtRTy slots pis env i d j ts (slotOrder slots) r [] [] []) >>=? \Refl ->
                                        Just (AltsRConsGadt grs sm h rest)
                            Is Nothing -> Nothing
retainedArmsAt _ _ _ _ _ _ _ _ _ = Nothing

endRuntime ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (co :: I.Co (LocalScope g)) (t :: Ty) ->
    CoHas sig g (I.forgetCo co) a b ->
    End a b t ->
    Maybe (SomeRuntimeType sig (relCtx g) t)
endRuntime sig cr g wg (I.CoRefl raw) _ (CRefl _) side = case sameEndpoint side of
    Refl -> case relCtxLength g of
        Refl -> checkRuntimeType sig cr (relCtx g) (relWfCtx g wg) raw
endRuntime sig cr g wg co t dc side =
    nominalRuntime sig cr g wg co t dc side >>=? \(SomeRuntimeType rt) ->
        Just (SomeRuntimeType (relWkRuntime g rt))

-- | Build the endpoint of ordinary case congruence from its checked pieces.
ordinaryEnd ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach
        (q :: I.Ty (LocalScope g))
        (rc :: I.Co (LocalScope g))
        (r :: Ty) ->
    CoHas sig g (I.forgetCo rc) r1 r2 ->
    End r1 r2 r ->
    foreach (sc :: I.Co (LocalScope g)) (s :: Ty) ->
    CoHas sig g (I.forgetCo sc) s1 s2 ->
    End s1 s2 s ->
    foreach (arms :: List Ty) ->
    TypedArms Irrel sig (relCtx g) arms ->
    Maybe (HasTypeM Irrel sig (relCtx g) (caseTerm (I.forgetTy q) r s arms) r)
ordinaryEnd sig cr g wg q rc r dr re sc s ds se arms hs =
    case relCtxLength g of
        Refl ->
            checkFiniteKind sig cr (relCtx g) (relWfCtx g wg) q (kVal TMultiplicity) >>=? \kq ->
                endTerm sig cr g wg sc s ds se >>=? \(SynthM u h) ->
                    case Is (sourceResultForm (unreflect s)) of
                        Is False -> Nothing
                        Is True -> case sourceRuntime sig (relCtx g) (unreflect s) (relWfCtx g wg) Refl h of
                            SomeRuntimeType srt ->
                                conScrutinee sig (relCtx g) u h srt >>=? \(ConScrutinee d ts scrut kd) ->
                                    lookupAlgEntry sig cr d >>=? \(FoundAlg _ ks cs ld alg _) ->
                                        let lAlg = LookupAlg ld alg
                                            ka = algKindToKArgs (tConApp d ts) ks lAlg kd (tConSpineConApp d ts)
                                         in endRuntime sig cr g wg rc r dr re >>=? \(SomeRuntimeType kr) ->
                                                case runtimeHeadOf sig (relCtx g) r kr of
                                                    Is hr ->
                                                        ordinaryArms (I.forgetTy q) arms cs ts hr r hs >>=? \branches -> Just (TyCase kq scrut lAlg ka kr branches)

-- | Build the retained case using the index and refinement of this endpoint.
retainedEnd ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach
        (q :: I.Ty (LocalScope g))
        (ic :: I.Co (LocalScope g))
        (i :: Ty) ->
    CoHas sig g (I.forgetCo ic) i1 i2 ->
    End i1 i2 i ->
    foreach (refinement :: I.Co (LocalScope g)) (rc :: I.Co (LocalScope g)) (r :: Ty) ->
    CoHas sig g (I.forgetCo rc) r1 r2 ->
    End r1 r2 r ->
    foreach (sc :: I.Co (LocalScope g)) (s :: Ty) ->
    CoHas sig g (I.forgetCo sc) s1 s2 ->
    End s1 s2 s ->
    foreach (arms :: List Ty) ->
    TypedArms Irrel sig (relCtx g) arms ->
    Maybe (HasTypeM Irrel sig (relCtx g) (retainedCaseTerm (I.forgetTy q) i (I.forgetCo refinement) r s arms) r)
retainedEnd sig cr g wg q ic i di ie refinement rc r dr re sc s ds se arms hs =
    case relCtxLength g of
        Refl ->
            checkFiniteKind sig cr (relCtx g) (relWfCtx g wg) q (kVal TMultiplicity) >>=? \kq ->
                endTerm sig cr g wg sc s ds se >>=? \(SynthM u h) ->
                    case Is (sourceResultForm (unreflect s)) of
                        Is False -> Nothing
                        Is True -> case sourceRuntime sig (relCtx g) (unreflect s) (relWfCtx g wg) Refl h of
                            SomeRuntimeType srt ->
                                conScrutinee sig (relCtx g) u h srt >>=? \(ConScrutinee d ts scrut kd) ->
                                    lookupAlgEntry sig cr d >>=? \(FoundAlg _ ks cs ld alg _) ->
                                        let lAlg = LookupAlg ld alg
                                            ka = algKindToKArgs (tConApp d ts) ks lAlg kd (tConSpineConApp d ts)
                                         in endAnnotation sig cr g wg ic i (kVal (tConApp d ts)) di ie >>=? \ki ->
                                                coSynthFinite sig cr (relCtx g) (relWfCtx g wg) refinement >>=? \(CoSynth i' s' dco) ->
                                                    eqTy i i' >>=? \Refl ->
                                                        eqTy (reflect (unreflect s)) s' >>=? \Refl ->
                                                            endAnnotation sig cr g wg rc r kType dr re >>=? \kr ->
                                                                retainedArmsAt (I.forgetTy q) arms cs ts i d Zero r hs >>=? \branches ->
                                                                    Just (TyCaseR kq scrut ki dco lAlg ka kr branches)

-- | Check an expression against a type.
check :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) (e :: Expr) (a :: Ty) -> Maybe (HasType sig g e a)
check sig roles g e a = let cr = prepareRoles sig roles in validatedContext sig cr g >>=? \wg -> checkWithContext sig cr g wg e a

checkWithContext :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (e :: Expr) (a :: Ty) -> Maybe (HasType sig g e a)
checkWithContext sig cr g wg e a =
    I.elaborateE (lenCtx g) (lenCtx g) e >>=? \(I.ImageE (Is scoped) Refl) -> checkFinite SRuntime sig cr g wg scoped a

-- | Check that the slots of a telescope are well formed.
wfSlots :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (ps :: List Entry) -> WfCtx sig ps -> foreach (slots :: List Slot) -> Maybe (WfSlots sig ps slots)
wfSlots _ _ _ _ [] = Just WfSlotsNil
wfSlots sig cr ps wps (SEx k : slots) =
    bindMaybeDep2 (wfKindWithContext sig cr ps wps k) (I.elaborateK (lenCtx ps) (lenCtx ps) k) $ \wk sc ->
        wfSlots sig cr (EType k : ps) (ExtendCtx (TypeEntry wk) wps) slots >>=? \ws ->
            Just (WfSlotsEx wk sc ws)
wfSlots sig cr ps wps (SEq k1 k2 (MkEqn l rt) : slots) =
    wfResultKindWithContext sig cr ps wps k1 >>=? \wrk1 ->
        wfResultKindWithContext sig cr ps wps k2 >>=? \wrk2 ->
            checkKindWithContext sig cr ps wps l k1 >>=? \kl ->
                checkKindWithContext sig cr ps wps rt k2 >>=? \kr ->
                    I.elaborateK (lenCtx ps) (lenCtx ps) k1 >>=? \sk1 ->
                        I.elaborateK (lenCtx ps) (lenCtx ps) k2 >>=? \sk2 ->
                            I.elaborateTy (lenCtx ps) (lenCtx ps) l >>=? \sl ->
                                I.elaborateTy (lenCtx ps) (lenCtx ps) rt >>=? \sr ->
                                    wfSlots sig cr (ECoer l rt : ps) (ExtendCtx (NomEntry kl kr) wps) slots >>=? \ws ->
                                        Just (WfSlotsEq wrk1 wrk2 kl kr sk1 sk2 sl sr ws)
wfSlots sig cr ps wps (SEqR (MkEqn l rt) : slots) =
    checkKindWithContext sig cr ps wps l kType >>=? \kl ->
        bindMaybeDep2 (checkKindWithContext sig cr ps wps rt kType) (I.elaborateTy (lenCtx ps) (lenCtx ps) l) $ \kr sl ->
            bindMaybeDep2 (I.elaborateTy (lenCtx ps) (lenCtx ps) rt) (wfSlots sig cr ps wps slots) $ \sr ws ->
                Just (WfSlotsEqR kl kr sl sr ws)
wfSlots sig cr ps wps (SPrimField _ : slots) = wfSlots sig cr ps wps slots >>=? \ws -> Just (WfSlotsPrim ws)
wfSlots sig cr ps wps (SSizeOrd rel s l rt : slots) =
    checkKindWithContext sig cr ps wps l (sizeOrdLeftKind rel s) >>=? \kl ->
        bindMaybeDep2 (checkKindWithContext sig cr ps wps rt (sizeSortKind s)) (I.elaborateTy (lenCtx ps) (lenCtx ps) l) $ \kr sl ->
            bindMaybeDep2 (I.elaborateTy (lenCtx ps) (lenCtx ps) rt) (wfSlots sig cr ps wps slots) $ \sr ws ->
                Just (WfSlotsSizeOrd kl kr sl sr ws)
wfSlots sig cr ps wps (SField mp f : slots) =
    bindMaybeDep2 (checkKindWithContext sig cr ps wps mp (kVal TMultiplicity)) (I.elaborateTy (lenCtx ps) (lenCtx ps) mp) $ \kmp scmp ->
        bindMaybeDep2 (checkKindWithContext sig cr ps wps f kType) (I.elaborateTy (lenCtx ps) (lenCtx ps) f) $ \k sc ->
            wfSlots sig cr (ERet f : ps) (ExtendCtx (RetEntry (SomeRuntimeType (liftedResult k))) wps) slots >>=? \ws ->
                Just (WfSlotsField kmp scmp k sc ws)

-- | Check the parameter telescope kinds of a declaration.
wfKinds :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (ps :: List Entry) -> WfCtx sig ps -> foreach (ks :: List Kind) -> Maybe (WfKinds sig ps ks)
wfKinds _ _ _ _ [] = Just WfKindsNil
wfKinds sig cr ps wps (k : ks) =
    bindMaybeDep2 (wfKindWithContext sig cr ps wps k) (I.elaborateK Zero (lenCtx ps) k) $ \wk sc ->
        wfKinds sig cr (EType k : ps) (ExtendCtx (TypeEntry wk) wps) ks >>=? \wks -> Just (WfKindsCons wk sc wks)

-- | Check the arguments of a construction at a telescope.
checkFiniteSlots ::
    SMode m ->
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (slots :: List Slot) (xs :: List (I.Ty (LocalScope g))) (kos :: List (I.RArg (LocalScope g))) (es :: List (I.Expr (LocalScope g))) (env :: List Arg) ->
    Maybe (SlotsOkM m sig g slots (I.forgetTys xs) (I.forgetRArgs kos) (I.forgetEs es) env)
checkFiniteSlots mode sig cr g wg slots xs kos es env =
    checkSlots g slots (checksForTypes sig cr g wg xs) (checksForCoArgs sig cr g wg kos) (checksForTerms mode sig cr g wg es) env

-- | Capture each equality argument before the slot supplies its endpoints.
checksForCoArgs ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (args :: List (I.RArg (LocalScope g))) -> CoArgChecks sig g (I.forgetRArgs args)
checksForCoArgs _ _ _ _ [] = NoCoArgChecks
checksForCoArgs sig cr g wg (arg : cs) = case arg of
    I.RANom c ->
        CheckNom
            (Is (I.forgetCo c))
            ( \l r ->
                coSynthFinite sig cr g wg c >>=? \(CoSynth a b d) ->
                    eqTy a l >>=? \Refl -> eqTy b r >>=? \Refl -> Just d
            )
            (checksForCoArgs sig cr g wg cs)
    I.RARep c ->
        CheckRep
            ( \l r ->
                rcoSynthFinite sig cr g wg c >>=? \(RCoSynth a b d) ->
                    eqTy a l >>=? \Refl -> eqTy b r >>=? \Refl -> Just d
            )
            (checksForCoArgs sig cr g wg cs)
    I.RASizeOrd ev ->
        CheckSizeOrd
            ( \p ->
                sizeOrdSynthFinite sig cr g wg ev >>=? \(SizeOrdSynth p' d) ->
                    eqTy p p' >>=? \Refl -> Just d
            )
            (checksForCoArgs sig cr g wg cs)
    I.RASizeSub _ -> CheckSizeSub
    I.RAPhant _ _ -> PhantomArg

-- | Outer head tag witness for a type.
data TyHeadOf (t :: Ty) where
    TyHeadOf :: foreach (h :: Nat) -> TyHead t h -> TyHeadOf t

-- | Compute the tag of a rigid outer type form.
tyHeadOf :: foreach (t :: Ty) -> Maybe (TyHeadOf t)
tyHeadOf (TArr _ _ _ _ _ _ _) = Just (TyHeadOf 0 THArr)
tyHeadOf (TAll _ _ _ _) = Just (TyHeadOf 1 THAll)
tyHeadOf (TPi _ v _ _ _) = Just (TyHeadOf (retHeadTag v) THPi)
tyHeadOf (TCoArr _ _ _ _ _) = Just (TyHeadOf 3 THCoArr)
tyHeadOf (TCoArrR _ _ _) = Just (TyHeadOf 10 THCoArrR)
tyHeadOf (TCon _) = Just (TyHeadOf 4 THCon)
tyHeadOf (TPrim _) = Just (TyHeadOf 8 THPrim)
tyHeadOf (TSolo _) = Nothing
tyHeadOf (TPro _ _ _ _) = Just (TyHeadOf 5 THPro)
tyHeadOf (TApp f _) = rigidHead f >>=? \h -> Just (TyHeadOf 6 (THApp h))
tyHeadOf (TExists _ _ _) = Just (TyHeadOf 7 THExists)
tyHeadOf TMatchability = Just (TyHeadOf 9 THMatchability)
tyHeadOf TMultiplicity = Just (TyHeadOf 11 THMultiplicity)
tyHeadOf TMultOne = Just (TyHeadOf 12 THMultOne)
tyHeadOf TMultMany = Just (TyHeadOf 13 THMultMany)
tyHeadOf (TMultMul _ _) = Just (TyHeadOf 14 THMultMul)
tyHeadOf TSize = Just (TyHeadOf 15 THSize)
tyHeadOf TExtSize = Just (TyHeadOf 16 THExtSize)
tyHeadOf TSize0 = Just (TyHeadOf 17 THSize0)
tyHeadOf (TSizeUp _) = Just (TyHeadOf 18 THSizeUp)
tyHeadOf (TSizeMax _ _) = Nothing
tyHeadOf (TSizeFin _) = Just (TyHeadOf 19 THSizeFin)
tyHeadOf TSizeInfty = Just (TyHeadOf 20 THSizeInfty)
tyHeadOf (TSizeLt SortSize _ _) = Just (TyHeadOf 21 THSizeLtFin)
tyHeadOf (TSizeLt SortExtSize _ _) = Just (TyHeadOf 22 THSizeLtExt)
tyHeadOf (TSizeLe SortSize _ _) = Just (TyHeadOf 23 THSizeLeFin)
tyHeadOf (TSizeLe SortExtSize _ _) = Just (TyHeadOf 24 THSizeLeExt)
tyHeadOf (TSizeSub _ _) = Just (TyHeadOf 25 THSizeSub)
tyHeadOf (TDelayed SortSize _ _ _) = Just (TyHeadOf 26 THDelayedFin)
tyHeadOf (TDelayed SortExtSize _ _ _) = Just (TyHeadOf 27 THDelayedExt)
tyHeadOf (TSizeArr _ _) = Just (TyHeadOf 28 THSizeArr)
tyHeadOf TSort = Just (TyHeadOf 29 THSort)
tyHeadOf (TTypeHead SortType _) = Just (TyHeadOf 30 THTypeHeadType)
tyHeadOf (TTypeHead SortConstraint _) = Just (TyHeadOf 31 THTypeHeadConstraint)
tyHeadOf TLevity = Just (TyHeadOf 32 THLevity)
tyHeadOf (TLevVal LevLifted) = Just (TyHeadOf 33 THLevLifted)
tyHeadOf (TLevVal LevUnlifted) = Just (TyHeadOf 34 THLevUnlifted)
tyHeadOf TRuntimeRep = Just (TyHeadOf 35 THRuntimeRep)
tyHeadOf (TRepBoxed _) = Just (TyHeadOf 36 THRepBoxed)
tyHeadOf (TRepScalar _) = Just (TyHeadOf 37 THRepScalar)
tyHeadOf (TRepTuple _) = Just (TyHeadOf 38 THRepTuple)
tyHeadOf (TRepSum _) = Just (TyHeadOf 39 THRepSum)
tyHeadOf (TStatePrim _) = Just (TyHeadOf 40 THStatePrim)
tyHeadOf (TUnboxedTuple _ _) = Just (TyHeadOf 41 THUTuple)
tyHeadOf (TUnboxedSum _ _) = Just (TyHeadOf 42 THUSum)
tyHeadOf (THidden _) = Nothing
tyHeadOf (TFam _ _) = Nothing
tyHeadOf (TVar _) = Nothing
tyHeadOf (TCast _ _) = Nothing
tyHeadOf (TCApp _ _) = Nothing
tyHeadOf (TTm _) = Nothing

-- | Decide that two types have distinct outer heads.
apartDec :: foreach (t1 :: Ty) (t2 :: Ty) -> Maybe (Apart t1 t2)
apartDec (TTm (ELit a)) (TTm (ELit b)) =
    eqPrimTy (litType a) (litType b) >>=? \same ->
        case isTrue (litLT a b) Refl of
            Just lt -> Just (ApartLit same (Left lt))
            Nothing -> isTrue (litLT b a) Refl >>=? \gt -> Just (ApartLit same (Right gt))
apartDec (TTm (EMatch m)) (TTm (EMatch u)) = ApartMatch <$> neqDec (matchFlagTag m) (matchFlagTag u)
apartDec (TRepScalar r1) (TRepScalar r2) = ApartScalarRep <$> neqDec (scalarRepTag r1) (scalarRepTag r2)
apartDec (TArr tm1 (TTm (EMatch m)) _ _ _ _ _) (TArr tm2 (TTm (EMatch u)) _ _ _ _ _) =
    (ApartArrMode <$> neqDec (termModeTag tm1) (termModeTag tm2))
        <|> (ApartArrMatch <$> neqDec (matchFlagTag m) (matchFlagTag u))
apartDec (TArr tm1 _ _ _ _ _ _) (TArr tm2 _ _ _ _ _ _) = ApartArrMode <$> neqDec (termModeTag tm1) (termModeTag tm2)
apartDec (TAll tm1 _ _ _) (TAll tm2 _ _ _) = ApartAllMode <$> neqDec (termModeTag tm1) (termModeTag tm2)
apartDec t1@(TPi tm1 _ _ _ _) t2@(TPi tm2 _ _ _ _) =
    (ApartPiMode <$> neqDec (termModeTag tm1) (termModeTag tm2))
        <|> bindMaybeDep2 (tyHeadOf t1) (tyHeadOf t2) (\(TyHeadOf h1 th1) (TyHeadOf h2 th2) -> neqDec h1 h2 >>=? \n -> Just (ApartHead th1 th2 n))
apartDec (TPro _ i _ _) (TPro _ j _ _) = neqDec i j >>=? \n -> Just (ApartPro n)
apartDec (TCon d1) (TCon d2) = neqDec d1 d2 >>=? \n -> Just (ApartCon n)
apartDec t1 t2 =
    bindMaybeDep2 (tyHeadOf t1) (tyHeadOf t2) $ \(TyHeadOf h1 th1) (TyHeadOf h2 th2) ->
        neqDec h1 h2 >>=? \n -> Just (ApartHead th1 th2 n)

-- | Reuse the formation premises for a checked parameter telescope.
parameterContext :: foreach (ps :: List Entry) (ks :: List Kind) -> WfCtx sig ps -> WfKinds sig ps ks -> WfCtx sig (paramCtxAcc ps ks)
parameterContext _ [] wg WfKindsNil = wg
parameterContext ps (k : ks) wg (WfKindsCons wk _ rest) = parameterContext (EType k : ps) ks (ExtendCtx (TypeEntry wk) wg) rest

-- | Check each constructor of a declaration with the parameter kinds @ks@.
wfCons :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (ks :: List Kind) -> WfCtx sig (paramCtx ks) -> foreach (cs :: List Con) -> Maybe (WfCons sig ks cs)
wfCons _ _ _ _ [] = Just WfConsNil
wfCons sig cr ks wps (con : cs) = case con of
    MkCon slots ->
        bindMaybeDep2
            (wfSlots sig cr (paramCtx ks) wps slots)
            (wfCons sig cr ks wps cs)
            (\ws wc -> Just (WfConsCons (WfCon ws) wc))

-- | Check that each declaration of a list is well formed.
wfDecls :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (ds :: List Decl) -> Maybe (WfDecls sig ds)
wfDecls _ _ [] = Just WfDeclsNil
wfDecls sig cr (decl : ds) = case decl of
    MkDecl ks cs ->
        wfKinds sig cr [] EmptyCtx ks >>=? \wks ->
            wfCons sig cr ks (parameterContext [] ks EmptyCtx wks) cs >>=? \wc ->
                wfDecls sig cr ds >>=? \wd -> Just (WfDeclsCons wks wc wd)
    MkCoDecl ks cs ->
        wfKinds sig cr [] EmptyCtx ks >>=? \wks ->
            wfCons sig cr ks (parameterContext [] ks EmptyCtx wks) cs >>=? \wc ->
                wfDecls sig cr ds >>=? \wd -> Just (WfDeclsCoCons wks wc wd)
    MkFamilyDecl ks mode rules ->
        familyFormation ks mode rules >>=? \formation ->
            bindMaybeDep2 (wfKinds sig cr [] EmptyCtx ks) (wfFamilyRules sig cr ks rules) $ \wk wr ->
                wfDecls sig cr ds >>=? \wd -> Just (WfDeclsFamily wk formation wr wd)
    MkIdxFamilyDecl ks res mode rules ->
        familyFormation ks mode rules >>=? \formation ->
            genericKind sig cr ks res kType >>=? \(Generic wk _ kres) ->
                bindMaybeDep2 (I.elaborateTy Zero (lenCtx (paramCtx ks)) res) (wfIdxFamilyRules sig cr ks res rules) $ \sc wr ->
                    wfDecls sig cr ds >>=? \wd -> Just (WfDeclsIdxFamily wk kres sc formation wr wd)
    MkNewDecl ks rep ->
        genericKind sig cr ks rep kType >>=? \(Generic wks _ krep) ->
            bindMaybeDep2 (I.elaborateTy Zero (lenCtx (paramCtx ks)) rep) (wfDecls sig cr ds) $ \sc wd ->
                Just (WfDeclsNew (WfNew wks krep sc) wd)

-- | Admit the exact header and refuse executable rows in a neutral declaration.
familyFormation :: foreach (ks :: List Kind) (mode :: FamilyMode) (rules :: List FamilyRule) -> Maybe (FamilyFormation ks mode rules)
familyFormation ks (RegisteredNeutral token) [] =
    RegisteredFamilyFormation <$> sameRegistryParameters (linkedParameters token) ks
familyFormation _ (RegisteredNeutral _) (_ : _) = Nothing
familyFormation _ OpenEquations rules =
    isTrue (consistentRules OpenEquations rules) Refl >>=? \proof -> Just (OrdinaryFamilyFormation proof)
familyFormation _ ClosedEquations _ = Just (OrdinaryFamilyFormation Refl)

-- | Check each branch under its own ordinary type telescope.
wfFamilyRules :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (ks :: List Kind) (rules :: List FamilyRule) -> Maybe (WfFamilyRules sig ks rules)
wfFamilyRules _ _ _ [] = Just WfRulesNil
wfFamilyRules sig cr ks (MkFamilyRule binds ps rhs : rs) =
    bindDecMaybe (decEqNat (nextVar Zero ps) (lenCtx (paramCtx binds))) $ \arity ->
        genericKind sig cr binds rhs kType >>=? \(Generic wb _ kr) ->
            checkKArgs sig cr (paramCtx binds) (parameterContext [] binds EmptyCtx wb) (patternArgs Zero ps) ks [] >>=? \lhs ->
                I.elaborateTy Zero (lenCtx (paramCtx binds)) rhs >>=? \sc ->
                    wfFamilyRules sig cr ks rs >>=? \rest -> Just (WfRulesCons wb arity lhs kr sc rest)

-- | Check each branch of an index-valued family under its own ordinary type telescope.
wfIdxFamilyRules :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (ks :: List Kind) (res :: Ty) (rules :: List FamilyRule) -> Maybe (WfIdxFamilyRules sig ks res rules)
wfIdxFamilyRules _ _ _ _ [] = Just WfIdxRulesNil
wfIdxFamilyRules sig cr ks res (MkFamilyRule binds ps rhs : rs) =
    bindDecMaybe (decEqNat (nextVar Zero ps) (lenCtx (paramCtx binds))) $ \arity ->
        genericKind sig cr binds rhs (kVal (substParams (revTys (patternArgs Zero ps)) res)) >>=? \(Generic wb _ kr) ->
            let pctx = paramCtx binds
                wpctx = parameterContext [] binds EmptyCtx wb
             in checkKArgs sig cr pctx wpctx (patternArgs Zero ps) ks [] >>=? \lhs ->
                    I.elaborateTy Zero (lenCtx pctx) rhs >>=? \sc ->
                        wfIdxFamilyRules sig cr ks res rs >>=? \rest -> Just (WfIdxRulesCons wb arity lhs kr sc rest)

-- | Reuse the generic kind derivation established before this pass.
genericKind :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (ks :: List Kind) (rhs :: Ty) (k :: Kind) -> Maybe (Generic sig ks rhs k)
genericKind sig cr ks rhs k = case cr of
    DuringValidation _ _ facts -> case lookupScheme facts ks rhs k of
        Just checked -> Just checked
        Nothing -> infer
    _ -> infer
  where
    infer =
        wfKinds sig cr [] EmptyCtx ks >>=? \wk ->
            let wpctx = parameterContext [] ks EmptyCtx wk
             in wfResultKindWithContext sig cr (paramCtx ks) wpctx k >>=? \wrk ->
                    checkKindWithContext sig cr (paramCtx ks) wpctx rhs k >>=? \hk ->
                        Just (Generic wk wrk hk)

-- | Check that a signature is well formed.
wfSig :: foreach (sig :: Sig) -> Maybe (WfSig sig)
wfSig sig = wfSigPlan sig []

-- | Validate an optional list of specialized kinding requests before checking all declarations.
wfSigPlan :: foreach (sig :: Sig) -> List DeclarationRequest -> Maybe (WfSig sig)
wfSigPlan sig requests = case candidates sig of
    pending -> saturate sig (buildSigTable sig) requests pending pending [] >>=? \cr -> wfDecls sig cr sig

-- | A successful round discharges at least one pending generic declaration.
saturate :: foreach (sig :: Sig) -> NatTable (SigEntry sig) -> List DeclarationRequest -> List Candidate -> List Candidate -> List (KnownScheme sig) -> Maybe (CheckRoles sig)
saturate sig tbl requests remaining pending known =
    bootstrap
        sig
        requests
        (\service g wg t k -> checkKindWithContext sig (DuringValidation tbl service known) g wg t k)
        (\service g t -> let context = DuringValidation tbl service known in validatedContext sig context g >>=? \wg -> checkKindWithContext sig context g wg t kType)
        >>=? \service ->
            let cr = DuringValidation tbl service known
             in case pending of
                    [] -> Just cr
                    _ -> case remaining of
                        [] -> Nothing
                        _ : later -> case schemePass sig cr pending known of
                            SchemePass True next facts -> saturate sig tbl requests later next facts
                            SchemePass False _ _ -> Nothing

data SchemePass sig = SchemePass Bool (List Candidate) (List (KnownScheme sig))

schemePass :: foreach (sig :: Sig) -> CheckRoles sig -> List Candidate -> List (KnownScheme sig) -> SchemePass sig
schemePass _ _ [] known = SchemePass False [] known
schemePass sig cr (task@(Candidate ks rhs k) : rest) known =
    case genericKind sig cr ks rhs k of
        Just (Generic wk wrk hk) -> case schemePass sig cr rest (KnownScheme ks rhs k wk wrk hk : known) of
            SchemePass _ next facts -> SchemePass True next facts
        Nothing -> case schemePass sig cr rest known of
            SchemePass progress next facts -> SchemePass progress (task : next) facts

-- | A closed expression with its type, in a well-formed signature.
data Checked (sig :: Sig) (e :: Expr) where
    Checked :: WfSig sig -> foreach (a :: Ty) -> HasType sig [] e a -> Checked sig e

-- | The inferred type and its derivation share the input telescope.
data InferredIn (sig :: Sig) (g :: IC.Context n) (e :: I.Expr (IC.Local n)) where
    InferredIn :: Is (t :: I.Ty (IC.Local n)) -> HasType sig (IC.forgetContext g) (I.forgetE e) (I.forgetTy t) -> InferredIn sig (g :: IC.Context n) e

-- | Synthesize in a finite telescope and retain the result at that scope.
synthIn :: forall {n :: Nat}. foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: IC.Context n) (e :: I.Expr (IC.Local n)) -> Maybe (InferredIn sig g e)
synthIn sig roles g e =
    let cr = prepareRoles sig roles
     in validatedContext sig cr (IC.forgetContext g) >>=? \wg -> synthInContext sig cr g wg e

-- | Check a finite expression using the validated prefix of its binding telescope.
synthInContext :: forall {n :: Nat}. foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: IC.Context n) -> WfCtx sig (IC.forgetContext g) -> foreach (e :: I.Expr (IC.Local n)) -> Maybe (InferredIn sig g e)
synthInContext sig cr g wg e = case IC.contextLength g of
    Refl -> case synthFinite SRuntime sig cr (IC.forgetContext g) wg e of
        Just (SynthM a d) -> case I.elaborateTy (lenCtx (IC.forgetContext g)) (lenCtx (IC.forgetContext g)) a of
            Just (I.ImageTy (Is t) Refl) -> Just (InferredIn (Is t) d)
            Nothing -> Nothing
        Nothing -> Nothing

-- | Validate one runtime declaration type against the checked outer telescope.
checkRuntimeTypeIn :: forall {n :: Nat}. foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: IC.Context n) -> WfCtx sig (IC.forgetContext g) -> foreach (t :: I.Ty (IC.Local n)) -> Maybe (SomeRuntimeType sig (IC.forgetContext g) (I.forgetTy t))
checkRuntimeTypeIn sig cr g wg t = case IC.contextLength g of
    Refl -> checkRuntimeType sig cr (IC.forgetContext g) wg t

-- | Validate one term declaration against the already checked outer telescope.
extendTermContext :: forall {n :: Nat}. foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: IC.Context n) -> WfCtx sig (IC.forgetContext g) -> foreach (t :: I.Ty (IC.Local n)) -> Maybe (WfCtx sig (IC.forgetContext (IC.Extend (IC.TermVar t) g)))
extendTermContext sig cr g wg t = checkRuntimeTypeIn sig cr g wg t >>=? \r -> Just (ExtendCtx (TermEntry r) wg)

-- | Check a finite expression against an expected type in the same telescope.
checkIn :: forall {n :: Nat}. foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: IC.Context n) (e :: I.Expr (IC.Local n)) (a :: I.Ty (IC.Local n)) -> Maybe (HasType sig (IC.forgetContext g) (I.forgetE e) (I.forgetTy a))
checkIn sig roles g e a =
    let cr = prepareRoles sig roles
     in case IC.contextLength g of
            Refl -> case validatedContext sig cr (IC.forgetContext g) >>=? (\scope -> synthFinite SRuntime sig cr (IC.forgetContext g) scope e) of
                Just (SynthM actual d) -> case eqTy actual (I.forgetTy a) of
                    Just Refl -> Just d
                    Nothing -> Nothing
                Nothing -> Nothing

-- | Check a signature and a closed expression.
checkClosed :: foreach (sig :: Sig) (e :: Expr) -> Maybe (Checked sig e)
checkClosed sig e =
    wfSig sig >>=? \ws -> case I.elaborateE Zero Zero e of
        Just (I.ImageE (Is term) Refl) -> case synthIn sig (checkedRolesOf sig ws) IC.Empty term of
            Just (InferredIn (Is a) d) -> Just (Checked ws (I.forgetTy a) d)
            Nothing -> Nothing
        Nothing -> Nothing

-- | A directed sub-multiplicity coercion with its two types.
data SubMultSynth (sig :: Sig) (g :: List Entry) (sc :: SubMultCo) where
    SubMultSynth :: foreach (t1 :: Ty) (t2 :: Ty) -> SubMultHas sig g sc t1 t2 -> SubMultSynth sig g sc

-- | Synthesize the endpoints of a directed sub-multiplicity coercion.
subMultSynth ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) (sc :: SubMultCo) ->
    Maybe (SubMultSynth sig g sc)
subMultSynth sig roles g sc = let cr = prepareRoles sig roles in validatedContext sig cr g >>=? \wg -> subMultSynthWithContext sig cr g wg sc

subMultSynthWithContext ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (sc :: SubMultCo) ->
    Maybe (SubMultSynth sig g sc)
subMultSynthWithContext sig cr g wg sc =
    I.elaborateSubMultCo (lenCtx g) (lenCtx g) sc >>=? \(I.ImageSubMultCo (Is scoped) Refl) ->
        subMultSynthFinite sig cr g wg scoped

-- | Recover the runtime sort of one endpoint of a checked sub-multiplicity coercion.
subMultEndRuntime ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (sc :: I.SubMultCo (LocalScope g)) (t :: Ty) ->
    SubMultHas sig g (I.forgetSubMultCo sc) a b ->
    End a b t ->
    Maybe (SomeRuntimeType sig g t)
subMultEndRuntime sig cr g wg (I.SMCoRefl raw) _ SMRefl side = case sameEndpoint side of
    Refl -> checkRuntimeType sig cr g wg raw
subMultEndRuntime _ _ _ _ (I.SMCoOne _ _ _ _ _ _ _) _ (SMOne km _ ra rb) LeftEnd = Just (SomeRuntimeType (liftedResult (arrKindFromRuntime km KMultOne ra rb)))
subMultEndRuntime _ _ _ _ (I.SMCoOne _ _ _ _ _ _ _) _ (SMOne km kw ra rb) RightEnd = Just (SomeRuntimeType (liftedResult (arrKindFromRuntime km kw ra rb)))
subMultEndRuntime _ _ _ _ (I.SMCoArr _ _ _ _ _ _ _) _ (SMArr km kmp ra1 _ rb1 _ _ _) LeftEnd = Just (SomeRuntimeType (liftedResult (arrKindFromRuntime km kmp ra1 rb1)))
subMultEndRuntime _ _ _ _ (I.SMCoArr _ _ _ _ _ _ _) _ (SMArr km kmp _ ra2 _ rb2 _ _) RightEnd = Just (SomeRuntimeType (liftedResult (arrKindFromRuntime km kmp ra2 rb2)))
subMultEndRuntime _ _ _ _ (I.SMCoAll _ _ _ _) _ (SMAll km wk kb1 _ _) LeftEnd = Just (SomeRuntimeType (liftedResult (KAll km wk kb1)))
subMultEndRuntime _ _ _ _ (I.SMCoAll _ _ _ _) _ (SMAll km wk _ kb2 _) RightEnd = Just (SomeRuntimeType (liftedResult (KAll km wk kb2)))
subMultEndRuntime _ _ _ _ (I.SMCoPi _ _ _ _ _) _ (SMPi c1 _ kmp ka kb1 _ _) LeftEnd = Just (SomeRuntimeType (liftedResult (KPi c1 kmp ka kb1)))
subMultEndRuntime _ _ _ _ (I.SMCoPi _ _ _ _ _) _ (SMPi _ c2 kmp ka _ kb2 _) RightEnd = Just (SomeRuntimeType (liftedResult (KPi c2 kmp ka kb2)))
subMultEndRuntime sig cr g wg (I.SMCoTrans c1 _) t (SMTrans d1 _) LeftEnd = subMultEndRuntime sig cr g wg c1 t d1 LeftEnd
subMultEndRuntime sig cr g wg (I.SMCoTrans _ c2) t (SMTrans _ d2) RightEnd = subMultEndRuntime sig cr g wg c2 t d2 RightEnd

-- | Check scope-indexed directed sub-multiplicity coercion syntax.
subMultSynthFinite ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (sc :: I.SubMultCo (LocalScope g)) ->
    Maybe (SubMultSynth sig g (I.forgetSubMultCo sc))
subMultSynthFinite _ _ _ _ (I.SMCoRefl t) = Just (SubMultSynth (I.forgetTy t) (I.forgetTy t) SMRefl)
subMultSynthFinite sig cr g wg (I.SMCoOne tm mf w ha hb a b) =
    checkFiniteKind sig cr g wg mf (kVal TMatchability) >>=? \km ->
        checkFiniteKind sig cr g wg w (kVal TMultiplicity) >>=? \kw ->
            checkRuntimeType sig cr g wg a >>=? \(SomeRuntimeType ra@(RuntimeType _ _)) ->
                checkRuntimeType sig cr g wg b >>=? \(SomeRuntimeType rb@(RuntimeType _ _)) ->
                    case (runtimeHeadOf sig g (I.forgetTy a) ra, runtimeHeadOf sig g (I.forgetTy b) rb) of
                        (Is h1, Is h2) ->
                            eqTy (I.forgetTy ha) h1 >>=? \Refl ->
                                eqTy (I.forgetTy hb) h2 >>=? \Refl ->
                                    Just (SubMultSynth (TArr tm (I.forgetTy mf) TMultOne h1 h2 (I.forgetTy a) (I.forgetTy b)) (TArr tm (I.forgetTy mf) (I.forgetTy w) h1 h2 (I.forgetTy a) (I.forgetTy b)) (SMOne km kw ra rb))
subMultSynthFinite sig cr g wg (I.SMCoArr tm mf mp ha hb sc1 sc2) =
    checkFiniteKind sig cr g wg mf (kVal TMatchability) >>=? \km ->
        checkFiniteKind sig cr g wg mp (kVal TMultiplicity) >>=? \kmp ->
            subMultSynthFinite sig cr g wg sc1 >>=? \(SubMultSynth a2 a1 d1) ->
                subMultEndRuntime sig cr g wg sc1 a1 d1 RightEnd >>=? \(SomeRuntimeType ra1@(RuntimeType _ _)) ->
                    subMultEndRuntime sig cr g wg sc1 a2 d1 LeftEnd >>=? \(SomeRuntimeType ra2@(RuntimeType _ _)) ->
                        subMultSynthFinite sig cr g wg sc2 >>=? \(SubMultSynth b1 b2 d2) ->
                            subMultEndRuntime sig cr g wg sc2 b1 d2 LeftEnd >>=? \(SomeRuntimeType rb1@(RuntimeType _ _)) ->
                                subMultEndRuntime sig cr g wg sc2 b2 d2 RightEnd >>=? \(SomeRuntimeType rb2@(RuntimeType _ _)) ->
                                    case (runtimeHeadOf sig g a1 ra1, runtimeHeadOf sig g a2 ra2, runtimeHeadOf sig g b1 rb1, runtimeHeadOf sig g b2 rb2) of
                                        (Is ha1, Is ha2, Is hb1, Is hb2) ->
                                            eqTy ha1 ha2 >>=? \Refl ->
                                                eqTy hb1 hb2 >>=? \Refl ->
                                                    eqTy (I.forgetTy ha) ha1 >>=? \Refl ->
                                                        eqTy (I.forgetTy hb) hb1 >>=? \Refl ->
                                                            Just (SubMultSynth (TArr tm (I.forgetTy mf) (I.forgetTy mp) ha1 hb1 a1 b1) (TArr tm (I.forgetTy mf) (I.forgetTy mp) ha1 hb1 a2 b2) (SMArr km kmp ra1 ra2 rb1 rb2 d1 d2))
subMultSynthFinite sig cr g wg (I.SMCoAll tm mf k scb) =
    checkFiniteKind sig cr g wg mf (kVal TMatchability) >>=? \km ->
        wfFiniteKind sig cr g wg k >>=? \wk ->
            let g' = EType (I.forgetK k) : g
                wg' = ExtendCtx (TypeEntry wk) wg
             in subMultSynthFinite sig cr g' wg' scb >>=? \(SubMultSynth b1 b2 db) ->
                    subMultEndRuntime sig cr g' wg' scb b1 db LeftEnd >>=? \(SomeRuntimeType rt1@(RuntimeType _ kb1)) ->
                        subMultEndRuntime sig cr g' wg' scb b2 db RightEnd >>=? \(SomeRuntimeType rt2@(RuntimeType _ kb2)) ->
                            case (runtimeHeadOf sig g' b1 rt1, runtimeHeadOf sig g' b2 rt2) of
                                (Is h1, Is h2) ->
                                    eqTy h1 typeHeadLifted >>=? \Refl ->
                                        eqTy h2 typeHeadLifted >>=? \Refl ->
                                            Just (SubMultSynth (TAll tm (I.forgetTy mf) (I.forgetK k) b1) (TAll tm (I.forgetTy mf) (I.forgetK k) b2) (SMAll km wk kb1 kb2 db))
subMultSynthFinite sig cr g wg (I.SMCoPi tm vis mp a scb) =
    checkFiniteKind sig cr g wg mp (kVal TMultiplicity) >>=? \kmp ->
        checkFiniteKind sig cr g wg a kType >>=? \ka ->
            let g' = ERet (I.forgetTy a) : g
                wg' = ExtendCtx (RetEntry (SomeRuntimeType (liftedResult ka))) wg
             in subMultSynthFinite sig cr g' wg' scb >>=? \(SubMultSynth b1 b2 db) ->
                    canonicalRetained tm vis (I.forgetTy mp) (I.forgetTy a) b1 >>=? \c1 ->
                        canonicalRetained tm vis (I.forgetTy mp) (I.forgetTy a) b2 >>=? \c2 ->
                            subMultEndRuntime sig cr g' wg' scb b1 db LeftEnd >>=? \(SomeRuntimeType rt1@(RuntimeType _ kb1)) ->
                                subMultEndRuntime sig cr g' wg' scb b2 db RightEnd >>=? \(SomeRuntimeType rt2@(RuntimeType _ kb2)) ->
                                    case (runtimeHeadOf sig g' b1 rt1, runtimeHeadOf sig g' b2 rt2) of
                                        (Is h1, Is h2) ->
                                            eqTy h1 typeHeadLifted >>=? \Refl ->
                                                eqTy h2 typeHeadLifted >>=? \Refl ->
                                                    Just (SubMultSynth (TPi tm vis (I.forgetTy mp) (I.forgetTy a) b1) (TPi tm vis (I.forgetTy mp) (I.forgetTy a) b2) (SMPi c1 c2 kmp ka kb1 kb2 db))
subMultSynthFinite sig cr g wg (I.SMCoTrans sc1 sc2) =
    bindMaybeDep2
        (subMultSynthFinite sig cr g wg sc1)
        (subMultSynthFinite sig cr g wg sc2)
        (\(SubMultSynth t1 t2 d1) (SubMultSynth u1 u2 d2) -> eqTy t2 u1 >>=? \Refl -> Just (SubMultSynth t1 u2 (SMTrans d1 d2)))

-- | A representational coercion with its two types.
data RCoSynth (sig :: Sig) (g :: List Entry) (rco :: RCo) where
    RCoSynth :: foreach (t1 :: Ty) (t2 :: Ty) -> RCoHas sig g rco t1 t2 -> RCoSynth sig g rco

-- | Synthesize the two types of a representational coercion.
rcoSynth ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) (rco :: RCo) ->
    Maybe (RCoSynth sig g rco)
rcoSynth sig roles g rco = let cr = prepareRoles sig roles in validatedContext sig cr g >>=? \wg -> rcoSynthWithContext sig cr g wg rco

rcoSynthWithContext ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (rco :: RCo) ->
    Maybe (RCoSynth sig g rco)
rcoSynthWithContext sig cr g wg rco =
    I.elaborateRCo (lenCtx g) (lenCtx g) rco >>=? \(I.ImageRCo (Is scoped) Refl) ->
        rcoSynthFinite sig cr g wg scoped

-- | Check scope-indexed representational coercion syntax.
rcoSynthFinite :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (rco :: I.RCo (LocalScope g)) -> Maybe (RCoSynth sig g (I.forgetRCo rco))
rcoSynthFinite _ _ g wg (I.RCoVar x) =
    case lookupFinite g x of
        FoundEntry (ECoerR t1 t2) l -> Just (RCoSynth t1 t2 (RCVar l))
        _ -> Nothing
rcoSynthFinite _ _ _ _ (I.RCoReplay _ _ _ _) = Nothing
rcoSynthFinite _ _ _ _ (I.RCoPackPush _ _ _ _) = Nothing
rcoSynthFinite sig cr g wg (I.RCoRefl t) = synthFiniteKind sig cr g wg t >>=? \(SynthKind _ h) -> Just (RCoSynth (I.forgetTy t) (I.forgetTy t) (RCRefl h))
rcoSynthFinite sig cr g wg (I.RCoSym rco) = rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth t1 t2 d) -> Just (RCoSynth t2 t1 (RCSym d))
rcoSynthFinite sig cr g wg (I.RCoTrans r1 r2) =
    bindMaybeDep2
        (rcoSynthFinite sig cr g wg r1)
        (rcoSynthFinite sig cr g wg r2)
        (\(RCoSynth t1 t2 d1) (RCoSynth u1 u2 d2) -> eqTy t2 u1 >>=? \Refl -> Just (RCoSynth t1 u2 (RCTrans d1 d2)))
rcoSynthFinite sig cr g wg (I.RCoSub co) = coSynthFinite sig cr g wg co >>=? \(CoSynth t1 t2 d) -> Just (RCoSynth t1 t2 (RCSub d))
rcoSynthFinite sig cr g wg (I.RCoNew d ts) =
    lookupDecl sig cr d >>=? \(Found decl ld) ->
        case decl of
            MkNewDecl ks rep ->
                checkFiniteKArgs (checksForTypes sig cr g wg ts) ks [] >>=? \kargs ->
                    case IP.reverseArguments ts of
                        I.ImageTys (Is env) Refl -> case IP.instantiateTy Zero IP.Root env rep of
                            I.ImageTy (Is t) Refl -> Just (RCoSynth (tConApp d (I.forgetTys ts)) (I.forgetTy t) (RCNew ld kargs))
            MkDecl _ _ -> Nothing
            MkCoDecl _ _ -> Nothing
            MkFamilyDecl _ _ _ -> Nothing
            MkIdxFamilyDecl _ _ _ _ -> Nothing
rcoSynthFinite sig cr g wg (I.RCoArr tm mf cpi r1 r2) =
    checkFiniteKind sig cr g wg mf (kVal TMatchability) >>=? \km ->
        coSynthFinite sig cr g wg cpi >>=? \(CoSynth mp1 mp2 dp) ->
            nominalAt sig cr g wg cpi mp1 (kVal TMultiplicity) dp LeftEnd >>=? \kmp1 ->
                nominalAt sig cr g wg cpi mp2 (kVal TMultiplicity) dp RightEnd >>=? \kmp2 ->
                    bindMaybeDep2
                        (rcoSynthFinite sig cr g wg r1)
                        (rcoSynthFinite sig cr g wg r2)
                        $ \(RCoSynth a1 a2 d1) (RCoSynth b1 b2 d2) ->
                            representationalRuntime sig cr g wg r1 a1 d1 LeftEnd >>=? \(SomeRuntimeType ra1@(RuntimeType _ _)) ->
                                representationalRuntime sig cr g wg r1 a2 d1 RightEnd >>=? \(SomeRuntimeType ra2@(RuntimeType _ _)) ->
                                    representationalRuntime sig cr g wg r2 b1 d2 LeftEnd >>=? \(SomeRuntimeType rb1@(RuntimeType _ _)) ->
                                        representationalRuntime sig cr g wg r2 b2 d2 RightEnd >>=? \(SomeRuntimeType rb2@(RuntimeType _ _)) ->
                                            case (runtimeHeadOf sig g a1 ra1, runtimeHeadOf sig g a2 ra2, runtimeHeadOf sig g b1 rb1, runtimeHeadOf sig g b2 rb2) of
                                                (Is ha1, Is ha2, Is hb1, Is hb2) ->
                                                    eqTy ha1 ha2 >>=? \Refl ->
                                                        eqTy hb1 hb2 >>=? \Refl ->
                                                            Just (RCoSynth (TArr tm (I.forgetTy mf) mp1 ha1 hb1 a1 b1) (TArr tm (I.forgetTy mf) mp2 ha1 hb1 a2 b2) (RCArr km dp kmp1 kmp2 d1 ra1 ra2 d2 rb1 rb2))
rcoSynthFinite sig cr g wg (I.RCoAll tm mf k r) =
    checkFiniteKind sig cr g wg mf (kVal TMatchability) >>=? \km ->
        wfFiniteKind sig cr g wg k >>=? \wk ->
            let g' = EType (I.forgetK k) : g
                wg' = ExtendCtx (TypeEntry wk) wg
             in rcoSynthFinite sig cr g' wg' r >>=? \(RCoSynth b1 b2 d) ->
                    representationalAt sig cr g' wg' r b1 kType d LeftEnd >>=? \kb1 ->
                        representationalAt sig cr g' wg' r b2 kType d RightEnd >>=? \kb2 ->
                            Just (RCoSynth (TAll tm (I.forgetTy mf) (I.forgetK k) b1) (TAll tm (I.forgetTy mf) (I.forgetK k) b2) (RCAll km wk kb1 kb2 d))
rcoSynthFinite sig cr g wg (I.RCoAllD tm cm kco rb) =
    coSynthFinite sig cr g wg cm >>=? \(CoSynth mf1 mf2 dm) ->
        nominalAt sig cr g wg cm mf1 (kVal TMatchability) dm LeftEnd >>=? \km1 ->
            nominalAt sig cr g wg cm mf2 (kVal TMatchability) dm RightEnd >>=? \km2 ->
                kcoSynthFinite sig cr g wg kco >>=? \(KCoSynth k1 k2 dk) ->
                    sameKindTagDec k1 k2 >>=? \skt ->
                        kcoWfKind sig cr g wg kco k1 dk LeftEnd >>=? \wk1 ->
                            kcoWfKind sig cr g wg kco k2 dk RightEnd >>=? \wk2 ->
                                let g' = EType k1 : g
                                    wg' = ExtendCtx (TypeEntry wk1) wg
                                 in rcoSynthFinite sig cr g' wg' rb >>=? \(RCoSynth b1 b2 db) ->
                                        representationalAt sig cr g' wg' rb b1 kType db LeftEnd >>=? \kb1 ->
                                            representationalAt sig cr g' wg' rb b2 kType db RightEnd >>=? \kb2 ->
                                                Just (RCoSynth (TAll tm mf1 k1 b1) (TAll tm mf2 k2 (adjustAllBody k1 (I.forgetKCo kco) b2)) (RCAllD skt dm km1 km2 dk wk1 wk2 kb1 kb2 db))
rcoSynthFinite sig cr g wg (I.RCoExists flag scoped) =
    rcoSynthFinite sig cr g wg scoped >>=? \(RCoSynth t1 t2 d) -> rcoExistsSynth sig cr g wg flag scoped t1 t2 d
rcoSynthFinite sig cr g wg (I.RCoPi tm vl vr mp a co) =
    sameDictionary vl vr >>=? \origin ->
        checkFiniteKind sig cr g wg mp (kVal TMultiplicity) >>=? \kmp ->
            checkFiniteKind sig cr g wg a kType >>=? \ka ->
                rcoSynthFinite sig cr (ERet (I.forgetTy a) : g) (ExtendCtx (RetEntry (SomeRuntimeType (liftedResult ka))) wg) co >>=? \(RCoSynth b1 b2 d) ->
                    representationalAt sig cr (ERet (I.forgetTy a) : g) (ExtendCtx (RetEntry (SomeRuntimeType (liftedResult ka))) wg) co b1 kType d LeftEnd >>=? \kb1 ->
                        representationalAt sig cr (ERet (I.forgetTy a) : g) (ExtendCtx (RetEntry (SomeRuntimeType (liftedResult ka))) wg) co b2 kType d RightEnd >>=? \kb2 ->
                            Just (RCoSynth (mkRetFun tm vl (I.forgetTy mp) (I.forgetTy a) b1) (mkRetFun tm vr (I.forgetTy mp) (I.forgetTy a) b2) (RCPi origin kmp ka kb1 kb2 d))
rcoSynthFinite sig cr g wg (I.RCoPiD tm vl vr cpi c1 c2) =
    sameDictionary vl vr >>=? \origin ->
        coSynthFinite sig cr g wg cpi >>=? \(CoSynth mp1 mp2 dp) ->
            nominalAt sig cr g wg cpi mp1 (kVal TMultiplicity) dp LeftEnd >>=? \kmp1 ->
                nominalAt sig cr g wg cpi mp2 (kVal TMultiplicity) dp RightEnd >>=? \kmp2 ->
                    coSynthFinite sig cr g wg c1 >>=? \(CoSynth a1 a2 d1) ->
                        nominalAt sig cr g wg c1 a1 kType d1 LeftEnd >>=? \ka1 ->
                            nominalAt sig cr g wg c1 a2 kType d1 RightEnd >>=? \ka2 ->
                                rcoSynthFinite sig cr (ERet a1 : g) (ExtendCtx (RetEntry (SomeRuntimeType (liftedResult ka1))) wg) c2 >>=? \(RCoSynth b1 b2 d2) ->
                                    representationalAt sig cr (ERet a1 : g) (ExtendCtx (RetEntry (SomeRuntimeType (liftedResult ka1))) wg) c2 b1 kType d2 LeftEnd >>=? \kb1 ->
                                        representationalAt sig cr (ERet a1 : g) (ExtendCtx (RetEntry (SomeRuntimeType (liftedResult ka1))) wg) c2 b2 kType d2 RightEnd >>=? \kb2 ->
                                            Just (RCoSynth (mkRetFun tm vl mp1 a1 b1) (mkRetFun tm vr mp2 a2 (instTm (shiftTy (Succ Zero) b2) (ECast (EVar Zero) (CoSym (shiftCo Zero (I.forgetCo c1)))))) (RCPiD origin dp kmp1 kmp2 d1 ka1 ka2 kb1 kb2 d2))
rcoSynthFinite sig cr g wg (I.RCoCon d rargs) =
    withRoleTable
        cr
        ( \rt rsig mRtbl ->
            (case mRtbl of Just rtbl -> lookupNT rtbl d; Nothing -> lookupAt rt d) >>=? \(Found rs lrs) ->
                rcoArgsSynth sig cr g wg rargs rs >>=? \(RCoArgsSynth ts1 ts2 args) ->
                    constructorKind sig cr d >>=? \kf ->
                        representationArguments sig cr g wg rargs args (TCon d) kf LeftEnd >>=? \(SynthKind _ h1) ->
                            representationArguments sig cr g wg rargs args (TCon d) kf RightEnd >>=? \(SynthKind _ h2) ->
                                Just (RCoSynth (tConApp d ts1) (tConApp d ts2) (RCCon rsig lrs args h1 h2))
        )
rcoSynthFinite sig cr g wg (I.RCoApp rco co) =
    bindMaybeDep2 (rcoSynthFinite sig cr g wg rco) (coSynthFinite sig cr g wg co) $ \(RCoSynth f1 f2 d1) (CoSynth a1 a2 d2) ->
        bindMaybeDep2 (applicationKind a1 (representationalKind sig cr g wg rco f1 d1 LeftEnd) (\dom -> nominalAt sig cr g wg co a1 dom d2 LeftEnd)) (applicationKind a2 (representationalKind sig cr g wg rco f2 d1 RightEnd) (\dom -> nominalAt sig cr g wg co a2 dom d2 RightEnd)) $ \(SynthKind k1 hk1) (SynthKind k2 hk2) ->
            eqKind k1 k2 >>=? \Refl ->
                Just (RCoSynth (TApp f1 a1) (TApp f2 a2) (RCApp d1 d2 hk1 hk2))
rcoSynthFinite sig cr g wg (I.RCoFunDom r) =
    rcoSynthFinite sig cr g wg r >>=? \(RCoSynth t1 t2 d) ->
        someFun t1 >>=? \(SomeFun _ _ a1 _ v1) ->
            someFun t2 >>=? \(SomeFun _ _ a2 _ v2) ->
                Just (RCoSynth a1 a2 (RCFunDom v1 v2 d))
rcoSynthFinite sig cr g wg (I.RCoFunInst r e) =
    rcoSynthFinite sig cr g wg r >>=? \(RCoSynth t1 t2 d) ->
        someFun t1 >>=? \(SomeFun _ _ _ b1 v1) ->
            someFun t2 >>=? \(SomeFun _ _ a2 b2 v2) ->
                checkFinite SIrrel sig cr g wg e a2 >>=? \de ->
                    Just (RCoSynth (instTm b1 (ECastR (I.forgetE e) (RCoSym (RCoFunDom (I.forgetRCo r))))) (instTm b2 (I.forgetE e)) (RCFunInst v1 v2 d de))
rcoSynthFinite sig cr g wg (I.RCoRCoArrL rco) = rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth t1 t2 drco) -> rcoArrLSynth t1 t2 drco
rcoSynthFinite sig cr g wg (I.RCoRCoArrR rco) = rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth t1 t2 drco) -> rcoArrRSynth t1 t2 drco
rcoSynthFinite sig cr g wg (I.RCoDom rco) = rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth t1 t2 d) -> rcoDomSynth t1 t2 d
rcoSynthFinite sig cr g wg (I.RCoSoloField rco) =
    rcoSynthFinite sig cr g wg rco >>=? \case
        RCoSynth ta@(TSolo a) tb@(TSolo b) d ->
            bindMaybeDep2
                (representationalAt sig cr g wg rco ta (KTy KClassSort (TTypeHead SortType (TRepTuple [liftedRepTy]))) d LeftEnd)
                (representationalAt sig cr g wg rco tb (KTy KClassSort (TTypeHead SortType (TRepTuple [liftedRepTy]))) d RightEnd)
                $ \(KSolo ka) (KSolo kb) -> Just (RCoSynth a b (RCSoloField ka kb d))
        _ -> Nothing
rcoSynthFinite sig cr g wg (I.RCoCod rco) = rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth t1 t2 d) -> rcoCodSynth t1 t2 d
rcoSynthFinite sig cr g wg (I.RCoInst rco t) = rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth t1 t2 d) -> rcoInstSynth (I.forgetTy t) t1 t2 d (\k -> checkFiniteKind sig cr g wg t k)
rcoSynthFinite sig cr g wg (I.RCoInstK rco t) = rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth t1 t2 d) -> rcoInstKSynth (I.forgetRCo rco) (I.forgetTy t) t1 t2 d (\k -> checkFiniteKind sig cr g wg t k)
rcoSynthFinite sig cr g wg (I.RCoInstArr rco t) = rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth t1 t2 d) -> rcoInstArrSynth sig cr g wg (I.forgetRCo rco) t t1 t2 d
rcoSynthFinite sig cr g wg (I.RCoPiDom rco) = rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth t1 t2 d) -> rcoPiDomSynth t1 t2 d
rcoSynthFinite sig cr g wg (I.RCoInstR rco e) = rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth t1 t2 d) -> rcoInstRSynth (I.forgetRCo rco) (I.forgetE e) t1 t2 d (\a -> checkFinite SIrrel sig cr g wg e a)
rcoSynthFinite sig cr g wg (I.RCoCoInst rco co) = rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth t1 t2 d) -> rcoCoInstSynth (I.forgetRCo rco) (I.forgetCo co) t1 t2 d (coSynthFinite sig cr g wg co)
rcoSynthFinite sig cr g wg (I.RCoRCoInst rco co) = rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth t1 t2 d) -> rcoRCoInstSynth (I.forgetRCo rco) (I.forgetRCo co) t1 t2 d (rcoSynthFinite sig cr g wg co)
rcoSynthFinite sig cr g wg (I.RCoField j k xs kos es rco) =
    rcoSynthFinite sig cr g wg rco >>=? \(RCoSynth t1 t2 d) -> rcoFieldSynth sig cr j k (I.forgetTys xs) (I.forgetRArgs kos) (I.forgetEs es) (I.forgetRCo rco) t1 t2 d (\ss env -> checkFiniteSlots SIrrel sig cr g wg ss xs kos es env)
rcoSynthFinite sig cr g wg (I.RCoSizeArr c1 r2) =
    bindMaybeDep2 (coSynthFinite sig cr g wg c1) (rcoSynthFinite sig cr g wg r2) $ \(CoSynth p1 p2 d1) (RCoSynth b1 b2 d2) ->
        nominalAt sig cr g wg c1 p1 (KTy KClassSort (TTypeHead SortConstraint (TRepTuple []))) d1 LeftEnd >>=? \kp1 ->
            nominalAt sig cr g wg c1 p2 (KTy KClassSort (TTypeHead SortConstraint (TRepTuple []))) d1 RightEnd >>=? \kp2 ->
                representationalAt sig cr g wg r2 b1 kType d2 LeftEnd >>=? \kb1 ->
                    representationalAt sig cr g wg r2 b2 kType d2 RightEnd >>=? \kb2 ->
                        Just (RCoSynth (TSizeArr p1 b1) (TSizeArr p2 b2) (RCSizeArr d1 d2 kp1 kp2 kb1 kb2))
rcoSynthFinite sig cr g wg (I.RCoSizeArrCod rco) =
    rcoSynthFinite sig cr g wg rco >>=? \case
        RCoSynth (TSizeArr _ b1) (TSizeArr _ b2) d -> Just (RCoSynth b1 b2 (RCSizeArrCod d))
        _ -> Nothing
rcoSynthFinite sig cr g wg (I.RCoUTuple rs rcos) =
    checkFiniteKRepTys sig cr g wg rs >>=? \krs ->
        rcoListSynth sig cr g wg rcos >>=? \(RCoListSynth ts1 ts2 drcos) ->
            rcoUTupleTys sig cr g wg (I.forgetTys rs) krs rcos ts1 ts2 ts1 drcos LeftEnd >>=? \ku1 ->
                rcoUTupleTys sig cr g wg (I.forgetTys rs) krs rcos ts1 ts2 ts2 drcos RightEnd >>=? \ku2 ->
                    Just (RCoSynth (TUnboxedTuple (I.forgetTys rs) ts1) (TUnboxedTuple (I.forgetTys rs) ts2) (RCUTuple drcos ku1 ku2))
rcoSynthFinite sig cr g wg (I.RCoUTupleElem k rco) =
    rcoSynthFinite sig cr g wg rco >>=? \case
        RCoSynth (TUnboxedTuple _ ts1) (TUnboxedTuple _ ts2) d ->
            lookupAt ts1 k >>=? \(Found t1 l1) ->
                lookupAt ts2 k >>=? \(Found t2 l2) ->
                    Just (RCoSynth t1 t2 (RCUTupleElem d l1 l2))
        _ -> Nothing
rcoSynthFinite sig cr g wg (I.RCoUSum rs rcos) =
    checkFiniteKRepTys sig cr g wg rs >>=? \krs ->
        rcoListSynth sig cr g wg rcos >>=? \(RCoListSynth ts1 ts2 drcos) ->
            rcoUTupleTys sig cr g wg (I.forgetTys rs) krs rcos ts1 ts2 ts1 drcos LeftEnd >>=? \ku1 ->
                rcoUTupleTys sig cr g wg (I.forgetTys rs) krs rcos ts1 ts2 ts2 drcos RightEnd >>=? \ku2 ->
                    Just (RCoSynth (TUnboxedSum (I.forgetTys rs) ts1) (TUnboxedSum (I.forgetTys rs) ts2) (RCUSum drcos ku1 ku2))
rcoSynthFinite sig cr g wg (I.RCoUSumElem k rco) =
    rcoSynthFinite sig cr g wg rco >>=? \case
        RCoSynth (TUnboxedSum _ ts1) (TUnboxedSum _ ts2) d ->
            lookupAt ts1 k >>=? \(Found t1 l1) ->
                lookupAt ts2 k >>=? \(Found t2 l2) ->
                    Just (RCoSynth t1 t2 (RCUSumElem d l1 l2))
        _ -> Nothing

-- | A list of representational coercions with their endpoint lists.
data RCoListSynth (sig :: Sig) (g :: List Entry) (rcos :: List RCo) where
    RCoListSynth :: foreach (ts1 :: List Ty) (ts2 :: List Ty) -> RCoList sig g rcos ts1 ts2 -> RCoListSynth sig g rcos

-- | Synthesize each representational coercion of a list.
rcoListSynth ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (rcos :: List (I.RCo (LocalScope g))) ->
    Maybe (RCoListSynth sig g (I.forgetRCos rcos))
rcoListSynth _ _ _ _ [] = Just (RCoListSynth [] [] RCoListNil)
rcoListSynth sig cr g wg (r : rs) =
    bindMaybeDep2
        (rcoSynthFinite sig cr g wg r)
        (rcoListSynth sig cr g wg rs)
        (\(RCoSynth t1 t2 d) (RCoListSynth ts1 ts2 rest) -> Just (RCoListSynth (t1 : ts1) (t2 : ts2) (RCoListCons d rest)))

-- | Check representational coercion endpoints against already-checked representations on one side.
rcoUTupleTys ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (rs :: List Ty) ->
    KRepTys sig g rs ->
    foreach (rcos :: List (I.RCo (LocalScope g))) (ts1 :: List Ty) (ts2 :: List Ty) (ts :: List Ty) ->
    RCoList sig g (I.forgetRCos rcos) ts1 ts2 ->
    End ts1 ts2 ts ->
    Maybe (KUTupleTys sig g rs ts)
rcoUTupleTys _ _ _ _ [] KRepTysNil [] [] [] _ RCoListNil LeftEnd = Just KUTupleTysNil
rcoUTupleTys _ _ _ _ [] KRepTysNil [] [] [] _ RCoListNil RightEnd = Just KUTupleTysNil
rcoUTupleTys sig cr g wg (r : rs) (KRepTysCons kr krs) (rc : rcos) (t1 : ts1) (t2 : ts2) _ (RCoListCons d ds) LeftEnd =
    representationalAt sig cr g wg rc t1 (KTy KClassSort (TTypeHead SortType r)) d LeftEnd >>=? \kt ->
        rcoUTupleTys sig cr g wg rs krs rcos ts1 ts2 ts1 ds LeftEnd >>=? \rest ->
            Just (KUTupleTysCons kr kt rest)
rcoUTupleTys sig cr g wg (r : rs) (KRepTysCons kr krs) (rc : rcos) (t1 : ts1) (t2 : ts2) _ (RCoListCons d ds) RightEnd =
    representationalAt sig cr g wg rc t2 (KTy KClassSort (TTypeHead SortType r)) d RightEnd >>=? \kt ->
        rcoUTupleTys sig cr g wg rs krs rcos ts1 ts2 ts2 ds RightEnd >>=? \rest ->
            Just (KUTupleTysCons kr kt rest)
rcoUTupleTys _ _ _ _ _ _ _ _ _ _ _ _ = Nothing

-- | The two type lists of the role-tagged arguments of 'RCoCon'.
data RCoArgsSynth (sig :: Sig) (g :: List Entry) (rargs :: List RArg) (rs :: List Role) where
    RCoArgsSynth ::
        foreach (ts1 :: List Ty) (ts2 :: List Ty) ->
        RCoArgs sig g rargs rs ts1 ts2 ->
        RCoArgsSynth sig g rargs rs

-- | Synthesize the argument coercions of 'RCoCon' against declared roles.
rcoArgsSynth ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (rargs :: List (I.RArg (LocalScope g))) (rs :: List Role) ->
    Maybe (RCoArgsSynth sig g (I.forgetRArgs rargs) rs)
rcoArgsSynth _ _ _ _ [] _ = Just (RCoArgsSynth [] [] RCoArgsNil)
rcoArgsSynth sig cr g wg (arg : rargs) roles = case arg of
    I.RANom co -> case roles of
        RNom : rs ->
            bindMaybeDep2
                (coSynthFinite sig cr g wg co)
                (rcoArgsSynth sig cr g wg rargs rs)
                (\(CoSynth t1 t2 c) (RCoArgsSynth ts1 ts2 rest) -> Just (RCoArgsSynth (t1 : ts1) (t2 : ts2) (RCoArgsNom c rest)))
        _ -> Nothing
    I.RARep rco -> case roles of
        RRep : rs ->
            bindMaybeDep2
                (rcoSynthFinite sig cr g wg rco)
                (rcoArgsSynth sig cr g wg rargs rs)
                (\(RCoSynth t1 t2 r) (RCoArgsSynth ts1 ts2 rest) -> Just (RCoArgsSynth (t1 : ts1) (t2 : ts2) (RCoArgsRep r rest)))
        _ -> Nothing
    I.RAPhant t1 t2 -> case roles of
        RPhant : rs ->
            rcoArgsSynth sig cr g wg rargs rs >>=? \(RCoArgsSynth ts1 ts2 rest) ->
                Just (RCoArgsSynth (I.forgetTy t1 : ts1) (I.forgetTy t2 : ts2) (RCoArgsPhant rest))
        _ -> Nothing
    I.RASizeOrd _ -> Nothing
    I.RASizeSub _ -> Nothing

-- | Domain decomposition of an arrow representational coercion.
rcoDomSynth :: foreach (t1 :: Ty) (t2 :: Ty) -> RCoHas sig g rco t1 t2 -> Maybe (RCoSynth sig g (RCoDom rco))
rcoDomSynth (TArr _ _ _ _ _ a1 _) (TArr _ _ _ _ _ a2 _) d = Just (RCoSynth a1 a2 (RCDom d))
rcoDomSynth _ _ _ = Nothing

-- | Codomain decomposition of an arrow representational coercion.
rcoCodSynth :: foreach (t1 :: Ty) (t2 :: Ty) -> RCoHas sig g rco t1 t2 -> Maybe (RCoSynth sig g (RCoCod rco))
rcoCodSynth (TArr _ _ _ _ _ _ b1) (TArr _ _ _ _ _ _ b2) d = Just (RCoSynth b1 b2 (RCCod d))
rcoCodSynth _ _ _ = Nothing

-- | Lift a representational equality between well-kinded universal types.
rcoExistsSynth ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (flag :: ExistsFlag) (scoped :: I.RCo (LocalScope g)) (t1 :: Ty) (t2 :: Ty) ->
    RCoHas sig g (I.forgetRCo scoped) t1 t2 ->
    Maybe (RCoSynth sig g (RCoExists flag (I.forgetRCo scoped)))
rcoExistsSynth sig cr g wg flag scoped (TAll ModeP (TTm (EMatch Unmatchable)) k1 b1) (TAll ModeP (TTm (EMatch Unmatchable)) k2 b2) d =
    bindMaybeDep2
        (representationalAt sig cr g wg scoped (TAll ModeP (TTm (EMatch Unmatchable)) k1 b1) kType d LeftEnd)
        (representationalAt sig cr g wg scoped (TAll ModeP (TTm (EMatch Unmatchable)) k2 b2) kType d RightEnd)
        (\h1 h2 -> Just (RCoSynth (TExists flag k1 b1) (TExists flag k2 b2) (RCExists d h1 h2)))
rcoExistsSynth _ _ _ _ _ _ _ _ _ = Nothing

-- | Instantiation of a universal representational coercion.
rcoInstSynth ::
    foreach (t :: Ty) (t1 :: Ty) (t2 :: Ty) ->
    RCoHas sig g rco t1 t2 -> (foreach (k :: Kind) -> Maybe (HasKind sig g t k)) -> Maybe (RCoSynth sig g (RCoInst rco t))
rcoInstSynth t (TAll _ _ k1 b1) (TAll _ _ k2 b2) d atKind =
    eqKind k1 k2 >>=? \Refl ->
        atKind k1 >>=? \kt ->
            Just (RCoSynth (instTy b1 t) (instTy b2 t) (RCInst d kt))
rcoInstSynth _ _ _ _ _ = Nothing

-- | Term-kinded instantiation of a universal representational coercion.
rcoInstKSynth ::
    foreach (rco :: RCo) (t :: Ty) (t1 :: Ty) (t2 :: Ty) ->
    RCoHas sig g rco t1 t2 -> (foreach (k :: Kind) -> Maybe (HasKind sig g t k)) -> Maybe (RCoSynth sig g (RCoInstK rco t))
rcoInstKSynth rco t (TAll _ _ (KTy (KClassVal _) _) b1) (TAll _ _ (KTy (KClassVal h2) a2) b2) d atKind =
    atKind (KTy (KClassVal h2) a2) >>=? \kt ->
        Just (RCoSynth (instTy b1 (TTm (ECast (unreflect t) (CoSym (CoKindDom (KCoAllDom rco)))))) (instTy b2 t) (RCInstK d kt))
rcoInstKSynth _ _ _ _ _ _ = Nothing

-- | Higher-kinded instantiation of a universal representational coercion.
rcoInstArrSynth ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (rco :: RCo) (t :: I.Ty (LocalScope g)) (t1 :: Ty) (t2 :: Ty) ->
    RCoHas sig g rco t1 t2 ->
    Maybe (RCoSynth sig g (RCoInstArr rco (I.forgetTy t)))
rcoInstArrSynth sig cr g wg rco scoped (TAll _ _ (KTy KClassSort _) b1) (TAll _ _ (KTy KClassSort h2) b2) d =
    checkFiniteKind sig cr g wg scoped (KTy KClassSort h2) >>=? \kt ->
        Just (RCoSynth (instTy b1 (TCast (I.forgetTy scoped) (KCoSym (KCoAllDom rco)))) (instTy b2 (I.forgetTy scoped)) (RCInstArr SHKType d kt))
rcoInstArrSynth sig cr g wg rco scoped (TAll _ _ (KFun _ _ _) b1) (TAll _ _ (KFun m2 k2a k2b) b2) d =
    checkFiniteKind sig cr g wg scoped (KFun m2 k2a k2b) >>=? \kt ->
        Just (RCoSynth (instTy b1 (TCast (I.forgetTy scoped) (KCoSym (KCoAllDom rco)))) (instTy b2 (I.forgetTy scoped)) (RCInstArr SHKFun d kt))
rcoInstArrSynth sig cr g wg rco scoped (TAll _ _ (KCoFun _ _ _) b1) (TAll _ _ (KCoFun t2 s2 k2) b2) d =
    checkFiniteKind sig cr g wg scoped (KCoFun t2 s2 k2) >>=? \kt ->
        Just (RCoSynth (instTy b1 (TCast (I.forgetTy scoped) (KCoSym (KCoAllDom rco)))) (instTy b2 (I.forgetTy scoped)) (RCInstArr SHKCoFun d kt))
rcoInstArrSynth _ _ _ _ _ _ _ _ _ = Nothing

-- | Domain decomposition of a dependent function representational coercion.
rcoPiDomSynth :: foreach (t1 :: Ty) (t2 :: Ty) -> RCoHas sig g rco t1 t2 -> Maybe (RCoSynth sig g (RCoPiDom rco))
rcoPiDomSynth (TPi _ _ _ a1 _) (TPi _ _ _ a2 _) d = Just (RCoSynth a1 a2 (RCPiDom d))
rcoPiDomSynth _ _ _ = Nothing

-- | Instantiation of a dependent function representational coercion.
rcoInstRSynth ::
    foreach (rco :: RCo) (e :: Expr) (t1 :: Ty) (t2 :: Ty) ->
    RCoHas sig g rco t1 t2 -> (foreach (a :: Ty) -> Maybe (HasTypeM Irrel sig g e a)) -> Maybe (RCoSynth sig g (RCoInstR rco e))
rcoInstRSynth rco e (TPi _ _ _ _ b1) (TPi _ _ _ a2 b2) d atType =
    atType a2 >>=? \de ->
        Just (RCoSynth (instTm b1 (ECastR e (RCoSym (RCoPiDom rco)))) (instTm b2 e) (RCInstR d de))
rcoInstRSynth _ _ _ _ _ _ = Nothing

-- | Instantiation of a coercion-arrow representational coercion.
rcoCoInstSynth ::
    foreach (rco :: RCo) (co :: Co) (t1 :: Ty) (t2 :: Ty) ->
    RCoHas sig g rco t1 t2 -> Maybe (CoSynth sig g co) -> Maybe (RCoSynth sig g (RCoCoInst rco co))
rcoCoInstSynth rco co (TCoArr _ _ _ _ b1) (TCoArr _ _ u1 u2 b2) d child =
    child >>=? \(CoSynth v1 v2 dco) ->
        eqTy u1 v1 >>=? \Refl ->
            eqTy u2 v2 >>=? \Refl ->
                Just
                    ( RCoSynth
                        (instCo b1 (CoTrans (CoCoArrL rco) (CoTrans co (CoSym (CoCoArrR rco)))))
                        (instCo b2 co)
                        (RCCoInst d dco)
                    )
rcoCoInstSynth _ _ _ _ _ _ = Nothing

rcoRCoInstSynth ::
    foreach (rco :: RCo) (co :: RCo) (t1 :: Ty) (t2 :: Ty) ->
    RCoHas sig g rco t1 t2 -> Maybe (RCoSynth sig g co) -> Maybe (RCoSynth sig g (RCoRCoInst rco co))
rcoRCoInstSynth rco co (TCoArrR _ _ b1) (TCoArrR u1 u2 b2) d child =
    child >>=? \(RCoSynth v1 v2 dco) ->
        eqTy u1 v1 >>=? \Refl ->
            eqTy u2 v2 >>=? \Refl ->
                Just
                    ( RCoSynth
                        (instRCo b1 (RCoTrans (RCoRCoArrL rco) (RCoTrans co (RCoSym (RCoRCoArrR rco)))))
                        (instRCo b2 co)
                        (RCCoInstR d dco)
                    )
rcoRCoInstSynth _ _ _ _ _ _ = Nothing

-- | The types of a representational field coercion.
rcoFieldSynth ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (j :: Nat) (k :: Nat) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (rco :: RCo) (t1 :: Ty) (t2 :: Ty) ->
    RCoHas sig g rco t1 t2 ->
    (foreach (ss :: List Slot) (env :: List Arg) -> Maybe (SlotsOkM Irrel sig g ss xs kos es env)) ->
    Maybe (RCoSynth sig g (RCoField j k xs kos es rco))
rcoFieldSynth sig cr j k xs kos es rco t1 t2 dc arguments =
    fieldSlot sig cr j k t1 t2 >>=? \(FieldSlot (Is as) (Is bs) (Is ks) (Is slots) (Is role) le re ld lc sa) ->
        checkSameLenKinds ks as >>=? \sl1 ->
            checkSameLenKinds ks bs >>=? \sl2 ->
                arguments slots (tyArgs (revTys as)) >>=? \ok ->
                    isJust (instSlotAt slots k (tyArgs (revTys as)) xs kos es) >>=? \(IsJust a left) ->
                        let pushedTypes = pushXsOrdR (slotOrder slots) j rco xs Zero xs kos es
                            pushedCos = pushKosOrdR (slotOrder slots) j rco xs Zero kos es kos es
                            pushedTerms = pushEsOrdR (slotOrder slots) j rco xs Zero kos es kos es
                         in isJust (instSlotAt slots k (tyArgs (revTys bs)) pushedTypes pushedCos pushedTerms) >>=? \(IsJust b right) ->
                                Just (RCoSynth a b (RCField dc le re ld lc sl1 sl2 sa ok left right))

-- | A closed representational coercion with its least role table and endpoints.
data RCoChecked (sig :: Sig) (rco :: RCo) where
    RCoChecked ::
        WfSig sig ->
        foreach (rt :: RoleTable) ->
        LeastRoles sig rt ->
        foreach (t1 :: Ty) (t2 :: Ty) ->
        RCoHas sig [] rco t1 t2 ->
        RCoChecked sig rco

-- | Check a signature, infer its least sound role table, and synthesize a closed representational coercion.
checkRCoClosed :: foreach (sig :: Sig) (rco :: RCo) -> Maybe (RCoChecked sig rco)
checkRCoClosed sig rco =
    wfSig sig >>=? \ws ->
        I.elaborateRCo Zero Zero rco >>=? \(I.ImageRCo (Is tree) Refl) ->
            case inferLeastRoles sig ws of
                HasLeastRoles rt lr@(MkLeastRoles rsig _) ->
                    rcoSynthFinite sig (InSignature (Just ws) (buildSigTable sig) (CachedRoles rt rsig (buildFoundTable rt))) [] EmptyCtx tree >>=? \(RCoSynth t1 t2 d) ->
                        Just (RCoChecked ws rt lr t1 t2 d)

-- | A size ordering evidence term with its synthesized predicate.
data SizeOrdSynth (sig :: Sig) (g :: List Entry) (ev :: SizeOrdEv) where
    SizeOrdSynth :: foreach (p :: Ty) -> SizeOrdHas sig g ev p -> SizeOrdSynth sig g ev

-- | Synthesize the size ordering predicate proved by @ev@.
sizeOrdSynth :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) (ev :: SizeOrdEv) -> Maybe (SizeOrdSynth sig g ev)
sizeOrdSynth sig roles g ev =
    let cr = prepareRoles sig roles
     in validatedContext sig cr g >>=? \wg ->
            I.elaborateSizeOrd (lenCtx g) (lenCtx g) ev >>=? \(I.ImageSizeOrd (Is scoped) Refl) ->
                sizeOrdSynthFinite sig cr g wg scoped

-- | Check scope-indexed size ordering evidence syntax.
sizeOrdSynthFinite ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (ev :: I.SizeOrdEv (LocalScope g)) ->
    Maybe (SizeOrdSynth sig g (I.forgetSizeOrd ev))
sizeOrdSynthFinite _ _ g _ (I.SOrdVar x) = case lookupFinite g x of
    FoundEntry (ESizeOrd p) l -> Just (SizeOrdSynth p (SO_Var l))
    _ -> Nothing
sizeOrdSynthFinite sig cr g wg (I.SOrdCast ev c1 c2) =
    sizeOrdSynthFinite sig cr g wg ev >>=? \(SizeOrdSynth p dev) ->
        coSynthFinite sig cr g wg c1 >>=? \(CoSynth u1 u2 d1) ->
            coSynthFinite sig cr g wg c2 >>=? \(CoSynth v1 v2 d2) ->
                case p of
                    TSizeLt s i1 j1 ->
                        eqTy i1 u1 >>=? \Refl ->
                            eqTy j1 v1 >>=? \Refl ->
                                nominalAt sig cr g wg c1 u2 (kVal TSize) d1 RightEnd >>=? \ku2 ->
                                    nominalAt sig cr g wg c2 v2 (sizeSortKind s) d2 RightEnd >>=? \kv2 ->
                                        Just (SizeOrdSynth (TSizeLt s u2 v2) (SO_CastLt dev d1 d2 ku2 kv2))
                    TSizeLe s i1 j1 ->
                        eqTy i1 u1 >>=? \Refl ->
                            eqTy j1 v1 >>=? \Refl ->
                                nominalAt sig cr g wg c1 u2 (sizeSortKind s) d1 RightEnd >>=? \ku2 ->
                                    nominalAt sig cr g wg c2 v2 (sizeSortKind s) d2 RightEnd >>=? \kv2 ->
                                        Just (SizeOrdSynth (TSizeLe s u2 v2) (SO_CastLe dev d1 d2 ku2 kv2))
                    _ -> Nothing
sizeOrdSynthFinite sig cr g wg (I.SOrdReflLe s i) =
    checkFiniteKind sig cr g wg i (sizeSortKind s) >>=? \ki ->
        Just (SizeOrdSynth (TSizeLe s (I.forgetTy i) (I.forgetTy i)) (SO_ReflLe ki))
sizeOrdSynthFinite sig cr g wg (I.SOrdZeroLe i) =
    checkFiniteKind sig cr g wg i (kVal TSize) >>=? \ki ->
        Just (SizeOrdSynth (TSizeLe SortSize TSize0 (I.forgetTy i)) (SO_ZeroLe ki))
sizeOrdSynthFinite sig cr g wg (I.SOrdUpLt i) =
    checkFiniteKind sig cr g wg i (kVal TSize) >>=? \ki ->
        Just (SizeOrdSynth (TSizeLt SortSize (I.forgetTy i) (TSizeUp (I.forgetTy i))) (SO_UpLt ki))
sizeOrdSynthFinite sig cr g wg (I.SOrdTransLe s e1 e2) =
    sizeOrdSynthFinite sig cr g wg e1 >>=? \case
        SizeOrdSynth (TSizeLe s1 i j) d1 ->
            eqSizeSort s s1 >>=? \Refl ->
                sizeOrdSynthFinite sig cr g wg e2 >>=? \case
                    SizeOrdSynth (TSizeLe s2 j' m) d2 ->
                        eqSizeSort s s2 >>=? \Refl ->
                            eqTy j j' >>=? \Refl -> Just (SizeOrdSynth (TSizeLe s i m) (SO_TransLe d1 d2))
                    _ -> Nothing
        _ -> Nothing
sizeOrdSynthFinite sig cr g wg (I.SOrdTransLt s e1 e2) =
    sizeOrdSynthFinite sig cr g wg e1 >>=? \case
        SizeOrdSynth (TSizeLt SortSize i j) d1 ->
            sizeOrdSynthFinite sig cr g wg e2 >>=? \case
                SizeOrdSynth (TSizeLt s2 j' m) d2 ->
                    eqSizeSort s s2 >>=? \Refl ->
                        eqTy j j' >>=? \Refl -> Just (SizeOrdSynth (TSizeLt s i m) (SO_TransLt d1 d2))
                _ -> Nothing
        _ -> Nothing
sizeOrdSynthFinite sig cr g wg (I.SOrdTransLtLe s e1 e2) =
    sizeOrdSynthFinite sig cr g wg e1 >>=? \case
        SizeOrdSynth (TSizeLt s1 i j) d1 ->
            eqSizeSort s s1 >>=? \Refl ->
                sizeOrdSynthFinite sig cr g wg e2 >>=? \case
                    SizeOrdSynth (TSizeLe s2 j' m) d2 ->
                        eqSizeSort s s2 >>=? \Refl ->
                            eqTy j j' >>=? \Refl -> Just (SizeOrdSynth (TSizeLt s i m) (SO_TransLtLe d1 d2))
                    _ -> Nothing
        _ -> Nothing
sizeOrdSynthFinite sig cr g wg (I.SOrdTransLeLt s e1 e2) =
    sizeOrdSynthFinite sig cr g wg e1 >>=? \case
        SizeOrdSynth (TSizeLe SortSize i j) d1 ->
            sizeOrdSynthFinite sig cr g wg e2 >>=? \case
                SizeOrdSynth (TSizeLt s2 j' m) d2 ->
                    eqSizeSort s s2 >>=? \Refl ->
                        eqTy j j' >>=? \Refl -> Just (SizeOrdSynth (TSizeLt s i m) (SO_TransLeLt d1 d2))
                _ -> Nothing
        _ -> Nothing
sizeOrdSynthFinite sig cr g wg (I.SOrdLtToLe e) =
    sizeOrdSynthFinite sig cr g wg e >>=? \case
        SizeOrdSynth (TSizeLt SortSize i j) d -> Just (SizeOrdSynth (TSizeLe SortSize i j) (SO_LtToLe d))
        _ -> Nothing
sizeOrdSynthFinite sig cr g wg (I.SOrdUpMonoLe e) =
    sizeOrdSynthFinite sig cr g wg e >>=? \case
        SizeOrdSynth (TSizeLe SortSize i j) d -> Just (SizeOrdSynth (TSizeLe SortSize (TSizeUp i) (TSizeUp j)) (SO_UpMonoLe d))
        _ -> Nothing
sizeOrdSynthFinite sig cr g wg (I.SOrdUpMonoLt e) =
    sizeOrdSynthFinite sig cr g wg e >>=? \case
        SizeOrdSynth (TSizeLt SortSize i j) d -> Just (SizeOrdSynth (TSizeLt SortSize (TSizeUp i) (TSizeUp j)) (SO_UpMonoLt d))
        _ -> Nothing
sizeOrdSynthFinite sig cr g wg (I.SOrdLtUp e) =
    sizeOrdSynthFinite sig cr g wg e >>=? \case
        SizeOrdSynth (TSizeLt SortSize i (TSizeUp j)) d -> Just (SizeOrdSynth (TSizeLe SortSize i j) (SO_LtUp d))
        _ -> Nothing
sizeOrdSynthFinite sig cr g wg (I.SOrdUpLe e) =
    sizeOrdSynthFinite sig cr g wg e >>=? \case
        SizeOrdSynth (TSizeLe SortSize (TSizeUp i) j) d -> Just (SizeOrdSynth (TSizeLt SortSize i j) (SO_UpLe d))
        _ -> Nothing
sizeOrdSynthFinite sig cr g wg (I.SOrdMaxL i j) =
    bindMaybeDep2 (checkFiniteKind sig cr g wg i (kVal TSize)) (checkFiniteKind sig cr g wg j (kVal TSize)) $ \ki kj ->
        Just (SizeOrdSynth (TSizeLe SortSize (I.forgetTy i) (TSizeMax (I.forgetTy i) (I.forgetTy j))) (SO_MaxL ki kj))
sizeOrdSynthFinite sig cr g wg (I.SOrdMaxR i j) =
    bindMaybeDep2 (checkFiniteKind sig cr g wg i (kVal TSize)) (checkFiniteKind sig cr g wg j (kVal TSize)) $ \ki kj ->
        Just (SizeOrdSynth (TSizeLe SortSize (I.forgetTy j) (TSizeMax (I.forgetTy i) (I.forgetTy j))) (SO_MaxR ki kj))
sizeOrdSynthFinite sig cr g wg (I.SOrdMaxLubLe e1 e2) =
    sizeOrdSynthFinite sig cr g wg e1 >>=? \case
        SizeOrdSynth (TSizeLe SortSize i m) d1 ->
            sizeOrdSynthFinite sig cr g wg e2 >>=? \case
                SizeOrdSynth (TSizeLe SortSize j m') d2 ->
                    eqTy m m' >>=? \Refl -> Just (SizeOrdSynth (TSizeLe SortSize (TSizeMax i j) m) (SO_MaxLubLe d1 d2))
                _ -> Nothing
        _ -> Nothing
sizeOrdSynthFinite sig cr g wg (I.SOrdMaxLubLt s e1 e2) =
    sizeOrdSynthFinite sig cr g wg e1 >>=? \case
        SizeOrdSynth (TSizeLt s1 i m) d1 ->
            eqSizeSort s s1 >>=? \Refl ->
                sizeOrdSynthFinite sig cr g wg e2 >>=? \case
                    SizeOrdSynth (TSizeLt s2 j m') d2 ->
                        eqSizeSort s s2 >>=? \Refl ->
                            eqTy m m' >>=? \Refl -> Just (SizeOrdSynth (TSizeLt s (TSizeMax i j) m) (SO_MaxLubLt d1 d2))
                    _ -> Nothing
        _ -> Nothing
sizeOrdSynthFinite sig cr g wg (I.SOrdFinInf i) =
    checkFiniteKind sig cr g wg i (kVal TSize) >>=? \ki ->
        Just (SizeOrdSynth (TSizeLt SortExtSize (I.forgetTy i) TSizeInfty) (SO_FinInf ki))
sizeOrdSynthFinite sig cr g wg (I.SOrdLeInf x) =
    checkFiniteKind sig cr g wg x (kVal TExtSize) >>=? \kx ->
        Just (SizeOrdSynth (TSizeLe SortExtSize (I.forgetTy x) TSizeInfty) (SO_LeInf kx))
sizeOrdSynthFinite sig cr g wg (I.SOrdExtZeroLe x) =
    checkFiniteKind sig cr g wg x (kVal TExtSize) >>=? \kx ->
        Just (SizeOrdSynth (TSizeLe SortExtSize (TSizeFin TSize0) (I.forgetTy x)) (SO_ExtZeroLe kx))
sizeOrdSynthFinite sig cr g wg (I.SOrdFinMonoLe e) =
    sizeOrdSynthFinite sig cr g wg e >>=? \case
        SizeOrdSynth (TSizeLe SortSize i j) d -> Just (SizeOrdSynth (TSizeLe SortExtSize (TSizeFin i) (TSizeFin j)) (SO_FinMonoLe d))
        _ -> Nothing
sizeOrdSynthFinite sig cr g wg (I.SOrdFinUnpackLe e) =
    sizeOrdSynthFinite sig cr g wg e >>=? \case
        SizeOrdSynth (TSizeLe SortExtSize (TSizeFin i) (TSizeFin j)) d -> Just (SizeOrdSynth (TSizeLe SortSize i j) (SO_FinUnpackLe d))
        _ -> Nothing
sizeOrdSynthFinite sig cr g wg (I.SOrdFinLt e) =
    sizeOrdSynthFinite sig cr g wg e >>=? \case
        SizeOrdSynth (TSizeLt SortSize i j) d -> Just (SizeOrdSynth (TSizeLt SortExtSize i (TSizeFin j)) (SO_FinLt d))
        _ -> Nothing
sizeOrdSynthFinite sig cr g wg (I.SOrdFinUnpackLt e) =
    sizeOrdSynthFinite sig cr g wg e >>=? \case
        SizeOrdSynth (TSizeLt SortExtSize i (TSizeFin j)) d -> Just (SizeOrdSynth (TSizeLt SortSize i j) (SO_FinUnpackLt d))
        _ -> Nothing
sizeOrdSynthFinite sig cr g wg (I.SOrdExtLtToLe e) =
    sizeOrdSynthFinite sig cr g wg e >>=? \case
        SizeOrdSynth (TSizeLt SortExtSize i x) d -> Just (SizeOrdSynth (TSizeLe SortExtSize (TSizeFin i) x) (SO_ExtLtToLe d))
        _ -> Nothing
sizeOrdSynthFinite sig cr g wg (I.SOrdExtUpLe e) =
    sizeOrdSynthFinite sig cr g wg e >>=? \case
        SizeOrdSynth (TSizeLe SortExtSize (TSizeFin (TSizeUp i)) x) d -> Just (SizeOrdSynth (TSizeLt SortExtSize i x) (SO_ExtUpLe d))
        _ -> Nothing
sizeOrdSynthFinite sig cr g wg (I.SOrdExtLtToUpLe e) =
    sizeOrdSynthFinite sig cr g wg e >>=? \case
        SizeOrdSynth (TSizeLt SortExtSize i x) d -> Just (SizeOrdSynth (TSizeLe SortExtSize (TSizeFin (TSizeUp i)) x) (SO_ExtLtToUpLe d))
        _ -> Nothing
sizeOrdSynthFinite sig cr g wg (I.SOrdExtMaxLubLe e1 e2) =
    sizeOrdSynthFinite sig cr g wg e1 >>=? \case
        SizeOrdSynth (TSizeLe SortExtSize (TSizeFin i) x) d1 ->
            sizeOrdSynthFinite sig cr g wg e2 >>=? \case
                SizeOrdSynth (TSizeLe SortExtSize (TSizeFin j) x') d2 ->
                    eqTy x x' >>=? \Refl -> Just (SizeOrdSynth (TSizeLe SortExtSize (TSizeFin (TSizeMax i j)) x) (SO_ExtMaxLubLe d1 d2))
                _ -> Nothing
        _ -> Nothing

-- | A size subtyping evidence term with its two types.
data SizeSubSynth (sig :: Sig) (g :: List Entry) (sc :: SizeSubEv) where
    SizeSubSynth :: foreach (a :: Ty) (b :: Ty) -> SizeSubHas sig g sc a b -> SizeSubSynth sig g sc

-- | Synthesize the endpoints of a directed size subtyping witness.
sizeSubSynth :: foreach (sig :: Sig) -> CheckRoles sig -> foreach (g :: List Entry) (sc :: SizeSubEv) -> Maybe (SizeSubSynth sig g sc)
sizeSubSynth sig roles g sc =
    let cr = prepareRoles sig roles
     in validatedContext sig cr g >>=? \wg ->
            I.elaborateSizeSub (lenCtx g) (lenCtx g) sc >>=? \(I.ImageSizeSub (Is scoped) Refl) ->
                sizeSubSynthFinite sig cr g wg scoped

-- | Recover the lifted kind of one endpoint of a checked size subtyping witness.
sizeSubEndKind ::
    foreach (sig :: Sig) (g :: List Entry) ->
    WfCtx sig g ->
    foreach (sc :: SizeSubEv) ->
    SizeSubHas sig g sc a b ->
    End a b t ->
    Maybe (HasKind sig g t KType)
sizeSubEndKind sig g wg (SSubVar _) (SSubVarEv l) LeftEnd = case lookupEntryWf sig g wg l of SizeSubEntry ka _ -> Just ka
sizeSubEndKind sig g wg (SSubVar _) (SSubVarEv l) RightEnd = case lookupEntryWf sig g wg l of SizeSubEntry _ kb -> Just kb
sizeSubEndKind _ _ _ (SubCast _ _) (SSubCast _ _ _ ka2 _) LeftEnd = Just ka2
sizeSubEndKind _ _ _ (SubCast _ _) (SSubCast _ _ _ _ kb2) RightEnd = Just kb2
sizeSubEndKind _ _ _ (SubRefl _) (SSubRefl ka) LeftEnd = Just ka
sizeSubEndKind _ _ _ (SubRefl _) (SSubRefl ka) RightEnd = Just ka
sizeSubEndKind sig g wg (SubTrans s1 _) (SSubTrans d1 _) LeftEnd = sizeSubEndKind sig g wg s1 d1 LeftEnd
sizeSubEndKind sig g wg (SubTrans _ s2) (SSubTrans _ d2) RightEnd = sizeSubEndKind sig g wg s2 d2 RightEnd
sizeSubEndKind _ _ _ (SubFun _ _ _ _ _) (SSubFun km kmp ka1 _ kb1 _ _ _) LeftEnd = Just (kArrLifted km kmp ka1 kb1)
sizeSubEndKind _ _ _ (SubFun _ _ _ _ _) (SSubFun km kmp _ ka2 _ kb2 _ _) RightEnd = Just (kArrLifted km kmp ka2 kb2)
sizeSubEndKind _ _ _ (SubDelay _ _ _ _ _ _ _) (SSubDelay kmf1 _ ki _ kf _ _ _) LeftEnd = Just (KDelayed kmf1 ki kf)
sizeSubEndKind _ _ _ (SubDelay _ _ _ _ _ _ _) (SSubDelay _ kmf2 _ kk _ kh _ _) RightEnd = Just (KDelayed kmf2 kk kh)
sizeSubEndKind _ _ _ (SubCov _ _ _ _ _ _ _) (SSubCov _ _ _ ka1 _ _ _ _ _) LeftEnd = Just ka1
sizeSubEndKind _ _ _ (SubCov _ _ _ _ _ _ _) (SSubCov _ _ _ _ ka2 _ _ _ _) RightEnd = Just ka2
sizeSubEndKind _ _ _ (SubContra _ _ _ _ _ _ _) (SSubContra _ _ _ ka1 _ _ _ _ _) LeftEnd = Just ka1
sizeSubEndKind _ _ _ (SubContra _ _ _ _ _ _ _) (SSubContra _ _ _ _ ka2 _ _ _ _) RightEnd = Just ka2

-- | Count declarations in a signature to bound recursive variance proof search.
lenDecls :: Sig -> Nat
lenDecls [] = Zero
lenDecls (_ : ds) = Succ (lenDecls ds)

-- | Decide whether index @x@ is fresh across all slots in a telescope.
freshSlotsDec :: foreach (x :: Nat) (slots :: List Slot) -> Maybe (FreshSlots x slots)
freshSlotsDec _ [] = Just FSNil
freshSlotsDec x (SEx k : slots) =
    freshDecK x k >>=? \fk ->
        freshSlotsDec (Succ x) slots >>=? \fs ->
            Just (FSEx fk fs)
freshSlotsDec x (SEq k1 k2 (MkEqn l r) : slots) =
    freshDecK x k1 >>=? \fk1 ->
        freshDecK x k2 >>=? \fk2 ->
            freshDecTy x l >>=? \fl ->
                freshDecTy x r >>=? \fr ->
                    freshSlotsDec (Succ x) slots >>=? \fs ->
                        Just (FSEq fk1 fk2 fl fr fs)
freshSlotsDec x (SEqR (MkEqn l r) : slots) =
    freshDecTy x l >>=? \fl ->
        freshDecTy x r >>=? \fr ->
            freshSlotsDec x slots >>=? \fs ->
                Just (FSEqR fl fr fs)
freshSlotsDec x (SPrimField _ : slots) = FSPrim <$> freshSlotsDec x slots
freshSlotsDec x (SSizeOrd _ _ l r : slots) =
    freshDecTy x l >>=? \fl ->
        freshDecTy x r >>=? \fr ->
            freshSlotsDec x slots >>=? \fs ->
                Just (FSSizeOrd fl fr fs)
freshSlotsDec x (SField mp f : slots) =
    freshDecTy x mp >>=? \fmp ->
        freshDecTy x f >>=? \ff ->
            freshSlotsDec (Succ x) slots >>=? \fs ->
                Just (FSField fmp ff fs)

-- | Decide whether every index strictly below @k@ is fresh in type @t@.
freshBelowTyDec :: foreach (k :: Nat) (t :: Ty) -> Maybe (FreshBelowTy k t)
freshBelowTyDec Zero _ = Just FBTZero
freshBelowTyDec (Succ k) t =
    freshDecTy k t >>=? \ft ->
        freshBelowTyDec k t >>=? \fb ->
            Just (FBTSucc ft fb)

-- | Decide monotonicity of a @Size@-sorted expression @t@ in @Size@ parameter @x@.
sizeMonoSizeDec :: foreach (x :: Nat) (t :: Ty) -> Maybe (SizeMono x SortSize SortSize t)
sizeMonoSizeDec x t = case freshDecTy x t of
    Just fr -> Just (SMFresh fr)
    Nothing -> case t of
        TVar y -> bindDecMaybe (decEqNat x y) $ \Refl -> Just SMVar
        TSizeUp t0 -> SMUp <$> sizeMonoSizeDec x t0
        TSizeMax t1 t2 ->
            sizeMonoSizeDec x t1 >>=? \m1 ->
                sizeMonoSizeDec x t2 >>=? \m2 ->
                    Just (SMMax m1 m2)
        _ -> Nothing

-- | Decide monotonicity of size expression @t@ in parameter @x@ of sort @sIn@.
sizeMonoDec :: foreach (x :: Nat) (sIn :: SizeSort) (sOut :: SizeSort) (t :: Ty) -> Maybe (SizeMono x sIn sOut t)
sizeMonoDec x sIn sOut t = case freshDecTy x t of
    Just fr -> Just (SMFresh fr)
    Nothing -> case sIn of
        SortSize -> case sOut of
            SortSize -> sizeMonoSizeDec x t
            SortExtSize -> case t of
                TSizeFin t0 -> SMFin <$> sizeMonoSizeDec x t0
                _ -> Nothing
        SortExtSize -> case sOut of
            SortExtSize -> case t of
                TVar y -> bindDecMaybe (decEqNat x y) $ \Refl -> Just SMVar
                _ -> Nothing
            SortSize -> Nothing

-- | Witness splitting a type list at the unique argument mentioning index @x@.
data SplitVaryingHit (x :: Nat) (ts :: List Ty) where
    SplitVaryingHit ::
        foreach (pre :: List Ty) (mid :: Ty) (post :: List Ty) ->
        ts :~: appendTys pre (mid : post) ->
        FreshTys x pre ->
        freshFlagTy x mid :~: False ->
        FreshTys x post ->
        SplitVaryingHit x ts

-- | Split a type list at its unique non-fresh argument for index @x@.
splitVaryingDec :: foreach (x :: Nat) (ts :: List Ty) -> Maybe (SplitVaryingHit x ts)
splitVaryingDec _ [] = Nothing
splitVaryingDec x (t : ts) = case freshDecTy x t of
    Just _ ->
        splitVaryingDec x ts >>=? \(SplitVaryingHit pre mid post eq _ midNF fpost) ->
            freshDecTys x (t : pre) >>=? \ftpre ->
                case eq of
                    Refl -> Just (SplitVaryingHit (t : pre) mid post Refl ftpre midNF fpost)
    Nothing ->
        isFalse (freshFlagTy x t) Refl >>=? \midNF ->
            freshDecTys x [] >>=? \fnil ->
                freshDecTys x ts >>=? \fpost ->
                    Just (SplitVaryingHit [] t ts Refl fnil midNF fpost)

-- | Extract a constructor-application spine @t :~: tConApp d ts@.
data ConSpineHit (t :: Ty) where
    ConSpineHit :: foreach (d :: Nat) (ts :: List Ty) -> t :~: tConApp d ts -> ConSpineHit t

tConSpineHit :: foreach (t :: Ty) -> Maybe (ConSpineHit t)
tConSpineHit t = go (tConSpine t) Refl
  where
    go :: foreach (sp :: ConSpine) -> sp :~: tConSpine t -> Maybe (ConSpineHit t)
    go (IsConSpine d ts) Refl = case tConSpineSound t Refl of
        Refl -> Just (ConSpineHit d ts Refl)
    go IsCastSpine _ = Nothing
    go NoConSpine _ = Nothing

-- | Decide the size sort of a parameter kind.
sizeSortOfKind :: foreach (k :: Kind) -> Maybe (SizeSortHit k)
sizeSortOfKind (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TSize) = Just (SizeSortHit SortSize Refl)
sizeSortOfKind (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TExtSize) = Just (SizeSortHit SortExtSize Refl)
sizeSortOfKind _ = Nothing

data SizeSortHit (k :: Kind) where
    SizeSortHit :: foreach (s :: SizeSort) -> k :~: sizeSortKind s -> SizeSortHit k

-- | Decide polarized variance for one constructor field type with structural depth fuel.
polarFieldDec ::
    foreach (fuel :: Nat) (sig :: Sig) (x :: Nat) (sIn :: SizeSort) (dir :: VarianceDir) (f :: Ty) ->
    Maybe (PolarField sig x sIn dir f)
polarFieldDec fuel sig x sIn dir f = case freshDecTy x f of
    Just fr -> Just (PFFresh fr)
    Nothing -> case f of
        TArr _ mf mp (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) a b ->
            isFalse (isPrimOrSolo b) Refl >>=? \notPS ->
                freshDecTy x mf >>=? \frMf ->
                    freshDecTy x mp >>=? \frMp ->
                        polarFieldDec fuel sig x sIn (flipVarDir dir) a >>=? \pa ->
                            polarFieldDec fuel sig x sIn dir b >>=? \pb ->
                                Just (PFArr notPS frMf frMp pa pb)
        TDelayed s mf bound fn -> case dir of
            VarContra ->
                freshDecTy x mf >>=? \frMf ->
                    sizeMonoDec x sIn s bound >>=? \mb ->
                        freshDecTy x fn >>=? \frFn ->
                            Just (PFDelay frMf mb frFn)
            VarCov -> Nothing
        _ -> case fuel of
            Zero -> Nothing
            Succ fuel' ->
                tConSpineHit f >>=? \(ConSpineHit d' ts eqF) ->
                    case eqF of
                        Refl ->
                            splitVaryingDec x ts >>=? \(SplitVaryingHit pre' mid' post' eqTs frPre' midNF frPost') ->
                                case eqTs of
                                    Refl -> case dir of
                                        VarCov ->
                                            lookupAt sig d' >>=? \case
                                                Found (MkDecl ks' cs') ld' ->
                                                    lookupAt ks' (lenTys pre') >>=? \(Found k' lk') ->
                                                        sizeSortOfKind k' >>=? \(SizeSortHit s' eqK) -> case eqK of
                                                            Refl ->
                                                                isTrue (sameLenKinds ks' (appendTys pre' (mid' : post'))) Refl >>=? \sl' ->
                                                                    sizeMonoDec x sIn s' mid' >>=? \monoMid' ->
                                                                        polarConsDec fuel' sig (lenTys post') s' VarCov cs' >>=? \pcons' ->
                                                                            Just (PFConCov ld' lk' sl' frPre' frPost' monoMid' midNF pcons')
                                                _ -> Nothing
                                        VarContra ->
                                            lookupAt sig d' >>=? \case
                                                Found (MkCoDecl ks' cs') ld' ->
                                                    lookupAt ks' (lenTys pre') >>=? \(Found k' lk') ->
                                                        sizeSortOfKind k' >>=? \(SizeSortHit s' eqK) -> case eqK of
                                                            Refl ->
                                                                isTrue (sameLenKinds ks' (appendTys pre' (mid' : post'))) Refl >>=? \sl' ->
                                                                    sizeMonoDec x sIn s' mid' >>=? \monoMid' ->
                                                                        polarConsDec fuel' sig (lenTys post') s' VarContra cs' >>=? \pcons' ->
                                                                            Just (PFConContra ld' lk' sl' frPre' frPost' monoMid' midNF pcons')
                                                _ -> Nothing

-- | Decide polarized variance across a constructor slot telescope.
polarSlotsDec ::
    foreach (fuel :: Nat) (sig :: Sig) (x :: Nat) (sIn :: SizeSort) (dir :: VarianceDir) (slots :: List Slot) ->
    Maybe (PolarSlots sig x sIn dir slots)
polarSlotsDec _ _ _ _ _ [] = Just PSNil
polarSlotsDec fuel sig x sIn dir (SEx k : slots) =
    freshDecK x k >>=? \fk ->
        polarSlotsDec fuel sig (Succ x) sIn dir slots >>=? \ps ->
            Just (PSEx fk ps)
polarSlotsDec fuel sig x sIn dir (SEq k1 k2 (MkEqn l r) : slots) =
    freshDecK x k1 >>=? \fk1 ->
        freshDecK x k2 >>=? \fk2 ->
            freshDecTy x l >>=? \fl ->
                freshDecTy x r >>=? \fr ->
                    polarSlotsDec fuel sig (Succ x) sIn dir slots >>=? \ps ->
                        Just (PSEq fk1 fk2 fl fr ps)
polarSlotsDec fuel sig x sIn dir (SEqR (MkEqn l r) : slots) =
    freshDecTy x l >>=? \fl ->
        freshDecTy x r >>=? \fr ->
            polarSlotsDec fuel sig x sIn dir slots >>=? \ps ->
                Just (PSEqR fl fr ps)
polarSlotsDec fuel sig x sIn dir (SPrimField _ : slots) = PSPrim <$> polarSlotsDec fuel sig x sIn dir slots
polarSlotsDec fuel sig x sIn dir (SSizeOrd rel s l r : slots) = case dir of
    VarCov ->
        freshDecTy x l >>=? \fl ->
            sizeMonoDec x sIn s r >>=? \mr ->
                polarSlotsDec fuel sig x sIn VarCov slots >>=? \ps ->
                    Just (PSSizeOrdCov fl mr ps)
    VarContra ->
        sizeMonoDec x sIn (sizeOrdLeftSort rel s) l >>=? \ml ->
            freshDecTy x r >>=? \fr ->
                polarSlotsDec fuel sig x sIn VarContra slots >>=? \ps ->
                    Just (PSSizeOrdContra ml fr ps)
polarSlotsDec fuel sig x sIn dir (SField mp f : slots) =
    freshDecTy x mp >>=? \fmp ->
        case freshDecTy x f of
            Just ff ->
                polarSlotsDec fuel sig (Succ x) sIn dir slots >>=? \ps ->
                    Just (PSFieldFresh fmp ff ps)
            Nothing ->
                polarFieldDec fuel sig x sIn dir f >>=? \pf ->
                    freshSlotsDec Zero slots >>=? \fslots ->
                        polarSlotsDec fuel sig (Succ x) sIn dir slots >>=? \ps ->
                            Just (PSFieldCoerce fmp pf fslots ps)

-- | Decide polarized variance across all constructors of a declaration.
polarConsDec ::
    foreach (fuel :: Nat) (sig :: Sig) (x :: Nat) (sIn :: SizeSort) (dir :: VarianceDir) (cs :: List Con) ->
    Maybe (PolarCons sig x sIn dir cs)
polarConsDec _ _ _ _ _ [] = Just PCNil
polarConsDec fuel sig x sIn dir (MkCon slots : cs) =
    polarSlotsDec fuel sig x sIn dir slots >>=? \ps ->
        polarConsDec fuel sig x sIn dir cs >>=? \pcs ->
            Just (PCCons ps pcs)

-- | Check whether a plan equals 'allFreshPlan' for a slot list.
isAllFreshPlanDec :: foreach (slots :: List Slot) (plan :: List CloseCoSlot) -> Maybe (plan :~: allFreshPlan slots)
isAllFreshPlanDec [] [] = Just Refl
isAllFreshPlanDec (_ : slots) (CCSlotFresh : plan) = isAllFreshPlanDec slots plan >>=? \Refl -> Just Refl
isAllFreshPlanDec _ _ = Nothing

-- | Recover the lifted kind of @closeCoInftyTy tgt@ from a 'CloseCoTargetOk' derivation.
closeCoTargetInftyKind :: CloseCoTargetOk sig g tgt -> HasKind sig g (closeCoInftyTy tgt) KType
closeCoTargetInftyKind (CCTOkCon _ _ _ kInf _ _) = kInf
closeCoTargetInftyKind (CCTOkDelay kmf kf) = KDelayed kmf KSizeInfty kf
closeCoTargetInftyKind (CCTOkArr kmf kmp ka dok) = kArrLifted kmf kmp ka (closeCoTargetInftyKind dok)

-- | Append distributes over 'applyTyArgs'.
applyTyArgsAppend :: foreach (f :: Ty) (xs :: List Ty) (ys :: List Ty) -> applyTyArgs f (appendTys xs ys) :~: applyTyArgs (applyTyArgs f xs) ys
applyTyArgsAppend _ [] _ = Refl
applyTyArgsAppend f (x : xs) ys = applyTyArgsAppend (TApp f x) xs ys

-- | Check a list of scope-indexed constructor arguments against an iterated function kind.
checkFiniteArgs ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (ts :: List (I.Ty (LocalScope g))) (f :: Ty) ->
    SynthKind sig g f ->
    Maybe (SynthKind sig g (applyTyArgs f (I.forgetTys ts)))
checkFiniteArgs _ _ _ _ [] _ k = Just k
checkFiniteArgs sig cr g wg (t : ts) f k =
    applicationKind (I.forgetTy t) (Just k) (\dom -> checkFiniteKind sig cr g wg t dom) >>=? \k' ->
        checkFiniteArgs sig cr g wg ts (TApp f (I.forgetTy t)) k'

-- | Check a list of scope-indexed constructor arguments weakened under one @EType (KVal TSize)@ binder.
checkFiniteArgsShifted ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (ts :: List (I.Ty (LocalScope g))) (f :: Ty) ->
    SynthKind sig (EType (KVal TSize) : g) f ->
    Maybe (SynthKind sig (EType (KVal TSize) : g) (applyTyArgs f (shiftTys Zero (I.forgetTys ts))))
checkFiniteArgsShifted _ _ _ _ [] _ k = Just k
checkFiniteArgsShifted sig cr g wg (t : ts) f k =
    applicationKind
        (shiftTy Zero (I.forgetTy t))
        (Just k)
        (\dom -> synthFiniteKind sig cr g wg t >>=? \(SynthKind kt dt) -> eqKind (shiftKind Zero kt) dom >>=? \Refl -> Just (kindWk sig Zero g (I.forgetTy t) InsZ dt))
        >>=? \k' ->
            checkFiniteArgsShifted sig cr g wg ts (TApp f (shiftTy Zero (I.forgetTy t))) k'

-- | Check a split datatype application @tConApp d (pre ++ mid : post) :: Type@ structurally on @pre@ and @post@.
checkConAppSplitFinite ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (d :: Nat) (pre :: List (I.Ty (LocalScope g))) (mid :: Ty) (post :: List (I.Ty (LocalScope g))) ->
    (foreach (dom :: Kind) -> Maybe (HasKind sig g mid dom)) ->
    Maybe (HasKind sig g (tConApp d (appendTys (I.forgetTys pre) (mid : I.forgetTys post))) KType)
checkConAppSplitFinite sig cr g wg d pre mid post checkMid =
    constructorKind sig cr d >>=? \kd ->
        checkFiniteArgs sig cr g wg pre (TCon d) kd >>=? \kPre ->
            applicationKind mid (Just kPre) checkMid >>=? \kMid ->
                checkFiniteArgs sig cr g wg post (TApp (applyTyArgs (TCon d) (I.forgetTys pre)) mid) kMid >>=? \(SynthKind kRes hk) ->
                    eqKind kRes kType >>=? \Refl ->
                        case applyTyArgsAppend (TCon d) (I.forgetTys pre) (mid : I.forgetTys post) of
                            Refl -> Just hk

-- | Check a split datatype application weakened under @EType (KVal TSize)@ structurally on @pre@ and @post@.
checkConAppSplitShiftedFinite ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (d :: Nat) (pre :: List (I.Ty (LocalScope g))) (mid :: Ty) (post :: List (I.Ty (LocalScope g))) ->
    (foreach (dom :: Kind) -> Maybe (HasKind sig (EType (KVal TSize) : g) mid dom)) ->
    Maybe (HasKind sig (EType (KVal TSize) : g) (tConApp d (appendTys (shiftTys Zero (I.forgetTys pre)) (mid : shiftTys Zero (I.forgetTys post)))) KType)
checkConAppSplitShiftedFinite sig cr g wg d pre mid post checkMid =
    constructorKind sig cr d >>=? \kd ->
        checkFiniteArgsShifted sig cr g wg pre (TCon d) kd >>=? \kPre ->
            applicationKind mid (Just kPre) checkMid >>=? \kMid ->
                checkFiniteArgsShifted sig cr g wg post (TApp (applyTyArgs (TCon d) (shiftTys Zero (I.forgetTys pre))) mid) kMid >>=? \(SynthKind kRes hk) ->
                    eqKind kRes kType >>=? \Refl ->
                        case applyTyArgsAppend (TCon d) (shiftTys Zero (I.forgetTys pre)) (mid : shiftTys Zero (I.forgetTys post)) of
                            Refl -> Just hk

-- | Decide continuity of a 'CloseCoTarget' in context @g@.
closeCoTargetOkDec ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (tgt :: I.CloseCoTarget (LocalScope g)) ->
    Maybe (CloseCoTargetOk sig g (I.forgetCloseCoTarget tgt))
closeCoTargetOkDec sig cr g wg (I.CCTDelay mf fn) =
    checkFiniteKind sig cr g wg mf (kVal TMatchability) >>=? \kmf ->
        checkFiniteKind sig cr g wg fn (KFun (I.forgetTy mf) (kVal TSize) kType) >>=? \kf ->
            Just (CCTOkDelay kmf kf)
closeCoTargetOkDec sig cr g wg (I.CCTArr _ mf mp a tgt) =
    checkFiniteKind sig cr g wg mf (kVal TMatchability) >>=? \kmf ->
        checkFiniteKind sig cr g wg mp (kVal TMultiplicity) >>=? \kmp ->
            checkFiniteKind sig cr g wg a kType >>=? \ka ->
                closeCoTargetOkDec sig cr g wg tgt >>=? \dok ->
                    Just (CCTOkArr kmf kmp ka dok)
closeCoTargetOkDec sig cr g wg (I.CCTCon d pre post plans) =
    let preR = I.forgetTys pre
        postR = I.forgetTys post
     in lookupAt sig d >>=? \case
            Found (MkCoDecl ks cs) ld ->
                lookupAt ks (lenTys preR) >>=? \(Found k lk) ->
                    eqKind k (kVal TExtSize) >>=? \Refl ->
                        isTrue (sameLenKinds ks (appendTys preR (TSizeInfty : postR))) Refl >>=? \sl ->
                            checkConAppSplitFinite sig cr g wg d pre TSizeInfty post (\dom -> eqKind (kVal TExtSize) dom >>=? \Refl -> Just KSizeInfty) >>=? \kInf ->
                                checkConAppSplitShiftedFinite sig cr g wg d pre (TSizeFin (TVar Zero)) post (\dom -> eqKind (kVal TExtSize) dom >>=? \Refl -> Just (KSizeFin (KVarT EHere (WKHeadVal (liftedResult KSize))))) >>=? \kFin ->
                                    closeCoConsOkDec sig cr g wg (lenTys postR) preR postR cs plans >>=? \ccons ->
                                        Just (CCTOkCon ld lk sl kInf kFin ccons)
            _ -> Nothing

-- | Decide continuity across all constructors of a coinductive 'CCTCon' target.
closeCoConsOkDec ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (x :: Nat) (pre :: List Ty) (post :: List Ty) (cs :: List Con) (plans :: List (List (I.CloseCoSlot (LocalScope g)))) ->
    Maybe (CloseCoConsOk sig g x pre post cs (I.forgetCloseCoPlans plans))
closeCoConsOkDec _ _ _ _ _ _ _ [] [] = Just CCCNil
closeCoConsOkDec sig cr g wg x pre post (MkCon slots : cs) (plan : plans) =
    let asFresh =
            isAllFreshPlanDec slots (I.forgetCloseCoSlots plan) >>=? \Refl ->
                freshSlotsDec x slots >>=? \fr ->
                    closeCoConsOkDec sig cr g wg x pre post cs plans >>=? \rest ->
                        Just (CCCConsFresh fr rest)
        asFields =
            closeCoSlotsOkDec sig cr g wg Zero x pre post slots plan >>=? \cslots ->
                closeCoConsOkDec sig cr g wg x pre post cs plans >>=? \rest ->
                    Just (CCCConsFields cslots rest)
     in asFresh <|> asFields
closeCoConsOkDec _ _ _ _ _ _ _ _ _ = Nothing

-- | Decide slot-level continuity for one field-only constructor under 'ECloseCo'.
closeCoSlotsOkDec ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (k :: Nat) (x :: Nat) (pre :: List Ty) (post :: List Ty) (slots :: List Slot) (plan :: List (I.CloseCoSlot (LocalScope g))) ->
    Maybe (CloseCoSlotsOk sig g k x pre post slots (I.forgetCloseCoSlots plan))
closeCoSlotsOkDec _ _ _ _ _ _ _ _ [] plan = case plan of
    [] -> Just CCSNil
    _ -> Nothing
closeCoSlotsOkDec sig cr g wg k x pre post (SPrimField _ : slots) plan = case plan of
    (sl : restPlan) -> case sl of
        I.CCSlotFresh -> CCSPrim <$> closeCoSlotsOkDec sig cr g wg k x pre post slots restPlan
        I.CCSlotClose _ -> Nothing
    [] -> Nothing
closeCoSlotsOkDec sig cr g wg k x pre post (SField mp f : slots) plan = case plan of
    (sl : restPlan) -> case sl of
        I.CCSlotFresh ->
            freshBelowTyDec k mp >>=? \fbMp ->
                freshBelowTyDec k f >>=? \fbF ->
                    freshDecTy (addNat k x) mp >>=? \frMp ->
                        freshDecTy (addNat k x) f >>=? \frF ->
                            closeCoSlotsOkDec sig cr g wg (Succ k) x pre post slots restPlan >>=? \rest ->
                                Just (CCSFieldFresh fbMp fbF frMp frF rest)
        I.CCSlotClose tgt ->
            freshBelowTyDec k mp >>=? \fbMp ->
                freshBelowTyDec k f >>=? \fbF ->
                    freshDecTy (addNat k x) mp >>=? \frMp ->
                        closeCoTargetOkDec sig cr g wg tgt >>=? \dok ->
                            eqTy (substParamsD Zero (dummyArgs k (tyArgs (revTys (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post))))) f) (closeCoBodyTy (I.forgetCloseCoTarget tgt)) >>=? \eqBody ->
                                eqTy (substParamsD Zero (dummyArgs k (tyArgs (revTys (appendTys pre (TSizeInfty : post))))) f) (closeCoInftyTy (I.forgetCloseCoTarget tgt)) >>=? \eqInf ->
                                    closeCoSlotsOkDec sig cr g wg (Succ k) x pre post slots restPlan >>=? \rest ->
                                        Just (CCSFieldClose fbMp fbF frMp dok eqBody eqInf rest)
    [] -> Nothing
closeCoSlotsOkDec _ _ _ _ _ _ _ _ _ _ = Nothing

-- | Check scope-indexed size subtyping evidence syntax.
sizeSubSynthFinite ::
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) ->
    WfCtx sig g ->
    foreach (sc :: I.SizeSubEv (LocalScope g)) ->
    Maybe (SizeSubSynth sig g (I.forgetSizeSub sc))
sizeSubSynthFinite _ _ g _ (I.SSubVar x) = case lookupFinite g x of
    FoundEntry (ESizeSub a b) l -> Just (SizeSubSynth a b (SSubVarEv l))
    _ -> Nothing
sizeSubSynthFinite sig cr g wg (I.SubCast sc co) =
    sizeSubSynthFinite sig cr g wg sc >>=? \(SizeSubSynth a1 b1 dsc) ->
        coSynthFinite sig cr g wg co >>=? \case
            CoSynth (TSizeSub a1' b1') (TSizeSub a2 b2) dco ->
                eqTy a1 a1' >>=? \Refl ->
                    eqTy b1 b1' >>=? \Refl ->
                        sizeSubEndKind sig g wg (I.forgetSizeSub sc) dsc LeftEnd >>=? \ka1 ->
                            nominalAt sig cr g wg co (TSizeSub a2 b2) (KTy KClassSort (TTypeHead SortConstraint (TRepTuple []))) dco RightEnd >>=? \case
                                KSizeSub ka2 kb2 -> Just (SizeSubSynth a2 b2 (SSubCast dsc dco ka1 ka2 kb2))
            _ -> Nothing
sizeSubSynthFinite sig cr g wg (I.SubRefl a) =
    checkFiniteKind sig cr g wg a kType >>=? \ka ->
        Just (SizeSubSynth (I.forgetTy a) (I.forgetTy a) (SSubRefl ka))
sizeSubSynthFinite sig cr g wg (I.SubTrans s1 s2) =
    bindMaybeDep2 (sizeSubSynthFinite sig cr g wg s1) (sizeSubSynthFinite sig cr g wg s2) $ \(SizeSubSynth a b d1) (SizeSubSynth b' c d2) ->
        eqTy b b' >>=? \Refl -> Just (SizeSubSynth a c (SSubTrans d1 d2))
sizeSubSynthFinite sig cr g wg (I.SubFun tm mf mp s1 s2) =
    checkFiniteKind sig cr g wg mf (kVal TMatchability) >>=? \km ->
        checkFiniteKind sig cr g wg mp (kVal TMultiplicity) >>=? \kmp ->
            sizeSubSynthFinite sig cr g wg s1 >>=? \(SizeSubSynth a2 a1 d1) ->
                sizeSubEndKind sig g wg (I.forgetSizeSub s1) d1 RightEnd >>=? \ka1 ->
                    sizeSubEndKind sig g wg (I.forgetSizeSub s1) d1 LeftEnd >>=? \ka2 ->
                        sizeSubSynthFinite sig cr g wg s2 >>=? \(SizeSubSynth b1 b2 d2) ->
                            sizeSubEndKind sig g wg (I.forgetSizeSub s2) d2 LeftEnd >>=? \kb1 ->
                                sizeSubEndKind sig g wg (I.forgetSizeSub s2) d2 RightEnd >>=? \kb2 ->
                                    Just (SizeSubSynth (TArr tm (I.forgetTy mf) (I.forgetTy mp) typeHeadLifted typeHeadLifted a1 b1) (TArr tm (I.forgetTy mf) (I.forgetTy mp) typeHeadLifted typeHeadLifted a2 b2) (SSubFun km kmp ka1 ka2 kb1 kb2 d1 d2))
sizeSubSynthFinite sig cr g wg (I.SubDelay s i k f h le pw) =
    checkFiniteKind sig cr g wg i (sizeSortKind s) >>=? \ki ->
        checkFiniteKind sig cr g wg k (sizeSortKind s) >>=? \kk ->
            synthFiniteKind sig cr g wg f >>=? \case
                SynthKind (KFun mf1 (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TSize) (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))) kf ->
                    hasKindWfKind sig lookupEntry (knownSignature cr) g (I.forgetTy f) (KFun mf1 (kVal TSize) kType) wg kf >>=? \case
                        WfKFun kmf1 _ _ _ ->
                            synthFiniteKind sig cr g wg h >>=? \case
                                SynthKind (KFun mf2 (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TSize) (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))) kh ->
                                    hasKindWfKind sig lookupEntry (knownSignature cr) g (I.forgetTy h) (KFun mf2 (kVal TSize) kType) wg kh >>=? \case
                                        WfKFun kmf2 _ _ _ ->
                                            sizeOrdSynthFinite sig cr g wg le >>=? \(SizeOrdSynth ple dle) ->
                                                eqTy ple (TSizeLe s (I.forgetTy k) (I.forgetTy i)) >>=? \Refl ->
                                                    let g1 = EType (kVal TSize) : g
                                                        wg1 = ExtendCtx (TypeEntry (wfKTyLifted KSize)) wg
                                                        ltPred = TSizeLt s (TVar Zero) (shiftTy Zero (I.forgetTy k))
                                                        klt :: HasKind sig (EType (KVal TSize) : g) (TSizeLt s (TVar Zero) (shiftTy Zero (I.forgetTy k))) KZeroBitConstraint
                                                        klt = case s of
                                                            SortSize -> KSizeLt (KVarT EHere (WKHeadVal (liftedResult KSize))) (kindWk sig Zero g (I.forgetTy k) InsZ kk)
                                                            SortExtSize -> KSizeLt (KVarT EHere (WKHeadVal (liftedResult KSize))) (kindWk sig Zero g (I.forgetTy k) InsZ kk)
                                                        g2 = ESizeOrd ltPred : g1
                                                        wg2 = ExtendCtx (SizeOrdEntry ISOPLt klt) wg1
                                                     in sizeSubSynthFinite sig cr g2 wg2 pw >>=? \(SizeSubSynth a b dpw) ->
                                                            eqTy a (TApp (shiftTy Zero (shiftTy Zero (I.forgetTy f))) (TVar (Succ Zero))) >>=? \Refl ->
                                                                eqTy b (TApp (shiftTy Zero (shiftTy Zero (I.forgetTy h))) (TVar (Succ Zero))) >>=? \Refl ->
                                                                    Just (SizeSubSynth (TDelayed s mf1 (I.forgetTy i) (I.forgetTy f)) (TDelayed s mf2 (I.forgetTy k) (I.forgetTy h)) (SSubDelay kmf1 kmf2 ki kk kf kh dle dpw))
                                _ -> Nothing
                _ -> Nothing
sizeSubSynthFinite sig cr g wg (I.SubCov s d pre post i j ev) =
    let preR = I.forgetTys pre
        postR = I.forgetTys post
        iR = I.forgetTy i
        jR = I.forgetTy j
     in lookupAt sig d >>=? \case
            Found (MkDecl ks cs) ld ->
                lookupAt ks (lenTys preR) >>=? \(Found k lk) ->
                    eqKind k (sizeSortKind s) >>=? \Refl ->
                        isTrue (sameLenKinds ks (appendTys preR (iR : postR))) Refl >>=? \sl ->
                            checkFiniteKind sig cr g wg i (sizeSortKind s) >>=? \ki ->
                                checkFiniteKind sig cr g wg j (sizeSortKind s) >>=? \kj ->
                                    checkConAppSplitFinite sig cr g wg d pre iR post (\dom -> eqKind (sizeSortKind s) dom >>=? \Refl -> Just ki) >>=? \ka1 ->
                                        checkConAppSplitFinite sig cr g wg d pre jR post (\dom -> eqKind (sizeSortKind s) dom >>=? \Refl -> Just kj) >>=? \ka2 ->
                                            polarConsDec (lenDecls sig) sig (lenTys postR) s VarCov cs >>=? \pcons ->
                                                sizeOrdSynthFinite sig cr g wg ev >>=? \(SizeOrdSynth p dev) ->
                                                    eqTy p (TSizeLe s iR jR) >>=? \Refl ->
                                                        Just (SizeSubSynth (tConApp d (appendTys preR (iR : postR))) (tConApp d (appendTys preR (jR : postR))) (SSubCov ld lk sl ka1 ka2 ki kj pcons dev))
            _ -> Nothing
sizeSubSynthFinite sig cr g wg (I.SubContra s d pre post i j ev) =
    let preR = I.forgetTys pre
        postR = I.forgetTys post
        iR = I.forgetTy i
        jR = I.forgetTy j
     in lookupAt sig d >>=? \case
            Found (MkCoDecl ks cs) ld ->
                lookupAt ks (lenTys preR) >>=? \(Found k lk) ->
                    eqKind k (sizeSortKind s) >>=? \Refl ->
                        isTrue (sameLenKinds ks (appendTys preR (iR : postR))) Refl >>=? \sl ->
                            checkFiniteKind sig cr g wg i (sizeSortKind s) >>=? \ki ->
                                checkFiniteKind sig cr g wg j (sizeSortKind s) >>=? \kj ->
                                    checkConAppSplitFinite sig cr g wg d pre iR post (\dom -> eqKind (sizeSortKind s) dom >>=? \Refl -> Just ki) >>=? \ka1 ->
                                        checkConAppSplitFinite sig cr g wg d pre jR post (\dom -> eqKind (sizeSortKind s) dom >>=? \Refl -> Just kj) >>=? \ka2 ->
                                            polarConsDec (lenDecls sig) sig (lenTys postR) s VarContra cs >>=? \pcons ->
                                                sizeOrdSynthFinite sig cr g wg ev >>=? \(SizeOrdSynth p dev) ->
                                                    eqTy p (TSizeLe s jR iR) >>=? \Refl ->
                                                        Just (SizeSubSynth (tConApp d (appendTys preR (iR : postR))) (tConApp d (appendTys preR (jR : postR))) (SSubContra ld lk sl ka1 ka2 ki kj pcons dev))
            _ -> Nothing

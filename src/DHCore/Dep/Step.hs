{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Call-by-name reduction of the second kernel, with values, endpoint
uniqueness, target recovery, and determinism in arbitrary contexts.

The mutually recursive GADTs ('Step', 'Value', 'CastRValue',
'PrimFieldReduction', 'PackedWitness') live in "DHCore.Dep.Typing" and are
re-exported here. See Note [Reduction with expressions in types].
-}
module DHCore.Dep.Step (
    SameKindTag (..),
    sameKindTagDec (..),
    shiftSameKindTag (..),
    substSameKindTag (..),
    PackedWitness (..),
    witnessOfPack (..),
    pushedParts (..),
    Value (..),
    LamValue (..),
    DelayValue (..),
    FunSubMult (..),
    funSubMultAtom (..),
    CastRValue (..),
    PrimFieldReduction (..),
    slotsPushTy (..),
    conPushTy (..),
    kpushParams (..),
    kpushCoNom (..),
    kpushCoRep (..),
    kpushNextEq (..),
    kpushXs (..),
    kpushKos (..),
    kpushEs (..),
    pushXsR (..),
    pushKosR (..),
    pushEsR (..),
    pushXsOrdR (..),
    pushKosOrdR (..),
    pushEsOrdR (..),
    applyEvidence (..),
    applySlots (..),
    applyOrd (..),
    Step (..),
    Star (..),
    StepsTo,
    Eq2 (..),
    funViewUnique (..),
    funViewMultUnique (..),
    CtxAgree (..),
    ctxAgreeSym,
    ctxAgreeRel,
    ctxAgreeLookup,
    kindUniqueAgree,
    kindUnique (..),
    tyUniqueAgree,
    tyUnique (..),
    kcoUniqueAgree,
    kcoUnique (..),
    coUniqueAgree,
    coUnique (..),
    coArgsUniqueAgree,
    coArgsUnique (..),
    rcoUniqueAgree,
    rcoUnique (..),
    rcoListUniqueAgree,
    rcoListUnique (..),
    rcoArgsUniqueAgree,
    rcoArgsUnique (..),
    subMultUniqueAgree,
    subMultUnique (..),
    sizeOrdUniqueAgree,
    sizeOrdUnique (..),
    sizeSubUniqueAgree,
    sizeSubUnique (..),
    valueNoStepAgree,
    valueNoStep (..),
    stepUniqueAgree,
    stepUnique (..),
    fieldTarget (..),
    stepTarget (..),
) where

import DHCore.Dep.Context (Is (..), coEnds, isConSpineVal, lookupEntryUnique, rcoEnds)
import DHCore.Dep.Ends
import DHCore.Dep.Fresh (neqIrrefl)
import DHCore.Dep.Lemmas (substShiftTy)
import DHCore.Dep.Prim.IntAdd (addMachineInt (..))
import DHCore.Dep.Prim.Ops (evalPrimOp1Lit (..), evalPrimOp2Lit (..))
import DHCore.Dep.PrimCase (branchAt (..), findLit (..))
import DHCore.Dep.Retained (FunView (..), mkRetFun (..))
import DHCore.Dep.Sig
import DHCore.Dep.StrictFields
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Star (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Reduction with expressions in types]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The reduction is call by name, as in Pico (Eisenberg's thesis, section
5.7, Figure 5.7). A beta step, a @let@ and a @fix@ substitute the argument
with 'termRepl': its 'reflect' at type positions, because any variable of
an index datatype type can occur in a type.

The step judgment @Step sig g e e'@ is indexed by the typing context @g@,
matching Pico. Every rule that inspects the target of a cast ('SPush',
'SCastCon', 'SPushRCon', 'CRVNew', 'CRVCast', 'SPushRTApp', 'SPushRTAppK',
'SPushRTAppArr', 'SLitCaseCast', 'FieldDropsCast') carries a coercion
typing premise ('CoHas' or 'RCoHas') in @g@, and package-cast push steps
carry 'SameKindTag'. Endpoint uniqueness ('coUnique', 'rcoUnique') holds
unconditionally in every context @g@, so determinism ('stepUnique'),
value-step disjointness ('valueNoStep'), and preservation ('preserveOpen',
Theorem C.46) all hold in every context without a coercion-free assumption.

A cast does not step to its body in general, because a coercion that
contains 'CoStep' relates two different types. The nominal cast steps are:

  * 'SCastCong': the body steps;
  * 'SCastLam': the body is a lambda value. The nominal cast downgrades to
    a representational cast via 'RCoSub', which is a value ('CRVLam') and
    reuses the representational lambda-push rules on elimination;
  * 'SCastPack': the payload of a package is a value. The nominal cast
    becomes a representational cast on the whole package;
  * 'SCastCon': the body is a constructor and the coercion target is a
    spine headed by 'TCast', 'TFam', or 'THidden' ('IsCastSpine'). The
    nominal cast downgrades to a representational cast via 'RCoSub'
    ('CRVCast');
  * 'SCastNomR': the body is a representational-cast value. The nominal
    cast collapses into the representational cast via 'RCoSub';
  * 'SPush': the body is a constructor and the coercion target is a
    datatype spine ('IsConSpine'). The cast moves into the fields,
    dependent existentials, and equation coercions via Pico's
    @build_kpush_co@ ('kpushParams', 'kpushXs', 'kpushKos', 'kpushEs'), as
    in the rule @S_KPush@ of Pico (section 5.9). See Note [The push into a
    GADT constructor].

Representational casts ('ECastR') keep a value on lambdas ('CRVLam'), on
constructors whose target type is a different type constructor (a newtype,
'CRVNew'), on constructors whose target type is an opaque cast/family spine
('CRVCast'), and on packages whose payload is a value ('CRVPack').
Nested representational casts compose ('SCastRTrans'), a cast of a
constructor targeting the same datatype pushes into its slots
('SPushRCon'), and elimination of a cast lambda pushes the cast through
the application ('SPushRApp', 'SPushRAppR', 'SPushRTApp', 'SPushRTAppK',
'SPushRTAppArr', 'SPushRCoApp', 'SPushRCoAppR').

A match on a cast scrutinee steps the scrutinee first, so the push rule
also covers @S_KPush@ for matches. A retained match keeps the index of its
alternatives and extends its coercion with 'CoStep' when its scrutinee
steps ('SCaseRScrut'); see Note [Retained matches] in "DHCore.Dep.Typing".
-}

{- Note [Repeated fields at an observed witness]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
An ordinary case demands one occurrence of the package. At a package
value its actual witness can instantiate all the case alternatives.
A cast package supplies its witness at the target binder kind.

EObservedField retains the original package as the starting expression
for each captured payload. Its typing derivation records a trace from
the current occurrence to the known terminal package. Every step
advances that occurrence alone. At a value, determinism identifies
the terminal package and its witness. The field can then be released
at the instantiated schema. See DHCore.Dep.Trace.
-}

{- Note [The push into a GADT constructor]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A nominal cast @co : TCon d ts ~ TCon d ts'@ of a constructor @ECon d j ts
(slotOrder slots) xs kos es@ moves into the constructor using Pico's
@build_kpush_co@ and @cast_kpush_arg@ (Eisenberg's thesis, section 5.9,
Figure 5.14). 'conPushTy' builds the closed telescope type of constructor
@j@ over universal parameters @ks@ and slots @slots@, seeded as
@CoRefl (substParams [] (conPushTy ks slots))@ so shifts and substitutions
preserve it unconditionally. 'kpushParams' instantiates each universal
parameter @i@ with @CoNth i co@. Then 'kpushXs', 'kpushKos', and 'kpushEs'
walk @slots@ left to right, projecting domain coercions ('CoKindDom',
'KCoAllDom', 'CoCoArrL', 'CoCoArrR', 'CoDom', 'CoPiDom') and advancing the coercion with
'CoInst', 'CoInstR', 'CoCoInst', 'CoCod', 'CoGRefl', and 'CoGReflFun'.

A representational cast @rco : TCon d ts ~R TCon d ts'@ pushes through
'pushXsOrdR', 'pushKosOrdR', and 'pushEsOrdR': dependent existentials and
equation coercions use nominal 'CoFieldR' (sound because existential kinds
and equation slots demand 'RNom') and fields use representational 'ECastR'
with 'RCoField'.
-}

-- | Pair of propositional equalities.
type Eq2 :: a -> a -> b -> b -> Type
data Eq2 x y u v where
    Eq2 :: x :~: y -> u :~: v -> Eq2 x y u v

-- | A function-type view determines the domain and body uniquely.
funViewUnique :: FunView t tm1 mp1 a1 b1 -> FunView t tm2 mp2 a2 b2 -> Eq2 a1 a2 b1 b2
funViewUnique OrdinaryFun OrdinaryFun = Eq2 Refl Refl
funViewUnique RetainedFun RetainedFun = Eq2 Refl Refl

-- | A function-type view determines the multiplicity uniquely.
funViewMultUnique :: FunView t tm1 mp1 a1 b1 -> FunView t tm2 mp2 a2 b2 -> mp1 :~: mp2
funViewMultUnique OrdinaryFun OrdinaryFun = Refl
funViewMultUnique RetainedFun RetainedFun = Refl

{- Note [Cross-context determinism via CtxAgree]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'CtxAgree g1 g2' is a first-order structural proof that @g1@ and @g2@ assign
equal entries at every shared variable index. Endpoint uniqueness
('kcoUniqueAgree', 'coUniqueAgree', 'rcoUniqueAgree'), value-step disjointness
('valueNoStepAgree'), and step determinism ('stepUniqueAgree') hold across any
pair of agreeing contexts. Same-context 'stepUnique' instantiates
'stepUniqueAgree' at 'CtxAgreeRefl', while "DHCore.Dep.Indexed.Reduce.Lift"
compares a bottom-weakened step directly against the unweakened step without a
separate unshifted bottom-append weakening pass.
-}

-- | Structural proof that @g1@ and @g2@ assign equal entries at every shared variable index.
type CtxAgree :: List Entry -> List Entry -> Type
data CtxAgree g1 g2 where
    CtxAgreeRefl :: CtxAgree g g
    CtxAgreeNilL :: CtxAgree [] g2
    CtxAgreeNilR :: CtxAgree g1 []
    CtxAgreeCons :: CtxAgree g1 g2 -> CtxAgree (en : g1) (en : g2)

-- | Symmetry of 'CtxAgree'.
ctxAgreeSym :: CtxAgree g1 g2 -> CtxAgree g2 g1
ctxAgreeSym CtxAgreeRefl = CtxAgreeRefl
ctxAgreeSym CtxAgreeNilL = CtxAgreeNilR
ctxAgreeSym CtxAgreeNilR = CtxAgreeNilL
ctxAgreeSym (CtxAgreeCons ag) = CtxAgreeCons (ctxAgreeSym ag)

-- | Relevance lifting preserves context agreement.
ctxAgreeRel :: CtxAgree g1 g2 -> CtxAgree (relCtx g1) (relCtx g2)
ctxAgreeRel CtxAgreeRefl = CtxAgreeRefl
ctxAgreeRel CtxAgreeNilL = CtxAgreeNilL
ctxAgreeRel CtxAgreeNilR = CtxAgreeNilR
ctxAgreeRel (CtxAgreeCons ag) = CtxAgreeCons (ctxAgreeRel ag)

-- | Agreeing contexts assign equal entries at any shared variable index.
ctxAgreeLookup :: CtxAgree g1 g2 -> LookupEntry g1 x en1 -> LookupEntry g2 x en2 -> en1 :~: en2
ctxAgreeLookup CtxAgreeRefl l1 l2 = lookupEntryUnique l1 l2
ctxAgreeLookup CtxAgreeNilL l1 _ = case l1 of {}
ctxAgreeLookup CtxAgreeNilR _ l2 = case l2 of {}
ctxAgreeLookup (CtxAgreeCons _) EHere EHere = Refl
ctxAgreeLookup (CtxAgreeCons ag) (EThere l1) (EThere l2) = case ctxAgreeLookup ag l1 l2 of Refl -> Refl

-- | Injectivity of 'shiftTy'.
shiftTyInj :: foreach (c :: Nat) (t1 :: Ty) (t2 :: Ty) -> shiftTy c t1 :~: shiftTy c t2 -> t1 :~: t2
shiftTyInj c t1 t2 eq =
    case substShiftTy c (coerRepl (CoRefl unitBody)) t1 of
        Refl -> case substShiftTy c (coerRepl (CoRefl unitBody)) t2 of
            Refl -> case eq of Refl -> Refl

-- | 'PackedWitness' determines the witness type uniquely from the package syntax.
packedWitnessUnique :: PackedWitness sig g1 t schema w1 -> PackedWitness sig g2 t schema w2 -> w1 :~: w2
packedWitnessUnique (BareWitness _) (BareWitness _) = Refl
packedWitnessUnique (CastWitness _ _) (CastWitness _ _) = Refl

-- | Kinding is unique across agreeing contexts.
kindUniqueAgree :: CtxAgree g1 g2 -> HasKind sig g1 t k1 -> HasKind sig g2 t k2 -> k1 :~: k2
kindUniqueAgree ag left right =
    kindUniqueWith
        (\l r -> kindUniqueAgree ag l r)
        (\l r -> kindUniqueAgree (ctxAgreeRel ag) l r)
        (\l r -> tyUniqueAgree (ctxAgreeRel ag) l r)
        (\l r -> kcoUniqueAgree ag l r)
        ag
        left
        right

{- Note [Kinding comparisons]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Use the same cases for one context and for agreeing contexts. Compare
the premises of KCast in the current contexts. Use relCtx to compare
the relevant kind and typing premises of variables, KHidden and KTm.
FixedKind specifies the result for each fixed syntax head. In these
cases inspect the other derivation once and leave its premises lazy.
-}

-- | Compare kinding derivations with the given uniqueness proofs.
kindUniqueWith ::
    (forall t k1 k2. HasKind sig g1 t k1 -> HasKind sig g2 t k2 -> k1 :~: k2) ->
    (forall t k1 k2. HasKind sig (relCtx g1) t k1 -> HasKind sig (relCtx g2) t k2 -> k1 :~: k2) ->
    (forall m1 e a1 m2 a2. HasTypeM m1 sig (relCtx g1) e a1 -> HasTypeM m2 sig (relCtx g2) e a2 -> a1 :~: a2) ->
    (forall kco k1 k2 j1 j2. KCoHas sig g1 kco k1 k2 -> KCoHas sig g2 kco j1 j2 -> Eq2 k1 j1 k2 j2) ->
    CtxAgree g1 g2 ->
    HasKind sig g1 t k1 ->
    HasKind sig g2 t k2 ->
    k1 :~: k2
kindUniqueWith _ kindCompare _ _ ag left@KVarT{} right = kindVarCompare kindCompare ag left right
kindUniqueWith _ kindCompare _ _ ag left@KVarTR{} right = kindVarCompare kindCompare ag left right
kindUniqueWith _ kindCompare _ _ ag left@KVarR{} right = kindVarCompare kindCompare ag left right
kindUniqueWith _ kindCompare _ _ ag left@KVarO{} right = kindVarCompare kindCompare ag left right
kindUniqueWith _ _ tyCompare _ _ left@KHidden{} right = kindHiddenCompare tyCompare left right
kindUniqueWith _ _ _ _ _ left@KFamily{} right = kindFamilyCompare left right
kindUniqueWith _ _ _ _ _ left@KIdxFamily{} right = kindFamilyCompare left right
kindUniqueWith _ _ _ _ _ left@KCon{} right = kindConCompare left right
kindUniqueWith kindCompare _ _ _ _ left@KApp{} right = kindAppCompare kindCompare left right
kindUniqueWith kindCompare _ _ _ _ left@KCApp{} right = kindCAppCompare kindCompare left right
kindUniqueWith _ _ _ kcoCompare _ left@KCast{} right = kindCastCompare kcoCompare left right
kindUniqueWith _ kindCompare tyCompare _ _ left@KTm{} right = kindTmCompare kindCompare tyCompare left right
kindUniqueWith _ _ _ _ _ KTypeHead{} right = fixedKindRightCompare Refl right
kindUniqueWith _ _ _ _ _ KLevity{} right = fixedKindRightCompare Refl right
kindUniqueWith _ _ _ _ _ KLevVal{} right = fixedKindRightCompare Refl right
kindUniqueWith _ _ _ _ _ KRuntimeRep{} right = fixedKindRightCompare Refl right
kindUniqueWith _ _ _ _ _ KRepBoxed{} right = fixedKindRightCompare Refl right
kindUniqueWith _ _ _ _ _ KRepScalar{} right = fixedKindRightCompare Refl right
kindUniqueWith _ _ _ _ _ KRepTuple{} right = fixedKindRightCompare Refl right
kindUniqueWith _ _ _ _ _ KRepSum{} right = fixedKindRightCompare Refl right
kindUniqueWith _ _ _ _ _ KStatePrim{} right = fixedKindRightCompare Refl right
kindUniqueWith _ _ _ _ _ KUTuple{} right = fixedKindRightCompare Refl right
kindUniqueWith _ _ _ _ _ KUSum{} right = fixedKindRightCompare Refl right
kindUniqueWith _ _ _ _ _ KPrim{} right = fixedKindRightCompare Refl right
kindUniqueWith _ _ _ _ _ KArr{} right = fixedKindRightCompare Refl right
kindUniqueWith _ _ _ _ _ KSolo{} right = fixedKindRightCompare Refl right
kindUniqueWith _ _ _ _ _ KMatchability{} right = fixedKindRightCompare Refl right
kindUniqueWith _ _ _ _ _ KMultiplicity{} right = fixedKindRightCompare Refl right
kindUniqueWith _ _ _ _ _ KMultOne{} right = fixedKindRightCompare Refl right
kindUniqueWith _ _ _ _ _ KMultMany{} right = fixedKindRightCompare Refl right
kindUniqueWith _ _ _ _ _ KMultMul{} right = fixedKindRightCompare Refl right
kindUniqueWith _ _ _ _ _ KSize{} right = fixedKindRightCompare Refl right
kindUniqueWith _ _ _ _ _ KExtSize{} right = fixedKindRightCompare Refl right
kindUniqueWith _ _ _ _ _ KSize0{} right = fixedKindRightCompare Refl right
kindUniqueWith _ _ _ _ _ KSizeUp{} right = fixedKindRightCompare Refl right
kindUniqueWith _ _ _ _ _ KSizeMax{} right = fixedKindRightCompare Refl right
kindUniqueWith _ _ _ _ _ KSizeFin{} right = fixedKindRightCompare Refl right
kindUniqueWith _ _ _ _ _ KSizeInfty{} right = fixedKindRightCompare Refl right
kindUniqueWith _ _ _ _ _ KSizeLt{} right = fixedKindRightCompare Refl right
kindUniqueWith _ _ _ _ _ KSizeLe{} right = fixedKindRightCompare Refl right
kindUniqueWith _ _ _ _ _ KSizeSub{} right = fixedKindRightCompare Refl right
kindUniqueWith _ _ _ _ _ KDelayed{} right = fixedKindRightCompare Refl right
kindUniqueWith _ _ _ _ _ KSizeArr{} right = fixedKindRightCompare Refl right
kindUniqueWith _ _ _ _ _ KAll{} right = fixedKindRightCompare Refl right
kindUniqueWith _ _ _ _ _ KExists{} right = fixedKindRightCompare Refl right
kindUniqueWith _ _ _ _ _ KPi{} right = fixedKindRightCompare Refl right
kindUniqueWith _ _ _ _ _ KCoArr{} right = fixedKindRightCompare Refl right
kindUniqueWith _ _ _ _ _ KCoArrR{} right = fixedKindRightCompare Refl right
kindUniqueWith _ _ _ _ _ KPro{} right = fixedKindRightCompare Refl right
{-# NOINLINE kindUniqueWith #-}

-- | The kind fixed by a syntax head without inspecting its premises.
type family FixedKind (t :: Ty) :: Maybe Kind where
    FixedKind (TTypeHead _ _) = Just (KTy KClassSort TSort)
    FixedKind TLevity = Just (KType)
    FixedKind (TLevVal _) = Just (KVal TLevity)
    FixedKind TRuntimeRep = Just (KType)
    FixedKind (TRepBoxed _) = Just (KVal TRuntimeRep)
    FixedKind (TRepScalar _) = Just (KVal TRuntimeRep)
    FixedKind (TRepTuple _) = Just (KVal TRuntimeRep)
    FixedKind (TRepSum _) = Just (KVal TRuntimeRep)
    FixedKind (TStatePrim _) = Just (KTypeRep (TRepTuple []))
    FixedKind (TUnboxedTuple rs _) = Just (KTypeRep (TRepTuple rs))
    FixedKind (TUnboxedSum rs _) = Just (KTypeRep (TRepSum rs))
    FixedKind (TPrim p) = Just (KTypeRep (primRepTy p))
    FixedKind (TSolo _) = Just (KSoloRep)
    FixedKind TMatchability = Just (KType)
    FixedKind TMultiplicity = Just (KType)
    FixedKind TMultOne = Just (KVal TMultiplicity)
    FixedKind TMultMany = Just (KVal TMultiplicity)
    FixedKind (TMultMul _ _) = Just (KVal TMultiplicity)
    FixedKind TSize = Just (KType)
    FixedKind TExtSize = Just (KType)
    FixedKind TSize0 = Just (KVal TSize)
    FixedKind (TSizeUp _) = Just (KVal TSize)
    FixedKind (TSizeMax _ _) = Just (KVal TSize)
    FixedKind (TSizeFin _) = Just (KVal TExtSize)
    FixedKind TSizeInfty = Just (KVal TExtSize)
    FixedKind (TSizeLt _ _ _) = Just (KZeroBitConstraint)
    FixedKind (TSizeLe _ _ _) = Just (KZeroBitConstraint)
    FixedKind (TSizeSub _ _) = Just (KZeroBitConstraint)
    FixedKind (TDelayed _ _ _ _) = Just (KType)
    FixedKind (TSizeArr _ _) = Just (KType)
    FixedKind (TArr _ _ _ _ _ _ _) = Just (KType)
    FixedKind (TAll _ _ _ _) = Just (KType)
    FixedKind (TExists _ _ _) = Just (KType)
    FixedKind (TPi _ _ _ _ _) = Just (KType)
    FixedKind (TCoArr _ _ _ _ _) = Just (KType)
    FixedKind (TCoArrR _ _ _) = Just (KType)
    FixedKind (TPro d _ ts _) = Just (KVal (tConApp d ts))
    FixedKind _ = Nothing

-- | Evidence that the fixed result agrees with the derivation.
data KindFromSyntax (k :: Kind) (fixed :: Maybe Kind) where
    KnownSyntaxKind :: KindFromSyntax k (Just k)
    UnknownSyntaxKind :: KindFromSyntax k Nothing

-- | Invert only the witness head. Keep its fields lazy.
fixedKindOfCompare :: HasKind sig g t k -> KindFromSyntax k (FixedKind t)
fixedKindOfCompare KVarT{} = UnknownSyntaxKind
fixedKindOfCompare KVarTR{} = UnknownSyntaxKind
fixedKindOfCompare KVarR{} = UnknownSyntaxKind
fixedKindOfCompare KVarO{} = UnknownSyntaxKind
fixedKindOfCompare KHidden{} = UnknownSyntaxKind
fixedKindOfCompare KFamily{} = UnknownSyntaxKind
fixedKindOfCompare KIdxFamily{} = UnknownSyntaxKind
fixedKindOfCompare KTypeHead{} = KnownSyntaxKind
fixedKindOfCompare KLevity{} = KnownSyntaxKind
fixedKindOfCompare KLevVal{} = KnownSyntaxKind
fixedKindOfCompare KRuntimeRep{} = KnownSyntaxKind
fixedKindOfCompare KRepBoxed{} = KnownSyntaxKind
fixedKindOfCompare KRepScalar{} = KnownSyntaxKind
fixedKindOfCompare KRepTuple{} = KnownSyntaxKind
fixedKindOfCompare KRepSum{} = KnownSyntaxKind
fixedKindOfCompare KStatePrim{} = KnownSyntaxKind
fixedKindOfCompare KUTuple{} = KnownSyntaxKind
fixedKindOfCompare KUSum{} = KnownSyntaxKind
fixedKindOfCompare KPrim{} = KnownSyntaxKind
fixedKindOfCompare KSolo{} = KnownSyntaxKind
fixedKindOfCompare KMatchability{} = KnownSyntaxKind
fixedKindOfCompare KMultiplicity{} = KnownSyntaxKind
fixedKindOfCompare KMultOne{} = KnownSyntaxKind
fixedKindOfCompare KMultMany{} = KnownSyntaxKind
fixedKindOfCompare KMultMul{} = KnownSyntaxKind
fixedKindOfCompare KSize{} = KnownSyntaxKind
fixedKindOfCompare KExtSize{} = KnownSyntaxKind
fixedKindOfCompare KSize0{} = KnownSyntaxKind
fixedKindOfCompare KSizeUp{} = KnownSyntaxKind
fixedKindOfCompare KSizeMax{} = KnownSyntaxKind
fixedKindOfCompare KSizeFin{} = KnownSyntaxKind
fixedKindOfCompare KSizeInfty{} = KnownSyntaxKind
fixedKindOfCompare KSizeLt{} = KnownSyntaxKind
fixedKindOfCompare KSizeLe{} = KnownSyntaxKind
fixedKindOfCompare KSizeSub{} = KnownSyntaxKind
fixedKindOfCompare KDelayed{} = KnownSyntaxKind
fixedKindOfCompare KSizeArr{} = KnownSyntaxKind
fixedKindOfCompare KArr{} = KnownSyntaxKind
fixedKindOfCompare KAll{} = KnownSyntaxKind
fixedKindOfCompare KExists{} = KnownSyntaxKind
fixedKindOfCompare KPi{} = KnownSyntaxKind
fixedKindOfCompare KCoArr{} = KnownSyntaxKind
fixedKindOfCompare KCoArrR{} = KnownSyntaxKind
fixedKindOfCompare KCon{} = UnknownSyntaxKind
fixedKindOfCompare KApp{} = UnknownSyntaxKind
fixedKindOfCompare KCApp{} = UnknownSyntaxKind
fixedKindOfCompare KCast{} = UnknownSyntaxKind
fixedKindOfCompare KPro{} = KnownSyntaxKind
fixedKindOfCompare KTm{} = UnknownSyntaxKind
{-# NOINLINE fixedKindOfCompare #-}

-- | Compare the kind of a derivation with the fixed kind of its syntax.
fixedKindRightCompare :: FixedKind t :~: Just k1 -> HasKind sig g t k2 -> k1 :~: k2
fixedKindRightCompare Refl right = case fixedKindOfCompare right of
    KnownSyntaxKind -> Refl
{-# NOINLINE fixedKindRightCompare #-}

-- | Compare kinding derivations at the TVar index.
kindVarCompare ::
    (forall t k1 k2. HasKind sig (relCtx g1) t k1 -> HasKind sig (relCtx g2) t k2 -> k1 :~: k2) ->
    CtxAgree g1 g2 ->
    HasKind sig g1 (TVar x) k1 ->
    HasKind sig g2 (TVar x) k2 ->
    k1 :~: k2
kindVarCompare kindCompare ag (KVarT l1 _) right = case right of
    KVarT l2 _ -> case ctxAgreeLookup ag l1 l2 of Refl -> Refl
    KVarTR l2 _ -> case ctxAgreeLookup ag l1 l2 of {}
    KVarR l2 _ -> case ctxAgreeLookup ag l1 l2 of {}
    KVarO l2 _ -> case ctxAgreeLookup ag l1 l2 of {}
kindVarCompare kindCompare ag (KVarTR l1 leftRuntime) right = case right of
    KVarT l2 _ -> case ctxAgreeLookup ag l1 l2 of {}
    KVarTR l2 rightRuntime -> case leftRuntime of
        RuntimeType _ ha1 -> case rightRuntime of
            RuntimeType _ ha2 -> case ctxAgreeLookup ag l1 l2 of
                Refl -> case kindCompare ha1 ha2 of Refl -> Refl
    KVarR l2 _ -> case leftRuntime of
        RuntimeType _ _ -> case ctxAgreeLookup ag l1 l2 of {}
    KVarO l2 _ -> case leftRuntime of
        RuntimeType _ _ -> case ctxAgreeLookup ag l1 l2 of {}
kindVarCompare kindCompare ag (KVarR l1 leftRuntime) right = case right of
    KVarT l2 _ -> case ctxAgreeLookup ag l1 l2 of {}
    KVarTR l2 _ -> case ctxAgreeLookup ag l1 l2 of {}
    KVarR l2 rightRuntime -> case leftRuntime of
        RuntimeType _ ha1 -> case rightRuntime of
            RuntimeType _ ha2 -> case ctxAgreeLookup ag l1 l2 of
                Refl -> case kindCompare ha1 ha2 of Refl -> Refl
    KVarO l2 _ -> case leftRuntime of
        RuntimeType _ _ -> case ctxAgreeLookup ag l1 l2 of {}
kindVarCompare kindCompare ag (KVarO l1 leftRuntime) right = case right of
    KVarT l2 _ -> case ctxAgreeLookup ag l1 l2 of {}
    KVarTR l2 _ -> case ctxAgreeLookup ag l1 l2 of {}
    KVarR l2 _ -> case ctxAgreeLookup ag l1 l2 of {}
    KVarO l2 rightRuntime -> case leftRuntime of
        RuntimeType _ ha1 -> case rightRuntime of
            RuntimeType _ ha2 -> case ctxAgreeLookup ag l1 l2 of
                Refl -> case kindCompare ha1 ha2 of Refl -> Refl
{-# NOINLINE kindVarCompare #-}

-- | Compare kinding derivations at the THidden index.
kindHiddenCompare ::
    (forall m1 e a1 m2 a2. HasTypeM m1 sig (relCtx g1) e a1 -> HasTypeM m2 sig (relCtx g2) e a2 -> a1 :~: a2) ->
    HasKind sig g1 (THidden pkg) k1 ->
    HasKind sig g2 (THidden pkg) k2 ->
    k1 :~: k2
kindHiddenCompare tyCompare (KHidden _ d1) (KHidden _ d2) = case tyCompare d1 d2 of Refl -> Refl
{-# NOINLINE kindHiddenCompare #-}

-- | Compare kinding derivations at the TFam index.
kindFamilyCompare ::
    HasKind sig g1 (TFam f args) k1 ->
    HasKind sig g2 (TFam f args) k2 ->
    k1 :~: k2
kindFamilyCompare (KFamily _ _) (KFamily _ _) = Refl
kindFamilyCompare (KIdxFamily l1 _ _) (KIdxFamily l2 _ _) = case lookupUnique l1 l2 of Refl -> Refl
kindFamilyCompare (KFamily l1 _) (KIdxFamily l2 _ _) = case lookupUnique l1 l2 of {}
kindFamilyCompare (KIdxFamily l1 _ _) (KFamily l2 _) = case lookupUnique l1 l2 of {}
{-# NOINLINE kindFamilyCompare #-}

-- | Compare kinding derivations at the TCon index.
kindConCompare ::
    HasKind sig g1 (TCon d) k1 ->
    HasKind sig g2 (TCon d) k2 ->
    k1 :~: k2
kindConCompare (KCon l1) (KCon l2) = case lookupUnique l1 l2 of Refl -> Refl
{-# NOINLINE kindConCompare #-}

-- | Compare kinding derivations at the TApp index.
kindAppCompare ::
    (forall t k1 k2. HasKind sig g1 t k1 -> HasKind sig g2 t k2 -> k1 :~: k2) ->
    HasKind sig g1 (TApp f x) k1 ->
    HasKind sig g2 (TApp f x) k2 ->
    k1 :~: k2
kindAppCompare kindCompare (KApp hf1 _ _) (KApp hf2 _ _) = case kindCompare hf1 hf2 of Refl -> Refl
{-# NOINLINE kindAppCompare #-}

-- | Compare kinding derivations at the TCApp index.
kindCAppCompare ::
    (forall t k1 k2. HasKind sig g1 t k1 -> HasKind sig g2 t k2 -> k1 :~: k2) ->
    HasKind sig g1 (TCApp f c) k1 ->
    HasKind sig g2 (TCApp f c) k2 ->
    k1 :~: k2
kindCAppCompare kindCompare (KCApp hf1 _ _) (KCApp hf2 _ _) = case kindCompare hf1 hf2 of Refl -> Refl
{-# NOINLINE kindCAppCompare #-}

-- | Compare kinding derivations at the TCast index.
kindCastCompare ::
    (forall kco k1 k2 j1 j2. KCoHas sig g1 kco k1 k2 -> KCoHas sig g2 kco j1 j2 -> Eq2 k1 j1 k2 j2) ->
    HasKind sig g1 (TCast t kc) k1 ->
    HasKind sig g2 (TCast t kc) k2 ->
    k1 :~: k2
kindCastCompare kcoCompare (KCast _ _ hk1) (KCast _ _ hk2) = case kcoCompare hk1 hk2 of Eq2 _ Refl -> Refl
{-# NOINLINE kindCastCompare #-}

-- | Compare kinding derivations at the TTm index.
kindTmCompare ::
    (forall t k1 k2. HasKind sig (relCtx g1) t k1 -> HasKind sig (relCtx g2) t k2 -> k1 :~: k2) ->
    (forall m1 e a1 m2 a2. HasTypeM m1 sig (relCtx g1) e a1 -> HasTypeM m2 sig (relCtx g2) e a2 -> a1 :~: a2) ->
    HasKind sig g1 (TTm e) k1 ->
    HasKind sig g2 (TTm e) k2 ->
    k1 :~: k2
kindTmCompare kindCompare tyCompare (KTm d1 (RuntimeType _ ha1) _) (KTm d2 (RuntimeType _ ha2) _) =
    case tyCompare d1 d2 of
        Refl -> case kindCompare ha1 ha2 of Refl -> Refl
{-# NOINLINE kindTmCompare #-}

-- | Typing is unique across agreeing contexts.
tyUniqueAgree :: CtxAgree g1 g2 -> HasTypeM m1 sig g1 e a1 -> HasTypeM m2 sig g2 e a2 -> a1 :~: a2
tyUniqueAgree _ TyIntAdd{} TyIntAdd{} = Refl
tyUniqueAgree _ TyPrimOp1{} TyPrimOp1{} = Refl
tyUniqueAgree _ TyPrimOp2{} TyPrimOp2{} = Refl
tyUniqueAgree _ TyUTuple{} TyUTuple{} = Refl
tyUniqueAgree _ TyCaseUTuple{} TyCaseUTuple{} = Refl
tyUniqueAgree _ TyUSum{} TyUSum{} = Refl
tyUniqueAgree _ TyCaseUSum{} TyCaseUSum{} = Refl
tyUniqueAgree ag (TySolo _ d1) (TySolo _ d2) = case tyUniqueAgree ag d1 d2 of Refl -> Refl
tyUniqueAgree ag (TyCaseSolo _ _ da1 _) (TyCaseSolo _ _ da2 _) = case tyUniqueAgree ag da1 da2 of Refl -> Refl
tyUniqueAgree ag (TyVar l1) (TyVar l2) = case ctxAgreeLookup ag l1 l2 of Refl -> Refl
tyUniqueAgree ag (TyVar l1) (TyVarR l2) = case ctxAgreeLookup ag l1 l2 of {}
tyUniqueAgree ag (TyVar l1) (TyVarTR l2) = case ctxAgreeLookup ag l1 l2 of {}
tyUniqueAgree ag (TyVarR l1) (TyVar l2) = case ctxAgreeLookup ag l1 l2 of {}
tyUniqueAgree ag (TyVarR l1) (TyVarR l2) = case ctxAgreeLookup ag l1 l2 of Refl -> Refl
tyUniqueAgree ag (TyVarR l1) (TyVarTR l2) = case ctxAgreeLookup ag l1 l2 of {}
tyUniqueAgree ag (TyVarTR l1) (TyVar l2) = case ctxAgreeLookup ag l1 l2 of {}
tyUniqueAgree ag (TyVarTR l1) (TyVarR l2) = case ctxAgreeLookup ag l1 l2 of {}
tyUniqueAgree ag (TyVarTR l1) (TyVarTR l2) = case ctxAgreeLookup ag l1 l2 of Refl -> Refl
tyUniqueAgree _ TyMatch TyMatch = Refl
tyUniqueAgree _ TyMultOne TyMultOne = Refl
tyUniqueAgree _ TyMultMany TyMultMany = Refl
tyUniqueAgree _ (TyMultMul _ _) (TyMultMul _ _) = Refl
tyUniqueAgree _ TySize0 TySize0 = Refl
tyUniqueAgree _ (TySizeUp _) (TySizeUp _) = Refl
tyUniqueAgree _ (TySizeMax _ _) (TySizeMax _ _) = Refl
tyUniqueAgree _ (TySizeFin _) (TySizeFin _) = Refl
tyUniqueAgree _ TySizeInfty TySizeInfty = Refl
tyUniqueAgree ag (TySizeOrdLam _ _ (Is r1) _ d1) (TySizeOrdLam _ _ (Is r2) _ d2) =
    case shiftTyInj Zero r1 r2 (tyUniqueAgree (CtxAgreeCons ag) d1 d2) of Refl -> Refl
tyUniqueAgree ag (TySizeSubLam _ _ (Is r1) _ d1) (TySizeSubLam _ _ (Is r2) _ d2) =
    case shiftTyInj Zero r1 r2 (tyUniqueAgree (CtxAgreeCons ag) d1 d2) of Refl -> Refl
tyUniqueAgree ag (TySizeOrdApp df1 _) (TySizeOrdApp df2 _) = case tyUniqueAgree ag df1 df2 of Refl -> Refl
tyUniqueAgree ag (TySizeSubApp df1 _) (TySizeSubApp df2 _) = case tyUniqueAgree ag df1 df2 of Refl -> Refl
tyUniqueAgree ag (TyDelay _ _ kf1 _) (TyDelay _ _ kf2 _) = case kindUniqueAgree ag kf1 kf2 of Refl -> Refl
tyUniqueAgree ag (TyForce dd1 _ _) (TyForce dd2 _ _) = case tyUniqueAgree ag dd1 dd2 of Refl -> Refl
tyUniqueAgree ag (TyCoerceSize _ d1) (TyCoerceSize _ d2) = case sizeSubUniqueAgree ag d1 d2 of Eq2 _ eq -> eq
tyUniqueAgree _ (TyCloseCo _ _) (TyCloseCo _ _) = Refl
tyUniqueAgree _ TyLit TyLit = Refl
tyUniqueAgree ag (TyLam _ _ ka1 d1 _ (RuntimeType _ kb1)) (TyLam _ _ ka2 d2 _ (RuntimeType _ kb2)) =
    case kindUniqueAgree ag ka1 ka2 of
        Refl -> case tyUniqueAgree (CtxAgreeCons ag) d1 d2 of
            Refl -> case kindUniqueAgree ag kb1 kb2 of
                Refl -> Refl
tyUniqueAgree ag (TyLamR _ _ _ d1) (TyLamR _ _ _ d2) = case tyUniqueAgree (CtxAgreeCons ag) d1 d2 of Refl -> Refl
tyUniqueAgree ag (TyApp df1 _) (TyApp df2 _) = case tyUniqueAgree ag df1 df2 of Refl -> Refl
tyUniqueAgree ag (TyApp df1 _) (TyAppR df2 _) = case tyUniqueAgree ag df1 df2 of {}
tyUniqueAgree ag (TyAppR df1 _) (TyApp df2 _) = case tyUniqueAgree ag df1 df2 of {}
tyUniqueAgree ag (TyAppR df1 _) (TyAppR df2 _) = case tyUniqueAgree ag df1 df2 of Refl -> Refl
tyUniqueAgree ag (TyTLam _ _ d1) (TyTLam _ _ d2) = case tyUniqueAgree (CtxAgreeCons ag) d1 d2 of Refl -> Refl
tyUniqueAgree ag (TyTApp de1 _) (TyTApp de2 _) = case tyUniqueAgree ag de1 de2 of Refl -> Refl
tyUniqueAgree ag (TyCoLam _ _ kt1a kt2a _ d1) (TyCoLam _ _ kt1b kt2b _ d2) =
    case kindUniqueAgree ag kt1a kt1b of
        Refl -> case kindUniqueAgree ag kt2a kt2b of
            Refl -> case tyUniqueAgree (CtxAgreeCons ag) d1 d2 of Refl -> Refl
tyUniqueAgree ag (TyCoLamR _ _ _ d1) (TyCoLamR _ _ _ d2) = case tyUniqueAgree (CtxAgreeCons ag) d1 d2 of Refl -> Refl
tyUniqueAgree _ (TyPack _ _ _) (TyPack _ _ _) = Refl
tyUniqueAgree _ (TyUnpack _ _ _ _ _) (TyUnpack _ _ _ _ _) = Refl
tyUniqueAgree _ (TyPrivateField _ _ _ _ _) (TyPrivateField _ _ _ _ _) = Refl
tyUniqueAgree _ (TyObservedCase _ _ _ _ _ _ _ _ _ _) (TyObservedCase _ _ _ _ _ _ _ _ _ _) = Refl
tyUniqueAgree _ (TyObservedField obs1 _ _ _) (TyObservedField obs2 _ _ _) = case packedWitnessUnique obs1 obs2 of Refl -> Refl
tyUniqueAgree _ (TyUnpackNested _ _ _ _ _ _ _ _) (TyUnpackNested _ _ _ _ _ _ _ _) = Refl
tyUniqueAgree _ (TyUnpackCase _ _ _ _ _ _ _ _) (TyUnpackCase _ _ _ _ _ _ _ _) = Refl
tyUniqueAgree ag (TyUnpackPack _ (Is r1) _ db1) (TyUnpackPack _ (Is r2) _ db2) =
    shiftTyInj Zero r1 r2 (shiftTyInj Zero (shiftTy Zero r1) (shiftTy Zero r2) (tyUniqueAgree (CtxAgreeCons (CtxAgreeCons ag)) db1 db2))
tyUniqueAgree ag (TyCoApp df1 _) (TyCoApp df2 _) = case tyUniqueAgree ag df1 df2 of Refl -> Refl
tyUniqueAgree ag (TyCoAppR df1 _) (TyCoAppR df2 _) = case tyUniqueAgree ag df1 df2 of Refl -> Refl
tyUniqueAgree ag (TyCast _ d1 _) (TyCast _ d2 _) = case coUniqueAgree ag d1 d2 of Eq2 _ eq -> eq
tyUniqueAgree ag (TyCastR _ d1 _) (TyCastR _ d2 _) = case rcoUniqueAgree ag d1 d2 of Eq2 _ eq -> eq
tyUniqueAgree ag (TySubMult _ d1) (TySubMult _ d2) = case subMultUniqueAgree ag d1 d2 of Eq2 _ eq -> eq
tyUniqueAgree _ (TyCon _ _ _ _) (TyCon _ _ _ _) = Refl
tyUniqueAgree _ (TyCaseMatch _ _ _ _) (TyCaseMatch _ _ _ _) = Refl
tyUniqueAgree _ (TyCaseLit _ _ _ _ _) (TyCaseLit _ _ _ _ _) = Refl
tyUniqueAgree _ (TyCase _ _ _ _ _ _) (TyCase _ _ _ _ _ _) = Refl
tyUniqueAgree _ (TyCaseR _ _ _ _ _ _ _ _) (TyCaseR _ _ _ _ _ _ _ _) = Refl
tyUniqueAgree ag (TyLet _ _ _ db1 _ _) (TyLet _ _ _ db2 _ _) = case tyUniqueAgree (CtxAgreeCons ag) db1 db2 of Refl -> Refl
tyUniqueAgree _ (TyFix _ _) (TyFix _ _) = Refl
tyUniqueAgree _ (TyAbsurd _ _ _) (TyAbsurd _ _ _) = Refl
tyUniqueAgree _ (TyIdxFamily l1 _ _) (TyIdxFamily l2 _ _) = case lookupUnique l1 l2 of Refl -> Refl
tyUniqueAgree _ (TyIdxFamily _ _ _) (TyRepIndex iri _) = case iri of {}
tyUniqueAgree _ (TyRepIndex iri _) (TyIdxFamily _ _ _) = case iri of {}
tyUniqueAgree ag (TyRepIndex _ k1) (TyRepIndex _ k2) = case kindUniqueAgree ag k1 k2 of Refl -> Refl

-- | Compare kinds in one context. Use the same comparisons under binders.
kindBy ::
    (forall ctx m1 e a1 m2 a2. HasTypeM m1 sig ctx e a1 -> HasTypeM m2 sig ctx e a2 -> a1 :~: a2) ->
    (forall ctx co t1 t2 u1 u2. CoHas sig ctx co t1 t2 -> CoHas sig ctx co u1 u2 -> Eq2 t1 u1 t2 u2) ->
    (forall ctx co t1 t2 u1 u2. RCoHas sig ctx co t1 t2 -> RCoHas sig ctx co u1 u2 -> Eq2 t1 u1 t2 u2) ->
    HasKind sig g t k1 ->
    HasKind sig g t k2 ->
    k1 :~: k2
kindBy typing nominal repr left right =
    kindUniqueWith
        (\l r -> kindBy typing nominal repr l r)
        (\l r -> kindBy typing nominal repr l r)
        typing
        (\l r -> kcoBy typing nominal repr l r)
        CtxAgreeRefl
        left
        right

-- | Compare kind coercions in one context and under a common entry.
kcoBy ::
    (forall ctx m1 e a1 m2 a2. HasTypeM m1 sig ctx e a1 -> HasTypeM m2 sig ctx e a2 -> a1 :~: a2) ->
    (forall ctx co t1 t2 u1 u2. CoHas sig ctx co t1 t2 -> CoHas sig ctx co u1 u2 -> Eq2 t1 u1 t2 u2) ->
    (forall ctx co t1 t2 u1 u2. RCoHas sig ctx co t1 t2 -> RCoHas sig ctx co u1 u2 -> Eq2 t1 u1 t2 u2) ->
    KCoHas sig g kco k1 k2 ->
    KCoHas sig g kco j1 j2 ->
    Eq2 k1 j1 k2 j2
kcoBy typing nominal repr left right =
    kcoUniqueWith
        (\l r -> kindBy typing nominal repr l r)
        (\l r -> kcoBy typing nominal repr l r)
        (\l r -> kcoBy typing nominal repr l r)
        nominal
        repr
        left
        right

-- | Kinding is unique in every context @g@.
kindUnique :: HasKind sig g t k1 -> HasKind sig g t k2 -> k1 :~: k2
kindUnique left right = kindBy tyUnique coUnique rcoUnique left right

-- | Typing is unique in every context @g@.
tyUnique :: HasTypeM m1 sig g e a1 -> HasTypeM m2 sig g e a2 -> a1 :~: a2
tyUnique = tyUniqueAgree CtxAgreeRefl

-- | Kind coercion endpoints are unique in every context @g@.
kcoUniqueAgree :: CtxAgree g1 g2 -> KCoHas sig g1 kco k1 k2 -> KCoHas sig g2 kco j1 j2 -> Eq2 k1 j1 k2 j2
kcoUniqueAgree ag left right =
    kcoUniqueWith
        (\l r -> kindUniqueAgree ag l r)
        (\l r -> kcoUniqueAgree ag l r)
        (\l r -> kcoUniqueAgree (CtxAgreeCons ag) l r)
        (\l r -> coUniqueAgree ag l r)
        (\l r -> rcoUniqueAgree ag l r)
        left
        right

{- Note [Kind coercion comparisons]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Use the same cases for one context and for agreeing contexts. Compare
the domains before the bodies. The left input of KCFun introduces an
EType entry. KCCoFun introduces an ECoer entry. After the domain
comparison, the two entries agree. The third callback compares the
bodies under that common entry.
-}

-- | Compare derivations with the given uniqueness proofs.
kcoUniqueWith ::
    (forall t k1 k2. HasKind sig g1 t k1 -> HasKind sig g2 t k2 -> k1 :~: k2) ->
    (forall kco k1 k2 j1 j2. KCoHas sig g1 kco k1 k2 -> KCoHas sig g2 kco j1 j2 -> Eq2 k1 j1 k2 j2) ->
    (forall en kco k1 k2 j1 j2. KCoHas sig (en : g1) kco k1 k2 -> KCoHas sig (en : g2) kco j1 j2 -> Eq2 k1 j1 k2 j2) ->
    (forall co t1 t2 u1 u2. CoHas sig g1 co t1 t2 -> CoHas sig g2 co u1 u2 -> Eq2 t1 u1 t2 u2) ->
    (forall rco t1 t2 u1 u2. RCoHas sig g1 rco t1 t2 -> RCoHas sig g2 rco u1 u2 -> Eq2 t1 u1 t2 u2) ->
    KCoHas sig g1 kco k1 k2 ->
    KCoHas sig g2 kco j1 j2 ->
    Eq2 k1 j1 k2 j2
kcoUniqueWith _ _ _ _ _ left@KCRefl{} right = kcoReflCompare left right
kcoUniqueWith _ kcoCompare _ _ _ left@KCSym{} right = kcoSymCompare kcoCompare left right
kcoUniqueWith _ kcoCompare _ _ _ left@KCTrans{} right = kcoTransCompare kcoCompare left right
kcoUniqueWith kindCompare _ _ coCompare _ left@KCTy{} right = kcoTyCompare kindCompare coCompare left right
kcoUniqueWith kindCompare _ _ coCompare _ left@KCTySort{} right = kcoTyCompare kindCompare coCompare left right
kcoUniqueWith _ kcoCompare under coCompare _ left@KCFun{} right = kcoFunCompare kcoCompare under coCompare left right
kcoUniqueWith _ _ under coCompare _ left@KCCoFun{} right = kcoCoFunCompare under coCompare left right
kcoUniqueWith _ _ _ _ rcoCompare left@KCAllDom{} right = kcoAllDomCompare rcoCompare left right
kcoUniqueWith kindCompare _ _ coCompare _ left@KCKind{} right = kcoKindCompare kindCompare coCompare left right
{-# NOINLINE kcoUniqueWith #-}

-- | Compare kind coercions at the KCoRefl index.
kcoReflCompare ::
    KCoHas sig g1 (KCoRefl k) k1 k2 ->
    KCoHas sig g2 (KCoRefl k) j1 j2 ->
    Eq2 k1 j1 k2 j2
kcoReflCompare (KCRefl _) (KCRefl _) = Eq2 Refl Refl
{-# NOINLINE kcoReflCompare #-}

-- | Compare kind coercions at the KCoSym index.
kcoSymCompare ::
    (forall kco k1 k2 j1 j2. KCoHas sig g1 kco k1 k2 -> KCoHas sig g2 kco j1 j2 -> Eq2 k1 j1 k2 j2) ->
    KCoHas sig g1 (KCoSym kc) k1 k2 ->
    KCoHas sig g2 (KCoSym kc) j1 j2 ->
    Eq2 k1 j1 k2 j2
kcoSymCompare kcoCompare (KCSym d1) (KCSym d2) = case kcoCompare d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
{-# NOINLINE kcoSymCompare #-}

-- | Compare kind coercions at the KCoTrans index.
kcoTransCompare ::
    (forall kco k1 k2 j1 j2. KCoHas sig g1 kco k1 k2 -> KCoHas sig g2 kco j1 j2 -> Eq2 k1 j1 k2 j2) ->
    KCoHas sig g1 (KCoTrans kc1 kc2) k1 k2 ->
    KCoHas sig g2 (KCoTrans kc1 kc2) j1 j2 ->
    Eq2 k1 j1 k2 j2
kcoTransCompare kcoCompare (KCTrans a1 b1) (KCTrans a2 b2) = case kcoCompare a1 a2 of
    Eq2 Refl _ -> case kcoCompare b1 b2 of
        Eq2 _ Refl -> Eq2 Refl Refl
{-# NOINLINE kcoTransCompare #-}

-- | Compare kind coercions at the KCoTy index.
kcoTyCompare ::
    (forall t k1 k2. HasKind sig g1 t k1 -> HasKind sig g2 t k2 -> k1 :~: k2) ->
    (forall co t1 t2 u1 u2. CoHas sig g1 co t1 t2 -> CoHas sig g2 co u1 u2 -> Eq2 t1 u1 t2 u2) ->
    KCoHas sig g1 (KCoTy co) k1 k2 ->
    KCoHas sig g2 (KCoTy co) j1 j2 ->
    Eq2 k1 j1 k2 j2
kcoTyCompare kindCompare coCompare left right = case left of
    KCTy leftDomain leftRange d1 -> case leftDomain of
        WfKTy _ ka1a -> case leftRange of
            WfKTy _ ka1b -> case right of
                KCTy rightDomain rightRange d2 -> case rightDomain of
                    WfKTy _ ka2a -> case rightRange of
                        WfKTy _ ka2b -> case coCompare d1 d2 of
                            Eq2 Refl Refl -> case (kindCompare ka1a ka2a, kindCompare ka1b ka2b) of
                                (Refl, Refl) -> Eq2 Refl Refl
                KCTySort rightDomain _ d2 -> case rightDomain of
                    WfKTypeHead _ -> case coCompare d1 d2 of
                        Eq2 Refl Refl -> typeHeadVoidCompare ka1a
    KCTySort leftDomain _ d1 -> case right of
        KCTySort _ _ d2 -> case coCompare d1 d2 of
            Eq2 Refl Refl -> Eq2 Refl Refl
        KCTy rightDomain _ d2 -> case leftDomain of
            WfKTypeHead _ -> case rightDomain of
                WfKTy _ ka2 -> case coCompare d1 d2 of
                    Eq2 Refl Refl -> typeHeadVoidCompare ka2
{-# NOINLINE kcoTyCompare #-}

-- | Compare kind coercions at the KCoFunK index.
kcoFunCompare ::
    (forall kco k1 k2 j1 j2. KCoHas sig g1 kco k1 k2 -> KCoHas sig g2 kco j1 j2 -> Eq2 k1 j1 k2 j2) ->
    (forall en kco k1 k2 j1 j2. KCoHas sig (en : g1) kco k1 k2 -> KCoHas sig (en : g2) kco j1 j2 -> Eq2 k1 j1 k2 j2) ->
    (forall co t1 t2 u1 u2. CoHas sig g1 co t1 t2 -> CoHas sig g2 co u1 u2 -> Eq2 t1 u1 t2 u2) ->
    KCoHas sig g1 (KCoFunK cm kc1 kc2) k1 k2 ->
    KCoHas sig g2 (KCoFunK cm kc1 kc2) j1 j2 ->
    Eq2 k1 j1 k2 j2
kcoFunCompare kcoCompare under coCompare (KCFun _ m1 _ _ k1 _ _ _ _ _ _ b1) (KCFun _ m2 _ _ k2 _ _ _ _ _ _ b2) = case coCompare m1 m2 of
    Eq2 Refl Refl -> case kcoCompare k1 k2 of
        Eq2 Refl Refl -> case under b1 b2 of
            Eq2 Refl Refl -> Eq2 Refl Refl
{-# NOINLINE kcoFunCompare #-}

-- | Compare kind coercions at the KCoCoFun index.
kcoCoFunCompare ::
    (forall en kco k1 k2 j1 j2. KCoHas sig (en : g1) kco k1 k2 -> KCoHas sig (en : g2) kco j1 j2 -> Eq2 k1 j1 k2 j2) ->
    (forall co t1 t2 u1 u2. CoHas sig g1 co t1 t2 -> CoHas sig g2 co u1 u2 -> Eq2 t1 u1 t2 u2) ->
    KCoHas sig g1 (KCoCoFun e1 e2 kc) k1 k2 ->
    KCoHas sig g2 (KCoCoFun e1 e2 kc) j1 j2 ->
    Eq2 k1 j1 k2 j2
kcoCoFunCompare under coCompare (KCCoFun _ _ _ _ _ _ _ _ e1a e2a ka _) (KCCoFun _ _ _ _ _ _ _ _ e1b e2b kb _) = case coCompare e1a e1b of
    Eq2 Refl Refl -> case coCompare e2a e2b of
        Eq2 Refl Refl -> case under ka kb of
            Eq2 Refl Refl -> Eq2 Refl Refl
{-# NOINLINE kcoCoFunCompare #-}

-- | Compare kind coercions at the KCoAllDom index.
kcoAllDomCompare ::
    (forall rco t1 t2 u1 u2. RCoHas sig g1 rco t1 t2 -> RCoHas sig g2 rco u1 u2 -> Eq2 t1 u1 t2 u2) ->
    KCoHas sig g1 (KCoAllDom rco) k1 k2 ->
    KCoHas sig g2 (KCoAllDom rco) j1 j2 ->
    Eq2 k1 j1 k2 j2
kcoAllDomCompare rcoCompare (KCAllDom d1) (KCAllDom d2) = case rcoCompare d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
{-# NOINLINE kcoAllDomCompare #-}

-- | Compare kind coercions at the KCoKind index.
kcoKindCompare ::
    (forall t k1 k2. HasKind sig g1 t k1 -> HasKind sig g2 t k2 -> k1 :~: k2) ->
    (forall co t1 t2 u1 u2. CoHas sig g1 co t1 t2 -> CoHas sig g2 co u1 u2 -> Eq2 t1 u1 t2 u2) ->
    KCoHas sig g1 (KCoKind co) k1 k2 ->
    KCoHas sig g2 (KCoKind co) j1 j2 ->
    Eq2 k1 j1 k2 j2
kcoKindCompare kindCompare coCompare (KCKind ht1a ht2a _ _ d1) (KCKind ht1b ht2b _ _ d2) = case coCompare d1 d2 of
    Eq2 Refl Refl -> case kindCompare ht1a ht1b of
        Refl -> case kindCompare ht2a ht2b of
            Refl -> Eq2 Refl Refl
{-# NOINLINE kcoKindCompare #-}

-- | A type head has sort TSort.
typeHeadVoidCompare :: HasKind sig g (TTypeHead s r) (KTy KClassSort (TTypeHead t u)) -> a
typeHeadVoidCompare p = case p of {}
{-# NOINLINE typeHeadVoidCompare #-}

-- | Nominal coercion endpoints are unique in every context @g@.
coUniqueAgree :: CtxAgree g1 g2 -> CoHas sig g1 co t1 t2 -> CoHas sig g2 co u1 u2 -> Eq2 t1 u1 t2 u2
coUniqueAgree ag (CRefl _) (CRefl _) = Eq2 Refl Refl
coUniqueAgree ag (CSym d1) (CSym d2) = case coUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CTrans a1 b1) (CTrans a2 b2) = case coUniqueAgree ag a1 a2 of
    Eq2 Refl _ -> case coUniqueAgree ag b1 b2 of
        Eq2 _ Refl -> Eq2 Refl Refl
coUniqueAgree ag (CVar l1) (CVar l2) = case ctxAgreeLookup ag l1 l2 of
    Refl -> Eq2 Refl Refl
coUniqueAgree ag (CFamily lf1 li1 _ _) (CFamily lf2 li2 _ _) = case lookupUnique lf1 lf2 of
    Refl -> case lookupUnique li1 li2 of
        Refl -> Eq2 Refl Refl
coUniqueAgree _ (CFamily lf1 _ _ _) (CFamilyIdx lf2 _ _ _) = case lookupUnique lf1 lf2 of {}
coUniqueAgree _ (CFamilyIdx lf1 _ _ _) (CFamily lf2 _ _ _) = case lookupUnique lf1 lf2 of {}
coUniqueAgree _ (CFamilyIdx lf1 li1 _ _) (CFamilyIdx lf2 li2 _ _) = case lookupUnique lf1 lf2 of
    Refl -> case lookupUnique li1 li2 of
        Refl -> Eq2 Refl Refl
coUniqueAgree ag (CFamilyCong _ ds1 _ _) (CFamilyCong _ ds2 _ _) = case coArgsUniqueAgree ag ds1 ds2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree _ (CFamilyCong lf1 _ _ _) (CFamilyIdxCong lf2 _ _ _ _ _) = case lookupUnique lf1 lf2 of {}
coUniqueAgree _ (CFamilyIdxCong lf1 _ _ _ _ _) (CFamilyCong lf2 _ _ _) = case lookupUnique lf1 lf2 of {}
coUniqueAgree ag (CFamilyIdxCong _ ds1 _ _ _ _) (CFamilyIdxCong _ ds2 _ _ _ _) = case coArgsUniqueAgree ag ds1 ds2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CCon ds1 _ _) (CCon ds2 _ _) = case coArgsUniqueAgree ag ds1 ds2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CApp f1 a1 _ _) (CApp f2 a2 _ _) = case coUniqueAgree ag f1 f2 of
    Eq2 Refl Refl -> case coUniqueAgree ag a1 a2 of
        Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CAppE f1 a1 _ _) (CAppE f2 a2 _ _) = case coUniqueAgree ag f1 f2 of
    Eq2 Refl Refl -> case coUniqueAgree ag a1 a2 of
        Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CCApp f1 _ _) (CCApp f2 _ _) = case coUniqueAgree ag f1 f2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CAppL _ d1) (CAppL _ d2) = case coUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CAppR _ d1) (CAppR _ d2) = case coUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CPro ds1 _ _) (CPro ds2 _ _) = case coArgsUniqueAgree ag ds1 ds2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CStep _ _ _) (CStep _ _ _) = Eq2 Refl Refl
coUniqueAgree ag (CNthCon d1 e11 e12 l11 l12) (CNthCon d2 e21 e22 l21 l22) = case coUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> case e11 of
        Refl -> case e21 of
            Refl -> case e12 of
                Refl -> case e22 of
                    Refl -> case lookupUnique l11 l21 of
                        Refl -> case lookupUnique l12 l22 of
                            Refl -> Eq2 Refl Refl
coUniqueAgree ag (CNthCon d1 e11 _ _ _) (CNthPro d2 _ _) = case coUniqueAgree ag d1 d2 of
    Eq2 Refl _ -> case e11 of {}
coUniqueAgree ag (CNthPro d1 _ _) (CNthCon d2 e21 _ _ _) = case coUniqueAgree ag d1 d2 of
    Eq2 Refl _ -> case e21 of {}
coUniqueAgree ag (CNthPro d1 l11 l12) (CNthPro d2 l21 l22) = case coUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> case lookupUnique l11 l21 of
        Refl -> case lookupUnique l12 l22 of
            Refl -> Eq2 Refl Refl
coUniqueAgree ag (CCaseR i1 r1 s1 ks1 _ _) (CCaseR i2 r2 s2 ks2 _ _) =
    case coUniqueAgree ag i1 i2 of
        Eq2 Refl Refl -> case coUniqueAgree ag r1 r2 of
            Eq2 Refl Refl -> case coUniqueAgree ag s1 s2 of
                Eq2 Refl Refl -> case coArgsUniqueAgree ag ks1 ks2 of
                    Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CCase r1 s1 ks1 _ _) (CCase r2 s2 ks2 _ _) =
    case coUniqueAgree ag r1 r2 of
        Eq2 Refl Refl -> case coUniqueAgree ag s1 s2 of
            Eq2 Refl Refl -> case coArgsUniqueAgree ag ks1 ks2 of
                Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CCall ds1 _ _) (CCall ds2 _ _) = case coArgsUniqueAgree ag ds1 ds2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CMultMul a1 b1 _ _ _ _) (CMultMul a2 b2 _ _ _ _) = case coUniqueAgree ag a1 a2 of
    Eq2 Refl Refl -> case coUniqueAgree ag b1 b2 of
        Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CSelMult v11 v12 d1) (CSelMult v21 v22 d2) = case coUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> case funViewMultUnique v11 v21 of
        Refl -> case funViewMultUnique v12 v22 of
            Refl -> Eq2 Refl Refl
coUniqueAgree ag (CSelMultR v11 v12 d1) (CSelMultR v21 v22 d2) = case rcoUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> case funViewMultUnique v11 v21 of
        Refl -> case funViewMultUnique v12 v22 of
            Refl -> Eq2 Refl Refl
coUniqueAgree ag (CArr _ p1 _ _ a1 (RuntimeType _ ka1a) (RuntimeType _ ka2a) b1 (RuntimeType _ kb1a) (RuntimeType _ kb2a)) (CArr _ p2 _ _ a2 (RuntimeType _ ka1b) (RuntimeType _ ka2b) b2 (RuntimeType _ kb1b) (RuntimeType _ kb2b)) =
    case coUniqueAgree ag p1 p2 of
        Eq2 Refl Refl -> case coUniqueAgree ag a1 a2 of
            Eq2 Refl Refl -> case coUniqueAgree ag b1 b2 of
                Eq2 Refl Refl -> case kindUniqueAgree ag ka1a ka1b of
                    Refl -> case kindUniqueAgree ag ka2a ka2b of
                        Refl -> case kindUniqueAgree ag kb1a kb1b of
                            Refl -> case kindUniqueAgree ag kb2a kb2b of
                                Refl -> Eq2 Refl Refl
coUniqueAgree ag (CAll _ _ _ _ d1) (CAll _ _ _ _ d2) = case coUniqueAgree (CtxAgreeCons ag) d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CAllD _ m1 _ _ k1 _ _ _ _ b1) (CAllD _ m2 _ _ k2 _ _ _ _ b2) = case coUniqueAgree ag m1 m2 of
    Eq2 Refl Refl -> case kcoUniqueAgree ag k1 k2 of
        Eq2 Refl Refl -> case coUniqueAgree (CtxAgreeCons ag) b1 b2 of
            Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CExists d1 _ _) (CExists d2 _ _) = case coUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CPi _ _ _ _ _ d1) (CPi _ _ _ _ _ d2) = case coUniqueAgree (CtxAgreeCons ag) d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CPiD _ p1 _ _ a1 _ _ _ _ b1) (CPiD _ p2 _ _ a2 _ _ _ _ b2) = case coUniqueAgree ag p1 p2 of
    Eq2 Refl Refl -> case coUniqueAgree ag a1 a2 of
        Eq2 Refl Refl -> case coUniqueAgree (CtxAgreeCons ag) b1 b2 of
            Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CCoArr kt1a ks1a kt2a ks2a _ _ d1a d2a dba _) (CCoArr kt1b ks1b kt2b ks2b _ _ d1b d2b dbb _) = case coUniqueAgree ag d1a d1b of
    Eq2 Refl Refl -> case coUniqueAgree ag d2a d2b of
        Eq2 Refl Refl -> case kindUniqueAgree ag kt1a kt1b of
            Refl -> case kindUniqueAgree ag ks1a ks1b of
                Refl -> case kindUniqueAgree ag kt2a kt2b of
                    Refl -> case kindUniqueAgree ag ks2a ks2b of
                        Refl -> case coUniqueAgree (CtxAgreeCons ag) dba dbb of
                            Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CPiDom d1) (CPiDom d2) = case coUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CDom v11 v12 d1) (CDom v21 v22 d2) = case coUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> case funViewUnique v11 v21 of
        Eq2 Refl _ -> case funViewUnique v12 v22 of
            Eq2 Refl _ -> Eq2 Refl Refl
coUniqueAgree ag (CCod d1) (CCod d2) = case coUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CInst d1 a1 _ _) (CInst d2 a2 _ _) = case coUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> case coUniqueAgree ag a1 a2 of
        Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CInstR d1 a1 _ _) (CInstR d2 a2 _ _) = case coUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> case coUniqueAgree ag a1 a2 of
        Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CCoInst d1 _ _) (CCoInst d2 _ _) = case coUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CGReflFun _) (CGReflFun _) = Eq2 Refl Refl
coUniqueAgree ag (CGRefl _ _ _) (CGRefl _ _ _) = Eq2 Refl Refl
coUniqueAgree ag (CFieldR d1 e11 e12 ld1 lj1 _ _ _ _ i11 i12) (CFieldR d2 e21 e22 ld2 lj2 _ _ _ _ i21 i22) =
    case rcoUniqueAgree ag d1 d2 of
        Eq2 Refl Refl -> case e11 of
            Refl -> case e21 of
                Refl -> case e12 of
                    Refl -> case e22 of
                        Refl -> case lookupAlgUnique ld1 ld2 of
                            AlgEq Refl Refl -> case lookupUnique lj1 lj2 of
                                Refl -> case i11 of
                                    Refl -> case i21 of
                                        Refl -> case i12 of
                                            Refl -> case i22 of
                                                Refl -> Eq2 Refl Refl
coUniqueAgree ag (CCoArrL d1) (CCoArrL d2) = case rcoUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CCoArrR d1) (CCoArrR d2) = case rcoUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CKindDom d1) (CKindDom d2) = case kcoUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CKindDomSort d1) (CKindDomSort d2) = case kcoUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CKindDom d1) (CKindDomSort d2) = case kcoUniqueAgree ag d1 d2 of
    Eq2 eq _ -> case eq of {}
coUniqueAgree ag (CKindDomSort d1) (CKindDom d2) = case kcoUniqueAgree ag d1 d2 of
    Eq2 eq _ -> case eq of {}
coUniqueAgree ag (CLam _ da1 _ _ _ _ db1 _ _ _ _ _ _) (CLam _ da2 _ _ _ _ db2 _ _ _ _ _ _) = case coUniqueAgree ag da1 da2 of
    Eq2 Refl Refl -> case coUniqueAgree (CtxAgreeCons ag) db1 db2 of
        Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CLamR _ _ da1 _ _ db1 _ _ _ _) (CLamR _ _ da2 _ _ db2 _ _ _ _) = case coUniqueAgree ag da1 da2 of
    Eq2 Refl Refl -> case coUniqueAgree (CtxAgreeCons ag) db1 db2 of
        Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CTLam _ dk1 _ _ db1 _ _ _ _) (CTLam _ dk2 _ _ db2 _ _ _ _) = case kcoUniqueAgree ag dk1 dk2 of
    Eq2 Refl Refl -> case coUniqueAgree (CtxAgreeCons ag) db1 db2 of
        Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CCoLam _ _ _ _ d1a d2a dba _ _ _ _ _) (CCoLam _ _ _ _ d1b d2b dbb _ _ _ _ _) = case coUniqueAgree ag d1a d1b of
    Eq2 Refl Refl -> case coUniqueAgree ag d2a d2b of
        Eq2 Refl Refl -> case coUniqueAgree (CtxAgreeCons ag) dba dbb of
            Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CFix da1 _ _ db1 _ _) (CFix da2 _ _ db2 _ _) = case coUniqueAgree ag da1 da2 of
    Eq2 Refl Refl -> case coUniqueAgree (CtxAgreeCons ag) db1 db2 of
        Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CLet _ da1 _ _ de1 _ _ db1 _ _ _ _ _ _) (CLet _ da2 _ _ de2 _ _ db2 _ _ _ _ _ _) = case coUniqueAgree ag da1 da2 of
    Eq2 Refl Refl -> case coUniqueAgree ag de1 de2 of
        Eq2 Refl Refl -> case coUniqueAgree (CtxAgreeCons ag) db1 db2 of
            Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CAbsurd d1 _ _ _ _ _ _) (CAbsurd d2 _ _ _ _ _ _) = case coUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CTypeHead d1 _ _) (CTypeHead d2 _ _) = case coUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CTypeHeadRep d1) (CTypeHeadRep d2) = case coUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CRepBoxed d1 _ _) (CRepBoxed d2 _ _) = case coUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CRepBoxedLev d1) (CRepBoxedLev d2) = case coUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CRepTuple ds1 _ _) (CRepTuple ds2 _ _) = case coArgsUniqueAgree ag ds1 ds2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CRepTupleNth d1 l11 l12) (CRepTupleNth d2 l21 l22) = case coUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> case lookupUnique l11 l21 of
        Refl -> case lookupUnique l12 l22 of
            Refl -> Eq2 Refl Refl
coUniqueAgree ag (CRepSum ds1 _ _) (CRepSum ds2 _ _) = case coArgsUniqueAgree ag ds1 ds2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CRepSumNth d1 l11 l12) (CRepSumNth d2 l21 l22) = case coUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> case lookupUnique l11 l21 of
        Refl -> case lookupUnique l12 l22 of
            Refl -> Eq2 Refl Refl
coUniqueAgree ag (CStatePrim d1 _ _) (CStatePrim d2 _ _) = case coUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CStatePrimDom d1) (CStatePrimDom d2) = case coUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CUTuple drs1 dts1 _ _) (CUTuple drs2 dts2 _ _) = case coArgsUniqueAgree ag drs1 drs2 of
    Eq2 Refl Refl -> case coArgsUniqueAgree ag dts1 dts2 of
        Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CUTupleRepNth d1 l11 l12) (CUTupleRepNth d2 l21 l22) = case coUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> case lookupUnique l11 l21 of
        Refl -> case lookupUnique l12 l22 of
            Refl -> Eq2 Refl Refl
coUniqueAgree ag (CUTupleElemNth d1 l11 l12) (CUTupleElemNth d2 l21 l22) = case coUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> case lookupUnique l11 l21 of
        Refl -> case lookupUnique l12 l22 of
            Refl -> Eq2 Refl Refl
coUniqueAgree ag (CUSum drs1 dts1 _ _) (CUSum drs2 dts2 _ _) = case coArgsUniqueAgree ag drs1 drs2 of
    Eq2 Refl Refl -> case coArgsUniqueAgree ag dts1 dts2 of
        Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CUSumRepNth d1 l11 l12) (CUSumRepNth d2 l21 l22) = case coUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> case lookupUnique l11 l21 of
        Refl -> case lookupUnique l12 l22 of
            Refl -> Eq2 Refl Refl
coUniqueAgree ag (CUSumElemNth d1 l11 l12) (CUSumElemNth d2 l21 l22) = case coUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> case lookupUnique l11 l21 of
        Refl -> case lookupUnique l12 l22 of
            Refl -> Eq2 Refl Refl
coUniqueAgree ag (CSizeUp d1 _ _) (CSizeUp d2 _ _) = case coUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CSizeUpDom d1) (CSizeUpDom d2) = case coUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CSizeMax a1 b1 _ _ _ _) (CSizeMax a2 b2 _ _ _ _) = case coUniqueAgree ag a1 a2 of
    Eq2 Refl Refl -> case coUniqueAgree ag b1 b2 of
        Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CSizeFin d1 _ _) (CSizeFin d2 _ _) = case coUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CSizeFinDom d1) (CSizeFinDom d2) = case coUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CSizeLt a1 b1 _ _ _ _) (CSizeLt a2 b2 _ _ _ _) = case coUniqueAgree ag a1 a2 of
    Eq2 Refl Refl -> case coUniqueAgree ag b1 b2 of
        Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CSizeLe a1 b1 _ _ _ _) (CSizeLe a2 b2 _ _ _ _) = case coUniqueAgree ag a1 a2 of
    Eq2 Refl Refl -> case coUniqueAgree ag b1 b2 of
        Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CSizeOrdLtL d1) (CSizeOrdLtL d2) = case coUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CSizeOrdLtL d1) (CSizeOrdLeL d2) = case coUniqueAgree ag d1 d2 of Eq2 eq _ -> case eq of {}
coUniqueAgree ag (CSizeOrdLeL d1) (CSizeOrdLtL d2) = case coUniqueAgree ag d1 d2 of Eq2 eq _ -> case eq of {}
coUniqueAgree ag (CSizeOrdLeL d1) (CSizeOrdLeL d2) = case coUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CSizeOrdLtR d1) (CSizeOrdLtR d2) = case coUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CSizeOrdLtR d1) (CSizeOrdLeR d2) = case coUniqueAgree ag d1 d2 of Eq2 eq _ -> case eq of {}
coUniqueAgree ag (CSizeOrdLeR d1) (CSizeOrdLtR d2) = case coUniqueAgree ag d1 d2 of Eq2 eq _ -> case eq of {}
coUniqueAgree ag (CSizeOrdLeR d1) (CSizeOrdLeR d2) = case coUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CSizeSub a1 b1 _ _ _ _) (CSizeSub a2 b2 _ _ _ _) = case coUniqueAgree ag a1 a2 of
    Eq2 Refl Refl -> case coUniqueAgree ag b1 b2 of
        Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CSizeSubL d1) (CSizeSubL d2) = case coUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CSizeSubR d1) (CSizeSubR d2) = case coUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CDelayed a1 b1 _ _ _ _ kf1a kf2a) (CDelayed a2 b2 _ _ _ _ kf1b kf2b) = case coUniqueAgree ag a1 a2 of
    Eq2 Refl Refl -> case coUniqueAgree ag b1 b2 of
        Eq2 Refl Refl -> case kindUniqueAgree ag kf1a kf1b of
            Refl -> case kindUniqueAgree ag kf2a kf2b of
                Refl -> Eq2 Refl Refl
coUniqueAgree ag (CDelayedSize d1) (CDelayedSize d2) = case rcoUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CDelayedFn d1) (CDelayedFn d2) = case rcoUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CSizeArr a1 b1 _ _ _ _) (CSizeArr a2 b2 _ _ _ _) = case coUniqueAgree ag a1 a2 of
    Eq2 Refl Refl -> case coUniqueAgree ag b1 b2 of
        Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CSizeArrDom d1) (CSizeArrDom d2) = case rcoUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUniqueAgree ag (CSizeArrCod d1) (CSizeArrCod d2) = case coUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl

{- Note [Coercion list comparisons]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The comparison across agreeing contexts belongs to the mutual proof for
coercions. In a single context we can recurse on the lists directly and
use only the scalar endpoint comparisons. Share the constructor cases
between the two proofs. Compare the head before the tail. A phantom
argument fixes both endpoints in the syntax and needs no comparison.
-}

-- | Compare nominal argument lists with the given head and tail proofs.
coArgsUniqueWith ::
    (forall co a b c d. CoHas sig g1 co a b -> CoHas sig g2 co c d -> Eq2 a c b d) ->
    (forall cs as bs xs ys. CoArgs sig g1 cs as bs -> CoArgs sig g2 cs xs ys -> Eq2 as xs bs ys) ->
    CoArgs sig g1 kos ts1 us1 ->
    CoArgs sig g2 kos ts2 us2 ->
    Eq2 ts1 ts2 us1 us2
coArgsUniqueWith _ _ CoArgsNil CoArgsNil = Eq2 Refl Refl
coArgsUniqueWith nominal rest (CoArgsCons c1 r1) (CoArgsCons c2 r2) = case nominal c1 c2 of
    Eq2 Refl Refl -> case rest r1 r2 of
        Eq2 Refl Refl -> Eq2 Refl Refl
{-# NOINLINE coArgsUniqueWith #-}

-- | Nominal coercion argument list endpoints are unique across agreeing contexts.
coArgsUniqueAgree :: CtxAgree g1 g2 -> CoArgs sig g1 kos ts1 us1 -> CoArgs sig g2 kos ts2 us2 -> Eq2 ts1 ts2 us1 us2
coArgsUniqueAgree ag left right =
    coArgsUniqueWith (\l r -> coUniqueAgree ag l r) (\l r -> coArgsUniqueAgree ag l r) left right

{- Note [Representational endpoint comparison]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The direct proof is mutually recursive with kinding and nominal
comparison. Match both arguments directly there. The termination
check needs to see both smaller premises in those calls.

The proof for values takes nominal comparison as a premise. Extend
the agreement only under a common binder. Use the same proof at
reflexive agreement for the one-context results. Use the premise for
nominal children, runtime classifiers and binder kinds. CArr on a reflexive
domain records its runtime classifier in the left arrow type. CAllD
on a constant body records both binder kinds. Compare the original
multiplicities before the components of an arrow. Compare the binder
kinds before comparing the bodies under a common entry.
-}

-- | Expose the classifier of a runtime type in an arrow endpoint.
runtimeArrow ::
    HasKind sig g mf (KVal TMatchability) ->
    RuntimeType sig g h t ->
    CoHas
        sig
        g
        (CoArr ModeP mf (CoRefl TMultMany) (CoRefl t) (CoRefl TSize))
        (TArr ModeP mf TMultMany h (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) t TSize)
        (TArr ModeP mf TMultMany h (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) t TSize)
runtimeArrow mf rt@(RuntimeType _ kt) =
    CArr mf (CRefl KMultMany) KMultMany KMultMany (CRefl kt) rt rt (CRefl KSize) (RuntimeType (KRepBoxed KLevVal) KSize) (RuntimeType (KRepBoxed KLevVal) KSize)
{-# NOINLINE runtimeArrow #-}

-- | Expose both binder kinds without inspecting the given body.
binderAll ::
    HasKind sig g mf (KVal TMatchability) ->
    SameKindTag k l ->
    WfKind sig g k ->
    WfKind sig g l ->
    KCoHas sig g kc k l ->
    CoHas
        sig
        g
        (CoAllD ModeP (CoRefl mf) kc (CoRefl TSize))
        (TAll ModeP mf k TSize)
        (TAll ModeP mf l (adjustAllBody k kc TSize))
binderAll mf tag wk wl kc = CAllD tag (CRefl mf) mf mf kc wk wl KSize KSize (CRefl KSize)
{-# NOINLINE binderAll #-}

-- | Compare nominal coercions across any agreeing contexts.
type NominalComparison sig =
    forall g h co a b c d. CtxAgree g h -> CoHas sig g co a b -> CoHas sig h co c d -> Eq2 a c b d

-- | Compare representational endpoints in agreeing contexts.
rcoBy ::
    NominalComparison sig ->
    CtxAgree g h ->
    RCoHas sig g r a b ->
    RCoHas sig h r c d ->
    Eq2 a c b d
rcoBy nominal ag left right =
    rcoUniqueWith ag (\l r -> nominal ag l r) (\l r -> rcoBy nominal ag l r) (\l r -> rcoBy nominal (CtxAgreeCons ag) l r) (\l r -> rcoListBy nominal ag l r) (\l r -> rcoArgsBy nominal ag l r) left right

-- | Compare components with the same nominal comparison.
rcoListBy ::
    NominalComparison sig ->
    CtxAgree g h ->
    RCoList sig g rs as bs ->
    RCoList sig h rs cs ds ->
    Eq2 as cs bs ds
rcoListBy nominal ag left right =
    rcoListUniqueWith (\l r -> rcoBy nominal ag l r) (\l r -> rcoListBy nominal ag l r) left right

-- | Compare arguments with the same nominal comparison.
rcoArgsBy ::
    NominalComparison sig ->
    CtxAgree g h ->
    RCoArgs sig g rs roles as bs ->
    RCoArgs sig h rs roles' cs ds ->
    Eq2 as cs bs ds
rcoArgsBy nominal ag left right =
    rcoArgsUniqueWith (\l r -> nominal ag l r) (\l r -> rcoBy nominal ag l r) (\l r -> rcoArgsBy nominal ag l r) left right

-- | Representational coercion endpoints are unique across agreeing contexts.
rcoUniqueAgree :: CtxAgree g1 g2 -> RCoHas sig g1 rco t1 t2 -> RCoHas sig g2 rco u1 u2 -> Eq2 t1 u1 t2 u2
rcoUniqueAgree ag (RCRefl _) (RCRefl _) = Eq2 Refl Refl
rcoUniqueAgree ag (RCVar l1) (RCVar l2) = case ctxAgreeLookup ag l1 l2 of
    Refl -> Eq2 Refl Refl
rcoUniqueAgree ag (RCCoArrRR d1) (RCCoArrRR d2) = case rcoUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
rcoUniqueAgree ag (RCCoArrLR d1) (RCCoArrLR d2) = case rcoUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
rcoUniqueAgree ag (RCSym d1) (RCSym d2) = case rcoUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
rcoUniqueAgree ag (RCTrans a1 b1) (RCTrans a2 b2) = case rcoUniqueAgree ag a1 a2 of
    Eq2 Refl _ -> case rcoUniqueAgree ag b1 b2 of
        Eq2 _ Refl -> Eq2 Refl Refl
rcoUniqueAgree ag (RCSub d1) (RCSub d2) = coUniqueAgree ag d1 d2
rcoUniqueAgree ag (RCNew l1 _) (RCNew l2 _) = case lookupUnique l1 l2 of
    Refl -> Eq2 Refl Refl
rcoUniqueAgree ag (RCArr _ p1 _ _ a1 (RuntimeType _ ka1a) _ b1 (RuntimeType _ kb1a) _) (RCArr _ p2 _ _ a2 (RuntimeType _ ka1b) _ b2 (RuntimeType _ kb1b) _) =
    case coUniqueAgree ag p1 p2 of
        Eq2 Refl Refl -> case rcoUniqueAgree ag a1 a2 of
            Eq2 Refl Refl -> case rcoUniqueAgree ag b1 b2 of
                Eq2 Refl Refl -> case kindUniqueAgree ag ka1a ka1b of
                    Refl -> case kindUniqueAgree ag kb1a kb1b of
                        Refl -> Eq2 Refl Refl
rcoUniqueAgree ag (RCAll _ _ _ _ d1) (RCAll _ _ _ _ d2) = case rcoUniqueAgree (CtxAgreeCons ag) d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
rcoUniqueAgree ag (RCAllD _ m1 _ _ k1 _ _ _ _ b1) (RCAllD _ m2 _ _ k2 _ _ _ _ b2) = case coUniqueAgree ag m1 m2 of
    Eq2 Refl Refl -> case kcoUniqueAgree ag k1 k2 of
        Eq2 Refl Refl -> case rcoUniqueAgree (CtxAgreeCons ag) b1 b2 of
            Eq2 Refl Refl -> Eq2 Refl Refl
rcoUniqueAgree ag (RCExists d1 _ _) (RCExists d2 _ _) = case rcoUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
rcoUniqueAgree ag RCReplay{} RCReplay{} = Eq2 Refl Refl
rcoUniqueAgree ag RCPackKind{} RCPackKind{} = Eq2 Refl Refl
rcoUniqueAgree ag RCPackKind{} RCPackField{} = Eq2 Refl Refl
rcoUniqueAgree ag RCPackField{} RCPackKind{} = Eq2 Refl Refl
rcoUniqueAgree ag RCPackField{} RCPackField{} = Eq2 Refl Refl
rcoUniqueAgree ag (RCPi _ _ _ _ _ d1) (RCPi _ _ _ _ _ d2) = case rcoUniqueAgree (CtxAgreeCons ag) d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
rcoUniqueAgree ag (RCPiD _ p1 _ _ a1 _ _ _ _ b1) (RCPiD _ p2 _ _ a2 _ _ _ _ b2) = case coUniqueAgree ag p1 p2 of
    Eq2 Refl Refl -> case coUniqueAgree ag a1 a2 of
        Eq2 Refl Refl -> case rcoUniqueAgree (CtxAgreeCons ag) b1 b2 of
            Eq2 Refl Refl -> Eq2 Refl Refl
rcoUniqueAgree ag (RCCon _ _ ds1 _ _) (RCCon _ _ ds2 _ _) = case rcoArgsUniqueAgree ag ds1 ds2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
rcoUniqueAgree ag (RCApp f1 a1 _ _) (RCApp f2 a2 _ _) = case rcoUniqueAgree ag f1 f2 of
    Eq2 Refl Refl -> case coUniqueAgree ag a1 a2 of
        Eq2 Refl Refl -> Eq2 Refl Refl
rcoUniqueAgree ag (RCFunDom v11 v12 d1) (RCFunDom v21 v22 d2) = case rcoUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> case funViewUnique v11 v21 of
        Eq2 Refl _ -> case funViewUnique v12 v22 of
            Eq2 Refl _ -> Eq2 Refl Refl
rcoUniqueAgree ag (RCFunInst v11 v12 d1 _) (RCFunInst v21 v22 d2 _) = case rcoUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> case funViewUnique v11 v21 of
        Eq2 _ Refl -> case funViewUnique v12 v22 of
            Eq2 _ Refl -> Eq2 Refl Refl
rcoUniqueAgree ag (RCDom d1) (RCDom d2) = case rcoUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
rcoUniqueAgree ag (RCSoloField _ _ d1) (RCSoloField _ _ d2) = case rcoUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
rcoUniqueAgree ag (RCCod d1) (RCCod d2) = case rcoUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
rcoUniqueAgree ag (RCInst d1 _) (RCInst d2 _) = case rcoUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
rcoUniqueAgree ag (RCInstK d1 _) (RCInstK d2 _) = case rcoUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
rcoUniqueAgree ag (RCInstArr _ d1 _) (RCInstArr _ d2 _) = case rcoUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
rcoUniqueAgree ag (RCPiDom d1) (RCPiDom d2) = case rcoUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
rcoUniqueAgree ag (RCInstR d1 _) (RCInstR d2 _) = case rcoUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
rcoUniqueAgree ag (RCCoInst d1 _) (RCCoInst d2 _) = case rcoUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
rcoUniqueAgree ag (RCCoInstR d1 _) (RCCoInstR d2 _) = case rcoUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
rcoUniqueAgree ag (RCField d1 e11 e12 ld1 lj1 _ _ _ _ i11 i12) (RCField d2 e21 e22 ld2 lj2 _ _ _ _ i21 i22) =
    case rcoUniqueAgree ag d1 d2 of
        Eq2 Refl Refl -> case e11 of
            Refl -> case e21 of
                Refl -> case e12 of
                    Refl -> case e22 of
                        Refl -> case lookupAlgUnique ld1 ld2 of
                            AlgEq Refl Refl -> case lookupUnique lj1 lj2 of
                                Refl -> case i11 of
                                    Refl -> case i21 of
                                        Refl -> case i12 of
                                            Refl -> case i22 of
                                                Refl -> Eq2 Refl Refl
rcoUniqueAgree ag (RCSizeArr a1 b1 _ _ _ _) (RCSizeArr a2 b2 _ _ _ _) = case coUniqueAgree ag a1 a2 of
    Eq2 Refl Refl -> case rcoUniqueAgree ag b1 b2 of
        Eq2 Refl Refl -> Eq2 Refl Refl
rcoUniqueAgree ag (RCSizeArrCod d1) (RCSizeArrCod d2) = case rcoUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
rcoUniqueAgree ag (RCUTuple d1 _ _) (RCUTuple d2 _ _) = case rcoListUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
rcoUniqueAgree ag (RCUTupleElem d1 l11 l12) (RCUTupleElem d2 l21 l22) = case rcoUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> case lookupUnique l11 l21 of
        Refl -> case lookupUnique l12 l22 of
            Refl -> Eq2 Refl Refl
rcoUniqueAgree ag (RCUSum d1 _ _) (RCUSum d2 _ _) = case rcoListUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
rcoUniqueAgree ag (RCUSumElem d1 l11 l12) (RCUSumElem d2 l21 l22) = case rcoUniqueAgree ag d1 d2 of
    Eq2 Refl Refl -> case lookupUnique l11 l21 of
        Refl -> case lookupUnique l12 l22 of
            Refl -> Eq2 Refl Refl

{- Note [Right premises of representational comparison]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Matching the full right derivation in every clause produces a quadratic
number of proofs for impossible alternatives. Inspect its outer rule
once. The syntax fixes some endpoints. A unary projection determines
both endpoints from its child. For other rules, retain only the premises
needed for that group. Leave the fields lazy to keep the order in which
the comparisons inspect them.
-}

-- | The evidence required from the right derivation.
data RepShape = RepFixed Ty Ty | RepUnary RCo | RepTerm | RepBinder | RepSelector | RepVector | RepInst

-- | Choose the required premises from the coercion syntax.
type family RepClass (r :: RCo) :: RepShape where
    RepClass (RCoRefl t) = RepFixed t t
    RepClass (RCoPackPush a b e r) = RepFixed a b
    RepClass (RCoReplay a b x y) = RepFixed a b
    RepClass (RCoSym r) = RepUnary r
    RepClass (RCoRCoArrL r) = RepUnary r
    RepClass (RCoRCoArrR r) = RepUnary r
    RepClass (RCoExists f r) = RepUnary r
    RepClass (RCoDom r) = RepUnary r
    RepClass (RCoCod r) = RepUnary r
    RepClass (RCoSoloField r) = RepUnary r
    RepClass (RCoPiDom r) = RepUnary r
    RepClass (RCoSizeArrCod r) = RepUnary r
    RepClass (RCoInst r t) = RepInst
    RepClass (RCoInstK r t) = RepInst
    RepClass (RCoInstArr r t) = RepInst
    RepClass (RCoInstR r e) = RepInst
    RepClass (RCoCoInst r co) = RepInst
    RepClass (RCoRCoInst r co) = RepInst
    RepClass (RCoVar x) = RepTerm
    RepClass (RCoTrans r s) = RepTerm
    RepClass (RCoSub c) = RepTerm
    RepClass (RCoNew d ts) = RepTerm
    RepClass (RCoCon d rs) = RepTerm
    RepClass (RCoApp f a) = RepTerm
    RepClass (RCoSizeArr p r) = RepTerm
    RepClass (RCoArr tm mf mp a b) = RepBinder
    RepClass (RCoAll tm mf k r) = RepBinder
    RepClass (RCoAllD tm m k r) = RepBinder
    RepClass (RCoPi tm vl vr mp a r) = RepBinder
    RepClass (RCoPiD tm vl vr mp a r) = RepBinder
    RepClass (RCoFunDom r) = RepSelector
    RepClass (RCoFunInst r x) = RepSelector
    RepClass (RCoField j k xs kos es r) = RepSelector
    RepClass (RCoUTuple rs cs) = RepVector
    RepClass (RCoUTupleElem i r) = RepVector
    RepClass (RCoUSum rs cs) = RepVector
    RepClass (RCoUSumElem i r) = RepVector

-- | Find the left endpoint from the endpoints of a unary premise.
type family RepFirst (r :: RCo) (a :: Ty) (b :: Ty) :: Ty where
    RepFirst (RCoSym _) _ b = b
    RepFirst (RCoRCoArrL _) (TCoArrR t _ _) _ = t
    RepFirst (RCoRCoArrR _) (TCoArrR _ t _) _ = t
    RepFirst (RCoExists f _) (TAll _ _ k t) _ = TExists f k t
    RepFirst (RCoDom _) (TArr _ _ _ _ _ t _) _ = t
    RepFirst (RCoCod _) (TArr _ _ _ _ _ _ t) _ = t
    RepFirst (RCoSoloField _) (TSolo t) _ = t
    RepFirst (RCoPiDom _) (TPi _ _ _ t _) _ = t
    RepFirst (RCoSizeArrCod _) (TSizeArr _ t) _ = t

-- | Find the right endpoint from the endpoints of a unary premise.
type family RepSecond (r :: RCo) (a :: Ty) (b :: Ty) :: Ty where
    RepSecond (RCoSym _) a _ = a
    RepSecond (RCoRCoArrL _) _ (TCoArrR t _ _) = t
    RepSecond (RCoRCoArrR _) _ (TCoArrR _ t _) = t
    RepSecond (RCoExists f _) _ (TAll _ _ k t) = TExists f k t
    RepSecond (RCoDom _) _ (TArr _ _ _ _ _ t _) = t
    RepSecond (RCoCod _) _ (TArr _ _ _ _ _ _ t) = t
    RepSecond (RCoSoloField _) _ (TSolo t) = t
    RepSecond (RCoPiDom _) _ (TPi _ _ _ t _) = t
    RepSecond (RCoSizeArrCod _) _ (TSizeArr _ t) = t

-- | Premises for context, application and congruence rules.
data RepTerms sig g (r :: RCo) a b where
    RVVar :: LookupEntry g x (ECoerR a b) -> RepTerms sig g (RCoVar x) a b
    RVTrans :: RCoHas sig g r a b -> RCoHas sig g s b c -> RepTerms sig g (RCoTrans r s) a c
    RVSub :: CoHas sig g c a b -> RepTerms sig g (RCoSub c) a b
    RVNew :: Lookup sig d (MkNewDecl ks rep) -> RepTerms sig g (RCoNew d ts) (tConApp d ts) (substParams (revTys ts) rep)
    RVCon :: RCoArgs sig g rs roles as bs -> RepTerms sig g (RCoCon d rs) (tConApp d as) (tConApp d bs)
    RVApp :: RCoHas sig g f a b -> CoHas sig g c x y -> RepTerms sig g (RCoApp f c) (TApp a x) (TApp b y)
    RVSizeArr :: CoHas sig g p a b -> RCoHas sig g r x y -> RepTerms sig g (RCoSizeArr p r) (TSizeArr a x) (TSizeArr b y)

-- | Premises for arrows and binders.
data RepBinders sig g (r :: RCo) a b where
    RVArr :: HasKind sig g mf (KVal TMatchability) -> CoHas sig g p m n -> RCoHas sig g f x y -> RuntimeType sig g h x -> RCoHas sig g b s t -> RuntimeType sig g k s -> RepBinders sig g (RCoArr tm mf p f b) (TArr tm mf m h k x s) (TArr tm mf n h k y t)
    RVAll :: RCoHas sig (EType k : g) r a b -> RepBinders sig g (RCoAll tm mf k r) (TAll tm mf k a) (TAll tm mf k b)
    RVAllD :: SameKindTag k l -> CoHas sig g m x y -> HasKind sig g x (KVal TMatchability) -> KCoHas sig g kc k l -> WfKind sig g k -> WfKind sig g l -> RCoHas sig (EType k : g) r a b -> RepBinders sig g (RCoAllD tm m kc r) (TAll tm x k a) (TAll tm y l (adjustAllBody k kc b))
    RVPi :: RCoHas sig (ERet a : g) r x y -> RepBinders sig g (RCoPi tm vl vr mp a r) (mkRetFun tm vl mp a x) (mkRetFun tm vr mp a y)
    RVPiD :: CoHas sig g p m n -> CoHas sig g c a b -> RCoHas sig (ERet a : g) r x y -> RepBinders sig g (RCoPiD tm vl vr p c r) (mkRetFun tm vl m a x) (mkRetFun tm vr n b (instTm (shiftTy (Succ Zero) y) (ECast (EVar Zero) (CoSym (shiftCo Zero c)))))

-- | Premises that identify function components and fields.
data RepSelectors sig g (r :: RCo) a b where
    RVFunDom :: FunView x tm m a s -> FunView y tn n b t -> RCoHas sig g r x y -> RepSelectors sig g (RCoFunDom r) a b
    RVFunInst :: FunView x tm m a s -> FunView y tn n b t -> RCoHas sig g r x y -> RepSelectors sig g (RCoFunInst r e) (instTm s (ECastR e (RCoSym (RCoFunDom r)))) (instTm t e)
    RVField :: RCoHas sig g r x y -> tConSpine x :~: IsConSpine d ts -> tConSpine y :~: IsConSpine d us -> LookupAlg sig d ks cs -> Lookup cs j (MkCon slots) -> instSlotAt slots k (tyArgs (revTys ts)) xs kos es :~: Just a -> instSlotAt slots k (tyArgs (revTys us)) (pushXsOrdR (slotOrder slots) j r xs Zero xs kos es) (pushKosOrdR (slotOrder slots) j r xs Zero kos es kos es) (pushEsOrdR (slotOrder slots) j r xs Zero kos es kos es) :~: Just b -> RepSelectors sig g (RCoField j k xs kos es r) a b

-- | Premises that identify unboxed tuple and sum elements.
data RepVectors sig g (r :: RCo) a b where
    RVUTuple :: RCoList sig g cs as bs -> RepVectors sig g (RCoUTuple rs cs) (TUnboxedTuple rs as) (TUnboxedTuple rs bs)
    RVUTupleElem :: RCoHas sig g r (TUnboxedTuple rs as) (TUnboxedTuple ss bs) -> Lookup as i a -> Lookup bs i b -> RepVectors sig g (RCoUTupleElem i r) a b
    RVUSum :: RCoList sig g cs as bs -> RepVectors sig g (RCoUSum rs cs) (TUnboxedSum rs as) (TUnboxedSum rs bs)
    RVUSumElem :: RCoHas sig g r (TUnboxedSum rs as) (TUnboxedSum ss bs) -> Lookup as i a -> Lookup bs i b -> RepVectors sig g (RCoUSumElem i r) a b

-- | Premises for instantiations with a dependent result.
data RepInsts sig g (r :: RCo) a b where
    RVInst :: RCoHas sig g r (TAll tm1 mf1 k b1) (TAll tm2 mf2 k b2) -> RepInsts sig g (RCoInst r t) (instTy b1 t) (instTy b2 t)
    RVInstK :: RCoHas sig g r (TAll tm1 mf1 (KTy (KClassVal h1) a1) b1) (TAll tm2 mf2 (KTy (KClassVal h2) a2) b2) -> RepInsts sig g (RCoInstK r t) (instTy b1 (TTm (ECast (unreflect t) (CoSym (CoKindDom (KCoAllDom r)))))) (instTy b2 t)
    RVInstArr :: RCoHas sig g r (TAll tm1 mf1 k1 b1) (TAll tm2 mf2 k2 b2) -> RepInsts sig g (RCoInstArr r t) (instTy b1 (TCast t (KCoSym (KCoAllDom r)))) (instTy b2 t)
    RVInstR :: RCoHas sig g r (TPi tm1 vl mp1 a1 b1) (TPi tm2 vr mp2 a2 b2) -> RepInsts sig g (RCoInstR r e) (instTm b1 (ECastR e (RCoSym (RCoPiDom r)))) (instTm b2 e)
    RVCoInst :: RCoHas sig g r (TCoArr k1 k1' t1 t2 b1) (TCoArr k2 k2' u1 u2 b2) -> RepInsts sig g (RCoCoInst r co) (instCo b1 (CoTrans (CoCoArrL r) (CoTrans co (CoSym (CoCoArrR r))))) (instCo b2 co)
    RVCoInstR :: RCoHas sig g r (TCoArrR t1 t2 b1) (TCoArrR u1 u2 b2) -> RepInsts sig g (RCoRCoInst r co) (instRCo b1 (RCoTrans (RCoRCoArrL r) (RCoTrans co (RCoSym (RCoRCoArrR r))))) (instRCo b2 co)

-- | The right witness, grouped by the comparison that needs it.
data RepView sig g (r :: RCo) a b (shape :: RepShape) where
    RVFixed :: RepView sig g r a b (RepFixed a b)
    RVUnary :: RCoHas sig g d a b -> RepView sig g r (RepFirst r a b) (RepSecond r a b) (RepUnary d)
    RVTerms :: RepTerms sig g r a b -> RepView sig g r a b RepTerm
    RVBinders :: RepBinders sig g r a b -> RepView sig g r a b RepBinder
    RVSelectors :: RepSelectors sig g r a b -> RepView sig g r a b RepSelector
    RVInsts :: RepInsts sig g r a b -> RepView sig g r a b RepInst
    RVVectors :: RepVectors sig g r a b -> RepView sig g r a b RepVector

-- | Inspect only the outer constructor. Leave all its fields lazy.
repView :: RCoHas sig g r a b -> RepView sig g r a b (RepClass r)
repView RCRefl{} = RVFixed
repView RCPackField{} = RVFixed
repView RCPackKind{} = RVFixed
repView RCReplay{} = RVFixed
repView (RCSym r) = RVUnary r
repView (RCCoArrLR r) = RVUnary r
repView (RCCoArrRR r) = RVUnary r
repView (RCExists r _ _) = RVUnary r
repView (RCDom r) = RVUnary r
repView (RCCod r) = RVUnary r
repView (RCSoloField _ _ r) = RVUnary r
repView (RCPiDom r) = RVUnary r
repView (RCSizeArrCod r) = RVUnary r
repView (RCInst r _) = RVInsts (RVInst r)
repView (RCInstK r _) = RVInsts (RVInstK r)
repView (RCInstArr _ r _) = RVInsts (RVInstArr r)
repView (RCInstR r _) = RVInsts (RVInstR r)
repView (RCCoInst r _) = RVInsts (RVCoInst r)
repView (RCCoInstR r _) = RVInsts (RVCoInstR r)
repView (RCVar l) = RVTerms (RVVar l)
repView (RCTrans x y) = RVTerms (RVTrans x y)
repView (RCSub c) = RVTerms (RVSub c)
repView (RCNew l _) = RVTerms (RVNew l)
repView (RCCon _ _ ds _ _) = RVTerms (RVCon ds)
repView (RCApp f a _ _) = RVTerms (RVApp f a)
repView (RCSizeArr a b _ _ _ _) = RVTerms (RVSizeArr a b)
repView (RCArr m p _ _ x h _ y k _) = RVBinders (RVArr m p x h y k)
repView (RCAll _ _ _ _ r) = RVBinders (RVAll r)
repView (RCAllD tag f mf _ k wk wl _ _ r) = RVBinders (RVAllD tag f mf k wk wl r)
repView (RCPi _ _ _ _ _ r) = RVBinders (RVPi r)
repView (RCPiD _ p _ _ a _ _ _ _ r) = RVBinders (RVPiD p a r)
repView (RCFunDom x y r) = RVSelectors (RVFunDom x y r)
repView (RCFunInst x y r _) = RVSelectors (RVFunInst x y r)
repView (RCField r x y d j _ _ _ _ s t) = RVSelectors (RVField r x y d j s t)
repView (RCUTuple r _ _) = RVVectors (RVUTuple r)
repView (RCUTupleElem r x y) = RVVectors (RVUTupleElem r x y)
repView (RCUSum r _ _) = RVVectors (RVUSum r)
repView (RCUSumElem r x y) = RVVectors (RVUSumElem r x y)
{-# NOINLINE repView #-}

-- | Compare the endpoints fixed by the syntax.
repFixedCompare :: RepView sig g r a b (RepFixed x y) -> Eq2 x a y b
repFixedCompare RVFixed = Eq2 Refl Refl
{-# NOINLINE repFixedCompare #-}

-- | Use the equality of the child endpoints in the two projections.
repUnaryCompare ::
    (forall r a b c d. RCoHas sig g r a b -> RCoHas sig h r c d -> Eq2 a c b d) ->
    RCoHas sig g child x y ->
    RepView sig h r a b (RepUnary child) ->
    Eq2 (RepFirst r x y) a (RepSecond r x y) b
repUnaryCompare child left (RVUnary right) = case child left right of
    Eq2 Refl Refl -> Eq2 Refl Refl
{-# NOINLINE repUnaryCompare #-}

-- | Select the instantiation premises for the current rule.
repInsts :: RepView sig g r a b RepInst -> RepInsts sig g r a b
repInsts (RVInsts p) = p
{-# NOINLINE repInsts #-}

-- | Select the terms for the current rule.
repTerms :: RepView sig g r a b RepTerm -> RepTerms sig g r a b
repTerms (RVTerms p) = p
{-# NOINLINE repTerms #-}

-- | Select the binders for the current rule.
repBinders :: RepView sig g r a b RepBinder -> RepBinders sig g r a b
repBinders (RVBinders p) = p
{-# NOINLINE repBinders #-}

-- | Select the function or field premises for the current rule.
repSelectors :: RepView sig g r a b RepSelector -> RepSelectors sig g r a b
repSelectors (RVSelectors p) = p
{-# NOINLINE repSelectors #-}

-- | Select the vectors for the current rule.
repVectors :: RepView sig g r a b RepVector -> RepVectors sig g r a b
repVectors (RVVectors p) = p
{-# NOINLINE repVectors #-}

-- | Compare both derivations in the order of the left premises.
rcoUniqueWith ::
    CtxAgree g h ->
    (forall co a b c d. CoHas sig g co a b -> CoHas sig h co c d -> Eq2 a c b d) ->
    (forall r a b c d. RCoHas sig g r a b -> RCoHas sig h r c d -> Eq2 a c b d) ->
    (forall en r a b c d. RCoHas sig (en : g) r a b -> RCoHas sig (en : h) r c d -> Eq2 a c b d) ->
    (forall rs as bs cs ds. RCoList sig g rs as bs -> RCoList sig h rs cs ds -> Eq2 as cs bs ds) ->
    (forall rs roles roles' as bs cs ds. RCoArgs sig g rs roles as bs -> RCoArgs sig h rs roles' cs ds -> Eq2 as cs bs ds) ->
    RCoHas sig g rco t1 t2 ->
    RCoHas sig h rco u1 u2 ->
    Eq2 t1 u1 t2 u2
rcoUniqueWith _ _ _ _ _ _ (RCRefl _) right = repFixedCompare (repView right)
rcoUniqueWith ag _ _ _ _ _ (RCVar l1) right = case repTerms (repView right) of
    RVVar l2 -> case ctxAgreeLookup ag l1 l2 of
        Refl -> Eq2 Refl Refl
rcoUniqueWith _ _ child _ _ _ (RCCoArrRR d1) right = repUnaryCompare child d1 (repView right)
rcoUniqueWith _ _ child _ _ _ (RCCoArrLR d1) right = repUnaryCompare child d1 (repView right)
rcoUniqueWith _ _ child _ _ _ (RCSym d1) right = repUnaryCompare child d1 (repView right)
rcoUniqueWith _ _ child _ _ _ (RCTrans a1 b1) right = case repTerms (repView right) of
    RVTrans a2 b2 -> case child a1 a2 of
        Eq2 Refl _ -> case child b1 b2 of
            Eq2 _ Refl -> Eq2 Refl Refl
rcoUniqueWith _ nominal _ _ _ _ (RCSub d1) right = case repTerms (repView right) of
    RVSub d2 -> nominal d1 d2
rcoUniqueWith _ _ _ _ _ _ (RCNew l1 _) right = case repTerms (repView right) of
    RVNew l2 -> case lookupUnique l1 l2 of
        Refl -> Eq2 Refl Refl
rcoUniqueWith _ nominal child _ _ _ left@RCArr{} right = rcoArrCompare nominal child left (repBinders (repView right))
rcoUniqueWith _ _ _ child _ _ (RCAll _ _ _ _ d1) right = case repBinders (repView right) of
    RVAll d2 -> case child d1 d2 of
        Eq2 Refl Refl -> Eq2 Refl Refl
rcoUniqueWith _ nominal _ child _ _ (RCAllD tag1 m1 km1 _ k1 wk1 wl1 _ _ b1) right = case repBinders (repView right) of
    RVAllD tag2 m2 km2 k2 wk2 wl2 b2 -> case nominal m1 m2 of
        Eq2 Refl Refl -> case nominal (binderAll km1 tag1 wk1 wl1 k1) (binderAll km2 tag2 wk2 wl2 k2) of
            Eq2 Refl Refl -> case child b1 b2 of
                Eq2 Refl Refl -> Eq2 Refl Refl
rcoUniqueWith _ _ child _ _ _ (RCExists d1 _ _) right = repUnaryCompare child d1 (repView right)
rcoUniqueWith _ _ _ _ _ _ RCReplay{} right = repFixedCompare (repView right)
rcoUniqueWith _ _ _ _ _ _ RCPackKind{} right = repFixedCompare (repView right)
rcoUniqueWith _ _ _ _ _ _ RCPackField{} right = repFixedCompare (repView right)
rcoUniqueWith _ _ _ child _ _ left@RCPi{} right = rcoPiCompare child left (repBinders (repView right))
rcoUniqueWith _ nominal _ child _ _ left@RCPiD{} right = rcoPiDCompare nominal child left (repBinders (repView right))
rcoUniqueWith _ _ _ _ _ args (RCCon _ _ ds1 _ _) right = case repTerms (repView right) of
    RVCon ds2 -> case args ds1 ds2 of
        Eq2 Refl Refl -> Eq2 Refl Refl
rcoUniqueWith _ nominal child _ _ _ (RCApp f1 a1 _ _) right = case repTerms (repView right) of
    RVApp f2 a2 -> case child f1 f2 of
        Eq2 Refl Refl -> case nominal a1 a2 of
            Eq2 Refl Refl -> Eq2 Refl Refl
rcoUniqueWith _ _ child _ _ _ (RCFunDom v11 v12 d1) right = case repSelectors (repView right) of
    RVFunDom v21 v22 d2 -> case child d1 d2 of
        Eq2 Refl Refl -> case funViewUnique v11 v21 of
            Eq2 Refl _ -> case funViewUnique v12 v22 of
                Eq2 Refl _ -> Eq2 Refl Refl
rcoUniqueWith _ _ child _ _ _ (RCFunInst v11 v12 d1 _) right = case repSelectors (repView right) of
    RVFunInst v21 v22 d2 -> case child d1 d2 of
        Eq2 Refl Refl -> case funViewUnique v11 v21 of
            Eq2 _ Refl -> case funViewUnique v12 v22 of
                Eq2 _ Refl -> Eq2 Refl Refl
rcoUniqueWith _ _ child _ _ _ (RCDom d1) right = repUnaryCompare child d1 (repView right)
rcoUniqueWith _ _ child _ _ _ (RCSoloField _ _ d1) right = repUnaryCompare child d1 (repView right)
rcoUniqueWith _ _ child _ _ _ (RCCod d1) right = repUnaryCompare child d1 (repView right)
rcoUniqueWith _ _ child _ _ _ (RCInst d1 _) right = case repInsts (repView right) of
    RVInst d2 -> case child d1 d2 of
        Eq2 Refl Refl -> Eq2 Refl Refl
rcoUniqueWith _ _ child _ _ _ (RCInstK d1 _) right = case repInsts (repView right) of
    RVInstK d2 -> case child d1 d2 of
        Eq2 Refl Refl -> Eq2 Refl Refl
rcoUniqueWith _ _ child _ _ _ (RCInstArr _ d1 _) right = case repInsts (repView right) of
    RVInstArr d2 -> case child d1 d2 of
        Eq2 Refl Refl -> Eq2 Refl Refl
rcoUniqueWith _ _ child _ _ _ (RCPiDom d1) right = repUnaryCompare child d1 (repView right)
rcoUniqueWith _ _ child _ _ _ (RCInstR d1 _) right = case repInsts (repView right) of
    RVInstR d2 -> case child d1 d2 of
        Eq2 Refl Refl -> Eq2 Refl Refl
rcoUniqueWith _ _ child _ _ _ (RCCoInst d1 _) right = case repInsts (repView right) of
    RVCoInst d2 -> case child d1 d2 of
        Eq2 Refl Refl -> Eq2 Refl Refl
rcoUniqueWith _ _ child _ _ _ (RCCoInstR d1 _) right = case repInsts (repView right) of
    RVCoInstR d2 -> case child d1 d2 of
        Eq2 Refl Refl -> Eq2 Refl Refl
rcoUniqueWith _ _ child _ _ _ (RCField d1 e11 e12 ld1 lj1 _ _ _ _ i11 i12) right = case repSelectors (repView right) of
    RVField d2 e21 e22 ld2 lj2 i21 i22 ->
        case child d1 d2 of
            Eq2 Refl Refl -> case e11 of
                Refl -> case e21 of
                    Refl -> case e12 of
                        Refl -> case e22 of
                            Refl -> case lookupAlgUnique ld1 ld2 of
                                AlgEq Refl Refl -> case lookupUnique lj1 lj2 of
                                    Refl -> case i11 of
                                        Refl -> case i21 of
                                            Refl -> case i12 of
                                                Refl -> case i22 of
                                                    Refl -> Eq2 Refl Refl
rcoUniqueWith _ nominal child _ _ _ (RCSizeArr a1 b1 _ _ _ _) right = case repTerms (repView right) of
    RVSizeArr a2 b2 -> case nominal a1 a2 of
        Eq2 Refl Refl -> case child b1 b2 of
            Eq2 Refl Refl -> Eq2 Refl Refl
rcoUniqueWith _ _ child _ _ _ (RCSizeArrCod d1) right = repUnaryCompare child d1 (repView right)
rcoUniqueWith _ _ _ _ list _ (RCUTuple d1 _ _) right = case repVectors (repView right) of
    RVUTuple d2 -> case list d1 d2 of
        Eq2 Refl Refl -> Eq2 Refl Refl
rcoUniqueWith _ _ child _ _ _ (RCUTupleElem d1 l11 l12) right = case repVectors (repView right) of
    RVUTupleElem d2 l21 l22 -> case child d1 d2 of
        Eq2 Refl Refl -> case lookupUnique l11 l21 of
            Refl -> case lookupUnique l12 l22 of
                Refl -> Eq2 Refl Refl
rcoUniqueWith _ _ _ _ list _ (RCUSum d1 _ _) right = case repVectors (repView right) of
    RVUSum d2 -> case list d1 d2 of
        Eq2 Refl Refl -> Eq2 Refl Refl
rcoUniqueWith _ _ child _ _ _ (RCUSumElem d1 l11 l12) right = case repVectors (repView right) of
    RVUSumElem d2 l21 l22 -> case child d1 d2 of
        Eq2 Refl Refl -> case lookupUnique l11 l21 of
            Refl -> case lookupUnique l12 l22 of
                Refl -> Eq2 Refl Refl
{-# NOINLINE rcoUniqueWith #-}

-- | Check the runtime premises on the left before the right witness.
rcoArrCompare ::
    (forall co a b c d. CoHas sig g co a b -> CoHas sig h co c d -> Eq2 a c b d) ->
    (forall r a b c d. RCoHas sig g r a b -> RCoHas sig h r c d -> Eq2 a c b d) ->
    RCoHas sig g (RCoArr tm mf mp a b) t1 t2 ->
    RepBinders sig h (RCoArr tm mf mp a b) u1 u2 ->
    Eq2 t1 u1 t2 u2
rcoArrCompare nominal child (RCArr m1 p1 _ _ a1 a1rt@RuntimeType{} _ b1 b1rt@RuntimeType{} _) right = case right of
    RVArr m2 p2 a2 a2rt@RuntimeType{} b2 b2rt@RuntimeType{} ->
        case nominal p1 p2 of
            Eq2 Refl Refl -> case child a1 a2 of
                Eq2 Refl Refl -> case child b1 b2 of
                    Eq2 Refl Refl -> case nominal (runtimeArrow m1 a1rt) (runtimeArrow m2 a2rt) of
                        Eq2 Refl _ -> case nominal (runtimeArrow m1 b1rt) (runtimeArrow m2 b2rt) of
                            Eq2 Refl _ -> Eq2 Refl Refl
{-# NOINLINE rcoArrCompare #-}

-- | Compare the retained function premises at a fixed syntax index.
rcoPiCompare ::
    (forall en c x y u v. RCoHas sig (en : g) c x y -> RCoHas sig (en : h) c u v -> Eq2 x u y v) ->
    RCoHas sig g (RCoPi tm vl vr mp a r) t1 t2 ->
    RepBinders sig h (RCoPi tm vl vr mp a r) u1 u2 ->
    Eq2 t1 u1 t2 u2
rcoPiCompare child (RCPi _ _ _ _ _ d1) right = case right of
    RVPi d2 -> case child d1 d2 of
        Eq2 Refl Refl -> Eq2 Refl Refl
{-# NOINLINE rcoPiCompare #-}

-- | Compare the dependent retained function premises at a fixed syntax index.
rcoPiDCompare ::
    (forall co a b c d. CoHas sig g co a b -> CoHas sig h co c d -> Eq2 a c b d) ->
    (forall en c x y u v. RCoHas sig (en : g) c x y -> RCoHas sig (en : h) c u v -> Eq2 x u y v) ->
    RCoHas sig g (RCoPiD tm vl vr mp a r) t1 t2 ->
    RepBinders sig h (RCoPiD tm vl vr mp a r) u1 u2 ->
    Eq2 t1 u1 t2 u2
rcoPiDCompare nominal child (RCPiD _ p1 _ _ a1 _ _ _ _ b1) right = case right of
    RVPiD p2 a2 b2 -> case nominal p1 p2 of
        Eq2 Refl Refl -> case nominal a1 a2 of
            Eq2 Refl Refl -> case child b1 b2 of
                Eq2 Refl Refl -> Eq2 Refl Refl
{-# NOINLINE rcoPiDCompare #-}

-- | Compare representational lists with the given head and tail proofs.
rcoListUniqueWith ::
    (forall co a b c d. RCoHas sig g1 co a b -> RCoHas sig g2 co c d -> Eq2 a c b d) ->
    (forall cs as bs xs ys. RCoList sig g1 cs as bs -> RCoList sig g2 cs xs ys -> Eq2 as xs bs ys) ->
    RCoList sig g1 rcos ts1 us1 ->
    RCoList sig g2 rcos ts2 us2 ->
    Eq2 ts1 ts2 us1 us2
rcoListUniqueWith _ _ RCoListNil RCoListNil = Eq2 Refl Refl
rcoListUniqueWith representational rest (RCoListCons c1 r1) (RCoListCons c2 r2) = case representational c1 c2 of
    Eq2 Refl Refl -> case rest r1 r2 of
        Eq2 Refl Refl -> Eq2 Refl Refl
{-# NOINLINE rcoListUniqueWith #-}

-- | Representational coercion list endpoints are unique across agreeing contexts.
rcoListUniqueAgree :: CtxAgree g1 g2 -> RCoList sig g1 rcos ts1 us1 -> RCoList sig g2 rcos ts2 us2 -> Eq2 ts1 ts2 us1 us2
rcoListUniqueAgree ag left right =
    rcoListUniqueWith (\l r -> rcoUniqueAgree ag l r) (\l r -> rcoListUniqueAgree ag l r) left right

-- | Compare role-tagged arguments. See Note [Coercion list comparisons].
rcoArgsUniqueWith ::
    (forall co a b c d. CoHas sig g1 co a b -> CoHas sig g2 co c d -> Eq2 a c b d) ->
    (forall co a b c d. RCoHas sig g1 co a b -> RCoHas sig g2 co c d -> Eq2 a c b d) ->
    (forall cs rs ss as bs xs ys. RCoArgs sig g1 cs rs as bs -> RCoArgs sig g2 cs ss xs ys -> Eq2 as xs bs ys) ->
    RCoArgs sig g1 rargs rs1 ts1 us1 ->
    RCoArgs sig g2 rargs rs2 ts2 us2 ->
    Eq2 ts1 ts2 us1 us2
rcoArgsUniqueWith _ _ _ RCoArgsNil RCoArgsNil = Eq2 Refl Refl
rcoArgsUniqueWith nominal _ rest (RCoArgsNom c1 r1) (RCoArgsNom c2 r2) = case nominal c1 c2 of
    Eq2 Refl Refl -> case rest r1 r2 of
        Eq2 Refl Refl -> Eq2 Refl Refl
rcoArgsUniqueWith _ representational rest (RCoArgsRep c1 r1) (RCoArgsRep c2 r2) = case representational c1 c2 of
    Eq2 Refl Refl -> case rest r1 r2 of
        Eq2 Refl Refl -> Eq2 Refl Refl
rcoArgsUniqueWith _ _ rest (RCoArgsPhant r1) (RCoArgsPhant r2) = case rest r1 r2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
{-# NOINLINE rcoArgsUniqueWith #-}

-- | Representational coercion argument list endpoints are unique across agreeing contexts.
rcoArgsUniqueAgree :: CtxAgree g1 g2 -> RCoArgs sig g1 rargs rs1 ts1 us1 -> RCoArgs sig g2 rargs rs2 ts2 us2 -> Eq2 ts1 ts2 us1 us2
rcoArgsUniqueAgree ag left right =
    rcoArgsUniqueWith
        (\l r -> coUniqueAgree ag l r)
        (\l r -> rcoUniqueAgree ag l r)
        (\l r -> rcoArgsUniqueAgree ag l r)
        left
        right

-- | Kind coercion endpoints are unique in every context @g@.
kcoUnique :: KCoHas sig g kco k1 k2 -> KCoHas sig g kco j1 j2 -> Eq2 k1 j1 k2 j2
kcoUnique left right = kcoBy tyUnique coUnique rcoUnique left right

-- | Nominal coercion endpoints are unique in every context @g@.
coUnique :: CoHas sig g co t1 t2 -> CoHas sig g co u1 u2 -> Eq2 t1 u1 t2 u2
coUnique = coUniqueAgree CtxAgreeRefl

-- | Nominal coercion argument list endpoints are unique in every context @g@.
coArgsUnique :: CoArgs sig g kos ts1 us1 -> CoArgs sig g kos ts2 us2 -> Eq2 ts1 ts2 us1 us2
coArgsUnique left right = coArgsUniqueWith coUnique (\l r -> coArgsUnique l r) left right

-- | Representational coercion endpoints are unique in every context @g@.
rcoUnique :: RCoHas sig g rco t1 t2 -> RCoHas sig g rco u1 u2 -> Eq2 t1 u1 t2 u2
rcoUnique left right = rcoBy coUniqueAgree CtxAgreeRefl left right

-- | Representational coercion list endpoints are unique in every context @g@.
rcoListUnique :: RCoList sig g rcos ts1 us1 -> RCoList sig g rcos ts2 us2 -> Eq2 ts1 ts2 us1 us2
rcoListUnique left right = rcoListBy coUniqueAgree CtxAgreeRefl left right

-- | Representational coercion argument list endpoints are unique in every context @g@.
rcoArgsUnique :: RCoArgs sig g rargs rs1 ts1 us1 -> RCoArgs sig g rargs rs2 ts2 us2 -> Eq2 ts1 ts2 us1 us2
rcoArgsUnique left right = rcoArgsBy coUniqueAgree CtxAgreeRefl left right

-- | Directed sub-multiplicity coercion endpoints are unique across agreeing contexts.
subMultUniqueAgree :: CtxAgree g1 g2 -> SubMultHas sig g1 sc t1 t2 -> SubMultHas sig g2 sc u1 u2 -> Eq2 t1 u1 t2 u2
subMultUniqueAgree _ SMRefl SMRefl = Eq2 Refl Refl
subMultUniqueAgree _ SMOne{} SMOne{} = Eq2 Refl Refl
subMultUniqueAgree ag (SMArr _ _ _ _ _ _ a1 b1) (SMArr _ _ _ _ _ _ a2 b2) =
    case subMultUniqueAgree ag a1 a2 of
        Eq2 Refl Refl -> case subMultUniqueAgree ag b1 b2 of
            Eq2 Refl Refl -> Eq2 Refl Refl
subMultUniqueAgree ag (SMAll _ _ _ _ d1) (SMAll _ _ _ _ d2) = case subMultUniqueAgree (CtxAgreeCons ag) d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
subMultUniqueAgree ag (SMPi _ _ _ _ _ _ d1) (SMPi _ _ _ _ _ _ d2) = case subMultUniqueAgree (CtxAgreeCons ag) d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
subMultUniqueAgree ag (SMTrans a1 b1) (SMTrans a2 b2) = case subMultUniqueAgree ag a1 a2 of
    Eq2 Refl _ -> case subMultUniqueAgree ag b1 b2 of
        Eq2 _ Refl -> Eq2 Refl Refl

-- | Directed sub-multiplicity coercion endpoints are unique in every context @g@.
subMultUnique :: SubMultHas sig g sc t1 t2 -> SubMultHas sig g sc u1 u2 -> Eq2 t1 u1 t2 u2
subMultUnique left right = subMultUniqueAgree CtxAgreeRefl left right

{- Note [Size-order comparison]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Match the left witness before inspecting the right witness. The right view
keeps only the premises needed for the comparison and leaves their fields
lazy. Its class index lets each comparison match the permitted view
constructors without repeating the full SizeOrdHas case.

For a cast, compare the child predicates first. Distinct predicate
constructors give the empty case. When the predicate constructors agree,
compare the left endpoints before the right endpoints.
-}

-- | Size-ordering evidence predicates are unique across agreeing contexts.
sizeOrdUniqueAgree :: CtxAgree g1 g2 -> SizeOrdHas sig g1 ev p1 -> SizeOrdHas sig g2 ev p2 -> p1 :~: p2
sizeOrdUniqueAgree ag (SO_Var l1) right = sizeOrdLookupCompare ag l1 (sizeOrdView right)
sizeOrdUniqueAgree ag (SO_CastLt d1 a1 b1 _ _) right = sizeOrdLtCompare (\ctx l r -> sizeOrdUniqueAgree ctx l r) (\ctx l r -> coUniqueAgree ctx l r) ag d1 a1 b1 (sizeOrdView right)
sizeOrdUniqueAgree ag (SO_CastLe d1 a1 b1 _ _) right = sizeOrdLeCompare (\ctx l r -> sizeOrdUniqueAgree ctx l r) (\ctx l r -> coUniqueAgree ctx l r) ag d1 a1 b1 (sizeOrdView right)
sizeOrdUniqueAgree _ (SO_ReflLe _) right = sizeOrdLeafCompare (sizeOrdView right)
sizeOrdUniqueAgree _ (SO_ZeroLe _) right = sizeOrdLeafCompare (sizeOrdView right)
sizeOrdUniqueAgree _ (SO_UpLt _) right = sizeOrdLeafCompare (sizeOrdView right)
sizeOrdUniqueAgree ag (SO_TransLe a1 b1) right = sizeOrdBinaryCompare (\ctx l r -> sizeOrdUniqueAgree ctx l r) ag a1 b1 (sizeOrdView right)
sizeOrdUniqueAgree ag (SO_TransLt a1 b1) right = sizeOrdBinaryCompare (\ctx l r -> sizeOrdUniqueAgree ctx l r) ag a1 b1 (sizeOrdView right)
sizeOrdUniqueAgree ag (SO_TransLtLe a1 b1) right = sizeOrdBinaryCompare (\ctx l r -> sizeOrdUniqueAgree ctx l r) ag a1 b1 (sizeOrdView right)
sizeOrdUniqueAgree ag (SO_TransLeLt a1 b1) right = sizeOrdBinaryCompare (\ctx l r -> sizeOrdUniqueAgree ctx l r) ag a1 b1 (sizeOrdView right)
sizeOrdUniqueAgree ag (SO_LtToLe d1) right = sizeOrdUnaryCompare (\ctx l r -> sizeOrdUniqueAgree ctx l r) ag d1 (sizeOrdView right)
sizeOrdUniqueAgree ag (SO_UpMonoLe d1) right = sizeOrdUnaryCompare (\ctx l r -> sizeOrdUniqueAgree ctx l r) ag d1 (sizeOrdView right)
sizeOrdUniqueAgree ag (SO_UpMonoLt d1) right = sizeOrdUnaryCompare (\ctx l r -> sizeOrdUniqueAgree ctx l r) ag d1 (sizeOrdView right)
sizeOrdUniqueAgree ag (SO_LtUp d1) right = sizeOrdUnaryCompare (\ctx l r -> sizeOrdUniqueAgree ctx l r) ag d1 (sizeOrdView right)
sizeOrdUniqueAgree ag (SO_UpLe d1) right = sizeOrdUnaryCompare (\ctx l r -> sizeOrdUniqueAgree ctx l r) ag d1 (sizeOrdView right)
sizeOrdUniqueAgree _ (SO_MaxL _ _) right = sizeOrdLeafCompare (sizeOrdView right)
sizeOrdUniqueAgree _ (SO_MaxR _ _) right = sizeOrdLeafCompare (sizeOrdView right)
sizeOrdUniqueAgree ag (SO_MaxLubLe a1 b1) right = sizeOrdBinaryCompare (\ctx l r -> sizeOrdUniqueAgree ctx l r) ag a1 b1 (sizeOrdView right)
sizeOrdUniqueAgree ag (SO_MaxLubLt a1 b1) right = sizeOrdBinaryCompare (\ctx l r -> sizeOrdUniqueAgree ctx l r) ag a1 b1 (sizeOrdView right)
sizeOrdUniqueAgree _ (SO_FinInf _) right = sizeOrdLeafCompare (sizeOrdView right)
sizeOrdUniqueAgree _ (SO_LeInf _) right = sizeOrdLeafCompare (sizeOrdView right)
sizeOrdUniqueAgree _ (SO_ExtZeroLe _) right = sizeOrdLeafCompare (sizeOrdView right)
sizeOrdUniqueAgree ag (SO_FinMonoLe d1) right = sizeOrdUnaryCompare (\ctx l r -> sizeOrdUniqueAgree ctx l r) ag d1 (sizeOrdView right)
sizeOrdUniqueAgree ag (SO_FinUnpackLe d1) right = sizeOrdUnaryCompare (\ctx l r -> sizeOrdUniqueAgree ctx l r) ag d1 (sizeOrdView right)
sizeOrdUniqueAgree ag (SO_FinLt d1) right = sizeOrdUnaryCompare (\ctx l r -> sizeOrdUniqueAgree ctx l r) ag d1 (sizeOrdView right)
sizeOrdUniqueAgree ag (SO_FinUnpackLt d1) right = sizeOrdUnaryCompare (\ctx l r -> sizeOrdUniqueAgree ctx l r) ag d1 (sizeOrdView right)
sizeOrdUniqueAgree ag (SO_ExtLtToLe d1) right = sizeOrdUnaryCompare (\ctx l r -> sizeOrdUniqueAgree ctx l r) ag d1 (sizeOrdView right)
sizeOrdUniqueAgree ag (SO_ExtUpLe d1) right = sizeOrdUnaryCompare (\ctx l r -> sizeOrdUniqueAgree ctx l r) ag d1 (sizeOrdView right)
sizeOrdUniqueAgree ag (SO_ExtLtToUpLe d1) right = sizeOrdUnaryCompare (\ctx l r -> sizeOrdUniqueAgree ctx l r) ag d1 (sizeOrdView right)
sizeOrdUniqueAgree ag (SO_ExtMaxLubLe a1 b1) right = sizeOrdBinaryCompare (\ctx l r -> sizeOrdUniqueAgree ctx l r) ag a1 b1 (sizeOrdView right)

type SizeOrdComparison sig =
    forall g1 g2 ev p q. CtxAgree g1 g2 -> SizeOrdHas sig g1 ev p -> SizeOrdHas sig g2 ev q -> p :~: q

type SizeOrdNominalComparison sig =
    forall g1 g2 co a b c d. CtxAgree g1 g2 -> CoHas sig g1 co a b -> CoHas sig g2 co c d -> Eq2 a c b d

-- | Compare the type of the same size-order variable.
sizeOrdLookupCompare ::
    CtxAgree g1 g2 ->
    LookupEntry g1 x (ESizeOrd p) ->
    SizeOrdView sig g2 ev q (OrderLookup x) ->
    p :~: q
sizeOrdLookupCompare ag l1 (OrderLookupView l2) = case ctxAgreeLookup ag l1 l2 of Refl -> Refl
{-# NOINLINE sizeOrdLookupCompare #-}

-- | Use the result fixed by a size-order expression.
sizeOrdLeafCompare :: SizeOrdView sig g ev q (OrderLeaf p) -> p :~: q
sizeOrdLeafCompare OrderLeafView = Refl
{-# NOINLINE sizeOrdLeafCompare #-}

-- | Compare a unary proof by comparing its child.
sizeOrdUnaryCompare ::
    SizeOrdComparison sig ->
    CtxAgree g1 g2 ->
    SizeOrdHas sig g1 child p ->
    SizeOrdView sig g2 ev q (OrderUnary child) ->
    OrderUnaryResult ev p :~: q
sizeOrdUnaryCompare compareOrd ag left (OrderUnaryView right) =
    case compareOrd ag left right of Refl -> Refl
{-# NOINLINE sizeOrdUnaryCompare #-}

-- | Compare a binary proof by comparing its two children in order.
sizeOrdBinaryCompare ::
    SizeOrdComparison sig ->
    CtxAgree g1 g2 ->
    SizeOrdHas sig g1 e1 p1 ->
    SizeOrdHas sig g1 e2 p2 ->
    SizeOrdView sig g2 ev q (OrderBinary e1 e2) ->
    OrderBinaryResult ev p1 p2 :~: q
sizeOrdBinaryCompare compareOrd ag left1 left2 (OrderBinaryView right1 right2) =
    case compareOrd ag left1 right1 of
        Refl -> case compareOrd ag left2 right2 of Refl -> Refl
{-# NOINLINE sizeOrdBinaryCompare #-}

-- | Compare a strict cast with the two possible right casts.
sizeOrdLtCompare ::
    SizeOrdComparison sig ->
    SizeOrdNominalComparison sig ->
    CtxAgree g1 g2 ->
    SizeOrdHas sig g1 e (TSizeLt s i j) ->
    CoHas sig g1 a i i2 ->
    CoHas sig g1 b j j2 ->
    SizeOrdView sig g2 ev q (OrderCast e a b) ->
    TSizeLt s i2 j2 :~: q
sizeOrdLtCompare compareOrd compareCo ag d1 a1 b1 right = case right of
    OrderLtView d2 a2 b2 -> case compareOrd ag d1 d2 of
        Refl -> case compareCo ag a1 a2 of
            Eq2 _ Refl -> case compareCo ag b1 b2 of
                Eq2 _ Refl -> Refl
    OrderLeView d2 _ _ -> case compareOrd ag d1 d2 of {}
{-# NOINLINE sizeOrdLtCompare #-}

-- | Compare a non-strict cast with the two possible right casts.
sizeOrdLeCompare ::
    SizeOrdComparison sig ->
    SizeOrdNominalComparison sig ->
    CtxAgree g1 g2 ->
    SizeOrdHas sig g1 e (TSizeLe s i j) ->
    CoHas sig g1 a i i2 ->
    CoHas sig g1 b j j2 ->
    SizeOrdView sig g2 ev q (OrderCast e a b) ->
    TSizeLe s i2 j2 :~: q
sizeOrdLeCompare compareOrd compareCo ag d1 a1 b1 right = case right of
    OrderLtView d2 _ _ -> case compareOrd ag d1 d2 of {}
    OrderLeView d2 a2 b2 -> case compareOrd ag d1 d2 of
        Refl -> case compareCo ag a1 a2 of
            Eq2 _ Refl -> case compareCo ag b1 b2 of
                Eq2 _ Refl -> Refl
{-# NOINLINE sizeOrdLeCompare #-}

-- | Categorize the premises needed to compare a size-order proof.
data OrderShape
    = OrderLookup Nat
    | OrderLeaf Ty
    | OrderUnary SizeOrdEv
    | OrderBinary SizeOrdEv SizeOrdEv
    | OrderCast SizeOrdEv Co Co

type family OrderClass (ev :: SizeOrdEv) :: OrderShape where
    OrderClass (SOrdVar x) = OrderLookup x
    OrderClass (SOrdCast ev c1 c2) = OrderCast ev c1 c2
    OrderClass (SOrdReflLe s i) = OrderLeaf (TSizeLe s i i)
    OrderClass (SOrdZeroLe i) = OrderLeaf (TSizeLe SortSize TSize0 i)
    OrderClass (SOrdUpLt i) = OrderLeaf (TSizeLt SortSize i (TSizeUp i))
    OrderClass (SOrdTransLe _ e1 e2) = OrderBinary e1 e2
    OrderClass (SOrdTransLt _ e1 e2) = OrderBinary e1 e2
    OrderClass (SOrdTransLtLe _ e1 e2) = OrderBinary e1 e2
    OrderClass (SOrdTransLeLt _ e1 e2) = OrderBinary e1 e2
    OrderClass (SOrdLtToLe e) = OrderUnary e
    OrderClass (SOrdUpMonoLe e) = OrderUnary e
    OrderClass (SOrdUpMonoLt e) = OrderUnary e
    OrderClass (SOrdLtUp e) = OrderUnary e
    OrderClass (SOrdUpLe e) = OrderUnary e
    OrderClass (SOrdMaxL i j) = OrderLeaf (TSizeLe SortSize i (TSizeMax i j))
    OrderClass (SOrdMaxR i j) = OrderLeaf (TSizeLe SortSize j (TSizeMax i j))
    OrderClass (SOrdMaxLubLe e1 e2) = OrderBinary e1 e2
    OrderClass (SOrdMaxLubLt _ e1 e2) = OrderBinary e1 e2
    OrderClass (SOrdFinInf i) = OrderLeaf (TSizeLt SortExtSize i TSizeInfty)
    OrderClass (SOrdLeInf x) = OrderLeaf (TSizeLe SortExtSize x TSizeInfty)
    OrderClass (SOrdExtZeroLe x) = OrderLeaf (TSizeLe SortExtSize (TSizeFin TSize0) x)
    OrderClass (SOrdFinMonoLe e) = OrderUnary e
    OrderClass (SOrdFinUnpackLe e) = OrderUnary e
    OrderClass (SOrdFinLt e) = OrderUnary e
    OrderClass (SOrdFinUnpackLt e) = OrderUnary e
    OrderClass (SOrdExtLtToLe e) = OrderUnary e
    OrderClass (SOrdExtUpLe e) = OrderUnary e
    OrderClass (SOrdExtLtToUpLe e) = OrderUnary e
    OrderClass (SOrdExtMaxLubLe e1 e2) = OrderBinary e1 e2

type family OrderUnaryResult (ev :: SizeOrdEv) (p :: Ty) :: Ty where
    OrderUnaryResult (SOrdLtToLe e) (TSizeLt SortSize i j) = (TSizeLe SortSize i j)
    OrderUnaryResult (SOrdUpMonoLe e) (TSizeLe SortSize i j) = (TSizeLe SortSize (TSizeUp i) (TSizeUp j))
    OrderUnaryResult (SOrdUpMonoLt e) (TSizeLt SortSize i j) = (TSizeLt SortSize (TSizeUp i) (TSizeUp j))
    OrderUnaryResult (SOrdLtUp e) (TSizeLt SortSize i (TSizeUp j)) = (TSizeLe SortSize i j)
    OrderUnaryResult (SOrdUpLe e) (TSizeLe SortSize (TSizeUp i) j) = (TSizeLt SortSize i j)
    OrderUnaryResult (SOrdFinMonoLe e) (TSizeLe SortSize i j) = (TSizeLe SortExtSize (TSizeFin i) (TSizeFin j))
    OrderUnaryResult (SOrdFinUnpackLe e) (TSizeLe SortExtSize (TSizeFin i) (TSizeFin j)) = (TSizeLe SortSize i j)
    OrderUnaryResult (SOrdFinLt e) (TSizeLt SortSize i j) = (TSizeLt SortExtSize i (TSizeFin j))
    OrderUnaryResult (SOrdFinUnpackLt e) (TSizeLt SortExtSize i (TSizeFin j)) = (TSizeLt SortSize i j)
    OrderUnaryResult (SOrdExtLtToLe e) (TSizeLt SortExtSize i x) = (TSizeLe SortExtSize (TSizeFin i) x)
    OrderUnaryResult (SOrdExtUpLe e) (TSizeLe SortExtSize (TSizeFin (TSizeUp i)) x) = (TSizeLt SortExtSize i x)
    OrderUnaryResult (SOrdExtLtToUpLe e) (TSizeLt SortExtSize i x) = (TSizeLe SortExtSize (TSizeFin (TSizeUp i)) x)

type family OrderBinaryResult (ev :: SizeOrdEv) (p :: Ty) (q :: Ty) :: Ty where
    OrderBinaryResult (SOrdTransLe s e1 e2) (TSizeLe s i j) (TSizeLe s j m) = (TSizeLe s i m)
    OrderBinaryResult (SOrdTransLt s e1 e2) (TSizeLt SortSize i j) (TSizeLt s j m) = (TSizeLt s i m)
    OrderBinaryResult (SOrdTransLtLe s e1 e2) (TSizeLt s i j) (TSizeLe s j m) = (TSizeLt s i m)
    OrderBinaryResult (SOrdTransLeLt s e1 e2) (TSizeLe SortSize i j) (TSizeLt s j m) = (TSizeLt s i m)
    OrderBinaryResult (SOrdMaxLubLe e1 e2) (TSizeLe SortSize i m) (TSizeLe SortSize j m) = (TSizeLe SortSize (TSizeMax i j) m)
    OrderBinaryResult (SOrdMaxLubLt s e1 e2) (TSizeLt s i m) (TSizeLt s j m) = (TSizeLt s (TSizeMax i j) m)
    OrderBinaryResult (SOrdExtMaxLubLe e1 e2) (TSizeLe SortExtSize (TSizeFin i) x) (TSizeLe SortExtSize (TSizeFin j) x) = (TSizeLe SortExtSize (TSizeFin (TSizeMax i j)) x)

-- | Get the premises needed for the right side without demanding any field.
data SizeOrdView (sig :: Sig) (g :: List Entry) (ev :: SizeOrdEv) (p :: Ty) (shape :: OrderShape) where
    OrderLookupView :: LookupEntry g x (ESizeOrd p) -> SizeOrdView sig g ev p (OrderLookup x)
    OrderLeafView :: SizeOrdView sig g ev p (OrderLeaf p)
    OrderUnaryView :: SizeOrdHas sig g e p -> SizeOrdView sig g ev (OrderUnaryResult ev p) (OrderUnary e)
    OrderBinaryView ::
        SizeOrdHas sig g e1 p ->
        SizeOrdHas sig g e2 q ->
        SizeOrdView sig g ev (OrderBinaryResult ev p q) (OrderBinary e1 e2)
    OrderLtView ::
        SizeOrdHas sig g e (TSizeLt s i j) ->
        CoHas sig g a i i2 ->
        CoHas sig g b j j2 ->
        SizeOrdView sig g ev (TSizeLt s i2 j2) (OrderCast e a b)
    OrderLeView ::
        SizeOrdHas sig g e (TSizeLe s i j) ->
        CoHas sig g a i i2 ->
        CoHas sig g b j j2 ->
        SizeOrdView sig g ev (TSizeLe s i2 j2) (OrderCast e a b)

-- | Match the right evidence once.
sizeOrdView :: SizeOrdHas sig g ev p -> SizeOrdView sig g ev p (OrderClass ev)
sizeOrdView (SO_Var lookup) = OrderLookupView lookup
sizeOrdView (SO_CastLt child left right _ _) = OrderLtView child left right
sizeOrdView (SO_CastLe child left right _ _) = OrderLeView child left right
sizeOrdView (SO_ReflLe _) = OrderLeafView
sizeOrdView (SO_ZeroLe _) = OrderLeafView
sizeOrdView (SO_UpLt _) = OrderLeafView
sizeOrdView (SO_TransLe left right) = OrderBinaryView left right
sizeOrdView (SO_TransLt left right) = OrderBinaryView left right
sizeOrdView (SO_TransLtLe left right) = OrderBinaryView left right
sizeOrdView (SO_TransLeLt left right) = OrderBinaryView left right
sizeOrdView (SO_LtToLe child) = OrderUnaryView child
sizeOrdView (SO_UpMonoLe child) = OrderUnaryView child
sizeOrdView (SO_UpMonoLt child) = OrderUnaryView child
sizeOrdView (SO_LtUp child) = OrderUnaryView child
sizeOrdView (SO_UpLe child) = OrderUnaryView child
sizeOrdView (SO_MaxL _ _) = OrderLeafView
sizeOrdView (SO_MaxR _ _) = OrderLeafView
sizeOrdView (SO_MaxLubLe left right) = OrderBinaryView left right
sizeOrdView (SO_MaxLubLt left right) = OrderBinaryView left right
sizeOrdView (SO_FinInf _) = OrderLeafView
sizeOrdView (SO_LeInf _) = OrderLeafView
sizeOrdView (SO_ExtZeroLe _) = OrderLeafView
sizeOrdView (SO_FinMonoLe child) = OrderUnaryView child
sizeOrdView (SO_FinUnpackLe child) = OrderUnaryView child
sizeOrdView (SO_FinLt child) = OrderUnaryView child
sizeOrdView (SO_FinUnpackLt child) = OrderUnaryView child
sizeOrdView (SO_ExtLtToLe child) = OrderUnaryView child
sizeOrdView (SO_ExtUpLe child) = OrderUnaryView child
sizeOrdView (SO_ExtLtToUpLe child) = OrderUnaryView child
sizeOrdView (SO_ExtMaxLubLe left right) = OrderBinaryView left right
{-# NOINLINE sizeOrdView #-}

-- | Size-ordering evidence predicates are unique in every context @g@.
sizeOrdUnique :: SizeOrdHas sig g ev p1 -> SizeOrdHas sig g ev p2 -> p1 :~: p2
sizeOrdUnique = sizeOrdUniqueAgree CtxAgreeRefl

{- Note [Delayed endpoint comparison]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The family in a 'SubDelay' fixes the matchability of its 'TDelayed'
endpoint. Both comparisons below use the same subtyping rules. Inside the
mutual typing proof, compare the given family derivations directly. A call
on a constructed coercion would lose the structural decrease there.

For the separate same-context proof use 'CoDelayed' at size zero.
'KSize0' supplies the size premise independently of the family kind.
Both proofs have the same coercion syntax, which names the family but
omits its matchability. Equality of the left endpoints thus identifies
the flags by injectivity of 'TDelayed'. The result holds at any size.
This uses nominal endpoint uniqueness, as for 'SubCast'. The nominal
proof compares the same family twice. It leaves the flag derivation
and the ordering and pointwise evidence lazy.
-}

-- | Build reflexive delayed congruence at size zero.
delayFamilyRefl ::
    HasKind sig g mf (KVal TMatchability) ->
    HasKind sig g f (KFun mf (KVal TSize) KType) ->
    CoHas
        sig
        g
        (CoDelayed SortSize (CoRefl TSize0) (CoRefl f))
        (TDelayed SortSize mf TSize0 f)
        (TDelayed SortSize mf TSize0 f)
delayFamilyRefl km kf = CDelayed (CRefl KSize0) (CRefl kf) km km KSize0 KSize0 kf kf

-- | Compare subtyping endpoints with the supplied family, cast and child comparisons.
sizeSubUniqueWith ::
    CtxAgree g1 g2 ->
    ( forall mf1 mf2 f.
      HasKind sig g1 mf1 (KVal TMatchability) ->
      HasKind sig g2 mf2 (KVal TMatchability) ->
      HasKind sig g1 f (KFun mf1 (KVal TSize) KType) ->
      HasKind sig g2 f (KFun mf2 (KVal TSize) KType) ->
      mf1 :~: mf2
    ) ->
    (forall co a b c d. CoHas sig g1 co a b -> CoHas sig g2 co c d -> Eq2 a c b d) ->
    (forall ev a b c d. SizeSubHas sig g1 ev a b -> SizeSubHas sig g2 ev c d -> Eq2 a c b d) ->
    SizeSubHas sig g1 sc a1 b1 ->
    SizeSubHas sig g2 sc a2 b2 ->
    Eq2 a1 a2 b1 b2
sizeSubUniqueWith ag _ _ _ (SSubVarEv l1) (SSubVarEv l2) = case ctxAgreeLookup ag l1 l2 of Refl -> Eq2 Refl Refl
sizeSubUniqueWith _ _ nominal _ (SSubCast _ c1 _ _ _) (SSubCast _ c2 _ _ _) = case nominal c1 c2 of
    Eq2 _ Refl -> Eq2 Refl Refl
sizeSubUniqueWith _ _ _ _ (SSubRefl _) (SSubRefl _) = Eq2 Refl Refl
sizeSubUniqueWith _ _ _ child (SSubTrans a1 b1) (SSubTrans a2 b2) = case child a1 a2 of
    Eq2 Refl _ -> case child b1 b2 of
        Eq2 _ Refl -> Eq2 Refl Refl
sizeSubUniqueWith _ _ _ child (SSubFun _ _ _ _ _ _ a1 b1) (SSubFun _ _ _ _ _ _ a2 b2) = case child a1 a2 of
    Eq2 Refl Refl -> case child b1 b2 of
        Eq2 Refl Refl -> Eq2 Refl Refl
sizeSubUniqueWith _ match _ _ (SSubDelay m1 n1 _ _ kf1 kh1 _ _) (SSubDelay m2 n2 _ _ kf2 kh2 _ _) = case match m1 m2 kf1 kf2 of
    Refl -> case match n1 n2 kh1 kh2 of
        Refl -> Eq2 Refl Refl
sizeSubUniqueWith _ _ _ _ SSubCov{} SSubCov{} = Eq2 Refl Refl
sizeSubUniqueWith _ _ _ _ SSubContra{} SSubContra{} = Eq2 Refl Refl
{-# NOINLINE sizeSubUniqueWith #-}

-- | Size-subtyping evidence endpoints are unique across agreeing contexts.
sizeSubUniqueAgree :: CtxAgree g1 g2 -> SizeSubHas sig g1 sc a1 b1 -> SizeSubHas sig g2 sc a2 b2 -> Eq2 a1 a2 b1 b2
sizeSubUniqueAgree ag left right =
    sizeSubUniqueWith
        ag
        (\_ _ l r -> case kindUniqueAgree ag l r of Refl -> Refl)
        (\l r -> coUniqueAgree ag l r)
        (\l r -> sizeSubUniqueAgree ag l r)
        left
        right

-- | Size-subtyping evidence endpoints are unique in every context @g@.
sizeSubUnique :: SizeSubHas sig g sc a1 b1 -> SizeSubHas sig g sc a2 b2 -> Eq2 a1 a2 b1 b2
sizeSubUnique left right =
    sizeSubUniqueWith
        CtxAgreeRefl
        (\m1 m2 l r -> case coUniqueAgree CtxAgreeRefl (delayFamilyRefl m1 l) (delayFamilyRefl m2 r) of Eq2 Refl _ -> Refl)
        (\l r -> coUniqueAgree CtxAgreeRefl l r)
        (\l r -> sizeSubUnique l r)
        left
        right

{- Note [Select a strict literal]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A constructor can step only at its first pending strict field.
Select that field from the ready telescope. Retain the actual
primitive reduction to apply 'literalNoReduction'. The general
'readyNoFieldStep' takes an unapplied promoted constructor as a
type argument. The importer requires saturated literal heads.

Inspect readiness before the field step at each position. Demand
a tag witness only when the two positions differ.
-}

-- | Retrieve the strict literal that the step moves.
data MovedLiteral sig g where
    MovedLiteral :: PrimFieldReduction sig g (ELit l) e -> MovedLiteral sig g

-- | Account for the tag of a lazy argument.
lazyTag :: LazySlot t -> t :~: TagTm
lazyTag LazyTm = Refl
{-# NOINLINE lazyTag #-}

-- | Force the lazy evidence before rejecting a strict tag.
badLazy :: LazySlot TagPrim -> r
badLazy l = case lazyTag l of {}
{-# NOINLINE badLazy #-}

-- | Erased positions cannot be primitive slots.
badErased :: ErasedSlot TagPrim -> r
badErased e = case e of {}
{-# NOINLINE badErased #-}

-- | Select the literal from an observed ready telescope.
selectLiteral :: FieldsReady ELit ord es -> FieldStep ELit (PrimFieldReduction sig g) ord es fs -> MovedLiteral sig g
selectLiteral ReadyEnd s = case s of {}
selectLiteral (ReadyErased e d) s = case s of
    FieldPastErased _ st -> selectLiteral d st
    FieldPastLazy l _ -> disjointFields e l
    FieldHere _ -> badErased e
    FieldPastPrim _ -> badErased e
selectLiteral (ReadyLazy l d) s = case s of
    FieldPastLazy _ st -> selectLiteral d st
    FieldPastErased e _ -> disjointFields e l
    FieldHere _ -> badLazy l
    FieldPastPrim _ -> badLazy l
selectLiteral (ReadyPrim d) s = case s of
    FieldHere st -> MovedLiteral st
    FieldPastPrim st -> selectLiteral d st
    FieldPastErased e _ -> badErased e
    FieldPastLazy l _ -> badLazy l
{-# NOINLINE selectLiteral #-}

-- | Eliminate a contradictory Boolean equation.
badAtom :: False :~: True -> a
badAtom eq = case eq of {}
{-# NOINLINE badAtom #-}

-- | A cast spine cannot have a constructor head.
badSpine :: IsCastSpine :~: IsConSpine d ts -> a
badSpine eq = case eq of {}
{-# NOINLINE badSpine #-}

{- Note [Source of a step]
~~~~~~~~~~~~~~~~~~~~~~~~~~
Matching every step rule against each value repeats thousands of
impossible alternatives. Inspect the rule once. 'StepClass' separates
the sources that never step from the sources that cannot be values.
For the remaining six forms, keep just the premises used to refute a
value. Each field stays lazy until the value proof needs it.

Inspect the value before the step. At a representational cast, inspect
the cast value first too. Only a constructor push requires endpoint
comparison. See Note [Representational endpoint comparison].
-}

-- | Keep the arguments that affect disjointness with values.
data StepShape
    = Inert
    | OtherRedex
    | InPayload Expr
    | InSize Expr SizeSubEv
    | InClose CloseCoTarget Expr
    | InMult Expr SubMultCo
    | InFields (List SlotTag) (List Expr)
    | InCast Expr RCo

-- | Classify the source expression before inspecting the step.
type family StepClass (e :: Expr) :: StepShape where
    StepClass (ELam tm mp a b) = Inert
    StepClass (ELamR tm vis mp a b) = Inert
    StepClass (ETLam tm k b) = Inert
    StepClass (ECoLam t1 t2 b) = Inert
    StepClass (ECoLamR t1 t2 b) = Inert
    StepClass (ESizeOrdLam p b) = Inert
    StepClass (ESizeSubLam a b e) = Inert
    StepClass (EDelay s i f body) = Inert
    StepClass (ESolo e) = Inert
    StepClass (EUTuple rs ts es) = Inert
    StepClass (EUSum rs ts i e) = Inert
    StepClass (ELit l) = Inert
    StepClass (EMatch m) = Inert
    StepClass EMultOne = Inert
    StepClass EMultMany = Inert
    StepClass (EMultMul p q) = Inert
    StepClass ESize0 = Inert
    StepClass (ESizeUp i) = Inert
    StepClass (ESizeMax i j) = Inert
    StepClass (ESizeFin i) = Inert
    StepClass ESizeInfty = Inert
    StepClass (EApp _ _) = OtherRedex
    StepClass (ETApp _ _) = OtherRedex
    StepClass (ECoApp _ _) = OtherRedex
    StepClass (ECoAppR _ _) = OtherRedex
    StepClass (EUnpack _ _ _ _ _) = OtherRedex
    StepClass (EPrivateField _ _ _) = OtherRedex
    StepClass (EObservedCase _ _ _ _ _) = OtherRedex
    StepClass (EObservedField _ _ _) = OtherRedex
    StepClass (EUnpackNested _ _ _ _) = OtherRedex
    StepClass (EUnpackCase _ _ _ _) = OtherRedex
    StepClass (EUnpackPack _ _ _ _ _) = OtherRedex
    StepClass (ECast _ _) = OtherRedex
    StepClass (ECase _ _ _ _) = OtherRedex
    StepClass (ECaseMatch _ _ _ _) = OtherRedex
    StepClass (ECaseSolo _ _) = OtherRedex
    StepClass (EIntAdd _ _ _) = OtherRedex
    StepClass (EPrimOp1 _ _ _) = OtherRedex
    StepClass (EPrimOp2 _ _ _ _) = OtherRedex
    StepClass (ECaseUTuple _ _ _) = OtherRedex
    StepClass (ECaseUSum _ _ _) = OtherRedex
    StepClass (ECaseLit _ _ _ _ _) = OtherRedex
    StepClass (ECaseR _ _ _ _ _ _) = OtherRedex
    StepClass (ELet _ _ _ _) = OtherRedex
    StepClass (EFix _ _) = OtherRedex
    StepClass (ESizeOrdApp _ _) = OtherRedex
    StepClass (ESizeSubApp _ _) = OtherRedex
    StepClass (EForce _ _ _) = OtherRedex
    StepClass (ECon _ _ _ ord _ _ es) = InFields ord es
    StepClass (EPack _ _ v) = InPayload v
    StepClass (ESubMult v sc) = InMult v sc
    StepClass (ECastR v r) = InCast v r
    StepClass (ECoerceSize v sc) = InSize v sc
    StepClass (ECloseCo tgt v) = InClose tgt v

-- | A possible rule under a representational cast.
data CastMove sig g v r where
    CastInner :: Step sig g v y -> CastMove sig g v r
    CastNominal :: CastMove sig g (ECast e co) r
    CastOuter :: CastMove sig g (ECastR e co) r
    CastPush :: RCoHas sig g r a b -> tConSpine b :~: IsConSpine d ts' -> CastMove sig g (ECon d j ts ord xs kos es) r

-- | The step premises that can conflict with a value at this index.
data StepView sig g shape where
    OtherRule :: StepView sig g OtherRedex
    PayloadRule :: Step sig g v y -> StepView sig g (InPayload v)
    SizeInner :: Step sig g v y -> StepView sig g (InSize v sc)
    SizeOuter :: isAtomSizeSub sc :~: False -> StepView sig g (InSize v sc)
    CloseInner :: Step sig (EType (KVal TSize) : g) v y -> StepView sig g (InClose tgt v)
    CloseOuter :: StepView sig g (InClose (CCTCon d pre post plans) v)
    MultInner :: Step sig g v y -> StepView sig g (InMult v sc)
    MultOuter :: isAtomSubMult sc :~: False -> StepView sig g (InMult v sc)
    FieldsRule :: FieldStep ELit (PrimFieldReduction sig g) ord es fs -> StepView sig g (InFields ord es)
    CastRule :: CastMove sig g v r -> StepView sig g (InCast v r)

-- | Inspect only the outer step constructor.
stepView :: Step sig g e y -> StepView sig g (StepClass e)
stepView (SConField st) = FieldsRule st
stepView SBeta{} = OtherRule
stepView SBetaR{} = OtherRule
stepView STBeta{} = OtherRule
stepView SCoBeta{} = OtherRule
stepView SCoBetaR{} = OtherRule
stepView SAppL{} = OtherRule
stepView STAppL{} = OtherRule
stepView SCoAppL{} = OtherRule
stepView SCoAppLR{} = OtherRule
stepView SUnpack{} = OtherRule
stepView SSuspendScrut{} = OtherRule
stepView SSuspendPack{} = OtherRule
stepView SSuspendCast{} = OtherRule
stepView SObservedScrut{} = OtherRule
stepView SObservedPack{} = OtherRule
stepView SObservedCast{} = OtherRule
stepView SObservedFieldScrut{} = OtherRule
stepView SObservedFieldPack{} = OtherRule
stepView SObservedFieldCast{} = OtherRule
stepView SNestedScrut{} = OtherRule
stepView SNestedPack{} = OtherRule
stepView SNestedCast{} = OtherRule
stepView SOpenCaseScrut{} = OtherRule
stepView SOpenCasePack{} = OtherRule
stepView SOpenCaseCast{} = OtherRule
stepView SUnpackPack{} = OtherRule
stepView (SPackCong st) = PayloadRule st
stepView SSubMultRefl = MultOuter Refl
stepView SSubMultTrans = MultOuter Refl
stepView (SSubMultCong _ st) = MultInner st
stepView SSubMultAppOne{} = OtherRule
stepView SSubMultAppArr{} = OtherRule
stepView SSubMultTApp{} = OtherRule
stepView SSubMultAppPi{} = OtherRule
stepView SCastCong{} = OtherRule
stepView SCastLam{} = OtherRule
stepView SCastMatch{} = OtherRule
stepView SCastMultOne{} = OtherRule
stepView SCastMultMany{} = OtherRule
stepView SCastMultMul{} = OtherRule
stepView SCastSize0{} = OtherRule
stepView SCastSizeUp{} = OtherRule
stepView SCastSizeMax{} = OtherRule
stepView SCastSizeFin{} = OtherRule
stepView SCastSizeInfty{} = OtherRule
stepView SCastSolo{} = OtherRule
stepView SCastUTuple{} = OtherRule
stepView SCastUSum{} = OtherRule
stepView SCastLit{} = OtherRule
stepView SCastPack{} = OtherRule
stepView SCastSubMult{} = OtherRule
stepView SCastDelay{} = OtherRule
stepView SCastCoerceSize{} = OtherRule
stepView SCastCloseCo{} = OtherRule
stepView SCastCon{} = OtherRule
stepView SCastTrans{} = OtherRule
stepView SCastNomR{} = OtherRule
stepView SPush{} = OtherRule
stepView (SCastRCong _ st) = CastRule (CastInner st)
stepView SCastRNom = CastRule CastNominal
stepView SCastRTrans = CastRule CastOuter
stepView (SPushRCon _ d eq) = CastRule (CastPush d eq)
stepView SPushRApp{} = OtherRule
stepView SPushRAppR{} = OtherRule
stepView SPushRAppSM{} = OtherRule
stepView SPushRAppCS{} = OtherRule
stepView SPushRAppCloseCo{} = OtherRule
stepView SPushRTAppK{} = OtherRule
stepView SPushRTAppArr{} = OtherRule
stepView SPushRTAppKSM{} = OtherRule
stepView SPushRTAppArrSM{} = OtherRule
stepView SPushRCoApp{} = OtherRule
stepView SPushRCoAppR{} = OtherRule
stepView SCase{} = OtherRule
stepView SCaseMatchScrut{} = OtherRule
stepView SCaseMatchM{} = OtherRule
stepView SCaseMatchU{} = OtherRule
stepView SCaseMatchCastM{} = OtherRule
stepView SCaseMatchCastU{} = OtherRule
stepView SCaseSoloScrut{} = OtherRule
stepView SCaseSolo{} = OtherRule
stepView SCaseSoloCast{} = OtherRule
stepView SIntAddLeft{} = OtherRule
stepView SIntAddRight{} = OtherRule
stepView SIntAddValues{} = OtherRule
stepView SPrimOp1Arg{} = OtherRule
stepView SPrimOp1Val{} = OtherRule
stepView SPrimOp2Left{} = OtherRule
stepView SPrimOp2Right{} = OtherRule
stepView SPrimOp2Val{} = OtherRule
stepView SCaseUTupleScrut{} = OtherRule
stepView SCaseUTuple{} = OtherRule
stepView SCaseUTupleCast{} = OtherRule
stepView SCaseUSumScrut{} = OtherRule
stepView SCaseUSum{} = OtherRule
stepView SCaseUSumCast{} = OtherRule
stepView SCaseLitScrut{} = OtherRule
stepView SLitCase{} = OtherRule
stepView SLitCaseCast{} = OtherRule
stepView SCaseScrut{} = OtherRule
stepView SCaseR{} = OtherRule
stepView SCaseRScrut{} = OtherRule
stepView SLet{} = OtherRule
stepView SFix{} = OtherRule
stepView SSizeOrdBeta{} = OtherRule
stepView SSizeSubBeta{} = OtherRule
stepView SSizeOrdAppL{} = OtherRule
stepView SSizeSubAppL{} = OtherRule
stepView SForceCong{} = OtherRule
stepView SForceBeta{} = OtherRule
stepView SForceSubDelay{} = OtherRule
stepView SCoerceSizeRefl{} = SizeOuter Refl
stepView SCoerceSizeTrans{} = SizeOuter Refl
stepView SCoerceSizeCast{} = SizeOuter Refl
stepView (SCoerceSizeCong _ st) = SizeInner st
stepView SCoerceSizeConCov{} = SizeOuter Refl
stepView SCoerceSizeConContra{} = SizeOuter Refl
stepView SCoerceSizeAppFun{} = OtherRule
stepView (SCloseCoCong st) = CloseInner st
stepView SCloseCoCon{} = CloseOuter
stepView SForceCloseCo{} = OtherRule
stepView SAppCloseCo{} = OtherRule
stepView SPushRSizeOrdAppLt{} = OtherRule
stepView SPushRSizeOrdAppLe{} = OtherRule
stepView SPushRSizeSubApp{} = OtherRule
stepView SPushRForce{} = OtherRule
{-# NOINLINE stepView #-}

-- | A source with no applicable rule cannot have a step.
inertStep :: StepView sig g Inert -> a
inertStep v = case v of {}
{-# NOINLINE inertStep #-}

-- | The field selected by this rule must move a literal.
noFields :: FieldsReady ELit ord es -> StepView sig g (InFields ord es) -> a
noFields ready (FieldsRule s) = case selectLiteral ready s of
    MovedLiteral st -> literalNoReduction st
{-# NOINLINE noFields #-}

-- | A package must reduce its payload.
noPayload :: (forall y. Step sig g v y -> a) -> StepView sig g (InPayload v) -> a
noPayload no (PayloadRule st) = no st
{-# NOINLINE noPayload #-}

-- | Only congruence applies to an atomic size coercion.
noSize :: isAtomSizeSub sc :~: True -> (forall y. Step sig g v y -> a) -> StepView sig g (InSize v sc) -> a
noSize _ no (SizeInner st) = no st
noSize eq _ (SizeOuter Refl) = badAtom eq
{-# NOINLINE noSize #-}

-- | Only congruence applies to an atomic multiplicity coercion.
noMult :: isAtomSubMult sc :~: True -> (forall y. Step sig g v y -> a) -> StepView sig g (InMult v sc) -> a
noMult _ no (MultInner st) = no st
noMult eq _ (MultOuter Refl) = badAtom eq
{-# NOINLINE noMult #-}

-- | A delayed or function target cannot close a constructor.
badClose :: IsCloseCoVal (CCTCon d pre post plans) -> a
badClose v = case v of {}
{-# NOINLINE badClose #-}

-- | Only congruence applies to a closing value.
noClose :: IsCloseCoVal tgt -> (forall y. Step sig (EType (KVal TSize) : g) v y -> a) -> StepView sig g (InClose tgt v) -> a
noClose _ no (CloseInner st) = no st
noClose iv _ CloseOuter = badClose iv
{-# NOINLINE noClose #-}

-- | Select the representational cast rule.
castMove :: StepView sig g (InCast v r) -> CastMove sig g v r
castMove (CastRule mv) = mv
{-# NOINLINE castMove #-}

-- | A value in one context cannot step in an agreeing context.
valueNoStepAgree :: CtxAgree g1 g2 -> Value sig g1 e -> Step sig g2 e e' -> a
valueNoStepAgree _ VLam s = inertStep (stepView s)
valueNoStepAgree _ VLamR s = inertStep (stepView s)
valueNoStepAgree _ VTLam s = inertStep (stepView s)
valueNoStepAgree _ VCoLam s = inertStep (stepView s)
valueNoStepAgree _ VCoLamR s = inertStep (stepView s)
valueNoStepAgree _ VSizeOrdLam s = inertStep (stepView s)
valueNoStepAgree _ VSizeSubLam s = inertStep (stepView s)
valueNoStepAgree _ VDelay s = inertStep (stepView s)
valueNoStepAgree _ VSolo s = inertStep (stepView s)
valueNoStepAgree _ VUTuple s = inertStep (stepView s)
valueNoStepAgree _ VUSum s = inertStep (stepView s)
valueNoStepAgree _ VLit s = inertStep (stepView s)
valueNoStepAgree _ VMatch s = inertStep (stepView s)
valueNoStepAgree _ VMultOne s = inertStep (stepView s)
valueNoStepAgree _ VMultMany s = inertStep (stepView s)
valueNoStepAgree _ VMultMul s = inertStep (stepView s)
valueNoStepAgree _ VSize0 s = inertStep (stepView s)
valueNoStepAgree _ VSizeUp s = inertStep (stepView s)
valueNoStepAgree _ VSizeMax s = inertStep (stepView s)
valueNoStepAgree _ VSizeFin s = inertStep (stepView s)
valueNoStepAgree _ VSizeInfty s = inertStep (stepView s)
valueNoStepAgree ag (VCoerceSize eq v) s = noSize eq (\t -> valueNoStepAgree ag v t) (stepView s)
valueNoStepAgree ag (VSubMult eq v) s = noMult eq (\t -> valueNoStepAgree ag v t) (stepView s)
valueNoStepAgree ag (VCloseCo iv v) s = noClose iv (\t -> valueNoStepAgree (CtxAgreeCons ag) v t) (stepView s)
valueNoStepAgree ag (VPack v) s = noPayload (\t -> valueNoStepAgree ag v t) (stepView s)
valueNoStepAgree _ (VCon ready) s = noFields ready (stepView s)
valueNoStepAgree ag (VCastR cr) s = noCast ag cr (castMove (stepView s))

-- | Inspect the cast value before demanding its step.
noCast :: CtxAgree g1 g2 -> CastRValue sig g1 v r -> CastMove sig g2 v r -> a
noCast _ CRVDelay (CastInner s) = inertStep (stepView s)
noCast _ CRVSolo (CastInner s) = inertStep (stepView s)
noCast _ CRVUTuple (CastInner s) = inertStep (stepView s)
noCast _ CRVUSum (CastInner s) = inertStep (stepView s)
noCast _ CRVLit (CastInner s) = inertStep (stepView s)
noCast _ CRVMatch (CastInner s) = inertStep (stepView s)
noCast _ CRVMultOne (CastInner s) = inertStep (stepView s)
noCast _ CRVMultMany (CastInner s) = inertStep (stepView s)
noCast _ CRVMultMul (CastInner s) = inertStep (stepView s)
noCast _ CRVSize0 (CastInner s) = inertStep (stepView s)
noCast _ CRVSizeUp (CastInner s) = inertStep (stepView s)
noCast _ CRVSizeMax (CastInner s) = inertStep (stepView s)
noCast _ CRVSizeFin (CastInner s) = inertStep (stepView s)
noCast _ CRVSizeInfty (CastInner s) = inertStep (stepView s)
noCast _ (CRVLam lv) (CastInner s) = lamNoStep lv s
noCast _ (CRVLam lv) CastNominal = case lv of {}
noCast _ (CRVLam lv) CastOuter = case lv of {}
noCast _ (CRVLam lv) CastPush{} = case lv of {}
noCast ag (CRVPack v) (CastInner s) = noPayload (\t -> valueNoStepAgree ag v t) (stepView s)
noCast ag (CRVSubMult eq v) (CastInner s) = noMult eq (\t -> valueNoStepAgree ag v t) (stepView s)
noCast ag (CRVCoerceSize eq v) (CastInner s) = noSize eq (\t -> valueNoStepAgree ag v t) (stepView s)
noCast ag (CRVCloseCo iv v) (CastInner s) = noClose iv (\t -> valueNoStepAgree (CtxAgreeCons ag) v t) (stepView s)
noCast _ (CRVNew ready _ _ _) (CastInner s) = noFields ready (stepView s)
noCast ag (CRVNew _ neq d1 eq1) (CastPush d2 eq2) = case rcoBy coUniqueAgree ag d1 d2 of
    Eq2 _ Refl -> case eq1 of
        Refl -> case eq2 of
            Refl -> neqIrrefl neq
noCast _ (CRVCast ready _ _) (CastInner s) = noFields ready (stepView s)
noCast ag (CRVCast _ d1 eq1) (CastPush d2 eq2) = case rcoBy coUniqueAgree ag d1 d2 of
    Eq2 _ Refl -> case eq1 of
        Refl -> badSpine eq2

-- | A stored literal does not take a field step.
literalNoReduction :: PrimFieldReduction sig g (ELit l) e -> a
literalNoReduction (FieldReduces s) = case s of {}

-- | A value does not step in any context @g@.
valueNoStep :: Value sig g e -> Step sig g e e' -> a
valueNoStep = valueNoStepAgree CtxAgreeRefl

-- | An observed cast is already a value in the ordinary term semantics.
fieldReductionUniqueAgree :: CtxAgree g1 g2 -> PrimFieldReduction sig g1 e a -> PrimFieldReduction sig g2 e b -> a :~: b
fieldReductionUniqueAgree ag (FieldReduces s) (FieldReduces t) = stepUniqueAgree ag s t
fieldReductionUniqueAgree _ (FieldReduces s) (FieldDropsCast _) = valueNoStep (VCastR CRVLit) s
fieldReductionUniqueAgree _ (FieldDropsCast _) (FieldReduces s) = valueNoStep (VCastR CRVLit) s
fieldReductionUniqueAgree _ (FieldDropsCast _) (FieldDropsCast _) = Refl

{- Note [Check lambda cases separately]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Use a separate contradiction for each possible lambda head. At -O0 the
simplifier can inline these private, single-use helpers into 'lamNoStep'.
Keep each body as a separate binding so that the importer can check its
derivation independently before checking 'lamNoStep'.
-}

-- | A lambda value does not step. See Note [Check lambda cases separately].
lamNoStep :: LamValue e -> Step sig g e e' -> a
lamNoStep LVLam s = plainLamNoStep s
lamNoStep LVLamR s = retainedLamNoStep s
lamNoStep LVTLam s = typeLamNoStep s
lamNoStep LVCoLam s = nominalCoLamNoStep s
lamNoStep LVCoLamR s = representationalCoLamNoStep s
lamNoStep LVSizeOrdLam s = sizeOrdLamNoStep s
lamNoStep LVSizeSubLam s = sizeSubLamNoStep s

-- | An ordinary term lambda does not step.
plainLamNoStep :: Step sig g (ELam tm mp a b) e' -> r
plainLamNoStep s = case s of {}
{-# NOINLINE plainLamNoStep #-}

-- | A retained term lambda does not step.
retainedLamNoStep :: Step sig g (ELamR tm vis mp a b) e' -> r
retainedLamNoStep s = case s of {}
{-# NOINLINE retainedLamNoStep #-}

-- | A type lambda does not step.
typeLamNoStep :: Step sig g (ETLam tm k b) e' -> r
typeLamNoStep s = case s of {}
{-# NOINLINE typeLamNoStep #-}

-- | A nominal coercion lambda does not step.
nominalCoLamNoStep :: Step sig g (ECoLam t1 t2 b) e' -> r
nominalCoLamNoStep s = case s of {}
{-# NOINLINE nominalCoLamNoStep #-}

-- | A representational coercion lambda does not step.
representationalCoLamNoStep :: Step sig g (ECoLamR t1 t2 b) e' -> r
representationalCoLamNoStep s = case s of {}
{-# NOINLINE representationalCoLamNoStep #-}

-- | A size order lambda does not step.
sizeOrdLamNoStep :: Step sig g (ESizeOrdLam p b) e' -> r
sizeOrdLamNoStep s = case s of {}
{-# NOINLINE sizeOrdLamNoStep #-}

-- | A size subtyping lambda does not step.
sizeSubLamNoStep :: Step sig g (ESizeSubLam a b e) e' -> r
sizeSubLamNoStep s = case s of {}
{-# NOINLINE sizeSubLamNoStep #-}

-- | A delayed value inside a representational cast does not step.
castRDelayNoStepAgree :: CtxAgree g1 g2 -> DelayValue sig g1 v -> Step sig g2 (ECastR v rco) e' -> a
castRDelayNoStepAgree ag DVDelay s = valueNoStepAgree ag (VCastR CRVDelay) s
castRDelayNoStepAgree ag (DVCoerceDelay v) s = valueNoStepAgree ag (VCastR (CRVCoerceSize Refl v)) s
castRDelayNoStepAgree ag (DVCloseCoDelay v) s = valueNoStepAgree ag (VCastR (CRVCloseCo ICCVDelay v)) s

-- | The step relation is deterministic in every context @g@.
stepUniqueAgree :: CtxAgree g1 g2 -> Step sig g1 e e1 -> Step sig g2 e e2 -> e1 :~: e2
stepUniqueAgree ag (SConField s) (SConField t) = case fieldStepUnique2 literalNoReduction literalNoReduction (fieldReductionUniqueAgree ag) s t of Refl -> Refl
stepUniqueAgree ag SBeta SBeta = Refl
stepUniqueAgree ag SBeta (SAppL s) = valueNoStepAgree ag VLam s
stepUniqueAgree ag (SAppL s) SBeta = valueNoStepAgree (ctxAgreeSym ag) VLam s
stepUniqueAgree ag SBetaR SBetaR = Refl
stepUniqueAgree ag SBetaR (SAppL s) = valueNoStepAgree ag VLamR s
stepUniqueAgree ag (SAppL s) SBetaR = valueNoStepAgree (ctxAgreeSym ag) VLamR s
stepUniqueAgree ag SPushRApp SPushRApp = Refl
stepUniqueAgree ag SPushRApp (SAppL s) = valueNoStepAgree ag (VCastR (CRVLam LVLam)) s
stepUniqueAgree ag (SAppL s) SPushRApp = valueNoStepAgree (ctxAgreeSym ag) (VCastR (CRVLam LVLam)) s
stepUniqueAgree ag SPushRAppR SPushRAppR = Refl
stepUniqueAgree ag SPushRAppR (SAppL s) = valueNoStepAgree ag (VCastR (CRVLam LVLamR)) s
stepUniqueAgree ag (SAppL s) SPushRAppR = valueNoStepAgree (ctxAgreeSym ag) (VCastR (CRVLam LVLamR)) s
stepUniqueAgree ag (SPushRAppSM _ _) (SPushRAppSM _ _) = Refl
stepUniqueAgree ag (SPushRAppSM fsm vv) (SAppL s) = valueNoStepAgree ag (VCastR (CRVSubMult (funSubMultAtom fsm) vv)) s
stepUniqueAgree ag (SAppL s) (SPushRAppSM fsm vv) = valueNoStepAgree (ctxAgreeSym ag) (VCastR (CRVSubMult (funSubMultAtom fsm) vv)) s
stepUniqueAgree ag (SPushRAppCS _) (SPushRAppCS _) = Refl
stepUniqueAgree ag (SPushRAppCS vv) (SAppL s) = valueNoStepAgree ag (VCastR (CRVCoerceSize Refl vv)) s
stepUniqueAgree ag (SAppL s) (SPushRAppCS vv) = valueNoStepAgree (ctxAgreeSym ag) (VCastR (CRVCoerceSize Refl vv)) s
stepUniqueAgree ag (SPushRAppCloseCo _) (SPushRAppCloseCo _) = Refl
stepUniqueAgree ag (SPushRAppCloseCo vv) (SAppL s) = valueNoStepAgree ag (VCastR (CRVCloseCo ICCVArr vv)) s
stepUniqueAgree ag (SAppL s) (SPushRAppCloseCo vv) = valueNoStepAgree (ctxAgreeSym ag) (VCastR (CRVCloseCo ICCVArr vv)) s
stepUniqueAgree ag (SAppCloseCo _) (SAppCloseCo _) = Refl
stepUniqueAgree ag (SAppCloseCo vv) (SAppL s) = valueNoStepAgree ag (VCloseCo ICCVArr vv) s
stepUniqueAgree ag (SAppL s) (SAppCloseCo vv) = valueNoStepAgree (ctxAgreeSym ag) (VCloseCo ICCVArr vv) s
stepUniqueAgree ag (SCoerceSizeAppFun _) (SCoerceSizeAppFun _) = Refl
stepUniqueAgree ag (SCoerceSizeAppFun vv) (SAppL s) = valueNoStepAgree ag (VCoerceSize Refl vv) s
stepUniqueAgree ag (SAppL s) (SCoerceSizeAppFun vv) = valueNoStepAgree (ctxAgreeSym ag) (VCoerceSize Refl vv) s
stepUniqueAgree ag (SSubMultAppOne _) (SSubMultAppOne _) = Refl
stepUniqueAgree ag (SSubMultAppOne vv) (SAppL s) = valueNoStepAgree ag (VSubMult Refl vv) s
stepUniqueAgree ag (SAppL s) (SSubMultAppOne vv) = valueNoStepAgree (ctxAgreeSym ag) (VSubMult Refl vv) s
stepUniqueAgree ag (SSubMultAppArr _) (SSubMultAppArr _) = Refl
stepUniqueAgree ag (SSubMultAppArr vv) (SAppL s) = valueNoStepAgree ag (VSubMult Refl vv) s
stepUniqueAgree ag (SAppL s) (SSubMultAppArr vv) = valueNoStepAgree (ctxAgreeSym ag) (VSubMult Refl vv) s
stepUniqueAgree ag (SSubMultAppPi _) (SSubMultAppPi _) = Refl
stepUniqueAgree ag (SSubMultAppPi vv) (SAppL s) = valueNoStepAgree ag (VSubMult Refl vv) s
stepUniqueAgree ag (SAppL s) (SSubMultAppPi vv) = valueNoStepAgree (ctxAgreeSym ag) (VSubMult Refl vv) s
stepUniqueAgree ag (SAppL s) (SAppL t) = case stepUniqueAgree ag s t of
    Refl -> Refl
stepUniqueAgree ag STBeta STBeta = Refl
stepUniqueAgree ag STBeta (STAppL s) = valueNoStepAgree ag VTLam s
stepUniqueAgree ag (STAppL s) STBeta = valueNoStepAgree (ctxAgreeSym ag) VTLam s
stepUniqueAgree ag (SSubMultTApp _) (SSubMultTApp _) = Refl
stepUniqueAgree ag (SSubMultTApp vv) (STAppL s) = valueNoStepAgree ag (VSubMult Refl vv) s
stepUniqueAgree ag (STAppL s) (SSubMultTApp vv) = valueNoStepAgree (ctxAgreeSym ag) (VSubMult Refl vv) s
stepUniqueAgree ag (SPushRTAppK _) (SPushRTAppK _) = Refl
stepUniqueAgree ag (SPushRTAppK _) (SPushRTAppArr shk _) = case shk of {}
stepUniqueAgree ag (SPushRTAppK _) (STAppL s) = valueNoStepAgree ag (VCastR (CRVLam LVTLam)) s
stepUniqueAgree ag (STAppL s) (SPushRTAppK _) = valueNoStepAgree (ctxAgreeSym ag) (VCastR (CRVLam LVTLam)) s
stepUniqueAgree ag (SPushRTAppArr shk _) (SPushRTAppK _) = case shk of {}
stepUniqueAgree ag (SPushRTAppArr _ _) (SPushRTAppArr _ _) = Refl
stepUniqueAgree ag (SPushRTAppArr _ _) (STAppL s) = valueNoStepAgree ag (VCastR (CRVLam LVTLam)) s
stepUniqueAgree ag (STAppL s) (SPushRTAppArr _ _) = valueNoStepAgree (ctxAgreeSym ag) (VCastR (CRVLam LVTLam)) s
stepUniqueAgree ag (SPushRTAppKSM _ _) (SPushRTAppKSM _ _) = Refl
stepUniqueAgree ag (SPushRTAppKSM _ _) (SPushRTAppArrSM _ shk _) = case shk of {}
stepUniqueAgree ag (SPushRTAppKSM vv _) (STAppL s) = valueNoStepAgree ag (VCastR (CRVSubMult Refl vv)) s
stepUniqueAgree ag (STAppL s) (SPushRTAppKSM vv _) = valueNoStepAgree (ctxAgreeSym ag) (VCastR (CRVSubMult Refl vv)) s
stepUniqueAgree ag (SPushRTAppArrSM _ shk _) (SPushRTAppKSM _ _) = case shk of {}
stepUniqueAgree ag (SPushRTAppArrSM _ _ _) (SPushRTAppArrSM _ _ _) = Refl
stepUniqueAgree ag (SPushRTAppArrSM vv _ _) (STAppL s) = valueNoStepAgree ag (VCastR (CRVSubMult Refl vv)) s
stepUniqueAgree ag (STAppL s) (SPushRTAppArrSM vv _ _) = valueNoStepAgree (ctxAgreeSym ag) (VCastR (CRVSubMult Refl vv)) s
stepUniqueAgree ag (STAppL s) (STAppL t) = case stepUniqueAgree ag s t of
    Refl -> Refl
stepUniqueAgree ag SCoBeta SCoBeta = Refl
stepUniqueAgree ag SCoBetaR SCoBetaR = Refl
stepUniqueAgree ag SCoBeta (SCoAppL s) = valueNoStepAgree ag VCoLam s
stepUniqueAgree ag SCoBetaR (SCoAppLR s) = valueNoStepAgree ag VCoLamR s
stepUniqueAgree ag (SCoAppL s) SCoBeta = valueNoStepAgree (ctxAgreeSym ag) VCoLam s
stepUniqueAgree ag (SCoAppLR s) SCoBetaR = valueNoStepAgree (ctxAgreeSym ag) VCoLamR s
stepUniqueAgree ag SPushRCoApp SPushRCoApp = Refl
stepUniqueAgree ag SPushRCoAppR SPushRCoAppR = Refl
stepUniqueAgree ag SPushRCoApp (SCoAppL s) = valueNoStepAgree ag (VCastR (CRVLam LVCoLam)) s
stepUniqueAgree ag SPushRCoAppR (SCoAppLR s) = valueNoStepAgree ag (VCastR (CRVLam LVCoLamR)) s
stepUniqueAgree ag (SCoAppL s) SPushRCoApp = valueNoStepAgree (ctxAgreeSym ag) (VCastR (CRVLam LVCoLam)) s
stepUniqueAgree ag (SCoAppLR s) SPushRCoAppR = valueNoStepAgree (ctxAgreeSym ag) (VCastR (CRVLam LVCoLamR)) s
stepUniqueAgree ag (SCoAppL s) (SCoAppL t) = case stepUniqueAgree ag s t of
    Refl -> Refl
stepUniqueAgree ag (SCoAppLR s) (SCoAppLR t) = case stepUniqueAgree ag s t of
    Refl -> Refl
stepUniqueAgree ag (SUnpack _) (SUnpack _) = Refl
stepUniqueAgree ag (SSuspendScrut s) (SSuspendScrut t) = case stepUniqueAgree ag s t of Refl -> Refl
stepUniqueAgree ag (SSuspendPack _ _) (SSuspendPack _ _) = Refl
stepUniqueAgree ag (SSuspendCast _ _ _) (SSuspendCast _ _ _) = Refl
stepUniqueAgree ag (SSuspendScrut s) (SSuspendPack _ v) = valueNoStepAgree (ctxAgreeSym ag) (VPack v) s
stepUniqueAgree ag (SSuspendPack _ v) (SSuspendScrut s) = valueNoStepAgree ag (VPack v) s
stepUniqueAgree ag (SSuspendScrut s) (SSuspendCast _ v _) = valueNoStepAgree (ctxAgreeSym ag) (VCastR (CRVPack v)) s
stepUniqueAgree ag (SSuspendCast _ v _) (SSuspendScrut s) = valueNoStepAgree ag (VCastR (CRVPack v)) s
stepUniqueAgree ag (SObservedScrut s) (SObservedScrut t) = case stepUniqueAgree ag s t of Refl -> Refl
stepUniqueAgree ag (SObservedFieldScrut s) (SObservedFieldScrut t) = case stepUniqueAgree ag s t of Refl -> Refl
stepUniqueAgree ag (SNestedScrut s) (SNestedScrut t) = case stepUniqueAgree ag s t of Refl -> Refl
stepUniqueAgree ag (SOpenCaseScrut s) (SOpenCaseScrut t) = case stepUniqueAgree ag s t of Refl -> Refl
stepUniqueAgree ag (SObservedPack _) (SObservedPack _) = Refl
stepUniqueAgree ag (SObservedFieldPack _) (SObservedFieldPack _) = Refl
stepUniqueAgree ag (SNestedPack _) (SNestedPack _) = Refl
stepUniqueAgree ag (SOpenCasePack _) (SOpenCasePack _) = Refl
stepUniqueAgree ag (SObservedCast _ _) (SObservedCast _ _) = Refl
stepUniqueAgree ag (SObservedFieldCast _ _) (SObservedFieldCast _ _) = Refl
stepUniqueAgree ag (SNestedCast _ _) (SNestedCast _ _) = Refl
stepUniqueAgree ag (SOpenCaseCast _ _) (SOpenCaseCast _ _) = Refl
stepUniqueAgree ag (SObservedScrut s) (SObservedPack v) = valueNoStepAgree (ctxAgreeSym ag) (VPack v) s
stepUniqueAgree ag (SObservedFieldScrut s) (SObservedFieldPack v) = valueNoStepAgree (ctxAgreeSym ag) (VPack v) s
stepUniqueAgree ag (SNestedScrut s) (SNestedPack v) = valueNoStepAgree (ctxAgreeSym ag) (VPack v) s
stepUniqueAgree ag (SOpenCaseScrut s) (SOpenCasePack v) = valueNoStepAgree (ctxAgreeSym ag) (VPack v) s
stepUniqueAgree ag (SObservedPack v) (SObservedScrut s) = valueNoStepAgree ag (VPack v) s
stepUniqueAgree ag (SObservedFieldPack v) (SObservedFieldScrut s) = valueNoStepAgree ag (VPack v) s
stepUniqueAgree ag (SNestedPack v) (SNestedScrut s) = valueNoStepAgree ag (VPack v) s
stepUniqueAgree ag (SOpenCasePack v) (SOpenCaseScrut s) = valueNoStepAgree ag (VPack v) s
stepUniqueAgree ag (SObservedScrut s) (SObservedCast v _) = valueNoStepAgree (ctxAgreeSym ag) (VCastR (CRVPack v)) s
stepUniqueAgree ag (SObservedFieldScrut s) (SObservedFieldCast v _) = valueNoStepAgree (ctxAgreeSym ag) (VCastR (CRVPack v)) s
stepUniqueAgree ag (SNestedScrut s) (SNestedCast v _) = valueNoStepAgree (ctxAgreeSym ag) (VCastR (CRVPack v)) s
stepUniqueAgree ag (SOpenCaseScrut s) (SOpenCaseCast v _) = valueNoStepAgree (ctxAgreeSym ag) (VCastR (CRVPack v)) s
stepUniqueAgree ag (SObservedCast v _) (SObservedScrut s) = valueNoStepAgree ag (VCastR (CRVPack v)) s
stepUniqueAgree ag (SObservedFieldCast v _) (SObservedFieldScrut s) = valueNoStepAgree ag (VCastR (CRVPack v)) s
stepUniqueAgree ag (SNestedCast v _) (SNestedScrut s) = valueNoStepAgree ag (VCastR (CRVPack v)) s
stepUniqueAgree ag (SOpenCaseCast v _) (SOpenCaseScrut s) = valueNoStepAgree ag (VCastR (CRVPack v)) s
stepUniqueAgree ag SUnpackPack SUnpackPack = Refl
stepUniqueAgree ag (SPackCong s) (SPackCong t) = case stepUniqueAgree ag s t of
    Refl -> Refl
stepUniqueAgree ag SSubMultRefl SSubMultRefl = Refl
stepUniqueAgree ag SSubMultRefl (SSubMultCong eq _) = case eq of {}
stepUniqueAgree ag (SSubMultCong eq _) SSubMultRefl = case eq of {}
stepUniqueAgree ag SSubMultTrans SSubMultTrans = Refl
stepUniqueAgree ag SSubMultTrans (SSubMultCong eq _) = case eq of {}
stepUniqueAgree ag (SSubMultCong eq _) SSubMultTrans = case eq of {}
stepUniqueAgree ag (SSubMultCong _ s) (SSubMultCong _ t) = case stepUniqueAgree ag s t of
    Refl -> Refl
stepUniqueAgree ag SCastMatch SCastMatch = Refl
stepUniqueAgree ag SCastMatch (SCastCong _ s) = case s of {}
stepUniqueAgree ag (SCastCong _ s) SCastMatch = case s of {}
stepUniqueAgree ag SCastMatch (SCastLam l) = case l of {}
stepUniqueAgree ag (SCastLam l) SCastMatch = case l of {}
stepUniqueAgree ag SCastMultOne SCastMultOne = Refl
stepUniqueAgree ag SCastMultOne (SCastCong _ s) = case s of {}
stepUniqueAgree ag (SCastCong _ s) SCastMultOne = case s of {}
stepUniqueAgree ag SCastMultOne (SCastLam l) = case l of {}
stepUniqueAgree ag (SCastLam l) SCastMultOne = case l of {}
stepUniqueAgree ag SCastMultMany SCastMultMany = Refl
stepUniqueAgree ag SCastMultMany (SCastCong _ s) = case s of {}
stepUniqueAgree ag (SCastCong _ s) SCastMultMany = case s of {}
stepUniqueAgree ag SCastMultMany (SCastLam l) = case l of {}
stepUniqueAgree ag (SCastLam l) SCastMultMany = case l of {}
stepUniqueAgree ag SCastMultMul SCastMultMul = Refl
stepUniqueAgree ag SCastMultMul (SCastCong _ s) = case s of {}
stepUniqueAgree ag (SCastCong _ s) SCastMultMul = case s of {}
stepUniqueAgree ag SCastMultMul (SCastLam l) = case l of {}
stepUniqueAgree ag (SCastLam l) SCastMultMul = case l of {}
stepUniqueAgree ag SCastSize0 SCastSize0 = Refl
stepUniqueAgree ag SCastSize0 (SCastCong _ s) = case s of {}
stepUniqueAgree ag (SCastCong _ s) SCastSize0 = case s of {}
stepUniqueAgree ag SCastSize0 (SCastLam l) = case l of {}
stepUniqueAgree ag (SCastLam l) SCastSize0 = case l of {}
stepUniqueAgree ag SCastSizeUp SCastSizeUp = Refl
stepUniqueAgree ag SCastSizeUp (SCastCong _ s) = case s of {}
stepUniqueAgree ag (SCastCong _ s) SCastSizeUp = case s of {}
stepUniqueAgree ag SCastSizeUp (SCastLam l) = case l of {}
stepUniqueAgree ag (SCastLam l) SCastSizeUp = case l of {}
stepUniqueAgree ag SCastSizeMax SCastSizeMax = Refl
stepUniqueAgree ag SCastSizeMax (SCastCong _ s) = case s of {}
stepUniqueAgree ag (SCastCong _ s) SCastSizeMax = case s of {}
stepUniqueAgree ag SCastSizeMax (SCastLam l) = case l of {}
stepUniqueAgree ag (SCastLam l) SCastSizeMax = case l of {}
stepUniqueAgree ag SCastSizeFin SCastSizeFin = Refl
stepUniqueAgree ag SCastSizeFin (SCastCong _ s) = case s of {}
stepUniqueAgree ag (SCastCong _ s) SCastSizeFin = case s of {}
stepUniqueAgree ag SCastSizeFin (SCastLam l) = case l of {}
stepUniqueAgree ag (SCastLam l) SCastSizeFin = case l of {}
stepUniqueAgree ag SCastSizeInfty SCastSizeInfty = Refl
stepUniqueAgree ag SCastSizeInfty (SCastCong _ s) = case s of {}
stepUniqueAgree ag (SCastCong _ s) SCastSizeInfty = case s of {}
stepUniqueAgree ag SCastSizeInfty (SCastLam l) = case l of {}
stepUniqueAgree ag (SCastLam l) SCastSizeInfty = case l of {}
stepUniqueAgree ag SCastLit SCastLit = Refl
stepUniqueAgree ag SCastSolo SCastSolo = Refl
stepUniqueAgree ag SCastUTuple SCastUTuple = Refl
stepUniqueAgree ag SCastUSum SCastUSum = Refl
stepUniqueAgree ag SCastLit (SCastCong _ s) = case s of {}
stepUniqueAgree ag SCastSolo (SCastCong _ s) = case s of {}
stepUniqueAgree ag SCastUTuple (SCastCong _ s) = case s of {}
stepUniqueAgree ag SCastUSum (SCastCong _ s) = case s of {}
stepUniqueAgree ag (SCastCong _ s) SCastLit = case s of {}
stepUniqueAgree ag (SCastCong _ s) SCastSolo = case s of {}
stepUniqueAgree ag (SCastCong _ s) SCastUTuple = case s of {}
stepUniqueAgree ag (SCastCong _ s) SCastUSum = case s of {}
stepUniqueAgree ag SCastLit (SCastLam l) = case l of {}
stepUniqueAgree ag SCastSolo (SCastLam l) = case l of {}
stepUniqueAgree ag SCastUTuple (SCastLam l) = case l of {}
stepUniqueAgree ag SCastUSum (SCastLam l) = case l of {}
stepUniqueAgree ag (SCastLam l) SCastLit = case l of {}
stepUniqueAgree ag (SCastLam l) SCastSolo = case l of {}
stepUniqueAgree ag (SCastLam l) SCastUTuple = case l of {}
stepUniqueAgree ag (SCastLam l) SCastUSum = case l of {}
stepUniqueAgree ag (SCastPack _) (SCastPack _) = Refl
stepUniqueAgree ag (SCastPack vp) (SCastCong _ s) = valueNoStepAgree ag (VPack vp) s
stepUniqueAgree ag (SCastCong _ s) (SCastPack vp) = valueNoStepAgree (ctxAgreeSym ag) (VPack vp) s
stepUniqueAgree ag (SCastPack _) (SCastLam lv) = case lv of {}
stepUniqueAgree ag (SCastLam lv) (SCastPack _) = case lv of {}
stepUniqueAgree ag (SCastSubMult _ _) (SCastSubMult _ _) = Refl
stepUniqueAgree ag (SCastSubMult eq vv) (SCastCong _ s) = valueNoStepAgree ag (VSubMult eq vv) s
stepUniqueAgree ag (SCastCong _ s) (SCastSubMult eq vv) = valueNoStepAgree (ctxAgreeSym ag) (VSubMult eq vv) s
stepUniqueAgree ag (SCastSubMult _ _) (SCastLam lv) = case lv of {}
stepUniqueAgree ag (SCastLam lv) (SCastSubMult _ _) = case lv of {}
stepUniqueAgree ag SCastDelay SCastDelay = Refl
stepUniqueAgree ag SCastDelay (SCastCong _ s) = case s of {}
stepUniqueAgree ag (SCastCong _ s) SCastDelay = case s of {}
stepUniqueAgree ag SCastDelay (SCastLam lv) = case lv of {}
stepUniqueAgree ag (SCastLam lv) SCastDelay = case lv of {}
stepUniqueAgree ag (SCastCoerceSize _ _) (SCastCoerceSize _ _) = Refl
stepUniqueAgree ag (SCastCoerceSize eq vv) (SCastCong _ s) = valueNoStepAgree ag (VCoerceSize eq vv) s
stepUniqueAgree ag (SCastCong _ s) (SCastCoerceSize eq vv) = valueNoStepAgree (ctxAgreeSym ag) (VCoerceSize eq vv) s
stepUniqueAgree ag (SCastCoerceSize _ _) (SCastLam lv) = case lv of {}
stepUniqueAgree ag (SCastLam lv) (SCastCoerceSize _ _) = case lv of {}
stepUniqueAgree ag (SCastCloseCo _ _) (SCastCloseCo _ _) = Refl
stepUniqueAgree ag (SCastCloseCo icv vv) (SCastCong _ s) = valueNoStepAgree ag (VCloseCo icv vv) s
stepUniqueAgree ag (SCastCong _ s) (SCastCloseCo icv vv) = valueNoStepAgree (ctxAgreeSym ag) (VCloseCo icv vv) s
stepUniqueAgree ag (SCastCloseCo _ _) (SCastLam lv) = case lv of {}
stepUniqueAgree ag (SCastLam lv) (SCastCloseCo _ _) = case lv of {}
stepUniqueAgree ag (SCastCong _ s) (SCastCong _ t) = case stepUniqueAgree ag s t of
    Refl -> Refl
stepUniqueAgree ag (SCastCong _ s) (SCastLam v) = lamNoStep v s
stepUniqueAgree ag (SCastLam v) (SCastCong _ s) = lamNoStep v s
stepUniqueAgree ag (SCastCong _ s) (SCastCon ready _ _) = valueNoStepAgree (ctxAgreeSym ag) (VCon ready) s
stepUniqueAgree ag (SCastCon ready _ _) (SCastCong _ s) = valueNoStepAgree ag (VCon ready) s
stepUniqueAgree ag (SCastCong eq _) SCastTrans = case eq of {}
stepUniqueAgree ag SCastTrans (SCastCong eq _) = case eq of {}
stepUniqueAgree ag (SCastCong eq _) SCastNomR = case eq of {}
stepUniqueAgree ag SCastNomR (SCastCong eq _) = case eq of {}
stepUniqueAgree ag (SCastCong _ s) (SPush _ _ ready _ _) = valueNoStepAgree (ctxAgreeSym ag) (VCon ready) s
stepUniqueAgree ag (SPush _ _ ready _ _) (SCastCong _ s) = valueNoStepAgree ag (VCon ready) s
stepUniqueAgree ag (SCastLam _) (SCastLam _) = Refl
stepUniqueAgree ag (SCastLam v) (SCastCon _ _ _) = case v of {}
stepUniqueAgree ag (SCastCon _ _ _) (SCastLam v) = case v of {}
stepUniqueAgree ag (SCastLam v) SCastTrans = case v of {}
stepUniqueAgree ag SCastTrans (SCastLam v) = case v of {}
stepUniqueAgree ag (SCastLam v) SCastNomR = case v of {}
stepUniqueAgree ag SCastNomR (SCastLam v) = case v of {}
stepUniqueAgree ag (SCastLam v) (SPush _ _ _ _ _) = case v of {}
stepUniqueAgree ag (SPush _ _ _ _ _) (SCastLam v) = case v of {}
stepUniqueAgree ag (SCastCon _ _ _) (SCastCon _ _ _) = Refl
stepUniqueAgree ag (SCastCon _ d1 eq1) (SPush _ _ _ d2 eq2) = case coUniqueAgree ag d1 d2 of
    Eq2 _ Refl -> case eq1 of
        Refl -> case eq2 of {}
stepUniqueAgree ag (SPush _ _ _ d1 eq1) (SCastCon _ d2 eq2) = case coUniqueAgree ag d1 d2 of
    Eq2 _ Refl -> case eq1 of
        Refl -> case eq2 of {}
stepUniqueAgree ag SCastTrans SCastTrans = Refl
stepUniqueAgree ag SCastNomR SCastNomR = Refl
stepUniqueAgree ag (SPush ld1 lc1 _ d1 eq1) (SPush ld2 lc2 _ d2 eq2) = case lookupAlgUnique ld1 ld2 of
    AlgEq Refl Refl -> case lookupUnique lc1 lc2 of
        Refl -> case coUniqueAgree ag d1 d2 of
            Eq2 _ Refl -> case eq1 of
                Refl -> case eq2 of
                    Refl -> Refl
stepUniqueAgree ag (SCastRCong _ s) (SCastRCong _ t) = case stepUniqueAgree ag s t of
    Refl -> Refl
stepUniqueAgree ag (SCastRCong eq _) SCastRNom = case eq of {}
stepUniqueAgree ag SCastRNom (SCastRCong eq _) = case eq of {}
stepUniqueAgree ag (SCastRCong eq _) SCastRTrans = case eq of {}
stepUniqueAgree ag SCastRTrans (SCastRCong eq _) = case eq of {}
stepUniqueAgree ag (SCastRCong _ s) (SPushRCon ready _ _) = valueNoStepAgree (ctxAgreeSym ag) (VCon ready) s
stepUniqueAgree ag (SPushRCon ready _ _) (SCastRCong _ s) = valueNoStepAgree ag (VCon ready) s
stepUniqueAgree ag SCastRNom SCastRNom = Refl
stepUniqueAgree ag SCastRTrans SCastRTrans = Refl
stepUniqueAgree ag (SPushRCon _ d1 eq1) (SPushRCon _ d2 eq2) = case rcoUniqueAgree ag d1 d2 of
    Eq2 _ Refl -> case eq1 of
        Refl -> case eq2 of
            Refl -> Refl
stepUniqueAgree ag SCaseMatchM SCaseMatchM = Refl
stepUniqueAgree ag SCaseMatchM (SCaseMatchScrut s) = valueNoStepAgree ag VMatch s
stepUniqueAgree ag (SCaseMatchScrut s) SCaseMatchM = valueNoStepAgree (ctxAgreeSym ag) VMatch s
stepUniqueAgree ag SCaseMatchU SCaseMatchU = Refl
stepUniqueAgree ag SCaseMatchU (SCaseMatchScrut s) = valueNoStepAgree ag VMatch s
stepUniqueAgree ag (SCaseMatchScrut s) SCaseMatchU = valueNoStepAgree (ctxAgreeSym ag) VMatch s
stepUniqueAgree ag SCaseMatchCastM SCaseMatchCastM = Refl
stepUniqueAgree ag SCaseMatchCastM (SCaseMatchScrut s) = valueNoStepAgree ag (VCastR CRVMatch) s
stepUniqueAgree ag (SCaseMatchScrut s) SCaseMatchCastM = valueNoStepAgree (ctxAgreeSym ag) (VCastR CRVMatch) s
stepUniqueAgree ag SCaseMatchCastU SCaseMatchCastU = Refl
stepUniqueAgree ag SCaseMatchCastU (SCaseMatchScrut s) = valueNoStepAgree ag (VCastR CRVMatch) s
stepUniqueAgree ag (SCaseMatchScrut s) SCaseMatchCastU = valueNoStepAgree (ctxAgreeSym ag) (VCastR CRVMatch) s
stepUniqueAgree ag (SCaseMatchScrut s) (SCaseMatchScrut t) = case stepUniqueAgree ag s t of Refl -> Refl
stepUniqueAgree ag (SCaseSoloScrut s) (SCaseSoloScrut t) = case stepUniqueAgree ag s t of Refl -> Refl
stepUniqueAgree ag (SCaseSoloScrut s) SCaseSolo = valueNoStepAgree (ctxAgreeSym ag) VSolo s
stepUniqueAgree ag SCaseSolo (SCaseSoloScrut t) = valueNoStepAgree ag VSolo t
stepUniqueAgree ag SCaseSolo SCaseSolo = Refl
stepUniqueAgree ag (SCaseSoloScrut s) (SCaseSoloCast _) = valueNoStepAgree (ctxAgreeSym ag) (VCastR CRVSolo) s
stepUniqueAgree ag (SCaseSoloCast _) (SCaseSoloScrut t) = valueNoStepAgree ag (VCastR CRVSolo) t
stepUniqueAgree ag (SCaseSoloCast _) (SCaseSoloCast _) = Refl
stepUniqueAgree ag (SIntAddLeft s) (SIntAddLeft t) = case fieldReductionUniqueAgree ag s t of Refl -> Refl
stepUniqueAgree ag (SIntAddRight s) (SIntAddRight t) = case fieldReductionUniqueAgree ag s t of Refl -> Refl
stepUniqueAgree ag (SIntAddLeft s) (SIntAddRight _) = literalNoReduction s
stepUniqueAgree ag (SIntAddRight _) (SIntAddLeft s) = literalNoReduction s
stepUniqueAgree ag (SIntAddLeft s) SIntAddValues = literalNoReduction s
stepUniqueAgree ag SIntAddValues (SIntAddLeft s) = literalNoReduction s
stepUniqueAgree ag (SIntAddRight s) SIntAddValues = literalNoReduction s
stepUniqueAgree ag SIntAddValues (SIntAddRight s) = literalNoReduction s
stepUniqueAgree ag SIntAddValues SIntAddValues = Refl
stepUniqueAgree ag (SPrimOp1Arg s) (SPrimOp1Arg t) = case fieldReductionUniqueAgree ag s t of Refl -> Refl
stepUniqueAgree ag (SPrimOp1Arg s) (SPrimOp1Val _) = literalNoReduction s
stepUniqueAgree ag (SPrimOp1Val _) (SPrimOp1Arg s) = literalNoReduction s
stepUniqueAgree _ (SPrimOp1Val eq1) (SPrimOp1Val eq2) = case eq1 of Refl -> case eq2 of Refl -> Refl
stepUniqueAgree ag (SPrimOp2Left s) (SPrimOp2Left t) = case fieldReductionUniqueAgree ag s t of Refl -> Refl
stepUniqueAgree ag (SPrimOp2Right s) (SPrimOp2Right t) = case fieldReductionUniqueAgree ag s t of Refl -> Refl
stepUniqueAgree ag (SPrimOp2Left s) (SPrimOp2Right _) = literalNoReduction s
stepUniqueAgree ag (SPrimOp2Right _) (SPrimOp2Left s) = literalNoReduction s
stepUniqueAgree ag (SPrimOp2Left s) (SPrimOp2Val _) = literalNoReduction s
stepUniqueAgree ag (SPrimOp2Val _) (SPrimOp2Left s) = literalNoReduction s
stepUniqueAgree ag (SPrimOp2Right s) (SPrimOp2Val _) = literalNoReduction s
stepUniqueAgree ag (SPrimOp2Val _) (SPrimOp2Right s) = literalNoReduction s
stepUniqueAgree _ (SPrimOp2Val eq1) (SPrimOp2Val eq2) = case eq1 of Refl -> case eq2 of Refl -> Refl
stepUniqueAgree ag (SCaseUTupleScrut s) (SCaseUTupleScrut t) = case stepUniqueAgree ag s t of Refl -> Refl
stepUniqueAgree ag (SCaseUTupleScrut s) SCaseUTuple = valueNoStepAgree (ctxAgreeSym ag) VUTuple s
stepUniqueAgree ag SCaseUTuple (SCaseUTupleScrut t) = valueNoStepAgree ag VUTuple t
stepUniqueAgree _ SCaseUTuple SCaseUTuple = Refl
stepUniqueAgree ag (SCaseUTupleScrut s) (SCaseUTupleCast _ _) = valueNoStepAgree (ctxAgreeSym ag) (VCastR CRVUTuple) s
stepUniqueAgree ag (SCaseUTupleCast _ _) (SCaseUTupleScrut t) = valueNoStepAgree ag (VCastR CRVUTuple) t
stepUniqueAgree _ (SCaseUTupleCast _ _) (SCaseUTupleCast _ _) = Refl
stepUniqueAgree ag (SCaseUSumScrut s) (SCaseUSumScrut t) = case stepUniqueAgree ag s t of Refl -> Refl
stepUniqueAgree ag (SCaseUSumScrut s) (SCaseUSum _) = valueNoStepAgree (ctxAgreeSym ag) VUSum s
stepUniqueAgree ag (SCaseUSum _) (SCaseUSumScrut t) = valueNoStepAgree ag VUSum t
stepUniqueAgree _ (SCaseUSum l) (SCaseUSum m) = case lookupUnique l m of Refl -> Refl
stepUniqueAgree ag (SCaseUSumScrut s) (SCaseUSumCast _ _) = valueNoStepAgree (ctxAgreeSym ag) (VCastR CRVUSum) s
stepUniqueAgree ag (SCaseUSumCast _ _) (SCaseUSumScrut t) = valueNoStepAgree ag (VCastR CRVUSum) t
stepUniqueAgree _ (SCaseUSumCast _ l) (SCaseUSumCast _ m) = case lookupUnique l m of Refl -> Refl
stepUniqueAgree ag SLitCase SLitCase = Refl
stepUniqueAgree ag (SLitCaseCast _) (SLitCaseCast _) = Refl
stepUniqueAgree ag SLitCase (SCaseLitScrut s) = valueNoStepAgree ag VLit s
stepUniqueAgree ag (SCaseLitScrut s) SLitCase = valueNoStepAgree (ctxAgreeSym ag) VLit s
stepUniqueAgree ag (SLitCaseCast _) (SCaseLitScrut s) = valueNoStepAgree ag (VCastR CRVLit) s
stepUniqueAgree ag (SCaseLitScrut s) (SLitCaseCast _) = valueNoStepAgree (ctxAgreeSym ag) (VCastR CRVLit) s
stepUniqueAgree ag (SCaseLitScrut s) (SCaseLitScrut t) = case stepUniqueAgree ag s t of Refl -> Refl
stepUniqueAgree ag (SCase _ l) (SCase _ m) = case lookupUnique l m of
    Refl -> Refl
stepUniqueAgree ag (SCase ready _) (SCaseScrut s) = valueNoStepAgree ag (VCon ready) s
stepUniqueAgree ag (SCaseScrut s) (SCase ready _) = valueNoStepAgree (ctxAgreeSym ag) (VCon ready) s
stepUniqueAgree ag (SCaseScrut s) (SCaseScrut t) = case stepUniqueAgree ag s t of
    Refl -> Refl
stepUniqueAgree ag (SCaseR _ l) (SCaseR _ m) = case lookupUnique l m of
    Refl -> Refl
stepUniqueAgree ag (SCaseR ready _) (SCaseRScrut s) = valueNoStepAgree ag (VCon ready) s
stepUniqueAgree ag (SCaseRScrut s) (SCaseR ready _) = valueNoStepAgree (ctxAgreeSym ag) (VCon ready) s
stepUniqueAgree ag (SCaseRScrut s) (SCaseRScrut t) = case stepUniqueAgree ag s t of
    Refl -> Refl
stepUniqueAgree ag SLet SLet = Refl
stepUniqueAgree ag SFix SFix = Refl
stepUniqueAgree ag SSizeOrdBeta SSizeOrdBeta = Refl
stepUniqueAgree ag SSizeOrdBeta (SSizeOrdAppL s) = valueNoStepAgree ag VSizeOrdLam s
stepUniqueAgree ag (SSizeOrdAppL s) SSizeOrdBeta = valueNoStepAgree (ctxAgreeSym ag) VSizeOrdLam s
stepUniqueAgree ag (SPushRSizeOrdAppLt _) (SPushRSizeOrdAppLt _) = Refl
stepUniqueAgree ag (SPushRSizeOrdAppLt _) (SSizeOrdAppL s) = valueNoStepAgree ag (VCastR (CRVLam LVSizeOrdLam)) s
stepUniqueAgree ag (SSizeOrdAppL s) (SPushRSizeOrdAppLt _) = valueNoStepAgree (ctxAgreeSym ag) (VCastR (CRVLam LVSizeOrdLam)) s
stepUniqueAgree ag (SPushRSizeOrdAppLe _) (SPushRSizeOrdAppLe _) = Refl
stepUniqueAgree ag (SPushRSizeOrdAppLe _) (SSizeOrdAppL s) = valueNoStepAgree ag (VCastR (CRVLam LVSizeOrdLam)) s
stepUniqueAgree ag (SSizeOrdAppL s) (SPushRSizeOrdAppLe _) = valueNoStepAgree (ctxAgreeSym ag) (VCastR (CRVLam LVSizeOrdLam)) s
stepUniqueAgree ag (SSizeOrdAppL s) (SSizeOrdAppL t) = case stepUniqueAgree ag s t of Refl -> Refl
stepUniqueAgree ag SSizeSubBeta SSizeSubBeta = Refl
stepUniqueAgree ag SSizeSubBeta (SSizeSubAppL s) = valueNoStepAgree ag VSizeSubLam s
stepUniqueAgree ag (SSizeSubAppL s) SSizeSubBeta = valueNoStepAgree (ctxAgreeSym ag) VSizeSubLam s
stepUniqueAgree ag (SPushRSizeSubApp _) (SPushRSizeSubApp _) = Refl
stepUniqueAgree ag (SPushRSizeSubApp _) (SSizeSubAppL s) = valueNoStepAgree ag (VCastR (CRVLam LVSizeSubLam)) s
stepUniqueAgree ag (SSizeSubAppL s) (SPushRSizeSubApp _) = valueNoStepAgree (ctxAgreeSym ag) (VCastR (CRVLam LVSizeSubLam)) s
stepUniqueAgree ag (SSizeSubAppL s) (SSizeSubAppL t) = case stepUniqueAgree ag s t of Refl -> Refl
stepUniqueAgree ag SForceBeta SForceBeta = Refl
stepUniqueAgree ag SForceBeta (SForceCong s) = valueNoStepAgree ag VDelay s
stepUniqueAgree ag (SForceCong s) SForceBeta = valueNoStepAgree (ctxAgreeSym ag) VDelay s
stepUniqueAgree ag (SForceSubDelay _) (SForceSubDelay _) = Refl
stepUniqueAgree ag (SForceSubDelay vv) (SForceCong s) = valueNoStepAgree ag (VCoerceSize Refl vv) s
stepUniqueAgree ag (SForceCong s) (SForceSubDelay vv) = valueNoStepAgree (ctxAgreeSym ag) (VCoerceSize Refl vv) s
stepUniqueAgree ag (SForceCloseCo _) (SForceCloseCo _) = Refl
stepUniqueAgree ag (SForceCloseCo vv) (SForceCong s) = valueNoStepAgree ag (VCloseCo ICCVDelay vv) s
stepUniqueAgree ag (SForceCong s) (SForceCloseCo vv) = valueNoStepAgree (ctxAgreeSym ag) (VCloseCo ICCVDelay vv) s
stepUniqueAgree ag (SPushRForce _ _) (SPushRForce _ _) = Refl
stepUniqueAgree ag (SPushRForce dv _) (SForceCong s) = castRDelayNoStepAgree ag dv s
stepUniqueAgree ag (SForceCong s) (SPushRForce dv _) = castRDelayNoStepAgree (ctxAgreeSym ag) dv s
stepUniqueAgree ag (SForceCong s) (SForceCong t) = case stepUniqueAgree ag s t of Refl -> Refl
stepUniqueAgree ag SCoerceSizeRefl SCoerceSizeRefl = Refl
stepUniqueAgree ag SCoerceSizeRefl (SCoerceSizeCong eq _) = case eq of {}
stepUniqueAgree ag (SCoerceSizeCong eq _) SCoerceSizeRefl = case eq of {}
stepUniqueAgree ag SCoerceSizeTrans SCoerceSizeTrans = Refl
stepUniqueAgree ag SCoerceSizeTrans (SCoerceSizeCong eq _) = case eq of {}
stepUniqueAgree ag (SCoerceSizeCong eq _) SCoerceSizeTrans = case eq of {}
stepUniqueAgree ag SCoerceSizeCast SCoerceSizeCast = Refl
stepUniqueAgree ag SCoerceSizeCast (SCoerceSizeCong eq _) = case eq of {}
stepUniqueAgree ag (SCoerceSizeCong eq _) SCoerceSizeCast = case eq of {}
stepUniqueAgree ag (SCoerceSizeCong _ s) (SCoerceSizeCong _ t) = case stepUniqueAgree ag s t of Refl -> Refl
stepUniqueAgree ag (SCoerceSizeConCov _ ld1 lc1) (SCoerceSizeConCov _ ld2 lc2) = case lookupUnique ld1 ld2 of
    Refl -> case lookupUnique lc1 lc2 of Refl -> Refl
stepUniqueAgree ag (SCoerceSizeConCov ready _ _) (SCoerceSizeCong _ s) = valueNoStepAgree ag (VCon ready) s
stepUniqueAgree ag (SCoerceSizeCong _ s) (SCoerceSizeConCov ready _ _) = valueNoStepAgree (ctxAgreeSym ag) (VCon ready) s
stepUniqueAgree ag (SCoerceSizeConContra _ ld1 lc1) (SCoerceSizeConContra _ ld2 lc2) = case lookupUnique ld1 ld2 of
    Refl -> case lookupUnique lc1 lc2 of Refl -> Refl
stepUniqueAgree ag (SCoerceSizeConContra ready _ _) (SCoerceSizeCong _ s) = valueNoStepAgree ag (VCon ready) s
stepUniqueAgree ag (SCoerceSizeCong _ s) (SCoerceSizeConContra ready _ _) = valueNoStepAgree (ctxAgreeSym ag) (VCon ready) s
stepUniqueAgree ag (SCloseCoCong s) (SCloseCoCong t) = case stepUniqueAgree (CtxAgreeCons ag) s t of Refl -> Refl
stepUniqueAgree ag (SCloseCoCong s) (SCloseCoCon ready _ _) = valueNoStepAgree (ctxAgreeSym (CtxAgreeCons ag)) (VCon ready) s
stepUniqueAgree ag (SCloseCoCon ready _ _) (SCloseCoCong s) = valueNoStepAgree (CtxAgreeCons ag) (VCon ready) s
stepUniqueAgree ag (SCloseCoCon _ lp1 _) (SCloseCoCon _ lp2 _) = case lookupUnique lp1 lp2 of Refl -> Refl

-- | The step relation is deterministic in every context @g@.
stepUnique :: Step sig g e e1 -> Step sig g e e2 -> e1 :~: e2
stepUnique = stepUniqueAgree CtxAgreeRefl

-- | Recover the target of an ordinary primitive observation.
primitiveTarget :: foreach (sig :: Sig) (g :: List Entry) (e :: Expr) -> PrimFieldReduction sig g e e' -> Is e'
primitiveTarget sig g e (FieldReduces s) = stepTarget sig g e s
primitiveTarget _ _ (ECastR (ELit l) _) (FieldDropsCast _) = Is (ELit l)

-- | Recover the retained target expression list of a single strict-field step.
fieldTarget :: foreach (sig :: Sig) (g :: List Entry) (es :: List Expr) -> FieldStep ELit (PrimFieldReduction sig g) ord es fs -> Is fs
fieldTarget sig g (e : es) (FieldHere (FieldReduces s)) = case stepTarget sig g e s of Is v -> Is (v : es)
fieldTarget _ _ (ECastR (ELit l) _ : es) (FieldHere (FieldDropsCast _)) = Is (ELit l : es)
fieldTarget sig g (e : es) (FieldPastPrim s) = case fieldTarget sig g es s of Is fs -> Is (e : fs)
fieldTarget sig g (e : es) (FieldPastLazy _ s) = case fieldTarget sig g es s of Is fs -> Is (e : fs)
fieldTarget sig g es (FieldPastErased _ s) = fieldTarget sig g es s

-- | Recover the target of an ordinary term reduction in context @g@.
stepTarget :: forall e'. foreach (sig :: Sig) (g :: List Entry) (e :: Expr) -> Step sig g e e' -> Is e'
stepTarget sig g e st = case st of
    SConField s -> case e of
        ECon d i ts ord xs kos es -> case fieldTarget sig g es s of Is fs -> Is (ECon d i ts ord xs kos fs)
    SBeta -> case e of EApp (ELam _ _ _ b) arg -> Is (substE Zero (termRepl arg) b)
    SBetaR -> case e of EApp (ELamR _ _ _ _ b) arg -> Is (substE Zero (termRepl arg) b)
    STBeta -> case e of ETApp (ETLam _ _ b) t -> Is (substE Zero (typeRepl t) b)
    SCoBeta -> case e of ECoApp (ECoLam _ _ b) co -> Is (substE Zero (coerRepl co) b)
    SCoBetaR -> case e of ECoAppR (ECoLamR _ _ b) co -> Is (substE Zero (repRepl co) b)
    SAppL st' -> case e of
        EApp f arg -> case stepTarget sig g f st' of
            Is f' -> Is (EApp f' arg)
    STAppL st' -> case e of
        ETApp e0 t -> case stepTarget sig g e0 st' of
            Is e' -> Is (ETApp e' t)
    SCoAppL st' -> case e of
        ECoApp f co -> case stepTarget sig g f st' of
            Is f' -> Is (ECoApp f' co)
    SCoAppLR st' -> case e of
        ECoAppR f co -> case stepTarget sig g f st' of
            Is f' -> Is (ECoAppR f' co)
    SCastCong _ st' -> case e of
        ECast e0 co -> case stepTarget sig g e0 st' of
            Is e' -> Is (ECast e' co)
    SCastLam _ -> case e of ECast v co -> Is (ECastR v (RCoSub co))
    SCastMatch -> case e of ECast v co -> Is (ECastR v (RCoSub co))
    SCastMultOne -> case e of ECast v co -> Is (ECastR v (RCoSub co))
    SCastMultMany -> case e of ECast v co -> Is (ECastR v (RCoSub co))
    SCastMultMul -> case e of ECast v co -> Is (ECastR v (RCoSub co))
    SCastSize0 -> case e of ECast v co -> Is (ECastR v (RCoSub co))
    SCastSizeUp -> case e of ECast v co -> Is (ECastR v (RCoSub co))
    SCastSizeMax -> case e of ECast v co -> Is (ECastR v (RCoSub co))
    SCastSizeFin -> case e of ECast v co -> Is (ECastR v (RCoSub co))
    SCastSizeInfty -> case e of ECast v co -> Is (ECastR v (RCoSub co))
    SCastLit -> case e of ECast v co -> Is (ECastR v (RCoSub co))
    SCastSolo -> case e of ECast v co -> Is (ECastR v (RCoSub co))
    SCastUTuple -> case e of ECast v co -> Is (ECastR v (RCoSub co))
    SCastUSum -> case e of ECast v co -> Is (ECastR v (RCoSub co))
    SCastPack _ -> case e of ECast v co -> Is (ECastR v (RCoSub co))
    SCastSubMult _ _ -> case e of ECast v co -> Is (ECastR v (RCoSub co))
    SCastDelay -> case e of ECast v co -> Is (ECastR v (RCoSub co))
    SCastCoerceSize _ _ -> case e of ECast v co -> Is (ECastR v (RCoSub co))
    SCastCloseCo _ _ -> case e of ECast v co -> Is (ECastR v (RCoSub co))
    SUnpack _ -> case e of EUnpack _ schema p _ body -> Is (openPackBody (THidden p) (EPrivateField schema p p) body)
    SSuspendScrut s -> case e of EPrivateField schema orig cur -> case stepTarget sig g cur s of Is q -> Is (EPrivateField schema orig q)
    SSuspendPack _ _ -> case e of EPrivateField (TExists _ _ b) orig cur@(EPack _ w field) -> Is (ECastR field (RCoReplay (instTy b w) (instTy b (THidden orig)) orig cur))
    SSuspendCast _ _ _ -> case e of
        EPrivateField (TExists _ k b) orig cur@(ECastR (EPack (TExists f k1 b1) w field) gamma) -> case pushedParts f k1 b1 k b w field gamma of
            Is2 w2 e2 -> Is (ECastR e2 (RCoReplay (instTy b w2) (instTy b (THidden orig)) orig cur))
    SObservedScrut s -> case e of EObservedCase schema orig cur r arms -> case stepTarget sig g cur s of Is q -> Is (EObservedCase schema orig q r arms)
    SObservedFieldScrut s -> case e of EObservedField schema cur end -> case stepTarget sig g cur s of Is q -> Is (EObservedField schema q end)
    SObservedPack _ -> case e of EObservedCase schema orig cur@(EPack _ w field) r arms -> Is (ECase TMultMany field r (openPackArms w (EObservedField schema orig cur) arms))
    SObservedFieldPack _ -> case e of EObservedField _ (EPack _ _ field) _ -> Is field
    SObservedCast _ _ -> case e of EObservedCase schema@(TExists _ k2 b2) orig cur@(ECastR (EPack (TExists f k1 b1) w field) co) r arms -> case pushedParts f k1 b1 k2 b2 w field co of Is2 w2 e2 -> Is (ECase TMultMany e2 r (openPackArms w2 (EObservedField schema orig cur) arms))
    SObservedFieldCast _ _ -> case e of EObservedField (TExists _ k2 b2) (ECastR (EPack (TExists f k1 b1) w field) co) _ -> case pushedParts f k1 b1 k2 b2 w field co of Is2 _ e2 -> Is e2
    SNestedScrut s -> case e of EUnpackNested t p r arms -> case stepTarget sig g p s of Is q -> Is (EUnpackNested t q r arms)
    SNestedPack _ -> case e of EUnpackNested (TExists _ _ inner) (EPack _ w p) r arms -> Is (EUnpackCase (instTy inner w) p r (substEs (Succ Zero) (shiftRepl Zero (typeRepl w)) arms))
    SNestedCast _ _ -> case e of EUnpackNested (TExists _ k2 inner) (ECastR (EPack (TExists f k1 b1) w p) co) r arms -> case pushedParts f k1 b1 k2 inner w p co of Is2 w2 e2 -> Is (EUnpackCase (instTy inner w2) e2 r (substEs (Succ Zero) (shiftRepl Zero (typeRepl w2)) arms))
    SOpenCaseScrut s -> case e of EUnpackCase t p r arms -> case stepTarget sig g p s of Is p' -> Is (EUnpackCase t p' r arms)
    SOpenCasePack _ -> case e of EUnpackCase _ (EPack _ w p) r arms -> Is (ECase TMultMany p r (substEs Zero (typeRepl w) arms))
    SOpenCaseCast _ _ -> case e of EUnpackCase (TExists _ k2 b2) (ECastR (EPack (TExists f k1 b1) w p) co) r arms -> case pushedParts f k1 b1 k2 b2 w p co of Is2 w2 e2 -> Is (ECase TMultMany e2 r (substEs Zero (typeRepl w2) arms))
    SUnpackPack -> case e of EUnpackPack _ _ w payload body -> Is (openPackBody w payload body)
    SPackCong st' -> case e of
        EPack schema w payload -> case stepTarget sig g payload st' of
            Is payload' -> Is (EPack schema w payload')
    SSubMultRefl -> case e of ESubMult e0 _ -> Is e0
    SSubMultTrans -> case e of ESubMult e0 (SMCoTrans c1 c2) -> Is (ESubMult (ESubMult e0 c1) c2)
    SSubMultCong _ st' -> case e of
        ESubMult e0 sc -> case stepTarget sig g e0 st' of
            Is e' -> Is (ESubMult e' sc)
    SSubMultAppOne _ -> case e of EApp (ESubMult v _) arg -> Is (EApp v arg)
    SSubMultAppArr _ -> case e of EApp (ESubMult v (SMCoArr _ _ _ _ _ sc1 sc2)) arg -> Is (ESubMult (EApp v (ESubMult arg sc1)) sc2)
    SSubMultTApp _ -> case e of ETApp (ESubMult v (SMCoAll _ _ _ sc)) t -> Is (ESubMult (ETApp v t) (substSubMultCo Zero (typeRepl t) sc))
    SSubMultAppPi _ -> case e of EApp (ESubMult v (SMCoPi _ _ _ _ sc)) arg -> Is (ESubMult (EApp v arg) (substSubMultCo Zero (termRepl arg) sc))
    SCastCon _ _ _ -> case e of ECast v co -> Is (ECastR v (RCoSub co))
    SPush (LookupAlg ld alg) lc _ dco eq -> case e of
        ECast (ECon d j _ _ xs kos es) co -> case lookupVal sig ld of
            Is decl -> case alg of
                AlgInd -> case decl of
                    MkDecl ks cs -> case lookupVal cs lc of
                        Is (MkCon slots) -> case coEnds sig g co dco of
                            Is2 _ u2 -> case isConSpineVal (tConSpine u2) eq of
                                Is2 _ ts2 ->
                                    let c0 = kpushParams ks co (CoRefl (substParams [] (conPushTy ks slots))) Zero
                                     in Is (ECon d j ts2 (slotOrder slots) (kpushXs slots c0 xs kos es) (kpushKos slots c0 xs kos es) (kpushEs slots c0 xs kos es))
                AlgCo -> case decl of
                    MkCoDecl ks cs -> case lookupVal cs lc of
                        Is (MkCon slots) -> case coEnds sig g co dco of
                            Is2 _ u2 -> case isConSpineVal (tConSpine u2) eq of
                                Is2 _ ts2 ->
                                    let c0 = kpushParams ks co (CoRefl (substParams [] (conPushTy ks slots))) Zero
                                     in Is (ECon d j ts2 (slotOrder slots) (kpushXs slots c0 xs kos es) (kpushKos slots c0 xs kos es) (kpushEs slots c0 xs kos es))
    SCastTrans -> case e of ECast (ECast v c1) c2 -> Is (ECast v (CoTrans c1 c2))
    SCastNomR -> case e of ECast (ECastR v rco) co -> Is (ECastR v (RCoTrans rco (RCoSub co)))
    SCastRCong _ st' -> case e of
        ECastR e0 rco -> case stepTarget sig g e0 st' of
            Is e' -> Is (ECastR e' rco)
    SCastRNom -> case e of ECastR (ECast v c1) r2 -> Is (ECastR v (RCoTrans (RCoSub c1) r2))
    SCastRTrans -> case e of ECastR (ECastR v r1) r2 -> Is (ECastR v (RCoTrans r1 r2))
    SPushRCon _ drco eq -> case e of
        ECastR (ECon d j _ ord xs kos es) rco -> case rcoEnds sig g rco drco of
            Is2 _ u2 -> case isConSpineVal (tConSpine u2) eq of
                Is2 _ ts2 -> Is (ECon d j ts2 ord (pushXsOrdR ord j rco xs Zero xs kos es) (pushKosOrdR ord j rco xs Zero kos es kos es) (pushEsOrdR ord j rco xs Zero kos es kos es))
    SPushRApp -> case e of
        EApp (ECastR v rco) arg -> Is (ECastR (EApp v (ECastR arg (RCoSym (RCoFunDom rco)))) (RCoFunInst rco arg))
    SPushRAppR -> case e of
        EApp (ECastR v rco) arg -> Is (ECastR (EApp v (ECastR arg (RCoSym (RCoFunDom rco)))) (RCoFunInst rco arg))
    SPushRAppSM _ _ -> case e of
        EApp (ECastR v rco) arg -> Is (ECastR (EApp v (ECastR arg (RCoSym (RCoFunDom rco)))) (RCoFunInst rco arg))
    SPushRAppCS _ -> case e of
        EApp (ECastR v rco) arg -> Is (ECastR (EApp v (ECastR arg (RCoSym (RCoFunDom rco)))) (RCoFunInst rco arg))
    SPushRAppCloseCo _ -> case e of
        EApp (ECastR v rco) arg -> Is (ECastR (EApp v (ECastR arg (RCoSym (RCoFunDom rco)))) (RCoFunInst rco arg))
    SPushRTAppK _ -> case e of
        ETApp (ECastR v rco) t -> Is (ECastR (ETApp v (TTm (ECast (unreflect t) (CoSym (CoKindDom (KCoAllDom rco)))))) (RCoInstK rco t))
    SPushRTAppArr _ _ -> case e of
        ETApp (ECastR v rco) t -> Is (ECastR (ETApp v (TCast t (KCoSym (KCoAllDom rco)))) (RCoInstArr rco t))
    SPushRTAppKSM _ _ -> case e of
        ETApp (ECastR v rco) t -> Is (ECastR (ETApp v (TTm (ECast (unreflect t) (CoSym (CoKindDom (KCoAllDom rco)))))) (RCoInstK rco t))
    SPushRTAppArrSM _ _ _ -> case e of
        ETApp (ECastR v rco) t -> Is (ECastR (ETApp v (TCast t (KCoSym (KCoAllDom rco)))) (RCoInstArr rco t))
    SPushRCoApp -> case e of
        ECoApp (ECastR v rco) co -> Is (ECastR (ECoApp v (CoTrans (CoCoArrL rco) (CoTrans co (CoSym (CoCoArrR rco))))) (RCoCoInst rco co))
    SPushRCoAppR -> case e of
        ECoAppR (ECastR v rco) co -> Is (ECastR (ECoAppR v (RCoTrans (RCoRCoArrL rco) (RCoTrans co (RCoSym (RCoRCoArrR rco))))) (RCoRCoInst rco co))
    SCaseMatchScrut st' -> case e of
        ECaseMatch e0 r m u -> case stepTarget sig g e0 st' of
            Is e' -> Is (ECaseMatch e' r m u)
    SCaseMatchM -> case e of
        ECaseMatch _ _ m _ -> Is m
    SCaseMatchCastM -> case e of
        ECaseMatch _ _ m _ -> Is m
    SCaseMatchU -> case e of
        ECaseMatch _ _ _ u -> Is u
    SCaseMatchCastU -> case e of
        ECaseMatch _ _ _ u -> Is u
    SCaseSoloScrut s -> case e of
        ECaseSolo producer arm -> case stepTarget sig g producer s of
            Is producer' -> Is (ECaseSolo producer' arm)
    SCaseSolo -> case e of ECaseSolo (ESolo field) arm -> Is (EApp arm field)
    SCaseSoloCast _ -> case e of
        ECaseSolo (ECastR (ESolo field) rco) arm -> Is (EApp arm (ECastR field (RCoSoloField rco)))
    SIntAddLeft s -> case e of
        EIntAdd w a b -> case primitiveTarget sig g a s of Is a' -> Is (EIntAdd w a' b)
    SIntAddRight s -> case e of
        EIntAdd w a b -> case primitiveTarget sig g b s of Is b' -> Is (EIntAdd w a b')
    SIntAddValues -> case e of
        EIntAdd w (ELit (LInt a)) (ELit (LInt b)) -> Is (ELit (LInt (addMachineInt w a b)))
    SPrimOp1Arg s -> case e of
        EPrimOp1 w op a -> case primitiveTarget sig g a s of Is a' -> Is (EPrimOp1 w op a')
    SPrimOp1Val eq -> case e of
        EPrimOp1 w op (ELit l) -> case justPrimLitVal (evalPrimOp1Lit w op l) eq of
            Is res -> Is (ELit res)
    SPrimOp2Left s -> case e of
        EPrimOp2 w op a b -> case primitiveTarget sig g a s of Is a' -> Is (EPrimOp2 w op a' b)
    SPrimOp2Right s -> case e of
        EPrimOp2 w op a b -> case primitiveTarget sig g b s of Is b' -> Is (EPrimOp2 w op a b')
    SPrimOp2Val eq -> case e of
        EPrimOp2 w op (ELit l1) (ELit l2) -> case justPrimLitVal (evalPrimOp2Lit w op l1 l2) eq of
            Is res -> Is (ELit res)
    SCaseUTupleScrut s -> case e of
        ECaseUTuple e0 r arm -> case stepTarget sig g e0 s of Is e' -> Is (ECaseUTuple e' r arm)
    SCaseUTuple -> case e of
        ECaseUTuple (EUTuple _ _ es) _ arm -> Is (applyArgs arm es)
    SCaseUTupleCast _ _ -> case e of
        ECaseUTuple (ECastR (EUTuple _ _ es) rco) _ arm -> Is (applyArgs arm (castUTupleElems Zero rco es))
    SCaseUSumScrut s -> case e of
        ECaseUSum e0 r arms -> case stepTarget sig g e0 s of Is e' -> Is (ECaseUSum e' r arms)
    SCaseUSum l -> case e of
        ECaseUSum (EUSum _ _ _ v) _ arms -> case lookupVal arms l of Is arm -> Is (EApp arm v)
    SCaseUSumCast _ l -> case e of
        ECaseUSum (ECastR (EUSum _ _ i v) rco) _ arms -> case lookupVal arms l of Is arm -> Is (EApp arm (ECastR v (RCoUSumElem i rco)))
    SCaseLitScrut st' -> case e of
        ECaseLit e0 r keys arms def -> case stepTarget sig g e0 st' of
            Is e' -> Is (ECaseLit e' r keys arms def)
    SLitCase -> case e of
        ECaseLit (ELit l) _ keys arms def -> Is (substE Zero (termRepl (ELit l)) (branchAt (findLit l keys) arms def))
    SLitCaseCast _ -> case e of
        ECaseLit (ECastR (ELit l) _) _ keys arms def -> Is (substE Zero (termRepl (ELit l)) (branchAt (findLit l keys) arms def))
    SCaseScrut st' -> case e of
        ECase q e0 r alts -> case stepTarget sig g e0 st' of
            Is e' -> Is (ECase q e' r alts)
    SCase _ la -> case e of
        ECase _ (ECon _ _ _ ord xs kos es) _ alts -> case lookupVal alts la of
            Is alt -> Is (applyOrd ord alt xs kos es)
    SCaseRScrut st' -> case e of
        ECaseR q i e0 co r alts -> case stepTarget sig g e0 st' of
            Is e' -> Is (ECaseR q i e' (CoTrans co (CoStep e0 e')) r alts)
    SCaseR _ la -> case e of
        ECaseR _ _ (ECon _ _ _ ord xs kos es) co _ alts -> case lookupVal alts la of
            Is alt -> Is (ECoApp (applyOrd ord alt xs kos es) co)
    SLet -> case e of ELet _ _ e0 b -> Is (substE Zero (termRepl e0) b)
    SFix -> case e of EFix a e0 -> Is (substE Zero (termRepl (EFix a e0)) e0)
    SSizeOrdBeta -> case e of ESizeOrdApp (ESizeOrdLam _ b) ev -> Is (substE Zero (sizeOrdRepl ev) b)
    SSizeSubBeta -> case e of ESizeSubApp (ESizeSubLam _ _ b) sc -> Is (substE Zero (sizeSubRepl sc) b)
    SSizeOrdAppL st' -> case e of
        ESizeOrdApp f ev -> case stepTarget sig g f st' of Is f' -> Is (ESizeOrdApp f' ev)
    SSizeSubAppL st' -> case e of
        ESizeSubApp f sc -> case stepTarget sig g f st' of Is f' -> Is (ESizeSubApp f' sc)
    SForceCong st' -> case e of
        EForce j ev d -> case stepTarget sig g d st' of Is d' -> Is (EForce j ev d')
    SForceBeta -> case e of EForce j ev (EDelay _ _ _ body) -> Is (ESizeOrdApp (ETApp body j) ev)
    SForceSubDelay _ -> case e of
        EForce j ev (ECoerceSize v (SubDelay s _ _ _ _ le pw)) ->
            Is (ECoerceSize (EForce j (SOrdTransLtLe s ev le) v) (instSizeSubDelay pw j ev))
    SCoerceSizeRefl -> case e of ECoerceSize e0 _ -> Is e0
    SCoerceSizeTrans -> case e of ECoerceSize e0 (SubTrans s1 s2) -> Is (ECoerceSize (ECoerceSize e0 s1) s2)
    SCoerceSizeCast -> case e of
        ECoerceSize e0 (SubCast sc co) -> Is (ECast (ECoerceSize (ECast e0 (CoSym (CoSizeSubL co))) sc) (CoSizeSubR co))
    SCoerceSizeCong _ st' -> case e of
        ECoerceSize e0 sc -> case stepTarget sig g e0 st' of Is e' -> Is (ECoerceSize e' sc)
    SCoerceSizeConCov _ ld lc -> case e of
        ECoerceSize (ECon d c _ _ xs kos es) (SubCov _ _ pre post i j ev) -> case lookupVal sig ld of
            Is (MkDecl _ cs) -> case lookupVal cs lc of
                Is (MkCon slots) ->
                    Is
                        ( ECon
                            d
                            c
                            (appendTys pre (j : post))
                            (slotOrder slots)
                            xs
                            (pushSizeSubKos VarCov (lenTys post) (tyArgs (revTys (appendTys pre (i : post)))) (tyArgs (revTys (appendTys pre (j : post)))) ev slots xs kos es)
                            (pushSizeSubEs sig VarCov (lenTys post) (tyArgs (revTys (appendTys pre (i : post)))) (tyArgs (revTys (appendTys pre (j : post)))) ev slots xs kos es)
                        )
    SCoerceSizeConContra _ ld lc -> case e of
        ECoerceSize (ECon d c _ _ xs kos es) (SubContra _ _ pre post i j ev) -> case lookupVal sig ld of
            Is (MkCoDecl _ cs) -> case lookupVal cs lc of
                Is (MkCon slots) ->
                    Is
                        ( ECon
                            d
                            c
                            (appendTys pre (j : post))
                            (slotOrder slots)
                            xs
                            (pushSizeSubKos VarContra (lenTys post) (tyArgs (revTys (appendTys pre (i : post)))) (tyArgs (revTys (appendTys pre (j : post)))) ev slots xs kos es)
                            (pushSizeSubEs sig VarContra (lenTys post) (tyArgs (revTys (appendTys pre (i : post)))) (tyArgs (revTys (appendTys pre (j : post)))) ev slots xs kos es)
                        )
    SCoerceSizeAppFun _ -> case e of
        EApp (ECoerceSize v (SubFun _ _ _ s1 s2)) arg -> Is (ECoerceSize (EApp v (ECoerceSize arg s1)) s2)
    SCloseCoCong st' -> case e of
        ECloseCo tgt body -> case stepTarget sig (EType (kVal TSize) : g) body st' of Is body' -> Is (ECloseCo tgt body')
    SCloseCoCon _ lp _ -> case e of
        ECloseCo (CCTCon d pre post plans) (ECon _ c _ ord xs kos es) -> case lookupVal plans lp of
            Is plan -> Is (ECon d c (appendTys pre (TSizeInfty : post)) ord (pushCloseCoXs plan ord xs) (pushCloseCoKos plan ord kos) (pushCloseCoEs plan ord es))
    SForceCloseCo _ -> case e of
        EForce j _ (ECloseCo _ v) -> Is (EForce j (SOrdFinLt (SOrdUpLt j)) (substE Zero (typeRepl (TSizeUp j)) v))
    SAppCloseCo _ -> case e of
        EApp (ECloseCo (CCTArr _ _ _ _ tgt) v) arg -> Is (ECloseCo tgt (EApp v (shiftE Zero arg)))
    SPushRSizeOrdAppLt _ -> case e of
        ESizeOrdApp (ECastR v rco) ev ->
            Is (ECastR (ESizeOrdApp v (SOrdCast ev (CoSizeOrdL (CoSym (CoSizeArrDom rco))) (CoSizeOrdR (CoSym (CoSizeArrDom rco))))) (RCoSizeArrCod rco))
    SPushRSizeOrdAppLe _ -> case e of
        ESizeOrdApp (ECastR v rco) ev ->
            Is (ECastR (ESizeOrdApp v (SOrdCast ev (CoSizeOrdL (CoSym (CoSizeArrDom rco))) (CoSizeOrdR (CoSym (CoSizeArrDom rco))))) (RCoSizeArrCod rco))
    SPushRSizeSubApp _ -> case e of
        ESizeSubApp (ECastR v rco) sc ->
            Is (ECastR (ESizeSubApp v (SubCast sc (CoSym (CoSizeArrDom rco)))) (RCoSizeArrCod rco))
    SPushRForce _ _ -> case e of
        EForce j ev (ECastR v rco) ->
            Is (ECastR (EForce j (SOrdCast ev (CoRefl j) (CoSym (CoDelayedSize rco))) v) (RCoApp (RCoSub (CoDelayedFn rco)) (CoRefl j)))

-- | Extract a retained primitive literal from a 'Just' equality.
justPrimLitVal :: forall l. foreach (m :: Maybe PrimLit) -> m :~: Just l -> Is l
justPrimLitVal Nothing eq = case eq of {}
justPrimLitVal (Just l) Refl = Is l

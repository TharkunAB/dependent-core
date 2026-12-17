{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The substitution lemma for the judgments of the second kernel.

See Note [Substitution derivations].
-}
module DHCore.Dep.Subst (
    Thick (..),
    thickOf (..),
    HitM (..),
    Hit,
    toIrrelHit,
    hitKE,
    relSub,
    SubstAtM (..),
    SubstAt,
    toIrrelSub,
    hitOf (..),
    LookupSub (..),
    lookupSubst (..),
    under (..),
    wfKindSubst (..),
    wfResultKindSubst (..),
    krepTysSubst (..),
    kutupleTysSubst (..),
    kindSubst (..),
    kargsSubst (..),
    altsSubst (..),
    castKindVarKind (..),
    adjustAllBodyKind (..),
    adjustFunBodyWfKind (..),
    adjustCoFunBodyWfKind (..),
    adjustLamBodyTy (..),
    adjustLamBodyTyFresh (..),
    adjustLamRBodyTy (..),
    adjustTLamBodyTy (..),
    adjustCoLamBodyTy (..),
    adjustFixBodyTy (..),
    apartSubst (..),
    kcoSubst (..),
    coSubst (..),
    rcoSubst (..),
    rcoListSubst (..),
    rcoArgsSubst (..),
    subMultSubst (..),
    sizeOrdSubst (..),
    sizeSubSubst (..),
    closeCoTargetOkSubst (..),
    tySubst (..),
    utupleExprsSubst (..),
    usumAltsSubst (..),
    runtimeSubst (..),
    someRuntimeSubst (..),
    valueSubst (..),
    delayValSubst (..),
    castRValSubst (..),
    fieldSubst (..),
    witnessSubst (..),
    stepSubst (..),
    traceSubst (..),
) where

import DHCore.Arith (LE (..), ltZeroSucc, thickEq)
import DHCore.Dep.AlmostDevoid (devoidKSubst, devoidShiftedReplacement, devoidSubst)
import DHCore.Dep.Context
import DHCore.Dep.Ends (allFreshPlan (..), conPushTy (..), kpushEs (..), kpushKos (..), kpushParams (..), kpushXs (..), planMatchesArgsSubst (..), pushCloseCoEs (..), pushCloseCoKos (..), pushCloseCoXs (..), pushEsOrdR (..), pushKosOrdR (..), pushSizeSubEs (..), pushSizeSubKos (..), pushXsOrdR (..))
import DHCore.Dep.Erase (eraseE (..), eraseSubstTys (..), eraseTys (..))
import DHCore.Dep.Family.Equation (FamilyRule (..), executableRules (..), patternArgs (..))
import DHCore.Dep.Fresh (FreshTy, freshShiftedRepl, freshSubstTy, letIndexSubst)
import DHCore.Dep.Lemmas
import DHCore.Dep.Meta (kindedCanon, reflectKind, substAltTy, substGAltRTy, substGAltTyH, substPrimRepTy, substSizeOrdPred, substSizeSortKind, typedCanon, unreflectTyping)
import DHCore.Dep.Par (substSelected (..))
import DHCore.Dep.Params (shiftUR, substParamsDUK, substParamsDUTy, substTyArgs)
import DHCore.Dep.PrimCase (branchAt (..), findLit (..))
import DHCore.Dep.Rel (relWk, relWkCo, relWkKCo, relWkKind, relWkRCo, relWkRuntime, relWkSizeOrd, relWkSizeSub, relWkWfKind, toIrrel)
import DHCore.Dep.Retained
import DHCore.Dep.Sig (LookupAlg (..), slotOrder (..))
import DHCore.Dep.Step (stepTarget, witnessOfPack)
import DHCore.Dep.StepLemmas (funSubMultSubst, lamSubst, lenTysSubst, lookupSubstCloseCoPlans, lookupSubstE, readySubst, shiftCohEvidence, shiftCohRepl, shiftUnreflect, substAllDRight, substApplyArgs, substApplyOrd, substBranchAt, substCall, substCallE, substCanonTm, substCastUTupleElems, substCoArrRight, substCoLamBody, substCohRepl, substDummyArgs, substFieldMultsOk, substFixBody, substInstSizeSubDelay, substInstSlotAt, substKCoFunRight, substKFunRight, substKPushEs, substKPushKos, substKPushParams, substKPushXs, substLamBody, substNestedArms, substNestedPackArms, substObservedArms, substPackArms, substPackInst, substPackWitness, substParamsKindU, substParamsListU, substParamsU, substPiDRight, substPiDRightR, substPushCloseCoEs, substPushCloseCoKos, substPushCloseCoXs, substPushEsOrdR, substPushKosOrdR, substPushSizeSubEs, substPushSizeSubKos, substPushXsOrdR, substReflect, substRevTys, substSlotMultsOk, substTConSpine, substTConSpineCast, substTLamBody, substUTupleAltTy, substUnreflect, substUnreflects, substWitnessArms, substWitnessInst)
import DHCore.Dep.StrictFields (FieldStep (..))
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import DHCore.Dep.Weaken
import DHCore.Type (thick (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Star (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Substitution derivations]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Every substitution of the kernel is coherent: its replacements are
@cohEvidence k0 e0@ (Note [Coherent replacements] in "DHCore.Dep.Syntax"). So
the lemmas take the coercion @k0@ and the expression @e0@, and the lemmas on
'reflect' and 'Step' under substitution apply.

@SubstAt sig c g g' k0 e0 h@ says that the substitution at position @c@
takes the context @g@ to @g'@. The entry at position @c@ of @g@ becomes @h@
in @g'@, and each level holds the derivation of the replacement for @h@
('Hit'), with retained copies of the replacements. 'SZ' holds the
derivation that the caller gives; 'SS' moves the substitution under one more
entry and holds the weakened derivation ('under').

'lookupSubst' matches on a 'SubstAt' and gets the inner cutoff and the
inner replacements from the 'Hit': these values cannot be computed back from the shifted outer values. Under a binder, the shifted
replacements @cohEvidence (shiftRArg Zero k0) (shiftE Zero e0)@ are the shift of
the coherent replacements ('shiftCohRepl').
-}

-- | @Thick c x y@: @thick c x = Just y@.
type Thick :: Nat -> Nat -> Nat -> Type
data Thick c x y where
    ThZ :: Thick Zero (Succ y) y
    ThS0 :: Thick (Succ c) Zero Zero
    ThSS :: Thick c x y -> Thick (Succ c) (Succ x) (Succ y)

-- | The equation of a 'Thick' derivation.
thickOf :: Thick c x y -> thick c x :~: Just y
thickOf ThZ = Refl
thickOf ThS0 = Refl
thickOf (ThSS p) = case thickOf p of
    Refl -> Refl

{- | The derivation of the replacement for the substituted entry, with
retained copies of the replacements and the evaluation mode of term hits.
-}
type HitM :: EvalMode -> Sig -> List Entry -> RArg -> Expr -> Entry -> Type
data HitM m sig g k0 e0 en where
    HitType :: Is t -> HasKind sig g t k -> HitM m sig g (RANom (CoRefl unitBody)) (unreflect t) (EType k)
    HitTerm :: Is e -> HasTypeM m sig g e a -> HitM m sig g (RANom (CoRefl unitBody)) e (ETerm a)
    HitRet :: Is e -> HasTypeM m sig g e a -> HitM m sig g (RANom (CoRefl unitBody)) e (ERet a)
    HitRep :: Is k -> RCoHas sig g k t1 t2 -> HitM m sig g (RARep k) (ETy unitBody) (ECoerR t1 t2)
    HitCoer :: Is k -> CoHas sig g k t1 t2 -> HitM m sig g (RANom k) (ETy unitBody) (ECoer t1 t2)
    HitSizeOrd :: Is ev -> SizeOrdHas sig g ev p -> HitM m sig g (RASizeOrd ev) (ETy unitBody) (ESizeOrd p)
    HitSizeSub :: Is sc -> SizeSubHas sig g sc a b -> HitM m sig g (RASizeSub sc) (ETy unitBody) (ESizeSub a b)
    {- | A relevant type variable (Note [Relevance in types] in
    "DHCore.Dep.Typing"): the type, and the typing of its canonical
    expression.
    -}
    HitTypeR ::
        Is t ->
        HasKind sig g t (KTy (KClassVal h) a) ->
        HasTypeM m sig g (unreflect t) a ->
        HitM m sig g (RANom (CoRefl unitBody)) (unreflect t) (ETypeR a)

-- | Runtime substitution hit.
type Hit :: Sig -> List Entry -> RArg -> Expr -> Entry -> Type
type Hit = HitM Runtime

-- | Lift a substitution hit into the erased evaluation mode.
toIrrelHit :: HitM m sig g k0 e0 en -> HitM Irrel sig g k0 e0 en
toIrrelHit (HitType it k) = HitType it k
toIrrelHit (HitTerm ie d) = HitTerm ie (toIrrel d)
toIrrelHit (HitRet ie d) = HitRet ie (toIrrel d)
toIrrelHit (HitRep ik d) = HitRep ik d
toIrrelHit (HitCoer ik d) = HitCoer ik d
toIrrelHit (HitSizeOrd iev d) = HitSizeOrd iev d
toIrrelHit (HitSizeSub isc d) = HitSizeSub isc d
toIrrelHit (HitTypeR it k d) = HitTypeR it k (toIrrel d)

-- | The replacements of a 'HitM', as retained values.
hitKE :: HitM m sig g k0 e0 en -> Is2 k0 e0
hitKE (HitType (Is t) _) = Is2 (RANom (CoRefl unitBody)) (unreflect t)
hitKE (HitTerm (Is e) _) = Is2 (RANom (CoRefl unitBody)) e
hitKE (HitRet (Is e) _) = Is2 (RANom (CoRefl unitBody)) e
hitKE (HitRep (Is k) _) = Is2 (RARep k) (ETy unitBody)
hitKE (HitCoer (Is k) _) = Is2 (RANom k) (ETy unitBody)
hitKE (HitSizeOrd (Is ev) _) = Is2 (RASizeOrd ev) (ETy unitBody)
hitKE (HitSizeSub (Is sc) _) = Is2 (RASizeSub sc) (ETy unitBody)
hitKE (HitTypeR (Is t) _ _) = Is2 (RANom (CoRefl unitBody)) (unreflect t)

{- | The replacement of a 'HitM' is the canonical expression of its type form
(the premise of 'stepSubst').
-}
hitCanon :: foreach (sig :: Sig) -> HitM m sig g k0 e0 en -> unreflect (reflect e0) :~: e0
hitCanon _ (HitType (Is t) k) = case kindedCanon t k of
    Refl -> Refl
hitCanon sig (HitTerm (Is e) d) = typedCanon sig e d
hitCanon sig (HitRet (Is e) d) = typedCanon sig e d
hitCanon _ (HitRep _ _) = Refl
hitCanon _ (HitCoer _ _) = Refl
hitCanon _ (HitSizeOrd _ _) = Refl
hitCanon _ (HitSizeSub _ _) = Refl
hitCanon _ (HitTypeR (Is t) k _) = case kindedCanon t k of
    Refl -> Refl

{- | The 'HitM' of a substitution in @Rel(Γ)@. See Note [Relevance in types] in
"DHCore.Dep.Typing".
-}
relHit :: foreach (en :: Entry) (g :: List Entry) -> HitM m sig g k0 e0 en -> HitM Irrel sig (relCtx g) k0 e0 (relEntry en)
relHit (EType (KTy KClassSort _)) g (HitType it k) = HitType it (relWkKind g k)
relHit (EType (KTy (KClassVal _) _)) g (HitType (Is t) k) = HitTypeR (Is t) (relWkKind g k) (unreflectTyping g t k)
relHit (EType (KFun _ _ _)) g (HitType it k) = HitType it (relWkKind g k)
relHit (EType (KCoFun _ _ _)) g (HitType it k) = HitType it (relWkKind g k)
relHit (ETerm _) g (HitTerm ie d) = HitTerm ie (relWk g d)
relHit (ERet _) g (HitRet ie d) = HitRet ie (relWk g d)
relHit (ECoerR _ _) g (HitRep ic d) = HitRep ic (relWkRCo g d)
relHit (ECoer _ _) g (HitCoer ic d) = HitCoer ic (relWkCo g d)
relHit (ESizeOrd _) g (HitSizeOrd iev d) = HitSizeOrd iev (relWkSizeOrd g d)
relHit (ESizeSub _ _) g (HitSizeSub isc d) = HitSizeSub isc (relWkSizeSub g d)
relHit (ETypeR _) g (HitTypeR it k d) = HitTypeR it (relWkKind g k) (relWk g d)

-- | A substitution at position @c@, indexed by evaluation mode. See Note [Substitution derivations].
type SubstAtM :: EvalMode -> Sig -> Nat -> List Entry -> List Entry -> RArg -> Expr -> Entry -> Type
data SubstAtM m sig c g g' k0 e0 h where
    SZ :: Is h -> HitM m sig g k0 e0 h -> SubstAtM m sig Zero (h : g) g k0 e0 h
    SS ::
        Is c ->
        HitM m sig (substEntry c (cohEvidence k0 e0) b : g') (shiftRArg Zero k0) (shiftE Zero e0) (shiftEntry Zero h) ->
        SubstAtM m sig c g g' k0 e0 h ->
        SubstAtM
            m
            sig
            (Succ c)
            (b : g)
            (substEntry c (cohEvidence k0 e0) b : g')
            (shiftRArg Zero k0)
            (shiftE Zero e0)
            (shiftEntry Zero h)

-- | Runtime substitution at position @c@.
type SubstAt :: Sig -> Nat -> List Entry -> List Entry -> RArg -> Expr -> Entry -> Type
type SubstAt = SubstAtM Runtime

-- | Lift a substitution derivation into the erased evaluation mode.
toIrrelSub :: SubstAtM m sig c g g' k0 e0 h -> SubstAtM Irrel sig c g g' k0 e0 h
toIrrelSub (SZ ih hit) = SZ ih (toIrrelHit hit)
toIrrelSub (SS ic hit sub) = SS ic (toIrrelHit hit) (toIrrelSub sub)

-- | The substituted entry of a substitution, as a retained value.
subEntry :: SubstAtM m sig c g g' k0 e0 h -> Is h
subEntry (SZ ie _) = ie
subEntry (SS _ _ sub) = case subEntry sub of
    Is h -> Is (shiftEntry Zero h)

{- | A substitution in @Rel(Γ)@: the same replacements, with the 'HitM' of
each level in @Rel(Γ)@ ('relHit'). See Note [Relevance in types] in
"DHCore.Dep.Typing".
-}
relSub ::
    foreach (g :: List Entry) (g' :: List Entry) ->
    SubstAtM m sig c g g' k0 e0 h ->
    SubstAtM Irrel sig c (relCtx g) (relCtx g') k0 e0 (relEntry h)
relSub g g' sub = case sub of
    SZ (Is h) hit -> SZ (Is (relEntry h)) (relHit h g' hit)
    SS (Is c0) hit sub' -> case g of
        b : g0 -> case g' of
            b' : g0' -> case subEntry sub' of
                Is h -> case hitKE (hitOf sub') of
                    Is2 k e -> case relSubstEntry c0 (cohEvidence k e) b of
                        Refl -> case relShiftEntry @Zero h of
                            Refl -> SS (Is c0) (relHit (shiftEntry Zero h) (b' : g0') hit) (relSub g0 g0' sub')

-- | The derivation of the replacement at the level of a substitution.
hitOf :: SubstAtM m sig c g g' k0 e0 h -> HitM m sig g' k0 e0 h
hitOf (SZ _ hit) = hit
hitOf (SS _ hit _) = hit

-- | A lookup under a substitution: the substituted variable, or another one.
type LookupSub :: Nat -> Repl -> Entry -> List Entry -> Nat -> Entry -> Type
data LookupSub c s h g' x en where
    LSHit :: h :~: substEntry c s en -> LookupSub c s h g' c en
    LSMiss :: Thick c x y -> LookupEntry g' y (substEntry c s en) -> LookupSub c s h g' x en

-- | Weakening for the derivation of a replacement.
hitWk ::
    forall b en k0 e0 m.
    foreach (sig :: Sig) (g :: List Entry) ->
    HitM m sig g k0 e0 en ->
    HitM m sig (b : g) (shiftRArg Zero k0) (shiftE Zero e0) (shiftEntry Zero en)
hitWk sig g hit = case hit of
    HitType (Is t) k -> case shiftUnreflect Zero t of
        Refl -> HitType (Is (shiftTy Zero t)) (kindWk sig Zero g t InsZ k)
    HitTerm (Is e) d -> HitTerm (Is (shiftE Zero e)) (tyWk sig Zero g e InsZ d)
    HitRet (Is e) d -> HitRet (Is (shiftE Zero e)) (tyWk sig Zero g e InsZ d)
    HitRep (Is k) d -> HitRep (Is (shiftRCo Zero k)) (rcoWk sig Zero g k InsZ d)
    HitCoer (Is k) d -> HitCoer (Is (shiftCo Zero k)) (coWk sig Zero g k InsZ d)
    HitSizeOrd (Is ev) d -> HitSizeOrd (Is (shiftSizeOrd Zero ev)) (sizeOrdWk sig Zero g ev InsZ d)
    HitSizeSub (Is sc) d -> HitSizeSub (Is (shiftSizeSub Zero sc)) (sizeSubWk sig Zero g sc InsZ d)
    HitTypeR (Is t) k d -> case shiftUnreflect Zero t of
        Refl -> HitTypeR (Is (shiftTy Zero t)) (kindWk sig Zero g t InsZ k) (tyWk sig Zero g (unreflect t) InsZ d)

-- | Move a substitution under one more entry.
under ::
    forall b g h k0 e0 m.
    foreach (sig :: Sig) (c :: Nat) (g' :: List Entry) ->
    SubstAtM m sig c g g' k0 e0 h ->
    SubstAtM
        m
        sig
        (Succ c)
        (b : g)
        (substEntry c (cohEvidence k0 e0) b : g')
        (shiftRArg Zero k0)
        (shiftE Zero e0)
        (shiftEntry Zero h)
under sig c g' sub = SS (Is c) (hitWk sig g' (hitOf sub)) sub

{- Note [Single-pass substitution lookup]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'lookupSubst' previously called 'entryAt' at each 'SS' / 'EThere' step, which
shifted the target entry O(c * k) times when looking up a variable at depth k
under c binders. 'lookupSubstWith' returns the retained entry alongside the
'LookupSub' derivation so each step shifts once (O(k)).
-}

-- | A substitution lookup paired with the retained target entry.
type LookupSubWith :: Nat -> Repl -> Entry -> List Entry -> Nat -> Entry -> Type
data LookupSubWith c s h g' x en where
    LookupSubWith :: Is en -> LookupSub c s h g' x en -> LookupSubWith c s h g' x en

-- | Perform a lookup under a substitution in one traversal.
lookupSubstWith ::
    forall sig c g' k0 e0 h x en m.
    foreach (g :: List Entry) ->
    SubstAtM m sig c g g' k0 e0 h ->
    LookupEntry g x en ->
    LookupSubWith c (cohEvidence k0 e0) h g' x en
lookupSubstWith g sub l = case sub of
    SZ (Is h) hit -> case hitKE hit of
        Is2 k e -> case l of
            EHere -> case substShiftEntry Zero (cohEvidence k e) h of
                Refl -> LookupSubWith (Is (shiftEntry Zero h)) (LSHit Refl)
            EThere l' -> case g of
                _ : g0 -> case entryAt g0 l' of
                    Is en0 -> case substShiftEntry Zero (cohEvidence k e) en0 of
                        Refl -> LookupSubWith (Is (shiftEntry Zero en0)) (LSMiss ThZ l')
    SS (Is c0) _ sub' -> case hitKE (hitOf sub') of
        Is2 k e -> case shiftCohEvidence Zero k e of
            Refl -> case g of
                b : g0 -> case l of
                    EHere -> case shiftSubstEntry Zero c0 LEZero (cohEvidence k e) b of
                        Refl -> LookupSubWith (Is (shiftEntry Zero b)) (LSMiss ThS0 EHere)
                    EThere l' -> case lookupSubstWith g0 sub' l' of
                        LookupSubWith (Is en0) res -> case shiftSubstEntry Zero c0 LEZero (cohEvidence k e) en0 of
                            Refl -> LookupSubWith (Is (shiftEntry Zero en0)) $ case res of
                                LSMiss th l'' -> LSMiss (ThSS th) (EThere l'')
                                LSHit Refl -> LSHit Refl

{- | A lookup in the context of a substitution. See Note [Substitution
derivations] and Note [Single-pass substitution lookup].
-}
lookupSubst ::
    forall sig c g' k0 e0 h x en m.
    foreach (g :: List Entry) ->
    SubstAtM m sig c g g' k0 e0 h ->
    LookupEntry g x en ->
    LookupSub c (cohEvidence k0 e0) h g' x en
lookupSubst g sub l = case lookupSubstWith g sub l of
    LookupSubWith _ res -> res

-- | A lookup moves into a list of types under a substitution.
lookupSubstTy :: forall (c :: Nat) (s :: Repl) ts k t. Lookup ts k t -> Lookup (substTys c s ts) k (substTy c s t)
lookupSubstTy LHere = LHere
lookupSubstTy (LThere l) = LThere (lookupSubstTy @c @s l)

-- | Substitution for kind well-formedness.
wfKindSubst ::
    forall h m.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (k :: Kind) ->
    SubstAtM m sig c g g' k0 e0 h ->
    WfKind sig g k ->
    WfKind sig g' (substKind c (cohEvidence k0 e0) k)
wfKindSubst sig c g g' k0 e0 (KTy KClassSort (TTypeHead _ r)) sub (WfKTypeHead kr) =
    WfKTypeHead (kindSubst sig c g g' k0 e0 r sub kr)
wfKindSubst sig c g g' k0 e0 (KTy (KClassVal (TTypeHead _ r)) a) sub (WfKTy kr ka) =
    WfKTy (kindSubst sig c g g' k0 e0 r sub kr) (kindSubst sig c g g' k0 e0 a sub ka)
wfKindSubst sig c g g' k0 e0 (KFun m k1 k2) sub (WfKFun km wk1 wk2 trk) = case shiftCohEvidence Zero k0 e0 of
    Refl ->
        WfKFun
            (kindSubst sig c g g' k0 e0 m sub km)
            (wfKindSubst sig c g g' k0 e0 k1 sub wk1)
            ( wfKindSubst
                sig
                (Succ c)
                (EType k1 : g)
                (EType (substKind c (cohEvidence k0 e0) k1) : g')
                (shiftRArg Zero k0)
                (shiftE Zero e0)
                k2
                (under sig c g' sub)
                wk2
            )
            (substKindTRK @(Succ c) @(shiftRepl Zero (cohEvidence k0 e0)) trk)
wfKindSubst sig c g g' k0 e0 (KCoFun t1 t2 k2) sub (WfKCoFun k1 ks wk2 trk) = case shiftCohEvidence Zero k0 e0 of
    Refl ->
        WfKCoFun
            (kindSubst sig c g g' k0 e0 t1 sub k1)
            (kindSubst sig c g g' k0 e0 t2 sub ks)
            ( wfKindSubst
                sig
                (Succ c)
                (ECoer t1 t2 : g)
                (ECoer (substTy c (cohEvidence k0 e0) t1) (substTy c (cohEvidence k0 e0) t2) : g')
                (shiftRArg Zero k0)
                (shiftE Zero e0)
                k2
                (under sig c g' sub)
                wk2
            )
            (substKindTRK @(Succ c) @(shiftRepl Zero (cohEvidence k0 e0)) trk)

-- | Substitution for result-kind well-formedness.
wfResultKindSubst ::
    forall h m.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (k :: Kind) ->
    SubstAtM m sig c g g' k0 e0 h ->
    WfResultKind sig g k ->
    WfResultKind sig g' (substKind c (cohEvidence k0 e0) k)
wfResultKindSubst sig c g g' k0 e0 k sub (WRKBind wk) = WRKBind (wfKindSubst sig c g g' k0 e0 k sub wk)
wfResultKindSubst _ _ _ _ _ _ (KTy KClassSort TSort) _ WRKSort = WRKSort

-- | Substitution for a list of well-kinded runtime representations.
krepTysSubst ::
    forall h m.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (rs :: List Ty) ->
    SubstAtM m sig c g g' k0 e0 h ->
    KRepTys sig g rs ->
    KRepTys sig g' (substTys c (cohEvidence k0 e0) rs)
krepTysSubst _ _ _ _ _ _ [] _ KRepTysNil = KRepTysNil
krepTysSubst sig c g g' k0 e0 (r : rs) sub (KRepTysCons kr rest) =
    KRepTysCons (kindSubst sig c g g' k0 e0 r sub kr) (krepTysSubst sig c g g' k0 e0 rs sub rest)

-- | Substitution for well-kinded unboxed tuple or sum element types.
kutupleTysSubst ::
    forall h m.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (rs :: List Ty) (ts :: List Ty) ->
    SubstAtM m sig c g g' k0 e0 h ->
    KUTupleTys sig g rs ts ->
    KUTupleTys sig g' (substTys c (cohEvidence k0 e0) rs) (substTys c (cohEvidence k0 e0) ts)
kutupleTysSubst _ _ _ _ _ _ [] [] _ KUTupleTysNil = KUTupleTysNil
kutupleTysSubst sig c g g' k0 e0 (r : rs) (t : ts) sub (KUTupleTysCons kr kt rest) =
    KUTupleTysCons (kindSubst sig c g g' k0 e0 r sub kr) (kindSubst sig c g g' k0 e0 t sub kt) (kutupleTysSubst sig c g g' k0 e0 rs ts sub rest)
kutupleTysSubst _ _ _ _ _ _ [] (_ : _) _ ku = case ku of {}
kutupleTysSubst _ _ _ _ _ _ (_ : _) [] _ ku = case ku of {}

-- | Substitution for value-head runtime witnesses on 'KVarT'.
wfKindValHeadSubst ::
    forall h m.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (k :: Kind) ->
    SubstAtM m sig c g g' k0 e0 h ->
    WfKindValHead sig g k ->
    WfKindValHead sig g' (substKind c (cohEvidence k0 e0) k)
wfKindValHeadSubst _ _ _ _ _ _ (KTy KClassSort _) _ WKHeadSort = WKHeadSort
wfKindValHeadSubst sig c g g' k0 e0 (KTy (KClassVal _) a) sub (WKHeadVal rt) =
    WKHeadVal (runtimeSubst sig c g g' k0 e0 a sub rt)
wfKindValHeadSubst _ _ _ _ _ _ (KFun _ _ _) _ WKHeadFun = WKHeadFun
wfKindValHeadSubst _ _ _ _ _ _ (KCoFun _ _ _) _ WKHeadCoFun = WKHeadCoFun

-- | Substitution for kinding.
kindSubst ::
    forall h k m.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (t :: Ty) ->
    SubstAtM m sig c g g' k0 e0 h ->
    HasKind sig g t k ->
    HasKind sig g' (substTy c (cohEvidence k0 e0) t) (substKind c (cohEvidence k0 e0) k)
kindSubst sig c g g' k0 e0 (TTypeHead _ r) sub (KTypeHead kr) = KTypeHead (kindSubst sig c g g' k0 e0 r sub kr)
kindSubst _ _ _ _ _ _ TLevity _ KLevity = KLevity
kindSubst _ _ _ _ _ _ (TLevVal _) _ KLevVal = KLevVal
kindSubst _ _ _ _ _ _ TRuntimeRep _ KRuntimeRep = KRuntimeRep
kindSubst sig c g g' k0 e0 (TRepBoxed l) sub (KRepBoxed kl) = KRepBoxed (kindSubst sig c g g' k0 e0 l sub kl)
kindSubst _ _ _ _ _ _ (TRepScalar _) _ KRepScalar = KRepScalar
kindSubst sig c g g' k0 e0 (TRepTuple rs) sub (KRepTuple krs) = KRepTuple (krepTysSubst sig c g g' k0 e0 rs sub krs)
kindSubst sig c g g' k0 e0 (TRepSum rs) sub (KRepSum krs) = KRepSum (krepTysSubst sig c g g' k0 e0 rs sub krs)
kindSubst sig c g g' k0 e0 (TStatePrim s) sub (KStatePrim ks) = KStatePrim (kindSubst sig c g g' k0 e0 s sub ks)
kindSubst sig c g g' k0 e0 (TUnboxedTuple rs ts) sub (KUTuple ku) = KUTuple (kutupleTysSubst sig c g g' k0 e0 rs ts sub ku)
kindSubst sig c g g' k0 e0 (TUnboxedSum rs ts) sub (KUSum ku) = KUSum (kutupleTysSubst sig c g g' k0 e0 rs ts sub ku)
kindSubst _ _ _ _ _ _ TMatchability _ KMatchability = KMatchability
kindSubst _ _ _ _ _ _ TMultiplicity _ KMultiplicity = KMultiplicity
kindSubst _ _ _ _ _ _ TMultOne _ KMultOne = KMultOne
kindSubst _ _ _ _ _ _ TMultMany _ KMultMany = KMultMany
kindSubst sig c g g' k0 e0 (TMultMul p q) sub (KMultMul hp hq) =
    KMultMul (kindSubst sig c g g' k0 e0 p sub hp) (kindSubst sig c g g' k0 e0 q sub hq)
kindSubst _ _ _ _ _ _ TSize _ KSize = KSize
kindSubst _ _ _ _ _ _ TExtSize _ KExtSize = KExtSize
kindSubst _ _ _ _ _ _ TSize0 _ KSize0 = KSize0
kindSubst sig c g g' k0 e0 (TSizeUp i) sub (KSizeUp hi) = KSizeUp (kindSubst sig c g g' k0 e0 i sub hi)
kindSubst sig c g g' k0 e0 (TSizeMax i j) sub (KSizeMax hi hj) =
    KSizeMax (kindSubst sig c g g' k0 e0 i sub hi) (kindSubst sig c g g' k0 e0 j sub hj)
kindSubst sig c g g' k0 e0 (TSizeFin i) sub (KSizeFin hi) = KSizeFin (kindSubst sig c g g' k0 e0 i sub hi)
kindSubst _ _ _ _ _ _ TSizeInfty _ KSizeInfty = KSizeInfty
kindSubst sig c g g' k0 e0 (TSizeLt s i j) sub (KSizeLt hi hj) = case substSizeSortKind c (cohEvidence k0 e0) s of
    Refl -> KSizeLt (kindSubst sig c g g' k0 e0 i sub hi) (kindSubst sig c g g' k0 e0 j sub hj)
kindSubst sig c g g' k0 e0 (TSizeLe s i j) sub (KSizeLe hi hj) = case substSizeSortKind c (cohEvidence k0 e0) s of
    Refl -> KSizeLe (kindSubst sig c g g' k0 e0 i sub hi) (kindSubst sig c g g' k0 e0 j sub hj)
kindSubst sig c g g' k0 e0 (TSizeSub a b) sub (KSizeSub ha hb) =
    KSizeSub (kindSubst sig c g g' k0 e0 a sub ha) (kindSubst sig c g g' k0 e0 b sub hb)
kindSubst sig c g g' k0 e0 (TDelayed s mf i f) sub (KDelayed kmf hi hf) = case substSizeSortKind c (cohEvidence k0 e0) s of
    Refl -> KDelayed (kindSubst sig c g g' k0 e0 mf sub kmf) (kindSubst sig c g g' k0 e0 i sub hi) (kindSubst sig c g g' k0 e0 f sub hf)
kindSubst sig c g g' k0 e0 (TSizeArr p b) sub (KSizeArr hp hb) =
    KSizeArr (kindSubst sig c g g' k0 e0 p sub hp) (kindSubst sig c g g' k0 e0 b sub hb)
kindSubst sig c g g' k0 e0 (TVar _) sub (KVarT l wh) = case lookupSubst g sub l of
    LSMiss th l' -> case thickOf th of
        Refl -> case entryAt g l of
            Is (EType k) -> KVarT l' (wfKindValHeadSubst sig c (relCtx g) (relCtx g') k0 e0 k (relSub g g' sub) wh)
    LSHit Refl -> case thickEq c of
        Refl -> case hitOf sub of
            HitType (Is u) ku -> case kindedCanon u ku of
                Refl -> ku
kindSubst sig c g g' k0 e0 (TVar _) sub (KVarTR l rt) = case entryAt g l of
    Is (ETypeR a) ->
        let rt' = runtimeSubst sig c (relCtx g) (relCtx g') k0 e0 a (relSub g g' sub) rt
         in case lookupSubst g sub l of
                LSMiss th l' -> case thickOf th of
                    Refl -> KVarTR l' rt'
                LSHit Refl -> case thickEq c of
                    Refl -> case hitOf sub of
                        HitTypeR (Is u) ku de -> case kindedCanon u ku of
                            Refl -> reflectKind sig g' (unreflect u) de rt'
kindSubst sig c g g' k0 e0 (TVar _) sub (KVarR l rt) = case entryAt g l of
    Is (ERet a) ->
        let rt' = runtimeSubst sig c (relCtx g) (relCtx g') k0 e0 a (relSub g g' sub) rt
         in case lookupSubst g sub l of
                LSMiss th l' -> case thickOf th of
                    Refl -> KVarR l' rt'
                LSHit Refl -> case thickEq c of
                    Refl -> case hitOf sub of
                        HitRet (Is e) de -> reflectKind sig g' e de rt'
kindSubst sig c g g' k0 e0 (TVar _) sub (KVarO l rt) = case entryAt g l of
    Is (ETerm a) ->
        let rt' = runtimeSubst sig c (relCtx g) (relCtx g') k0 e0 a (relSub g g' sub) rt
         in case lookupSubst g sub l of
                LSMiss th l' -> case thickOf th of
                    Refl -> KVarO l' rt'
                LSHit Refl -> case thickEq c of
                    Refl -> case hitOf sub of
                        HitTerm (Is e) de -> reflectKind sig g' e de rt'
kindSubst sig c g g' k0 e0 (TSolo a) sub (KSolo ka) = KSolo (kindSubst sig c g g' k0 e0 a sub ka)
kindSubst _ c _ _ k0 e0 (TPrim p) _ KPrim = case substPrimRepTy c (cohEvidence k0 e0) p of Refl -> KPrim
kindSubst sig c g g' k0 e0 (TArr _ m mp (TTypeHead _ r1) (TTypeHead _ r2) a b) sub (KArr km kpi kr1 kr2 ka kb) =
    KArr
        (kindSubst sig c g g' k0 e0 m sub km)
        (kindSubst sig c g g' k0 e0 mp sub kpi)
        (kindSubst sig c g g' k0 e0 r1 sub kr1)
        (kindSubst sig c g g' k0 e0 r2 sub kr2)
        (kindSubst sig c g g' k0 e0 a sub ka)
        (kindSubst sig c g g' k0 e0 b sub kb)
kindSubst sig c g g' k0 e0 (TAll _ m k b) sub (KAll km wk kb) = case shiftCohEvidence Zero k0 e0 of
    Refl ->
        KAll
            (kindSubst sig c g g' k0 e0 m sub km)
            (wfKindSubst sig c g g' k0 e0 k sub wk)
            ( kindSubst
                sig
                (Succ c)
                (EType k : g)
                (EType (substKind c (cohEvidence k0 e0) k) : g')
                (shiftRArg Zero k0)
                (shiftE Zero e0)
                b
                (under sig c g' sub)
                kb
            )
kindSubst sig c g g' k0 e0 (TExists _ k b) sub (KExists wk kb) = case shiftCohEvidence Zero k0 e0 of
    Refl ->
        KExists
            (wfKindSubst sig c g g' k0 e0 k sub wk)
            ( kindSubst
                sig
                (Succ c)
                (EType k : g)
                (EType (substKind c (cohEvidence k0 e0) k) : g')
                (shiftRArg Zero k0)
                (shiftE Zero e0)
                b
                (under sig c g' sub)
                kb
            )
kindSubst sig c g g' k0 e0 (TPi tm vis mp a b) sub (KPi Refl kpi ka kb) = case substRetFun c (cohEvidence k0 e0) tm vis mp a b of
    Refl -> case shiftCohEvidence Zero k0 e0 of
        Refl ->
            KPi
                Refl
                (kindSubst sig c g g' k0 e0 mp sub kpi)
                (kindSubst sig c g g' k0 e0 a sub ka)
                ( kindSubst
                    sig
                    (Succ c)
                    (ERet a : g)
                    (ERet (substTy c (cohEvidence k0 e0) a) : g')
                    (shiftRArg Zero k0)
                    (shiftE Zero e0)
                    b
                    (under sig c g' sub)
                    kb
                )
kindSubst sig c g g' k0 e0 (TCoArr k1 k2 t1 t2 b) sub (KCoArr wrk1 wrk2 kt1 kt2 kb) = case shiftCohEvidence Zero k0 e0 of
    Refl ->
        KCoArr
            (wfResultKindSubst sig c g g' k0 e0 k1 sub wrk1)
            (wfResultKindSubst sig c g g' k0 e0 k2 sub wrk2)
            (kindSubst sig c g g' k0 e0 t1 sub kt1)
            (kindSubst sig c g g' k0 e0 t2 sub kt2)
            ( kindSubst
                sig
                (Succ c)
                (ECoer t1 t2 : g)
                (ECoer (substTy c (cohEvidence k0 e0) t1) (substTy c (cohEvidence k0 e0) t2) : g')
                (shiftRArg Zero k0)
                (shiftE Zero e0)
                b
                (under sig c g' sub)
                kb
            )
kindSubst sig c g g' k0 e0 (TCoArrR t1 t2 b) sub (KCoArrR k1 k2 kb) = case shiftCohEvidence Zero k0 e0 of
    Refl ->
        KCoArrR
            (kindSubst sig c g g' k0 e0 t1 sub k1)
            (kindSubst sig c g g' k0 e0 t2 sub k2)
            ( kindSubst
                sig
                (Succ c)
                (ECoerR t1 t2 : g)
                (ECoerR (substTy c (cohEvidence k0 e0) t1) (substTy c (cohEvidence k0 e0) t2) : g')
                (shiftRArg Zero k0)
                (shiftE Zero e0)
                b
                (under sig c g' sub)
                kb
            )
kindSubst sig c _ _ k0 e0 (TCon _) sub (KCon l) = case lookupVal sig l of
    Is decl -> case substParamsKindU c k0 e0 (hitCanon sig (hitOf sub)) [] (declKind (declParams decl)) of
        Refl -> KCon l
kindSubst sig c g g' k0 e0 (TApp f a) sub (KApp hf ha trk) = case kindOfD sig g f hf of
    Is (KFun _ _ k2) -> case substSubstK Zero c LEZero (cohEvidence k0 e0) (typeRepl a) k2 of
        Refl -> case substCohRepl c k0 e0 (CoRefl unitBody) (unreflect a) of
            Refl -> case substUnreflect c k0 e0 a (hitCanon sig (hitOf sub)) of
                Refl ->
                    KApp
                        (kindSubst sig c g g' k0 e0 f sub hf)
                        (kindSubst sig c g g' k0 e0 a sub ha)
                        (substKindTRK @(Succ c) @(shiftRepl Zero (cohEvidence k0 e0)) trk)
kindSubst sig c g g' k0 e0 (TCApp f co) sub (KCApp hf dco trk) = case kindOfD sig g f hf of
    Is (KCoFun _ _ k) -> case substSubstK Zero c LEZero (cohEvidence k0 e0) (coerRepl co) k of
        Refl ->
            KCApp
                (kindSubst sig c g g' k0 e0 f sub hf)
                (coSubst sig c (relCtx g) (relCtx g') k0 e0 co (relSub g g' sub) dco)
                (substKindTRK @(Succ c) @(shiftRepl Zero (cohEvidence k0 e0)) trk)
kindSubst sig c g g' k0 e0 (TCast t kco) sub (KCast shk ht hkco) =
    KCast (substSameHigherKind @c @(cohEvidence k0 e0) shk) (kindSubst sig c g g' k0 e0 t sub ht) (kcoSubst sig c g g' k0 e0 kco sub hkco)
kindSubst sig c g g' k0 e0 (THidden p) sub (KHidden trk d) = KHidden (substKindTRK @c @(cohEvidence k0 e0) trk) (tySubst sig c (relCtx g) (relCtx g') k0 e0 p (relSub g g' sub) d)
kindSubst sig c g g' k0 e0 (TFam _ args) sub (KFamily l ka) = case lookupVal sig l of
    Is (MkFamilyDecl ks _ _) -> KFamily l (kargsSubst sig c g g' k0 e0 args ks [] sub ka)
kindSubst sig c g g' k0 e0 (TFam _ args) sub (KIdxFamily l ka kr) = case lookupVal sig l of
    Is (MkIdxFamilyDecl ks res _ _) -> case substRevTys c (cohEvidence k0 e0) args of
        Refl -> case substParamsU c k0 e0 (hitCanon sig (hitOf sub)) (revTys args) res of
            Refl -> KIdxFamily l (kargsSubst sig c g g' k0 e0 args ks [] sub ka) (kindSubst sig c g g' k0 e0 (substParams (revTys args) res) sub kr)
kindSubst sig c g g' k0 e0 (TPro d _ ts fs) sub (KPro l ka lc fo kf) = case algKinds sig l of
    Is ks -> case algConsVal sig l of
        Is cs -> case lookupVal cs lc of
            Is (MkCon slots) -> case fieldsVal slots fo of
                Is fts -> case substRevTys c (cohEvidence k0 e0) ts of
                    Refl -> case substTyArgs c (cohEvidence k0 e0) (revTys ts) of
                        Refl -> case substApplyTyArgs c (cohEvidence k0 e0) (TCon d) ts of
                            Refl -> KPro l (kargsSubst sig c g g' k0 e0 ts ks [] sub ka) lc fo (kfieldsSubst sig c g g' k0 e0 fs fts (tyArgs (revTys ts)) sub kf)
kindSubst sig c g g' k0 e0 (TTm e) sub (KTm de rt eq) = case typeOfD sig (relCtx g) e de of
    Is a ->
        KTm
            (tySubst sig c (relCtx g) (relCtx g') k0 e0 e (relSub g g' sub) de)
            (runtimeSubst sig c (relCtx g) (relCtx g') k0 e0 a (relSub g g' sub) rt)
            (substCanonTm c k0 e0 e eq)

-- | 'kindSubst' on the arguments of a datatype.
kargsSubst ::
    forall h m.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (ts :: List Ty) (ks :: List Kind) (env :: List Ty) ->
    SubstAtM m sig c g g' k0 e0 h ->
    KArgs sig g ts ks env ->
    KArgs sig g' (substTys c (cohEvidence k0 e0) ts) ks (substTys c (cohEvidence k0 e0) env)
kargsSubst _ _ _ _ _ _ [] [] _ _ KArgsNil = KArgsNil
kargsSubst sig c g g' k0 e0 (t : ts) (k : ks) env sub (KArgsCons hk ka) =
    case substParamsKindU c k0 e0 (hitCanon sig (hitOf sub)) env k of
        Refl -> KArgsCons (kindSubst sig c g g' k0 e0 t sub hk) (kargsSubst sig c g g' k0 e0 ts ks (t : env) sub ka)
kargsSubst _ _ _ _ _ _ [] (_ : _) _ _ ka = case ka of {}
kargsSubst _ _ _ _ _ _ (_ : _) [] _ _ ka = case ka of {}

-- | 'kindSubst' on the index terms of a promoted constructor.
kfieldsSubst ::
    forall h m.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (fs :: List Ty) (fts :: List Ty) (env :: List Arg) ->
    SubstAtM m sig c g g' k0 e0 h ->
    KFields sig g fs fts env ->
    KFields sig g' (substTys c (cohEvidence k0 e0) fs) fts (substArgs c (cohEvidence k0 e0) env)
kfieldsSubst _ _ _ _ _ _ [] [] _ _ KFieldsNil = KFieldsNil
kfieldsSubst sig c g g' k0 e0 (f : fs) (ft : fts) env sub (KFieldsCons kf k ks) =
    case substParamsDUTy Zero c k0 e0 (hitCanon sig (hitOf sub)) env ft of
        Refl ->
            KFieldsCons
                (kindSubst sig c (relCtx g) (relCtx g') k0 e0 (substParamsD Zero env ft) (relSub g g' sub) kf)
                (kindSubst sig c g g' k0 e0 f sub k)
                (kfieldsSubst sig c g g' k0 e0 fs fts (ArgTy f : env) sub ks)

-- | A coherent substitution preserves nominal head matchability.
matchHeadsSubst ::
    forall h m.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (f1 :: Ty) (f2 :: Ty) ->
    SubstAtM m sig c g g' k0 e0 h ->
    MatchHeads sig g f1 f2 ->
    MatchHeads sig g' (substTy c (cohEvidence k0 e0) f1) (substTy c (cohEvidence k0 e0) f2)
matchHeadsSubst _ c _ _ k0 e0 _ _ _ (MHsRigid h1 h2) = MHsRigid (rigidHeadSubst @c @(cohEvidence k0 e0) h1) (rigidHeadSubst @c @(cohEvidence k0 e0) h2)
matchHeadsSubst sig c g g' k0 e0 f1 f2 sub (MHsSameKind hk1 hk2) =
    MHsSameKind (kindSubst sig c g g' k0 e0 f1 sub hk1) (kindSubst sig c g g' k0 e0 f2 sub hk2)

-- | Substitution for kind coercions.
kcoSubst ::
    forall h k1 k2 m.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (kco :: KCo) ->
    SubstAtM m sig c g g' k0 e0 h ->
    KCoHas sig g kco k1 k2 ->
    KCoHas sig g' (substKCo c (cohEvidence k0 e0) kco) (substKind c (cohEvidence k0 e0) k1) (substKind c (cohEvidence k0 e0) k2)
kcoSubst sig c g g' k0 e0 (KCoRefl k) sub (KCRefl w) = KCRefl (wfKindSubst sig c g g' k0 e0 k sub w)
kcoSubst sig c g g' k0 e0 (KCoSym kc) sub (KCSym d) = KCSym (kcoSubst sig c g g' k0 e0 kc sub d)
kcoSubst sig c g g' k0 e0 (KCoTrans kc1 kc2) sub (KCTrans d1 d2) =
    KCTrans (kcoSubst sig c g g' k0 e0 kc1 sub d1) (kcoSubst sig c g g' k0 e0 kc2 sub d2)
kcoSubst sig c g g' k0 e0 (KCoTy co) sub (KCTy w1 w2 d) = case coEnds sig g co d of
    Is2 a1 a2 -> case w1 of
        WfKTy _ ka1 -> case kindOfD sig g a1 ka1 of
            Is (KTy KClassSort h1) -> case w2 of
                WfKTy _ ka2 -> case kindOfD sig g a2 ka2 of
                    Is (KTy KClassSort h2) ->
                        KCTy
                            (wfKindSubst sig c g g' k0 e0 (KTy (KClassVal h1) a1) sub w1)
                            (wfKindSubst sig c g g' k0 e0 (KTy (KClassVal h2) a2) sub w2)
                            (coSubst sig c g g' k0 e0 co sub d)
kcoSubst sig c g g' k0 e0 (KCoTy co) sub (KCTySort w1 w2 d) = case coEnds sig g co d of
    Is2 h1 h2 ->
        KCTySort
            (wfKindSubst sig c g g' k0 e0 (KTy KClassSort h1) sub w1)
            (wfKindSubst sig c g g' k0 e0 (KTy KClassSort h2) sub w2)
            (coSubst sig c g g' k0 e0 co sub d)
kcoSubst sig c g g' k0 e0 (KCoFunK cm kc1 kc2) sub (KCFun skt dm km1 km2 dk1 wk1 wk2 wkb1 wkb2 t1 t2 dk2) = case coEnds sig g cm dm of
    Is2 m1 m2 -> case kcoEnds sig g kc1 dk1 of
        Is2 k1a k2a -> case kcoEnds sig (EType k1a : g) kc2 dk2 of
            Is2 k1b k2b -> case shiftCohEvidence Zero k0 e0 of
                Refl -> case substKFunRight c (cohEvidence k0 e0) k1a kc1 k2b of
                    Refl ->
                        KCFun
                            (substSameKindTag c (cohEvidence k0 e0) k1a k2a skt)
                            (coSubst sig c g g' k0 e0 cm sub dm)
                            (kindSubst sig c g g' k0 e0 m1 sub km1)
                            (kindSubst sig c g g' k0 e0 m2 sub km2)
                            (kcoSubst sig c g g' k0 e0 kc1 sub dk1)
                            (wfKindSubst sig c g g' k0 e0 k1a sub wk1)
                            (wfKindSubst sig c g g' k0 e0 k2a sub wk2)
                            (wfKindSubst sig (Succ c) (EType k1a : g) (EType (substKind c (cohEvidence k0 e0) k1a) : g') (shiftRArg Zero k0) (shiftE Zero e0) k1b (under sig c g' sub) wkb1)
                            (wfKindSubst sig (Succ c) (EType k1a : g) (EType (substKind c (cohEvidence k0 e0) k1a) : g') (shiftRArg Zero k0) (shiftE Zero e0) k2b (under sig c g' sub) wkb2)
                            (substKindTRK @(Succ c) @(shiftRepl Zero (cohEvidence k0 e0)) t1)
                            (substKindTRK @(Succ c) @(shiftRepl Zero (cohEvidence k0 e0)) t2)
                            (kcoSubst sig (Succ c) (EType k1a : g) (EType (substKind c (cohEvidence k0 e0) k1a) : g') (shiftRArg Zero k0) (shiftE Zero e0) kc2 (under sig c g' sub) dk2)
kcoSubst sig c g g' k0 e0 (KCoCoFun e1 e2 kc) sub (KCCoFun kt1 ks1 kt2 ks2 wkb1 wkb2 t1 t2 de1 de2 dk ad) = case coEnds sig g e1 de1 of
    Is2 t1' t2' -> case coEnds sig g e2 de2 of
        Is2 s1' s2' -> case kcoEnds sig (ECoer t1' s1' : g) kc dk of
            Is2 kb1 kb2 -> case shiftCohEvidence Zero k0 e0 of
                Refl -> case substKCoFunRight c (cohEvidence k0 e0) e1 e2 kb2 of
                    Refl ->
                        KCCoFun
                            (kindSubst sig c g g' k0 e0 t1' sub kt1)
                            (kindSubst sig c g g' k0 e0 s1' sub ks1)
                            (kindSubst sig c g g' k0 e0 t2' sub kt2)
                            (kindSubst sig c g g' k0 e0 s2' sub ks2)
                            (wfKindSubst sig (Succ c) (ECoer t1' s1' : g) (ECoer (substTy c (cohEvidence k0 e0) t1') (substTy c (cohEvidence k0 e0) s1') : g') (shiftRArg Zero k0) (shiftE Zero e0) kb1 (under sig c g' sub) wkb1)
                            (wfKindSubst sig (Succ c) (ECoer t1' s1' : g) (ECoer (substTy c (cohEvidence k0 e0) t1') (substTy c (cohEvidence k0 e0) s1') : g') (shiftRArg Zero k0) (shiftE Zero e0) kb2 (under sig c g' sub) wkb2)
                            (substKindTRK @(Succ c) @(shiftRepl Zero (cohEvidence k0 e0)) t1)
                            (substKindTRK @(Succ c) @(shiftRepl Zero (cohEvidence k0 e0)) t2)
                            (coSubst sig c g g' k0 e0 e1 sub de1)
                            (coSubst sig c g g' k0 e0 e2 sub de2)
                            (kcoSubst sig (Succ c) (ECoer t1' s1' : g) (ECoer (substTy c (cohEvidence k0 e0) t1') (substTy c (cohEvidence k0 e0) s1') : g') (shiftRArg Zero k0) (shiftE Zero e0) kc (under sig c g' sub) dk)
                            ( devoidKSubst
                                (Succ c)
                                (True : [])
                                (shiftRepl Zero (cohEvidence k0 e0))
                                kc
                                (devoidShiftedReplacement (cohEvidence k0 e0))
                                ad
                            )
kcoSubst sig c g g' k0 e0 (KCoAllDom rco) sub (KCAllDom r) = KCAllDom (rcoSubst sig c g g' k0 e0 rco sub r)
kcoSubst sig c g g' k0 e0 (KCoKind co) sub (KCKind ht1 ht2 wk1 wk2 d) = case coEnds sig g co d of
    Is2 t1 t2 -> case kindOfD sig g t1 ht1 of
        Is k1 -> case kindOfD sig g t2 ht2 of
            Is k2 ->
                KCKind
                    (kindSubst sig c g g' k0 e0 t1 sub ht1)
                    (kindSubst sig c g g' k0 e0 t2 sub ht2)
                    (wfKindSubst sig c g g' k0 e0 k1 sub wk1)
                    (wfKindSubst sig c g g' k0 e0 k2 sub wk2)
                    (coSubst sig c g g' k0 e0 co sub d)

-- | Substitution for coercions.
coSubst ::
    forall h t1 t2 m.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (co :: Co) ->
    SubstAtM m sig c g g' k0 e0 h ->
    CoHas sig g co t1 t2 ->
    CoHas sig g' (substCo c (cohEvidence k0 e0) co) (substTy c (cohEvidence k0 e0) t1) (substTy c (cohEvidence k0 e0) t2)
coSubst sig c g g' k0 e0 (CoRefl t) sub (CRefl h) = CRefl (kindSubst sig c g g' k0 e0 t sub h)
coSubst sig c g g' k0 e0 (CoSym co) sub (CSym k) = CSym (coSubst sig c g g' k0 e0 co sub k)
coSubst sig c g g' k0 e0 (CoTrans co1 co2) sub (CTrans k1 k2) =
    CTrans (coSubst sig c g g' k0 e0 co1 sub k1) (coSubst sig c g g' k0 e0 co2 sub k2)
coSubst _ c g _ _ _ (CoVar _) sub (CVar l) = case lookupSubst g sub l of
    LSMiss th l' -> case thickOf th of
        Refl -> CVar l'
    LSHit Refl -> case thickEq c of
        Refl -> case hitOf sub of
            HitCoer _ k -> k
coSubst sig c g g' k0 e0 (CoFamily _ _ ts _) sub (CFamily l li ka chosen) = case lookupVal sig l of
    Is (MkFamilyDecl _ mode rules) -> case lookupVal (executableRules mode rules) li of
        Is (MkFamilyRule binds ps rhs) -> case substRevTys c (cohEvidence k0 e0) ts of
            Refl -> case substParamsListU c k0 e0 (hitCanon sig (hitOf sub)) (revTys ts) (patternArgs Zero ps) of
                Refl -> case substParamsU c k0 e0 (hitCanon sig (hitOf sub)) (revTys ts) rhs of
                    Refl -> case eraseSubstTys c k0 e0 (substParamsList (revTys ts) (patternArgs Zero ps)) of
                        Refl -> case eraseSubstTys c k0 e0 (revTys ts) of
                            Refl -> CFamily l li (kargsSubst sig c g g' k0 e0 ts binds [] sub ka) (substSelected c (eraseE e0) (executableRules mode rules) (eraseTys (substParamsList (revTys ts) (patternArgs Zero ps))) chosen)
coSubst sig c g g' k0 e0 (CoFamilyCong _ cs) sub (CFamilyCong l ds ka kb) = case lookupVal sig l of
    Is (MkFamilyDecl ks _ _) -> case coEndsArgs sig g cs ds of
        Is2 as bs -> CFamilyCong l (coArgsSubst sig c g g' k0 e0 cs sub ds) (kargsSubst sig c g g' k0 e0 as ks [] sub ka) (kargsSubst sig c g g' k0 e0 bs ks [] sub kb)
coSubst sig c g g' k0 e0 (CoFamily _ _ ts _) sub (CFamilyIdx l li ka chosen) = case lookupVal sig l of
    Is (MkIdxFamilyDecl _ _ mode rules) -> case lookupVal (executableRules mode rules) li of
        Is (MkFamilyRule binds ps rhs) -> case substRevTys c (cohEvidence k0 e0) ts of
            Refl -> case substParamsListU c k0 e0 (hitCanon sig (hitOf sub)) (revTys ts) (patternArgs Zero ps) of
                Refl -> case substParamsU c k0 e0 (hitCanon sig (hitOf sub)) (revTys ts) rhs of
                    Refl -> case eraseSubstTys c k0 e0 (substParamsList (revTys ts) (patternArgs Zero ps)) of
                        Refl -> case eraseSubstTys c k0 e0 (revTys ts) of
                            Refl -> CFamilyIdx l li (kargsSubst sig c g g' k0 e0 ts binds [] sub ka) (substSelected c (eraseE e0) (executableRules mode rules) (eraseTys (substParamsList (revTys ts) (patternArgs Zero ps))) chosen)
coSubst sig c g g' k0 e0 (CoFamilyCong _ cs) sub (CFamilyIdxCong l ds ka kb kra krb) = case lookupVal sig l of
    Is (MkIdxFamilyDecl ks res _ _) -> case coEndsArgs sig g cs ds of
        Is2 as bs -> case substRevTys c (cohEvidence k0 e0) as of
            Refl -> case substRevTys c (cohEvidence k0 e0) bs of
                Refl -> case substParamsU c k0 e0 (hitCanon sig (hitOf sub)) (revTys as) res of
                    Refl -> case substParamsU c k0 e0 (hitCanon sig (hitOf sub)) (revTys bs) res of
                        Refl ->
                            CFamilyIdxCong
                                l
                                (coArgsSubst sig c g g' k0 e0 cs sub ds)
                                (kargsSubst sig c g g' k0 e0 as ks [] sub ka)
                                (kargsSubst sig c g g' k0 e0 bs ks [] sub kb)
                                (kindSubst sig c g g' k0 e0 (substParams (revTys as) res) sub kra)
                                (kindSubst sig c g g' k0 e0 (substParams (revTys bs) res) sub krb)
coSubst sig c g g' k0 e0 (CoCon d kos) sub (CCon ks k1 k2) = case coEndsArgs sig g kos ks of
    Is2 ts1 ts2 -> case substApplyTyArgs c (cohEvidence k0 e0) (TCon d) ts1 of
        Refl -> case substApplyTyArgs c (cohEvidence k0 e0) (TCon d) ts2 of
            Refl -> CCon (coArgsSubst sig c g g' k0 e0 kos sub ks) (kindSubst sig c g g' k0 e0 (tConApp d ts1) sub k1) (kindSubst sig c g g' k0 e0 (tConApp d ts2) sub k2)
coSubst sig c g g' k0 e0 (CoApp c1 c2) sub (CApp d1 d2 k1 k2) = case coEnds sig g c1 d1 of
    Is2 f1 f2 -> case coEnds sig g c2 d2 of
        Is2 a1 a2 ->
            CApp
                (coSubst sig c g g' k0 e0 c1 sub d1)
                (coSubst sig c g g' k0 e0 c2 sub d2)
                (kindSubst sig c g g' k0 e0 (TApp f1 a1) sub k1)
                (kindSubst sig c g g' k0 e0 (TApp f2 a2) sub k2)
coSubst sig c g g' k0 e0 (CoAppE c1 c2) sub (CAppE d1 d2 de1 de2) = case coEnds sig g c1 d1 of
    Is2 f1 f2 -> case coEnds sig g c2 d2 of
        Is2 a1 a2 -> case substUnreflect c k0 e0 f1 (hitCanon sig (hitOf sub)) of
            Refl -> case substUnreflect c k0 e0 f2 (hitCanon sig (hitOf sub)) of
                Refl -> case substUnreflect c k0 e0 a1 (hitCanon sig (hitOf sub)) of
                    Refl -> case substUnreflect c k0 e0 a2 (hitCanon sig (hitOf sub)) of
                        Refl ->
                            CAppE
                                (coSubst sig c g g' k0 e0 c1 sub d1)
                                (coSubst sig c g g' k0 e0 c2 sub d2)
                                (tySubst sig c (relCtx g) (relCtx g') k0 e0 (EApp (unreflect f1) (unreflect a1)) (relSub g g' sub) de1)
                                (tySubst sig c (relCtx g) (relCtx g') k0 e0 (EApp (unreflect f2) (unreflect a2)) (relSub g g' sub) de2)
coSubst sig c g g' k0 e0 (CoCApp c0 c1 c2) sub (CCApp d0 k1 k2) = case coEnds sig g c0 d0 of
    Is2 f1 f2 ->
        CCApp
            (coSubst sig c g g' k0 e0 c0 sub d0)
            (kindSubst sig c g g' k0 e0 (TCApp f1 c1) sub k1)
            (kindSubst sig c g g' k0 e0 (TCApp f2 c2) sub k2)
coSubst sig c g g' k0 e0 (CoAppL co) sub (CAppL hs d) = case coEnds sig g co d of
    Is2 (TApp f1 _) (TApp f2 _) ->
        CAppL (matchHeadsSubst sig c g g' k0 e0 f1 f2 sub hs) (coSubst sig c g g' k0 e0 co sub d)
coSubst sig c g g' k0 e0 (CoAppR co) sub (CAppR hs d) = case coEnds sig g co d of
    Is2 (TApp f1 _) (TApp f2 _) ->
        CAppR (matchHeadsSubst sig c g g' k0 e0 f1 f2 sub hs) (coSubst sig c g g' k0 e0 co sub d)
coSubst sig c g g' k0 e0 (CoPro d i ts kos) sub (CPro ks k1 k2) = case coEndsArgs sig g kos ks of
    Is2 fs1 fs2 -> CPro (coArgsSubst sig c g g' k0 e0 kos sub ks) (kindSubst sig c g g' k0 e0 (TPro d i ts fs1) sub k1) (kindSubst sig c g g' k0 e0 (TPro d i ts fs2) sub k2)
coSubst sig c g g' k0 e0 (CoStep e e') sub (CStep st de' de) = case substReflect c k0 e0 e' of
    Refl -> CStep (stepSubst sig c (relCtx g) (relCtx g') k0 e0 e (relSub g g' sub) st) (tySubst sig c (relCtx g) (relCtx g') k0 e0 e' (relSub g g' sub) de') (tySubst sig c (relCtx g) (relCtx g') k0 e0 e (relSub g g' sub) de)
coSubst sig c g g' k0 e0 (CoNth _ co) sub (CNthCon k eq1 eq2 l1 l2) = case coEnds sig g co k of
    Is2 u1 u2 ->
        CNthCon
            (coSubst sig c g g' k0 e0 co sub k)
            (substTConSpine c (cohEvidence k0 e0) u1 eq1)
            (substTConSpine c (cohEvidence k0 e0) u2 eq2)
            (lookupSubstTy @c @(cohEvidence k0 e0) l1)
            (lookupSubstTy @c @(cohEvidence k0 e0) l2)
coSubst sig c g g' k0 e0 (CoNth _ co) sub (CNthPro k l1 l2) =
    CNthPro (coSubst sig c g g' k0 e0 co sub k) (lookupSubstTy @c @(cohEvidence k0 e0) l1) (lookupSubstTy @c @(cohEvidence k0 e0) l2)
coSubst sig c g g' k0 e0 (CoCaseR q i k1 k2 r s ks) sub (CCaseR di dr ds dks dl du) = case coEnds sig g i di of
    Is2 i1 i2 -> case coEnds sig g r dr of
        Is2 r1 r2 -> case coEnds sig g s ds of
            Is2 s1 s2 -> case coEndsArgs sig g ks dks of
                Is2 as bs -> case substUnreflect c k0 e0 s1 (hitCanon sig (hitOf sub)) of
                    Refl -> case substUnreflect c k0 e0 s2 (hitCanon sig (hitOf sub)) of
                        Refl -> case substUnreflects c k0 e0 as (hitCanon sig (hitOf sub)) of
                            Refl -> case substUnreflects c k0 e0 bs (hitCanon sig (hitOf sub)) of
                                Refl ->
                                    CCaseR
                                        (coSubst sig c g g' k0 e0 i sub di)
                                        (coSubst sig c g g' k0 e0 r sub dr)
                                        (coSubst sig c g g' k0 e0 s sub ds)
                                        (coArgsSubst sig c g g' k0 e0 ks sub dks)
                                        (tySubst sig c (relCtx g) (relCtx g') k0 e0 (retainedCaseTerm q i1 k1 r1 s1 as) (relSub g g' sub) dl)
                                        (tySubst sig c (relCtx g) (relCtx g') k0 e0 (retainedCaseTerm q i2 k2 r2 s2 bs) (relSub g g' sub) du)
coSubst sig c g g' k0 e0 (CoCase q r s ks) sub (CCase dr ds dks dl du) = case coEnds sig g r dr of
    Is2 r1 r2 -> case coEnds sig g s ds of
        Is2 s1 s2 -> case coEndsArgs sig g ks dks of
            Is2 as bs -> case substUnreflect c k0 e0 s1 (hitCanon sig (hitOf sub)) of
                Refl -> case substUnreflect c k0 e0 s2 (hitCanon sig (hitOf sub)) of
                    Refl -> case substUnreflects c k0 e0 as (hitCanon sig (hitOf sub)) of
                        Refl -> case substUnreflects c k0 e0 bs (hitCanon sig (hitOf sub)) of
                            Refl ->
                                CCase
                                    (coSubst sig c g g' k0 e0 r sub dr)
                                    (coSubst sig c g g' k0 e0 s sub ds)
                                    (coArgsSubst sig c g g' k0 e0 ks sub dks)
                                    (tySubst sig c (relCtx g) (relCtx g') k0 e0 (caseTerm q r1 s1 as) (relSub g g' sub) dl)
                                    (tySubst sig c (relCtx g) (relCtx g') k0 e0 (caseTerm q r2 s2 bs) (relSub g g' sub) du)
coSubst sig c g g' k0 e0 (CoCall f kos) sub (CCall ks d1 d2) = case coEndsArgs sig g kos ks of
    Is2 ts1 ts2 -> case substCall c k0 e0 (hitCanon sig (hitOf sub)) f ts1 of
        Refl -> case substCall c k0 e0 (hitCanon sig (hitOf sub)) f ts2 of
            Refl -> case substCallE c k0 e0 (hitCanon sig (hitOf sub)) f ts1 of
                Refl -> case substCallE c k0 e0 (hitCanon sig (hitOf sub)) f ts2 of
                    Refl -> CCall (coArgsSubst sig c g g' k0 e0 kos sub ks) (tySubst sig c (relCtx g) (relCtx g') k0 e0 (applyArgs f (unreflects ts1)) (relSub g g' sub) d1) (tySubst sig c (relCtx g) (relCtx g') k0 e0 (applyArgs f (unreflects ts2)) (relSub g g' sub) d2)
coSubst sig c g g' k0 e0 (CoMultMul c1 c2) sub (CMultMul d1 d2 kp1 kp2 kq1 kq2) = case coEnds sig g c1 d1 of
    Is2 p1 p2 -> case coEnds sig g c2 d2 of
        Is2 q1 q2 ->
            CMultMul
                (coSubst sig c g g' k0 e0 c1 sub d1)
                (coSubst sig c g g' k0 e0 c2 sub d2)
                (kindSubst sig c g g' k0 e0 p1 sub kp1)
                (kindSubst sig c g g' k0 e0 p2 sub kp2)
                (kindSubst sig c g g' k0 e0 q1 sub kq1)
                (kindSubst sig c g g' k0 e0 q2 sub kq2)
coSubst sig c g g' k0 e0 (CoSelMult co) sub (CSelMult v1 v2 d) = case coEnds sig g co d of
    Is2 t1 t2 -> CSelMult (substFunView c (cohEvidence k0 e0) t1 v1) (substFunView c (cohEvidence k0 e0) t2 v2) (coSubst sig c g g' k0 e0 co sub d)
coSubst sig c g g' k0 e0 (CoSelMultR rco) sub (CSelMultR v1 v2 d) = case rcoEnds sig g rco d of
    Is2 t1 t2 -> CSelMultR (substFunView c (cohEvidence k0 e0) t1 v1) (substFunView c (cohEvidence k0 e0) t2 v2) (rcoSubst sig c g g' k0 e0 rco sub d)
coSubst sig c g g' k0 e0 (CoArr _ m cpi c1 c2) sub (CArr km dpi kpi1 kpi2 d1 ka1 ka2 d2 rb1 rb2) = case coEnds sig g cpi dpi of
    Is2 mp1 mp2 -> case coEnds sig g c1 d1 of
        Is2 a1 a2 -> case coEnds sig g c2 d2 of
            Is2 b1 b2 ->
                CArr
                    (kindSubst sig c g g' k0 e0 m sub km)
                    (coSubst sig c g g' k0 e0 cpi sub dpi)
                    (kindSubst sig c g g' k0 e0 mp1 sub kpi1)
                    (kindSubst sig c g g' k0 e0 mp2 sub kpi2)
                    (coSubst sig c g g' k0 e0 c1 sub d1)
                    (runtimeSubst sig c g g' k0 e0 a1 sub ka1)
                    (runtimeSubst sig c g g' k0 e0 a2 sub ka2)
                    (coSubst sig c g g' k0 e0 c2 sub d2)
                    (runtimeSubst sig c g g' k0 e0 b1 sub rb1)
                    (runtimeSubst sig c g g' k0 e0 b2 sub rb2)
coSubst sig c g g' k0 e0 (CoAll _ m k co) sub (CAll km wk kb1 kb2 d) = case coEnds sig (EType k : g) co d of
    Is2 b1 b2 -> case shiftCohEvidence Zero k0 e0 of
        Refl ->
            CAll
                (kindSubst sig c g g' k0 e0 m sub km)
                (wfKindSubst sig c g g' k0 e0 k sub wk)
                (kindSubst sig (Succ c) (EType k : g) (EType (substKind c (cohEvidence k0 e0) k) : g') (shiftRArg Zero k0) (shiftE Zero e0) b1 (under sig c g' sub) kb1)
                (kindSubst sig (Succ c) (EType k : g) (EType (substKind c (cohEvidence k0 e0) k) : g') (shiftRArg Zero k0) (shiftE Zero e0) b2 (under sig c g' sub) kb2)
                ( coSubst
                    sig
                    (Succ c)
                    (EType k : g)
                    (EType (substKind c (cohEvidence k0 e0) k) : g')
                    (shiftRArg Zero k0)
                    (shiftE Zero e0)
                    co
                    (under sig c g' sub)
                    d
                )
coSubst sig c g g' k0 e0 (CoAllD _ cm kco cb) sub (CAllD skt dm km1 km2 dk wk1 wk2 kb1 kb2 db) = case coEnds sig g cm dm of
    Is2 mf1 mf2 -> case kcoEnds sig g kco dk of
        Is2 k1 k2 -> case coEnds sig (EType k1 : g) cb db of
            Is2 b1 b2 -> case shiftCohEvidence Zero k0 e0 of
                Refl -> case substAllDRight c (cohEvidence k0 e0) k1 kco b2 of
                    Refl ->
                        CAllD
                            (substSameKindTag c (cohEvidence k0 e0) k1 k2 skt)
                            (coSubst sig c g g' k0 e0 cm sub dm)
                            (kindSubst sig c g g' k0 e0 mf1 sub km1)
                            (kindSubst sig c g g' k0 e0 mf2 sub km2)
                            (kcoSubst sig c g g' k0 e0 kco sub dk)
                            (wfKindSubst sig c g g' k0 e0 k1 sub wk1)
                            (wfKindSubst sig c g g' k0 e0 k2 sub wk2)
                            (kindSubst sig (Succ c) (EType k1 : g) (EType (substKind c (cohEvidence k0 e0) k1) : g') (shiftRArg Zero k0) (shiftE Zero e0) b1 (under sig c g' sub) kb1)
                            (kindSubst sig (Succ c) (EType k1 : g) (EType (substKind c (cohEvidence k0 e0) k1) : g') (shiftRArg Zero k0) (shiftE Zero e0) b2 (under sig c g' sub) kb2)
                            (coSubst sig (Succ c) (EType k1 : g) (EType (substKind c (cohEvidence k0 e0) k1) : g') (shiftRArg Zero k0) (shiftE Zero e0) cb (under sig c g' sub) db)
coSubst sig c g g' k0 e0 (CoExists _ scoped) sub (CExists d h1 h2) = case coEnds sig g scoped d of
    Is2 (TAll _ _ k1 b1) (TAll _ _ k2 b2) ->
        CExists
            (coSubst sig c g g' k0 e0 scoped sub d)
            (kindSubst sig c g g' k0 e0 (TAll ModeP (TTm (EMatch Unmatchable)) k1 b1) sub h1)
            (kindSubst sig c g g' k0 e0 (TAll ModeP (TTm (EMatch Unmatchable)) k2 b2) sub h2)
coSubst sig c g g' k0 e0 (CoPi tm vl vr mp a co) sub (CPi v kpi ka k1 k2 d) = case coEnds sig (ERet a : g) co d of
    Is2 b1 b2 -> case substRetFun c (cohEvidence k0 e0) tm vl mp a b1 of
        Refl -> case substRetFun c (cohEvidence k0 e0) tm vr mp a b2 of
            Refl -> case shiftCohEvidence Zero k0 e0 of
                Refl ->
                    CPi
                        v
                        (kindSubst sig c g g' k0 e0 mp sub kpi)
                        (kindSubst sig c g g' k0 e0 a sub ka)
                        (kindSubst sig (Succ c) (ERet a : g) (ERet (substTy c (cohEvidence k0 e0) a) : g') (shiftRArg Zero k0) (shiftE Zero e0) b1 (under sig c g' sub) k1)
                        (kindSubst sig (Succ c) (ERet a : g) (ERet (substTy c (cohEvidence k0 e0) a) : g') (shiftRArg Zero k0) (shiftE Zero e0) b2 (under sig c g' sub) k2)
                        (coSubst sig (Succ c) (ERet a : g) (ERet (substTy c (cohEvidence k0 e0) a) : g') (shiftRArg Zero k0) (shiftE Zero e0) co (under sig c g' sub) d)
coSubst sig c g g' k0 e0 (CoPiD tm vl vr cpi c1 c2) sub (CPiD v dpi kpi1 kpi2 d1 ka1 ka2 k1 k2 d2) = case coEnds sig g cpi dpi of
    Is2 mp1 mp2 -> case coEnds sig g c1 d1 of
        Is2 a1 a2 -> case coEnds sig (ERet a1 : g) c2 d2 of
            Is2 b1 b2 -> case substRetFun c (cohEvidence k0 e0) tm vl mp1 a1 b1 of
                Refl -> case substRetFun c (cohEvidence k0 e0) tm vr mp2 a2 (instTm (shiftTy (Succ Zero) b2) (ECast (EVar Zero) (CoSym (shiftCo Zero c1)))) of
                    Refl -> case shiftCohEvidence Zero k0 e0 of
                        Refl -> case substPiDRight c k0 e0 c1 b2 of
                            Refl ->
                                CPiD
                                    v
                                    (coSubst sig c g g' k0 e0 cpi sub dpi)
                                    (kindSubst sig c g g' k0 e0 mp1 sub kpi1)
                                    (kindSubst sig c g g' k0 e0 mp2 sub kpi2)
                                    (coSubst sig c g g' k0 e0 c1 sub d1)
                                    (kindSubst sig c g g' k0 e0 a1 sub ka1)
                                    (kindSubst sig c g g' k0 e0 a2 sub ka2)
                                    (kindSubst sig (Succ c) (ERet a1 : g) (ERet (substTy c (cohEvidence k0 e0) a1) : g') (shiftRArg Zero k0) (shiftE Zero e0) b1 (under sig c g' sub) k1)
                                    (kindSubst sig (Succ c) (ERet a1 : g) (ERet (substTy c (cohEvidence k0 e0) a1) : g') (shiftRArg Zero k0) (shiftE Zero e0) b2 (under sig c g' sub) k2)
                                    (coSubst sig (Succ c) (ERet a1 : g) (ERet (substTy c (cohEvidence k0 e0) a1) : g') (shiftRArg Zero k0) (shiftE Zero e0) c2 (under sig c g' sub) d2)
coSubst sig c g g' k0 e0 (CoCoArr e1 e2 b) sub (CCoArr kt1 ks1 kt2 ks2 kb1 kb2 d1 d2 db ad) = case coEnds sig g e1 d1 of
    Is2 t1 t2 -> case coEnds sig g e2 d2 of
        Is2 s1 s2 -> case coEnds sig (ECoer t1 s1 : g) b db of
            Is2 b1 b2 -> case shiftCohEvidence Zero k0 e0 of
                Refl -> case substCoArrRight c k0 e0 e1 e2 b2 of
                    Refl ->
                        CCoArr
                            (kindSubst sig c g g' k0 e0 t1 sub kt1)
                            (kindSubst sig c g g' k0 e0 s1 sub ks1)
                            (kindSubst sig c g g' k0 e0 t2 sub kt2)
                            (kindSubst sig c g g' k0 e0 s2 sub ks2)
                            (kindSubst sig (Succ c) (ECoer t1 s1 : g) (ECoer (substTy c (cohEvidence k0 e0) t1) (substTy c (cohEvidence k0 e0) s1) : g') (shiftRArg Zero k0) (shiftE Zero e0) b1 (under sig c g' sub) kb1)
                            (kindSubst sig (Succ c) (ECoer t1 s1 : g) (ECoer (substTy c (cohEvidence k0 e0) t1) (substTy c (cohEvidence k0 e0) s1) : g') (shiftRArg Zero k0) (shiftE Zero e0) b2 (under sig c g' sub) kb2)
                            (coSubst sig c g g' k0 e0 e1 sub d1)
                            (coSubst sig c g g' k0 e0 e2 sub d2)
                            (coSubst sig (Succ c) (ECoer t1 s1 : g) (ECoer (substTy c (cohEvidence k0 e0) t1) (substTy c (cohEvidence k0 e0) s1) : g') (shiftRArg Zero k0) (shiftE Zero e0) b (under sig c g' sub) db)
                            ( devoidSubst
                                (Succ c)
                                (True : [])
                                (shiftRepl Zero (cohEvidence k0 e0))
                                b
                                (devoidShiftedReplacement (cohEvidence k0 e0))
                                ad
                            )
coSubst sig c g g' k0 e0 (CoPiDom co) sub (CPiDom d) = CPiDom (coSubst sig c g g' k0 e0 co sub d)
coSubst sig c g g' k0 e0 (CoDom co) sub (CDom v1 v2 d) = case coEnds sig g co d of
    Is2 t1 t2 -> CDom (substFunView c (cohEvidence k0 e0) t1 v1) (substFunView c (cohEvidence k0 e0) t2 v2) (coSubst sig c g g' k0 e0 co sub d)
coSubst sig c g g' k0 e0 (CoCod co) sub (CCod d) = CCod (coSubst sig c g g' k0 e0 co sub d)
coSubst sig c g g' k0 e0 (CoInst co arg) sub (CInst d darg kt1 kt2) = case coEnds sig g co d of
    Is2 u1 u2 -> case allBody (Is u1) of
        Is b1 -> case allBody (Is u2) of
            Is b2 -> case coEnds sig g arg darg of
                Is2 t1 t2 -> case substSubstTy Zero c LEZero (cohEvidence k0 e0) (typeRepl t1) b1 of
                    Refl -> case substSubstTy Zero c LEZero (cohEvidence k0 e0) (typeRepl t2) b2 of
                        Refl -> case substCohRepl c k0 e0 (CoRefl unitBody) (unreflect t1) of
                            Refl -> case substCohRepl c k0 e0 (CoRefl unitBody) (unreflect t2) of
                                Refl -> case substUnreflect c k0 e0 t1 (hitCanon sig (hitOf sub)) of
                                    Refl -> case substUnreflect c k0 e0 t2 (hitCanon sig (hitOf sub)) of
                                        Refl ->
                                            CInst
                                                (coSubst sig c g g' k0 e0 co sub d)
                                                (coSubst sig c g g' k0 e0 arg sub darg)
                                                (kindSubst sig c g g' k0 e0 t1 sub kt1)
                                                (kindSubst sig c g g' k0 e0 t2 sub kt2)
coSubst sig c g g' k0 e0 (CoInstR co arg) sub (CInstR d darg kt1 kt2) = case coEnds sig g co d of
    Is2 u1 u2 -> case piBody (Is u1) of
        Is b1 -> case piBody (Is u2) of
            Is b2 -> case coEnds sig g arg darg of
                Is2 t1 t2 -> case substSubstTy Zero c LEZero (cohEvidence k0 e0) (typeRepl t1) b1 of
                    Refl -> case substSubstTy Zero c LEZero (cohEvidence k0 e0) (typeRepl t2) b2 of
                        Refl -> case substCohRepl c k0 e0 (CoRefl unitBody) (unreflect t1) of
                            Refl -> case substCohRepl c k0 e0 (CoRefl unitBody) (unreflect t2) of
                                Refl -> case substUnreflect c k0 e0 t1 (hitCanon sig (hitOf sub)) of
                                    Refl -> case substUnreflect c k0 e0 t2 (hitCanon sig (hitOf sub)) of
                                        Refl ->
                                            CInstR
                                                (coSubst sig c g g' k0 e0 co sub d)
                                                (coSubst sig c g g' k0 e0 arg sub darg)
                                                (kindSubst sig c g g' k0 e0 t1 sub kt1)
                                                (kindSubst sig c g g' k0 e0 t2 sub kt2)
coSubst sig c g g' k0 e0 (CoCoInst co c1 c2) sub (CCoInst d d1 d2) = case coEnds sig g co d of
    Is2 u1 u2 -> case coArrBody (Is u1) of
        Is b1 -> case coArrBody (Is u2) of
            Is b2 -> case substSubstTy Zero c LEZero (cohEvidence k0 e0) (coerRepl c1) b1 of
                Refl -> case substSubstTy Zero c LEZero (cohEvidence k0 e0) (coerRepl c2) b2 of
                    Refl ->
                        CCoInst
                            (coSubst sig c g g' k0 e0 co sub d)
                            (coSubst sig c g g' k0 e0 c1 sub d1)
                            (coSubst sig c g g' k0 e0 c2 sub d2)
coSubst sig c g g' k0 e0 (CoGReflFun t co) sub (CGReflFun kt) = CGReflFun (kindSubst sig c g g' k0 e0 (TCast t co) sub kt)
coSubst sig c g g' k0 e0 (CoGRefl t co) sub (CGRefl kt d kc) =
    case substUnreflect c k0 e0 t (hitCanon sig (hitOf sub)) of
        Refl -> CGRefl (kindSubst sig c g g' k0 e0 t sub kt) (coSubst sig c g g' k0 e0 co sub d) (kindSubst sig c g g' k0 e0 (TTm (ECast (unreflect t) co)) sub kc)
coSubst sig c g g' k0 e0 (CoFieldR j k xs kos es rco) sub (CFieldR r eqSp1 eqSp2 ld lc sl1 sl2 sa ok eq1 eq2) = case rcoEnds sig g rco r of
    Is2 u1 u2 -> case isConSpineVal (tConSpine u1) eqSp1 of
        Is2 _ ts1 -> case isConSpineVal (tConSpine u2) eqSp2 of
            Is2 _ ts2 -> case algKinds sig ld of
                Is ks -> case sameLenKindsSubst c (cohEvidence k0 e0) ks ts1 of
                    Refl -> case sameLenKindsSubst c (cohEvidence k0 e0) ks ts2 of
                        Refl -> case slotVal sig ld lc sa of
                            Is2 slots _ -> case substRevTys c (cohEvidence k0 e0) ts1 of
                                Refl -> case substRevTys c (cohEvidence k0 e0) ts2 of
                                    Refl -> case substPushXsOrdR c k0 e0 (hitCanon sig (hitOf sub)) (slotOrder slots) j rco xs Zero xs kos es of
                                        Refl -> case substPushKosOrdR c (cohEvidence k0 e0) (slotOrder slots) j rco xs Zero kos es kos es of
                                            Refl -> case substPushEsOrdR c (cohEvidence k0 e0) (slotOrder slots) j rco xs Zero kos es kos es of
                                                Refl ->
                                                    CFieldR
                                                        (rcoSubst sig c g g' k0 e0 rco sub r)
                                                        (substTConSpine c (cohEvidence k0 e0) u1 eqSp1)
                                                        (substTConSpine c (cohEvidence k0 e0) u2 eqSp2)
                                                        ld
                                                        lc
                                                        sl1
                                                        sl2
                                                        sa
                                                        (slotsOkSubst sig c g g' k0 e0 slots xs kos es (revTys ts1) (toIrrelSub sub) ok)
                                                        (substInstSlotAt c k0 e0 (hitCanon sig (hitOf sub)) slots k (revTys ts1) xs kos es eq1)
                                                        ( substInstSlotAt
                                                            c
                                                            k0
                                                            e0
                                                            (hitCanon sig (hitOf sub))
                                                            slots
                                                            k
                                                            (revTys ts2)
                                                            (pushXsOrdR (slotOrder slots) j rco xs Zero xs kos es)
                                                            (pushKosOrdR (slotOrder slots) j rco xs Zero kos es kos es)
                                                            (pushEsOrdR (slotOrder slots) j rco xs Zero kos es kos es)
                                                            eq2
                                                        )
coSubst sig c g g' k0 e0 (CoCoArrL rco) sub (CCoArrL r) = CCoArrL (rcoSubst sig c g g' k0 e0 rco sub r)
coSubst sig c g g' k0 e0 (CoCoArrR rco) sub (CCoArrR r) = CCoArrR (rcoSubst sig c g g' k0 e0 rco sub r)
coSubst sig c g g' k0 e0 (CoKindDom kco) sub (CKindDom dk) = CKindDom (kcoSubst sig c g g' k0 e0 kco sub dk)
coSubst sig c g g' k0 e0 (CoKindDom kco) sub (CKindDomSort dk) = CKindDomSort (kcoSubst sig c g g' k0 e0 kco sub dk)
coSubst sig c g g' k0 e0 (CoLam _ mp ca cb) sub (CLam kpi da cr1 cr2 ka1 ka2 db du1 fr1 kb1 du2 fr2 kb2) = case coEnds sig g ca da of
    Is2 a1 a2 -> case coEnds sig (ETerm a1 : g) cb db of
        Is2 u1 u2 -> case shiftCohEvidence Zero k0 e0 of
            Refl -> case substUnreflect (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) u1 (hitCanon sig (hitOf (under sig c g' sub))) of
                Refl -> case substUnreflect (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) u2 (hitCanon sig (hitOf (under sig c g' sub))) of
                    Refl -> case substLamBody c k0 e0 ca (unreflect u2) of
                        Refl -> case typeOfD sig (ETerm a1 : relCtx g) (unreflect u1) du1 of
                            Is r1 -> case typeOfD sig (ETerm a1 : relCtx g) (unreflect u2) du2 of
                                Is r2 -> case substSubstTy Zero c LEZero (cohEvidence k0 e0) (coerRepl (CoRefl unitBody)) r1 of
                                    Refl -> case substSubstTy Zero c LEZero (cohEvidence k0 e0) (coerRepl (CoRefl unitBody)) r2 of
                                        Refl ->
                                            let sub' = under sig c g' sub
                                                subRel' = under sig c (relCtx g') (relSub g g' sub)
                                                a1' = substTy c (cohEvidence k0 e0) a1
                                             in CLam
                                                    (kindSubst sig c g g' k0 e0 mp sub kpi)
                                                    (coSubst sig c g g' k0 e0 ca sub da)
                                                    (isConcreteRepSubst @c @(cohEvidence k0 e0) cr1)
                                                    (isConcreteRepSubst @c @(cohEvidence k0 e0) cr2)
                                                    (kindSubst sig c g g' k0 e0 a1 sub ka1)
                                                    (kindSubst sig c g g' k0 e0 a2 sub ka2)
                                                    (coSubst sig (Succ c) (ETerm a1 : g) (ETerm a1' : g') (shiftRArg Zero k0) (shiftE Zero e0) cb sub' db)
                                                    (tySubst sig (Succ c) (ETerm a1 : relCtx g) (ETerm a1' : relCtx g') (shiftRArg Zero k0) (shiftE Zero e0) (unreflect u1) subRel' du1)
                                                    (freshSubstTy (Succ c) r1 ltZeroSucc (freshShiftedRepl (cohEvidence k0 e0)) fr1)
                                                    (runtimeSubst sig c g g' k0 e0 (lowerTy r1) sub kb1)
                                                    (tySubst sig (Succ c) (ETerm a1 : relCtx g) (ETerm a1' : relCtx g') (shiftRArg Zero k0) (shiftE Zero e0) (unreflect u2) subRel' du2)
                                                    (freshSubstTy (Succ c) r2 ltZeroSucc (freshShiftedRepl (cohEvidence k0 e0)) fr2)
                                                    (runtimeSubst sig c g g' k0 e0 (lowerTy r2) sub kb2)
coSubst sig c g g' k0 e0 (CoLamR _ _ _ mp ca cb) sub (CLamR v kpi da ka1 ka2 db kr1 du1 kr2 du2) = case coEnds sig g ca da of
    Is2 a1 a2 -> case coEnds sig (ERet a1 : g) cb db of
        Is2 u1 u2 -> case shiftCohEvidence Zero k0 e0 of
            Refl -> case substUnreflect (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) u1 (hitCanon sig (hitOf (under sig c g' sub))) of
                Refl -> case substUnreflect (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) u2 (hitCanon sig (hitOf (under sig c g' sub))) of
                    Refl -> case substLamBody c k0 e0 ca (unreflect u2) of
                        Refl -> case typeOfD sig (ERet a1 : relCtx g) (unreflect u1) du1 of
                            Is r1 -> case typeOfD sig (ERet a1 : relCtx g) (unreflect u2) du2 of
                                Is r2 ->
                                    let sub' = under sig c g' sub
                                        subRel' = under sig c (relCtx g') (relSub g g' sub)
                                        a1' = substTy c (cohEvidence k0 e0) a1
                                     in CLamR
                                            v
                                            (kindSubst sig c g g' k0 e0 mp sub kpi)
                                            (coSubst sig c g g' k0 e0 ca sub da)
                                            (kindSubst sig c g g' k0 e0 a1 sub ka1)
                                            (kindSubst sig c g g' k0 e0 a2 sub ka2)
                                            (coSubst sig (Succ c) (ERet a1 : g) (ERet a1' : g') (shiftRArg Zero k0) (shiftE Zero e0) cb sub' db)
                                            (kindSubst sig (Succ c) (ERet a1 : relCtx g) (ERet a1' : relCtx g') (shiftRArg Zero k0) (shiftE Zero e0) r1 subRel' kr1)
                                            (tySubst sig (Succ c) (ERet a1 : relCtx g) (ERet a1' : relCtx g') (shiftRArg Zero k0) (shiftE Zero e0) (unreflect u1) subRel' du1)
                                            (kindSubst sig (Succ c) (ERet a1 : relCtx g) (ERet a1' : relCtx g') (shiftRArg Zero k0) (shiftE Zero e0) r2 subRel' kr2)
                                            (tySubst sig (Succ c) (ERet a1 : relCtx g) (ERet a1' : relCtx g') (shiftRArg Zero k0) (shiftE Zero e0) (unreflect u2) subRel' du2)
coSubst sig c g g' k0 e0 (CoTLam _ kco cb) sub (CTLam skt dk wk1 wk2 db kr1 du1 kr2 du2) = case kcoEnds sig g kco dk of
    Is2 k1 k2 -> case coEnds sig (EType k1 : g) cb db of
        Is2 u1 u2 -> case shiftCohEvidence Zero k0 e0 of
            Refl -> case substUnreflect (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) u1 (hitCanon sig (hitOf (under sig c g' sub))) of
                Refl -> case substUnreflect (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) u2 (hitCanon sig (hitOf (under sig c g' sub))) of
                    Refl -> case substTLamBody c (cohEvidence k0 e0) k1 kco (unreflect u2) of
                        Refl -> case typeOfD sig (EType k1 : relCtx g) (unreflect u1) du1 of
                            Is r1 -> case typeOfD sig (EType k1 : relCtx g) (unreflect u2) du2 of
                                Is r2 ->
                                    let sub' = under sig c g' sub
                                        subRel' = under sig c (relCtx g') (relSub g g' sub)
                                        k1' = substKind c (cohEvidence k0 e0) k1
                                     in CTLam
                                            (substSameKindTag c (cohEvidence k0 e0) k1 k2 skt)
                                            (kcoSubst sig c g g' k0 e0 kco sub dk)
                                            (wfKindSubst sig c g g' k0 e0 k1 sub wk1)
                                            (wfKindSubst sig c g g' k0 e0 k2 sub wk2)
                                            (coSubst sig (Succ c) (EType k1 : g) (EType k1' : g') (shiftRArg Zero k0) (shiftE Zero e0) cb sub' db)
                                            (kindSubst sig (Succ c) (EType k1 : relCtx g) (EType k1' : relCtx g') (shiftRArg Zero k0) (shiftE Zero e0) r1 subRel' kr1)
                                            (tySubst sig (Succ c) (EType k1 : relCtx g) (EType k1' : relCtx g') (shiftRArg Zero k0) (shiftE Zero e0) (unreflect u1) subRel' du1)
                                            (kindSubst sig (Succ c) (EType k1 : relCtx g) (EType k1' : relCtx g') (shiftRArg Zero k0) (shiftE Zero e0) r2 subRel' kr2)
                                            (tySubst sig (Succ c) (EType k1 : relCtx g) (EType k1' : relCtx g') (shiftRArg Zero k0) (shiftE Zero e0) (unreflect u2) subRel' du2)
coSubst sig c g g' k0 e0 (CoCoLam e1 e2 cb) sub (CCoLam kt1 ks1 kt2 ks2 d1 d2 db ad kr1 du1 kr2 du2) = case coEnds sig g e1 d1 of
    Is2 t1 t2 -> case coEnds sig g e2 d2 of
        Is2 s1 s2 -> case coEnds sig (ECoer t1 s1 : g) cb db of
            Is2 u1 u2 -> case shiftCohEvidence Zero k0 e0 of
                Refl -> case substUnreflect (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) u1 (hitCanon sig (hitOf (under sig c g' sub))) of
                    Refl -> case substUnreflect (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) u2 (hitCanon sig (hitOf (under sig c g' sub))) of
                        Refl -> case substCoLamBody c k0 e0 e1 e2 (unreflect u2) of
                            Refl -> case typeOfD sig (ECoer t1 s1 : relCtx g) (unreflect u1) du1 of
                                Is r1 -> case typeOfD sig (ECoer t1 s1 : relCtx g) (unreflect u2) du2 of
                                    Is r2 ->
                                        let t1' = substTy c (cohEvidence k0 e0) t1
                                            s1' = substTy c (cohEvidence k0 e0) s1
                                         in CCoLam
                                                (kindSubst sig c g g' k0 e0 t1 sub kt1)
                                                (kindSubst sig c g g' k0 e0 s1 sub ks1)
                                                (kindSubst sig c g g' k0 e0 t2 sub kt2)
                                                (kindSubst sig c g g' k0 e0 s2 sub ks2)
                                                (coSubst sig c g g' k0 e0 e1 sub d1)
                                                (coSubst sig c g g' k0 e0 e2 sub d2)
                                                (coSubst sig (Succ c) (ECoer t1 s1 : g) (ECoer t1' s1' : g') (shiftRArg Zero k0) (shiftE Zero e0) cb (under sig c g' sub) db)
                                                ( devoidSubst
                                                    (Succ c)
                                                    (True : [])
                                                    (shiftRepl Zero (cohEvidence k0 e0))
                                                    cb
                                                    (devoidShiftedReplacement (cohEvidence k0 e0))
                                                    ad
                                                )
                                                (kindSubst sig (Succ c) (ECoer t1 s1 : relCtx g) (ECoer t1' s1' : relCtx g') (shiftRArg Zero k0) (shiftE Zero e0) r1 (under sig c (relCtx g') (relSub g g' sub)) kr1)
                                                (tySubst sig (Succ c) (ECoer t1 s1 : relCtx g) (ECoer t1' s1' : relCtx g') (shiftRArg Zero k0) (shiftE Zero e0) (unreflect u1) (under sig c (relCtx g') (relSub g g' sub)) du1)
                                                (kindSubst sig (Succ c) (ECoer t1 s1 : relCtx g) (ECoer t1' s1' : relCtx g') (shiftRArg Zero k0) (shiftE Zero e0) r2 (under sig c (relCtx g') (relSub g g' sub)) kr2)
                                                (tySubst sig (Succ c) (ECoer t1 s1 : relCtx g) (ECoer t1' s1' : relCtx g') (shiftRArg Zero k0) (shiftE Zero e0) (unreflect u2) (under sig c (relCtx g') (relSub g g' sub)) du2)
coSubst sig c g g' k0 e0 (CoFix ca cb) sub (CFix da ka1 ka2 db du1 du2) = case coEnds sig g ca da of
    Is2 a1 a2 -> case coEnds sig (ETerm a1 : g) cb db of
        Is2 u1 u2 -> case shiftCohEvidence Zero k0 e0 of
            Refl -> case substUnreflect (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) u1 (hitCanon sig (hitOf (under sig c g' sub))) of
                Refl -> case substUnreflect (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) u2 (hitCanon sig (hitOf (under sig c g' sub))) of
                    Refl -> case substFixBody c k0 e0 ca (unreflect u2) of
                        Refl -> case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) a1 of
                            Refl ->
                                let sub' = under sig c g' sub
                                    subRel' = under sig c (relCtx g') (relSub g g' sub)
                                    a1' = substTy c (cohEvidence k0 e0) a1
                                 in CFix
                                        (coSubst sig c g g' k0 e0 ca sub da)
                                        (kindSubst sig c g g' k0 e0 a1 sub ka1)
                                        (kindSubst sig c g g' k0 e0 a2 sub ka2)
                                        (coSubst sig (Succ c) (ETerm a1 : g) (ETerm a1' : g') (shiftRArg Zero k0) (shiftE Zero e0) cb sub' db)
                                        (tySubst sig (Succ c) (ETerm a1 : relCtx g) (ETerm a1' : relCtx g') (shiftRArg Zero k0) (shiftE Zero e0) (unreflect u1) subRel' du1)
                                        (tySubst sig (Succ c) (ETerm a1 : relCtx g) (ETerm a1' : relCtx g') (shiftRArg Zero k0) (shiftE Zero e0) (unreflect u2) subRel' du2)
coSubst sig c g g' k0 e0 (CoLet mp ca ce cb) sub (CLet kpi da ka1 ka2 de dv1 dv2 db du1 fr1 li1 du2 fr2 li2) = case coEnds sig g ca da of
    Is2 a1 a2 -> case coEnds sig g ce de of
        Is2 v1 v2 -> case coEnds sig (ETerm a1 : g) cb db of
            Is2 u1 u2 -> case shiftCohEvidence Zero k0 e0 of
                Refl -> case substUnreflect c k0 e0 v1 (hitCanon sig (hitOf sub)) of
                    Refl -> case substUnreflect c k0 e0 v2 (hitCanon sig (hitOf sub)) of
                        Refl -> case substUnreflect (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) u1 (hitCanon sig (hitOf (under sig c g' sub))) of
                            Refl -> case substUnreflect (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) u2 (hitCanon sig (hitOf (under sig c g' sub))) of
                                Refl -> case substLamBody c k0 e0 ca (unreflect u2) of
                                    Refl -> case typeOfD sig (ETerm a1 : relCtx g) (unreflect u1) du1 of
                                        Is r1 -> case typeOfD sig (ETerm a1 : relCtx g) (unreflect u2) du2 of
                                            Is r2 ->
                                                let sub' = under sig c g' sub
                                                    subRel = relSub g g' sub
                                                    subRel' = under sig c (relCtx g') subRel
                                                    a1' = substTy c (cohEvidence k0 e0) a1
                                                 in CLet
                                                        (kindSubst sig c g g' k0 e0 mp sub kpi)
                                                        (coSubst sig c g g' k0 e0 ca sub da)
                                                        (kindSubst sig c g g' k0 e0 a1 sub ka1)
                                                        (kindSubst sig c g g' k0 e0 a2 sub ka2)
                                                        (coSubst sig c g g' k0 e0 ce sub de)
                                                        (tySubst sig c (relCtx g) (relCtx g') k0 e0 (unreflect v1) subRel dv1)
                                                        (tySubst sig c (relCtx g) (relCtx g') k0 e0 (unreflect v2) subRel dv2)
                                                        (coSubst sig (Succ c) (ETerm a1 : g) (ETerm a1' : g') (shiftRArg Zero k0) (shiftE Zero e0) cb sub' db)
                                                        (tySubst sig (Succ c) (ETerm a1 : relCtx g) (ETerm a1' : relCtx g') (shiftRArg Zero k0) (shiftE Zero e0) (unreflect u1) subRel' du1)
                                                        (freshSubstTy (Succ c) r1 ltZeroSucc (freshShiftedRepl (cohEvidence k0 e0)) fr1)
                                                        (letIndexSubst c (cohEvidence k0 e0) mp (unreflect u1) li1)
                                                        (tySubst sig (Succ c) (ETerm a1 : relCtx g) (ETerm a1' : relCtx g') (shiftRArg Zero k0) (shiftE Zero e0) (unreflect u2) subRel' du2)
                                                        (freshSubstTy (Succ c) r2 ltZeroSucc (freshShiftedRepl (cohEvidence k0 e0)) fr2)
                                                        (letIndexSubst c (cohEvidence k0 e0) mp (unreflect u2) li2)
coSubst sig c g g' k0 e0 (CoAbsurd dr c1 c2) sub (CAbsurd ddr kr1 kr2 dc1 ap1 dc2 ap2) = case coEnds sig g dr ddr of
    Is2 r1 r2 ->
        CAbsurd
            (coSubst sig c g g' k0 e0 dr sub ddr)
            (runtimeSubst sig c g g' k0 e0 r1 sub kr1)
            (runtimeSubst sig c g g' k0 e0 r2 sub kr2)
            (coSubst sig c (relCtx g) (relCtx g') k0 e0 c1 (relSub g g' sub) dc1)
            (apartSubst @c @(cohEvidence k0 e0) ap1)
            (coSubst sig c (relCtx g) (relCtx g') k0 e0 c2 (relSub g g' sub) dc2)
            (apartSubst @c @(cohEvidence k0 e0) ap2)
coSubst sig c g g' k0 e0 (CoTypeHead _ cr) sub (CTypeHead dr kr1 kr2) = case coEnds sig g cr dr of
    Is2 r1 r2 -> CTypeHead (coSubst sig c g g' k0 e0 cr sub dr) (kindSubst sig c g g' k0 e0 r1 sub kr1) (kindSubst sig c g g' k0 e0 r2 sub kr2)
coSubst sig c g g' k0 e0 (CoTypeHeadRep co) sub (CTypeHeadRep d) = CTypeHeadRep (coSubst sig c g g' k0 e0 co sub d)
coSubst sig c g g' k0 e0 (CoRepBoxed cl) sub (CRepBoxed dl kl1 kl2) = case coEnds sig g cl dl of
    Is2 l1 l2 -> CRepBoxed (coSubst sig c g g' k0 e0 cl sub dl) (kindSubst sig c g g' k0 e0 l1 sub kl1) (kindSubst sig c g g' k0 e0 l2 sub kl2)
coSubst sig c g g' k0 e0 (CoRepBoxedLev co) sub (CRepBoxedLev d) = CRepBoxedLev (coSubst sig c g g' k0 e0 co sub d)
coSubst sig c g g' k0 e0 (CoRepTuple cs) sub (CRepTuple dcs krs1 krs2) = case coEndsArgs sig g cs dcs of
    Is2 rs1 rs2 -> CRepTuple (coArgsSubst sig c g g' k0 e0 cs sub dcs) (krepTysSubst sig c g g' k0 e0 rs1 sub krs1) (krepTysSubst sig c g g' k0 e0 rs2 sub krs2)
coSubst sig c g g' k0 e0 (CoRepTupleNth _ co) sub (CRepTupleNth d l1 l2) =
    CRepTupleNth (coSubst sig c g g' k0 e0 co sub d) (lookupSubstTy @c @(cohEvidence k0 e0) l1) (lookupSubstTy @c @(cohEvidence k0 e0) l2)
coSubst sig c g g' k0 e0 (CoRepSum cs) sub (CRepSum dcs krs1 krs2) = case coEndsArgs sig g cs dcs of
    Is2 rs1 rs2 -> CRepSum (coArgsSubst sig c g g' k0 e0 cs sub dcs) (krepTysSubst sig c g g' k0 e0 rs1 sub krs1) (krepTysSubst sig c g g' k0 e0 rs2 sub krs2)
coSubst sig c g g' k0 e0 (CoRepSumNth _ co) sub (CRepSumNth d l1 l2) =
    CRepSumNth (coSubst sig c g g' k0 e0 co sub d) (lookupSubstTy @c @(cohEvidence k0 e0) l1) (lookupSubstTy @c @(cohEvidence k0 e0) l2)
coSubst sig c g g' k0 e0 (CoStatePrim cs) sub (CStatePrim ds ks1 ks2) = case coEnds sig g cs ds of
    Is2 s1 s2 -> CStatePrim (coSubst sig c g g' k0 e0 cs sub ds) (kindSubst sig c g g' k0 e0 s1 sub ks1) (kindSubst sig c g g' k0 e0 s2 sub ks2)
coSubst sig c g g' k0 e0 (CoStatePrimDom co) sub (CStatePrimDom d) = CStatePrimDom (coSubst sig c g g' k0 e0 co sub d)
coSubst sig c g g' k0 e0 (CoUTuple crs cts) sub (CUTuple dcrs dcts ku1 ku2) = case coEndsArgs sig g crs dcrs of
    Is2 rs1 rs2 -> case coEndsArgs sig g cts dcts of
        Is2 ts1 ts2 ->
            CUTuple
                (coArgsSubst sig c g g' k0 e0 crs sub dcrs)
                (coArgsSubst sig c g g' k0 e0 cts sub dcts)
                (kutupleTysSubst sig c g g' k0 e0 rs1 ts1 sub ku1)
                (kutupleTysSubst sig c g g' k0 e0 rs2 ts2 sub ku2)
coSubst sig c g g' k0 e0 (CoUTupleRepNth _ co) sub (CUTupleRepNth d l1 l2) =
    CUTupleRepNth (coSubst sig c g g' k0 e0 co sub d) (lookupSubstTy @c @(cohEvidence k0 e0) l1) (lookupSubstTy @c @(cohEvidence k0 e0) l2)
coSubst sig c g g' k0 e0 (CoUTupleElemNth _ co) sub (CUTupleElemNth d l1 l2) =
    CUTupleElemNth (coSubst sig c g g' k0 e0 co sub d) (lookupSubstTy @c @(cohEvidence k0 e0) l1) (lookupSubstTy @c @(cohEvidence k0 e0) l2)
coSubst sig c g g' k0 e0 (CoUSum crs cts) sub (CUSum dcrs dcts ku1 ku2) = case coEndsArgs sig g crs dcrs of
    Is2 rs1 rs2 -> case coEndsArgs sig g cts dcts of
        Is2 ts1 ts2 ->
            CUSum
                (coArgsSubst sig c g g' k0 e0 crs sub dcrs)
                (coArgsSubst sig c g g' k0 e0 cts sub dcts)
                (kutupleTysSubst sig c g g' k0 e0 rs1 ts1 sub ku1)
                (kutupleTysSubst sig c g g' k0 e0 rs2 ts2 sub ku2)
coSubst sig c g g' k0 e0 (CoUSumRepNth _ co) sub (CUSumRepNth d l1 l2) =
    CUSumRepNth (coSubst sig c g g' k0 e0 co sub d) (lookupSubstTy @c @(cohEvidence k0 e0) l1) (lookupSubstTy @c @(cohEvidence k0 e0) l2)
coSubst sig c g g' k0 e0 (CoUSumElemNth _ co) sub (CUSumElemNth d l1 l2) =
    CUSumElemNth (coSubst sig c g g' k0 e0 co sub d) (lookupSubstTy @c @(cohEvidence k0 e0) l1) (lookupSubstTy @c @(cohEvidence k0 e0) l2)
coSubst sig c g g' k0 e0 (CoSizeUp co) sub (CSizeUp d ki1 ki2) = case coEnds sig g co d of
    Is2 i1 i2 -> CSizeUp (coSubst sig c g g' k0 e0 co sub d) (kindSubst sig c g g' k0 e0 i1 sub ki1) (kindSubst sig c g g' k0 e0 i2 sub ki2)
coSubst sig c g g' k0 e0 (CoSizeUpDom co) sub (CSizeUpDom d) = CSizeUpDom (coSubst sig c g g' k0 e0 co sub d)
coSubst sig c g g' k0 e0 (CoSizeMax c1 c2) sub (CSizeMax d1 d2 ki1 ki2 kj1 kj2) = case coEnds sig g c1 d1 of
    Is2 i1 i2 -> case coEnds sig g c2 d2 of
        Is2 j1 j2 ->
            CSizeMax
                (coSubst sig c g g' k0 e0 c1 sub d1)
                (coSubst sig c g g' k0 e0 c2 sub d2)
                (kindSubst sig c g g' k0 e0 i1 sub ki1)
                (kindSubst sig c g g' k0 e0 i2 sub ki2)
                (kindSubst sig c g g' k0 e0 j1 sub kj1)
                (kindSubst sig c g g' k0 e0 j2 sub kj2)
coSubst sig c g g' k0 e0 (CoSizeFin co) sub (CSizeFin d ki1 ki2) = case coEnds sig g co d of
    Is2 i1 i2 -> CSizeFin (coSubst sig c g g' k0 e0 co sub d) (kindSubst sig c g g' k0 e0 i1 sub ki1) (kindSubst sig c g g' k0 e0 i2 sub ki2)
coSubst sig c g g' k0 e0 (CoSizeFinDom co) sub (CSizeFinDom d) = CSizeFinDom (coSubst sig c g g' k0 e0 co sub d)
coSubst sig c g g' k0 e0 (CoSizeLt s c1 c2) sub (CSizeLt d1 d2 ki1 ki2 kj1 kj2) = case substSizeSortKind c (cohEvidence k0 e0) s of
    Refl -> case coEnds sig g c1 d1 of
        Is2 i1 i2 -> case coEnds sig g c2 d2 of
            Is2 j1 j2 ->
                CSizeLt
                    (coSubst sig c g g' k0 e0 c1 sub d1)
                    (coSubst sig c g g' k0 e0 c2 sub d2)
                    (kindSubst sig c g g' k0 e0 i1 sub ki1)
                    (kindSubst sig c g g' k0 e0 i2 sub ki2)
                    (kindSubst sig c g g' k0 e0 j1 sub kj1)
                    (kindSubst sig c g g' k0 e0 j2 sub kj2)
coSubst sig c g g' k0 e0 (CoSizeLe s c1 c2) sub (CSizeLe d1 d2 ki1 ki2 kj1 kj2) = case substSizeSortKind c (cohEvidence k0 e0) s of
    Refl -> case coEnds sig g c1 d1 of
        Is2 i1 i2 -> case coEnds sig g c2 d2 of
            Is2 j1 j2 ->
                CSizeLe
                    (coSubst sig c g g' k0 e0 c1 sub d1)
                    (coSubst sig c g g' k0 e0 c2 sub d2)
                    (kindSubst sig c g g' k0 e0 i1 sub ki1)
                    (kindSubst sig c g g' k0 e0 i2 sub ki2)
                    (kindSubst sig c g g' k0 e0 j1 sub kj1)
                    (kindSubst sig c g g' k0 e0 j2 sub kj2)
coSubst sig c g g' k0 e0 (CoSizeOrdL co) sub (CSizeOrdLtL d) = CSizeOrdLtL (coSubst sig c g g' k0 e0 co sub d)
coSubst sig c g g' k0 e0 (CoSizeOrdL co) sub (CSizeOrdLeL d) = CSizeOrdLeL (coSubst sig c g g' k0 e0 co sub d)
coSubst sig c g g' k0 e0 (CoSizeOrdR co) sub (CSizeOrdLtR d) = CSizeOrdLtR (coSubst sig c g g' k0 e0 co sub d)
coSubst sig c g g' k0 e0 (CoSizeOrdR co) sub (CSizeOrdLeR d) = CSizeOrdLeR (coSubst sig c g g' k0 e0 co sub d)
coSubst sig c g g' k0 e0 (CoSizeSub c1 c2) sub (CSizeSub d1 d2 ka1 ka2 kb1 kb2) = case coEnds sig g c1 d1 of
    Is2 a1 a2 -> case coEnds sig g c2 d2 of
        Is2 b1 b2 ->
            CSizeSub
                (coSubst sig c g g' k0 e0 c1 sub d1)
                (coSubst sig c g g' k0 e0 c2 sub d2)
                (kindSubst sig c g g' k0 e0 a1 sub ka1)
                (kindSubst sig c g g' k0 e0 a2 sub ka2)
                (kindSubst sig c g g' k0 e0 b1 sub kb1)
                (kindSubst sig c g g' k0 e0 b2 sub kb2)
coSubst sig c g g' k0 e0 (CoSizeSubL co) sub (CSizeSubL d) = CSizeSubL (coSubst sig c g g' k0 e0 co sub d)
coSubst sig c g g' k0 e0 (CoSizeSubR co) sub (CSizeSubR d) = CSizeSubR (coSubst sig c g g' k0 e0 co sub d)
coSubst sig c g g' k0 e0 (CoDelayed s c1 c2) sub (CDelayed d1 d2 kmf1 kmf2 ki1 ki2 kf1 kf2) = case substSizeSortKind c (cohEvidence k0 e0) s of
    Refl -> case coEnds sig g c1 d1 of
        Is2 i1 i2 -> case coEnds sig g c2 d2 of
            Is2 f1 f2 -> case kindOfD sig g f1 kf1 of
                Is (KFun mf1 _ _) -> case kindOfD sig g f2 kf2 of
                    Is (KFun mf2 _ _) ->
                        CDelayed
                            (coSubst sig c g g' k0 e0 c1 sub d1)
                            (coSubst sig c g g' k0 e0 c2 sub d2)
                            (kindSubst sig c g g' k0 e0 mf1 sub kmf1)
                            (kindSubst sig c g g' k0 e0 mf2 sub kmf2)
                            (kindSubst sig c g g' k0 e0 i1 sub ki1)
                            (kindSubst sig c g g' k0 e0 i2 sub ki2)
                            (kindSubst sig c g g' k0 e0 f1 sub kf1)
                            (kindSubst sig c g g' k0 e0 f2 sub kf2)
coSubst sig c g g' k0 e0 (CoDelayedSize rco) sub (CDelayedSize d) = CDelayedSize (rcoSubst sig c g g' k0 e0 rco sub d)
coSubst sig c g g' k0 e0 (CoDelayedFn rco) sub (CDelayedFn d) = CDelayedFn (rcoSubst sig c g g' k0 e0 rco sub d)
coSubst sig c g g' k0 e0 (CoSizeArr c1 c2) sub (CSizeArr d1 d2 kp1 kp2 kb1 kb2) = case coEnds sig g c1 d1 of
    Is2 p1 p2 -> case coEnds sig g c2 d2 of
        Is2 b1 b2 ->
            CSizeArr
                (coSubst sig c g g' k0 e0 c1 sub d1)
                (coSubst sig c g g' k0 e0 c2 sub d2)
                (kindSubst sig c g g' k0 e0 p1 sub kp1)
                (kindSubst sig c g g' k0 e0 p2 sub kp2)
                (kindSubst sig c g g' k0 e0 b1 sub kb1)
                (kindSubst sig c g g' k0 e0 b2 sub kb2)
coSubst sig c g g' k0 e0 (CoSizeArrDom rco) sub (CSizeArrDom d) = CSizeArrDom (rcoSubst sig c g g' k0 e0 rco sub d)
coSubst sig c g g' k0 e0 (CoSizeArrCod co) sub (CSizeArrCod d) = CSizeArrCod (coSubst sig c g g' k0 e0 co sub d)

-- | 'coSubst' on each coercion of a list.
coArgsSubst ::
    forall h ts1 ts2 m.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (kos :: List Co) ->
    SubstAtM m sig c g g' k0 e0 h ->
    CoArgs sig g kos ts1 ts2 ->
    CoArgs sig g' (substCos c (cohEvidence k0 e0) kos) (substTys c (cohEvidence k0 e0) ts1) (substTys c (cohEvidence k0 e0) ts2)
coArgsSubst _ _ _ _ _ _ [] _ CoArgsNil = CoArgsNil
coArgsSubst sig c g g' k0 e0 (co : kos) sub (CoArgsCons k ks) =
    CoArgsCons (coSubst sig c g g' k0 e0 co sub k) (coArgsSubst sig c g g' k0 e0 kos sub ks)

-- | Substitution for representational coercions.
rcoSubst ::
    forall h t1 t2 m.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (rco :: RCo) ->
    SubstAtM m sig c g g' k0 e0 h ->
    RCoHas sig g rco t1 t2 ->
    RCoHas sig g' (substRCo c (cohEvidence k0 e0) rco) (substTy c (cohEvidence k0 e0) t1) (substTy c (cohEvidence k0 e0) t2)
rcoSubst sig c g g' k0 e0 (RCoPackPush _ _ pkg@(EPack (TExists _ k1 b1) w e) co) sub (RCPackKind v dp kt dc) = case rcoEnds sig g co dc of
    Is2 _ target@(TExists _ k2 b2) ->
        RCPackKind (valueSubst sig c g g' k0 e0 e sub v) (tySubst sig c g g' k0 e0 pkg (toIrrelSub sub) dp) (kindSubst sig c g g' k0 e0 target sub kt) (rcoSubst sig c g g' k0 e0 co sub dc)
rcoSubst sig c g g' k0 e0 (RCoPackPush _ _ pkg@(EPack (TExists _ k1 b1) w e) co) sub (RCPackField v skt dp kt dc) = case rcoEnds sig g co dc of
    Is2 _ target@(TExists _ k2 b2) ->
        let marker = RCoPackPush (TAll ModeP (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll ModeP (TTm (EMatch Unmatchable)) k2 TMatchability) pkg co
            ur = hitCanon sig (hitOf sub)
         in case substWitnessInst c k0 e0 w b1 ur of
                Refl -> case substPackInst c k0 e0 k2 w marker b2 ur of
                    Refl -> RCPackField (valueSubst sig c g g' k0 e0 e sub v) (substSameKindTag c (cohEvidence k0 e0) k1 k2 skt) (tySubst sig c g g' k0 e0 pkg (toIrrelSub sub) dp) (kindSubst sig c g g' k0 e0 target sub kt) (rcoSubst sig c g g' k0 e0 co sub dc)
rcoSubst sig c g g' k0 e0 (RCoReplay _ _ orig cur) sub (RCReplay trk obs dp dq kw tr) = case typeOfD sig g orig dp of
    Is schema@(TExists _ _ b) -> case witnessOfPack cur schema obs of
        Is w ->
            let ur = hitCanon sig (hitOf sub)
             in case substWitnessInst c k0 e0 w b ur of
                    Refl -> case substWitnessInst c k0 e0 (THidden orig) b ur of
                        Refl -> RCReplay (substKindTRK @c @(cohEvidence k0 e0) trk) (witnessSubst sig c g g' k0 e0 cur schema sub obs) (tySubst sig c g g' k0 e0 orig (toIrrelSub sub) dp) (tySubst sig c g g' k0 e0 cur (toIrrelSub sub) dq) (kindSubst sig c g g' k0 e0 w sub kw) (traceSubst sig c g g' k0 e0 orig sub tr)
rcoSubst sig c g g' k0 e0 (RCoRefl t) sub (RCRefl h) = RCRefl (kindSubst sig c g g' k0 e0 t sub h)
rcoSubst sig c g g' k0 e0 (RCoSym r) sub (RCSym d) = RCSym (rcoSubst sig c g g' k0 e0 r sub d)
rcoSubst sig c g g' k0 e0 (RCoTrans r1 r2) sub (RCTrans d1 d2) =
    RCTrans (rcoSubst sig c g g' k0 e0 r1 sub d1) (rcoSubst sig c g g' k0 e0 r2 sub d2)
rcoSubst sig c g g' k0 e0 (RCoSub co) sub (RCSub d) = RCSub (coSubst sig c g g' k0 e0 co sub d)
rcoSubst sig c g g' k0 e0 (RCoRCoArrR rco) sub (RCCoArrRR r) = RCCoArrRR (rcoSubst sig c g g' k0 e0 rco sub r)
rcoSubst sig c g g' k0 e0 (RCoRCoArrL rco) sub (RCCoArrLR r) = RCCoArrLR (rcoSubst sig c g g' k0 e0 rco sub r)
rcoSubst _ c g _ _ _ (RCoVar _) sub (RCVar l) = case lookupSubst g sub l of
    LSMiss th l' -> case thickOf th of
        Refl -> RCVar l'
    LSHit Refl -> case thickEq c of
        Refl -> case hitOf sub of
            HitRep _ k -> k
rcoSubst sig c g g' k0 e0 (RCoNew d ts) sub (RCNew ld ka) = case lookupVal sig ld of
    Is decl -> case decl of
        MkNewDecl ks rep -> case substRevTys c (cohEvidence k0 e0) ts of
            Refl -> case substParamsU c k0 e0 (hitCanon sig (hitOf sub)) (revTys ts) rep of
                Refl -> case substApplyTyArgs c (cohEvidence k0 e0) (TCon d) ts of
                    Refl -> RCNew ld (kargsSubst sig c g g' k0 e0 ts ks [] sub ka)
rcoSubst sig c g g' k0 e0 (RCoArr _ m cpi r1 r2) sub (RCArr km dpi kpi1 kpi2 d1 ka1 ka2 d2 rb1 rb2) = case coEnds sig g cpi dpi of
    Is2 mp1 mp2 -> case rcoEnds sig g r1 d1 of
        Is2 a1 a2 -> case rcoEnds sig g r2 d2 of
            Is2 b1 b2 ->
                RCArr
                    (kindSubst sig c g g' k0 e0 m sub km)
                    (coSubst sig c g g' k0 e0 cpi sub dpi)
                    (kindSubst sig c g g' k0 e0 mp1 sub kpi1)
                    (kindSubst sig c g g' k0 e0 mp2 sub kpi2)
                    (rcoSubst sig c g g' k0 e0 r1 sub d1)
                    (runtimeSubst sig c g g' k0 e0 a1 sub ka1)
                    (runtimeSubst sig c g g' k0 e0 a2 sub ka2)
                    (rcoSubst sig c g g' k0 e0 r2 sub d2)
                    (runtimeSubst sig c g g' k0 e0 b1 sub rb1)
                    (runtimeSubst sig c g g' k0 e0 b2 sub rb2)
rcoSubst sig c g g' k0 e0 (RCoAll _ m k r) sub (RCAll km wk kb1 kb2 d) = case rcoEnds sig (EType k : g) r d of
    Is2 b1 b2 -> case shiftCohEvidence Zero k0 e0 of
        Refl ->
            RCAll
                (kindSubst sig c g g' k0 e0 m sub km)
                (wfKindSubst sig c g g' k0 e0 k sub wk)
                (kindSubst sig (Succ c) (EType k : g) (EType (substKind c (cohEvidence k0 e0) k) : g') (shiftRArg Zero k0) (shiftE Zero e0) b1 (under sig c g' sub) kb1)
                (kindSubst sig (Succ c) (EType k : g) (EType (substKind c (cohEvidence k0 e0) k) : g') (shiftRArg Zero k0) (shiftE Zero e0) b2 (under sig c g' sub) kb2)
                ( rcoSubst
                    sig
                    (Succ c)
                    (EType k : g)
                    (EType (substKind c (cohEvidence k0 e0) k) : g')
                    (shiftRArg Zero k0)
                    (shiftE Zero e0)
                    r
                    (under sig c g' sub)
                    d
                )
rcoSubst sig c g g' k0 e0 (RCoAllD _ cm kco rb) sub (RCAllD skt dm km1 km2 dk wk1 wk2 kb1 kb2 db) = case coEnds sig g cm dm of
    Is2 mf1 mf2 -> case kcoEnds sig g kco dk of
        Is2 k1 k2 -> case rcoEnds sig (EType k1 : g) rb db of
            Is2 b1 b2 -> case shiftCohEvidence Zero k0 e0 of
                Refl -> case substAllDRight c (cohEvidence k0 e0) k1 kco b2 of
                    Refl ->
                        RCAllD
                            (substSameKindTag c (cohEvidence k0 e0) k1 k2 skt)
                            (coSubst sig c g g' k0 e0 cm sub dm)
                            (kindSubst sig c g g' k0 e0 mf1 sub km1)
                            (kindSubst sig c g g' k0 e0 mf2 sub km2)
                            (kcoSubst sig c g g' k0 e0 kco sub dk)
                            (wfKindSubst sig c g g' k0 e0 k1 sub wk1)
                            (wfKindSubst sig c g g' k0 e0 k2 sub wk2)
                            (kindSubst sig (Succ c) (EType k1 : g) (EType (substKind c (cohEvidence k0 e0) k1) : g') (shiftRArg Zero k0) (shiftE Zero e0) b1 (under sig c g' sub) kb1)
                            (kindSubst sig (Succ c) (EType k1 : g) (EType (substKind c (cohEvidence k0 e0) k1) : g') (shiftRArg Zero k0) (shiftE Zero e0) b2 (under sig c g' sub) kb2)
                            (rcoSubst sig (Succ c) (EType k1 : g) (EType (substKind c (cohEvidence k0 e0) k1) : g') (shiftRArg Zero k0) (shiftE Zero e0) rb (under sig c g' sub) db)
rcoSubst sig c g g' k0 e0 (RCoExists _ scoped) sub (RCExists d h1 h2) = case rcoEnds sig g scoped d of
    Is2 (TAll _ _ k1 b1) (TAll _ _ k2 b2) ->
        RCExists
            (rcoSubst sig c g g' k0 e0 scoped sub d)
            (kindSubst sig c g g' k0 e0 (TAll ModeP (TTm (EMatch Unmatchable)) k1 b1) sub h1)
            (kindSubst sig c g g' k0 e0 (TAll ModeP (TTm (EMatch Unmatchable)) k2 b2) sub h2)
rcoSubst sig c g g' k0 e0 (RCoPi tm vl vr mp a r) sub (RCPi origin kpi ka k1 k2 d) = case rcoEnds sig (ERet a : g) r d of
    Is2 b1 b2 -> case substRetFun c (cohEvidence k0 e0) tm vl mp a b1 of
        Refl -> case substRetFun c (cohEvidence k0 e0) tm vr mp a b2 of
            Refl -> case shiftCohEvidence Zero k0 e0 of
                Refl ->
                    RCPi
                        origin
                        (kindSubst sig c g g' k0 e0 mp sub kpi)
                        (kindSubst sig c g g' k0 e0 a sub ka)
                        (kindSubst sig (Succ c) (ERet a : g) (ERet (substTy c (cohEvidence k0 e0) a) : g') (shiftRArg Zero k0) (shiftE Zero e0) b1 (under sig c g' sub) k1)
                        (kindSubst sig (Succ c) (ERet a : g) (ERet (substTy c (cohEvidence k0 e0) a) : g') (shiftRArg Zero k0) (shiftE Zero e0) b2 (under sig c g' sub) k2)
                        (rcoSubst sig (Succ c) (ERet a : g) (ERet (substTy c (cohEvidence k0 e0) a) : g') (shiftRArg Zero k0) (shiftE Zero e0) r (under sig c g' sub) d)
rcoSubst sig c g g' k0 e0 (RCoPiD tm vl vr cpi c1 c2) sub (RCPiD origin dpi kpi1 kpi2 d1 ka1 ka2 k1 k2 d2) = case coEnds sig g cpi dpi of
    Is2 mp1 mp2 -> case coEnds sig g c1 d1 of
        Is2 a1 a2 -> case rcoEnds sig (ERet a1 : g) c2 d2 of
            Is2 b1 b2 -> case substRetFun c (cohEvidence k0 e0) tm vl mp1 a1 b1 of
                Refl -> case substRetFun c (cohEvidence k0 e0) tm vr mp2 a2 (instTm (shiftTy (Succ Zero) b2) (ECast (EVar Zero) (CoSym (shiftCo Zero c1)))) of
                    Refl -> case shiftCohEvidence Zero k0 e0 of
                        Refl -> case substPiDRight c k0 e0 c1 b2 of
                            Refl ->
                                RCPiD
                                    origin
                                    (coSubst sig c g g' k0 e0 cpi sub dpi)
                                    (kindSubst sig c g g' k0 e0 mp1 sub kpi1)
                                    (kindSubst sig c g g' k0 e0 mp2 sub kpi2)
                                    (coSubst sig c g g' k0 e0 c1 sub d1)
                                    (kindSubst sig c g g' k0 e0 a1 sub ka1)
                                    (kindSubst sig c g g' k0 e0 a2 sub ka2)
                                    (kindSubst sig (Succ c) (ERet a1 : g) (ERet (substTy c (cohEvidence k0 e0) a1) : g') (shiftRArg Zero k0) (shiftE Zero e0) b1 (under sig c g' sub) k1)
                                    (kindSubst sig (Succ c) (ERet a1 : g) (ERet (substTy c (cohEvidence k0 e0) a1) : g') (shiftRArg Zero k0) (shiftE Zero e0) b2 (under sig c g' sub) k2)
                                    (rcoSubst sig (Succ c) (ERet a1 : g) (ERet (substTy c (cohEvidence k0 e0) a1) : g') (shiftRArg Zero k0) (shiftE Zero e0) c2 (under sig c g' sub) d2)
rcoSubst sig c g g' k0 e0 (RCoCon d rargs) sub (RCCon rsig lr drs k1 k2) = case rcoArgsEnds sig g rargs drs of
    Is2 ts1 ts2 -> case substApplyTyArgs c (cohEvidence k0 e0) (TCon d) ts1 of
        Refl -> case substApplyTyArgs c (cohEvidence k0 e0) (TCon d) ts2 of
            Refl -> RCCon rsig lr (rcoArgsSubst sig c g g' k0 e0 rargs sub drs) (kindSubst sig c g g' k0 e0 (tConApp d ts1) sub k1) (kindSubst sig c g g' k0 e0 (tConApp d ts2) sub k2)
rcoSubst sig c g g' k0 e0 (RCoApp r co) sub (RCApp dr dc k1 k2) = case rcoEnds sig g r dr of
    Is2 f1 f2 -> case coEnds sig g co dc of
        Is2 a1 a2 ->
            RCApp
                (rcoSubst sig c g g' k0 e0 r sub dr)
                (coSubst sig c g g' k0 e0 co sub dc)
                (kindSubst sig c g g' k0 e0 (TApp f1 a1) sub k1)
                (kindSubst sig c g g' k0 e0 (TApp f2 a2) sub k2)
rcoSubst sig c g g' k0 e0 (RCoFunDom r) sub (RCFunDom v1 v2 d) = case rcoEnds sig g r d of
    Is2 t1 t2 -> RCFunDom (substFunView c (cohEvidence k0 e0) t1 v1) (substFunView c (cohEvidence k0 e0) t2 v2) (rcoSubst sig c g g' k0 e0 r sub d)
rcoSubst sig c g g' k0 e0 (RCoFunInst r e) sub (RCFunInst v1 v2 d de) = case rcoEnds sig g r d of
    Is2 t1 t2 -> case funParts t1 v1 of
        Is2 _ b1 -> case funParts t2 v2 of
            Is2 _ b2 -> case substSubstTy Zero c LEZero (cohEvidence k0 e0) (termRepl (ECastR e (RCoSym (RCoFunDom r)))) b1 of
                Refl -> case substSubstTy Zero c LEZero (cohEvidence k0 e0) (termRepl e) b2 of
                    Refl -> case substCohRepl c k0 e0 (CoRefl unitBody) (ECastR e (RCoSym (RCoFunDom r))) of
                        Refl -> case substCohRepl c k0 e0 (CoRefl unitBody) e of
                            Refl -> RCFunInst (substFunView c (cohEvidence k0 e0) t1 v1) (substFunView c (cohEvidence k0 e0) t2 v2) (rcoSubst sig c g g' k0 e0 r sub d) (tySubst sig c g g' k0 e0 e (toIrrelSub sub) de)
rcoSubst sig c g g' k0 e0 (RCoDom r) sub (RCDom d) = RCDom (rcoSubst sig c g g' k0 e0 r sub d)
rcoSubst sig c g g' k0 e0 (RCoSoloField r) sub (RCSoloField ka kb d) = case rcoEnds sig g r d of
    Is2 (TSolo a) (TSolo b) ->
        RCSoloField (kindSubst sig c g g' k0 e0 a sub ka) (kindSubst sig c g g' k0 e0 b sub kb) (rcoSubst sig c g g' k0 e0 r sub d)
rcoSubst sig c g g' k0 e0 (RCoCod r) sub (RCCod d) = RCCod (rcoSubst sig c g g' k0 e0 r sub d)
rcoSubst sig c g g' k0 e0 (RCoInst r t) sub (RCInst d kt) = case rcoEnds sig g r d of
    Is2 u1 u2 -> case allBody (Is u1) of
        Is b1 -> case allBody (Is u2) of
            Is b2 -> case substSubstTy Zero c LEZero (cohEvidence k0 e0) (typeRepl t) b1 of
                Refl -> case substSubstTy Zero c LEZero (cohEvidence k0 e0) (typeRepl t) b2 of
                    Refl -> case substCohRepl c k0 e0 (CoRefl unitBody) (unreflect t) of
                        Refl -> case substUnreflect c k0 e0 t (hitCanon sig (hitOf sub)) of
                            Refl -> RCInst (rcoSubst sig c g g' k0 e0 r sub d) (kindSubst sig c g g' k0 e0 t sub kt)
rcoSubst sig c g g' k0 e0 (RCoInstK r t) sub (RCInstK d kt) = case rcoEnds sig g r d of
    Is2 u1 u2 -> case allBody (Is u1) of
        Is b1 -> case allBody (Is u2) of
            Is b2 ->
                case substSubstTy Zero c LEZero (cohEvidence k0 e0) (typeRepl (TTm (ECast (unreflect t) (CoSym (CoKindDom (KCoAllDom r)))))) b1 of
                    Refl -> case substSubstTy Zero c LEZero (cohEvidence k0 e0) (typeRepl t) b2 of
                        Refl -> case substCohRepl c k0 e0 (CoRefl unitBody) (unreflect t) of
                            Refl -> case substUnreflect c k0 e0 t (hitCanon sig (hitOf sub)) of
                                Refl -> RCInstK (rcoSubst sig c g g' k0 e0 r sub d) (kindSubst sig c g g' k0 e0 t sub kt)
rcoSubst sig c g g' k0 e0 (RCoInstArr r t) sub (RCInstArr shk d kt) = case rcoEnds sig g r d of
    Is2 u1 u2 -> case allBody (Is u1) of
        Is b1 -> case allBody (Is u2) of
            Is b2 ->
                case substSubstTy Zero c LEZero (cohEvidence k0 e0) (typeRepl (TCast t (KCoSym (KCoAllDom r)))) b1 of
                    Refl -> case substSubstTy Zero c LEZero (cohEvidence k0 e0) (typeRepl t) b2 of
                        Refl -> case substCohRepl c k0 e0 (CoRefl unitBody) (unreflect t) of
                            Refl -> case substUnreflect c k0 e0 t (hitCanon sig (hitOf sub)) of
                                Refl -> RCInstArr (substSameHigherKind @c @(cohEvidence k0 e0) shk) (rcoSubst sig c g g' k0 e0 r sub d) (kindSubst sig c g g' k0 e0 t sub kt)
rcoSubst sig c g g' k0 e0 (RCoPiDom r) sub (RCPiDom d) = RCPiDom (rcoSubst sig c g g' k0 e0 r sub d)
rcoSubst sig c g g' k0 e0 (RCoInstR r e) sub (RCInstR d de) = case rcoEnds sig g r d of
    Is2 u1 u2 -> case piBody (Is u1) of
        Is b1 -> case piBody (Is u2) of
            Is b2 -> case substSubstTy Zero c LEZero (cohEvidence k0 e0) (termRepl (ECastR e (RCoSym (RCoPiDom r)))) b1 of
                Refl -> case substSubstTy Zero c LEZero (cohEvidence k0 e0) (termRepl e) b2 of
                    Refl -> case substCohRepl c k0 e0 (CoRefl unitBody) (ECastR e (RCoSym (RCoPiDom r))) of
                        Refl -> case substCohRepl c k0 e0 (CoRefl unitBody) e of
                            Refl -> RCInstR (rcoSubst sig c g g' k0 e0 r sub d) (tySubst sig c g g' k0 e0 e (toIrrelSub sub) de)
rcoSubst sig c g g' k0 e0 (RCoCoInst r co) sub (RCCoInst d dco) = case rcoEnds sig g r d of
    Is2 u1 u2 -> case coArrBody (Is u1) of
        Is b1 -> case coArrBody (Is u2) of
            Is b2 -> case substSubstTy Zero c LEZero (cohEvidence k0 e0) (coerRepl (CoTrans (CoCoArrL r) (CoTrans co (CoSym (CoCoArrR r))))) b1 of
                Refl -> case substSubstTy Zero c LEZero (cohEvidence k0 e0) (coerRepl co) b2 of
                    Refl -> RCCoInst (rcoSubst sig c g g' k0 e0 r sub d) (coSubst sig c g g' k0 e0 co sub dco)
rcoSubst sig c g g' k0 e0 (RCoRCoInst r co) sub (RCCoInstR d dco) = case rcoEnds sig g r d of
    Is2 u1 u2 -> case rcoArrBody (Is u1) of
        Is b1 -> case rcoArrBody (Is u2) of
            Is b2 -> case substSubstTy Zero c LEZero (cohEvidence k0 e0) (repRepl (RCoTrans (RCoRCoArrL r) (RCoTrans co (RCoSym (RCoRCoArrR r))))) b1 of
                Refl -> case substSubstTy Zero c LEZero (cohEvidence k0 e0) (repRepl co) b2 of
                    Refl -> RCCoInstR (rcoSubst sig c g g' k0 e0 r sub d) (rcoSubst sig c g g' k0 e0 co sub dco)
rcoSubst sig c g g' k0 e0 (RCoField j k xs kos es r) sub (RCField d eqSp1 eqSp2 ld lc sl1 sl2 sa ok eq1 eq2) = case rcoEnds sig g r d of
    Is2 u1 u2 -> case isConSpineVal (tConSpine u1) eqSp1 of
        Is2 _ ts1 -> case isConSpineVal (tConSpine u2) eqSp2 of
            Is2 _ ts2 -> case algKinds sig ld of
                Is ks -> case sameLenKindsSubst c (cohEvidence k0 e0) ks ts1 of
                    Refl -> case sameLenKindsSubst c (cohEvidence k0 e0) ks ts2 of
                        Refl -> case slotVal sig ld lc sa of
                            Is2 slots _ -> case substRevTys c (cohEvidence k0 e0) ts1 of
                                Refl -> case substRevTys c (cohEvidence k0 e0) ts2 of
                                    Refl -> case substPushXsOrdR c k0 e0 (hitCanon sig (hitOf sub)) (slotOrder slots) j r xs Zero xs kos es of
                                        Refl -> case substPushKosOrdR c (cohEvidence k0 e0) (slotOrder slots) j r xs Zero kos es kos es of
                                            Refl -> case substPushEsOrdR c (cohEvidence k0 e0) (slotOrder slots) j r xs Zero kos es kos es of
                                                Refl ->
                                                    RCField
                                                        (rcoSubst sig c g g' k0 e0 r sub d)
                                                        (substTConSpine c (cohEvidence k0 e0) u1 eqSp1)
                                                        (substTConSpine c (cohEvidence k0 e0) u2 eqSp2)
                                                        ld
                                                        lc
                                                        sl1
                                                        sl2
                                                        sa
                                                        (slotsOkSubst sig c g g' k0 e0 slots xs kos es (revTys ts1) (toIrrelSub sub) ok)
                                                        (substInstSlotAt c k0 e0 (hitCanon sig (hitOf sub)) slots k (revTys ts1) xs kos es eq1)
                                                        ( substInstSlotAt
                                                            c
                                                            k0
                                                            e0
                                                            (hitCanon sig (hitOf sub))
                                                            slots
                                                            k
                                                            (revTys ts2)
                                                            (pushXsOrdR (slotOrder slots) j r xs Zero xs kos es)
                                                            (pushKosOrdR (slotOrder slots) j r xs Zero kos es kos es)
                                                            (pushEsOrdR (slotOrder slots) j r xs Zero kos es kos es)
                                                            eq2
                                                        )
rcoSubst sig c g g' k0 e0 (RCoSizeArr c1 r2) sub (RCSizeArr d1 d2 kp1 kp2 kb1 kb2) = case coEnds sig g c1 d1 of
    Is2 p1 p2 -> case rcoEnds sig g r2 d2 of
        Is2 b1 b2 ->
            RCSizeArr
                (coSubst sig c g g' k0 e0 c1 sub d1)
                (rcoSubst sig c g g' k0 e0 r2 sub d2)
                (kindSubst sig c g g' k0 e0 p1 sub kp1)
                (kindSubst sig c g g' k0 e0 p2 sub kp2)
                (kindSubst sig c g g' k0 e0 b1 sub kb1)
                (kindSubst sig c g g' k0 e0 b2 sub kb2)
rcoSubst sig c g g' k0 e0 (RCoSizeArrCod r) sub (RCSizeArrCod d) = RCSizeArrCod (rcoSubst sig c g g' k0 e0 r sub d)
rcoSubst sig c g g' k0 e0 (RCoUTuple rs rcos) sub (RCUTuple drcos ku1 ku2) = case rcoListEnds sig g rcos drcos of
    Is2 ts1 ts2 ->
        RCUTuple
            (rcoListSubst sig c g g' k0 e0 rcos sub drcos)
            (kutupleTysSubst sig c g g' k0 e0 rs ts1 sub ku1)
            (kutupleTysSubst sig c g g' k0 e0 rs ts2 sub ku2)
rcoSubst sig c g g' k0 e0 (RCoUTupleElem _ r) sub (RCUTupleElem d l1 l2) =
    RCUTupleElem (rcoSubst sig c g g' k0 e0 r sub d) (lookupSubstTy @c @(cohEvidence k0 e0) l1) (lookupSubstTy @c @(cohEvidence k0 e0) l2)
rcoSubst sig c g g' k0 e0 (RCoUSum rs rcos) sub (RCUSum drcos ku1 ku2) = case rcoListEnds sig g rcos drcos of
    Is2 ts1 ts2 ->
        RCUSum
            (rcoListSubst sig c g g' k0 e0 rcos sub drcos)
            (kutupleTysSubst sig c g g' k0 e0 rs ts1 sub ku1)
            (kutupleTysSubst sig c g g' k0 e0 rs ts2 sub ku2)
rcoSubst sig c g g' k0 e0 (RCoUSumElem _ r) sub (RCUSumElem d l1 l2) =
    RCUSumElem (rcoSubst sig c g g' k0 e0 r sub d) (lookupSubstTy @c @(cohEvidence k0 e0) l1) (lookupSubstTy @c @(cohEvidence k0 e0) l2)

-- | 'rcoSubst' on each element of a representational coercion list.
rcoListSubst ::
    forall h ts1 ts2 m.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (rcos :: List RCo) ->
    SubstAtM m sig c g g' k0 e0 h ->
    RCoList sig g rcos ts1 ts2 ->
    RCoList sig g' (substRCos c (cohEvidence k0 e0) rcos) (substTys c (cohEvidence k0 e0) ts1) (substTys c (cohEvidence k0 e0) ts2)
rcoListSubst _ _ _ _ _ _ [] _ RCoListNil = RCoListNil
rcoListSubst sig c g g' k0 e0 (rco : rcos) sub (RCoListCons d rest) =
    RCoListCons (rcoSubst sig c g g' k0 e0 rco sub d) (rcoListSubst sig c g g' k0 e0 rcos sub rest)

-- | 'rcoSubst' on the role-tagged arguments of 'RCoCon'.
rcoArgsSubst ::
    forall h rs ts1 ts2 m.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (rargs :: List RArg) ->
    SubstAtM m sig c g g' k0 e0 h ->
    RCoArgs sig g rargs rs ts1 ts2 ->
    RCoArgs sig g' (substRArgs c (cohEvidence k0 e0) rargs) rs (substTys c (cohEvidence k0 e0) ts1) (substTys c (cohEvidence k0 e0) ts2)
rcoArgsSubst _ _ _ _ _ _ [] _ RCoArgsNil = RCoArgsNil
rcoArgsSubst sig c g g' k0 e0 (RANom co : rargs) sub (RCoArgsNom d rest) =
    RCoArgsNom (coSubst sig c g g' k0 e0 co sub d) (rcoArgsSubst sig c g g' k0 e0 rargs sub rest)
rcoArgsSubst sig c g g' k0 e0 (RARep r : rargs) sub (RCoArgsRep d rest) =
    RCoArgsRep (rcoSubst sig c g g' k0 e0 r sub d) (rcoArgsSubst sig c g g' k0 e0 rargs sub rest)
rcoArgsSubst sig c g g' k0 e0 (RAPhant _ _ : rargs) sub (RCoArgsPhant rest) =
    RCoArgsPhant (rcoArgsSubst sig c g g' k0 e0 rargs sub rest)

-- | Substitution for directed sub-multiplicity coercions.
subMultSubst ::
    forall h t1 t2 m.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (sc :: SubMultCo) ->
    SubstAtM m sig c g g' k0 e0 h ->
    SubMultHas sig g sc t1 t2 ->
    SubMultHas sig g' (substSubMultCo c (cohEvidence k0 e0) sc) (substTy c (cohEvidence k0 e0) t1) (substTy c (cohEvidence k0 e0) t2)
subMultSubst _ _ _ _ _ _ (SMCoRefl _) _ SMRefl = SMRefl
subMultSubst sig c g g' k0 e0 (SMCoOne _ mf w _ _ a b) sub (SMOne km kw ka kb) =
    SMOne
        (kindSubst sig c g g' k0 e0 mf sub km)
        (kindSubst sig c g g' k0 e0 w sub kw)
        (runtimeSubst sig c g g' k0 e0 a sub ka)
        (runtimeSubst sig c g g' k0 e0 b sub kb)
subMultSubst sig c g g' k0 e0 (SMCoArr _ mf mp _ _ sc1 sc2) sub (SMArr km kpi ka1 ka2 kb1 kb2 d1 d2) = case subMultEnds sig g sc1 d1 of
    Is2 a2 a1 -> case subMultEnds sig g sc2 d2 of
        Is2 b1 b2 ->
            SMArr
                (kindSubst sig c g g' k0 e0 mf sub km)
                (kindSubst sig c g g' k0 e0 mp sub kpi)
                (runtimeSubst sig c g g' k0 e0 a1 sub ka1)
                (runtimeSubst sig c g g' k0 e0 a2 sub ka2)
                (runtimeSubst sig c g g' k0 e0 b1 sub kb1)
                (runtimeSubst sig c g g' k0 e0 b2 sub kb2)
                (subMultSubst sig c g g' k0 e0 sc1 sub d1)
                (subMultSubst sig c g g' k0 e0 sc2 sub d2)
subMultSubst sig c g g' k0 e0 (SMCoAll _ mf k sc) sub (SMAll km wk kb1 kb2 d) = case subMultEnds sig (EType k : g) sc d of
    Is2 b1 b2 -> case shiftCohEvidence Zero k0 e0 of
        Refl ->
            SMAll
                (kindSubst sig c g g' k0 e0 mf sub km)
                (wfKindSubst sig c g g' k0 e0 k sub wk)
                (kindSubst sig (Succ c) (EType k : g) (EType (substKind c (cohEvidence k0 e0) k) : g') (shiftRArg Zero k0) (shiftE Zero e0) b1 (under sig c g' sub) kb1)
                (kindSubst sig (Succ c) (EType k : g) (EType (substKind c (cohEvidence k0 e0) k) : g') (shiftRArg Zero k0) (shiftE Zero e0) b2 (under sig c g' sub) kb2)
                (subMultSubst sig (Succ c) (EType k : g) (EType (substKind c (cohEvidence k0 e0) k) : g') (shiftRArg Zero k0) (shiftE Zero e0) sc (under sig c g' sub) d)
subMultSubst sig c g g' k0 e0 (SMCoPi tm vis mp a sc) sub (SMPi Refl Refl kpi ka kb1 kb2 d) = case subMultEnds sig (ERet a : g) sc d of
    Is2 b1 b2 -> case substRetFun c (cohEvidence k0 e0) tm vis mp a b1 of
        Refl -> case substRetFun c (cohEvidence k0 e0) tm vis mp a b2 of
            Refl -> case shiftCohEvidence Zero k0 e0 of
                Refl ->
                    SMPi
                        Refl
                        Refl
                        (kindSubst sig c g g' k0 e0 mp sub kpi)
                        (kindSubst sig c g g' k0 e0 a sub ka)
                        (kindSubst sig (Succ c) (ERet a : g) (ERet (substTy c (cohEvidence k0 e0) a) : g') (shiftRArg Zero k0) (shiftE Zero e0) b1 (under sig c g' sub) kb1)
                        (kindSubst sig (Succ c) (ERet a : g) (ERet (substTy c (cohEvidence k0 e0) a) : g') (shiftRArg Zero k0) (shiftE Zero e0) b2 (under sig c g' sub) kb2)
                        (subMultSubst sig (Succ c) (ERet a : g) (ERet (substTy c (cohEvidence k0 e0) a) : g') (shiftRArg Zero k0) (shiftE Zero e0) sc (under sig c g' sub) d)
subMultSubst sig c g g' k0 e0 (SMCoTrans c1 c2) sub (SMTrans d1 d2) =
    SMTrans (subMultSubst sig c g g' k0 e0 c1 sub d1) (subMultSubst sig c g g' k0 e0 c2 sub d2)

-- | Substitution for directed zero-bit size ordering evidence.
sizeOrdSubst ::
    forall h p m.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (ev :: SizeOrdEv) ->
    SubstAtM m sig c g g' k0 e0 h ->
    SizeOrdHas sig g ev p ->
    SizeOrdHas sig g' (substSizeOrd c (cohEvidence k0 e0) ev) (substTy c (cohEvidence k0 e0) p)
sizeOrdSubst _ c g _ _ _ (SOrdVar _) sub (SO_Var l) = case lookupSubst g sub l of
    LSMiss th l' -> case thickOf th of
        Refl -> SO_Var l'
    LSHit Refl -> case thickEq c of
        Refl -> case hitOf sub of
            HitSizeOrd _ d -> d
sizeOrdSubst sig c g g' k0 e0 (SOrdCast ev c1 c2) sub (SO_CastLt dev d1 d2 ki2 kj2) =
    case sizeOrdPredOfD sig g ev dev of
        Is (TSizeLt s _ _) -> case coEnds sig g c1 d1 of
            Is2 _ i2 -> case coEnds sig g c2 d2 of
                Is2 _ j2 -> case substSizeSortKind c (cohEvidence k0 e0) s of
                    Refl ->
                        SO_CastLt
                            (sizeOrdSubst sig c g g' k0 e0 ev sub dev)
                            (coSubst sig c g g' k0 e0 c1 sub d1)
                            (coSubst sig c g g' k0 e0 c2 sub d2)
                            (kindSubst sig c g g' k0 e0 i2 sub ki2)
                            (kindSubst sig c g g' k0 e0 j2 sub kj2)
sizeOrdSubst sig c g g' k0 e0 (SOrdCast ev c1 c2) sub (SO_CastLe dev d1 d2 ki2 kj2) =
    case sizeOrdPredOfD sig g ev dev of
        Is (TSizeLe s _ _) -> case coEnds sig g c1 d1 of
            Is2 _ i2 -> case coEnds sig g c2 d2 of
                Is2 _ j2 -> case substSizeSortKind c (cohEvidence k0 e0) s of
                    Refl ->
                        SO_CastLe
                            (sizeOrdSubst sig c g g' k0 e0 ev sub dev)
                            (coSubst sig c g g' k0 e0 c1 sub d1)
                            (coSubst sig c g g' k0 e0 c2 sub d2)
                            (kindSubst sig c g g' k0 e0 i2 sub ki2)
                            (kindSubst sig c g g' k0 e0 j2 sub kj2)
sizeOrdSubst sig c g g' k0 e0 (SOrdReflLe s i) sub (SO_ReflLe ki) = case substSizeSortKind c (cohEvidence k0 e0) s of
    Refl -> SO_ReflLe (kindSubst sig c g g' k0 e0 i sub ki)
sizeOrdSubst sig c g g' k0 e0 (SOrdZeroLe i) sub (SO_ZeroLe ki) = SO_ZeroLe (kindSubst sig c g g' k0 e0 i sub ki)
sizeOrdSubst sig c g g' k0 e0 (SOrdUpLt i) sub (SO_UpLt ki) = SO_UpLt (kindSubst sig c g g' k0 e0 i sub ki)
sizeOrdSubst sig c g g' k0 e0 (SOrdTransLe _ e1 e2) sub (SO_TransLe d1 d2) =
    SO_TransLe (sizeOrdSubst sig c g g' k0 e0 e1 sub d1) (sizeOrdSubst sig c g g' k0 e0 e2 sub d2)
sizeOrdSubst sig c g g' k0 e0 (SOrdTransLt _ e1 e2) sub (SO_TransLt d1 d2) =
    SO_TransLt (sizeOrdSubst sig c g g' k0 e0 e1 sub d1) (sizeOrdSubst sig c g g' k0 e0 e2 sub d2)
sizeOrdSubst sig c g g' k0 e0 (SOrdTransLtLe _ e1 e2) sub (SO_TransLtLe d1 d2) =
    SO_TransLtLe (sizeOrdSubst sig c g g' k0 e0 e1 sub d1) (sizeOrdSubst sig c g g' k0 e0 e2 sub d2)
sizeOrdSubst sig c g g' k0 e0 (SOrdTransLeLt _ e1 e2) sub (SO_TransLeLt d1 d2) =
    SO_TransLeLt (sizeOrdSubst sig c g g' k0 e0 e1 sub d1) (sizeOrdSubst sig c g g' k0 e0 e2 sub d2)
sizeOrdSubst sig c g g' k0 e0 (SOrdLtToLe e) sub (SO_LtToLe d) = SO_LtToLe (sizeOrdSubst sig c g g' k0 e0 e sub d)
sizeOrdSubst sig c g g' k0 e0 (SOrdUpMonoLe e) sub (SO_UpMonoLe d) = SO_UpMonoLe (sizeOrdSubst sig c g g' k0 e0 e sub d)
sizeOrdSubst sig c g g' k0 e0 (SOrdUpMonoLt e) sub (SO_UpMonoLt d) = SO_UpMonoLt (sizeOrdSubst sig c g g' k0 e0 e sub d)
sizeOrdSubst sig c g g' k0 e0 (SOrdLtUp e) sub (SO_LtUp d) = SO_LtUp (sizeOrdSubst sig c g g' k0 e0 e sub d)
sizeOrdSubst sig c g g' k0 e0 (SOrdUpLe e) sub (SO_UpLe d) = SO_UpLe (sizeOrdSubst sig c g g' k0 e0 e sub d)
sizeOrdSubst sig c g g' k0 e0 (SOrdMaxL i j) sub (SO_MaxL ki kj) =
    SO_MaxL (kindSubst sig c g g' k0 e0 i sub ki) (kindSubst sig c g g' k0 e0 j sub kj)
sizeOrdSubst sig c g g' k0 e0 (SOrdMaxR i j) sub (SO_MaxR ki kj) =
    SO_MaxR (kindSubst sig c g g' k0 e0 i sub ki) (kindSubst sig c g g' k0 e0 j sub kj)
sizeOrdSubst sig c g g' k0 e0 (SOrdMaxLubLe e1 e2) sub (SO_MaxLubLe d1 d2) =
    SO_MaxLubLe (sizeOrdSubst sig c g g' k0 e0 e1 sub d1) (sizeOrdSubst sig c g g' k0 e0 e2 sub d2)
sizeOrdSubst sig c g g' k0 e0 (SOrdMaxLubLt _ e1 e2) sub (SO_MaxLubLt d1 d2) =
    SO_MaxLubLt (sizeOrdSubst sig c g g' k0 e0 e1 sub d1) (sizeOrdSubst sig c g g' k0 e0 e2 sub d2)
sizeOrdSubst sig c g g' k0 e0 (SOrdFinInf i) sub (SO_FinInf ki) = SO_FinInf (kindSubst sig c g g' k0 e0 i sub ki)
sizeOrdSubst sig c g g' k0 e0 (SOrdLeInf x) sub (SO_LeInf kx) = SO_LeInf (kindSubst sig c g g' k0 e0 x sub kx)
sizeOrdSubst sig c g g' k0 e0 (SOrdExtZeroLe x) sub (SO_ExtZeroLe kx) = SO_ExtZeroLe (kindSubst sig c g g' k0 e0 x sub kx)
sizeOrdSubst sig c g g' k0 e0 (SOrdFinMonoLe e) sub (SO_FinMonoLe d) = SO_FinMonoLe (sizeOrdSubst sig c g g' k0 e0 e sub d)
sizeOrdSubst sig c g g' k0 e0 (SOrdFinUnpackLe e) sub (SO_FinUnpackLe d) = SO_FinUnpackLe (sizeOrdSubst sig c g g' k0 e0 e sub d)
sizeOrdSubst sig c g g' k0 e0 (SOrdFinLt e) sub (SO_FinLt d) = SO_FinLt (sizeOrdSubst sig c g g' k0 e0 e sub d)
sizeOrdSubst sig c g g' k0 e0 (SOrdFinUnpackLt e) sub (SO_FinUnpackLt d) = SO_FinUnpackLt (sizeOrdSubst sig c g g' k0 e0 e sub d)
sizeOrdSubst sig c g g' k0 e0 (SOrdExtLtToLe e) sub (SO_ExtLtToLe d) = SO_ExtLtToLe (sizeOrdSubst sig c g g' k0 e0 e sub d)
sizeOrdSubst sig c g g' k0 e0 (SOrdExtUpLe e) sub (SO_ExtUpLe d) = SO_ExtUpLe (sizeOrdSubst sig c g g' k0 e0 e sub d)
sizeOrdSubst sig c g g' k0 e0 (SOrdExtLtToUpLe e) sub (SO_ExtLtToUpLe d) = SO_ExtLtToUpLe (sizeOrdSubst sig c g g' k0 e0 e sub d)
sizeOrdSubst sig c g g' k0 e0 (SOrdExtMaxLubLe e1 e2) sub (SO_ExtMaxLubLe d1 d2) =
    SO_ExtMaxLubLe (sizeOrdSubst sig c g g' k0 e0 e1 sub d1) (sizeOrdSubst sig c g g' k0 e0 e2 sub d2)

-- | Substitution for directed zero-bit size subtyping evidence.
sizeSubSubst ::
    forall h a b m.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (sc :: SizeSubEv) ->
    SubstAtM m sig c g g' k0 e0 h ->
    SizeSubHas sig g sc a b ->
    SizeSubHas sig g' (substSizeSub c (cohEvidence k0 e0) sc) (substTy c (cohEvidence k0 e0) a) (substTy c (cohEvidence k0 e0) b)
sizeSubSubst _ c g _ _ _ (SSubVar _) sub (SSubVarEv l) = case lookupSubst g sub l of
    LSMiss th l' -> case thickOf th of
        Refl -> SSubVarEv l'
    LSHit Refl -> case thickEq c of
        Refl -> case hitOf sub of
            HitSizeSub _ d -> d
sizeSubSubst sig c g g' k0 e0 (SubCast sc co) sub (SSubCast dsc dco ka1 ka2 kb2) =
    case coEnds sig g co dco of
        Is2 (TSizeSub a1 _) (TSizeSub a2 b2) ->
            SSubCast
                (sizeSubSubst sig c g g' k0 e0 sc sub dsc)
                (coSubst sig c g g' k0 e0 co sub dco)
                (kindSubst sig c g g' k0 e0 a1 sub ka1)
                (kindSubst sig c g g' k0 e0 a2 sub ka2)
                (kindSubst sig c g g' k0 e0 b2 sub kb2)
sizeSubSubst sig c g g' k0 e0 (SubRefl a) sub (SSubRefl ka) = SSubRefl (kindSubst sig c g g' k0 e0 a sub ka)
sizeSubSubst sig c g g' k0 e0 (SubTrans s1 s2) sub (SSubTrans d1 d2) =
    SSubTrans (sizeSubSubst sig c g g' k0 e0 s1 sub d1) (sizeSubSubst sig c g g' k0 e0 s2 sub d2)
sizeSubSubst sig c g g' k0 e0 (SubFun _ mf mp s1 s2) sub (SSubFun kmf kmp ka1 ka2 kb1 kb2 d1 d2) =
    case sizeSubEnds sig g s1 d1 of
        Is2 a2 a1 -> case sizeSubEnds sig g s2 d2 of
            Is2 b1 b2 ->
                SSubFun
                    (kindSubst sig c g g' k0 e0 mf sub kmf)
                    (kindSubst sig c g g' k0 e0 mp sub kmp)
                    (kindSubst sig c g g' k0 e0 a1 sub ka1)
                    (kindSubst sig c g g' k0 e0 a2 sub ka2)
                    (kindSubst sig c g g' k0 e0 b1 sub kb1)
                    (kindSubst sig c g g' k0 e0 b2 sub kb2)
                    (sizeSubSubst sig c g g' k0 e0 s1 sub d1)
                    (sizeSubSubst sig c g g' k0 e0 s2 sub d2)
sizeSubSubst sig c g g' k0 e0 (SubDelay s i k f h le pw) sub (SSubDelay kmf1 kmf2 ki kk kf kh dle dpw) =
    let r = cohEvidence k0 e0
        g1 = EType (kVal TSize) : g'
        g2 = ESizeOrd (TSizeLt s (TVar Zero) (shiftTy Zero (substTy c r k))) : g1
     in case kindOfD sig g f kf of
            Is (KFun mf1 _ _) -> case kindOfD sig g h kh of
                Is (KFun mf2 _ _) -> case substSizeSortKind c r s of
                    Refl -> case shiftCohEvidence Zero k0 e0 of
                        Refl -> case shiftCohEvidence Zero (shiftRArg Zero k0) (shiftE Zero e0) of
                            Refl -> case shiftSubstTy Zero c LEZero r k of
                                Refl -> case shiftSubstTy Zero (Succ c) LEZero (shiftRepl Zero r) (shiftTy Zero f) of
                                    Refl -> case shiftSubstTy Zero c LEZero r f of
                                        Refl -> case shiftSubstTy Zero (Succ c) LEZero (shiftRepl Zero r) (shiftTy Zero h) of
                                            Refl -> case shiftSubstTy Zero c LEZero r h of
                                                Refl ->
                                                    SSubDelay
                                                        (kindSubst sig c g g' k0 e0 mf1 sub kmf1)
                                                        (kindSubst sig c g g' k0 e0 mf2 sub kmf2)
                                                        (kindSubst sig c g g' k0 e0 i sub ki)
                                                        (kindSubst sig c g g' k0 e0 k sub kk)
                                                        (kindSubst sig c g g' k0 e0 f sub kf)
                                                        (kindSubst sig c g g' k0 e0 h sub kh)
                                                        (sizeOrdSubst sig c g g' k0 e0 le sub dle)
                                                        ( sizeSubSubst
                                                            sig
                                                            (Succ (Succ c))
                                                            (ESizeOrd (TSizeLt s (TVar Zero) (shiftTy Zero k)) : EType (kVal TSize) : g)
                                                            g2
                                                            (shiftRArg Zero (shiftRArg Zero k0))
                                                            (shiftE Zero (shiftE Zero e0))
                                                            pw
                                                            (under sig (Succ c) g1 (under sig c g' sub))
                                                            dpw
                                                        )
sizeSubSubst sig c g g' k0 e0 (SubCov s d pre post i j ev) sub (SSubCov ld lk sl ka1 ka2 ki kj pc dev) =
    let r = cohEvidence k0 e0
     in case lookupVal sig ld of
            Is (MkDecl ks _) -> case substSizeSortKind c r s of
                Refl -> case lenTysSubst c r pre of
                    Refl -> case lenTysSubst c r post of
                        Refl -> case substAppendTys c r pre (i : post) of
                            Refl -> case substAppendTys c r pre (j : post) of
                                Refl -> case sameLenKindsSubst c r ks (appendTys pre (i : post)) of
                                    Refl -> case substTConApp c r d (appendTys pre (i : post)) of
                                        Refl -> case substTConApp c r d (appendTys pre (j : post)) of
                                            Refl ->
                                                SSubCov
                                                    ld
                                                    lk
                                                    sl
                                                    (kindSubst sig c g g' k0 e0 (tConApp d (appendTys pre (i : post))) sub ka1)
                                                    (kindSubst sig c g g' k0 e0 (tConApp d (appendTys pre (j : post))) sub ka2)
                                                    (kindSubst sig c g g' k0 e0 i sub ki)
                                                    (kindSubst sig c g g' k0 e0 j sub kj)
                                                    pc
                                                    (sizeOrdSubst sig c g g' k0 e0 ev sub dev)
sizeSubSubst sig c g g' k0 e0 (SubContra s d pre post i j ev) sub (SSubContra ld lk sl ka1 ka2 ki kj pc dev) =
    let r = cohEvidence k0 e0
     in case lookupVal sig ld of
            Is (MkCoDecl ks _) -> case substSizeSortKind c r s of
                Refl -> case lenTysSubst c r pre of
                    Refl -> case lenTysSubst c r post of
                        Refl -> case substAppendTys c r pre (i : post) of
                            Refl -> case substAppendTys c r pre (j : post) of
                                Refl -> case sameLenKindsSubst c r ks (appendTys pre (i : post)) of
                                    Refl -> case substTConApp c r d (appendTys pre (i : post)) of
                                        Refl -> case substTConApp c r d (appendTys pre (j : post)) of
                                            Refl ->
                                                SSubContra
                                                    ld
                                                    lk
                                                    sl
                                                    (kindSubst sig c g g' k0 e0 (tConApp d (appendTys pre (i : post))) sub ka1)
                                                    (kindSubst sig c g g' k0 e0 (tConApp d (appendTys pre (j : post))) sub ka2)
                                                    (kindSubst sig c g g' k0 e0 i sub ki)
                                                    (kindSubst sig c g g' k0 e0 j sub kj)
                                                    pc
                                                    (sizeOrdSubst sig c g g' k0 e0 ev sub dev)

-- | Substitution preserves 'allFreshPlan'.
substAllFreshPlan :: foreach (c :: Nat) (s :: Repl) (slots :: List Slot) -> substCloseCoSlots c s (allFreshPlan slots) :~: allFreshPlan slots
substAllFreshPlan _ _ [] = Refl
substAllFreshPlan c s (_ : ss) = case substAllFreshPlan c s ss of Refl -> Refl

closeCoSlotsOkSubstEqB ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (k :: Nat) (pre :: List Ty) (post :: List Ty) (f :: Ty) (tgt :: CloseCoTarget) ->
    substParamsD Zero (dummyArgs k (tyArgs (revTys (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post))))) f :~: closeCoBodyTy tgt ->
    substParamsD Zero (dummyArgs k (tyArgs (revTys (appendTys (shiftTys Zero (substTys c (cohEvidence k0 e0) pre)) (TSizeFin (TVar Zero) : shiftTys Zero (substTys c (cohEvidence k0 e0) post)))))) f
        :~: closeCoBodyTy (substCloseCoTarget c (cohEvidence k0 e0) tgt)
closeCoSlotsOkSubstEqB c k0 e0 ur k pre post f tgt eq =
    let s = cohEvidence k0 e0
        env = dummyArgs k (tyArgs (revTys (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post))))
     in case shiftCohEvidence Zero k0 e0 of
            Refl -> case substParamsDUTy Zero (Succ c) (shiftRArg Zero k0) (shiftE Zero e0) (shiftUR Zero e0 ur) env f of
                Refl -> case substDummyArgs (Succ c) (shiftRepl Zero s) k (tyArgs (revTys (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post)))) of
                    Refl -> case substTyArgs (Succ c) (shiftRepl Zero s) (revTys (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post))) of
                        Refl -> case substRevTys (Succ c) (shiftRepl Zero s) (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post)) of
                            Refl -> case substAppendTys (Succ c) (shiftRepl Zero s) (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post) of
                                Refl -> case shiftSubstTys Zero c LEZero s pre of
                                    Refl -> case shiftSubstTys Zero c LEZero s post of
                                        Refl -> case substCloseCoBodyTy c s tgt of
                                            Refl -> case eq of Refl -> Refl

closeCoSlotsOkSubstEqI ::
    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) ->
    unreflect (reflect e0) :~: e0 ->
    foreach (k :: Nat) (pre :: List Ty) (post :: List Ty) (f :: Ty) (tgt :: CloseCoTarget) ->
    substParamsD Zero (dummyArgs k (tyArgs (revTys (appendTys pre (TSizeInfty : post))))) f :~: closeCoInftyTy tgt ->
    substParamsD Zero (dummyArgs k (tyArgs (revTys (appendTys (substTys c (cohEvidence k0 e0) pre) (TSizeInfty : substTys c (cohEvidence k0 e0) post))))) f
        :~: closeCoInftyTy (substCloseCoTarget c (cohEvidence k0 e0) tgt)
closeCoSlotsOkSubstEqI c k0 e0 ur k pre post f tgt eq =
    let s = cohEvidence k0 e0
        env = dummyArgs k (tyArgs (revTys (appendTys pre (TSizeInfty : post))))
     in case substParamsDUTy Zero c k0 e0 ur env f of
            Refl -> case substDummyArgs c s k (tyArgs (revTys (appendTys pre (TSizeInfty : post)))) of
                Refl -> case substTyArgs c s (revTys (appendTys pre (TSizeInfty : post))) of
                    Refl -> case substRevTys c s (appendTys pre (TSizeInfty : post)) of
                        Refl -> case substAppendTys c s pre (TSizeInfty : post) of
                            Refl -> case substCloseCoInftyTy c s tgt of
                                Refl -> case eq of Refl -> Refl

-- | Coherent substitution for 'CloseCoSlotsOk'.
closeCoSlotsOkSubst ::
    forall h m x.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (k :: Nat) (pre :: List Ty) (post :: List Ty) (slots :: List Slot) (plan :: List CloseCoSlot) ->
    SubstAtM m sig c g g' k0 e0 h ->
    CloseCoSlotsOk sig g k x pre post slots plan ->
    CloseCoSlotsOk sig g' k x (substTys c (cohEvidence k0 e0) pre) (substTys c (cohEvidence k0 e0) post) slots (substCloseCoSlots c (cohEvidence k0 e0) plan)
closeCoSlotsOkSubst _ _ _ _ _ _ _ _ _ [] [] _ CCSNil = CCSNil
closeCoSlotsOkSubst sig c g g' k0 e0 k pre post (SPrimField _ : slots) (CCSlotFresh : plan) sub (CCSPrim rest) =
    CCSPrim (closeCoSlotsOkSubst sig c g g' k0 e0 k pre post slots plan sub rest)
closeCoSlotsOkSubst sig c g g' k0 e0 k pre post (SField _ _ : slots) (CCSlotFresh : plan) sub (CCSFieldFresh fbmp fbf frmp frf rest) =
    CCSFieldFresh fbmp fbf frmp frf (closeCoSlotsOkSubst sig c g g' k0 e0 (Succ k) pre post slots plan sub rest)
closeCoSlotsOkSubst sig c g g' k0 e0 k pre post (SField _ f : slots) (CCSlotClose tgt : plan) sub (CCSFieldClose fbmp fbf frmp okTgt eqB eqI rest) =
    let ur = hitCanon sig (hitOf sub)
     in case closeCoSlotsOkSubstEqB c k0 e0 ur k pre post f tgt eqB of
            Refl -> case closeCoSlotsOkSubstEqI c k0 e0 ur k pre post f tgt eqI of
                Refl ->
                    CCSFieldClose
                        fbmp
                        fbf
                        frmp
                        (closeCoTargetOkSubst sig c g g' k0 e0 tgt sub okTgt)
                        Refl
                        Refl
                        (closeCoSlotsOkSubst sig c g g' k0 e0 (Succ k) pre post slots plan sub rest)

-- | Coherent substitution for 'CloseCoConsOk'.
closeCoConsOkSubst ::
    forall h m x.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (pre :: List Ty) (post :: List Ty) (cs :: List Con) (plans :: List (List CloseCoSlot)) ->
    SubstAtM m sig c g g' k0 e0 h ->
    CloseCoConsOk sig g x pre post cs plans ->
    CloseCoConsOk sig g' x (substTys c (cohEvidence k0 e0) pre) (substTys c (cohEvidence k0 e0) post) cs (substCloseCoPlans c (cohEvidence k0 e0) plans)
closeCoConsOkSubst _ _ _ _ _ _ _ _ [] [] _ CCCNil = CCCNil
closeCoConsOkSubst sig c g g' k0 e0 pre post (MkCon slots : cs) (_ : plans) sub (CCCConsFresh fs rest) =
    case substAllFreshPlan c (cohEvidence k0 e0) slots of
        Refl -> CCCConsFresh fs (closeCoConsOkSubst sig c g g' k0 e0 pre post cs plans sub rest)
closeCoConsOkSubst sig c g g' k0 e0 pre post (MkCon slots : cs) (plan : plans) sub (CCCConsFields ok rest) =
    CCCConsFields (closeCoSlotsOkSubst sig c g g' k0 e0 Zero pre post slots plan sub ok) (closeCoConsOkSubst sig c g g' k0 e0 pre post cs plans sub rest)

-- | Coherent substitution for 'CloseCoTargetOk'.
closeCoTargetOkSubst ::
    forall h m.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (tgt :: CloseCoTarget) ->
    SubstAtM m sig c g g' k0 e0 h ->
    CloseCoTargetOk sig g tgt ->
    CloseCoTargetOk sig g' (substCloseCoTarget c (cohEvidence k0 e0) tgt)
closeCoTargetOkSubst sig c g g' k0 e0 (CCTCon d pre post plans) sub (CCTOkCon ld lk sl kInf kFin csOk) =
    let s = cohEvidence k0 e0
     in case lookupVal sig ld of
            Is (MkCoDecl ks cs) -> case shiftCohEvidence Zero k0 e0 of
                Refl -> case lenTysSubst c s pre of
                    Refl -> case lenTysSubst c s post of
                        Refl -> case substAppendTys c s pre (TSizeInfty : post) of
                            Refl -> case sameLenKindsSubst c s ks (appendTys pre (TSizeInfty : post)) of
                                Refl -> case substTConApp c s d (appendTys pre (TSizeInfty : post)) of
                                    Refl -> case substAppendTys (Succ c) (shiftRepl Zero s) (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post) of
                                        Refl -> case shiftSubstTys Zero c LEZero s pre of
                                            Refl -> case shiftSubstTys Zero c LEZero s post of
                                                Refl -> case substTConApp (Succ c) (shiftRepl Zero s) d (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post)) of
                                                    Refl ->
                                                        CCTOkCon
                                                            ld
                                                            lk
                                                            sl
                                                            (kindSubst sig c g g' k0 e0 (tConApp d (appendTys pre (TSizeInfty : post))) sub kInf)
                                                            ( kindSubst
                                                                sig
                                                                (Succ c)
                                                                (EType (kVal TSize) : g)
                                                                (EType (kVal TSize) : g')
                                                                (shiftRArg Zero k0)
                                                                (shiftE Zero e0)
                                                                (tConApp d (appendTys (shiftTys Zero pre) (TSizeFin (TVar Zero) : shiftTys Zero post)))
                                                                (under sig c g' sub)
                                                                kFin
                                                            )
                                                            (closeCoConsOkSubst sig c g g' k0 e0 pre post cs plans sub csOk)
closeCoTargetOkSubst sig c g g' k0 e0 (CCTDelay mf fn) sub (CCTOkDelay kmf kfn) =
    CCTOkDelay (kindSubst sig c g g' k0 e0 mf sub kmf) (kindSubst sig c g g' k0 e0 fn sub kfn)
closeCoTargetOkSubst sig c g g' k0 e0 (CCTArr _ mf mp a tgt) sub (CCTOkArr kmf kmp ka okTgt) =
    CCTOkArr
        (kindSubst sig c g g' k0 e0 mf sub kmf)
        (kindSubst sig c g g' k0 e0 mp sub kmp)
        (kindSubst sig c g g' k0 e0 a sub ka)
        (closeCoTargetOkSubst sig c g g' k0 e0 tgt sub okTgt)

-- | Substitution for typing.
tySubst ::
    forall h r m.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (e :: Expr) ->
    SubstAtM m sig c g g' k0 e0 h ->
    HasTypeM m sig g e r ->
    HasTypeM m sig g' (substE c (cohEvidence k0 e0) e) (substTy c (cohEvidence k0 e0) r)
tySubst _ _ _ _ _ _ (EMatch _) _ TyMatch = TyMatch
tySubst _ _ _ _ _ _ EMultOne _ TyMultOne = TyMultOne
tySubst _ _ _ _ _ _ EMultMany _ TyMultMany = TyMultMany
tySubst sig c g g' k0 e0 (EMultMul p q) sub (TyMultMul dp dq) =
    TyMultMul (tySubst sig c g g' k0 e0 p sub dp) (tySubst sig c g g' k0 e0 q sub dq)
tySubst _ _ _ _ _ _ ESize0 _ TySize0 = TySize0
tySubst sig c g g' k0 e0 (ESizeUp i) sub (TySizeUp di) = TySizeUp (tySubst sig c g g' k0 e0 i sub di)
tySubst sig c g g' k0 e0 (ESizeMax i j) sub (TySizeMax di dj) =
    TySizeMax (tySubst sig c g g' k0 e0 i sub di) (tySubst sig c g g' k0 e0 j sub dj)
tySubst sig c g g' k0 e0 (ESizeFin i) sub (TySizeFin di) = TySizeFin (tySubst sig c g g' k0 e0 i sub di)
tySubst _ _ _ _ _ _ ESizeInfty _ TySizeInfty = TySizeInfty
tySubst _ c g _ _ _ (EVar _) sub (TyVar l) = case lookupSubst g sub l of
    LSMiss th l' -> case thickOf th of
        Refl -> TyVar l'
    LSHit Refl -> case thickEq c of
        Refl -> case hitOf sub of
            HitTerm _ d -> d
tySubst _ c g _ _ _ (EVar _) sub (TyVarR l) = case lookupSubst g sub l of
    LSMiss th l' -> case thickOf th of
        Refl -> TyVarR l'
    LSHit Refl -> case thickEq c of
        Refl -> case hitOf sub of
            HitRet _ d -> d
tySubst _ c g _ _ _ (EVar _) sub (TyVarTR l) = case lookupSubst g sub l of
    LSMiss th l' -> case thickOf th of
        Refl -> TyVarTR l'
    LSHit Refl -> case thickEq c of
        Refl -> case hitOf sub of
            HitTypeR _ _ d -> d
tySubst _ _ _ _ _ _ (ELit _) _ TyLit = TyLit
tySubst sig c g g' k0 e0 (ELam _ mp a body) sub (TyLam kpi cr ka db fr kb) = case typeOfD sig (ETerm a : g) body db of
    Is b -> case substSubstTy Zero c LEZero (cohEvidence k0 e0) (coerRepl (CoRefl unitBody)) b of
        Refl -> case shiftCohEvidence Zero k0 e0 of
            Refl ->
                TyLam
                    (kindSubst sig c g g' k0 e0 mp sub kpi)
                    (isConcreteRepSubst @c @(cohEvidence k0 e0) cr)
                    (kindSubst sig c g g' k0 e0 a sub ka)
                    ( tySubst
                        sig
                        (Succ c)
                        (ETerm a : g)
                        (ETerm (substTy c (cohEvidence k0 e0) a) : g')
                        (shiftRArg Zero k0)
                        (shiftE Zero e0)
                        body
                        (under sig c g' sub)
                        db
                    )
                    (freshSubstTy (Succ c) b ltZeroSucc (freshShiftedRepl (cohEvidence k0 e0)) fr)
                    (runtimeSubst sig c g g' k0 e0 (lowerTy b) sub kb)
tySubst sig c g g' k0 e0 (ELamR tm vis mp a body) sub (TyLamR kpi ka kb db) = case typeOfD sig (ERet a : g) body db of
    Is b -> case substRetFun c (cohEvidence k0 e0) tm vis mp a b of
        Refl -> case shiftCohEvidence Zero k0 e0 of
            Refl ->
                TyLamR
                    (kindSubst sig c g g' k0 e0 mp sub kpi)
                    (kindSubst sig c g g' k0 e0 a sub ka)
                    ( kindSubst
                        sig
                        (Succ c)
                        (ERet a : g)
                        (ERet (substTy c (cohEvidence k0 e0) a) : g')
                        (shiftRArg Zero k0)
                        (shiftE Zero e0)
                        b
                        (under sig c g' sub)
                        kb
                    )
                    ( tySubst
                        sig
                        (Succ c)
                        (ERet a : g)
                        (ERet (substTy c (cohEvidence k0 e0) a) : g')
                        (shiftRArg Zero k0)
                        (shiftE Zero e0)
                        body
                        (under sig c g' sub)
                        db
                    )
tySubst sig c g g' k0 e0 (EApp f e) sub (TyApp df de) =
    TyApp (tySubst sig c g g' k0 e0 f sub df) (tySubst sig c g g' k0 e0 e sub de)
tySubst sig c g g' k0 e0 (EApp f e) sub (TyAppR df de) = case piBody (typeOfD sig g f df) of
    Is b -> case substSubstTy Zero c LEZero (cohEvidence k0 e0) (termRepl e) b of
        Refl -> case substReflect c k0 e0 e of
            Refl -> TyAppR (tySubst sig c g g' k0 e0 f sub df) (tySubst sig c g g' k0 e0 e sub de)
tySubst sig c g g' k0 e0 (ETLam _ k body) sub (TyTLam wk kb db) = case typeOfD sig (EType k : g) body db of
    Is b -> case shiftCohEvidence Zero k0 e0 of
        Refl ->
            TyTLam
                (wfKindSubst sig c g g' k0 e0 k sub wk)
                ( kindSubst
                    sig
                    (Succ c)
                    (EType k : g)
                    (EType (substKind c (cohEvidence k0 e0) k) : g')
                    (shiftRArg Zero k0)
                    (shiftE Zero e0)
                    b
                    (under sig c g' sub)
                    kb
                )
                ( tySubst
                    sig
                    (Succ c)
                    (EType k : g)
                    (EType (substKind c (cohEvidence k0 e0) k) : g')
                    (shiftRArg Zero k0)
                    (shiftE Zero e0)
                    body
                    (under sig c g' sub)
                    db
                )
tySubst sig c g g' k0 e0 (ETApp e t) sub (TyTApp de kt) = case allBody (typeOfD sig g e de) of
    Is b -> case substSubstTy Zero c LEZero (cohEvidence k0 e0) (typeRepl t) b of
        Refl -> case substCohRepl c k0 e0 (CoRefl unitBody) (unreflect t) of
            Refl -> case substUnreflect c k0 e0 t (hitCanon sig (hitOf sub)) of
                Refl -> TyTApp (tySubst sig c g g' k0 e0 e sub de) (kindSubst sig c g g' k0 e0 t sub kt)
tySubst sig c g g' k0 e0 (ECoLam t1 t2 body) sub (TyCoLam wrk1 wrk2 kt1 kt2 kb db) = case kindOfD sig g t1 kt1 of
    Is k1 -> case kindOfD sig g t2 kt2 of
        Is k2 -> case typeOfD sig (ECoer t1 t2 : g) body db of
            Is b -> case shiftCohEvidence Zero k0 e0 of
                Refl ->
                    TyCoLam
                        (wfResultKindSubst sig c g g' k0 e0 k1 sub wrk1)
                        (wfResultKindSubst sig c g g' k0 e0 k2 sub wrk2)
                        (kindSubst sig c g g' k0 e0 t1 sub kt1)
                        (kindSubst sig c g g' k0 e0 t2 sub kt2)
                        ( kindSubst
                            sig
                            (Succ c)
                            (ECoer t1 t2 : g)
                            (ECoer (substTy c (cohEvidence k0 e0) t1) (substTy c (cohEvidence k0 e0) t2) : g')
                            (shiftRArg Zero k0)
                            (shiftE Zero e0)
                            b
                            (under sig c g' sub)
                            kb
                        )
                        ( tySubst
                            sig
                            (Succ c)
                            (ECoer t1 t2 : g)
                            (ECoer (substTy c (cohEvidence k0 e0) t1) (substTy c (cohEvidence k0 e0) t2) : g')
                            (shiftRArg Zero k0)
                            (shiftE Zero e0)
                            body
                            (under sig c g' sub)
                            db
                        )
tySubst sig c g g' k0 e0 (ECoLamR t1 t2 body) sub (TyCoLamR k1 k2 kb db) = case typeOfD sig (ECoerR t1 t2 : g) body db of
    Is b -> case shiftCohEvidence Zero k0 e0 of
        Refl ->
            TyCoLamR
                (kindSubst sig c g g' k0 e0 t1 sub k1)
                (kindSubst sig c g g' k0 e0 t2 sub k2)
                ( kindSubst
                    sig
                    (Succ c)
                    (ECoerR t1 t2 : g)
                    (ECoerR (substTy c (cohEvidence k0 e0) t1) (substTy c (cohEvidence k0 e0) t2) : g')
                    (shiftRArg Zero k0)
                    (shiftE Zero e0)
                    b
                    (under sig c g' sub)
                    kb
                )
                ( tySubst
                    sig
                    (Succ c)
                    (ECoerR t1 t2 : g)
                    (ECoerR (substTy c (cohEvidence k0 e0) t1) (substTy c (cohEvidence k0 e0) t2) : g')
                    (shiftRArg Zero k0)
                    (shiftE Zero e0)
                    body
                    (under sig c g' sub)
                    db
                )
tySubst sig c g g' k0 e0 (EPack schema w e) sub (TyPack ks kw de) = case schema of
    TExists flag k b -> case substSubstTy Zero c LEZero (cohEvidence k0 e0) (typeRepl w) b of
        Refl -> case substCohRepl c k0 e0 (CoRefl unitBody) (unreflect w) of
            Refl -> case substUnreflect c k0 e0 w (hitCanon sig (hitOf sub)) of
                Refl ->
                    TyPack
                        (kindSubst sig c g g' k0 e0 (TExists flag k b) sub ks)
                        (kindSubst sig c g g' k0 e0 w sub kw)
                        (tySubst sig c g g' k0 e0 e sub de)
tySubst sig c g g' k0 e0 (EUnpack mp schema p r body) sub (TyUnpack kpi trk ks dp db) = case schema of
    TExists flag k b -> case shiftCohEvidence Zero k0 e0 of
        Refl -> case shiftCohEvidence Zero (shiftRArg Zero k0) (shiftE Zero e0) of
            Refl -> case shiftSubstTy Zero (Succ c) LEZero (shiftRepl Zero (cohEvidence k0 e0)) (shiftTy Zero r) of
                Refl -> case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) r of
                    Refl ->
                        TyUnpack
                            (kindSubst sig c g g' k0 e0 mp sub kpi)
                            (substKindTRK @c @(cohEvidence k0 e0) trk)
                            (kindSubst sig c g g' k0 e0 schema sub ks)
                            (tySubst sig c g g' k0 e0 p sub dp)
                            ( tySubst
                                sig
                                (Succ (Succ c))
                                (ETerm b : EType k : g)
                                (ETerm (substTy (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) b) : EType (substKind c (cohEvidence k0 e0) k) : g')
                                (shiftRArg Zero (shiftRArg Zero k0))
                                (shiftE Zero (shiftE Zero e0))
                                body
                                (under sig (Succ c) (EType (substKind c (cohEvidence k0 e0) k) : g') (under sig c g' sub))
                                db
                            )
tySubst sig c g g' k0 e0 (EPrivateField schema@(TExists _ k b) orig cur) sub (TyPrivateField trk ks dp dq tr) =
    let ur = hitCanon sig (hitOf sub)
     in case substWitnessInst c k0 e0 (THidden orig) b ur of
            Refl -> TyPrivateField (substKindTRK @c @(cohEvidence k0 e0) trk) (kindSubst sig c g g' k0 e0 schema sub ks) (tySubst sig c g g' k0 e0 orig sub dp) (tySubst sig c g g' k0 e0 cur sub dq) (traceSubst sig c g g' k0 e0 orig sub tr)
tySubst sig c g g' k0 e0 (EObservedField schema@(TExists _ _ b) q z) sub (TyObservedField obs dq dz tr) = case witnessOfPack z schema obs of
    Is w ->
        let ur = hitCanon sig (hitOf sub)
         in case substWitnessInst c k0 e0 w b ur of
                Refl -> TyObservedField (witnessSubst sig c g g' k0 e0 z schema sub obs) (tySubst sig c g g' k0 e0 q sub dq) (tySubst sig c g g' k0 e0 z sub dz) (traceSubst sig c g g' k0 e0 q sub tr)
tySubst sig c g g' k0 e0 (EObservedCase schema@(TExists _ k b) p q r arms) sub (TyObservedCase (Is d) (Is ts) ks dp dq tr l ka kr@(RuntimeType _ krt) da) =
    let s = cohEvidence k0 e0
        g1 = EType (substKind c s k) : g'
        g2 = ETerm (substTy (Succ c) (shiftRepl Zero s) b) : g1
     in case kindOfD sig g r krt of
            Is (KTy KClassSort hr) -> case shiftCohEvidence Zero k0 e0 of
                Refl -> case shiftCohEvidence Zero (shiftRArg Zero k0) (shiftE Zero e0) of
                    Refl -> case shiftSubstTys Zero (Succ c) LEZero (shiftRepl Zero s) ts of
                        Refl -> case shiftSubstTy Zero (Succ c) LEZero (shiftRepl Zero s) (shiftTy Zero hr) of
                            Refl -> case shiftSubstTy Zero c LEZero s hr of
                                Refl -> case shiftSubstTy Zero (Succ c) LEZero (shiftRepl Zero s) (shiftTy Zero r) of
                                    Refl -> case shiftSubstTy Zero c LEZero s r of
                                        Refl -> case substApplyTyArgs (Succ c) (shiftRepl Zero s) (TCon d) ts of
                                            Refl -> case algKinds sig l of
                                                Is kinds -> case algConsVal sig l of
                                                    Is cs ->
                                                        TyObservedCase
                                                            (Is d)
                                                            (Is (substTys (Succ c) (shiftRepl Zero s) ts))
                                                            (kindSubst sig c g g' k0 e0 schema sub ks)
                                                            (tySubst sig c g g' k0 e0 p sub dp)
                                                            (tySubst sig c g g' k0 e0 q sub dq)
                                                            (traceSubst sig c g g' k0 e0 p sub tr)
                                                            l
                                                            (kargsSubst sig (Succ c) (EType k : g) g1 (shiftRArg Zero k0) (shiftE Zero e0) ts kinds [] (under sig c g' sub) ka)
                                                            (runtimeSubst sig c g g' k0 e0 r sub kr)
                                                            (altsSubst sig (Succ (Succ c)) (ETerm b : EType k : g) g2 (shiftRArg Zero (shiftRArg Zero k0)) (shiftE Zero (shiftE Zero e0)) TMultMany arms cs (shiftTys Zero ts) (shiftTy Zero (shiftTy Zero hr)) (shiftTy Zero (shiftTy Zero r)) (under sig (Succ c) g1 (under sig c g' sub)) da)
tySubst sig c g g' k0 e0 (EUnpackNested schema@(TExists _ k1 (TExists _ k2 _)) p r arms) sub (TyUnpackNested (Is d) (Is ts) ks dp l ka kr@(RuntimeType _ krt) da) =
    let g1 = EType (substKind c (cohEvidence k0 e0) k1) : g'
        g2 = EType (substKind (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) k2) : g1
     in case kindOfD sig g r krt of
            Is (KTy KClassSort hr) -> case shiftCohEvidence Zero k0 e0 of
                Refl -> case shiftCohEvidence Zero (shiftRArg Zero k0) (shiftE Zero e0) of
                    Refl -> case shiftSubstTy Zero (Succ c) LEZero (shiftRepl Zero (cohEvidence k0 e0)) (shiftTy Zero hr) of
                        Refl -> case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) hr of
                            Refl -> case shiftSubstTy Zero (Succ c) LEZero (shiftRepl Zero (cohEvidence k0 e0)) (shiftTy Zero r) of
                                Refl -> case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) r of
                                    Refl -> case substApplyTyArgs (Succ (Succ c)) (shiftRepl Zero (shiftRepl Zero (cohEvidence k0 e0))) (TCon d) ts of
                                        Refl -> case algKinds sig l of
                                            Is kinds -> case algConsVal sig l of
                                                Is cs ->
                                                    TyUnpackNested
                                                        (Is d)
                                                        (Is (substTys (Succ (Succ c)) (shiftRepl Zero (shiftRepl Zero (cohEvidence k0 e0))) ts))
                                                        (kindSubst sig c g g' k0 e0 schema sub ks)
                                                        (tySubst sig c g g' k0 e0 p sub dp)
                                                        l
                                                        (kargsSubst sig (Succ (Succ c)) (EType k2 : EType k1 : g) g2 (shiftRArg Zero (shiftRArg Zero k0)) (shiftE Zero (shiftE Zero e0)) ts kinds [] (under sig (Succ c) g1 (under sig c g' sub)) ka)
                                                        (runtimeSubst sig c g g' k0 e0 r sub kr)
                                                        (altsSubst sig (Succ (Succ c)) (EType k2 : EType k1 : g) g2 (shiftRArg Zero (shiftRArg Zero k0)) (shiftE Zero (shiftE Zero e0)) TMultMany arms cs ts (shiftTy Zero (shiftTy Zero hr)) (shiftTy Zero (shiftTy Zero r)) (under sig (Succ c) g1 (under sig c g' sub)) da)
tySubst sig c g g' k0 e0 (EUnpackCase schema@(TExists _ k _) p r arms) sub (TyUnpackCase (Is d) (Is ts) ks dp l ka kr@(RuntimeType _ krt) da) =
    case kindOfD sig g r krt of
        Is (KTy KClassSort hr) -> case shiftCohEvidence Zero k0 e0 of
            Refl -> case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) hr of
                Refl -> case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) r of
                    Refl -> case substApplyTyArgs (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) (TCon d) ts of
                        Refl -> case algKinds sig l of
                            Is kinds -> case algConsVal sig l of
                                Is cs ->
                                    TyUnpackCase
                                        (Is d)
                                        (Is (substTys (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) ts))
                                        (kindSubst sig c g g' k0 e0 schema sub ks)
                                        (tySubst sig c g g' k0 e0 p sub dp)
                                        l
                                        (kargsSubst sig (Succ c) (EType k : g) (EType (substKind c (cohEvidence k0 e0) k) : g') (shiftRArg Zero k0) (shiftE Zero e0) ts kinds [] (under sig c g' sub) ka)
                                        (runtimeSubst sig c g g' k0 e0 r sub kr)
                                        (altsSubst sig (Succ c) (EType k : g) (EType (substKind c (cohEvidence k0 e0) k) : g') (shiftRArg Zero k0) (shiftE Zero e0) TMultMany arms cs ts (shiftTy Zero hr) (shiftTy Zero r) (under sig c g' sub) da)
tySubst sig c g g' k0 e0 (EUnpackPack mp schema w payload body) sub (TyUnpackPack kpi (Is r) dp db) = case schema of
    TExists flag k b -> case shiftCohEvidence Zero k0 e0 of
        Refl -> case shiftCohEvidence Zero (shiftRArg Zero k0) (shiftE Zero e0) of
            Refl -> case shiftSubstTy Zero (Succ c) LEZero (shiftRepl Zero (cohEvidence k0 e0)) (shiftTy Zero r) of
                Refl -> case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) r of
                    Refl ->
                        TyUnpackPack
                            (kindSubst sig c g g' k0 e0 mp sub kpi)
                            (Is (substTy c (cohEvidence k0 e0) r))
                            (tySubst sig c g g' k0 e0 (EPack (TExists flag k b) w payload) sub dp)
                            ( tySubst
                                sig
                                (Succ (Succ c))
                                (ETerm b : EType k : g)
                                (ETerm (substTy (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) b) : EType (substKind c (cohEvidence k0 e0) k) : g')
                                (shiftRArg Zero (shiftRArg Zero k0))
                                (shiftE Zero (shiftE Zero e0))
                                body
                                (under sig (Succ c) (EType (substKind c (cohEvidence k0 e0) k) : g') (under sig c g' sub))
                                db
                            )
tySubst sig c g g' k0 e0 (ECoApp f co) sub (TyCoApp df dco) = case coArrBody (typeOfD sig g f df) of
    Is b -> case substSubstTy Zero c LEZero (cohEvidence k0 e0) (coerRepl co) b of
        Refl -> TyCoApp (tySubst sig c g g' k0 e0 f sub df) (coSubst sig c g g' k0 e0 co sub dco)
tySubst sig c g g' k0 e0 (ECoAppR f co) sub (TyCoAppR df dco) = case rcoArrBody (typeOfD sig g f df) of
    Is b -> case substSubstTy Zero c LEZero (cohEvidence k0 e0) (repRepl co) b of
        Refl -> TyCoAppR (tySubst sig c g g' k0 e0 f sub df) (rcoSubst sig c g g' k0 e0 co sub dco)
tySubst sig c g g' k0 e0 (ECast e co) sub (TyCast de dco kt) = case coEnds sig g co dco of
    Is2 _ t2 ->
        TyCast
            (tySubst sig c g g' k0 e0 e sub de)
            (coSubst sig c g g' k0 e0 co sub dco)
            (runtimeSubst sig c g g' k0 e0 t2 sub kt)
tySubst sig c g g' k0 e0 (ECastR e rco) sub (TyCastR de drco kt) = case rcoEnds sig g rco drco of
    Is2 _ t2 ->
        TyCastR
            (tySubst sig c g g' k0 e0 e sub de)
            (rcoSubst sig c g g' k0 e0 rco sub drco)
            (runtimeSubst sig c g g' k0 e0 t2 sub kt)
tySubst sig c g g' k0 e0 (ESubMult e sc) sub (TySubMult de dsc) =
    TySubMult (tySubst sig c g g' k0 e0 e sub de) (subMultSubst sig c g g' k0 e0 sc sub dsc)
tySubst sig c g g' k0 e0 (ECon d _ ts _ xs kos es) sub (TyCon l lc ka slotsOk) = case algKinds sig l of
    Is ks -> case algConsVal sig l of
        Is cs -> case lookupVal cs lc of
            Is (MkCon slots) -> case substRevTys c (cohEvidence k0 e0) ts of
                Refl -> case substApplyTyArgs c (cohEvidence k0 e0) (TCon d) ts of
                    Refl ->
                        TyCon
                            l
                            lc
                            (kargsSubst sig c g g' k0 e0 ts ks [] sub ka)
                            (slotsOkSubst sig c g g' k0 e0 slots xs kos es (revTys ts) sub slotsOk)
tySubst sig c g g' k0 e0 (ECaseMatch e r m u) sub (TyCaseMatch de kr dm du) = TyCaseMatch (tySubst sig c g g' k0 e0 e sub de) (runtimeSubst sig c g g' k0 e0 r sub kr) (tySubst sig c g g' k0 e0 m sub dm) (tySubst sig c g g' k0 e0 u sub du)
tySubst sig c g g' k0 e0 (ESolo e) sub (TySolo ka de) = case typeOfD sig g e de of
    Is a -> TySolo (kindSubst sig c g g' k0 e0 a sub ka) (tySubst sig c g g' k0 e0 e sub de)
tySubst sig c g g' k0 e0 (ECaseSolo e arm) sub (TyCaseSolo mult de da kr) = case typeOfD sig g arm da of
    Is (TArr _ _ _ _ _ _ r) -> case soloArmMultSubst c (cohEvidence k0 e0) mult of
        Refl -> TyCaseSolo mult (tySubst sig c g g' k0 e0 e sub de) (tySubst sig c g g' k0 e0 arm sub da) (runtimeSubst sig c g g' k0 e0 r sub kr)
tySubst sig c g g' k0 e0 (EIntAdd _ a b) sub (TyIntAdd da db) =
    TyIntAdd (tySubst sig c g g' k0 e0 a sub da) (tySubst sig c g g' k0 e0 b sub db)
tySubst sig c g g' k0 e0 (EPrimOp1 _ _ a) sub (TyPrimOp1 da) =
    TyPrimOp1 (tySubst sig c g g' k0 e0 a sub da)
tySubst sig c g g' k0 e0 (EPrimOp2 _ _ a b) sub (TyPrimOp2 da db) =
    TyPrimOp2 (tySubst sig c g g' k0 e0 a sub da) (tySubst sig c g g' k0 e0 b sub db)
tySubst sig c g g' k0 e0 (EUTuple rs ts es) sub (TyUTuple dues) =
    TyUTuple (utupleExprsSubst sig c g g' k0 e0 rs ts es sub dues)
tySubst sig c g g' k0 e0 (ECaseUTuple e r arm) sub (TyCaseUTuple de ku kr@(RuntimeType _ krt) darm) =
    case typeOfD sig g e de of
        Is (TUnboxedTuple rs ts) -> case kindOfD sig g r krt of
            Is (KTy KClassSort hr) -> case substUTupleAltTy c (cohEvidence k0 e0) rs ts hr r of
                Refl ->
                    TyCaseUTuple
                        (tySubst sig c g g' k0 e0 e sub de)
                        (kutupleTysSubst sig c g g' k0 e0 rs ts sub ku)
                        (runtimeSubst sig c g g' k0 e0 r sub kr)
                        (tySubst sig c g g' k0 e0 arm sub darm)
tySubst sig c g g' k0 e0 (EUSum rs ts _ e) sub (TyUSum ku l de) =
    TyUSum
        (kutupleTysSubst sig c g g' k0 e0 rs ts sub ku)
        (lookupSubstTy @c @(cohEvidence k0 e0) l)
        (tySubst sig c g g' k0 e0 e sub de)
tySubst sig c g g' k0 e0 (ECaseUSum e r arms) sub (TyCaseUSum de ku kr@(RuntimeType _ krt) darms) =
    case typeOfD sig g e de of
        Is (TUnboxedSum rs ts) -> case kindOfD sig g r krt of
            Is (KTy KClassSort hr) ->
                TyCaseUSum
                    (tySubst sig c g g' k0 e0 e sub de)
                    (kutupleTysSubst sig c g g' k0 e0 rs ts sub ku)
                    (runtimeSubst sig c g g' k0 e0 r sub kr)
                    (usumAltsSubst sig c g g' k0 e0 rs ts hr r arms sub darms)
tySubst sig c g g' k0 e0 (ECaseLit e r _ arms def) sub (TyCaseLit de result valid ds df) = case typeOfD sig g e de of
    Is (TPrim p) -> case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) r of
        Refl -> case shiftCohEvidence Zero k0 e0 of
            Refl -> TyCaseLit (tySubst sig c g g' k0 e0 e sub de) (runtimeSubst sig c g g' k0 e0 r sub result) valid (litBranchesSubst sig (Succ c) (ETerm (TPrim p) : g) (ETerm (TPrim p) : g') (shiftRArg Zero k0) (shiftE Zero e0) arms (under sig c g' sub) ds) (tySubst sig (Succ c) (ETerm (TPrim p) : g) (ETerm (TPrim p) : g') (shiftRArg Zero k0) (shiftE Zero e0) def (under sig c g' sub) df)
tySubst sig c g g' k0 e0 (ECase q e r alts) sub (TyCase kq de l@(LookupAlg ld _) ka kr@(RuntimeType _ krt) ok) = case conPartsKArgs ld (typeOfD sig g e de) ka of
    Is2 d ts -> case kindOfD sig g r krt of
        Is (KTy KClassSort hr) -> case algKinds sig l of
            Is ks -> case algConsVal sig l of
                Is cs -> case substApplyTyArgs c (cohEvidence k0 e0) (TCon d) ts of
                    Refl ->
                        TyCase
                            (kindSubst sig c g g' k0 e0 q sub kq)
                            (tySubst sig c g g' k0 e0 e sub de)
                            l
                            (kargsSubst sig c g g' k0 e0 ts ks [] sub ka)
                            (runtimeSubst sig c g g' k0 e0 r sub kr)
                            (altsSubst sig c g g' k0 e0 q alts cs ts hr r sub ok)
tySubst sig c g g' k0 e0 (ECaseR q i e co r alts) sub (TyCaseR kq de ki dco l@(LookupAlg ld _) ka kr ok) = case substReflect c k0 e0 e of
    Refl -> case conPartsKArgs ld (typeOfD sig g e de) ka of
        Is2 d ts -> case algKinds sig l of
            Is ks -> case algConsVal sig l of
                Is cs -> case substApplyTyArgs c (cohEvidence k0 e0) (TCon d) ts of
                    Refl ->
                        TyCaseR
                            (kindSubst sig c g g' k0 e0 q sub kq)
                            (tySubst sig c g g' k0 e0 e sub de)
                            (kindSubst sig c g g' k0 e0 i sub ki)
                            (coSubst sig c g g' k0 e0 co sub dco)
                            l
                            (kargsSubst sig c g g' k0 e0 ts ks [] sub ka)
                            (kindSubst sig c g g' k0 e0 r sub kr)
                            (altsRSubst sig c g g' k0 e0 q alts cs ts i r sub ok)
tySubst sig c g g' k0 e0 (ELet mp a e b) sub (TyLet kpi ka de db fr li) = case typeOfD sig (ETerm a : g) b db of
    Is r -> case substSubstTy Zero c LEZero (cohEvidence k0 e0) (coerRepl (CoRefl unitBody)) r of
        Refl -> case shiftCohEvidence Zero k0 e0 of
            Refl ->
                TyLet
                    (kindSubst sig c g g' k0 e0 mp sub kpi)
                    (kindSubst sig c g g' k0 e0 a sub ka)
                    (tySubst sig c g g' k0 e0 e sub de)
                    ( tySubst
                        sig
                        (Succ c)
                        (ETerm a : g)
                        (ETerm (substTy c (cohEvidence k0 e0) a) : g')
                        (shiftRArg Zero k0)
                        (shiftE Zero e0)
                        b
                        (under sig c g' sub)
                        db
                    )
                    (freshSubstTy (Succ c) r ltZeroSucc (freshShiftedRepl (cohEvidence k0 e0)) fr)
                    (letIndexSubst c (cohEvidence k0 e0) mp b li)
tySubst sig c g g' k0 e0 (EFix a e) sub (TyFix ka de) = case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) a of
    Refl -> case shiftCohEvidence Zero k0 e0 of
        Refl ->
            TyFix
                (kindSubst sig c g g' k0 e0 a sub ka)
                ( tySubst
                    sig
                    (Succ c)
                    (ETerm a : g)
                    (ETerm (substTy c (cohEvidence k0 e0) a) : g')
                    (shiftRArg Zero k0)
                    (shiftE Zero e0)
                    e
                    (under sig c g' sub)
                    de
                )
tySubst sig c g g' k0 e0 (EAbsurd r co) sub (TyAbsurd dco ap kr) =
    TyAbsurd (coSubst sig c g g' k0 e0 co sub dco) (apartSubst @c @(cohEvidence k0 e0) ap) (runtimeSubst sig c g g' k0 e0 r sub kr)
tySubst sig c g g' k0 e0 (ESizeOrdLam p e) sub (TySizeOrdLam isop kp (Is r) kr de) = case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) r of
    Refl -> case shiftCohEvidence Zero k0 e0 of
        Refl ->
            TySizeOrdLam
                (isSizeOrdPredSubst @c @(cohEvidence k0 e0) isop)
                (kindSubst sig c g g' k0 e0 p sub kp)
                (Is (substTy c (cohEvidence k0 e0) r))
                (kindSubst sig c g g' k0 e0 r sub kr)
                ( tySubst
                    sig
                    (Succ c)
                    (ESizeOrd p : g)
                    (ESizeOrd (substTy c (cohEvidence k0 e0) p) : g')
                    (shiftRArg Zero k0)
                    (shiftE Zero e0)
                    e
                    (under sig c g' sub)
                    de
                )
tySubst sig c g g' k0 e0 (ESizeSubLam a b e) sub (TySizeSubLam ka kb (Is r) kr de) = case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) r of
    Refl -> case shiftCohEvidence Zero k0 e0 of
        Refl ->
            TySizeSubLam
                (kindSubst sig c g g' k0 e0 a sub ka)
                (kindSubst sig c g g' k0 e0 b sub kb)
                (Is (substTy c (cohEvidence k0 e0) r))
                (kindSubst sig c g g' k0 e0 r sub kr)
                ( tySubst
                    sig
                    (Succ c)
                    (ESizeSub a b : g)
                    (ESizeSub (substTy c (cohEvidence k0 e0) a) (substTy c (cohEvidence k0 e0) b) : g')
                    (shiftRArg Zero k0)
                    (shiftE Zero e0)
                    e
                    (under sig c g' sub)
                    de
                )
tySubst sig c g g' k0 e0 (ESizeOrdApp f ev) sub (TySizeOrdApp df dev) =
    TySizeOrdApp (tySubst sig c g g' k0 e0 f sub df) (sizeOrdSubst sig c g g' k0 e0 ev sub dev)
tySubst sig c g g' k0 e0 (ESizeSubApp f sc) sub (TySizeSubApp df dsc) =
    TySizeSubApp (tySubst sig c g g' k0 e0 f sub df) (sizeSubSubst sig c g g' k0 e0 sc sub dsc)
tySubst sig c g g' k0 e0 (EDelay s i f body) sub (TyDelay kmf ki kf dbody) = case kindOfD sig g f kf of
    Is (KFun mf _ _) -> case substSizeSortKind c (cohEvidence k0 e0) s of
        Refl -> case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) i of
            Refl -> case shiftSubstTy Zero c LEZero (cohEvidence k0 e0) f of
                Refl -> TyDelay (kindSubst sig c g g' k0 e0 mf sub kmf) (kindSubst sig c g g' k0 e0 i sub ki) (kindSubst sig c g g' k0 e0 f sub kf) (tySubst sig c g g' k0 e0 body sub dbody)
tySubst sig c g g' k0 e0 (EForce j ev d) sub (TyForce dd kj dev) =
    TyForce (tySubst sig c g g' k0 e0 d sub dd) (kindSubst sig c g g' k0 e0 j sub kj) (sizeOrdSubst sig c g g' k0 e0 ev sub dev)
tySubst sig c g g' k0 e0 (ECoerceSize e sc) sub (TyCoerceSize de dsc) =
    TyCoerceSize (tySubst sig c g g' k0 e0 e sub de) (sizeSubSubst sig c g g' k0 e0 sc sub dsc)
tySubst sig c g g' k0 e0 (ECloseCo tgt body) sub (TyCloseCo okTgt dbody) =
    let s = cohEvidence k0 e0
     in case shiftCohEvidence Zero k0 e0 of
            Refl -> case substCloseCoInftyTy c s tgt of
                Refl -> case substCloseCoBodyTy c s tgt of
                    Refl ->
                        TyCloseCo
                            (closeCoTargetOkSubst sig c g g' k0 e0 tgt sub okTgt)
                            ( tySubst
                                sig
                                (Succ c)
                                (EType (kVal TSize) : g)
                                (EType (kVal TSize) : g')
                                (shiftRArg Zero k0)
                                (shiftE Zero e0)
                                body
                                (under sig c g' sub)
                                dbody
                            )
tySubst sig c g g' k0 e0 (ETy t) sub (TyRepIndex iri hk) =
    TyRepIndex (isRepIndexTySubst @c @(cohEvidence k0 e0) iri) (kindSubst sig c g g' k0 e0 t sub hk)
tySubst sig c g g' k0 e0 (ETy (TFam _ args)) sub (TyIdxFamily l ka kr) = case lookupVal sig l of
    Is (MkIdxFamilyDecl ks res _ _) -> case substRevTys c (cohEvidence k0 e0) args of
        Refl -> case substParamsU c k0 e0 (hitCanon sig (hitOf sub)) (revTys args) res of
            Refl -> TyIdxFamily l (kargsSubst sig c g g' k0 e0 args ks [] sub ka) (kindSubst sig c g g' k0 e0 (substParams (revTys args) res) sub kr)

-- | Substitution for unboxed tuple element expressions.
utupleExprsSubst ::
    forall h m.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (rs :: List Ty) (ts :: List Ty) (es :: List Expr) ->
    SubstAtM m sig c g g' k0 e0 h ->
    UTupleExprsOkM m sig g rs ts es ->
    UTupleExprsOkM m sig g' (substTys c (cohEvidence k0 e0) rs) (substTys c (cohEvidence k0 e0) ts) (substEs c (cohEvidence k0 e0) es)
utupleExprsSubst _ _ _ _ _ _ [] [] [] _ UTupleNil = UTupleNil
utupleExprsSubst sig c g g' k0 e0 (r : rs) (t : ts) (e : es) sub (UTupleCons kr kt de rest) =
    UTupleCons
        (kindSubst sig c g g' k0 e0 r sub kr)
        (kindSubst sig c g g' k0 e0 t sub kt)
        (tySubst sig c g g' k0 e0 e sub de)
        (utupleExprsSubst sig c g g' k0 e0 rs ts es sub rest)
utupleExprsSubst _ _ _ _ _ _ [] (_ : _) _ _ du = case du of {}
utupleExprsSubst _ _ _ _ _ _ [] [] (_ : _) _ du = case du of {}
utupleExprsSubst _ _ _ _ _ _ (_ : _) [] _ _ du = case du of {}
utupleExprsSubst _ _ _ _ _ _ (_ : _) (_ : _) [] _ du = case du of {}

-- | Substitution for unboxed sum case alternatives.
usumAltsSubst ::
    forall h m.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (rs :: List Ty) (ts :: List Ty) (hr :: Ty) (r :: Ty) (arms :: List Expr) ->
    SubstAtM m sig c g g' k0 e0 h ->
    USumAltsOkM m sig g rs ts hr r arms ->
    USumAltsOkM m sig g' (substTys c (cohEvidence k0 e0) rs) (substTys c (cohEvidence k0 e0) ts) (substTy c (cohEvidence k0 e0) hr) (substTy c (cohEvidence k0 e0) r) (substEs c (cohEvidence k0 e0) arms)
usumAltsSubst _ _ _ _ _ _ [] [] _ _ [] _ USumAltsNil = USumAltsNil
usumAltsSubst sig c g g' k0 e0 (_ : rs) (_ : ts) hr r (arm : arms) sub (USumAltsCons darm rest) =
    USumAltsCons (tySubst sig c g g' k0 e0 arm sub darm) (usumAltsSubst sig c g g' k0 e0 rs ts hr r arms sub rest)
usumAltsSubst _ _ _ _ _ _ [] (_ : _) _ _ _ _ da = case da of {}
usumAltsSubst _ _ _ _ _ _ [] [] _ _ (_ : _) _ da = case da of {}
usumAltsSubst _ _ _ _ _ _ (_ : _) [] _ _ _ _ da = case da of {}
usumAltsSubst _ _ _ _ _ _ (_ : _) (_ : _) _ _ [] _ da = case da of {}

-- | 'tySubst' on the alternatives of an ordinary match.
altsSubst ::
    forall h m.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) ->
    foreach (q :: Ty) (alts :: List Expr) (cs :: List Con) (ts :: List Ty) (hr :: Ty) (r :: Ty) ->
    SubstAtM m sig c g g' k0 e0 h ->
    AltsOkM m sig g q alts cs ts hr r ->
    AltsOkM m sig g' (substTy c (cohEvidence k0 e0) q) (substEs c (cohEvidence k0 e0) alts) cs (substTys c (cohEvidence k0 e0) ts) (substTy c (cohEvidence k0 e0) hr) (substTy c (cohEvidence k0 e0) r)
altsSubst _ _ _ _ _ _ _ [] _ _ _ _ _ AltsNil = AltsNil
altsSubst sig c g g' k0 e0 q (alt : alts) (MkCon slots : cs) ts hr r sub (AltsCons sm d ds) =
    case slotMultsPis q slots (tyArgs (revTys ts)) sm of
        Is pis -> case substRevTys c (cohEvidence k0 e0) ts of
            Refl -> case substTyArgs c (cohEvidence k0 e0) (revTys ts) of
                Refl -> case substGAltTyH c k0 e0 (hitCanon sig (hitOf sub)) slots pis (revTys ts) hr r of
                    Refl -> AltsCons (substSlotMultsOk c k0 e0 (hitCanon sig (hitOf sub)) q slots (tyArgs (revTys ts)) sm) (tySubst sig c g g' k0 e0 alt sub d) (altsSubst sig c g g' k0 e0 q alts cs ts hr r sub ds)
altsSubst _ _ _ _ _ _ _ (_ : _) [] _ _ _ _ ok = case ok of {}

-- | 'tySubst' on the alternatives of a retained match.
altsRSubst ::
    forall h d j m.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) ->
    foreach (q :: Ty) (alts :: List Expr) (cs :: List Con) (ts :: List Ty) (i :: Ty) (r :: Ty) ->
    SubstAtM m sig c g g' k0 e0 h ->
    AltsROkM m sig g q alts cs ts i d j r ->
    AltsROkM m sig g' (substTy c (cohEvidence k0 e0) q) (substEs c (cohEvidence k0 e0) alts) cs (substTys c (cohEvidence k0 e0) ts) (substTy c (cohEvidence k0 e0) i) d j (substTy c (cohEvidence k0 e0) r)
altsRSubst _ _ _ _ _ _ _ [] [] _ _ _ _ AltsRNil = AltsRNil
altsRSubst sig c g g' k0 e0 q (alt : alts) (MkCon slots : cs) ts i r sub (AltsRCons fo fm d ds) =
    case fieldsMultsVal slots fo of
        Is2 mpis fs -> case fieldMultsPis q mpis (tyArgs (revTys ts)) fm of
            Is pis -> case substRevTys c (cohEvidence k0 e0) ts of
                Refl -> case substTyArgs c (cohEvidence k0 e0) (revTys ts) of
                    Refl -> case substAltTy @d @j c k0 e0 (hitCanon sig (hitOf sub)) pis fs (tyArgs (revTys ts)) i ts r [] of
                        Refl -> AltsRCons fo (substFieldMultsOk c k0 e0 (hitCanon sig (hitOf sub)) q mpis (tyArgs (revTys ts)) fm) (tySubst sig c g g' k0 e0 alt sub d) (altsRSubst sig c g g' k0 e0 q alts cs ts i r sub ds)
altsRSubst sig c g g' k0 e0 q (alt : alts) (MkCon slots : cs) ts i r sub (AltsRConsGadt grs sm d ds) =
    case slotMultsPis q slots (tyArgs (revTys ts)) sm of
        Is pis -> case substRevTys c (cohEvidence k0 e0) ts of
            Refl -> case substTyArgs c (cohEvidence k0 e0) (revTys ts) of
                Refl -> case substGAltRTy @d @j c k0 e0 (hitCanon sig (hitOf sub)) slots pis (revTys ts) i ts (slotOrder slots) r [] [] [] of
                    Refl -> AltsRConsGadt grs (substSlotMultsOk c k0 e0 (hitCanon sig (hitOf sub)) q slots (tyArgs (revTys ts)) sm) (tySubst sig c g g' k0 e0 alt sub d) (altsRSubst sig c g g' k0 e0 q alts cs ts i r sub ds)
altsRSubst _ _ _ _ _ _ _ (_ : _) [] _ _ _ _ ok = case ok of {}
altsRSubst _ _ _ _ _ _ _ [] (_ : _) _ _ _ _ ok = case ok of {}

-- | Substitution on the arguments of a construction.
slotsOkSubstEnv ::
    forall h m.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) ->
    foreach (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (env :: List Arg) ->
    SubstAtM m sig c g g' k0 e0 h ->
    SlotsOkM m sig g slots xs kos es env ->
    SlotsOkM m sig g' slots (substTys c (cohEvidence k0 e0) xs) (substRArgs c (cohEvidence k0 e0) kos) (substEs c (cohEvidence k0 e0) es) (substArgs c (cohEvidence k0 e0) env)
slotsOkSubstEnv _ _ _ _ _ _ [] [] [] [] _ _ SlotsNil = SlotsNil
slotsOkSubstEnv sig c g g' k0 e0 (SEx k : slots) (x : xs) kos es env sub (SlotsEx kx rest) =
    case substParamsDUK Zero c k0 e0 (hitCanon sig (hitOf sub)) env k of
        Refl -> SlotsEx (kindSubst sig c g g' k0 e0 x sub kx) (slotsOkSubstEnv sig c g g' k0 e0 slots xs kos es (ArgTy x : env) sub rest)
slotsOkSubstEnv sig c g g' k0 e0 (SEq _ _ (MkEqn l rt) : slots) xs (RANom k : kos) es env sub (SlotsEq dk rest) =
    case substParamsDUTy Zero c k0 e0 (hitCanon sig (hitOf sub)) env l of
        Refl -> case substParamsDUTy Zero c k0 e0 (hitCanon sig (hitOf sub)) env rt of
            Refl -> SlotsEq (coSubst sig c g g' k0 e0 k sub dk) (slotsOkSubstEnv sig c g g' k0 e0 slots xs kos es (ArgCo k : env) sub rest)
slotsOkSubstEnv sig c g g' k0 e0 (SEqR (MkEqn l rt) : slots) xs (RARep k : kos) es env sub (SlotsEqR dk rest) =
    case substParamsDUTy Zero c k0 e0 (hitCanon sig (hitOf sub)) env l of
        Refl -> case substParamsDUTy Zero c k0 e0 (hitCanon sig (hitOf sub)) env rt of
            Refl -> SlotsEqR (rcoSubst sig c g g' k0 e0 k sub dk) (slotsOkSubstEnv sig c g g' k0 e0 slots xs kos es env sub rest)
slotsOkSubstEnv sig c g g' k0 e0 (SField _ f : slots) xs kos (e : es) env sub (SlotsField kf de rest) =
    case substParamsDUTy Zero c k0 e0 (hitCanon sig (hitOf sub)) env f of
        Refl -> case substReflect c k0 e0 e of
            Refl ->
                SlotsField
                    (kindSubst sig c (relCtx g) (relCtx g') k0 e0 (substParamsD Zero env f) (relSub g g' sub) kf)
                    (tySubst sig c g g' k0 e0 e sub de)
                    (slotsOkSubstEnv sig c g g' k0 e0 slots xs kos es (ArgTy (reflect e) : env) sub rest)
slotsOkSubstEnv sig c g g' k0 e0 (SPrimField _ : slots) xs kos (e : es) env sub (SlotsPrim de rest) =
    SlotsPrim (tySubst sig c g g' k0 e0 e sub de) (slotsOkSubstEnv sig c g g' k0 e0 slots xs kos es env sub rest)
slotsOkSubstEnv sig c g g' k0 e0 (SSizeOrd rel s l rt : slots) xs (RASizeOrd ev : kos) es env sub (SlotsSizeOrd dev rest) =
    case substSizeOrdPred c (cohEvidence k0 e0) rel s (substParamsD Zero env l) (substParamsD Zero env rt) of
        Refl -> case substParamsDUTy Zero c k0 e0 (hitCanon sig (hitOf sub)) env l of
            Refl -> case substParamsDUTy Zero c k0 e0 (hitCanon sig (hitOf sub)) env rt of
                Refl -> SlotsSizeOrd (sizeOrdSubst sig c g g' k0 e0 ev sub dev) (slotsOkSubstEnv sig c g g' k0 e0 slots xs kos es env sub rest)

-- | 'slotsOkSubstEnv' at an environment of type entries.
slotsOkSubst ::
    forall h m.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) ->
    foreach (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (env :: List Ty) ->
    SubstAtM m sig c g g' k0 e0 h ->
    SlotsOkM m sig g slots xs kos es (tyArgs env) ->
    SlotsOkM m sig g' slots (substTys c (cohEvidence k0 e0) xs) (substRArgs c (cohEvidence k0 e0) kos) (substEs c (cohEvidence k0 e0) es) (tyArgs (substTys c (cohEvidence k0 e0) env))
slotsOkSubst sig c g g' k0 e0 slots xs kos es env sub ok = case substTyArgs c (cohEvidence k0 e0) env of
    Refl -> slotsOkSubstEnv sig c g g' k0 e0 slots xs kos es (tyArgs env) sub ok

-- | A substitution preserves an algebraic application head.
rigidHeadSubst :: forall (c :: Nat) (s :: Repl) f. RigidHead f -> RigidHead (substTy c s f)
rigidHeadSubst RigidCon = RigidCon
rigidHeadSubst (RigidApp h) = RigidApp (rigidHeadSubst @c @s h)

-- | A substitution keeps the outer head tag of a type.
tyHeadSubst :: forall (c :: Nat) (s :: Repl) t h. TyHead t h -> TyHead (substTy c s t) h
tyHeadSubst THArr = THArr
tyHeadSubst THAll = THAll
tyHeadSubst THPi = THPi
tyHeadSubst THCoArr = THCoArr
tyHeadSubst THCoArrR = THCoArrR
tyHeadSubst THCon = THCon
tyHeadSubst THPrim = THPrim
tyHeadSubst THPro = THPro
tyHeadSubst (THApp h) = THApp (rigidHeadSubst @c @s h)
tyHeadSubst THExists = THExists
tyHeadSubst THMatchability = THMatchability
tyHeadSubst THMultiplicity = THMultiplicity
tyHeadSubst THMultOne = THMultOne
tyHeadSubst THMultMany = THMultMany
tyHeadSubst THMultMul = THMultMul
tyHeadSubst THSize = THSize
tyHeadSubst THExtSize = THExtSize
tyHeadSubst THSize0 = THSize0
tyHeadSubst THSizeUp = THSizeUp
tyHeadSubst THSizeFin = THSizeFin
tyHeadSubst THSizeInfty = THSizeInfty
tyHeadSubst THSizeLtFin = THSizeLtFin
tyHeadSubst THSizeLtExt = THSizeLtExt
tyHeadSubst THSizeLeFin = THSizeLeFin
tyHeadSubst THSizeLeExt = THSizeLeExt
tyHeadSubst THSizeSub = THSizeSub
tyHeadSubst THDelayedFin = THDelayedFin
tyHeadSubst THDelayedExt = THDelayedExt
tyHeadSubst THSizeArr = THSizeArr
tyHeadSubst THSort = THSort
tyHeadSubst THTypeHeadType = THTypeHeadType
tyHeadSubst THTypeHeadConstraint = THTypeHeadConstraint
tyHeadSubst THLevity = THLevity
tyHeadSubst THLevLifted = THLevLifted
tyHeadSubst THLevUnlifted = THLevUnlifted
tyHeadSubst THRuntimeRep = THRuntimeRep
tyHeadSubst THRepBoxed = THRepBoxed
tyHeadSubst THRepScalar = THRepScalar
tyHeadSubst THRepTuple = THRepTuple
tyHeadSubst THRepSum = THRepSum
tyHeadSubst THStatePrim = THStatePrim
tyHeadSubst THUTuple = THUTuple
tyHeadSubst THUSum = THUSum

-- | A substitution keeps two types with different heads apart.
apartSubst :: forall (c :: Nat) (s :: Repl) t1 t2. Apart t1 t2 -> Apart (substTy c s t1) (substTy c s t2)
apartSubst (ApartLit same order) = ApartLit same order
apartSubst (ApartMatch n) = ApartMatch n
apartSubst (ApartScalarRep n) = ApartScalarRep n
apartSubst (ApartArrMatch n) = ApartArrMatch n
apartSubst (ApartArrMode n) = ApartArrMode n
apartSubst (ApartAllMode n) = ApartAllMode n
apartSubst (ApartPiMode n) = ApartPiMode n
apartSubst (ApartPro n) = ApartPro n
apartSubst (ApartCon n) = ApartCon n
apartSubst (ApartHead h1 h2 n) = ApartHead (tyHeadSubst @c @s h1) (tyHeadSubst @c @s h2) n

-- | Substitute in a runtime result type.
runtimeSubst ::
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (t :: Ty) ->
    SubstAtM m sig c g g' k0 e0 h ->
    RuntimeType sig g ht t ->
    RuntimeType sig g' (substTy c (cohEvidence k0 e0) ht) (substTy c (cohEvidence k0 e0) t)
runtimeSubst sig c g g' k0 e0 t sub (RuntimeType kr d) = case kindOfD sig g t d of
    Is (KTy KClassSort (TTypeHead _ rep)) ->
        RuntimeType (kindSubst sig c g g' k0 e0 rep sub kr) (kindSubst sig c g g' k0 e0 t sub d)

-- | Substitute in a wrapped runtime result type.
someRuntimeSubst ::
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (t :: Ty) ->
    SubstAtM m sig c g g' k0 e0 h ->
    SomeRuntimeType sig g t ->
    SomeRuntimeType sig g' (substTy c (cohEvidence k0 e0) t)
someRuntimeSubst sig c g g' k0 e0 t sub (SomeRuntimeType rt) =
    SomeRuntimeType (runtimeSubst sig c g g' k0 e0 t sub rt)

-- | Substitute in each branch of a literal case.
litBranchesSubst :: foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (es :: List Expr) -> SubstAtM m sig c g g' k0 e0 h -> LitBranchesM m sig g ks es t -> LitBranchesM m sig g' ks (substEs c (cohEvidence k0 e0) es) (substTy c (cohEvidence k0 e0) t)
litBranchesSubst _ _ _ _ _ _ [] _ LBNil = LBNil
litBranchesSubst sig c g g' k0 e0 (e : es) sub (LBCons de ds) = LBCons (tySubst sig c g g' k0 e0 e sub de) (litBranchesSubst sig c g g' k0 e0 es sub ds)

-- | Type the kind-cast bound variable @castKindVar k1 kco@ at @shiftKind Zero k1@ under @EType k2 : g@.
castKindVarKind ::
    foreach (sig :: Sig) (g :: List Entry) (k1 :: Kind) (k2 :: Kind) (kco :: KCo) ->
    SameKindTag k1 k2 ->
    WfKind sig g k1 ->
    KCoHas sig g kco k1 k2 ->
    HasKind sig (EType k2 : g) (castKindVar k1 kco) (shiftKind Zero k1)
castKindVarKind sig g (KTy KClassSort _) (KTy KClassSort _) kco SKTypeHead _ hkco =
    KCast SHKType (KVarT EHere WKHeadSort) (KCSym (kcoWk sig Zero g kco InsZ hkco))
castKindVarKind sig g (KTy (KClassVal _) a1) (KTy (KClassVal h2) a2) kco SKTy (WfKTy kr1 ka1) hkco =
    let hkco' = kcoWk sig Zero g kco InsZ hkco
        dco = CSym (CKindDom hkco')
        rt1' = runtimeWk sig Zero g a1 InsZ (RuntimeType kr1 ka1)
        g' = EType (KTy (KClassVal h2) a2) : g
        rt1Rel = relWkRuntime g' rt1'
     in KTm (TyCast (TyVarTR EHere) (relWkCo g' dco) rt1Rel) rt1Rel Refl
castKindVarKind sig g (KFun _ _ _) (KFun _ _ _) kco SKFun _ hkco =
    KCast SHKFun (KVarT EHere WKHeadFun) (KCSym (kcoWk sig Zero g kco InsZ hkco))
castKindVarKind sig g (KCoFun _ _ _) (KCoFun _ _ _) kco SKCoFun _ hkco =
    KCast SHKCoFun (KVarT EHere WKHeadCoFun) (KCSym (kcoWk sig Zero g kco InsZ hkco))

adjustAllBodyKindStep ::
    foreach (sig :: Sig) (g :: List Entry) (k1 :: Kind) (k2 :: Kind) (kco :: KCo) (body :: Ty) ->
    SameKindTag k1 k2 ->
    WfKind sig g k1 ->
    KCoHas sig g kco k1 k2 ->
    HasKind sig (EType k1 : g) body KType ->
    HasKind sig (EType k2 : g) (instTy (shiftTy (Succ Zero) body) (castKindVar k1 kco)) KType
adjustAllBodyKindStep sig g k1 k2 kco body skt wk1 hkco kb =
    let h = castKindVar k1 kco
        right = EType k2 : g
        old = EType (shiftKind Zero k1)
        kh = castKindVarKind sig g k1 k2 kco skt wk1 hkco
        inserted = kindWk @(EType k2) sig (Succ Zero) (EType k1 : g) body (InsS InsZ) kb
     in kindSubst
            sig
            Zero
            (old : right)
            right
            (RANom (CoRefl unitBody))
            (unreflect h)
            (shiftTy (Succ Zero) body)
            (SZ (Is old) (HitType (Is h) kh))
            inserted

-- | Place the right-hand body of 'CoAllD' / 'RCoAllD' in @EType k2 : g@.
adjustAllBodyKind ::
    foreach (sig :: Sig) (g :: List Entry) (k1 :: Kind) (k2 :: Kind) (kco :: KCo) (body :: Ty) ->
    SameKindTag k1 k2 ->
    WfKind sig g k1 ->
    KCoHas sig g kco k1 k2 ->
    HasKind sig (EType k1 : g) body KType ->
    HasKind sig (EType k2 : g) (adjustAllBody k1 kco body) KType
adjustAllBodyKind _ _ _ _ (KCoRefl _) _ _ _ (KCRefl _) kb = kb
adjustAllBodyKind sig g k1 k2 kco@(KCoSym _) body skt wk1 hkco kb = adjustAllBodyKindStep sig g k1 k2 kco body skt wk1 hkco kb
adjustAllBodyKind sig g k1 k2 kco@(KCoTrans _ _) body skt wk1 hkco kb = adjustAllBodyKindStep sig g k1 k2 kco body skt wk1 hkco kb
adjustAllBodyKind sig g k1 k2 kco@(KCoTy _) body skt wk1 hkco kb = adjustAllBodyKindStep sig g k1 k2 kco body skt wk1 hkco kb
adjustAllBodyKind sig g k1 k2 kco@(KCoFunK _ _ _) body skt wk1 hkco kb = adjustAllBodyKindStep sig g k1 k2 kco body skt wk1 hkco kb
adjustAllBodyKind sig g k1 k2 kco@(KCoCoFun _ _ _) body skt wk1 hkco kb = adjustAllBodyKindStep sig g k1 k2 kco body skt wk1 hkco kb
adjustAllBodyKind sig g k1 k2 kco@(KCoAllDom _) body skt wk1 hkco kb = adjustAllBodyKindStep sig g k1 k2 kco body skt wk1 hkco kb
adjustAllBodyKind sig g k1 k2 kco@(KCoKind _) body skt wk1 hkco kb = adjustAllBodyKindStep sig g k1 k2 kco body skt wk1 hkco kb

adjustFunBodyWfKindStep ::
    foreach (sig :: Sig) (g :: List Entry) (k1a :: Kind) (k2a :: Kind) (kco :: KCo) (k2b :: Kind) ->
    SameKindTag k1a k2a ->
    WfKind sig g k1a ->
    KCoHas sig g kco k1a k2a ->
    WfKind sig (EType k1a : g) k2b ->
    WfKind sig (EType k2a : g) (instKind (shiftKind (Succ Zero) k2b) (castKindVar k1a kco))
adjustFunBodyWfKindStep sig g k1a k2a kco k2b skt wk1 hkco wk2b =
    let h = castKindVar k1a kco
        right = EType k2a : g
        old = EType (shiftKind Zero k1a)
        kh = castKindVarKind sig g k1a k2a kco skt wk1 hkco
        inserted = wfKindWk @(EType k2a) sig (Succ Zero) (EType k1a : g) k2b (InsS InsZ) wk2b
     in wfKindSubst
            sig
            Zero
            (old : right)
            right
            (RANom (CoRefl unitBody))
            (unreflect h)
            (shiftKind (Succ Zero) k2b)
            (SZ (Is old) (HitType (Is h) kh))
            inserted

-- | Place the right-hand codomain kind of 'KCoFunK' in @EType k2a : g@.
adjustFunBodyWfKind ::
    foreach (sig :: Sig) (g :: List Entry) (k1a :: Kind) (k2a :: Kind) (kco :: KCo) (k2b :: Kind) ->
    SameKindTag k1a k2a ->
    WfKind sig g k1a ->
    KCoHas sig g kco k1a k2a ->
    WfKind sig (EType k1a : g) k2b ->
    WfKind sig (EType k2a : g) (adjustFunBody k1a kco k2b)
adjustFunBodyWfKind _ _ _ _ (KCoRefl _) _ _ _ (KCRefl _) wk2b = wk2b
adjustFunBodyWfKind sig g k1a k2a kco@(KCoSym _) k2b skt wk1 hkco wk2b = adjustFunBodyWfKindStep sig g k1a k2a kco k2b skt wk1 hkco wk2b
adjustFunBodyWfKind sig g k1a k2a kco@(KCoTrans _ _) k2b skt wk1 hkco wk2b = adjustFunBodyWfKindStep sig g k1a k2a kco k2b skt wk1 hkco wk2b
adjustFunBodyWfKind sig g k1a k2a kco@(KCoTy _) k2b skt wk1 hkco wk2b = adjustFunBodyWfKindStep sig g k1a k2a kco k2b skt wk1 hkco wk2b
adjustFunBodyWfKind sig g k1a k2a kco@(KCoFunK _ _ _) k2b skt wk1 hkco wk2b = adjustFunBodyWfKindStep sig g k1a k2a kco k2b skt wk1 hkco wk2b
adjustFunBodyWfKind sig g k1a k2a kco@(KCoCoFun _ _ _) k2b skt wk1 hkco wk2b = adjustFunBodyWfKindStep sig g k1a k2a kco k2b skt wk1 hkco wk2b
adjustFunBodyWfKind sig g k1a k2a kco@(KCoAllDom _) k2b skt wk1 hkco wk2b = adjustFunBodyWfKindStep sig g k1a k2a kco k2b skt wk1 hkco wk2b
adjustFunBodyWfKind sig g k1a k2a kco@(KCoKind _) k2b skt wk1 hkco wk2b = adjustFunBodyWfKindStep sig g k1a k2a kco k2b skt wk1 hkco wk2b

-- | Place the right-hand codomain kind of 'KCoCoFun' in @ECoer t2 s2 : g@.
adjustCoFunBodyWfKind ::
    foreach (sig :: Sig) (g :: List Entry) (t1 :: Ty) (s1 :: Ty) (t2 :: Ty) (s2 :: Ty) (e1 :: Co) (e2 :: Co) (kb2 :: Kind) ->
    CoHas sig g e1 t1 t2 ->
    CoHas sig g e2 s1 s2 ->
    WfKind sig (ECoer t1 s1 : g) kb2 ->
    WfKind
        sig
        (ECoer t2 s2 : g)
        (instKindCo (shiftKind (Succ Zero) kb2) (CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2))))
adjustCoFunBodyWfKind sig g t1 s1 t2 s2 e1 e2 kb2 de1 de2 wkb2 =
    let eta = CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2))
        right = ECoer t2 s2 : g
        old = ECoer (shiftTy Zero t1) (shiftTy Zero s1)
        deta =
            CTrans
                (CTrans (coWk @(ECoer t2 s2) sig Zero g e1 InsZ de1) (CVar EHere))
                (CSym (coWk @(ECoer t2 s2) sig Zero g e2 InsZ de2))
        inserted = wfKindWk @(ECoer t2 s2) sig (Succ Zero) (ECoer t1 s1 : g) kb2 (InsS InsZ) wkb2
     in wfKindSubst
            sig
            Zero
            (old : right)
            right
            (RANom eta)
            (ETy unitBody)
            (shiftKind (Succ Zero) kb2)
            (SZ (Is old) (HitCoer (Is eta) deta))
            inserted

-- | Place a right-hand term body under 'ETerm' in @ETerm a2 : relCtx g@.
adjustLamBodyTy ::
    foreach (sig :: Sig) (g :: List Entry) (a1 :: Ty) (a2 :: Ty) (ca :: Co) (e :: Expr) (r :: Ty) ->
    CoHas sig g ca a1 a2 ->
    RuntimeType sig g h1 a1 ->
    HasTypeM m sig (ETerm a1 : relCtx g) e r ->
    HasTypeM
        m
        sig
        (ETerm a2 : relCtx g)
        (adjustLamBody ca e)
        (instTm (shiftTy (Succ Zero) r) (ECast (EVar Zero) (CoSym (shiftCo Zero ca))))
adjustLamBodyTy sig g a1 a2 ca e _ dca ka1 de =
    let arg = ECast (EVar Zero) (CoSym (shiftCo Zero ca))
        right = ETerm a2 : relCtx g
        old = ETerm (shiftTy Zero a1)
        darg =
            TyCast
                (TyVar EHere)
                (CSym (coWk @(ETerm a2) sig Zero (relCtx g) ca InsZ (relWkCo g dca)))
                (runtimeWk @(ETerm a2) sig Zero (relCtx g) a1 InsZ (relWkRuntime g ka1))
        inserted = tyWk @(ETerm a2) sig (Succ Zero) (ETerm a1 : relCtx g) e (InsS InsZ) de
     in tySubst
            sig
            Zero
            (old : right)
            right
            (RANom (CoRefl unitBody))
            arg
            (shiftE (Succ Zero) e)
            (SZ (Is old) (HitTerm (Is arg) darg))
            inserted

-- | Instantiating a shifted type fresh at index 0 leaves it unchanged.
instShiftFreshTy ::
    foreach (r :: Ty) (e0 :: Expr) ->
    FreshTy Zero r ->
    instTm (shiftTy (Succ Zero) r) e0 :~: r
instShiftFreshTy r e0 fr = case lowerFresh r fr of
    Refl -> case shiftShiftTy (LEZero :: LE Zero Zero) (lowerTy r) of
        Refl -> case substShiftTy Zero (termRepl e0) (shiftTy Zero (lowerTy r)) of
            Refl -> Refl

-- | Place a right-hand 'CoLam' / 'CoLet' body with a fresh return type in @ETerm a2 : relCtx g@.
adjustLamBodyTyFresh ::
    foreach (sig :: Sig) (g :: List Entry) (a1 :: Ty) (a2 :: Ty) (ca :: Co) (e :: Expr) (r :: Ty) ->
    CoHas sig g ca a1 a2 ->
    RuntimeType sig g h1 a1 ->
    HasTypeM m sig (ETerm a1 : relCtx g) e r ->
    FreshTy Zero r ->
    HasTypeM m sig (ETerm a2 : relCtx g) (adjustLamBody ca e) r
adjustLamBodyTyFresh sig g a1 a2 ca e r dca ka1 de fr =
    case instShiftFreshTy r (ECast (EVar Zero) (CoSym (shiftCo Zero ca))) fr of
        Refl -> adjustLamBodyTy sig g a1 a2 ca e r dca ka1 de

-- | Place a right-hand 'CoLamR' body in @ERet a2 : relCtx g@.
adjustLamRBodyTy ::
    foreach (sig :: Sig) (g :: List Entry) (a1 :: Ty) (a2 :: Ty) (ca :: Co) (e :: Expr) (r :: Ty) ->
    CoHas sig g ca a1 a2 ->
    HasKind sig g a1 KType ->
    HasTypeM m sig (ERet a1 : relCtx g) e r ->
    HasTypeM
        m
        sig
        (ERet a2 : relCtx g)
        (adjustLamBody ca e)
        (instTm (shiftTy (Succ Zero) r) (ECast (EVar Zero) (CoSym (shiftCo Zero ca))))
adjustLamRBodyTy sig g a1 a2 ca e _ dca ka1 de =
    let arg = ECast (EVar Zero) (CoSym (shiftCo Zero ca))
        right = ERet a2 : relCtx g
        old = ERet (shiftTy Zero a1)
        darg =
            TyCast
                (TyVarR EHere)
                (CSym (coWk @(ERet a2) sig Zero (relCtx g) ca InsZ (relWkCo g dca)))
                (liftedResult (kindWk @(ERet a2) sig Zero (relCtx g) a1 InsZ (relWkKind g ka1)))
        inserted = tyWk @(ERet a2) sig (Succ Zero) (ERet a1 : relCtx g) e (InsS InsZ) de
     in tySubst
            sig
            Zero
            (old : right)
            right
            (RANom (CoRefl unitBody))
            arg
            (shiftE (Succ Zero) e)
            (SZ (Is old) (HitRet (Is arg) darg))
            inserted

adjustTLamBodyTyStep ::
    foreach (sig :: Sig) (g :: List Entry) (k1 :: Kind) (k2 :: Kind) (kco :: KCo) (e :: Expr) (r :: Ty) ->
    SameKindTag k1 k2 ->
    WfKind sig g k1 ->
    KCoHas sig g kco k1 k2 ->
    HasTypeM m sig (EType k1 : relCtx g) e r ->
    HasTypeM
        m
        sig
        (EType k2 : relCtx g)
        (instTyE (shiftE (Succ Zero) e) (castKindVar k1 kco))
        (instTy (shiftTy (Succ Zero) r) (castKindVar k1 kco))
adjustTLamBodyTyStep sig g k1 k2 kco e _ skt wk1 hkco de =
    let h = castKindVar k1 kco
        right = EType k2 : relCtx g
        old = EType (shiftKind Zero k1)
        kh = castKindVarKind sig (relCtx g) k1 k2 kco skt (relWkWfKind g wk1) (relWkKCo g hkco)
        inserted = tyWk @(EType k2) sig (Succ Zero) (EType k1 : relCtx g) e (InsS InsZ) de
     in tySubst
            sig
            Zero
            (old : right)
            right
            (RANom (CoRefl unitBody))
            (unreflect h)
            (shiftE (Succ Zero) e)
            (SZ (Is old) (HitType (Is h) kh))
            inserted

-- | Place a right-hand 'CoTLam' body in @EType k2 : relCtx g@.
adjustTLamBodyTy ::
    foreach (sig :: Sig) (g :: List Entry) (k1 :: Kind) (k2 :: Kind) (kco :: KCo) (e :: Expr) (r :: Ty) ->
    SameKindTag k1 k2 ->
    WfKind sig g k1 ->
    KCoHas sig g kco k1 k2 ->
    HasTypeM m sig (EType k1 : relCtx g) e r ->
    HasTypeM m sig (EType k2 : relCtx g) (adjustTLamBody k1 kco e) (adjustAllBody k1 kco r)
adjustTLamBodyTy _ _ _ _ (KCoRefl _) _ _ _ _ (KCRefl _) de = de
adjustTLamBodyTy sig g k1 k2 kco@(KCoSym _) e r skt wk1 hkco de = adjustTLamBodyTyStep sig g k1 k2 kco e r skt wk1 hkco de
adjustTLamBodyTy sig g k1 k2 kco@(KCoTrans _ _) e r skt wk1 hkco de = adjustTLamBodyTyStep sig g k1 k2 kco e r skt wk1 hkco de
adjustTLamBodyTy sig g k1 k2 kco@(KCoTy _) e r skt wk1 hkco de = adjustTLamBodyTyStep sig g k1 k2 kco e r skt wk1 hkco de
adjustTLamBodyTy sig g k1 k2 kco@(KCoFunK _ _ _) e r skt wk1 hkco de = adjustTLamBodyTyStep sig g k1 k2 kco e r skt wk1 hkco de
adjustTLamBodyTy sig g k1 k2 kco@(KCoCoFun _ _ _) e r skt wk1 hkco de = adjustTLamBodyTyStep sig g k1 k2 kco e r skt wk1 hkco de
adjustTLamBodyTy sig g k1 k2 kco@(KCoAllDom _) e r skt wk1 hkco de = adjustTLamBodyTyStep sig g k1 k2 kco e r skt wk1 hkco de
adjustTLamBodyTy sig g k1 k2 kco@(KCoKind _) e r skt wk1 hkco de = adjustTLamBodyTyStep sig g k1 k2 kco e r skt wk1 hkco de

-- | Place a right-hand 'CoCoLam' body in @ECoer t2 s2 : relCtx g@.
adjustCoLamBodyTy ::
    foreach (sig :: Sig) (g :: List Entry) (t1 :: Ty) (s1 :: Ty) (t2 :: Ty) (s2 :: Ty) (e1 :: Co) (e2 :: Co) (e :: Expr) (r :: Ty) ->
    CoHas sig g e1 t1 t2 ->
    CoHas sig g e2 s1 s2 ->
    HasTypeM m sig (ECoer t1 s1 : relCtx g) e r ->
    HasTypeM
        m
        sig
        (ECoer t2 s2 : relCtx g)
        (adjustCoLamBody e1 e2 e)
        (instCo (shiftTy (Succ Zero) r) (CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2))))
adjustCoLamBodyTy sig g t1 s1 t2 s2 e1 e2 e _ de1 de2 de =
    let eta = CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2))
        right = ECoer t2 s2 : relCtx g
        old = ECoer (shiftTy Zero t1) (shiftTy Zero s1)
        deta =
            CTrans
                (CTrans (coWk @(ECoer t2 s2) sig Zero (relCtx g) e1 InsZ (relWkCo g de1)) (CVar EHere))
                (CSym (coWk @(ECoer t2 s2) sig Zero (relCtx g) e2 InsZ (relWkCo g de2)))
        inserted = tyWk @(ECoer t2 s2) sig (Succ Zero) (ECoer t1 s1 : relCtx g) e (InsS InsZ) de
     in tySubst
            sig
            Zero
            (old : right)
            right
            (RANom eta)
            (ETy unitBody)
            (shiftE (Succ Zero) e)
            (SZ (Is old) (HitCoer (Is eta) deta))
            inserted

-- | Place a right-hand 'CoFix' body in @ETerm a2 : relCtx g@ at type @shiftTy Zero a2@.
adjustFixBodyTy ::
    foreach (sig :: Sig) (g :: List Entry) (a1 :: Ty) (a2 :: Ty) (ca :: Co) (e :: Expr) ->
    CoHas sig g ca a1 a2 ->
    HasKind sig g a1 KType ->
    HasKind sig g a2 KType ->
    HasTypeM m sig (ETerm a1 : relCtx g) e (shiftTy Zero a1) ->
    HasTypeM m sig (ETerm a2 : relCtx g) (adjustFixBody ca e) (shiftTy Zero a2)
adjustFixBodyTy sig g a1 a2 ca e dca ka1 ka2 de =
    let v = ECast (EVar Zero) (CoSym (shiftCo Zero ca))
     in case shiftShiftTy (LEZero :: LE Zero Zero) a1 of
            Refl -> case substShiftTy Zero (termRepl v) (shiftTy Zero a1) of
                Refl ->
                    TyCast
                        (adjustLamBodyTy sig g a1 a2 ca e (shiftTy Zero a1) dca (liftedResult ka1) de)
                        (coWk @(ETerm a2) sig Zero (relCtx g) ca InsZ (relWkCo g dca))
                        (liftedResult (kindWk @(ETerm a2) sig Zero (relCtx g) a2 InsZ (relWkKind g ka2)))

-- | Coherent substitution preserves values.
valueSubst ::
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (v :: Expr) ->
    SubstAtM m sig c g g' k0 e0 h ->
    Value sig g v ->
    Value sig g' (substE c (cohEvidence k0 e0) v)
valueSubst sig c g g' k0 e0 v sub val = case val of
    VMatch -> VMatch
    VMultOne -> VMultOne
    VMultMany -> VMultMany
    VMultMul -> VMultMul
    VSize0 -> VSize0
    VSizeUp -> VSizeUp
    VSizeMax -> VSizeMax
    VSizeFin -> VSizeFin
    VSizeInfty -> VSizeInfty
    VLam -> VLam
    VLamR -> VLamR
    VTLam -> VTLam
    VCoLam -> VCoLam
    VCoLamR -> VCoLamR
    VSizeOrdLam -> VSizeOrdLam
    VSizeSubLam -> VSizeSubLam
    VDelay -> VDelay
    VCoerceSize eq vp -> case v of
        ECoerceSize body sc -> VCoerceSize (isAtomSizeSubSubst c (cohEvidence k0 e0) sc eq) (valueSubst sig c g g' k0 e0 body sub vp)
    VCloseCo icv vp -> case v of
        ECloseCo _ body -> case shiftCohEvidence Zero k0 e0 of
            Refl ->
                VCloseCo
                    (substIsCloseCoVal c (cohEvidence k0 e0) icv)
                    (valueSubst sig (Succ c) (EType (kVal TSize) : g) (EType (kVal TSize) : g') (shiftRArg Zero k0) (shiftE Zero e0) body (under sig c g' sub) vp)
    VCon ready -> case v of ECon _ _ _ _ _ _ es -> VCon (readySubst c (cohEvidence k0 e0) es ready)
    VLit -> VLit
    VSolo -> VSolo
    VUTuple -> VUTuple
    VUSum -> VUSum
    VPack vp -> case v of
        EPack _ _ payload -> VPack (valueSubst sig c g g' k0 e0 payload sub vp)
    VSubMult eq vp -> case v of
        ESubMult body sc -> case isAtomSubMultSubst c (cohEvidence k0 e0) sc of
            Refl -> VSubMult eq (valueSubst sig c g g' k0 e0 body sub vp)
    VCastR crv -> case v of
        ECastR body rco -> VCastR (castRValSubst sig c g g' k0 e0 body rco sub crv)

-- | Coherent substitution preserves delayed values.
delayValSubst ::
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (v :: Expr) ->
    SubstAtM m sig c g g' k0 e0 h ->
    DelayValue sig g v ->
    DelayValue sig g' (substE c (cohEvidence k0 e0) v)
delayValSubst _ _ _ _ _ _ _ _ DVDelay = DVDelay
delayValSubst sig c g g' k0 e0 (ECoerceSize v _) sub (DVCoerceDelay vp) =
    DVCoerceDelay (valueSubst sig c g g' k0 e0 v sub vp)
delayValSubst sig c g g' k0 e0 (ECloseCo _ body) sub (DVCloseCoDelay vp) = case shiftCohEvidence Zero k0 e0 of
    Refl ->
        DVCloseCoDelay
            (valueSubst sig (Succ c) (EType (kVal TSize) : g) (EType (kVal TSize) : g') (shiftRArg Zero k0) (shiftE Zero e0) body (under sig c g' sub) vp)

-- | Coherent substitution preserves representational-cast values.
castRValSubst ::
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (v :: Expr) (rco :: RCo) ->
    SubstAtM m sig c g g' k0 e0 h ->
    CastRValue sig g v rco ->
    CastRValue sig g' (substE c (cohEvidence k0 e0) v) (substRCo c (cohEvidence k0 e0) rco)
castRValSubst _ _ _ _ _ _ _ _ _ CRVMatch = CRVMatch
castRValSubst _ _ _ _ _ _ _ _ _ CRVMultOne = CRVMultOne
castRValSubst _ _ _ _ _ _ _ _ _ CRVMultMany = CRVMultMany
castRValSubst _ _ _ _ _ _ _ _ _ CRVMultMul = CRVMultMul
castRValSubst _ _ _ _ _ _ _ _ _ CRVSize0 = CRVSize0
castRValSubst _ _ _ _ _ _ _ _ _ CRVSizeUp = CRVSizeUp
castRValSubst _ _ _ _ _ _ _ _ _ CRVSizeMax = CRVSizeMax
castRValSubst _ _ _ _ _ _ _ _ _ CRVSizeFin = CRVSizeFin
castRValSubst _ _ _ _ _ _ _ _ _ CRVSizeInfty = CRVSizeInfty
castRValSubst _ _ _ _ _ _ _ _ _ CRVLit = CRVLit
castRValSubst _ _ _ _ _ _ _ _ _ CRVSolo = CRVSolo
castRValSubst _ _ _ _ _ _ _ _ _ CRVUTuple = CRVUTuple
castRValSubst _ _ _ _ _ _ _ _ _ CRVUSum = CRVUSum
castRValSubst _ c _ _ k0 e0 _ _ _ (CRVLam lv) = CRVLam (lamSubst c (cohEvidence k0 e0) lv)
castRValSubst sig c g g' k0 e0 v _ sub (CRVPack vp) = case v of
    EPack _ _ payload -> CRVPack (valueSubst sig c g g' k0 e0 payload sub vp)
castRValSubst sig c g g' k0 e0 v _ sub (CRVSubMult eq vp) = case v of
    ESubMult body sc -> case isAtomSubMultSubst c (cohEvidence k0 e0) sc of
        Refl -> CRVSubMult eq (valueSubst sig c g g' k0 e0 body sub vp)
castRValSubst _ _ _ _ _ _ _ _ _ CRVDelay = CRVDelay
castRValSubst sig c g g' k0 e0 v _ sub (CRVCoerceSize eq vp) = case v of
    ECoerceSize body sc -> CRVCoerceSize (isAtomSizeSubSubst c (cohEvidence k0 e0) sc eq) (valueSubst sig c g g' k0 e0 body sub vp)
castRValSubst sig c g g' k0 e0 v _ sub (CRVCloseCo icv vp) = case v of
    ECloseCo _ body -> case shiftCohEvidence Zero k0 e0 of
        Refl ->
            CRVCloseCo
                (substIsCloseCoVal c (cohEvidence k0 e0) icv)
                (valueSubst sig (Succ c) (EType (kVal TSize) : g) (EType (kVal TSize) : g') (shiftRArg Zero k0) (shiftE Zero e0) body (under sig c g' sub) vp)
castRValSubst sig c g g' k0 e0 (ECon _ _ _ _ _ _ es) rco sub (CRVNew ready neq drco eq) =
    case rcoEnds sig g rco drco of
        Is2 _ u -> case substTConSpine c (cohEvidence k0 e0) u eq of
            Refl -> CRVNew (readySubst c (cohEvidence k0 e0) es ready) neq (rcoSubst sig c g g' k0 e0 rco sub drco) Refl
castRValSubst sig c g g' k0 e0 (ECon _ _ _ _ _ _ es) rco sub (CRVCast ready drco eq) =
    case rcoEnds sig g rco drco of
        Is2 _ u -> case substTConSpineCast c (cohEvidence k0 e0) u eq of
            Refl -> CRVCast (readySubst c (cohEvidence k0 e0) es ready) (rcoSubst sig c g g' k0 e0 rco sub drco) Refl

-- | Coherent substitution preserves package witness observations.
witnessSubst ::
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (p :: Expr) (schema :: Ty) ->
    SubstAtM m sig c g g' k0 e0 h ->
    PackedWitness sig g p schema w ->
    PackedWitness sig g' (substE c (cohEvidence k0 e0) p) (substTy c (cohEvidence k0 e0) schema) (substTy c (cohEvidence k0 e0) w)
witnessSubst sig c g g' k0 e0 (EPack _ _ e) _ sub (BareWitness v) = BareWitness (valueSubst sig c g g' k0 e0 e sub v)
witnessSubst sig c g g' k0 e0 (ECastR pkg@(EPack (TExists _ k1 _) w e) co) (TExists _ k _) sub (CastWitness v tags) =
    case substPackWitness c k0 e0 k w (RCoPackPush (TAll ModeP (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll ModeP (TTm (EMatch Unmatchable)) k TMatchability) pkg co) (hitCanon sig (hitOf sub)) of
        Refl -> CastWitness (valueSubst sig c g g' k0 e0 e sub v) (substSameKindTag c (cohEvidence k0 e0) k1 k tags)

-- | Coherent substitution preserves strict-field steps.
fieldSubst ::
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (xs :: List Expr) ->
    SubstAtM m sig c g g' k0 e0 h ->
    FieldStep ELit (PrimFieldReduction sig g) ord xs ys ->
    FieldStep ELit (PrimFieldReduction sig g') ord (substEs c (cohEvidence k0 e0) xs) (substEs c (cohEvidence k0 e0) ys)
fieldSubst sig c g g' k0 e0 (e : _) sub (FieldHere (FieldReduces st)) = FieldHere (FieldReduces (stepSubst sig c g g' k0 e0 e sub st))
fieldSubst sig c g g' k0 e0 (ECastR (ELit _) rco : _) sub (FieldHere (FieldDropsCast d)) = FieldHere (FieldDropsCast (rcoSubst sig c g g' k0 e0 rco sub d))
fieldSubst sig c g g' k0 e0 (ELit _ : xs) sub (FieldPastPrim st) = FieldPastPrim (fieldSubst sig c g g' k0 e0 xs sub st)
fieldSubst sig c g g' k0 e0 (_ : xs) sub (FieldPastLazy t st) = FieldPastLazy t (fieldSubst sig c g g' k0 e0 xs sub st)
fieldSubst sig c g g' k0 e0 xs sub (FieldPastErased t st) = FieldPastErased t (fieldSubst sig c g g' k0 e0 xs sub st)

-- | Coherent substitution preserves contextual steps.
stepSubst ::
    forall e' h m.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (e :: Expr) ->
    SubstAtM m sig c g g' k0 e0 h ->
    Step sig g e e' ->
    Step sig g' (substE c (cohEvidence k0 e0) e) (substE c (cohEvidence k0 e0) e')
stepSubst sig c g g' k0 e0 e sub st =
    let ur = hitCanon sig (hitOf sub)
     in case st of
            SConField s -> case e of ECon _ _ _ _ _ _ es -> SConField (fieldSubst sig c g g' k0 e0 es sub s)
            SBeta -> case e of
                EApp (ELam _ _ _ b) a -> case substSubstE Zero c LEZero (cohEvidence k0 e0) (termRepl a) b of
                    Refl -> case substCohRepl c k0 e0 (CoRefl unitBody) a of
                        Refl -> SBeta
            SBetaR -> case e of
                EApp (ELamR _ _ _ _ b) a -> case substSubstE Zero c LEZero (cohEvidence k0 e0) (termRepl a) b of
                    Refl -> case substCohRepl c k0 e0 (CoRefl unitBody) a of
                        Refl -> SBetaR
            STBeta -> case e of
                ETApp (ETLam _ _ b) t -> case substSubstE Zero c LEZero (cohEvidence k0 e0) (typeRepl t) b of
                    Refl -> case substCohRepl c k0 e0 (CoRefl unitBody) (unreflect t) of
                        Refl -> case substUnreflect c k0 e0 t ur of
                            Refl -> STBeta
            SCoBeta -> case e of
                ECoApp (ECoLam _ _ b) co -> case substSubstE Zero c LEZero (cohEvidence k0 e0) (coerRepl co) b of
                    Refl -> SCoBeta
            SCoBetaR -> case e of
                ECoAppR (ECoLamR _ _ b) co -> case substSubstE Zero c LEZero (cohEvidence k0 e0) (repRepl co) b of
                    Refl -> SCoBetaR
            SAppL st' -> case e of EApp f _ -> SAppL (stepSubst sig c g g' k0 e0 f sub st')
            STAppL st' -> case e of ETApp e1 _ -> STAppL (stepSubst sig c g g' k0 e0 e1 sub st')
            SCoAppL st' -> case e of ECoApp f _ -> SCoAppL (stepSubst sig c g g' k0 e0 f sub st')
            SCoAppLR st' -> case e of ECoAppR f _ -> SCoAppLR (stepSubst sig c g g' k0 e0 f sub st')
            SObservedScrut s -> case e of EObservedCase _ _ q _ _ -> SObservedScrut (stepSubst sig c g g' k0 e0 q sub s)
            SObservedFieldScrut s -> case e of EObservedField _ q _ -> SObservedFieldScrut (stepSubst sig c g g' k0 e0 q sub s)
            SObservedPack v -> case e of
                EObservedCase schema orig cur@(EPack _ w field) _ arms -> case substObservedArms c k0 e0 w (EObservedField schema orig cur) arms ur of
                    Refl -> SObservedPack (valueSubst sig c g g' k0 e0 field sub v)
            SObservedFieldPack v -> case e of EObservedField _ (EPack _ _ field) _ -> SObservedFieldPack (valueSubst sig c g g' k0 e0 field sub v)
            SObservedCast v tags -> case e of
                EObservedCase schema@(TExists _ k2 b2) orig cur@(ECastR pkg@(EPack (TExists _ k1 b1) w field) co) _ arms ->
                    let marker = RCoPackPush (TAll ModeP (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll ModeP (TTm (EMatch Unmatchable)) k2 TMatchability) pkg co
                        w2 = adjustPackWitness k2 w marker
                     in case substWitnessInst c k0 e0 w b1 ur of
                            Refl -> case substPackInst c k0 e0 k2 w marker b2 ur of
                                Refl -> case substPackWitness c k0 e0 k2 w marker ur of
                                    Refl -> case substObservedArms c k0 e0 w2 (EObservedField schema orig cur) arms ur of
                                        Refl -> SObservedCast (valueSubst sig c g g' k0 e0 field sub v) (substSameKindTag c (cohEvidence k0 e0) k1 k2 tags)
            SObservedFieldCast v tags -> case e of
                EObservedField (TExists _ k2 b2) (ECastR pkg@(EPack (TExists _ k1 b1) w field) co) _ ->
                    let marker = RCoPackPush (TAll ModeP (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll ModeP (TTm (EMatch Unmatchable)) k2 TMatchability) pkg co
                     in case substWitnessInst c k0 e0 w b1 ur of
                            Refl -> case substPackInst c k0 e0 k2 w marker b2 ur of
                                Refl -> SObservedFieldCast (valueSubst sig c g g' k0 e0 field sub v) (substSameKindTag c (cohEvidence k0 e0) k1 k2 tags)
            SNestedScrut sp -> case e of EUnpackNested _ p _ _ -> SNestedScrut (stepSubst sig c g g' k0 e0 p sub sp)
            SNestedPack v -> case e of
                EUnpackNested (TExists _ _ inner) (EPack _ w field) _ arms -> case substWitnessInst c k0 e0 w inner ur of
                    Refl -> case substNestedArms c k0 e0 w arms ur of
                        Refl -> SNestedPack (valueSubst sig c g g' k0 e0 field sub v)
            SNestedCast v tags -> case e of
                EUnpackNested (TExists _ k2 b2) (ECastR pkg@(EPack (TExists _ k1 b1) w field) co) _ arms ->
                    let marker = RCoPackPush (TAll ModeP (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll ModeP (TTm (EMatch Unmatchable)) k2 TMatchability) pkg co
                     in case substWitnessInst c k0 e0 w b1 ur of
                            Refl -> case substPackInst c k0 e0 k2 w marker b2 ur of
                                Refl -> case substNestedPackArms c k0 e0 k2 w marker arms ur of
                                    Refl -> SNestedCast (valueSubst sig c g g' k0 e0 field sub v) (substSameKindTag c (cohEvidence k0 e0) k1 k2 tags)
            SOpenCaseScrut sp -> case e of EUnpackCase _ p _ _ -> SOpenCaseScrut (stepSubst sig c g g' k0 e0 p sub sp)
            SOpenCasePack v -> case e of
                EUnpackCase _ (EPack _ w field) _ arms -> case substWitnessArms c k0 e0 w arms ur of
                    Refl -> SOpenCasePack (valueSubst sig c g g' k0 e0 field sub v)
            SOpenCaseCast v tags -> case e of
                EUnpackCase (TExists _ k2 b2) (ECastR pkg@(EPack (TExists _ k1 b1) w field) co) _ arms ->
                    let marker = RCoPackPush (TAll ModeP (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll ModeP (TTm (EMatch Unmatchable)) k2 TMatchability) pkg co
                     in case substWitnessInst c k0 e0 w b1 ur of
                            Refl -> case substPackInst c k0 e0 k2 w marker b2 ur of
                                Refl -> case substPackArms c k0 e0 k2 w marker arms ur of
                                    Refl -> SOpenCaseCast (valueSubst sig c g g' k0 e0 field sub v) (substSameKindTag c (cohEvidence k0 e0) k1 k2 tags)
            SUnpack trk -> case e of
                EUnpack _ t@(TExists _ _ _) original _ b ->
                    let w = THidden original
                        p = EPrivateField t original original
                        s = cohEvidence k0 e0
                     in case substSubstE Zero c LEZero s (termRepl p) (substE (Succ Zero) (shiftRepl Zero (typeRepl w)) b) of
                            Refl -> case substCohRepl c k0 e0 (CoRefl unitBody) p of
                                Refl -> case substSubstE (Succ Zero) (Succ c) (LESucc LEZero) (shiftRepl Zero s) (shiftRepl Zero (typeRepl w)) b of
                                    Refl -> case shiftSubstRepl Zero c LEZero s (typeRepl w) of
                                        Refl -> case shiftShiftRepl (LEZero :: LE Zero Zero) s of
                                            Refl -> case substCohRepl c k0 e0 (CoRefl unitBody) (unreflect w) of
                                                Refl -> case substUnreflect c k0 e0 w ur of
                                                    Refl -> SUnpack (substKindTRK @c @(cohEvidence k0 e0) trk)
            SSuspendScrut sp -> case e of EPrivateField _ _ cur -> SSuspendScrut (stepSubst sig c g g' k0 e0 cur sub sp)
            SSuspendPack trk v -> case e of
                EPrivateField (TExists _ _ b) orig (EPack _ w field) -> case substWitnessInst c k0 e0 w b ur of
                    Refl -> case substWitnessInst c k0 e0 (THidden orig) b ur of
                        Refl -> SSuspendPack (substKindTRK @c @(cohEvidence k0 e0) trk) (valueSubst sig c g g' k0 e0 field sub v)
            SSuspendCast trk v tags -> case e of
                EPrivateField (TExists _ k b) orig (ECastR pkg@(EPack (TExists _ k1 b1) w field) co) ->
                    let marker = RCoPackPush (TAll ModeP (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll ModeP (TTm (EMatch Unmatchable)) k TMatchability) pkg co
                     in case substWitnessInst c k0 e0 w b1 ur of
                            Refl -> case substPackInst c k0 e0 k w marker b ur of
                                Refl -> case substWitnessInst c k0 e0 (THidden orig) b ur of
                                    Refl -> SSuspendCast (substKindTRK @c @(cohEvidence k0 e0) trk) (valueSubst sig c g g' k0 e0 field sub v) (substSameKindTag c (cohEvidence k0 e0) k1 k tags)
            SUnpackPack -> case e of
                EUnpackPack _ _ w p b ->
                    let s = cohEvidence k0 e0
                     in case substSubstE Zero c LEZero s (termRepl p) (substE (Succ Zero) (shiftRepl Zero (typeRepl w)) b) of
                            Refl -> case substCohRepl c k0 e0 (CoRefl unitBody) p of
                                Refl -> case substSubstE (Succ Zero) (Succ c) (LESucc LEZero) (shiftRepl Zero s) (shiftRepl Zero (typeRepl w)) b of
                                    Refl -> case shiftSubstRepl Zero c LEZero s (typeRepl w) of
                                        Refl -> case shiftShiftRepl (LEZero :: LE Zero Zero) s of
                                            Refl -> case substCohRepl c k0 e0 (CoRefl unitBody) (unreflect w) of
                                                Refl -> case substUnreflect c k0 e0 w ur of
                                                    Refl -> SUnpackPack
            SPackCong st' -> case e of EPack _ _ payload -> SPackCong (stepSubst sig c g g' k0 e0 payload sub st')
            SSubMultRefl -> SSubMultRefl
            SSubMultTrans -> SSubMultTrans
            SSubMultCong eq st' -> case e of
                ESubMult e1 sc -> case isAtomSubMultSubst c (cohEvidence k0 e0) sc of
                    Refl -> SSubMultCong eq (stepSubst sig c g g' k0 e0 e1 sub st')
            SSubMultAppOne vp -> case e of
                EApp (ESubMult v _) _ -> SSubMultAppOne (valueSubst sig c g g' k0 e0 v sub vp)
            SSubMultAppArr vp -> case e of
                EApp (ESubMult v _) _ -> SSubMultAppArr (valueSubst sig c g g' k0 e0 v sub vp)
            SSubMultTApp vp -> case e of
                ETApp (ESubMult v (SMCoAll _ _ _ sc)) t -> case substSubstSubMultCo Zero c LEZero (cohEvidence k0 e0) (typeRepl t) sc of
                    Refl -> case substCohRepl c k0 e0 (CoRefl unitBody) (unreflect t) of
                        Refl -> case substUnreflect c k0 e0 t ur of
                            Refl -> SSubMultTApp (valueSubst sig c g g' k0 e0 v sub vp)
            SSubMultAppPi vp -> case e of
                EApp (ESubMult v (SMCoPi _ _ _ _ sc)) a -> case substSubstSubMultCo Zero c LEZero (cohEvidence k0 e0) (termRepl a) sc of
                    Refl -> case substCohRepl c k0 e0 (CoRefl unitBody) a of
                        Refl -> SSubMultAppPi (valueSubst sig c g g' k0 e0 v sub vp)
            SCastMatch -> SCastMatch
            SCastMultOne -> SCastMultOne
            SCastMultMany -> SCastMultMany
            SCastMultMul -> SCastMultMul
            SCastSize0 -> SCastSize0
            SCastSizeUp -> SCastSizeUp
            SCastSizeMax -> SCastSizeMax
            SCastSizeFin -> SCastSizeFin
            SCastSizeInfty -> SCastSizeInfty
            SCastLit -> SCastLit
            SCastPack vp -> case e of ECast (EPack _ _ payload) _ -> SCastPack (valueSubst sig c g g' k0 e0 payload sub vp)
            SCastSubMult eq vp -> case e of
                ECast (ESubMult v sc) _ -> case isAtomSubMultSubst c (cohEvidence k0 e0) sc of
                    Refl -> SCastSubMult eq (valueSubst sig c g g' k0 e0 v sub vp)
            SCastDelay -> SCastDelay
            SCastCoerceSize eq vp -> case e of
                ECast (ECoerceSize v sc) _ -> SCastCoerceSize (isAtomSizeSubSubst c (cohEvidence k0 e0) sc eq) (valueSubst sig c g g' k0 e0 v sub vp)
            SCastCloseCo icv vp -> case e of
                ECast (ECloseCo _ body) _ -> case shiftCohEvidence Zero k0 e0 of
                    Refl ->
                        SCastCloseCo
                            (substIsCloseCoVal c (cohEvidence k0 e0) icv)
                            (valueSubst sig (Succ c) (EType (kVal TSize) : g) (EType (kVal TSize) : g') (shiftRArg Zero k0) (shiftE Zero e0) body (under sig c g' sub) vp)
            SCastCong eq st' -> case e of ECast e1 _ -> SCastCong (isCastSubst c (cohEvidence k0 e0) e1 eq st') (stepSubst sig c g g' k0 e0 e1 sub st')
            SCastLam lv -> SCastLam (lamSubst c (cohEvidence k0 e0) lv)
            SCastCon ready dco eq -> case e of
                ECast (ECon _ _ _ _ _ _ es) co -> case coEnds sig g co dco of
                    Is2 _ u -> case substTConSpineCast c (cohEvidence k0 e0) u eq of
                        Refl -> SCastCon (readySubst c (cohEvidence k0 e0) es ready) (coSubst sig c g g' k0 e0 co sub dco) Refl
            SCastTrans -> SCastTrans
            SCastNomR -> SCastNomR
            SPush ld lc ready dco eq -> case e of
                ECast (ECon _ _ _ _ xs kos es) co -> case algKinds sig ld of
                    Is ks -> case algConsVal sig ld of
                        Is cs -> case lookupVal cs lc of
                            Is (MkCon slots) -> case coEnds sig g co dco of
                                Is2 _ u -> case substTConSpine c (cohEvidence k0 e0) u eq of
                                    Refl -> case substParamsU c k0 e0 ur [] (conPushTy ks slots) of
                                        Refl ->
                                            let seed = CoRefl (substParams [] (conPushTy ks slots))
                                                c0 = kpushParams ks co seed Zero
                                             in case substKPushParams c (cohEvidence k0 e0) ks co seed Zero of
                                                    Refl -> case substKPushXs c k0 e0 ur slots c0 xs kos es of
                                                        Refl -> case substKPushKos c k0 e0 slots c0 xs kos es of
                                                            Refl -> case substKPushEs c k0 e0 slots c0 xs kos es of
                                                                Refl -> SPush ld lc (readySubst c (cohEvidence k0 e0) es ready) (coSubst sig c g g' k0 e0 co sub dco) Refl
            SCastRCong eq st' -> case e of ECastR e1 _ -> SCastRCong (isCastSubst c (cohEvidence k0 e0) e1 eq st') (stepSubst sig c g g' k0 e0 e1 sub st')
            SCastRNom -> SCastRNom
            SCastRTrans -> SCastRTrans
            SPushRCon ready drco eq -> case e of
                ECastR (ECon _ j _ ord xs kos es) rco -> case rcoEnds sig g rco drco of
                    Is2 _ u -> case substTConSpine c (cohEvidence k0 e0) u eq of
                        Refl -> case substPushXsOrdR c k0 e0 ur ord j rco xs Zero xs kos es of
                            Refl -> case substPushEsOrdR c (cohEvidence k0 e0) ord j rco xs Zero kos es kos es of
                                Refl -> case substPushKosOrdR c (cohEvidence k0 e0) ord j rco xs Zero kos es kos es of
                                    Refl -> SPushRCon (readySubst c (cohEvidence k0 e0) es ready) (rcoSubst sig c g g' k0 e0 rco sub drco) Refl
            SPushRApp -> SPushRApp
            SPushRAppR -> SPushRAppR
            SPushRAppSM fsm vp -> case e of
                EApp (ECastR (ESubMult v _) _) _ -> SPushRAppSM (funSubMultSubst c (cohEvidence k0 e0) fsm) (valueSubst sig c g g' k0 e0 v sub vp)
            SPushRAppCS vp -> case e of
                EApp (ECastR (ECoerceSize v _) _) _ -> SPushRAppCS (valueSubst sig c g g' k0 e0 v sub vp)
            SPushRAppCloseCo vp -> case e of
                EApp (ECastR (ECloseCo _ body) _) _ -> case shiftCohEvidence Zero k0 e0 of
                    Refl ->
                        SPushRAppCloseCo
                            (valueSubst sig (Succ c) (EType (kVal TSize) : g) (EType (kVal TSize) : g') (shiftRArg Zero k0) (shiftE Zero e0) body (under sig c g' sub) vp)
            SPushRTAppK drco -> case e of
                ETApp (ECastR _ rco) t -> case substUnreflect c k0 e0 t ur of
                    Refl -> SPushRTAppK (rcoSubst sig c g g' k0 e0 rco sub drco)
            SPushRTAppArr shk drco -> case e of ETApp (ECastR _ rco) _ -> SPushRTAppArr (substSameHigherKind @c @(cohEvidence k0 e0) shk) (rcoSubst sig c g g' k0 e0 rco sub drco)
            SPushRTAppKSM vp drco -> case e of
                ETApp (ECastR (ESubMult v _) rco) t -> case substUnreflect c k0 e0 t ur of
                    Refl -> SPushRTAppKSM (valueSubst sig c g g' k0 e0 v sub vp) (rcoSubst sig c g g' k0 e0 rco sub drco)
            SPushRTAppArrSM vp shk drco -> case e of
                ETApp (ECastR (ESubMult v _) rco) _ -> SPushRTAppArrSM (valueSubst sig c g g' k0 e0 v sub vp) (substSameHigherKind @c @(cohEvidence k0 e0) shk) (rcoSubst sig c g g' k0 e0 rco sub drco)
            SPushRCoApp -> SPushRCoApp
            SPushRCoAppR -> SPushRCoAppR
            SCaseMatchScrut st' -> case e of ECaseMatch scrut _ _ _ -> SCaseMatchScrut (stepSubst sig c g g' k0 e0 scrut sub st')
            SCaseMatchM -> SCaseMatchM
            SCaseMatchU -> SCaseMatchU
            SCaseMatchCastM -> SCaseMatchCastM
            SCaseMatchCastU -> SCaseMatchCastU
            SCastSolo -> SCastSolo
            SCastUTuple -> SCastUTuple
            SCastUSum -> SCastUSum
            SCaseSolo -> SCaseSolo
            SCaseSoloScrut s -> case e of
                ECaseSolo producer _ -> SCaseSoloScrut (stepSubst sig c g g' k0 e0 producer sub s)
            SCaseSoloCast d -> case e of
                ECaseSolo (ECastR (ESolo _) r) _ -> SCaseSoloCast (rcoSubst sig c g g' k0 e0 r sub d)
            SIntAddLeft (FieldReduces s) -> case e of
                EIntAdd _ a _ -> SIntAddLeft (FieldReduces (stepSubst sig c g g' k0 e0 a sub s))
            SIntAddLeft (FieldDropsCast d) -> case e of
                EIntAdd _ (ECastR (ELit _) r) _ -> SIntAddLeft (FieldDropsCast (rcoSubst sig c g g' k0 e0 r sub d))
            SIntAddRight (FieldReduces s) -> case e of
                EIntAdd _ _ b -> SIntAddRight (FieldReduces (stepSubst sig c g g' k0 e0 b sub s))
            SIntAddRight (FieldDropsCast d) -> case e of
                EIntAdd _ _ (ECastR (ELit _) r) -> SIntAddRight (FieldDropsCast (rcoSubst sig c g g' k0 e0 r sub d))
            SIntAddValues -> case e of EIntAdd _ (ELit (LInt _)) (ELit (LInt _)) -> SIntAddValues
            SPrimOp1Arg (FieldReduces s) -> case e of
                EPrimOp1 _ _ a -> SPrimOp1Arg (FieldReduces (stepSubst sig c g g' k0 e0 a sub s))
            SPrimOp1Arg (FieldDropsCast d) -> case e of
                EPrimOp1 _ _ (ECastR (ELit _) r) -> SPrimOp1Arg (FieldDropsCast (rcoSubst sig c g g' k0 e0 r sub d))
            SPrimOp1Val eq -> SPrimOp1Val eq
            SPrimOp2Left (FieldReduces s) -> case e of
                EPrimOp2 _ _ a _ -> SPrimOp2Left (FieldReduces (stepSubst sig c g g' k0 e0 a sub s))
            SPrimOp2Left (FieldDropsCast d) -> case e of
                EPrimOp2 _ _ (ECastR (ELit _) r) _ -> SPrimOp2Left (FieldDropsCast (rcoSubst sig c g g' k0 e0 r sub d))
            SPrimOp2Right (FieldReduces s) -> case e of
                EPrimOp2 _ _ _ b -> SPrimOp2Right (FieldReduces (stepSubst sig c g g' k0 e0 b sub s))
            SPrimOp2Right (FieldDropsCast d) -> case e of
                EPrimOp2 _ _ _ (ECastR (ELit _) r) -> SPrimOp2Right (FieldDropsCast (rcoSubst sig c g g' k0 e0 r sub d))
            SPrimOp2Val eq -> SPrimOp2Val eq
            SCaseUTupleScrut s -> case e of
                ECaseUTuple scrut _ _ -> SCaseUTupleScrut (stepSubst sig c g g' k0 e0 scrut sub s)
            SCaseUTuple -> case e of
                ECaseUTuple (EUTuple _ _ es) _ arm -> case substApplyArgs c (cohEvidence k0 e0) arm es of
                    Refl -> SCaseUTuple
            SCaseUTupleCast d sl -> case e of
                ECaseUTuple (ECastR (EUTuple _ _ es) rco) _ arm -> case substApplyArgs c (cohEvidence k0 e0) arm (castUTupleElems Zero rco es) of
                    Refl -> case substCastUTupleElems c (cohEvidence k0 e0) Zero rco es of
                        Refl -> SCaseUTupleCast (rcoSubst sig c g g' k0 e0 rco sub d) (sameLenTysSubst c (cohEvidence k0 e0) sl)
            SCaseUSumScrut s -> case e of
                ECaseUSum scrut _ _ -> SCaseUSumScrut (stepSubst sig c g g' k0 e0 scrut sub s)
            SCaseUSum l -> SCaseUSum (lookupSubstE c (cohEvidence k0 e0) l)
            SCaseUSumCast d l -> case e of
                ECaseUSum (ECastR (EUSum _ _ _ _) rco) _ _ -> SCaseUSumCast (rcoSubst sig c g g' k0 e0 rco sub d) (lookupSubstE c (cohEvidence k0 e0) l)
            SCaseLitScrut st' -> case e of ECaseLit a _ _ _ _ -> SCaseLitScrut (stepSubst sig c g g' k0 e0 a sub st')
            SLitCase -> case e of
                ECaseLit (ELit l) _ keys arms def -> case substSubstE Zero c LEZero (cohEvidence k0 e0) (termRepl (ELit l)) (branchAt (findLit l keys) arms def) of
                    Refl -> case substBranchAt (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) (findLit l keys) arms def of
                        Refl -> SLitCase
            SLitCaseCast drco -> case e of
                ECaseLit (ECastR (ELit l) rco) _ keys arms def -> case substSubstE Zero c LEZero (cohEvidence k0 e0) (termRepl (ELit l)) (branchAt (findLit l keys) arms def) of
                    Refl -> case substBranchAt (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) (findLit l keys) arms def of
                        Refl -> SLitCaseCast (rcoSubst sig c g g' k0 e0 rco sub drco)
            SCaseScrut st' -> case e of ECase _ e1 _ _ -> SCaseScrut (stepSubst sig c g g' k0 e0 e1 sub st')
            SCase ready l -> case e of
                ECase _ (ECon _ _ _ ord xs kos es) _ alts -> case lookupVal alts l of
                    Is alt -> case substApplyOrd c (cohEvidence k0 e0) ord alt xs kos es of
                        Refl -> SCase (readySubst c (cohEvidence k0 e0) es ready) (lookupSubstE c (cohEvidence k0 e0) l)
            SCaseRScrut st' -> case e of ECaseR _ _ e1 _ _ _ -> SCaseRScrut (stepSubst sig c g g' k0 e0 e1 sub st')
            SCaseR ready l -> case e of
                ECaseR _ _ (ECon _ _ _ ord xs kos es) _ _ alts -> case lookupVal alts l of
                    Is alt -> case substApplyOrd c (cohEvidence k0 e0) ord alt xs kos es of
                        Refl -> SCaseR (readySubst c (cohEvidence k0 e0) es ready) (lookupSubstE c (cohEvidence k0 e0) l)
            SLet -> case e of
                ELet _ _ a b -> case substSubstE Zero c LEZero (cohEvidence k0 e0) (termRepl a) b of
                    Refl -> case substCohRepl c k0 e0 (CoRefl unitBody) a of
                        Refl -> SLet
            SFix -> case e of
                EFix t e1 -> case substSubstE Zero c LEZero (cohEvidence k0 e0) (termRepl (EFix t e1)) e1 of
                    Refl -> SFix
            SSizeOrdBeta -> case e of
                ESizeOrdApp (ESizeOrdLam _ b) ev -> case substSubstE Zero c LEZero (cohEvidence k0 e0) (sizeOrdRepl ev) b of
                    Refl -> SSizeOrdBeta
            SSizeSubBeta -> case e of
                ESizeSubApp (ESizeSubLam _ _ b) sc -> case substSubstE Zero c LEZero (cohEvidence k0 e0) (sizeSubRepl sc) b of
                    Refl -> SSizeSubBeta
            SSizeOrdAppL st' -> case e of ESizeOrdApp f _ -> SSizeOrdAppL (stepSubst sig c g g' k0 e0 f sub st')
            SSizeSubAppL st' -> case e of ESizeSubApp f _ -> SSizeSubAppL (stepSubst sig c g g' k0 e0 f sub st')
            SForceCong st' -> case e of EForce _ _ d -> SForceCong (stepSubst sig c g g' k0 e0 d sub st')
            SForceBeta -> SForceBeta
            SForceSubDelay vp -> case e of
                EForce j ev (ECoerceSize v (SubDelay _ _ _ _ _ _ pw)) ->
                    case substInstSizeSubDelay c k0 e0 pw j ev ur of
                        Refl -> SForceSubDelay (valueSubst sig c g g' k0 e0 v sub vp)
            SCoerceSizeRefl -> SCoerceSizeRefl
            SCoerceSizeTrans -> SCoerceSizeTrans
            SCoerceSizeCast -> SCoerceSizeCast
            SCoerceSizeCong eq st' -> case e of
                ECoerceSize e1 sc -> SCoerceSizeCong (needsEvalSizeSubSubst c (cohEvidence k0 e0) sc eq) (stepSubst sig c g g' k0 e0 e1 sub st')
            SCoerceSizeConCov ready ld lc -> case e of
                ECoerceSize (ECon _ _ tsA _ xs kos es) (SubCov _ _ pre post i j ev) -> case lookupVal sig ld of
                    Is (MkDecl _ cs) -> case lookupVal cs lc of
                        Is (MkCon slots) ->
                            let s = cohEvidence k0 e0
                                tsB = appendTys pre (j : post)
                             in case lenTysSubst c s post of
                                    Refl -> case substAppendTys c s pre (i : post) of
                                        Refl -> case substAppendTys c s pre (j : post) of
                                            Refl -> case substRevTys c s tsA of
                                                Refl -> case substRevTys c s tsB of
                                                    Refl -> case substTyArgs c s (revTys tsA) of
                                                        Refl -> case substTyArgs c s (revTys tsB) of
                                                            Refl -> case substPushSizeSubKos c k0 e0 ur VarCov (lenTys post) (tyArgs (revTys tsA)) (tyArgs (revTys tsB)) ev slots xs kos es of
                                                                Refl -> case substPushSizeSubEs c k0 e0 ur sig VarCov (lenTys post) (tyArgs (revTys tsA)) (tyArgs (revTys tsB)) ev slots xs kos es of
                                                                    Refl -> SCoerceSizeConCov (readySubst c s es ready) ld lc
            SCoerceSizeConContra ready ld lc -> case e of
                ECoerceSize (ECon _ _ tsA _ xs kos es) (SubContra _ _ pre post i j ev) -> case lookupVal sig ld of
                    Is (MkCoDecl _ cs) -> case lookupVal cs lc of
                        Is (MkCon slots) ->
                            let s = cohEvidence k0 e0
                                tsB = appendTys pre (j : post)
                             in case lenTysSubst c s post of
                                    Refl -> case substAppendTys c s pre (i : post) of
                                        Refl -> case substAppendTys c s pre (j : post) of
                                            Refl -> case substRevTys c s tsA of
                                                Refl -> case substRevTys c s tsB of
                                                    Refl -> case substTyArgs c s (revTys tsA) of
                                                        Refl -> case substTyArgs c s (revTys tsB) of
                                                            Refl -> case substPushSizeSubKos c k0 e0 ur VarContra (lenTys post) (tyArgs (revTys tsA)) (tyArgs (revTys tsB)) ev slots xs kos es of
                                                                Refl -> case substPushSizeSubEs c k0 e0 ur sig VarContra (lenTys post) (tyArgs (revTys tsA)) (tyArgs (revTys tsB)) ev slots xs kos es of
                                                                    Refl -> SCoerceSizeConContra (readySubst c s es ready) ld lc
            SCoerceSizeAppFun vp -> case e of
                EApp (ECoerceSize v _) _ -> SCoerceSizeAppFun (valueSubst sig c g g' k0 e0 v sub vp)
            SCloseCoCong st' -> case e of
                ECloseCo _ body -> case shiftCohEvidence Zero k0 e0 of
                    Refl ->
                        SCloseCoCong
                            (stepSubst sig (Succ c) (EType (kVal TSize) : g) (EType (kVal TSize) : g') (shiftRArg Zero k0) (shiftE Zero e0) body (under sig c g' sub) st')
            SCloseCoCon ready lp pma -> case e of
                ECloseCo (CCTCon _ pre post plans) (ECon _ _ _ ord xs kos es) -> case lookupVal plans lp of
                    Is plan ->
                        let s = cohEvidence k0 e0
                         in case substAppendTys c s pre (TSizeInfty : post) of
                                Refl -> case substPushCloseCoXs c s plan ord xs of
                                    Refl -> case substPushCloseCoKos c s plan ord kos of
                                        Refl -> case substPushCloseCoEs c s plan ord es of
                                            Refl -> case planMatchesArgsSubst c s (Succ c) (shiftRepl Zero s) plan ord xs kos es of
                                                Refl -> SCloseCoCon (readySubst (Succ c) (shiftRepl Zero s) es ready) (lookupSubstCloseCoPlans c s lp) pma
            SForceCloseCo vp -> case e of
                EForce j _ (ECloseCo _ body) ->
                    let s = cohEvidence k0 e0
                     in case shiftCohEvidence Zero k0 e0 of
                            Refl -> case substSubstE Zero c LEZero s (typeRepl (TSizeUp j)) body of
                                Refl -> case substCohRepl c k0 e0 (CoRefl unitBody) (unreflect (TSizeUp j)) of
                                    Refl -> case substUnreflect c k0 e0 (TSizeUp j) ur of
                                        Refl ->
                                            SForceCloseCo
                                                (valueSubst sig (Succ c) (EType (kVal TSize) : g) (EType (kVal TSize) : g') (shiftRArg Zero k0) (shiftE Zero e0) body (under sig c g' sub) vp)
            SAppCloseCo vp -> case e of
                EApp (ECloseCo _ body) arg -> case shiftCohEvidence Zero k0 e0 of
                    Refl -> case shiftSubstE Zero c LEZero (cohEvidence k0 e0) arg of
                        Refl ->
                            SAppCloseCo
                                (valueSubst sig (Succ c) (EType (kVal TSize) : g) (EType (kVal TSize) : g') (shiftRArg Zero k0) (shiftE Zero e0) body (under sig c g' sub) vp)
            SPushRSizeOrdAppLt drco -> case e of
                ESizeOrdApp (ECastR _ rco) _ -> SPushRSizeOrdAppLt (rcoSubst sig c g g' k0 e0 rco sub drco)
            SPushRSizeOrdAppLe drco -> case e of
                ESizeOrdApp (ECastR _ rco) _ -> SPushRSizeOrdAppLe (rcoSubst sig c g g' k0 e0 rco sub drco)
            SPushRSizeSubApp drco -> case e of
                ESizeSubApp (ECastR _ rco) _ -> SPushRSizeSubApp (rcoSubst sig c g g' k0 e0 rco sub drco)
            SPushRForce dv drco -> case e of
                EForce _ _ (ECastR v rco) -> SPushRForce (delayValSubst sig c g g' k0 e0 v sub dv) (rcoSubst sig c g g' k0 e0 rco sub drco)

-- | Coherent substitution preserves multi-step traces.
traceSubst ::
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (p :: Expr) ->
    SubstAtM m sig c g g' k0 e0 h ->
    StepsTo sig g p q ->
    StepsTo sig g' (substE c (cohEvidence k0 e0) p) (substE c (cohEvidence k0 e0) q)
traceSubst _ _ _ _ _ _ _ _ StarRefl = StarRefl
traceSubst sig c g g' k0 e0 p sub (StarStep s rest) = case stepTarget sig g p s of
    Is q -> StarStep (stepSubst sig c g g' k0 e0 p sub s) (traceSubst sig c g g' k0 e0 q sub rest)

{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE TypeAbstractions #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Context operations for the metatheory of the second kernel: retained
copies of erased values, lemmas on entries, the insertion of an entry,
lookups in the signature, and type reconstruction from a derivation.

See Note [Type reconstruction].
-}
module DHCore.Dep.Context (
    Is (..),
    Is2 (..),
    NoCoer (..),
    SizeOnlyCtx (..),
    sizeOnlyNoCoer (..),
    sizeOnlyNoTerm (..),
    sizeOnlyNoRet (..),
    sizeOnlyTypeLookup (..),
    sizeOnlyNoTypeR (..),
    sizeOnlyRelCtxNoCoer (..),
    relNoCoer (..),
    noCoerLookup (..),
    noRCoerLookup (..),
    noSizeOrdLookup (..),
    noSizeSubLookup (..),
    coerMask (..),
    AllAlmostDevoid,
    AllAlmostDevoidK,
    AllAlmostDevoidR,
    noCoerMask,
    noCoerDevoid,
    noCoerDevoidK,
    noCoerDevoidR,
    devoidLookup,
    devoidLookupR,
    lookupEntryUnique (..),
    lookupVal (..),
    entryAt (..),
    shiftShiftEntry (..),
    substShiftEntry (..),
    shiftSubstEntry (..),
    Insert (..),
    lookupWk (..),
    relShiftEntry (..),
    relSubstEntry (..),
    lookupRel (..),
    insertRel (..),
    Relax (..),
    relaxAll (..),
    relaxRel (..),
    RelaxLookup (..),
    lookupRelax (..),
    typeOfD (..),
    kindOfD (..),
    kcoEnds (..),
    coEnds (..),
    coEndsArgs (..),
    rcoEnds (..),
    rcoListEnds (..),
    rcoArgsEnds (..),
    subMultEnds (..),
    sizeOrdPredOfD (..),
    sizeSubEnds (..),
    SizeArrParts (..),
    sizeArrParts (..),
    DelayedParts (..),
    delayedParts (..),
    DelayedFullParts (..),
    delayedFullParts (..),
    slotVal (..),
    ArrParts (..),
    ArrFullParts (..),
    arrParts (..),
    arrFullParts (..),
    arrMode (..),
    PiParts (..),
    piParts (..),
    piMode (..),
    AllParts (..),
    allParts (..),
    allMode (..),
    CoArrParts (..),
    CoArrFullParts (..),
    RCoArrParts (..),
    coArrParts (..),
    coArrFullParts (..),
    rcoArrParts (..),
    ProParts (..),
    proParts (..),
    funParts (..),
    funMult (..),
    funMode (..),
    arrDom (..),
    arrResult (..),
    piDom (..),
    piBody (..),
    allBody (..),
    coArrL (..),
    rcoArrL (..),
    coArrR (..),
    rcoArrR (..),
    coArrBody (..),
    rcoArrBody (..),
    proArgs (..),
    isConSpineVal (..),
    applyArgsSplit (..),
    conPartsKArgs (..),
    conArgsKArgs (..),
    appendTysNil (..),
    applyTyArgsAppend (..),
    tConSpineAccApply (..),
    tConSpineConApp (..),
    tConSpineAccSound (..),
    tConSpineSound (..),
    wfDeclAt (..),
    wfAlgAt (..),
    wfConAt (..),
    RolesDeclAt (..),
    rolesDeclAt (..),
    rolesAlgAt (..),
    RolesNewAt (..),
    rolesNewAt (..),
    declKinds (..),
    algKinds (..),
    newKinds (..),
    fieldsVal (..),
    fieldsMultsVal (..),
    multProdVal (..),
    slotMultsPis (..),
    fieldMultsPis (..),
    entryKindShift (..),
) where

import DHCore.Arith (LE (..), shiftVarShiftVarE)
import DHCore.Dep.AlmostDevoid (
    AllFalseMask (..),
    DevoidCo (..),
    DevoidKCo (..),
    DevoidRCo (..),
    devoidAllFalse,
    devoidKAllFalse,
    devoidRAllFalse,
    lookupMask (..),
 )
import DHCore.Dep.Ends (pushEsOrdR (..), pushKosOrdR (..), pushXsOrdR (..))
import DHCore.Dep.Family.Equation (FamilyRule (..), executableRules (..), patternArgs (..))
import DHCore.Dep.Lemmas hiding (shiftShiftK, shiftShiftTy)
import DHCore.Dep.Prim.Ops (primOp1ResTy (..), primOp2ResTy (..))
import DHCore.Dep.Retained
import DHCore.Dep.Sig (MultProd (..), instSlotAt (..), slotOrder (..))
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import DHCore.Type (shiftVar (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)
import GHC.Tuple (Tuple2)

{- Note [Type reconstruction]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The lemmas of "DHCore.Dep.Lemmas" recurse on types, so they take types as
retained arguments, but the types in a derivation are erased indices.
'typeOfD' computes the type of an expression from its derivation, with the
context and the expression as retained arguments, and 'coEnds' computes the
two types of a coercion. Each rule gives its result from the types of its
premises.
-}

-- | A context with no coercion or size-evidence variable entries.
type NoCoer :: List Entry -> Type
data NoCoer g where
    NCNil :: NoCoer []
    NCType :: NoCoer g -> NoCoer (EType k : g)
    NCTerm :: NoCoer g -> NoCoer (ETerm a : g)
    NCRet :: NoCoer g -> NoCoer (ERet a : g)
    NCTypeR :: NoCoer g -> NoCoer (ETypeR d : g)

-- | A context containing only size type variables @EType (KVal TSize)@.
type SizeOnlyCtx :: List Entry -> Type
data SizeOnlyCtx g where
    SCNil :: SizeOnlyCtx []
    SCCons :: SizeOnlyCtx g -> SizeOnlyCtx (EType (KVal TSize) : g)

-- | Every size-only context is coercion-free.
sizeOnlyNoCoer :: SizeOnlyCtx g -> NoCoer g
sizeOnlyNoCoer SCNil = NCNil
sizeOnlyNoCoer (SCCons sc) = NCType (sizeOnlyNoCoer sc)

-- | The relevant form of a size-only context is coercion-free.
sizeOnlyRelCtxNoCoer :: SizeOnlyCtx g -> NoCoer (relCtx g)
sizeOnlyRelCtxNoCoer SCNil = NCNil
sizeOnlyRelCtxNoCoer (SCCons sc) = NCTypeR (sizeOnlyRelCtxNoCoer sc)

-- | Making a coercion-free context relevant keeps it coercion-free.
relNoCoer :: foreach (g :: List Entry) -> NoCoer g -> NoCoer (relCtx g)
relNoCoer [] NCNil = NCNil
relNoCoer (EType (KTy KClassSort _) : g) (NCType nc) = NCType (relNoCoer g nc)
relNoCoer (EType (KTy (KClassVal _) _) : g) (NCType nc) = NCTypeR (relNoCoer g nc)
relNoCoer (EType (KFun _ _ _) : g) (NCType nc) = NCType (relNoCoer g nc)
relNoCoer (EType (KCoFun _ _ _) : g) (NCType nc) = NCType (relNoCoer g nc)
relNoCoer (ETerm _ : g) (NCTerm nc) = NCTerm (relNoCoer g nc)
relNoCoer (ERet _ : g) (NCRet nc) = NCRet (relNoCoer g nc)
relNoCoer (ETypeR _ : g) (NCTypeR nc) = NCTypeR (relNoCoer g nc)

-- | A size-only context has no term variable entries.
sizeOnlyNoTerm :: foreach (g :: List Entry) -> SizeOnlyCtx g -> LookupEntry g x (ETerm a) -> b
sizeOnlyNoTerm [] SCNil l = case l of {}
sizeOnlyNoTerm (_ : g') (SCCons sc) (EThere l') = case entryAt g' l' of
    Is (ETerm _) -> sizeOnlyNoTerm g' sc l'

-- | A size-only context has no retained variable entries.
sizeOnlyNoRet :: foreach (g :: List Entry) -> SizeOnlyCtx g -> LookupEntry g x (ERet a) -> b
sizeOnlyNoRet [] SCNil l = case l of {}
sizeOnlyNoRet (_ : g') (SCCons sc) (EThere l') = case entryAt g' l' of
    Is (ERet _) -> sizeOnlyNoRet g' sc l'

{- Note [Lookup in a size-only context]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Check the shift equation for the concrete size entry once. The lookup
induction uses a variable entry and a proof that shifting it is the identity.
StableEntry keeps the concrete shift out of the type at the specialization.
Keep the adapters separate so the simplifier does not copy the proof into
both branches. The successor branch still inspects the selected entry.
-}

-- | A context with the same entry at every position.
type Uniform :: Entry -> List Entry -> Type
data Uniform e g where
    UNil :: Uniform e []
    UCons :: Uniform e g -> Uniform e (e : g)

-- | An entry with an explicit proof that a shift preserves it.
type StableEntry :: Entry -> Type
data StableEntry e where
    StableEntry :: (shiftEntry Zero e :~: e) -> StableEntry e

-- | Identify the lookup result using the given equality for a shift.
uniformLookup :: StableEntry e -> Uniform e g -> LookupEntry g x a -> a :~: e
uniformLookup _ UNil l = case l of {}
uniformLookup stable (UCons _) EHere = case stable of
    StableEntry shiftEq -> shiftEq
uniformLookup stable (UCons tailUniform) (EThere below) =
    case uniformLookup stable tailUniform below of
        Refl -> case stable of
            StableEntry shiftEq -> shiftEq

-- | Convert a size-only context to a uniform context.
sizeOnlyUniform :: foreach (g :: List Entry) -> SizeOnlyCtx g -> Uniform (EType (KVal TSize)) g
sizeOnlyUniform [] SCNil = UNil
sizeOnlyUniform (_ : g) (SCCons below) = UCons (sizeOnlyUniform g below)

-- | Shifting the size-only entry leaves that entry unchanged.
shiftSizeEntry :: shiftEntry Zero (EType (KVal TSize)) :~: EType (KVal TSize)
shiftSizeEntry = Refl
{-# NOINLINE shiftSizeEntry #-}

-- | The stability proof with the concrete shift hidden from consumers.
sizeStable :: StableEntry (EType (KVal TSize))
sizeStable = StableEntry shiftSizeEntry
{-# NOINLINE sizeStable #-}

-- | Recover the kind of a size-only context entry.
uniformSizeLookupKind :: foreach (g :: List Entry) -> SizeOnlyCtx g -> LookupEntry g x (EType k) -> k :~: KVal TSize
uniformSizeLookupKind g sc l = case uniformLookup sizeStable (sizeOnlyUniform g sc) l of
    Refl -> Refl
{-# NOINLINE uniformSizeLookupKind #-}

-- | Every type variable in a size-only context has kind @KVal TSize@.
sizeOnlyTypeLookup :: foreach (g :: List Entry) -> SizeOnlyCtx g -> LookupEntry g x (EType k) -> k :~: KVal TSize
sizeOnlyTypeLookup [] SCNil l = case l of {}
sizeOnlyTypeLookup g@(_ : _) sc@(SCCons _) l@EHere = uniformSizeLookupKind g sc l
sizeOnlyTypeLookup g@(_ : g') sc@(SCCons _) l@(EThere below) = case entryAt g' below of
    Is (EType _) -> uniformSizeLookupKind g sc l

-- | A size-only context has no relevant type variable entries.
sizeOnlyNoTypeR :: foreach (g :: List Entry) -> SizeOnlyCtx g -> LookupEntry g x (ETypeR a) -> b
sizeOnlyNoTypeR [] SCNil l = case l of {}
sizeOnlyNoTypeR (_ : g') (SCCons sc) (EThere l') = case entryAt g' l' of
    Is (ETypeR _) -> sizeOnlyNoTypeR g' sc l'

-- | Split a coercion-free context into its shifted head and its tail.
shiftNoCoerCons :: NoCoer (en : g) -> Tuple2 (NoCoer [shiftEntry Zero en]) (NoCoer g)
shiftNoCoerCons (NCType nc) = (NCType NCNil, nc)
shiftNoCoerCons (NCTerm nc) = (NCTerm NCNil, nc)
shiftNoCoerCons (NCRet nc) = (NCRet NCNil, nc)
shiftNoCoerCons (NCTypeR nc) = (NCTypeR NCNil, nc)

{- Note [Demand in coercion-free lookup]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Keep the projection in 'shiftSelected' out of the recursive case. The
independent kernel allocates less when it checks this smaller branch.

Keep the case on 'entryAt' and the bang on the retained entry in
'noCoerEntryAt'. The caller must inspect the entry before it evaluates
the recursive proof. Moving both checks into the helper changed which
exception the optimized code reported when both inputs failed.
-}

-- | Return the shifted singleton proof. See Note [Demand in coercion-free lookup].
shiftSelected :: NoCoer [en] -> NoCoer [shiftEntry Zero en]
shiftSelected nc = case shiftNoCoerCons nc of
    (shifted, _) -> shifted
{-# NOINLINE shiftSelected #-}

-- | A lookup in a coercion-free context gives a coercion-free entry.
noCoerEntryAt :: foreach (g :: List Entry) -> NoCoer g -> LookupEntry g x en -> NoCoer [en]
noCoerEntryAt [] NCNil l = case l of {}
noCoerEntryAt (_ : g) nc l = case shiftNoCoerCons nc of
    (here, rest) -> case l of
        EHere -> here
        EThere below -> case entryAt g below of
            Is !_ -> shiftSelected (noCoerEntryAt g rest below)

-- | A context with no 'ECoer' entries cannot satisfy a coercion lookup.
noCoerLookup ::
    foreach (g :: List Entry) ->
    NoCoer g ->
    LookupEntry g x (ECoer t1 t2) ->
    a
noCoerLookup g nc l = case noCoerEntryAt g nc l of {}

noRCoerLookup ::
    foreach (g :: List Entry) ->
    NoCoer g ->
    LookupEntry g x (ECoerR t1 t2) ->
    a
noRCoerLookup g nc l = case noCoerEntryAt g nc l of {}

-- | A coercion-free context cannot satisfy a size-order evidence lookup.
noSizeOrdLookup ::
    foreach (g :: List Entry) ->
    NoCoer g ->
    LookupEntry g x (ESizeOrd p) ->
    a
noSizeOrdLookup g nc l = case noCoerEntryAt g nc l of {}

-- | A coercion-free context cannot satisfy a size-subtyping evidence lookup.
noSizeSubLookup ::
    foreach (g :: List Entry) ->
    NoCoer g ->
    LookupEntry g x (ESizeSub t1 t2) ->
    a
noSizeSubLookup g nc l = case noCoerEntryAt g nc l of {}

-- | Boolean mask marking 'ECoer' and 'ECoerR' entries of a context.
coerMask :: List Entry -> List Bool
coerMask [] = []
coerMask (ECoer _ _ : g) = True : coerMask g
coerMask (ECoerR _ _ : g) = True : coerMask g
coerMask (EType _ : g) = False : coerMask g
coerMask (ETerm _ : g) = False : coerMask g
coerMask (ERet _ : g) = False : coerMask g
coerMask (ETypeR _ : g) = False : coerMask g
coerMask (ESizeOrd _ : g) = False : coerMask g
coerMask (ESizeSub _ _ : g) = False : coerMask g

-- | A nominal coercion is almost devoid of every coercion variable in @g@.
type AllAlmostDevoid g co = DevoidCo (coerMask g) co

-- | A kind coercion is almost devoid of every coercion variable in @g@.
type AllAlmostDevoidK g kco = DevoidKCo (coerMask g) kco

-- | A representational coercion is almost devoid of every coercion variable in @g@.
type AllAlmostDevoidR g rco = DevoidRCo (coerMask g) rco

-- | A 'NoCoer' context produces an all-false 'coerMask'.
noCoerMask :: NoCoer g -> AllFalseMask (coerMask g)
noCoerMask NCNil = AFNil
noCoerMask (NCType nc) = AFCons (noCoerMask nc)
noCoerMask (NCTerm nc) = AFCons (noCoerMask nc)
noCoerMask (NCRet nc) = AFCons (noCoerMask nc)
noCoerMask (NCTypeR nc) = AFCons (noCoerMask nc)

-- | Every nominal coercion is almost devoid of all coercion variables in a 'NoCoer' context.
noCoerDevoid :: foreach (g :: List Entry) -> NoCoer g -> foreach (co :: Co) -> AllAlmostDevoid g co
noCoerDevoid g nc co = devoidAllFalse (coerMask g) co (noCoerMask nc)

-- | Every kind coercion is almost devoid of all coercion variables in a 'NoCoer' context.
noCoerDevoidK :: foreach (g :: List Entry) -> NoCoer g -> foreach (kco :: KCo) -> AllAlmostDevoidK g kco
noCoerDevoidK g nc kco = devoidKAllFalse (coerMask g) kco (noCoerMask nc)

-- | Every representational coercion is almost devoid of all coercion variables in a 'NoCoer' context.
noCoerDevoidR :: foreach (g :: List Entry) -> NoCoer g -> foreach (rco :: RCo) -> AllAlmostDevoidR g rco
noCoerDevoidR g nc rco = devoidRAllFalse (coerMask g) rco (noCoerMask nc)

-- | The mask bit for one entry.
type EntryBit en = lookupMask (coerMask [en]) Zero

-- | Expose the head bit using the entry shifted into its context.
coerMaskCons :: foreach (en :: Entry) (g :: List Entry) -> coerMask (en : g) :~: (EntryBit (shiftEntry Zero en) : coerMask g)
coerMaskCons (EType _) _ = Refl
coerMaskCons (ETerm _) _ = Refl
coerMaskCons (ERet _) _ = Refl
coerMaskCons (ETypeR _) _ = Refl
coerMaskCons (ECoer _ _) _ = Refl
coerMaskCons (ECoerR _ _) _ = Refl
coerMaskCons (ESizeOrd _) _ = Refl
coerMaskCons (ESizeSub _ _) _ = Refl

-- | Shifting an entry preserves its mask bit.
shiftEntryBit :: foreach (en :: Entry) -> EntryBit en :~: EntryBit (shiftEntry Zero en)
shiftEntryBit en = case coerMaskCons en [] of
    Refl -> Refl

-- | Carry the selected entry and defer its mask proof until after inspection.
type MaskedLookup :: List Entry -> Nat -> Entry -> Type
data MaskedLookup g x en where
    MaskedLookup :: foreach (en :: Entry) -> lookupMask (coerMask g) x :~: EntryBit en -> MaskedLookup g x en

-- | Recover the selected entry and its mask bit in one lookup.
lookupEntryMask :: foreach (g :: List Entry) -> LookupEntry g x en -> MaskedLookup g x en
lookupEntryMask [] l = case l of {}
lookupEntryMask (en : g) EHere =
    MaskedLookup (shiftEntry Zero en) (case coerMaskCons en g of Refl -> Refl)
lookupEntryMask (en : g) (EThere l) = case lookupEntryMask g l of
    MaskedLookup hit eq ->
        MaskedLookup (shiftEntry Zero hit) (case coerMaskCons en g of Refl -> case eq of Refl -> shiftEntryBit hit)

-- | Inspect the first entry before starting the lookup.
demandEntryMask :: foreach (g :: List Entry) -> LookupEntry g x en -> MaskedLookup g x en
demandEntryMask [] l = case l of {}
demandEntryMask g@(en : rest) l = case coerMaskCons en rest of
    Refl -> lookupEntryMask g l

-- | A lookup of 'ECoer' contradicts @lookupMask (coerMask g) x :~: False@.
devoidLookup ::
    foreach (g :: List Entry) ->
    LookupEntry g x (ECoer t1 t2) ->
    lookupMask (coerMask g) x :~: False ->
    a
devoidLookup g l eq = case demandEntryMask g l of
    MaskedLookup (ECoer _ _) Refl -> case eq of {}

-- | A lookup of 'ECoerR' contradicts @lookupMask (coerMask g) x :~: False@.
devoidLookupR ::
    foreach (g :: List Entry) ->
    LookupEntry g x (ECoerR t1 t2) ->
    lookupMask (coerMask g) x :~: False ->
    a
devoidLookupR g l eq = case demandEntryMask g l of
    MaskedLookup (ECoerR _ _) Refl -> case eq of {}

-- | Context lookup is deterministic at every position.
lookupEntryUnique :: LookupEntry g x e1 -> LookupEntry g x e2 -> e1 :~: e2
lookupEntryUnique EHere EHere = Refl
lookupEntryUnique (EThere l1) (EThere l2) = case lookupEntryUnique l1 l2 of Refl -> Refl

-- | The entry of a lookup, as a retained value.
entryAt :: foreach (g :: List Entry) -> LookupEntry g x en -> Is en
entryAt (b : _) EHere = Is (shiftEntry Zero b)
entryAt (_ : g) (EThere l) = case entryAt g l of
    Is en -> Is (shiftEntry Zero en)
entryAt [] l = case l of {}

{- | 'shiftShiftTy' on an entry.
See Note [Direct shift commutation].
-}
shiftShiftEntry ::
    forall (i :: Nat) (c :: Nat).
    LE i c ->
    foreach (en :: Entry) ->
    shiftEntry (Succ c) (shiftEntry i en) :~: shiftEntry i (shiftEntry c en)
shiftShiftEntry le (EType k) = case shiftShiftK le k of
    Refl -> Refl
shiftShiftEntry le (ETerm a) = case shiftShiftTy le a of
    Refl -> Refl
shiftShiftEntry le (ERet a) = case shiftShiftTy le a of
    Refl -> Refl
shiftShiftEntry le (ECoer t1 t2) = case shiftShiftTy le t1 of
    Refl -> case shiftShiftTy le t2 of
        Refl -> Refl
shiftShiftEntry le (ECoerR t1 t2) = case shiftShiftTy le t1 of
    Refl -> case shiftShiftTy le t2 of
        Refl -> Refl
shiftShiftEntry le (ETypeR a) = case shiftShiftTy le a of
    Refl -> Refl
shiftShiftEntry le (ESizeOrd p) = case shiftShiftTy le p of
    Refl -> Refl
shiftShiftEntry le (ESizeSub a b) = case shiftShiftTy le a of
    Refl -> case shiftShiftTy le b of
        Refl -> Refl

-- | 'substShiftTy' on an entry.
substShiftEntry ::
    foreach (c :: Nat) (s :: Repl) (en :: Entry) ->
    substEntry c s (shiftEntry c en) :~: en
substShiftEntry c s (EType k) = case substShiftK c s k of
    Refl -> Refl
substShiftEntry c s (ETerm a) = case substShiftTy c s a of
    Refl -> Refl
substShiftEntry c s (ERet a) = case substShiftTy c s a of
    Refl -> Refl
substShiftEntry c s (ECoer t1 t2) = case substShiftTy c s t1 of
    Refl -> case substShiftTy c s t2 of
        Refl -> Refl
substShiftEntry c s (ECoerR t1 t2) = case substShiftTy c s t1 of
    Refl -> case substShiftTy c s t2 of
        Refl -> Refl
substShiftEntry c s (ETypeR a) = case substShiftTy c s a of
    Refl -> Refl
substShiftEntry c s (ESizeOrd p) = case substShiftTy c s p of
    Refl -> Refl
substShiftEntry c s (ESizeSub a b) = case substShiftTy c s a of
    Refl -> case substShiftTy c s b of
        Refl -> Refl

-- | 'shiftSubstTy' on an entry.
shiftSubstEntry ::
    foreach (i :: Nat) (c :: Nat) ->
    LE i c ->
    foreach (s :: Repl) (en :: Entry) ->
    substEntry (Succ c) (shiftRepl i s) (shiftEntry i en) :~: shiftEntry i (substEntry c s en)
shiftSubstEntry i c le s (EType k) = case shiftSubstK i c le s k of
    Refl -> Refl
shiftSubstEntry i c le s (ETerm a) = case shiftSubstTy i c le s a of
    Refl -> Refl
shiftSubstEntry i c le s (ERet a) = case shiftSubstTy i c le s a of
    Refl -> Refl
shiftSubstEntry i c le s (ECoer t1 t2) = case shiftSubstTy i c le s t1 of
    Refl -> case shiftSubstTy i c le s t2 of
        Refl -> Refl
shiftSubstEntry i c le s (ECoerR t1 t2) = case shiftSubstTy i c le s t1 of
    Refl -> case shiftSubstTy i c le s t2 of
        Refl -> Refl
shiftSubstEntry i c le s (ETypeR a) = case shiftSubstTy i c le s a of
    Refl -> Refl
shiftSubstEntry i c le s (ESizeOrd p) = case shiftSubstTy i c le s p of
    Refl -> Refl
shiftSubstEntry i c le s (ESizeSub a b) = case shiftSubstTy i c le s a of
    Refl -> case shiftSubstTy i c le s b of
        Refl -> Refl

{- | @Insert c en g g'@: @g'@ is @g@ with the entry @en@ at position @c@. The
types of @en@ are relative to the entries of @g@ below position @c@; the
entries above it get a gap at their position. See Note [Contexts are
telescopes] in "DHCore.Dep.Typing".
-}
type Insert :: Nat -> Entry -> List Entry -> List Entry -> Type
data Insert c en g g' where
    InsZ :: Insert Zero en g (en : g)
    InsS :: Insert c en g g' -> Insert (Succ c) en (b : g) (shiftEntry c b : g')

{- Note [Single-pass weakening and relevance lookups]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'lookupWk' and 'lookupRel' previously called 'entryAt' at each 'EThere' step,
shifting the target entry O(c * k) or O(k^2) times. 'lookupWkWith' and
'lookupRelWith' return the retained entry alongside the resulting lookup so
each step shifts once. 'lookupWk' keeps an O(1) fast path at 'InsZ'.
-}

-- | A weakened lookup paired with its retained original entry.
type LookupWkWith :: Nat -> List Entry -> Nat -> Entry -> Type
data LookupWkWith c g' x e where
    LookupWkWith :: Is e -> LookupEntry g' (shiftVar c x) (shiftEntry c e) -> LookupWkWith c g' x e

-- | Move a lookup past an inserted entry in one traversal.
lookupWkWith ::
    forall c en g' x e.
    foreach (g :: List Entry) ->
    Insert c en g g' ->
    LookupEntry g x e ->
    LookupWkWith c g' x e
lookupWkWith g ins l = case ins of
    InsZ -> case entryAt g l of
        Is e0 -> LookupWkWith (Is e0) (EThere l)
    InsS (ins' :: Insert c0 en g0 g0') -> case g of
        b : g1 -> case l of
            EHere -> case shiftShiftEntry (LEZero :: LE Zero c0) b of
                Refl -> LookupWkWith (Is (shiftEntry Zero b)) EHere
            EThere l' -> case lookupWkWith g1 ins' l' of
                LookupWkWith (Is e0) l'' -> case shiftShiftEntry (LEZero :: LE Zero c0) e0 of
                    Refl -> LookupWkWith (Is (shiftEntry Zero e0)) (EThere l'')

{- | A lookup moves past an inserted entry.
See Note [Single-pass weakening and relevance lookups].
-}
lookupWk ::
    forall c en g' x e.
    foreach (g :: List Entry) ->
    Insert c en g g' ->
    LookupEntry g x e ->
    LookupEntry g' (shiftVar c x) (shiftEntry c e)
lookupWk _ InsZ l = EThere l
lookupWk g ins@(InsS _) l = case lookupWkWith g ins l of
    LookupWkWith _ l' -> l'

-- | 'relEntry' commutes with a shift. See Note [Relevance in types] in "DHCore.Dep.Typing".
relShiftEntry :: forall (c :: Nat). foreach (en :: Entry) -> relEntry (shiftEntry c en) :~: shiftEntry c (relEntry en)
relShiftEntry (EType (KTy KClassSort _)) = Refl
relShiftEntry (EType (KTy (KClassVal _) _)) = Refl
relShiftEntry (EType (KFun _ _ _)) = Refl
relShiftEntry (EType (KCoFun _ _ _)) = Refl
relShiftEntry (ETerm _) = Refl
relShiftEntry (ERet _) = Refl
relShiftEntry (ECoer _ _) = Refl
relShiftEntry (ECoerR _ _) = Refl
relShiftEntry (ETypeR _) = Refl
relShiftEntry (ESizeOrd _) = Refl
relShiftEntry (ESizeSub _ _) = Refl

-- | 'relEntry' commutes with a substitution.
relSubstEntry :: foreach (c :: Nat) (s :: Repl) (en :: Entry) -> relEntry (substEntry c s en) :~: substEntry c s (relEntry en)
relSubstEntry _ _ (EType (KTy KClassSort _)) = Refl
relSubstEntry _ _ (EType (KTy (KClassVal _) _)) = Refl
relSubstEntry _ _ (EType (KFun _ _ _)) = Refl
relSubstEntry _ _ (EType (KCoFun _ _ _)) = Refl
relSubstEntry _ _ (ETerm _) = Refl
relSubstEntry _ _ (ERet _) = Refl
relSubstEntry _ _ (ECoer _ _) = Refl
relSubstEntry _ _ (ECoerR _ _) = Refl
relSubstEntry _ _ (ETypeR _) = Refl
relSubstEntry _ _ (ESizeOrd _) = Refl
relSubstEntry _ _ (ESizeSub _ _) = Refl

-- | A relevance lookup paired with its retained original entry.
type LookupRelWith :: List Entry -> Nat -> Entry -> Type
data LookupRelWith g x en where
    LookupRelWith :: Is en -> LookupEntry (relCtx g) x (relEntry en) -> LookupRelWith g x en

-- | Move a lookup into @Rel(Γ)@ in one traversal.
lookupRelWith :: foreach (g :: List Entry) -> LookupEntry g x en -> LookupRelWith g x en
lookupRelWith (b : _) EHere = case relShiftEntry @Zero b of
    Refl -> LookupRelWith (Is (shiftEntry Zero b)) EHere
lookupRelWith (_ : g) (EThere l) = case lookupRelWith g l of
    LookupRelWith (Is en) l' -> case relShiftEntry @Zero en of
        Refl -> LookupRelWith (Is (shiftEntry Zero en)) (EThere l')
lookupRelWith [] l = case l of {}

{- | A lookup in @Rel(Γ)@ finds the relevant form of the entry.
See Note [Single-pass weakening and relevance lookups].
-}
lookupRel :: foreach (g :: List Entry) -> LookupEntry g x en -> LookupEntry (relCtx g) x (relEntry en)
lookupRel g l = case lookupRelWith g l of
    LookupRelWith _ l' -> l'

-- | An insertion in @Rel(Γ)@ inserts the relevant form of the entry.
insertRel :: forall c en g'. foreach (g :: List Entry) -> Insert c en g g' -> Insert c (relEntry en) (relCtx g) (relCtx g')
insertRel g ins = case ins of
    InsZ -> InsZ
    InsS (ins' :: Insert c0 en g0 g0') -> case g of
        b : g1 -> case relShiftEntry @c0 b of
            Refl -> InsS (insertRel g1 ins')

{- | @Relax g g'@: @g'@ is @g@ with some type variables of index kinds in
their relevant form. A derivation in @g@ holds in @g'@ ('relWk' in
"DHCore.Dep.Rel"). The relation is more general than @g' = relCtx g@,
because the binders of the derivation stay irrelevant.
-}
type Relax :: List Entry -> List Entry -> Type
data Relax g g' where
    RNil :: Relax [] []
    RSame :: Relax g g' -> Relax (en : g) (en : g')
    RRel :: Relax g g' -> Relax (EType (KTy (KClassVal h) a) : g) (ETypeR a : g')

-- | A context relaxes to its relevant form.
relaxAll :: foreach (g :: List Entry) -> Relax g (relCtx g)
relaxAll [] = RNil
relaxAll (EType (KTy KClassSort _) : g) = RSame (relaxAll g)
relaxAll (EType (KTy (KClassVal _) _) : g) = RRel (relaxAll g)
relaxAll (EType (KFun _ _ _) : g) = RSame (relaxAll g)
relaxAll (EType (KCoFun _ _ _) : g) = RSame (relaxAll g)
relaxAll (ETerm _ : g) = RSame (relaxAll g)
relaxAll (ERet _ : g) = RSame (relaxAll g)
relaxAll (ECoer _ _ : g) = RSame (relaxAll g)
relaxAll (ECoerR _ _ : g) = RSame (relaxAll g)
relaxAll (ETypeR _ : g) = RSame (relaxAll g)
relaxAll (ESizeOrd _ : g) = RSame (relaxAll g)
relaxAll (ESizeSub _ _ : g) = RSame (relaxAll g)

-- | Two related contexts have the same relevant form.
relaxRel :: Relax g g' -> relCtx g :~: relCtx g'
relaxRel RNil = Refl
relaxRel (RSame r) = case relaxRel r of
    Refl -> Refl
relaxRel (RRel r) = case relaxRel r of
    Refl -> Refl

-- | A lookup in a relaxed context: the same entry, or its relevant form.
type RelaxLookup :: List Entry -> Nat -> Entry -> Type
data RelaxLookup g' x en where
    RLSame :: LookupEntry g' x en -> RelaxLookup g' x en
    RLRel :: LookupEntry g' x (ETypeR a) -> RelaxLookup g' x (EType (KTy (KClassVal h) a))

{- Note [Shifted entries in relaxed lookup]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Check the compatibility of shifting and promoting an entry once. At the
head and successor, the lookup uses this same witness with the selected
entry indices. The witness does not depend on a run-time argument.
-}

-- | Relate a type entry to its relevant form.
type EntryPromotion :: Entry -> Entry -> Type
data EntryPromotion before after where
    EntryPromotion :: EntryPromotion (EType (KTy (KClassVal h) a)) (ETypeR a)

-- | The relation is preserved by shifting both entries at zero.
shiftEntryPromotion :: EntryPromotion before after -> EntryPromotion (shiftEntry Zero before) (shiftEntry Zero after)
shiftEntryPromotion EntryPromotion = EntryPromotion
{-# NOINLINE shiftEntryPromotion #-}

-- | Turn a lookup of the relevant entry into a relaxed lookup.
promotedLookup :: EntryPromotion before after -> LookupEntry g x after -> RelaxLookup g x before
promotedLookup EntryPromotion l = RLRel l
{-# NOINLINE promotedLookup #-}

-- | A lookup moves to a relaxed context.
lookupRelax :: Relax g g' -> LookupEntry g x en -> RelaxLookup g' x en
lookupRelax r EHere = case r of
    RSame _ -> RLSame EHere
    RRel @_ @_ @h @a _ ->
        promotedLookup
            (shiftEntryPromotion (EntryPromotion :: EntryPromotion (EType (KTy (KClassVal h) a)) (ETypeR a)))
            EHere
lookupRelax r (EThere l) = case r of
    RSame r' -> there (lookupRelax r' l)
    RRel r' -> there (lookupRelax r' l)

-- | Move a relaxed lookup past one more entry.
there :: RelaxLookup g' x en -> RelaxLookup (b : g') (Succ x) (shiftEntry Zero en)
there (RLSame l) = RLSame (EThere l)
there (RLRel @_ @_ @a @h l) =
    promotedLookup
        (shiftEntryPromotion (EntryPromotion :: EntryPromotion (EType (KTy (KClassVal h) a)) (ETypeR a)))
        (EThere l)

-- | The type of a term variable, as a retained value.
termTypeAt :: forall x a. foreach (g :: List Entry) -> LookupEntry g x (ETerm a) -> Is a
termTypeAt g l = case entryAt g l of
    Is (ETerm a') -> Is a'

-- | The type of a retained variable, as a retained value.
retTypeAt :: forall x a. foreach (g :: List Entry) -> LookupEntry g x (ERet a) -> Is a
retTypeAt g l = case entryAt g l of
    Is (ERet a') -> Is a'

-- | The two types of a coercion variable, as retained values.
coVarEnds :: forall x t1 t2. foreach (g :: List Entry) -> LookupEntry g x (ECoer t1 t2) -> Is2 t1 t2
coVarEnds g l = case entryAt g l of
    Is (ECoer u1 u2) -> Is2 u1 u2

rcoVarEnds :: forall x t1 t2. foreach (g :: List Entry) -> LookupEntry g x (ECoerR t1 t2) -> Is2 t1 t2
rcoVarEnds g l = case entryAt g l of
    Is (ECoerR u1 u2) -> Is2 u1 u2

-- | The type of a relevant type variable, as a retained value.
relTypeAt :: forall x a. foreach (g :: List Entry) -> LookupEntry g x (ETypeR a) -> Is a
relTypeAt g l = case entryAt g l of
    Is (ETypeR a') -> Is a'

-- | The predicate of a size-ordering evidence variable, as a retained value.
sizeOrdTypeAt :: forall x p. foreach (g :: List Entry) -> LookupEntry g x (ESizeOrd p) -> Is p
sizeOrdTypeAt g l = case entryAt g l of
    Is (ESizeOrd p') -> Is p'

-- | The endpoints of a size-subtyping evidence variable, as retained values.
sizeSubEndsAt :: forall x a b. foreach (g :: List Entry) -> LookupEntry g x (ESizeSub a b) -> Is2 a b
sizeSubEndsAt g l = case entryAt g l of
    Is (ESizeSub a' b') -> Is2 a' b'

{- | The type of an expression, from its derivation. See Note [Type
reconstruction].
-}
typeOfD :: foreach (sig :: Sig) (g :: List Entry) (e :: Expr) -> HasTypeM m sig g e a -> Is a
typeOfD _ _ (EMatch _) TyMatch = Is TMatchability
typeOfD _ _ EMultOne TyMultOne = Is TMultiplicity
typeOfD _ _ EMultMany TyMultMany = Is TMultiplicity
typeOfD _ _ (EMultMul _ _) (TyMultMul _ _) = Is TMultiplicity
typeOfD _ _ ESize0 TySize0 = Is TSize
typeOfD _ _ (ESizeUp _) (TySizeUp _) = Is TSize
typeOfD _ _ (ESizeMax _ _) (TySizeMax _ _) = Is TSize
typeOfD _ _ (ESizeFin _) (TySizeFin _) = Is TExtSize
typeOfD _ _ ESizeInfty TySizeInfty = Is TExtSize
typeOfD _ g (EVar _) (TyVar l) = termTypeAt g l
typeOfD _ g (EVar _) (TyVarR l) = retTypeAt g l
typeOfD _ g (EVar _) (TyVarTR l) = relTypeAt g l
typeOfD sig g (ELam tm mp a body) (TyLam _ _ ka d _ (RuntimeType _ kb)) = case kindOfD sig g a ka of
    Is (KTy KClassSort h1) -> case typeOfD sig (ETerm a : g) body d of
        Is b -> case kindOfD sig g (lowerTy b) kb of
            Is (KTy KClassSort h2) -> Is (TArr tm (TTm (EMatch Unmatchable)) mp h1 h2 a (lowerTy b))
typeOfD sig g (ELamR tm vis mp a body) (TyLamR _ _ _ d) = case typeOfD sig (ERet a : g) body d of
    Is b -> Is (mkRetFun tm vis mp a b)
typeOfD sig g (EApp f _) (TyApp df _) = arrResult (typeOfD sig g f df)
typeOfD sig g (EApp f e) (TyAppR df _) = case piBody (typeOfD sig g f df) of
    Is b -> Is (instTm b e)
typeOfD sig g (ETLam tm k body) (TyTLam _ _ d) = case typeOfD sig (EType k : g) body d of
    Is b -> Is (TAll tm (TTm (EMatch Unmatchable)) k b)
typeOfD sig g (ETApp e t) (TyTApp de _) = case allBody (typeOfD sig g e de) of
    Is b -> Is (instTy b t)
typeOfD sig g (ECoLam t1 t2 body) (TyCoLam _ _ k1 k2 _ d) = case kindOfD sig g t1 k1 of
    Is kk1 -> case kindOfD sig g t2 k2 of
        Is kk2 -> case typeOfD sig (ECoer t1 t2 : g) body d of
            Is b -> Is (TCoArr kk1 kk2 t1 t2 b)
typeOfD sig g (ECoLamR t1 t2 body) (TyCoLamR _ _ _ d) = case typeOfD sig (ECoerR t1 t2 : g) body d of
    Is b -> Is (TCoArrR t1 t2 b)
typeOfD _ _ (ELit l) TyLit = Is (TPrim (litType l))
typeOfD _ _ (EPack schema _ _) TyPack{} = Is schema
typeOfD _ _ (EUnpack _ _ _ r _) TyUnpack{} = Is r
typeOfD _ _ (EPrivateField (TExists _ _ b) orig _) TyPrivateField{} = Is (instTy b (THidden orig))
typeOfD _ _ (EObservedCase _ _ _ r _) TyObservedCase{} = Is r
typeOfD _ _ (EObservedField schema@(TExists _ _ b) _ terminal) (TyObservedField obs _ _ _) = case witnessOfPack terminal schema obs of Is w -> Is (instTy b w)
typeOfD _ _ (EUnpackNested _ _ r _) TyUnpackNested{} = Is r
typeOfD _ _ (EUnpackCase _ _ r _) TyUnpackCase{} = Is r
typeOfD _ _ (EUnpackPack _ _ _ _ _) (TyUnpackPack _ result _ _) = result
typeOfD sig g (ECoApp f co) (TyCoApp df _) = case coArrBody (typeOfD sig g f df) of
    Is b -> Is (instCo b co)
typeOfD sig g (ECoAppR f co) (TyCoAppR df _) = case rcoArrBody (typeOfD sig g f df) of
    Is b -> Is (instRCo b co)
typeOfD sig g (ECast _ co) (TyCast _ c _) = case coEnds sig g co c of
    Is2 _ t2 -> Is t2
typeOfD sig g (ECastR _ rco) (TyCastR _ r _) = case rcoEnds sig g rco r of
    Is2 _ t2 -> Is t2
typeOfD sig g (ESubMult _ sc) (TySubMult _ dsc) = case subMultEnds sig g sc dsc of
    Is2 _ t2 -> Is t2
typeOfD _ _ (ECon d _ ts _ _ _ _) TyCon{} = Is (tConApp d ts)
typeOfD _ _ (ECaseMatch _ r _ _) TyCaseMatch{} = Is r
typeOfD sig g (ESolo e) (TySolo _ de) = case typeOfD sig g e de of
    Is a -> Is (TSolo a)
typeOfD sig g (ECaseSolo _ arm) (TyCaseSolo _ _ darm _) = case typeOfD sig g arm darm of
    Is (TArr _ _ _ _ _ _ r) -> Is r
typeOfD _ _ (EIntAdd _ _ _) TyIntAdd{} = Is (TPrim PInt)
typeOfD _ _ (EPrimOp1 _ op _) TyPrimOp1{} = Is (TPrim (primOp1ResTy op))
typeOfD _ _ (EPrimOp2 _ op _ _) TyPrimOp2{} = Is (TPrim (primOp2ResTy op))
typeOfD _ _ (EUTuple rs ts _) TyUTuple{} = Is (TUnboxedTuple rs ts)
typeOfD _ _ (ECaseUTuple _ r _) TyCaseUTuple{} = Is r
typeOfD _ _ (EUSum rs ts _ _) TyUSum{} = Is (TUnboxedSum rs ts)
typeOfD _ _ (ECaseUSum _ r _) TyCaseUSum{} = Is r
typeOfD _ _ (ECaseLit _ r _ _ _) TyCaseLit{} = Is r
typeOfD _ _ (ECase _ _ r _) TyCase{} = Is r
typeOfD _ _ (ECaseR _ _ _ _ r _) TyCaseR{} = Is r
typeOfD sig g (ELet _ a _ b) (TyLet _ _ _ db _ _) = case typeOfD sig (ETerm a : g) b db of
    Is r -> Is (lowerTy r)
typeOfD _ _ (EFix a _) TyFix{} = Is a
typeOfD _ _ (EAbsurd r _) TyAbsurd{} = Is r
typeOfD _ _ (ESizeOrdLam p _) (TySizeOrdLam _ _ (Is r) _ _) = Is (TSizeArr p r)
typeOfD _ _ (ESizeSubLam a b _) (TySizeSubLam _ _ (Is r) _ _) = Is (TSizeArr (TSizeSub a b) r)
typeOfD sig g (ESizeOrdApp f _) (TySizeOrdApp df _) = case sizeArrParts (typeOfD sig g f df) of
    SizeArrParts _ r -> Is r
typeOfD sig g (ESizeSubApp f _) (TySizeSubApp df _) = case sizeArrParts (typeOfD sig g f df) of
    SizeArrParts _ r -> Is r
typeOfD sig g (EDelay s i f _) (TyDelay _ _ kf _) = case kindOfD sig g f kf of
    Is (KFun mf _ _) -> Is (TDelayed s mf i f)
typeOfD sig g (EForce j _ d) (TyForce dd _ _) = case delayedParts (typeOfD sig g d dd) of
    DelayedParts _ _ f -> Is (TApp f j)
typeOfD sig g (ECoerceSize _ sc) (TyCoerceSize _ dsc) = case sizeSubEnds sig g sc dsc of
    Is2 _ b -> Is b
typeOfD _ _ (ECloseCo tgt _) TyCloseCo{} = Is (closeCoInftyTy tgt)
typeOfD sig _ (ETy (TFam _ args)) (TyIdxFamily l _ _) = case lookupVal sig l of
    Is (MkIdxFamilyDecl _ res _ _) -> Is (substParams (revTys args) res)
typeOfD sig g (ETy t) (TyRepIndex _ kt) = case kindOfD sig g t kt of
    Is (KTy (KClassVal _) a) -> Is a

-- | The kind of a type, from its kinding derivation.
kindOfD :: foreach (sig :: Sig) (g :: List Entry) (t :: Ty) -> HasKind sig g t k -> Is k
kindOfD _ g (TVar _) (KVarT l _) = case entryAt g l of
    Is (EType k) -> Is k
kindOfD sig g (TVar _) (KVarTR l (RuntimeType _ ha)) = case entryAt g l of
    Is (ETypeR a) -> case kindOfD sig (relCtx g) a ha of
        Is (KTy KClassSort h) -> Is (KTy (KClassVal h) a)
kindOfD sig g (TVar _) (KVarR l (RuntimeType _ ha)) = case entryAt g l of
    Is (ERet a) -> case kindOfD sig (relCtx g) a ha of
        Is (KTy KClassSort h) -> Is (KTy (KClassVal h) a)
kindOfD sig g (TVar _) (KVarO l (RuntimeType _ ha)) = case entryAt g l of
    Is (ETerm a) -> case kindOfD sig (relCtx g) a ha of
        Is (KTy KClassSort h) -> Is (KTy (KClassVal h) a)
kindOfD _ _ (TTypeHead _ _) KTypeHead{} = Is (KTy KClassSort TSort)
kindOfD _ _ TLevity KLevity = Is kType
kindOfD _ _ (TLevVal _) KLevVal = Is (kVal TLevity)
kindOfD _ _ TRuntimeRep KRuntimeRep = Is kType
kindOfD _ _ (TRepBoxed _) KRepBoxed{} = Is (kVal TRuntimeRep)
kindOfD _ _ (TRepScalar _) KRepScalar = Is (kVal TRuntimeRep)
kindOfD _ _ (TRepTuple _) KRepTuple{} = Is (kVal TRuntimeRep)
kindOfD _ _ (TRepSum _) KRepSum{} = Is (kVal TRuntimeRep)
kindOfD _ _ (TStatePrim _) KStatePrim{} = Is (KTy KClassSort (TTypeHead SortType (TRepTuple [])))
kindOfD _ _ (TUnboxedTuple rs _) KUTuple{} = Is (KTy KClassSort (TTypeHead SortType (TRepTuple rs)))
kindOfD _ _ (TUnboxedSum rs _) KUSum{} = Is (KTy KClassSort (TTypeHead SortType (TRepSum rs)))
kindOfD _ _ TMatchability KMatchability = Is kType
kindOfD _ _ TMultiplicity KMultiplicity = Is kType
kindOfD _ _ TMultOne KMultOne = Is (kVal TMultiplicity)
kindOfD _ _ TMultMany KMultMany = Is (kVal TMultiplicity)
kindOfD _ _ (TMultMul _ _) KMultMul{} = Is (kVal TMultiplicity)
kindOfD _ _ TSize KSize = Is kType
kindOfD _ _ TExtSize KExtSize = Is kType
kindOfD _ _ TSize0 KSize0 = Is (kVal TSize)
kindOfD _ _ (TSizeUp _) KSizeUp{} = Is (kVal TSize)
kindOfD _ _ (TSizeMax _ _) KSizeMax{} = Is (kVal TSize)
kindOfD _ _ (TSizeFin _) KSizeFin{} = Is (kVal TExtSize)
kindOfD _ _ TSizeInfty KSizeInfty = Is (kVal TExtSize)
kindOfD _ _ (TSizeLt _ _ _) KSizeLt{} = Is (kConstraintRep (TRepTuple []))
kindOfD _ _ (TSizeLe _ _ _) KSizeLe{} = Is (kConstraintRep (TRepTuple []))
kindOfD _ _ (TSizeSub _ _) KSizeSub{} = Is (kConstraintRep (TRepTuple []))
kindOfD _ _ (TDelayed _ _ _ _) KDelayed{} = Is kType
kindOfD _ _ (TSizeArr _ _) KSizeArr{} = Is kType
kindOfD _ _ (TArr _ _ _ _ _ _ _) KArr{} = Is kType
kindOfD _ _ (TSolo _) KSolo{} = Is (kTypeRep (TRepTuple [TRepBoxed (TLevVal LevLifted)]))
kindOfD _ _ (TAll _ _ _ _) KAll{} = Is kType
kindOfD _ _ (TExists _ _ _) KExists{} = Is kType
kindOfD _ _ (TPi _ _ _ _ _) KPi{} = Is kType
kindOfD _ _ (TCoArr _ _ _ _ _) KCoArr{} = Is kType
kindOfD _ _ (TCoArrR _ _ _) KCoArrR{} = Is kType
kindOfD sig g (THidden p) (KHidden _ dp) = case typeOfD sig (relCtx g) p dp of Is (TExists _ k _) -> Is k
kindOfD _ _ (TFam _ _) (KFamily _ _) = Is kType
kindOfD sig _ (TFam _ args) (KIdxFamily l _ _) = case lookupVal sig l of
    Is (MkIdxFamilyDecl _ res _ _) -> Is (kVal (substParams (revTys args) res))
kindOfD _ _ (TPrim p) KPrim = Is (KTy KClassSort (TTypeHead SortType (primRepTy p)))
kindOfD sig _ (TCon _) (KCon l) = case lookupVal sig l of
    Is decl -> Is (substParamsKind [] (declKind (declParams decl)))
kindOfD sig g (TApp f a) (KApp hf _ _) = case kindOfD sig g f hf of
    Is (KFun _ _ k2) -> Is (substKind Zero (typeRepl a) k2)
kindOfD sig g (TCApp f co) (KCApp hf _ _) = case kindOfD sig g f hf of
    Is (KCoFun _ _ k) -> Is (substKind Zero (coerRepl co) k)
kindOfD sig g (TCast _ kco) (KCast _ _ hkco) = case kcoEnds sig g kco hkco of
    Is2 _ k2 -> Is k2
kindOfD _ _ (TPro d _ ts _) KPro{} = Is (kVal (tConApp d ts))
kindOfD sig g (TTm e) (KTm de (RuntimeType _ ha) _) = case typeOfD sig (relCtx g) e de of
    Is a -> case kindOfD sig (relCtx g) a ha of
        Is (KTy KClassSort h) -> Is (KTy (KClassVal h) a)

-- | Extract a retained payload from a 'Just' equality.
justVal :: forall t. foreach (m :: Maybe Ty) -> m :~: Just t -> Is t
justVal Nothing eq = case eq of {}
justVal (Just x) Refl = Is x

-- | Extract a retained slot type from 'SlotAt'.
slotAtVal :: foreach (slots :: List Slot) -> SlotAt slots k f r -> Is f
slotAtVal [] sa = case sa of {}
slotAtVal (s : slots) sa = case s of
    SEx k -> case k of
        KTy KClassSort h -> case sa of
            SAExTThere sa' -> slotAtVal slots sa'
            SAExArrHere _ -> Is (TAll ModeP (TTm (EMatch Unmatchable)) (KTy KClassSort h) unitBody)
            SAExArrThere _ sa' -> slotAtVal slots sa'
        KTy (KClassVal _) f -> case sa of
            SAExKHere -> Is f
            SAExKThere sa' -> slotAtVal slots sa'
            SAExArrHere hk -> case hk of {}
            SAExArrThere hk _ -> case hk of {}
        KFun m k1 k2 -> case sa of
            SAExArrHere _ -> Is (TAll ModeP (TTm (EMatch Unmatchable)) (KFun m k1 k2) unitBody)
            SAExArrThere _ sa' -> slotAtVal slots sa'
        KCoFun t1 t2 k2 -> case sa of
            SAExArrHere _ -> Is (TAll ModeP (TTm (EMatch Unmatchable)) (KCoFun t1 t2 k2) unitBody)
            SAExArrThere _ sa' -> slotAtVal slots sa'
    SEq _ _ (MkEqn l rt) -> case sa of
        SAEqL -> Is l
        SAEqR -> Is rt
        SAEqThere sa' -> slotAtVal slots sa'
    SEqR (MkEqn l rt) -> case sa of
        SAEqLRep -> Is l
        SAEqRRep -> Is rt
        SAEqThereRep sa' -> slotAtVal slots sa'
    SField _ f -> case sa of
        SAFieldHere -> Is f
        SAFieldThere sa' -> slotAtVal slots sa'
    SPrimField _ -> case sa of
        SAPrimThere sa' -> slotAtVal slots sa'
    SSizeOrd _ _ l rt -> case sa of
        SASizeOrdL -> Is l
        SASizeOrdR -> Is rt
        SASizeOrdThere sa' -> slotAtVal slots sa'

-- | The two kinds of a kind coercion, from its derivation.
kcoEnds :: foreach (sig :: Sig) (g :: List Entry) (kco :: KCo) -> KCoHas sig g kco k1 k2 -> Is2 k1 k2
kcoEnds _ _ (KCoRefl k) (KCRefl _) = Is2 k k
kcoEnds sig g (KCoSym kc) (KCSym d) = case kcoEnds sig g kc d of
    Is2 k1 k2 -> Is2 k2 k1
kcoEnds sig g (KCoTrans kc1 kc2) (KCTrans d1 d2) = case kcoEnds sig g kc1 d1 of
    Is2 k1 _ -> case kcoEnds sig g kc2 d2 of
        Is2 _ k3 -> Is2 k1 k3
kcoEnds sig g (KCoTy co) (KCTy (WfKTy _ ka1) (WfKTy _ ka2) d) = case coEnds sig g co d of
    Is2 a1 a2 -> case kindOfD sig g a1 ka1 of
        Is (KTy KClassSort h1) -> case kindOfD sig g a2 ka2 of
            Is (KTy KClassSort h2) -> Is2 (KTy (KClassVal h1) a1) (KTy (KClassVal h2) a2)
kcoEnds sig g (KCoTy co) (KCTySort _ _ d) = case coEnds sig g co d of
    Is2 h1 h2 -> Is2 (KTy KClassSort h1) (KTy KClassSort h2)
kcoEnds sig g (KCoFunK cm kc1 kc2) (KCFun _ dm _ _ dk1 _ _ _ _ _ _ dk2) = case coEnds sig g cm dm of
    Is2 m1 m2 -> case kcoEnds sig g kc1 dk1 of
        Is2 k1a k2a -> case kcoEnds sig (EType k1a : g) kc2 dk2 of
            Is2 k1b k2b -> Is2 (KFun m1 k1a k1b) (KFun m2 k2a (adjustFunBody k1a kc1 k2b))
kcoEnds sig g (KCoCoFun e1 e2 kc) (KCCoFun _ _ _ _ _ _ _ _ de1 de2 dk _) = case coEnds sig g e1 de1 of
    Is2 t1 t2 -> case coEnds sig g e2 de2 of
        Is2 s1 s2 -> case kcoEnds sig (ECoer t1 s1 : g) kc dk of
            Is2 kb1 kb2 ->
                Is2
                    (KCoFun t1 s1 kb1)
                    (KCoFun t2 s2 (instKindCo (shiftKind (Succ Zero) kb2) (CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2)))))
kcoEnds sig g (KCoAllDom rco) (KCAllDom r) = case rcoEnds sig g rco r of
    Is2 (TAll _ _ k1 _) (TAll _ _ k2 _) -> Is2 k1 k2
kcoEnds sig g (KCoKind co) (KCKind hk1 hk2 _ _ d) = case coEnds sig g co d of
    Is2 t1 t2 -> case kindOfD sig g t1 hk1 of
        Is k1 -> case kindOfD sig g t2 hk2 of
            Is k2 -> Is2 k1 k2

-- | The two types of a coercion, from its derivation.
coEnds :: foreach (sig :: Sig) (g :: List Entry) (co :: Co) -> CoHas sig g co t1 t2 -> Is2 t1 t2
coEnds _ _ (CoRefl t) (CRefl _) = Is2 t t
coEnds sig g (CoSym co) (CSym c) = case coEnds sig g co c of
    Is2 t1 t2 -> Is2 t2 t1
coEnds sig g (CoTrans co1 co2) (CTrans c1 c2) = case coEnds sig g co1 c1 of
    Is2 t1 _ -> case coEnds sig g co2 c2 of
        Is2 _ t3 -> Is2 t1 t3
coEnds _ g (CoVar _) (CVar l) = coVarEnds g l
coEnds sig _ (CoFamily f _ ts _) (CFamily l li _ _) = case lookupVal sig l of
    Is (MkFamilyDecl _ mode rules) -> case lookupVal (executableRules mode rules) li of
        Is (MkFamilyRule _ ps rhs) -> Is2 (TFam f (substParamsList (revTys ts) (patternArgs Zero ps))) (substParams (revTys ts) rhs)
coEnds sig g (CoFamilyCong f cs) (CFamilyCong _ ds _ _) = case coEndsArgs sig g cs ds of
    Is2 as bs -> Is2 (TFam f as) (TFam f bs)
coEnds sig _ (CoFamily f _ ts _) (CFamilyIdx l li _ _) = case lookupVal sig l of
    Is (MkIdxFamilyDecl _ _ mode rules) -> case lookupVal (executableRules mode rules) li of
        Is (MkFamilyRule _ ps rhs) -> Is2 (TFam f (substParamsList (revTys ts) (patternArgs Zero ps))) (substParams (revTys ts) rhs)
coEnds sig g (CoFamilyCong f cs) (CFamilyIdxCong _ ds _ _ _ _) = case coEndsArgs sig g cs ds of
    Is2 as bs -> Is2 (TFam f as) (TFam f bs)
coEnds sig g (CoCon d kos) (CCon cs _ _) = case coEndsArgs sig g kos cs of
    Is2 ts1 ts2 -> Is2 (tConApp d ts1) (tConApp d ts2)
coEnds sig g (CoApp c1 c2) (CApp d1 d2 _ _) = case coEnds sig g c1 d1 of
    Is2 f1 f2 -> case coEnds sig g c2 d2 of
        Is2 a1 a2 -> Is2 (TApp f1 a1) (TApp f2 a2)
coEnds sig g (CoAppE c1 c2) (CAppE d1 d2 _ _) = case coEnds sig g c1 d1 of
    Is2 f1 f2 -> case coEnds sig g c2 d2 of
        Is2 a1 a2 -> Is2 (TTm (EApp (unreflect f1) (unreflect a1))) (TTm (EApp (unreflect f2) (unreflect a2)))
coEnds sig g (CoCApp c0 c1 c2) (CCApp d0 _ _) = case coEnds sig g c0 d0 of
    Is2 f1 f2 -> Is2 (TCApp f1 c1) (TCApp f2 c2)
coEnds sig g (CoAppL co) (CAppL _ d) = case coEnds sig g co d of
    Is2 (TApp f1 _) (TApp f2 _) -> Is2 f1 f2
coEnds sig g (CoAppR co) (CAppR _ d) = case coEnds sig g co d of
    Is2 (TApp _ a1) (TApp _ a2) -> Is2 a1 a2
coEnds sig g (CoPro d i ts kos) (CPro cs _ _) = case coEndsArgs sig g kos cs of
    Is2 fs1 fs2 -> Is2 (TPro d i ts fs1) (TPro d i ts fs2)
coEnds _ _ (CoStep e e') (CStep _ _ _) = Is2 (TTm e) (reflect e')
coEnds sig g (CoCaseR q i k1 k2 r s ks) (CCaseR di dr ds da _ _) = case coEnds sig g i di of
    Is2 i1 i2 -> case coEnds sig g r dr of
        Is2 r1 r2 -> case coEnds sig g s ds of
            Is2 s1 s2 -> case coEndsArgs sig g ks da of
                Is2 as bs -> Is2 (TTm (retainedCaseTerm q i1 k1 r1 s1 as)) (TTm (retainedCaseTerm q i2 k2 r2 s2 bs))
coEnds sig g (CoCase q r s ks) (CCase dr ds da _ _) = case coEnds sig g r dr of
    Is2 r1 r2 -> case coEnds sig g s ds of
        Is2 s1 s2 -> case coEndsArgs sig g ks da of
            Is2 as bs -> Is2 (TTm (caseTerm q r1 s1 as)) (TTm (caseTerm q r2 s2 bs))
coEnds sig g (CoCall f kos) (CCall cs _ _) = case coEndsArgs sig g kos cs of
    Is2 ts1 ts2 -> Is2 (reflect (applyArgs f (unreflects ts1))) (reflect (applyArgs f (unreflects ts2)))
coEnds sig g (CoMultMul c1 c2) (CMultMul d1 d2 _ _ _ _) = case coEnds sig g c1 d1 of
    Is2 p1 p2 -> case coEnds sig g c2 d2 of
        Is2 q1 q2 -> Is2 (TMultMul p1 q1) (TMultMul p2 q2)
coEnds sig g (CoSelMult co) (CSelMult v1 v2 d) = case coEnds sig g co d of
    Is2 t1 t2 -> case funMult t1 v1 of
        Is mp1 -> case funMult t2 v2 of
            Is mp2 -> Is2 mp1 mp2
coEnds sig g (CoSelMultR rco) (CSelMultR v1 v2 d) = case rcoEnds sig g rco d of
    Is2 t1 t2 -> case funMult t1 v1 of
        Is mp1 -> case funMult t2 v2 of
            Is mp2 -> Is2 mp1 mp2
coEnds sig g (CoArr tm mf cpi c1 c2) (CArr _ dpi _ _ d1 (RuntimeType _ ka1) (RuntimeType _ ka2) d2 (RuntimeType _ kb1) (RuntimeType _ kb2)) = case coEnds sig g cpi dpi of
    Is2 mp1 mp2 -> case coEnds sig g c1 d1 of
        Is2 a1 a2 -> case coEnds sig g c2 d2 of
            Is2 b1 b2 -> case kindOfD sig g a1 ka1 of
                Is (KTy KClassSort h1) -> case kindOfD sig g a2 ka2 of
                    Is (KTy KClassSort h1') -> case kindOfD sig g b1 kb1 of
                        Is (KTy KClassSort h2) -> case kindOfD sig g b2 kb2 of
                            Is (KTy KClassSort h2') -> Is2 (TArr tm mf mp1 h1 h2 a1 b1) (TArr tm mf mp2 h1' h2' a2 b2)
coEnds sig g (CoAll tm mf k co) (CAll _ _ _ _ d) = case coEnds sig (EType k : g) co d of
    Is2 b1 b2 -> Is2 (TAll tm mf k b1) (TAll tm mf k b2)
coEnds sig g (CoAllD tm cm kco cb) (CAllD _ dm _ _ dk _ _ _ _ db) = case coEnds sig g cm dm of
    Is2 mf1 mf2 -> case kcoEnds sig g kco dk of
        Is2 k1 k2 -> case coEnds sig (EType k1 : g) cb db of
            Is2 b1 b2 -> Is2 (TAll tm mf1 k1 b1) (TAll tm mf2 k2 (adjustAllBody k1 kco b2))
coEnds sig g (CoExists flag scoped) (CExists d _ _) = case coEnds sig g scoped d of
    Is2 (TAll _ _ k1 b1) (TAll _ _ k2 b2) -> Is2 (TExists flag k1 b1) (TExists flag k2 b2)
coEnds sig g (CoPi tm vl vr mp a co) (CPi _ _ _ _ _ d) = case coEnds sig (ERet a : g) co d of
    Is2 b1 b2 -> Is2 (mkRetFun tm vl mp a b1) (mkRetFun tm vr mp a b2)
coEnds sig g (CoPiD tm vl vr cpi c1 c2) (CPiD _ dpi _ _ d1 _ _ _ _ d2) = case coEnds sig g cpi dpi of
    Is2 mp1 mp2 -> case coEnds sig g c1 d1 of
        Is2 a1 a2 -> case coEnds sig (ERet a1 : g) c2 d2 of
            Is2 b1 b2 -> Is2 (mkRetFun tm vl mp1 a1 b1) (mkRetFun tm vr mp2 a2 (instTm (shiftTy (Succ Zero) b2) (ECast (EVar Zero) (CoSym (shiftCo Zero c1)))))
coEnds sig g (CoCoArr e1 e2 b) (CCoArr kt1 ks1 kt2 ks2 _ _ d1 d2 db _) = case coEnds sig g e1 d1 of
    Is2 t1 t2 -> case coEnds sig g e2 d2 of
        Is2 s1 s2 -> case kindOfD sig g t1 kt1 of
            Is k1 -> case kindOfD sig g s1 ks1 of
                Is k1' -> case kindOfD sig g t2 kt2 of
                    Is k2 -> case kindOfD sig g s2 ks2 of
                        Is k2' -> case coEnds sig (ECoer t1 s1 : g) b db of
                            Is2 b1 b2 ->
                                Is2
                                    (TCoArr k1 k1' t1 s1 b1)
                                    (TCoArr k2 k2' t2 s2 (instCo (shiftTy (Succ Zero) b2) (CoTrans (CoTrans (shiftCo Zero e1) (CoVar Zero)) (CoSym (shiftCo Zero e2)))))
coEnds sig g (CoPiDom co) (CPiDom d) = case coEnds sig g co d of
    Is2 (TPi _ _ _ a1 _) (TPi _ _ _ a2 _) -> Is2 a1 a2
coEnds sig g (CoDom co) (CDom v1 v2 d) = case coEnds sig g co d of
    Is2 t1 t2 -> case funParts t1 v1 of
        Is2 a1 _ -> case funParts t2 v2 of
            Is2 a2 _ -> Is2 a1 a2
coEnds sig g (CoCod co) (CCod d) = case coEnds sig g co d of
    Is2 (TArr _ _ _ _ _ _ b1) (TArr _ _ _ _ _ _ b2) -> Is2 b1 b2
coEnds sig g (CoInst co arg) (CInst d darg _ _) = case coEnds sig g co d of
    Is2 (TAll _ _ _ b1) (TAll _ _ _ b2) -> case coEnds sig g arg darg of
        Is2 t1 t2 -> Is2 (instTy b1 t1) (instTy b2 t2)
coEnds sig g (CoInstR co arg) (CInstR d darg _ _) = case coEnds sig g co d of
    Is2 (TPi _ _ _ _ b1) (TPi _ _ _ _ b2) -> case coEnds sig g arg darg of
        Is2 t1 t2 -> Is2 (instTy b1 t1) (instTy b2 t2)
coEnds sig g (CoCoInst co c1 c2) (CCoInst d _ _) = case coEnds sig g co d of
    Is2 (TCoArr _ _ _ _ b1) (TCoArr _ _ _ _ b2) -> Is2 (instCo b1 c1) (instCo b2 c2)
coEnds _ _ (CoGReflFun t co) (CGReflFun _) = Is2 t (TCast t co)
coEnds _ _ (CoGRefl t co) (CGRefl _ _ _) = Is2 t (TTm (ECast (unreflect t) co))
coEnds sig g (CoNth _ co) (CNthCon c eq1 eq2 l1 l2) = case coEnds sig g co c of
    Is2 u1 u2 -> case isConSpineVal (tConSpine u1) eq1 of
        Is2 _ ts1 -> case isConSpineVal (tConSpine u2) eq2 of
            Is2 _ ts2 -> case lookupVal ts1 l1 of
                Is t1 -> case lookupVal ts2 l2 of
                    Is t2 -> Is2 t1 t2
coEnds sig g (CoNth _ co) (CNthPro c l1 l2) = case coEnds sig g co c of
    Is2 (TPro _ _ _ fs1) (TPro _ _ _ fs2) -> case lookupVal fs1 l1 of
        Is f1 -> case lookupVal fs2 l2 of
            Is f2 -> Is2 f1 f2
coEnds sig g (CoFieldR j k xs kos es rco) (CFieldR r eqSp1 eqSp2 ld lc _ _ sa _ eq1 eq2) = case rcoEnds sig g rco r of
    Is2 u1 u2 -> case isConSpineVal (tConSpine u1) eqSp1 of
        Is2 _ ts1 -> case isConSpineVal (tConSpine u2) eqSp2 of
            Is2 _ ts2 -> case slotVal sig ld lc sa of
                Is2 slots _ -> case justVal (instSlotAt slots k (tyArgs (revTys ts1)) xs kos es) eq1 of
                    Is t1 ->
                        case justVal
                            ( instSlotAt
                                slots
                                k
                                (tyArgs (revTys ts2))
                                (pushXsOrdR (slotOrder slots) j rco xs Zero xs kos es)
                                (pushKosOrdR (slotOrder slots) j rco xs Zero kos es kos es)
                                (pushEsOrdR (slotOrder slots) j rco xs Zero kos es kos es)
                            )
                            eq2 of
                            Is t2 -> Is2 t1 t2
coEnds sig g (CoCoArrL rco) (CCoArrL r) = case rcoEnds sig g rco r of
    Is2 (TCoArr _ _ t1 _ _) (TCoArr _ _ t2 _ _) -> Is2 t1 t2
coEnds sig g (CoCoArrR rco) (CCoArrR r) = case rcoEnds sig g rco r of
    Is2 (TCoArr _ _ _ t1 _) (TCoArr _ _ _ t2 _) -> Is2 t1 t2
coEnds sig g (CoKindDom kco) (CKindDom dk) = case kcoEnds sig g kco dk of
    Is2 (KTy (KClassVal _) a1) (KTy (KClassVal _) a2) -> Is2 a1 a2
coEnds sig g (CoKindDom kco) (CKindDomSort dk) = case kcoEnds sig g kco dk of
    Is2 (KTy KClassSort h1) (KTy KClassSort h2) -> Is2 h1 h2
coEnds sig g (CoLam tm mp ca cb) (CLam _ da _ _ _ _ db _ _ _ _ _ _) = case coEnds sig g ca da of
    Is2 a1 a2 -> case coEnds sig (ETerm a1 : g) cb db of
        Is2 u1 u2 -> Is2 (TTm (ELam tm mp a1 (unreflect u1))) (TTm (ELam tm mp a2 (adjustLamBody ca (unreflect u2))))
coEnds sig g (CoLamR tm vl vr mp ca cb) (CLamR _ _ da _ _ db _ _ _ _) = case coEnds sig g ca da of
    Is2 a1 a2 -> case coEnds sig (ERet a1 : g) cb db of
        Is2 u1 u2 -> Is2 (TTm (ELamR tm vl mp a1 (unreflect u1))) (TTm (ELamR tm vr mp a2 (adjustLamBody ca (unreflect u2))))
coEnds sig g (CoTLam tm kco cb) (CTLam _ dk _ _ db _ _ _ _) = case kcoEnds sig g kco dk of
    Is2 k1 k2 -> case coEnds sig (EType k1 : g) cb db of
        Is2 u1 u2 -> Is2 (TTm (ETLam tm k1 (unreflect u1))) (TTm (ETLam tm k2 (adjustTLamBody k1 kco (unreflect u2))))
coEnds sig g (CoCoLam e1 e2 cb) (CCoLam _ _ _ _ d1 d2 db _ _ _ _ _) = case coEnds sig g e1 d1 of
    Is2 t1 t2 -> case coEnds sig g e2 d2 of
        Is2 s1 s2 -> case coEnds sig (ECoer t1 s1 : g) cb db of
            Is2 u1 u2 -> Is2 (TTm (ECoLam t1 s1 (unreflect u1))) (TTm (ECoLam t2 s2 (adjustCoLamBody e1 e2 (unreflect u2))))
coEnds sig g (CoFix ca cb) (CFix da _ _ db _ _) = case coEnds sig g ca da of
    Is2 a1 a2 -> case coEnds sig (ETerm a1 : g) cb db of
        Is2 u1 u2 -> Is2 (TTm (EFix a1 (unreflect u1))) (TTm (EFix a2 (adjustFixBody ca (unreflect u2))))
coEnds sig g (CoLet mp ca ce cb) (CLet _ da _ _ de _ _ db _ _ _ _ _ _) = case coEnds sig g ca da of
    Is2 a1 a2 -> case coEnds sig g ce de of
        Is2 v1 v2 -> case coEnds sig (ETerm a1 : g) cb db of
            Is2 u1 u2 -> Is2 (TTm (ELet mp a1 (unreflect v1) (unreflect u1))) (TTm (ELet mp a2 (unreflect v2) (adjustLamBody ca (unreflect u2))))
coEnds sig g (CoAbsurd dr c1 c2) (CAbsurd ddr _ _ _ _ _ _) = case coEnds sig g dr ddr of
    Is2 r1 r2 -> Is2 (TTm (EAbsurd r1 c1)) (TTm (EAbsurd r2 c2))
coEnds sig g (CoTypeHead s cr) (CTypeHead d _ _) = case coEnds sig g cr d of
    Is2 r1 r2 -> Is2 (TTypeHead s r1) (TTypeHead s r2)
coEnds sig g (CoTypeHeadRep co) (CTypeHeadRep d) = case coEnds sig g co d of
    Is2 (TTypeHead _ r1) (TTypeHead _ r2) -> Is2 r1 r2
coEnds sig g (CoRepBoxed cl) (CRepBoxed d _ _) = case coEnds sig g cl d of
    Is2 l1 l2 -> Is2 (TRepBoxed l1) (TRepBoxed l2)
coEnds sig g (CoRepBoxedLev co) (CRepBoxedLev d) = case coEnds sig g co d of
    Is2 (TRepBoxed l1) (TRepBoxed l2) -> Is2 l1 l2
coEnds sig g (CoRepTuple cs) (CRepTuple ds _ _) = case coEndsArgs sig g cs ds of
    Is2 rs1 rs2 -> Is2 (TRepTuple rs1) (TRepTuple rs2)
coEnds sig g (CoRepTupleNth _ co) (CRepTupleNth d l1 l2) = case coEnds sig g co d of
    Is2 (TRepTuple rs1) (TRepTuple rs2) -> case lookupVal rs1 l1 of
        Is r1 -> case lookupVal rs2 l2 of
            Is r2 -> Is2 r1 r2
coEnds sig g (CoRepSum cs) (CRepSum ds _ _) = case coEndsArgs sig g cs ds of
    Is2 rs1 rs2 -> Is2 (TRepSum rs1) (TRepSum rs2)
coEnds sig g (CoRepSumNth _ co) (CRepSumNth d l1 l2) = case coEnds sig g co d of
    Is2 (TRepSum rs1) (TRepSum rs2) -> case lookupVal rs1 l1 of
        Is r1 -> case lookupVal rs2 l2 of
            Is r2 -> Is2 r1 r2
coEnds sig g (CoStatePrim cs) (CStatePrim d _ _) = case coEnds sig g cs d of
    Is2 s1 s2 -> Is2 (TStatePrim s1) (TStatePrim s2)
coEnds sig g (CoStatePrimDom co) (CStatePrimDom d) = case coEnds sig g co d of
    Is2 (TStatePrim s1) (TStatePrim s2) -> Is2 s1 s2
coEnds sig g (CoUTuple crs cts) (CUTuple drs dts _ _) = case coEndsArgs sig g crs drs of
    Is2 rs1 rs2 -> case coEndsArgs sig g cts dts of
        Is2 ts1 ts2 -> Is2 (TUnboxedTuple rs1 ts1) (TUnboxedTuple rs2 ts2)
coEnds sig g (CoUTupleRepNth _ co) (CUTupleRepNth d l1 l2) = case coEnds sig g co d of
    Is2 (TUnboxedTuple rs1 _) (TUnboxedTuple rs2 _) -> case lookupVal rs1 l1 of
        Is r1 -> case lookupVal rs2 l2 of
            Is r2 -> Is2 r1 r2
coEnds sig g (CoUTupleElemNth _ co) (CUTupleElemNth d l1 l2) = case coEnds sig g co d of
    Is2 (TUnboxedTuple _ ts1) (TUnboxedTuple _ ts2) -> case lookupVal ts1 l1 of
        Is t1 -> case lookupVal ts2 l2 of
            Is t2 -> Is2 t1 t2
coEnds sig g (CoUSum crs cts) (CUSum drs dts _ _) = case coEndsArgs sig g crs drs of
    Is2 rs1 rs2 -> case coEndsArgs sig g cts dts of
        Is2 ts1 ts2 -> Is2 (TUnboxedSum rs1 ts1) (TUnboxedSum rs2 ts2)
coEnds sig g (CoUSumRepNth _ co) (CUSumRepNth d l1 l2) = case coEnds sig g co d of
    Is2 (TUnboxedSum rs1 _) (TUnboxedSum rs2 _) -> case lookupVal rs1 l1 of
        Is r1 -> case lookupVal rs2 l2 of
            Is r2 -> Is2 r1 r2
coEnds sig g (CoUSumElemNth _ co) (CUSumElemNth d l1 l2) = case coEnds sig g co d of
    Is2 (TUnboxedSum _ ts1) (TUnboxedSum _ ts2) -> case lookupVal ts1 l1 of
        Is t1 -> case lookupVal ts2 l2 of
            Is t2 -> Is2 t1 t2
coEnds sig g (CoSizeUp co) (CSizeUp d _ _) = case coEnds sig g co d of
    Is2 i1 i2 -> Is2 (TSizeUp i1) (TSizeUp i2)
coEnds sig g (CoSizeUpDom co) (CSizeUpDom d) = case coEnds sig g co d of
    Is2 (TSizeUp i1) (TSizeUp i2) -> Is2 i1 i2
coEnds sig g (CoSizeMax c1 c2) (CSizeMax d1 d2 _ _ _ _) = case coEnds sig g c1 d1 of
    Is2 i1 i2 -> case coEnds sig g c2 d2 of
        Is2 j1 j2 -> Is2 (TSizeMax i1 j1) (TSizeMax i2 j2)
coEnds sig g (CoSizeFin co) (CSizeFin d _ _) = case coEnds sig g co d of
    Is2 i1 i2 -> Is2 (TSizeFin i1) (TSizeFin i2)
coEnds sig g (CoSizeFinDom co) (CSizeFinDom d) = case coEnds sig g co d of
    Is2 (TSizeFin i1) (TSizeFin i2) -> Is2 i1 i2
coEnds sig g (CoSizeLt s c1 c2) (CSizeLt d1 d2 _ _ _ _) = case coEnds sig g c1 d1 of
    Is2 i1 i2 -> case coEnds sig g c2 d2 of
        Is2 j1 j2 -> Is2 (TSizeLt s i1 j1) (TSizeLt s i2 j2)
coEnds sig g (CoSizeLe s c1 c2) (CSizeLe d1 d2 _ _ _ _) = case coEnds sig g c1 d1 of
    Is2 i1 i2 -> case coEnds sig g c2 d2 of
        Is2 j1 j2 -> Is2 (TSizeLe s i1 j1) (TSizeLe s i2 j2)
coEnds sig g (CoSizeOrdL co) (CSizeOrdLtL d) = case coEnds sig g co d of
    Is2 (TSizeLt _ i1 _) (TSizeLt _ i2 _) -> Is2 i1 i2
coEnds sig g (CoSizeOrdL co) (CSizeOrdLeL d) = case coEnds sig g co d of
    Is2 (TSizeLe _ i1 _) (TSizeLe _ i2 _) -> Is2 i1 i2
coEnds sig g (CoSizeOrdR co) (CSizeOrdLtR d) = case coEnds sig g co d of
    Is2 (TSizeLt _ _ j1) (TSizeLt _ _ j2) -> Is2 j1 j2
coEnds sig g (CoSizeOrdR co) (CSizeOrdLeR d) = case coEnds sig g co d of
    Is2 (TSizeLe _ _ j1) (TSizeLe _ _ j2) -> Is2 j1 j2
coEnds sig g (CoSizeSub c1 c2) (CSizeSub d1 d2 _ _ _ _) = case coEnds sig g c1 d1 of
    Is2 a1 a2 -> case coEnds sig g c2 d2 of
        Is2 b1 b2 -> Is2 (TSizeSub a1 b1) (TSizeSub a2 b2)
coEnds sig g (CoSizeSubL co) (CSizeSubL d) = case coEnds sig g co d of
    Is2 (TSizeSub a1 _) (TSizeSub a2 _) -> Is2 a1 a2
coEnds sig g (CoSizeSubR co) (CSizeSubR d) = case coEnds sig g co d of
    Is2 (TSizeSub _ b1) (TSizeSub _ b2) -> Is2 b1 b2
coEnds sig g (CoDelayed s c1 c2) (CDelayed d1 d2 _ _ _ _ kf1 kf2) = case coEnds sig g c1 d1 of
    Is2 i1 i2 -> case coEnds sig g c2 d2 of
        Is2 f1 f2 -> case kindOfD sig g f1 kf1 of
            Is (KFun mf1 _ _) -> case kindOfD sig g f2 kf2 of
                Is (KFun mf2 _ _) -> Is2 (TDelayed s mf1 i1 f1) (TDelayed s mf2 i2 f2)
coEnds sig g (CoDelayedSize rco) (CDelayedSize d) = case rcoEnds sig g rco d of
    Is2 (TDelayed _ _ i1 _) (TDelayed _ _ i2 _) -> Is2 i1 i2
coEnds sig g (CoDelayedFn rco) (CDelayedFn d) = case rcoEnds sig g rco d of
    Is2 (TDelayed _ _ _ f1) (TDelayed _ _ _ f2) -> Is2 f1 f2
coEnds sig g (CoSizeArr c1 c2) (CSizeArr d1 d2 _ _ _ _) = case coEnds sig g c1 d1 of
    Is2 p1 p2 -> case coEnds sig g c2 d2 of
        Is2 b1 b2 -> Is2 (TSizeArr p1 b1) (TSizeArr p2 b2)
coEnds sig g (CoSizeArrDom rco) (CSizeArrDom d) = case rcoEnds sig g rco d of
    Is2 (TSizeArr p1 _) (TSizeArr p2 _) -> Is2 p1 p2
coEnds sig g (CoSizeArrCod co) (CSizeArrCod d) = case coEnds sig g co d of
    Is2 (TSizeArr _ b1) (TSizeArr _ b2) -> Is2 b1 b2

-- | 'coEnds' on each coercion of a list.
coEndsArgs :: foreach (sig :: Sig) (g :: List Entry) (kos :: List Co) -> CoArgs sig g kos ts1 ts2 -> Is2 ts1 ts2
coEndsArgs _ _ [] CoArgsNil = Is2 [] []
coEndsArgs sig g (co : kos) (CoArgsCons c cs) = case coEnds sig g co c of
    Is2 t1 t2 -> case coEndsArgs sig g kos cs of
        Is2 ts1 ts2 -> Is2 (t1 : ts1) (t2 : ts2)

-- | The two types of a representational coercion, from its derivation.
rcoEnds :: foreach (sig :: Sig) (g :: List Entry) (rco :: RCo) -> RCoHas sig g rco t1 t2 -> Is2 t1 t2
rcoEnds _ _ (RCoPackPush l r _ _) (RCPackKind _ _ _ _) = Is2 l r
rcoEnds _ _ (RCoPackPush l r _ _) (RCPackField _ _ _ _ _) = Is2 l r
rcoEnds _ _ (RCoReplay l r _ _) RCReplay{} = Is2 l r
rcoEnds _ _ (RCoRefl t) (RCRefl _) = Is2 t t
rcoEnds sig g (RCoSym r) (RCSym d) = case rcoEnds sig g r d of
    Is2 t1 t2 -> Is2 t2 t1
rcoEnds sig g (RCoTrans r1 r2) (RCTrans d1 d2) = case rcoEnds sig g r1 d1 of
    Is2 t1 _ -> case rcoEnds sig g r2 d2 of
        Is2 _ t3 -> Is2 t1 t3
rcoEnds _ g (RCoVar _) (RCVar l) = rcoVarEnds g l
rcoEnds sig g (RCoRCoArrL r) (RCCoArrLR d) = case rcoEnds sig g r d of
    Is2 (TCoArrR a _ _) (TCoArrR b _ _) -> Is2 a b
rcoEnds sig g (RCoRCoArrR r) (RCCoArrRR d) = case rcoEnds sig g r d of
    Is2 (TCoArrR _ a _) (TCoArrR _ b _) -> Is2 a b
rcoEnds sig g (RCoSub co) (RCSub d) = coEnds sig g co d
rcoEnds sig _ (RCoNew d ts) (RCNew ld _) = case lookupVal sig ld of
    Is decl -> case decl of
        MkNewDecl _ rep -> Is2 (tConApp d ts) (substParams (revTys ts) rep)
rcoEnds sig g (RCoArr tm mf cpi r1 r2) (RCArr _ dpi _ _ d1 (RuntimeType _ ka1) _ d2 (RuntimeType _ kb1) _) = case coEnds sig g cpi dpi of
    Is2 mp1 mp2 -> case rcoEnds sig g r1 d1 of
        Is2 a1 a2 -> case rcoEnds sig g r2 d2 of
            Is2 b1 b2 -> case kindOfD sig g a1 ka1 of
                Is (KTy KClassSort h1) -> case kindOfD sig g b1 kb1 of
                    Is (KTy KClassSort h2) -> Is2 (TArr tm mf mp1 h1 h2 a1 b1) (TArr tm mf mp2 h1 h2 a2 b2)
rcoEnds sig g (RCoAll tm mf k r) (RCAll _ _ _ _ d) = case rcoEnds sig (EType k : g) r d of
    Is2 b1 b2 -> Is2 (TAll tm mf k b1) (TAll tm mf k b2)
rcoEnds sig g (RCoAllD tm cm kco rb) (RCAllD _ dm _ _ dk _ _ _ _ db) = case coEnds sig g cm dm of
    Is2 mf1 mf2 -> case kcoEnds sig g kco dk of
        Is2 k1 k2 -> case rcoEnds sig (EType k1 : g) rb db of
            Is2 b1 b2 -> Is2 (TAll tm mf1 k1 b1) (TAll tm mf2 k2 (adjustAllBody k1 kco b2))
rcoEnds sig g (RCoExists flag scoped) (RCExists d _ _) = case rcoEnds sig g scoped d of
    Is2 (TAll _ _ k1 b1) (TAll _ _ k2 b2) -> Is2 (TExists flag k1 b1) (TExists flag k2 b2)
rcoEnds sig g (RCoPi tm vl vr mp a r) (RCPi _ _ _ _ _ d) = case rcoEnds sig (ERet a : g) r d of
    Is2 b1 b2 -> Is2 (mkRetFun tm vl mp a b1) (mkRetFun tm vr mp a b2)
rcoEnds sig g (RCoPiD tm vl vr cpi r1 r2) (RCPiD _ dpi _ _ d1 _ _ _ _ d2) = case coEnds sig g cpi dpi of
    Is2 mp1 mp2 -> case coEnds sig g r1 d1 of
        Is2 a1 a2 -> case rcoEnds sig (ERet a1 : g) r2 d2 of
            Is2 b1 b2 -> Is2 (mkRetFun tm vl mp1 a1 b1) (mkRetFun tm vr mp2 a2 (instTm (shiftTy (Succ Zero) b2) (ECast (EVar Zero) (CoSym (shiftCo Zero r1)))))
rcoEnds sig g (RCoCon d rargs) (RCCon _ _ drs _ _) = case rcoArgsEnds sig g rargs drs of
    Is2 ts1 ts2 -> Is2 (tConApp d ts1) (tConApp d ts2)
rcoEnds sig g (RCoApp r co) (RCApp dr dc _ _) = case rcoEnds sig g r dr of
    Is2 f1 f2 -> case coEnds sig g co dc of
        Is2 a1 a2 -> Is2 (TApp f1 a1) (TApp f2 a2)
rcoEnds sig g (RCoFunDom r) (RCFunDom v1 v2 d) = case rcoEnds sig g r d of
    Is2 t1 t2 -> case funParts t1 v1 of
        Is2 a1 _ -> case funParts t2 v2 of
            Is2 a2 _ -> Is2 a1 a2
rcoEnds sig g (RCoFunInst r e) (RCFunInst v1 v2 d _) = case rcoEnds sig g r d of
    Is2 t1 t2 -> case funParts t1 v1 of
        Is2 _ b1 -> case funParts t2 v2 of
            Is2 _ b2 -> Is2 (instTm b1 (ECastR e (RCoSym (RCoFunDom r)))) (instTm b2 e)
rcoEnds sig g (RCoDom r) (RCDom d) = case rcoEnds sig g r d of
    Is2 (TArr _ _ _ _ _ a1 _) (TArr _ _ _ _ _ a2 _) -> Is2 a1 a2
rcoEnds sig g (RCoSoloField r) (RCSoloField _ _ d) = case rcoEnds sig g r d of
    Is2 (TSolo a) (TSolo b) -> Is2 a b
rcoEnds sig g (RCoCod r) (RCCod d) = case rcoEnds sig g r d of
    Is2 (TArr _ _ _ _ _ _ b1) (TArr _ _ _ _ _ _ b2) -> Is2 b1 b2
rcoEnds sig g (RCoInst r t) (RCInst d _) = case rcoEnds sig g r d of
    Is2 (TAll _ _ _ b1) (TAll _ _ _ b2) -> Is2 (instTy b1 t) (instTy b2 t)
rcoEnds sig g (RCoInstK r t) (RCInstK d _) = case rcoEnds sig g r d of
    Is2 (TAll _ _ _ b1) (TAll _ _ _ b2) -> Is2 (instTy b1 (TTm (ECast (unreflect t) (CoSym (CoKindDom (KCoAllDom r)))))) (instTy b2 t)
rcoEnds sig g (RCoInstArr r t) (RCInstArr _ d _) = case rcoEnds sig g r d of
    Is2 (TAll _ _ _ b1) (TAll _ _ _ b2) -> Is2 (instTy b1 (TCast t (KCoSym (KCoAllDom r)))) (instTy b2 t)
rcoEnds sig g (RCoPiDom r) (RCPiDom d) = case rcoEnds sig g r d of
    Is2 (TPi _ _ _ a1 _) (TPi _ _ _ a2 _) -> Is2 a1 a2
rcoEnds sig g (RCoInstR r e) (RCInstR d _) = case rcoEnds sig g r d of
    Is2 (TPi _ _ _ _ b1) (TPi _ _ _ _ b2) -> Is2 (instTm b1 (ECastR e (RCoSym (RCoPiDom r)))) (instTm b2 e)
rcoEnds sig g (RCoCoInst r co) (RCCoInst d _) = case rcoEnds sig g r d of
    Is2 (TCoArr _ _ _ _ b1) (TCoArr _ _ _ _ b2) ->
        Is2
            (instCo b1 (CoTrans (CoCoArrL r) (CoTrans co (CoSym (CoCoArrR r)))))
            (instCo b2 co)
rcoEnds sig g (RCoRCoInst r co) (RCCoInstR d _) = case rcoEnds sig g r d of
    Is2 (TCoArrR _ _ b1) (TCoArrR _ _ b2) ->
        Is2
            (instRCo b1 (RCoTrans (RCoRCoArrL r) (RCoTrans co (RCoSym (RCoRCoArrR r)))))
            (instRCo b2 co)
rcoEnds sig g (RCoField j k xs kos es r) (RCField d eqSp1 eqSp2 ld lc _ _ sa _ eq1 eq2) = case rcoEnds sig g r d of
    Is2 u1 u2 -> case isConSpineVal (tConSpine u1) eqSp1 of
        Is2 _ ts1 -> case isConSpineVal (tConSpine u2) eqSp2 of
            Is2 _ ts2 -> case slotVal sig ld lc sa of
                Is2 slots _ -> case justVal (instSlotAt slots k (tyArgs (revTys ts1)) xs kos es) eq1 of
                    Is t1 ->
                        case justVal
                            ( instSlotAt
                                slots
                                k
                                (tyArgs (revTys ts2))
                                (pushXsOrdR (slotOrder slots) j r xs Zero xs kos es)
                                (pushKosOrdR (slotOrder slots) j r xs Zero kos es kos es)
                                (pushEsOrdR (slotOrder slots) j r xs Zero kos es kos es)
                            )
                            eq2 of
                            Is t2 -> Is2 t1 t2
rcoEnds sig g (RCoSizeArr c1 r2) (RCSizeArr d1 d2 _ _ _ _) = case coEnds sig g c1 d1 of
    Is2 p1 p2 -> case rcoEnds sig g r2 d2 of
        Is2 b1 b2 -> Is2 (TSizeArr p1 b1) (TSizeArr p2 b2)
rcoEnds sig g (RCoSizeArrCod rco) (RCSizeArrCod d) = case rcoEnds sig g rco d of
    Is2 (TSizeArr _ b1) (TSizeArr _ b2) -> Is2 b1 b2
rcoEnds sig g (RCoUTuple rs rcos) (RCUTuple drcos _ _) = case rcoListEnds sig g rcos drcos of
    Is2 ts1 ts2 -> Is2 (TUnboxedTuple rs ts1) (TUnboxedTuple rs ts2)
rcoEnds sig g (RCoUTupleElem _ rco) (RCUTupleElem d l1 l2) = case rcoEnds sig g rco d of
    Is2 (TUnboxedTuple _ ts1) (TUnboxedTuple _ ts2) -> case lookupVal ts1 l1 of
        Is t1 -> case lookupVal ts2 l2 of
            Is t2 -> Is2 t1 t2
rcoEnds sig g (RCoUSum rs rcos) (RCUSum drcos _ _) = case rcoListEnds sig g rcos drcos of
    Is2 ts1 ts2 -> Is2 (TUnboxedSum rs ts1) (TUnboxedSum rs ts2)
rcoEnds sig g (RCoUSumElem _ rco) (RCUSumElem d l1 l2) = case rcoEnds sig g rco d of
    Is2 (TUnboxedSum _ ts1) (TUnboxedSum _ ts2) -> case lookupVal ts1 l1 of
        Is t1 -> case lookupVal ts2 l2 of
            Is t2 -> Is2 t1 t2

-- | 'rcoEnds' on each coercion of a list.
rcoListEnds :: foreach (sig :: Sig) (g :: List Entry) (rcos :: List RCo) -> RCoList sig g rcos ts1 ts2 -> Is2 ts1 ts2
rcoListEnds _ _ [] RCoListNil = Is2 [] []
rcoListEnds sig g (rco : rcos) (RCoListCons d rest) = case rcoEnds sig g rco d of
    Is2 t1 t2 -> case rcoListEnds sig g rcos rest of
        Is2 ts1 ts2 -> Is2 (t1 : ts1) (t2 : ts2)

-- | 'rcoEnds' on the arguments of 'RCoCon'.
rcoArgsEnds :: foreach (sig :: Sig) (g :: List Entry) (rargs :: List RArg) -> RCoArgs sig g rargs rs ts1 ts2 -> Is2 ts1 ts2
rcoArgsEnds _ _ [] RCoArgsNil = Is2 [] []
rcoArgsEnds sig g (RANom co : rargs) (RCoArgsNom c rest) = case coEnds sig g co c of
    Is2 t1 t2 -> case rcoArgsEnds sig g rargs rest of
        Is2 ts1 ts2 -> Is2 (t1 : ts1) (t2 : ts2)
rcoArgsEnds sig g (RARep r : rargs) (RCoArgsRep d rest) = case rcoEnds sig g r d of
    Is2 t1 t2 -> case rcoArgsEnds sig g rargs rest of
        Is2 ts1 ts2 -> Is2 (t1 : ts1) (t2 : ts2)
rcoArgsEnds sig g (RAPhant t1 t2 : rargs) (RCoArgsPhant rest) = case rcoArgsEnds sig g rargs rest of
    Is2 ts1 ts2 -> Is2 (t1 : ts1) (t2 : ts2)

-- | The two types of a directed sub-multiplicity coercion, from its derivation.
subMultEnds :: foreach (sig :: Sig) (g :: List Entry) (sc :: SubMultCo) -> SubMultHas sig g sc t1 t2 -> Is2 t1 t2
subMultEnds _ _ (SMCoRefl t) SMRefl = Is2 t t
subMultEnds _ _ (SMCoOne tm mf w ha hb a b) SMOne{} =
    Is2 (TArr tm mf TMultOne ha hb a b) (TArr tm mf w ha hb a b)
subMultEnds sig g (SMCoArr tm mf mp ha hb sc1 sc2) (SMArr _ _ _ _ _ _ d1 d2) = case subMultEnds sig g sc1 d1 of
    Is2 a2 a1 -> case subMultEnds sig g sc2 d2 of
        Is2 b1 b2 -> Is2 (TArr tm mf mp ha hb a1 b1) (TArr tm mf mp ha hb a2 b2)
subMultEnds sig g (SMCoAll tm mf k sc) (SMAll _ _ _ _ d) = case subMultEnds sig (EType k : g) sc d of
    Is2 b1 b2 -> Is2 (TAll tm mf k b1) (TAll tm mf k b2)
subMultEnds sig g (SMCoPi tm vis mp a sc) (SMPi _ _ _ _ _ _ d) = case subMultEnds sig (ERet a : g) sc d of
    Is2 b1 b2 -> Is2 (TPi tm vis mp a b1) (TPi tm vis mp a b2)
subMultEnds sig g (SMCoTrans c1 c2) (SMTrans d1 d2) = case subMultEnds sig g c1 d1 of
    Is2 t1 _ -> case subMultEnds sig g c2 d2 of
        Is2 _ t3 -> Is2 t1 t3

-- | The predicate of a size-ordering evidence derivation, as a retained value.
sizeOrdPredOfD :: foreach (sig :: Sig) (g :: List Entry) (ev :: SizeOrdEv) -> SizeOrdHas sig g ev p -> Is p
sizeOrdPredOfD _ g (SOrdVar _) (SO_Var l) = sizeOrdTypeAt g l
sizeOrdPredOfD sig g (SOrdCast ev c1 c2) (SO_CastLt dev d1 d2 _ _) = case sizeOrdPredOfD sig g ev dev of
    Is (TSizeLt s _ _) -> case coEnds sig g c1 d1 of
        Is2 _ i2 -> case coEnds sig g c2 d2 of
            Is2 _ j2 -> Is (TSizeLt s i2 j2)
sizeOrdPredOfD sig g (SOrdCast ev c1 c2) (SO_CastLe dev d1 d2 _ _) = case sizeOrdPredOfD sig g ev dev of
    Is (TSizeLe s _ _) -> case coEnds sig g c1 d1 of
        Is2 _ i2 -> case coEnds sig g c2 d2 of
            Is2 _ j2 -> Is (TSizeLe s i2 j2)
sizeOrdPredOfD _ _ (SOrdReflLe s i) (SO_ReflLe _) = Is (TSizeLe s i i)
sizeOrdPredOfD _ _ (SOrdZeroLe i) (SO_ZeroLe _) = Is (TSizeLe SortSize TSize0 i)
sizeOrdPredOfD _ _ (SOrdUpLt i) (SO_UpLt _) = Is (TSizeLt SortSize i (TSizeUp i))
sizeOrdPredOfD sig g (SOrdTransLe s e1 e2) (SO_TransLe d1 d2) = case sizeOrdPredOfD sig g e1 d1 of
    Is (TSizeLe _ i _) -> case sizeOrdPredOfD sig g e2 d2 of
        Is (TSizeLe _ _ m) -> Is (TSizeLe s i m)
sizeOrdPredOfD sig g (SOrdTransLt s e1 e2) (SO_TransLt d1 d2) = case sizeOrdPredOfD sig g e1 d1 of
    Is (TSizeLt _ i _) -> case sizeOrdPredOfD sig g e2 d2 of
        Is (TSizeLt _ _ m) -> Is (TSizeLt s i m)
sizeOrdPredOfD sig g (SOrdTransLtLe s e1 e2) (SO_TransLtLe d1 d2) = case sizeOrdPredOfD sig g e1 d1 of
    Is (TSizeLt _ i _) -> case sizeOrdPredOfD sig g e2 d2 of
        Is (TSizeLe _ _ m) -> Is (TSizeLt s i m)
sizeOrdPredOfD sig g (SOrdTransLeLt s e1 e2) (SO_TransLeLt d1 d2) = case sizeOrdPredOfD sig g e1 d1 of
    Is (TSizeLe _ i _) -> case sizeOrdPredOfD sig g e2 d2 of
        Is (TSizeLt _ _ m) -> Is (TSizeLt s i m)
sizeOrdPredOfD sig g (SOrdLtToLe e) (SO_LtToLe d) = case sizeOrdPredOfD sig g e d of
    Is (TSizeLt _ i j) -> Is (TSizeLe SortSize i j)
sizeOrdPredOfD sig g (SOrdUpMonoLe e) (SO_UpMonoLe d) = case sizeOrdPredOfD sig g e d of
    Is (TSizeLe _ i j) -> Is (TSizeLe SortSize (TSizeUp i) (TSizeUp j))
sizeOrdPredOfD sig g (SOrdUpMonoLt e) (SO_UpMonoLt d) = case sizeOrdPredOfD sig g e d of
    Is (TSizeLt _ i j) -> Is (TSizeLt SortSize (TSizeUp i) (TSizeUp j))
sizeOrdPredOfD sig g (SOrdLtUp e) (SO_LtUp d) = case sizeOrdPredOfD sig g e d of
    Is (TSizeLt _ i (TSizeUp j)) -> Is (TSizeLe SortSize i j)
sizeOrdPredOfD sig g (SOrdUpLe e) (SO_UpLe d) = case sizeOrdPredOfD sig g e d of
    Is (TSizeLe _ (TSizeUp i) j) -> Is (TSizeLt SortSize i j)
sizeOrdPredOfD _ _ (SOrdMaxL i j) (SO_MaxL _ _) = Is (TSizeLe SortSize i (TSizeMax i j))
sizeOrdPredOfD _ _ (SOrdMaxR i j) (SO_MaxR _ _) = Is (TSizeLe SortSize j (TSizeMax i j))
sizeOrdPredOfD sig g (SOrdMaxLubLe e1 e2) (SO_MaxLubLe d1 d2) = case sizeOrdPredOfD sig g e1 d1 of
    Is (TSizeLe _ i m) -> case sizeOrdPredOfD sig g e2 d2 of
        Is (TSizeLe _ j _) -> Is (TSizeLe SortSize (TSizeMax i j) m)
sizeOrdPredOfD sig g (SOrdMaxLubLt s e1 e2) (SO_MaxLubLt d1 d2) = case sizeOrdPredOfD sig g e1 d1 of
    Is (TSizeLt _ i m) -> case sizeOrdPredOfD sig g e2 d2 of
        Is (TSizeLt _ j _) -> Is (TSizeLt s (TSizeMax i j) m)
sizeOrdPredOfD _ _ (SOrdFinInf i) (SO_FinInf _) = Is (TSizeLt SortExtSize i TSizeInfty)
sizeOrdPredOfD _ _ (SOrdLeInf x) (SO_LeInf _) = Is (TSizeLe SortExtSize x TSizeInfty)
sizeOrdPredOfD _ _ (SOrdExtZeroLe x) (SO_ExtZeroLe _) = Is (TSizeLe SortExtSize (TSizeFin TSize0) x)
sizeOrdPredOfD sig g (SOrdFinMonoLe e) (SO_FinMonoLe d) = case sizeOrdPredOfD sig g e d of
    Is (TSizeLe _ i j) -> Is (TSizeLe SortExtSize (TSizeFin i) (TSizeFin j))
sizeOrdPredOfD sig g (SOrdFinUnpackLe e) (SO_FinUnpackLe d) = case sizeOrdPredOfD sig g e d of
    Is (TSizeLe _ (TSizeFin i) (TSizeFin j)) -> Is (TSizeLe SortSize i j)
sizeOrdPredOfD sig g (SOrdFinLt e) (SO_FinLt d) = case sizeOrdPredOfD sig g e d of
    Is (TSizeLt _ i j) -> Is (TSizeLt SortExtSize i (TSizeFin j))
sizeOrdPredOfD sig g (SOrdFinUnpackLt e) (SO_FinUnpackLt d) = case sizeOrdPredOfD sig g e d of
    Is (TSizeLt _ i (TSizeFin j)) -> Is (TSizeLt SortSize i j)
sizeOrdPredOfD sig g (SOrdExtLtToLe e) (SO_ExtLtToLe d) = case sizeOrdPredOfD sig g e d of
    Is (TSizeLt _ i x) -> Is (TSizeLe SortExtSize (TSizeFin i) x)
sizeOrdPredOfD sig g (SOrdExtUpLe e) (SO_ExtUpLe d) = case sizeOrdPredOfD sig g e d of
    Is (TSizeLe _ (TSizeFin (TSizeUp i)) x) -> Is (TSizeLt SortExtSize i x)
sizeOrdPredOfD sig g (SOrdExtLtToUpLe e) (SO_ExtLtToUpLe d) = case sizeOrdPredOfD sig g e d of
    Is (TSizeLt _ i x) -> Is (TSizeLe SortExtSize (TSizeFin (TSizeUp i)) x)
sizeOrdPredOfD sig g (SOrdExtMaxLubLe e1 e2) (SO_ExtMaxLubLe d1 d2) = case sizeOrdPredOfD sig g e1 d1 of
    Is (TSizeLe _ (TSizeFin i) x) -> case sizeOrdPredOfD sig g e2 d2 of
        Is (TSizeLe _ (TSizeFin j) _) -> Is (TSizeLe SortExtSize (TSizeFin (TSizeMax i j)) x)

-- | The two endpoint types of a directed size-subtyping derivation.
sizeSubEnds :: foreach (sig :: Sig) (g :: List Entry) (sc :: SizeSubEv) -> SizeSubHas sig g sc a b -> Is2 a b
sizeSubEnds _ g (SSubVar _) (SSubVarEv l) = sizeSubEndsAt g l
sizeSubEnds sig g (SubCast _ co) (SSubCast _ dco _ _ _) = case coEnds sig g co dco of
    Is2 _ (TSizeSub a2 b2) -> Is2 a2 b2
sizeSubEnds _ _ (SubRefl a) (SSubRefl _) = Is2 a a
sizeSubEnds sig g (SubTrans s1 s2) (SSubTrans d1 d2) = case sizeSubEnds sig g s1 d1 of
    Is2 a _ -> case sizeSubEnds sig g s2 d2 of
        Is2 _ c -> Is2 a c
sizeSubEnds sig g (SubFun tm mf mp s1 s2) (SSubFun _ _ _ _ _ _ d1 d2) = case sizeSubEnds sig g s1 d1 of
    Is2 a2 a1 -> case sizeSubEnds sig g s2 d2 of
        Is2 b1 b2 -> Is2 (TArr tm mf mp TypeHeadLifted TypeHeadLifted a1 b1) (TArr tm mf mp TypeHeadLifted TypeHeadLifted a2 b2)
sizeSubEnds sig g (SubDelay s i k f h _ _) (SSubDelay _ _ _ _ kf kh _ _) = case kindOfD sig g f kf of
    Is (KFun mf1 _ _) -> case kindOfD sig g h kh of
        Is (KFun mf2 _ _) -> Is2 (TDelayed s mf1 i f) (TDelayed s mf2 k h)
sizeSubEnds _ _ (SubCov _ d pre post i j _) SSubCov{} = Is2 (tConApp d (appendTys pre (i : post))) (tConApp d (appendTys pre (j : post)))
sizeSubEnds _ _ (SubContra _ d pre post i j _) SSubContra{} = Is2 (tConApp d (appendTys pre (i : post))) (tConApp d (appendTys pre (j : post)))

-- | Retained parts of @TSizeArr p b@.
type SizeArrParts :: Ty -> Type
data SizeArrParts t where
    SizeArrParts :: foreach (p :: Ty) (b :: Ty) -> SizeArrParts (TSizeArr p b)

-- | Extract @p@ and @b@ of @TSizeArr p b@.
sizeArrParts :: Is (TSizeArr p b) -> SizeArrParts (TSizeArr p b)
sizeArrParts (Is (TSizeArr p b)) = SizeArrParts p b

-- | Retained parts of @TDelayed s mf i f@.
type DelayedParts :: Ty -> Type
data DelayedParts t where
    DelayedParts :: foreach (s :: SizeSort) (i :: Ty) (f :: Ty) -> DelayedParts (TDelayed s mf i f)

-- | Extract @s@, @i@, and @f@ of @TDelayed s mf i f@.
delayedParts :: Is (TDelayed s mf i f) -> DelayedParts (TDelayed s mf i f)
delayedParts (Is (TDelayed s _ i f)) = DelayedParts s i f

-- | Retained parts of @TDelayed s mf i f@ including its matchability flag @mf@.
type DelayedFullParts :: Ty -> Type
data DelayedFullParts t where
    DelayedFullParts :: foreach (s :: SizeSort) (mf :: Ty) (i :: Ty) (f :: Ty) -> DelayedFullParts (TDelayed s mf i f)

-- | Extract @s@, @mf@, @i@, and @f@ of @TDelayed s mf i f@.
delayedFullParts :: Is (TDelayed s mf i f) -> DelayedFullParts (TDelayed s mf i f)
delayedFullParts (Is (TDelayed s mf i f)) = DelayedFullParts s mf i f

-- | Look up a constructor telescope and one slot type from the signature.
slotVal ::
    forall d ks cs j slots k f r.
    foreach (sig :: Sig) ->
    LookupAlg sig d ks cs ->
    Lookup cs j (MkCon slots) ->
    SlotAt slots k f r ->
    Is2 slots f
slotVal sig (LookupAlg ld alg) lc sa = case lookupVal sig ld of
    Is decl -> case alg of
        AlgInd -> case decl of
            MkDecl _ cs' -> case lookupVal cs' lc of
                Is (MkCon ss) -> case slotAtVal ss sa of
                    Is u -> Is2 ss u
        AlgCo -> case decl of
            MkCoDecl _ cs' -> case lookupVal cs' lc of
                Is (MkCon ss) -> case slotAtVal ss sa of
                    Is u -> Is2 ss u

-- | Retained parts of @TArr tm mf mp h1 h2 a b@.
type ArrParts :: Ty -> Type
data ArrParts t where
    ArrParts :: foreach (mf :: Ty) (mp :: Ty) (a :: Ty) (b :: Ty) -> ArrParts (TArr tm mf mp h1 h2 a b)

-- | Retained parts of @TArr tm mf mp h1 h2 a b@ including both sort classifier heads.
type ArrFullParts :: Ty -> Type
data ArrFullParts t where
    ArrFullParts :: foreach (mf :: Ty) (mp :: Ty) (h1 :: Ty) (h2 :: Ty) (a :: Ty) (b :: Ty) -> ArrFullParts (TArr tm mf mp h1 h2 a b)

-- | Extract @mf@, @mp@, @a@ and @b@ of @TArr tm mf mp h1 h2 a b@.
arrParts :: Is (TArr tm mf mp h1 h2 a b) -> ArrParts (TArr tm mf mp h1 h2 a b)
arrParts (Is (TArr _ mf mp _ _ a b)) = ArrParts mf mp a b

-- | Extract @mf@, @mp@, @h1@, @h2@, @a@ and @b@ of @TArr tm mf mp h1 h2 a b@.
arrFullParts :: Is (TArr tm mf mp h1 h2 a b) -> ArrFullParts (TArr tm mf mp h1 h2 a b)
arrFullParts (Is (TArr _ mf mp h1 h2 a b)) = ArrFullParts mf mp h1 h2 a b

-- | Extract the termination mode of @TArr tm mf mp h1 h2 a b@.
arrMode :: Is (TArr tm mf mp h1 h2 a b) -> Is tm
arrMode (Is (TArr tm _ _ _ _ _ _)) = Is tm

-- | Retained parts of @TPi tm vis mp a b@.
type PiParts :: Ty -> Type
data PiParts t where
    PiParts :: foreach (vis :: RetVis) (mp :: Ty) (a :: Ty) (b :: Ty) -> PiParts (TPi tm vis mp a b)

-- | Extract @vis@, @mp@, @a@ and @b@ of @TPi tm vis mp a b@.
piParts :: Is (TPi tm vis mp a b) -> PiParts (TPi tm vis mp a b)
piParts (Is (TPi _ vis mp a b)) = PiParts vis mp a b

-- | Extract the termination mode of @TPi tm vis mp a b@.
piMode :: Is (TPi tm vis mp a b) -> Is tm
piMode (Is (TPi tm _ _ _ _)) = Is tm

-- | Retained parts of @TAll tm mf k b@.
type AllParts :: Ty -> Type
data AllParts t where
    AllParts :: foreach (mf :: Ty) (k :: Kind) (b :: Ty) -> AllParts (TAll tm mf k b)

-- | Extract @mf@, @k@ and @b@ of @TAll tm mf k b@.
allParts :: Is (TAll tm mf k b) -> AllParts (TAll tm mf k b)
allParts (Is (TAll _ mf k b)) = AllParts mf k b

-- | Extract the termination mode of @TAll tm mf k b@.
allMode :: Is (TAll tm mf k b) -> Is tm
allMode (Is (TAll tm _ _ _)) = Is tm

-- | Retained parts of @TCoArr k1 k2 t1 t2 b@.
type CoArrParts :: Ty -> Type
data CoArrParts t where
    CoArrParts :: foreach (t1 :: Ty) (t2 :: Ty) (b :: Ty) -> CoArrParts (TCoArr k1 k2 t1 t2 b)

-- | Retained parts of @TCoArr k1 k2 t1 t2 b@ including both endpoint kinds.
type CoArrFullParts :: Ty -> Type
data CoArrFullParts t where
    CoArrFullParts :: foreach (k1 :: Kind) (k2 :: Kind) (t1 :: Ty) (t2 :: Ty) (b :: Ty) -> CoArrFullParts (TCoArr k1 k2 t1 t2 b)

type RCoArrParts :: Ty -> Type
data RCoArrParts t where
    RCoArrParts :: foreach (t1 :: Ty) (t2 :: Ty) (b :: Ty) -> RCoArrParts (TCoArrR t1 t2 b)

-- | Extract @t1@, @t2@ and @b@ of @TCoArr k1 k2 t1 t2 b@.
coArrParts :: Is (TCoArr k1 k2 t1 t2 b) -> CoArrParts (TCoArr k1 k2 t1 t2 b)
coArrParts (Is (TCoArr _ _ t1 t2 b)) = CoArrParts t1 t2 b

-- | Extract @k1@, @k2@, @t1@, @t2@ and @b@ of @TCoArr k1 k2 t1 t2 b@.
coArrFullParts :: Is (TCoArr k1 k2 t1 t2 b) -> CoArrFullParts (TCoArr k1 k2 t1 t2 b)
coArrFullParts (Is (TCoArr k1 k2 t1 t2 b)) = CoArrFullParts k1 k2 t1 t2 b

rcoArrParts :: Is (TCoArrR t1 t2 b) -> RCoArrParts (TCoArrR t1 t2 b)
rcoArrParts (Is (TCoArrR t1 t2 b)) = RCoArrParts t1 t2 b

-- | Retained parts of @TPro d i ts fs@.
type ProParts :: Ty -> Type
data ProParts t where
    ProParts :: foreach (d :: Nat) (i :: Nat) (ts :: List Ty) (fs :: List Ty) -> ProParts (TPro d i ts fs)

-- | Extract @d@, @i@, @ts@ and @fs@ of @TPro d i ts fs@.
proParts :: Is (TPro d i ts fs) -> ProParts (TPro d i ts fs)
proParts (Is (TPro d i ts fs)) = ProParts d i ts fs

-- | The domain of a function type, as a retained value.
arrDom :: Is (TArr tm mf mp h1 h2 a b) -> Is a
arrDom (Is (TArr _ _ _ _ _ a _)) = Is a

-- | The result of a function type, as a retained value.
arrResult :: Is (TArr tm mf mp h1 h2 a b) -> Is b
arrResult (Is (TArr _ _ _ _ _ _ b)) = Is b

-- | The domain of a dependent function type, as a retained value.
piDom :: Is (TPi tm vis mp a b) -> Is a
piDom (Is (TPi _ _ _ a _)) = Is a

-- | The body of a dependent function type, as a retained value.
piBody :: Is (TPi tm vis mp a b) -> Is b
piBody (Is (TPi _ _ _ _ b)) = Is b

-- | The body of a universal type, as a retained value.
allBody :: Is (TAll tm mf k b) -> Is b
allBody (Is (TAll _ _ _ b)) = Is b

-- | The left index type of a coercion function type, as a retained value.
coArrL :: Is (TCoArr k1 k2 t1 t2 b) -> Is t1
coArrL (Is (TCoArr _ _ t1 _ _)) = Is t1

rcoArrL :: Is (TCoArrR t1 t2 b) -> Is t1
rcoArrL (Is (TCoArrR t1 _ _)) = Is t1

-- | The right index type of a coercion function type, as a retained value.
coArrR :: Is (TCoArr k1 k2 t1 t2 b) -> Is t2
coArrR (Is (TCoArr _ _ _ t2 _)) = Is t2

rcoArrR :: Is (TCoArrR t1 t2 b) -> Is t2
rcoArrR (Is (TCoArrR _ t2 _)) = Is t2

-- | The body of a coercion function type, as a retained value.
coArrBody :: Is (TCoArr k1 k2 t1 t2 b) -> Is b
coArrBody (Is (TCoArr _ _ _ _ b)) = Is b

rcoArrBody :: Is (TCoArrR t1 t2 b) -> Is b
rcoArrBody (Is (TCoArrR _ _ b)) = Is b

-- | The field arguments of a promoted constructor, as a retained value.
proArgs :: Is (TPro d i ts fs) -> Is fs
proArgs (Is (TPro _ _ _ fs)) = Is fs

-- | Extract retained @d@ and @ts@ from an equality @sp :~: IsConSpine d ts@.
isConSpineVal :: foreach (sp :: ConSpine) -> sp :~: IsConSpine d ts -> Is2 d ts
isConSpineVal (IsConSpine d ts) Refl = Is2 d ts
isConSpineVal IsCastSpine eq = case eq of {}
isConSpineVal NoConSpine eq = case eq of {}

-- | Split @Is (applyTyArgs f ts)@ using a 'KArgs' spine witness on @ts@.
applyArgsSplit ::
    forall sig g f ts ks env.
    Is (applyTyArgs f ts) ->
    KArgs sig g ts ks env ->
    Is2 f ts
applyArgsSplit (Is f) KArgsNil = Is2 f []
applyArgsSplit it (KArgsCons _ ka) = case applyArgsSplit it ka of
    Is2 (TApp f t) ts -> Is2 f (t : ts)

-- | Extract @d@ and @ts@ of @tConApp d ts@ using a 'KArgs' spine witness on @ts@.
conPartsKArgs ::
    forall sig g d decl ts ks env.
    Lookup sig d decl ->
    Is (tConApp d ts) ->
    KArgs sig g ts ks env ->
    Is2 d ts
conPartsKArgs _ it ka = case applyArgsSplit @_ @_ @(TCon d) it ka of
    Is2 (TCon d') ts -> Is2 d' ts

-- | Extract the arguments of @tConApp d ts@ using a 'KArgs' spine witness on @ts@.
conArgsKArgs ::
    forall sig g d decl ts ks env.
    Lookup sig d decl ->
    Is (tConApp d ts) ->
    KArgs sig g ts ks env ->
    Is ts
conArgsKArgs l it ka = case conPartsKArgs l it ka of
    Is2 _ ts -> Is ts

-- | Empty list is a right unit of 'appendTys'.
appendTysNil :: foreach (ts :: List Ty) -> appendTys ts [] :~: ts
appendTysNil [] = Refl
appendTysNil (_ : ts) = case appendTysNil ts of
    Refl -> Refl

-- | Curried type application distributes over 'appendTys'.
applyTyArgsAppend ::
    foreach (f :: Ty) (us :: List Ty) (vs :: List Ty) ->
    applyTyArgs (applyTyArgs f us) vs :~: applyTyArgs f (appendTys us vs)
applyTyArgsAppend _ [] _ = Refl
applyTyArgsAppend f (u : us) vs = applyTyArgsAppend (TApp f u) us vs

-- | Decomposing @applyTyArgs f ts@ onto @acc@ appends @ts@ onto @acc@.
tConSpineAccApply ::
    foreach (f :: Ty) (ts :: List Ty) (acc :: List Ty) ->
    tConSpineAcc (applyTyArgs f ts) acc :~: tConSpineAcc f (appendTys ts acc)
tConSpineAccApply _ [] _ = Refl
tConSpineAccApply f (t : ts) acc = tConSpineAccApply (TApp f t) ts acc

-- | Decomposing @tConApp d ts@ yields @IsConSpine d ts@.
tConSpineConApp :: foreach (d :: Nat) (ts :: List Ty) -> tConSpine (tConApp d ts) :~: IsConSpine d ts
tConSpineConApp d ts = case tConSpineAccApply (TCon d) ts [] of
    Refl -> case appendTysNil ts of
        Refl -> Refl

-- | Soundness of 'tConSpineAcc': @tConSpineAcc t acc == IsConSpine d us@ implies @applyTyArgs t acc == tConApp d us@.
tConSpineAccSound ::
    foreach (t :: Ty) (acc :: List Ty) ->
    tConSpineAcc t acc :~: IsConSpine d us ->
    applyTyArgs t acc :~: tConApp d us
tConSpineAccSound (TCon _) _ Refl = Refl
tConSpineAccSound (TApp f a) acc eq = tConSpineAccSound f (a : acc) eq
tConSpineAccSound (TVar _) _ eq = case eq of {}
tConSpineAccSound TSort _ eq = case eq of {}
tConSpineAccSound (TTypeHead _ _) _ eq = case eq of {}
tConSpineAccSound TLevity _ eq = case eq of {}
tConSpineAccSound (TLevVal _) _ eq = case eq of {}
tConSpineAccSound TRuntimeRep _ eq = case eq of {}
tConSpineAccSound (TRepBoxed _) _ eq = case eq of {}
tConSpineAccSound (TRepScalar _) _ eq = case eq of {}
tConSpineAccSound (TRepTuple _) _ eq = case eq of {}
tConSpineAccSound (TRepSum _) _ eq = case eq of {}
tConSpineAccSound (TStatePrim _) _ eq = case eq of {}
tConSpineAccSound (TUnboxedTuple _ _) _ eq = case eq of {}
tConSpineAccSound (TUnboxedSum _ _) _ eq = case eq of {}
tConSpineAccSound TMatchability _ eq = case eq of {}
tConSpineAccSound TMultiplicity _ eq = case eq of {}
tConSpineAccSound TMultOne _ eq = case eq of {}
tConSpineAccSound TMultMany _ eq = case eq of {}
tConSpineAccSound (TMultMul _ _) _ eq = case eq of {}
tConSpineAccSound TSize _ eq = case eq of {}
tConSpineAccSound TExtSize _ eq = case eq of {}
tConSpineAccSound TSize0 _ eq = case eq of {}
tConSpineAccSound (TSizeUp _) _ eq = case eq of {}
tConSpineAccSound (TSizeMax _ _) _ eq = case eq of {}
tConSpineAccSound (TSizeFin _) _ eq = case eq of {}
tConSpineAccSound TSizeInfty _ eq = case eq of {}
tConSpineAccSound (TSizeLt _ _ _) _ eq = case eq of {}
tConSpineAccSound (TSizeLe _ _ _) _ eq = case eq of {}
tConSpineAccSound (TSizeSub _ _) _ eq = case eq of {}
tConSpineAccSound (TDelayed _ _ _ _) _ eq = case eq of {}
tConSpineAccSound (TSizeArr _ _) _ eq = case eq of {}
tConSpineAccSound (TPrim _) _ eq = case eq of {}
tConSpineAccSound (TSolo _) _ eq = case eq of {}
tConSpineAccSound (THidden _) _ eq = case eq of {}
tConSpineAccSound (TFam _ _) _ eq = case eq of {}
tConSpineAccSound (TArr _ _ _ _ _ _ _) _ eq = case eq of {}
tConSpineAccSound (TAll _ _ _ _) _ eq = case eq of {}
tConSpineAccSound (TExists _ _ _) _ eq = case eq of {}
tConSpineAccSound (TPi _ _ _ _ _) _ eq = case eq of {}
tConSpineAccSound (TCoArr _ _ _ _ _) _ eq = case eq of {}
tConSpineAccSound (TCoArrR _ _ _) _ eq = case eq of {}
tConSpineAccSound (TCast _ _) _ eq = case eq of {}
tConSpineAccSound (TCApp _ _) _ eq = case eq of {}
tConSpineAccSound (TPro _ _ _ _) _ eq = case eq of {}
tConSpineAccSound (TTm _) _ eq = case eq of {}

-- | Soundness of 'tConSpine': @tConSpine t == IsConSpine d ts@ implies @t == tConApp d ts@.
tConSpineSound ::
    foreach (t :: Ty) ->
    tConSpine t :~: IsConSpine d ts ->
    t :~: tConApp d ts
tConSpineSound t eq = tConSpineAccSound t [] eq

-- | The well-formedness of a datatype declaration of a well-formed signature.
wfDeclAt :: WfDecls sig ds -> Lookup ds d (MkDecl ks cs) -> WfCons sig ks cs
wfDeclAt wd LHere = case wd of
    WfDeclsCons _ wc _ -> wc
wfDeclAt wd (LThere l) = case wd of
    WfDeclsCons _ _ wd' -> wfDeclAt wd' l
    WfDeclsCoCons _ _ wd' -> wfDeclAt wd' l
    WfDeclsNew _ wd' -> wfDeclAt wd' l
    WfDeclsFamily _ _ _ wd' -> wfDeclAt wd' l
    WfDeclsIdxFamily _ _ _ _ _ wd' -> wfDeclAt wd' l

-- | The well-formedness of an algebraic (inductive or coinductive) declaration.
wfAlgAt :: WfDecls sig ds -> LookupAlg ds d ks cs -> WfCons sig ks cs
wfAlgAt wd (LookupAlg LHere alg) = case alg of
    AlgInd -> case wd of
        WfDeclsCons _ wc _ -> wc
    AlgCo -> case wd of
        WfDeclsCoCons _ wc _ -> wc
wfAlgAt wd (LookupAlg (LThere l) alg) = case wd of
    WfDeclsCons _ _ wd' -> wfAlgAt wd' (LookupAlg l alg)
    WfDeclsCoCons _ _ wd' -> wfAlgAt wd' (LookupAlg l alg)
    WfDeclsNew _ wd' -> wfAlgAt wd' (LookupAlg l alg)
    WfDeclsFamily _ _ _ wd' -> wfAlgAt wd' (LookupAlg l alg)
    WfDeclsIdxFamily _ _ _ _ _ wd' -> wfAlgAt wd' (LookupAlg l alg)

-- | Role evidence for an algebraic datatype declaration in a role-checked signature.
type RolesDeclAt :: RoleTable -> RoleTable -> Nat -> List Kind -> List Con -> Type
data RolesDeclAt rt rts d ks cs where
    RolesDeclAt :: Lookup rts d rs -> RoleKinds rt rs ks [] -> RoleCons rt (revRoles rs) cs -> RolesDeclAt rt rts d ks cs

-- | Extract role evidence for a datatype declaration.
rolesDeclAt :: RolesOk sig rt ds rts -> Lookup ds d (MkDecl ks cs) -> RolesDeclAt rt rts d ks cs
rolesDeclAt r LHere = case r of
    RolesDecl rk rc _ -> RolesDeclAt LHere rk rc
rolesDeclAt r (LThere l) = case r of
    RolesDecl _ _ rest -> case rolesDeclAt rest l of
        RolesDeclAt lr rk rc -> RolesDeclAt (LThere lr) rk rc
    RolesCoDecl _ _ rest -> case rolesDeclAt rest l of
        RolesDeclAt lr rk rc -> RolesDeclAt (LThere lr) rk rc
    RolesNew _ _ rest -> case rolesDeclAt rest l of
        RolesDeclAt lr rk rc -> RolesDeclAt (LThere lr) rk rc
    RolesFamily rest -> case rolesDeclAt rest l of
        RolesDeclAt lr rk rc -> RolesDeclAt (LThere lr) rk rc
    RolesIdxFamily rest -> case rolesDeclAt rest l of
        RolesDeclAt lr rk rc -> RolesDeclAt (LThere lr) rk rc

-- | Extract role evidence for an algebraic (inductive or coinductive) declaration.
rolesAlgAt :: RolesOk sig rt ds rts -> LookupAlg ds d ks cs -> RolesDeclAt rt rts d ks cs
rolesAlgAt r (LookupAlg LHere alg) = case alg of
    AlgInd -> case r of
        RolesDecl rk rc _ -> RolesDeclAt LHere rk rc
    AlgCo -> case r of
        RolesCoDecl rk rc _ -> RolesDeclAt LHere rk rc
rolesAlgAt r (LookupAlg (LThere l) alg) = case r of
    RolesDecl _ _ rest -> case rolesAlgAt rest (LookupAlg l alg) of
        RolesDeclAt lr rk rc -> RolesDeclAt (LThere lr) rk rc
    RolesCoDecl _ _ rest -> case rolesAlgAt rest (LookupAlg l alg) of
        RolesDeclAt lr rk rc -> RolesDeclAt (LThere lr) rk rc
    RolesNew _ _ rest -> case rolesAlgAt rest (LookupAlg l alg) of
        RolesDeclAt lr rk rc -> RolesDeclAt (LThere lr) rk rc
    RolesFamily rest -> case rolesAlgAt rest (LookupAlg l alg) of
        RolesDeclAt lr rk rc -> RolesDeclAt (LThere lr) rk rc
    RolesIdxFamily rest -> case rolesAlgAt rest (LookupAlg l alg) of
        RolesDeclAt lr rk rc -> RolesDeclAt (LThere lr) rk rc

-- | Role evidence for a newtype declaration in a role-checked signature.
type RolesNewAt :: RoleTable -> RoleTable -> Nat -> List Kind -> Ty -> Type
data RolesNewAt rt rts d ks rep where
    RolesNewAt :: Lookup rts d rs -> RoleKinds rt rs ks [] -> RoleTy rt (revRoles rs) rep RRep -> RolesNewAt rt rts d ks rep

-- | Extract role evidence for a newtype declaration.
rolesNewAt :: RolesOk sig rt ds rts -> Lookup ds d (MkNewDecl ks rep) -> RolesNewAt rt rts d ks rep
rolesNewAt r LHere = case r of
    RolesNew rk rrep _ -> RolesNewAt LHere rk rrep
rolesNewAt r (LThere l) = case r of
    RolesDecl _ _ rest -> case rolesNewAt rest l of
        RolesNewAt lr rk rrep -> RolesNewAt (LThere lr) rk rrep
    RolesCoDecl _ _ rest -> case rolesNewAt rest l of
        RolesNewAt lr rk rrep -> RolesNewAt (LThere lr) rk rrep
    RolesNew _ _ rest -> case rolesNewAt rest l of
        RolesNewAt lr rk rrep -> RolesNewAt (LThere lr) rk rrep
    RolesFamily rest -> case rolesNewAt rest l of
        RolesNewAt lr rk rrep -> RolesNewAt (LThere lr) rk rrep
    RolesIdxFamily rest -> case rolesNewAt rest l of
        RolesNewAt lr rk rrep -> RolesNewAt (LThere lr) rk rrep

-- | The well-formedness of the fields of a constructor.
wfConAt :: WfCons sig ks cs -> Lookup cs i con -> WfCon sig ks con
wfConAt wc LHere = case wc of
    WfConsCons wf _ -> wf
wfConAt wc (LThere l) = case wc of
    WfConsCons _ wc' -> wfConAt wc' l

-- | The parameter kinds of a datatype declaration, as a retained value.
declKinds :: forall d ks cs. foreach (sig :: Sig) -> Lookup sig d (MkDecl ks cs) -> Is ks
declKinds sig ld = case lookupVal sig ld of
    Is decl -> case decl of
        MkDecl ks' _ -> Is ks'

-- | The parameter kinds of an algebraic declaration, as a retained value.
algKinds :: forall d ks cs. foreach (sig :: Sig) -> LookupAlg sig d ks cs -> Is ks
algKinds sig (LookupAlg ld alg) = case lookupVal sig ld of
    Is decl -> case alg of
        AlgInd -> case decl of
            MkDecl ks' _ -> Is ks'
        AlgCo -> case decl of
            MkCoDecl ks' _ -> Is ks'

-- | The parameter kinds of a newtype declaration, as a retained value.
newKinds :: forall d ks rep. foreach (sig :: Sig) -> Lookup sig d (MkNewDecl ks rep) -> Is ks
newKinds sig ld = case lookupVal sig ld of
    Is decl -> case decl of
        MkNewDecl ks' _ -> Is ks'

-- | The field types of an all-fields telescope, as a retained value.
fieldsVal :: forall mpis fs. foreach (slots :: List Slot) -> FieldsOf slots mpis fs -> Is fs
fieldsVal [] FieldsOfNil = Is []
fieldsVal (SField _ f : slots) (FieldsOfCons fo) = case fieldsVal slots fo of
    Is fs -> Is (f : fs)
fieldsVal (SEx _ : _) fo = case fo of {}
fieldsVal (SEq _ _ _ : _) fo = case fo of {}
fieldsVal (SEqR _ : _) fo = case fo of {}
fieldsVal (SPrimField _ : _) fo = case fo of {}
fieldsVal (SSizeOrd _ _ _ _ : _) fo = case fo of {}

-- | The field multiplicities and field types of an all-fields telescope.
fieldsMultsVal :: forall mpis fs. foreach (slots :: List Slot) -> FieldsOf slots mpis fs -> Is2 mpis fs
fieldsMultsVal [] FieldsOfNil = Is2 [] []
fieldsMultsVal (SField mp f : slots) (FieldsOfCons fo) = case fieldsMultsVal slots fo of
    Is2 mpis fs -> Is2 (mp : mpis) (f : fs)
fieldsMultsVal (SEx _ : _) fo = case fo of {}
fieldsMultsVal (SEq _ _ _ : _) fo = case fo of {}
fieldsMultsVal (SEqR _ : _) fo = case fo of {}
fieldsMultsVal (SPrimField _ : _) fo = case fo of {}
fieldsMultsVal (SSizeOrd _ _ _ _ : _) fo = case fo of {}

-- | Recover the retained product multiplicity of a 'MultProd' derivation.
multProdVal :: forall r. foreach (p :: Ty) (q :: Ty) -> MultProd p q r -> Is r
multProdVal _ q MPOneL = Is q
multProdVal p _ MPOneR = Is p
multProdVal _ _ MPManyL = Is TMultMany
multProdVal _ _ MPManyR = Is TMultMany
multProdVal p q MPMul = Is (TMultMul p q)

-- | Recover the retained alternative field multiplicities from 'SlotMultsOk'.
slotMultsPis ::
    forall pis.
    foreach (q :: Ty) (slots :: List Slot) (env :: List Arg) ->
    SlotMultsOk q slots env pis ->
    Is pis
slotMultsPis q slots env sm = case sm of
    SlotMultsNil -> Is []
    SlotMultsEx rest -> case slots of
        SEx _ : slots' -> slotMultsPis (shiftTy Zero q) slots' (ArgTy (TVar Zero) : shiftArgs Zero env) rest
    SlotMultsEq rest -> case slots of
        SEq _ _ _ : slots' -> slotMultsPis (shiftTy Zero q) slots' (ArgCo (CoVar Zero) : shiftArgs Zero env) rest
    SlotMultsEqR rest -> case slots of
        SEqR _ : slots' -> slotMultsPis (shiftTy Zero q) slots' (shiftArgs Zero env) rest
    SlotMultsPrim rest -> case slots of
        SPrimField _ : slots' -> slotMultsPis q slots' env rest
    SlotMultsSizeOrd rest -> case slots of
        SSizeOrd _ _ _ _ : slots' -> slotMultsPis q slots' env rest
    SlotMultsField mp rest -> case slots of
        SField fieldPi _ : slots' ->
            case multProdVal q (substParamsD Zero env fieldPi) mp of
                Is altPi -> case slotMultsPis (shiftTy Zero q) slots' (ArgTy (TVar Zero) : shiftArgs Zero env) rest of
                    Is pis -> Is (altPi : pis)

-- | Recover the retained alternative field multiplicities from 'FieldMultsOk'.
fieldMultsPis ::
    forall pis.
    foreach (q :: Ty) (mpis :: List Ty) (env :: List Arg) ->
    FieldMultsOk q mpis env pis ->
    Is pis
fieldMultsPis q mpis env fm = case fm of
    FieldMultsNil -> Is []
    FieldMultsCons mp rest -> case mpis of
        fieldPi : mpis' ->
            case multProdVal q (substParamsD Zero env fieldPi) mp of
                Is altPi -> case fieldMultsPis (shiftTy Zero q) mpis' (ArgTy (TVar Zero) : shiftArgs Zero env) rest of
                    Is pis -> Is (altPi : pis)

-- | A shift moves into the kind of an entry.
entryKindShift :: forall (c :: Nat). foreach (en :: Entry) -> entryKind (shiftEntry c en) :~: shiftKind c (entryKind en)
entryKindShift (EType _) = Refl
entryKindShift (ETypeR _) = Refl
entryKindShift (ETerm _) = Refl
entryKindShift (ERet _) = Refl
entryKindShift (ECoer _ _) = Refl
entryKindShift (ECoerR _ _) = Refl
entryKindShift (ESizeOrd _) = Refl
entryKindShift (ESizeSub _ _) = Refl

-- | Recover a function domain and its scoped codomain.
funParts :: foreach (t :: Ty) -> FunView t tm mp a b -> Is2 a b
funParts t fv = case fv of
    OrdinaryFun -> case t of
        TArr _ _ _ _ _ a b -> Is2 a (shiftTy Zero b)
    RetainedFun -> case t of
        TPi _ _ _ a b -> Is2 a b

-- | Recover a function multiplicity.
funMult :: foreach (t :: Ty) -> FunView t tm mp a b -> Is mp
funMult t fv = case fv of
    OrdinaryFun -> case t of
        TArr _ _ mp _ _ _ _ -> Is mp
    RetainedFun -> case t of
        TPi _ _ mp _ _ -> Is mp

-- | Recover a function termination mode.
funMode :: foreach (t :: Ty) -> FunView t tm mp a b -> Is tm
funMode t fv = case fv of
    OrdinaryFun -> case t of
        TArr tm _ _ _ _ _ _ -> Is tm
    RetainedFun -> case t of
        TPi tm _ _ _ _ -> Is tm

{- Note [Direct shift commutation]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The importer cannot translate the polymorphic shift group used by
'DHCore.Dep.Lemmas.shiftShiftTy'. Prove the same equations directly on
syntax. Keep these functions local so 'shiftShiftEntry' uses their
checked bindings. An imported unfolding can copy the entire group.

The original proof traverses the syntax before it inspects variable
indices. For example, it checks both children of a 'TApp' before it
inspects a 'TVar' index in the first child. Keep that order. 'Same'
traverses the syntax without inspecting the indices. 'Ordered' then
uses 'shiftVarShiftVarE' at each variable. Both passes use the same
recursive group.

Run scripts/generate-shift-pair.py after changes to the fromShift2
clauses in "DHCore.Dep.Syntax.DescLaws". Use --check to verify the
generated equations.
-}

-- | The three cutoffs in the two-shift equation.
data Cuts (a :: Nat) (i :: Nat) (c :: Nat) where
    Same :: Cuts n n n
    Ordered :: LE i c -> Cuts (Succ c) i c

-- | Move all cutoffs under one binder.
under :: Cuts a i c -> Cuts (Succ a) (Succ i) (Succ c)
under Same = Same
under (Ordered le) = Ordered (LESucc le)

-- | Prove the two-shift equation for one variable.
shiftPairVar :: forall (a :: Nat) (i :: Nat) (c :: Nat). Cuts a i c -> foreach (x :: Nat) -> shiftVar a (shiftVar i x) :~: shiftVar i (shiftVar c x)
shiftPairVar Same _ = Refl
shiftPairVar (Ordered le) x = shiftVarShiftVarE le x

-- | Commute two shifts of a kind.
shiftShiftK :: forall (i :: Nat) (c :: Nat). LE i c -> foreach (t :: Kind) -> shiftKind (Succ c) (shiftKind i t) :~: shiftKind i (shiftKind c t)
shiftShiftK le t = case shiftPairK (Same :: Cuts Zero Zero Zero) t of
    Refl -> shiftPairK (Ordered le) t

-- | Commute two shifts of a type.
shiftShiftTy :: forall (i :: Nat) (c :: Nat). LE i c -> foreach (t :: Ty) -> shiftTy (Succ c) (shiftTy i t) :~: shiftTy i (shiftTy c t)
shiftShiftTy le t = case shiftPairTy (Same :: Cuts Zero Zero Zero) t of
    Refl -> shiftPairTy (Ordered le) t

{- FOURMOLU_DISABLE -}
-- BEGIN GENERATED SHIFT PAIRS
-- | Prove the two-shift equation for @Kind@.
shiftPairK :: forall (a :: Nat) (i :: Nat) (c :: Nat). Cuts a i c -> foreach (t :: Kind) -> shiftKind a (shiftKind i t) :~: shiftKind i (shiftKind c t)
shiftPairK cuts (KTy KClassSort a0) = case shiftPairTy cuts a0 of Refl -> Refl
shiftPairK cuts (KTy (KClassVal h0) a0) = case shiftPairTy cuts h0 of Refl -> case shiftPairTy cuts a0 of Refl -> Refl
shiftPairK cuts (KFun a0 a1 a2) = case shiftPairTy cuts a0 of Refl -> case shiftPairK cuts a1 of Refl -> case shiftPairK (under cuts) a2 of Refl -> Refl
shiftPairK cuts (KCoFun a0 a1 a2) = case shiftPairTy cuts a0 of Refl -> case shiftPairTy cuts a1 of Refl -> case shiftPairK (under cuts) a2 of Refl -> Refl

-- | Prove the two-shift equation for @Ty@.
shiftPairTy :: forall (a :: Nat) (i :: Nat) (c :: Nat). Cuts a i c -> foreach (t :: Ty) -> shiftTy a (shiftTy i t) :~: shiftTy i (shiftTy c t)
shiftPairTy cuts (TVar x) = case shiftPairVar cuts x of Refl -> Refl
shiftPairTy _ TSort = Refl
shiftPairTy cuts (TTypeHead _ a0) = case shiftPairTy cuts a0 of Refl -> Refl
shiftPairTy _ TLevity = Refl
shiftPairTy _ (TLevVal _) = Refl
shiftPairTy _ TRuntimeRep = Refl
shiftPairTy cuts (TRepBoxed a0) = case shiftPairTy cuts a0 of Refl -> Refl
shiftPairTy _ (TRepScalar _) = Refl
shiftPairTy cuts (TRepTuple a0) = case shiftPairTys cuts a0 of Refl -> Refl
shiftPairTy cuts (TRepSum a0) = case shiftPairTys cuts a0 of Refl -> Refl
shiftPairTy cuts (TStatePrim a0) = case shiftPairTy cuts a0 of Refl -> Refl
shiftPairTy cuts (TUnboxedTuple a0 a1) = case shiftPairTys cuts a0 of Refl -> case shiftPairTys cuts a1 of Refl -> Refl
shiftPairTy cuts (TUnboxedSum a0 a1) = case shiftPairTys cuts a0 of Refl -> case shiftPairTys cuts a1 of Refl -> Refl
shiftPairTy _ TMatchability = Refl
shiftPairTy _ TMultiplicity = Refl
shiftPairTy _ TMultOne = Refl
shiftPairTy _ TMultMany = Refl
shiftPairTy cuts (TMultMul a0 a1) = case shiftPairTy cuts a0 of Refl -> case shiftPairTy cuts a1 of Refl -> Refl
shiftPairTy _ TSize = Refl
shiftPairTy _ TExtSize = Refl
shiftPairTy _ TSize0 = Refl
shiftPairTy cuts (TSizeUp a0) = case shiftPairTy cuts a0 of Refl -> Refl
shiftPairTy cuts (TSolo a0) = case shiftPairTy cuts a0 of Refl -> Refl
shiftPairTy cuts (TSizeMax a0 a1) = case shiftPairTy cuts a0 of Refl -> case shiftPairTy cuts a1 of Refl -> Refl
shiftPairTy cuts (TSizeFin a0) = case shiftPairTy cuts a0 of Refl -> Refl
shiftPairTy _ TSizeInfty = Refl
shiftPairTy cuts (TSizeLt _ a0 a1) = case shiftPairTy cuts a0 of Refl -> case shiftPairTy cuts a1 of Refl -> Refl
shiftPairTy cuts (TSizeLe _ a0 a1) = case shiftPairTy cuts a0 of Refl -> case shiftPairTy cuts a1 of Refl -> Refl
shiftPairTy cuts (TSizeSub a0 a1) = case shiftPairTy cuts a0 of Refl -> case shiftPairTy cuts a1 of Refl -> Refl
shiftPairTy cuts (TDelayed _ a0 a1 a2) = case shiftPairTy cuts a0 of Refl -> case shiftPairTy cuts a1 of Refl -> case shiftPairTy cuts a2 of Refl -> Refl
shiftPairTy cuts (TSizeArr a0 a1) = case shiftPairTy cuts a0 of Refl -> case shiftPairTy cuts a1 of Refl -> Refl
shiftPairTy cuts (THidden a0) = case shiftPairE cuts a0 of Refl -> Refl
shiftPairTy cuts (TArr _ a0 a1 h1 h2 a2 a3) = case shiftPairTy cuts a0 of Refl -> case shiftPairTy cuts a1 of Refl -> case shiftPairTy cuts h1 of Refl -> case shiftPairTy cuts h2 of Refl -> case shiftPairTy cuts a2 of Refl -> case shiftPairTy cuts a3 of Refl -> Refl
shiftPairTy cuts (TAll _ a0 a1 a2) = case shiftPairTy cuts a0 of Refl -> case shiftPairK cuts a1 of Refl -> case shiftPairTy (under cuts) a2 of Refl -> Refl
shiftPairTy cuts (TExists _ a1 a2) = case shiftPairK cuts a1 of Refl -> case shiftPairTy (under cuts) a2 of Refl -> Refl
shiftPairTy cuts (TPi _ _ a1 a2 a3) = case shiftPairTy cuts a1 of Refl -> case shiftPairTy cuts a2 of Refl -> case shiftPairTy (under cuts) a3 of Refl -> Refl
shiftPairTy cuts (TCoArr k0 k1 a0 a1 a2) = case shiftPairK cuts k0 of Refl -> case shiftPairK cuts k1 of Refl -> case shiftPairTy cuts a0 of Refl -> case shiftPairTy cuts a1 of Refl -> case shiftPairTy (under cuts) a2 of Refl -> Refl
shiftPairTy cuts (TCoArrR a0 a1 a2) = case shiftPairTy cuts a0 of Refl -> case shiftPairTy cuts a1 of Refl -> case shiftPairTy (under cuts) a2 of Refl -> Refl
shiftPairTy _ (TCon _) = Refl
shiftPairTy cuts (TFam _ a1) = case shiftPairTys cuts a1 of Refl -> Refl
shiftPairTy _ (TPrim _) = Refl
shiftPairTy cuts (TApp a0 a1) = case shiftPairTy cuts a0 of Refl -> case shiftPairTy cuts a1 of Refl -> Refl
shiftPairTy cuts (TCast a0 a1) = case shiftPairTy cuts a0 of Refl -> case shiftPairKCo cuts a1 of Refl -> Refl
shiftPairTy cuts (TCApp a0 a1) = case shiftPairTy cuts a0 of Refl -> case shiftPairCo cuts a1 of Refl -> Refl
shiftPairTy cuts (TPro _ _ a2 a3) = case shiftPairTys cuts a2 of Refl -> case shiftPairTys cuts a3 of Refl -> Refl
shiftPairTy cuts (TTm a0) = case shiftPairE cuts a0 of Refl -> Refl

-- | Prove the two-shift equation for @Co@.
shiftPairCo :: forall (a :: Nat) (i :: Nat) (c :: Nat). Cuts a i c -> foreach (t :: Co) -> shiftCo a (shiftCo i t) :~: shiftCo i (shiftCo c t)
shiftPairCo cuts (CoVar x) = case shiftPairVar cuts x of Refl -> Refl
shiftPairCo cuts (CoRefl a0) = case shiftPairTy cuts a0 of Refl -> Refl
shiftPairCo cuts (CoSym a0) = case shiftPairCo cuts a0 of Refl -> Refl
shiftPairCo cuts (CoTrans a0 a1) = case shiftPairCo cuts a0 of Refl -> case shiftPairCo cuts a1 of Refl -> Refl
shiftPairCo cuts (CoCon _ a1) = case shiftPairCos cuts a1 of Refl -> Refl
shiftPairCo cuts (CoFamily _ _ a2 a3) = case shiftPairTys cuts a2 of Refl -> case shiftPairTys cuts a3 of Refl -> Refl
shiftPairCo cuts (CoFamilyCong _ a1) = case shiftPairCos cuts a1 of Refl -> Refl
shiftPairCo cuts (CoApp a0 a1) = case shiftPairCo cuts a0 of Refl -> case shiftPairCo cuts a1 of Refl -> Refl
shiftPairCo cuts (CoAppE a0 a1) = case shiftPairCo cuts a0 of Refl -> case shiftPairCo cuts a1 of Refl -> Refl
shiftPairCo cuts (CoCApp a0 a1 a2) = case shiftPairCo cuts a0 of Refl -> case shiftPairCo cuts a1 of Refl -> case shiftPairCo cuts a2 of Refl -> Refl
shiftPairCo cuts (CoAppL a0) = case shiftPairCo cuts a0 of Refl -> Refl
shiftPairCo cuts (CoAppR a0) = case shiftPairCo cuts a0 of Refl -> Refl
shiftPairCo cuts (CoPro _ _ a2 a3) = case shiftPairTys cuts a2 of Refl -> case shiftPairCos cuts a3 of Refl -> Refl
shiftPairCo cuts (CoStep a0 a1) = case shiftPairE cuts a0 of Refl -> case shiftPairE cuts a1 of Refl -> Refl
shiftPairCo cuts (CoNth _ a1) = case shiftPairCo cuts a1 of Refl -> Refl
shiftPairCo cuts (CoCall a0 a1) = case shiftPairE cuts a0 of Refl -> case shiftPairCos cuts a1 of Refl -> Refl
shiftPairCo cuts (CoFunExt _ f g p) = case shiftPairTy cuts f of Refl -> case shiftPairTy cuts g of Refl -> case shiftPairE cuts p of Refl -> Refl
shiftPairCo cuts (CoCase a0 a1 a2 a3) = case shiftPairTy cuts a0 of Refl -> case shiftPairCo cuts a1 of Refl -> case shiftPairCo cuts a2 of Refl -> case shiftPairCos cuts a3 of Refl -> Refl
shiftPairCo cuts (CoCaseR a0 a1 a2 a3 a4 a5 a6) = case shiftPairTy cuts a0 of Refl -> case shiftPairCo cuts a1 of Refl -> case shiftPairCo cuts a2 of Refl -> case shiftPairCo cuts a3 of Refl -> case shiftPairCo cuts a4 of Refl -> case shiftPairCo cuts a5 of Refl -> case shiftPairCos cuts a6 of Refl -> Refl
shiftPairCo cuts (CoFieldR _ _ a2 a3 a4 a5) = case shiftPairTys cuts a2 of Refl -> case shiftPairRArgs cuts a3 of Refl -> case shiftPairEs cuts a4 of Refl -> case shiftPairRCo cuts a5 of Refl -> Refl
shiftPairCo cuts (CoCoArrL a0) = case shiftPairRCo cuts a0 of Refl -> Refl
shiftPairCo cuts (CoCoArrR a0) = case shiftPairRCo cuts a0 of Refl -> Refl
shiftPairCo cuts (CoKindDom a0) = case shiftPairKCo cuts a0 of Refl -> Refl
shiftPairCo cuts (CoMultMul a0 a1) = case shiftPairCo cuts a0 of Refl -> case shiftPairCo cuts a1 of Refl -> Refl
shiftPairCo cuts (CoSelMult a0) = case shiftPairCo cuts a0 of Refl -> Refl
shiftPairCo cuts (CoSelMultR a0) = case shiftPairRCo cuts a0 of Refl -> Refl
shiftPairCo cuts (CoSizeUp a0) = case shiftPairCo cuts a0 of Refl -> Refl
shiftPairCo cuts (CoSizeUpDom a0) = case shiftPairCo cuts a0 of Refl -> Refl
shiftPairCo cuts (CoSizeMax a0 a1) = case shiftPairCo cuts a0 of Refl -> case shiftPairCo cuts a1 of Refl -> Refl
shiftPairCo cuts (CoSizeFin a0) = case shiftPairCo cuts a0 of Refl -> Refl
shiftPairCo cuts (CoSizeFinDom a0) = case shiftPairCo cuts a0 of Refl -> Refl
shiftPairCo cuts (CoSizeLt _ a0 a1) = case shiftPairCo cuts a0 of Refl -> case shiftPairCo cuts a1 of Refl -> Refl
shiftPairCo cuts (CoSizeLe _ a0 a1) = case shiftPairCo cuts a0 of Refl -> case shiftPairCo cuts a1 of Refl -> Refl
shiftPairCo cuts (CoSizeOrdL a0) = case shiftPairCo cuts a0 of Refl -> Refl
shiftPairCo cuts (CoSizeOrdR a0) = case shiftPairCo cuts a0 of Refl -> Refl
shiftPairCo cuts (CoSizeSub a0 a1) = case shiftPairCo cuts a0 of Refl -> case shiftPairCo cuts a1 of Refl -> Refl
shiftPairCo cuts (CoSizeSubL a0) = case shiftPairCo cuts a0 of Refl -> Refl
shiftPairCo cuts (CoSizeSubR a0) = case shiftPairCo cuts a0 of Refl -> Refl
shiftPairCo cuts (CoDelayed _ a0 a1) = case shiftPairCo cuts a0 of Refl -> case shiftPairCo cuts a1 of Refl -> Refl
shiftPairCo cuts (CoDelayedSize a0) = case shiftPairRCo cuts a0 of Refl -> Refl
shiftPairCo cuts (CoDelayedFn a0) = case shiftPairRCo cuts a0 of Refl -> Refl
shiftPairCo cuts (CoSizeArr a0 a1) = case shiftPairCo cuts a0 of Refl -> case shiftPairCo cuts a1 of Refl -> Refl
shiftPairCo cuts (CoSizeArrDom a0) = case shiftPairRCo cuts a0 of Refl -> Refl
shiftPairCo cuts (CoSizeArrCod a0) = case shiftPairCo cuts a0 of Refl -> Refl
shiftPairCo cuts (CoArr _ a0 a1 a2 a3) = case shiftPairTy cuts a0 of Refl -> case shiftPairCo cuts a1 of Refl -> case shiftPairCo cuts a2 of Refl -> case shiftPairCo cuts a3 of Refl -> Refl
shiftPairCo cuts (CoAll _ a0 a1 a2) = case shiftPairTy cuts a0 of Refl -> case shiftPairK cuts a1 of Refl -> case shiftPairCo (under cuts) a2 of Refl -> Refl
shiftPairCo cuts (CoAllD _ a0 a1 a2) = case shiftPairCo cuts a0 of Refl -> case shiftPairKCo cuts a1 of Refl -> case shiftPairCo (under cuts) a2 of Refl -> Refl
shiftPairCo cuts (CoExists _ a1) = case shiftPairCo cuts a1 of Refl -> Refl
shiftPairCo cuts (CoPi _ _ _ a2 a3 a4) = case shiftPairTy cuts a2 of Refl -> case shiftPairTy cuts a3 of Refl -> case shiftPairCo (under cuts) a4 of Refl -> Refl
shiftPairCo cuts (CoPiD _ _ _ a2 a3 a4) = case shiftPairCo cuts a2 of Refl -> case shiftPairCo cuts a3 of Refl -> case shiftPairCo (under cuts) a4 of Refl -> Refl
shiftPairCo cuts (CoCoArr a0 a1 a2) = case shiftPairCo cuts a0 of Refl -> case shiftPairCo cuts a1 of Refl -> case shiftPairCo (under cuts) a2 of Refl -> Refl
shiftPairCo cuts (CoPiDom a0) = case shiftPairCo cuts a0 of Refl -> Refl
shiftPairCo cuts (CoDom a0) = case shiftPairCo cuts a0 of Refl -> Refl
shiftPairCo cuts (CoCod a0) = case shiftPairCo cuts a0 of Refl -> Refl
shiftPairCo cuts (CoInst a0 a1) = case shiftPairCo cuts a0 of Refl -> case shiftPairCo cuts a1 of Refl -> Refl
shiftPairCo cuts (CoInstR a0 a1) = case shiftPairCo cuts a0 of Refl -> case shiftPairCo cuts a1 of Refl -> Refl
shiftPairCo cuts (CoCoInst a0 a1 a2) = case shiftPairCo cuts a0 of Refl -> case shiftPairCo cuts a1 of Refl -> case shiftPairCo cuts a2 of Refl -> Refl
shiftPairCo cuts (CoGRefl a0 a1) = case shiftPairTy cuts a0 of Refl -> case shiftPairCo cuts a1 of Refl -> Refl
shiftPairCo cuts (CoGReflFun a0 a1) = case shiftPairTy cuts a0 of Refl -> case shiftPairKCo cuts a1 of Refl -> Refl
shiftPairCo cuts (CoLam _ a0 a1 a2) = case shiftPairTy cuts a0 of Refl -> case shiftPairCo cuts a1 of Refl -> case shiftPairCo (under cuts) a2 of Refl -> Refl
shiftPairCo cuts (CoLamR _ _ _ a2 a3 a4) = case shiftPairTy cuts a2 of Refl -> case shiftPairCo cuts a3 of Refl -> case shiftPairCo (under cuts) a4 of Refl -> Refl
shiftPairCo cuts (CoTLam _ a0 a1) = case shiftPairKCo cuts a0 of Refl -> case shiftPairCo (under cuts) a1 of Refl -> Refl
shiftPairCo cuts (CoCoLam a0 a1 a2) = case shiftPairCo cuts a0 of Refl -> case shiftPairCo cuts a1 of Refl -> case shiftPairCo (under cuts) a2 of Refl -> Refl
shiftPairCo cuts (CoFix a0 a1) = case shiftPairCo cuts a0 of Refl -> case shiftPairCo (under cuts) a1 of Refl -> Refl
shiftPairCo cuts (CoLet a0 a1 a2 a3) = case shiftPairTy cuts a0 of Refl -> case shiftPairCo cuts a1 of Refl -> case shiftPairCo cuts a2 of Refl -> case shiftPairCo (under cuts) a3 of Refl -> Refl
shiftPairCo cuts (CoTypeHead _ a0) = case shiftPairCo cuts a0 of Refl -> Refl
shiftPairCo cuts (CoTypeHeadRep a0) = case shiftPairCo cuts a0 of Refl -> Refl
shiftPairCo cuts (CoRepBoxed a0) = case shiftPairCo cuts a0 of Refl -> Refl
shiftPairCo cuts (CoRepBoxedLev a0) = case shiftPairCo cuts a0 of Refl -> Refl
shiftPairCo cuts (CoRepTuple a0) = case shiftPairCos cuts a0 of Refl -> Refl
shiftPairCo cuts (CoRepTupleNth _ a0) = case shiftPairCo cuts a0 of Refl -> Refl
shiftPairCo cuts (CoRepSum a0) = case shiftPairCos cuts a0 of Refl -> Refl
shiftPairCo cuts (CoRepSumNth _ a0) = case shiftPairCo cuts a0 of Refl -> Refl
shiftPairCo cuts (CoStatePrim a0) = case shiftPairCo cuts a0 of Refl -> Refl
shiftPairCo cuts (CoStatePrimDom a0) = case shiftPairCo cuts a0 of Refl -> Refl
shiftPairCo cuts (CoUTuple a0 a1) = case shiftPairCos cuts a0 of Refl -> case shiftPairCos cuts a1 of Refl -> Refl
shiftPairCo cuts (CoUTupleRepNth _ a0) = case shiftPairCo cuts a0 of Refl -> Refl
shiftPairCo cuts (CoUTupleElemNth _ a0) = case shiftPairCo cuts a0 of Refl -> Refl
shiftPairCo cuts (CoUSum a0 a1) = case shiftPairCos cuts a0 of Refl -> case shiftPairCos cuts a1 of Refl -> Refl
shiftPairCo cuts (CoUSumRepNth _ a0) = case shiftPairCo cuts a0 of Refl -> Refl
shiftPairCo cuts (CoUSumElemNth _ a0) = case shiftPairCo cuts a0 of Refl -> Refl
shiftPairCo cuts (CoAbsurd a0 a1 a2) = case shiftPairCo cuts a0 of Refl -> case shiftPairCo cuts a1 of Refl -> case shiftPairCo cuts a2 of Refl -> Refl

-- | Prove the two-shift equation for @KCo@.
shiftPairKCo :: forall (a :: Nat) (i :: Nat) (c :: Nat). Cuts a i c -> foreach (t :: KCo) -> shiftKCo a (shiftKCo i t) :~: shiftKCo i (shiftKCo c t)
shiftPairKCo cuts (KCoRefl a0) = case shiftPairK cuts a0 of Refl -> Refl
shiftPairKCo cuts (KCoSym a0) = case shiftPairKCo cuts a0 of Refl -> Refl
shiftPairKCo cuts (KCoTrans a0 a1) = case shiftPairKCo cuts a0 of Refl -> case shiftPairKCo cuts a1 of Refl -> Refl
shiftPairKCo cuts (KCoTy a0) = case shiftPairCo cuts a0 of Refl -> Refl
shiftPairKCo cuts (KCoFunK a0 a1 a2) = case shiftPairCo cuts a0 of Refl -> case shiftPairKCo cuts a1 of Refl -> case shiftPairKCo (under cuts) a2 of Refl -> Refl
shiftPairKCo cuts (KCoCoFun a0 a1 a2) = case shiftPairCo cuts a0 of Refl -> case shiftPairCo cuts a1 of Refl -> case shiftPairKCo (under cuts) a2 of Refl -> Refl
shiftPairKCo cuts (KCoAllDom a0) = case shiftPairRCo cuts a0 of Refl -> Refl
shiftPairKCo cuts (KCoKind a0) = case shiftPairCo cuts a0 of Refl -> Refl

-- | Prove the two-shift equation for @RCo@.
shiftPairRCo :: forall (a :: Nat) (i :: Nat) (c :: Nat). Cuts a i c -> foreach (t :: RCo) -> shiftRCo a (shiftRCo i t) :~: shiftRCo i (shiftRCo c t)
shiftPairRCo cuts (RCoVar x) = case shiftPairVar cuts x of Refl -> Refl
shiftPairRCo cuts (RCoRefl a0) = case shiftPairTy cuts a0 of Refl -> Refl
shiftPairRCo cuts (RCoReplay a0 a1 a2 a3) = case shiftPairTy cuts a0 of Refl -> case shiftPairTy cuts a1 of Refl -> case shiftPairE cuts a2 of Refl -> case shiftPairE cuts a3 of Refl -> Refl
shiftPairRCo cuts (RCoPackPush a0 a1 a2 a3) = case shiftPairTy cuts a0 of Refl -> case shiftPairTy cuts a1 of Refl -> case shiftPairE cuts a2 of Refl -> case shiftPairRCo cuts a3 of Refl -> Refl
shiftPairRCo cuts (RCoSym a0) = case shiftPairRCo cuts a0 of Refl -> Refl
shiftPairRCo cuts (RCoTrans a0 a1) = case shiftPairRCo cuts a0 of Refl -> case shiftPairRCo cuts a1 of Refl -> Refl
shiftPairRCo cuts (RCoSub a0) = case shiftPairCo cuts a0 of Refl -> Refl
shiftPairRCo cuts (RCoNew _ a1) = case shiftPairTys cuts a1 of Refl -> Refl
shiftPairRCo cuts (RCoArr _ a0 a1 a2 a3) = case shiftPairTy cuts a0 of Refl -> case shiftPairCo cuts a1 of Refl -> case shiftPairRCo cuts a2 of Refl -> case shiftPairRCo cuts a3 of Refl -> Refl
shiftPairRCo cuts (RCoAll _ a0 a1 a2) = case shiftPairTy cuts a0 of Refl -> case shiftPairK cuts a1 of Refl -> case shiftPairRCo (under cuts) a2 of Refl -> Refl
shiftPairRCo cuts (RCoAllD _ a0 a1 a2) = case shiftPairCo cuts a0 of Refl -> case shiftPairKCo cuts a1 of Refl -> case shiftPairRCo (under cuts) a2 of Refl -> Refl
shiftPairRCo cuts (RCoExists _ a1) = case shiftPairRCo cuts a1 of Refl -> Refl
shiftPairRCo cuts (RCoPi _ _ _ a2 a3 a4) = case shiftPairTy cuts a2 of Refl -> case shiftPairTy cuts a3 of Refl -> case shiftPairRCo (under cuts) a4 of Refl -> Refl
shiftPairRCo cuts (RCoPiD _ _ _ a2 a3 a4) = case shiftPairCo cuts a2 of Refl -> case shiftPairCo cuts a3 of Refl -> case shiftPairRCo (under cuts) a4 of Refl -> Refl
shiftPairRCo cuts (RCoCon _ a1) = case shiftPairRArgs cuts a1 of Refl -> Refl
shiftPairRCo cuts (RCoApp a0 a1) = case shiftPairRCo cuts a0 of Refl -> case shiftPairCo cuts a1 of Refl -> Refl
shiftPairRCo cuts (RCoDom a0) = case shiftPairRCo cuts a0 of Refl -> Refl
shiftPairRCo cuts (RCoSoloField a0) = case shiftPairRCo cuts a0 of Refl -> Refl
shiftPairRCo cuts (RCoCod a0) = case shiftPairRCo cuts a0 of Refl -> Refl
shiftPairRCo cuts (RCoInst a0 a1) = case shiftPairRCo cuts a0 of Refl -> case shiftPairTy cuts a1 of Refl -> Refl
shiftPairRCo cuts (RCoInstK a0 a1) = case shiftPairRCo cuts a0 of Refl -> case shiftPairTy cuts a1 of Refl -> Refl
shiftPairRCo cuts (RCoInstArr a0 a1) = case shiftPairRCo cuts a0 of Refl -> case shiftPairTy cuts a1 of Refl -> Refl
shiftPairRCo cuts (RCoFunDom a0) = case shiftPairRCo cuts a0 of Refl -> Refl
shiftPairRCo cuts (RCoFunInst a0 a1) = case shiftPairRCo cuts a0 of Refl -> case shiftPairE cuts a1 of Refl -> Refl
shiftPairRCo cuts (RCoPiDom a0) = case shiftPairRCo cuts a0 of Refl -> Refl
shiftPairRCo cuts (RCoInstR a0 a1) = case shiftPairRCo cuts a0 of Refl -> case shiftPairE cuts a1 of Refl -> Refl
shiftPairRCo cuts (RCoCoInst a0 a1) = case shiftPairRCo cuts a0 of Refl -> case shiftPairCo cuts a1 of Refl -> Refl
shiftPairRCo cuts (RCoRCoArrL a0) = case shiftPairRCo cuts a0 of Refl -> Refl
shiftPairRCo cuts (RCoRCoArrR a0) = case shiftPairRCo cuts a0 of Refl -> Refl
shiftPairRCo cuts (RCoRCoInst a0 a1) = case shiftPairRCo cuts a0 of Refl -> case shiftPairRCo cuts a1 of Refl -> Refl
shiftPairRCo cuts (RCoField _ _ a2 a3 a4 a5) = case shiftPairTys cuts a2 of Refl -> case shiftPairRArgs cuts a3 of Refl -> case shiftPairEs cuts a4 of Refl -> case shiftPairRCo cuts a5 of Refl -> Refl
shiftPairRCo cuts (RCoSizeArr a0 a1) = case shiftPairCo cuts a0 of Refl -> case shiftPairRCo cuts a1 of Refl -> Refl
shiftPairRCo cuts (RCoSizeArrCod a0) = case shiftPairRCo cuts a0 of Refl -> Refl
shiftPairRCo cuts (RCoUTuple a0 a1) = case shiftPairTys cuts a0 of Refl -> case shiftPairRCos cuts a1 of Refl -> Refl
shiftPairRCo cuts (RCoUTupleElem _ a0) = case shiftPairRCo cuts a0 of Refl -> Refl
shiftPairRCo cuts (RCoUSum a0 a1) = case shiftPairTys cuts a0 of Refl -> case shiftPairRCos cuts a1 of Refl -> Refl
shiftPairRCo cuts (RCoUSumElem _ a0) = case shiftPairRCo cuts a0 of Refl -> Refl

-- | Prove the two-shift equation for @RArg@.
shiftPairRArg :: forall (a :: Nat) (i :: Nat) (c :: Nat). Cuts a i c -> foreach (t :: RArg) -> shiftRArg a (shiftRArg i t) :~: shiftRArg i (shiftRArg c t)
shiftPairRArg cuts (RANom a0) = case shiftPairCo cuts a0 of Refl -> Refl
shiftPairRArg cuts (RARep a0) = case shiftPairRCo cuts a0 of Refl -> Refl
shiftPairRArg cuts (RAPhant a0 a1) = case shiftPairTy cuts a0 of Refl -> case shiftPairTy cuts a1 of Refl -> Refl
shiftPairRArg cuts (RASizeOrd a0) = case shiftPairSizeOrd cuts a0 of Refl -> Refl
shiftPairRArg cuts (RASizeSub a0) = case shiftPairSizeSub cuts a0 of Refl -> Refl

-- | Prove the two-shift equation for @SubMultCo@.
shiftPairSubMultCo :: forall (a :: Nat) (i :: Nat) (c :: Nat). Cuts a i c -> foreach (t :: SubMultCo) -> shiftSubMultCo a (shiftSubMultCo i t) :~: shiftSubMultCo i (shiftSubMultCo c t)
shiftPairSubMultCo cuts (SMCoRefl a0) = case shiftPairTy cuts a0 of Refl -> Refl
shiftPairSubMultCo cuts (SMCoOne _ a0 a1 h1 h2 a2 a3) = case shiftPairTy cuts a0 of Refl -> case shiftPairTy cuts a1 of Refl -> case shiftPairTy cuts h1 of Refl -> case shiftPairTy cuts h2 of Refl -> case shiftPairTy cuts a2 of Refl -> case shiftPairTy cuts a3 of Refl -> Refl
shiftPairSubMultCo cuts (SMCoArr _ a0 a1 h1 h2 a2 a3) = case shiftPairTy cuts a0 of Refl -> case shiftPairTy cuts a1 of Refl -> case shiftPairTy cuts h1 of Refl -> case shiftPairTy cuts h2 of Refl -> case shiftPairSubMultCo cuts a2 of Refl -> case shiftPairSubMultCo cuts a3 of Refl -> Refl
shiftPairSubMultCo cuts (SMCoAll _ a0 a1 a2) = case shiftPairTy cuts a0 of Refl -> case shiftPairK cuts a1 of Refl -> case shiftPairSubMultCo (under cuts) a2 of Refl -> Refl
shiftPairSubMultCo cuts (SMCoPi _ _ a1 a2 a3) = case shiftPairTy cuts a1 of Refl -> case shiftPairTy cuts a2 of Refl -> case shiftPairSubMultCo (under cuts) a3 of Refl -> Refl
shiftPairSubMultCo cuts (SMCoTrans a0 a1) = case shiftPairSubMultCo cuts a0 of Refl -> case shiftPairSubMultCo cuts a1 of Refl -> Refl

-- | Prove the two-shift equation for @SizeOrdEv@.
shiftPairSizeOrd :: forall (a :: Nat) (i :: Nat) (c :: Nat). Cuts a i c -> foreach (t :: SizeOrdEv) -> shiftSizeOrd a (shiftSizeOrd i t) :~: shiftSizeOrd i (shiftSizeOrd c t)
shiftPairSizeOrd cuts (SOrdVar x) = case shiftPairVar cuts x of Refl -> Refl
shiftPairSizeOrd cuts (SOrdCast a0 a1 a2) = case shiftPairSizeOrd cuts a0 of Refl -> case shiftPairCo cuts a1 of Refl -> case shiftPairCo cuts a2 of Refl -> Refl
shiftPairSizeOrd cuts (SOrdReflLe _ a0) = case shiftPairTy cuts a0 of Refl -> Refl
shiftPairSizeOrd cuts (SOrdZeroLe a0) = case shiftPairTy cuts a0 of Refl -> Refl
shiftPairSizeOrd cuts (SOrdUpLt a0) = case shiftPairTy cuts a0 of Refl -> Refl
shiftPairSizeOrd cuts (SOrdTransLe _ a0 a1) = case shiftPairSizeOrd cuts a0 of Refl -> case shiftPairSizeOrd cuts a1 of Refl -> Refl
shiftPairSizeOrd cuts (SOrdTransLt _ a0 a1) = case shiftPairSizeOrd cuts a0 of Refl -> case shiftPairSizeOrd cuts a1 of Refl -> Refl
shiftPairSizeOrd cuts (SOrdTransLtLe _ a0 a1) = case shiftPairSizeOrd cuts a0 of Refl -> case shiftPairSizeOrd cuts a1 of Refl -> Refl
shiftPairSizeOrd cuts (SOrdTransLeLt _ a0 a1) = case shiftPairSizeOrd cuts a0 of Refl -> case shiftPairSizeOrd cuts a1 of Refl -> Refl
shiftPairSizeOrd cuts (SOrdLtToLe a0) = case shiftPairSizeOrd cuts a0 of Refl -> Refl
shiftPairSizeOrd cuts (SOrdUpMonoLe a0) = case shiftPairSizeOrd cuts a0 of Refl -> Refl
shiftPairSizeOrd cuts (SOrdUpMonoLt a0) = case shiftPairSizeOrd cuts a0 of Refl -> Refl
shiftPairSizeOrd cuts (SOrdLtUp a0) = case shiftPairSizeOrd cuts a0 of Refl -> Refl
shiftPairSizeOrd cuts (SOrdUpLe a0) = case shiftPairSizeOrd cuts a0 of Refl -> Refl
shiftPairSizeOrd cuts (SOrdMaxL a0 a1) = case shiftPairTy cuts a0 of Refl -> case shiftPairTy cuts a1 of Refl -> Refl
shiftPairSizeOrd cuts (SOrdMaxR a0 a1) = case shiftPairTy cuts a0 of Refl -> case shiftPairTy cuts a1 of Refl -> Refl
shiftPairSizeOrd cuts (SOrdMaxLubLe a0 a1) = case shiftPairSizeOrd cuts a0 of Refl -> case shiftPairSizeOrd cuts a1 of Refl -> Refl
shiftPairSizeOrd cuts (SOrdMaxLubLt _ a0 a1) = case shiftPairSizeOrd cuts a0 of Refl -> case shiftPairSizeOrd cuts a1 of Refl -> Refl
shiftPairSizeOrd cuts (SOrdFinInf a0) = case shiftPairTy cuts a0 of Refl -> Refl
shiftPairSizeOrd cuts (SOrdLeInf a0) = case shiftPairTy cuts a0 of Refl -> Refl
shiftPairSizeOrd cuts (SOrdExtZeroLe a0) = case shiftPairTy cuts a0 of Refl -> Refl
shiftPairSizeOrd cuts (SOrdFinMonoLe a0) = case shiftPairSizeOrd cuts a0 of Refl -> Refl
shiftPairSizeOrd cuts (SOrdFinUnpackLe a0) = case shiftPairSizeOrd cuts a0 of Refl -> Refl
shiftPairSizeOrd cuts (SOrdFinLt a0) = case shiftPairSizeOrd cuts a0 of Refl -> Refl
shiftPairSizeOrd cuts (SOrdFinUnpackLt a0) = case shiftPairSizeOrd cuts a0 of Refl -> Refl
shiftPairSizeOrd cuts (SOrdExtLtToLe a0) = case shiftPairSizeOrd cuts a0 of Refl -> Refl
shiftPairSizeOrd cuts (SOrdExtUpLe a0) = case shiftPairSizeOrd cuts a0 of Refl -> Refl
shiftPairSizeOrd cuts (SOrdExtLtToUpLe a0) = case shiftPairSizeOrd cuts a0 of Refl -> Refl
shiftPairSizeOrd cuts (SOrdExtMaxLubLe a0 a1) = case shiftPairSizeOrd cuts a0 of Refl -> case shiftPairSizeOrd cuts a1 of Refl -> Refl

-- | Prove the two-shift equation for @SizeSubEv@.
shiftPairSizeSub :: forall (a :: Nat) (i :: Nat) (c :: Nat). Cuts a i c -> foreach (t :: SizeSubEv) -> shiftSizeSub a (shiftSizeSub i t) :~: shiftSizeSub i (shiftSizeSub c t)
shiftPairSizeSub cuts (SSubVar x) = case shiftPairVar cuts x of Refl -> Refl
shiftPairSizeSub cuts (SubCast a0 a1) = case shiftPairSizeSub cuts a0 of Refl -> case shiftPairCo cuts a1 of Refl -> Refl
shiftPairSizeSub cuts (SubRefl a0) = case shiftPairTy cuts a0 of Refl -> Refl
shiftPairSizeSub cuts (SubTrans a0 a1) = case shiftPairSizeSub cuts a0 of Refl -> case shiftPairSizeSub cuts a1 of Refl -> Refl
shiftPairSizeSub cuts (SubFun _ a0 a1 a2 a3) = case shiftPairTy cuts a0 of Refl -> case shiftPairTy cuts a1 of Refl -> case shiftPairSizeSub cuts a2 of Refl -> case shiftPairSizeSub cuts a3 of Refl -> Refl
shiftPairSizeSub cuts (SubDelay _ a0 a1 a2 a3 a4 a5) = case shiftPairTy cuts a0 of Refl -> case shiftPairTy cuts a1 of Refl -> case shiftPairTy cuts a2 of Refl -> case shiftPairTy cuts a3 of Refl -> case shiftPairSizeOrd cuts a4 of Refl -> case shiftPairSizeSub (under (under cuts)) a5 of Refl -> Refl
shiftPairSizeSub cuts (SubCov _ _ pre post i j ev) = case shiftPairTys cuts pre of Refl -> case shiftPairTys cuts post of Refl -> case shiftPairTy cuts i of Refl -> case shiftPairTy cuts j of Refl -> case shiftPairSizeOrd cuts ev of Refl -> Refl
shiftPairSizeSub cuts (SubContra _ _ pre post i j ev) = case shiftPairTys cuts pre of Refl -> case shiftPairTys cuts post of Refl -> case shiftPairTy cuts i of Refl -> case shiftPairTy cuts j of Refl -> case shiftPairSizeOrd cuts ev of Refl -> Refl

-- | Prove the two-shift equation for @CloseCoSlot@.
shiftPairCloseCoSlot :: forall (a :: Nat) (i :: Nat) (c :: Nat). Cuts a i c -> foreach (sl :: CloseCoSlot) -> shiftCloseCoSlot a (shiftCloseCoSlot i sl) :~: shiftCloseCoSlot i (shiftCloseCoSlot c sl)
shiftPairCloseCoSlot _ CCSlotFresh = Refl
shiftPairCloseCoSlot cuts (CCSlotClose tgt) = case shiftPairCloseCoTarget cuts tgt of Refl -> Refl

-- | Prove the two-shift equation for @List CloseCoSlot@.
shiftPairCloseCoSlots :: forall (a :: Nat) (i :: Nat) (c :: Nat). Cuts a i c -> foreach (sls :: List CloseCoSlot) -> shiftCloseCoSlots a (shiftCloseCoSlots i sls) :~: shiftCloseCoSlots i (shiftCloseCoSlots c sls)
shiftPairCloseCoSlots _ [] = Refl
shiftPairCloseCoSlots cuts (sl : sls) = case shiftPairCloseCoSlot cuts sl of Refl -> case shiftPairCloseCoSlots cuts sls of Refl -> Refl

-- | Prove the two-shift equation for @List (List CloseCoSlot)@.
shiftPairCloseCoPlans :: forall (a :: Nat) (i :: Nat) (c :: Nat). Cuts a i c -> foreach (ps :: List (List CloseCoSlot)) -> shiftCloseCoPlans a (shiftCloseCoPlans i ps) :~: shiftCloseCoPlans i (shiftCloseCoPlans c ps)
shiftPairCloseCoPlans _ [] = Refl
shiftPairCloseCoPlans cuts (p : ps) = case shiftPairCloseCoSlots cuts p of Refl -> case shiftPairCloseCoPlans cuts ps of Refl -> Refl

-- | Prove the two-shift equation for @CloseCoTarget@.
shiftPairCloseCoTarget :: forall (a :: Nat) (i :: Nat) (c :: Nat). Cuts a i c -> foreach (tgt :: CloseCoTarget) -> shiftCloseCoTarget a (shiftCloseCoTarget i tgt) :~: shiftCloseCoTarget i (shiftCloseCoTarget c tgt)
shiftPairCloseCoTarget cuts (CCTCon _ pre post plans) = case shiftPairTys cuts pre of Refl -> case shiftPairTys cuts post of Refl -> case shiftPairCloseCoPlans cuts plans of Refl -> Refl
shiftPairCloseCoTarget cuts (CCTDelay mf fn) = case shiftPairTy cuts mf of Refl -> case shiftPairTy cuts fn of Refl -> Refl
shiftPairCloseCoTarget cuts (CCTArr _ mf mp a0 tgt) = case shiftPairTy cuts mf of Refl -> case shiftPairTy cuts mp of Refl -> case shiftPairTy cuts a0 of Refl -> case shiftPairCloseCoTarget cuts tgt of Refl -> Refl

-- | Prove the two-shift equation for @Expr@.
shiftPairE :: forall (a :: Nat) (i :: Nat) (c :: Nat). Cuts a i c -> foreach (t :: Expr) -> shiftE a (shiftE i t) :~: shiftE i (shiftE c t)
shiftPairE cuts (EVar x) = case shiftPairVar cuts x of Refl -> Refl
shiftPairE _ (EMatch _) = Refl
shiftPairE _ EMultOne = Refl
shiftPairE _ EMultMany = Refl
shiftPairE cuts (EMultMul a0 a1) = case shiftPairE cuts a0 of Refl -> case shiftPairE cuts a1 of Refl -> Refl
shiftPairE _ ESize0 = Refl
shiftPairE cuts (ESizeUp a0) = case shiftPairE cuts a0 of Refl -> Refl
shiftPairE cuts (ESolo a0) = case shiftPairE cuts a0 of Refl -> Refl
shiftPairE cuts (ESizeMax a0 a1) = case shiftPairE cuts a0 of Refl -> case shiftPairE cuts a1 of Refl -> Refl
shiftPairE cuts (ESizeFin a0) = case shiftPairE cuts a0 of Refl -> Refl
shiftPairE _ ESizeInfty = Refl
shiftPairE cuts (ELam _ a0 a1 a2) = case shiftPairTy cuts a0 of Refl -> case shiftPairTy cuts a1 of Refl -> case shiftPairE (under cuts) a2 of Refl -> Refl
shiftPairE cuts (ELamR _ _ a1 a2 a3) = case shiftPairTy cuts a1 of Refl -> case shiftPairTy cuts a2 of Refl -> case shiftPairE (under cuts) a3 of Refl -> Refl
shiftPairE cuts (EIntAdd _ a0 a1) = case shiftPairE cuts a0 of Refl -> case shiftPairE cuts a1 of Refl -> Refl
shiftPairE cuts (EPrimOp1 _ _ a0) = case shiftPairE cuts a0 of Refl -> Refl
shiftPairE cuts (EPrimOp2 _ _ a0 a1) = case shiftPairE cuts a0 of Refl -> case shiftPairE cuts a1 of Refl -> Refl
shiftPairE cuts (EUTuple rs ts es) = case shiftPairTys cuts rs of Refl -> case shiftPairTys cuts ts of Refl -> case shiftPairEs cuts es of Refl -> Refl
shiftPairE cuts (ECaseUTuple e r arm) = case shiftPairE cuts e of Refl -> case shiftPairTy cuts r of Refl -> case shiftPairE cuts arm of Refl -> Refl
shiftPairE cuts (EUSum rs ts _ e) = case shiftPairTys cuts rs of Refl -> case shiftPairTys cuts ts of Refl -> case shiftPairE cuts e of Refl -> Refl
shiftPairE cuts (ECaseUSum e r alts) = case shiftPairE cuts e of Refl -> case shiftPairTy cuts r of Refl -> case shiftPairEs cuts alts of Refl -> Refl
shiftPairE cuts (EApp a0 a1) = case shiftPairE cuts a0 of Refl -> case shiftPairE cuts a1 of Refl -> Refl
shiftPairE cuts (ECaseSolo a0 a1) = case shiftPairE cuts a0 of Refl -> case shiftPairE cuts a1 of Refl -> Refl
shiftPairE cuts (ETLam _ a0 a1) = case shiftPairK cuts a0 of Refl -> case shiftPairE (under cuts) a1 of Refl -> Refl
shiftPairE cuts (ETApp a0 a1) = case shiftPairE cuts a0 of Refl -> case shiftPairTy cuts a1 of Refl -> Refl
shiftPairE cuts (ECoLam a0 a1 a2) = case shiftPairTy cuts a0 of Refl -> case shiftPairTy cuts a1 of Refl -> case shiftPairE (under cuts) a2 of Refl -> Refl
shiftPairE cuts (ECoLamR a0 a1 a2) = case shiftPairTy cuts a0 of Refl -> case shiftPairTy cuts a1 of Refl -> case shiftPairE (under cuts) a2 of Refl -> Refl
shiftPairE cuts (EPack a0 a1 a2) = case shiftPairTy cuts a0 of Refl -> case shiftPairTy cuts a1 of Refl -> case shiftPairE cuts a2 of Refl -> Refl
shiftPairE cuts (EUnpack a0 a1 a2 a3 a4) = case shiftPairTy cuts a0 of Refl -> case shiftPairTy cuts a1 of Refl -> case shiftPairE cuts a2 of Refl -> case shiftPairTy cuts a3 of Refl -> case shiftPairE (under (under cuts)) a4 of Refl -> Refl
shiftPairE cuts (EObservedCase a0 a1 a2 a3 a4) = case shiftPairTy cuts a0 of Refl -> case shiftPairE cuts a1 of Refl -> case shiftPairE cuts a2 of Refl -> case shiftPairTy cuts a3 of Refl -> case shiftPairEs (under (under cuts)) a4 of Refl -> Refl
shiftPairE cuts (EObservedField a0 a1 a2) = case shiftPairTy cuts a0 of Refl -> case shiftPairE cuts a1 of Refl -> case shiftPairE cuts a2 of Refl -> Refl
shiftPairE cuts (EPrivateField a0 a1 a2) = case shiftPairTy cuts a0 of Refl -> case shiftPairE cuts a1 of Refl -> case shiftPairE cuts a2 of Refl -> Refl
shiftPairE cuts (EUnpackNested a0 a1 a2 a3) = case shiftPairTy cuts a0 of Refl -> case shiftPairE cuts a1 of Refl -> case shiftPairTy cuts a2 of Refl -> case shiftPairEs (under (under cuts)) a3 of Refl -> Refl
shiftPairE cuts (EUnpackCase a0 a1 a2 a3) = case shiftPairTy cuts a0 of Refl -> case shiftPairE cuts a1 of Refl -> case shiftPairTy cuts a2 of Refl -> case shiftPairEs (under cuts) a3 of Refl -> Refl
shiftPairE cuts (EUnpackPack a0 a1 a2 a3 a4) = case shiftPairTy cuts a0 of Refl -> case shiftPairTy cuts a1 of Refl -> case shiftPairTy cuts a2 of Refl -> case shiftPairE cuts a3 of Refl -> case shiftPairE (under (under cuts)) a4 of Refl -> Refl
shiftPairE cuts (ECoApp a0 a1) = case shiftPairE cuts a0 of Refl -> case shiftPairCo cuts a1 of Refl -> Refl
shiftPairE cuts (ECoAppR a0 a1) = case shiftPairE cuts a0 of Refl -> case shiftPairRCo cuts a1 of Refl -> Refl
shiftPairE cuts (ECast a0 a1) = case shiftPairE cuts a0 of Refl -> case shiftPairCo cuts a1 of Refl -> Refl
shiftPairE cuts (ECastR a0 a1) = case shiftPairE cuts a0 of Refl -> case shiftPairRCo cuts a1 of Refl -> Refl
shiftPairE cuts (ESubMult a0 a1) = case shiftPairE cuts a0 of Refl -> case shiftPairSubMultCo cuts a1 of Refl -> Refl
shiftPairE cuts (ESizeOrdLam a0 a1) = case shiftPairTy cuts a0 of Refl -> case shiftPairE (under cuts) a1 of Refl -> Refl
shiftPairE cuts (ESizeSubLam a0 a1 a2) = case shiftPairTy cuts a0 of Refl -> case shiftPairTy cuts a1 of Refl -> case shiftPairE (under cuts) a2 of Refl -> Refl
shiftPairE cuts (ESizeOrdApp a0 a1) = case shiftPairE cuts a0 of Refl -> case shiftPairSizeOrd cuts a1 of Refl -> Refl
shiftPairE cuts (ESizeSubApp a0 a1) = case shiftPairE cuts a0 of Refl -> case shiftPairSizeSub cuts a1 of Refl -> Refl
shiftPairE cuts (EDelay _ a0 a1 a2) = case shiftPairTy cuts a0 of Refl -> case shiftPairTy cuts a1 of Refl -> case shiftPairE cuts a2 of Refl -> Refl
shiftPairE cuts (EForce a0 a1 a2) = case shiftPairTy cuts a0 of Refl -> case shiftPairSizeOrd cuts a1 of Refl -> case shiftPairE cuts a2 of Refl -> Refl
shiftPairE cuts (ECoerceSize a0 a1) = case shiftPairE cuts a0 of Refl -> case shiftPairSizeSub cuts a1 of Refl -> Refl
shiftPairE cuts (ECloseCo tgt body) = case shiftPairCloseCoTarget cuts tgt of Refl -> case shiftPairE (under cuts) body of Refl -> Refl
shiftPairE cuts (ECon _ _ a2 _ a4 a5 a6) = case shiftPairTys cuts a2 of Refl -> case shiftPairTys cuts a4 of Refl -> case shiftPairRArgs cuts a5 of Refl -> case shiftPairEs cuts a6 of Refl -> Refl
shiftPairE cuts (ECaseLit a0 a1 _ a3 a4) = case shiftPairE cuts a0 of Refl -> case shiftPairTy cuts a1 of Refl -> case shiftPairEs (under cuts) a3 of Refl -> case shiftPairE (under cuts) a4 of Refl -> Refl
shiftPairE cuts (ECase a0 a1 a2 a3) = case shiftPairTy cuts a0 of Refl -> case shiftPairE cuts a1 of Refl -> case shiftPairTy cuts a2 of Refl -> case shiftPairEs cuts a3 of Refl -> Refl
shiftPairE cuts (ECaseMatch a0 a1 a2 a3) = case shiftPairE cuts a0 of Refl -> case shiftPairTy cuts a1 of Refl -> case shiftPairE cuts a2 of Refl -> case shiftPairE cuts a3 of Refl -> Refl
shiftPairE cuts (ECaseR a0 a1 a2 a3 a4 a5) = case shiftPairTy cuts a0 of Refl -> case shiftPairTy cuts a1 of Refl -> case shiftPairE cuts a2 of Refl -> case shiftPairCo cuts a3 of Refl -> case shiftPairTy cuts a4 of Refl -> case shiftPairEs cuts a5 of Refl -> Refl
shiftPairE cuts (ELet a0 a1 a2 a3) = case shiftPairTy cuts a0 of Refl -> case shiftPairTy cuts a1 of Refl -> case shiftPairE cuts a2 of Refl -> case shiftPairE (under cuts) a3 of Refl -> Refl
shiftPairE cuts (EFix a0 a1) = case shiftPairTy cuts a0 of Refl -> case shiftPairE (under cuts) a1 of Refl -> Refl
shiftPairE _ (ELit _) = Refl
shiftPairE cuts (ETy a0) = case shiftPairTy cuts a0 of Refl -> Refl
shiftPairE cuts (EAbsurd a0 a1) = case shiftPairTy cuts a0 of Refl -> case shiftPairCo cuts a1 of Refl -> Refl

-- | Prove the two-shift equation for @List Ty@.
shiftPairTys :: forall (a :: Nat) (i :: Nat) (c :: Nat). Cuts a i c -> foreach (ts :: List Ty) -> shiftTys a (shiftTys i ts) :~: shiftTys i (shiftTys c ts)
shiftPairTys _ [] = Refl
shiftPairTys cuts (x : xs) = case shiftPairTy cuts x of Refl -> case shiftPairTys cuts xs of Refl -> Refl

-- | Prove the two-shift equation for @List Co@.
shiftPairCos :: forall (a :: Nat) (i :: Nat) (c :: Nat). Cuts a i c -> foreach (ts :: List Co) -> shiftCos a (shiftCos i ts) :~: shiftCos i (shiftCos c ts)
shiftPairCos _ [] = Refl
shiftPairCos cuts (x : xs) = case shiftPairCo cuts x of Refl -> case shiftPairCos cuts xs of Refl -> Refl

-- | Prove the two-shift equation for @List RCo@.
shiftPairRCos :: forall (a :: Nat) (i :: Nat) (c :: Nat). Cuts a i c -> foreach (ts :: List RCo) -> shiftRCos a (shiftRCos i ts) :~: shiftRCos i (shiftRCos c ts)
shiftPairRCos _ [] = Refl
shiftPairRCos cuts (x : xs) = case shiftPairRCo cuts x of Refl -> case shiftPairRCos cuts xs of Refl -> Refl

-- | Prove the two-shift equation for @List RArg@.
shiftPairRArgs :: forall (a :: Nat) (i :: Nat) (c :: Nat). Cuts a i c -> foreach (ts :: List RArg) -> shiftRArgs a (shiftRArgs i ts) :~: shiftRArgs i (shiftRArgs c ts)
shiftPairRArgs _ [] = Refl
shiftPairRArgs cuts (x : xs) = case shiftPairRArg cuts x of Refl -> case shiftPairRArgs cuts xs of Refl -> Refl

-- | Prove the two-shift equation for @List Expr@.
shiftPairEs :: forall (a :: Nat) (i :: Nat) (c :: Nat). Cuts a i c -> foreach (ts :: List Expr) -> shiftEs a (shiftEs i ts) :~: shiftEs i (shiftEs c ts)
shiftPairEs _ [] = Refl
shiftPairEs cuts (x : xs) = case shiftPairE cuts x of Refl -> case shiftPairEs cuts xs of Refl -> Refl
-- END GENERATED SHIFT PAIRS
{- FOURMOLU_ENABLE -}

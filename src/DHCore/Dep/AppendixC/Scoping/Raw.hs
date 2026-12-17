{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns -Werror=unused-imports #-}

{- | Raw de Bruijn scoping for the second kernel. This adapts the scoping
results of Lemma C.12 in Eisenberg's thesis to the kernel judgments.

See Note [Full raw scoping after Slice 11c].
-}
module DHCore.Dep.AppendixC.Scoping.Raw (
    -- * Raw-scoped context entries and wrappers
    WfEntryRawScoped (..),
    WfCtxRawScoped (..),
    HasTypeRawScoped (..),
    WfResultKindRawScoped (..),
    HasKindBothRawScoped (..),
    KCoBothRawScoped (..),
    CoBothRawScoped (..),
    RCoBothRawScoped (..),
    SubMultRawScoped (..),
    SizeSubRawScoped (..),
    ImageCloseCoSlot (..),
    ImageCloseCoSlots (..),
    ImageCloseCoPlans (..),
    ImageCloseCoTarget (..),
    CloseCoTargetRawScoped (..),

    -- * Context raw scoping (Lemma C.12 part 6)
    wfCtxRawScoped,
    relCtxRawScoped,

    -- * Derivation raw scoping
    wfKindRawScoped,
    hasKindRawScoped,
    hasTypeRawScoped,
    kcoRawScoped,
    coRawScoped,
    rcoRawScoped,
    subMultRawScoped,
    sizeOrdRawScoped,
    sizeSubRawScoped,
    closeCoTargetRawScoped,

    -- * Combined subject and endpoint/kind raw scoping (with C.43/C.44 regularity)
    hasKindBothRawScoped,
    kcoBothRawScoped,
    coBothRawScoped,
    rcoBothRawScoped,
) where

import DHCore.Dep.AppendixC.Regularity (
    CoEndKinds (..),
    KCoEndWfs (..),
    WfResultKind (..),
    coRegularity,
    kcoRegularity,
    kindRegularity,
    rcoRegularity,
 )
import DHCore.Dep.Context (Is (..), Is2 (..), coEnds, coEndsArgs, kcoEnds, kindOfD, rcoEnds, sizeSubEnds, subMultEnds, typeOfD)
import DHCore.Dep.Ends (allFreshPlan (..))
import DHCore.Dep.Family.Equation (FamilyRule (..), executableRules (..), patternArgs (..))
import DHCore.Dep.Indexed.Operations qualified as O
import DHCore.Dep.Indexed.Params qualified as P
import DHCore.Dep.Indexed.Reflect (UnitAt (..), unitAt)
import DHCore.Dep.Indexed.Reflect qualified as IR
import DHCore.Dep.Indexed.Syntax qualified as I
import DHCore.Dep.Lemmas (substShiftTy)
import DHCore.Dep.LocalContext (WfCtx (..), WfEntry (..))
import DHCore.Dep.Prim (PrimTy (..), litType (..))
import DHCore.Dep.Prim.Ops (primOp1ResTy (..), primOp2ResTy (..))
import DHCore.Dep.Prim.RuntimeRep (LevityVal (..), SortTyCon (..))
import DHCore.Dep.Retained (RetFunView (..), mkRetFun (..), retFunView)
import DHCore.Dep.Sig (Con (..), Decl (..), Sig, Slot (..), lookupVal)
import DHCore.Dep.Syntax (
    CloseCoSlot (..),
    CloseCoTarget (..),
    Co (..),
    Expr (..),
    KCo (..),
    KTyClass (..),
    Kind (..),
    MatchFlag (..),
    PackMarker,
    RArg (..),
    RCo (..),
    RetVis (..),
    SizeOrdEv (..),
    SizeSort (..),
    SizeSubEv (..),
    SubMultCo (..),
    TermMode (..),
    Ty (..),
    adjustPackWitness (..),
    appendTys (..),
    applyArgs (..),
    applyTyArgs (..),
    closeCoInftyTy (..),
    instCo (..),
    instRCo (..),
    instTm (..),
    instTy (..),
    lowerTy (..),
    revTys (..),
    shiftKind (..),
    shiftTy (..),
    substParams (..),
    tConApp (..),
    typeRepl (..),
    unitBody (..),
    unreflect (..),
    unreflects (..),
 )
import DHCore.Dep.Typing (
    AltsOkM (..),
    AltsROkM (..),
    CloseCoConsOk (..),
    CloseCoSlotsOk (..),
    CloseCoTargetOk (..),
    CoArgs (..),
    CoHas (..),
    Entry (..),
    HasKind (..),
    HasTypeM (..),
    IsConcreteLev (..),
    IsConcreteRep (..),
    IsConcreteReps (..),
    IsRepIndexTy (..),
    KArgs (..),
    KCoHas (..),
    KFields (..),
    KRepTys (..),
    KUTupleTys (..),
    LitBranchesM (..),
    LookupEntry (..),
    PackedWitness (..),
    RCoArgs (..),
    RCoHas (..),
    RCoList (..),
    RuntimeType (..),
    SizeOrdHas (..),
    SizeSubHas (..),
    SlotsOkM (..),
    SomeRuntimeType (..),
    SubMultHas (..),
    USumAltsOkM (..),
    UTupleExprsOkM (..),
    WfKind (..),
    WfSig,
    lenCtx (..),
    relCtx (..),
    relEntry (..),
    shiftEntry (..),
    witnessOfPack,
 )
import Data.Fin.Dependent (Fin (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Tuple (Tuple2)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Full raw scoping after Slice 11c]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Slice 11c added kinding premises to every coercion leaf and constructor that
carries raw syntax. With those premises in place, every well-formed kind,
well-kinded type, well-typed expression, kind coercion, nominal coercion,
representational coercion, sub-multiplicity coercion, size-ordering evidence,
and size-subtyping evidence over a well-formed context @WfCtx sig g@ lifts
directly into the scope-indexed syntax of "DHCore.Dep.Indexed.Syntax" at
@Bounds (lenCtx g) (lenCtx g)@.

The worker functions take @WfCtxRawScoped g@ (already extracted from
@WfCtx sig g@) rather than @WfCtx sig g@ itself, and recurse strictly on the
input derivation. Unshifting the body type of 'TyUnpack' and 'TyUnpackPack'
uses finite substitution with 'unitAt' and 'substShiftTy', avoiding any
non-structural call to regularity or strengthening inside the mutual
recursion. Top-level @*BothRawScoped@ wrappers combine these workers with
unconditional regularity ('kindRegularity', 'kcoRegularity', 'coRegularity',
'rcoRegularity') outside the recursion to scope output kinds and coercion
endpoints as well.

C.12(1) concerns Pico's combined type and term judgment. C.12(2) concerns
coercions and their propositions. The kernel separates term typing, type
kinding, and three coercion judgments. Separate workers scope constructor
alternatives and kinded argument prefixes, which correspond to C.12(4)
and C.12(5). Proposition endpoints use the kinding and coercion witnesses.
-}

-- | Raw 'I.ImageK' / 'I.ImageTy' scoping for one context entry at scope @n@.
type WfEntryRawScoped :: Nat -> Entry -> Type
data WfEntryRawScoped n en where
    WERType :: I.ImageK (I.Bounds n n) k -> WfEntryRawScoped n (EType k)
    WERTerm :: I.ImageTy (I.Bounds n n) a -> WfEntryRawScoped n (ETerm a)
    WERRet :: I.ImageTy (I.Bounds n n) a -> WfEntryRawScoped n (ERet a)
    WERRelevant :: I.ImageTy (I.Bounds n n) a -> WfEntryRawScoped n (ETypeR a)
    WERNom :: I.ImageTy (I.Bounds n n) t1 -> I.ImageTy (I.Bounds n n) t2 -> WfEntryRawScoped n (ECoer t1 t2)
    WERRep :: I.ImageTy (I.Bounds n n) t1 -> I.ImageTy (I.Bounds n n) t2 -> WfEntryRawScoped n (ECoerR t1 t2)
    WERSizeOrd :: I.ImageTy (I.Bounds n n) p -> WfEntryRawScoped n (ESizeOrd p)
    WERSizeSub :: I.ImageTy (I.Bounds n n) a -> I.ImageTy (I.Bounds n n) b -> WfEntryRawScoped n (ESizeSub a b)

-- | Lemma C.12 part 6: every entry of a well-formed context is raw-scoped in its tail.
type WfCtxRawScoped :: List Entry -> Type
data WfCtxRawScoped g where
    WCREmpty :: WfCtxRawScoped []
    WCRExtend :: WfEntryRawScoped (lenCtx g) en -> WfCtxRawScoped g -> WfCtxRawScoped (en : g)

-- | Raw scoping result for 'HasTypeM': both expression and result type are scoped in @g@.
type HasTypeRawScoped :: List Entry -> Expr -> Ty -> Type
data HasTypeRawScoped g e a where
    HasTypeRawScoped ::
        I.ImageE (I.Bounds (lenCtx g) (lenCtx g)) e ->
        I.ImageTy (I.Bounds (lenCtx g) (lenCtx g)) a ->
        HasTypeRawScoped g e a

-- | Raw scoping of a result kind returned by 'kindRegularity'.
type WfResultKindRawScoped :: List Entry -> Kind -> Type
data WfResultKindRawScoped g k where
    WRKRImage :: I.ImageK (I.Bounds (lenCtx g) (lenCtx g)) k -> WfResultKindRawScoped g k

-- | Combined raw scoping of a type and its kind (C.12(1) and C.43).
type HasKindBothRawScoped :: List Entry -> Ty -> Kind -> Type
data HasKindBothRawScoped g t k where
    HasKindBothRawScoped ::
        I.ImageTy (I.Bounds (lenCtx g) (lenCtx g)) t ->
        I.ImageK (I.Bounds (lenCtx g) (lenCtx g)) k ->
        HasKindBothRawScoped g t k

-- | Combined raw scoping of a kind coercion and both endpoint kinds (C.12(2) and C.44).
type KCoBothRawScoped :: List Entry -> KCo -> Kind -> Kind -> Type
data KCoBothRawScoped g kco k1 k2 where
    KCoBothRawScoped ::
        I.ImageKCo (I.Bounds (lenCtx g) (lenCtx g)) kco ->
        I.ImageK (I.Bounds (lenCtx g) (lenCtx g)) k1 ->
        I.ImageK (I.Bounds (lenCtx g) (lenCtx g)) k2 ->
        KCoBothRawScoped g kco k1 k2

-- | Combined raw scoping of a nominal coercion and both endpoint types (C.12(2) and C.44).
type CoBothRawScoped :: List Entry -> Co -> Ty -> Ty -> Type
data CoBothRawScoped g co t1 t2 where
    CoBothRawScoped ::
        I.ImageCo (I.Bounds (lenCtx g) (lenCtx g)) co ->
        I.ImageTy (I.Bounds (lenCtx g) (lenCtx g)) t1 ->
        I.ImageTy (I.Bounds (lenCtx g) (lenCtx g)) t2 ->
        CoBothRawScoped g co t1 t2

-- | Combined raw scoping of a representational coercion and both endpoint types (C.12(2) and C.44).
type RCoBothRawScoped :: List Entry -> RCo -> Ty -> Ty -> Type
data RCoBothRawScoped g rco t1 t2 where
    RCoBothRawScoped ::
        I.ImageRCo (I.Bounds (lenCtx g) (lenCtx g)) rco ->
        I.ImageTy (I.Bounds (lenCtx g) (lenCtx g)) t1 ->
        I.ImageTy (I.Bounds (lenCtx g) (lenCtx g)) t2 ->
        RCoBothRawScoped g rco t1 t2

-- | Raw scoping of a sub-multiplicity coercion and its target type.
type SubMultRawScoped :: List Entry -> SubMultCo -> Ty -> Type
data SubMultRawScoped g sc t2 where
    SubMultRawScoped ::
        I.ImageSubMultCo (I.Bounds (lenCtx g) (lenCtx g)) sc ->
        I.ImageTy (I.Bounds (lenCtx g) (lenCtx g)) t2 ->
        SubMultRawScoped g sc t2

-- | Raw scoping of size-subtyping evidence and its target type.
type SizeSubRawScoped :: List Entry -> SizeSubEv -> Ty -> Type
data SizeSubRawScoped g sc b where
    SizeSubRawScoped ::
        I.ImageSizeSub (I.Bounds (lenCtx g) (lenCtx g)) sc ->
        I.ImageTy (I.Bounds (lenCtx g) (lenCtx g)) b ->
        SizeSubRawScoped g sc b

-- | A scoped 'I.CloseCoSlot' that forgets to the given raw slot.
type ImageCloseCoSlot :: I.Scope -> CloseCoSlot -> Type
data ImageCloseCoSlot s raw where
    ImageCloseCoSlot :: Is (v :: I.CloseCoSlot s) -> I.forgetCloseCoSlot v :~: raw -> ImageCloseCoSlot s raw

-- | A scoped list of 'I.CloseCoSlot's that forgets to the given raw list.
type ImageCloseCoSlots :: I.Scope -> List CloseCoSlot -> Type
data ImageCloseCoSlots s raw where
    ImageCloseCoSlots :: Is (v :: List (I.CloseCoSlot s)) -> I.forgetCloseCoSlots v :~: raw -> ImageCloseCoSlots s raw

-- | A scoped list of 'I.CloseCoSlot' plans that forgets to the given raw plans.
type ImageCloseCoPlans :: I.Scope -> List (List CloseCoSlot) -> Type
data ImageCloseCoPlans s raw where
    ImageCloseCoPlans :: Is (v :: List (List (I.CloseCoSlot s))) -> I.forgetCloseCoPlans v :~: raw -> ImageCloseCoPlans s raw

-- | A scoped 'I.CloseCoTarget' that forgets to the given raw target.
type ImageCloseCoTarget :: I.Scope -> CloseCoTarget -> Type
data ImageCloseCoTarget s raw where
    ImageCloseCoTarget :: Is (v :: I.CloseCoTarget s) -> I.forgetCloseCoTarget v :~: raw -> ImageCloseCoTarget s raw

-- | Raw scoping of a 'CloseCoTarget' together with its @Infinity@ result type.
type CloseCoTargetRawScoped :: List Entry -> CloseCoTarget -> Type
data CloseCoTargetRawScoped g tgt where
    CloseCoTargetRawScoped ::
        ImageCloseCoTarget (I.Bounds (lenCtx g) (lenCtx g)) tgt ->
        I.ImageTy (I.Bounds (lenCtx g) (lenCtx g)) (closeCoInftyTy tgt) ->
        CloseCoTargetRawScoped g tgt

--------------------------------------------------------------------------------
-- Basic scope and image helpers
--------------------------------------------------------------------------------

lenRelCtxRaw :: foreach (g :: List Entry) -> lenCtx (relCtx g) :~: lenCtx g
lenRelCtxRaw [] = Refl
lenRelCtxRaw (_ : g) = case lenRelCtxRaw g of Refl -> Refl

lookupEntryPos :: LookupEntry g x en -> I.Position (lenCtx g) x
lookupEntryPos EHere = I.Position FZ
lookupEntryPos (EThere l) = case lookupEntryPos l of I.Position i -> I.Position (FS i)

shiftImageK :: forall {n :: Nat} k. I.ImageK (I.Bounds n n) k -> I.ImageK (I.Bounds (Succ n) (Succ n)) (shiftKind Zero k)
shiftImageK (I.ImageK (Is k') Refl) = case O.forgetShiftK FZ FZ Refl k' of
    Refl -> I.ImageK (Is (O.shiftK FZ FZ k')) Refl

shiftImageTy :: forall {n :: Nat} t. I.ImageTy (I.Bounds n n) t -> I.ImageTy (I.Bounds (Succ n) (Succ n)) (shiftTy Zero t)
shiftImageTy (I.ImageTy (Is t') Refl) = case O.forgetShiftTy FZ FZ Refl t' of
    Refl -> I.ImageTy (Is (O.shiftTy FZ FZ t')) Refl

shiftWfEntryRaw :: forall {n :: Nat} en. WfEntryRawScoped n en -> WfEntryRawScoped (Succ n) (shiftEntry Zero en)
shiftWfEntryRaw (WERType k) = WERType (shiftImageK k)
shiftWfEntryRaw (WERTerm a) = WERTerm (shiftImageTy a)
shiftWfEntryRaw (WERRet a) = WERRet (shiftImageTy a)
shiftWfEntryRaw (WERRelevant a) = WERRelevant (shiftImageTy a)
shiftWfEntryRaw (WERNom t1 t2) = WERNom (shiftImageTy t1) (shiftImageTy t2)
shiftWfEntryRaw (WERRep t1 t2) = WERRep (shiftImageTy t1) (shiftImageTy t2)
shiftWfEntryRaw (WERSizeOrd p) = WERSizeOrd (shiftImageTy p)
shiftWfEntryRaw (WERSizeSub a b) = WERSizeSub (shiftImageTy a) (shiftImageTy b)

lookupWfCtxRaw :: LookupEntry g x en -> WfCtxRawScoped g -> WfEntryRawScoped (lenCtx g) en
lookupWfCtxRaw EHere (WCRExtend en _) = shiftWfEntryRaw en
lookupWfCtxRaw (EThere l) (WCRExtend _ rest) = shiftWfEntryRaw (lookupWfCtxRaw l rest)

relEntryRawScoped :: forall {n :: Nat} en. WfEntryRawScoped n en -> WfEntryRawScoped n (relEntry en)
relEntryRawScoped (WERType (I.ImageK (Is k') Refl)) = relKindEntry k'
  where
    relKindEntry :: foreach (kv :: I.Kind (I.Bounds n n)) -> WfEntryRawScoped n (relEntry (EType (I.forgetK kv)))
    relKindEntry (I.KTy I.IKClassSort h') = WERType (I.ImageK (Is (I.KTy I.IKClassSort h')) Refl)
    relKindEntry (I.KTy (I.IKClassVal _) a') = WERRelevant (I.ImageTy (Is a') Refl)
    relKindEntry (I.KFun m' k1' k2') = WERType (I.ImageK (Is (I.KFun m' k1' k2')) Refl)
    relKindEntry (I.KCoFun t1' t2' k') = WERType (I.ImageK (Is (I.KCoFun t1' t2' k')) Refl)
relEntryRawScoped (WERTerm a) = WERTerm a
relEntryRawScoped (WERRet a) = WERRet a
relEntryRawScoped (WERRelevant a) = WERRelevant a
relEntryRawScoped (WERNom t1 t2) = WERNom t1 t2
relEntryRawScoped (WERRep t1 t2) = WERRep t1 t2
relEntryRawScoped (WERSizeOrd p) = WERSizeOrd p
relEntryRawScoped (WERSizeSub a b) = WERSizeSub a b

-- | Transport 'WfCtxRawScoped' from @g@ to @relCtx g@.
relCtxRawScoped :: foreach (g :: List Entry) -> WfCtxRawScoped g -> WfCtxRawScoped (relCtx g)
relCtxRawScoped [] WCREmpty = WCREmpty
relCtxRawScoped (_ : g) (WCRExtend en rest) = case lenRelCtxRaw g of
    Refl -> WCRExtend (relEntryRawScoped en) (relCtxRawScoped g rest)

-- | Finite instantiation of a type binder in a type.
instTyImage ::
    forall {n :: Nat} b t.
    I.ImageTy (I.Bounds (Succ n) (Succ n)) b ->
    I.ImageTy (I.Bounds n n) t ->
    I.ImageTy (I.Bounds n n) (instTy b t)
instTyImage (I.ImageTy (Is b') Refl) (I.ImageTy (Is t') Refl) = case unitAt of
    UnitAt u Refl -> case IR.forgetUnreflect t' of
        Refl -> case O.forgetReflect (IR.unreflect t') of
            Refl -> case O.forgetSubstTy FZ FZ Refl (O.Replacement (O.reflect (IR.unreflect t')) (I.RANom (I.CoRefl u)) (IR.unreflect t')) b' of
                Refl -> I.ImageTy (Is (O.substTy FZ FZ (O.Replacement (O.reflect (IR.unreflect t')) (I.RANom (I.CoRefl u)) (IR.unreflect t')) b')) Refl

-- | Finite instantiation of a retained term binder in a type.
instTmImage ::
    forall {n :: Nat} b e.
    I.ImageTy (I.Bounds (Succ n) (Succ n)) b ->
    I.ImageE (I.Bounds n n) e ->
    I.ImageTy (I.Bounds n n) (instTm b e)
instTmImage (I.ImageTy (Is b') Refl) (I.ImageE (Is e') Refl) = case unitAt of
    UnitAt u Refl -> case O.forgetReflect e' of
        Refl -> case O.forgetSubstTy FZ FZ Refl (O.Replacement (O.reflect e') (I.RANom (I.CoRefl u)) e') b' of
            Refl -> I.ImageTy (Is (O.substTy FZ FZ (O.Replacement (O.reflect e') (I.RANom (I.CoRefl u)) e') b')) Refl

-- | Finite instantiation of a nominal coercion binder in a type.
instCoImage ::
    forall {n :: Nat} b co.
    I.ImageTy (I.Bounds (Succ n) (Succ n)) b ->
    I.ImageCo (I.Bounds n n) co ->
    I.ImageTy (I.Bounds n n) (instCo b co)
instCoImage (I.ImageTy (Is b') Refl) (I.ImageCo (Is co') Refl) = case unitAt of
    UnitAt u Refl -> case O.forgetSubstTy FZ FZ Refl (O.Replacement u (I.RANom co') (I.ETy u)) b' of
        Refl -> I.ImageTy (Is (O.substTy FZ FZ (O.Replacement u (I.RANom co') (I.ETy u)) b')) Refl

-- | Finite instantiation of a representational coercion binder in a type.
instRCoImage ::
    forall {n :: Nat} b rco.
    I.ImageTy (I.Bounds (Succ n) (Succ n)) b ->
    I.ImageRCo (I.Bounds n n) rco ->
    I.ImageTy (I.Bounds n n) (instRCo b rco)
instRCoImage (I.ImageTy (Is b') Refl) (I.ImageRCo (Is rco') Refl) = case unitAt of
    UnitAt u Refl -> case O.forgetSubstTy FZ FZ Refl (O.Replacement u (I.RARep rco') (I.ETy u)) b' of
        Refl -> I.ImageTy (Is (O.substTy FZ FZ (O.Replacement u (I.RARep rco') (I.ETy u)) b')) Refl

-- | Finite lowering of a type whose index @0@ is unused.
lowerTyImage ::
    forall {n :: Nat} b.
    I.ImageTy (I.Bounds (Succ n) (Succ n)) b ->
    I.ImageTy (I.Bounds n n) (lowerTy b)
lowerTyImage (I.ImageTy (Is b') Refl) = case unitAt of
    UnitAt u Refl -> case O.forgetSubstTy FZ FZ Refl (O.Replacement u (I.RANom (I.CoRefl u)) (I.ETy u)) b' of
        Refl -> I.ImageTy (Is (O.substTy FZ FZ (O.Replacement u (I.RANom (I.CoRefl u)) (I.ETy u)) b')) Refl

-- | Recover raw scoping of @t@ from raw scoping of @shiftTy Zero t@ via 'substShiftTy'.
unShiftImageTy ::
    forall {n :: Nat}.
    foreach (t :: Ty) ->
    I.ImageTy (I.Bounds (Succ n) (Succ n)) (shiftTy Zero t) ->
    I.ImageTy (I.Bounds n n) t
unShiftImageTy t (I.ImageTy (Is b') eq) = case unitAt of
    UnitAt u Refl -> case O.forgetSubstTy FZ FZ Refl (O.Replacement u (I.RANom (I.CoRefl u)) (I.ETy u)) b' of
        Refl -> case eq of
            Refl -> case substShiftTy Zero (typeRepl unitBody) t of
                Refl -> I.ImageTy (Is (O.substTy FZ FZ (O.Replacement u (I.RANom (I.CoRefl u)) (I.ETy u)) b')) Refl

-- | Finite 'applyTyArgs' preserving 'I.forgetTy'.
applyTyArgsI :: forall {d :: Nat} {n :: Nat}. I.Ty (I.Bounds d n) -> List (I.Ty (I.Bounds d n)) -> I.Ty (I.Bounds d n)
applyTyArgsI h [] = h
applyTyArgsI h (a : as) = applyTyArgsI (I.TApp h a) as

forgetApplyTyArgsI ::
    forall {d :: Nat} {n :: Nat}.
    foreach (h :: I.Ty (I.Bounds d n)) (as :: List (I.Ty (I.Bounds d n))) ->
    I.forgetTy (applyTyArgsI h as) :~: applyTyArgs (I.forgetTy h) (I.forgetTys as)
forgetApplyTyArgsI _ [] = Refl
forgetApplyTyArgsI h (a : as) = forgetApplyTyArgsI (I.TApp h a) as

tConAppImage ::
    forall {d :: Nat} {n :: Nat} ts.
    foreach (c :: Nat) ->
    I.ImageTys (I.Bounds d n) ts ->
    I.ImageTy (I.Bounds d n) (tConApp c ts)
tConAppImage c (I.ImageTys (Is ts') Refl) = case forgetApplyTyArgsI (I.TCon c) ts' of
    Refl -> I.ImageTy (Is (applyTyArgsI (I.TCon c) ts')) Refl

-- | Finite 'mkRetFun' image from its component images.
mkRetFunImage ::
    forall {n :: Nat}.
    foreach (tm :: TermMode) (vis :: RetVis) (mp :: Ty) (a :: Ty) (b :: Ty) ->
    I.ImageTy (I.Bounds n n) mp ->
    I.ImageTy (I.Bounds n n) a ->
    I.ImageTy (I.Bounds (Succ n) (Succ n)) b ->
    I.ImageTy (I.Bounds n n) (mkRetFun tm vis mp a b)
mkRetFunImage tm vis mp a b (I.ImageTy (Is mp') Refl) (I.ImageTy (Is a') Refl) bImg@(I.ImageTy (Is b') Refl) =
    case retFunView tm vis mp a b of
        RequiredUnused _ -> case lowerTyImage bImg of
            I.ImageTy (Is lb') Refl ->
                I.ImageTy
                    ( Is
                        ( I.TArr
                            tm
                            (I.TTm (I.EMatch Unmatchable))
                            mp'
                            (I.TTypeHead SortType (I.TRepBoxed (I.TLevVal LevLifted)))
                            (I.TTypeHead SortType (I.TRepBoxed (I.TLevVal LevLifted)))
                            a'
                            lb'
                        )
                    )
                    Refl
        KeptRetained -> I.ImageTy (Is (I.TPi tm vis mp' a' b')) Refl

-- | Finite 'PackMarker' image.
packMarkerImage :: forall {d :: Nat} {n :: Nat} k. I.ImageK (I.Bounds d n) k -> I.ImageTy (I.Bounds d n) (PackMarker k)
packMarkerImage (I.ImageK (Is k') Refl) = I.ImageTy (Is (I.TAll ModeP (I.TTm (I.EMatch Unmatchable)) k' I.TMatchability)) Refl

-- | Finite 'adjustPackWitness' image.
adjustPackWitnessImage ::
    forall {d :: Nat} {n :: Nat} k2 w m.
    I.ImageK (I.Bounds d n) k2 ->
    I.ImageTy (I.Bounds d n) w ->
    I.ImageRCo (I.Bounds d n) m ->
    I.ImageTy (I.Bounds d n) (adjustPackWitness k2 w m)
adjustPackWitnessImage (I.ImageK (Is k2') Refl) (I.ImageTy (Is w') Refl) (I.ImageRCo (Is m') Refl) = go k2'
  where
    go :: foreach (kv :: I.Kind (I.Bounds d n)) -> I.ImageTy (I.Bounds d n) (adjustPackWitness (I.forgetK kv) (I.forgetTy w') (I.forgetRCo m'))
    go (I.KTy I.IKClassSort _) = I.ImageTy (Is (I.TCast w' (I.KCoAllDom m'))) Refl
    go (I.KTy (I.IKClassVal _) _) = case IR.forgetUnreflect w' of
        Refl -> I.ImageTy (Is (I.TTm (I.ECast (IR.unreflect w') (I.CoKindDom (I.KCoAllDom m'))))) Refl
    go (I.KFun _ _ _) = I.ImageTy (Is (I.TCast w' (I.KCoAllDom m'))) Refl
    go (I.KCoFun _ _ _) = I.ImageTy (Is (I.TCast w' (I.KCoAllDom m'))) Refl

-- | Finite image of 'allFreshPlan'.
allFreshPlanImage :: forall d n. foreach (slots :: List Slot) -> ImageCloseCoSlots (I.Bounds d n) (allFreshPlan slots)
allFreshPlanImage [] = ImageCloseCoSlots (Is []) Refl
allFreshPlanImage (_ : ss) = case allFreshPlanImage @d @n ss of
    ImageCloseCoSlots (Is ps') Refl -> ImageCloseCoSlots (Is (I.CCSlotFresh : ps')) Refl

--------------------------------------------------------------------------------
-- Image inversion helpers (total on finite ASTs)
--------------------------------------------------------------------------------

-- | Identify 'Ty' heads outside the inverted view constructors.
isOtherTy :: Ty -> Bool
isOtherTy (TVar _) = True
isOtherTy TMatchability = True
isOtherTy TMultiplicity = True
isOtherTy TMultOne = True
isOtherTy TMultMany = True
isOtherTy (TMultMul _ _) = True
isOtherTy TSize = True
isOtherTy TExtSize = True
isOtherTy TSize0 = True
isOtherTy (TSizeUp _) = True
isOtherTy (TSolo _) = True
isOtherTy (TSizeMax _ _) = True
isOtherTy (TSizeFin _) = True
isOtherTy TSizeInfty = True
isOtherTy (TSizeLt _ _ _) = True
isOtherTy (TSizeLe _ _ _) = True
isOtherTy (TSizeSub _ _) = True
isOtherTy (TDelayed _ _ _ _) = False
isOtherTy (TSizeArr _ _) = False
isOtherTy TSort = True
isOtherTy (TTypeHead _ _) = True
isOtherTy TLevity = True
isOtherTy (TLevVal _) = True
isOtherTy TRuntimeRep = True
isOtherTy (TRepBoxed _) = True
isOtherTy (TRepScalar _) = True
isOtherTy (TRepTuple _) = True
isOtherTy (TRepSum _) = True
isOtherTy (TStatePrim _) = True
isOtherTy (TUnboxedTuple _ _) = True
isOtherTy (TUnboxedSum _ _) = True
isOtherTy (THidden _) = True
isOtherTy (TArr _ _ _ _ _ _ _) = False
isOtherTy (TAll _ _ _ _) = False
isOtherTy (TExists _ _ _) = False
isOtherTy (TPi _ _ _ _ _) = False
isOtherTy (TCoArr _ _ _ _ _) = False
isOtherTy (TCoArrR _ _ _) = False
isOtherTy (TCon _) = True
isOtherTy (TFam _ _) = True
isOtherTy (TPrim _) = True
isOtherTy (TApp _ _) = False
isOtherTy (TCast _ _) = False
isOtherTy (TCApp _ _) = True
isOtherTy (TPro _ _ _ _) = False
isOtherTy (TTm _) = True

-- | Exhaustive head view of a scoped 'I.ImageTy'.
data ImageTyView d n t where
    IVApp :: I.ImageTy (I.Bounds d n) f -> I.ImageTy (I.Bounds d n) a -> ImageTyView d n (TApp f a)
    IVArr :: I.ImageTy (I.Bounds d n) b -> ImageTyView d n (TArr tm mf mp h1 h2 a b)
    IVAll :: I.ImageTy (I.Bounds (Succ d) (Succ n)) b -> ImageTyView d n (TAll tm mf k b)
    IVExists :: I.ImageK (I.Bounds d n) k -> I.ImageTy (I.Bounds (Succ d) (Succ n)) b -> ImageTyView d n (TExists flag k b)
    IVPi :: I.ImageTy (I.Bounds (Succ d) (Succ n)) b -> ImageTyView d n (TPi tm vis mp a b)
    IVCoArr :: I.ImageTy (I.Bounds (Succ d) (Succ n)) b -> ImageTyView d n (TCoArr k1 k2 t1 t2 b)
    IVCoArrR :: I.ImageTy (I.Bounds (Succ d) (Succ n)) b -> ImageTyView d n (TCoArrR t1 t2 b)
    IVSizeArr :: I.ImageTy (I.Bounds d n) r -> ImageTyView d n (TSizeArr p r)
    IVDelayed :: I.ImageTy (I.Bounds d n) f -> ImageTyView d n (TDelayed sort mf i f)
    IVPro :: I.ImageTys (I.Bounds d n) ts -> ImageTyView d n (TPro d0 i ts fs)
    IVCast :: I.ImageTy (I.Bounds d n) h -> I.ImageKCo (I.Bounds d n) kco -> ImageTyView d n (TCast h kco)
    IVOther :: isOtherTy t :~: True -> ImageTyView d n t

-- | Classify a scoped 'I.ImageTy' by its top constructor.
viewImageTy :: I.ImageTy (I.Bounds d n) t -> ImageTyView d n t
viewImageTy (I.ImageTy (Is v) Refl) = case v of
    I.TVar _ -> IVOther Refl
    I.TMatchability -> IVOther Refl
    I.TMultiplicity -> IVOther Refl
    I.TMultOne -> IVOther Refl
    I.TMultMany -> IVOther Refl
    I.TMultMul _ _ -> IVOther Refl
    I.TSize -> IVOther Refl
    I.TExtSize -> IVOther Refl
    I.TSize0 -> IVOther Refl
    I.TSizeUp _ -> IVOther Refl
    I.TSolo _ -> IVOther Refl
    I.TSizeMax _ _ -> IVOther Refl
    I.TSizeFin _ -> IVOther Refl
    I.TSizeInfty -> IVOther Refl
    I.TSizeLt _ _ _ -> IVOther Refl
    I.TSizeLe _ _ _ -> IVOther Refl
    I.TSizeSub _ _ -> IVOther Refl
    I.TDelayed _ _ _ f' -> IVDelayed (I.ImageTy (Is f') Refl)
    I.TSizeArr _ r' -> IVSizeArr (I.ImageTy (Is r') Refl)
    I.TSort -> IVOther Refl
    I.TTypeHead _ _ -> IVOther Refl
    I.TLevity -> IVOther Refl
    I.TLevVal _ -> IVOther Refl
    I.TRuntimeRep -> IVOther Refl
    I.TRepBoxed _ -> IVOther Refl
    I.TRepScalar _ -> IVOther Refl
    I.TRepTuple _ -> IVOther Refl
    I.TRepSum _ -> IVOther Refl
    I.TStatePrim _ -> IVOther Refl
    I.TUnboxedTuple _ _ -> IVOther Refl
    I.TUnboxedSum _ _ -> IVOther Refl
    I.THidden _ -> IVOther Refl
    I.TArr _ _ _ _ _ _ b' -> IVArr (I.ImageTy (Is b') Refl)
    I.TAll _ _ _ b' -> IVAll (I.ImageTy (Is b') Refl)
    I.TExists _ k' b' -> IVExists (I.ImageK (Is k') Refl) (I.ImageTy (Is b') Refl)
    I.TPi _ _ _ _ b' -> IVPi (I.ImageTy (Is b') Refl)
    I.TCoArr _ _ _ _ b' -> IVCoArr (I.ImageTy (Is b') Refl)
    I.TCoArrR _ _ b' -> IVCoArrR (I.ImageTy (Is b') Refl)
    I.TCon _ -> IVOther Refl
    I.TFam _ _ -> IVOther Refl
    I.TPrim _ -> IVOther Refl
    I.TApp f' a' -> IVApp (I.ImageTy (Is f') Refl) (I.ImageTy (Is a') Refl)
    I.TCast h' kco' -> IVCast (I.ImageTy (Is h') Refl) (I.ImageKCo (Is kco') Refl)
    I.TCApp _ _ -> IVOther Refl
    I.TPro _ _ ts' _ -> IVPro (I.ImageTys (Is ts') Refl)
    I.TTm _ -> IVOther Refl

-- | Identify 'Expr' heads outside the inverted view constructors.
isOtherExpr :: Expr -> Bool
isOtherExpr (EVar _) = True
isOtherExpr (EMatch _) = True
isOtherExpr EMultOne = True
isOtherExpr EMultMany = True
isOtherExpr (EMultMul _ _) = True
isOtherExpr ESize0 = True
isOtherExpr (ESizeUp _) = True
isOtherExpr (ESizeMax _ _) = True
isOtherExpr (ESizeFin _) = True
isOtherExpr ESizeInfty = True
isOtherExpr (ELam _ _ _ _) = True
isOtherExpr (ELamR _ _ _ _ _) = True
isOtherExpr (EIntAdd _ _ _) = True
isOtherExpr (EPrimOp1 _ _ _) = True
isOtherExpr (EPrimOp2 _ _ _ _) = True
isOtherExpr (EUTuple _ _ _) = True
isOtherExpr (ECaseUTuple _ _ _) = True
isOtherExpr (EUSum _ _ _ _) = True
isOtherExpr (ECaseUSum _ _ _) = True
isOtherExpr (ESolo _) = True
isOtherExpr (ECaseSolo _ _) = True
isOtherExpr (EApp _ _) = False
isOtherExpr (ETLam _ _ _) = True
isOtherExpr (ETApp _ _) = True
isOtherExpr (ECoLam _ _ _) = True
isOtherExpr (ECoLamR _ _ _) = True
isOtherExpr (EPack _ _ _) = False
isOtherExpr (EUnpack _ _ _ _ _) = True
isOtherExpr (EObservedCase _ _ _ _ _) = True
isOtherExpr (EObservedField _ _ _) = True
isOtherExpr (EPrivateField _ _ _) = True
isOtherExpr (EUnpackNested _ _ _ _) = True
isOtherExpr (EUnpackCase _ _ _ _) = True
isOtherExpr (EUnpackPack _ _ _ _ _) = True
isOtherExpr (ECoApp _ _) = True
isOtherExpr (ECoAppR _ _) = True
isOtherExpr (ECast _ _) = True
isOtherExpr (ECastR _ _) = False
isOtherExpr (ESubMult _ _) = True
isOtherExpr (ESizeOrdLam _ _) = True
isOtherExpr (ESizeSubLam _ _ _) = True
isOtherExpr (ESizeOrdApp _ _) = True
isOtherExpr (ESizeSubApp _ _) = True
isOtherExpr (EDelay _ _ _ _) = True
isOtherExpr (EForce _ _ _) = True
isOtherExpr (ECoerceSize _ _) = True
isOtherExpr (ECloseCo _ _) = True
isOtherExpr (ECon _ _ _ _ _ _ _) = True
isOtherExpr (ECaseLit _ _ _ _ _) = True
isOtherExpr (ECase _ _ _ _) = False
isOtherExpr (ECaseMatch _ _ _ _) = True
isOtherExpr (ECaseR _ _ _ _ _ _) = False
isOtherExpr (ELet _ _ _ _) = True
isOtherExpr (EFix _ _) = True
isOtherExpr (ELit _) = True
isOtherExpr (ETy _) = True
isOtherExpr (EAbsurd _ _) = True

-- | Exhaustive head view of a scoped 'I.ImageE'.
data ImageEView d n e where
    IVEApp :: I.ImageE (I.Bounds d n) f -> ImageEView d n (EApp f a)
    IVECase :: I.ImageTy (I.Bounds d n) q -> ImageEView d n (ECase q sc r alts)
    IVECaseR :: I.ImageTy (I.Bounds d n) q -> I.ImageCo (I.Bounds d n) k -> ImageEView d n (ECaseR q i sc k r alts)
    IVEPack :: I.ImageTy (I.Bounds d n) sc -> I.ImageTy (I.Bounds d n) w -> I.ImageE (I.Bounds d n) e -> ImageEView d n (EPack sc w e)
    IVECastR :: I.ImageE (I.Bounds d n) pkg -> I.ImageRCo (I.Bounds d n) co -> ImageEView d n (ECastR pkg co)
    IVEOther :: isOtherExpr e :~: True -> ImageEView d n e

-- | Classify a scoped 'I.ImageE' by its top constructor.
viewImageE :: I.ImageE (I.Bounds d n) e -> ImageEView d n e
viewImageE (I.ImageE (Is v) Refl) = case v of
    I.EVar _ -> IVEOther Refl
    I.EMatch _ -> IVEOther Refl
    I.EMultOne -> IVEOther Refl
    I.EMultMany -> IVEOther Refl
    I.EMultMul _ _ -> IVEOther Refl
    I.ESize0 -> IVEOther Refl
    I.ESizeUp _ -> IVEOther Refl
    I.ESizeMax _ _ -> IVEOther Refl
    I.ESizeFin _ -> IVEOther Refl
    I.ESizeInfty -> IVEOther Refl
    I.ELam _ _ _ _ -> IVEOther Refl
    I.ELamR _ _ _ _ _ -> IVEOther Refl
    I.EIntAdd _ _ _ -> IVEOther Refl
    I.EPrimOp1 _ _ _ -> IVEOther Refl
    I.EPrimOp2 _ _ _ _ -> IVEOther Refl
    I.EUTuple _ _ _ -> IVEOther Refl
    I.ECaseUTuple _ _ _ -> IVEOther Refl
    I.EUSum _ _ _ _ -> IVEOther Refl
    I.ECaseUSum _ _ _ -> IVEOther Refl
    I.ESolo _ -> IVEOther Refl
    I.ECaseSolo _ _ -> IVEOther Refl
    I.EApp f' _ -> IVEApp (I.ImageE (Is f') Refl)
    I.ETLam _ _ _ -> IVEOther Refl
    I.ETApp _ _ -> IVEOther Refl
    I.ECoLam _ _ _ -> IVEOther Refl
    I.ECoLamR _ _ _ -> IVEOther Refl
    I.EPack sc' w' e' -> IVEPack (I.ImageTy (Is sc') Refl) (I.ImageTy (Is w') Refl) (I.ImageE (Is e') Refl)
    I.EUnpack _ _ _ _ _ -> IVEOther Refl
    I.EObservedCase _ _ _ _ _ -> IVEOther Refl
    I.EObservedField _ _ _ -> IVEOther Refl
    I.EPrivateField _ _ _ -> IVEOther Refl
    I.EUnpackNested _ _ _ _ -> IVEOther Refl
    I.EUnpackCase _ _ _ _ -> IVEOther Refl
    I.EUnpackPack _ _ _ _ _ -> IVEOther Refl
    I.ECoApp _ _ -> IVEOther Refl
    I.ECoAppR _ _ -> IVEOther Refl
    I.ECast _ _ -> IVEOther Refl
    I.ECastR pkg' co' -> IVECastR (I.ImageE (Is pkg') Refl) (I.ImageRCo (Is co') Refl)
    I.ESubMult _ _ -> IVEOther Refl
    I.ESizeOrdLam _ _ -> IVEOther Refl
    I.ESizeSubLam _ _ _ -> IVEOther Refl
    I.ESizeOrdApp _ _ -> IVEOther Refl
    I.ESizeSubApp _ _ -> IVEOther Refl
    I.EDelay _ _ _ _ -> IVEOther Refl
    I.EForce _ _ _ -> IVEOther Refl
    I.ECoerceSize _ _ -> IVEOther Refl
    I.ECloseCo _ _ -> IVEOther Refl
    I.ECon _ _ _ _ _ _ _ -> IVEOther Refl
    I.ECaseLit _ _ _ _ _ -> IVEOther Refl
    I.ECase q' _ _ _ -> IVECase (I.ImageTy (Is q') Refl)
    I.ECaseMatch _ _ _ _ -> IVEOther Refl
    I.ECaseR q' _ _ k' _ _ -> IVECaseR (I.ImageTy (Is q') Refl) (I.ImageCo (Is k') Refl)
    I.ELet _ _ _ _ -> IVEOther Refl
    I.EFix _ _ -> IVEOther Refl
    I.ELit _ -> IVEOther Refl
    I.ETy _ -> IVEOther Refl
    I.EAbsurd _ _ -> IVEOther Refl

invImageTApp :: I.ImageTy (I.Bounds d n) (TApp f a) -> Tuple2 (I.ImageTy (I.Bounds d n) f) (I.ImageTy (I.Bounds d n) a)
invImageTApp img = case viewImageTy img of
    IVApp f' a' -> (f', a')
    IVOther eq -> case eq of {}

invImageTArrCod :: I.ImageTy (I.Bounds d n) (TArr tm mf mp h1 h2 a b) -> I.ImageTy (I.Bounds d n) b
invImageTArrCod img = case viewImageTy img of
    IVArr b' -> b'
    IVOther eq -> case eq of {}

invImageTPiBody :: I.ImageTy (I.Bounds d n) (TPi tm vis mp a b) -> I.ImageTy (I.Bounds (Succ d) (Succ n)) b
invImageTPiBody img = case viewImageTy img of
    IVPi b' -> b'
    IVOther eq -> case eq of {}

invImageTAllBody :: I.ImageTy (I.Bounds d n) (TAll tm mf k b) -> I.ImageTy (I.Bounds (Succ d) (Succ n)) b
invImageTAllBody img = case viewImageTy img of
    IVAll b' -> b'
    IVOther eq -> case eq of {}

invImageTExists :: I.ImageTy (I.Bounds d n) (TExists flag k b) -> Tuple2 (I.ImageK (I.Bounds d n) k) (I.ImageTy (I.Bounds (Succ d) (Succ n)) b)
invImageTExists img = case viewImageTy img of
    IVExists k' b' -> (k', b')
    IVOther eq -> case eq of {}

invImageTCoArrBody :: I.ImageTy (I.Bounds d n) (TCoArr k1 k2 t1 t2 b) -> I.ImageTy (I.Bounds (Succ d) (Succ n)) b
invImageTCoArrBody img = case viewImageTy img of
    IVCoArr b' -> b'
    IVOther eq -> case eq of {}

invImageTCoArrRBody :: I.ImageTy (I.Bounds d n) (TCoArrR t1 t2 b) -> I.ImageTy (I.Bounds (Succ d) (Succ n)) b
invImageTCoArrRBody img = case viewImageTy img of
    IVCoArrR b' -> b'
    IVOther eq -> case eq of {}

invImageTSizeArrCod :: I.ImageTy (I.Bounds d n) (TSizeArr p r) -> I.ImageTy (I.Bounds d n) r
invImageTSizeArrCod img = case viewImageTy img of
    IVSizeArr r' -> r'
    IVOther eq -> case eq of {}

invImageTDelayedFn :: I.ImageTy (I.Bounds d n) (TDelayed sort mf i f) -> I.ImageTy (I.Bounds d n) f
invImageTDelayedFn img = case viewImageTy img of
    IVDelayed f' -> f'
    IVOther eq -> case eq of {}

invImageTProArgs :: I.ImageTy (I.Bounds d n) (TPro d0 i ts fs) -> I.ImageTys (I.Bounds d n) ts
invImageTProArgs img = case viewImageTy img of
    IVPro ts' -> ts'
    IVOther eq -> case eq of {}

invImageTCast :: I.ImageTy (I.Bounds d n) (TCast h kco) -> Tuple2 (I.ImageTy (I.Bounds d n) h) (I.ImageKCo (I.Bounds d n) kco)
invImageTCast img = case viewImageTy img of
    IVCast h' kco' -> (h', kco')
    IVOther eq -> case eq of {}

invImageEAppHead :: I.ImageE (I.Bounds d n) (EApp f a) -> I.ImageE (I.Bounds d n) f
invImageEAppHead img = case viewImageE img of
    IVEApp f' -> f'
    IVEOther eq -> case eq of {}

invImageECaseMult :: I.ImageE (I.Bounds d n) (ECase q sc r alts) -> I.ImageTy (I.Bounds d n) q
invImageECaseMult img = case viewImageE img of
    IVECase q' -> q'
    IVEOther eq -> case eq of {}

invImageECaseRParts :: I.ImageE (I.Bounds d n) (ECaseR q i sc k r alts) -> Tuple2 (I.ImageTy (I.Bounds d n) q) (I.ImageCo (I.Bounds d n) k)
invImageECaseRParts img = case viewImageE img of
    IVECaseR q' k' -> (q', k')
    IVEOther eq -> case eq of {}

invImageEPackWitness :: I.ImageE (I.Bounds d n) (EPack schema w e) -> I.ImageTy (I.Bounds d n) w
invImageEPackWitness img = case viewImageE img of
    IVEPack _ w' _ -> w'
    IVEOther eq -> case eq of {}

invImageTysCons :: I.ImageTys s (t : ts) -> Tuple2 (I.ImageTy s t) (I.ImageTys s ts)
invImageTysCons (I.ImageTys (Is vs) eq) = go vs eq
  where
    go :: foreach (xs :: List (I.Ty s)) -> I.forgetTys xs :~: t : ts -> Tuple2 (I.ImageTy s t) (I.ImageTys s ts)
    go [] eq0 = case eq0 of {}
    go (v : rest) Refl = (I.ImageTy (Is v) Refl, I.ImageTys (Is rest) Refl)

data CastPackParts s f k1 b1 w e co where
    CastPackParts ::
        I.ImageK s k1 ->
        I.ImageTy s w ->
        I.ImageE s (EPack (TExists f k1 b1) w e) ->
        I.ImageRCo s co ->
        CastPackParts s f k1 b1 w e co

invImageECastRPack :: I.ImageE (I.Bounds d n) (ECastR (EPack (TExists f k1 b1) w e) co) -> CastPackParts (I.Bounds d n) f k1 b1 w e co
invImageECastRPack img = case viewImageE img of
    IVECastR pkgImg coImg -> case viewImageE pkgImg of
        IVEPack scImg wImg _ -> case invImageTExists scImg of
            (k1Img, _) -> CastPackParts k1Img wImg pkgImg coImg
        IVEOther eq -> case eq of {}
    IVEOther eq -> case eq of {}

-- | Peel 'applyArgs' off a scoped expression image along a known list of type arguments.
applyArgsHeadImage ::
    forall {d :: Nat} {n :: Nat}.
    foreach (f :: Expr) (ts :: List Ty) ->
    I.ImageE (I.Bounds d n) (applyArgs f (unreflects ts)) ->
    I.ImageE (I.Bounds d n) f
applyArgsHeadImage _ [] img = img
applyArgsHeadImage f (t : ts) img = invImageEAppHead (applyArgsHeadImage (EApp f (unreflect t)) ts img)

-- | Peel a curried 'applyTyArgs' spine off a scoped type image into its argument list.
applyTyArgsExtract ::
    forall {d :: Nat} {n :: Nat}.
    foreach (f :: Ty) (ts :: List Ty) ->
    I.ImageTy (I.Bounds d n) (applyTyArgs f ts) ->
    Tuple2 (I.ImageTy (I.Bounds d n) f) (I.ImageTys (I.Bounds d n) ts)
applyTyArgsExtract _ [] img = (img, I.ImageTys (Is []) Refl)
applyTyArgsExtract f (t : ts) img = case applyTyArgsExtract (TApp f t) ts img of
    (appImg, I.ImageTys (Is rest') Refl) -> case invImageTApp appImg of
        (fImg, I.ImageTy (Is a') Refl) -> (fImg, I.ImageTys (Is (a' : rest')) Refl)

-- | Split a scoped type list along @appendTys pre (mid : post)@.
splitAppendImageTys ::
    forall {s :: I.Scope}.
    foreach (pre :: List Ty) (mid :: Ty) (post :: List Ty) ->
    I.ImageTys s (appendTys pre (mid : post)) ->
    Tuple2 (I.ImageTys s pre) (I.ImageTys s post)
splitAppendImageTys [] _ _ img = case invImageTysCons img of
    (_, postImg) -> (I.ImageTys (Is []) Refl, postImg)
splitAppendImageTys (_ : pre) mid post img = case invImageTysCons img of
    (I.ImageTy (Is v) Refl, restImg) -> case splitAppendImageTys pre mid post restImg of
        (I.ImageTys (Is pre') Refl, postImg) -> (I.ImageTys (Is (v : pre')) Refl, postImg)

-- | Extract the left and right type-argument lists of 'RCoArgs'.
rcoArgsEnds :: foreach (sig :: Sig) (g :: List Entry) (rargs :: List RArg) -> RCoArgs sig g rargs rs ts1 ts2 -> Is2 ts1 ts2
rcoArgsEnds _ _ [] RCoArgsNil = Is2 [] []
rcoArgsEnds sig g (RANom co : rargs) (RCoArgsNom d rest) = case coEnds sig g co d of
    Is2 t1 t2 -> case rcoArgsEnds sig g rargs rest of
        Is2 ts1 ts2 -> Is2 (t1 : ts1) (t2 : ts2)
rcoArgsEnds sig g (RARep rco : rargs) (RCoArgsRep d rest) = case rcoEnds sig g rco d of
    Is2 t1 t2 -> case rcoArgsEnds sig g rargs rest of
        Is2 ts1 ts2 -> Is2 (t1 : ts1) (t2 : ts2)
rcoArgsEnds sig g (RAPhant t1 t2 : rargs) (RCoArgsPhant rest) = case rcoArgsEnds sig g rargs rest of
    Is2 ts1 ts2 -> Is2 (t1 : ts1) (t2 : ts2)

--------------------------------------------------------------------------------
-- Mutually recursive raw scoping workers (strictly decreasing on derivations)
--------------------------------------------------------------------------------

wfKindRawScopedWith ::
    foreach (sig :: Sig) (g :: List Entry) (k :: Kind) ->
    WfCtxRawScoped g ->
    WfKind sig g k ->
    I.ImageK (I.Bounds (lenCtx g) (lenCtx g)) k
wfKindRawScopedWith sig g (KTy KClassSort (TTypeHead s r)) wgc (WfKTypeHead hr) =
    case hasKindRawScopedWith sig g r wgc hr of
        I.ImageTy (Is r') Refl -> I.ImageK (Is (I.KTy I.IKClassSort (I.TTypeHead s r'))) Refl
wfKindRawScopedWith sig g (KTy (KClassVal (TTypeHead s r)) a) wgc (WfKTy hr ha) =
    case hasKindRawScopedWith sig g r wgc hr of
        I.ImageTy (Is r') Refl -> case hasKindRawScopedWith sig g a wgc ha of
            I.ImageTy (Is a') Refl -> I.ImageK (Is (I.KTy (I.IKClassVal (I.TTypeHead s r')) a')) Refl
wfKindRawScopedWith sig g (KFun m k1 k2) wgc (WfKFun hm wk1 wk2 _) =
    case hasKindRawScopedWith sig g m wgc hm of
        I.ImageTy (Is m') Refl -> case wfKindRawScopedWith sig g k1 wgc wk1 of
            k1Img@(I.ImageK (Is k1') Refl) -> case wfKindRawScopedWith sig (EType k1 : g) k2 (WCRExtend (WERType k1Img) wgc) wk2 of
                I.ImageK (Is k2') Refl -> I.ImageK (Is (I.KFun m' k1' k2')) Refl
wfKindRawScopedWith sig g (KCoFun t1 t2 k) wgc (WfKCoFun ht1 ht2 wk _) =
    case hasKindRawScopedWith sig g t1 wgc ht1 of
        t1Img@(I.ImageTy (Is t1') Refl) -> case hasKindRawScopedWith sig g t2 wgc ht2 of
            t2Img@(I.ImageTy (Is t2') Refl) -> case wfKindRawScopedWith sig (ECoer t1 t2 : g) k (WCRExtend (WERNom t1Img t2Img) wgc) wk of
                I.ImageK (Is k') Refl -> I.ImageK (Is (I.KCoFun t1' t2' k')) Refl

runtimeRawScopedWith ::
    foreach (sig :: Sig) (g :: List Entry) (t :: Ty) ->
    WfCtxRawScoped g ->
    RuntimeType sig g h t ->
    I.ImageTy (I.Bounds (lenCtx g) (lenCtx g)) t
runtimeRawScopedWith sig g t wgc (RuntimeType _ ka) = hasKindRawScopedWith sig g t wgc ka

runtimeHeadRawScopedWith ::
    foreach (sig :: Sig) (g :: List Entry) (t :: Ty) ->
    WfCtxRawScoped g ->
    RuntimeType sig g h t ->
    I.ImageTy (I.Bounds (lenCtx g) (lenCtx g)) h
runtimeHeadRawScopedWith sig g t wgc (RuntimeType kr ka) =
    case kindOfD sig g t ka of
        Is (KTy KClassSort (TTypeHead s r)) ->
            case hasKindRawScopedWith sig g r wgc kr of
                I.ImageTy (Is r') Refl -> I.ImageTy (Is (I.TTypeHead s r')) Refl

concreteRepRawScoped ::
    foreach (d :: Nat) (n :: Nat) (r0 :: Ty) ->
    IsConcreteRep r0 ->
    I.ImageTy (I.Bounds d n) r0
concreteRepRawScoped d n r0 cr = case cr of
    ICRBoxed cl -> case cl of
        ICLev -> case r0 of
            TRepBoxed (TLevVal lv) -> I.ImageTy (Is (I.TRepBoxed (I.TLevVal lv))) Refl
    ICRScalar -> case r0 of
        TRepScalar sr -> I.ImageTy (Is (I.TRepScalar sr)) Refl
    ICRTuple crs -> case r0 of
        TRepTuple rs -> case concreteRepsRawScoped d n rs crs of
            I.ImageTys (Is rs') Refl -> I.ImageTy (Is (I.TRepTuple rs')) Refl
    ICRSum crs -> case r0 of
        TRepSum rs -> case concreteRepsRawScoped d n rs crs of
            I.ImageTys (Is rs') Refl -> I.ImageTy (Is (I.TRepSum rs')) Refl

concreteRepsRawScoped ::
    foreach (d :: Nat) (n :: Nat) (rs0 :: List Ty) ->
    IsConcreteReps rs0 ->
    I.ImageTys (I.Bounds d n) rs0
concreteRepsRawScoped d n rs0 crs0 = case crs0 of
    ICRsNil -> case rs0 of
        [] -> I.ImageTys (Is []) Refl
    ICRsCons cr crs -> case rs0 of
        r : rs -> case concreteRepRawScoped d n r cr of
            I.ImageTy (Is r') Refl -> case concreteRepsRawScoped d n rs crs of
                I.ImageTys (Is rs') Refl -> I.ImageTys (Is (r' : rs')) Refl

krepTysRawScopedWith ::
    foreach (sig :: Sig) (g :: List Entry) (rs :: List Ty) ->
    WfCtxRawScoped g ->
    KRepTys sig g rs ->
    I.ImageTys (I.Bounds (lenCtx g) (lenCtx g)) rs
krepTysRawScopedWith _ _ [] _ KRepTysNil = I.ImageTys (Is []) Refl
krepTysRawScopedWith sig g (r : rs) wgc (KRepTysCons hr rest) =
    case hasKindRawScopedWith sig g r wgc hr of
        I.ImageTy (Is r') Refl -> case krepTysRawScopedWith sig g rs wgc rest of
            I.ImageTys (Is rs') Refl -> I.ImageTys (Is (r' : rs')) Refl

kutupleRepsRawScopedWith ::
    foreach (sig :: Sig) (g :: List Entry) (rs :: List Ty) ->
    WfCtxRawScoped g ->
    KUTupleTys sig g rs ts ->
    I.ImageTys (I.Bounds (lenCtx g) (lenCtx g)) rs
kutupleRepsRawScopedWith _ _ [] _ KUTupleTysNil = I.ImageTys (Is []) Refl
kutupleRepsRawScopedWith sig g (r : rs) wgc (KUTupleTysCons hr _ rest) =
    case hasKindRawScopedWith sig g r wgc hr of
        I.ImageTy (Is r') Refl -> case kutupleRepsRawScopedWith sig g rs wgc rest of
            I.ImageTys (Is rs') Refl -> I.ImageTys (Is (r' : rs')) Refl

kutupleTysRawScopedWith ::
    foreach (sig :: Sig) (g :: List Entry) (rs :: List Ty) (ts :: List Ty) ->
    WfCtxRawScoped g ->
    KUTupleTys sig g rs ts ->
    Tuple2 (I.ImageTys (I.Bounds (lenCtx g) (lenCtx g)) rs) (I.ImageTys (I.Bounds (lenCtx g) (lenCtx g)) ts)
kutupleTysRawScopedWith _ _ [] [] _ KUTupleTysNil = (I.ImageTys (Is []) Refl, I.ImageTys (Is []) Refl)
kutupleTysRawScopedWith sig g (r : rs) (t : ts) wgc (KUTupleTysCons hr ht rest) =
    case hasKindRawScopedWith sig g r wgc hr of
        I.ImageTy (Is r') Refl -> case hasKindRawScopedWith sig g t wgc ht of
            I.ImageTy (Is t') Refl -> case kutupleTysRawScopedWith sig g rs ts wgc rest of
                (I.ImageTys (Is rs') Refl, I.ImageTys (Is ts') Refl) ->
                    (I.ImageTys (Is (r' : rs')) Refl, I.ImageTys (Is (t' : ts')) Refl)

utupleExprsRawScopedWith ::
    foreach (sig :: Sig) (g :: List Entry) (rs :: List Ty) (ts :: List Ty) (es :: List Expr) ->
    WfCtxRawScoped g ->
    UTupleExprsOkM em sig g rs ts es ->
    Tuple2
        (Tuple2 (I.ImageTys (I.Bounds (lenCtx g) (lenCtx g)) rs) (I.ImageTys (I.Bounds (lenCtx g) (lenCtx g)) ts))
        (I.ImageEs (I.Bounds (lenCtx g) (lenCtx g)) es)
utupleExprsRawScopedWith _ _ [] [] [] _ UTupleNil =
    ((I.ImageTys (Is []) Refl, I.ImageTys (Is []) Refl), I.ImageEs (Is []) Refl)
utupleExprsRawScopedWith sig g (r : rs) (t : ts) (e : es) wgc (UTupleCons hr ht de rest) =
    case hasKindRawScopedWith sig g r wgc hr of
        I.ImageTy (Is r') Refl -> case hasKindRawScopedWith sig g t wgc ht of
            I.ImageTy (Is t') Refl -> case hasTypeRawScopedWith sig g e wgc de of
                HasTypeRawScoped (I.ImageE (Is e') Refl) _ -> case utupleExprsRawScopedWith sig g rs ts es wgc rest of
                    ((I.ImageTys (Is rs') Refl, I.ImageTys (Is ts') Refl), I.ImageEs (Is es') Refl) ->
                        ((I.ImageTys (Is (r' : rs')) Refl, I.ImageTys (Is (t' : ts')) Refl), I.ImageEs (Is (e' : es')) Refl)

usumAltsRawScopedWith ::
    foreach (sig :: Sig) (g :: List Entry) (arms :: List Expr) ->
    WfCtxRawScoped g ->
    USumAltsOkM em sig g rs ts hr r arms ->
    I.ImageEs (I.Bounds (lenCtx g) (lenCtx g)) arms
usumAltsRawScopedWith _ _ [] _ USumAltsNil = I.ImageEs (Is []) Refl
usumAltsRawScopedWith sig g (arm : arms) wgc (USumAltsCons da rest) =
    case hasTypeRawScopedWith sig g arm wgc da of
        HasTypeRawScoped (I.ImageE (Is arm') Refl) _ -> case usumAltsRawScopedWith sig g arms wgc rest of
            I.ImageEs (Is arms') Refl -> I.ImageEs (Is (arm' : arms')) Refl

rcoListRawScopedWith ::
    foreach (sig :: Sig) (g :: List Entry) (rcs :: List RCo) ->
    WfCtxRawScoped g ->
    RCoList sig g rcs ts1 ts2 ->
    I.ImageRCos (I.Bounds (lenCtx g) (lenCtx g)) rcs
rcoListRawScopedWith _ _ [] _ RCoListNil = I.ImageRCos (Is []) Refl
rcoListRawScopedWith sig g (rc : rcs) wgc (RCoListCons dr rest) =
    case rcoRawScopedWith sig g rc wgc dr of
        I.ImageRCo (Is rc') Refl -> case rcoListRawScopedWith sig g rcs wgc rest of
            I.ImageRCos (Is rcs') Refl -> I.ImageRCos (Is (rc' : rcs')) Refl

kargsRawScopedWith ::
    foreach (sig :: Sig) (g :: List Entry) (ts :: List Ty) ->
    WfCtxRawScoped g ->
    KArgs sig g ts ks env ->
    I.ImageTys (I.Bounds (lenCtx g) (lenCtx g)) ts
kargsRawScopedWith _ _ [] _ KArgsNil = I.ImageTys (Is []) Refl
kargsRawScopedWith sig g (t : ts) wgc (KArgsCons ht rest) =
    case hasKindRawScopedWith sig g t wgc ht of
        I.ImageTy (Is t') Refl -> case kargsRawScopedWith sig g ts wgc rest of
            I.ImageTys (Is ts') Refl -> I.ImageTys (Is (t' : ts')) Refl

kfieldsRawScopedWith ::
    foreach (sig :: Sig) (g :: List Entry) (fs :: List Ty) ->
    WfCtxRawScoped g ->
    KFields sig g fs fts env ->
    I.ImageTys (I.Bounds (lenCtx g) (lenCtx g)) fs
kfieldsRawScopedWith _ _ [] _ KFieldsNil = I.ImageTys (Is []) Refl
kfieldsRawScopedWith sig g (f : fs) wgc (KFieldsCons _ hf rest) =
    case hasKindRawScopedWith sig g f wgc hf of
        I.ImageTy (Is f') Refl -> case kfieldsRawScopedWith sig g fs wgc rest of
            I.ImageTys (Is fs') Refl -> I.ImageTys (Is (f' : fs')) Refl

hasKindRawScopedWith ::
    foreach (sig :: Sig) (g :: List Entry) (t :: Ty) ->
    WfCtxRawScoped g ->
    HasKind sig g t k ->
    I.ImageTy (I.Bounds (lenCtx g) (lenCtx g)) t
hasKindRawScopedWith _ _ (TVar _) _ (KVarT l _) = case lookupEntryPos l of I.Position i -> I.ImageTy (Is (I.TVar i)) Refl
hasKindRawScopedWith _ _ (TVar _) _ (KVarTR l _) = case lookupEntryPos l of I.Position i -> I.ImageTy (Is (I.TVar i)) Refl
hasKindRawScopedWith _ _ (TVar _) _ (KVarR l _) = case lookupEntryPos l of I.Position i -> I.ImageTy (Is (I.TVar i)) Refl
hasKindRawScopedWith _ _ (TVar _) _ (KVarO l _) = case lookupEntryPos l of I.Position i -> I.ImageTy (Is (I.TVar i)) Refl
hasKindRawScopedWith sig g (THidden pkg) wgc (KHidden _ dp) = case lenRelCtxRaw g of
    Refl -> case hasTypeRawScopedWith sig (relCtx g) pkg (relCtxRawScoped g wgc) dp of
        HasTypeRawScoped (I.ImageE (Is pkg') Refl) _ -> I.ImageTy (Is (I.THidden pkg')) Refl
hasKindRawScopedWith sig g (TFam f args) wgc (KFamily _ ka) = case kargsRawScopedWith sig g args wgc ka of
    I.ImageTys (Is args') Refl -> I.ImageTy (Is (I.TFam f args')) Refl
hasKindRawScopedWith sig g (TFam f args) wgc (KIdxFamily _ ka _) = case kargsRawScopedWith sig g args wgc ka of
    I.ImageTys (Is args') Refl -> I.ImageTy (Is (I.TFam f args')) Refl
hasKindRawScopedWith _ _ (TPrim p) _ KPrim = I.ImageTy (Is (I.TPrim p)) Refl
hasKindRawScopedWith sig g (TSolo f) wgc (KSolo hf) = case hasKindRawScopedWith sig g f wgc hf of
    I.ImageTy (Is f') Refl -> I.ImageTy (Is (I.TSolo f')) Refl
hasKindRawScopedWith sig g (TTypeHead s r) wgc (KTypeHead hr) = case hasKindRawScopedWith sig g r wgc hr of
    I.ImageTy (Is r') Refl -> I.ImageTy (Is (I.TTypeHead s r')) Refl
hasKindRawScopedWith _ _ TLevity _ KLevity = I.ImageTy (Is I.TLevity) Refl
hasKindRawScopedWith _ _ (TLevVal l) _ KLevVal = I.ImageTy (Is (I.TLevVal l)) Refl
hasKindRawScopedWith _ _ TRuntimeRep _ KRuntimeRep = I.ImageTy (Is I.TRuntimeRep) Refl
hasKindRawScopedWith sig g (TRepBoxed l) wgc (KRepBoxed hl) = case hasKindRawScopedWith sig g l wgc hl of
    I.ImageTy (Is l') Refl -> I.ImageTy (Is (I.TRepBoxed l')) Refl
hasKindRawScopedWith _ _ (TRepScalar sr) _ KRepScalar = I.ImageTy (Is (I.TRepScalar sr)) Refl
hasKindRawScopedWith sig g (TRepTuple rs) wgc (KRepTuple krs) = case krepTysRawScopedWith sig g rs wgc krs of
    I.ImageTys (Is rs') Refl -> I.ImageTy (Is (I.TRepTuple rs')) Refl
hasKindRawScopedWith sig g (TRepSum rs) wgc (KRepSum krs) = case krepTysRawScopedWith sig g rs wgc krs of
    I.ImageTys (Is rs') Refl -> I.ImageTy (Is (I.TRepSum rs')) Refl
hasKindRawScopedWith sig g (TStatePrim s) wgc (KStatePrim hs) = case hasKindRawScopedWith sig g s wgc hs of
    I.ImageTy (Is s') Refl -> I.ImageTy (Is (I.TStatePrim s')) Refl
hasKindRawScopedWith sig g (TUnboxedTuple rs ts) wgc (KUTuple kts) = case kutupleTysRawScopedWith sig g rs ts wgc kts of
    (I.ImageTys (Is rs') Refl, I.ImageTys (Is ts') Refl) -> I.ImageTy (Is (I.TUnboxedTuple rs' ts')) Refl
hasKindRawScopedWith sig g (TUnboxedSum rs ts) wgc (KUSum kts) = case kutupleTysRawScopedWith sig g rs ts wgc kts of
    (I.ImageTys (Is rs') Refl, I.ImageTys (Is ts') Refl) -> I.ImageTy (Is (I.TUnboxedSum rs' ts')) Refl
hasKindRawScopedWith _ _ TMatchability _ KMatchability = I.ImageTy (Is I.TMatchability) Refl
hasKindRawScopedWith _ _ TMultiplicity _ KMultiplicity = I.ImageTy (Is I.TMultiplicity) Refl
hasKindRawScopedWith _ _ TMultOne _ KMultOne = I.ImageTy (Is I.TMultOne) Refl
hasKindRawScopedWith _ _ TMultMany _ KMultMany = I.ImageTy (Is I.TMultMany) Refl
hasKindRawScopedWith sig g (TMultMul p q) wgc (KMultMul hp hq) =
    case hasKindRawScopedWith sig g p wgc hp of
        I.ImageTy (Is p') Refl -> case hasKindRawScopedWith sig g q wgc hq of
            I.ImageTy (Is q') Refl -> I.ImageTy (Is (I.TMultMul p' q')) Refl
hasKindRawScopedWith _ _ TSize _ KSize = I.ImageTy (Is I.TSize) Refl
hasKindRawScopedWith _ _ TExtSize _ KExtSize = I.ImageTy (Is I.TExtSize) Refl
hasKindRawScopedWith _ _ TSize0 _ KSize0 = I.ImageTy (Is I.TSize0) Refl
hasKindRawScopedWith sig g (TSizeUp i) wgc (KSizeUp hi) = case hasKindRawScopedWith sig g i wgc hi of
    I.ImageTy (Is i') Refl -> I.ImageTy (Is (I.TSizeUp i')) Refl
hasKindRawScopedWith sig g (TSizeMax i j) wgc (KSizeMax hi hj) =
    case hasKindRawScopedWith sig g i wgc hi of
        I.ImageTy (Is i') Refl -> case hasKindRawScopedWith sig g j wgc hj of
            I.ImageTy (Is j') Refl -> I.ImageTy (Is (I.TSizeMax i' j')) Refl
hasKindRawScopedWith sig g (TSizeFin i) wgc (KSizeFin hi) = case hasKindRawScopedWith sig g i wgc hi of
    I.ImageTy (Is i') Refl -> I.ImageTy (Is (I.TSizeFin i')) Refl
hasKindRawScopedWith _ _ TSizeInfty _ KSizeInfty = I.ImageTy (Is I.TSizeInfty) Refl
hasKindRawScopedWith sig g (TSizeLt s i j) wgc (KSizeLt hi hj) =
    case hasKindRawScopedWith sig g i wgc hi of
        I.ImageTy (Is i') Refl -> case hasKindRawScopedWith sig g j wgc hj of
            I.ImageTy (Is j') Refl -> I.ImageTy (Is (I.TSizeLt s i' j')) Refl
hasKindRawScopedWith sig g (TSizeLe s i j) wgc (KSizeLe hi hj) =
    case hasKindRawScopedWith sig g i wgc hi of
        I.ImageTy (Is i') Refl -> case hasKindRawScopedWith sig g j wgc hj of
            I.ImageTy (Is j') Refl -> I.ImageTy (Is (I.TSizeLe s i' j')) Refl
hasKindRawScopedWith sig g (TSizeSub a b) wgc (KSizeSub ha hb) =
    case hasKindRawScopedWith sig g a wgc ha of
        I.ImageTy (Is a') Refl -> case hasKindRawScopedWith sig g b wgc hb of
            I.ImageTy (Is b') Refl -> I.ImageTy (Is (I.TSizeSub a' b')) Refl
hasKindRawScopedWith sig g (TDelayed s mf i f) wgc (KDelayed hmf hi hf) =
    case hasKindRawScopedWith sig g mf wgc hmf of
        I.ImageTy (Is mf') Refl -> case hasKindRawScopedWith sig g i wgc hi of
            I.ImageTy (Is i') Refl -> case hasKindRawScopedWith sig g f wgc hf of
                I.ImageTy (Is f') Refl -> I.ImageTy (Is (I.TDelayed s mf' i' f')) Refl
hasKindRawScopedWith sig g (TSizeArr p b) wgc (KSizeArr hp hb) =
    case hasKindRawScopedWith sig g p wgc hp of
        I.ImageTy (Is p') Refl -> case hasKindRawScopedWith sig g b wgc hb of
            I.ImageTy (Is b') Refl -> I.ImageTy (Is (I.TSizeArr p' b')) Refl
hasKindRawScopedWith sig g (TArr tm mf mp (TTypeHead s1 r1) (TTypeHead s2 r2) a b) wgc (KArr hmf hmp hr1 hr2 ha hb) =
    case hasKindRawScopedWith sig g mf wgc hmf of
        I.ImageTy (Is mf') Refl -> case hasKindRawScopedWith sig g mp wgc hmp of
            I.ImageTy (Is mp') Refl -> case hasKindRawScopedWith sig g r1 wgc hr1 of
                I.ImageTy (Is r1') Refl -> case hasKindRawScopedWith sig g r2 wgc hr2 of
                    I.ImageTy (Is r2') Refl -> case hasKindRawScopedWith sig g a wgc ha of
                        I.ImageTy (Is a') Refl -> case hasKindRawScopedWith sig g b wgc hb of
                            I.ImageTy (Is b') Refl -> I.ImageTy (Is (I.TArr tm mf' mp' (I.TTypeHead s1 r1') (I.TTypeHead s2 r2') a' b')) Refl
hasKindRawScopedWith sig g (TAll tm mf k b) wgc (KAll hmf wk hb) =
    case hasKindRawScopedWith sig g mf wgc hmf of
        I.ImageTy (Is mf') Refl -> case wfKindRawScopedWith sig g k wgc wk of
            kImg@(I.ImageK (Is k') Refl) -> case hasKindRawScopedWith sig (EType k : g) b (WCRExtend (WERType kImg) wgc) hb of
                I.ImageTy (Is b') Refl -> I.ImageTy (Is (I.TAll tm mf' k' b')) Refl
hasKindRawScopedWith sig g (TExists flag k b) wgc (KExists wk hb) =
    case wfKindRawScopedWith sig g k wgc wk of
        kImg@(I.ImageK (Is k') Refl) -> case hasKindRawScopedWith sig (EType k : g) b (WCRExtend (WERType kImg) wgc) hb of
            I.ImageTy (Is b') Refl -> I.ImageTy (Is (I.TExists flag k' b')) Refl
hasKindRawScopedWith sig g (TPi tm vis mp a b) wgc (KPi _ hmp ha hb) =
    case hasKindRawScopedWith sig g mp wgc hmp of
        I.ImageTy (Is mp') Refl -> case hasKindRawScopedWith sig g a wgc ha of
            aImg@(I.ImageTy (Is a') Refl) -> case hasKindRawScopedWith sig (ERet a : g) b (WCRExtend (WERRet aImg) wgc) hb of
                I.ImageTy (Is b') Refl -> I.ImageTy (Is (I.TPi tm vis mp' a' b')) Refl
hasKindRawScopedWith sig g (TCoArr k1 k2 t1 t2 b) wgc (KCoArr wrk1 wrk2 ht1 ht2 hb) =
    case wfResultKindRawScoped sig g k1 wgc wrk1 of
        I.ImageK (Is k1') Refl -> case wfResultKindRawScoped sig g k2 wgc wrk2 of
            I.ImageK (Is k2') Refl -> case hasKindRawScopedWith sig g t1 wgc ht1 of
                t1Img@(I.ImageTy (Is t1') Refl) -> case hasKindRawScopedWith sig g t2 wgc ht2 of
                    t2Img@(I.ImageTy (Is t2') Refl) -> case hasKindRawScopedWith sig (ECoer t1 t2 : g) b (WCRExtend (WERNom t1Img t2Img) wgc) hb of
                        I.ImageTy (Is b') Refl -> I.ImageTy (Is (I.TCoArr k1' k2' t1' t2' b')) Refl
hasKindRawScopedWith sig g (TCoArrR t1 t2 b) wgc (KCoArrR ht1 ht2 hb) =
    case hasKindRawScopedWith sig g t1 wgc ht1 of
        t1Img@(I.ImageTy (Is t1') Refl) -> case hasKindRawScopedWith sig g t2 wgc ht2 of
            t2Img@(I.ImageTy (Is t2') Refl) -> case hasKindRawScopedWith sig (ECoerR t1 t2 : g) b (WCRExtend (WERRep t1Img t2Img) wgc) hb of
                I.ImageTy (Is b') Refl -> I.ImageTy (Is (I.TCoArrR t1' t2' b')) Refl
hasKindRawScopedWith _ _ (TCon d) _ (KCon _) = I.ImageTy (Is (I.TCon d)) Refl
hasKindRawScopedWith sig g (TApp f a) wgc (KApp hf ha _) =
    case hasKindRawScopedWith sig g f wgc hf of
        I.ImageTy (Is f') Refl -> case hasKindRawScopedWith sig g a wgc ha of
            I.ImageTy (Is a') Refl -> I.ImageTy (Is (I.TApp f' a')) Refl
hasKindRawScopedWith sig g (TCApp f co) wgc (KCApp hf dco _) =
    case hasKindRawScopedWith sig g f wgc hf of
        I.ImageTy (Is f') Refl -> case lenRelCtxRaw g of
            Refl -> case coRawScopedWith sig (relCtx g) co (relCtxRawScoped g wgc) dco of
                I.ImageCo (Is co') Refl -> I.ImageTy (Is (I.TCApp f' co')) Refl
hasKindRawScopedWith sig g (TCast t kco) wgc (KCast _ ht dkco) =
    case hasKindRawScopedWith sig g t wgc ht of
        I.ImageTy (Is t') Refl -> case kcoRawScopedWith sig g kco wgc dkco of
            I.ImageKCo (Is kco') Refl -> I.ImageTy (Is (I.TCast t' kco')) Refl
hasKindRawScopedWith sig g (TPro d i ts fs) wgc (KPro _ kts _ _ kfs) =
    case kargsRawScopedWith sig g ts wgc kts of
        I.ImageTys (Is ts') Refl -> case kfieldsRawScopedWith sig g fs wgc kfs of
            I.ImageTys (Is fs') Refl -> I.ImageTy (Is (I.TPro d i ts' fs')) Refl
hasKindRawScopedWith sig g (TTm e) wgc (KTm de _ _) = case lenRelCtxRaw g of
    Refl -> case hasTypeRawScopedWith sig (relCtx g) e (relCtxRawScoped g wgc) de of
        HasTypeRawScoped (I.ImageE (Is e') Refl) _ -> I.ImageTy (Is (I.TTm e')) Refl

kcoRawScopedWith ::
    foreach (sig :: Sig) (g :: List Entry) (kco :: KCo) ->
    WfCtxRawScoped g ->
    KCoHas sig g kco k1 k2 ->
    I.ImageKCo (I.Bounds (lenCtx g) (lenCtx g)) kco
kcoRawScopedWith sig g (KCoRefl k) wgc (KCRefl wk) = case wfKindRawScopedWith sig g k wgc wk of
    I.ImageK (Is k') Refl -> I.ImageKCo (Is (I.KCoRefl k')) Refl
kcoRawScopedWith sig g (KCoSym kc) wgc (KCSym d) = case kcoRawScopedWith sig g kc wgc d of
    I.ImageKCo (Is kc') Refl -> I.ImageKCo (Is (I.KCoSym kc')) Refl
kcoRawScopedWith sig g (KCoTrans kc1 kc2) wgc (KCTrans d1 d2) =
    case kcoRawScopedWith sig g kc1 wgc d1 of
        I.ImageKCo (Is kc1') Refl -> case kcoRawScopedWith sig g kc2 wgc d2 of
            I.ImageKCo (Is kc2') Refl -> I.ImageKCo (Is (I.KCoTrans kc1' kc2')) Refl
kcoRawScopedWith sig g (KCoTy co) wgc (KCTy _ _ d) = case coRawScopedWith sig g co wgc d of
    I.ImageCo (Is co') Refl -> I.ImageKCo (Is (I.KCoTy co')) Refl
kcoRawScopedWith sig g (KCoTy co) wgc (KCTySort _ _ d) = case coRawScopedWith sig g co wgc d of
    I.ImageCo (Is co') Refl -> I.ImageKCo (Is (I.KCoTy co')) Refl
kcoRawScopedWith sig g (KCoFunK cm kc1 kc2) wgc (KCFun _ dcm _ _ dkc1 wk1 _ _ _ _ _ dkc2) =
    case coRawScopedWith sig g cm wgc dcm of
        I.ImageCo (Is cm') Refl -> case kcoRawScopedWith sig g kc1 wgc dkc1 of
            I.ImageKCo (Is kc1') Refl -> case kcoEnds sig g kc1 dkc1 of
                Is2 k1a _ -> case wfKindRawScopedWith sig g k1a wgc wk1 of
                    k1Img -> case kcoRawScopedWith sig (EType k1a : g) kc2 (WCRExtend (WERType k1Img) wgc) dkc2 of
                        I.ImageKCo (Is kc2') Refl -> I.ImageKCo (Is (I.KCoFunK cm' kc1' kc2')) Refl
kcoRawScopedWith sig g (KCoCoFun e1 e2 kc) wgc (KCCoFun ht1 hs1 _ _ _ _ _ _ de1 de2 dkc _) =
    case coRawScopedWith sig g e1 wgc de1 of
        I.ImageCo (Is e1') Refl -> case coRawScopedWith sig g e2 wgc de2 of
            I.ImageCo (Is e2') Refl -> case coEnds sig g e1 de1 of
                Is2 t1 _ -> case coEnds sig g e2 de2 of
                    Is2 s1 _ -> case hasKindRawScopedWith sig g t1 wgc ht1 of
                        t1Img -> case hasKindRawScopedWith sig g s1 wgc hs1 of
                            s1Img -> case kcoRawScopedWith sig (ECoer t1 s1 : g) kc (WCRExtend (WERNom t1Img s1Img) wgc) dkc of
                                I.ImageKCo (Is kc') Refl -> I.ImageKCo (Is (I.KCoCoFun e1' e2' kc')) Refl
kcoRawScopedWith sig g (KCoAllDom rco) wgc (KCAllDom d) = case rcoRawScopedWith sig g rco wgc d of
    I.ImageRCo (Is rco') Refl -> I.ImageKCo (Is (I.KCoAllDom rco')) Refl
kcoRawScopedWith sig g (KCoKind co) wgc (KCKind _ _ _ _ d) = case coRawScopedWith sig g co wgc d of
    I.ImageCo (Is co') Refl -> I.ImageKCo (Is (I.KCoKind co')) Refl

coArgsRawScopedWith ::
    foreach (sig :: Sig) (g :: List Entry) (cos :: List Co) ->
    WfCtxRawScoped g ->
    CoArgs sig g cos ts1 ts2 ->
    I.ImageCos (I.Bounds (lenCtx g) (lenCtx g)) cos
coArgsRawScopedWith _ _ [] _ CoArgsNil = I.ImageCos (Is []) Refl
coArgsRawScopedWith sig g (c : cs) wgc (CoArgsCons dc rest) =
    case coRawScopedWith sig g c wgc dc of
        I.ImageCo (Is c') Refl -> case coArgsRawScopedWith sig g cs wgc rest of
            I.ImageCos (Is cs') Refl -> I.ImageCos (Is (c' : cs')) Refl

coRawScopedWith ::
    foreach (sig :: Sig) (g :: List Entry) (co :: Co) ->
    WfCtxRawScoped g ->
    CoHas sig g co t1 t2 ->
    I.ImageCo (I.Bounds (lenCtx g) (lenCtx g)) co
coRawScopedWith sig g (CoKindDom kco) wgc (CKindDomSort dkco) =
    case kcoRawScopedWith sig g kco wgc dkco of
        I.ImageKCo (Is kco') Refl -> I.ImageCo (Is (I.CoKindDom kco')) Refl
coRawScopedWith sig g (CoRefl t) wgc (CRefl ht) = case hasKindRawScopedWith sig g t wgc ht of
    I.ImageTy (Is t') Refl -> I.ImageCo (Is (I.CoRefl t')) Refl
coRawScopedWith sig g (CoSym c) wgc (CSym d) = case coRawScopedWith sig g c wgc d of
    I.ImageCo (Is c') Refl -> I.ImageCo (Is (I.CoSym c')) Refl
coRawScopedWith sig g (CoTrans c1 c2) wgc (CTrans d1 d2) =
    case coRawScopedWith sig g c1 wgc d1 of
        I.ImageCo (Is c1') Refl -> case coRawScopedWith sig g c2 wgc d2 of
            I.ImageCo (Is c2') Refl -> I.ImageCo (Is (I.CoTrans c1' c2')) Refl
coRawScopedWith _ _ (CoVar _) _ (CVar l) = case lookupEntryPos l of I.Position i -> I.ImageCo (Is (I.CoVar i)) Refl
coRawScopedWith sig g (CoFamily f i ts _) wgc (CFamily ld li ka _) =
    case lookupVal sig ld of
        Is (MkFamilyDecl _ mode rules) -> case lookupVal (executableRules mode rules) li of
            Is (MkFamilyRule _ ps _) -> case kargsRawScopedWith sig g ts wgc ka of
                I.ImageTys (Is ts') Refl -> case P.reverseArguments ts' of
                    I.ImageTys (Is revTs') Refl -> case P.instantiateTys Zero P.Root revTs' (patternArgs Zero ps) of
                        I.ImageTys (Is as') Refl -> I.ImageCo (Is (I.CoFamily f i ts' as')) Refl
coRawScopedWith sig g (CoFamilyCong f cs) wgc (CFamilyCong _ dcs _ _) =
    case coArgsRawScopedWith sig g cs wgc dcs of
        I.ImageCos (Is cs') Refl -> I.ImageCo (Is (I.CoFamilyCong f cs')) Refl
coRawScopedWith sig g (CoFamily f i ts _) wgc (CFamilyIdx ld li ka _) =
    case lookupVal sig ld of
        Is (MkIdxFamilyDecl _ _ mode rules) -> case lookupVal (executableRules mode rules) li of
            Is (MkFamilyRule _ ps _) -> case kargsRawScopedWith sig g ts wgc ka of
                I.ImageTys (Is ts') Refl -> case P.reverseArguments ts' of
                    I.ImageTys (Is revTs') Refl -> case P.instantiateTys Zero P.Root revTs' (patternArgs Zero ps) of
                        I.ImageTys (Is as') Refl -> I.ImageCo (Is (I.CoFamily f i ts' as')) Refl
coRawScopedWith sig g (CoFamilyCong f cs) wgc (CFamilyIdxCong _ dcs _ _ _ _) =
    case coArgsRawScopedWith sig g cs wgc dcs of
        I.ImageCos (Is cs') Refl -> I.ImageCo (Is (I.CoFamilyCong f cs')) Refl
coRawScopedWith sig g (CoCon d kos) wgc (CCon dcs _ _) =
    case coArgsRawScopedWith sig g kos wgc dcs of
        I.ImageCos (Is kos') Refl -> I.ImageCo (Is (I.CoCon d kos')) Refl
coRawScopedWith sig g (CoApp c1 c2) wgc (CApp d1 d2 _ _) =
    case coRawScopedWith sig g c1 wgc d1 of
        I.ImageCo (Is c1') Refl -> case coRawScopedWith sig g c2 wgc d2 of
            I.ImageCo (Is c2') Refl -> I.ImageCo (Is (I.CoApp c1' c2')) Refl
coRawScopedWith sig g (CoAppE cf ca) wgc (CAppE df da _ _) =
    case coRawScopedWith sig g cf wgc df of
        I.ImageCo (Is cf') Refl -> case coRawScopedWith sig g ca wgc da of
            I.ImageCo (Is ca') Refl -> I.ImageCo (Is (I.CoAppE cf' ca')) Refl
coRawScopedWith sig g (CoCApp c0 c1 c2) wgc (CCApp d0 (KCApp _ dc1 _) (KCApp _ dc2 _)) =
    case coRawScopedWith sig g c0 wgc d0 of
        I.ImageCo (Is c0') Refl -> case lenRelCtxRaw g of
            Refl -> case coRawScopedWith sig (relCtx g) c1 (relCtxRawScoped g wgc) dc1 of
                I.ImageCo (Is c1') Refl -> case coRawScopedWith sig (relCtx g) c2 (relCtxRawScoped g wgc) dc2 of
                    I.ImageCo (Is c2') Refl -> I.ImageCo (Is (I.CoCApp c0' c1' c2')) Refl
coRawScopedWith sig g (CoAppL c) wgc (CAppL _ d) = case coRawScopedWith sig g c wgc d of
    I.ImageCo (Is c') Refl -> I.ImageCo (Is (I.CoAppL c')) Refl
coRawScopedWith sig g (CoAppR c) wgc (CAppR _ d) = case coRawScopedWith sig g c wgc d of
    I.ImageCo (Is c') Refl -> I.ImageCo (Is (I.CoAppR c')) Refl
coRawScopedWith sig g (CoPro d i ts kos) wgc (CPro dcs hp1 _) =
    case coArgsRawScopedWith sig g kos wgc dcs of
        I.ImageCos (Is kos') Refl -> case coEndsArgs sig g kos dcs of
            Is2 fs1 _ -> case invImageTProArgs (hasKindRawScopedWith sig g (TPro d i ts fs1) wgc hp1) of
                I.ImageTys (Is ts') Refl -> I.ImageCo (Is (I.CoPro d i ts' kos')) Refl
coRawScopedWith sig g (CoStep e e') wgc (CStep _ de' de) = case lenRelCtxRaw g of
    Refl -> case hasTypeRawScopedWith sig (relCtx g) e (relCtxRawScoped g wgc) de of
        HasTypeRawScoped (I.ImageE (Is eI) Refl) _ -> case hasTypeRawScopedWith sig (relCtx g) e' (relCtxRawScoped g wgc) de' of
            HasTypeRawScoped (I.ImageE (Is e'I) Refl) _ -> I.ImageCo (Is (I.CoStep eI e'I)) Refl
coRawScopedWith sig g (CoNth k c) wgc (CNthCon d _ _ _ _) = case coRawScopedWith sig g c wgc d of
    I.ImageCo (Is c') Refl -> I.ImageCo (Is (I.CoNth k c')) Refl
coRawScopedWith sig g (CoNth k c) wgc (CNthPro d _ _) = case coRawScopedWith sig g c wgc d of
    I.ImageCo (Is c') Refl -> I.ImageCo (Is (I.CoNth k c')) Refl
coRawScopedWith sig g (CoCaseR q i k1 k2 r s ks) wgc (CCaseR di dr ds dks de1 de2) =
    case coRawScopedWith sig g i wgc di of
        I.ImageCo (Is i') Refl -> case coRawScopedWith sig g r wgc dr of
            I.ImageCo (Is r') Refl -> case coRawScopedWith sig g s wgc ds of
                I.ImageCo (Is s') Refl -> case coArgsRawScopedWith sig g ks wgc dks of
                    I.ImageCos (Is ks') Refl -> case coEnds sig g i di of
                        Is2 i1 i2 -> case coEnds sig g r dr of
                            Is2 r1 r2 -> case coEnds sig g s ds of
                                Is2 s1 s2 -> case coEndsArgs sig g ks dks of
                                    Is2 as bs -> case lenRelCtxRaw g of
                                        Refl ->
                                            let wgcR = relCtxRawScoped g wgc
                                             in case hasTypeRawScopedWith sig (relCtx g) (ECaseR q i1 (unreflect s1) k1 r1 (unreflects as)) wgcR de1 of
                                                    HasTypeRawScoped e1Img _ -> case invImageECaseRParts e1Img of
                                                        (I.ImageTy (Is q') Refl, I.ImageCo (Is k1') Refl) ->
                                                            case hasTypeRawScopedWith sig (relCtx g) (ECaseR q i2 (unreflect s2) k2 r2 (unreflects bs)) wgcR de2 of
                                                                HasTypeRawScoped e2Img _ -> case invImageECaseRParts e2Img of
                                                                    (_, I.ImageCo (Is k2') Refl) -> I.ImageCo (Is (I.CoCaseR q' i' k1' k2' r' s' ks')) Refl
coRawScopedWith sig g (CoCase q r s ks) wgc (CCase dr ds dks de1 _) =
    case coRawScopedWith sig g r wgc dr of
        I.ImageCo (Is r') Refl -> case coRawScopedWith sig g s wgc ds of
            I.ImageCo (Is s') Refl -> case coArgsRawScopedWith sig g ks wgc dks of
                I.ImageCos (Is ks') Refl -> case coEnds sig g r dr of
                    Is2 r1 _ -> case coEnds sig g s ds of
                        Is2 s1 _ -> case coEndsArgs sig g ks dks of
                            Is2 as _ -> case lenRelCtxRaw g of
                                Refl -> case hasTypeRawScopedWith sig (relCtx g) (ECase q (unreflect s1) r1 (unreflects as)) (relCtxRawScoped g wgc) de1 of
                                    HasTypeRawScoped e1Img _ -> case invImageECaseMult e1Img of
                                        I.ImageTy (Is q') Refl -> I.ImageCo (Is (I.CoCase q' r' s' ks')) Refl
coRawScopedWith sig g (CoCall f kos) wgc (CCall dcs de1 _) =
    case coArgsRawScopedWith sig g kos wgc dcs of
        I.ImageCos (Is kos') Refl -> case coEndsArgs sig g kos dcs of
            Is2 ts1 _ -> case lenRelCtxRaw g of
                Refl -> case hasTypeRawScopedWith sig (relCtx g) (applyArgs f (unreflects ts1)) (relCtxRawScoped g wgc) de1 of
                    HasTypeRawScoped e1Img _ -> case applyArgsHeadImage f ts1 e1Img of
                        I.ImageE (Is f') Refl -> I.ImageCo (Is (I.CoCall f' kos')) Refl
coRawScopedWith sig g (CoMultMul c1 c2) wgc (CMultMul d1 d2 _ _ _ _) =
    case coRawScopedWith sig g c1 wgc d1 of
        I.ImageCo (Is c1') Refl -> case coRawScopedWith sig g c2 wgc d2 of
            I.ImageCo (Is c2') Refl -> I.ImageCo (Is (I.CoMultMul c1' c2')) Refl
coRawScopedWith sig g (CoSelMult c) wgc (CSelMult _ _ d) = case coRawScopedWith sig g c wgc d of
    I.ImageCo (Is c') Refl -> I.ImageCo (Is (I.CoSelMult c')) Refl
coRawScopedWith sig g (CoSelMultR r) wgc (CSelMultR _ _ d) = case rcoRawScopedWith sig g r wgc d of
    I.ImageRCo (Is r') Refl -> I.ImageCo (Is (I.CoSelMultR r')) Refl
coRawScopedWith sig g (CoArr tm mf cpi c1 c2) wgc (CArr hmf dcpi _ _ d1 _ _ d2 _ _) =
    case hasKindRawScopedWith sig g mf wgc hmf of
        I.ImageTy (Is mf') Refl -> case coRawScopedWith sig g cpi wgc dcpi of
            I.ImageCo (Is cpi') Refl -> case coRawScopedWith sig g c1 wgc d1 of
                I.ImageCo (Is c1') Refl -> case coRawScopedWith sig g c2 wgc d2 of
                    I.ImageCo (Is c2') Refl -> I.ImageCo (Is (I.CoArr tm mf' cpi' c1' c2')) Refl
coRawScopedWith sig g (CoAll tm mf k c) wgc (CAll hmf wk _ _ dc) =
    case hasKindRawScopedWith sig g mf wgc hmf of
        I.ImageTy (Is mf') Refl -> case wfKindRawScopedWith sig g k wgc wk of
            kImg@(I.ImageK (Is k') Refl) -> case coRawScopedWith sig (EType k : g) c (WCRExtend (WERType kImg) wgc) dc of
                I.ImageCo (Is c') Refl -> I.ImageCo (Is (I.CoAll tm mf' k' c')) Refl
coRawScopedWith sig g (CoAllD tm cm kco cb) wgc (CAllD _ dcm _ _ dkco wk1 _ _ _ dcb) =
    case coRawScopedWith sig g cm wgc dcm of
        I.ImageCo (Is cm') Refl -> case kcoRawScopedWith sig g kco wgc dkco of
            I.ImageKCo (Is kco') Refl -> case kcoEnds sig g kco dkco of
                Is2 k1 _ -> case wfKindRawScopedWith sig g k1 wgc wk1 of
                    k1Img -> case coRawScopedWith sig (EType k1 : g) cb (WCRExtend (WERType k1Img) wgc) dcb of
                        I.ImageCo (Is cb') Refl -> I.ImageCo (Is (I.CoAllD tm cm' kco' cb')) Refl
coRawScopedWith sig g (CoExists flag c) wgc (CExists d _ _) = case coRawScopedWith sig g c wgc d of
    I.ImageCo (Is c') Refl -> I.ImageCo (Is (I.CoExists flag c')) Refl
coRawScopedWith sig g (CoPi tm vl vr mp a c) wgc (CPi _ hmp ha _ _ dc) =
    case hasKindRawScopedWith sig g mp wgc hmp of
        I.ImageTy (Is mp') Refl -> case hasKindRawScopedWith sig g a wgc ha of
            aImg@(I.ImageTy (Is a') Refl) -> case coRawScopedWith sig (ERet a : g) c (WCRExtend (WERRet aImg) wgc) dc of
                I.ImageCo (Is c') Refl -> I.ImageCo (Is (I.CoPi tm vl vr mp' a' c')) Refl
coRawScopedWith sig g (CoPiD tm vl vr cpi c1 c2) wgc (CPiD _ dcpi _ _ dc1 ha1 _ _ _ dc2) =
    case coRawScopedWith sig g cpi wgc dcpi of
        I.ImageCo (Is cpi') Refl -> case coRawScopedWith sig g c1 wgc dc1 of
            I.ImageCo (Is c1') Refl -> case coEnds sig g c1 dc1 of
                Is2 a1 _ -> case hasKindRawScopedWith sig g a1 wgc ha1 of
                    a1Img -> case coRawScopedWith sig (ERet a1 : g) c2 (WCRExtend (WERRet a1Img) wgc) dc2 of
                        I.ImageCo (Is c2') Refl -> I.ImageCo (Is (I.CoPiD tm vl vr cpi' c1' c2')) Refl
coRawScopedWith sig g (CoCoArr e1 e2 b) wgc (CCoArr ht1 hs1 _ _ _ _ de1 de2 db _) =
    case coRawScopedWith sig g e1 wgc de1 of
        I.ImageCo (Is e1') Refl -> case coRawScopedWith sig g e2 wgc de2 of
            I.ImageCo (Is e2') Refl -> case coEnds sig g e1 de1 of
                Is2 t1 _ -> case coEnds sig g e2 de2 of
                    Is2 s1 _ -> case hasKindRawScopedWith sig g t1 wgc ht1 of
                        t1Img -> case hasKindRawScopedWith sig g s1 wgc hs1 of
                            s1Img -> case coRawScopedWith sig (ECoer t1 s1 : g) b (WCRExtend (WERNom t1Img s1Img) wgc) db of
                                I.ImageCo (Is b') Refl -> I.ImageCo (Is (I.CoCoArr e1' e2' b')) Refl
coRawScopedWith sig g (CoPiDom c) wgc (CPiDom d) = case coRawScopedWith sig g c wgc d of
    I.ImageCo (Is c') Refl -> I.ImageCo (Is (I.CoPiDom c')) Refl
coRawScopedWith sig g (CoDom c) wgc (CDom _ _ d) = case coRawScopedWith sig g c wgc d of
    I.ImageCo (Is c') Refl -> I.ImageCo (Is (I.CoDom c')) Refl
coRawScopedWith sig g (CoCod c) wgc (CCod d) = case coRawScopedWith sig g c wgc d of
    I.ImageCo (Is c') Refl -> I.ImageCo (Is (I.CoCod c')) Refl
coRawScopedWith sig g (CoInst c arg) wgc (CInst dc darg _ _) =
    case coRawScopedWith sig g c wgc dc of
        I.ImageCo (Is c') Refl -> case coRawScopedWith sig g arg wgc darg of
            I.ImageCo (Is arg') Refl -> I.ImageCo (Is (I.CoInst c' arg')) Refl
coRawScopedWith sig g (CoInstR c arg) wgc (CInstR dc darg _ _) =
    case coRawScopedWith sig g c wgc dc of
        I.ImageCo (Is c') Refl -> case coRawScopedWith sig g arg wgc darg of
            I.ImageCo (Is arg') Refl -> I.ImageCo (Is (I.CoInstR c' arg')) Refl
coRawScopedWith sig g (CoCoInst c c1 c2) wgc (CCoInst dc d1 d2) =
    case coRawScopedWith sig g c wgc dc of
        I.ImageCo (Is c') Refl -> case coRawScopedWith sig g c1 wgc d1 of
            I.ImageCo (Is c1') Refl -> case coRawScopedWith sig g c2 wgc d2 of
                I.ImageCo (Is c2') Refl -> I.ImageCo (Is (I.CoCoInst c' c1' c2')) Refl
coRawScopedWith sig g (CoGReflFun h kco) wgc (CGReflFun hcast) =
    case invImageTCast (hasKindRawScopedWith sig g (TCast h kco) wgc hcast) of
        (I.ImageTy (Is h') Refl, I.ImageKCo (Is kco') Refl) -> I.ImageCo (Is (I.CoGReflFun h' kco')) Refl
coRawScopedWith sig g (CoGRefl t c) wgc (CGRefl ht dc _) =
    case hasKindRawScopedWith sig g t wgc ht of
        I.ImageTy (Is t') Refl -> case coRawScopedWith sig g c wgc dc of
            I.ImageCo (Is c') Refl -> I.ImageCo (Is (I.CoGRefl t' c')) Refl
coRawScopedWith sig g (CoFieldR j k xs kos es rco) wgc (CFieldR drco _ _ _ _ _ _ _ slOk _ _) =
    case slotsRawScopedWith sig g xs kos es wgc slOk of
        SlotsRawScoped (I.ImageTys (Is xs') Refl) (I.ImageRArgs (Is kos') Refl) (I.ImageEs (Is es') Refl) ->
            case rcoRawScopedWith sig g rco wgc drco of
                I.ImageRCo (Is rco') Refl -> I.ImageCo (Is (I.CoFieldR j k xs' kos' es' rco')) Refl
coRawScopedWith sig g (CoCoArrL r) wgc (CCoArrL d) = case rcoRawScopedWith sig g r wgc d of
    I.ImageRCo (Is r') Refl -> I.ImageCo (Is (I.CoCoArrL r')) Refl
coRawScopedWith sig g (CoCoArrR r) wgc (CCoArrR d) = case rcoRawScopedWith sig g r wgc d of
    I.ImageRCo (Is r') Refl -> I.ImageCo (Is (I.CoCoArrR r')) Refl
coRawScopedWith sig g (CoKindDom kco) wgc (CKindDom d) = case kcoRawScopedWith sig g kco wgc d of
    I.ImageKCo (Is kco') Refl -> I.ImageCo (Is (I.CoKindDom kco')) Refl
coRawScopedWith sig g (CoLam tm mp ca cb) wgc (CLam hmp dca _ _ ha1 _ dcb _ _ _ _ _ _) =
    case hasKindRawScopedWith sig g mp wgc hmp of
        I.ImageTy (Is mp') Refl -> case coRawScopedWith sig g ca wgc dca of
            I.ImageCo (Is ca') Refl -> case coEnds sig g ca dca of
                Is2 a1 _ -> case hasKindRawScopedWith sig g a1 wgc ha1 of
                    a1Img -> case coRawScopedWith sig (ETerm a1 : g) cb (WCRExtend (WERTerm a1Img) wgc) dcb of
                        I.ImageCo (Is cb') Refl -> I.ImageCo (Is (I.CoLam tm mp' ca' cb')) Refl
coRawScopedWith sig g (CoLamR tm vl vr mp ca cb) wgc (CLamR _ hmp dca ha1 _ dcb _ _ _ _) =
    case hasKindRawScopedWith sig g mp wgc hmp of
        I.ImageTy (Is mp') Refl -> case coRawScopedWith sig g ca wgc dca of
            I.ImageCo (Is ca') Refl -> case coEnds sig g ca dca of
                Is2 a1 _ -> case hasKindRawScopedWith sig g a1 wgc ha1 of
                    a1Img -> case coRawScopedWith sig (ERet a1 : g) cb (WCRExtend (WERRet a1Img) wgc) dcb of
                        I.ImageCo (Is cb') Refl -> I.ImageCo (Is (I.CoLamR tm vl vr mp' ca' cb')) Refl
coRawScopedWith sig g (CoTLam tm kco cb) wgc (CTLam _ dkco wk1 _ dcb _ _ _ _) =
    case kcoRawScopedWith sig g kco wgc dkco of
        I.ImageKCo (Is kco') Refl -> case kcoEnds sig g kco dkco of
            Is2 k1 _ -> case wfKindRawScopedWith sig g k1 wgc wk1 of
                k1Img -> case coRawScopedWith sig (EType k1 : g) cb (WCRExtend (WERType k1Img) wgc) dcb of
                    I.ImageCo (Is cb') Refl -> I.ImageCo (Is (I.CoTLam tm kco' cb')) Refl
coRawScopedWith sig g (CoCoLam e1 e2 cb) wgc (CCoLam ht1 hs1 _ _ de1 de2 dcb _ _ _ _ _) =
    case coRawScopedWith sig g e1 wgc de1 of
        I.ImageCo (Is e1') Refl -> case coRawScopedWith sig g e2 wgc de2 of
            I.ImageCo (Is e2') Refl -> case coEnds sig g e1 de1 of
                Is2 t1 _ -> case coEnds sig g e2 de2 of
                    Is2 s1 _ -> case hasKindRawScopedWith sig g t1 wgc ht1 of
                        t1Img -> case hasKindRawScopedWith sig g s1 wgc hs1 of
                            s1Img -> case coRawScopedWith sig (ECoer t1 s1 : g) cb (WCRExtend (WERNom t1Img s1Img) wgc) dcb of
                                I.ImageCo (Is cb') Refl -> I.ImageCo (Is (I.CoCoLam e1' e2' cb')) Refl
coRawScopedWith sig g (CoFix ca cb) wgc (CFix dca ha1 _ dcb _ _) =
    case coRawScopedWith sig g ca wgc dca of
        I.ImageCo (Is ca') Refl -> case coEnds sig g ca dca of
            Is2 a1 _ -> case hasKindRawScopedWith sig g a1 wgc ha1 of
                a1Img -> case coRawScopedWith sig (ETerm a1 : g) cb (WCRExtend (WERTerm a1Img) wgc) dcb of
                    I.ImageCo (Is cb') Refl -> I.ImageCo (Is (I.CoFix ca' cb')) Refl
coRawScopedWith sig g (CoLet mp ca ce cb) wgc (CLet hmp dca ha1 _ dce _ _ dcb _ _ _ _ _ _) =
    case hasKindRawScopedWith sig g mp wgc hmp of
        I.ImageTy (Is mp') Refl -> case coRawScopedWith sig g ca wgc dca of
            I.ImageCo (Is ca') Refl -> case coRawScopedWith sig g ce wgc dce of
                I.ImageCo (Is ce') Refl -> case coEnds sig g ca dca of
                    Is2 a1 _ -> case hasKindRawScopedWith sig g a1 wgc ha1 of
                        a1Img -> case coRawScopedWith sig (ETerm a1 : g) cb (WCRExtend (WERTerm a1Img) wgc) dcb of
                            I.ImageCo (Is cb') Refl -> I.ImageCo (Is (I.CoLet mp' ca' ce' cb')) Refl
coRawScopedWith sig g (CoAbsurd dr c1 c2) wgc (CAbsurd ddr _ _ dc1 _ dc2 _) =
    case coRawScopedWith sig g dr wgc ddr of
        I.ImageCo (Is dr') Refl -> case lenRelCtxRaw g of
            Refl ->
                let wgcR = relCtxRawScoped g wgc
                 in case coRawScopedWith sig (relCtx g) c1 wgcR dc1 of
                        I.ImageCo (Is c1') Refl -> case coRawScopedWith sig (relCtx g) c2 wgcR dc2 of
                            I.ImageCo (Is c2') Refl -> I.ImageCo (Is (I.CoAbsurd dr' c1' c2')) Refl
coRawScopedWith sig g (CoSizeUp c) wgc (CSizeUp d _ _) = case coRawScopedWith sig g c wgc d of
    I.ImageCo (Is c') Refl -> I.ImageCo (Is (I.CoSizeUp c')) Refl
coRawScopedWith sig g (CoSizeUpDom c) wgc (CSizeUpDom d) = case coRawScopedWith sig g c wgc d of
    I.ImageCo (Is c') Refl -> I.ImageCo (Is (I.CoSizeUpDom c')) Refl
coRawScopedWith sig g (CoSizeMax c1 c2) wgc (CSizeMax d1 d2 _ _ _ _) =
    case coRawScopedWith sig g c1 wgc d1 of
        I.ImageCo (Is c1') Refl -> case coRawScopedWith sig g c2 wgc d2 of
            I.ImageCo (Is c2') Refl -> I.ImageCo (Is (I.CoSizeMax c1' c2')) Refl
coRawScopedWith sig g (CoSizeFin c) wgc (CSizeFin d _ _) = case coRawScopedWith sig g c wgc d of
    I.ImageCo (Is c') Refl -> I.ImageCo (Is (I.CoSizeFin c')) Refl
coRawScopedWith sig g (CoSizeFinDom c) wgc (CSizeFinDom d) = case coRawScopedWith sig g c wgc d of
    I.ImageCo (Is c') Refl -> I.ImageCo (Is (I.CoSizeFinDom c')) Refl
coRawScopedWith sig g (CoSizeLt s c1 c2) wgc (CSizeLt d1 d2 _ _ _ _) =
    case coRawScopedWith sig g c1 wgc d1 of
        I.ImageCo (Is c1') Refl -> case coRawScopedWith sig g c2 wgc d2 of
            I.ImageCo (Is c2') Refl -> I.ImageCo (Is (I.CoSizeLt s c1' c2')) Refl
coRawScopedWith sig g (CoSizeLe s c1 c2) wgc (CSizeLe d1 d2 _ _ _ _) =
    case coRawScopedWith sig g c1 wgc d1 of
        I.ImageCo (Is c1') Refl -> case coRawScopedWith sig g c2 wgc d2 of
            I.ImageCo (Is c2') Refl -> I.ImageCo (Is (I.CoSizeLe s c1' c2')) Refl
coRawScopedWith sig g (CoSizeOrdL c) wgc (CSizeOrdLtL d) = case coRawScopedWith sig g c wgc d of
    I.ImageCo (Is c') Refl -> I.ImageCo (Is (I.CoSizeOrdL c')) Refl
coRawScopedWith sig g (CoSizeOrdR c) wgc (CSizeOrdLtR d) = case coRawScopedWith sig g c wgc d of
    I.ImageCo (Is c') Refl -> I.ImageCo (Is (I.CoSizeOrdR c')) Refl
coRawScopedWith sig g (CoSizeOrdL c) wgc (CSizeOrdLeL d) = case coRawScopedWith sig g c wgc d of
    I.ImageCo (Is c') Refl -> I.ImageCo (Is (I.CoSizeOrdL c')) Refl
coRawScopedWith sig g (CoSizeOrdR c) wgc (CSizeOrdLeR d) = case coRawScopedWith sig g c wgc d of
    I.ImageCo (Is c') Refl -> I.ImageCo (Is (I.CoSizeOrdR c')) Refl
coRawScopedWith sig g (CoSizeSub c1 c2) wgc (CSizeSub d1 d2 _ _ _ _) =
    case coRawScopedWith sig g c1 wgc d1 of
        I.ImageCo (Is c1') Refl -> case coRawScopedWith sig g c2 wgc d2 of
            I.ImageCo (Is c2') Refl -> I.ImageCo (Is (I.CoSizeSub c1' c2')) Refl
coRawScopedWith sig g (CoSizeSubL c) wgc (CSizeSubL d) = case coRawScopedWith sig g c wgc d of
    I.ImageCo (Is c') Refl -> I.ImageCo (Is (I.CoSizeSubL c')) Refl
coRawScopedWith sig g (CoSizeSubR c) wgc (CSizeSubR d) = case coRawScopedWith sig g c wgc d of
    I.ImageCo (Is c') Refl -> I.ImageCo (Is (I.CoSizeSubR c')) Refl
coRawScopedWith sig g (CoDelayed s c1 c2) wgc (CDelayed d1 d2 _ _ _ _ _ _) =
    case coRawScopedWith sig g c1 wgc d1 of
        I.ImageCo (Is c1') Refl -> case coRawScopedWith sig g c2 wgc d2 of
            I.ImageCo (Is c2') Refl -> I.ImageCo (Is (I.CoDelayed s c1' c2')) Refl
coRawScopedWith sig g (CoDelayedSize r) wgc (CDelayedSize d) = case rcoRawScopedWith sig g r wgc d of
    I.ImageRCo (Is r') Refl -> I.ImageCo (Is (I.CoDelayedSize r')) Refl
coRawScopedWith sig g (CoDelayedFn r) wgc (CDelayedFn d) = case rcoRawScopedWith sig g r wgc d of
    I.ImageRCo (Is r') Refl -> I.ImageCo (Is (I.CoDelayedFn r')) Refl
coRawScopedWith sig g (CoSizeArr c1 c2) wgc (CSizeArr d1 d2 _ _ _ _) =
    case coRawScopedWith sig g c1 wgc d1 of
        I.ImageCo (Is c1') Refl -> case coRawScopedWith sig g c2 wgc d2 of
            I.ImageCo (Is c2') Refl -> I.ImageCo (Is (I.CoSizeArr c1' c2')) Refl
coRawScopedWith sig g (CoSizeArrDom r) wgc (CSizeArrDom d) = case rcoRawScopedWith sig g r wgc d of
    I.ImageRCo (Is r') Refl -> I.ImageCo (Is (I.CoSizeArrDom r')) Refl
coRawScopedWith sig g (CoSizeArrCod c) wgc (CSizeArrCod d) = case coRawScopedWith sig g c wgc d of
    I.ImageCo (Is c') Refl -> I.ImageCo (Is (I.CoSizeArrCod c')) Refl
coRawScopedWith sig g (CoTypeHead s c) wgc (CTypeHead d _ _) = case coRawScopedWith sig g c wgc d of
    I.ImageCo (Is c') Refl -> I.ImageCo (Is (I.CoTypeHead s c')) Refl
coRawScopedWith sig g (CoTypeHeadRep c) wgc (CTypeHeadRep d) = case coRawScopedWith sig g c wgc d of
    I.ImageCo (Is c') Refl -> I.ImageCo (Is (I.CoTypeHeadRep c')) Refl
coRawScopedWith sig g (CoRepBoxed c) wgc (CRepBoxed d _ _) = case coRawScopedWith sig g c wgc d of
    I.ImageCo (Is c') Refl -> I.ImageCo (Is (I.CoRepBoxed c')) Refl
coRawScopedWith sig g (CoRepBoxedLev c) wgc (CRepBoxedLev d) = case coRawScopedWith sig g c wgc d of
    I.ImageCo (Is c') Refl -> I.ImageCo (Is (I.CoRepBoxedLev c')) Refl
coRawScopedWith sig g (CoRepTuple cs) wgc (CRepTuple dcs _ _) = case coArgsRawScopedWith sig g cs wgc dcs of
    I.ImageCos (Is cs') Refl -> I.ImageCo (Is (I.CoRepTuple cs')) Refl
coRawScopedWith sig g (CoRepTupleNth i c) wgc (CRepTupleNth d _ _) = case coRawScopedWith sig g c wgc d of
    I.ImageCo (Is c') Refl -> I.ImageCo (Is (I.CoRepTupleNth i c')) Refl
coRawScopedWith sig g (CoRepSum cs) wgc (CRepSum dcs _ _) = case coArgsRawScopedWith sig g cs wgc dcs of
    I.ImageCos (Is cs') Refl -> I.ImageCo (Is (I.CoRepSum cs')) Refl
coRawScopedWith sig g (CoRepSumNth i c) wgc (CRepSumNth d _ _) = case coRawScopedWith sig g c wgc d of
    I.ImageCo (Is c') Refl -> I.ImageCo (Is (I.CoRepSumNth i c')) Refl
coRawScopedWith sig g (CoStatePrim c) wgc (CStatePrim d _ _) = case coRawScopedWith sig g c wgc d of
    I.ImageCo (Is c') Refl -> I.ImageCo (Is (I.CoStatePrim c')) Refl
coRawScopedWith sig g (CoStatePrimDom c) wgc (CStatePrimDom d) = case coRawScopedWith sig g c wgc d of
    I.ImageCo (Is c') Refl -> I.ImageCo (Is (I.CoStatePrimDom c')) Refl
coRawScopedWith sig g (CoUTuple cs1 cs2) wgc (CUTuple d1 d2 _ _) =
    case coArgsRawScopedWith sig g cs1 wgc d1 of
        I.ImageCos (Is cs1') Refl -> case coArgsRawScopedWith sig g cs2 wgc d2 of
            I.ImageCos (Is cs2') Refl -> I.ImageCo (Is (I.CoUTuple cs1' cs2')) Refl
coRawScopedWith sig g (CoUTupleRepNth i c) wgc (CUTupleRepNth d _ _) = case coRawScopedWith sig g c wgc d of
    I.ImageCo (Is c') Refl -> I.ImageCo (Is (I.CoUTupleRepNth i c')) Refl
coRawScopedWith sig g (CoUTupleElemNth i c) wgc (CUTupleElemNth d _ _) = case coRawScopedWith sig g c wgc d of
    I.ImageCo (Is c') Refl -> I.ImageCo (Is (I.CoUTupleElemNth i c')) Refl
coRawScopedWith sig g (CoUSum cs1 cs2) wgc (CUSum d1 d2 _ _) =
    case coArgsRawScopedWith sig g cs1 wgc d1 of
        I.ImageCos (Is cs1') Refl -> case coArgsRawScopedWith sig g cs2 wgc d2 of
            I.ImageCos (Is cs2') Refl -> I.ImageCo (Is (I.CoUSum cs1' cs2')) Refl
coRawScopedWith sig g (CoUSumRepNth i c) wgc (CUSumRepNth d _ _) = case coRawScopedWith sig g c wgc d of
    I.ImageCo (Is c') Refl -> I.ImageCo (Is (I.CoUSumRepNth i c')) Refl
coRawScopedWith sig g (CoUSumElemNth i c) wgc (CUSumElemNth d _ _) = case coRawScopedWith sig g c wgc d of
    I.ImageCo (Is c') Refl -> I.ImageCo (Is (I.CoUSumElemNth i c')) Refl

rcoArgsRawScopedWith ::
    foreach (sig :: Sig) (g :: List Entry) (rargs :: List RArg) ->
    WfCtxRawScoped g ->
    I.ImageTys (I.Bounds (lenCtx g) (lenCtx g)) ts1 ->
    I.ImageTys (I.Bounds (lenCtx g) (lenCtx g)) ts2 ->
    RCoArgs sig g rargs rs ts1 ts2 ->
    I.ImageRArgs (I.Bounds (lenCtx g) (lenCtx g)) rargs
rcoArgsRawScopedWith _ _ [] _ _ _ RCoArgsNil = I.ImageRArgs (Is []) Refl
rcoArgsRawScopedWith sig g (RANom co : rargs) wgc ts1Img ts2Img (RCoArgsNom dc rest) =
    case invImageTysCons ts1Img of
        (_, ts1Rest) -> case invImageTysCons ts2Img of
            (_, ts2Rest) -> case coRawScopedWith sig g co wgc dc of
                I.ImageCo (Is co') Refl -> case rcoArgsRawScopedWith sig g rargs wgc ts1Rest ts2Rest rest of
                    I.ImageRArgs (Is rest') Refl -> I.ImageRArgs (Is (I.RANom co' : rest')) Refl
rcoArgsRawScopedWith sig g (RARep rco : rargs) wgc ts1Img ts2Img (RCoArgsRep dr rest) =
    case invImageTysCons ts1Img of
        (_, ts1Rest) -> case invImageTysCons ts2Img of
            (_, ts2Rest) -> case rcoRawScopedWith sig g rco wgc dr of
                I.ImageRCo (Is rco') Refl -> case rcoArgsRawScopedWith sig g rargs wgc ts1Rest ts2Rest rest of
                    I.ImageRArgs (Is rest') Refl -> I.ImageRArgs (Is (I.RARep rco' : rest')) Refl
rcoArgsRawScopedWith sig g (RAPhant _ _ : rargs) wgc ts1Img ts2Img (RCoArgsPhant rest) =
    case invImageTysCons ts1Img of
        (I.ImageTy (Is t1') Refl, ts1Rest) -> case invImageTysCons ts2Img of
            (I.ImageTy (Is t2') Refl, ts2Rest) -> case rcoArgsRawScopedWith sig g rargs wgc ts1Rest ts2Rest rest of
                I.ImageRArgs (Is rest') Refl -> I.ImageRArgs (Is (I.RAPhant t1' t2' : rest')) Refl

rcoRawScopedWith ::
    foreach (sig :: Sig) (g :: List Entry) (rco :: RCo) ->
    WfCtxRawScoped g ->
    RCoHas sig g rco t1 t2 ->
    I.ImageRCo (I.Bounds (lenCtx g) (lenCtx g)) rco
rcoRawScopedWith sig g (RCoRefl t) wgc (RCRefl ht) = case hasKindRawScopedWith sig g t wgc ht of
    I.ImageTy (Is t') Refl -> I.ImageRCo (Is (I.RCoRefl t')) Refl
rcoRawScopedWith _ _ (RCoVar _) _ (RCVar l) = case lookupEntryPos l of I.Position i -> I.ImageRCo (Is (I.RCoVar i)) Refl
rcoRawScopedWith sig g (RCoRCoArrR r) wgc (RCCoArrRR d) = case rcoRawScopedWith sig g r wgc d of
    I.ImageRCo (Is r') Refl -> I.ImageRCo (Is (I.RCoRCoArrR r')) Refl
rcoRawScopedWith sig g (RCoRCoArrL r) wgc (RCCoArrLR d) = case rcoRawScopedWith sig g r wgc d of
    I.ImageRCo (Is r') Refl -> I.ImageRCo (Is (I.RCoRCoArrL r')) Refl
rcoRawScopedWith sig g (RCoSym r) wgc (RCSym d) = case rcoRawScopedWith sig g r wgc d of
    I.ImageRCo (Is r') Refl -> I.ImageRCo (Is (I.RCoSym r')) Refl
rcoRawScopedWith sig g (RCoTrans r1 r2) wgc (RCTrans d1 d2) =
    case rcoRawScopedWith sig g r1 wgc d1 of
        I.ImageRCo (Is r1') Refl -> case rcoRawScopedWith sig g r2 wgc d2 of
            I.ImageRCo (Is r2') Refl -> I.ImageRCo (Is (I.RCoTrans r1' r2')) Refl
rcoRawScopedWith sig g (RCoSub c) wgc (RCSub d) = case coRawScopedWith sig g c wgc d of
    I.ImageCo (Is c') Refl -> I.ImageRCo (Is (I.RCoSub c')) Refl
rcoRawScopedWith sig g (RCoNew d ts) wgc (RCNew _ ka) = case kargsRawScopedWith sig g ts wgc ka of
    I.ImageTys (Is ts') Refl -> I.ImageRCo (Is (I.RCoNew d ts')) Refl
rcoRawScopedWith sig g (RCoArr tm mf cpi r1 r2) wgc (RCArr hmf dcpi _ _ dr1 _ _ dr2 _ _) =
    case hasKindRawScopedWith sig g mf wgc hmf of
        I.ImageTy (Is mf') Refl -> case coRawScopedWith sig g cpi wgc dcpi of
            I.ImageCo (Is cpi') Refl -> case rcoRawScopedWith sig g r1 wgc dr1 of
                I.ImageRCo (Is r1') Refl -> case rcoRawScopedWith sig g r2 wgc dr2 of
                    I.ImageRCo (Is r2') Refl -> I.ImageRCo (Is (I.RCoArr tm mf' cpi' r1' r2')) Refl
rcoRawScopedWith sig g (RCoAll tm mf k r) wgc (RCAll hmf wk _ _ dr) =
    case hasKindRawScopedWith sig g mf wgc hmf of
        I.ImageTy (Is mf') Refl -> case wfKindRawScopedWith sig g k wgc wk of
            kImg@(I.ImageK (Is k') Refl) -> case rcoRawScopedWith sig (EType k : g) r (WCRExtend (WERType kImg) wgc) dr of
                I.ImageRCo (Is r') Refl -> I.ImageRCo (Is (I.RCoAll tm mf' k' r')) Refl
rcoRawScopedWith sig g (RCoAllD tm cm kco rb) wgc (RCAllD _ dcm _ _ dkco wk1 _ _ _ drb) =
    case coRawScopedWith sig g cm wgc dcm of
        I.ImageCo (Is cm') Refl -> case kcoRawScopedWith sig g kco wgc dkco of
            I.ImageKCo (Is kco') Refl -> case kcoEnds sig g kco dkco of
                Is2 k1 _ -> case wfKindRawScopedWith sig g k1 wgc wk1 of
                    k1Img -> case rcoRawScopedWith sig (EType k1 : g) rb (WCRExtend (WERType k1Img) wgc) drb of
                        I.ImageRCo (Is rb') Refl -> I.ImageRCo (Is (I.RCoAllD tm cm' kco' rb')) Refl
rcoRawScopedWith sig g (RCoExists flag r) wgc (RCExists d _ _) = case rcoRawScopedWith sig g r wgc d of
    I.ImageRCo (Is r') Refl -> I.ImageRCo (Is (I.RCoExists flag r')) Refl
rcoRawScopedWith sig g (RCoReplay _ _ orig cur) wgc (RCReplay _ pw dOrig dCur hw _) =
    case typeOfD sig g orig dOrig of
        Is schema -> case witnessOfPack cur schema pw of
            Is w -> case hasTypeRawScopedWith sig g orig wgc dOrig of
                HasTypeRawScoped (I.ImageE (Is orig') Refl) scImg -> case hasTypeRawScopedWith sig g cur wgc dCur of
                    HasTypeRawScoped (I.ImageE (Is cur') Refl) _ -> case invImageTExists scImg of
                        (_, bImg) -> case hasKindRawScopedWith sig g w wgc hw of
                            wImg -> case instTyImage bImg wImg of
                                I.ImageTy (Is lhs') Refl -> case instTyImage bImg (I.ImageTy (Is (I.THidden orig')) Refl) of
                                    I.ImageTy (Is rhs') Refl -> I.ImageRCo (Is (I.RCoReplay lhs' rhs' orig' cur')) Refl
rcoRawScopedWith sig g (RCoPackPush _ _ pkg co) wgc (RCPackKind _ dp hk2 dco) =
    case hasTypeRawScopedWith sig g pkg wgc dp of
        HasTypeRawScoped (I.ImageE (Is pkg') Refl) sc1Img -> case rcoEnds sig g co dco of
            Is2 _ sc2 -> case hasKindRawScopedWith sig g sc2 wgc hk2 of
                sc2Img -> case rcoRawScopedWith sig g co wgc dco of
                    I.ImageRCo (Is co') Refl -> case (invImageTExists sc1Img, invImageTExists sc2Img) of
                        ((k1Img, _), (k2Img, _)) -> case (packMarkerImage k1Img, packMarkerImage k2Img) of
                            (I.ImageTy (Is m1') Refl, I.ImageTy (Is m2') Refl) -> I.ImageRCo (Is (I.RCoPackPush m1' m2' pkg' co')) Refl
rcoRawScopedWith sig g (RCoPackPush _ _ pkg co) wgc (RCPackField _ _ dp hk2 dco) =
    case hasTypeRawScopedWith sig g pkg wgc dp of
        HasTypeRawScoped pkgImg@(I.ImageE (Is pkg') Refl) sc1Img -> case rcoEnds sig g co dco of
            Is2 _ sc2 -> case hasKindRawScopedWith sig g sc2 wgc hk2 of
                sc2Img -> case rcoRawScopedWith sig g co wgc dco of
                    I.ImageRCo (Is co') Refl -> case (invImageTExists sc1Img, invImageTExists sc2Img) of
                        ((k1Img, b1Img), (k2Img, b2Img)) ->
                            case (packMarkerImage k1Img, packMarkerImage k2Img) of
                                (I.ImageTy (Is m1') Refl, I.ImageTy (Is m2') Refl) ->
                                    case ( instTyImage b1Img (invImageEPackWitness pkgImg)
                                         , instTyImage b2Img (adjustPackWitnessImage k2Img (invImageEPackWitness pkgImg) (I.ImageRCo (Is (I.RCoPackPush m1' m2' pkg' co')) Refl))
                                         ) of
                                        (I.ImageTy (Is lhs') Refl, I.ImageTy (Is rhs') Refl) -> I.ImageRCo (Is (I.RCoPackPush lhs' rhs' pkg' co')) Refl
rcoRawScopedWith sig g (RCoPi tm vl vr mp a r) wgc (RCPi _ hmp ha _ _ dr) =
    case hasKindRawScopedWith sig g mp wgc hmp of
        I.ImageTy (Is mp') Refl -> case hasKindRawScopedWith sig g a wgc ha of
            aImg@(I.ImageTy (Is a') Refl) -> case rcoRawScopedWith sig (ERet a : g) r (WCRExtend (WERRet aImg) wgc) dr of
                I.ImageRCo (Is r') Refl -> I.ImageRCo (Is (I.RCoPi tm vl vr mp' a' r')) Refl
rcoRawScopedWith sig g (RCoPiD tm vl vr cpi c1 c2) wgc (RCPiD _ dcpi _ _ dc1 ha1 _ _ _ dc2) =
    case coRawScopedWith sig g cpi wgc dcpi of
        I.ImageCo (Is cpi') Refl -> case coRawScopedWith sig g c1 wgc dc1 of
            I.ImageCo (Is c1') Refl -> case coEnds sig g c1 dc1 of
                Is2 a1 _ -> case hasKindRawScopedWith sig g a1 wgc ha1 of
                    a1Img -> case rcoRawScopedWith sig (ERet a1 : g) c2 (WCRExtend (WERRet a1Img) wgc) dc2 of
                        I.ImageRCo (Is c2') Refl -> I.ImageRCo (Is (I.RCoPiD tm vl vr cpi' c1' c2')) Refl
rcoRawScopedWith sig g (RCoCon d rargs) wgc (RCCon _ _ drargs hk1 hk2) =
    case rcoArgsEnds sig g rargs drargs of
        Is2 ts1 ts2 -> case applyTyArgsExtract (TCon d) ts1 (hasKindRawScopedWith sig g (tConApp d ts1) wgc hk1) of
            (_, ts1Img) -> case applyTyArgsExtract (TCon d) ts2 (hasKindRawScopedWith sig g (tConApp d ts2) wgc hk2) of
                (_, ts2Img) -> case rcoArgsRawScopedWith sig g rargs wgc ts1Img ts2Img drargs of
                    I.ImageRArgs (Is rargs') Refl -> I.ImageRCo (Is (I.RCoCon d rargs')) Refl
rcoRawScopedWith sig g (RCoApp r c) wgc (RCApp dr dc _ _) =
    case rcoRawScopedWith sig g r wgc dr of
        I.ImageRCo (Is r') Refl -> case coRawScopedWith sig g c wgc dc of
            I.ImageCo (Is c') Refl -> I.ImageRCo (Is (I.RCoApp r' c')) Refl
rcoRawScopedWith sig g (RCoFunDom r) wgc (RCFunDom _ _ d) = case rcoRawScopedWith sig g r wgc d of
    I.ImageRCo (Is r') Refl -> I.ImageRCo (Is (I.RCoFunDom r')) Refl
rcoRawScopedWith sig g (RCoFunInst r e) wgc (RCFunInst _ _ dr de) =
    case rcoRawScopedWith sig g r wgc dr of
        I.ImageRCo (Is r') Refl -> case hasTypeRawScopedWith sig g e wgc de of
            HasTypeRawScoped (I.ImageE (Is e') Refl) _ -> I.ImageRCo (Is (I.RCoFunInst r' e')) Refl
rcoRawScopedWith sig g (RCoDom r) wgc (RCDom d) = case rcoRawScopedWith sig g r wgc d of
    I.ImageRCo (Is r') Refl -> I.ImageRCo (Is (I.RCoDom r')) Refl
rcoRawScopedWith sig g (RCoCod r) wgc (RCCod d) = case rcoRawScopedWith sig g r wgc d of
    I.ImageRCo (Is r') Refl -> I.ImageRCo (Is (I.RCoCod r')) Refl
rcoRawScopedWith sig g (RCoSoloField r) wgc (RCSoloField _ _ d) = case rcoRawScopedWith sig g r wgc d of
    I.ImageRCo (Is r') Refl -> I.ImageRCo (Is (I.RCoSoloField r')) Refl
rcoRawScopedWith sig g (RCoInst r t) wgc (RCInst dr ht) =
    case rcoRawScopedWith sig g r wgc dr of
        I.ImageRCo (Is r') Refl -> case hasKindRawScopedWith sig g t wgc ht of
            I.ImageTy (Is t') Refl -> I.ImageRCo (Is (I.RCoInst r' t')) Refl
rcoRawScopedWith sig g (RCoInstK r t) wgc (RCInstK dr ht) =
    case rcoRawScopedWith sig g r wgc dr of
        I.ImageRCo (Is r') Refl -> case hasKindRawScopedWith sig g t wgc ht of
            I.ImageTy (Is t') Refl -> I.ImageRCo (Is (I.RCoInstK r' t')) Refl
rcoRawScopedWith sig g (RCoInstArr r t) wgc (RCInstArr _ dr ht) =
    case rcoRawScopedWith sig g r wgc dr of
        I.ImageRCo (Is r') Refl -> case hasKindRawScopedWith sig g t wgc ht of
            I.ImageTy (Is t') Refl -> I.ImageRCo (Is (I.RCoInstArr r' t')) Refl
rcoRawScopedWith sig g (RCoPiDom r) wgc (RCPiDom d) = case rcoRawScopedWith sig g r wgc d of
    I.ImageRCo (Is r') Refl -> I.ImageRCo (Is (I.RCoPiDom r')) Refl
rcoRawScopedWith sig g (RCoInstR r e) wgc (RCInstR dr de) =
    case rcoRawScopedWith sig g r wgc dr of
        I.ImageRCo (Is r') Refl -> case hasTypeRawScopedWith sig g e wgc de of
            HasTypeRawScoped (I.ImageE (Is e') Refl) _ -> I.ImageRCo (Is (I.RCoInstR r' e')) Refl
rcoRawScopedWith sig g (RCoCoInst r c) wgc (RCCoInst dr dc) =
    case rcoRawScopedWith sig g r wgc dr of
        I.ImageRCo (Is r') Refl -> case coRawScopedWith sig g c wgc dc of
            I.ImageCo (Is c') Refl -> I.ImageRCo (Is (I.RCoCoInst r' c')) Refl
rcoRawScopedWith sig g (RCoRCoInst r c) wgc (RCCoInstR dr dc) =
    case rcoRawScopedWith sig g r wgc dr of
        I.ImageRCo (Is r') Refl -> case rcoRawScopedWith sig g c wgc dc of
            I.ImageRCo (Is c') Refl -> I.ImageRCo (Is (I.RCoRCoInst r' c')) Refl
rcoRawScopedWith sig g (RCoField j k xs kos es rco) wgc (RCField drco _ _ _ _ _ _ _ slOk _ _) =
    case slotsRawScopedWith sig g xs kos es wgc slOk of
        SlotsRawScoped (I.ImageTys (Is xs') Refl) (I.ImageRArgs (Is kos') Refl) (I.ImageEs (Is es') Refl) ->
            case rcoRawScopedWith sig g rco wgc drco of
                I.ImageRCo (Is rco') Refl -> I.ImageRCo (Is (I.RCoField j k xs' kos' es' rco')) Refl
rcoRawScopedWith sig g (RCoSizeArr c r) wgc (RCSizeArr dc dr _ _ _ _) =
    case coRawScopedWith sig g c wgc dc of
        I.ImageCo (Is c') Refl -> case rcoRawScopedWith sig g r wgc dr of
            I.ImageRCo (Is r') Refl -> I.ImageRCo (Is (I.RCoSizeArr c' r')) Refl
rcoRawScopedWith sig g (RCoSizeArrCod r) wgc (RCSizeArrCod d) = case rcoRawScopedWith sig g r wgc d of
    I.ImageRCo (Is r') Refl -> I.ImageRCo (Is (I.RCoSizeArrCod r')) Refl
rcoRawScopedWith sig g (RCoUTuple rs rcs) wgc (RCUTuple drcs k1 _) =
    case rcoListRawScopedWith sig g rcs wgc drcs of
        I.ImageRCos (Is rcs') Refl -> case kutupleRepsRawScopedWith sig g rs wgc k1 of
            I.ImageTys (Is rs') Refl -> I.ImageRCo (Is (I.RCoUTuple rs' rcs')) Refl
rcoRawScopedWith sig g (RCoUTupleElem i r) wgc (RCUTupleElem d _ _) = case rcoRawScopedWith sig g r wgc d of
    I.ImageRCo (Is r') Refl -> I.ImageRCo (Is (I.RCoUTupleElem i r')) Refl
rcoRawScopedWith sig g (RCoUSum rs rcs) wgc (RCUSum drcs k1 _) =
    case rcoListRawScopedWith sig g rcs wgc drcs of
        I.ImageRCos (Is rcs') Refl -> case kutupleRepsRawScopedWith sig g rs wgc k1 of
            I.ImageTys (Is rs') Refl -> I.ImageRCo (Is (I.RCoUSum rs' rcs')) Refl
rcoRawScopedWith sig g (RCoUSumElem i r) wgc (RCUSumElem d _ _) = case rcoRawScopedWith sig g r wgc d of
    I.ImageRCo (Is r') Refl -> I.ImageRCo (Is (I.RCoUSumElem i r')) Refl

data SlotsRawScoped g xs kos es where
    SlotsRawScoped ::
        I.ImageTys (I.Bounds (lenCtx g) (lenCtx g)) xs ->
        I.ImageRArgs (I.Bounds (lenCtx g) (lenCtx g)) kos ->
        I.ImageEs (I.Bounds (lenCtx g) (lenCtx g)) es ->
        SlotsRawScoped g xs kos es

slotsRawScopedWith ::
    foreach (sig :: Sig) (g :: List Entry) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    WfCtxRawScoped g ->
    SlotsOkM em sig g slots xs kos es env ->
    SlotsRawScoped g xs kos es
slotsRawScopedWith _ _ [] [] [] _ SlotsNil =
    SlotsRawScoped (I.ImageTys (Is []) Refl) (I.ImageRArgs (Is []) Refl) (I.ImageEs (Is []) Refl)
slotsRawScopedWith sig g (x : xs) kos es wgc (SlotsEx hx rest) =
    case hasKindRawScopedWith sig g x wgc hx of
        I.ImageTy (Is x') Refl -> case slotsRawScopedWith sig g xs kos es wgc rest of
            SlotsRawScoped (I.ImageTys (Is xs') Refl) kosImg esImg ->
                SlotsRawScoped (I.ImageTys (Is (x' : xs')) Refl) kosImg esImg
slotsRawScopedWith sig g xs (RANom ko : kos) es wgc (SlotsEq dko rest) =
    case coRawScopedWith sig g ko wgc dko of
        I.ImageCo (Is ko') Refl -> case slotsRawScopedWith sig g xs kos es wgc rest of
            SlotsRawScoped xsImg (I.ImageRArgs (Is kos') Refl) esImg ->
                SlotsRawScoped xsImg (I.ImageRArgs (Is (I.RANom ko' : kos')) Refl) esImg
slotsRawScopedWith sig g xs (RARep ko : kos) es wgc (SlotsEqR dko rest) =
    case rcoRawScopedWith sig g ko wgc dko of
        I.ImageRCo (Is ko') Refl -> case slotsRawScopedWith sig g xs kos es wgc rest of
            SlotsRawScoped xsImg (I.ImageRArgs (Is kos') Refl) esImg ->
                SlotsRawScoped xsImg (I.ImageRArgs (Is (I.RARep ko' : kos')) Refl) esImg
slotsRawScopedWith sig g xs (RASizeOrd ev : kos) es wgc (SlotsSizeOrd dev rest) =
    case sizeOrdRawScopedWith sig g ev wgc dev of
        I.ImageSizeOrd (Is ev') Refl -> case slotsRawScopedWith sig g xs kos es wgc rest of
            SlotsRawScoped xsImg (I.ImageRArgs (Is kos') Refl) esImg ->
                SlotsRawScoped xsImg (I.ImageRArgs (Is (I.RASizeOrd ev' : kos')) Refl) esImg
slotsRawScopedWith sig g xs kos (e : es) wgc (SlotsPrim de rest) =
    case hasTypeRawScopedWith sig g e wgc de of
        HasTypeRawScoped (I.ImageE (Is e') Refl) _ -> case slotsRawScopedWith sig g xs kos es wgc rest of
            SlotsRawScoped xsImg kosImg (I.ImageEs (Is es') Refl) ->
                SlotsRawScoped xsImg kosImg (I.ImageEs (Is (e' : es')) Refl)
slotsRawScopedWith sig g xs kos (e : es) wgc (SlotsField _ de rest) =
    case hasTypeRawScopedWith sig g e wgc de of
        HasTypeRawScoped (I.ImageE (Is e') Refl) _ -> case slotsRawScopedWith sig g xs kos es wgc rest of
            SlotsRawScoped xsImg kosImg (I.ImageEs (Is es') Refl) ->
                SlotsRawScoped xsImg kosImg (I.ImageEs (Is (e' : es')) Refl)

altsRawScopedWith ::
    foreach (sig :: Sig) (g :: List Entry) (alts :: List Expr) ->
    WfCtxRawScoped g ->
    AltsOkM em sig g q alts cs ts hr r ->
    I.ImageEs (I.Bounds (lenCtx g) (lenCtx g)) alts
altsRawScopedWith _ _ [] _ AltsNil = I.ImageEs (Is []) Refl
altsRawScopedWith sig g (alt : alts) wgc (AltsCons _ d rest) =
    case hasTypeRawScopedWith sig g alt wgc d of
        HasTypeRawScoped (I.ImageE (Is alt') Refl) _ -> case altsRawScopedWith sig g alts wgc rest of
            I.ImageEs (Is alts') Refl -> I.ImageEs (Is (alt' : alts')) Refl

altsRRawScopedWith ::
    foreach (sig :: Sig) (g :: List Entry) (alts :: List Expr) ->
    WfCtxRawScoped g ->
    AltsROkM em sig g q alts cs ts i d j r ->
    I.ImageEs (I.Bounds (lenCtx g) (lenCtx g)) alts
altsRRawScopedWith _ _ [] _ AltsRNil = I.ImageEs (Is []) Refl
altsRRawScopedWith sig g (alt : alts) wgc (AltsRCons _ _ d rest) =
    case hasTypeRawScopedWith sig g alt wgc d of
        HasTypeRawScoped (I.ImageE (Is alt') Refl) _ -> case altsRRawScopedWith sig g alts wgc rest of
            I.ImageEs (Is alts') Refl -> I.ImageEs (Is (alt' : alts')) Refl
altsRRawScopedWith sig g (alt : alts) wgc (AltsRConsGadt _ _ d rest) =
    case hasTypeRawScopedWith sig g alt wgc d of
        HasTypeRawScoped (I.ImageE (Is alt') Refl) _ -> case altsRRawScopedWith sig g alts wgc rest of
            I.ImageEs (Is alts') Refl -> I.ImageEs (Is (alt' : alts')) Refl

litBranchesRawScopedWith ::
    foreach (sig :: Sig) (g :: List Entry) (arms :: List Expr) ->
    WfCtxRawScoped g ->
    LitBranchesM em sig g ks arms r ->
    I.ImageEs (I.Bounds (lenCtx g) (lenCtx g)) arms
litBranchesRawScopedWith _ _ [] _ LBNil = I.ImageEs (Is []) Refl
litBranchesRawScopedWith sig g (arm : arms) wgc (LBCons d rest) =
    case hasTypeRawScopedWith sig g arm wgc d of
        HasTypeRawScoped (I.ImageE (Is arm') Refl) _ -> case litBranchesRawScopedWith sig g arms wgc rest of
            I.ImageEs (Is arms') Refl -> I.ImageEs (Is (arm' : arms')) Refl

subMultRawScopedWith ::
    foreach (sig :: Sig) (g :: List Entry) (sc :: SubMultCo) ->
    WfCtxRawScoped g ->
    I.ImageTy (I.Bounds (lenCtx g) (lenCtx g)) t1 ->
    SubMultHas sig g sc t1 t2 ->
    SubMultRawScoped g sc t2
subMultRawScopedWith _ _ (SMCoRefl _) _ t1Img@(I.ImageTy (Is t1') Refl) SMRefl =
    SubMultRawScoped (I.ImageSubMultCo (Is (I.SMCoRefl t1')) Refl) t1Img
subMultRawScopedWith sig g (SMCoOne tm mf w _ _ a b) wgc _ (SMOne hmf hw ra rb) =
    case hasKindRawScopedWith sig g mf wgc hmf of
        I.ImageTy (Is mf') Refl -> case hasKindRawScopedWith sig g w wgc hw of
            I.ImageTy (Is w') Refl -> case runtimeHeadRawScopedWith sig g a wgc ra of
                I.ImageTy (Is h1') Refl -> case runtimeHeadRawScopedWith sig g b wgc rb of
                    I.ImageTy (Is h2') Refl -> case runtimeRawScopedWith sig g a wgc ra of
                        I.ImageTy (Is a') Refl -> case runtimeRawScopedWith sig g b wgc rb of
                            I.ImageTy (Is b') Refl ->
                                SubMultRawScoped
                                    (I.ImageSubMultCo (Is (I.SMCoOne tm mf' w' h1' h2' a' b')) Refl)
                                    (I.ImageTy (Is (I.TArr tm mf' w' h1' h2' a' b')) Refl)
subMultRawScopedWith sig g (SMCoArr tm mf mp _ _ sc1 sc2) wgc _ (SMArr hmf hmp _ ra2 rb1 _ d1 d2) =
    case hasKindRawScopedWith sig g mf wgc hmf of
        I.ImageTy (Is mf') Refl -> case hasKindRawScopedWith sig g mp wgc hmp of
            I.ImageTy (Is mp') Refl -> case subMultEnds sig g sc1 d1 of
                Is2 a2 _ -> case subMultEnds sig g sc2 d2 of
                    Is2 b1 _ ->
                        let a2Img = runtimeRawScopedWith sig g a2 wgc ra2
                            b1Img = runtimeRawScopedWith sig g b1 wgc rb1
                         in case runtimeHeadRawScopedWith sig g a2 wgc ra2 of
                                I.ImageTy (Is h1') Refl -> case runtimeHeadRawScopedWith sig g b1 wgc rb1 of
                                    I.ImageTy (Is h2') Refl -> case subMultRawScopedWith sig g sc1 wgc a2Img d1 of
                                        SubMultRawScoped (I.ImageSubMultCo (Is sc1') Refl) _ -> case subMultRawScopedWith sig g sc2 wgc b1Img d2 of
                                            SubMultRawScoped (I.ImageSubMultCo (Is sc2') Refl) (I.ImageTy (Is b2') Refl) ->
                                                case a2Img of
                                                    I.ImageTy (Is a2') Refl ->
                                                        SubMultRawScoped
                                                            (I.ImageSubMultCo (Is (I.SMCoArr tm mf' mp' h1' h2' sc1' sc2')) Refl)
                                                            (I.ImageTy (Is (I.TArr tm mf' mp' h1' h2' a2' b2')) Refl)
subMultRawScopedWith sig g (SMCoAll tm mf k sc) wgc t1Img (SMAll hmf wk _ _ dsc) =
    case hasKindRawScopedWith sig g mf wgc hmf of
        I.ImageTy (Is mf') Refl -> case wfKindRawScopedWith sig g k wgc wk of
            kImg@(I.ImageK (Is k') Refl) -> case subMultRawScopedWith sig (EType k : g) sc (WCRExtend (WERType kImg) wgc) (invImageTAllBody t1Img) dsc of
                SubMultRawScoped (I.ImageSubMultCo (Is sc') Refl) (I.ImageTy (Is b2') Refl) ->
                    SubMultRawScoped
                        (I.ImageSubMultCo (Is (I.SMCoAll tm mf' k' sc')) Refl)
                        (I.ImageTy (Is (I.TAll tm mf' k' b2')) Refl)
subMultRawScopedWith sig g (SMCoPi tm vis mp a sc) wgc t1Img (SMPi _ _ hmp ha _ _ dsc) =
    case hasKindRawScopedWith sig g mp wgc hmp of
        I.ImageTy (Is mp') Refl -> case hasKindRawScopedWith sig g a wgc ha of
            aImg@(I.ImageTy (Is a') Refl) -> case subMultRawScopedWith sig (ERet a : g) sc (WCRExtend (WERRet aImg) wgc) (invImageTPiBody t1Img) dsc of
                SubMultRawScoped (I.ImageSubMultCo (Is sc') Refl) (I.ImageTy (Is b2') Refl) ->
                    SubMultRawScoped
                        (I.ImageSubMultCo (Is (I.SMCoPi tm vis mp' a' sc')) Refl)
                        (I.ImageTy (Is (I.TPi tm vis mp' a' b2')) Refl)
subMultRawScopedWith sig g (SMCoTrans c1 c2) wgc t1Img (SMTrans d1 d2) =
    case subMultRawScopedWith sig g c1 wgc t1Img d1 of
        SubMultRawScoped (I.ImageSubMultCo (Is c1') Refl) t2Img ->
            case subMultRawScopedWith sig g c2 wgc t2Img d2 of
                SubMultRawScoped (I.ImageSubMultCo (Is c2') Refl) t3Img ->
                    SubMultRawScoped (I.ImageSubMultCo (Is (I.SMCoTrans c1' c2')) Refl) t3Img

sizeOrdRawScopedWith ::
    foreach (sig :: Sig) (g :: List Entry) (ev :: SizeOrdEv) ->
    WfCtxRawScoped g ->
    SizeOrdHas sig g ev p ->
    I.ImageSizeOrd (I.Bounds (lenCtx g) (lenCtx g)) ev
sizeOrdRawScopedWith _ _ (SOrdVar _) _ (SO_Var l) = case lookupEntryPos l of I.Position i -> I.ImageSizeOrd (Is (I.SOrdVar i)) Refl
sizeOrdRawScopedWith sig g (SOrdCast ev c1 c2) wgc (SO_CastLt dev d1 d2 _ _) =
    case sizeOrdRawScopedWith sig g ev wgc dev of
        I.ImageSizeOrd (Is ev') Refl -> case coRawScopedWith sig g c1 wgc d1 of
            I.ImageCo (Is c1') Refl -> case coRawScopedWith sig g c2 wgc d2 of
                I.ImageCo (Is c2') Refl -> I.ImageSizeOrd (Is (I.SOrdCast ev' c1' c2')) Refl
sizeOrdRawScopedWith sig g (SOrdCast ev c1 c2) wgc (SO_CastLe dev d1 d2 _ _) =
    case sizeOrdRawScopedWith sig g ev wgc dev of
        I.ImageSizeOrd (Is ev') Refl -> case coRawScopedWith sig g c1 wgc d1 of
            I.ImageCo (Is c1') Refl -> case coRawScopedWith sig g c2 wgc d2 of
                I.ImageCo (Is c2') Refl -> I.ImageSizeOrd (Is (I.SOrdCast ev' c1' c2')) Refl
sizeOrdRawScopedWith sig g (SOrdReflLe s i) wgc (SO_ReflLe hi) = case hasKindRawScopedWith sig g i wgc hi of
    I.ImageTy (Is i') Refl -> I.ImageSizeOrd (Is (I.SOrdReflLe s i')) Refl
sizeOrdRawScopedWith sig g (SOrdZeroLe i) wgc (SO_ZeroLe hi) = case hasKindRawScopedWith sig g i wgc hi of
    I.ImageTy (Is i') Refl -> I.ImageSizeOrd (Is (I.SOrdZeroLe i')) Refl
sizeOrdRawScopedWith sig g (SOrdUpLt i) wgc (SO_UpLt hi) = case hasKindRawScopedWith sig g i wgc hi of
    I.ImageTy (Is i') Refl -> I.ImageSizeOrd (Is (I.SOrdUpLt i')) Refl
sizeOrdRawScopedWith sig g (SOrdTransLe s e1 e2) wgc (SO_TransLe d1 d2) =
    case sizeOrdRawScopedWith sig g e1 wgc d1 of
        I.ImageSizeOrd (Is e1') Refl -> case sizeOrdRawScopedWith sig g e2 wgc d2 of
            I.ImageSizeOrd (Is e2') Refl -> I.ImageSizeOrd (Is (I.SOrdTransLe s e1' e2')) Refl
sizeOrdRawScopedWith sig g (SOrdTransLt s e1 e2) wgc (SO_TransLt d1 d2) =
    case sizeOrdRawScopedWith sig g e1 wgc d1 of
        I.ImageSizeOrd (Is e1') Refl -> case sizeOrdRawScopedWith sig g e2 wgc d2 of
            I.ImageSizeOrd (Is e2') Refl -> I.ImageSizeOrd (Is (I.SOrdTransLt s e1' e2')) Refl
sizeOrdRawScopedWith sig g (SOrdTransLtLe s e1 e2) wgc (SO_TransLtLe d1 d2) =
    case sizeOrdRawScopedWith sig g e1 wgc d1 of
        I.ImageSizeOrd (Is e1') Refl -> case sizeOrdRawScopedWith sig g e2 wgc d2 of
            I.ImageSizeOrd (Is e2') Refl -> I.ImageSizeOrd (Is (I.SOrdTransLtLe s e1' e2')) Refl
sizeOrdRawScopedWith sig g (SOrdTransLeLt s e1 e2) wgc (SO_TransLeLt d1 d2) =
    case sizeOrdRawScopedWith sig g e1 wgc d1 of
        I.ImageSizeOrd (Is e1') Refl -> case sizeOrdRawScopedWith sig g e2 wgc d2 of
            I.ImageSizeOrd (Is e2') Refl -> I.ImageSizeOrd (Is (I.SOrdTransLeLt s e1' e2')) Refl
sizeOrdRawScopedWith sig g (SOrdLtToLe e) wgc (SO_LtToLe d) = case sizeOrdRawScopedWith sig g e wgc d of
    I.ImageSizeOrd (Is e') Refl -> I.ImageSizeOrd (Is (I.SOrdLtToLe e')) Refl
sizeOrdRawScopedWith sig g (SOrdUpMonoLe e) wgc (SO_UpMonoLe d) = case sizeOrdRawScopedWith sig g e wgc d of
    I.ImageSizeOrd (Is e') Refl -> I.ImageSizeOrd (Is (I.SOrdUpMonoLe e')) Refl
sizeOrdRawScopedWith sig g (SOrdUpMonoLt e) wgc (SO_UpMonoLt d) = case sizeOrdRawScopedWith sig g e wgc d of
    I.ImageSizeOrd (Is e') Refl -> I.ImageSizeOrd (Is (I.SOrdUpMonoLt e')) Refl
sizeOrdRawScopedWith sig g (SOrdLtUp e) wgc (SO_LtUp d) = case sizeOrdRawScopedWith sig g e wgc d of
    I.ImageSizeOrd (Is e') Refl -> I.ImageSizeOrd (Is (I.SOrdLtUp e')) Refl
sizeOrdRawScopedWith sig g (SOrdUpLe e) wgc (SO_UpLe d) = case sizeOrdRawScopedWith sig g e wgc d of
    I.ImageSizeOrd (Is e') Refl -> I.ImageSizeOrd (Is (I.SOrdUpLe e')) Refl
sizeOrdRawScopedWith sig g (SOrdMaxL i j) wgc (SO_MaxL hi hj) =
    case hasKindRawScopedWith sig g i wgc hi of
        I.ImageTy (Is i') Refl -> case hasKindRawScopedWith sig g j wgc hj of
            I.ImageTy (Is j') Refl -> I.ImageSizeOrd (Is (I.SOrdMaxL i' j')) Refl
sizeOrdRawScopedWith sig g (SOrdMaxR i j) wgc (SO_MaxR hi hj) =
    case hasKindRawScopedWith sig g i wgc hi of
        I.ImageTy (Is i') Refl -> case hasKindRawScopedWith sig g j wgc hj of
            I.ImageTy (Is j') Refl -> I.ImageSizeOrd (Is (I.SOrdMaxR i' j')) Refl
sizeOrdRawScopedWith sig g (SOrdMaxLubLe e1 e2) wgc (SO_MaxLubLe d1 d2) =
    case sizeOrdRawScopedWith sig g e1 wgc d1 of
        I.ImageSizeOrd (Is e1') Refl -> case sizeOrdRawScopedWith sig g e2 wgc d2 of
            I.ImageSizeOrd (Is e2') Refl -> I.ImageSizeOrd (Is (I.SOrdMaxLubLe e1' e2')) Refl
sizeOrdRawScopedWith sig g (SOrdMaxLubLt s e1 e2) wgc (SO_MaxLubLt d1 d2) =
    case sizeOrdRawScopedWith sig g e1 wgc d1 of
        I.ImageSizeOrd (Is e1') Refl -> case sizeOrdRawScopedWith sig g e2 wgc d2 of
            I.ImageSizeOrd (Is e2') Refl -> I.ImageSizeOrd (Is (I.SOrdMaxLubLt s e1' e2')) Refl
sizeOrdRawScopedWith sig g (SOrdFinInf i) wgc (SO_FinInf hi) = case hasKindRawScopedWith sig g i wgc hi of
    I.ImageTy (Is i') Refl -> I.ImageSizeOrd (Is (I.SOrdFinInf i')) Refl
sizeOrdRawScopedWith sig g (SOrdLeInf x) wgc (SO_LeInf hx) = case hasKindRawScopedWith sig g x wgc hx of
    I.ImageTy (Is x') Refl -> I.ImageSizeOrd (Is (I.SOrdLeInf x')) Refl
sizeOrdRawScopedWith sig g (SOrdExtZeroLe x) wgc (SO_ExtZeroLe hx) = case hasKindRawScopedWith sig g x wgc hx of
    I.ImageTy (Is x') Refl -> I.ImageSizeOrd (Is (I.SOrdExtZeroLe x')) Refl
sizeOrdRawScopedWith sig g (SOrdFinMonoLe e) wgc (SO_FinMonoLe d) = case sizeOrdRawScopedWith sig g e wgc d of
    I.ImageSizeOrd (Is e') Refl -> I.ImageSizeOrd (Is (I.SOrdFinMonoLe e')) Refl
sizeOrdRawScopedWith sig g (SOrdFinUnpackLe e) wgc (SO_FinUnpackLe d) = case sizeOrdRawScopedWith sig g e wgc d of
    I.ImageSizeOrd (Is e') Refl -> I.ImageSizeOrd (Is (I.SOrdFinUnpackLe e')) Refl
sizeOrdRawScopedWith sig g (SOrdFinLt e) wgc (SO_FinLt d) = case sizeOrdRawScopedWith sig g e wgc d of
    I.ImageSizeOrd (Is e') Refl -> I.ImageSizeOrd (Is (I.SOrdFinLt e')) Refl
sizeOrdRawScopedWith sig g (SOrdFinUnpackLt e) wgc (SO_FinUnpackLt d) = case sizeOrdRawScopedWith sig g e wgc d of
    I.ImageSizeOrd (Is e') Refl -> I.ImageSizeOrd (Is (I.SOrdFinUnpackLt e')) Refl
sizeOrdRawScopedWith sig g (SOrdExtLtToLe e) wgc (SO_ExtLtToLe d) = case sizeOrdRawScopedWith sig g e wgc d of
    I.ImageSizeOrd (Is e') Refl -> I.ImageSizeOrd (Is (I.SOrdExtLtToLe e')) Refl
sizeOrdRawScopedWith sig g (SOrdExtUpLe e) wgc (SO_ExtUpLe d) = case sizeOrdRawScopedWith sig g e wgc d of
    I.ImageSizeOrd (Is e') Refl -> I.ImageSizeOrd (Is (I.SOrdExtUpLe e')) Refl
sizeOrdRawScopedWith sig g (SOrdExtLtToUpLe e) wgc (SO_ExtLtToUpLe d) = case sizeOrdRawScopedWith sig g e wgc d of
    I.ImageSizeOrd (Is e') Refl -> I.ImageSizeOrd (Is (I.SOrdExtLtToUpLe e')) Refl
sizeOrdRawScopedWith sig g (SOrdExtMaxLubLe e1 e2) wgc (SO_ExtMaxLubLe d1 d2) =
    case sizeOrdRawScopedWith sig g e1 wgc d1 of
        I.ImageSizeOrd (Is e1') Refl -> case sizeOrdRawScopedWith sig g e2 wgc d2 of
            I.ImageSizeOrd (Is e2') Refl -> I.ImageSizeOrd (Is (I.SOrdExtMaxLubLe e1' e2')) Refl

sizeSubRawScopedWith ::
    foreach (sig :: Sig) (g :: List Entry) (sc :: SizeSubEv) ->
    WfCtxRawScoped g ->
    SizeSubHas sig g sc a b ->
    SizeSubRawScoped g sc b
sizeSubRawScopedWith _ _ (SSubVar _) wgc (SSubVarEv l) = case lookupEntryPos l of
    I.Position i -> case lookupWfCtxRaw l wgc of
        WERSizeSub _ bImg -> SizeSubRawScoped (I.ImageSizeSub (Is (I.SSubVar i)) Refl) bImg
sizeSubRawScopedWith sig g (SubCast sc co) wgc (SSubCast dsc dco _ _ kb2) =
    case sizeSubRawScopedWith sig g sc wgc dsc of
        SizeSubRawScoped (I.ImageSizeSub (Is sc') Refl) _ -> case coRawScopedWith sig g co wgc dco of
            I.ImageCo (Is co') Refl -> case coEnds sig g co dco of
                Is2 _ (TSizeSub _ b2) ->
                    SizeSubRawScoped (I.ImageSizeSub (Is (I.SubCast sc' co')) Refl) (hasKindRawScopedWith sig g b2 wgc kb2)
sizeSubRawScopedWith sig g (SubRefl a) wgc (SSubRefl ha) = case hasKindRawScopedWith sig g a wgc ha of
    aImg@(I.ImageTy (Is a') Refl) -> SizeSubRawScoped (I.ImageSizeSub (Is (I.SubRefl a')) Refl) aImg
sizeSubRawScopedWith sig g (SubTrans s1 s2) wgc (SSubTrans d1 d2) =
    case sizeSubRawScopedWith sig g s1 wgc d1 of
        SizeSubRawScoped (I.ImageSizeSub (Is s1') Refl) _ -> case sizeSubRawScopedWith sig g s2 wgc d2 of
            SizeSubRawScoped (I.ImageSizeSub (Is s2') Refl) cImg ->
                SizeSubRawScoped (I.ImageSizeSub (Is (I.SubTrans s1' s2')) Refl) cImg
sizeSubRawScopedWith sig g (SubFun tm mf mp s1 s2) wgc (SSubFun hmf hmp _ ha2 _ _ d1 d2) =
    case hasKindRawScopedWith sig g mf wgc hmf of
        I.ImageTy (Is mf') Refl -> case hasKindRawScopedWith sig g mp wgc hmp of
            I.ImageTy (Is mp') Refl -> case sizeSubRawScopedWith sig g s1 wgc d1 of
                SizeSubRawScoped (I.ImageSizeSub (Is s1') Refl) _ -> case sizeSubRawScopedWith sig g s2 wgc d2 of
                    SizeSubRawScoped (I.ImageSizeSub (Is s2') Refl) (I.ImageTy (Is b2') Refl) ->
                        case sizeSubEnds sig g s1 d1 of
                            Is2 a2 _ -> case hasKindRawScopedWith sig g a2 wgc ha2 of
                                I.ImageTy (Is a2') Refl ->
                                    SizeSubRawScoped
                                        (I.ImageSizeSub (Is (I.SubFun tm mf' mp' s1' s2')) Refl)
                                        ( I.ImageTy
                                            ( Is
                                                ( I.TArr
                                                    tm
                                                    mf'
                                                    mp'
                                                    (I.TTypeHead SortType (I.TRepBoxed (I.TLevVal LevLifted)))
                                                    (I.TTypeHead SortType (I.TRepBoxed (I.TLevVal LevLifted)))
                                                    a2'
                                                    b2'
                                                )
                                            )
                                            Refl
                                        )
sizeSubRawScopedWith sig g (SubDelay s i k f h le pw) wgc (SSubDelay _ hmf2 hi hk hf hh dle dpw) =
    case kindOfD sig g h hh of
        Is kh -> case kh of
            KFun mf2 _ _ -> case hasKindRawScopedWith sig g mf2 wgc hmf2 of
                I.ImageTy (Is mf2') Refl -> case hasKindRawScopedWith sig g i wgc hi of
                    I.ImageTy (Is i') Refl -> case hasKindRawScopedWith sig g k wgc hk of
                        kImg@(I.ImageTy (Is k') Refl) -> case hasKindRawScopedWith sig g f wgc hf of
                            I.ImageTy (Is f') Refl -> case hasKindRawScopedWith sig g h wgc hh of
                                I.ImageTy (Is h') Refl -> case sizeOrdRawScopedWith sig g le wgc dle of
                                    I.ImageSizeOrd (Is le') Refl -> case shiftImageTy kImg of
                                        I.ImageTy (Is ks') Refl ->
                                            case sizeSubRawScopedWith
                                                sig
                                                ( ESizeOrd (TSizeLt s (TVar Zero) (shiftTy Zero k))
                                                    : EType (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TSize)
                                                    : g
                                                )
                                                pw
                                                ( WCRExtend
                                                    (WERSizeOrd (I.ImageTy (Is (I.TSizeLt s (I.TVar FZ) ks')) Refl))
                                                    (WCRExtend (WERType (I.ImageK (Is (I.KTy (I.IKClassVal (I.TTypeHead SortType (I.TRepBoxed (I.TLevVal LevLifted)))) I.TSize)) Refl)) wgc)
                                                )
                                                dpw of
                                                SizeSubRawScoped (I.ImageSizeSub (Is pw') Refl) _ ->
                                                    SizeSubRawScoped
                                                        (I.ImageSizeSub (Is (I.SubDelay s i' k' f' h' le' pw')) Refl)
                                                        (I.ImageTy (Is (I.TDelayed s mf2' k' h')) Refl)
sizeSubRawScopedWith sig g (SubCov s d pre post i j ev) wgc (SSubCov _ _ _ hk1 hk2 hi hj _ dev) =
    case applyTyArgsExtract (TCon d) (appendTys pre (i : post)) (hasKindRawScopedWith sig g (tConApp d (appendTys pre (i : post))) wgc hk1) of
        (_, args1Img) -> case splitAppendImageTys pre i post args1Img of
            (I.ImageTys (Is pre') Refl, I.ImageTys (Is post') Refl) -> case hasKindRawScopedWith sig g i wgc hi of
                I.ImageTy (Is i') Refl -> case hasKindRawScopedWith sig g j wgc hj of
                    I.ImageTy (Is j') Refl -> case sizeOrdRawScopedWith sig g ev wgc dev of
                        I.ImageSizeOrd (Is ev') Refl ->
                            SizeSubRawScoped
                                (I.ImageSizeSub (Is (I.SubCov s d pre' post' i' j' ev')) Refl)
                                (hasKindRawScopedWith sig g (tConApp d (appendTys pre (j : post))) wgc hk2)
sizeSubRawScopedWith sig g (SubContra s d pre post i j ev) wgc (SSubContra _ _ _ hk1 hk2 hi hj _ dev) =
    case applyTyArgsExtract (TCon d) (appendTys pre (i : post)) (hasKindRawScopedWith sig g (tConApp d (appendTys pre (i : post))) wgc hk1) of
        (_, args1Img) -> case splitAppendImageTys pre i post args1Img of
            (I.ImageTys (Is pre') Refl, I.ImageTys (Is post') Refl) -> case hasKindRawScopedWith sig g i wgc hi of
                I.ImageTy (Is i') Refl -> case hasKindRawScopedWith sig g j wgc hj of
                    I.ImageTy (Is j') Refl -> case sizeOrdRawScopedWith sig g ev wgc dev of
                        I.ImageSizeOrd (Is ev') Refl ->
                            SizeSubRawScoped
                                (I.ImageSizeSub (Is (I.SubContra s d pre' post' i' j' ev')) Refl)
                                (hasKindRawScopedWith sig g (tConApp d (appendTys pre (j : post))) wgc hk2)

closeCoSlotsRawScopedWith ::
    foreach (sig :: Sig) (g :: List Entry) (plan :: List CloseCoSlot) ->
    WfCtxRawScoped g ->
    CloseCoSlotsOk sig g k x pre post slots plan ->
    ImageCloseCoSlots (I.Bounds (lenCtx g) (lenCtx g)) plan
closeCoSlotsRawScopedWith _ _ [] _ CCSNil = ImageCloseCoSlots (Is []) Refl
closeCoSlotsRawScopedWith sig g (CCSlotFresh : plan) wgc (CCSPrim rest) =
    case closeCoSlotsRawScopedWith sig g plan wgc rest of
        ImageCloseCoSlots (Is plan') Refl -> ImageCloseCoSlots (Is (I.CCSlotFresh : plan')) Refl
closeCoSlotsRawScopedWith sig g (CCSlotFresh : plan) wgc (CCSFieldFresh _ _ _ _ rest) =
    case closeCoSlotsRawScopedWith sig g plan wgc rest of
        ImageCloseCoSlots (Is plan') Refl -> ImageCloseCoSlots (Is (I.CCSlotFresh : plan')) Refl
closeCoSlotsRawScopedWith sig g (CCSlotClose tgt : plan) wgc (CCSFieldClose _ _ _ dok _ _ rest) =
    case closeCoTargetRawScopedWith sig g tgt wgc dok of
        CloseCoTargetRawScoped (ImageCloseCoTarget (Is tgt') Refl) _ ->
            case closeCoSlotsRawScopedWith sig g plan wgc rest of
                ImageCloseCoSlots (Is plan') Refl -> ImageCloseCoSlots (Is (I.CCSlotClose tgt' : plan')) Refl

closeCoConsRawScopedWith ::
    foreach (sig :: Sig) (g :: List Entry) (cs :: List Con) (plans :: List (List CloseCoSlot)) ->
    WfCtxRawScoped g ->
    CloseCoConsOk sig g x pre post cs plans ->
    ImageCloseCoPlans (I.Bounds (lenCtx g) (lenCtx g)) plans
closeCoConsRawScopedWith _ _ [] [] _ CCCNil = ImageCloseCoPlans (Is []) Refl
closeCoConsRawScopedWith sig g (MkCon slots : cs) (_ : plans) wgc (CCCConsFresh _ rest) =
    case allFreshPlanImage @(lenCtx g) @(lenCtx g) slots of
        ImageCloseCoSlots (Is p') Refl -> case closeCoConsRawScopedWith sig g cs plans wgc rest of
            ImageCloseCoPlans (Is ps') Refl -> ImageCloseCoPlans (Is (p' : ps')) Refl
closeCoConsRawScopedWith sig g (_ : cs) (plan : plans) wgc (CCCConsFields ok rest) =
    case closeCoSlotsRawScopedWith sig g plan wgc ok of
        ImageCloseCoSlots (Is p') Refl -> case closeCoConsRawScopedWith sig g cs plans wgc rest of
            ImageCloseCoPlans (Is ps') Refl -> ImageCloseCoPlans (Is (p' : ps')) Refl

closeCoTargetRawScopedWith ::
    foreach (sig :: Sig) (g :: List Entry) (tgt :: CloseCoTarget) ->
    WfCtxRawScoped g ->
    CloseCoTargetOk sig g tgt ->
    CloseCoTargetRawScoped g tgt
closeCoTargetRawScopedWith sig g (CCTCon d pre post plans) wgc (CCTOkCon ld _ _ kInf _ cok) =
    let kInfImg = hasKindRawScopedWith sig g (tConApp d (appendTys pre (TSizeInfty : post))) wgc kInf
     in case applyTyArgsExtract (TCon d) (appendTys pre (TSizeInfty : post)) kInfImg of
            (_, argsImg) -> case splitAppendImageTys pre TSizeInfty post argsImg of
                (I.ImageTys (Is pre') Refl, I.ImageTys (Is post') Refl) -> case lookupVal sig ld of
                    Is (MkCoDecl _ cs) -> case closeCoConsRawScopedWith sig g cs plans wgc cok of
                        ImageCloseCoPlans (Is plans') Refl ->
                            CloseCoTargetRawScoped (ImageCloseCoTarget (Is (I.CCTCon d pre' post' plans')) Refl) kInfImg
closeCoTargetRawScopedWith sig g (CCTDelay mf fn) wgc (CCTOkDelay hmf hfn) =
    case hasKindRawScopedWith sig g mf wgc hmf of
        I.ImageTy (Is mf') Refl -> case hasKindRawScopedWith sig g fn wgc hfn of
            I.ImageTy (Is fn') Refl ->
                CloseCoTargetRawScoped
                    (ImageCloseCoTarget (Is (I.CCTDelay mf' fn')) Refl)
                    (I.ImageTy (Is (I.TDelayed SortExtSize mf' I.TSizeInfty fn')) Refl)
closeCoTargetRawScopedWith sig g (CCTArr tm mf mp a tgt) wgc (CCTOkArr hmf hmp ha dok) =
    case hasKindRawScopedWith sig g mf wgc hmf of
        I.ImageTy (Is mf') Refl -> case hasKindRawScopedWith sig g mp wgc hmp of
            I.ImageTy (Is mp') Refl -> case hasKindRawScopedWith sig g a wgc ha of
                I.ImageTy (Is a') Refl -> case closeCoTargetRawScopedWith sig g tgt wgc dok of
                    CloseCoTargetRawScoped (ImageCloseCoTarget (Is tgt') Refl) (I.ImageTy (Is r') Refl) ->
                        CloseCoTargetRawScoped
                            (ImageCloseCoTarget (Is (I.CCTArr tm mf' mp' a' tgt')) Refl)
                            ( I.ImageTy
                                ( Is
                                    ( I.TArr
                                        tm
                                        mf'
                                        mp'
                                        (I.TTypeHead SortType (I.TRepBoxed (I.TLevVal LevLifted)))
                                        (I.TTypeHead SortType (I.TRepBoxed (I.TLevVal LevLifted)))
                                        a'
                                        r'
                                    )
                                )
                                Refl
                            )

hasTypeRawScopedWith ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) ->
    WfCtxRawScoped g ->
    HasTypeM em sig g e a ->
    HasTypeRawScoped g e a
hasTypeRawScopedWith _ _ (EVar _) wgc (TyVar l) = case lookupEntryPos l of
    I.Position i -> case lookupWfCtxRaw l wgc of
        WERTerm aImg -> HasTypeRawScoped (I.ImageE (Is (I.EVar i)) Refl) aImg
hasTypeRawScopedWith _ _ (EVar _) wgc (TyVarR l) = case lookupEntryPos l of
    I.Position i -> case lookupWfCtxRaw l wgc of
        WERRet aImg -> HasTypeRawScoped (I.ImageE (Is (I.EVar i)) Refl) aImg
hasTypeRawScopedWith _ _ (EVar _) wgc (TyVarTR l) = case lookupEntryPos l of
    I.Position i -> case lookupWfCtxRaw l wgc of
        WERRelevant aImg -> HasTypeRawScoped (I.ImageE (Is (I.EVar i)) Refl) aImg
hasTypeRawScopedWith sig g (ETy (TFam f args)) wgc (TyIdxFamily ld ka kr) =
    case kargsRawScopedWith sig g args wgc ka of
        I.ImageTys (Is args') Refl -> case lookupVal sig ld of
            Is (MkIdxFamilyDecl _ res _ _) ->
                HasTypeRawScoped
                    (I.ImageE (Is (I.ETy (I.TFam f args'))) Refl)
                    (hasKindRawScopedWith sig g (substParams (revTys args) res) wgc kr)
hasTypeRawScopedWith sig g (ETy t) wgc (TyRepIndex ri kt) =
    case hasKindRawScopedWith sig g t wgc kt of
        I.ImageTy (Is t') Refl -> case ri of
            IRILevVal -> case kt of
                KLevVal -> HasTypeRawScoped (I.ImageE (Is (I.ETy t')) Refl) (I.ImageTy (Is I.TLevity) Refl)
            IRIRepBoxed -> case kt of
                KRepBoxed _ -> HasTypeRawScoped (I.ImageE (Is (I.ETy t')) Refl) (I.ImageTy (Is I.TRuntimeRep) Refl)
            IRIRepScalar -> case kt of
                KRepScalar -> HasTypeRawScoped (I.ImageE (Is (I.ETy t')) Refl) (I.ImageTy (Is I.TRuntimeRep) Refl)
            IRIRepTuple -> case kt of
                KRepTuple _ -> HasTypeRawScoped (I.ImageE (Is (I.ETy t')) Refl) (I.ImageTy (Is I.TRuntimeRep) Refl)
            IRIRepSum -> case kt of
                KRepSum _ -> HasTypeRawScoped (I.ImageE (Is (I.ETy t')) Refl) (I.ImageTy (Is I.TRuntimeRep) Refl)
hasTypeRawScopedWith _ _ (EMatch m) _ TyMatch = HasTypeRawScoped (I.ImageE (Is (I.EMatch m)) Refl) (I.ImageTy (Is I.TMatchability) Refl)
hasTypeRawScopedWith _ _ EMultOne _ TyMultOne = HasTypeRawScoped (I.ImageE (Is I.EMultOne) Refl) (I.ImageTy (Is I.TMultiplicity) Refl)
hasTypeRawScopedWith _ _ EMultMany _ TyMultMany = HasTypeRawScoped (I.ImageE (Is I.EMultMany) Refl) (I.ImageTy (Is I.TMultiplicity) Refl)
hasTypeRawScopedWith sig g (EMultMul p q) wgc (TyMultMul dp dq) =
    case hasTypeRawScopedWith sig g p wgc dp of
        HasTypeRawScoped (I.ImageE (Is p') Refl) _ -> case hasTypeRawScopedWith sig g q wgc dq of
            HasTypeRawScoped (I.ImageE (Is q') Refl) _ ->
                HasTypeRawScoped (I.ImageE (Is (I.EMultMul p' q')) Refl) (I.ImageTy (Is I.TMultiplicity) Refl)
hasTypeRawScopedWith _ _ ESize0 _ TySize0 = HasTypeRawScoped (I.ImageE (Is I.ESize0) Refl) (I.ImageTy (Is I.TSize) Refl)
hasTypeRawScopedWith sig g (ESizeUp i) wgc (TySizeUp di) = case hasTypeRawScopedWith sig g i wgc di of
    HasTypeRawScoped (I.ImageE (Is i') Refl) _ -> HasTypeRawScoped (I.ImageE (Is (I.ESizeUp i')) Refl) (I.ImageTy (Is I.TSize) Refl)
hasTypeRawScopedWith sig g (ESizeMax i j) wgc (TySizeMax di dj) =
    case hasTypeRawScopedWith sig g i wgc di of
        HasTypeRawScoped (I.ImageE (Is i') Refl) _ -> case hasTypeRawScopedWith sig g j wgc dj of
            HasTypeRawScoped (I.ImageE (Is j') Refl) _ ->
                HasTypeRawScoped (I.ImageE (Is (I.ESizeMax i' j')) Refl) (I.ImageTy (Is I.TSize) Refl)
hasTypeRawScopedWith sig g (ESizeFin i) wgc (TySizeFin di) = case hasTypeRawScopedWith sig g i wgc di of
    HasTypeRawScoped (I.ImageE (Is i') Refl) _ -> HasTypeRawScoped (I.ImageE (Is (I.ESizeFin i')) Refl) (I.ImageTy (Is I.TExtSize) Refl)
hasTypeRawScopedWith _ _ ESizeInfty _ TySizeInfty = HasTypeRawScoped (I.ImageE (Is I.ESizeInfty) Refl) (I.ImageTy (Is I.TExtSize) Refl)
hasTypeRawScopedWith _ _ (ELit l) _ TyLit = HasTypeRawScoped (I.ImageE (Is (I.ELit l)) Refl) (I.ImageTy (Is (I.TPrim (litType l))) Refl)
hasTypeRawScopedWith sig g (ELam tm mp a body) wgc (TyLam hmp cr ha db _ rb) =
    case hasKindRawScopedWith sig g mp wgc hmp of
        I.ImageTy (Is mp') Refl -> case hasKindRawScopedWith sig g a wgc ha of
            aImg@(I.ImageTy (Is a') Refl) -> case kindOfD sig g a ha of
                Is (KTy KClassSort (TTypeHead s1 r1)) -> case concreteRepRawScoped (lenCtx g) (lenCtx g) r1 cr of
                    I.ImageTy (Is r1') Refl -> case typeOfD sig (ETerm a : g) body db of
                        Is b -> case runtimeHeadRawScopedWith sig g (lowerTy b) wgc rb of
                            I.ImageTy (Is h2') Refl -> case hasTypeRawScopedWith sig (ETerm a : g) body (WCRExtend (WERTerm aImg) wgc) db of
                                HasTypeRawScoped (I.ImageE (Is body') Refl) bImg -> case lowerTyImage bImg of
                                    I.ImageTy (Is lb') Refl ->
                                        HasTypeRawScoped
                                            (I.ImageE (Is (I.ELam tm mp' a' body')) Refl)
                                            (I.ImageTy (Is (I.TArr tm (I.TTm (I.EMatch Unmatchable)) mp' (I.TTypeHead s1 r1') h2' a' lb')) Refl)
hasTypeRawScopedWith sig g (ELamR tm vis mp a body) wgc (TyLamR hmp ha hb db) =
    case hasKindRawScopedWith sig g mp wgc hmp of
        mpImg@(I.ImageTy (Is mp') Refl) -> case hasKindRawScopedWith sig g a wgc ha of
            aImg@(I.ImageTy (Is a') Refl) -> case typeOfD sig (ERet a : g) body db of
                Is b ->
                    let wgc' = WCRExtend (WERRet aImg) wgc
                     in case hasKindRawScopedWith sig (ERet a : g) b wgc' hb of
                            bImg -> case hasTypeRawScopedWith sig (ERet a : g) body wgc' db of
                                HasTypeRawScoped (I.ImageE (Is body') Refl) _ ->
                                    HasTypeRawScoped
                                        (I.ImageE (Is (I.ELamR tm vis mp' a' body')) Refl)
                                        (mkRetFunImage tm vis mp a b mpImg aImg bImg)
hasTypeRawScopedWith sig g (EApp f e) wgc (TyApp df de) =
    case hasTypeRawScopedWith sig g f wgc df of
        HasTypeRawScoped (I.ImageE (Is f') Refl) fnImg -> case hasTypeRawScopedWith sig g e wgc de of
            HasTypeRawScoped (I.ImageE (Is e') Refl) _ ->
                HasTypeRawScoped (I.ImageE (Is (I.EApp f' e')) Refl) (invImageTArrCod fnImg)
hasTypeRawScopedWith sig g (EApp f e) wgc (TyAppR df de) =
    case hasTypeRawScopedWith sig g f wgc df of
        HasTypeRawScoped (I.ImageE (Is f') Refl) fnImg -> case hasTypeRawScopedWith sig g e wgc de of
            HasTypeRawScoped eImg@(I.ImageE (Is e') Refl) _ ->
                HasTypeRawScoped (I.ImageE (Is (I.EApp f' e')) Refl) (instTmImage (invImageTPiBody fnImg) eImg)
hasTypeRawScopedWith sig g (ETLam tm k body) wgc (TyTLam wk hb db) =
    case wfKindRawScopedWith sig g k wgc wk of
        kImg@(I.ImageK (Is k') Refl) -> case typeOfD sig (EType k : g) body db of
            Is b ->
                let wgc' = WCRExtend (WERType kImg) wgc
                 in case hasKindRawScopedWith sig (EType k : g) b wgc' hb of
                        I.ImageTy (Is b') Refl -> case hasTypeRawScopedWith sig (EType k : g) body wgc' db of
                            HasTypeRawScoped (I.ImageE (Is body') Refl) _ ->
                                HasTypeRawScoped
                                    (I.ImageE (Is (I.ETLam tm k' body')) Refl)
                                    (I.ImageTy (Is (I.TAll tm (I.TTm (I.EMatch Unmatchable)) k' b')) Refl)
hasTypeRawScopedWith sig g (ETApp e t) wgc (TyTApp de ht) =
    case hasTypeRawScopedWith sig g e wgc de of
        HasTypeRawScoped (I.ImageE (Is e') Refl) fnImg -> case hasKindRawScopedWith sig g t wgc ht of
            tImg@(I.ImageTy (Is t') Refl) ->
                HasTypeRawScoped (I.ImageE (Is (I.ETApp e' t')) Refl) (instTyImage (invImageTAllBody fnImg) tImg)
hasTypeRawScopedWith sig g (ECoLam t1 t2 body) wgc (TyCoLam wrk1 wrk2 ht1 ht2 hb db) =
    case kindOfD sig g t1 ht1 of
        Is k1 -> case kindOfD sig g t2 ht2 of
            Is k2 -> case wfResultKindRawScoped sig g k1 wgc wrk1 of
                I.ImageK (Is k1') Refl -> case wfResultKindRawScoped sig g k2 wgc wrk2 of
                    I.ImageK (Is k2') Refl -> case hasKindRawScopedWith sig g t1 wgc ht1 of
                        t1Img@(I.ImageTy (Is t1') Refl) -> case hasKindRawScopedWith sig g t2 wgc ht2 of
                            t2Img@(I.ImageTy (Is t2') Refl) -> case typeOfD sig (ECoer t1 t2 : g) body db of
                                Is b ->
                                    let wgc' = WCRExtend (WERNom t1Img t2Img) wgc
                                     in case hasKindRawScopedWith sig (ECoer t1 t2 : g) b wgc' hb of
                                            I.ImageTy (Is b') Refl -> case hasTypeRawScopedWith sig (ECoer t1 t2 : g) body wgc' db of
                                                HasTypeRawScoped (I.ImageE (Is body') Refl) _ ->
                                                    HasTypeRawScoped
                                                        (I.ImageE (Is (I.ECoLam t1' t2' body')) Refl)
                                                        (I.ImageTy (Is (I.TCoArr k1' k2' t1' t2' b')) Refl)
hasTypeRawScopedWith sig g (ECoLamR t1 t2 body) wgc (TyCoLamR ht1 ht2 hb db) =
    case hasKindRawScopedWith sig g t1 wgc ht1 of
        t1Img@(I.ImageTy (Is t1') Refl) -> case hasKindRawScopedWith sig g t2 wgc ht2 of
            t2Img@(I.ImageTy (Is t2') Refl) -> case typeOfD sig (ECoerR t1 t2 : g) body db of
                Is b ->
                    let wgc' = WCRExtend (WERRep t1Img t2Img) wgc
                     in case hasKindRawScopedWith sig (ECoerR t1 t2 : g) b wgc' hb of
                            I.ImageTy (Is b') Refl -> case hasTypeRawScopedWith sig (ECoerR t1 t2 : g) body wgc' db of
                                HasTypeRawScoped (I.ImageE (Is body') Refl) _ ->
                                    HasTypeRawScoped
                                        (I.ImageE (Is (I.ECoLamR t1' t2' body')) Refl)
                                        (I.ImageTy (Is (I.TCoArrR t1' t2' b')) Refl)
hasTypeRawScopedWith sig g (EPack sc w e) wgc (TyPack hsc hw de) =
    case hasKindRawScopedWith sig g sc wgc hsc of
        scImg@(I.ImageTy (Is sc') Refl) -> case hasKindRawScopedWith sig g w wgc hw of
            I.ImageTy (Is w') Refl -> case hasTypeRawScopedWith sig g e wgc de of
                HasTypeRawScoped (I.ImageE (Is e') Refl) _ ->
                    HasTypeRawScoped (I.ImageE (Is (I.EPack sc' w' e')) Refl) scImg
hasTypeRawScopedWith sig g (EUnpack mp sc@(TExists _ k b) p r body) wgc (TyUnpack hmp _ hsc dp db) =
    case hasKindRawScopedWith sig g mp wgc hmp of
        I.ImageTy (Is mp') Refl -> case hasKindRawScopedWith sig g sc wgc hsc of
            scImg@(I.ImageTy (Is sc') Refl) -> case hasTypeRawScopedWith sig g p wgc dp of
                HasTypeRawScoped (I.ImageE (Is p') Refl) _ -> case invImageTExists scImg of
                    (kImg, bImg) ->
                        let wgc' = WCRExtend (WERTerm bImg) (WCRExtend (WERType kImg) wgc)
                         in case hasTypeRawScopedWith sig (ETerm b : EType k : g) body wgc' db of
                                HasTypeRawScoped (I.ImageE (Is body') Refl) rSSImg ->
                                    case unShiftImageTy r (unShiftImageTy (shiftTy Zero r) rSSImg) of
                                        rImg@(I.ImageTy (Is r') Refl) ->
                                            HasTypeRawScoped (I.ImageE (Is (I.EUnpack mp' sc' p' r' body')) Refl) rImg
hasTypeRawScopedWith sig g (EPrivateField sc orig cur) wgc (TyPrivateField _ hsc dOrig dCur _) =
    case hasKindRawScopedWith sig g sc wgc hsc of
        scImg@(I.ImageTy (Is sc') Refl) -> case hasTypeRawScopedWith sig g orig wgc dOrig of
            HasTypeRawScoped (I.ImageE (Is orig') Refl) _ -> case hasTypeRawScopedWith sig g cur wgc dCur of
                HasTypeRawScoped (I.ImageE (Is cur') Refl) _ -> case invImageTExists scImg of
                    (_, bImg) ->
                        HasTypeRawScoped
                            (I.ImageE (Is (I.EPrivateField sc' orig' cur')) Refl)
                            (instTyImage bImg (I.ImageTy (Is (I.THidden orig')) Refl))
hasTypeRawScopedWith sig g (EObservedCase sc@(TExists _ k _) orig cur r arms) wgc (TyObservedCase (Is d) (Is ts) hsc dOrig dCur _ _ _ hr da) =
    case hasKindRawScopedWith sig g sc wgc hsc of
        scImg@(I.ImageTy (Is sc') Refl) -> case hasTypeRawScopedWith sig g orig wgc dOrig of
            HasTypeRawScoped (I.ImageE (Is orig') Refl) _ -> case hasTypeRawScopedWith sig g cur wgc dCur of
                HasTypeRawScoped (I.ImageE (Is cur') Refl) _ -> case runtimeRawScopedWith sig g r wgc hr of
                    rImg@(I.ImageTy (Is r') Refl) -> case invImageTExists scImg of
                        (kImg, bImg) ->
                            let wgc' = WCRExtend (WERTerm bImg) (WCRExtend (WERType kImg) wgc)
                             in case altsRawScopedWith sig (ETerm (tConApp d ts) : EType k : g) arms wgc' da of
                                    I.ImageEs (Is arms') Refl ->
                                        HasTypeRawScoped (I.ImageE (Is (I.EObservedCase sc' orig' cur' r' arms')) Refl) rImg
hasTypeRawScopedWith sig g (EObservedField _ cur terminal) wgc (TyObservedField pw dCur dTerm _) =
    case hasTypeRawScopedWith sig g cur wgc dCur of
        HasTypeRawScoped (I.ImageE (Is cur') Refl) scImg@(I.ImageTy (Is sc') Refl) ->
            case hasTypeRawScopedWith sig g terminal wgc dTerm of
                HasTypeRawScoped termImg@(I.ImageE (Is term') Refl) _ -> case invImageTExists scImg of
                    (k2Img, b2Img) ->
                        let wImg = case pw of
                                BareWitness _ -> invImageEPackWitness termImg
                                CastWitness _ _ -> case invImageECastRPack termImg of
                                    CastPackParts k1Img w0Img (I.ImageE (Is pkg') Refl) (I.ImageRCo (Is co') Refl) ->
                                        case (packMarkerImage k1Img, packMarkerImage k2Img) of
                                            (I.ImageTy (Is m1') Refl, I.ImageTy (Is m2') Refl) ->
                                                adjustPackWitnessImage k2Img w0Img (I.ImageRCo (Is (I.RCoPackPush m1' m2' pkg' co')) Refl)
                         in HasTypeRawScoped (I.ImageE (Is (I.EObservedField sc' cur' term')) Refl) (instTyImage b2Img wImg)
hasTypeRawScopedWith sig g (EUnpackNested sc@(TExists _ k1 (TExists _ k2 _)) pkg r arms) wgc (TyUnpackNested _ _ hsc dp _ _ hr da) =
    case hasKindRawScopedWith sig g sc wgc hsc of
        scImg@(I.ImageTy (Is sc') Refl) -> case hasTypeRawScopedWith sig g pkg wgc dp of
            HasTypeRawScoped (I.ImageE (Is pkg') Refl) _ -> case runtimeRawScopedWith sig g r wgc hr of
                rImg@(I.ImageTy (Is r') Refl) -> case invImageTExists scImg of
                    (k1Img, innerImg) -> case invImageTExists innerImg of
                        (k2Img, _) ->
                            let wgc' = WCRExtend (WERType k2Img) (WCRExtend (WERType k1Img) wgc)
                             in case altsRawScopedWith sig (EType k2 : EType k1 : g) arms wgc' da of
                                    I.ImageEs (Is arms') Refl ->
                                        HasTypeRawScoped (I.ImageE (Is (I.EUnpackNested sc' pkg' r' arms')) Refl) rImg
hasTypeRawScopedWith sig g (EUnpackCase sc@(TExists _ k _) pkg r arms) wgc (TyUnpackCase _ _ hsc dp _ _ hr da) =
    case hasKindRawScopedWith sig g sc wgc hsc of
        scImg@(I.ImageTy (Is sc') Refl) -> case hasTypeRawScopedWith sig g pkg wgc dp of
            HasTypeRawScoped (I.ImageE (Is pkg') Refl) _ -> case runtimeRawScopedWith sig g r wgc hr of
                rImg@(I.ImageTy (Is r') Refl) -> case invImageTExists scImg of
                    (kImg, _) -> case altsRawScopedWith sig (EType k : g) arms (WCRExtend (WERType kImg) wgc) da of
                        I.ImageEs (Is arms') Refl ->
                            HasTypeRawScoped (I.ImageE (Is (I.EUnpackCase sc' pkg' r' arms')) Refl) rImg
hasTypeRawScopedWith sig g (EUnpackPack mp sc@(TExists _ k b) w payload body) wgc (TyUnpackPack hmp (Is r) (TyPack hsc hw dp) db) =
    case hasKindRawScopedWith sig g mp wgc hmp of
        I.ImageTy (Is mp') Refl -> case hasKindRawScopedWith sig g sc wgc hsc of
            scImg@(I.ImageTy (Is sc') Refl) -> case hasKindRawScopedWith sig g w wgc hw of
                I.ImageTy (Is w') Refl -> case hasTypeRawScopedWith sig g payload wgc dp of
                    HasTypeRawScoped (I.ImageE (Is payload') Refl) _ -> case invImageTExists scImg of
                        (kImg, bImg) ->
                            let wgc' = WCRExtend (WERTerm bImg) (WCRExtend (WERType kImg) wgc)
                             in case hasTypeRawScopedWith sig (ETerm b : EType k : g) body wgc' db of
                                    HasTypeRawScoped (I.ImageE (Is body') Refl) rSSImg ->
                                        HasTypeRawScoped
                                            (I.ImageE (Is (I.EUnpackPack mp' sc' w' payload' body')) Refl)
                                            (unShiftImageTy r (unShiftImageTy (shiftTy Zero r) rSSImg))
hasTypeRawScopedWith sig g (ECoApp f co) wgc (TyCoApp df dco) =
    case hasTypeRawScopedWith sig g f wgc df of
        HasTypeRawScoped (I.ImageE (Is f') Refl) fnImg -> case coRawScopedWith sig g co wgc dco of
            coImg@(I.ImageCo (Is co') Refl) ->
                HasTypeRawScoped (I.ImageE (Is (I.ECoApp f' co')) Refl) (instCoImage (invImageTCoArrBody fnImg) coImg)
hasTypeRawScopedWith sig g (ECoAppR f co) wgc (TyCoAppR df dco) =
    case hasTypeRawScopedWith sig g f wgc df of
        HasTypeRawScoped (I.ImageE (Is f') Refl) fnImg -> case rcoRawScopedWith sig g co wgc dco of
            coImg@(I.ImageRCo (Is co') Refl) ->
                HasTypeRawScoped (I.ImageE (Is (I.ECoAppR f' co')) Refl) (instRCoImage (invImageTCoArrRBody fnImg) coImg)
hasTypeRawScopedWith sig g (ECast e co) wgc (TyCast de dco rt2) =
    case hasTypeRawScopedWith sig g e wgc de of
        HasTypeRawScoped (I.ImageE (Is e') Refl) _ -> case coRawScopedWith sig g co wgc dco of
            I.ImageCo (Is co') Refl -> case coEnds sig g co dco of
                Is2 _ t2 -> HasTypeRawScoped (I.ImageE (Is (I.ECast e' co')) Refl) (runtimeRawScopedWith sig g t2 wgc rt2)
hasTypeRawScopedWith sig g (ECastR e rco) wgc (TyCastR de drco rt2) =
    case hasTypeRawScopedWith sig g e wgc de of
        HasTypeRawScoped (I.ImageE (Is e') Refl) _ -> case rcoRawScopedWith sig g rco wgc drco of
            I.ImageRCo (Is rco') Refl -> case rcoEnds sig g rco drco of
                Is2 _ t2 -> HasTypeRawScoped (I.ImageE (Is (I.ECastR e' rco')) Refl) (runtimeRawScopedWith sig g t2 wgc rt2)
hasTypeRawScopedWith sig g (ESubMult e sc) wgc (TySubMult de dsc) =
    case hasTypeRawScopedWith sig g e wgc de of
        HasTypeRawScoped (I.ImageE (Is e') Refl) t1Img -> case subMultRawScopedWith sig g sc wgc t1Img dsc of
            SubMultRawScoped (I.ImageSubMultCo (Is sc') Refl) t2Img ->
                HasTypeRawScoped (I.ImageE (Is (I.ESubMult e' sc')) Refl) t2Img
hasTypeRawScopedWith sig g (ECon d i ts ord xs kos es) wgc (TyCon _ _ ka slOk) =
    case kargsRawScopedWith sig g ts wgc ka of
        tsImg@(I.ImageTys (Is ts') Refl) -> case slotsRawScopedWith sig g xs kos es wgc slOk of
            SlotsRawScoped (I.ImageTys (Is xs') Refl) (I.ImageRArgs (Is kos') Refl) (I.ImageEs (Is es') Refl) ->
                HasTypeRawScoped (I.ImageE (Is (I.ECon d i ts' ord xs' kos' es')) Refl) (tConAppImage d tsImg)
hasTypeRawScopedWith sig g (ECaseMatch e r m u) wgc (TyCaseMatch de hr dm du) =
    case hasTypeRawScopedWith sig g e wgc de of
        HasTypeRawScoped (I.ImageE (Is e') Refl) _ -> case runtimeRawScopedWith sig g r wgc hr of
            rImg@(I.ImageTy (Is r') Refl) -> case hasTypeRawScopedWith sig g m wgc dm of
                HasTypeRawScoped (I.ImageE (Is m') Refl) _ -> case hasTypeRawScopedWith sig g u wgc du of
                    HasTypeRawScoped (I.ImageE (Is u') Refl) _ ->
                        HasTypeRawScoped (I.ImageE (Is (I.ECaseMatch e' r' m' u')) Refl) rImg
hasTypeRawScopedWith sig g (ESolo e) wgc (TySolo hf de) =
    case hasTypeRawScopedWith sig g e wgc de of
        HasTypeRawScoped (I.ImageE (Is e') Refl) _ -> case typeOfD sig g e de of
            Is f -> case hasKindRawScopedWith sig g f wgc hf of
                I.ImageTy (Is f') Refl -> HasTypeRawScoped (I.ImageE (Is (I.ESolo e')) Refl) (I.ImageTy (Is (I.TSolo f')) Refl)
hasTypeRawScopedWith sig g (ECaseSolo e arm) wgc (TyCaseSolo _ de da hr) =
    case hasTypeRawScopedWith sig g e wgc de of
        HasTypeRawScoped (I.ImageE (Is e') Refl) _ -> case hasTypeRawScopedWith sig g arm wgc da of
            HasTypeRawScoped (I.ImageE (Is arm') Refl) _ -> case typeOfD sig g arm da of
                Is (TArr _ _ _ _ _ _ r) -> HasTypeRawScoped (I.ImageE (Is (I.ECaseSolo e' arm')) Refl) (runtimeRawScopedWith sig g r wgc hr)
hasTypeRawScopedWith sig g (EIntAdd w a b) wgc (TyIntAdd da db) =
    case hasTypeRawScopedWith sig g a wgc da of
        HasTypeRawScoped (I.ImageE (Is a') Refl) _ -> case hasTypeRawScopedWith sig g b wgc db of
            HasTypeRawScoped (I.ImageE (Is b') Refl) _ ->
                HasTypeRawScoped (I.ImageE (Is (I.EIntAdd w a' b')) Refl) (I.ImageTy (Is (I.TPrim PInt)) Refl)
hasTypeRawScopedWith sig g (EPrimOp1 w op a) wgc (TyPrimOp1 da) =
    case hasTypeRawScopedWith sig g a wgc da of
        HasTypeRawScoped (I.ImageE (Is a') Refl) _ ->
            HasTypeRawScoped (I.ImageE (Is (I.EPrimOp1 w op a')) Refl) (I.ImageTy (Is (I.TPrim (primOp1ResTy op))) Refl)
hasTypeRawScopedWith sig g (EPrimOp2 w op a b) wgc (TyPrimOp2 da db) =
    case hasTypeRawScopedWith sig g a wgc da of
        HasTypeRawScoped (I.ImageE (Is a') Refl) _ -> case hasTypeRawScopedWith sig g b wgc db of
            HasTypeRawScoped (I.ImageE (Is b') Refl) _ ->
                HasTypeRawScoped (I.ImageE (Is (I.EPrimOp2 w op a' b')) Refl) (I.ImageTy (Is (I.TPrim (primOp2ResTy op))) Refl)
hasTypeRawScopedWith sig g (EUTuple rs ts es) wgc (TyUTuple uts) =
    case utupleExprsRawScopedWith sig g rs ts es wgc uts of
        ((I.ImageTys (Is rs') Refl, I.ImageTys (Is ts') Refl), I.ImageEs (Is es') Refl) ->
            HasTypeRawScoped (I.ImageE (Is (I.EUTuple rs' ts' es')) Refl) (I.ImageTy (Is (I.TUnboxedTuple rs' ts')) Refl)
hasTypeRawScopedWith sig g (ECaseUTuple e r arm) wgc (TyCaseUTuple de _ hr da) =
    case hasTypeRawScopedWith sig g e wgc de of
        HasTypeRawScoped (I.ImageE (Is e') Refl) _ -> case runtimeRawScopedWith sig g r wgc hr of
            rImg@(I.ImageTy (Is r') Refl) -> case hasTypeRawScopedWith sig g arm wgc da of
                HasTypeRawScoped (I.ImageE (Is arm') Refl) _ ->
                    HasTypeRawScoped (I.ImageE (Is (I.ECaseUTuple e' r' arm')) Refl) rImg
hasTypeRawScopedWith sig g (EUSum rs ts i e) wgc (TyUSum kts _ de) =
    case kutupleTysRawScopedWith sig g rs ts wgc kts of
        (I.ImageTys (Is rs') Refl, I.ImageTys (Is ts') Refl) -> case hasTypeRawScopedWith sig g e wgc de of
            HasTypeRawScoped (I.ImageE (Is e') Refl) _ ->
                HasTypeRawScoped (I.ImageE (Is (I.EUSum rs' ts' i e')) Refl) (I.ImageTy (Is (I.TUnboxedSum rs' ts')) Refl)
hasTypeRawScopedWith sig g (ECaseUSum e r arms) wgc (TyCaseUSum de _ hr da) =
    case hasTypeRawScopedWith sig g e wgc de of
        HasTypeRawScoped (I.ImageE (Is e') Refl) _ -> case runtimeRawScopedWith sig g r wgc hr of
            rImg@(I.ImageTy (Is r') Refl) -> case usumAltsRawScopedWith sig g arms wgc da of
                I.ImageEs (Is arms') Refl ->
                    HasTypeRawScoped (I.ImageE (Is (I.ECaseUSum e' r' arms')) Refl) rImg
hasTypeRawScopedWith sig g (ECaseLit e r ks arms def) wgc (TyCaseLit de hr _ ds df) =
    case hasTypeRawScopedWith sig g e wgc de of
        HasTypeRawScoped (I.ImageE (Is e') Refl) _ -> case runtimeRawScopedWith sig g r wgc hr of
            rImg@(I.ImageTy (Is r') Refl) -> case typeOfD sig g e de of
                Is (TPrim p) ->
                    let wgc' = WCRExtend (WERTerm (I.ImageTy (Is (I.TPrim p)) Refl)) wgc
                     in case litBranchesRawScopedWith sig (ETerm (TPrim p) : g) arms wgc' ds of
                            I.ImageEs (Is arms') Refl -> case hasTypeRawScopedWith sig (ETerm (TPrim p) : g) def wgc' df of
                                HasTypeRawScoped (I.ImageE (Is def') Refl) _ ->
                                    HasTypeRawScoped (I.ImageE (Is (I.ECaseLit e' r' ks arms' def')) Refl) rImg
hasTypeRawScopedWith sig g (ECase q e r alts) wgc (TyCase hq de _ _ hr da) =
    case hasKindRawScopedWith sig g q wgc hq of
        I.ImageTy (Is q') Refl -> case hasTypeRawScopedWith sig g e wgc de of
            HasTypeRawScoped (I.ImageE (Is e') Refl) _ -> case runtimeRawScopedWith sig g r wgc hr of
                rImg@(I.ImageTy (Is r') Refl) -> case altsRawScopedWith sig g alts wgc da of
                    I.ImageEs (Is alts') Refl -> HasTypeRawScoped (I.ImageE (Is (I.ECase q' e' r' alts')) Refl) rImg
hasTypeRawScopedWith sig g (ECaseR q i e co r alts) wgc (TyCaseR hq de hi dco _ _ hr da) =
    case hasKindRawScopedWith sig g q wgc hq of
        I.ImageTy (Is q') Refl -> case hasKindRawScopedWith sig g i wgc hi of
            I.ImageTy (Is i') Refl -> case hasTypeRawScopedWith sig g e wgc de of
                HasTypeRawScoped (I.ImageE (Is e') Refl) _ -> case coRawScopedWith sig g co wgc dco of
                    I.ImageCo (Is co') Refl -> case hasKindRawScopedWith sig g r wgc hr of
                        rImg@(I.ImageTy (Is r') Refl) -> case altsRRawScopedWith sig g alts wgc da of
                            I.ImageEs (Is alts') Refl -> HasTypeRawScoped (I.ImageE (Is (I.ECaseR q' i' e' co' r' alts')) Refl) rImg
hasTypeRawScopedWith sig g (ELet mp a e b) wgc (TyLet hmp ha de db _ _) =
    case hasKindRawScopedWith sig g mp wgc hmp of
        I.ImageTy (Is mp') Refl -> case hasKindRawScopedWith sig g a wgc ha of
            aImg@(I.ImageTy (Is a') Refl) -> case hasTypeRawScopedWith sig g e wgc de of
                HasTypeRawScoped (I.ImageE (Is e') Refl) _ -> case hasTypeRawScopedWith sig (ETerm a : g) b (WCRExtend (WERTerm aImg) wgc) db of
                    HasTypeRawScoped (I.ImageE (Is b') Refl) rImg ->
                        HasTypeRawScoped (I.ImageE (Is (I.ELet mp' a' e' b')) Refl) (lowerTyImage rImg)
hasTypeRawScopedWith sig g (EFix a e) wgc (TyFix ha de) =
    case hasKindRawScopedWith sig g a wgc ha of
        aImg@(I.ImageTy (Is a') Refl) -> case hasTypeRawScopedWith sig (ETerm a : g) e (WCRExtend (WERTerm aImg) wgc) de of
            HasTypeRawScoped (I.ImageE (Is e') Refl) _ -> HasTypeRawScoped (I.ImageE (Is (I.EFix a' e')) Refl) aImg
hasTypeRawScopedWith sig g (EAbsurd r co) wgc (TyAbsurd dco _ hr) =
    case runtimeRawScopedWith sig g r wgc hr of
        rImg@(I.ImageTy (Is r') Refl) -> case coRawScopedWith sig g co wgc dco of
            I.ImageCo (Is co') Refl -> HasTypeRawScoped (I.ImageE (Is (I.EAbsurd r' co')) Refl) rImg
hasTypeRawScopedWith sig g (ESizeOrdLam p e) wgc (TySizeOrdLam _ hp (Is r) hr de) =
    case hasKindRawScopedWith sig g p wgc hp of
        pImg@(I.ImageTy (Is p') Refl) -> case hasKindRawScopedWith sig g r wgc hr of
            I.ImageTy (Is r') Refl -> case hasTypeRawScopedWith sig (ESizeOrd p : g) e (WCRExtend (WERSizeOrd pImg) wgc) de of
                HasTypeRawScoped (I.ImageE (Is e') Refl) _ ->
                    HasTypeRawScoped (I.ImageE (Is (I.ESizeOrdLam p' e')) Refl) (I.ImageTy (Is (I.TSizeArr p' r')) Refl)
hasTypeRawScopedWith sig g (ESizeSubLam a b e) wgc (TySizeSubLam ha hb (Is r) hr de) =
    case hasKindRawScopedWith sig g a wgc ha of
        aImg@(I.ImageTy (Is a') Refl) -> case hasKindRawScopedWith sig g b wgc hb of
            bImg@(I.ImageTy (Is b') Refl) -> case hasKindRawScopedWith sig g r wgc hr of
                I.ImageTy (Is r') Refl -> case hasTypeRawScopedWith sig (ESizeSub a b : g) e (WCRExtend (WERSizeSub aImg bImg) wgc) de of
                    HasTypeRawScoped (I.ImageE (Is e') Refl) _ ->
                        HasTypeRawScoped (I.ImageE (Is (I.ESizeSubLam a' b' e')) Refl) (I.ImageTy (Is (I.TSizeArr (I.TSizeSub a' b') r')) Refl)
hasTypeRawScopedWith sig g (ESizeOrdApp f ev) wgc (TySizeOrdApp df dev) =
    case hasTypeRawScopedWith sig g f wgc df of
        HasTypeRawScoped (I.ImageE (Is f') Refl) fnImg -> case sizeOrdRawScopedWith sig g ev wgc dev of
            I.ImageSizeOrd (Is ev') Refl ->
                HasTypeRawScoped (I.ImageE (Is (I.ESizeOrdApp f' ev')) Refl) (invImageTSizeArrCod fnImg)
hasTypeRawScopedWith sig g (ESizeSubApp f sc) wgc (TySizeSubApp df dsc) =
    case hasTypeRawScopedWith sig g f wgc df of
        HasTypeRawScoped (I.ImageE (Is f') Refl) fnImg -> case sizeSubRawScopedWith sig g sc wgc dsc of
            SizeSubRawScoped (I.ImageSizeSub (Is sc') Refl) _ ->
                HasTypeRawScoped (I.ImageE (Is (I.ESizeSubApp f' sc')) Refl) (invImageTSizeArrCod fnImg)
hasTypeRawScopedWith sig g (EDelay s i f body) wgc (TyDelay hmf hi hf db) =
    case kindOfD sig g f hf of
        Is kf -> case kf of
            KFun mf _ _ -> case hasKindRawScopedWith sig g mf wgc hmf of
                I.ImageTy (Is mf') Refl -> case hasKindRawScopedWith sig g i wgc hi of
                    I.ImageTy (Is i') Refl -> case hasKindRawScopedWith sig g f wgc hf of
                        I.ImageTy (Is f') Refl -> case hasTypeRawScopedWith sig g body wgc db of
                            HasTypeRawScoped (I.ImageE (Is body') Refl) _ ->
                                HasTypeRawScoped (I.ImageE (Is (I.EDelay s i' f' body')) Refl) (I.ImageTy (Is (I.TDelayed s mf' i' f')) Refl)
hasTypeRawScopedWith sig g (EForce j ev d) wgc (TyForce dd hj dev) =
    case hasTypeRawScopedWith sig g d wgc dd of
        HasTypeRawScoped (I.ImageE (Is d') Refl) delImg -> case hasKindRawScopedWith sig g j wgc hj of
            I.ImageTy (Is j') Refl -> case sizeOrdRawScopedWith sig g ev wgc dev of
                I.ImageSizeOrd (Is ev') Refl -> case invImageTDelayedFn delImg of
                    I.ImageTy (Is f') Refl ->
                        HasTypeRawScoped (I.ImageE (Is (I.EForce j' ev' d')) Refl) (I.ImageTy (Is (I.TApp f' j')) Refl)
hasTypeRawScopedWith sig g (ECoerceSize e sc) wgc (TyCoerceSize de dsc) =
    case hasTypeRawScopedWith sig g e wgc de of
        HasTypeRawScoped (I.ImageE (Is e') Refl) _ -> case sizeSubRawScopedWith sig g sc wgc dsc of
            SizeSubRawScoped (I.ImageSizeSub (Is sc') Refl) bImg ->
                HasTypeRawScoped (I.ImageE (Is (I.ECoerceSize e' sc')) Refl) bImg
hasTypeRawScopedWith sig g (ECloseCo tgt body) wgc (TyCloseCo dok db) =
    case closeCoTargetRawScopedWith sig g tgt wgc dok of
        CloseCoTargetRawScoped (ImageCloseCoTarget (Is tgt') Refl) rImg ->
            let wgc' = WCRExtend (WERType (I.ImageK (Is (I.KTy (I.IKClassVal (I.TTypeHead SortType (I.TRepBoxed (I.TLevVal LevLifted)))) I.TSize)) Refl)) wgc
             in case hasTypeRawScopedWith
                    sig
                    (EType (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) TSize) : g)
                    body
                    wgc'
                    db of
                    HasTypeRawScoped (I.ImageE (Is body') Refl) _ ->
                        HasTypeRawScoped (I.ImageE (Is (I.ECloseCo tgt' body')) Refl) rImg

--------------------------------------------------------------------------------
-- Public API: Lemma C.12 parts 1 to 6 (full raw scoping)
--------------------------------------------------------------------------------

-- | Lemma C.12 part 6: every entry of a well-formed context has raw 'I.ImageK' / 'I.ImageTy' scoping in its tail.
wfCtxRawScoped :: foreach (sig :: Sig) (g :: List Entry) -> WfCtx sig g -> WfCtxRawScoped g
wfCtxRawScoped _ [] EmptyCtx = WCREmpty
wfCtxRawScoped sig (EType k : g) (ExtendCtx (TypeEntry wk) wg) =
    let wgc = wfCtxRawScoped sig g wg
     in WCRExtend (WERType (wfKindRawScopedWith sig g k wgc wk)) wgc
wfCtxRawScoped sig (ETerm a : g) (ExtendCtx (TermEntry (SomeRuntimeType rt)) wg) =
    let wgc = wfCtxRawScoped sig g wg
     in WCRExtend (WERTerm (runtimeRawScopedWith sig g a wgc rt)) wgc
wfCtxRawScoped sig (ERet a : g) (ExtendCtx (RetEntry (SomeRuntimeType rt)) wg) =
    let wgc = wfCtxRawScoped sig g wg
     in WCRExtend (WERRet (runtimeRawScopedWith sig g a wgc rt)) wgc
wfCtxRawScoped sig (ETypeR a : g) (ExtendCtx (RelevantEntry (SomeRuntimeType rt)) wg) =
    let wgc = wfCtxRawScoped sig g wg
     in WCRExtend (WERRelevant (runtimeRawScopedWith sig g a wgc rt)) wgc
wfCtxRawScoped sig (ECoer t1 t2 : g) (ExtendCtx (NomEntry h1 h2) wg) =
    let wgc = wfCtxRawScoped sig g wg
     in WCRExtend (WERNom (hasKindRawScopedWith sig g t1 wgc h1) (hasKindRawScopedWith sig g t2 wgc h2)) wgc
wfCtxRawScoped sig (ECoerR t1 t2 : g) (ExtendCtx (RepEntry r1 r2) wg) =
    let wgc = wfCtxRawScoped sig g wg
     in WCRExtend (WERRep (runtimeRawScopedWith sig g t1 wgc r1) (runtimeRawScopedWith sig g t2 wgc r2)) wgc
wfCtxRawScoped sig (ESizeOrd p : g) (ExtendCtx (SizeOrdEntry _ hp) wg) =
    let wgc = wfCtxRawScoped sig g wg
     in WCRExtend (WERSizeOrd (hasKindRawScopedWith sig g p wgc hp)) wgc
wfCtxRawScoped sig (ESizeSub a b : g) (ExtendCtx (SizeSubEntry ha hb) wg) =
    let wgc = wfCtxRawScoped sig g wg
     in WCRExtend (WERSizeSub (hasKindRawScopedWith sig g a wgc ha) (hasKindRawScopedWith sig g b wgc hb)) wgc

-- | Every well-formed kind is raw-scoped in @Bounds (lenCtx g) (lenCtx g)@.
wfKindRawScoped ::
    foreach (sig :: Sig) (g :: List Entry) (k :: Kind) ->
    WfCtx sig g ->
    WfKind sig g k ->
    I.ImageK (I.Bounds (lenCtx g) (lenCtx g)) k
wfKindRawScoped sig g k wg wk = wfKindRawScopedWith sig g k (wfCtxRawScoped sig g wg) wk

-- | The type case of C.12(1). Every well-kinded type is raw-scoped in @Bounds (lenCtx g) (lenCtx g)@.
hasKindRawScoped ::
    foreach (sig :: Sig) (g :: List Entry) (t :: Ty) ->
    WfCtx sig g ->
    HasKind sig g t k ->
    I.ImageTy (I.Bounds (lenCtx g) (lenCtx g)) t
hasKindRawScoped sig g t wg ht = hasKindRawScopedWith sig g t (wfCtxRawScoped sig g wg) ht

-- | The term case of C.12(1). Every well-typed expression and its result type are raw-scoped in @Bounds (lenCtx g) (lenCtx g)@.
hasTypeRawScoped ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) ->
    WfCtx sig g ->
    HasTypeM em sig g e a ->
    HasTypeRawScoped g e a
hasTypeRawScoped sig g e wg de = hasTypeRawScopedWith sig g e (wfCtxRawScoped sig g wg) de

-- | Every well-typed kind coercion is raw-scoped in @Bounds (lenCtx g) (lenCtx g)@.
kcoRawScoped ::
    foreach (sig :: Sig) (g :: List Entry) (kco :: KCo) ->
    WfCtx sig g ->
    KCoHas sig g kco k1 k2 ->
    I.ImageKCo (I.Bounds (lenCtx g) (lenCtx g)) kco
kcoRawScoped sig g kco wg d = kcoRawScopedWith sig g kco (wfCtxRawScoped sig g wg) d

-- | The nominal case of C.12(2). Every well-typed nominal coercion is raw-scoped in @Bounds (lenCtx g) (lenCtx g)@.
coRawScoped ::
    foreach (sig :: Sig) (g :: List Entry) (co :: Co) ->
    WfCtx sig g ->
    CoHas sig g co t1 t2 ->
    I.ImageCo (I.Bounds (lenCtx g) (lenCtx g)) co
coRawScoped sig g co wg d = coRawScopedWith sig g co (wfCtxRawScoped sig g wg) d

-- | The representational case of C.12(2). Every well-typed representational coercion is raw-scoped in @Bounds (lenCtx g) (lenCtx g)@.
rcoRawScoped ::
    foreach (sig :: Sig) (g :: List Entry) (rco :: RCo) ->
    WfCtx sig g ->
    RCoHas sig g rco t1 t2 ->
    I.ImageRCo (I.Bounds (lenCtx g) (lenCtx g)) rco
rcoRawScoped sig g rco wg d = rcoRawScopedWith sig g rco (wfCtxRawScoped sig g wg) d

-- | Raw scoping for sub-multiplicity coercions given a scoped source type.
subMultRawScoped ::
    foreach (sig :: Sig) (g :: List Entry) (sc :: SubMultCo) ->
    WfCtx sig g ->
    I.ImageTy (I.Bounds (lenCtx g) (lenCtx g)) t1 ->
    SubMultHas sig g sc t1 t2 ->
    SubMultRawScoped g sc t2
subMultRawScoped sig g sc wg t1Img d = subMultRawScopedWith sig g sc (wfCtxRawScoped sig g wg) t1Img d

-- | Raw scoping for size-ordering evidence.
sizeOrdRawScoped ::
    foreach (sig :: Sig) (g :: List Entry) (ev :: SizeOrdEv) ->
    WfCtx sig g ->
    SizeOrdHas sig g ev p ->
    I.ImageSizeOrd (I.Bounds (lenCtx g) (lenCtx g)) ev
sizeOrdRawScoped sig g ev wg d = sizeOrdRawScopedWith sig g ev (wfCtxRawScoped sig g wg) d

-- | Raw scoping for size-subtyping evidence and its target type.
sizeSubRawScoped ::
    foreach (sig :: Sig) (g :: List Entry) (sc :: SizeSubEv) ->
    WfCtx sig g ->
    SizeSubHas sig g sc a b ->
    SizeSubRawScoped g sc b
sizeSubRawScoped sig g sc wg d = sizeSubRawScopedWith sig g sc (wfCtxRawScoped sig g wg) d

-- | Raw scoping for coinductive continuity targets and their @Infinity@ types.
closeCoTargetRawScoped ::
    foreach (sig :: Sig) (g :: List Entry) (tgt :: CloseCoTarget) ->
    WfCtx sig g ->
    CloseCoTargetOk sig g tgt ->
    CloseCoTargetRawScoped g tgt
closeCoTargetRawScoped sig g tgt wg d = closeCoTargetRawScopedWith sig g tgt (wfCtxRawScoped sig g wg) d

-- | Convert a 'WfResultKind' witness into a raw-scoped 'I.ImageK'.
wfResultKindRawScoped ::
    foreach (sig :: Sig) (g :: List Entry) (k :: Kind) ->
    WfCtxRawScoped g ->
    WfResultKind sig g k ->
    I.ImageK (I.Bounds (lenCtx g) (lenCtx g)) k
wfResultKindRawScoped sig g k wgc (WRKBind wk) = wfKindRawScopedWith sig g k wgc wk
wfResultKindRawScoped _ _ (KTy KClassSort TSort) _ WRKSort = I.ImageK (Is (I.KTy I.IKClassSort I.TSort)) Refl

-- | Combined raw scoping of a type and its output kind via C.43 ('kindRegularity').
hasKindBothRawScoped ::
    foreach (sig :: Sig) (g :: List Entry) (t :: Ty) (k :: Kind) ->
    WfSig sig ->
    WfCtx sig g ->
    HasKind sig g t k ->
    HasKindBothRawScoped g t k
hasKindBothRawScoped sig g t k ws wg ht =
    let wgc = wfCtxRawScoped sig g wg
        tImg = hasKindRawScopedWith sig g t wgc ht
     in case lenRelCtxRaw g of
            Refl -> HasKindBothRawScoped tImg (wfResultKindRawScoped sig (relCtx g) k (relCtxRawScoped g wgc) (kindRegularity sig g t ws wg ht))

-- | Combined raw scoping of a kind coercion and both endpoint kinds via C.44 ('kcoRegularity').
kcoBothRawScoped ::
    foreach (sig :: Sig) (g :: List Entry) (kco :: KCo) ->
    WfSig sig ->
    WfCtx sig g ->
    KCoHas sig g kco k1 k2 ->
    KCoBothRawScoped g kco k1 k2
kcoBothRawScoped sig g kco ws wg d =
    let wgc = wfCtxRawScoped sig g wg
        kcImg = kcoRawScopedWith sig g kco wgc d
     in case kcoEnds sig g kco d of
            Is2 k1 k2 -> case lenRelCtxRaw g of
                Refl -> case kcoRegularity sig g kco ws wg d of
                    KCoEndWfs w1 w2 ->
                        let wgcR = relCtxRawScoped g wgc
                         in KCoBothRawScoped kcImg (wfKindRawScopedWith sig (relCtx g) k1 wgcR w1) (wfKindRawScopedWith sig (relCtx g) k2 wgcR w2)

-- | Combined raw scoping of a nominal coercion and both endpoint types via C.44 ('coRegularity').
coBothRawScoped ::
    foreach (sig :: Sig) (g :: List Entry) (co :: Co) ->
    WfSig sig ->
    WfCtx sig g ->
    CoHas sig g co t1 t2 ->
    CoBothRawScoped g co t1 t2
coBothRawScoped sig g co ws wg d =
    let wgc = wfCtxRawScoped sig g wg
        cImg = coRawScopedWith sig g co wgc d
     in case coEnds sig g co d of
            Is2 t1 t2 -> case lenRelCtxRaw g of
                Refl -> case coRegularity sig g co ws wg d of
                    CoEndKinds h1 h2 ->
                        let wgcR = relCtxRawScoped g wgc
                         in CoBothRawScoped cImg (hasKindRawScopedWith sig (relCtx g) t1 wgcR h1) (hasKindRawScopedWith sig (relCtx g) t2 wgcR h2)

-- | Combined raw scoping of a representational coercion and both endpoint types via C.44 ('rcoRegularity').
rcoBothRawScoped ::
    foreach (sig :: Sig) (g :: List Entry) (rco :: RCo) ->
    WfSig sig ->
    WfCtx sig g ->
    RCoHas sig g rco t1 t2 ->
    RCoBothRawScoped g rco t1 t2
rcoBothRawScoped sig g rco ws wg d =
    let wgc = wfCtxRawScoped sig g wg
        rImg = rcoRawScopedWith sig g rco wgc d
     in case rcoEnds sig g rco d of
            Is2 t1 t2 -> case lenRelCtxRaw g of
                Refl -> case rcoRegularity sig g rco ws wg d of
                    CoEndKinds h1 h2 ->
                        let wgcR = relCtxRawScoped g wgc
                         in RCoBothRawScoped rImg (hasKindRawScopedWith sig (relCtx g) t1 wgcR h1) (hasKindRawScopedWith sig (relCtx g) t2 wgcR h2)

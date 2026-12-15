{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Wall -Werror -Werror=incomplete-patterns #-}

{- | Certified @%L@/@%P@ termination-mode overlay ('ModeOk') over Dependent Core
'HasType', parameterized by the adjoint preorder 'TermModeGe'
("DHCore.Dep.Adjoint.Mode"), with a single-pass checker ('checkModeOk') and
unconditional type determinacy ('modeSideTyEq').

See Note [Adjoint mode checking and case-arm soundness].
-}
module DHCore.Dep.Logical.ModeCheck (
    -- * Mode contexts and lookup
    ModeCtx,
    LookupMode (..),
    FoundMode (..),
    lookupModeAt,

    -- * Existential binder and type-level mode guards
    ExistsModeOk (..),
    decExistsModeOk,
    noExistsTypeInLogicalMode,
    NonIdxKind (..),
    KindModeOk (..),
    TysModeOk (..),
    TyModeOk (..),

    -- * Certified termination-mode side-judgment and overlay
    SlotsModeOk (..),
    AltArmModeOk (..),
    AltsModeOk (..),
    AltRArmModeOk (..),
    AltsRModeOk (..),
    LitBranchesModeOk (..),
    SoloArmModeOk (..),
    ModeSideOk (..),
    ModeOk (..),
    modeOkToHasType,
    modeOkToSide,

    -- * Automated single-pass mode checker over HasType
    checkKindModeOk,
    checkTyModeOk,
    checkModeSideOkM,
    checkModeSideOk,
    checkModeOk,
    checkModeOkClosed,

    -- * Determinacy and type-level soundness guards
    modeSideTyEq,
    noFixInLogicalMode,
    noCoDeclInLogicalMode,
    noFixInErasedTAppLogicalMode,
    noPackKTypeInLogicalMode,
    noUnpackKTypeInLogicalMode,
    noPrivateFieldKTypeInLogicalMode,
    noTExistsKTypeInTAppLogicalMode,
) where

import DHCore.Dep.Adjoint.Mode (
    TermModeGe (..),
    decTermModeGe,
    declTermMode (..),
    notProgGeLogical,
 )
import DHCore.Dep.AppendixC.Determinacy (
    CoEndsEq (..),
    coUnique,
    lookupEntryUnique,
    rcoUnique,
    subMultUnique,
 )
import DHCore.Dep.AppendixC.Strengthen.Syntax (shiftTyInj)
import DHCore.Dep.Context (
    Is (..),
    Is2 (..),
    allMode,
    applyArgsSplit,
    arrMode,
    kindOfD,
    lookupVal,
    piMode,
    typeOfD,
 )
import DHCore.Dep.Logical.Universe (SmallExistsKind (..), noSmallExistsKType)
import DHCore.Dep.Prim (PrimTy (PInt), litType (..))
import DHCore.Dep.Prim.Ops (primOp1ArgTy (..), primOp1ResTy (..), primOp2Arg1Ty (..), primOp2Arg2Ty (..), primOp2ResTy (..))
import DHCore.Dep.Retained (mkRetFun (..))
import DHCore.Dep.Sig (
    AlgDecl (..),
    Con (..),
    Decl (..),
    Eqn (..),
    FieldsOf (..),
    Lookup (..),
    LookupAlg (..),
    Sig,
    Slot (..),
    lookupUnique,
    slotOrder (..),
 )
import DHCore.Dep.Step (Eq2 (..), PackedWitness (..), kindUnique)
import DHCore.Dep.Step qualified as Step
import DHCore.Dep.Syntax (
    Expr (..),
    KTyClass (..),
    KType,
    KVal,
    Kind (..),
    MatchFlag (..),
    SortTyCon (..),
    TermMode (..),
    Ty (..),
    TypeHeadLifted,
    closeCoBodyTy (..),
    closeCoInftyTy (..),
    instCo (..),
    instRCo (..),
    instTm (..),
    instTy (..),
    kVal,
    lowerTy (..),
    revTys (..),
    shiftTy (..),
    substParams (..),
    tConApp (..),
    utupleAltTy (..),
 )
import DHCore.Dep.Typing (
    AltsOkM (..),
    AltsROkM (..),
    Apart,
    CoHas,
    Entry (..),
    HasKind (..),
    HasType,
    HasTypeM (..),
    IsRepIndexTy,
    KArgs (..),
    KFields (..),
    KRepTys (..),
    KUTupleTys (..),
    LitBranchesM (..),
    LookupEntry,
    RCoHas,
    RuntimeType (..),
    SizeSubHas,
    SlotsOkM (..),
    SubMultHas,
    USumAltsOkM (..),
    UTupleExprsOkM (..),
    WfKind (..),
    relCtx (..),
 )
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void)
import GHC.List (List)

{- Note [Adjoint mode checking and case-arm soundness]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
GHC's @-XLogicalTypes@ separates terminating logical code (@%L@ / 'ModeL')
from general programmatic code (@%P@ / 'ModeP') via 'TermMode'. This module
layers a thin mode side-judgment 'ModeSideOk' over Dependent Core's 'HasType',
using the adjoint preorder 'TermModeGe' (@ModeL >= ModeP@) from
"DHCore.Dep.Adjoint.Mode" (Reed 2009; Pruiksma et al. 2018; Pedrot and
Tabareau, POPL 2020):

  1. Single unified rules parameterized by 'TermModeGe': variables ('MSVar'),
     applications ('MSApp', 'MSAppR', 'MSTApp'), and constructors ('MSCon'
     via 'declTermMode') check @TermModeGe xm m@ or @TermModeGe tm m@ instead
     of duplicating @ModeL@/@ModeP@ constructor pairs.
  2. Thin side-judgment paired with 'HasType': 'ModeOk' pairs a verified
     'HasType' derivation with 'ModeSideOk', avoiding redundant copies of
     'HasKind', 'KArgs', 'RuntimeType', and 'WfKind' premises and making
     'modeOkToHasType' a constant-time projection.
  3. Closing the case-arm soundness gap (formerly witnessed in @DepModeOkFix@):
     unlike a suspended lambda value ('MSLam', 'MSLamR', 'MSTLam', which acts
     as a right-adjoint thunk @G@ when @tm = ModeP@ under @m = ModeL@ and
     cannot be applied in 'ModeL'), a case alternative of 'ECase', 'ECaseR',
     'ECaseSolo', 'EUnpackCase', 'EUnpackNested', or 'EObservedCase' is
     immediately forced during evaluation. Because 'DHCore.Dep.Sig.galtTy'
     and 'DHCore.Dep.Syntax.altTy' annotate arm binders with 'ModeP', checking
     an arm with 'MSLamR' would wrongly drop from 'ModeL' into 'ModeP' and
     admit 'EFix' inside a 'ModeL' case. 'AltArmModeOk', 'AltRArmModeOk', and
     'SoloArmModeOk' peel syntactic arm binders at the ambient mode @m@,
     requiring @TermModeGe ModeP m@ for any non-syntactic 'ModeP' arm.
  4. Unconditional determinacy ('modeSideTyEq'): 'MSVar', 'MSVarR', and
     'MSVarTR' bind their context entry via 'LookupEntry', and 'SoloArmModeOk',
     'MSUnpackPack', 'MSCoerceSize', 'MSSizeOrdLam', and 'MSSizeSubLam' record
     their exact result type. Every 'ModeSideOk' derivation therefore agrees
     with 'HasType' on every interior subterm type, closing variable-type
     forging and enabling direct logical-relations proofs over
     'HasType' + 'ModeSideOk ModeL' in "DHCore.Dep.Logical.ModeFundamental".
  5. Automated single-pass checking ('checkModeOk') drives 'ModeSideOk'
     directly from 'HasType' using 'typeOfD', 'arrMode', 'piMode', and
     'allMode', with zero dependency on "DHCore.Dep.Logical.Typing" or
     "DHCore.Dep.Hilbert.SystemTCompile".
  6. Erased type-argument mode discipline ('TyModeOk', 'KindModeOk',
     'TysModeOk') and existential kind guard ('ExistsModeOk'):
     'MSTApp' checks every erased type argument @t@ against the binder mode
     @tm@ via 'TyModeOk', requiring any embedded expression @TTm e@ or
     @THidden pkg@ to satisfy 'ModeSideOk' in @relCtx g@ at mode @tm@. This
     rejects @ETApp f (TTm (EFix ...))@ at a 'ModeL' binder directly at the
     mode layer ('noFixInErasedTAppLogicalMode'). Likewise, 'ExistsModeOk'
     restricts 'TExists' and constructor 'SEx' binders in 'ModeL' to small
     index kinds @KTy a@ ('SmallExistsKind'), rejecting impredicative strong
     existentials over 'KType' in 'ModeL' packing, unpacking, and strong
     projections ('noPackKTypeInLogicalMode', 'noUnpackKTypeInLogicalMode',
     'noPrivateFieldKTypeInLogicalMode'; Hook and Howe 1986; Luo 1990).
-}

-- ---------------------------------------------------------------------------
-- 1. Mode contexts and lookup
-- ---------------------------------------------------------------------------

-- | Termination-mode context parallel to the typing context @g@.
type ModeCtx = List TermMode

-- | Mode lookup parallel to 'LookupEntry'.
type LookupMode :: ModeCtx -> Nat -> TermMode -> Type
data LookupMode ms x tm where
    LMHere :: LookupMode (tm : ms) Zero tm
    LMThere :: LookupMode ms x tm -> LookupMode (tm' : ms) (Succ x) tm

-- | Retained mode lookup witness at index @x@.
type FoundMode :: ModeCtx -> Nat -> Type
data FoundMode ms x where
    MkFoundMode :: foreach (tm :: TermMode) -> LookupMode ms x tm -> FoundMode ms x

-- | Look up the termination mode at de Bruijn index @x@.
lookupModeAt :: foreach (ms :: ModeCtx) (x :: Nat) -> Maybe (FoundMode ms x)
lookupModeAt [] _ = Nothing
lookupModeAt (tm : _) Zero = Just (MkFoundMode tm LMHere)
lookupModeAt (_ : ms) (Succ x) = case lookupModeAt ms x of
    Nothing -> Nothing
    Just (MkFoundMode tm lm) -> Just (MkFoundMode tm (LMThere lm))

-- ---------------------------------------------------------------------------
-- 2. Existential binder and type-level mode guards
-- ---------------------------------------------------------------------------

{- | Mode guard for existential binders ('TExists' and constructor 'SEx'
slots): at 'ModeL', only small index kinds @KTy a@ ('SmallExistsKind') are
admitted; strong existentials over 'KType' or higher kinds require
programmatic mode @ModeP >= m@.
-}
type ExistsModeOk :: Kind -> TermMode -> Type
data ExistsModeOk k m where
    EMOkIdx :: SmallExistsKind k -> ExistsModeOk k m
    EMOkProg :: TermModeGe ModeP m -> ExistsModeOk k m

-- | Decide whether existential binder kind @k@ is admissible at termination mode @m@.
decExistsModeOk :: foreach (k :: Kind) (m :: TermMode) -> Maybe (ExistsModeOk k m)
decExistsModeOk (KTy (KClassVal _) _) _ = Just (EMOkIdx SmallExistsIdx)
decExistsModeOk _ m = case decTermModeGe ModeP m of
    Nothing -> Nothing
    Just gP -> Just (EMOkProg gP)

-- | Strong existential quantification over 'KType' is rejected in 'ModeL'.
noExistsTypeInLogicalMode :: ExistsModeOk KType ModeL -> Void
noExistsTypeInLogicalMode (EMOkIdx s) = noSmallExistsKType s
noExistsTypeInLogicalMode (EMOkProg g) = notProgGeLogical g

-- | Witness that a kind @k@ is not a term-index kind @KTy (KClassVal h) a@.
type NonIdxKind :: Kind -> Type
data NonIdxKind k where
    NIKSort :: NonIdxKind (KTy KClassSort h)
    NIKFun :: NonIdxKind (KFun m k1 k2)
    NIKCoFun :: NonIdxKind (KCoFun t1 t2 k)

-- | Mode-checked kind verifying any embedded 'TTm'/'THidden' expressions at mode @m@.
type KindModeOk :: Sig -> List Entry -> ModeCtx -> TermMode -> Kind -> Type
data KindModeOk sig g ms m k where
    KMSort :: TyModeOk sig g ms m r -> KindModeOk sig g ms m (KTy KClassSort (TTypeHead s r))
    KMTy :: TyModeOk sig g ms m r -> TyModeOk sig g ms m a -> KindModeOk sig g ms m (KTy (KClassVal (TTypeHead s r)) a)
    KMFun ::
        TyModeOk sig g ms m mf ->
        KindModeOk sig g ms m k1 ->
        KindModeOk sig (EType k1 : g) (m : ms) m k2 ->
        KindModeOk sig g ms m (KFun mf k1 k2)
    KMCoFun ::
        TyModeOk sig g ms m t1 ->
        TyModeOk sig g ms m t2 ->
        KindModeOk sig (ECoer t1 t2 : g) (m : ms) m k ->
        KindModeOk sig g ms m (KCoFun t1 t2 k)

-- | Pointwise 'TyModeOk' across a list of types.
type TysModeOk :: Sig -> List Entry -> ModeCtx -> TermMode -> List Ty -> Type
data TysModeOk sig g ms m ts where
    TMsNil :: TysModeOk sig g ms m []
    TMsCons ::
        TyModeOk sig g ms m t ->
        TysModeOk sig g ms m ts ->
        TysModeOk sig g ms m (t : ts)

{- | Type-level termination-mode guard: verifies that every expression @TTm e@
or @THidden pkg@ inside type @t@ satisfies 'ModeSideOk' in @relCtx g@ at mode
@m@, every index variable satisfies @xm >= m@, and every existential binder
satisfies 'ExistsModeOk'.
-}
type TyModeOk :: Sig -> List Entry -> ModeCtx -> TermMode -> Ty -> Type
data TyModeOk sig g ms m t where
    TMVarType :: LookupEntry g x (EType k) -> NonIdxKind k -> TyModeOk sig g ms m (TVar x)
    TMVarIdx :: LookupMode ms x xm -> TermModeGe xm m -> TyModeOk sig g ms m (TVar x)
    TMMatchability :: TyModeOk sig g ms m TMatchability
    TMMultiplicity :: TyModeOk sig g ms m TMultiplicity
    TMMultOne :: TyModeOk sig g ms m TMultOne
    TMMultMany :: TyModeOk sig g ms m TMultMany
    TMMultMul :: TyModeOk sig g ms m p -> TyModeOk sig g ms m q -> TyModeOk sig g ms m (TMultMul p q)
    TMSize :: TyModeOk sig g ms m TSize
    TMExtSize :: TyModeOk sig g ms m TExtSize
    TMSize0 :: TyModeOk sig g ms m TSize0
    TMSizeUp :: TyModeOk sig g ms m i -> TyModeOk sig g ms m (TSizeUp i)
    TMSizeMax :: TyModeOk sig g ms m i -> TyModeOk sig g ms m j -> TyModeOk sig g ms m (TSizeMax i j)
    TMSizeFin :: TyModeOk sig g ms m i -> TyModeOk sig g ms m (TSizeFin i)
    TMSizeInfty :: TyModeOk sig g ms m TSizeInfty
    TMSizeLt :: TyModeOk sig g ms m i -> TyModeOk sig g ms m j -> TyModeOk sig g ms m (TSizeLt s i j)
    TMSizeLe :: TyModeOk sig g ms m i -> TyModeOk sig g ms m j -> TyModeOk sig g ms m (TSizeLe s i j)
    TMSizeSub :: TyModeOk sig g ms m a -> TyModeOk sig g ms m b -> TyModeOk sig g ms m (TSizeSub a b)
    TMDelayed :: TyModeOk sig g ms m mf -> TyModeOk sig g ms m i -> TyModeOk sig g ms m f -> TyModeOk sig g ms m (TDelayed s mf i f)
    TMSizeArr :: TyModeOk sig g ms m p -> TyModeOk sig g ms m b -> TyModeOk sig g ms m (TSizeArr p b)
    TMTypeHead :: TyModeOk sig g ms m r -> TyModeOk sig g ms m (TTypeHead s r)
    TMLevity :: TyModeOk sig g ms m TLevity
    TMLevVal :: TyModeOk sig g ms m (TLevVal lv)
    TMRuntimeRep :: TyModeOk sig g ms m TRuntimeRep
    TMRepBoxed :: TyModeOk sig g ms m l -> TyModeOk sig g ms m (TRepBoxed l)
    TMRepScalar :: TyModeOk sig g ms m (TRepScalar sr)
    TMRepTuple :: TysModeOk sig g ms m rs -> TyModeOk sig g ms m (TRepTuple rs)
    TMRepSum :: TysModeOk sig g ms m rs -> TyModeOk sig g ms m (TRepSum rs)
    TMStatePrim :: TyModeOk sig g ms m s -> TyModeOk sig g ms m (TStatePrim s)
    TMUTuple :: TysModeOk sig g ms m rs -> TysModeOk sig g ms m ts -> TyModeOk sig g ms m (TUnboxedTuple rs ts)
    TMUSum :: TysModeOk sig g ms m rs -> TysModeOk sig g ms m ts -> TyModeOk sig g ms m (TUnboxedSum rs ts)
    TMArr ::
        TyModeOk sig g ms m mf ->
        TyModeOk sig g ms m mp ->
        TyModeOk sig g ms m r1 ->
        TyModeOk sig g ms m r2 ->
        TyModeOk sig g ms m a ->
        TyModeOk sig g ms m b ->
        TyModeOk sig g ms m (TArr tm mf mp (TTypeHead s1 r1) (TTypeHead s2 r2) a b)
    TMAll ::
        TyModeOk sig g ms m mf ->
        KindModeOk sig g ms m k ->
        TyModeOk sig (EType k : g) (m : ms) m b ->
        TyModeOk sig g ms m (TAll tm mf k b)
    TMExists ::
        ExistsModeOk k m ->
        KindModeOk sig g ms m k ->
        TyModeOk sig (EType k : g) (m : ms) m b ->
        TyModeOk sig g ms m (TExists flag k b)
    TMPi ::
        TyModeOk sig g ms m mp ->
        TyModeOk sig g ms m a ->
        TyModeOk sig (ERet a : g) (m : ms) m b ->
        TyModeOk sig g ms m (TPi tm vis mp a b)
    TMCoArr ::
        TyModeOk sig g ms m t1 ->
        TyModeOk sig g ms m t2 ->
        TyModeOk sig (ECoer t1 t2 : g) (m : ms) m b ->
        TyModeOk sig g ms m (TCoArr k1 k2 t1 t2 b)
    TMCoArrR ::
        TyModeOk sig g ms m t1 ->
        TyModeOk sig g ms m t2 ->
        TyModeOk sig (ECoerR t1 t2 : g) (m : ms) m b ->
        TyModeOk sig g ms m (TCoArrR t1 t2 b)
    TMCon :: TyModeOk sig g ms m (TCon d)
    TMFam :: TysModeOk sig g ms m args -> TyModeOk sig g ms m (TFam f args)
    TMHidden :: ModeSideOk sig (relCtx g) ms m pkg a -> TyModeOk sig g ms m (THidden pkg)
    TMPrim :: TyModeOk sig g ms m (TPrim p)
    TMSolo :: TyModeOk sig g ms m a -> TyModeOk sig g ms m (TSolo a)
    TMApp :: TyModeOk sig g ms m f -> TyModeOk sig g ms m a -> TyModeOk sig g ms m (TApp f a)
    TMCast :: TyModeOk sig g ms m t -> TyModeOk sig g ms m (TCast t kco)
    TMCApp :: TyModeOk sig g ms m f -> TyModeOk sig g ms m (TCApp f co)
    TMPro :: TysModeOk sig g ms m ts -> TysModeOk sig g ms m fs -> TyModeOk sig g ms m (TPro d i ts fs)
    TMTm :: ModeSideOk sig (relCtx g) ms m e a -> TyModeOk sig g ms m (TTm e)

-- ---------------------------------------------------------------------------
-- 3. Certified termination-mode side-judgment and overlay
-- ---------------------------------------------------------------------------

-- | Mode-checked constructor argument expressions aligned with 'Slot's.
type SlotsModeOk :: Sig -> List Entry -> ModeCtx -> TermMode -> List Slot -> List Expr -> Type
data SlotsModeOk sig g ms m slots es where
    SMNil :: SlotsModeOk sig g ms m [] []
    SMEx :: ExistsModeOk k m -> SlotsModeOk sig g ms m slots es -> SlotsModeOk sig g ms m (SEx k : slots) es
    SMEq :: SlotsModeOk sig g ms m slots es -> SlotsModeOk sig g ms m (SEq k1 k2 eq : slots) es
    SMEqR :: SlotsModeOk sig g ms m slots es -> SlotsModeOk sig g ms m (SEqR eq : slots) es
    SMSizeOrd ::
        TermModeGe ModeP m ->
        SlotsModeOk sig g ms m slots es ->
        SlotsModeOk sig g ms m (SSizeOrd rel s l rt : slots) es
    SMPrim ::
        ModeSideOk sig g ms m e (TPrim p) ->
        SlotsModeOk sig g ms m slots es ->
        SlotsModeOk sig g ms m (SPrimField p : slots) (e : es)
    SMField ::
        ModeSideOk sig g ms m e f' ->
        SlotsModeOk sig g ms m slots es ->
        SlotsModeOk sig g ms m (SField mp f : slots) (e : es)

{- | Mode-checked ordinary case arm peeling syntactic slot binders at ambient
mode @m@. See Note [Adjoint mode checking and case-arm soundness].
-}
type AltArmModeOk :: Sig -> List Entry -> ModeCtx -> TermMode -> List Slot -> Expr -> Type
data AltArmModeOk sig g ms m slots alt where
    AltArmNil ::
        ModeSideOk sig g ms m alt r ->
        AltArmModeOk sig g ms m [] alt
    AltArmEx ::
        ExistsModeOk k m ->
        AltArmModeOk sig (EType k' : g) (m : ms) m slots body ->
        AltArmModeOk sig g ms m (SEx k : slots) (ETLam tm k' body)
    AltArmEq ::
        AltArmModeOk sig (ECoer l' rt' : g) (m : ms) m slots body ->
        AltArmModeOk sig g ms m (SEq k1 k2 (MkEqn l rt) : slots) (ECoLam l' rt' body)
    AltArmEqR ::
        AltArmModeOk sig (ECoerR l' rt' : g) (m : ms) m slots body ->
        AltArmModeOk sig g ms m (SEqR (MkEqn l rt) : slots) (ECoLamR l' rt' body)
    AltArmSizeOrd ::
        TermModeGe ModeP m ->
        AltArmModeOk sig (ESizeOrd p : g) (m : ms) m slots body ->
        AltArmModeOk sig g ms m (SSizeOrd rel s l rt : slots) (ESizeOrdLam p body)
    AltArmPrim ::
        AltArmModeOk sig (ETerm a : g) (m : ms) m slots body ->
        AltArmModeOk sig g ms m (SPrimField p : slots) (ELam tm mp a body)
    AltArmField ::
        AltArmModeOk sig (ETerm a : g) (m : ms) m slots body ->
        AltArmModeOk sig g ms m (SField mp f : slots) (ELam tm mp' a body)
    AltArmFieldR ::
        AltArmModeOk sig (ERet a : g) (m : ms) m slots body ->
        AltArmModeOk sig g ms m (SField mp f : slots) (ELamR tm vis mp' a body)
    AltArmProg ::
        TermModeGe ModeP m ->
        ModeSideOk sig g ms ModeP alt r ->
        AltArmModeOk sig g ms m slots alt

-- | Mode-checked ordinary case alternatives.
type AltsModeOk :: Sig -> List Entry -> ModeCtx -> TermMode -> List Expr -> List Con -> Type
data AltsModeOk sig g ms m alts cs where
    AMNil :: AltsModeOk sig g ms m [] []
    AMCons ::
        AltArmModeOk sig g ms m slots alt ->
        AltsModeOk sig g ms m alts cs ->
        AltsModeOk sig g ms m (alt : alts) (MkCon slots : cs)

-- | Mode-checked retained case arm peeling field binders and the refinement coercion at ambient mode @m@.
type AltRArmModeOk :: Sig -> List Entry -> ModeCtx -> TermMode -> List Ty -> Expr -> Type
data AltRArmModeOk sig g ms m fs alt where
    AltRArmCo ::
        ModeSideOk sig (ECoer l rt : g) (m : ms) m body r ->
        AltRArmModeOk sig g ms m [] (ECoLam l rt body)
    AltRArmField ::
        AltRArmModeOk sig (ERet a : g) (m : ms) m fs body ->
        AltRArmModeOk sig g ms m (f : fs) (ELamR tm vis mp a body)
    AltRArmProg ::
        TermModeGe ModeP m ->
        ModeSideOk sig g ms ModeP alt r ->
        AltRArmModeOk sig g ms m fs alt

-- | Mode-checked retained case alternatives.
type AltsRModeOk :: Sig -> List Entry -> ModeCtx -> TermMode -> List Expr -> List Con -> Type
data AltsRModeOk sig g ms m alts cs where
    AMRNil :: AltsRModeOk sig g ms m [] []
    AMRCons ::
        FieldsOf slots mpis fs ->
        AltRArmModeOk sig g ms m fs alt ->
        AltsRModeOk sig g ms m alts cs ->
        AltsRModeOk sig g ms m (alt : alts) (MkCon slots : cs)
    AMRConsGadt ::
        TermModeGe ModeP m ->
        ModeSideOk sig g ms ModeP alt altTy ->
        AltsRModeOk sig g ms m alts cs ->
        AltsRModeOk sig g ms m (alt : alts) (MkCon slots : cs)

-- | Mode-checked primitive literal case branches.
type LitBranchesModeOk :: Sig -> List Entry -> ModeCtx -> TermMode -> List Expr -> Type
data LitBranchesModeOk sig g ms m arms where
    LBMNil :: LitBranchesModeOk sig g ms m []
    LBMCons ::
        ModeSideOk sig g ms m arm r ->
        LitBranchesModeOk sig g ms m arms ->
        LitBranchesModeOk sig g ms m (arm : arms)

-- | Mode-checked 'ECaseSolo' arm peeling its field binder at ambient mode @m@.
type SoloArmModeOk :: Sig -> List Entry -> ModeCtx -> TermMode -> Expr -> Ty -> Type
data SoloArmModeOk sig g ms m arm r where
    SoloArmLam ::
        ModeSideOk sig (ETerm a : g) (m : ms) m body b ->
        SoloArmModeOk sig g ms m (ELam tm mp a body) (lowerTy b)
    SoloArmProg ::
        TermModeGe ModeP m ->
        ModeSideOk sig g ms ModeP arm (TArr ModeP (TTm (EMatch Unmatchable)) q TypeHeadLifted h field r) ->
        SoloArmModeOk sig g ms m arm r

-- | Mode-checked elements of an unboxed tuple at 'ModeP'.
type UTupleModeOk :: Sig -> List Entry -> ModeCtx -> List Ty -> List Expr -> Type
data UTupleModeOk sig g ms ts es where
    UTMNil :: UTupleModeOk sig g ms [] []
    UTMCons :: ModeSideOk sig g ms ModeP e t -> UTupleModeOk sig g ms ts es -> UTupleModeOk sig g ms (t : ts) (e : es)

-- | Mode-checked arms of an unboxed sum case at 'ModeP'.
type USumAltsModeOk :: Sig -> List Entry -> ModeCtx -> List Ty -> List Ty -> Ty -> Ty -> List Expr -> Type
data USumAltsModeOk sig g ms rs ts hr r arms where
    USAMNil :: USumAltsModeOk sig g ms [] [] hr r []
    USAMCons ::
        ModeSideOk sig g ms ModeP arm (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TTypeHead SortType rep) hr t r) ->
        USumAltsModeOk sig g ms rs ts hr r arms ->
        USumAltsModeOk sig g ms (rep : rs) (t : ts) hr r (arm : arms)

-- | Adjoint termination-mode side-judgment @ModeSideOk sig g ms m e a@.
type ModeSideOk :: Sig -> List Entry -> ModeCtx -> TermMode -> Expr -> Ty -> Type
data ModeSideOk sig g ms m e a where
    MSVar :: LookupEntry g x (ETerm a) -> LookupMode ms x xm -> TermModeGe xm m -> ModeSideOk sig g ms m (EVar x) a
    MSVarR :: LookupEntry g x (ERet a) -> LookupMode ms x xm -> TermModeGe xm m -> ModeSideOk sig g ms m (EVar x) a
    MSVarTR :: LookupEntry g x (ETypeR a) -> LookupMode ms x xm -> TermModeGe xm m -> ModeSideOk sig g ms m (EVar x) a
    MSIdxFamily ::
        Lookup sig f (MkIdxFamilyDecl ks res mode rules) ->
        TermModeGe ModeP m ->
        TysModeOk sig g ms m args ->
        ModeSideOk sig g ms m (ETy (TFam f args)) (substParams (revTys args) res)
    MSRepIndex ::
        IsRepIndexTy t ->
        TermModeGe ModeP m ->
        HasKind sig g t (KVal a) ->
        ModeSideOk sig g ms m (ETy t) a
    MSMatch :: ModeSideOk sig g ms m (EMatch mf) TMatchability
    MSMultOne :: ModeSideOk sig g ms m EMultOne TMultiplicity
    MSMultMany :: ModeSideOk sig g ms m EMultMany TMultiplicity
    MSMultMul ::
        ModeSideOk sig g ms m p TMultiplicity ->
        ModeSideOk sig g ms m q TMultiplicity ->
        ModeSideOk sig g ms m (EMultMul p q) TMultiplicity
    MSIntAdd ::
        ModeSideOk sig g ms m a (TPrim PInt) ->
        ModeSideOk sig g ms m b (TPrim PInt) ->
        ModeSideOk sig g ms m (EIntAdd w a b) (TPrim PInt)
    MSPrimOp1 ::
        TermModeGe ModeP m ->
        ModeSideOk sig g ms ModeP a (TPrim (primOp1ArgTy op)) ->
        ModeSideOk sig g ms m (EPrimOp1 w op a) (TPrim (primOp1ResTy op))
    MSPrimOp2 ::
        TermModeGe ModeP m ->
        ModeSideOk sig g ms ModeP a (TPrim (primOp2Arg1Ty op)) ->
        ModeSideOk sig g ms ModeP b (TPrim (primOp2Arg2Ty op)) ->
        ModeSideOk sig g ms m (EPrimOp2 w op a b) (TPrim (primOp2ResTy op))
    MSUTuple ::
        TermModeGe ModeP m ->
        UTupleModeOk sig g ms ts es ->
        ModeSideOk sig g ms m (EUTuple rs ts es) (TUnboxedTuple rs ts)
    MSCaseUTuple ::
        TermModeGe ModeP m ->
        ModeSideOk sig g ms ModeP e (TUnboxedTuple rs ts) ->
        ModeSideOk sig g ms ModeP arm (utupleAltTy rs ts hr r) ->
        ModeSideOk sig g ms m (ECaseUTuple e r arm) r
    MSUSum ::
        TermModeGe ModeP m ->
        ModeSideOk sig g ms ModeP e t ->
        ModeSideOk sig g ms m (EUSum rs ts i e) (TUnboxedSum rs ts)
    MSCaseUSum ::
        TermModeGe ModeP m ->
        ModeSideOk sig g ms ModeP e (TUnboxedSum rs ts) ->
        USumAltsModeOk sig g ms rs ts hr r arms ->
        ModeSideOk sig g ms m (ECaseUSum e r arms) r
    MSLit :: ModeSideOk sig g ms m (ELit l) (TPrim (litType l))
    MSSize0 :: TermModeGe ModeP m -> ModeSideOk sig g ms m ESize0 TSize
    MSSizeUp :: TermModeGe ModeP m -> ModeSideOk sig g ms ModeP i TSize -> ModeSideOk sig g ms m (ESizeUp i) TSize
    MSSizeMax ::
        TermModeGe ModeP m ->
        ModeSideOk sig g ms ModeP i TSize ->
        ModeSideOk sig g ms ModeP j TSize ->
        ModeSideOk sig g ms m (ESizeMax i j) TSize
    MSSizeFin :: TermModeGe ModeP m -> ModeSideOk sig g ms ModeP i TSize -> ModeSideOk sig g ms m (ESizeFin i) TExtSize
    MSSizeInfty :: TermModeGe ModeP m -> ModeSideOk sig g ms m ESizeInfty TExtSize
    MSLam ::
        HasKind sig g a (KTy KClassSort (TTypeHead s1 r1)) ->
        RuntimeType sig g (TTypeHead s2 r2) (lowerTy b) ->
        ModeSideOk sig (ETerm a : g) (tm : ms) tm body b ->
        ModeSideOk sig g ms m (ELam tm mp a body) (TArr tm (TTm (EMatch Unmatchable)) mp (TTypeHead s1 r1) (TTypeHead s2 r2) a (lowerTy b))
    MSLamR ::
        ModeSideOk sig (ERet a : g) (tm : ms) tm body b ->
        ModeSideOk sig g ms m (ELamR tm vis mp a body) (mkRetFun tm vis mp a b)
    MSTLam ::
        ModeSideOk sig (EType k : g) (tm : ms) tm body b ->
        ModeSideOk sig g ms m (ETLam tm k body) (TAll tm (TTm (EMatch Unmatchable)) k b)
    MSApp ::
        TermModeGe tm m ->
        ModeSideOk sig g ms m f (TArr tm mf mp h1 h2 a b) ->
        ModeSideOk sig g ms tm arg a ->
        ModeSideOk sig g ms m (EApp f arg) b
    MSAppR ::
        TermModeGe tm m ->
        ModeSideOk sig g ms m f (TPi tm vis mp a b) ->
        ModeSideOk sig g ms tm arg a ->
        ModeSideOk sig g ms m (EApp f arg) (instTm b arg)
    MSTApp ::
        TermModeGe tm m ->
        ModeSideOk sig g ms m f (TAll tm mf k b) ->
        TyModeOk sig g ms tm t ->
        ModeSideOk sig g ms m (ETApp f t) (instTy b t)
    MSCoLam ::
        HasKind sig g t1 k1 ->
        HasKind sig g t2 k2 ->
        ModeSideOk sig (ECoer t1 t2 : g) (m : ms) m body b ->
        ModeSideOk sig g ms m (ECoLam t1 t2 body) (TCoArr k1 k2 t1 t2 b)
    MSCoLamR ::
        ModeSideOk sig (ECoerR t1 t2 : g) (m : ms) m body b ->
        ModeSideOk sig g ms m (ECoLamR t1 t2 body) (TCoArrR t1 t2 b)
    MSCoApp ::
        ModeSideOk sig g ms m f (TCoArr k1 k2 t1 t2 b) ->
        ModeSideOk sig g ms m (ECoApp f co) (instCo b co)
    MSCoAppR ::
        ModeSideOk sig g ms m f (TCoArrR t1 t2 b) ->
        ModeSideOk sig g ms m (ECoAppR f co) (instRCo b co)
    MSCast ::
        CoHas sig g co t1 t2 ->
        ModeSideOk sig g ms m e t1 ->
        ModeSideOk sig g ms m (ECast e co) t2
    MSCastR ::
        RCoHas sig g rco t1 t2 ->
        ModeSideOk sig g ms m e t1 ->
        ModeSideOk sig g ms m (ECastR e rco) t2
    MSSubMult ::
        SubMultHas sig g sc t1 t2 ->
        ModeSideOk sig g ms m e t1 ->
        ModeSideOk sig g ms m (ESubMult e sc) t2
    MSCon ::
        Lookup sig d decl ->
        AlgDecl decl ks cs ->
        TermModeGe (declTermMode decl) m ->
        Lookup cs i (MkCon slots) ->
        SlotsModeOk sig g ms m slots es ->
        ModeSideOk sig g ms m (ECon d i ts (slotOrder slots) xs kos es) (tConApp d ts)
    MSSolo :: ModeSideOk sig g ms m e a -> ModeSideOk sig g ms m (ESolo e) (TSolo a)
    MSCaseSolo ::
        ModeSideOk sig g ms m e (TSolo a) ->
        SoloArmModeOk sig g ms m arm r ->
        ModeSideOk sig g ms m (ECaseSolo e arm) r
    MSCaseMatch ::
        ModeSideOk sig g ms m e TMatchability ->
        ModeSideOk sig g ms m dm r ->
        ModeSideOk sig g ms m du r ->
        ModeSideOk sig g ms m (ECaseMatch e r dm du) r
    MSCaseLit ::
        ModeSideOk sig g ms m e (TPrim p) ->
        LitBranchesModeOk sig (ETerm (TPrim p) : g) (m : ms) m arms ->
        ModeSideOk sig (ETerm (TPrim p) : g) (m : ms) m def (shiftTy Zero r) ->
        ModeSideOk sig g ms m (ECaseLit e r ks arms def) r
    MSCase ::
        forall sig g ms m d ts q e r alts ks cs.
        Is ts ->
        ModeSideOk sig g ms m e (tConApp d ts) ->
        LookupAlg sig d ks cs ->
        AltsModeOk sig g ms m alts cs ->
        ModeSideOk sig g ms m (ECase q e r alts) r
    MSCaseR ::
        forall sig g ms m d ts q i e co r alts ks cs.
        Is ts ->
        ModeSideOk sig g ms m e (tConApp d ts) ->
        LookupAlg sig d ks cs ->
        AltsRModeOk sig g ms m alts cs ->
        ModeSideOk sig g ms m (ECaseR q i e co r alts) r
    MSLet ::
        ModeSideOk sig g ms m e a ->
        ModeSideOk sig (ETerm a : g) (m : ms) m body b ->
        ModeSideOk sig g ms m (ELet mp a e body) (lowerTy b)
    MSFix ::
        TermModeGe ModeP m ->
        ModeSideOk sig (ETerm a : g) (ModeP : ms) ModeP body (shiftTy Zero a) ->
        ModeSideOk sig g ms m (EFix a body) a
    MSAbsurd ::
        CoHas sig g co t1 t2 ->
        Apart t1 t2 ->
        ModeSideOk sig g ms m (EAbsurd r co) r
    MSPack ::
        ExistsModeOk k m ->
        TyModeOk sig g ms m w ->
        ModeSideOk sig g ms m payload (instTy b w) ->
        ModeSideOk sig g ms m (EPack (TExists flag k b) w payload) (TExists flag k b)
    MSUnpack ::
        ExistsModeOk k m ->
        ModeSideOk sig g ms m p (TExists f k b) ->
        ModeSideOk sig (ETerm b : EType k : g) (m : m : ms) m body (shiftTy Zero (shiftTy Zero r)) ->
        ModeSideOk sig g ms m (EUnpack mp (TExists f k b) p r body) r
    MSUnpackPack ::
        ExistsModeOk k m ->
        Is r ->
        ModeSideOk sig g ms m (EPack (TExists flag k schema) w payload) (TExists flag k schema) ->
        ModeSideOk sig (ETerm schema : EType k : g) (m : m : ms) m body (shiftTy Zero (shiftTy Zero r)) ->
        ModeSideOk sig g ms m (EUnpackPack mp (TExists flag k schema) w payload body) r
    MSUnpackCase ::
        forall sig g ms m f k d ts pkg r arms ks cs.
        ExistsModeOk k m ->
        ModeSideOk sig g ms m pkg (TExists f k (tConApp d ts)) ->
        LookupAlg sig d ks cs ->
        AltsModeOk sig (EType k : g) (m : ms) m arms cs ->
        ModeSideOk sig g ms m (EUnpackCase (TExists f k (tConApp d ts)) pkg r arms) r
    MSUnpackNested ::
        forall sig g ms m f k1 h k2 d ts pkg r arms ks cs.
        ExistsModeOk k1 m ->
        ExistsModeOk k2 m ->
        ModeSideOk sig g ms m pkg (TExists f k1 (TExists h k2 (tConApp d ts))) ->
        LookupAlg sig d ks cs ->
        AltsModeOk sig (EType k2 : EType k1 : g) (m : m : ms) m arms cs ->
        ModeSideOk sig g ms m (EUnpackNested (TExists f k1 (TExists h k2 (tConApp d ts))) pkg r arms) r
    MSPrivateField ::
        ExistsModeOk k m ->
        ModeSideOk sig g ms m orig (TExists f k b) ->
        ModeSideOk sig g ms m cur (TExists f k b) ->
        ModeSideOk sig g ms m (EPrivateField (TExists f k b) orig cur) (instTy b (THidden orig))
    MSObservedField ::
        ExistsModeOk k m ->
        PackedWitness sig g terminal (TExists f k b) w ->
        ModeSideOk sig g ms m cur (TExists f k b) ->
        ModeSideOk sig g ms m terminal (TExists f k b) ->
        ModeSideOk sig g ms m (EObservedField (TExists f k b) cur terminal) (instTy b w)
    MSObservedCase ::
        forall sig g ms m f k d ts orig cur r arms ks cs.
        ExistsModeOk k m ->
        ModeSideOk sig g ms m orig (TExists f k (tConApp d ts)) ->
        ModeSideOk sig g ms m cur (TExists f k (tConApp d ts)) ->
        LookupAlg sig d ks cs ->
        AltsModeOk sig (ETerm (tConApp d ts) : EType k : g) (m : m : ms) m arms cs ->
        ModeSideOk sig g ms m (EObservedCase (TExists f k (tConApp d ts)) orig cur r arms) r
    MSDelay ::
        TermModeGe ModeP m ->
        HasKind sig g f (KFun mf (KVal TSize) KType) ->
        ModeSideOk
            sig
            g
            ms
            ModeP
            body
            (TAll tm mfa (KVal TSize) (TSizeArr (TSizeLt s (TVar Zero) (shiftTy Zero i)) (TApp (shiftTy Zero f) (TVar Zero)))) ->
        ModeSideOk sig g ms m (EDelay s i f body) (TDelayed s mf i f)
    MSForce ::
        TermModeGe ModeP m ->
        ModeSideOk sig g ms ModeP d (TDelayed s mf i f) ->
        ModeSideOk sig g ms m (EForce j ev d) (TApp f j)
    MSCoerceSize ::
        TermModeGe ModeP m ->
        SizeSubHas sig g sc a b ->
        ModeSideOk sig g ms ModeP e a ->
        ModeSideOk sig g ms m (ECoerceSize e sc) b
    MSCloseCo ::
        TermModeGe ModeP m ->
        ModeSideOk sig (EType (KVal TSize) : g) (ModeP : ms) ModeP body (closeCoBodyTy tgt) ->
        ModeSideOk sig g ms m (ECloseCo tgt body) (closeCoInftyTy tgt)
    MSSizeOrdLam ::
        TermModeGe ModeP m ->
        Is b ->
        ModeSideOk sig (ESizeOrd p : g) (ModeP : ms) ModeP body (shiftTy Zero b) ->
        ModeSideOk sig g ms m (ESizeOrdLam p body) (TSizeArr p b)
    MSSizeOrdApp ::
        TermModeGe ModeP m ->
        ModeSideOk sig g ms ModeP f (TSizeArr p b) ->
        ModeSideOk sig g ms m (ESizeOrdApp f ev) b
    MSSizeSubLam ::
        TermModeGe ModeP m ->
        Is r ->
        ModeSideOk sig (ESizeSub a b : g) (ModeP : ms) ModeP body (shiftTy Zero r) ->
        ModeSideOk sig g ms m (ESizeSubLam a b body) (TSizeArr (TSizeSub a b) r)
    MSSizeSubApp ::
        TermModeGe ModeP m ->
        ModeSideOk sig g ms ModeP f (TSizeArr (TSizeSub a b) r) ->
        ModeSideOk sig g ms m (ESizeSubApp f sc) r

-- | Certified termination-mode overlay pairing 'HasType' with 'ModeSideOk'.
type ModeOk :: Sig -> List Entry -> ModeCtx -> TermMode -> Expr -> Ty -> Type
data ModeOk sig g ms m e a where
    MkModeOk ::
        HasType sig g e a ->
        ModeSideOk sig g ms m e a ->
        ModeOk sig g ms m e a

-- | Forget termination-mode checks to obtain the underlying Dependent Core 'HasType' derivation.
modeOkToHasType :: ModeOk sig g ms m e a -> HasType sig g e a
modeOkToHasType (MkModeOk ht _) = ht

-- | Extract the mode side-derivation from 'ModeOk'.
modeOkToSide :: ModeOk sig g ms m e a -> ModeSideOk sig g ms m e a
modeOkToSide (MkModeOk _ ms) = ms

-- ---------------------------------------------------------------------------
-- 4. Automated single-pass mode checker over HasType
-- ---------------------------------------------------------------------------

-- | Extract constructor list from an algebraic signature lookup.
lookupAlgCons :: foreach (sig :: Sig) -> LookupAlg sig d ks cs -> Is cs
lookupAlgCons sig (LookupAlg ld alg) = case alg of
    AlgInd -> case lookupVal sig ld of
        Is (MkDecl _ cs) -> Is cs
    AlgCo -> case lookupVal sig ld of
        Is (MkCoDecl _ cs) -> Is cs

-- | Extract field types from a 'FieldsOf' witness aligned with constructor slots.
fieldsOfTys :: foreach (slots :: List Slot) -> FieldsOf slots mpis fs -> Is fs
fieldsOfTys [] FieldsOfNil = Is []
fieldsOfTys (SField _ f : slots) (FieldsOfCons rest) = case fieldsOfTys slots rest of
    Is fs -> Is (f : fs)

-- | Single-pass mode checker for well-formed kinds driven structurally by 'WfKind'.
checkKindModeOk ::
    foreach (sig :: Sig) (g :: List Entry) (ms :: ModeCtx) (m :: TermMode) (k :: Kind) ->
    WfKind sig g k ->
    Maybe (KindModeOk sig g ms m k)
checkKindModeOk sig g ms m (KTy KClassSort (TTypeHead _ r)) (WfKTypeHead kr) = case checkTyModeOk sig g ms m r kr of
    Nothing -> Nothing
    Just mr -> Just (KMSort mr)
checkKindModeOk sig g ms m (KTy (KClassVal (TTypeHead _ r)) a) (WfKTy kr ka) = case checkTyModeOk sig g ms m r kr of
    Nothing -> Nothing
    Just mr -> case checkTyModeOk sig g ms m a ka of
        Nothing -> Nothing
        Just ma -> Just (KMTy mr ma)
checkKindModeOk sig g ms m (KFun mf k1 k2) (WfKFun kmf wk1 wk2 _) = case checkTyModeOk sig g ms m mf kmf of
    Nothing -> Nothing
    Just mmf -> case checkKindModeOk sig g ms m k1 wk1 of
        Nothing -> Nothing
        Just mk1 -> case checkKindModeOk sig (EType k1 : g) (m : ms) m k2 wk2 of
            Nothing -> Nothing
            Just mk2 -> Just (KMFun mmf mk1 mk2)
checkKindModeOk sig g ms m (KCoFun t1 t2 k) (WfKCoFun kt1 kt2 wk _) = case checkTyModeOk sig g ms m t1 kt1 of
    Nothing -> Nothing
    Just mt1 -> case checkTyModeOk sig g ms m t2 kt2 of
        Nothing -> Nothing
        Just mt2 -> case checkKindModeOk sig (ECoer t1 t2 : g) (m : ms) m k wk of
            Nothing -> Nothing
            Just mk -> Just (KMCoFun mt1 mt2 mk)

-- | Single-pass mode checker for datatype or family arguments driven structurally by 'KArgs'.
checkKArgsModeOk ::
    foreach (sig :: Sig) (g :: List Entry) (ms :: ModeCtx) (m :: TermMode) (ts :: List Ty) ->
    KArgs sig g ts ks env ->
    Maybe (TysModeOk sig g ms m ts)
checkKArgsModeOk _ _ _ _ [] KArgsNil = Just TMsNil
checkKArgsModeOk sig g ms m (t : ts) (KArgsCons kt rest) = case checkTyModeOk sig g ms m t kt of
    Nothing -> Nothing
    Just mt -> case checkKArgsModeOk sig g ms m ts rest of
        Nothing -> Nothing
        Just mts -> Just (TMsCons mt mts)

-- | Single-pass mode checker for promoted constructor fields driven structurally by 'KFields'.
checkKFieldsModeOk ::
    foreach (sig :: Sig) (g :: List Entry) (ms :: ModeCtx) (m :: TermMode) (fs :: List Ty) ->
    KFields sig g fs fts env ->
    Maybe (TysModeOk sig g ms m fs)
checkKFieldsModeOk _ _ _ _ [] KFieldsNil = Just TMsNil
checkKFieldsModeOk sig g ms m (f : fs) (KFieldsCons _ kf rest) = case checkTyModeOk sig g ms m f kf of
    Nothing -> Nothing
    Just mf -> case checkKFieldsModeOk sig g ms m fs rest of
        Nothing -> Nothing
        Just mfs -> Just (TMsCons mf mfs)

{- | Single-pass type-level mode checker driven structurally by 'HasKind'.
Verifies every embedded 'TTm' or 'THidden' expression at mode @m@ in
@relCtx g@, every index variable at mode @xm >= m@, and every 'TExists'
binder via 'ExistsModeOk'.
-}
checkKRepTysModeOk ::
    foreach (sig :: Sig) (g :: List Entry) (ms :: ModeCtx) (m :: TermMode) (rs :: List Ty) ->
    KRepTys sig g rs ->
    Maybe (TysModeOk sig g ms m rs)
checkKRepTysModeOk _ _ _ _ [] KRepTysNil = Just TMsNil
checkKRepTysModeOk sig g ms m (r : rs) (KRepTysCons kr rest) = case checkTyModeOk sig g ms m r kr of
    Nothing -> Nothing
    Just mr -> case checkKRepTysModeOk sig g ms m rs rest of
        Nothing -> Nothing
        Just mrs -> Just (TMsCons mr mrs)

checkKUTupleRepsModeOk ::
    foreach (sig :: Sig) (g :: List Entry) (ms :: ModeCtx) (m :: TermMode) (rs :: List Ty) (ts :: List Ty) ->
    KUTupleTys sig g rs ts ->
    Maybe (TysModeOk sig g ms m rs)
checkKUTupleRepsModeOk _ _ _ _ [] [] KUTupleTysNil = Just TMsNil
checkKUTupleRepsModeOk sig g ms m (r : rs) (_ : ts) (KUTupleTysCons kr _ rest) = case checkTyModeOk sig g ms m r kr of
    Nothing -> Nothing
    Just mr -> case checkKUTupleRepsModeOk sig g ms m rs ts rest of
        Nothing -> Nothing
        Just mrs -> Just (TMsCons mr mrs)

checkKUTupleTysModeOk ::
    foreach (sig :: Sig) (g :: List Entry) (ms :: ModeCtx) (m :: TermMode) (rs :: List Ty) (ts :: List Ty) ->
    KUTupleTys sig g rs ts ->
    Maybe (TysModeOk sig g ms m ts)
checkKUTupleTysModeOk _ _ _ _ [] [] KUTupleTysNil = Just TMsNil
checkKUTupleTysModeOk sig g ms m (_ : rs) (t : ts) (KUTupleTysCons _ kt rest) = case checkTyModeOk sig g ms m t kt of
    Nothing -> Nothing
    Just mt -> case checkKUTupleTysModeOk sig g ms m rs ts rest of
        Nothing -> Nothing
        Just mts -> Just (TMsCons mt mts)

checkTyModeOk ::
    foreach (sig :: Sig) (g :: List Entry) (ms :: ModeCtx) (m :: TermMode) (t :: Ty) ->
    HasKind sig g t k ->
    Maybe (TyModeOk sig g ms m t)
checkTyModeOk sig g ms m (TVar x) dk = case dk of
    KVarT l wk -> case kindOfD sig g (TVar x) (KVarT l wk) of
        Is k -> case k of
            KTy KClassSort _ -> Just (TMVarType l NIKSort)
            KFun _ _ _ -> Just (TMVarType l NIKFun)
            KCoFun _ _ _ -> Just (TMVarType l NIKCoFun)
            KTy (KClassVal _) _ -> case checkVarMode ms x m of
                Nothing -> Nothing
                Just (MkCheckedVarMode lm gxm) -> Just (TMVarIdx lm gxm)
    KVarTR _ _ -> case checkVarMode ms x m of
        Nothing -> Nothing
        Just (MkCheckedVarMode lm gxm) -> Just (TMVarIdx lm gxm)
    KVarR _ _ -> case checkVarMode ms x m of
        Nothing -> Nothing
        Just (MkCheckedVarMode lm gxm) -> Just (TMVarIdx lm gxm)
    KVarO _ _ -> case checkVarMode ms x m of
        Nothing -> Nothing
        Just (MkCheckedVarMode lm gxm) -> Just (TMVarIdx lm gxm)
checkTyModeOk sig g ms m (THidden pkg) (KHidden _ dpkg) =
    case checkModeSideOkM sig (relCtx g) ms m pkg dpkg of
        Nothing -> Nothing
        Just mp -> Just (TMHidden mp)
checkTyModeOk sig g ms m (TFam _ args) dk = case dk of
    KFamily _ kargs -> case checkKArgsModeOk sig g ms m args kargs of
        Nothing -> Nothing
        Just margs -> Just (TMFam margs)
    KIdxFamily _ kargs _ -> case checkKArgsModeOk sig g ms m args kargs of
        Nothing -> Nothing
        Just margs -> Just (TMFam margs)
checkTyModeOk _ _ _ _ (TPrim _) KPrim = Just TMPrim
checkTyModeOk sig g ms m (TSolo a) (KSolo ka) = case checkTyModeOk sig g ms m a ka of
    Nothing -> Nothing
    Just ma -> Just (TMSolo ma)
checkTyModeOk _ _ _ _ TMatchability KMatchability = Just TMMatchability
checkTyModeOk _ _ _ _ TMultiplicity KMultiplicity = Just TMMultiplicity
checkTyModeOk _ _ _ _ TMultOne KMultOne = Just TMMultOne
checkTyModeOk _ _ _ _ TMultMany KMultMany = Just TMMultMany
checkTyModeOk sig g ms m (TMultMul p q) (KMultMul kp kq) = case checkTyModeOk sig g ms m p kp of
    Nothing -> Nothing
    Just mp -> case checkTyModeOk sig g ms m q kq of
        Nothing -> Nothing
        Just mq -> Just (TMMultMul mp mq)
checkTyModeOk _ _ _ _ TSize KSize = Just TMSize
checkTyModeOk _ _ _ _ TExtSize KExtSize = Just TMExtSize
checkTyModeOk _ _ _ _ TSize0 KSize0 = Just TMSize0
checkTyModeOk sig g ms m (TSizeUp i) (KSizeUp ki) = case checkTyModeOk sig g ms m i ki of
    Nothing -> Nothing
    Just mi -> Just (TMSizeUp mi)
checkTyModeOk sig g ms m (TSizeMax i j) (KSizeMax ki kj) = case checkTyModeOk sig g ms m i ki of
    Nothing -> Nothing
    Just mi -> case checkTyModeOk sig g ms m j kj of
        Nothing -> Nothing
        Just mj -> Just (TMSizeMax mi mj)
checkTyModeOk sig g ms m (TSizeFin i) (KSizeFin ki) = case checkTyModeOk sig g ms m i ki of
    Nothing -> Nothing
    Just mi -> Just (TMSizeFin mi)
checkTyModeOk _ _ _ _ TSizeInfty KSizeInfty = Just TMSizeInfty
checkTyModeOk sig g ms m (TSizeLt _ i j) (KSizeLt ki kj) = case checkTyModeOk sig g ms m i ki of
    Nothing -> Nothing
    Just mi -> case checkTyModeOk sig g ms m j kj of
        Nothing -> Nothing
        Just mj -> Just (TMSizeLt mi mj)
checkTyModeOk sig g ms m (TSizeLe _ i j) (KSizeLe ki kj) = case checkTyModeOk sig g ms m i ki of
    Nothing -> Nothing
    Just mi -> case checkTyModeOk sig g ms m j kj of
        Nothing -> Nothing
        Just mj -> Just (TMSizeLe mi mj)
checkTyModeOk sig g ms m (TSizeSub a b) (KSizeSub ka kb) = case checkTyModeOk sig g ms m a ka of
    Nothing -> Nothing
    Just ma -> case checkTyModeOk sig g ms m b kb of
        Nothing -> Nothing
        Just mb -> Just (TMSizeSub ma mb)
checkTyModeOk sig g ms m (TDelayed _ mf i f) (KDelayed kmf ki kf) = case checkTyModeOk sig g ms m mf kmf of
    Nothing -> Nothing
    Just mmf -> case checkTyModeOk sig g ms m i ki of
        Nothing -> Nothing
        Just mi -> case checkTyModeOk sig g ms m f kf of
            Nothing -> Nothing
            Just mfOk -> Just (TMDelayed mmf mi mfOk)
checkTyModeOk sig g ms m (TSizeArr p b) (KSizeArr kp kb) = case checkTyModeOk sig g ms m p kp of
    Nothing -> Nothing
    Just mp -> case checkTyModeOk sig g ms m b kb of
        Nothing -> Nothing
        Just mb -> Just (TMSizeArr mp mb)
checkTyModeOk sig g ms m (TTypeHead _ r) (KTypeHead kr) = case checkTyModeOk sig g ms m r kr of
    Nothing -> Nothing
    Just mr -> Just (TMTypeHead mr)
checkTyModeOk _ _ _ _ TLevity KLevity = Just TMLevity
checkTyModeOk _ _ _ _ (TLevVal _) KLevVal = Just TMLevVal
checkTyModeOk _ _ _ _ TRuntimeRep KRuntimeRep = Just TMRuntimeRep
checkTyModeOk sig g ms m (TRepBoxed l) (KRepBoxed kl) = case checkTyModeOk sig g ms m l kl of
    Nothing -> Nothing
    Just ml -> Just (TMRepBoxed ml)
checkTyModeOk _ _ _ _ (TRepScalar _) KRepScalar = Just TMRepScalar
checkTyModeOk sig g ms m (TRepTuple rs) (KRepTuple krs) = case checkKRepTysModeOk sig g ms m rs krs of
    Nothing -> Nothing
    Just mrs -> Just (TMRepTuple mrs)
checkTyModeOk sig g ms m (TRepSum rs) (KRepSum krs) = case checkKRepTysModeOk sig g ms m rs krs of
    Nothing -> Nothing
    Just mrs -> Just (TMRepSum mrs)
checkTyModeOk sig g ms m (TStatePrim s) (KStatePrim ks) = case checkTyModeOk sig g ms m s ks of
    Nothing -> Nothing
    Just msOk -> Just (TMStatePrim msOk)
checkTyModeOk sig g ms m (TUnboxedTuple rs ts) (KUTuple kuts) = case checkKUTupleRepsModeOk sig g ms m rs ts kuts of
    Nothing -> Nothing
    Just mrs -> case checkKUTupleTysModeOk sig g ms m rs ts kuts of
        Nothing -> Nothing
        Just mts -> Just (TMUTuple mrs mts)
checkTyModeOk sig g ms m (TUnboxedSum rs ts) (KUSum kuts) = case checkKUTupleRepsModeOk sig g ms m rs ts kuts of
    Nothing -> Nothing
    Just mrs -> case checkKUTupleTysModeOk sig g ms m rs ts kuts of
        Nothing -> Nothing
        Just mts -> Just (TMUSum mrs mts)
checkTyModeOk sig g ms m (TArr _ mf mp (TTypeHead _ r1) (TTypeHead _ r2) a b) (KArr kmf kmp kr1 kr2 ka kb) =
    case checkTyModeOk sig g ms m mf kmf of
        Nothing -> Nothing
        Just mmf -> case checkTyModeOk sig g ms m mp kmp of
            Nothing -> Nothing
            Just mmp -> case checkTyModeOk sig g ms m r1 kr1 of
                Nothing -> Nothing
                Just mr1 -> case checkTyModeOk sig g ms m r2 kr2 of
                    Nothing -> Nothing
                    Just mr2 -> case checkTyModeOk sig g ms m a ka of
                        Nothing -> Nothing
                        Just ma -> case checkTyModeOk sig g ms m b kb of
                            Nothing -> Nothing
                            Just mb -> Just (TMArr mmf mmp mr1 mr2 ma mb)
checkTyModeOk sig g ms m (TAll _ mf k b) (KAll kmf wk kb) = case checkTyModeOk sig g ms m mf kmf of
    Nothing -> Nothing
    Just mmf -> case checkKindModeOk sig g ms m k wk of
        Nothing -> Nothing
        Just mk -> case checkTyModeOk sig (EType k : g) (m : ms) m b kb of
            Nothing -> Nothing
            Just mb -> Just (TMAll mmf mk mb)
checkTyModeOk sig g ms m (TExists _ k b) (KExists wk kb) = case decExistsModeOk k m of
    Nothing -> Nothing
    Just emOk -> case checkKindModeOk sig g ms m k wk of
        Nothing -> Nothing
        Just mk -> case checkTyModeOk sig (EType k : g) (m : ms) m b kb of
            Nothing -> Nothing
            Just mb -> Just (TMExists emOk mk mb)
checkTyModeOk sig g ms m (TPi _ _ mp a b) (KPi _ kmp ka kb) = case checkTyModeOk sig g ms m mp kmp of
    Nothing -> Nothing
    Just mmp -> case checkTyModeOk sig g ms m a ka of
        Nothing -> Nothing
        Just ma -> case checkTyModeOk sig (ERet a : g) (m : ms) m b kb of
            Nothing -> Nothing
            Just mb -> Just (TMPi mmp ma mb)
checkTyModeOk sig g ms m (TCoArr _ _ t1 t2 b) (KCoArr _ _ kt1 kt2 kb) = case checkTyModeOk sig g ms m t1 kt1 of
    Nothing -> Nothing
    Just mt1 -> case checkTyModeOk sig g ms m t2 kt2 of
        Nothing -> Nothing
        Just mt2 -> case checkTyModeOk sig (ECoer t1 t2 : g) (m : ms) m b kb of
            Nothing -> Nothing
            Just mb -> Just (TMCoArr mt1 mt2 mb)
checkTyModeOk sig g ms m (TCoArrR t1 t2 b) (KCoArrR kt1 kt2 kb) = case checkTyModeOk sig g ms m t1 kt1 of
    Nothing -> Nothing
    Just mt1 -> case checkTyModeOk sig g ms m t2 kt2 of
        Nothing -> Nothing
        Just mt2 -> case checkTyModeOk sig (ECoerR t1 t2 : g) (m : ms) m b kb of
            Nothing -> Nothing
            Just mb -> Just (TMCoArrR mt1 mt2 mb)
checkTyModeOk _ _ _ _ (TCon _) (KCon _) = Just TMCon
checkTyModeOk sig g ms m (TApp f a) (KApp kf ka _) = case checkTyModeOk sig g ms m f kf of
    Nothing -> Nothing
    Just mf -> case checkTyModeOk sig g ms m a ka of
        Nothing -> Nothing
        Just ma -> Just (TMApp mf ma)
checkTyModeOk sig g ms m (TCApp f _) (KCApp kf _ _) = case checkTyModeOk sig g ms m f kf of
    Nothing -> Nothing
    Just mf -> Just (TMCApp mf)
checkTyModeOk sig g ms m (TCast t _) (KCast _ kt _) = case checkTyModeOk sig g ms m t kt of
    Nothing -> Nothing
    Just mt -> Just (TMCast mt)
checkTyModeOk sig g ms m (TPro _ _ ts fs) (KPro _ kts _ _ kfs) = case checkKArgsModeOk sig g ms m ts kts of
    Nothing -> Nothing
    Just mts -> case checkKFieldsModeOk sig g ms m fs kfs of
        Nothing -> Nothing
        Just mfs -> Just (TMPro mts mfs)
checkTyModeOk sig g ms m (TTm e) (KTm de _ _) = case checkModeSideOkM sig (relCtx g) ms m e de of
    Nothing -> Nothing
    Just me -> Just (TMTm me)

-- | Check constructor argument slots driven structurally by 'SlotsOkM'.
checkSlotsModeOk ::
    foreach (sig :: Sig) (g :: List Entry) (ms :: ModeCtx) (m :: TermMode) (slots :: List Slot) (es :: List Expr) ->
    SlotsOkM em sig g slots xs kos es env ->
    Maybe (SlotsModeOk sig g ms m slots es)
checkSlotsModeOk _ _ _ _ [] [] SlotsNil = Just SMNil
checkSlotsModeOk sig g ms m (SEx k : slots) es (SlotsEx _ rest) = case decExistsModeOk k m of
    Nothing -> Nothing
    Just emOk -> case checkSlotsModeOk sig g ms m slots es rest of
        Nothing -> Nothing
        Just r -> Just (SMEx emOk r)
checkSlotsModeOk sig g ms m (SEq _ _ _ : slots) es (SlotsEq _ rest) = case checkSlotsModeOk sig g ms m slots es rest of
    Nothing -> Nothing
    Just r -> Just (SMEq r)
checkSlotsModeOk sig g ms m (SEqR _ : slots) es (SlotsEqR _ rest) = case checkSlotsModeOk sig g ms m slots es rest of
    Nothing -> Nothing
    Just r -> Just (SMEqR r)
checkSlotsModeOk sig g ms m (SSizeOrd _ _ _ _ : slots) es (SlotsSizeOrd _ rest) = case decTermModeGe ModeP m of
    Nothing -> Nothing
    Just gP -> case checkSlotsModeOk sig g ms m slots es rest of
        Nothing -> Nothing
        Just r -> Just (SMSizeOrd gP r)
checkSlotsModeOk sig g ms m (SPrimField _ : slots) (e : es) (SlotsPrim de rest) = case checkModeSideOkM sig g ms m e de of
    Nothing -> Nothing
    Just me -> case checkSlotsModeOk sig g ms m slots es rest of
        Nothing -> Nothing
        Just r -> Just (SMPrim me r)
checkSlotsModeOk sig g ms m (SField _ _ : slots) (e : es) (SlotsField _ de rest) = case checkModeSideOkM sig g ms m e de of
    Nothing -> Nothing
    Just me -> case checkSlotsModeOk sig g ms m slots es rest of
        Nothing -> Nothing
        Just r -> Just (SMField me r)

-- | Check one ordinary case alternative, peeling syntactic slot binders at ambient mode @m@.
checkAltArmModeOk ::
    foreach (sig :: Sig) (g :: List Entry) (ms :: ModeCtx) (m :: TermMode) (slots :: List Slot) (alt :: Expr) ->
    HasTypeM em sig g alt r ->
    Maybe (AltArmModeOk sig g ms m slots alt)
checkAltArmModeOk sig g ms m [] alt dAlt = case checkModeSideOkM sig g ms m alt dAlt of
    Nothing -> Nothing
    Just ma -> Just (AltArmNil ma)
checkAltArmModeOk sig g ms m (SEx k : slots) alt dAlt = case alt of
    ETLam _ k' body -> case dAlt of
        TyTLam _ _ db -> case decExistsModeOk k m of
            Nothing -> Nothing
            Just emOk -> case checkAltArmModeOk sig (EType k' : g) (m : ms) m slots body db of
                Nothing -> Nothing
                Just r -> Just (AltArmEx emOk r)
    _ -> checkAltArmProg sig g ms m alt dAlt
checkAltArmModeOk sig g ms m (SEq _ _ (MkEqn _ _) : slots) alt dAlt = case alt of
    ECoLam l' rt' body -> case dAlt of
        TyCoLam _ _ _ _ _ db ->
            case checkAltArmModeOk sig (ECoer l' rt' : g) (m : ms) m slots body db of
                Nothing -> Nothing
                Just r -> Just (AltArmEq r)
    _ -> checkAltArmProg sig g ms m alt dAlt
checkAltArmModeOk sig g ms m (SEqR (MkEqn _ _) : slots) alt dAlt = case alt of
    ECoLamR l' rt' body -> case dAlt of
        TyCoLamR _ _ _ db ->
            case checkAltArmModeOk sig (ECoerR l' rt' : g) (m : ms) m slots body db of
                Nothing -> Nothing
                Just r -> Just (AltArmEqR r)
    _ -> checkAltArmProg sig g ms m alt dAlt
checkAltArmModeOk sig g ms m (SSizeOrd _ _ _ _ : slots) alt dAlt = case alt of
    ESizeOrdLam p body -> case dAlt of
        TySizeOrdLam _ _ _ _ db -> case decTermModeGe ModeP m of
            Nothing -> Nothing
            Just gP -> case checkAltArmModeOk sig (ESizeOrd p : g) (m : ms) m slots body db of
                Nothing -> Nothing
                Just r -> Just (AltArmSizeOrd gP r)
    _ -> checkAltArmProg sig g ms m alt dAlt
checkAltArmModeOk sig g ms m (SPrimField _ : slots) alt dAlt = case alt of
    ELam _ _ a body -> case dAlt of
        TyLam _ _ _ db _ _ ->
            case checkAltArmModeOk sig (ETerm a : g) (m : ms) m slots body db of
                Nothing -> Nothing
                Just r -> Just (AltArmPrim r)
    _ -> checkAltArmProg sig g ms m alt dAlt
checkAltArmModeOk sig g ms m (SField _ _ : slots) alt dAlt = case alt of
    ELam _ _ a body -> case dAlt of
        TyLam _ _ _ db _ _ ->
            case checkAltArmModeOk sig (ETerm a : g) (m : ms) m slots body db of
                Nothing -> Nothing
                Just r -> Just (AltArmField r)
    ELamR _ _ _ a body -> case dAlt of
        TyLamR _ _ _ db ->
            case checkAltArmModeOk sig (ERet a : g) (m : ms) m slots body db of
                Nothing -> Nothing
                Just r -> Just (AltArmFieldR r)
    _ -> checkAltArmProg sig g ms m alt dAlt

-- | Fallback for non-syntactic case arms, permitted only when @ModeP >= m@.
checkAltArmProg ::
    foreach (sig :: Sig) (g :: List Entry) (ms :: ModeCtx) (m :: TermMode) (alt :: Expr) ->
    HasTypeM em sig g alt r ->
    Maybe (AltArmModeOk sig g ms m slots alt)
checkAltArmProg sig g ms m alt dAlt = case decTermModeGe ModeP m of
    Nothing -> Nothing
    Just gP -> case checkModeSideOkM sig g ms ModeP alt dAlt of
        Nothing -> Nothing
        Just ma -> Just (AltArmProg gP ma)

-- | Check ordinary case alternatives driven by 'AltsOkM'.
checkAltsModeOk ::
    foreach (sig :: Sig) (g :: List Entry) (ms :: ModeCtx) (m :: TermMode) (alts :: List Expr) (cs :: List Con) ->
    AltsOkM em sig g q alts cs ts hr r ->
    Maybe (AltsModeOk sig g ms m alts cs)
checkAltsModeOk _ _ _ _ [] [] AltsNil = Just AMNil
checkAltsModeOk sig g ms m (alt : alts) (MkCon slots : cs) (AltsCons _ dAlt rest) =
    case checkAltArmModeOk sig g ms m slots alt dAlt of
        Nothing -> Nothing
        Just arm -> case checkAltsModeOk sig g ms m alts cs rest of
            Nothing -> Nothing
            Just r -> Just (AMCons arm r)

-- | Check one retained case alternative, peeling field binders and the refinement coercion at ambient mode @m@.
checkAltRArmModeOk ::
    foreach (sig :: Sig) (g :: List Entry) (ms :: ModeCtx) (m :: TermMode) (fs :: List Ty) (alt :: Expr) ->
    HasTypeM em sig g alt r ->
    Maybe (AltRArmModeOk sig g ms m fs alt)
checkAltRArmModeOk sig g ms m [] alt dAlt = case alt of
    ECoLam l rt body -> case dAlt of
        TyCoLam _ _ _ _ _ db ->
            case checkModeSideOkM sig (ECoer l rt : g) (m : ms) m body db of
                Nothing -> Nothing
                Just mb -> Just (AltRArmCo mb)
    _ -> checkAltRArmProg sig g ms m alt dAlt
checkAltRArmModeOk sig g ms m (_ : fs) alt dAlt = case alt of
    ELamR _ _ _ a body -> case dAlt of
        TyLamR _ _ _ db ->
            case checkAltRArmModeOk sig (ERet a : g) (m : ms) m fs body db of
                Nothing -> Nothing
                Just r -> Just (AltRArmField r)
    _ -> checkAltRArmProg sig g ms m alt dAlt

-- | Fallback for non-syntactic retained case arms, permitted only when @ModeP >= m@.
checkAltRArmProg ::
    foreach (sig :: Sig) (g :: List Entry) (ms :: ModeCtx) (m :: TermMode) (alt :: Expr) ->
    HasTypeM em sig g alt r ->
    Maybe (AltRArmModeOk sig g ms m fs alt)
checkAltRArmProg sig g ms m alt dAlt = case decTermModeGe ModeP m of
    Nothing -> Nothing
    Just gP -> case checkModeSideOkM sig g ms ModeP alt dAlt of
        Nothing -> Nothing
        Just ma -> Just (AltRArmProg gP ma)

-- | Check retained case alternatives driven by 'AltsROkM'.
checkAltsRModeOk ::
    foreach (sig :: Sig) (g :: List Entry) (ms :: ModeCtx) (m :: TermMode) (alts :: List Expr) (cs :: List Con) ->
    AltsROkM em sig g q alts cs ts i d j r ->
    Maybe (AltsRModeOk sig g ms m alts cs)
checkAltsRModeOk _ _ _ _ [] [] AltsRNil = Just AMRNil
checkAltsRModeOk sig g ms m (alt : alts) (MkCon slots : cs) (AltsRCons fo _ dAlt rest) =
    case fieldsOfTys slots fo of
        Is fs -> case checkAltRArmModeOk sig g ms m fs alt dAlt of
            Nothing -> Nothing
            Just arm -> case checkAltsRModeOk sig g ms m alts cs rest of
                Nothing -> Nothing
                Just r -> Just (AMRCons fo arm r)
checkAltsRModeOk sig g ms m (alt : alts) (MkCon _ : cs) (AltsRConsGadt _ _ dAlt rest) =
    case decTermModeGe ModeP m of
        Nothing -> Nothing
        Just gP -> case checkModeSideOkM sig g ms ModeP alt dAlt of
            Nothing -> Nothing
            Just mAlt -> case checkAltsRModeOk sig g ms m alts cs rest of
                Nothing -> Nothing
                Just r -> Just (AMRConsGadt gP mAlt r)

-- | Check literal case branches driven by 'LitBranchesM'.
checkLitBranchesModeOk ::
    foreach (sig :: Sig) (g :: List Entry) (ms :: ModeCtx) (m :: TermMode) (arms :: List Expr) ->
    LitBranchesM em sig g ks arms r ->
    Maybe (LitBranchesModeOk sig g ms m arms)
checkLitBranchesModeOk _ _ _ _ [] LBNil = Just LBMNil
checkLitBranchesModeOk sig g ms m (arm : arms) (LBCons dArm rest) =
    case checkModeSideOkM sig g ms m arm dArm of
        Nothing -> Nothing
        Just ma -> case checkLitBranchesModeOk sig g ms m arms rest of
            Nothing -> Nothing
            Just r -> Just (LBMCons ma r)

-- | Check a 'ECaseSolo' arm, peeling its field lambda at ambient mode @m@.
checkSoloArmModeOk ::
    foreach (sig :: Sig) (g :: List Entry) (ms :: ModeCtx) (m :: TermMode) (arm :: Expr) ->
    HasTypeM em sig g arm (TArr ModeP (TTm (EMatch Unmatchable)) q TypeHeadLifted h field r) ->
    Maybe (SoloArmModeOk sig g ms m arm r)
checkSoloArmModeOk sig g ms m arm dArm = case arm of
    ELam _ _ a body -> case dArm of
        TyLam _ _ _ db _ _ ->
            case checkModeSideOkM sig (ETerm a : g) (m : ms) m body db of
                Nothing -> Nothing
                Just mb -> Just (SoloArmLam mb)
    _ -> case decTermModeGe ModeP m of
        Nothing -> Nothing
        Just gP -> case checkModeSideOkM sig g ms ModeP arm dArm of
            Nothing -> Nothing
            Just ma -> Just (SoloArmProg gP ma)

checkUTupleModeOk ::
    foreach (sig :: Sig) (g :: List Entry) (ms :: ModeCtx) (es :: List Expr) ->
    UTupleExprsOkM em sig g rs ts es ->
    Maybe (UTupleModeOk sig g ms ts es)
checkUTupleModeOk _ _ _ [] UTupleNil = Just UTMNil
checkUTupleModeOk sig g ms (e : es) (UTupleCons _ _ de rest) = case checkModeSideOkM sig g ms ModeP e de of
    Nothing -> Nothing
    Just me -> case checkUTupleModeOk sig g ms es rest of
        Nothing -> Nothing
        Just mrest -> Just (UTMCons me mrest)

checkUSumAltsModeOk ::
    foreach (sig :: Sig) (g :: List Entry) (ms :: ModeCtx) (arms :: List Expr) ->
    USumAltsOkM em sig g rs ts hr r arms ->
    Maybe (USumAltsModeOk sig g ms rs ts hr r arms)
checkUSumAltsModeOk _ _ _ [] USumAltsNil = Just USAMNil
checkUSumAltsModeOk sig g ms (arm : arms) (USumAltsCons da rest) = case checkModeSideOkM sig g ms ModeP arm da of
    Nothing -> Nothing
    Just ma -> case checkUSumAltsModeOk sig g ms arms rest of
        Nothing -> Nothing
        Just mrest -> Just (USAMCons ma mrest)

-- | Single-pass termination-mode checker driven structurally by 'HasTypeM'.
checkModeSideOkM ::
    foreach (sig :: Sig) (g :: List Entry) (ms :: ModeCtx) (m :: TermMode) (e :: Expr) ->
    HasTypeM em sig g e a ->
    Maybe (ModeSideOk sig g ms m e a)
checkModeSideOkM sig g ms m e d = case e of
    EVar x -> case d of
        TyVar l -> case checkVarMode ms x m of
            Nothing -> Nothing
            Just (MkCheckedVarMode lm gxm) -> Just (MSVar l lm gxm)
        TyVarR l -> case checkVarMode ms x m of
            Nothing -> Nothing
            Just (MkCheckedVarMode lm gxm) -> Just (MSVarR l lm gxm)
        TyVarTR l -> case checkVarMode ms x m of
            Nothing -> Nothing
            Just (MkCheckedVarMode lm gxm) -> Just (MSVarTR l lm gxm)
    ETy (TFam _ args) -> case d of
        TyIdxFamily ld kargs _ -> case decTermModeGe ModeP m of
            Nothing -> Nothing
            Just gP -> case checkKArgsModeOk sig g ms m args kargs of
                Nothing -> Nothing
                Just margs -> Just (MSIdxFamily ld gP margs)
        TyRepIndex iri kt -> case decTermModeGe ModeP m of
            Nothing -> Nothing
            Just gP -> Just (MSRepIndex iri gP kt)
    ETy _ -> case d of
        TyRepIndex iri kt -> case decTermModeGe ModeP m of
            Nothing -> Nothing
            Just gP -> Just (MSRepIndex iri gP kt)
    EMatch _ -> case d of TyMatch -> Just MSMatch
    EMultOne -> case d of TyMultOne -> Just MSMultOne
    EMultMany -> case d of TyMultMany -> Just MSMultMany
    EMultMul p q -> case d of
        TyMultMul dp dq -> case checkModeSideOkM sig g ms m p dp of
            Nothing -> Nothing
            Just mp -> case checkModeSideOkM sig g ms m q dq of
                Nothing -> Nothing
                Just mq -> Just (MSMultMul mp mq)
    EIntAdd _ a b -> case d of
        TyIntAdd da db -> case checkModeSideOkM sig g ms m a da of
            Nothing -> Nothing
            Just ma -> case checkModeSideOkM sig g ms m b db of
                Nothing -> Nothing
                Just mb -> Just (MSIntAdd ma mb)
    EPrimOp1 _ _ a -> case d of
        TyPrimOp1 da -> case decTermModeGe ModeP m of
            Nothing -> Nothing
            Just gP -> case checkModeSideOkM sig g ms ModeP a da of
                Nothing -> Nothing
                Just ma -> Just (MSPrimOp1 gP ma)
    EPrimOp2 _ _ a b -> case d of
        TyPrimOp2 da db -> case decTermModeGe ModeP m of
            Nothing -> Nothing
            Just gP -> case checkModeSideOkM sig g ms ModeP a da of
                Nothing -> Nothing
                Just ma -> case checkModeSideOkM sig g ms ModeP b db of
                    Nothing -> Nothing
                    Just mb -> Just (MSPrimOp2 gP ma mb)
    EUTuple _ _ es -> case d of
        TyUTuple dus -> case decTermModeGe ModeP m of
            Nothing -> Nothing
            Just gP -> case checkUTupleModeOk sig g ms es dus of
                Nothing -> Nothing
                Just mus -> Just (MSUTuple gP mus)
    ECaseUTuple e0 _ arm -> case d of
        TyCaseUTuple de _ _ darm -> case decTermModeGe ModeP m of
            Nothing -> Nothing
            Just gP -> case checkModeSideOkM sig g ms ModeP e0 de of
                Nothing -> Nothing
                Just me -> case checkModeSideOkM sig g ms ModeP arm darm of
                    Nothing -> Nothing
                    Just marm -> Just (MSCaseUTuple gP me marm)
    EUSum _ _ _ e0 -> case d of
        TyUSum _ _ de -> case decTermModeGe ModeP m of
            Nothing -> Nothing
            Just gP -> case checkModeSideOkM sig g ms ModeP e0 de of
                Nothing -> Nothing
                Just me -> Just (MSUSum gP me)
    ECaseUSum e0 _ arms -> case d of
        TyCaseUSum de _ _ darms -> case decTermModeGe ModeP m of
            Nothing -> Nothing
            Just gP -> case checkModeSideOkM sig g ms ModeP e0 de of
                Nothing -> Nothing
                Just me -> case checkUSumAltsModeOk sig g ms arms darms of
                    Nothing -> Nothing
                    Just marms -> Just (MSCaseUSum gP me marms)
    ELit _ -> case d of TyLit -> Just MSLit
    ESize0 -> case d of
        TySize0 -> case decTermModeGe ModeP m of
            Nothing -> Nothing
            Just gP -> Just (MSSize0 gP)
    ESizeUp i -> case d of
        TySizeUp di -> case decTermModeGe ModeP m of
            Nothing -> Nothing
            Just gP -> case checkModeSideOkM sig g ms ModeP i di of
                Nothing -> Nothing
                Just mi -> Just (MSSizeUp gP mi)
    ESizeMax i j -> case d of
        TySizeMax di dj -> case decTermModeGe ModeP m of
            Nothing -> Nothing
            Just gP -> case checkModeSideOkM sig g ms ModeP i di of
                Nothing -> Nothing
                Just mi -> case checkModeSideOkM sig g ms ModeP j dj of
                    Nothing -> Nothing
                    Just mj -> Just (MSSizeMax gP mi mj)
    ESizeFin i -> case d of
        TySizeFin di -> case decTermModeGe ModeP m of
            Nothing -> Nothing
            Just gP -> case checkModeSideOkM sig g ms ModeP i di of
                Nothing -> Nothing
                Just mi -> Just (MSSizeFin gP mi)
    ESizeInfty -> case d of
        TySizeInfty -> case decTermModeGe ModeP m of
            Nothing -> Nothing
            Just gP -> Just (MSSizeInfty gP)
    ELam tm _ a body -> case d of
        TyLam _ _ ka db _ rt -> case checkModeSideOkM sig (ETerm a : g) (tm : ms) tm body db of
            Nothing -> Nothing
            Just mb -> Just (MSLam ka rt mb)
    ELamR tm _ _ a body -> case d of
        TyLamR _ _ _ db -> case checkModeSideOkM sig (ERet a : g) (tm : ms) tm body db of
            Nothing -> Nothing
            Just mb -> Just (MSLamR mb)
    ETLam tm k body -> case d of
        TyTLam _ _ db -> case checkModeSideOkM sig (EType k : g) (tm : ms) tm body db of
            Nothing -> Nothing
            Just mb -> Just (MSTLam mb)
    EApp f arg -> case d of
        TyApp df da -> case arrMode (typeOfD sig g f df) of
            Is tm -> case decTermModeGe tm m of
                Nothing -> Nothing
                Just gtm -> case checkModeSideOkM sig g ms m f df of
                    Nothing -> Nothing
                    Just mf -> case checkModeSideOkM sig g ms tm arg da of
                        Nothing -> Nothing
                        Just ma -> Just (MSApp gtm mf ma)
        TyAppR df da -> case piMode (typeOfD sig g f df) of
            Is tm -> case decTermModeGe tm m of
                Nothing -> Nothing
                Just gtm -> case checkModeSideOkM sig g ms m f df of
                    Nothing -> Nothing
                    Just mf -> case checkModeSideOkM sig g ms tm arg da of
                        Nothing -> Nothing
                        Just ma -> Just (MSAppR gtm mf ma)
    ETApp f t -> case d of
        TyTApp df kt -> case allMode (typeOfD sig g f df) of
            Is tm -> case decTermModeGe tm m of
                Nothing -> Nothing
                Just gtm -> case checkModeSideOkM sig g ms m f df of
                    Nothing -> Nothing
                    Just mf -> case checkTyModeOk sig g ms tm t kt of
                        Nothing -> Nothing
                        Just mt -> Just (MSTApp gtm mf mt)
    ECoLam t1 t2 body -> case d of
        TyCoLam _ _ kt1 kt2 _ db -> case checkModeSideOkM sig (ECoer t1 t2 : g) (m : ms) m body db of
            Nothing -> Nothing
            Just mb -> Just (MSCoLam kt1 kt2 mb)
    ECoLamR t1 t2 body -> case d of
        TyCoLamR _ _ _ db -> case checkModeSideOkM sig (ECoerR t1 t2 : g) (m : ms) m body db of
            Nothing -> Nothing
            Just mb -> Just (MSCoLamR mb)
    ECoApp f _ -> case d of
        TyCoApp df _ -> case checkModeSideOkM sig g ms m f df of
            Nothing -> Nothing
            Just mf -> Just (MSCoApp mf)
    ECoAppR f _ -> case d of
        TyCoAppR df _ -> case checkModeSideOkM sig g ms m f df of
            Nothing -> Nothing
            Just mf -> Just (MSCoAppR mf)
    ECast e0 _ -> case d of
        TyCast de co _ -> case checkModeSideOkM sig g ms m e0 de of
            Nothing -> Nothing
            Just me -> Just (MSCast co me)
    ECastR e0 _ -> case d of
        TyCastR de rco _ -> case checkModeSideOkM sig g ms m e0 de of
            Nothing -> Nothing
            Just me -> Just (MSCastR rco me)
    ESubMult e0 _ -> case d of
        TySubMult de sc -> case checkModeSideOkM sig g ms m e0 de of
            Nothing -> Nothing
            Just me -> Just (MSSubMult sc me)
    ECon _ _ _ _ _ _ es -> case d of
        TyCon ldAlg@(LookupAlg ld alg) lc _ slotsOk -> case lookupAlgCons sig ldAlg of
            Is cs -> case lookupVal cs lc of
                Is (MkCon slots) -> case alg of
                    AlgInd -> case checkSlotsModeOk sig g ms m slots es slotsOk of
                        Nothing -> Nothing
                        Just sok -> Just (MSCon ld AlgInd (case m of ModeL -> TMGeRefl; ModeP -> TMGeLP) lc sok)
                    AlgCo -> case decTermModeGe ModeP m of
                        Nothing -> Nothing
                        Just gP -> case checkSlotsModeOk sig g ms m slots es slotsOk of
                            Nothing -> Nothing
                            Just sok -> Just (MSCon ld AlgCo gP lc sok)
    ESolo e0 -> case d of
        TySolo _ de -> case checkModeSideOkM sig g ms m e0 de of
            Nothing -> Nothing
            Just me -> Just (MSSolo me)
    ECaseSolo e0 arm -> case d of
        TyCaseSolo _ de darm _ -> case checkModeSideOkM sig g ms m e0 de of
            Nothing -> Nothing
            Just me -> case checkSoloArmModeOk sig g ms m arm darm of
                Nothing -> Nothing
                Just ma -> Just (MSCaseSolo me ma)
    ECaseMatch e0 _ dm du -> case d of
        TyCaseMatch de _ ddm ddu -> case checkModeSideOkM sig g ms m e0 de of
            Nothing -> Nothing
            Just me -> case checkModeSideOkM sig g ms m dm ddm of
                Nothing -> Nothing
                Just mm -> case checkModeSideOkM sig g ms m du ddu of
                    Nothing -> Nothing
                    Just mu -> Just (MSCaseMatch me mm mu)
    ECaseLit e0 _ _ arms def -> case d of
        TyCaseLit de _ _ lbs ddef -> case typeOfD sig g e0 de of
            Is (TPrim p) -> case checkModeSideOkM sig g ms m e0 de of
                Nothing -> Nothing
                Just me -> case checkLitBranchesModeOk sig (ETerm (TPrim p) : g) (m : ms) m arms lbs of
                    Nothing -> Nothing
                    Just mlbs -> case checkModeSideOkM sig (ETerm (TPrim p) : g) (m : ms) m def ddef of
                        Nothing -> Nothing
                        Just mdef -> Just (MSCaseLit me mlbs mdef)
    ECase _ e0 _ alts -> case d of
        TyCase _ de (ld :: LookupAlg sig d' ks' cs') (kar :: KArgs sig g ts' ks' []) _ altsOk ->
            case applyArgsSplit (typeOfD sig g e0 de) kar of
                Is2 (TCon _) ts -> case lookupAlgCons sig ld of
                    Is cs -> case checkModeSideOkM sig g ms m e0 de of
                        Nothing -> Nothing
                        Just me -> case checkAltsModeOk sig g ms m alts cs altsOk of
                            Nothing -> Nothing
                            Just ma -> Just (MSCase @_ @_ @_ @_ @d' @ts' (Is ts) me ld ma)
    ECaseR _ _ e0 _ _ alts -> case d of
        TyCaseR _ de _ _ (ld :: LookupAlg sig d' ks' cs') (kar :: KArgs sig g ts' ks' []) _ altsOk ->
            case applyArgsSplit (typeOfD sig g e0 de) kar of
                Is2 (TCon _) ts -> case lookupAlgCons sig ld of
                    Is cs -> case checkModeSideOkM sig g ms m e0 de of
                        Nothing -> Nothing
                        Just me -> case checkAltsRModeOk sig g ms m alts cs altsOk of
                            Nothing -> Nothing
                            Just ma -> Just (MSCaseR @_ @_ @_ @_ @d' @ts' (Is ts) me ld ma)
    ELet _ a e0 body -> case d of
        TyLet _ _ de db _ _ -> case checkModeSideOkM sig g ms m e0 de of
            Nothing -> Nothing
            Just me -> case checkModeSideOkM sig (ETerm a : g) (m : ms) m body db of
                Nothing -> Nothing
                Just mb -> Just (MSLet me mb)
    EFix a body -> case d of
        TyFix _ db -> case decTermModeGe ModeP m of
            Nothing -> Nothing
            Just gP -> case checkModeSideOkM sig (ETerm a : g) (ModeP : ms) ModeP body db of
                Nothing -> Nothing
                Just mb -> Just (MSFix gP mb)
    EAbsurd _ _ -> case d of
        TyAbsurd co ap _ -> Just (MSAbsurd co ap)
    EPack (TExists _ k _) w payload -> case d of
        TyPack _ dw dp -> case decExistsModeOk k m of
            Nothing -> Nothing
            Just emOk -> case checkTyModeOk sig g ms m w dw of
                Nothing -> Nothing
                Just mw -> case checkModeSideOkM sig g ms m payload dp of
                    Nothing -> Nothing
                    Just mp -> Just (MSPack emOk mw mp)
    EPack _ _ _ -> case d of {}
    EUnpack _ (TExists _ k b) p _ body -> case d of
        TyUnpack _ _ _ dp db -> case decExistsModeOk k m of
            Nothing -> Nothing
            Just emOk -> case checkModeSideOkM sig g ms m p dp of
                Nothing -> Nothing
                Just mp -> case checkModeSideOkM sig (ETerm b : EType k : g) (m : m : ms) m body db of
                    Nothing -> Nothing
                    Just mb -> Just (MSUnpack emOk mp mb)
    EUnpack _ _ _ _ _ -> case d of {}
    EUnpackPack _ (TExists _ k schema) w payload body -> case d of
        TyUnpackPack _ ir (TyPack _ dw dPayload) db -> case decExistsModeOk k m of
            Nothing -> Nothing
            Just emOk -> case checkTyModeOk sig g ms m w dw of
                Nothing -> Nothing
                Just mw -> case checkModeSideOkM sig g ms m payload dPayload of
                    Nothing -> Nothing
                    Just mp -> case checkModeSideOkM sig (ETerm schema : EType k : g) (m : m : ms) m body db of
                        Nothing -> Nothing
                        Just mb -> Just (MSUnpackPack emOk ir (MSPack emOk mw mp) mb)
    EUnpackPack _ _ _ _ _ -> case d of {}
    EUnpackCase (TExists _ k _) pkg _ arms -> case d of
        TyUnpackCase (Is d') (Is ts') _ dp ld _ _ altsOk -> case decExistsModeOk k m of
            Nothing -> Nothing
            Just emOk -> case lookupAlgCons sig ld of
                Is cs -> case checkModeSideOkM sig g ms m pkg dp of
                    Nothing -> Nothing
                    Just mp -> case checkAltsModeOk sig (EType k : g) (m : ms) m arms cs altsOk of
                        Nothing -> Nothing
                        Just ma -> Just (MSUnpackCase @_ @_ @_ @_ @_ @_ @d' @ts' emOk mp ld ma)
    EUnpackCase _ _ _ _ -> case d of {}
    EUnpackNested (TExists _ k1 (TExists _ k2 _)) pkg _ arms -> case d of
        TyUnpackNested (Is d') (Is ts') _ dp ld _ _ altsOk -> case decExistsModeOk k1 m of
            Nothing -> Nothing
            Just emOk1 -> case decExistsModeOk k2 m of
                Nothing -> Nothing
                Just emOk2 -> case lookupAlgCons sig ld of
                    Is cs -> case checkModeSideOkM sig g ms m pkg dp of
                        Nothing -> Nothing
                        Just mp -> case checkAltsModeOk sig (EType k2 : EType k1 : g) (m : m : ms) m arms cs altsOk of
                            Nothing -> Nothing
                            Just ma -> Just (MSUnpackNested @_ @_ @_ @_ @_ @_ @_ @_ @d' @ts' emOk1 emOk2 mp ld ma)
    EUnpackNested _ _ _ _ -> case d of {}
    EPrivateField (TExists _ k _) orig cur -> case d of
        TyPrivateField _ _ dorig dcur _ -> case decExistsModeOk k m of
            Nothing -> Nothing
            Just emOk -> case checkModeSideOkM sig g ms m orig dorig of
                Nothing -> Nothing
                Just mo -> case checkModeSideOkM sig g ms m cur dcur of
                    Nothing -> Nothing
                    Just mc -> Just (MSPrivateField emOk mo mc)
    EPrivateField _ _ _ -> case d of {}
    EObservedField (TExists _ k _) cur terminal -> case d of
        TyObservedField obs dcur dterm _ -> case decExistsModeOk k m of
            Nothing -> Nothing
            Just emOk -> case checkModeSideOkM sig g ms m cur dcur of
                Nothing -> Nothing
                Just mc -> case checkModeSideOkM sig g ms m terminal dterm of
                    Nothing -> Nothing
                    Just mt -> Just (MSObservedField emOk obs mc mt)
    EObservedField _ _ _ -> case d of {}
    EObservedCase (TExists _ k _) orig cur _ arms -> case d of
        TyObservedCase (Is d') (Is ts') _ dorig dcur _ ld _ _ altsOk -> case decExistsModeOk k m of
            Nothing -> Nothing
            Just emOk -> case lookupAlgCons sig ld of
                Is cs -> case checkModeSideOkM sig g ms m orig dorig of
                    Nothing -> Nothing
                    Just mo -> case checkModeSideOkM sig g ms m cur dcur of
                        Nothing -> Nothing
                        Just mc -> case checkAltsModeOk sig (ETerm (tConApp d' ts') : EType k : g) (m : m : ms) m arms cs altsOk of
                            Nothing -> Nothing
                            Just ma -> Just (MSObservedCase @_ @_ @_ @_ @_ @_ @d' @ts' emOk mo mc ld ma)
    EObservedCase _ _ _ _ _ -> case d of {}
    EDelay _ _ _ body -> case d of
        TyDelay _ _ kf db -> case decTermModeGe ModeP m of
            Nothing -> Nothing
            Just gP -> case checkModeSideOkM sig g ms ModeP body db of
                Nothing -> Nothing
                Just mb -> Just (MSDelay gP kf mb)
    EForce _ _ dd -> case d of
        TyForce ddd _ _ -> case decTermModeGe ModeP m of
            Nothing -> Nothing
            Just gP -> case checkModeSideOkM sig g ms ModeP dd ddd of
                Nothing -> Nothing
                Just md -> Just (MSForce gP md)
    ECoerceSize e0 _ -> case d of
        TyCoerceSize de sc -> case decTermModeGe ModeP m of
            Nothing -> Nothing
            Just gP -> case checkModeSideOkM sig g ms ModeP e0 de of
                Nothing -> Nothing
                Just me -> Just (MSCoerceSize gP sc me)
    ECloseCo _ body -> case d of
        TyCloseCo _ db -> case decTermModeGe ModeP m of
            Nothing -> Nothing
            Just gP -> case checkModeSideOkM sig (EType (kVal TSize) : g) (ModeP : ms) ModeP body db of
                Nothing -> Nothing
                Just mb -> Just (MSCloseCo gP mb)
    ESizeOrdLam p body -> case d of
        TySizeOrdLam _ _ ib _ db -> case decTermModeGe ModeP m of
            Nothing -> Nothing
            Just gP -> case checkModeSideOkM sig (ESizeOrd p : g) (ModeP : ms) ModeP body db of
                Nothing -> Nothing
                Just mb -> Just (MSSizeOrdLam gP ib mb)
    ESizeOrdApp f _ -> case d of
        TySizeOrdApp df _ -> case decTermModeGe ModeP m of
            Nothing -> Nothing
            Just gP -> case checkModeSideOkM sig g ms ModeP f df of
                Nothing -> Nothing
                Just mf -> Just (MSSizeOrdApp gP mf)
    ESizeSubLam a b body -> case d of
        TySizeSubLam _ _ ir _ db -> case decTermModeGe ModeP m of
            Nothing -> Nothing
            Just gP -> case checkModeSideOkM sig (ESizeSub a b : g) (ModeP : ms) ModeP body db of
                Nothing -> Nothing
                Just mb -> Just (MSSizeSubLam gP ir mb)
    ESizeSubApp f _ -> case d of
        TySizeSubApp df _ -> case decTermModeGe ModeP m of
            Nothing -> Nothing
            Just gP -> case checkModeSideOkM sig g ms ModeP f df of
                Nothing -> Nothing
                Just mf -> Just (MSSizeSubApp gP mf)

-- | Single-pass termination-mode checker driven structurally by runtime 'HasType'.
checkModeSideOk ::
    foreach (sig :: Sig) (g :: List Entry) (ms :: ModeCtx) (m :: TermMode) (e :: Expr) ->
    HasType sig g e a ->
    Maybe (ModeSideOk sig g ms m e a)
checkModeSideOk = checkModeSideOkM

-- | Result of checking that variable @x@ satisfies mode independence @xm >= m@.
type CheckedVarMode :: ModeCtx -> Nat -> TermMode -> Type
data CheckedVarMode ms x m where
    MkCheckedVarMode :: LookupMode ms x xm -> TermModeGe xm m -> CheckedVarMode ms x m

-- | Helper checking a variable's mode independence @xm >= m@.
checkVarMode ::
    foreach (ms :: ModeCtx) (x :: Nat) (m :: TermMode) ->
    Maybe (CheckedVarMode ms x m)
checkVarMode ms x m = case lookupModeAt ms x of
    Nothing -> Nothing
    Just (MkFoundMode xm lm) -> case decTermModeGe xm m of
        Nothing -> Nothing
        Just gxm -> Just (MkCheckedVarMode lm gxm)

-- | Check termination mode on a typed Dependent Core expression.
checkModeOk ::
    foreach (sig :: Sig) (g :: List Entry) (ms :: ModeCtx) (m :: TermMode) (e :: Expr) ->
    HasType sig g e a ->
    Maybe (ModeOk sig g ms m e a)
checkModeOk sig g ms m e ht = case checkModeSideOk sig g ms m e ht of
    Nothing -> Nothing
    Just side -> Just (MkModeOk ht side)

-- | Check termination mode on a closed typed Dependent Core expression.
checkModeOkClosed ::
    foreach (sig :: Sig) (m :: TermMode) (e :: Expr) ->
    HasType sig [] e a ->
    Maybe (ModeOk sig [] [] m e a)
checkModeOkClosed sig m e ht = checkModeOk sig [] [] m e ht

-- ---------------------------------------------------------------------------
-- 5. Determinacy and type-level soundness guards
-- ---------------------------------------------------------------------------

-- | Local determinacy helper for 'PackedWitness'.
packedWitnessUnique :: PackedWitness sig g t schema w1 -> PackedWitness sig g t schema w2 -> w1 :~: w2
packedWitnessUnique (BareWitness _) (BareWitness _) = Refl
packedWitnessUnique (CastWitness _ _) (CastWitness _ _) = Refl

-- | Unconditional type determinacy between 'HasType' and 'ModeSideOk' at every mode @m@.
modeSideTyEq :: HasType sig g e a1 -> ModeSideOk sig g ms m e a2 -> a1 :~: a2
modeSideTyEq (TyVar l1) (MSVar l2 _ _) = case lookupEntryUnique l1 l2 of Refl -> Refl
modeSideTyEq (TyVar l1) (MSVarR l2 _ _) = case lookupEntryUnique l1 l2 of {}
modeSideTyEq (TyVar l1) (MSVarTR l2 _ _) = case lookupEntryUnique l1 l2 of {}
modeSideTyEq (TyVarR l1) (MSVar l2 _ _) = case lookupEntryUnique l1 l2 of {}
modeSideTyEq (TyVarR l1) (MSVarR l2 _ _) = case lookupEntryUnique l1 l2 of Refl -> Refl
modeSideTyEq (TyVarR l1) (MSVarTR l2 _ _) = case lookupEntryUnique l1 l2 of {}
modeSideTyEq (TyVarTR l1) (MSVar l2 _ _) = case lookupEntryUnique l1 l2 of {}
modeSideTyEq (TyVarTR l1) (MSVarR l2 _ _) = case lookupEntryUnique l1 l2 of {}
modeSideTyEq (TyVarTR l1) (MSVarTR l2 _ _) = case lookupEntryUnique l1 l2 of Refl -> Refl
modeSideTyEq TyMatch MSMatch = Refl
modeSideTyEq TyMultOne MSMultOne = Refl
modeSideTyEq TyMultMany MSMultMany = Refl
modeSideTyEq (TyMultMul _ _) (MSMultMul _ _) = Refl
modeSideTyEq (TyIntAdd _ _) (MSIntAdd _ _) = Refl
modeSideTyEq (TyPrimOp1 _) (MSPrimOp1 _ _) = Refl
modeSideTyEq (TyPrimOp2 _ _) (MSPrimOp2 _ _ _) = Refl
modeSideTyEq (TyUTuple _) (MSUTuple _ _) = Refl
modeSideTyEq (TyCaseUTuple _ _ _ _) (MSCaseUTuple _ _ _) = Refl
modeSideTyEq (TyUSum _ _ _) (MSUSum _ _) = Refl
modeSideTyEq (TyCaseUSum _ _ _ _) (MSCaseUSum _ _ _) = Refl
modeSideTyEq TyLit MSLit = Refl
modeSideTyEq TySize0 (MSSize0 _) = Refl
modeSideTyEq (TySizeUp _) (MSSizeUp _ _) = Refl
modeSideTyEq (TySizeMax _ _) (MSSizeMax _ _ _) = Refl
modeSideTyEq (TySizeFin _) (MSSizeFin _ _) = Refl
modeSideTyEq TySizeInfty (MSSizeInfty _) = Refl
modeSideTyEq (TyLam _ _ ka1 db1 _ (RuntimeType _ kb1)) (MSLam ka2 (RuntimeType _ kb2) mb2) =
    case kindUnique ka1 ka2 of
        Refl -> case modeSideTyEq db1 mb2 of
            Refl -> case kindUnique kb1 kb2 of Refl -> Refl
modeSideTyEq (TyLamR _ _ _ db1) (MSLamR mb2) = case modeSideTyEq db1 mb2 of Refl -> Refl
modeSideTyEq (TyTLam _ _ db1) (MSTLam mb2) = case modeSideTyEq db1 mb2 of Refl -> Refl
modeSideTyEq (TyApp df1 _) (MSApp _ mf2 _) = case modeSideTyEq df1 mf2 of Refl -> Refl
modeSideTyEq (TyApp df1 _) (MSAppR _ mf2 _) = case modeSideTyEq df1 mf2 of {}
modeSideTyEq (TyAppR df1 _) (MSApp _ mf2 _) = case modeSideTyEq df1 mf2 of {}
modeSideTyEq (TyAppR df1 _) (MSAppR _ mf2 _) = case modeSideTyEq df1 mf2 of Refl -> Refl
modeSideTyEq (TyTApp df1 _) (MSTApp _ mf2 _) = case modeSideTyEq df1 mf2 of Refl -> Refl
modeSideTyEq (TyCoLam _ _ kt1a kt2a _ db1) (MSCoLam kt1b kt2b mb2) =
    case kindUnique kt1a kt1b of
        Refl -> case kindUnique kt2a kt2b of
            Refl -> case modeSideTyEq db1 mb2 of Refl -> Refl
modeSideTyEq (TyCoLamR _ _ _ db1) (MSCoLamR mb2) = case modeSideTyEq db1 mb2 of Refl -> Refl
modeSideTyEq (TyCoApp df1 _) (MSCoApp mf2) = case modeSideTyEq df1 mf2 of Refl -> Refl
modeSideTyEq (TyCoAppR df1 _) (MSCoAppR mf2) = case modeSideTyEq df1 mf2 of Refl -> Refl
modeSideTyEq (TyCast _ co1 _) (MSCast co2 _) = case coUnique co1 co2 of CoEndsEq _ eq -> eq
modeSideTyEq (TyCastR _ rco1 _) (MSCastR rco2 _) = case rcoUnique rco1 rco2 of CoEndsEq _ eq -> eq
modeSideTyEq (TySubMult _ sc1) (MSSubMult sc2 _) = case subMultUnique sc1 sc2 of CoEndsEq _ eq -> eq
modeSideTyEq (TyCon _ _ _ _) (MSCon _ _ _ _ _) = Refl
modeSideTyEq (TySolo _ de1) (MSSolo me2) = case modeSideTyEq de1 me2 of Refl -> Refl
modeSideTyEq (TyCaseSolo _ _ da1 _) (MSCaseSolo _ sarm2) = case sarm2 of
    SoloArmLam mb2 -> case da1 of
        TyLam _ _ _ db1 _ _ -> case modeSideTyEq db1 mb2 of Refl -> Refl
    SoloArmProg _ ma2 -> case modeSideTyEq da1 ma2 of Refl -> Refl
modeSideTyEq (TyCaseMatch _ _ _ _) (MSCaseMatch _ _ _) = Refl
modeSideTyEq (TyCaseLit _ _ _ _ _) (MSCaseLit _ _ _) = Refl
modeSideTyEq (TyCase _ _ _ _ _ _) (MSCase _ _ _ _) = Refl
modeSideTyEq (TyCaseR _ _ _ _ _ _ _ _) (MSCaseR _ _ _ _) = Refl
modeSideTyEq (TyLet _ _ _ db1 _ _) (MSLet _ mb2) = case modeSideTyEq db1 mb2 of Refl -> Refl
modeSideTyEq (TyFix _ _) (MSFix _ _) = Refl
modeSideTyEq (TyAbsurd _ _ _) (MSAbsurd _ _) = Refl
modeSideTyEq (TyPack _ _ _) (MSPack _ _ _) = Refl
modeSideTyEq (TyUnpack _ _ _ _ _) (MSUnpack _ _ _) = Refl
modeSideTyEq (TyUnpackPack _ (Is r1) _ db1) (MSUnpackPack _ (Is r2) _ mb2) =
    shiftTyInj Zero r1 r2 (shiftTyInj Zero (shiftTy Zero r1) (shiftTy Zero r2) (modeSideTyEq db1 mb2))
modeSideTyEq (TyUnpackCase _ _ _ _ _ _ _ _) (MSUnpackCase _ _ _ _) = Refl
modeSideTyEq (TyUnpackNested _ _ _ _ _ _ _ _) (MSUnpackNested _ _ _ _ _) = Refl
modeSideTyEq (TyPrivateField _ _ _ _ _) (MSPrivateField _ _ _) = Refl
modeSideTyEq (TyObservedField obs1 _ _ _) (MSObservedField _ obs2 _ _) = case packedWitnessUnique obs1 obs2 of Refl -> Refl
modeSideTyEq (TyObservedCase _ _ _ _ _ _ _ _ _ _) (MSObservedCase _ _ _ _ _) = Refl
modeSideTyEq (TyDelay _ _ kf1 _) (MSDelay _ kf2 _) = case kindUnique kf1 kf2 of Refl -> Refl
modeSideTyEq (TyForce dd1 _ _) (MSForce _ md2) = case modeSideTyEq dd1 md2 of Refl -> Refl
modeSideTyEq (TyCoerceSize _ sc1) (MSCoerceSize _ sc2 _) = case Step.sizeSubUnique sc1 sc2 of Eq2 _ eq -> eq
modeSideTyEq (TyCloseCo _ _) (MSCloseCo _ _) = Refl
modeSideTyEq (TySizeOrdLam _ _ (Is b1) _ db1) (MSSizeOrdLam _ (Is b2) mb2) =
    case shiftTyInj Zero b1 b2 (modeSideTyEq db1 mb2) of Refl -> Refl
modeSideTyEq (TySizeOrdApp df1 _) (MSSizeOrdApp _ mf2) = case modeSideTyEq df1 mf2 of Refl -> Refl
modeSideTyEq (TySizeSubLam _ _ (Is r1) _ db1) (MSSizeSubLam _ (Is r2) mb2) =
    case shiftTyInj Zero r1 r2 (modeSideTyEq db1 mb2) of Refl -> Refl
modeSideTyEq (TySizeSubApp df1 _) (MSSizeSubApp _ mf2) = case modeSideTyEq df1 mf2 of Refl -> Refl

-- | General recursion ('EFix') cannot inhabit logical mode ('ModeL').
noFixInLogicalMode :: ModeOk sig g ms ModeL (EFix a b) t -> Void
noFixInLogicalMode (MkModeOk _ (MSFix g _)) = notProgGeLogical g

-- | Coinductive constructors ('MkCoDecl') cannot inhabit logical mode ('ModeL').
noCoDeclInLogicalMode ::
    ModeOk sig g ms ModeL (ECon d j ts ord xs kos es) t ->
    Lookup sig d (MkCoDecl ks cs) ->
    Void
noCoDeclInLogicalMode (MkModeOk _ (MSCon ld alg g _ _)) lco = case lookupUnique ld lco of
    Refl -> case alg of
        AlgCo -> notProgGeLogical g

-- | An erased type application carrying 'EFix' cannot inhabit logical mode ('ModeL').
noFixInErasedTAppLogicalMode ::
    ModeOk sig g ms ModeL (ETApp f (TTm (EFix a b))) r ->
    Void
noFixInErasedTAppLogicalMode (MkModeOk _ (MSTApp gtm _ (TMTm (MSFix gP _)))) = case gtm of
    TMGeRefl -> notProgGeLogical gP

-- | Packing a strong existential over 'KType' cannot inhabit logical mode ('ModeL').
noPackKTypeInLogicalMode ::
    ModeOk sig g ms ModeL (EPack (TExists flag KType b) w payload) r ->
    Void
noPackKTypeInLogicalMode (MkModeOk _ (MSPack emOk _ _)) = noExistsTypeInLogicalMode emOk

-- | Unpacking a strong existential over 'KType' cannot inhabit logical mode ('ModeL').
noUnpackKTypeInLogicalMode ::
    ModeOk sig g ms ModeL (EUnpack mp (TExists flag KType b) p r body) t ->
    Void
noUnpackKTypeInLogicalMode (MkModeOk _ (MSUnpack emOk _ _)) = noExistsTypeInLogicalMode emOk

-- | Strong private-field projection over 'KType' cannot inhabit logical mode ('ModeL').
noPrivateFieldKTypeInLogicalMode ::
    ModeOk sig g ms ModeL (EPrivateField (TExists flag KType b) orig cur) t ->
    Void
noPrivateFieldKTypeInLogicalMode (MkModeOk _ (MSPrivateField emOk _ _)) = noExistsTypeInLogicalMode emOk

-- | Passing @TExists flag KType b@ as an erased type argument cannot inhabit logical mode ('ModeL').
noTExistsKTypeInTAppLogicalMode ::
    ModeOk sig g ms ModeL (ETApp f (TExists flag KType b)) r ->
    Void
noTExistsKTypeInTAppLogicalMode (MkModeOk _ (MSTApp gtm _ (TMExists emOk _ _))) = case gtm of
    TMGeRefl -> noExistsTypeInLogicalMode emOk

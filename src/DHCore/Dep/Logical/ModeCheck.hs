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
bridge into the System T strong normalization compiler
("DHCore.Dep.Hilbert.SystemTCompile").

See Note [Adjoint mode checking and case-arm soundness].
-}
module DHCore.Dep.Logical.ModeCheck (
    -- * Mode contexts and lookup
    ModeCtx,
    LookupMode (..),
    FoundMode (..),
    lookupModeAt,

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
    checkModeSideOk,
    checkModeOk,
    checkModeOkClosed,

    -- * Type-level soundness guards
    noFixInLogicalMode,
    noCoDeclInLogicalMode,

    -- * System T strong normalization bridge
    logicalModeToSystemTSN,
    logicalModeExtToSystemTSN,
) where

import DHCore.Dep.Adjoint.Mode (
    TermModeGe (..),
    decTermModeGe,
    declTermMode (..),
    notProgGeLogical,
 )
import DHCore.Dep.Context (
    Is (..),
    allMode,
    arrMode,
    lookupVal,
    piMode,
    typeOfD,
 )
import DHCore.Dep.Hilbert.SystemTCompile (
    CompiledSN (..),
    RecognizedLogicalSysT (..),
    compileSystemTExtSN,
    compileSystemTSN,
    recognizeLogicalSystemT,
    recognizeSystemTExt,
 )
import DHCore.Dep.Logical.Universe (LogicalWfSig (..))
import DHCore.Dep.Prim (PrimTy (PInt), litType (..))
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
import DHCore.Dep.Syntax (
    Expr (..),
    Kind (..),
    MatchFlag (..),
    TermMode (..),
    Ty (..),
    closeCoBodyTy (..),
    closeCoInftyTy (..),
    instCo (..),
    instRCo (..),
    instTm (..),
    instTy (..),
    lowerTy (..),
    shiftTy (..),
    tConApp (..),
 )
import DHCore.Dep.Typing (
    AltsOk,
    AltsOkM (..),
    AltsROk,
    AltsROkM (..),
    Apart,
    CoHas,
    Entry (..),
    HasType,
    HasTypeM (..),
    KArgs,
    LitBranches,
    LitBranchesM (..),
    PackedWitness,
    RCoHas,
    SlotsOk,
    SlotsOkM (..),
    SubMultHas,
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
  4. Automated single-pass checking ('checkModeOk') drives 'ModeSideOk'
     directly from 'HasType' using 'typeOfD', 'arrMode', 'piMode', and
     'allMode', and closed 'ModeL' derivations bridge into System T strong
     normalization via 'logicalModeToSystemTSN' and 'logicalModeExtToSystemTSN'.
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
-- 2. Certified termination-mode side-judgment and overlay
-- ---------------------------------------------------------------------------

-- | Mode-checked constructor argument expressions aligned with 'Slot's.
type SlotsModeOk :: Sig -> List Entry -> ModeCtx -> TermMode -> List Slot -> List Expr -> Type
data SlotsModeOk sig g ms m slots es where
    SMNil :: SlotsModeOk sig g ms m [] []
    SMEx :: SlotsModeOk sig g ms m slots es -> SlotsModeOk sig g ms m (SEx k : slots) es
    SMEq :: SlotsModeOk sig g ms m slots es -> SlotsModeOk sig g ms m (SEq eq : slots) es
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
        AltArmModeOk sig (EType k' : g) (m : ms) m slots body ->
        AltArmModeOk sig g ms m (SEx k : slots) (ETLam tm k' body)
    AltArmEq ::
        AltArmModeOk sig (ECoer l' rt' : g) (m : ms) m slots body ->
        AltArmModeOk sig g ms m (SEq (MkEqn l rt) : slots) (ECoLam l' rt' body)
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

-- | Mode-checked primitive literal case branches.
type LitBranchesModeOk :: Sig -> List Entry -> ModeCtx -> TermMode -> List Expr -> Type
data LitBranchesModeOk sig g ms m arms where
    LBMNil :: LitBranchesModeOk sig g ms m []
    LBMCons ::
        ModeSideOk sig g ms m arm r ->
        LitBranchesModeOk sig g ms m arms ->
        LitBranchesModeOk sig g ms m (arm : arms)

-- | Mode-checked 'ECaseSolo' arm peeling its field binder at ambient mode @m@.
type SoloArmModeOk :: Sig -> List Entry -> ModeCtx -> TermMode -> Expr -> Type
data SoloArmModeOk sig g ms m arm where
    SoloArmLam ::
        ModeSideOk sig (ETerm a : g) (m : ms) m body r ->
        SoloArmModeOk sig g ms m (ELam tm mp a body)
    SoloArmProg ::
        TermModeGe ModeP m ->
        ModeSideOk sig g ms ModeP arm r ->
        SoloArmModeOk sig g ms m arm

-- | Adjoint termination-mode side-judgment @ModeSideOk sig g ms m e a@.
type ModeSideOk :: Sig -> List Entry -> ModeCtx -> TermMode -> Expr -> Ty -> Type
data ModeSideOk sig g ms m e a where
    MSVar :: LookupMode ms x xm -> TermModeGe xm m -> ModeSideOk sig g ms m (EVar x) a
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
        ModeSideOk sig (ETerm a : g) (tm : ms) tm body b ->
        ModeSideOk sig g ms m (ELam tm mp a body) (TArr tm (TTm (EMatch Unmatchable)) mp a (lowerTy b))
    MSLamR ::
        ModeSideOk sig (ERet a : g) (tm : ms) tm body b ->
        ModeSideOk sig g ms m (ELamR tm vis mp a body) (mkRetFun tm vis mp a b)
    MSTLam ::
        ModeSideOk sig (EType k : g) (tm : ms) tm body b ->
        ModeSideOk sig g ms m (ETLam tm k body) (TAll tm (TTm (EMatch Unmatchable)) k b)
    MSApp ::
        TermModeGe tm m ->
        ModeSideOk sig g ms m f (TArr tm mf mp a b) ->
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
        ModeSideOk sig g ms m (ETApp f t) (instTy b t)
    MSCoLam ::
        ModeSideOk sig (ECoer t1 t2 : g) (m : ms) m body b ->
        ModeSideOk sig g ms m (ECoLam t1 t2 body) (TCoArr t1 t2 b)
    MSCoLamR ::
        ModeSideOk sig (ECoerR t1 t2 : g) (m : ms) m body b ->
        ModeSideOk sig g ms m (ECoLamR t1 t2 body) (TCoArrR t1 t2 b)
    MSCoApp ::
        ModeSideOk sig g ms m f (TCoArr t1 t2 b) ->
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
        SoloArmModeOk sig g ms m arm ->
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
        ModeSideOk sig g ms m e (tConApp d ts) ->
        LookupAlg sig d ks cs ->
        AltsModeOk sig g ms m alts cs ->
        ModeSideOk sig g ms m (ECase q e r alts) r
    MSCaseR ::
        forall sig g ms m d ts q i e co r alts ks cs.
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
        ModeSideOk sig g ms m payload (instTy b w) ->
        ModeSideOk sig g ms m (EPack (TExists flag k b) w payload) (TExists flag k b)
    MSUnpack ::
        ModeSideOk sig g ms m p (TExists f k b) ->
        ModeSideOk sig (ETerm b : EType k : g) (m : m : ms) m body (shiftTy Zero (shiftTy Zero r)) ->
        ModeSideOk sig g ms m (EUnpack mp (TExists f k b) p r body) r
    MSUnpackPack ::
        ModeSideOk sig g ms m (EPack (TExists flag k schema) w payload) (TExists flag k schema) ->
        ModeSideOk sig (ETerm schema : EType k : g) (m : m : ms) m body (shiftTy Zero (shiftTy Zero r)) ->
        ModeSideOk sig g ms m (EUnpackPack mp (TExists flag k schema) w payload body) r
    MSUnpackCase ::
        forall sig g ms m f k d ts pkg r arms ks cs.
        ModeSideOk sig g ms m pkg (TExists f k (tConApp d ts)) ->
        LookupAlg sig d ks cs ->
        AltsModeOk sig (EType k : g) (m : ms) m arms cs ->
        ModeSideOk sig g ms m (EUnpackCase (TExists f k (tConApp d ts)) pkg r arms) r
    MSUnpackNested ::
        forall sig g ms m f k1 h k2 d ts pkg r arms ks cs.
        ModeSideOk sig g ms m pkg (TExists f k1 (TExists h k2 (tConApp d ts))) ->
        LookupAlg sig d ks cs ->
        AltsModeOk sig (EType k2 : EType k1 : g) (m : m : ms) m arms cs ->
        ModeSideOk sig g ms m (EUnpackNested (TExists f k1 (TExists h k2 (tConApp d ts))) pkg r arms) r
    MSPrivateField ::
        ModeSideOk sig g ms m orig (TExists f k b) ->
        ModeSideOk sig g ms m cur (TExists f k b) ->
        ModeSideOk sig g ms m (EPrivateField (TExists f k b) orig cur) (instTy b (THidden orig))
    MSObservedField ::
        PackedWitness sig g terminal (TExists f k b) w ->
        ModeSideOk sig g ms m cur (TExists f k b) ->
        ModeSideOk sig g ms m terminal (TExists f k b) ->
        ModeSideOk sig g ms m (EObservedField (TExists f k b) cur terminal) (instTy b w)
    MSObservedCase ::
        forall sig g ms m f k d ts orig cur r arms ks cs.
        ModeSideOk sig g ms m orig (TExists f k (tConApp d ts)) ->
        ModeSideOk sig g ms m cur (TExists f k (tConApp d ts)) ->
        LookupAlg sig d ks cs ->
        AltsModeOk sig (ETerm (tConApp d ts) : EType k : g) (m : m : ms) m arms cs ->
        ModeSideOk sig g ms m (EObservedCase (TExists f k (tConApp d ts)) orig cur r arms) r
    MSDelay ::
        TermModeGe ModeP m ->
        ModeSideOk
            sig
            g
            ms
            ModeP
            body
            (TAll tm mfa (KTy TSize) (TSizeArr (TSizeLt s (TVar Zero) (shiftTy Zero i)) (TApp (shiftTy Zero f) (TVar Zero)))) ->
        ModeSideOk sig g ms m (EDelay s i f body) (TDelayed s i f)
    MSForce ::
        TermModeGe ModeP m ->
        ModeSideOk sig g ms ModeP d (TDelayed s i f) ->
        ModeSideOk sig g ms m (EForce j ev d) (TApp f j)
    MSCoerceSize ::
        TermModeGe ModeP m ->
        ModeSideOk sig g ms ModeP e a ->
        ModeSideOk sig g ms m (ECoerceSize e sc) b
    MSCloseCo ::
        TermModeGe ModeP m ->
        ModeSideOk sig (EType (KTy TSize) : g) (ModeP : ms) ModeP body (closeCoBodyTy tgt) ->
        ModeSideOk sig g ms m (ECloseCo tgt body) (closeCoInftyTy tgt)
    MSSizeOrdLam ::
        TermModeGe ModeP m ->
        ModeSideOk sig (ESizeOrd p : g) (ModeP : ms) ModeP body (shiftTy Zero b) ->
        ModeSideOk sig g ms m (ESizeOrdLam p body) (TSizeArr p b)
    MSSizeOrdApp ::
        TermModeGe ModeP m ->
        ModeSideOk sig g ms ModeP f (TSizeArr p b) ->
        ModeSideOk sig g ms m (ESizeOrdApp f ev) b
    MSSizeSubLam ::
        TermModeGe ModeP m ->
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
-- 3. Automated single-pass mode checker over HasType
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

-- | Check constructor argument slots driven structurally by 'SlotsOk'.
checkSlotsModeOk ::
    foreach (sig :: Sig) (g :: List Entry) (ms :: ModeCtx) (m :: TermMode) (es :: List Expr) ->
    SlotsOk sig g slots xs kos es env ->
    Maybe (SlotsModeOk sig g ms m slots es)
checkSlotsModeOk _ _ _ _ [] SlotsNil = Just SMNil
checkSlotsModeOk sig g ms m es (SlotsEx _ rest) = case checkSlotsModeOk sig g ms m es rest of
    Nothing -> Nothing
    Just r -> Just (SMEx r)
checkSlotsModeOk sig g ms m es (SlotsEq _ rest) = case checkSlotsModeOk sig g ms m es rest of
    Nothing -> Nothing
    Just r -> Just (SMEq r)
checkSlotsModeOk sig g ms m es (SlotsEqR _ rest) = case checkSlotsModeOk sig g ms m es rest of
    Nothing -> Nothing
    Just r -> Just (SMEqR r)
checkSlotsModeOk sig g ms m es (SlotsSizeOrd _ rest) = case decTermModeGe ModeP m of
    Nothing -> Nothing
    Just gP -> case checkSlotsModeOk sig g ms m es rest of
        Nothing -> Nothing
        Just r -> Just (SMSizeOrd gP r)
checkSlotsModeOk sig g ms m (e : es) (SlotsPrim de rest) = case checkModeSideOk sig g ms m e de of
    Nothing -> Nothing
    Just me -> case checkSlotsModeOk sig g ms m es rest of
        Nothing -> Nothing
        Just r -> Just (SMPrim me r)
checkSlotsModeOk sig g ms m (e : es) (SlotsField de rest) = case checkModeSideOk sig g ms m e de of
    Nothing -> Nothing
    Just me -> case checkSlotsModeOk sig g ms m es rest of
        Nothing -> Nothing
        Just r -> Just (SMField me r)

-- | Check one ordinary case alternative, peeling syntactic slot binders at ambient mode @m@.
checkAltArmModeOk ::
    foreach (sig :: Sig) (g :: List Entry) (ms :: ModeCtx) (m :: TermMode) (slots :: List Slot) (alt :: Expr) ->
    HasType sig g alt r ->
    Maybe (AltArmModeOk sig g ms m slots alt)
checkAltArmModeOk sig g ms m [] alt dAlt = case checkModeSideOk sig g ms m alt dAlt of
    Nothing -> Nothing
    Just ma -> Just (AltArmNil ma)
checkAltArmModeOk sig g ms m (SEx _ : slots) alt dAlt = case alt of
    ETLam _ k' body -> case dAlt of
        TyTLam _ _ db ->
            case checkAltArmModeOk sig (EType k' : g) (m : ms) m slots body db of
                Nothing -> Nothing
                Just r -> Just (AltArmEx r)
    _ -> checkAltArmProg sig g ms m alt dAlt
checkAltArmModeOk sig g ms m (SEq (MkEqn _ _) : slots) alt dAlt = case alt of
    ECoLam l' rt' body -> case dAlt of
        TyCoLam _ _ _ db ->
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
        TyLam _ _ db _ ->
            case checkAltArmModeOk sig (ETerm a : g) (m : ms) m slots body db of
                Nothing -> Nothing
                Just r -> Just (AltArmPrim r)
    _ -> checkAltArmProg sig g ms m alt dAlt
checkAltArmModeOk sig g ms m (SField _ _ : slots) alt dAlt = case alt of
    ELam _ _ a body -> case dAlt of
        TyLam _ _ db _ ->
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
    HasType sig g alt r ->
    Maybe (AltArmModeOk sig g ms m slots alt)
checkAltArmProg sig g ms m alt dAlt = case decTermModeGe ModeP m of
    Nothing -> Nothing
    Just gP -> case checkModeSideOk sig g ms ModeP alt dAlt of
        Nothing -> Nothing
        Just ma -> Just (AltArmProg gP ma)

-- | Check ordinary case alternatives driven by 'AltsOk'.
checkAltsModeOk ::
    foreach (sig :: Sig) (g :: List Entry) (ms :: ModeCtx) (m :: TermMode) (alts :: List Expr) (cs :: List Con) ->
    AltsOk sig g q alts cs ts r ->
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
    HasType sig g alt r ->
    Maybe (AltRArmModeOk sig g ms m fs alt)
checkAltRArmModeOk sig g ms m [] alt dAlt = case alt of
    ECoLam l rt body -> case dAlt of
        TyCoLam _ _ _ db ->
            case checkModeSideOk sig (ECoer l rt : g) (m : ms) m body db of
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
    HasType sig g alt r ->
    Maybe (AltRArmModeOk sig g ms m fs alt)
checkAltRArmProg sig g ms m alt dAlt = case decTermModeGe ModeP m of
    Nothing -> Nothing
    Just gP -> case checkModeSideOk sig g ms ModeP alt dAlt of
        Nothing -> Nothing
        Just ma -> Just (AltRArmProg gP ma)

-- | Check retained case alternatives driven by 'AltsROk'.
checkAltsRModeOk ::
    foreach (sig :: Sig) (g :: List Entry) (ms :: ModeCtx) (m :: TermMode) (alts :: List Expr) (cs :: List Con) ->
    AltsROk sig g q alts cs ts i d j r ->
    Maybe (AltsRModeOk sig g ms m alts cs)
checkAltsRModeOk _ _ _ _ [] [] AltsRNil = Just AMRNil
checkAltsRModeOk sig g ms m (alt : alts) (MkCon slots : cs) (AltsRCons fo _ dAlt rest) =
    case fieldsOfTys slots fo of
        Is fs -> case checkAltRArmModeOk sig g ms m fs alt dAlt of
            Nothing -> Nothing
            Just arm -> case checkAltsRModeOk sig g ms m alts cs rest of
                Nothing -> Nothing
                Just r -> Just (AMRCons fo arm r)

-- | Check literal case branches driven by 'LitBranches'.
checkLitBranchesModeOk ::
    foreach (sig :: Sig) (g :: List Entry) (ms :: ModeCtx) (m :: TermMode) (arms :: List Expr) ->
    LitBranches sig g ks arms r ->
    Maybe (LitBranchesModeOk sig g ms m arms)
checkLitBranchesModeOk _ _ _ _ [] LBNil = Just LBMNil
checkLitBranchesModeOk sig g ms m (arm : arms) (LBCons dArm rest) =
    case checkModeSideOk sig g ms m arm dArm of
        Nothing -> Nothing
        Just ma -> case checkLitBranchesModeOk sig g ms m arms rest of
            Nothing -> Nothing
            Just r -> Just (LBMCons ma r)

-- | Check a 'ECaseSolo' arm, peeling its field lambda at ambient mode @m@.
checkSoloArmModeOk ::
    foreach (sig :: Sig) (g :: List Entry) (ms :: ModeCtx) (m :: TermMode) (arm :: Expr) ->
    HasType sig g arm r ->
    Maybe (SoloArmModeOk sig g ms m arm)
checkSoloArmModeOk sig g ms m arm dArm = case arm of
    ELam _ _ a body -> case dArm of
        TyLam _ _ db _ ->
            case checkModeSideOk sig (ETerm a : g) (m : ms) m body db of
                Nothing -> Nothing
                Just mb -> Just (SoloArmLam mb)
    _ -> case decTermModeGe ModeP m of
        Nothing -> Nothing
        Just gP -> case checkModeSideOk sig g ms ModeP arm dArm of
            Nothing -> Nothing
            Just ma -> Just (SoloArmProg gP ma)

-- | Single-pass termination-mode checker driven structurally by 'HasType'.
checkModeSideOk ::
    foreach (sig :: Sig) (g :: List Entry) (ms :: ModeCtx) (m :: TermMode) (e :: Expr) ->
    HasType sig g e a ->
    Maybe (ModeSideOk sig g ms m e a)
checkModeSideOk sig g ms m e d = case e of
    EVar x -> case d of
        TyVar _ -> checkVarMode ms x m
        TyVarR _ -> checkVarMode ms x m
        TyVarTR _ -> checkVarMode ms x m
    ETy _ -> case d of {}
    EMatch _ -> case d of TyMatch -> Just MSMatch
    EMultOne -> case d of TyMultOne -> Just MSMultOne
    EMultMany -> case d of TyMultMany -> Just MSMultMany
    EMultMul p q -> case d of
        TyMultMul dp dq -> case checkModeSideOk sig g ms m p dp of
            Nothing -> Nothing
            Just mp -> case checkModeSideOk sig g ms m q dq of
                Nothing -> Nothing
                Just mq -> Just (MSMultMul mp mq)
    EIntAdd _ a b -> case d of
        TyIntAdd da db -> case checkModeSideOk sig g ms m a da of
            Nothing -> Nothing
            Just ma -> case checkModeSideOk sig g ms m b db of
                Nothing -> Nothing
                Just mb -> Just (MSIntAdd ma mb)
    ELit _ -> case d of TyLit -> Just MSLit
    ESize0 -> case d of
        TySize0 -> case decTermModeGe ModeP m of
            Nothing -> Nothing
            Just gP -> Just (MSSize0 gP)
    ESizeUp i -> case d of
        TySizeUp di -> case decTermModeGe ModeP m of
            Nothing -> Nothing
            Just gP -> case checkModeSideOk sig g ms ModeP i di of
                Nothing -> Nothing
                Just mi -> Just (MSSizeUp gP mi)
    ESizeMax i j -> case d of
        TySizeMax di dj -> case decTermModeGe ModeP m of
            Nothing -> Nothing
            Just gP -> case checkModeSideOk sig g ms ModeP i di of
                Nothing -> Nothing
                Just mi -> case checkModeSideOk sig g ms ModeP j dj of
                    Nothing -> Nothing
                    Just mj -> Just (MSSizeMax gP mi mj)
    ESizeFin i -> case d of
        TySizeFin di -> case decTermModeGe ModeP m of
            Nothing -> Nothing
            Just gP -> case checkModeSideOk sig g ms ModeP i di of
                Nothing -> Nothing
                Just mi -> Just (MSSizeFin gP mi)
    ESizeInfty -> case d of
        TySizeInfty -> case decTermModeGe ModeP m of
            Nothing -> Nothing
            Just gP -> Just (MSSizeInfty gP)
    ELam tm _ a body -> case d of
        TyLam _ _ db _ -> case checkModeSideOk sig (ETerm a : g) (tm : ms) tm body db of
            Nothing -> Nothing
            Just mb -> Just (MSLam mb)
    ELamR tm _ _ a body -> case d of
        TyLamR _ _ _ db -> case checkModeSideOk sig (ERet a : g) (tm : ms) tm body db of
            Nothing -> Nothing
            Just mb -> Just (MSLamR mb)
    ETLam tm k body -> case d of
        TyTLam _ _ db -> case checkModeSideOk sig (EType k : g) (tm : ms) tm body db of
            Nothing -> Nothing
            Just mb -> Just (MSTLam mb)
    EApp f arg -> case d of
        TyApp df da -> case arrMode (typeOfD sig g f df) of
            Is tm -> case decTermModeGe tm m of
                Nothing -> Nothing
                Just gtm -> case checkModeSideOk sig g ms m f df of
                    Nothing -> Nothing
                    Just mf -> case checkModeSideOk sig g ms tm arg da of
                        Nothing -> Nothing
                        Just ma -> Just (MSApp gtm mf ma)
        TyAppR df da -> case piMode (typeOfD sig g f df) of
            Is tm -> case decTermModeGe tm m of
                Nothing -> Nothing
                Just gtm -> case checkModeSideOk sig g ms m f df of
                    Nothing -> Nothing
                    Just mf -> case checkModeSideOk sig g ms tm arg da of
                        Nothing -> Nothing
                        Just ma -> Just (MSAppR gtm mf ma)
    ETApp f _ -> case d of
        TyTApp df _ -> case allMode (typeOfD sig g f df) of
            Is tm -> case decTermModeGe tm m of
                Nothing -> Nothing
                Just gtm -> case checkModeSideOk sig g ms m f df of
                    Nothing -> Nothing
                    Just mf -> Just (MSTApp gtm mf)
    ECoLam t1 t2 body -> case d of
        TyCoLam _ _ _ db -> case checkModeSideOk sig (ECoer t1 t2 : g) (m : ms) m body db of
            Nothing -> Nothing
            Just mb -> Just (MSCoLam mb)
    ECoLamR t1 t2 body -> case d of
        TyCoLamR _ _ _ db -> case checkModeSideOk sig (ECoerR t1 t2 : g) (m : ms) m body db of
            Nothing -> Nothing
            Just mb -> Just (MSCoLamR mb)
    ECoApp f _ -> case d of
        TyCoApp df _ -> case checkModeSideOk sig g ms m f df of
            Nothing -> Nothing
            Just mf -> Just (MSCoApp mf)
    ECoAppR f _ -> case d of
        TyCoAppR df _ -> case checkModeSideOk sig g ms m f df of
            Nothing -> Nothing
            Just mf -> Just (MSCoAppR mf)
    ECast e0 _ -> case d of
        TyCast de co _ -> case checkModeSideOk sig g ms m e0 de of
            Nothing -> Nothing
            Just me -> Just (MSCast co me)
        TyCastPrim de co -> case checkModeSideOk sig g ms m e0 de of
            Nothing -> Nothing
            Just me -> Just (MSCast co me)
        TyCastSolo de co _ -> case checkModeSideOk sig g ms m e0 de of
            Nothing -> Nothing
            Just me -> Just (MSCast co me)
    ECastR e0 _ -> case d of
        TyCastR de rco _ -> case checkModeSideOk sig g ms m e0 de of
            Nothing -> Nothing
            Just me -> Just (MSCastR rco me)
        TyCastRPrim de rco -> case checkModeSideOk sig g ms m e0 de of
            Nothing -> Nothing
            Just me -> Just (MSCastR rco me)
        TyCastRSolo de rco _ -> case checkModeSideOk sig g ms m e0 de of
            Nothing -> Nothing
            Just me -> Just (MSCastR rco me)
    ESubMult e0 _ -> case d of
        TySubMult de sc -> case checkModeSideOk sig g ms m e0 de of
            Nothing -> Nothing
            Just me -> Just (MSSubMult sc me)
    ECon _ _ _ _ _ _ es -> case d of
        TyCon (LookupAlg ld alg) lc _ slotsOk -> case alg of
            AlgInd -> case checkSlotsModeOk sig g ms m es slotsOk of
                Nothing -> Nothing
                Just sok -> Just (MSCon ld AlgInd (case m of ModeL -> TMGeRefl; ModeP -> TMGeLP) lc sok)
            AlgCo -> case decTermModeGe ModeP m of
                Nothing -> Nothing
                Just gP -> case checkSlotsModeOk sig g ms m es slotsOk of
                    Nothing -> Nothing
                    Just sok -> Just (MSCon ld AlgCo gP lc sok)
    ESolo e0 -> case d of
        TySolo _ de -> case checkModeSideOk sig g ms m e0 de of
            Nothing -> Nothing
            Just me -> Just (MSSolo me)
    ECaseSolo e0 arm -> case d of
        TyCaseSolo _ de darm _ -> case checkModeSideOk sig g ms m e0 de of
            Nothing -> Nothing
            Just me -> case checkSoloArmModeOk sig g ms m arm darm of
                Nothing -> Nothing
                Just ma -> Just (MSCaseSolo me ma)
    ECaseMatch e0 _ dm du -> case d of
        TyCaseMatch de _ ddm ddu -> case checkModeSideOk sig g ms m e0 de of
            Nothing -> Nothing
            Just me -> case checkModeSideOk sig g ms m dm ddm of
                Nothing -> Nothing
                Just mm -> case checkModeSideOk sig g ms m du ddu of
                    Nothing -> Nothing
                    Just mu -> Just (MSCaseMatch me mm mu)
    ECaseLit e0 _ _ arms def -> case d of
        TyCaseLit de _ _ lbs ddef -> case typeOfD sig g e0 de of
            Is (TPrim p) -> case checkModeSideOk sig g ms m e0 de of
                Nothing -> Nothing
                Just me -> case checkLitBranchesModeOk sig (ETerm (TPrim p) : g) (m : ms) m arms lbs of
                    Nothing -> Nothing
                    Just mlbs -> case checkModeSideOk sig (ETerm (TPrim p) : g) (m : ms) m def ddef of
                        Nothing -> Nothing
                        Just mdef -> Just (MSCaseLit me mlbs mdef)
    ECase _ e0 _ alts -> case d of
        TyCase _ de (ld :: LookupAlg sig d' ks' cs') (_ :: KArgs sig g ts' ks' []) _ altsOk -> case lookupAlgCons sig ld of
            Is cs -> case checkModeSideOk sig g ms m e0 de of
                Nothing -> Nothing
                Just me -> case checkAltsModeOk sig g ms m alts cs altsOk of
                    Nothing -> Nothing
                    Just ma -> Just (MSCase @_ @_ @_ @_ @d' @ts' me ld ma)
    ECaseR _ _ e0 _ _ alts -> case d of
        TyCaseR _ de _ _ (ld :: LookupAlg sig d' ks' cs') (_ :: KArgs sig g ts' ks' []) _ altsOk -> case lookupAlgCons sig ld of
            Is cs -> case checkModeSideOk sig g ms m e0 de of
                Nothing -> Nothing
                Just me -> case checkAltsRModeOk sig g ms m alts cs altsOk of
                    Nothing -> Nothing
                    Just ma -> Just (MSCaseR @_ @_ @_ @_ @d' @ts' me ld ma)
    ELet _ a e0 body -> case d of
        TyLet _ _ de db _ _ -> case checkModeSideOk sig g ms m e0 de of
            Nothing -> Nothing
            Just me -> case checkModeSideOk sig (ETerm a : g) (m : ms) m body db of
                Nothing -> Nothing
                Just mb -> Just (MSLet me mb)
    EFix a body -> case d of
        TyFix _ db -> case decTermModeGe ModeP m of
            Nothing -> Nothing
            Just gP -> case checkModeSideOk sig (ETerm a : g) (ModeP : ms) ModeP body db of
                Nothing -> Nothing
                Just mb -> Just (MSFix gP mb)
    EAbsurd _ _ -> case d of
        TyAbsurd co ap _ -> Just (MSAbsurd co ap)
    EPack _ _ payload -> case d of
        TyPack _ _ dp -> case checkModeSideOk sig g ms m payload dp of
            Nothing -> Nothing
            Just mp -> Just (MSPack mp)
    EUnpack _ (TExists _ k b) p _ body -> case d of
        TyUnpack _ _ _ dp db -> case checkModeSideOk sig g ms m p dp of
            Nothing -> Nothing
            Just mp -> case checkModeSideOk sig (ETerm b : EType k : g) (m : m : ms) m body db of
                Nothing -> Nothing
                Just mb -> Just (MSUnpack mp mb)
    EUnpack _ _ _ _ _ -> case d of {}
    EUnpackPack _ (TExists _ k schema) _ payload body -> case d of
        TyUnpackPack _ _ (TyPack _ _ dPayload) db -> case checkModeSideOk sig g ms m payload dPayload of
            Nothing -> Nothing
            Just mp -> case checkModeSideOk sig (ETerm schema : EType k : g) (m : m : ms) m body db of
                Nothing -> Nothing
                Just mb -> Just (MSUnpackPack (MSPack mp) mb)
    EUnpackPack _ _ _ _ _ -> case d of {}
    EUnpackCase (TExists _ k _) pkg _ arms -> case d of
        TyUnpackCase (Is d') (Is ts') _ dp ld _ _ altsOk -> case lookupAlgCons sig ld of
            Is cs -> case checkModeSideOk sig g ms m pkg dp of
                Nothing -> Nothing
                Just mp -> case checkAltsModeOk sig (EType k : g) (m : ms) m arms cs altsOk of
                    Nothing -> Nothing
                    Just ma -> Just (MSUnpackCase @_ @_ @_ @_ @_ @_ @d' @ts' mp ld ma)
    EUnpackCase _ _ _ _ -> case d of {}
    EUnpackNested (TExists _ k1 (TExists _ k2 _)) pkg _ arms -> case d of
        TyUnpackNested (Is d') (Is ts') _ dp ld _ _ altsOk -> case lookupAlgCons sig ld of
            Is cs -> case checkModeSideOk sig g ms m pkg dp of
                Nothing -> Nothing
                Just mp -> case checkAltsModeOk sig (EType k2 : EType k1 : g) (m : m : ms) m arms cs altsOk of
                    Nothing -> Nothing
                    Just ma -> Just (MSUnpackNested @_ @_ @_ @_ @_ @_ @_ @_ @d' @ts' mp ld ma)
    EUnpackNested _ _ _ _ -> case d of {}
    EPrivateField _ orig cur -> case d of
        TyPrivateField _ _ dorig dcur _ -> case checkModeSideOk sig g ms m orig dorig of
            Nothing -> Nothing
            Just mo -> case checkModeSideOk sig g ms m cur dcur of
                Nothing -> Nothing
                Just mc -> Just (MSPrivateField mo mc)
    EObservedField _ cur terminal -> case d of
        TyObservedField obs dcur dterm _ -> case checkModeSideOk sig g ms m cur dcur of
            Nothing -> Nothing
            Just mc -> case checkModeSideOk sig g ms m terminal dterm of
                Nothing -> Nothing
                Just mt -> Just (MSObservedField obs mc mt)
    EObservedCase (TExists _ k _) orig cur _ arms -> case d of
        TyObservedCase (Is d') (Is ts') _ dorig dcur _ ld _ _ altsOk -> case lookupAlgCons sig ld of
            Is cs -> case checkModeSideOk sig g ms m orig dorig of
                Nothing -> Nothing
                Just mo -> case checkModeSideOk sig g ms m cur dcur of
                    Nothing -> Nothing
                    Just mc -> case checkAltsModeOk sig (ETerm (tConApp d' ts') : EType k : g) (m : m : ms) m arms cs altsOk of
                        Nothing -> Nothing
                        Just ma -> Just (MSObservedCase @_ @_ @_ @_ @_ @_ @d' @ts' mo mc ld ma)
    EObservedCase _ _ _ _ _ -> case d of {}
    EDelay _ _ _ body -> case d of
        TyDelay _ _ db -> case decTermModeGe ModeP m of
            Nothing -> Nothing
            Just gP -> case checkModeSideOk sig g ms ModeP body db of
                Nothing -> Nothing
                Just mb -> Just (MSDelay gP mb)
    EForce _ _ dd -> case d of
        TyForce ddd _ _ -> case decTermModeGe ModeP m of
            Nothing -> Nothing
            Just gP -> case checkModeSideOk sig g ms ModeP dd ddd of
                Nothing -> Nothing
                Just md -> Just (MSForce gP md)
    ECoerceSize e0 _ -> case d of
        TyCoerceSize de _ -> case decTermModeGe ModeP m of
            Nothing -> Nothing
            Just gP -> case checkModeSideOk sig g ms ModeP e0 de of
                Nothing -> Nothing
                Just me -> Just (MSCoerceSize gP me)
    ECloseCo _ body -> case d of
        TyCloseCo _ db -> case decTermModeGe ModeP m of
            Nothing -> Nothing
            Just gP -> case checkModeSideOk sig (EType (KTy TSize) : g) (ModeP : ms) ModeP body db of
                Nothing -> Nothing
                Just mb -> Just (MSCloseCo gP mb)
    ESizeOrdLam p body -> case d of
        TySizeOrdLam _ _ _ _ db -> case decTermModeGe ModeP m of
            Nothing -> Nothing
            Just gP -> case checkModeSideOk sig (ESizeOrd p : g) (ModeP : ms) ModeP body db of
                Nothing -> Nothing
                Just mb -> Just (MSSizeOrdLam gP mb)
    ESizeOrdApp f _ -> case d of
        TySizeOrdApp df _ -> case decTermModeGe ModeP m of
            Nothing -> Nothing
            Just gP -> case checkModeSideOk sig g ms ModeP f df of
                Nothing -> Nothing
                Just mf -> Just (MSSizeOrdApp gP mf)
    ESizeSubLam a b body -> case d of
        TySizeSubLam _ _ _ _ db -> case decTermModeGe ModeP m of
            Nothing -> Nothing
            Just gP -> case checkModeSideOk sig (ESizeSub a b : g) (ModeP : ms) ModeP body db of
                Nothing -> Nothing
                Just mb -> Just (MSSizeSubLam gP mb)
    ESizeSubApp f _ -> case d of
        TySizeSubApp df _ -> case decTermModeGe ModeP m of
            Nothing -> Nothing
            Just gP -> case checkModeSideOk sig g ms ModeP f df of
                Nothing -> Nothing
                Just mf -> Just (MSSizeSubApp gP mf)

-- | Helper checking a variable's mode independence @xm >= m@.
checkVarMode ::
    foreach (ms :: ModeCtx) (x :: Nat) (m :: TermMode) ->
    Maybe (ModeSideOk sig g ms m (EVar x) a)
checkVarMode ms x m = case lookupModeAt ms x of
    Nothing -> Nothing
    Just (MkFoundMode xm lm) -> case decTermModeGe xm m of
        Nothing -> Nothing
        Just gxm -> Just (MSVar lm gxm)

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
-- 4. Type-level soundness guards and System T SN bridge
-- ---------------------------------------------------------------------------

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

-- | Bridge a closed 'ModeL' derivation into Layer-1 System T strong normalization ('SNT').
logicalModeToSystemTSN ::
    foreach (sig :: Sig) (e :: Expr) (ty :: Ty) ->
    LogicalWfSig sig ->
    ModeOk sig [] [] ModeL e ty ->
    Maybe (CompiledSN sig e ty)
logicalModeToSystemTSN sig e ty lws dm =
    case recognizeLogicalSystemT sig e ty lws (modeOkToHasType dm) of
        Nothing -> Nothing
        Just (MkRecognizedLogicalSysT dl frag) -> Just (compileSystemTSN sig e ty dl frag)

-- | Bridge a closed derivation into Layer-2 System T strong normalization ('SNT', primitive-recursive 'Nat').
logicalModeExtToSystemTSN ::
    foreach (sig :: Sig) (e :: Expr) (ty :: Ty) ->
    LogicalWfSig sig ->
    ModeOk sig [] [] m e ty ->
    Maybe (CompiledSN sig e ty)
logicalModeExtToSystemTSN sig e ty lws dm =
    case recognizeSystemTExt sig e ty lws (modeOkToHasType dm) of
        Nothing -> Nothing
        Just frag -> Just (compileSystemTExtSN sig e ty (modeOkToHasType dm) frag)

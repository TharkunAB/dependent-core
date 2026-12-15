{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | General level-aware weakening for 'MultAppTree' and generalized
call-by-need administrative lift, Solo opening, and forcing proofs.

See Note [Level-aware weakening of MultAppTree].
-}
module DHCore.Dep.Linear.TypedNeedWeaken (
    -- * Level-shifted usage algebra
    shiftUsageCtx (..),
    shiftMultMMul,
    shiftUsageAdd,
    shiftUsageSup,
    shiftUsageScale,
    shiftUsageCtxAdd,
    shiftUsageCtxSup,
    shiftUsageCtxScale,
    shiftUsageCtxZero,
    shiftUsageCtxSingle,
    shiftUsageCtxInsertAt,
    shiftUsageCtxBF,
    shiftUsageCtxLen,
    subUsageShift,
    checkShiftUsageCtxId,

    -- * Scoped grade weakening
    InsertLen (..),
    insertLen,
    shiftSubLevel,
    weakenScopedMult,
    weakenScopedGrade,

    -- * General weakening of MultAppTree
    weakenMultAppTree,
    weakenMultSlots,
    weakenMultLitArms,
    weakenMultOrdArms,
    weakenMultRetainedArms,
    weakenMultAppTreeZero,
    weakenMultAppTreeOne,

    -- * Generalized call-by-need lift, Solo, force, and dereference preservation
    mkLiveLet,
    preserveNeedLiftAppTree,
    preserveNeedLiftRetainedAppTree,
    preserveNeedLiftTree,
    preserveNeedLiftCaseTree,
    preserveNeedLiftCaseRTree,
    preserveNeedLiftCaseMatchTree,
    preserveNeedLiftCaseLitTree,
    preserveNeedLiftIntAddLeftTree,
    NeedSlotFloatTree (..),
    preserveNeedLiftConFieldTree,
    preserveNeedCaseSoloValueTree,
    preserveNeedBodyForce,
    NeedShallowFocus (..),
    replaceFocusHead (..),
    focusErases,
    preserveNeedFocusDeref,
    preserveManyNeedFocusDeref,
) where

import DHCore.Arith (LE (LESucc, LEZero), LTNat, leRefl, leSuccR)
import DHCore.Dep.AppendixC.Determinacy (tyUnique)
import DHCore.Dep.AppendixC.Scoping (ScopedU (SUNode, SUNom, SUVar), ScopedUs (SUsCons, SUsNil), kindTyScopedU)
import DHCore.Dep.Context (Insert (InsS, InsZ), fieldMultsPis, fieldsMultsVal, kindOfD, lookupWk, slotMultsPis)
import DHCore.Dep.Erase (eraseTy (..))
import DHCore.Dep.EraseThm.CallByNeed (LiftField (..), NeedCtx (NCApp, NCCase, NCCaseLit, NCCoApp, NCHole, NCIntAddLeft, NCIntAddRight, NCUnbox), NeedCtxReady, NeedStep (NBeta, NDeref, NForce, NLiftApp, NLiftCase, NLiftCaseLit, NLiftCaseR, NLiftConField, NLiftIntAddLeft, NLiftLet), ctxDepth (..), fillNeedCtx (..))
import DHCore.Dep.EraseThm.Runtime (RTerm (RVar))
import DHCore.Dep.EraseThm.Step (RValue, eraseShift, eraseShiftEs, eraseTerm (..), eraseTerms (..))
import DHCore.Dep.Fresh (FreshTy, LetIndexOk (LetIndexFresh, LetIndexMany), TypeUnusedE (TUApp, TUCase, TUCaseLit, TUCaseMatch, TUCaseSolo, TUCoApp, TUCoAppR, TUIntAdd, TUSizeOrdApp, TUTApp, TUVar), freshShiftTy, freshShiftedE, freshShiftedTy, freshToTypeUnusedE, letIndexShift)
import DHCore.Dep.Lemmas (shiftShiftTy)
import DHCore.Dep.Linear.Bridge (subLevel (..))
import DHCore.Dep.Linear.Mult (
    BotFree (BFMult, BFZero),
    Mult (MMany, MMul, MOne, MVar),
    SubMult (SMMany, SMRefl),
    SubUsage (SUBot, SUMult, SUZero, SUZeroMany),
    Usage (UBot, UMult, UZero),
    botFreeShift,
    eqUsage,
    mMul (..),
    notManyLeOne,
    shiftMult (..),
    shiftUsage (..),
    subMultShift,
    subUsageMany,
    subUsageScaleBF,
    uAdd (..),
    uAddAssoc,
    uAddComm,
    uAddZeroL,
    uAddZeroR,
    uScale (..),
    uSup (..),
 )
import DHCore.Dep.Linear.Preserve (sameLenR, uScaleZeroEq)
import DHCore.Dep.Linear.TypedNeed (
    ErasedBetaForm (..),
    LetBodySpine,
    LitBranchForm (..),
    LiveLet (..),
    LiveNeedStep (..),
    MultAppTree (..),
    MultLitArms (..),
    MultOrdArms (..),
    MultRetainedArms (..),
    MultSlots (..),
    NeedBodyStep (..),
    NeedBodyUse (..),
    SpentOneBody (..),
    erasedUseType,
    finishLiftIntAdd,
    floatedLetGrade (..),
    letBodySpineErases,
    liftAppBudget,
    liftAppIndex,
    liftAppLowerShift,
    liftLetBudget,
    liftLetGrades,
    liftLetProduct,
    liftLetScrutBudget,
    liftLitCaseIndex,
    liftMatchCaseIndex,
    liftOrdCaseIndex,
    multLevelLt,
    multLitArmsUsage,
    multOrdArmsUsage,
    multRetainedArmsUsage,
    multSlotsUsage,
    multTreeUsage,
    prependFloatBudget,
    scaleOneBudget,
    soloArmGradeKind,
    weakenGrade,
 )
import DHCore.Dep.Linear.TypedUsage (
    MultOfTy (..),
    TypedSlotsUsageOk (..),
    TypedUsageOk (..),
    letIndexToTermVarOk,
    typedAltsRUsageLen,
    typedAltsUsageLen,
    typedLitAltsUsageLen,
    typedSlotsUsageLen,
    typedUsageBF,
    typedUsageLen,
 )
import DHCore.Dep.Linear.Usage (
    BotFreeCtx (BFCCons, BFCNil),
    SameLen (SameLenCons, SameLenNil),
    SubCtx (SCCons, SCNil),
    UsageCtx,
    addCtx (..),
    addCtxAssoc,
    addCtxComm,
    addCtxLen,
    addCtxZeroL,
    insertAt (..),
    insertAtAddCtx,
    insertAtScaleCtx,
    insertAtSupCtx,
    sameLenSym,
    sameLenTrans,
    scaleCtx (..),
    scaleCtxBF,
    scaleCtxLen,
    scaleUCtxMultEq,
    singleCtx (..),
    subCtxAdd,
    subCtxRefl,
    subCtxScaleAddDistBF,
    subCtxScaleBF,
    subCtxScaleUScaleAssocBF,
    subCtxTrans,
    supCtx (..),
    supCtxLen,
    zeroCtx (..),
    zeroCtxLen,
 )
import DHCore.Dep.Logical.WkInst (shiftTyInstCo, shiftTyInstRCo, shiftTyInstTm, shiftTyLower)
import DHCore.Dep.Params (shiftParamsDTy, shiftTyArgs)
import DHCore.Dep.Prim (PrimLit (LInt), PrimTy (PInt), litType (..))
import DHCore.Dep.PrimCase (validKeys (..))
import DHCore.Dep.Retained (lowerFresh, shiftRetFun)
import DHCore.Dep.Sig (AlgEq (AlgEq), Con (MkCon), Eqn (MkEqn), Is (Is), Is2 (Is2), Lookup, LookupAlg, Sig, Slot (SEq, SEqR, SEx, SField, SPrimField, SSizeOrd), lookupAlgUnique, lookupUnique, lookupVal, slotOrder (..))
import DHCore.Dep.StepLemmas (shiftApplyTyArgs, shiftFieldMultsOk, shiftReflect, shiftRevTys, shiftSlotMultsOk, shiftWitnessInst)
import DHCore.Dep.StrictFields (ErasedSlot (EraseCo, EraseTy, EraseTyArr, EraseTyK), LazySlot (LazyTm))
import DHCore.Dep.Syntax (Arg (ArgCo, ArgTy), Co (CoTrans), Expr (..), KTyClass (KClassSort, KClassVal), KType, KVal, Kind (KCoFun, KFun, KTy), LevityVal (LevLifted), MatchFlag (Unmatchable), RArg (RANom, RARep, RASizeOrd), SortTyCon (SortType), TermMode (ModeP), Ty (..), TypeHeadLifted, instTm (..), isLiftedTypeHead (..), lowerTy (..), reflect (..), revTys (..), shiftArgs (..), shiftCo (..), shiftE (..), shiftEs (..), shiftKind (..), shiftRArgs (..), shiftTy (..), shiftTys (..), substParamsD (..), tConApp (..), tyArgs (..), unmatchableTy (..))
import DHCore.Dep.Typing (AltsOk, AltsOkM (..), AltsROk, AltsROkM (..), CoHas (CTrans), Entry (..), HasKind (KArr, KLevVal, KMatchability, KMultMany, KMultOne, KRepBoxed, KTm), HasType, HasTypeM (..), KArgs, LitBranches, LitBranchesM (..), LookupEntry (EHere, EThere), RuntimeType (RuntimeType), SlotsOk, SlotsOkM (SlotsEq, SlotsEqR, SlotsEx, SlotsField, SlotsPrim, SlotsSizeOrd), SoloArmMult (SoloMany, SoloOne), lenCtx (..), liftedResult, shiftEntry (..))
import DHCore.Dep.Weaken (algConsVal, apartShift, coWk, kindWk, rcoWk, runtimeWk, shiftAltTy, shiftGAltRTy, shiftGAltTyH, subMultWk, tyWk)
import DHCore.Type (shiftVar (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)
import GHC.Tuple (Tuple2, Tuple3)

{- Note [Level-aware weakening of MultAppTree]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'MultOfTy' encodes multiplicity variables using de Bruijn levels
@subLevel (lenCtx g) x@. When 'Insert c h g g'' inserts a new entry at
de Bruijn cutoff @c@, every variable bound outside the cut (@x >= c@,
level @< d - c@) keeps the same level, while every variable bound inside
the cut (@x < c@, level @>= d - c@) increments its level by one.

The level cutoff @level = subLevel (Succ (lenCtx g)) c@ equals @lenCtx g - c@
and is definitionally invariant under 'InsS':

    subLevel (Succ (lenCtx (b : g))) (Succ c) == subLevel (Succ (lenCtx g)) c

Together with 'shiftSubLevel', this proves exact weakening across all
constructors of 'MultAppTree' without any slack in the usage context:
@weakenMultAppTree@ yields @insertAt c UZero (shiftUsageCtx level d)@.
When @shiftUsageCtx level d :~: d@ (checked decidably by
'checkShiftUsageCtxId', which holds whenever no inner multiplicity-lambda
level escapes into @d@), weakening at 'InsZ' yields @UZero : d@ and
weakening at 'InsS InsZ' yields @d0 : UZero : d@. This lifts the
'LambdaUsage' and 'LitBranchForm' restrictions from the administrative
call-by-need lifting rules and Solo opening.
-}

-- ---------------------------------------------------------------------------
-- 1. Level-shifted usage algebra
-- ---------------------------------------------------------------------------

-- | Shift every multiplicity level at or above @level@ across a usage vector.
shiftUsageCtx :: Nat -> UsageCtx -> UsageCtx
shiftUsageCtx _ [] = []
shiftUsageCtx level (u : d) = shiftUsage level u : shiftUsageCtx level d

-- | Level shifting commutes strictly with simplifying multiplicity products.
shiftMultMMul ::
    foreach (level :: Nat) (p :: Mult) (q :: Mult) ->
    shiftMult level (mMul p q) :~: mMul (shiftMult level p) (shiftMult level q)
shiftMultMMul _ MOne _ = Refl
shiftMultMMul _ MMany _ = Refl
shiftMultMMul _ (MVar _) MOne = Refl
shiftMultMMul _ (MVar _) MMany = Refl
shiftMultMMul _ (MVar _) (MVar _) = Refl
shiftMultMMul _ (MVar _) (MMul _ _) = Refl
shiftMultMMul _ (MMul _ _) MOne = Refl
shiftMultMMul _ (MMul _ _) MMany = Refl
shiftMultMMul _ (MMul _ _) (MVar _) = Refl
shiftMultMMul _ (MMul _ _) (MMul _ _) = Refl

-- | Level shifting commutes strictly with usage addition.
shiftUsageAdd ::
    foreach (level :: Nat) (u :: Usage) (v :: Usage) ->
    shiftUsage level (uAdd u v) :~: uAdd (shiftUsage level u) (shiftUsage level v)
shiftUsageAdd _ UBot UBot = Refl
shiftUsageAdd _ UBot UZero = Refl
shiftUsageAdd _ UBot (UMult _) = Refl
shiftUsageAdd _ UZero UBot = Refl
shiftUsageAdd _ UZero UZero = Refl
shiftUsageAdd _ UZero (UMult _) = Refl
shiftUsageAdd _ (UMult _) UBot = Refl
shiftUsageAdd _ (UMult _) UZero = Refl
shiftUsageAdd _ (UMult _) (UMult _) = Refl

-- | Level shifting commutes strictly with branch join.
shiftUsageSup ::
    foreach (level :: Nat) (u :: Usage) (v :: Usage) ->
    shiftUsage level (uSup u v) :~: uSup (shiftUsage level u) (shiftUsage level v)
shiftUsageSup _ UBot UBot = Refl
shiftUsageSup _ UBot UZero = Refl
shiftUsageSup _ UBot (UMult _) = Refl
shiftUsageSup _ UZero UBot = Refl
shiftUsageSup _ UZero UZero = Refl
shiftUsageSup _ UZero (UMult _) = Refl
shiftUsageSup _ (UMult _) UBot = Refl
shiftUsageSup _ (UMult _) UZero = Refl
shiftUsageSup level (UMult p) (UMult q) = case shiftMultMMul level p q of Refl -> Refl

-- | Level shifting commutes strictly with usage scaling.
shiftUsageScale ::
    foreach (level :: Nat) (p :: Mult) (u :: Usage) ->
    shiftUsage level (uScale p u) :~: uScale (shiftMult level p) (shiftUsage level u)
shiftUsageScale _ MOne UBot = Refl
shiftUsageScale _ MMany UBot = Refl
shiftUsageScale _ (MVar _) UBot = Refl
shiftUsageScale _ (MMul _ _) UBot = Refl
shiftUsageScale _ MOne UZero = Refl
shiftUsageScale _ MMany UZero = Refl
shiftUsageScale _ (MVar _) UZero = Refl
shiftUsageScale _ (MMul _ _) UZero = Refl
shiftUsageScale level p (UMult q) = case p of
    MOne -> Refl
    MMany -> Refl
    MVar _ -> case shiftMultMMul level p q of Refl -> Refl
    MMul _ _ -> case shiftMultMMul level p q of Refl -> Refl

-- | Level shifting commutes with pointwise context addition.
shiftUsageCtxAdd ::
    foreach (level :: Nat) (d1 :: UsageCtx) (d2 :: UsageCtx) ->
    shiftUsageCtx level (addCtx d1 d2) :~: addCtx (shiftUsageCtx level d1) (shiftUsageCtx level d2)
shiftUsageCtxAdd _ [] _ = Refl
shiftUsageCtxAdd _ (_ : _) [] = Refl
shiftUsageCtxAdd level (u : d1) (v : d2) =
    case (shiftUsageAdd level u v, shiftUsageCtxAdd level d1 d2) of
        (Refl, Refl) -> Refl

-- | Level shifting commutes with pointwise branch joins.
shiftUsageCtxSup ::
    foreach (level :: Nat) (d1 :: UsageCtx) (d2 :: UsageCtx) ->
    shiftUsageCtx level (supCtx d1 d2) :~: supCtx (shiftUsageCtx level d1) (shiftUsageCtx level d2)
shiftUsageCtxSup _ [] _ = Refl
shiftUsageCtxSup _ (_ : _) [] = Refl
shiftUsageCtxSup level (u : d1) (v : d2) =
    case (shiftUsageSup level u v, shiftUsageCtxSup level d1 d2) of
        (Refl, Refl) -> Refl

-- | Level shifting commutes with context scaling.
shiftUsageCtxScale ::
    foreach (level :: Nat) (p :: Mult) (d :: UsageCtx) ->
    shiftUsageCtx level (scaleCtx p d) :~: scaleCtx (shiftMult level p) (shiftUsageCtx level d)
shiftUsageCtxScale _ _ [] = Refl
shiftUsageCtxScale level p (u : d) =
    case (shiftUsageScale level p u, shiftUsageCtxScale level p d) of
        (Refl, Refl) -> Refl

-- | Level shifting leaves a zero usage vector unchanged.
shiftUsageCtxZero ::
    forall a.
    foreach (level :: Nat) (g :: List a) ->
    shiftUsageCtx level (zeroCtx g) :~: zeroCtx g
shiftUsageCtxZero _ [] = Refl
shiftUsageCtxZero level (_ : g) = case shiftUsageCtxZero level g of Refl -> Refl

-- | Level shifting leaves a single-variable usage vector unchanged.
shiftUsageCtxSingle ::
    forall a.
    foreach (level :: Nat) (g :: List a) (x :: Nat) ->
    shiftUsageCtx level (singleCtx g x) :~: singleCtx g x
shiftUsageCtxSingle _ [] _ = Refl
shiftUsageCtxSingle level (_ : g) Zero = case shiftUsageCtxZero level g of Refl -> Refl
shiftUsageCtxSingle level (_ : g) (Succ x) = case shiftUsageCtxSingle level g x of Refl -> Refl

-- | Inserting a usage entry commutes with level shifting.
shiftUsageCtxInsertAt ::
    foreach (c :: Nat) (level :: Nat) (u :: Usage) (d :: UsageCtx) ->
    insertAt c (shiftUsage level u) (shiftUsageCtx level d) :~: shiftUsageCtx level (insertAt c u d)
shiftUsageCtxInsertAt Zero _ _ _ = Refl
shiftUsageCtxInsertAt (Succ _) _ _ [] = Refl
shiftUsageCtxInsertAt (Succ c) level u (_ : d) =
    case shiftUsageCtxInsertAt c level u d of Refl -> Refl

-- | Level shifting preserves bottom-free usage vectors.
shiftUsageCtxBF ::
    foreach (level :: Nat) ->
    BotFreeCtx d ->
    BotFreeCtx (shiftUsageCtx level d)
shiftUsageCtxBF _ BFCNil = BFCNil
shiftUsageCtxBF level (BFCCons u bf rest) =
    BFCCons (shiftUsage level u) (botFreeShift level bf) (shiftUsageCtxBF level rest)

-- | Level shifting preserves usage-vector length.
shiftUsageCtxLen ::
    foreach (level :: Nat) ->
    SameLen g d ->
    SameLen g (shiftUsageCtx level d)
shiftUsageCtxLen _ SameLenNil = SameLenNil
shiftUsageCtxLen level (SameLenCons entry u rest) =
    SameLenCons entry (shiftUsage level u) (shiftUsageCtxLen level rest)

-- | Level shifting preserves usage ordering.
subUsageShift ::
    foreach (level :: Nat) ->
    SubUsage u v ->
    SubUsage (shiftUsage level u) (shiftUsage level v)
subUsageShift _ SUBot = SUBot
subUsageShift _ SUZero = SUZero
subUsageShift level (SUZeroMany sm) = SUZeroMany (subMultShift level sm)
subUsageShift level (SUMult sm) = SUMult (subMultShift level sm)

-- | Decide whether a usage vector contains no levels at or above @level@.
checkShiftUsageCtxId ::
    foreach (level :: Nat) (d :: UsageCtx) ->
    Maybe (shiftUsageCtx level d :~: d)
checkShiftUsageCtxId _ [] = Just Refl
checkShiftUsageCtxId level (u : d) = case (eqUsage (shiftUsage level u) u, checkShiftUsageCtxId level d) of
    (Just Refl, Just Refl) -> Just Refl
    _ -> Nothing

-- ---------------------------------------------------------------------------
-- 2. Scoped grade weakening and Insert geometry
-- ---------------------------------------------------------------------------

-- | Length and cutoff bounds witnessed by an 'Insert' derivation.
type InsertLen :: Nat -> List Entry -> List Entry -> Type
data InsertLen c g g' where
    InsertLen ::
        lenCtx g' :~: Succ (lenCtx g) ->
        LE c (lenCtx g) ->
        InsertLen c g g'

-- | Extract the context length increase and cutoff bound from 'Insert'.
insertLen :: Insert c h g g' -> InsertLen c g g'
insertLen InsZ = InsertLen Refl LEZero
insertLen (InsS ins) = case insertLen ins of
    InsertLen Refl le -> InsertLen Refl (LESucc le)

-- | Shifting above a variable index leaves it unchanged.
shiftVarLt :: foreach (x :: Nat) (k :: Nat) -> LTNat x k -> shiftVar k x :~: x
shiftVarLt Zero (Succ _) _ = Refl
shiftVarLt (Succ x) (Succ k) (LESucc lt) = case shiftVarLt x k lt of Refl -> Refl
shiftVarLt _ Zero bad = case bad of {}

-- | Shifting at or below a variable index increments it by one.
shiftVarGe :: foreach (k :: Nat) (x :: Nat) -> LE k x -> shiftVar k x :~: Succ x
shiftVarGe Zero _ _ = Refl
shiftVarGe (Succ k) (Succ x) (LESucc le) = case shiftVarGe k x le of Refl -> Refl
shiftVarGe (Succ _) Zero bad = case bad of {}

-- | The level cutoff @subLevel (Succ d) c@ is at most @d@ whenever @c <= d@.
subLevelLe :: foreach (c :: Nat) (d :: Nat) -> LE c d -> LE (subLevel (Succ d) c) d
subLevelLe Zero d _ = leRefl d
subLevelLe (Succ c) (Succ d) (LESucc le) = leSuccR (subLevelLe c d le)
subLevelLe (Succ _) Zero bad = case bad of {}

-- | Inserting at cutoff @c@ shifts de Bruijn levels at cutoff @subLevel (Succ d) c@.
shiftSubLevel ::
    foreach (d :: Nat) (c :: Nat) (x :: Nat) ->
    LE c d ->
    LTNat x d ->
    subLevel (Succ d) (shiftVar c x) :~: shiftVar (subLevel (Succ d) c) (subLevel d x)
shiftSubLevel d Zero x _ valid =
    case shiftVarLt (subLevel d x) d (multLevelLt d x valid) of Refl -> Refl
shiftSubLevel Zero (Succ _) _ bad _ = case bad of {}
shiftSubLevel (Succ d) (Succ c) Zero (LESucc le) _ =
    case shiftVarGe (subLevel (Succ d) c) d (subLevelLe c d le) of Refl -> Refl
shiftSubLevel (Succ d) (Succ c) (Succ x) (LESucc le) (LESucc valid) =
    shiftSubLevel d c x le valid

-- | Shifting preserves the strict upper bound of a de Bruijn index.
shiftVarBound :: foreach (c :: Nat) (x :: Nat) -> LTNat x n -> LTNat (shiftVar c x) (Succ n)
shiftVarBound Zero _ lt = LESucc lt
shiftVarBound (Succ _) Zero (LESucc _) = LESucc LEZero
shiftVarBound (Succ c) (Succ x) (LESucc lt) = LESucc (shiftVarBound c x lt)

-- | Shift the scopedness witness of a parsed multiplicity.
weakenScopedMult ::
    foreach (c :: Nat) (n :: Nat) (mp :: Ty) ->
    MultOfTy n mp grade ->
    ScopedU n (eraseTy mp) ->
    ScopedU (Succ n) (eraseTy (shiftTy c mp))
weakenScopedMult _ _ TMultOne MOOne (SUNode SUsNil) = SUNode SUsNil
weakenScopedMult _ _ TMultMany MOMany (SUNode SUsNil) = SUNode SUsNil
weakenScopedMult c _ (TVar x) MOVar (SUVar lt) = SUVar (shiftVarBound c x lt)
weakenScopedMult c n (TMultMul p q) (MOMul gp gq) (SUNode (SUsCons (SUNom sp) (SUsCons (SUNom sq) SUsNil))) =
    SUNode (SUsCons (SUNom (weakenScopedMult c n p gp sp)) (SUsCons (SUNom (weakenScopedMult c n q gq sq)) SUsNil))

-- | Weaken a scoped parsed multiplicity across an arbitrary context insertion.
weakenScopedGrade ::
    foreach (c :: Nat) (g :: List Entry) (g' :: List Entry) (p :: Ty) ->
    Insert c h g g' ->
    ScopedU (lenCtx g) (eraseTy p) ->
    MultOfTy (lenCtx g) p grade ->
    MultOfTy (lenCtx g') (shiftTy c p) (shiftMult (subLevel (Succ (lenCtx g)) c) grade)
weakenScopedGrade _ _ _ TMultOne _ _ MOOne = MOOne
weakenScopedGrade _ _ _ TMultMany _ _ MOMany = MOMany
weakenScopedGrade c g _ (TVar x) ins (SUVar valid) MOVar =
    case insertLen ins of
        InsertLen Refl le -> case shiftSubLevel (lenCtx g) c x le valid of
            Refl -> MOVar
weakenScopedGrade c g g' (TMultMul p q) ins (SUNode (SUsCons (SUNom sp) (SUsCons (SUNom sq) SUsNil))) (MOMul gp gq) =
    MOMul (weakenScopedGrade c g g' p ins sp gp) (weakenScopedGrade c g g' q ins sq gq)

-- | Inserting a zero usage aligns 'zeroCtx' across 'Insert'.
insertZeroCtx ::
    Insert c h g g' ->
    insertAt c UZero (zeroCtx g) :~: zeroCtx g'
insertZeroCtx InsZ = Refl
insertZeroCtx (InsS ins) = case insertZeroCtx ins of Refl -> Refl

-- | Inserting a zero usage aligns 'singleCtx' across 'Insert' for an in-scope variable.
insertSingleCtx ::
    Insert c h g g' ->
    LookupEntry g x en ->
    insertAt c UZero (singleCtx g x) :~: singleCtx g' (shiftVar c x)
insertSingleCtx InsZ _ = Refl
insertSingleCtx (InsS ins) EHere = case insertZeroCtx ins of Refl -> Refl
insertSingleCtx (InsS ins) (EThere at) = case insertSingleCtx ins at of Refl -> Refl

-- | Inserting a usage entry preserves 'SameLen' across 'Insert'.
insertSameLen ::
    foreach (g' :: List Entry) (u :: Usage) ->
    Insert c h g g' ->
    SameLen g d ->
    SameLen g' (insertAt c u d)
insertSameLen (entry : _) u InsZ l = SameLenCons entry u l
insertSameLen (entry : more) u (InsS ins) (SameLenCons _ x l) = SameLenCons entry x (insertSameLen more u ins l)

-- | Inserting a bottom-free usage entry preserves 'BotFreeCtx'.
insertBotFreeCtx ::
    foreach (c :: Nat) (u :: Usage) ->
    BotFree u ->
    BotFreeCtx d ->
    BotFreeCtx (insertAt c u d)
insertBotFreeCtx Zero u bf d = BFCCons u bf d
insertBotFreeCtx (Succ _) u bf BFCNil = BFCCons u bf BFCNil
insertBotFreeCtx (Succ c) u bf (BFCCons x bfx rest) = BFCCons x bfx (insertBotFreeCtx c u bf rest)

-- ---------------------------------------------------------------------------
-- 3. Weakening for ErasedBetaForm leaves and full MultAppTree
-- ---------------------------------------------------------------------------

-- | Shift a 'LitBranchForm' witness across any cutoff.
weakenLitBranchForm :: foreach (c :: Nat) (e :: Expr) -> LitBranchForm e -> LitBranchForm (shiftE c e)
weakenLitBranchForm c (EVar x) (LitBranchVar _) = LitBranchVar (shiftVar c x)
weakenLitBranchForm _ (ELit _) LitBranchValue = LitBranchValue
weakenLitBranchForm c (EIntAdd _ a b) (LitBranchAdd fa fb) =
    LitBranchAdd (weakenLitBranchForm c a fa) (weakenLitBranchForm c b fb)

-- | Shift an 'ErasedBetaForm' witness across any cutoff.
weakenErasedBetaForm :: foreach (c :: Nat) (e :: Expr) -> ErasedBetaForm e -> ErasedBetaForm (shiftE c e)
weakenErasedBetaForm c e (ErasedBetaBase b) = ErasedBetaBase (weakenLitBranchForm c e b)
weakenErasedBetaForm c (ETApp f _) (ErasedBetaTApp child) = ErasedBetaTApp (weakenErasedBetaForm c f child)
weakenErasedBetaForm c (ECoApp f _) (ErasedBetaCoApp child) = ErasedBetaCoApp (weakenErasedBetaForm c f child)
weakenErasedBetaForm c (ECoAppR f _) (ErasedBetaCoAppR child) = ErasedBetaCoAppR (weakenErasedBetaForm c f child)
weakenErasedBetaForm c (ESizeOrdApp f _) (ErasedBetaOrderApp child) = ErasedBetaOrderApp (weakenErasedBetaForm c f child)

-- | Scaling by Many erases all multiplicity variables from a usage vector.
shiftUsageCtxMany ::
    foreach (level :: Nat) (d :: UsageCtx) ->
    shiftUsageCtx level (scaleCtx MMany d) :~: scaleCtx MMany d
shiftUsageCtxMany _ [] = Refl
shiftUsageCtxMany level (u : d) = case shiftUsageCtxMany level d of
    Refl -> case u of UBot -> Refl; UZero -> Refl; UMult _ -> Refl

-- | A 'LitBranchForm' leaf contains no multiplicity variables in its usage.
shiftErasedBaseUse ::
    foreach (level :: Nat) (g :: List Entry) ->
    LitBranchForm e ->
    TypedUsageOk sig g e a d ->
    shiftUsageCtx level d :~: d
shiftErasedBaseUse level g (LitBranchVar x) (TUOVar _ _ _) = shiftUsageCtxSingle level g x
shiftErasedBaseUse level g (LitBranchVar x) (TUOVarR _ _ _) = shiftUsageCtxSingle level g x
shiftErasedBaseUse level g (LitBranchVar x) (TUOVarTR _ _ _) = shiftUsageCtxSingle level g x
shiftErasedBaseUse level g LitBranchValue (TUOLit _) = shiftUsageCtxZero level g
shiftErasedBaseUse level _ (LitBranchAdd _ _) (TUOIntAdd uf ux) =
    case (sameLenR (typedUsageLen uf), sameLenR (typedUsageLen ux)) of
        (Is df, Is dx) ->
            case (shiftUsageCtxAdd level (scaleCtx MMany df) (scaleCtx MMany dx), shiftUsageCtxMany level df, shiftUsageCtxMany level dx) of
                (Refl, Refl, Refl) -> Refl

-- | An 'ErasedBetaForm' leaf contains no multiplicity variables in its usage.
shiftErasedUse ::
    foreach (level :: Nat) (g :: List Entry) ->
    ErasedBetaForm e ->
    TypedUsageOk sig g e a d ->
    shiftUsageCtx level d :~: d
shiftErasedUse level g (ErasedBetaBase b) use = shiftErasedBaseUse level g b use
shiftErasedUse level g (ErasedBetaTApp f) (TUOTApp uf) = shiftErasedUse level g f uf
shiftErasedUse level g (ErasedBetaCoApp f) (TUOCoApp uf) = shiftErasedUse level g f uf
shiftErasedUse level g (ErasedBetaCoAppR f) (TUOCoAppR uf) = shiftErasedUse level g f uf
shiftErasedUse level g (ErasedBetaOrderApp f) (TUOSizeOrdApp uf) = shiftErasedUse level g f uf

-- | Weaken a 'LitBranchForm' usage derivation across an arbitrary context insertion.
weakenErasedBaseUse ::
    foreach (c :: Nat) (g :: List Entry) (g' :: List Entry) (e :: Expr) ->
    Insert c h g g' ->
    LitBranchForm e ->
    TypedUsageOk sig g e a d ->
    TypedUsageOk sig g' (shiftE c e) (shiftTy c a) (insertAt c UZero d)
weakenErasedBaseUse c g g' (EVar x) ins (LitBranchVar _) (TUOVar _ _ at) =
    case insertSingleCtx ins at of
        Refl -> TUOVar (Is g') (Is (shiftVar c x)) (lookupWk g ins at)
weakenErasedBaseUse c g g' (EVar x) ins (LitBranchVar _) (TUOVarR _ _ at) =
    case insertSingleCtx ins at of
        Refl -> TUOVarR (Is g') (Is (shiftVar c x)) (lookupWk g ins at)
weakenErasedBaseUse c g g' (EVar x) ins (LitBranchVar _) (TUOVarTR _ _ at) =
    case insertSingleCtx ins at of
        Refl -> TUOVarTR (Is g') (Is (shiftVar c x)) (lookupWk g ins at)
weakenErasedBaseUse _ _ g' (ELit _) ins LitBranchValue (TUOLit _) =
    case insertZeroCtx ins of
        Refl -> TUOLit (Is g')
weakenErasedBaseUse c g g' (EIntAdd _ a b) ins (LitBranchAdd fa fb) (TUOIntAdd ua ub) =
    case (sameLenR (typedUsageLen ua), sameLenR (typedUsageLen ub)) of
        (Is da, Is db) ->
            let len = sameLenTrans (sameLenSym (scaleCtxLen MMany (typedUsageLen ua))) (scaleCtxLen MMany (typedUsageLen ub))
             in case (insertAtAddCtx c UZero UZero len, insertAtScaleCtx c MMany UZero da, insertAtScaleCtx c MMany UZero db) of
                    (Refl, Refl, Refl) -> TUOIntAdd (weakenErasedBaseUse c g g' a ins fa ua) (weakenErasedBaseUse c g g' b ins fb ub)

-- | Weaken an 'ErasedBetaForm' usage derivation across an arbitrary context insertion.
weakenErasedUse ::
    foreach (c :: Nat) (g :: List Entry) (g' :: List Entry) (e :: Expr) ->
    Insert c h g g' ->
    ErasedBetaForm e ->
    TypedUsageOk sig g e a d ->
    TypedUsageOk sig g' (shiftE c e) (shiftTy c a) (insertAt c UZero d)
weakenErasedUse c g g' e ins (ErasedBetaBase b) use = weakenErasedBaseUse c g g' e ins b use
weakenErasedUse c g g' (ETApp f t) ins (ErasedBetaTApp ff) (TUOTApp uf) =
    case erasedUseType g f ff uf of
        Is (TAll _ _ _ b) -> case shiftWitnessInst c t b of
            Refl -> TUOTApp (weakenErasedUse c g g' f ins ff uf)
weakenErasedUse c g g' (ECoApp f co) ins (ErasedBetaCoApp ff) (TUOCoApp uf) =
    case erasedUseType g f ff uf of
        Is (TCoArr _ _ _ _ b) -> case shiftTyInstCo c b co of
            Refl -> TUOCoApp (weakenErasedUse c g g' f ins ff uf)
weakenErasedUse c g g' (ECoAppR f co) ins (ErasedBetaCoAppR ff) (TUOCoAppR uf) =
    case erasedUseType g f ff uf of
        Is (TCoArrR _ _ b) -> case shiftTyInstRCo c b co of
            Refl -> TUOCoAppR (weakenErasedUse c g g' f ins ff uf)
weakenErasedUse c g g' (ESizeOrdApp f _) ins (ErasedBetaOrderApp ff) (TUOSizeOrdApp uf) =
    TUOSizeOrdApp (weakenErasedUse c g g' f ins ff uf)

-- | Exact level-aware weakening for 'MultAppTree' across all constructors.
weakenMultAppTree ::
    forall h a d.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (e :: Expr) ->
    Insert c h g g' ->
    MultAppTree sig g e a d ->
    MultAppTree sig g' (shiftE c e) (shiftTy c a) (insertAt c UZero (shiftUsageCtx (subLevel (Succ (lenCtx g)) c) d))
weakenMultAppTree sig c g g' e ins tree =
    let level = subLevel (Succ (lenCtx g)) c
     in case tree of
            MultAppLeaf form use ->
                case shiftErasedUse level g form use of
                    Refl -> MultAppLeaf (weakenErasedBetaForm c e form) (weakenErasedUse c g g' e ins form use)
            MultAppMatch _ ->
                case (shiftUsageCtxZero level g, insertZeroCtx ins) of
                    (Refl, Refl) -> MultAppMatch (Is g')
            MultAppMultOne _ ->
                case (shiftUsageCtxZero level g, insertZeroCtx ins) of
                    (Refl, Refl) -> MultAppMultOne (Is g')
            MultAppMultMany _ ->
                case (shiftUsageCtxZero level g, insertZeroCtx ins) of
                    (Refl, Refl) -> MultAppMultMany (Is g')
            MultAppMultMul tp tq -> case e of
                EMultMul p q ->
                    let lenP = shiftUsageCtxLen level (typedUsageLen (multTreeUsage tp))
                        lenQ = shiftUsageCtxLen level (typedUsageLen (multTreeUsage tq))
                     in case (sameLenR (typedUsageLen (multTreeUsage tp)), sameLenR (typedUsageLen (multTreeUsage tq))) of
                            (Is dp, Is dq) ->
                                case (shiftUsageCtxAdd level dp dq, insertAtAddCtx c UZero UZero (sameLenTrans (sameLenSym lenP) lenQ)) of
                                    (Refl, Refl) -> MultAppMultMul (weakenMultAppTree sig c g g' p ins tp) (weakenMultAppTree sig c g g' q ins tq)
            MultAppIntAdd ta tb -> case e of
                EIntAdd _ a b ->
                    let lenA = shiftUsageCtxLen level (typedUsageLen (multTreeUsage ta))
                        lenB = shiftUsageCtxLen level (typedUsageLen (multTreeUsage tb))
                     in case (sameLenR (typedUsageLen (multTreeUsage ta)), sameLenR (typedUsageLen (multTreeUsage tb))) of
                            (Is da, Is db) ->
                                let sumLen = sameLenTrans (sameLenSym (scaleCtxLen MMany lenA)) (scaleCtxLen MMany lenB)
                                 in case ( shiftUsageCtxAdd level (scaleCtx MMany da) (scaleCtx MMany db)
                                         , shiftUsageCtxScale level MMany da
                                         , shiftUsageCtxScale level MMany db
                                         , insertAtAddCtx c UZero UZero sumLen
                                         , insertAtScaleCtx c MMany UZero (shiftUsageCtx level da)
                                         , insertAtScaleCtx c MMany UZero (shiftUsageCtx level db)
                                         ) of
                                        (Refl, Refl, Refl, Refl, Refl, Refl) ->
                                            MultAppIntAdd (weakenMultAppTree sig c g g' a ins ta) (weakenMultAppTree sig c g g' b ins tb)
            MultAppNode p grade scope parsed tf tx -> case e of
                EApp f x ->
                    let lenF = shiftUsageCtxLen level (typedUsageLen (multTreeUsage tf))
                        lenX = shiftUsageCtxLen level (typedUsageLen (multTreeUsage tx))
                        newGrade = shiftMult level grade
                     in case (insertLen ins, sameLenR (typedUsageLen (multTreeUsage tf)), sameLenR (typedUsageLen (multTreeUsage tx))) of
                            (InsertLen Refl _, Is df, Is dx) ->
                                let sumLen = sameLenTrans (sameLenSym lenF) (scaleCtxLen newGrade lenX)
                                 in case ( shiftUsageCtxAdd level df (scaleCtx grade dx)
                                         , shiftUsageCtxScale level grade dx
                                         , uScaleZeroEq newGrade
                                         , insertAtAddCtx c UZero UZero sumLen
                                         , insertAtScaleCtx c newGrade UZero (shiftUsageCtx level dx)
                                         ) of
                                        (Refl, Refl, Refl, Refl, Refl) ->
                                            MultAppNode
                                                (shiftTy c p)
                                                newGrade
                                                (weakenScopedMult c (lenCtx g) p parsed scope)
                                                (weakenScopedGrade c g g' p ins scope parsed)
                                                (weakenMultAppTree sig c g g' f ins tf)
                                                (weakenMultAppTree sig c g g' x ins tx)
            MultAppRetained p grade b scope parsed tf tx -> case e of
                EApp f x ->
                    let lenF = shiftUsageCtxLen level (typedUsageLen (multTreeUsage tf))
                        lenX = shiftUsageCtxLen level (typedUsageLen (multTreeUsage tx))
                        newGrade = shiftMult level grade
                     in case (insertLen ins, sameLenR (typedUsageLen (multTreeUsage tf)), sameLenR (typedUsageLen (multTreeUsage tx))) of
                            (InsertLen Refl _, Is df, Is dx) ->
                                let sumLen = sameLenTrans (sameLenSym lenF) (scaleCtxLen newGrade lenX)
                                 in case ( shiftTyInstTm c b x
                                         , shiftUsageCtxAdd level df (scaleCtx grade dx)
                                         , shiftUsageCtxScale level grade dx
                                         , uScaleZeroEq newGrade
                                         , insertAtAddCtx c UZero UZero sumLen
                                         , insertAtScaleCtx c newGrade UZero (shiftUsageCtx level dx)
                                         ) of
                                        (Refl, Refl, Refl, Refl, Refl, Refl) ->
                                            MultAppRetained
                                                (shiftTy c p)
                                                newGrade
                                                (shiftTy (Succ c) b)
                                                (weakenScopedMult c (lenCtx g) p parsed scope)
                                                (weakenScopedGrade c g g' p ins scope parsed)
                                                (weakenMultAppTree sig c g g' f ins tf)
                                                (weakenMultAppTree sig c g g' x ins tx)
            MultAppType b child -> case e of
                ETApp f u -> case shiftWitnessInst c u b of
                    Refl -> MultAppType (shiftTy (Succ c) b) (weakenMultAppTree sig c g g' f ins child)
            MultAppCo b child -> case e of
                ECoApp f co -> case shiftTyInstCo c b co of
                    Refl -> MultAppCo (shiftTy (Succ c) b) (weakenMultAppTree sig c g g' f ins child)
            MultAppRep b child -> case e of
                ECoAppR f co -> case shiftTyInstRCo c b co of
                    Refl -> MultAppRep (shiftTy (Succ c) b) (weakenMultAppTree sig c g g' f ins child)
            MultAppOrder child -> case e of
                ESizeOrdApp f _ -> MultAppOrder (weakenMultAppTree sig c g g' f ins child)
            MultAppLam p grade h2 dom r kp parsed body headBound -> case e of
                ELam _ _ _ b -> case shiftTyLower c r of
                    Refl ->
                        MultAppLam
                            (shiftTy c p)
                            (shiftMult level grade)
                            (shiftTy c h2)
                            (shiftTy c dom)
                            (shiftTy (Succ c) r)
                            (kindWk sig c g p ins kp)
                            (weakenScopedGrade c g g' p ins (kindTyScopedU sig g p kp) parsed)
                            (weakenMultAppTree sig (Succ c) (ETerm dom : g) (ETerm (shiftTy c dom) : g') b (InsS ins) body)
                            (subUsageShift level headBound)
            MultAppLamR p grade dom r kp parsed body headBound -> case e of
                ELamR tm vis _ _ b -> case shiftRetFun c tm vis p dom r of
                    Refl ->
                        MultAppLamR
                            (shiftTy c p)
                            (shiftMult level grade)
                            (shiftTy c dom)
                            (shiftTy (Succ c) r)
                            (kindWk sig c g p ins kp)
                            (weakenScopedGrade c g g' p ins (kindTyScopedU sig g p kp) parsed)
                            (weakenMultAppTree sig (Succ c) (ERet dom : g) (ERet (shiftTy c dom) : g') b (InsS ins) body)
                            (subUsageShift level headBound)
            MultAppTLam body headBound -> case e of
                ETLam _ k b ->
                    MultAppTLam
                        (weakenMultAppTree sig (Succ c) (EType k : g) (EType (shiftKind c k) : g') b (InsS ins) body)
                        (subUsageShift level headBound)
            MultAppCoLam (Is k1) (Is k2) body headBound -> case e of
                ECoLam l r b ->
                    MultAppCoLam
                        (Is (shiftKind c k1))
                        (Is (shiftKind c k2))
                        (weakenMultAppTree sig (Succ c) (ECoer l r : g) (ECoer (shiftTy c l) (shiftTy c r) : g') b (InsS ins) body)
                        (subUsageShift level headBound)
            MultAppRepLam body headBound -> case e of
                ECoLamR l r b ->
                    MultAppRepLam
                        (weakenMultAppTree sig (Succ c) (ECoerR l r : g) (ECoerR (shiftTy c l) (shiftTy c r) : g') b (InsS ins) body)
                        (subUsageShift level headBound)
            MultAppOrderLam r body headBound -> case e of
                ESizeOrdLam p b -> case shiftShiftTy @Zero @c LEZero r of
                    Refl ->
                        MultAppOrderLam
                            (shiftTy c r)
                            (weakenMultAppTree sig (Succ c) (ESizeOrd p : g) (ESizeOrd (shiftTy c p) : g') b (InsS ins) body)
                            (subUsageShift level headBound)
            MultAppCon decl ctor slotsTree -> case e of
                ECon d _ ts _ xs kos es -> case algConsVal sig decl of
                    Is cs -> case lookupVal cs ctor of
                        Is (MkCon slots) ->
                            case (shiftApplyTyArgs c (TCon d) ts, shiftRevTys c ts, shiftTyArgs c (revTys ts)) of
                                (Refl, Refl, Refl) ->
                                    MultAppCon decl ctor (weakenMultSlots sig c g g' slots xs kos es (tyArgs (revTys ts)) ins slotsTree)
            MultAppSolo fieldTree -> case e of
                ESolo field -> MultAppSolo (weakenMultAppTree sig c g g' field ins fieldTree)
            MultAppCaseSolo _ _ solo parsed prodTree armTree -> case e of
                ECaseSolo producer arm ->
                    let lenA = shiftUsageCtxLen level (typedUsageLen (multTreeUsage armTree))
                        lenP = shiftUsageCtxLen level (typedUsageLen (multTreeUsage prodTree))
                     in case (sameLenR (typedUsageLen (multTreeUsage armTree)), sameLenR (typedUsageLen (multTreeUsage prodTree))) of
                            (Is da, Is dp) -> case solo of
                                SoloOne -> case parsed of
                                    MOOne ->
                                        let sumLen = sameLenTrans (sameLenSym lenA) (scaleCtxLen MOne lenP)
                                         in case ( shiftUsageCtxAdd level da (scaleCtx MOne dp)
                                                 , shiftUsageCtxScale level MOne dp
                                                 , insertAtAddCtx c UZero UZero sumLen
                                                 , insertAtScaleCtx c MOne UZero (shiftUsageCtx level dp)
                                                 ) of
                                                (Refl, Refl, Refl, Refl) ->
                                                    MultAppCaseSolo TMultOne MOne SoloOne MOOne (weakenMultAppTree sig c g g' producer ins prodTree) (weakenMultAppTree sig c g g' arm ins armTree)
                                SoloMany -> case parsed of
                                    MOMany ->
                                        let sumLen = sameLenTrans (sameLenSym lenA) (scaleCtxLen MMany lenP)
                                         in case ( shiftUsageCtxAdd level da (scaleCtx MMany dp)
                                                 , shiftUsageCtxScale level MMany dp
                                                 , insertAtAddCtx c UZero UZero sumLen
                                                 , insertAtScaleCtx c MMany UZero (shiftUsageCtx level dp)
                                                 ) of
                                                (Refl, Refl, Refl, Refl) ->
                                                    MultAppCaseSolo TMultMany MMany SoloMany MOMany (weakenMultAppTree sig c g g' producer ins prodTree) (weakenMultAppTree sig c g g' arm ins armTree)
            MultAppMatchCase grade scrutTree yesTree noTree -> case e of
                ECaseMatch scrut _ yes no ->
                    let lenS = shiftUsageCtxLen level (typedUsageLen (multTreeUsage scrutTree))
                        lenY = shiftUsageCtxLen level (typedUsageLen (multTreeUsage yesTree))
                        lenN = shiftUsageCtxLen level (typedUsageLen (multTreeUsage noTree))
                        newGrade = shiftMult level grade
                     in case ( sameLenR (typedUsageLen (multTreeUsage scrutTree))
                             , sameLenR (typedUsageLen (multTreeUsage yesTree))
                             , sameLenR (typedUsageLen (multTreeUsage noTree))
                             ) of
                            (Is ds, Is dy, Is dn) ->
                                let armsLen = sameLenTrans (sameLenSym lenY) lenN
                                    caseLen = sameLenTrans (sameLenSym (scaleCtxLen newGrade lenS)) (supCtxLen lenY lenN)
                                 in case ( shiftUsageCtxAdd level (scaleCtx grade ds) (supCtx dy dn)
                                         , shiftUsageCtxScale level grade ds
                                         , shiftUsageCtxSup level dy dn
                                         , uScaleZeroEq newGrade
                                         , insertAtAddCtx c UZero UZero caseLen
                                         , insertAtScaleCtx c newGrade UZero (shiftUsageCtx level ds)
                                         , insertAtSupCtx c UZero UZero armsLen
                                         ) of
                                        (Refl, Refl, Refl, Refl, Refl, Refl, Refl) ->
                                            MultAppMatchCase
                                                newGrade
                                                (weakenMultAppTree sig c g g' scrut ins scrutTree)
                                                (weakenMultAppTree sig c g g' yes ins yesTree)
                                                (weakenMultAppTree sig c g g' no ins noTree)
            MultAppLitCase p grade scrutTree armsTree -> case e of
                ECaseLit scrut r _ arms def ->
                    let lenS = shiftUsageCtxLen level (typedUsageLen (multTreeUsage scrutTree))
                        lenA = shiftUsageCtxLen level (typedLitAltsUsageLen (multLitArmsUsage armsTree))
                        newGrade = shiftMult level grade
                     in case (sameLenR (typedUsageLen (multTreeUsage scrutTree)), sameLenR (typedLitAltsUsageLen (multLitArmsUsage armsTree))) of
                            (Is ds, Is da) ->
                                let caseLen = sameLenTrans (sameLenSym (scaleCtxLen newGrade lenS)) lenA
                                 in case ( shiftUsageCtxAdd level (scaleCtx grade ds) da
                                         , shiftUsageCtxScale level grade ds
                                         , uScaleZeroEq newGrade
                                         , insertAtAddCtx c UZero UZero caseLen
                                         , insertAtScaleCtx c newGrade UZero (shiftUsageCtx level ds)
                                         ) of
                                        (Refl, Refl, Refl, Refl, Refl) ->
                                            MultAppLitCase
                                                p
                                                newGrade
                                                (weakenMultAppTree sig c g g' scrut ins scrutTree)
                                                (weakenMultLitArms sig c g g' p r arms def ins armsTree)
            MultAppOrdCase q grade d cs ts hr kp parsed decl scrutTree armsTree -> case e of
                ECase _ scrut r arms ->
                    let lenS = shiftUsageCtxLen level (typedUsageLen (multTreeUsage scrutTree))
                        lenA = shiftUsageCtxLen level (typedAltsUsageLen (multOrdArmsUsage armsTree))
                        newGrade = shiftMult level grade
                     in case (sameLenR (typedUsageLen (multTreeUsage scrutTree)), sameLenR (typedAltsUsageLen (multOrdArmsUsage armsTree))) of
                            (Is ds, Is da) ->
                                let caseLen = sameLenTrans (sameLenSym (scaleCtxLen newGrade lenS)) lenA
                                 in case ( shiftApplyTyArgs c (TCon d) ts
                                         , shiftUsageCtxAdd level (scaleCtx grade ds) da
                                         , shiftUsageCtxScale level grade ds
                                         , uScaleZeroEq newGrade
                                         , insertAtAddCtx c UZero UZero caseLen
                                         , insertAtScaleCtx c newGrade UZero (shiftUsageCtx level ds)
                                         ) of
                                        (Refl, Refl, Refl, Refl, Refl, Refl) ->
                                            MultAppOrdCase
                                                (shiftTy c q)
                                                newGrade
                                                d
                                                cs
                                                (shiftTys c ts)
                                                (shiftTy c hr)
                                                (kindWk sig c g q ins kp)
                                                (weakenScopedGrade c g g' q ins (kindTyScopedU sig g q kp) parsed)
                                                decl
                                                (weakenMultAppTree sig c g g' scrut ins scrutTree)
                                                (weakenMultOrdArms sig c g g' q cs ts hr r arms ins armsTree)
            MultAppRetainedCase q grade d cs ts kp parsed decl scrutTree armsTree -> case e of
                ECaseR _ idx scrut _ r arms ->
                    let lenS = shiftUsageCtxLen level (typedUsageLen (multTreeUsage scrutTree))
                        lenA = shiftUsageCtxLen level (typedAltsRUsageLen (multRetainedArmsUsage armsTree))
                        newGrade = shiftMult level grade
                     in case (sameLenR (typedUsageLen (multTreeUsage scrutTree)), sameLenR (typedAltsRUsageLen (multRetainedArmsUsage armsTree))) of
                            (Is ds, Is da) ->
                                let caseLen = sameLenTrans (sameLenSym (scaleCtxLen newGrade lenS)) lenA
                                 in case ( shiftApplyTyArgs c (TCon d) ts
                                         , shiftUsageCtxAdd level (scaleCtx grade ds) da
                                         , shiftUsageCtxScale level grade ds
                                         , uScaleZeroEq newGrade
                                         , insertAtAddCtx c UZero UZero caseLen
                                         , insertAtScaleCtx c newGrade UZero (shiftUsageCtx level ds)
                                         ) of
                                        (Refl, Refl, Refl, Refl, Refl, Refl) ->
                                            MultAppRetainedCase
                                                (shiftTy c q)
                                                newGrade
                                                d
                                                cs
                                                (shiftTys c ts)
                                                (kindWk sig c g q ins kp)
                                                (weakenScopedGrade c g g' q ins (kindTyScopedU sig g q kp) parsed)
                                                decl
                                                (weakenMultAppTree sig c g g' scrut ins scrutTree)
                                                (weakenMultRetainedArms @_ @Zero sig c g g' q cs ts idx r arms ins armsTree)
            MultAppLet p grade dom r kp parsed rhsTree bodyTree headBound index -> case e of
                ELet _ _ rhs body ->
                    case typedUsageLen (multTreeUsage bodyTree) of
                        SameLenCons _ _ lenB ->
                            let lenR = shiftUsageCtxLen level (typedUsageLen (multTreeUsage rhsTree))
                                lenB' = shiftUsageCtxLen level lenB
                                newGrade = shiftMult level grade
                             in case (sameLenR lenB, sameLenR (typedUsageLen (multTreeUsage rhsTree))) of
                                    (Is db, Is dr) ->
                                        let sumLen = sameLenTrans (sameLenSym lenB') (scaleCtxLen newGrade lenR)
                                         in case ( shiftTyLower c r
                                                 , shiftUsageCtxAdd level db (scaleCtx grade dr)
                                                 , shiftUsageCtxScale level grade dr
                                                 , uScaleZeroEq newGrade
                                                 , insertAtAddCtx c UZero UZero sumLen
                                                 , insertAtScaleCtx c newGrade UZero (shiftUsageCtx level dr)
                                                 ) of
                                                (Refl, Refl, Refl, Refl, Refl, Refl) ->
                                                    MultAppLet
                                                        (shiftTy c p)
                                                        newGrade
                                                        (shiftTy c dom)
                                                        (shiftTy (Succ c) r)
                                                        (kindWk sig c g p ins kp)
                                                        (weakenScopedGrade c g g' p ins (kindTyScopedU sig g p kp) parsed)
                                                        (weakenMultAppTree sig c g g' rhs ins rhsTree)
                                                        (weakenMultAppTree sig (Succ c) (ETerm dom : g) (ETerm (shiftTy c dom) : g') body (InsS ins) bodyTree)
                                                        (subUsageShift level headBound)
                                                        (letIndexShift c p body index)
            MultAppFix a bodyTree -> case e of
                EFix _ body ->
                    case typedUsageLen (multTreeUsage bodyTree) of
                        SameLenCons _ _ lenE -> case sameLenR lenE of
                            Is de ->
                                case ( shiftShiftTy @Zero @c LEZero a
                                     , shiftUsageCtxScale level MMany de
                                     , insertAtScaleCtx c MMany UZero (shiftUsageCtx level de)
                                     ) of
                                    (Refl, Refl, Refl) ->
                                        MultAppFix
                                            (shiftTy c a)
                                            (weakenMultAppTree sig (Succ c) (ETerm a : g) (ETerm (shiftTy c a) : g') body (InsS ins) bodyTree)
            MultAppAbsurd co apart bf len -> case e of
                EAbsurd _ witness ->
                    MultAppAbsurd
                        (coWk sig c g witness ins co)
                        (apartShift @c apart)
                        (insertBotFreeCtx c UZero BFZero (shiftUsageCtxBF level bf))
                        (insertSameLen g' UZero ins (shiftUsageCtxLen level len))
            MultAppCast co child -> case e of
                ECast body witness -> MultAppCast (coWk sig c g witness ins co) (weakenMultAppTree sig c g g' body ins child)
            MultAppCastR rco child -> case e of
                ECastR body witness -> MultAppCastR (rcoWk sig c g witness ins rco) (weakenMultAppTree sig c g g' body ins child)
            MultAppSubMult sm child -> case e of
                ESubMult body witness -> MultAppSubMult (subMultWk sig c g witness ins sm) (weakenMultAppTree sig c g g' body ins child)

-- | Exact level-aware weakening for constructor slot trees across all six slot kinds.
weakenMultSlots ::
    forall h d.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (env :: List Arg) ->
    Insert c h g g' ->
    MultSlots sig g slots xs kos es env d ->
    MultSlots sig g' slots (shiftTys c xs) (shiftRArgs c kos) (shiftEs c es) (shiftArgs c env) (insertAt c UZero (shiftUsageCtx (subLevel (Succ (lenCtx g)) c) d))
weakenMultSlots sig c g g' slots xs kos es env ins tree =
    let level = subLevel (Succ (lenCtx g)) c
     in case tree of
            MultSlotsNil _ -> case (shiftUsageCtxZero level g, insertZeroCtx ins) of
                (Refl, Refl) -> MultSlotsNil (Is g')
            MultSlotsEx rest -> case slots of
                SEx _ : more -> case xs of
                    x : moreXs -> MultSlotsEx (weakenMultSlots sig c g g' more moreXs kos es (ArgTy x : env) ins rest)
            MultSlotsEq rest -> case slots of
                SEq _ _ _ : more -> case kos of
                    RANom co : moreKos -> MultSlotsEq (weakenMultSlots sig c g g' more xs moreKos es (ArgCo co : env) ins rest)
            MultSlotsEqR rest -> case slots of
                SEqR _ : more -> case kos of
                    RARep _ : moreKos -> MultSlotsEqR (weakenMultSlots sig c g g' more xs moreKos es env ins rest)
            MultSlotsSizeOrd rest -> case slots of
                SSizeOrd _ _ _ _ : more -> case kos of
                    RASizeOrd _ : moreKos -> MultSlotsSizeOrd (weakenMultSlots sig c g g' more xs moreKos es env ins rest)
            MultSlotsPrim eTree rest -> case slots of
                SPrimField _ : more -> case es of
                    e : moreEs ->
                        let lenE = shiftUsageCtxLen level (typedUsageLen (multTreeUsage eTree))
                            lenR = shiftUsageCtxLen level (typedSlotsUsageLen (multSlotsUsage rest))
                         in case (sameLenR (typedUsageLen (multTreeUsage eTree)), sameLenR (typedSlotsUsageLen (multSlotsUsage rest))) of
                                (Is de, Is dr) ->
                                    let sumLen = sameLenTrans (sameLenSym (scaleCtxLen MMany lenE)) lenR
                                     in case ( shiftUsageCtxAdd level (scaleCtx MMany de) dr
                                             , shiftUsageCtxScale level MMany de
                                             , insertAtAddCtx c UZero UZero sumLen
                                             , insertAtScaleCtx c MMany UZero (shiftUsageCtx level de)
                                             ) of
                                            (Refl, Refl, Refl, Refl) ->
                                                MultSlotsPrim (weakenMultAppTree sig c g g' e ins eTree) (weakenMultSlots sig c g g' more xs kos moreEs env ins rest)
            MultSlotsField grade scope parsed eTree rest -> case slots of
                SField mp f : more -> case es of
                    e : moreEs ->
                        let lenE = shiftUsageCtxLen level (typedUsageLen (multTreeUsage eTree))
                            lenR = shiftUsageCtxLen level (typedSlotsUsageLen (multSlotsUsage rest))
                            newGrade = shiftMult level grade
                         in case (insertLen ins, sameLenR (typedUsageLen (multTreeUsage eTree)), sameLenR (typedSlotsUsageLen (multSlotsUsage rest))) of
                                (InsertLen Refl _, Is de, Is dr) ->
                                    let sumLen = sameLenTrans (sameLenSym (scaleCtxLen newGrade lenE)) lenR
                                     in case ( shiftParamsDTy Zero c env mp
                                             , shiftParamsDTy Zero c env f
                                             , shiftReflect c e
                                             , shiftUsageCtxAdd level (scaleCtx grade de) dr
                                             , shiftUsageCtxScale level grade de
                                             , uScaleZeroEq newGrade
                                             , insertAtAddCtx c UZero UZero sumLen
                                             , insertAtScaleCtx c newGrade UZero (shiftUsageCtx level de)
                                             ) of
                                            (Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl) ->
                                                MultSlotsField
                                                    newGrade
                                                    (weakenScopedMult c (lenCtx g) (substParamsD Zero env mp) parsed scope)
                                                    (weakenScopedGrade c g g' (substParamsD Zero env mp) ins scope parsed)
                                                    (weakenMultAppTree sig c g g' e ins eTree)
                                                    (weakenMultSlots sig c g g' more xs kos moreEs (ArgTy (reflect e) : env) ins rest)

-- | Exact level-aware weakening for literal case arms and default.
weakenMultLitArms ::
    forall h q ks d.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (p :: PrimTy) (r :: Ty) (arms :: List Expr) (def :: Expr) ->
    Insert c h g g' ->
    MultLitArms sig g p q ks arms def r d ->
    MultLitArms sig g' p (shiftMult (subLevel (Succ (lenCtx g)) c) q) ks (shiftEs (Succ c) arms) (shiftE (Succ c) def) (shiftTy c r) (insertAt c UZero (shiftUsageCtx (subLevel (Succ (lenCtx g)) c) d))
weakenMultLitArms sig c g g' p r arms def ins tree =
    let level = subLevel (Succ (lenCtx g)) c
     in case shiftShiftTy @Zero @c LEZero r of
            Refl -> case tree of
                MultLitDefault defTree headBound ->
                    MultLitDefault
                        (weakenMultAppTree sig (Succ c) (ETerm (TPrim p) : g) (ETerm (TPrim p) : g') def (InsS ins) defTree)
                        (subUsageShift level headBound)
                MultLitArm armTree headBound restTree -> case arms of
                    arm : more ->
                        case typedUsageLen (multTreeUsage armTree) of
                            SameLenCons _ _ armLen ->
                                let lenA = shiftUsageCtxLen level armLen
                                    lenR = shiftUsageCtxLen level (typedLitAltsUsageLen (multLitArmsUsage restTree))
                                 in case (sameLenR armLen, sameLenR (typedLitAltsUsageLen (multLitArmsUsage restTree))) of
                                        (Is da, Is dr) ->
                                            case (shiftUsageCtxSup level da dr, insertAtSupCtx c UZero UZero (sameLenTrans (sameLenSym lenA) lenR)) of
                                                (Refl, Refl) ->
                                                    MultLitArm
                                                        (weakenMultAppTree sig (Succ c) (ETerm (TPrim p) : g) (ETerm (TPrim p) : g') arm (InsS ins) armTree)
                                                        (subUsageShift level headBound)
                                                        (weakenMultLitArms sig c g g' p r more def ins restTree)

-- | Exact level-aware weakening for ordinary constructor case arms.
weakenMultOrdArms ::
    forall h d.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (q :: Ty) (cs :: List Con) (ts :: List Ty) (hr :: Ty) (r :: Ty) (arms :: List Expr) ->
    Insert c h g g' ->
    MultOrdArms sig g q arms cs ts hr r d ->
    MultOrdArms sig g' (shiftTy c q) (shiftEs c arms) cs (shiftTys c ts) (shiftTy c hr) (shiftTy c r) (insertAt c UZero (shiftUsageCtx (subLevel (Succ (lenCtx g)) c) d))
weakenMultOrdArms sig c g g' q cs ts hr r arms ins tree =
    let level = subLevel (Succ (lenCtx g)) c
     in case tree of
            MultOrdEmpty bf len ->
                MultOrdEmpty (insertBotFreeCtx c UZero BFZero (shiftUsageCtxBF level bf)) (insertSameLen g' UZero ins (shiftUsageCtxLen level len))
            MultOrdOne grades armTree -> case cs of
                [MkCon slots] -> case arms of
                    [arm] -> case slotMultsPis q slots (tyArgs (revTys ts)) grades of
                        Is pis -> case (shiftRevTys c ts, shiftTyArgs c (revTys ts), shiftGAltTyH c slots pis (revTys ts) hr r) of
                            (Refl, Refl, Refl) ->
                                MultOrdOne
                                    (shiftSlotMultsOk c q slots (tyArgs (revTys ts)) grades)
                                    (weakenMultAppTree sig c g g' arm ins armTree)
            MultOrdCons grades armTree restTree -> case cs of
                MkCon slots : more -> case arms of
                    arm : rest -> case slotMultsPis q slots (tyArgs (revTys ts)) grades of
                        Is pis ->
                            let lenA = shiftUsageCtxLen level (typedUsageLen (multTreeUsage armTree))
                                lenR = shiftUsageCtxLen level (typedAltsUsageLen (multOrdArmsUsage restTree))
                             in case (sameLenR (typedUsageLen (multTreeUsage armTree)), sameLenR (typedAltsUsageLen (multOrdArmsUsage restTree))) of
                                    (Is da, Is dr) ->
                                        case ( shiftRevTys c ts
                                             , shiftTyArgs c (revTys ts)
                                             , shiftGAltTyH c slots pis (revTys ts) hr r
                                             , shiftUsageCtxSup level da dr
                                             , insertAtSupCtx c UZero UZero (sameLenTrans (sameLenSym lenA) lenR)
                                             ) of
                                            (Refl, Refl, Refl, Refl, Refl) ->
                                                MultOrdCons
                                                    (shiftSlotMultsOk c q slots (tyArgs (revTys ts)) grades)
                                                    (weakenMultAppTree sig c g g' arm ins armTree)
                                                    (weakenMultOrdArms sig c g g' q more ts hr r rest ins restTree)

-- | Exact level-aware weakening for retained constructor case arms.
weakenMultRetainedArms ::
    forall d j {h} {da}.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (q :: Ty) (cs :: List Con) (ts :: List Ty) (idx :: Ty) (r :: Ty) (arms :: List Expr) ->
    Insert c h g g' ->
    MultRetainedArms sig g q arms cs ts idx d j r da ->
    MultRetainedArms sig g' (shiftTy c q) (shiftEs c arms) cs (shiftTys c ts) (shiftTy c idx) d j (shiftTy c r) (insertAt c UZero (shiftUsageCtx (subLevel (Succ (lenCtx g)) c) da))
weakenMultRetainedArms sig c g g' q cs ts idx r arms ins tree =
    let level = subLevel (Succ (lenCtx g)) c
     in case tree of
            MultRetainedEmpty bf len ->
                MultRetainedEmpty (insertBotFreeCtx c UZero BFZero (shiftUsageCtxBF level bf)) (insertSameLen g' UZero ins (shiftUsageCtxLen level len))
            MultRetainedOne fields grades armTree -> case cs of
                [MkCon slots] -> case arms of
                    [arm] -> case fieldsMultsVal slots fields of
                        Is2 mps fs -> case fieldMultsPis q mps (tyArgs (revTys ts)) grades of
                            Is pis -> case (shiftRevTys c ts, shiftTyArgs c (revTys ts), shiftAltTy @d @j c pis fs (tyArgs (revTys ts)) idx ts r []) of
                                (Refl, Refl, Refl) ->
                                    MultRetainedOne
                                        fields
                                        (shiftFieldMultsOk c q mps (tyArgs (revTys ts)) grades)
                                        (weakenMultAppTree sig c g g' arm ins armTree)
            MultRetainedCons fields grades armTree restTree -> case cs of
                MkCon slots : more -> case arms of
                    arm : rest -> case fieldsMultsVal slots fields of
                        Is2 mps fs -> case fieldMultsPis q mps (tyArgs (revTys ts)) grades of
                            Is pis ->
                                let lenA = shiftUsageCtxLen level (typedUsageLen (multTreeUsage armTree))
                                    lenR = shiftUsageCtxLen level (typedAltsRUsageLen (multRetainedArmsUsage restTree))
                                 in case (sameLenR (typedUsageLen (multTreeUsage armTree)), sameLenR (typedAltsRUsageLen (multRetainedArmsUsage restTree))) of
                                        (Is dA, Is dR) ->
                                            case ( shiftRevTys c ts
                                                 , shiftTyArgs c (revTys ts)
                                                 , shiftAltTy @d @j c pis fs (tyArgs (revTys ts)) idx ts r []
                                                 , shiftUsageCtxSup level dA dR
                                                 , insertAtSupCtx c UZero UZero (sameLenTrans (sameLenSym lenA) lenR)
                                                 ) of
                                                (Refl, Refl, Refl, Refl, Refl) ->
                                                    MultRetainedCons
                                                        fields
                                                        (shiftFieldMultsOk c q mps (tyArgs (revTys ts)) grades)
                                                        (weakenMultAppTree sig c g g' arm ins armTree)
                                                        (weakenMultRetainedArms @d @(Succ j) sig c g g' q more ts idx r rest ins restTree)
            MultRetainedOneGadt grs grades armTree -> case cs of
                [MkCon slots] -> case arms of
                    [arm] -> case slotMultsPis q slots (tyArgs (revTys ts)) grades of
                        Is pis -> case (shiftRevTys c ts, shiftTyArgs c (revTys ts), shiftGAltRTy @d @j c slots pis (revTys ts) idx ts (slotOrder slots) r [] [] []) of
                            (Refl, Refl, Refl) ->
                                MultRetainedOneGadt
                                    grs
                                    (shiftSlotMultsOk c q slots (tyArgs (revTys ts)) grades)
                                    (weakenMultAppTree sig c g g' arm ins armTree)
            MultRetainedConsGadt grs grades armTree restTree -> case cs of
                MkCon slots : more -> case arms of
                    arm : rest -> case slotMultsPis q slots (tyArgs (revTys ts)) grades of
                        Is pis ->
                            let lenA = shiftUsageCtxLen level (typedUsageLen (multTreeUsage armTree))
                                lenR = shiftUsageCtxLen level (typedAltsRUsageLen (multRetainedArmsUsage restTree))
                             in case (sameLenR (typedUsageLen (multTreeUsage armTree)), sameLenR (typedAltsRUsageLen (multRetainedArmsUsage restTree))) of
                                    (Is dA, Is dR) ->
                                        case ( shiftRevTys c ts
                                             , shiftTyArgs c (revTys ts)
                                             , shiftGAltRTy @d @j c slots pis (revTys ts) idx ts (slotOrder slots) r [] [] []
                                             , shiftUsageCtxSup level dA dR
                                             , insertAtSupCtx c UZero UZero (sameLenTrans (sameLenSym lenA) lenR)
                                             ) of
                                            (Refl, Refl, Refl, Refl, Refl) ->
                                                MultRetainedConsGadt
                                                    grs
                                                    (shiftSlotMultsOk c q slots (tyArgs (revTys ts)) grades)
                                                    (weakenMultAppTree sig c g g' arm ins armTree)
                                                    (weakenMultRetainedArms @d @(Succ j) sig c g g' q more ts idx r rest ins restTree)

-- | Specialize weakening to 'InsZ' when no inner multiplicity level escapes into @d@.
weakenMultAppTreeZero ::
    forall a d.
    foreach (sig :: Sig) (h :: Entry) (g :: List Entry) (e :: Expr) ->
    MultAppTree sig g e a d ->
    Maybe (MultAppTree sig (h : g) (shiftE Zero e) (shiftTy Zero a) (UZero : d))
weakenMultAppTreeZero sig h g e tree =
    case sameLenR (typedUsageLen (multTreeUsage tree)) of
        Is d -> case checkShiftUsageCtxId (lenCtx g) d of
            Just Refl -> Just (weakenMultAppTree sig Zero g (h : g) e InsZ tree)
            Nothing -> Nothing

-- | Specialize weakening to 'InsS InsZ' when no inner multiplicity level escapes into @d0 : d@.
weakenMultAppTreeOne ::
    forall a d0 d.
    foreach (sig :: Sig) (h :: Entry) (b :: Entry) (g :: List Entry) (e :: Expr) ->
    MultAppTree sig (b : g) e a (d0 : d) ->
    Maybe (MultAppTree sig (shiftEntry Zero b : h : g) (shiftE (Succ Zero) e) (shiftTy (Succ Zero) a) (d0 : UZero : d))
weakenMultAppTreeOne sig h b g e tree =
    case typedUsageLen (multTreeUsage tree) of
        SameLenCons _ d0 lenTail -> case sameLenR lenTail of
            Is d -> case (eqUsage (shiftUsage (lenCtx g) d0) d0, checkShiftUsageCtxId (lenCtx g) d) of
                (Just Refl, Just Refl) -> Just (weakenMultAppTree sig (Succ Zero) (b : g) (shiftEntry Zero b : h : g) e (InsS InsZ) tree)
                _ -> Nothing

-- ---------------------------------------------------------------------------
-- 4. Generalized call-by-need administrative lifts, Solo opening, and forcing
-- ---------------------------------------------------------------------------

-- | Build a 'LiveLet' from aligned typing and usage derivations of a let expression.
mkLiveLet ::
    foreach (r :: Ty) ->
    HasKind sig g mp (KVal TMultiplicity) ->
    HasKind sig g dom KType ->
    HasType sig g rhs dom ->
    HasType sig (ETerm dom : g) body r ->
    FreshTy Zero r ->
    LetIndexOk mp body ->
    Is q ->
    MultOfTy (lenCtx g) mp q ->
    TypedUsageOk sig g rhs dom dr ->
    TypedUsageOk sig (ETerm dom : g) body r (d0 : df) ->
    SubUsage d0 (UMult q) ->
    LiveLet sig g mp dom rhs body (lowerTy r) (addCtx df (scaleCtx q dr))
mkLiveLet r kmp kdom rhs body fresh index q grade rhsUse bodyUse binderUse =
    case lowerFresh r fresh of
        Refl -> LiveLet kmp kdom rhs body q grade rhsUse bodyUse binderUse index

-- | Float a live let out of an ordinary application for any 'MultAppTree' argument.
preserveNeedLiftAppTree ::
    forall mode flag appMp h1 h2 mp rhs f argTy df da.
    foreach (sig :: Sig) (g :: List Entry) (dom :: Ty) (arg :: Expr) (result :: Ty) (p :: Mult) ->
    MultOfTy (lenCtx g) appMp p ->
    HasType sig g arg argTy ->
    MultAppTree sig g arg argTy da ->
    LiveLet sig g mp dom rhs f (TArr mode flag appMp h1 h2 argTy result) df ->
    Maybe
        ( LiveNeedStep
            sig
            g
            (EApp (ELet mp dom rhs f) arg)
            (ELet mp dom rhs (EApp f (shiftE Zero arg)))
            result
            (addCtx df (scaleCtx p da))
        )
preserveNeedLiftAppTree sig g dom arg result p grade typedArg argTree (LiveLet kmp kdom typedRhs typedFn (Is q) letGrade rhsUse fnUse binderUse index) =
    case weakenMultAppTreeZero sig (ETerm dom) g arg argTree of
        Just shiftedTree ->
            let argUse = multTreeUsage argTree
             in case (eraseShift Zero arg, liftAppLowerShift result, typedUsageLen fnUse, uScaleZeroEq p) of
                    (Refl, Refl, SameLenCons _ headF lenF, Refl) -> case uAddZeroR headF of
                        Refl ->
                            let shiftedArg = tyWk @(ETerm dom) sig Zero g arg InsZ typedArg
                                targetIndex = liftAppIndex arg index
                             in Just
                                    ( LiveNeedStep
                                        (TyLet kmp kdom typedRhs (TyApp typedFn shiftedArg) (freshShiftedTy Zero result) targetIndex)
                                        ( TUOLet
                                            (Is q)
                                            letGrade
                                            rhsUse
                                            (TUOApp (Is p) (weakenGrade grade) fnUse (multTreeUsage shiftedTree))
                                            binderUse
                                            (letIndexToTermVarOk letGrade targetIndex)
                                        )
                                        (liftAppBudget q p lenF (typedUsageLen rhsUse) (typedUsageLen argUse))
                                        NLiftApp
                                    )
        Nothing -> Nothing

-- | Float a live let out of a retained application for any 'MultAppTree' argument.
preserveNeedLiftRetainedAppTree ::
    forall mode vis mp appMp rhs f argTy df da.
    foreach (sig :: Sig) (g :: List Entry) (dom :: Ty) (arg :: Expr) (body :: Ty) (p :: Mult) ->
    MultOfTy (lenCtx g) appMp p ->
    HasType sig g arg argTy ->
    MultAppTree sig g arg argTy da ->
    LiveLet sig g mp dom rhs f (TPi mode vis appMp argTy body) df ->
    Maybe
        ( LiveNeedStep
            sig
            g
            (EApp (ELet mp dom rhs f) arg)
            (ELet mp dom rhs (EApp f (shiftE Zero arg)))
            (instTm body arg)
            (addCtx df (scaleCtx p da))
        )
preserveNeedLiftRetainedAppTree sig g dom arg body p grade typedArg argTree (LiveLet kmp kdom typedRhs typedFn (Is q) letGrade rhsUse fnUse binderUse index) =
    case weakenMultAppTreeZero sig (ETerm dom) g arg argTree of
        Just shiftedTree ->
            let argUse = multTreeUsage argTree
             in case (eraseShift Zero arg, liftAppLowerShift (instTm body arg), typedUsageLen fnUse, uScaleZeroEq p, shiftTyInstTm Zero body arg) of
                    (Refl, Refl, SameLenCons _ headF lenF, Refl, Refl) -> case uAddZeroR headF of
                        Refl ->
                            let shiftedArg = tyWk @(ETerm dom) sig Zero g arg InsZ typedArg
                                targetIndex = liftAppIndex arg index
                             in Just
                                    ( LiveNeedStep
                                        (TyLet kmp kdom typedRhs (TyAppR typedFn shiftedArg) (freshShiftedTy Zero (instTm body arg)) targetIndex)
                                        ( TUOLet
                                            (Is q)
                                            letGrade
                                            rhsUse
                                            (TUOAppR (Is p) (weakenGrade grade) fnUse (multTreeUsage shiftedTree))
                                            binderUse
                                            (letIndexToTermVarOk letGrade targetIndex)
                                        )
                                        (liftAppBudget q p lenF (typedUsageLen rhsUse) (typedUsageLen argUse))
                                        NLiftApp
                                    )
        Nothing -> Nothing

-- | Float a live nested let for any 'MultAppTree' outer body without restricting either body to lambdas.
preserveNeedLiftTree ::
    forall mq arg value u0 db ds.
    foreach (sig :: Sig) (g :: List Entry) (mp :: Ty) (p :: Mult) (dom :: Ty) (argTy :: Ty) (body :: Expr) (r :: Ty) ->
    HasKind sig g mp (KVal TMultiplicity) ->
    MultOfTy (lenCtx g) mp p ->
    HasKind sig g dom KType ->
    HasType sig (ETerm dom : g) body r ->
    FreshTy Zero r ->
    LetIndexOk mp body ->
    MultAppTree sig (ETerm dom : g) body r (u0 : db) ->
    SubUsage u0 (UMult p) ->
    LiveLet sig g mq argTy arg value dom ds ->
    Maybe
        ( LiveNeedStep
            sig
            g
            (ELet mp dom (ELet mq argTy arg value) body)
            (ELet (floatedLetGrade mp mq) argTy arg (ELet (shiftTy Zero mp) (shiftTy Zero dom) value (shiftE (Succ Zero) body)))
            (lowerTy r)
            (addCtx db (scaleCtx p ds))
        )
preserveNeedLiftTree sig g mp p dom argTy body r kmp grade kdom typedBody outerFresh outerIndex bodyTree outerBound (LiveLet kmq karg typedArg typedValue (Is q) innerGrade argUse valueUse innerBound innerIndex) =
    case weakenMultAppTreeOne sig (ETerm argTy) (ETerm dom) g body bodyTree of
        Just shiftedTree ->
            let bodyUse = multTreeUsage bodyTree
             in case liftLetGrades @sig @g mp dom body kmp kmq grade innerGrade innerIndex of
                    (floatedKind, floatedGrade, shiftedGrade, floatedIndex, productGrade) ->
                        case (shiftTyLower Zero r, liftAppLowerShift (lowerTy r), eraseShift (Succ Zero) body, productGrade) of
                            (Refl, Refl, Refl, Refl) ->
                                let shifted = tyWk @(ETerm argTy) sig (Succ Zero) (ETerm dom : g) body (InsS InsZ) typedBody
                                    shiftedIndex = letIndexShift Zero mp body outerIndex
                                 in case (typedUsageLen bodyUse, typedUsageLen valueUse, typedUsageBF valueUse) of
                                        (SameLenCons _ _ lenB, SameLenCons _ headV lenV, BFCCons _ bfHead bfV) ->
                                            case uAddZeroL (uScale p headV) of
                                                Refl ->
                                                    Just
                                                        ( LiveNeedStep
                                                            ( TyLet
                                                                floatedKind
                                                                karg
                                                                typedArg
                                                                ( TyLet
                                                                    (kindWk @(ETerm argTy) sig Zero g mp InsZ kmp)
                                                                    (kindWk @(ETerm argTy) sig Zero g dom InsZ kdom)
                                                                    typedValue
                                                                    shifted
                                                                    (freshShiftTy (Succ Zero) outerFresh)
                                                                    shiftedIndex
                                                                )
                                                                (freshShiftedTy Zero (lowerTy r))
                                                                floatedIndex
                                                            )
                                                            ( TUOLet
                                                                (Is (mMul p q))
                                                                floatedGrade
                                                                argUse
                                                                (TUOLet (Is p) shiftedGrade valueUse (multTreeUsage shiftedTree) outerBound (letIndexToTermVarOk shiftedGrade shiftedIndex))
                                                                (subUsageScaleBF p p headV (UMult q) bfHead SMRefl innerBound)
                                                                (letIndexToTermVarOk floatedGrade floatedIndex)
                                                            )
                                                            (liftLetBudget p q lenB lenV (typedUsageLen argUse) bfV (typedUsageBF argUse))
                                                            NLiftLet
                                                        )
        Nothing -> Nothing

-- | Float a live let out of an ordinary constructor case with arbitrary 'MultOrdArms'.
preserveNeedLiftCaseTree ::
    forall ks cs hr da ds.
    foreach (sig :: Sig) (g :: List Entry) (dom :: Ty) (mp :: Ty) (rhs :: Expr) (scrut :: Expr) (q :: Ty) (m :: Mult) (d :: Nat) (ts :: List Ty) (r :: Ty) (alts :: List Expr) ->
    HasKind sig g q (KVal TMultiplicity) ->
    MultOfTy (lenCtx g) q m ->
    LookupAlg sig d ks cs ->
    KArgs sig g ts ks [] ->
    RuntimeType sig g hr r ->
    AltsOk sig g q alts cs ts hr r ->
    MultOrdArms sig g q alts cs ts hr r da ->
    LiveLet sig g mp dom rhs scrut (tConApp d ts) ds ->
    Maybe
        ( LiveNeedStep
            sig
            g
            (ECase q (ELet mp dom rhs scrut) r alts)
            (ELet (floatedLetGrade q mp) dom rhs (ECase (shiftTy Zero q) scrut (shiftTy Zero r) (shiftEs Zero alts)))
            r
            (addCtx (scaleCtx m ds) da)
        )
preserveNeedLiftCaseTree sig g dom mp rhs scrut q m d ts r alts kq gq alg args kr@(RuntimeType _ kr') types armsTree (LiveLet kmp kdom rhsType body (Is p) gp rhsUse bodyUse binderUse index) =
    let uses = multOrdArmsUsage armsTree
     in case sameLenR (typedAltsUsageLen uses) of
            Is da -> case checkShiftUsageCtxId (lenCtx g) da of
                Just Refl ->
                    case (liftAppLowerShift (tConApp d ts), liftAppLowerShift r, eraseShiftEs Zero alts, shiftApplyTyArgs Zero (TCon d) ts, kindOfD sig g r kr') of
                        (Refl, Refl, Refl, Refl, Is (KTy KClassSort hr)) ->
                            let letExpr = ELet mp dom rhs scrut
                                letType = TyLet kmp kdom rhsType body (freshShiftedTy Zero (tConApp d ts)) index
                             in case tyWk @(ETerm dom) sig Zero g (ECase q letExpr r alts) InsZ (TyCase kq letType alg args kr types) of
                                    TyCase kind' knownScrut alg' args' result' types' ->
                                        case tyUnique knownScrut (tyWk @(ETerm dom) sig Zero g letExpr InsZ letType) of
                                            Refl -> case liftLetProduct kq kmp gq gp of
                                                (gradeKind, grade, Refl) -> case (typedUsageLen bodyUse, typedUsageBF bodyUse) of
                                                    (SameLenCons _ headUse len, BFCCons _ headBF bf) -> case uAddZeroR (uScale m headUse) of
                                                        Refl -> case algConsVal sig alg of
                                                            Is cs ->
                                                                let newIndex = liftOrdCaseIndex q r alts index grade
                                                                    arms' = multOrdArmsUsage (weakenMultOrdArms @(ETerm dom) sig Zero g (ETerm dom : g) q cs ts hr r alts InsZ armsTree)
                                                                 in Just
                                                                        ( LiveNeedStep
                                                                            (TyLet gradeKind kdom rhsType (TyCase kind' body alg' args' result' types') (freshShiftedTy Zero r) newIndex)
                                                                            (TUOLet (Is (mMul m p)) grade rhsUse (TUOCase (Is m) (weakenGrade gq) alg bodyUse arms') (subUsageScaleBF m m headUse (UMult p) headBF SMRefl binderUse) (letIndexToTermVarOk grade newIndex))
                                                                            (liftLetScrutBudget m p (typedAltsUsageLen uses) len (typedUsageLen rhsUse) bf (typedUsageBF rhsUse))
                                                                            NLiftCase
                                                                        )
                Nothing -> Nothing

-- | Float a live let out of a retained constructor case with arbitrary 'MultRetainedArms'.
preserveNeedLiftCaseRTree ::
    forall ks cs da ds link.
    foreach (sig :: Sig) (g :: List Entry) (dom :: Ty) (mp :: Ty) (rhs :: Expr) (scrut :: Expr) (q :: Ty) (m :: Mult) (d :: Nat) (ts :: List Ty) (idx :: Ty) (co :: Co) (r :: Ty) (alts :: List Expr) ->
    HasKind sig g q (KVal TMultiplicity) ->
    MultOfTy (lenCtx g) q m ->
    LookupAlg sig d ks cs ->
    KArgs sig g ts ks [] ->
    HasKind sig g r KType ->
    HasKind sig g idx (KVal (tConApp d ts)) ->
    CoHas sig g co idx (reflect (ELet mp dom rhs scrut)) ->
    CoHas sig (ETerm dom : g) link (reflect (shiftE Zero (ELet mp dom rhs scrut))) (reflect scrut) ->
    LetIndexOk (floatedLetGrade q mp) (ECaseR (shiftTy Zero q) (shiftTy Zero idx) scrut (CoTrans (shiftCo Zero co) link) (shiftTy Zero r) (shiftEs Zero alts)) ->
    AltsROk sig g q alts cs ts idx d Zero r ->
    MultRetainedArms sig g q alts cs ts idx d Zero r da ->
    LiveLet sig g mp dom rhs scrut (tConApp d ts) ds ->
    Maybe
        ( LiveNeedStep
            sig
            g
            (ECaseR q idx (ELet mp dom rhs scrut) co r alts)
            (ELet (floatedLetGrade q mp) dom rhs (ECaseR (shiftTy Zero q) (shiftTy Zero idx) scrut (CoTrans (shiftCo Zero co) link) (shiftTy Zero r) (shiftEs Zero alts)))
            r
            (addCtx (scaleCtx m ds) da)
        )
preserveNeedLiftCaseRTree sig g dom mp rhs scrut q m d ts idx co r alts kq gq alg args kr ki evidence link newIndex types armsTree (LiveLet kmp kdom rhsType body (Is p) gp rhsUse bodyUse binderUse index) =
    let uses = multRetainedArmsUsage armsTree
     in case sameLenR (typedAltsRUsageLen uses) of
            Is da -> case checkShiftUsageCtxId (lenCtx g) da of
                Just Refl ->
                    case (liftAppLowerShift (tConApp d ts), liftAppLowerShift r, eraseShiftEs Zero alts, shiftApplyTyArgs Zero (TCon d) ts) of
                        (Refl, Refl, Refl, Refl) ->
                            let letExpr = ELet mp dom rhs scrut
                                letType = TyLet kmp kdom rhsType body (freshShiftedTy Zero (tConApp d ts)) index
                             in case tyWk @(ETerm dom) sig Zero g (ECaseR q idx letExpr co r alts) InsZ (TyCaseR kq letType ki evidence alg args kr types) of
                                    TyCaseR kind' knownScrut indexKind shiftedEvidence alg' args' result' types' ->
                                        case tyUnique knownScrut (tyWk @(ETerm dom) sig Zero g letExpr InsZ letType) of
                                            Refl -> case liftLetProduct kq kmp gq gp of
                                                (gradeKind, grade, Refl) -> case (typedUsageLen bodyUse, typedUsageBF bodyUse) of
                                                    (SameLenCons _ headUse len, BFCCons _ headBF bf) -> case uAddZeroR (uScale m headUse) of
                                                        Refl -> case algConsVal sig alg of
                                                            Is cs ->
                                                                let arms' = multRetainedArmsUsage (weakenMultRetainedArms @d @Zero sig Zero g (ETerm dom : g) q cs ts idx r alts InsZ armsTree)
                                                                 in Just
                                                                        ( LiveNeedStep
                                                                            (TyLet gradeKind kdom rhsType (TyCaseR kind' body indexKind (CTrans shiftedEvidence link) alg' args' result' types') (freshShiftedTy Zero r) newIndex)
                                                                            (TUOLet (Is (mMul m p)) grade rhsUse (TUOCaseR (Is m) (weakenGrade gq) alg bodyUse arms') (subUsageScaleBF m m headUse (UMult p) headBF SMRefl binderUse) (letIndexToTermVarOk grade newIndex))
                                                                            (liftLetScrutBudget m p (typedAltsRUsageLen uses) len (typedUsageLen rhsUse) bf (typedUsageBF rhsUse))
                                                                            NLiftCaseR
                                                                        )
                Nothing -> Nothing

-- | Float a live let out of a matchability case with arbitrary 'MultAppTree' branches.
preserveNeedLiftCaseMatchTree ::
    forall mq mp hr rhs scrut dy dn ds.
    foreach (sig :: Sig) (g :: List Entry) (dom :: Ty) (r :: Ty) (yes :: Expr) (no :: Expr) (m :: Mult) ->
    HasKind sig g mq (KVal TMultiplicity) ->
    MultOfTy (lenCtx g) mq m ->
    RuntimeType sig g hr r ->
    HasType sig g yes r ->
    HasType sig g no r ->
    MultAppTree sig g yes r dy ->
    MultAppTree sig g no r dn ->
    LiveLet sig g mp dom rhs scrut TMatchability ds ->
    Maybe
        ( LiveNeedStep
            sig
            g
            (ECaseMatch (ELet mp dom rhs scrut) r yes no)
            (ELet (floatedLetGrade mq mp) dom rhs (ECaseMatch scrut (shiftTy Zero r) (shiftE Zero yes) (shiftE Zero no)))
            r
            (addCtx (scaleCtx m ds) (supCtx dy dn))
        )
preserveNeedLiftCaseMatchTree sig g dom r yes no m km gm kr yesType noType yesTree noTree (LiveLet kmp kdom rhs body (Is q) gq rhsUse bodyUse binderUse index) =
    case (weakenMultAppTreeZero sig (ETerm dom) g yes yesTree, weakenMultAppTreeZero sig (ETerm dom) g no noTree) of
        (Just yes', Just no') -> case liftLetProduct km kmp gm gq of
            (gradeKind, grade, Refl) -> case (typedUsageLen bodyUse, typedUsageBF bodyUse) of
                (SameLenCons _ headUse len, BFCCons _ headBF bf) ->
                    case (uAddZeroR (uScale m headUse), liftAppLowerShift r, eraseShift Zero yes, eraseShift Zero no) of
                        (Refl, Refl, Refl, Refl) ->
                            let newIndex = liftMatchCaseIndex @mq @mp r yes no index grade
                             in Just
                                    ( LiveNeedStep
                                        ( TyLet
                                            gradeKind
                                            kdom
                                            rhs
                                            (TyCaseMatch body (runtimeWk sig Zero g r (InsZ @(ETerm dom)) kr) (tyWk @(ETerm dom) sig Zero g yes InsZ yesType) (tyWk @(ETerm dom) sig Zero g no InsZ noType))
                                            (freshShiftedTy Zero r)
                                            newIndex
                                        )
                                        ( TUOLet
                                            (Is (mMul m q))
                                            grade
                                            rhsUse
                                            (TUOCaseMatch (Is m) bodyUse (multTreeUsage yes') (multTreeUsage no'))
                                            (subUsageScaleBF m m headUse (UMult q) headBF SMRefl binderUse)
                                            (letIndexToTermVarOk grade newIndex)
                                        )
                                        (liftLetScrutBudget m q (supCtxLen (typedUsageLen (multTreeUsage yesTree)) (typedUsageLen (multTreeUsage noTree))) len (typedUsageLen rhsUse) bf (typedUsageBF rhsUse))
                                        NLiftCase
                                    )
        _ -> Nothing

-- | Weaken literal case typing derivations under the observed primitive binder.
weakenLitBranchesTyping ::
    foreach (sig :: Sig) (g :: List Entry) (dom :: Ty) (p :: PrimTy) (r :: Ty) (arms :: List Expr) ->
    LitBranches sig (ETerm (TPrim p) : g) ks arms (shiftTy Zero r) ->
    LitBranches sig (ETerm (TPrim p) : ETerm dom : g) ks (shiftEs (Succ Zero) arms) (shiftTy Zero (shiftTy Zero r))
weakenLitBranchesTyping _ _ _ _ _ [] LBNil = LBNil
weakenLitBranchesTyping sig g dom p r (arm : arms) (LBCons typing rest) =
    case shiftShiftTy @Zero @Zero LEZero r of
        Refl ->
            LBCons
                (tyWk @(ETerm dom) sig (Succ Zero) (ETerm (TPrim p) : g) arm (InsS InsZ) typing)
                (weakenLitBranchesTyping sig g dom p r arms rest)

-- | Float a live let out of a literal case with arbitrary 'MultLitArms'.
preserveNeedLiftCaseLitTree ::
    forall mq mp hr rhs scrut ks da ds.
    foreach (sig :: Sig) (g :: List Entry) (dom :: Ty) (p :: PrimTy) (r :: Ty) (arms :: List Expr) (def :: Expr) (m :: Mult) ->
    HasKind sig g mq (KVal TMultiplicity) ->
    MultOfTy (lenCtx g) mq m ->
    RuntimeType sig g hr r ->
    validKeys p ks :~: True ->
    LitBranches sig (ETerm (TPrim p) : g) ks arms (shiftTy Zero r) ->
    HasType sig (ETerm (TPrim p) : g) def (shiftTy Zero r) ->
    MultLitArms sig g p m ks arms def r da ->
    LiveLet sig g mp dom rhs scrut (TPrim p) ds ->
    Maybe
        ( LiveNeedStep
            sig
            g
            (ECaseLit (ELet mp dom rhs scrut) r ks arms def)
            (ELet (floatedLetGrade mq mp) dom rhs (ECaseLit scrut (shiftTy Zero r) ks (shiftEs (Succ Zero) arms) (shiftE (Succ Zero) def)))
            r
            (addCtx (scaleCtx m ds) da)
        )
preserveNeedLiftCaseLitTree sig g dom p r arms def m km gm kr keys types defType armsTree (LiveLet kmp kdom rhs body (Is q) gq rhsUse bodyUse binderUse index) =
    let uses = multLitArmsUsage armsTree
     in case sameLenR (typedLitAltsUsageLen uses) of
            Is da -> case (eqUsage (shiftUsage (lenCtx g) (UMult m)) (UMult m), checkShiftUsageCtxId (lenCtx g) da) of
                (Just Refl, Just Refl) ->
                    case shiftShiftTy @Zero @Zero LEZero r of
                        Refl ->
                            let arms' = weakenLitBranchesTyping sig g dom p r arms types
                                def' = tyWk @(ETerm dom) sig (Succ Zero) (ETerm (TPrim p) : g) def (InsS InsZ) defType
                                uses' = multLitArmsUsage (weakenMultLitArms @(ETerm dom) sig Zero g (ETerm dom : g) p r arms def InsZ armsTree)
                             in case liftLetProduct km kmp gm gq of
                                    (gradeKind, grade, Refl) -> case (typedUsageLen bodyUse, typedUsageBF bodyUse) of
                                        (SameLenCons _ headUse len, BFCCons _ headBF bf) ->
                                            case (uAddZeroR (uScale m headUse), liftAppLowerShift r, eraseShiftEs (Succ Zero) arms, eraseShift (Succ Zero) def) of
                                                (Refl, Refl, Refl, Refl) ->
                                                    let newIndex = liftLitCaseIndex @mq @mp r arms def index grade
                                                     in Just
                                                            ( LiveNeedStep
                                                                (TyLet gradeKind kdom rhs (TyCaseLit body (runtimeWk sig Zero g r (InsZ @(ETerm dom)) kr) keys arms' def') (freshShiftedTy Zero r) newIndex)
                                                                (TUOLet (Is (mMul m q)) grade rhsUse (TUOCaseLit (Is m) bodyUse uses') (subUsageScaleBF m m headUse (UMult q) headBF SMRefl binderUse) (letIndexToTermVarOk grade newIndex))
                                                                (liftLetScrutBudget m q (typedLitAltsUsageLen uses) len (typedUsageLen rhsUse) bf (typedUsageBF rhsUse))
                                                                NLiftCaseLit
                                                            )
                _ -> Nothing

-- | Float a live let out of the left integer-addition operand for any 'MultAppTree' right operand.
preserveNeedLiftIntAddLeftTree ::
    foreach (sig :: Sig) (g :: List Entry) (dom :: Ty) (b :: Expr) ->
    HasType sig g b (TPrim PInt) ->
    MultAppTree sig g b (TPrim PInt) db ->
    LiveLet sig g mp dom rhs a (TPrim PInt) da ->
    Maybe
        ( LiveNeedStep
            sig
            g
            (EIntAdd w (ELet mp dom rhs a) b)
            (ELet TMultMany dom rhs (EIntAdd w a (shiftE Zero b)))
            (TPrim PInt)
            (addCtx (scaleCtx MMany da) (scaleCtx MMany db))
        )
preserveNeedLiftIntAddLeftTree sig g dom b typing bTree (LiveLet _ kdom rhs body (Is q) _ rhsUse bodyUse _ _) =
    case weakenMultAppTreeZero sig (ETerm dom) g b bTree of
        Just bTree' ->
            let use = multTreeUsage bTree
             in case typedUsageLen bodyUse of
                    SameLenCons _ _ tailLen ->
                        let lenB = scaleCtxLen MMany (typedUsageLen use)
                            lenV = scaleCtxLen MMany tailLen
                            lenA = scaleCtxLen MMany (addCtxLen tailLen (scaleCtxLen q (typedUsageLen rhsUse)))
                         in case addCtxComm (sameLenTrans (sameLenSym lenB) lenV) of
                                Refl -> case addCtxComm (sameLenTrans (sameLenSym lenB) lenA) of
                                    Refl -> case eraseShift Zero b of
                                        Refl -> case typedUsageBF bodyUse of
                                            BFCCons _ _ tailBF ->
                                                Just
                                                    ( finishLiftIntAdd
                                                        kdom
                                                        rhs
                                                        (TyIntAdd body (tyWk @(ETerm dom) sig Zero g b InsZ typing))
                                                        rhsUse
                                                        (TUOIntAdd bodyUse (multTreeUsage bTree'))
                                                        (liftLetBudget MMany q lenB tailLen (typedUsageLen rhsUse) tailBF (typedUsageBF rhsUse))
                                                        NLiftIntAddLeft
                                                    )
        Nothing -> Nothing

-- | Locate a live let in the first unmet primitive constructor slot with arbitrary 'MultAppTree' siblings.
type NeedSlotFloatTree :: Sig -> List Entry -> Ty -> Ty -> Expr -> List Slot -> List Ty -> List RArg -> List Expr -> List Expr -> List Arg -> UsageCtx -> Type
data NeedSlotFloatTree sig g dom mp rhs slots xs kos es fs env bound where
    FloatTreePrimHere ::
        forall {sig} {g} {dom} {mp} {rhs} {xs} {kos} {env} {f} {p} {df} {slots} {da}.
        foreach (es :: List Expr) ->
        LiveLet sig g mp dom rhs f (TPrim p) df ->
        MultSlots sig g slots xs kos es env da ->
        NeedSlotFloatTree sig g dom mp rhs (SPrimField p : slots) xs kos (ELet mp dom rhs f : es) (f : shiftEs Zero es) env (addCtx (scaleCtx MMany df) da)
    FloatTreePastPrim ::
        forall {sig} {g} {dom} {mp} {rhs} {xs} {kos} {env} {slots} {es} {fs} {dr}.
        foreach (l :: PrimLit) ->
        NeedSlotFloatTree sig g dom mp rhs slots xs kos es fs env dr ->
        NeedSlotFloatTree sig g dom mp rhs (SPrimField (litType l) : slots) xs kos (ELit l : es) (ELit l : fs) env (addCtx (scaleCtx MMany (zeroCtx g)) dr)
    FloatTreePastField ::
        forall {sig} {g} {dom} {mp} {rhs} {xs} {kos} {env} {m} {fieldMp} {fieldTy} {de} {slots} {es} {fs} {dr}.
        foreach (e :: Expr) ->
        Is m ->
        MultOfTy (lenCtx g) (substParamsD Zero env fieldMp) m ->
        MultAppTree sig g e (substParamsD Zero env fieldTy) de ->
        NeedSlotFloatTree sig g dom mp rhs slots xs kos es fs (ArgTy (reflect e) : env) dr ->
        NeedSlotFloatTree sig g dom mp rhs (SField fieldMp fieldTy : slots) xs kos (e : es) (shiftE Zero e : fs) env (addCtx (scaleCtx m de) dr)
    FloatTreePastEx ::
        forall {sig} {g} {dom} {mp} {rhs} {kos} {es} {fs} {env} {dr} {slots} {xs} {k}.
        foreach (x :: Ty) ->
        NeedSlotFloatTree sig g dom mp rhs slots xs kos es fs (ArgTy x : env) dr ->
        NeedSlotFloatTree sig g dom mp rhs (SEx k : slots) (x : xs) kos es fs env dr
    FloatTreePastEq ::
        forall {sig} {g} {dom} {mp} {rhs} {xs} {es} {fs} {env} {dr} {slots} {kos} {k1} {k2} {l} {r}.
        foreach (co :: Co) ->
        NeedSlotFloatTree sig g dom mp rhs slots xs kos es fs (ArgCo co : env) dr ->
        NeedSlotFloatTree sig g dom mp rhs (SEq k1 k2 (MkEqn l r) : slots) xs (RANom co : kos) es fs env dr
    FloatTreePastEqR ::
        NeedSlotFloatTree sig g dom mp rhs slots xs kos es fs env dr ->
        NeedSlotFloatTree sig g dom mp rhs (SEqR (MkEqn l r) : slots) xs (RARep co : kos) es fs env dr
    FloatTreePastSizeOrd ::
        NeedSlotFloatTree sig g dom mp rhs slots xs kos es fs env dr ->
        NeedSlotFloatTree sig g dom mp rhs (SSizeOrd rel s l r : slots) xs (RASizeOrd ev : kos) es fs env dr

-- | Extracted RHS, weakened slots, and budget bound for 'preserveNeedLiftConFieldTree'.
type NeedSlotFloatTreeResult :: Sig -> List Entry -> Ty -> Expr -> List Slot -> List Ty -> List RArg -> List Expr -> List Expr -> List Arg -> UsageCtx -> Type
data NeedSlotFloatTreeResult sig g dom rhs slots xs kos es fs env bound where
    SlotFloatTreeResult ::
        HasKind sig g dom KType ->
        HasType sig g rhs dom ->
        TypedUsageOk sig g rhs dom dr ->
        SlotsOk sig (ETerm dom : g) slots (shiftTys Zero xs) (shiftRArgs Zero kos) fs (shiftArgs Zero env) ->
        TypedSlotsUsageOk sig (ETerm dom : g) slots (shiftTys Zero xs) (shiftRArgs Zero kos) fs (shiftArgs Zero env) (d0 : df) ->
        SubCtx (addCtx df (scaleCtx MMany dr)) bound ->
        LiftField (slotOrder slots) (eraseTerms es) (eraseTerm rhs) (eraseTerms fs) ->
        NeedSlotFloatTreeResult sig g dom rhs slots xs kos es fs env bound

-- | Traverse the constructor slots, weakening every sibling 'MultAppTree' under the lifted let.
slotFloatTreeTarget ::
    foreach (sig :: Sig) (g :: List Entry) (dom :: Ty) (slots :: List Slot) (env :: List Arg) (xs :: List Ty) (kos :: List RArg) ->
    NeedSlotFloatTree sig g dom mp rhs slots xs kos es fs env bound ->
    SlotsOk sig (ETerm dom : g) slots (shiftTys Zero xs) (shiftRArgs Zero kos) (shiftEs Zero es) (shiftArgs Zero env) ->
    Maybe (NeedSlotFloatTreeResult sig g dom rhs slots xs kos es fs env bound)
slotFloatTreeTarget _ _ _ [] _ _ _ step _ = case step of {}
slotFloatTreeTarget sig g dom (SPrimField _ : slots) env xs kos (FloatTreePrimHere es (LiveLet _ kdom rhs body (Is q) _ rhsUse bodyUse _ _) restSlots) (SlotsPrim _ weakened) =
    let uses = multSlotsUsage restSlots
     in case sameLenR (typedSlotsUsageLen uses) of
            Is da -> case checkShiftUsageCtxId (lenCtx g) da of
                Just Refl -> case (typedUsageLen bodyUse, typedUsageBF bodyUse, eraseShiftEs Zero es) of
                    (SameLenCons _ _ tailLen, BFCCons _ _ tailBF, Refl) ->
                        let rest' = multSlotsUsage (weakenMultSlots @(ETerm dom) sig Zero g (ETerm dom : g) slots xs kos es env InsZ restSlots)
                         in Just
                                ( SlotFloatTreeResult
                                    kdom
                                    rhs
                                    rhsUse
                                    (SlotsPrim body weakened)
                                    (TSUPrim bodyUse rest')
                                    (liftLetScrutBudget MMany q (typedSlotsUsageLen uses) tailLen (typedUsageLen rhsUse) tailBF (typedUsageBF rhsUse))
                                    LFHere
                                )
                Nothing -> Nothing
slotFloatTreeTarget sig g dom (SPrimField _ : slots) env xs kos (FloatTreePastPrim _ step) (SlotsPrim _ weakened) =
    case slotFloatTreeTarget sig g dom slots env xs kos step weakened of
        Just (SlotFloatTreeResult kind rhs rhsUse types uses bound lf) -> case typedSlotsUsageLen uses of
            SameLenCons _ _ tailLen ->
                Just
                    ( SlotFloatTreeResult
                        kind
                        rhs
                        rhsUse
                        (SlotsPrim TyLit types)
                        (TSUPrim (TUOLit (Is (ETerm dom : g))) uses)
                        (prependFloatBudget (scaleCtxLen MMany (zeroCtxLen g)) tailLen (typedUsageLen rhsUse) bound)
                        (LFAfterPrim lf)
                    )
        Nothing -> Nothing
slotFloatTreeTarget sig g dom (SField fieldMp fieldTy : slots) env xs kos (FloatTreePastField e (Is m) grade eTree step) (SlotsField kf typing weakened) =
    case weakenMultAppTreeZero sig (ETerm dom) g e eTree of
        Just eTree' ->
            case (shiftParamsDTy Zero Zero env fieldMp, shiftParamsDTy Zero Zero env fieldTy, shiftReflect Zero e, eraseShift Zero e) of
                (Refl, Refl, Refl, Refl) ->
                    case slotFloatTreeTarget sig g dom slots (ArgTy (reflect e) : env) xs kos step weakened of
                        Just (SlotFloatTreeResult kind rhs rhsUse types uses bound lf) -> case typedSlotsUsageLen uses of
                            SameLenCons _ _ tailLen ->
                                Just
                                    ( SlotFloatTreeResult
                                        kind
                                        rhs
                                        rhsUse
                                        (SlotsField kf typing types)
                                        (TSUField (Is m) (weakenGrade grade) (multTreeUsage eTree') uses)
                                        (prependFloatBudget (scaleCtxLen m (typedUsageLen (multTreeUsage eTree))) tailLen (typedUsageLen rhsUse) bound)
                                        (LFAfterLazy LazyTm lf)
                                    )
                        Nothing -> Nothing
        Nothing -> Nothing
slotFloatTreeTarget sig g dom (SEx k : slots) env (_ : xs) kos (FloatTreePastEx x step) (SlotsEx typing weakened) =
    case slotFloatTreeTarget sig g dom slots (ArgTy x : env) xs kos step weakened of
        Just (SlotFloatTreeResult kind rhs rhsUse types uses bound lf) -> case k of
            KTy KClassSort h -> case isLiftedTypeHead h of
                True -> Just (SlotFloatTreeResult kind rhs rhsUse (SlotsEx typing types) (TSUEx uses) bound (LFAfterErased EraseTy lf))
                False -> Just (SlotFloatTreeResult kind rhs rhsUse (SlotsEx typing types) (TSUEx uses) bound (LFAfterErased EraseTyArr lf))
            KTy (KClassVal _) _ -> Just (SlotFloatTreeResult kind rhs rhsUse (SlotsEx typing types) (TSUEx uses) bound (LFAfterErased EraseTyK lf))
            KFun _ _ _ -> Just (SlotFloatTreeResult kind rhs rhsUse (SlotsEx typing types) (TSUEx uses) bound (LFAfterErased EraseTyArr lf))
            KCoFun _ _ _ -> Just (SlotFloatTreeResult kind rhs rhsUse (SlotsEx typing types) (TSUEx uses) bound (LFAfterErased EraseTyArr lf))
        Nothing -> Nothing
slotFloatTreeTarget sig g dom (SEq _ _ _ : slots) env xs (_ : kos) (FloatTreePastEq co step) (SlotsEq typing weakened) =
    case slotFloatTreeTarget sig g dom slots (ArgCo co : env) xs kos step weakened of
        Just (SlotFloatTreeResult kind rhs rhsUse types uses bound lf) ->
            Just (SlotFloatTreeResult kind rhs rhsUse (SlotsEq typing types) (TSUEq uses) bound (LFAfterErased EraseCo lf))
        Nothing -> Nothing
slotFloatTreeTarget sig g dom (SEqR _ : slots) env xs (_ : kos) (FloatTreePastEqR step) (SlotsEqR typing weakened) =
    case slotFloatTreeTarget sig g dom slots env xs kos step weakened of
        Just (SlotFloatTreeResult kind rhs rhsUse types uses bound lf) ->
            Just (SlotFloatTreeResult kind rhs rhsUse (SlotsEqR typing types) (TSUEqR uses) bound (LFAfterErased EraseCo lf))
        Nothing -> Nothing
slotFloatTreeTarget sig g dom (SSizeOrd _ _ _ _ : slots) env xs (_ : kos) (FloatTreePastSizeOrd step) (SlotsSizeOrd typing weakened) =
    case slotFloatTreeTarget sig g dom slots env xs kos step weakened of
        Just (SlotFloatTreeResult kind rhs rhsUse types uses bound lf) ->
            Just (SlotFloatTreeResult kind rhs rhsUse (SlotsSizeOrd typing types) (TSUSizeOrd uses) bound (LFAfterErased EraseCo lf))
        Nothing -> Nothing

-- | Float the first demanded primitive let through an ordinary constructor with arbitrary sibling trees.
preserveNeedLiftConFieldTree ::
    foreach (sig :: Sig) (g :: List Entry) (dom :: Ty) (d :: Nat) (i :: Nat) (slots :: List Slot) (ts :: List Ty) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    LookupAlg sig d ks cs ->
    Lookup cs i (MkCon slots) ->
    KArgs sig g ts ks [] ->
    SlotsOk sig g slots xs kos es (tyArgs (revTys ts)) ->
    NeedSlotFloatTree sig g dom mp rhs slots xs kos es fs (tyArgs (revTys ts)) bound ->
    Maybe
        ( LiveNeedStep
            sig
            g
            (ECon d i ts (slotOrder slots) xs kos es)
            (ELet TMultMany dom rhs (ECon d i (shiftTys Zero ts) (slotOrder slots) (shiftTys Zero xs) (shiftRArgs Zero kos) fs))
            (tConApp d ts)
            bound
        )
preserveNeedLiftConFieldTree sig g dom d i slots ts xs kos es alg con args types step =
    let weakenedConstructor ::
            HasType sig (ETerm dom : g) (ECon d i (shiftTys Zero ts) (slotOrder slots) (shiftTys Zero xs) (shiftRArgs Zero kos) (shiftEs Zero es)) (shiftTy Zero (tConApp d ts))
        weakenedConstructor = tyWk @(ETerm dom) sig Zero g (ECon d i ts (slotOrder slots) xs kos es) InsZ (TyCon alg con args types)
     in case weakenedConstructor of
            TyCon alg' con' args' weakened -> case lookupAlgUnique alg alg' of
                AlgEq Refl Refl -> case lookupUnique con con' of
                    Refl -> case (shiftRevTys Zero ts, shiftTyArgs Zero (revTys ts), shiftApplyTyArgs Zero (TCon d) ts, liftAppLowerShift (tConApp d ts)) of
                        (Refl, Refl, Refl, Refl) -> case slotFloatTreeTarget sig g dom slots (tyArgs (revTys ts)) xs kos step weakened of
                            Just (SlotFloatTreeResult kind rhs rhsUse types' uses bound lf) -> case typedSlotsUsageLen uses of
                                SameLenCons _ headUse _ ->
                                    Just
                                        ( LiveNeedStep
                                            (TyLet KMultMany kind rhs (TyCon alg' con' args' types') (freshShiftedTy Zero (tConApp d ts)) LetIndexMany)
                                            (TUOLet (Is MMany) MOMany rhsUse (TUOCon alg' con' uses) (subUsageMany headUse) (letIndexToTermVarOk MOMany LetIndexMany))
                                            bound
                                            (NLiftConField lf)
                                        )
                            Nothing -> Nothing

-- | Open a Solo value by sharing its arm in a One let for any 'MultAppTree' payload.
preserveNeedCaseSoloValueTree ::
    forall hr df da arm.
    foreach (sig :: Sig) (g :: List Entry) (q :: Ty) (m :: Mult) (a :: Ty) (r :: Ty) (field :: Expr) ->
    SoloArmMult q ->
    MultOfTy (lenCtx g) q m ->
    HasKind sig g a KType ->
    RuntimeType sig g hr r ->
    HasType sig g field a ->
    MultAppTree sig g field a df ->
    HasType sig g arm (TArr ModeP unmatchableTy q TypeHeadLifted hr a r) ->
    TypedUsageOk sig g arm (TArr ModeP unmatchableTy q TypeHeadLifted hr a r) da ->
    Maybe
        ( LiveNeedStep
            sig
            g
            (ECaseSolo (ESolo field) arm)
            (ELet TMultOne (TArr ModeP unmatchableTy q TypeHeadLifted hr a r) arm (EApp (EVar Zero) (shiftE Zero field)))
            r
            (addCtx da (scaleCtx m df))
        )
preserveNeedCaseSoloValueTree sig g q m a r field solo grade fieldKind (RuntimeType krRep krTy) fieldType fieldTree armType armUse =
    case kindOfD sig g r krTy of
        Is (KTy KClassSort hr) ->
            case Is (TArr ModeP unmatchableTy q (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) hr a r) of
                Is arrow -> case weakenMultAppTreeZero sig (ETerm arrow) g field fieldTree of
                    Just fieldTree' ->
                        let lenA = typedUsageLen armUse
                            lenF = scaleCtxLen m (typedUsageLen (multTreeUsage fieldTree))
                            index = LetIndexFresh (TUApp TUVar (freshToTypeUnusedE (freshShiftedE Zero field)))
                         in case uScaleZeroEq m of
                                Refl -> case addCtxZeroL lenF of
                                    Refl -> case scaleOneBudget lenA of
                                        Refl -> case addCtxComm (sameLenTrans (sameLenSym lenA) lenF) of
                                            Refl -> case liftAppLowerShift r of
                                                Refl -> case eraseShift Zero field of
                                                    Refl -> case sameLenR (addCtxLen lenA lenF) of
                                                        Is budget ->
                                                            Just
                                                                ( LiveNeedStep
                                                                    ( TyLet
                                                                        KMultOne
                                                                        (KArr (KTm TyMatch (liftedResult KMatchability) Refl) (soloArmGradeKind solo) (KRepBoxed KLevVal) krRep fieldKind krTy)
                                                                        armType
                                                                        (TyApp (TyVar EHere) (tyWk @(ETerm arrow) sig Zero g field InsZ fieldType))
                                                                        (freshShiftedTy Zero r)
                                                                        index
                                                                    )
                                                                    ( TUOLet
                                                                        (Is MOne)
                                                                        MOOne
                                                                        armUse
                                                                        ( TUOApp
                                                                            (Is m)
                                                                            (weakenGrade grade)
                                                                            (TUOVar (Is (ETerm arrow : g)) (Is Zero) EHere)
                                                                            (multTreeUsage fieldTree')
                                                                        )
                                                                        (SUMult SMRefl)
                                                                        (letIndexToTermVarOk MOOne index)
                                                                    )
                                                                    (subCtxRefl budget)
                                                                    NBeta
                                                                )
                    Nothing -> Nothing

{- | Force the RHS of a live let at any ready 'LetBodySpine' demand position.
This covers applications, integer addition operands, all four erased
applications, ordinary, retained, matchability, literal, and Solo case
scrutinees, nested let bodies, and nested demanded let RHSs.
-}
preserveNeedBodyForce ::
    forall a delta.
    foreach (sig :: Sig) (g :: List Entry) (mp :: Ty) (dom :: Ty) (rhs :: Expr) (rhs' :: Expr) (body :: Expr) (q :: NeedCtx) ->
    LetBodySpine Zero body q ->
    NeedCtxReady q ->
    HasType sig g (ELet mp dom rhs body) a ->
    TypedUsageOk sig g (ELet mp dom rhs body) a delta ->
    (forall d. TypedUsageOk sig g rhs dom d -> LiveNeedStep sig g rhs rhs' dom d) ->
    LiveNeedStep sig g (ELet mp dom rhs body) (ELet mp dom rhs' body) a delta
preserveNeedBodyForce
    _
    _
    _
    _
    _
    _
    body
    q
    spine
    ready
    (TyLet kmp kdom _ typedBody fresh index)
    (TUOLet (Is p) grade rhsUse bodyUse binderUse checkedIndex)
    rhsStep =
        case (letBodySpineErases Zero body q spine, typedUsageLen bodyUse, rhsStep rhsUse) of
            (Refl, SameLenCons _ _ lenB, LiveNeedStep targetTyping targetUse sub step) ->
                case sameLenR lenB of
                    Is db ->
                        LiveNeedStep
                            (TyLet kmp kdom targetTyping typedBody fresh index)
                            (TUOLet (Is p) grade targetUse bodyUse binderUse checkedIndex)
                            (subCtxAdd (subCtxRefl db) (subCtxScaleBF p p (typedUsageBF targetUse) SMRefl sub))
                            (NForce (Is q) ready step)

-- ---------------------------------------------------------------------------
-- 5. Generalized shallow call-by-need dereference (One and Many)
-- ---------------------------------------------------------------------------

{- | Depth-zero typed demand focus locating @EVar Zero@ through ordinary or
retained applications, all four erased applications, ordinary, matchability,
literal, and Solo case scrutinees, and integer addition operands.
-}
type NeedShallowFocus :: Expr -> NeedCtx -> Type
data NeedShallowFocus body q where
    FocusVar :: NeedShallowFocus (EVar Zero) NCHole
    FocusApp :: NeedShallowFocus f q -> NeedShallowFocus (EApp f arg) (NCApp q (eraseTerm arg))
    FocusTApp :: NeedShallowFocus f q -> NeedShallowFocus (ETApp f t) (NCUnbox q)
    FocusCoApp :: NeedShallowFocus f q -> NeedShallowFocus (ECoApp f co) (NCCoApp q)
    FocusCoAppR :: NeedShallowFocus f q -> NeedShallowFocus (ECoAppR f co) (NCCoApp q)
    FocusSizeOrdApp :: NeedShallowFocus f q -> NeedShallowFocus (ESizeOrdApp f ev) (NCCoApp q)
    FocusCase :: NeedShallowFocus scrut q -> NeedShallowFocus (ECase m scrut r alts) (NCCase q (eraseTerms alts))
    FocusCaseMatch :: NeedShallowFocus scrut q -> NeedShallowFocus (ECaseMatch scrut r yes no) (NCCase q [eraseTerm yes, eraseTerm no])
    FocusCaseLit :: NeedShallowFocus scrut q -> NeedShallowFocus (ECaseLit scrut r ks arms def) (NCCaseLit q ks (eraseTerms arms) (eraseTerm def))
    FocusCaseSolo :: NeedShallowFocus scrut q -> NeedShallowFocus (ECaseSolo scrut arm) (NCApp q (eraseTerm arm))
    FocusIntAddLeft :: NeedShallowFocus a q -> NeedShallowFocus (EIntAdd w a b) (NCIntAddLeft w q (eraseTerm b))
    FocusIntAddRight :: NeedShallowFocus b q -> NeedShallowFocus (EIntAdd w (ELit (LInt n)) b) (NCIntAddRight w n q)

-- | Replace the focused head variable guided by the demand context @q@.
replaceFocusHead :: NeedCtx -> Expr -> Expr -> Expr
replaceFocusHead NCHole _ value = value
replaceFocusHead (NCApp q _) (EApp f a) value = EApp (replaceFocusHead q f value) a
replaceFocusHead (NCApp q _) (ECaseSolo s arm) value = ECaseSolo (replaceFocusHead q s value) arm
replaceFocusHead (NCUnbox q) (ETApp f t) value = ETApp (replaceFocusHead q f value) t
replaceFocusHead (NCCoApp q) (ECoApp f co) value = ECoApp (replaceFocusHead q f value) co
replaceFocusHead (NCCoApp q) (ECoAppR f co) value = ECoAppR (replaceFocusHead q f value) co
replaceFocusHead (NCCoApp q) (ESizeOrdApp f ev) value = ESizeOrdApp (replaceFocusHead q f value) ev
replaceFocusHead (NCCase q _) (ECase m s r alts) value = ECase m (replaceFocusHead q s value) r alts
replaceFocusHead (NCCase q _) (ECaseMatch s r yes no) value = ECaseMatch (replaceFocusHead q s value) r yes no
replaceFocusHead (NCCaseLit q _ _ _) (ECaseLit s r ks arms def) value = ECaseLit (replaceFocusHead q s value) r ks arms def
replaceFocusHead (NCIntAddLeft _ q _) (EIntAdd w a b) value = EIntAdd w (replaceFocusHead q a value) b
replaceFocusHead (NCIntAddRight _ _ q) (EIntAdd w a b) value = EIntAdd w a (replaceFocusHead q b value)
replaceFocusHead _ _ value = value

-- | Shallow demand contexts have depth zero and align source and replaced erasures.
focusErases ::
    foreach (q :: NeedCtx) (body :: Expr) (value :: Expr) ->
    NeedShallowFocus body q ->
    Tuple3
        (ctxDepth q :~: Zero)
        (eraseTerm body :~: fillNeedCtx q (RVar Zero))
        (eraseTerm (replaceFocusHead q body value) :~: fillNeedCtx q (eraseTerm value))
focusErases NCHole (EVar Zero) _ FocusVar = (Refl, Refl, Refl)
focusErases (NCApp q _) (EApp f _) value (FocusApp inner) = case focusErases q f value inner of (Refl, Refl, Refl) -> (Refl, Refl, Refl)
focusErases (NCUnbox q) (ETApp f _) value (FocusTApp inner) = case focusErases q f value inner of (Refl, Refl, Refl) -> (Refl, Refl, Refl)
focusErases (NCCoApp q) (ECoApp f _) value (FocusCoApp inner) = case focusErases q f value inner of (Refl, Refl, Refl) -> (Refl, Refl, Refl)
focusErases (NCCoApp q) (ECoAppR f _) value (FocusCoAppR inner) = case focusErases q f value inner of (Refl, Refl, Refl) -> (Refl, Refl, Refl)
focusErases (NCCoApp q) (ESizeOrdApp f _) value (FocusSizeOrdApp inner) = case focusErases q f value inner of (Refl, Refl, Refl) -> (Refl, Refl, Refl)
focusErases (NCCase q _) (ECase _ s _ _) value (FocusCase inner) = case focusErases q s value inner of (Refl, Refl, Refl) -> (Refl, Refl, Refl)
focusErases (NCCase q _) (ECaseMatch s _ _ _) value (FocusCaseMatch inner) = case focusErases q s value inner of (Refl, Refl, Refl) -> (Refl, Refl, Refl)
focusErases (NCCaseLit q _ _ _) (ECaseLit s _ _ _ _) value (FocusCaseLit inner) = case focusErases q s value inner of (Refl, Refl, Refl) -> (Refl, Refl, Refl)
focusErases (NCApp q _) (ECaseSolo s _) value (FocusCaseSolo inner) = case focusErases q s value inner of (Refl, Refl, Refl) -> (Refl, Refl, Refl)
focusErases (NCIntAddLeft _ q _) (EIntAdd _ a _) value (FocusIntAddLeft inner) = case focusErases q a value inner of (Refl, Refl, Refl) -> (Refl, Refl, Refl)
focusErases (NCIntAddRight _ _ q) (EIntAdd _ (ELit (LInt _)) b) value (FocusIntAddRight inner) = case focusErases q b value inner of (Refl, Refl, Refl) -> (Refl, Refl, Refl)

-- | Replacing the focused variable preserves 'HasType' without altering siblings.
replaceFocusTyping ::
    foreach (q :: NeedCtx) (body :: Expr) (value :: Expr) ->
    NeedShallowFocus body q ->
    HasType sig (ETerm dom : g) body r ->
    HasType sig (ETerm dom : g) value (shiftTy Zero dom) ->
    HasType sig (ETerm dom : g) (replaceFocusHead q body value) r
replaceFocusTyping NCHole (EVar Zero) _ FocusVar (TyVar EHere) valTy = valTy
replaceFocusTyping NCHole (EVar Zero) _ FocusVar (TyVarR l) _ = case l of {}
replaceFocusTyping NCHole (EVar Zero) _ FocusVar (TyVarTR l) _ = case l of {}
replaceFocusTyping (NCApp q _) (EApp f _) value (FocusApp inner) (TyApp fnTy argTy) valTy =
    TyApp (replaceFocusTyping q f value inner fnTy valTy) argTy
replaceFocusTyping (NCApp q _) (EApp f _) value (FocusApp inner) (TyAppR fnTy argTy) valTy =
    TyAppR (replaceFocusTyping q f value inner fnTy valTy) argTy
replaceFocusTyping (NCUnbox q) (ETApp f _) value (FocusTApp inner) (TyTApp fnTy k) valTy =
    TyTApp (replaceFocusTyping q f value inner fnTy valTy) k
replaceFocusTyping (NCCoApp q) (ECoApp f _) value (FocusCoApp inner) (TyCoApp fnTy c) valTy =
    TyCoApp (replaceFocusTyping q f value inner fnTy valTy) c
replaceFocusTyping (NCCoApp q) (ECoAppR f _) value (FocusCoAppR inner) (TyCoAppR fnTy c) valTy =
    TyCoAppR (replaceFocusTyping q f value inner fnTy valTy) c
replaceFocusTyping (NCCoApp q) (ESizeOrdApp f _) value (FocusSizeOrdApp inner) (TySizeOrdApp fnTy ev) valTy =
    TySizeOrdApp (replaceFocusTyping q f value inner fnTy valTy) ev
replaceFocusTyping (NCCase q _) (ECase _ s _ _) value (FocusCase inner) (TyCase kq sTy decl args kr alts) valTy =
    TyCase kq (replaceFocusTyping q s value inner sTy valTy) decl args kr alts
replaceFocusTyping (NCCase q _) (ECaseMatch s _ _ _) value (FocusCaseMatch inner) (TyCaseMatch sTy kr yes no) valTy =
    TyCaseMatch (replaceFocusTyping q s value inner sTy valTy) kr yes no
replaceFocusTyping (NCCaseLit q _ _ _) (ECaseLit s _ _ _ _) value (FocusCaseLit inner) (TyCaseLit sTy kr keys arms def) valTy =
    TyCaseLit (replaceFocusTyping q s value inner sTy valTy) kr keys arms def
replaceFocusTyping (NCApp q _) (ECaseSolo s _) value (FocusCaseSolo inner) (TyCaseSolo solo sTy arm kr) valTy =
    TyCaseSolo solo (replaceFocusTyping q s value inner sTy valTy) arm kr
replaceFocusTyping (NCIntAddLeft _ q _) (EIntAdd _ a _) value (FocusIntAddLeft inner) (TyIntAdd aTy bTy) valTy =
    TyIntAdd (replaceFocusTyping q a value inner aTy valTy) bTy
replaceFocusTyping (NCIntAddRight _ _ q) (EIntAdd _ (ELit (LInt _)) b) value (FocusIntAddRight inner) (TyIntAdd aTy bTy) valTy =
    TyIntAdd aTy (replaceFocusTyping q b value inner bTy valTy)

-- | Replacing the focused variable preserves 'TypeUnusedE Zero' for a fresh shifted value.
replaceFocusIndex ::
    foreach (q :: NeedCtx) (body :: Expr) (value :: Expr) ->
    NeedShallowFocus body q ->
    TypeUnusedE Zero body ->
    TypeUnusedE Zero value ->
    TypeUnusedE Zero (replaceFocusHead q body value)
replaceFocusIndex NCHole (EVar Zero) _ FocusVar _ valIdx = valIdx
replaceFocusIndex (NCApp q _) (EApp f _) value (FocusApp inner) (TUApp fIdx aIdx) valIdx =
    TUApp (replaceFocusIndex q f value inner fIdx valIdx) aIdx
replaceFocusIndex (NCUnbox q) (ETApp f _) value (FocusTApp inner) (TUTApp fIdx tIdx) valIdx =
    TUTApp (replaceFocusIndex q f value inner fIdx valIdx) tIdx
replaceFocusIndex (NCCoApp q) (ECoApp f _) value (FocusCoApp inner) (TUCoApp fIdx cIdx) valIdx =
    TUCoApp (replaceFocusIndex q f value inner fIdx valIdx) cIdx
replaceFocusIndex (NCCoApp q) (ECoAppR f _) value (FocusCoAppR inner) (TUCoAppR fIdx cIdx) valIdx =
    TUCoAppR (replaceFocusIndex q f value inner fIdx valIdx) cIdx
replaceFocusIndex (NCCoApp q) (ESizeOrdApp f _) value (FocusSizeOrdApp inner) (TUSizeOrdApp fIdx evIdx) valIdx =
    TUSizeOrdApp (replaceFocusIndex q f value inner fIdx valIdx) evIdx
replaceFocusIndex (NCCase q _) (ECase _ s _ _) value (FocusCase inner) (TUCase qIdx sIdx rIdx altsIdx) valIdx =
    TUCase qIdx (replaceFocusIndex q s value inner sIdx valIdx) rIdx altsIdx
replaceFocusIndex (NCCase q _) (ECaseMatch s _ _ _) value (FocusCaseMatch inner) (TUCaseMatch sIdx rIdx yIdx nIdx) valIdx =
    TUCaseMatch (replaceFocusIndex q s value inner sIdx valIdx) rIdx yIdx nIdx
replaceFocusIndex (NCCaseLit q _ _ _) (ECaseLit s _ _ _ _) value (FocusCaseLit inner) (TUCaseLit sIdx rIdx aIdx dIdx) valIdx =
    TUCaseLit (replaceFocusIndex q s value inner sIdx valIdx) rIdx aIdx dIdx
replaceFocusIndex (NCApp q _) (ECaseSolo s _) value (FocusCaseSolo inner) (TUCaseSolo sIdx aIdx) valIdx =
    TUCaseSolo (replaceFocusIndex q s value inner sIdx valIdx) aIdx
replaceFocusIndex (NCIntAddLeft _ q _) (EIntAdd _ a _) value (FocusIntAddLeft inner) (TUIntAdd aIdx bIdx) valIdx =
    TUIntAdd (replaceFocusIndex q a value inner aIdx valIdx) bIdx
replaceFocusIndex (NCIntAddRight _ _ q) (EIntAdd _ (ELit (LInt _)) b) value (FocusIntAddRight inner) (TUIntAdd aIdx bIdx) valIdx =
    TUIntAdd aIdx (replaceFocusIndex q b value inner bIdx valIdx)

-- | Scaling distributes over a head sum whose right summand is bottom-free.
uScaleAddLeftBF ::
    foreach (m :: Mult) (k :: Mult) (u :: Usage) ->
    BotFree u ->
    uScale m (uAdd (UMult k) u) :~: uAdd (UMult (mMul m k)) (uScale m u)
uScaleAddLeftBF MOne _ _ BFZero = Refl
uScaleAddLeftBF MMany _ _ BFZero = Refl
uScaleAddLeftBF (MVar _) _ _ BFZero = Refl
uScaleAddLeftBF (MMul _ _) _ _ BFZero = Refl
uScaleAddLeftBF MOne _ _ (BFMult _) = Refl
uScaleAddLeftBF MMany _ _ (BFMult _) = Refl
uScaleAddLeftBF (MVar _) _ _ (BFMult _) = Refl
uScaleAddLeftBF (MMul _ _) _ _ (BFMult _) = Refl

-- | Scaling a multiplicity usage equals multiplying the two grades.
uScaleMultEq :: foreach (p :: Mult) (q :: Mult) -> uScale p (UMult q) :~: UMult (mMul p q)
uScaleMultEq MOne _ = Refl
uScaleMultEq MMany _ = Refl
uScaleMultEq (MVar _) _ = Refl
uScaleMultEq (MMul _ _) _ = Refl

-- | Nested context scaling is bounded by the product scaling on a bottom-free context.
subCtxScaleMultAssocBF ::
    foreach (m :: Mult) (k :: Mult) (d :: UsageCtx) ->
    BotFreeCtx d ->
    SubCtx (scaleCtx m (scaleCtx k d)) (scaleCtx (mMul m k) d)
subCtxScaleMultAssocBF m k d bf =
    case (scaleUCtxMultEq m (scaleCtx k d), scaleUCtxMultEq k d, scaleUCtxMultEq (mMul m k) d, uScaleMultEq m k) of
        (Refl, Refl, Refl, Refl) -> subCtxScaleUScaleAssocBF (UMult m) (UMult k) (BFMult m) (BFMult k) bf

-- | Adding two Many-scaled copies of a bottom-free context stays within one copy.
subCtxAddManySelfBF ::
    foreach (d :: UsageCtx) ->
    BotFreeCtx d ->
    SubCtx (addCtx (scaleCtx MMany d) (scaleCtx MMany d)) (scaleCtx MMany d)
subCtxAddManySelfBF [] BFCNil = SCNil
subCtxAddManySelfBF (u : us) (BFCCons _ bu rest) =
    SCCons
        (uAdd (uScale MMany u) (uScale MMany u))
        (uScale MMany u)
        (case bu of BFZero -> SUZero; BFMult _ -> SUMult SMRefl)
        (subCtxAddManySelfBF us rest)

-- | Reassociate and distribute a scaled focus replacement budget.
scaleFocusStep ::
    foreach (m :: Mult) (k :: Mult) (newS :: Usage) (headA :: Usage) ->
    BotFree newS ->
    SameLen g dS' ->
    SameLen g dbS ->
    SameLen g dbA ->
    SameLen g dv ->
    BotFreeCtx dS' ->
    BotFreeCtx dbS ->
    BotFreeCtx dv ->
    SubCtx dS' (addCtx dbS (scaleCtx k dv)) ->
    Tuple2
        (uAdd (uScale m (uAdd (UMult k) newS)) headA :~: uAdd (UMult (mMul m k)) (uAdd (uScale m newS) headA))
        (SubCtx (addCtx (scaleCtx m dS') dbA) (addCtx (addCtx (scaleCtx m dbS) dbA) (scaleCtx (mMul m k) dv)))
scaleFocusStep m k newS headA bfNew lenS' lenBS lenBA lenV bfS' bfBS bfV boundS =
    case (sameLenR lenBS, sameLenR lenBA, sameLenR lenV) of
        (Is dbS, Is dbA, Is dv) ->
            let lenMS = scaleCtxLen m lenBS
                lenKV = scaleCtxLen k lenV
                lenMKV = scaleCtxLen (mMul m k) lenV
                step1 = subCtxScaleBF m m bfS' SMRefl boundS
                step2 = subCtxScaleAddDistBF m (sameLenTrans (sameLenSym lenBS) lenKV) bfBS (scaleCtxBF k bfV)
                step3 = subCtxScaleMultAssocBF m k dv bfV
                scaledBound = subCtxTrans step1 (subCtxTrans step2 (subCtxAdd (subCtxRefl (scaleCtx m dbS)) step3))
             in case (uScaleAddLeftBF m k newS bfNew, uAddAssoc (UMult (mMul m k)) (uScale m newS) headA) of
                    (Refl, Refl) ->
                        case addCtxAssoc (sameLenTrans (sameLenSym lenMS) lenMKV) (sameLenTrans (sameLenSym lenMKV) lenBA) of
                            Refl -> case addCtxAssoc (sameLenTrans (sameLenSym lenMS) lenBA) (sameLenTrans (sameLenSym lenBA) lenMKV) of
                                Refl -> case addCtxComm (sameLenTrans (sameLenSym lenMKV) lenBA) of
                                    Refl -> (Refl, subCtxAdd scaledBound (subCtxRefl dbA))

-- | Result of replacing the focused variable in a 'TypedUsageOk' derivation.
type FocusUsageReplacement :: Sig -> List Entry -> Expr -> Ty -> Usage -> UsageCtx -> UsageCtx -> Type
data FocusUsageReplacement sig g body r old db dv where
    FocusUsageReplacement ::
        forall {sig} {g} {body} {r} {old} {db} {dv}.
        foreach (k :: Mult) (new :: Usage) (d' :: UsageCtx) ->
        TypedUsageOk sig g body r (new : d') ->
        old :~: uAdd (UMult k) new ->
        SubCtx d' (addCtx db (scaleCtx k dv)) ->
        FocusUsageReplacement sig g body r old db dv

-- | Swap the two tail summands of a replacement budget.
reorderAppFocusBudget ::
    SameLen g dbF ->
    SameLen g dA ->
    SameLen g dK ->
    SubCtx dF' (addCtx dbF dK) ->
    SubCtx (addCtx dF' dA) (addCtx (addCtx dbF dA) dK)
reorderAppFocusBudget lenF lenA lenK boundF =
    case sameLenR lenA of
        Is dA ->
            case addCtxAssoc (sameLenTrans (sameLenSym lenF) lenK) (sameLenTrans (sameLenSym lenK) lenA) of
                Refl -> case addCtxAssoc (sameLenTrans (sameLenSym lenF) lenA) (sameLenTrans (sameLenSym lenA) lenK) of
                    Refl -> case addCtxComm (sameLenTrans (sameLenSym lenK) lenA) of
                        Refl -> subCtxAdd boundF (subCtxRefl dA)

-- | Replace the focused variable in 'TypedUsageOk', tracking its cumulative demand factor @k@.
replaceFocusUsage ::
    forall r u0 db dv.
    foreach (sig :: Sig) (g :: List Entry) (dom :: Ty) (q :: NeedCtx) (body :: Expr) (value :: Expr) ->
    NeedShallowFocus body q ->
    TypedUsageOk sig (ETerm dom : g) body r (u0 : db) ->
    TypedUsageOk sig (ETerm dom : g) value (shiftTy Zero dom) (UZero : dv) ->
    SameLen g dv ->
    BotFreeCtx dv ->
    FocusUsageReplacement sig (ETerm dom : g) (replaceFocusHead q body value) r u0 db dv
replaceFocusUsage _ _ _ NCHole (EVar Zero) _ FocusVar (TUOVar _ _ EHere) valUse lenV _ =
    case (scaleOneBudget lenV, addCtxZeroL lenV, sameLenR lenV) of
        (Refl, Refl, Is dv) -> FocusUsageReplacement MOne UZero dv valUse Refl (subCtxRefl dv)
replaceFocusUsage _ _ _ NCHole (EVar Zero) _ FocusVar (TUOVarR _ _ l) _ _ _ = case l of {}
replaceFocusUsage _ _ _ NCHole (EVar Zero) _ FocusVar (TUOVarTR _ _ l) _ _ _ = case l of {}
replaceFocusUsage sig g dom (NCApp q _) (EApp f _) value (FocusApp inner) (TUOApp (Is p) grade fnUse argUse) valUse lenV bfV =
    case (typedUsageLen fnUse, typedUsageLen argUse) of
        (SameLenCons _ _ lenF, SameLenCons _ headA lenA) ->
            case replaceFocusUsage sig g dom q f value inner fnUse valUse lenV bfV of
                FocusUsageReplacement k newF dF' fnUse' Refl boundF ->
                    case (uAddAssoc (UMult k) newF (uScale p headA), sameLenR (scaleCtxLen p lenA)) of
                        (Refl, Is scaledA) ->
                            FocusUsageReplacement
                                k
                                (uAdd newF (uScale p headA))
                                (addCtx dF' scaledA)
                                (TUOApp (Is p) grade fnUse' argUse)
                                Refl
                                (reorderAppFocusBudget lenF (scaleCtxLen p lenA) (scaleCtxLen k lenV) boundF)
replaceFocusUsage sig g dom (NCApp q _) (EApp f _) value (FocusApp inner) (TUOAppR (Is p) grade fnUse argUse) valUse lenV bfV =
    case (typedUsageLen fnUse, typedUsageLen argUse) of
        (SameLenCons _ _ lenF, SameLenCons _ headA lenA) ->
            case replaceFocusUsage sig g dom q f value inner fnUse valUse lenV bfV of
                FocusUsageReplacement k newF dF' fnUse' Refl boundF ->
                    case (uAddAssoc (UMult k) newF (uScale p headA), sameLenR (scaleCtxLen p lenA)) of
                        (Refl, Is scaledA) ->
                            FocusUsageReplacement
                                k
                                (uAdd newF (uScale p headA))
                                (addCtx dF' scaledA)
                                (TUOAppR (Is p) grade fnUse' argUse)
                                Refl
                                (reorderAppFocusBudget lenF (scaleCtxLen p lenA) (scaleCtxLen k lenV) boundF)
replaceFocusUsage sig g dom (NCUnbox q) (ETApp f _) value (FocusTApp inner) (TUOTApp fnUse) valUse lenV bfV =
    case replaceFocusUsage sig g dom q f value inner fnUse valUse lenV bfV of
        FocusUsageReplacement k newF dF' fnUse' eq boundF ->
            FocusUsageReplacement k newF dF' (TUOTApp fnUse') eq boundF
replaceFocusUsage sig g dom (NCCoApp q) (ECoApp f _) value (FocusCoApp inner) (TUOCoApp fnUse) valUse lenV bfV =
    case replaceFocusUsage sig g dom q f value inner fnUse valUse lenV bfV of
        FocusUsageReplacement k newF dF' fnUse' eq boundF ->
            FocusUsageReplacement k newF dF' (TUOCoApp fnUse') eq boundF
replaceFocusUsage sig g dom (NCCoApp q) (ECoAppR f _) value (FocusCoAppR inner) (TUOCoAppR fnUse) valUse lenV bfV =
    case replaceFocusUsage sig g dom q f value inner fnUse valUse lenV bfV of
        FocusUsageReplacement k newF dF' fnUse' eq boundF ->
            FocusUsageReplacement k newF dF' (TUOCoAppR fnUse') eq boundF
replaceFocusUsage sig g dom (NCCoApp q) (ESizeOrdApp f _) value (FocusSizeOrdApp inner) (TUOSizeOrdApp fnUse) valUse lenV bfV =
    case replaceFocusUsage sig g dom q f value inner fnUse valUse lenV bfV of
        FocusUsageReplacement k newF dF' fnUse' eq boundF ->
            FocusUsageReplacement k newF dF' (TUOSizeOrdApp fnUse') eq boundF
replaceFocusUsage sig g dom (NCCase q _) (ECase _ s _ _) value (FocusCase inner) (TUOCase (Is m) grade decl sUse aUse) valUse lenV bfV =
    case (typedUsageLen sUse, typedUsageBF sUse, typedAltsUsageLen aUse) of
        (SameLenCons _ _ lenS, BFCCons _ _ bfS, SameLenCons _ headA lenA) ->
            case replaceFocusUsage sig g dom q s value inner sUse valUse lenV bfV of
                FocusUsageReplacement k newS dS' sUse' Refl boundS ->
                    case (typedUsageLen sUse', typedUsageBF sUse', sameLenR lenA) of
                        (SameLenCons _ _ lenS', BFCCons _ bfNew bfS', Is dbA) ->
                            case scaleFocusStep m k newS headA bfNew lenS' lenS lenA lenV bfS' bfS bfV boundS of
                                (eq, bound) ->
                                    FocusUsageReplacement (mMul m k) (uAdd (uScale m newS) headA) (addCtx (scaleCtx m dS') dbA) (TUOCase (Is m) grade decl sUse' aUse) eq bound
replaceFocusUsage sig g dom (NCCase q _) (ECaseMatch s _ _ _) value (FocusCaseMatch inner) (TUOCaseMatch (Is m) sUse yUse nUse) valUse lenV bfV =
    case (typedUsageLen sUse, typedUsageBF sUse, supCtxLen (typedUsageLen yUse) (typedUsageLen nUse)) of
        (SameLenCons _ _ lenS, BFCCons _ _ bfS, SameLenCons _ headA lenA) ->
            case replaceFocusUsage sig g dom q s value inner sUse valUse lenV bfV of
                FocusUsageReplacement k newS dS' sUse' Refl boundS ->
                    case (typedUsageLen sUse', typedUsageBF sUse', sameLenR lenA) of
                        (SameLenCons _ _ lenS', BFCCons _ bfNew bfS', Is dbA) ->
                            case scaleFocusStep m k newS headA bfNew lenS' lenS lenA lenV bfS' bfS bfV boundS of
                                (eq, bound) ->
                                    FocusUsageReplacement (mMul m k) (uAdd (uScale m newS) headA) (addCtx (scaleCtx m dS') dbA) (TUOCaseMatch (Is m) sUse' yUse nUse) eq bound
replaceFocusUsage sig g dom (NCCaseLit q _ _ _) (ECaseLit s _ _ _ _) value (FocusCaseLit inner) (TUOCaseLit (Is m) sUse aUse) valUse lenV bfV =
    case (typedUsageLen sUse, typedUsageBF sUse, typedLitAltsUsageLen aUse) of
        (SameLenCons _ _ lenS, BFCCons _ _ bfS, SameLenCons _ headA lenA) ->
            case replaceFocusUsage sig g dom q s value inner sUse valUse lenV bfV of
                FocusUsageReplacement k newS dS' sUse' Refl boundS ->
                    case (typedUsageLen sUse', typedUsageBF sUse', sameLenR lenA) of
                        (SameLenCons _ _ lenS', BFCCons _ bfNew bfS', Is dbA) ->
                            case scaleFocusStep m k newS headA bfNew lenS' lenS lenA lenV bfS' bfS bfV boundS of
                                (eq, bound) ->
                                    FocusUsageReplacement (mMul m k) (uAdd (uScale m newS) headA) (addCtx (scaleCtx m dS') dbA) (TUOCaseLit (Is m) sUse' aUse) eq bound
replaceFocusUsage sig g dom (NCApp q _) (ECaseSolo s _) value (FocusCaseSolo inner) (TUOCaseSolo (Is m) grade sUse aUse) valUse lenV bfV =
    case (typedUsageLen sUse, typedUsageBF sUse, typedUsageLen aUse) of
        (SameLenCons _ _ lenS, BFCCons _ _ bfS, SameLenCons _ headA lenA) ->
            case replaceFocusUsage sig g dom q s value inner sUse valUse lenV bfV of
                FocusUsageReplacement k newS dS' sUse' Refl boundS ->
                    case (typedUsageLen sUse', typedUsageBF sUse', sameLenR lenA) of
                        (SameLenCons _ _ lenS', BFCCons _ bfNew bfS', Is dbA) ->
                            case scaleFocusStep m k newS headA bfNew lenS' lenS lenA lenV bfS' bfS bfV boundS of
                                (eq, bound) ->
                                    case ( uAddComm headA (uScale m (uAdd (UMult k) newS))
                                         , uAddComm headA (uScale m newS)
                                         , addCtxComm (sameLenTrans (sameLenSym lenA) (scaleCtxLen m lenS'))
                                         , addCtxComm (sameLenTrans (sameLenSym lenA) (scaleCtxLen m lenS))
                                         ) of
                                        (Refl, Refl, Refl, Refl) ->
                                            FocusUsageReplacement (mMul m k) (uAdd headA (uScale m newS)) (addCtx dbA (scaleCtx m dS')) (TUOCaseSolo (Is m) grade sUse' aUse) eq bound
replaceFocusUsage sig g dom (NCIntAddLeft _ q _) (EIntAdd _ a _) value (FocusIntAddLeft inner) (TUOIntAdd aUse bUse) valUse lenV bfV =
    case (typedUsageLen aUse, typedUsageBF aUse, scaleCtxLen MMany (typedUsageLen bUse)) of
        (SameLenCons _ _ lenA, BFCCons _ _ bfA, SameLenCons _ headB lenB) ->
            case replaceFocusUsage sig g dom q a value inner aUse valUse lenV bfV of
                FocusUsageReplacement k newA dA' aUse' Refl boundA ->
                    case (typedUsageLen aUse', typedUsageBF aUse', sameLenR lenB) of
                        (SameLenCons _ _ lenA', BFCCons _ bfNew bfA', Is dbB) ->
                            case scaleFocusStep MMany k newA headB bfNew lenA' lenA lenB lenV bfA' bfA bfV boundA of
                                (eq, bound) ->
                                    FocusUsageReplacement (mMul MMany k) (uAdd (uScale MMany newA) headB) (addCtx (scaleCtx MMany dA') dbB) (TUOIntAdd aUse' bUse) eq bound
replaceFocusUsage sig g dom (NCIntAddRight _ _ q) (EIntAdd _ (ELit (LInt _)) b) value (FocusIntAddRight inner) (TUOIntAdd aUse bUse) valUse lenV bfV =
    case (scaleCtxLen MMany (typedUsageLen aUse), typedUsageLen bUse, typedUsageBF bUse) of
        (SameLenCons _ headA lenA, SameLenCons _ _ lenB, BFCCons _ _ bfB) ->
            case replaceFocusUsage sig g dom q b value inner bUse valUse lenV bfV of
                FocusUsageReplacement k newB dB' bUse' Refl boundB ->
                    case (typedUsageLen bUse', typedUsageBF bUse', sameLenR lenA) of
                        (SameLenCons _ _ lenB', BFCCons _ bfNew bfB', Is dbA) ->
                            case scaleFocusStep MMany k newB headA bfNew lenB' lenB lenA lenV bfB' bfB bfV boundB of
                                (eq, bound) ->
                                    case ( uAddComm headA (uScale MMany (uAdd (UMult k) newB))
                                         , uAddComm headA (uScale MMany newB)
                                         , addCtxComm (sameLenTrans (sameLenSym lenA) (scaleCtxLen MMany lenB'))
                                         , addCtxComm (sameLenTrans (sameLenSym lenA) (scaleCtxLen MMany lenB))
                                         ) of
                                        (Refl, Refl, Refl, Refl) ->
                                            FocusUsageReplacement (mMul MMany k) (uAdd headA (uScale MMany newB)) (addCtx dbA (scaleCtx MMany dB')) (TUOIntAdd aUse bUse') eq bound

-- | A One-bounded demanded focus leaves zero residual use and @SubMult k MOne@.
oneFocusResidual ::
    foreach (k :: Mult) (u :: Usage) ->
    BotFree u ->
    SubUsage (uAdd (UMult k) u) (UMult MOne) ->
    Tuple2 (u :~: UZero) (SubMult k MOne)
oneFocusResidual _ _ BFZero (SUMult subK) = (Refl, subK)
oneFocusResidual _ _ (BFMult _) (SUMult bad) = case notManyLeOne bad of {}

{- | Dereference an evaluated 'MultAppTree' value of a One let at any ready
shallow demand focus (applications, erased apps, case scrutinees, or addition).
The One cell transitions to a spent 'SpentOneBody' within the original budget.
-}
preserveNeedFocusDeref ::
    forall r dv db u0.
    foreach (sig :: Sig) (g :: List Entry) (dom :: Ty) (value :: Expr) (body :: Expr) (q :: NeedCtx) ->
    NeedShallowFocus body q ->
    NeedCtxReady q ->
    HasType sig g (ELet TMultOne dom value body) (lowerTy r) ->
    MultAppTree sig g value dom dv ->
    TypedUsageOk sig (ETerm dom : g) body r (u0 : db) ->
    SubUsage u0 (UMult MOne) ->
    RValue (eraseTerm value) ->
    Maybe (NeedBodyStep sig g (ELet TMultOne dom value body) (ELet TMultOne dom value (replaceFocusHead q body (shiftE Zero value))) (lowerTy r) (addCtx db dv))
preserveNeedFocusDeref sig g dom value body q focus ready (TyLet kmp kdom typedValue typedBody fresh (LetIndexFresh bodyIndex)) valTree bodyUse headBound evaluated =
    case weakenMultAppTreeZero sig (ETerm dom) g value valTree of
        Just valCopyTree ->
            let valUse = multTreeUsage valTree
                lenV = typedUsageLen valUse
                bfV = typedUsageBF valUse
                valCopy = multTreeUsage valCopyTree
                typedCopy = tyWk @(ETerm dom) sig Zero g value InsZ typedValue
                copyIndex = freshToTypeUnusedE (freshShiftedE Zero value)
             in case (focusErases q body (shiftE Zero value) focus, eraseShift Zero value) of
                    ((Refl, Refl, Refl), Refl) ->
                        case replaceFocusUsage sig g dom q body (shiftE Zero value) focus bodyUse valCopy lenV bfV of
                            FocusUsageReplacement k newU _ bodyUse' Refl tailBound ->
                                case (typedUsageBF bodyUse', typedUsageLen bodyUse, sameLenR lenV) of
                                    (BFCCons _ bfNew _, SameLenCons _ _ lenB, Is dv') ->
                                        case oneFocusResidual k newU bfNew headBound of
                                            (Refl, subK) ->
                                                case (scaleOneBudget lenV, sameLenR lenB) of
                                                    (Refl, Is db') ->
                                                        let bodyIndex' = replaceFocusIndex q body (shiftE Zero value) focus bodyIndex copyIndex
                                                            typedBody' = replaceFocusTyping q body (shiftE Zero value) focus typedBody typedCopy
                                                            target = TyLet kmp kdom typedValue typedBody' fresh (LetIndexFresh bodyIndex')
                                                            budgetBound =
                                                                subCtxTrans
                                                                    tailBound
                                                                    (subCtxAdd (subCtxRefl db') (subCtxScaleBF k MOne bfV subK (subCtxRefl dv')))
                                                         in Just
                                                                ( NeedBodyStep
                                                                    target
                                                                    (NeedBodySpent (SpentOneBody evaluated target (NeedBodyLive bodyUse')))
                                                                    budgetBound
                                                                    (NDeref (Is q) evaluated ready)
                                                                )
        Nothing -> Nothing

{- | Dereference an evaluated 'MultAppTree' value of a Many let at any ready
shallow demand focus. The let stays live within the original budget.
-}
preserveManyNeedFocusDeref ::
    forall r dv db u0.
    foreach (sig :: Sig) (g :: List Entry) (dom :: Ty) (value :: Expr) (body :: Expr) (q :: NeedCtx) ->
    NeedShallowFocus body q ->
    NeedCtxReady q ->
    HasType sig g (ELet TMultMany dom value body) (lowerTy r) ->
    MultAppTree sig g value dom dv ->
    TypedUsageOk sig (ETerm dom : g) body r (u0 : db) ->
    RValue (eraseTerm value) ->
    Maybe (LiveNeedStep sig g (ELet TMultMany dom value body) (ELet TMultMany dom value (replaceFocusHead q body (shiftE Zero value))) (lowerTy r) (addCtx db (scaleCtx MMany dv)))
preserveManyNeedFocusDeref sig g dom value body q focus ready (TyLet KMultMany kdom typedValue typedBody fresh _) valTree bodyUse evaluated =
    case weakenMultAppTreeZero sig (ETerm dom) g value valTree of
        Just valCopyTree ->
            let valUse = multTreeUsage valTree
                lenV = typedUsageLen valUse
                bfV = typedUsageBF valUse
                valCopy = multTreeUsage valCopyTree
                typedCopy = tyWk @(ETerm dom) sig Zero g value InsZ typedValue
             in case (focusErases q body (shiftE Zero value) focus, eraseShift Zero value) of
                    ((Refl, Refl, Refl), Refl) ->
                        case replaceFocusUsage sig g dom q body (shiftE Zero value) focus bodyUse valCopy lenV bfV of
                            FocusUsageReplacement k newU _ bodyUse' _ tailBound ->
                                case (typedUsageLen bodyUse, sameLenR lenV) of
                                    (SameLenCons _ _ lenB, Is dv') ->
                                        case sameLenR lenB of
                                            Is db' ->
                                                let typedBody' = replaceFocusTyping q body (shiftE Zero value) focus typedBody typedCopy
                                                    target = TyLet KMultMany kdom typedValue typedBody' fresh LetIndexMany
                                                    kToMany = subCtxScaleBF k MMany bfV SMMany (subCtxRefl dv')
                                                    lenMV = scaleCtxLen MMany lenV
                                                    manyAbsorb ::
                                                        SubCtx
                                                            (addCtx (addCtx db' (scaleCtx MMany dv')) (scaleCtx MMany dv'))
                                                            (addCtx db' (scaleCtx MMany dv'))
                                                    manyAbsorb =
                                                        case addCtxAssoc (sameLenTrans (sameLenSym lenB) lenMV) (sameLenTrans (sameLenSym lenMV) lenMV) of
                                                            Refl -> subCtxAdd (subCtxRefl db') (subCtxAddManySelfBF dv' bfV)
                                                 in Just
                                                        ( LiveNeedStep
                                                            target
                                                            (TUOLet (Is MMany) MOMany valUse bodyUse' (subUsageMany newU) (letIndexToTermVarOk MOMany LetIndexMany))
                                                            (subCtxTrans (subCtxAdd (subCtxTrans tailBound (subCtxAdd (subCtxRefl db') kToMany)) (subCtxRefl (scaleCtx MMany dv'))) manyAbsorb)
                                                            (NDeref (Is q) evaluated ready)
                                                        )
        Nothing -> Nothing

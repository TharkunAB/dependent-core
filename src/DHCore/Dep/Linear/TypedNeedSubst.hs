{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Generalized non-multiplicity erased substitution over 'MultAppTree' and
call-by-need preservation for erased type beta, nominal/representational/size-order
coercion beta, and literal case selection.

See Note [Level-downshifted erased substitution on MultAppTree].
-}
module DHCore.Dep.Linear.TypedNeedSubst (
    -- * Level-downshifted usage algebra
    unshiftLevel (..),
    unshiftMult (..),
    unshiftUsage (..),
    unshiftUsageCtx (..),
    unshiftMultMMul,
    unshiftUsageAdd,
    unshiftUsageSup,
    unshiftUsageScale,
    unshiftUsageCtxAdd,
    unshiftUsageCtxSup,
    unshiftUsageCtxScale,
    unshiftUsageCtxZero,
    unshiftUsageCtxSingle,
    unshiftUsageCtxRemoveAt,
    unshiftUsageCtxBF,
    unshiftUsageCtxLen,
    subMultUnshift,
    subUsageUnshift,
    checkUnshiftUsageCtxId,
    ThickDec (..),
    decideThick,
    SubstLen (..),
    substLen,
    unshiftSubLevel,
    substNonMultGrade,

    -- * Zero-usage erased substitution on MultAppTree
    ErasedSubstHead (..),
    substErasedMultAppTree,
    substErasedMultSlots,
    substErasedMultLitArms,
    substErasedMultOrdArms,
    substErasedMultRetainedArms,
    substErasedMultAppTreeZero,

    -- * Generalized erased beta and literal case preservation
    preserveNeedTAppBetaTree,
    preserveNeedCoAppBetaTree,
    preserveNeedCoAppRBetaTree,
    preserveNeedSizeOrdAppBetaTree,
    preserveNeedCaseLitTree,
) where

import DHCore.Arith (LE (LESucc, LEZero), leRefl, leSuccR, thickEq)
import DHCore.Dep.Context (fieldMultsPis, fieldsMultsVal, slotMultsPis)
import DHCore.Dep.EraseThm.CallByNeed (NeedStep (NCaseLit, NCoBeta, NUnbox))
import DHCore.Dep.EraseThm.Step (AtIrrel (AtIrrelType), eraseSubst, eraseTerm (..), eraseTerms (..), irrelSubst)
import DHCore.Dep.Fresh (letIndexSubst)
import DHCore.Dep.Lemmas (shiftSubstTy, substShiftTy, substSubstTy)
import DHCore.Dep.Linear.Bridge (subLevel (..))
import DHCore.Dep.Linear.Mult (
    BotFree (BFMult, BFZero),
    Mult (MMany, MMul, MOne, MVar),
    SubMult (..),
    SubUsage (SUBot, SUMult, SUZero, SUZeroMany),
    Usage (UBot, UMult, UZero),
    eqUsage,
    mMul (..),
    uAdd (..),
    uScale (..),
    uSup (..),
 )
import DHCore.Dep.Linear.Preserve (
    removeAtAddCtx,
    removeAtScaleCtx,
    removeAtSupCtx,
    sameLenR,
 )
import DHCore.Dep.Linear.TypedNeed (
    ErasedBetaForm (..),
    LitBranchForm (..),
    LiveNeedStep (..),
    MultAppTree (..),
    MultLitArms (..),
    MultOrdArms (..),
    MultRetainedArms (..),
    MultSlots (..),
    checkScopedMult,
    erasedUseType,
    multLitArmsUsage,
    multOrdArmsUsage,
    multRetainedArmsUsage,
    multSlotsUsage,
    multTreeUsage,
 )
import DHCore.Dep.Linear.TypedUsage (
    MultOfTy (..),
    TypedUsageOk (..),
    typedAltsRUsageLen,
    typedAltsUsageLen,
    typedLitAltsUsageLen,
    typedSlotsUsageLen,
    typedUsageLen,
 )
import DHCore.Dep.Linear.Usage (
    BotFreeCtx (BFCCons, BFCNil),
    SameLen (SameLenCons, SameLenNil),
    SubCtx,
    UsageCtx,
    addCtx (..),
    addCtxZeroL,
    removeAt (..),
    removeAtBF,
    sameLenSym,
    sameLenTrans,
    scaleCtx (..),
    scaleCtxLen,
    singleCtx (..),
    subCtxRefl,
    subCtxSupL,
    subCtxSupR,
    subCtxTrans,
    supCtx (..),
    supCtxLen,
    zeroCtx (..),
 )
import DHCore.Dep.Meta (kindedCanon, substAltTy, substGAltRTy, substGAltTyH)
import DHCore.Dep.Params (substParamsDUTy, substTyArgs, substUnreflect)
import DHCore.Dep.Prim (PrimLit, PrimTy, litType (..))
import DHCore.Dep.PrimCase (branchAt (..), findLit (..))
import DHCore.Dep.Retained (substRetFun)
import DHCore.Dep.Sig (Con (MkCon), Eqn (MkEqn), Is (Is), Is2 (Is2), Sig, Slot (SEq, SEqR, SEx, SField, SPrimField, SSizeOrd), lookupVal, slotOrder (..))
import DHCore.Dep.StepLemmas (shiftCohEvidence, substApplyTyArgs, substCohRepl, substFieldMultsOk, substReflect, substRevTys, substSlotMultsOk)
import DHCore.Dep.Subst (
    Hit,
    HitM (HitCoer, HitRep, HitSizeOrd, HitTerm, HitType),
    LookupSub (LSHit, LSMiss),
    SubstAt,
    SubstAtM (SS, SZ),
    Thick (ThS0, ThSS, ThZ),
    apartSubst,
    coSubst,
    hitOf,
    lookupSubst,
    rcoSubst,
    thickOf,
    tySubst,
    under,
 )
import DHCore.Dep.Subst qualified as DepSubst
import DHCore.Dep.Syntax (Arg (ArgCo, ArgTy), Co (CoRefl), Expr (..), KType, Kind, MatchFlag (Unmatchable), RArg (RANom, RARep, RASizeOrd), RCo, SizeOrdEv, TermMode (ModeP), Ty (..), coerRepl (..), cohEvidence (..), instCo (..), instRCo (..), instTy (..), reflect (..), repRepl (..), replE (..), revTys (..), shiftE (..), shiftRArg (..), shiftRepl (..), shiftTy (..), sizeOrdRepl (..), substArgs (..), substE (..), substEs (..), substKind (..), substParamsD (..), substRArgs (..), substTy (..), substTys (..), termRepl (..), tyArgs (..), typeRepl (..), unitBody (..), unreflect (..))
import DHCore.Dep.Typing (CoHas, Entry (..), HasKind, HasType, HasTypeM (TyLit), LitBranches, LitBranchesM (LBCons, LBNil), LookupEntry (EHere), RCoHas, SizeOrdHas, SoloArmMult (SoloMany, SoloOne), lenCtx (..), shiftEntry (..), substEntry (..))
import DHCore.Dep.Weaken (algConsVal)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Level-downshifted erased substitution on MultAppTree]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
When 'SubstAt sig c g g'' removes a non-multiplicity entry at cutoff @c@
(an erased type binder of non-multiplicity kind, a nominal/representational/
size-order coercion binder, or a primitive literal binder), every surviving
multiplicity variable @TVar x@ with @Thick c x y@ keeps the same de Bruijn
level if @x > c@ (bound outside the cut) and decrements its level by one if
@x < c@ (bound inside the cut).

The level cutoff @level = subLevel (lenCtx g) c@ equals @lenCtx g' - c@ and is
definitionally invariant under 'SS'. Unlike 'substMult', 'unshiftMult level'
maps every constructor (@MOne@, @MMany@, @MVar@, @MMul@) to the same
constructor without collapsing products, so it commutes strictly ('Refl') with
'mMul', 'uAdd', 'uSup', 'uScale', 'addCtx', 'supCtx', and 'scaleCtx'.

Together with 'unshiftSubLevel', this proves exact, zero-slack substitution
across all 27 constructors of 'MultAppTree':
@substErasedMultAppTree@ yields @removeAt c (unshiftUsageCtx level d)@,
and at @c = Zero@ ('checkUnshiftUsageCtxId') yields @d@ directly. This retires
the 'ErasedBetaForm' and 'LitArmForms' restrictions for 'NUnbox', all three
'NCoBeta' forms, and 'NCaseLit'.
-}

-- ---------------------------------------------------------------------------
-- 1. Level-downshifted usage algebra
-- ---------------------------------------------------------------------------

-- | Decrement de Bruijn levels strictly above @c@.
unshiftLevel :: Nat -> Nat -> Nat
unshiftLevel Zero Zero = Zero
unshiftLevel Zero (Succ v) = v
unshiftLevel (Succ _) Zero = Zero
unshiftLevel (Succ c) (Succ v) = Succ (unshiftLevel c v)

-- | Downshift every multiplicity level strictly above @c@.
unshiftMult :: Nat -> Mult -> Mult
unshiftMult _ MOne = MOne
unshiftMult _ MMany = MMany
unshiftMult c (MVar v) = MVar (unshiftLevel c v)
unshiftMult c (MMul p q) = MMul (unshiftMult c p) (unshiftMult c q)

-- | Downshift every multiplicity level strictly above @c@ in a usage value.
unshiftUsage :: Nat -> Usage -> Usage
unshiftUsage _ UBot = UBot
unshiftUsage _ UZero = UZero
unshiftUsage c (UMult p) = UMult (unshiftMult c p)

-- | Downshift every multiplicity level strictly above @c@ across a usage context.
unshiftUsageCtx :: Nat -> UsageCtx -> UsageCtx
unshiftUsageCtx _ [] = []
unshiftUsageCtx c (u : us) = unshiftUsage c u : unshiftUsageCtx c us

-- | 'unshiftMult' commutes strictly with 'mMul'.
unshiftMultMMul :: foreach (c :: Nat) (p :: Mult) (q :: Mult) -> unshiftMult c (mMul p q) :~: mMul (unshiftMult c p) (unshiftMult c q)
unshiftMultMMul _ MOne _ = Refl
unshiftMultMMul _ MMany _ = Refl
unshiftMultMMul _ (MVar _) MOne = Refl
unshiftMultMMul _ (MVar _) MMany = Refl
unshiftMultMMul _ (MVar _) (MVar _) = Refl
unshiftMultMMul _ (MVar _) (MMul _ _) = Refl
unshiftMultMMul _ (MMul _ _) MOne = Refl
unshiftMultMMul _ (MMul _ _) MMany = Refl
unshiftMultMMul _ (MMul _ _) (MVar _) = Refl
unshiftMultMMul _ (MMul _ _) (MMul _ _) = Refl

-- | 'unshiftUsage' commutes strictly with 'uAdd'.
unshiftUsageAdd :: foreach (c :: Nat) (u :: Usage) (v :: Usage) -> unshiftUsage c (uAdd u v) :~: uAdd (unshiftUsage c u) (unshiftUsage c v)
unshiftUsageAdd _ UBot UBot = Refl
unshiftUsageAdd _ UBot UZero = Refl
unshiftUsageAdd _ UBot (UMult _) = Refl
unshiftUsageAdd _ UZero UBot = Refl
unshiftUsageAdd _ UZero UZero = Refl
unshiftUsageAdd _ UZero (UMult _) = Refl
unshiftUsageAdd _ (UMult _) UBot = Refl
unshiftUsageAdd _ (UMult _) UZero = Refl
unshiftUsageAdd _ (UMult _) (UMult _) = Refl

-- | 'unshiftUsage' commutes strictly with 'uSup'.
unshiftUsageSup :: foreach (c :: Nat) (u :: Usage) (v :: Usage) -> unshiftUsage c (uSup u v) :~: uSup (unshiftUsage c u) (unshiftUsage c v)
unshiftUsageSup _ UBot UBot = Refl
unshiftUsageSup _ UBot UZero = Refl
unshiftUsageSup _ UBot (UMult _) = Refl
unshiftUsageSup _ UZero UBot = Refl
unshiftUsageSup _ UZero UZero = Refl
unshiftUsageSup _ UZero (UMult _) = Refl
unshiftUsageSup _ (UMult _) UBot = Refl
unshiftUsageSup _ (UMult _) UZero = Refl
unshiftUsageSup c (UMult p) (UMult q) = case unshiftMultMMul c p q of Refl -> Refl

-- | 'unshiftUsage' commutes strictly with 'uScale'.
unshiftUsageScale :: foreach (c :: Nat) (m :: Mult) (u :: Usage) -> unshiftUsage c (uScale m u) :~: uScale (unshiftMult c m) (unshiftUsage c u)
unshiftUsageScale _ MOne UBot = Refl
unshiftUsageScale _ MOne UZero = Refl
unshiftUsageScale _ MOne (UMult _) = Refl
unshiftUsageScale _ MMany UBot = Refl
unshiftUsageScale _ MMany UZero = Refl
unshiftUsageScale _ MMany (UMult _) = Refl
unshiftUsageScale _ (MVar _) UBot = Refl
unshiftUsageScale _ (MVar _) UZero = Refl
unshiftUsageScale c (MVar v) (UMult q) = case unshiftMultMMul c (MVar v) q of Refl -> Refl
unshiftUsageScale _ (MMul _ _) UBot = Refl
unshiftUsageScale _ (MMul _ _) UZero = Refl
unshiftUsageScale c (MMul a b) (UMult q) = case unshiftMultMMul c (MMul a b) q of Refl -> Refl

-- | 'unshiftUsageCtx' commutes strictly with 'addCtx'.
unshiftUsageCtxAdd ::
    foreach (c :: Nat) (d1 :: UsageCtx) (d2 :: UsageCtx) ->
    unshiftUsageCtx c (addCtx d1 d2) :~: addCtx (unshiftUsageCtx c d1) (unshiftUsageCtx c d2)
unshiftUsageCtxAdd _ [] [] = Refl
unshiftUsageCtxAdd _ [] (_ : _) = Refl
unshiftUsageCtxAdd _ (_ : _) [] = Refl
unshiftUsageCtxAdd c (u : us) (v : vs) =
    case (unshiftUsageAdd c u v, unshiftUsageCtxAdd c us vs) of
        (Refl, Refl) -> Refl

-- | 'unshiftUsageCtx' commutes strictly with 'supCtx'.
unshiftUsageCtxSup ::
    foreach (c :: Nat) (d1 :: UsageCtx) (d2 :: UsageCtx) ->
    unshiftUsageCtx c (supCtx d1 d2) :~: supCtx (unshiftUsageCtx c d1) (unshiftUsageCtx c d2)
unshiftUsageCtxSup _ [] [] = Refl
unshiftUsageCtxSup _ [] (_ : _) = Refl
unshiftUsageCtxSup _ (_ : _) [] = Refl
unshiftUsageCtxSup c (u : us) (v : vs) =
    case (unshiftUsageSup c u v, unshiftUsageCtxSup c us vs) of
        (Refl, Refl) -> Refl

-- | 'unshiftUsageCtx' commutes strictly with 'scaleCtx'.
unshiftUsageCtxScale ::
    foreach (c :: Nat) (m :: Mult) (d :: UsageCtx) ->
    unshiftUsageCtx c (scaleCtx m d) :~: scaleCtx (unshiftMult c m) (unshiftUsageCtx c d)
unshiftUsageCtxScale _ _ [] = Refl
unshiftUsageCtxScale c m (u : us) =
    case (unshiftUsageScale c m u, unshiftUsageCtxScale c m us) of
        (Refl, Refl) -> Refl

-- | 'unshiftUsageCtx' fixes 'zeroCtx'.
unshiftUsageCtxZero :: forall a. foreach (c :: Nat) (g :: List a) -> unshiftUsageCtx c (zeroCtx g) :~: zeroCtx g
unshiftUsageCtxZero _ [] = Refl
unshiftUsageCtxZero c (_ : gs) = case unshiftUsageCtxZero c gs of Refl -> Refl

-- | 'unshiftUsageCtx' fixes 'singleCtx'.
unshiftUsageCtxSingle :: forall a. foreach (c :: Nat) (g :: List a) (x :: Nat) -> unshiftUsageCtx c (singleCtx g x) :~: singleCtx g x
unshiftUsageCtxSingle _ [] _ = Refl
unshiftUsageCtxSingle c (_ : gs) Zero = case unshiftUsageCtxZero c gs of Refl -> Refl
unshiftUsageCtxSingle c (_ : gs) (Succ x) = case unshiftUsageCtxSingle c gs x of Refl -> Refl

-- | 'unshiftUsageCtx' commutes with 'removeAt'.
unshiftUsageCtxRemoveAt ::
    foreach (level :: Nat) (c :: Nat) (d :: UsageCtx) ->
    unshiftUsageCtx level (removeAt c d) :~: removeAt c (unshiftUsageCtx level d)
unshiftUsageCtxRemoveAt _ _ [] = Refl
unshiftUsageCtxRemoveAt _ Zero (_ : _) = Refl
unshiftUsageCtxRemoveAt level (Succ c) (_ : ds) = case unshiftUsageCtxRemoveAt level c ds of Refl -> Refl

-- | 'unshiftUsage' preserves 'BotFree'.
botFreeUnshift :: foreach (c :: Nat) -> BotFree u -> BotFree (unshiftUsage c u)
botFreeUnshift _ BFZero = BFZero
botFreeUnshift c (BFMult p) = BFMult (unshiftMult c p)

-- | 'unshiftUsageCtx' preserves 'BotFreeCtx'.
unshiftUsageCtxBF :: foreach (c :: Nat) -> BotFreeCtx d -> BotFreeCtx (unshiftUsageCtx c d)
unshiftUsageCtxBF _ BFCNil = BFCNil
unshiftUsageCtxBF c (BFCCons u bu rest) = BFCCons (unshiftUsage c u) (botFreeUnshift c bu) (unshiftUsageCtxBF c rest)

-- | 'unshiftUsageCtx' preserves context length.
unshiftUsageCtxLen :: foreach (c :: Nat) -> SameLen g d -> SameLen g (unshiftUsageCtx c d)
unshiftUsageCtxLen _ SameLenNil = SameLenNil
unshiftUsageCtxLen c (SameLenCons e u rest) = SameLenCons e (unshiftUsage c u) (unshiftUsageCtxLen c rest)

-- | 'unshiftMult' preserves 'SubMult'.
subMultUnshift :: foreach (c :: Nat) -> SubMult p q -> SubMult (unshiftMult c p) (unshiftMult c q)
subMultUnshift _ SMRefl = SMRefl
subMultUnshift _ SMOne = SMOne
subMultUnshift _ SMMany = SMMany
subMultUnshift c (SMTrans q a b) = SMTrans (unshiftMult c q) (subMultUnshift c a) (subMultUnshift c b)
subMultUnshift c (SMMulL a b) = SMMulL (subMultUnshift c a) (subMultUnshift c b)
subMultUnshift c (SMMulRL a) = SMMulRL (subMultUnshift c a)
subMultUnshift c (SMMulRR a) = SMMulRR (subMultUnshift c a)

-- | 'unshiftUsage' preserves 'SubUsage'.
subUsageUnshift :: foreach (c :: Nat) -> SubUsage u v -> SubUsage (unshiftUsage c u) (unshiftUsage c v)
subUsageUnshift _ SUBot = SUBot
subUsageUnshift _ SUZero = SUZero
subUsageUnshift c (SUZeroMany sm) = SUZeroMany (subMultUnshift c sm)
subUsageUnshift c (SUMult sm) = SUMult (subMultUnshift c sm)

-- | Decide whether downshifting at @level@ leaves a usage context unchanged.
checkUnshiftUsageCtxId :: foreach (level :: Nat) (d :: UsageCtx) -> Maybe (unshiftUsageCtx level d :~: d)
checkUnshiftUsageCtxId _ [] = Just Refl
checkUnshiftUsageCtxId level (u : us) = case (eqUsage (unshiftUsage level u) u, checkUnshiftUsageCtxId level us) of
    (Just Refl, Just Refl) -> Just Refl
    _ -> Nothing

-- | Decidable comparison of an index against a substitution cutoff.
type ThickDec :: Nat -> Nat -> Type
data ThickDec c x where
    TDHit :: ThickDec c c
    TDMiss :: foreach (y :: Nat) -> Thick c x y -> ThickDec c x

-- | Decide whether @x@ hits @c@ or thickens to @y@.
decideThick :: foreach (c :: Nat) (x :: Nat) -> ThickDec c x
decideThick Zero Zero = TDHit
decideThick Zero (Succ y) = TDMiss y ThZ
decideThick (Succ _) Zero = TDMiss Zero ThS0
decideThick (Succ c) (Succ x) = case decideThick c x of
    TDHit -> TDHit
    TDMiss y th -> TDMiss (Succ y) (ThSS th)

-- | Length and cutoff witness extracted from 'SubstAt'.
type SubstLen :: Nat -> List Entry -> List Entry -> Type
data SubstLen c g g' where
    SLZ :: SubstLen Zero (h : g') g'
    SLS :: SubstLen c g g' -> SubstLen (Succ c) (b : g) (b' : g')

-- | Extract 'SubstLen' from a 'SubstAt' witness.
substLen :: SubstAt sig c g g' k0 e0 h -> SubstLen c g g'
substLen (SZ _ _) = SLZ
substLen (SS _ _ sub) = SLS (substLen sub)

-- | 'SubstLen' relates context lengths by one entry.
substLenEq :: SubstLen c g g' -> lenCtx g :~: Succ (lenCtx g')
substLenEq SLZ = Refl
substLenEq (SLS sl) = case substLenEq sl of Refl -> Refl

-- | The substitution cutoff lies within @lenCtx g'@.
substLenLe :: SubstLen c g g' -> LE c (lenCtx g')
substLenLe SLZ = LEZero
substLenLe (SLS sl) = LESucc (substLenLe sl)

-- | 'removeAt' preserves 'zeroCtx' across 'SubstLen'.
removeAtSubstZero ::
    foreach (c :: Nat) (g :: List Entry) (g' :: List Entry) ->
    SubstLen c g g' ->
    removeAt c (zeroCtx g) :~: zeroCtx g'
removeAtSubstZero Zero (_ : _) _ SLZ = Refl
removeAtSubstZero (Succ c) (_ : g) (_ : g') (SLS sl) = case removeAtSubstZero c g g' sl of Refl -> Refl

-- | Removing the hit slot from 'singleCtx' yields 'zeroCtx'.
removeAtSubstSingleHit ::
    foreach (c :: Nat) (g :: List Entry) (g' :: List Entry) ->
    SubstLen c g g' ->
    removeAt c (singleCtx g c) :~: zeroCtx g'
removeAtSubstSingleHit Zero (_ : _) _ SLZ = Refl
removeAtSubstSingleHit (Succ c) (_ : g) (_ : g') (SLS sl) = case removeAtSubstSingleHit c g g' sl of Refl -> Refl

-- | Removing a non-hit slot shifts 'singleCtx' to the thickened index.
removeAtSubstSingleMiss ::
    foreach (c :: Nat) (g :: List Entry) (g' :: List Entry) ->
    SubstLen c g g' ->
    Thick c x y ->
    removeAt c (singleCtx g x) :~: singleCtx g' y
removeAtSubstSingleMiss Zero (_ : _) _ SLZ ThZ = Refl
removeAtSubstSingleMiss (Succ c) (_ : g) (_ : g') (SLS sl) ThS0 =
    case removeAtSubstZero c g g' sl of Refl -> Refl
removeAtSubstSingleMiss (Succ c) (_ : g) (_ : g') (SLS sl) (ThSS th) =
    case removeAtSubstSingleMiss c g g' sl th of Refl -> Refl

-- | 'removeAt' preserves 'SameLen' across 'SubstLen'.
removeAtSubstLen ::
    foreach (c :: Nat) (g' :: List Entry) ->
    SubstLen c g g' ->
    SameLen g d ->
    SameLen g' (removeAt c d)
removeAtSubstLen Zero _ SLZ (SameLenCons _ _ rest) = rest
removeAtSubstLen (Succ c) (b' : g') (SLS sl) (SameLenCons _ u rest) = SameLenCons b' u (removeAtSubstLen c g' sl rest)

-- | Downshifting at @c@ fixes every level @v <= c@.
unshiftLevelLe :: foreach (c :: Nat) (v :: Nat) -> LE v c -> unshiftLevel c v :~: v
unshiftLevelLe Zero Zero LEZero = Refl
unshiftLevelLe (Succ _) Zero LEZero = Refl
unshiftLevelLe (Succ c) (Succ v) (LESucc le) = case unshiftLevelLe c v le of Refl -> Refl

-- | Downshifting at @c@ decrements every level @Succ v@ with @c <= v@.
unshiftLevelGt :: foreach (c :: Nat) (v :: Nat) -> LE c v -> unshiftLevel c (Succ v) :~: v
unshiftLevelGt Zero _ LEZero = Refl
unshiftLevelGt (Succ c) (Succ v) (LESucc le) = case unshiftLevelGt c v le of Refl -> Refl

-- | Drop one successor on the left of 'LE'.
lePredL :: LE (Succ a) b -> LE a b
lePredL (LESucc le) = leSuccR le

-- | Decide 'LE' on two natural numbers.
decideLE :: foreach (a :: Nat) (b :: Nat) -> Maybe (LE a b)
decideLE Zero _ = Just LEZero
decideLE (Succ _) Zero = Nothing
decideLE (Succ a) (Succ b) = case decideLE a b of
    Just le -> Just (LESucc le)
    Nothing -> Nothing

-- | @subLevel d y@ never exceeds @d@ when @y <= d@.
subLevelLe :: foreach (d :: Nat) (y :: Nat) -> LE y d -> LE (subLevel d y) d
subLevelLe Zero Zero LEZero = LEZero
subLevelLe (Succ d) Zero LEZero = leSuccR (leRefl d)
subLevelLe (Succ d) (Succ y) (LESucc le) = leSuccR (subLevelLe d y le)

-- | @subLevel (Succ d) c@ never exceeds @d@ when @c <= d@.
subLevelPredLe :: foreach (d :: Nat) (c :: Nat) -> LE c d -> LE (subLevel (Succ d) c) d
subLevelPredLe Zero Zero LEZero = LEZero
subLevelPredLe (Succ d) Zero LEZero = leRefl (Succ d)
subLevelPredLe (Succ d) (Succ c) (LESucc le) = leSuccR (subLevelPredLe d c le)

-- | Thickening a non-hit de Bruijn index corresponds to 'unshiftLevel' on its level.
unshiftSubLevel ::
    foreach (d :: Nat) (c :: Nat) (x :: Nat) (y :: Nat) ->
    LE c d ->
    LE x d ->
    Thick c x y ->
    unshiftLevel (subLevel (Succ d) c) (subLevel (Succ d) x) :~: subLevel d y
unshiftSubLevel d c x y le leX th = case th of
    ThZ -> case x of
        Succ y' -> unshiftLevelLe d (subLevel d y') (subLevelLe d y' (lePredL leX))
    ThS0 -> case le of
        LESucc le' -> case d of
            Succ d' -> case c of
                Succ c' -> unshiftLevelGt (subLevel (Succ d') c') d' (subLevelPredLe d' c' le')
    ThSS th' -> case le of
        LESucc le' -> case leX of
            LESucc leX' -> case d of
                Succ d' -> case c of
                    Succ c' -> case x of
                        Succ x' -> case y of
                            Succ y' -> unshiftSubLevel d' c' x' y' le' leX' th'

-- | Recover the retained multiplicity from 'MultOfTy'.
multOfTyVal :: foreach (depth :: Nat) (mp :: Ty) -> MultOfTy depth mp m -> Is m
multOfTyVal _ _ MOOne = Is MOne
multOfTyVal _ _ MOMany = Is MMany
multOfTyVal depth (TVar x) MOVar = Is (MVar (subLevel depth x))
multOfTyVal depth (TMultMul p q) (MOMul gp gq) = case (multOfTyVal depth p gp, multOfTyVal depth q gq) of
    (Is pm, Is qm) -> Is (MMul pm qm)

-- | Transport 'MultOfTy' across any substitution that avoids hitting the multiplicity variable.
substNonMultGrade ::
    forall rep.
    foreach (d :: Nat) (c :: Nat) (mp :: Ty) (m :: Mult) ->
    LE c d ->
    MultOfTy (Succ d) mp m ->
    Maybe (MultOfTy d (substTy c rep mp) (unshiftMult (subLevel (Succ d) c) m))
substNonMultGrade _ _ TMultOne MOne _ MOOne = Just MOOne
substNonMultGrade _ _ TMultMany MMany _ MOMany = Just MOMany
substNonMultGrade d c (TVar x) _ le MOVar =
    case decideLE x d of
        Nothing -> Nothing
        Just leX -> case decideThick c x of
            TDHit -> Nothing
            TDMiss y th ->
                case (thickOf th, unshiftSubLevel d c x y le leX th) of
                    (Refl, Refl) -> Just MOVar
substNonMultGrade d c (TMultMul p q) _ le (MOMul gp gq) =
    case (multOfTyVal (Succ d) p gp, multOfTyVal (Succ d) q gq) of
        (Is pm, Is qm) ->
            case ( substNonMultGrade @rep d c p pm le gp
                 , substNonMultGrade @rep d c q qm le gq
                 ) of
                (Just gp', Just gq') -> Just (MOMul gp' gq')
                _ -> Nothing

-- | Every supported zero-usage substitution replacement is canonical under 'reflect'/'unreflect'.
erasedHitCanon ::
    ErasedSubstHead k0 e0 h ->
    Hit sig g k0 e0 h ->
    unreflect (reflect e0) :~: e0
erasedHitCanon ESHType (HitType (Is t) k) = case kindedCanon t k of Refl -> Refl
erasedHitCanon ESHCoer (HitCoer _ _) = Refl
erasedHitCanon ESHCoerR (HitRep _ _) = Refl
erasedHitCanon ESHSizeOrd (HitSizeOrd _ _) = Refl
erasedHitCanon (ESHLit _ _) (HitTerm _ _) = Refl

-- ---------------------------------------------------------------------------
-- 2. Zero-usage erased substitution on MultAppTree
-- ---------------------------------------------------------------------------

-- | Classification of zero-usage substituted heads supported by 'substErasedMultAppTree'.
type ErasedSubstHead :: RArg -> Expr -> Entry -> Type
data ErasedSubstHead k0 e0 h where
    ESHType :: ErasedSubstHead k0 e0 (EType k)
    ESHCoer :: ErasedSubstHead k0 e0 (ECoer l r)
    ESHCoerR :: ErasedSubstHead k0 e0 (ECoerR l r)
    ESHSizeOrd :: ErasedSubstHead k0 e0 (ESizeOrd p)
    ESHLit ::
        foreach (l :: PrimLit) ->
        replE (cohEvidence k0 (ELit l)) :~: ELit l ->
        ErasedSubstHead k0 (ELit l) (ETerm (TPrim (litType l)))

-- | Shift an 'ErasedSubstHead' under one new binder.
shiftESH ::
    foreach (k0 :: RArg) (e0 :: Expr) ->
    ErasedSubstHead k0 e0 h ->
    ErasedSubstHead (shiftRArg Zero k0) (shiftE Zero e0) (shiftEntry Zero h)
shiftESH _ _ ESHType = ESHType
shiftESH _ _ ESHCoer = ESHCoer
shiftESH _ _ ESHCoerR = ESHCoerR
shiftESH _ _ ESHSizeOrd = ESHSizeOrd
shiftESH k0 (ELit l) (ESHLit _ eq) =
    case (shiftCohEvidence Zero k0 (ELit l), eq) of
        (Refl, Refl) -> ESHLit l Refl

-- | Extract the thickened index from 'Thick' as an 'Is' witness.
thickTarget :: foreach (x :: Nat) -> Thick c x y -> Is y
thickTarget (Succ y) ThZ = Is y
thickTarget Zero ThS0 = Is Zero
thickTarget (Succ x) (ThSS th) = case thickTarget x th of Is y -> Is (Succ y)

-- | Substitute a zero-usage head into a 'LitBranchForm' leaf.
substErasedBaseLeaf ::
    forall sig c g g' k0 e0 h e a d.
    foreach (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (e :: Expr) ->
    ErasedSubstHead k0 e0 h ->
    SubstAt sig c g g' k0 e0 h ->
    LitBranchForm e ->
    TypedUsageOk sig g e a d ->
    MultAppTree sig g' (substE c (cohEvidence k0 e0) e) (substTy c (cohEvidence k0 e0) a) (removeAt c (unshiftUsageCtx (subLevel (lenCtx g) c) d))
substErasedBaseLeaf c g g' k0 e0 (EVar x) esh sub (LitBranchVar _) use =
    let sl = substLen sub
        level = subLevel (lenCtx g) c
     in case use of
            TUOVar _ _ at -> case unshiftUsageCtxSingle level g x of
                Refl -> case lookupSubst g sub at of
                    LSHit eq -> case eq of
                        Refl -> case esh of
                            ESHLit _ replEq ->
                                case (thickEq x, replEq, removeAtSubstSingleHit c g g' sl) of
                                    (Refl, Refl, Refl) -> MultAppLeaf (ErasedBetaBase LitBranchValue) (TUOLit (Is g'))
                    LSMiss th at' -> case thickTarget x th of
                        Is y -> case (thickOf th, removeAtSubstSingleMiss c g g' sl th) of
                            (Refl, Refl) -> MultAppLeaf (ErasedBetaBase (LitBranchVar y)) (TUOVar (Is g') (Is y) at')
            TUOVarR _ _ at -> case unshiftUsageCtxSingle level g x of
                Refl -> case lookupSubst g sub at of
                    LSHit eq -> case eq of
                        Refl -> case esh of {}
                    LSMiss th at' -> case thickTarget x th of
                        Is y -> case (thickOf th, removeAtSubstSingleMiss c g g' sl th) of
                            (Refl, Refl) -> MultAppLeaf (ErasedBetaBase (LitBranchVar y)) (TUOVarR (Is g') (Is y) at')
            TUOVarTR _ _ at -> case unshiftUsageCtxSingle level g x of
                Refl -> case lookupSubst g sub at of
                    LSHit eq -> case eq of
                        Refl -> case esh of {}
                    LSMiss th at' -> case thickTarget x th of
                        Is y -> case (thickOf th, removeAtSubstSingleMiss c g g' sl th) of
                            (Refl, Refl) -> MultAppLeaf (ErasedBetaBase (LitBranchVar y)) (TUOVarTR (Is g') (Is y) at')
substErasedBaseLeaf c g g' _ _ (ELit _) _ sub LitBranchValue (TUOLit _) =
    let sl = substLen sub
     in case (unshiftUsageCtxZero (subLevel (lenCtx g) c) g, removeAtSubstZero c g g' sl) of
            (Refl, Refl) -> MultAppLeaf (ErasedBetaBase LitBranchValue) (TUOLit (Is g'))
substErasedBaseLeaf c g g' k0 e0 (EIntAdd _ a b) esh sub (LitBranchAdd fa fb) (TUOIntAdd ua ub) =
    let level = subLevel (lenCtx g) c
        ta = substErasedBaseLeaf c g g' k0 e0 a esh sub fa ua
        tb = substErasedBaseLeaf c g g' k0 e0 b esh sub fb ub
     in case (sameLenR (typedUsageLen ua), sameLenR (typedUsageLen ub)) of
            (Is da, Is db) ->
                case ( unshiftUsageCtxAdd level (scaleCtx MMany da) (scaleCtx MMany db)
                     , unshiftUsageCtxScale level MMany da
                     , unshiftUsageCtxScale level MMany db
                     , removeAtAddCtx c (sameLenTrans (sameLenSym (unshiftUsageCtxLen level (scaleCtxLen MMany (typedUsageLen ua)))) (unshiftUsageCtxLen level (scaleCtxLen MMany (typedUsageLen ub))))
                     , removeAtScaleCtx c MMany (unshiftUsageCtx level da)
                     , removeAtScaleCtx c MMany (unshiftUsageCtx level db)
                     ) of
                    (Refl, Refl, Refl, Refl, Refl, Refl) -> MultAppIntAdd ta tb

-- | Substitute a zero-usage head into an 'ErasedBetaForm' leaf.
substErasedLeaf ::
    forall sig c g g' k0 e0 h e a d.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (e :: Expr) ->
    ErasedSubstHead k0 e0 h ->
    SubstAt sig c g g' k0 e0 h ->
    ErasedBetaForm e ->
    TypedUsageOk sig g e a d ->
    MultAppTree sig g' (substE c (cohEvidence k0 e0) e) (substTy c (cohEvidence k0 e0) a) (removeAt c (unshiftUsageCtx (subLevel (lenCtx g) c) d))
substErasedLeaf _ c g g' k0 e0 e esh sub (ErasedBetaBase base) use =
    substErasedBaseLeaf c g g' k0 e0 e esh sub base use
substErasedLeaf sig c g g' k0 e0 (ETApp f t) esh sub (ErasedBetaTApp form) (TUOTApp use) =
    case erasedUseType g f form use of
        Is (TAll _ _ _ b) ->
            case ( substSubstTy Zero c LEZero (cohEvidence k0 e0) (typeRepl t) b
                 , substCohRepl c k0 e0 (CoRefl unitBody) (unreflect t)
                 , substUnreflect c k0 e0 t (erasedHitCanon esh (hitOf sub))
                 ) of
                (Refl, Refl, Refl) ->
                    MultAppType (substTy (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) b) (substErasedLeaf sig c g g' k0 e0 f esh sub form use)
substErasedLeaf sig c g g' k0 e0 (ECoApp f co) esh sub (ErasedBetaCoApp form) (TUOCoApp use) =
    case erasedUseType g f form use of
        Is (TCoArr _ _ _ _ b) ->
            case substSubstTy Zero c LEZero (cohEvidence k0 e0) (coerRepl co) b of
                Refl ->
                    MultAppCo (substTy (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) b) (substErasedLeaf sig c g g' k0 e0 f esh sub form use)
substErasedLeaf sig c g g' k0 e0 (ECoAppR f co) esh sub (ErasedBetaCoAppR form) (TUOCoAppR use) =
    case erasedUseType g f form use of
        Is (TCoArrR _ _ b) ->
            case substSubstTy Zero c LEZero (cohEvidence k0 e0) (repRepl co) b of
                Refl ->
                    MultAppRep (substTy (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) b) (substErasedLeaf sig c g g' k0 e0 f esh sub form use)
substErasedLeaf sig c g g' k0 e0 (ESizeOrdApp f _) esh sub (ErasedBetaOrderApp form) (TUOSizeOrdApp use) =
    MultAppOrder (substErasedLeaf sig c g g' k0 e0 f esh sub form use)

-- | Helper bundling the add+scale equality for binary nodes under 'unshiftUsageCtx' and 'removeAt'.
unshiftRemoveAddScale ::
    foreach (level :: Nat) (c :: Nat) (m :: Mult) ->
    SameLen g d1 ->
    SameLen g d2 ->
    removeAt c (unshiftUsageCtx level (addCtx d1 (scaleCtx m d2)))
        :~: addCtx (removeAt c (unshiftUsageCtx level d1)) (scaleCtx (unshiftMult level m) (removeAt c (unshiftUsageCtx level d2)))
unshiftRemoveAddScale level c m len1 len2 =
    case (sameLenR len1, sameLenR len2) of
        (Is d1, Is d2) ->
            case ( unshiftUsageCtxAdd level d1 (scaleCtx m d2)
                 , unshiftUsageCtxScale level m d2
                 , removeAtAddCtx c (sameLenTrans (sameLenSym (unshiftUsageCtxLen level len1)) (unshiftUsageCtxLen level (scaleCtxLen m len2)))
                 , removeAtScaleCtx c (unshiftMult level m) (unshiftUsageCtx level d2)
                 ) of
                (Refl, Refl, Refl, Refl) -> Refl

-- | Helper bundling the scaled-scrutinee + arms equality under 'unshiftUsageCtx' and 'removeAt'.
unshiftRemoveScaleAdd ::
    foreach (level :: Nat) (c :: Nat) (m :: Mult) ->
    SameLen g d1 ->
    SameLen g d2 ->
    removeAt c (unshiftUsageCtx level (addCtx (scaleCtx m d1) d2))
        :~: addCtx (scaleCtx (unshiftMult level m) (removeAt c (unshiftUsageCtx level d1))) (removeAt c (unshiftUsageCtx level d2))
unshiftRemoveScaleAdd level c m len1 len2 =
    case (sameLenR len1, sameLenR len2) of
        (Is d1, Is d2) ->
            case ( unshiftUsageCtxAdd level (scaleCtx m d1) d2
                 , unshiftUsageCtxScale level m d1
                 , removeAtAddCtx c (sameLenTrans (sameLenSym (unshiftUsageCtxLen level (scaleCtxLen m len1))) (unshiftUsageCtxLen level len2))
                 , removeAtScaleCtx c (unshiftMult level m) (unshiftUsageCtx level d1)
                 ) of
                (Refl, Refl, Refl, Refl) -> Refl

-- | Substitute a zero-usage non-multiplicity head across all 27 constructors of 'MultAppTree'.
substErasedMultAppTree ::
    forall a d h.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (e :: Expr) ->
    ErasedSubstHead k0 e0 h ->
    SubstAt sig c g g' k0 e0 h ->
    MultAppTree sig g e a d ->
    Maybe (MultAppTree sig g' (substE c (cohEvidence k0 e0) e) (substTy c (cohEvidence k0 e0) a) (removeAt c (unshiftUsageCtx (subLevel (lenCtx g) c) d)))
substErasedMultAppTree sig c g g' k0 e0 e esh sub tree =
    let sl = substLen sub
        level = subLevel (lenCtx g) c
     in case tree of
            MultAppLeaf form use -> Just (substErasedLeaf sig c g g' k0 e0 e esh sub form use)
            MultAppMatch _ -> case (unshiftUsageCtxZero level g, removeAtSubstZero c g g' sl) of
                (Refl, Refl) -> Just (MultAppMatch (Is g'))
            MultAppMultOne _ -> case (unshiftUsageCtxZero level g, removeAtSubstZero c g g' sl) of
                (Refl, Refl) -> Just (MultAppMultOne (Is g'))
            MultAppMultMany _ -> case (unshiftUsageCtxZero level g, removeAtSubstZero c g g' sl) of
                (Refl, Refl) -> Just (MultAppMultMany (Is g'))
            MultAppMultMul tp tq -> case e of
                EMultMul p q ->
                    case (substErasedMultAppTree sig c g g' k0 e0 p esh sub tp, substErasedMultAppTree sig c g g' k0 e0 q esh sub tq) of
                        (Just tp', Just tq') ->
                            let lp = typedUsageLen (multTreeUsage tp)
                                lq = typedUsageLen (multTreeUsage tq)
                             in case (sameLenR lp, sameLenR lq) of
                                    (Is dp, Is dq) ->
                                        case (unshiftUsageCtxAdd level dp dq, removeAtAddCtx c (sameLenTrans (sameLenSym (unshiftUsageCtxLen level lp)) (unshiftUsageCtxLen level lq))) of
                                            (Refl, Refl) -> Just (MultAppMultMul tp' tq')
                        _ -> Nothing
            MultAppIntAdd ta tb -> case e of
                EIntAdd _ a b ->
                    case (substErasedMultAppTree sig c g g' k0 e0 a esh sub ta, substErasedMultAppTree sig c g g' k0 e0 b esh sub tb) of
                        (Just ta', Just tb') ->
                            let la = typedUsageLen (multTreeUsage ta)
                                lb = typedUsageLen (multTreeUsage tb)
                             in case (sameLenR la, sameLenR lb) of
                                    (Is da, Is db) ->
                                        case ( unshiftUsageCtxAdd level (scaleCtx MMany da) (scaleCtx MMany db)
                                             , unshiftUsageCtxScale level MMany da
                                             , unshiftUsageCtxScale level MMany db
                                             , removeAtAddCtx c (sameLenTrans (sameLenSym (unshiftUsageCtxLen level (scaleCtxLen MMany la))) (unshiftUsageCtxLen level (scaleCtxLen MMany lb)))
                                             , removeAtScaleCtx c MMany (unshiftUsageCtx level da)
                                             , removeAtScaleCtx c MMany (unshiftUsageCtx level db)
                                             ) of
                                            (Refl, Refl, Refl, Refl, Refl, Refl) -> Just (MultAppIntAdd ta' tb')
                        _ -> Nothing
            MultAppNode p grade _ mp tf tx -> case e of
                EApp f x -> case substLenEq sl of
                    Refl -> case substNonMultGrade @(cohEvidence k0 e0) (lenCtx g') c p grade (substLenLe sl) mp of
                        Just mp' ->
                            case ( checkScopedMult (lenCtx g') (substTy c (cohEvidence k0 e0) p) mp'
                                 , substErasedMultAppTree sig c g g' k0 e0 f esh sub tf
                                 , substErasedMultAppTree sig c g g' k0 e0 x esh sub tx
                                 ) of
                                (Just scoped, Just tf', Just tx') ->
                                    case unshiftRemoveAddScale (subLevel (Succ (lenCtx g')) c) c grade (typedUsageLen (multTreeUsage tf)) (typedUsageLen (multTreeUsage tx)) of
                                        Refl -> Just (MultAppNode (substTy c (cohEvidence k0 e0) p) (unshiftMult (subLevel (Succ (lenCtx g')) c) grade) scoped mp' tf' tx')
                                _ -> Nothing
                        Nothing -> Nothing
            MultAppRetained p grade b _ mp tf tx -> case e of
                EApp f x -> case substLenEq sl of
                    Refl -> case substNonMultGrade @(cohEvidence k0 e0) (lenCtx g') c p grade (substLenLe sl) mp of
                        Just mp' ->
                            case ( checkScopedMult (lenCtx g') (substTy c (cohEvidence k0 e0) p) mp'
                                 , substSubstTy Zero c LEZero (cohEvidence k0 e0) (termRepl x) b
                                 , substReflect c k0 e0 x
                                 , substErasedMultAppTree sig c g g' k0 e0 f esh sub tf
                                 , substErasedMultAppTree sig c g g' k0 e0 x esh sub tx
                                 ) of
                                (Just scoped, Refl, Refl, Just tf', Just tx') ->
                                    case unshiftRemoveAddScale (subLevel (Succ (lenCtx g')) c) c grade (typedUsageLen (multTreeUsage tf)) (typedUsageLen (multTreeUsage tx)) of
                                        Refl ->
                                            Just
                                                ( MultAppRetained
                                                    (substTy c (cohEvidence k0 e0) p)
                                                    (unshiftMult (subLevel (Succ (lenCtx g')) c) grade)
                                                    (substTy (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) b)
                                                    scoped
                                                    mp'
                                                    tf'
                                                    tx'
                                                )
                                _ -> Nothing
                        Nothing -> Nothing
            MultAppType b tf -> case e of
                ETApp f u ->
                    case ( substSubstTy Zero c LEZero (cohEvidence k0 e0) (typeRepl u) b
                         , substCohRepl c k0 e0 (CoRefl unitBody) (unreflect u)
                         , substUnreflect c k0 e0 u (erasedHitCanon esh (hitOf sub))
                         , substErasedMultAppTree sig c g g' k0 e0 f esh sub tf
                         ) of
                        (Refl, Refl, Refl, Just tf') ->
                            Just (MultAppType (substTy (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) b) tf')
                        _ -> Nothing
            MultAppCo b tf -> case e of
                ECoApp f co ->
                    case (substSubstTy Zero c LEZero (cohEvidence k0 e0) (coerRepl co) b, substErasedMultAppTree sig c g g' k0 e0 f esh sub tf) of
                        (Refl, Just tf') -> Just (MultAppCo (substTy (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) b) tf')
                        _ -> Nothing
            MultAppRep b tf -> case e of
                ECoAppR f co ->
                    case (substSubstTy Zero c LEZero (cohEvidence k0 e0) (repRepl co) b, substErasedMultAppTree sig c g g' k0 e0 f esh sub tf) of
                        (Refl, Just tf') -> Just (MultAppRep (substTy (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) b) tf')
                        _ -> Nothing
            MultAppOrder tf -> case e of
                ESizeOrdApp f _ -> case substErasedMultAppTree sig c g g' k0 e0 f esh sub tf of
                    Just tf' -> Just (MultAppOrder tf')
                    Nothing -> Nothing
            MultAppLam p grade h2 dom r kp mp child headBound -> case e of
                ELam _ _ _ body -> case substLenEq sl of
                    Refl -> case substNonMultGrade @(cohEvidence k0 e0) (lenCtx g') c p grade (substLenLe sl) mp of
                        Just mp' ->
                            case (shiftCohEvidence Zero k0 e0, substSubstTy Zero c LEZero (cohEvidence k0 e0) (coerRepl (CoRefl unitBody)) r) of
                                (Refl, Refl) ->
                                    case substErasedMultAppTree sig (Succ c) (ETerm dom : g) (substEntry c (cohEvidence k0 e0) (ETerm dom) : g') (shiftRArg Zero k0) (shiftE Zero e0) body (shiftESH k0 e0 esh) (under sig c g' sub) child of
                                        Just child' ->
                                            Just
                                                ( MultAppLam
                                                    (substTy c (cohEvidence k0 e0) p)
                                                    (unshiftMult level grade)
                                                    (substTy c (cohEvidence k0 e0) h2)
                                                    (substTy c (cohEvidence k0 e0) dom)
                                                    (substTy (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) r)
                                                    (DepSubst.kindSubst sig c g g' k0 e0 p sub kp)
                                                    mp'
                                                    child'
                                                    (subUsageUnshift level headBound)
                                                )
                                        Nothing -> Nothing
                        Nothing -> Nothing
            MultAppLamR p grade dom r kp mp child headBound -> case e of
                ELamR tm vis _ _ body -> case substLenEq sl of
                    Refl -> case substNonMultGrade @(cohEvidence k0 e0) (lenCtx g') c p grade (substLenLe sl) mp of
                        Just mp' ->
                            case (shiftCohEvidence Zero k0 e0, substRetFun c (cohEvidence k0 e0) tm vis p dom r) of
                                (Refl, Refl) ->
                                    case substErasedMultAppTree sig (Succ c) (ERet dom : g) (substEntry c (cohEvidence k0 e0) (ERet dom) : g') (shiftRArg Zero k0) (shiftE Zero e0) body (shiftESH k0 e0 esh) (under sig c g' sub) child of
                                        Just child' ->
                                            Just
                                                ( MultAppLamR
                                                    (substTy c (cohEvidence k0 e0) p)
                                                    (unshiftMult level grade)
                                                    (substTy c (cohEvidence k0 e0) dom)
                                                    (substTy (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) r)
                                                    (DepSubst.kindSubst sig c g g' k0 e0 p sub kp)
                                                    mp'
                                                    child'
                                                    (subUsageUnshift level headBound)
                                                )
                                        Nothing -> Nothing
                        Nothing -> Nothing
            MultAppTLam child headBound -> case e of
                ETLam _ k body -> case shiftCohEvidence Zero k0 e0 of
                    Refl ->
                        case substErasedMultAppTree sig (Succ c) (EType k : g) (substEntry c (cohEvidence k0 e0) (EType k) : g') (shiftRArg Zero k0) (shiftE Zero e0) body (shiftESH k0 e0 esh) (under sig c g' sub) child of
                            Just child' -> Just (MultAppTLam child' (subUsageUnshift level headBound))
                            Nothing -> Nothing
            MultAppCoLam (Is k1) (Is k2) child headBound -> case e of
                ECoLam l r body -> case shiftCohEvidence Zero k0 e0 of
                    Refl ->
                        case substErasedMultAppTree sig (Succ c) (ECoer l r : g) (substEntry c (cohEvidence k0 e0) (ECoer l r) : g') (shiftRArg Zero k0) (shiftE Zero e0) body (shiftESH k0 e0 esh) (under sig c g' sub) child of
                            Just child' -> Just (MultAppCoLam (Is (substKind c (cohEvidence k0 e0) k1)) (Is (substKind c (cohEvidence k0 e0) k2)) child' (subUsageUnshift level headBound))
                            Nothing -> Nothing
            MultAppRepLam child headBound -> case e of
                ECoLamR l r body -> case shiftCohEvidence Zero k0 e0 of
                    Refl ->
                        case substErasedMultAppTree sig (Succ c) (ECoerR l r : g) (substEntry c (cohEvidence k0 e0) (ECoerR l r) : g') (shiftRArg Zero k0) (shiftE Zero e0) body (shiftESH k0 e0 esh) (under sig c g' sub) child of
                            Just child' -> Just (MultAppRepLam child' (subUsageUnshift level headBound))
                            Nothing -> Nothing
            MultAppOrderLam r child headBound -> case e of
                ESizeOrdLam p body ->
                    case (shiftCohEvidence Zero k0 e0, shiftSubstTy Zero c LEZero (cohEvidence k0 e0) r) of
                        (Refl, Refl) ->
                            case substErasedMultAppTree sig (Succ c) (ESizeOrd p : g) (substEntry c (cohEvidence k0 e0) (ESizeOrd p) : g') (shiftRArg Zero k0) (shiftE Zero e0) body (shiftESH k0 e0 esh) (under sig c g' sub) child of
                                Just child' -> Just (MultAppOrderLam (substTy c (cohEvidence k0 e0) r) child' (subUsageUnshift level headBound))
                                Nothing -> Nothing
            MultAppCon decl ctor slotsTree -> case e of
                ECon dc _ ts _ xs kos es ->
                    case algConsVal sig decl of
                        Is cs -> case lookupVal cs ctor of
                            Is (MkCon slots) ->
                                case ( substApplyTyArgs c (cohEvidence k0 e0) (TCon dc) ts
                                     , substRevTys c (cohEvidence k0 e0) ts
                                     , substTyArgs c (cohEvidence k0 e0) (revTys ts)
                                     ) of
                                    (Refl, Refl, Refl) ->
                                        case substErasedMultSlots sig c g g' k0 e0 slots xs kos es (tyArgs (revTys ts)) esh sub slotsTree of
                                            Just slots' -> Just (MultAppCon decl ctor slots')
                                            Nothing -> Nothing
            MultAppSolo fieldTree -> case e of
                ESolo field -> case substErasedMultAppTree sig c g g' k0 e0 field esh sub fieldTree of
                    Just field' -> Just (MultAppSolo field')
                    Nothing -> Nothing
            MultAppCaseSolo _ _ solo parsed prodTree armTree -> case e of
                ECaseSolo producer arm ->
                    case (substErasedMultAppTree sig c g g' k0 e0 producer esh sub prodTree, substErasedMultAppTree sig c g g' k0 e0 arm esh sub armTree) of
                        (Just prod', Just arm') -> case solo of
                            SoloOne -> case parsed of
                                MOOne -> case unshiftRemoveAddScale level c MOne (typedUsageLen (multTreeUsage armTree)) (typedUsageLen (multTreeUsage prodTree)) of
                                    Refl -> Just (MultAppCaseSolo TMultOne MOne SoloOne MOOne prod' arm')
                            SoloMany -> case parsed of
                                MOMany -> case unshiftRemoveAddScale level c MMany (typedUsageLen (multTreeUsage armTree)) (typedUsageLen (multTreeUsage prodTree)) of
                                    Refl -> Just (MultAppCaseSolo TMultMany MMany SoloMany MOMany prod' arm')
                        _ -> Nothing
            MultAppMatchCase grade scrutTree yesTree noTree -> case e of
                ECaseMatch scrut _ matched unmatched ->
                    case ( substErasedMultAppTree sig c g g' k0 e0 scrut esh sub scrutTree
                         , substErasedMultAppTree sig c g g' k0 e0 matched esh sub yesTree
                         , substErasedMultAppTree sig c g g' k0 e0 unmatched esh sub noTree
                         ) of
                        (Just scrut', Just yes', Just no') ->
                            let ls = typedUsageLen (multTreeUsage scrutTree)
                                lm = typedUsageLen (multTreeUsage yesTree)
                                lu = typedUsageLen (multTreeUsage noTree)
                             in case (sameLenR lm, sameLenR lu) of
                                    (Is dm, Is du) ->
                                        case ( unshiftRemoveScaleAdd level c grade ls (supCtxLen lm lu)
                                             , unshiftUsageCtxSup level dm du
                                             , removeAtSupCtx c (sameLenTrans (sameLenSym (unshiftUsageCtxLen level lm)) (unshiftUsageCtxLen level lu))
                                             ) of
                                            (Refl, Refl, Refl) -> Just (MultAppMatchCase (unshiftMult level grade) scrut' yes' no')
                        _ -> Nothing
            MultAppLitCase p grade scrutTree armsTree -> case e of
                ECaseLit scrut r _ arms def ->
                    case ( substErasedMultAppTree sig c g g' k0 e0 scrut esh sub scrutTree
                         , substErasedMultLitArms sig c g g' k0 e0 p r arms def esh sub armsTree
                         ) of
                        (Just scrut', Just arms') ->
                            case unshiftRemoveScaleAdd level c grade (typedUsageLen (multTreeUsage scrutTree)) (typedLitAltsUsageLen (multLitArmsUsage armsTree)) of
                                Refl -> Just (MultAppLitCase p (unshiftMult level grade) scrut' arms')
                        _ -> Nothing
            MultAppOrdCase q grade dc cs ts hr kp parsed decl scrutTree armsTree -> case e of
                ECase _ scrut r alts -> case substLenEq sl of
                    Refl -> case substNonMultGrade @(cohEvidence k0 e0) (lenCtx g') c q grade (substLenLe sl) parsed of
                        Just parsed' -> case substApplyTyArgs c (cohEvidence k0 e0) (TCon dc) ts of
                            Refl ->
                                case ( substErasedMultAppTree sig c g g' k0 e0 scrut esh sub scrutTree
                                     , substErasedMultOrdArms sig c g g' k0 e0 q cs ts hr r alts esh sub armsTree
                                     ) of
                                    (Just scrut', Just arms') ->
                                        case unshiftRemoveScaleAdd (subLevel (Succ (lenCtx g')) c) c grade (typedUsageLen (multTreeUsage scrutTree)) (typedAltsUsageLen (multOrdArmsUsage armsTree)) of
                                            Refl ->
                                                Just
                                                    ( MultAppOrdCase
                                                        (substTy c (cohEvidence k0 e0) q)
                                                        (unshiftMult (subLevel (Succ (lenCtx g')) c) grade)
                                                        dc
                                                        cs
                                                        (substTys c (cohEvidence k0 e0) ts)
                                                        (substTy c (cohEvidence k0 e0) hr)
                                                        (DepSubst.kindSubst sig c g g' k0 e0 q sub kp)
                                                        parsed'
                                                        decl
                                                        scrut'
                                                        arms'
                                                    )
                                    _ -> Nothing
                        Nothing -> Nothing
            MultAppRetainedCase q grade dc cs ts kp parsed decl scrutTree armsTree -> case e of
                ECaseR _ idx scrut _ r alts -> case substLenEq sl of
                    Refl -> case substNonMultGrade @(cohEvidence k0 e0) (lenCtx g') c q grade (substLenLe sl) parsed of
                        Just parsed' -> case substApplyTyArgs c (cohEvidence k0 e0) (TCon dc) ts of
                            Refl ->
                                case ( substErasedMultAppTree sig c g g' k0 e0 scrut esh sub scrutTree
                                     , substErasedMultRetainedArms @_ @Zero sig c g g' k0 e0 q cs ts idx r alts esh sub armsTree
                                     ) of
                                    (Just scrut', Just arms') ->
                                        case unshiftRemoveScaleAdd (subLevel (Succ (lenCtx g')) c) c grade (typedUsageLen (multTreeUsage scrutTree)) (typedAltsRUsageLen (multRetainedArmsUsage armsTree)) of
                                            Refl ->
                                                Just
                                                    ( MultAppRetainedCase
                                                        (substTy c (cohEvidence k0 e0) q)
                                                        (unshiftMult (subLevel (Succ (lenCtx g')) c) grade)
                                                        dc
                                                        cs
                                                        (substTys c (cohEvidence k0 e0) ts)
                                                        (DepSubst.kindSubst sig c g g' k0 e0 q sub kp)
                                                        parsed'
                                                        decl
                                                        scrut'
                                                        arms'
                                                    )
                                    _ -> Nothing
                        Nothing -> Nothing
            MultAppLet p grade dom r kp mp rhsTree bodyTree headBound index -> case e of
                ELet _ _ rhs body -> case substLenEq sl of
                    Refl -> case substNonMultGrade @(cohEvidence k0 e0) (lenCtx g') c p grade (substLenLe sl) mp of
                        Just mp' ->
                            case (shiftCohEvidence Zero k0 e0, substSubstTy Zero c LEZero (cohEvidence k0 e0) (coerRepl (CoRefl unitBody)) r) of
                                (Refl, Refl) ->
                                    case ( substErasedMultAppTree sig c g g' k0 e0 rhs esh sub rhsTree
                                         , substErasedMultAppTree sig (Succ c) (ETerm dom : g) (substEntry c (cohEvidence k0 e0) (ETerm dom) : g') (shiftRArg Zero k0) (shiftE Zero e0) body (shiftESH k0 e0 esh) (under sig c g' sub) bodyTree
                                         ) of
                                        (Just rhs', Just body') -> case typedUsageLen (multTreeUsage bodyTree) of
                                            SameLenCons _ _ lenBody ->
                                                case unshiftRemoveAddScale (subLevel (Succ (lenCtx g')) c) c grade lenBody (typedUsageLen (multTreeUsage rhsTree)) of
                                                    Refl ->
                                                        Just
                                                            ( MultAppLet
                                                                (substTy c (cohEvidence k0 e0) p)
                                                                (unshiftMult (subLevel (Succ (lenCtx g')) c) grade)
                                                                (substTy c (cohEvidence k0 e0) dom)
                                                                (substTy (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) r)
                                                                (DepSubst.kindSubst sig c g g' k0 e0 p sub kp)
                                                                mp'
                                                                rhs'
                                                                body'
                                                                (subUsageUnshift (subLevel (Succ (lenCtx g')) c) headBound)
                                                                (letIndexSubst c (cohEvidence k0 e0) p body index)
                                                            )
                                        _ -> Nothing
                        Nothing -> Nothing
            MultAppFix a child -> case e of
                EFix _ body ->
                    case (shiftCohEvidence Zero k0 e0, shiftSubstTy Zero c LEZero (cohEvidence k0 e0) a) of
                        (Refl, Refl) ->
                            case substErasedMultAppTree sig (Succ c) (ETerm a : g) (substEntry c (cohEvidence k0 e0) (ETerm a) : g') (shiftRArg Zero k0) (shiftE Zero e0) body (shiftESH k0 e0 esh) (under sig c g' sub) child of
                                Just child' -> case typedUsageLen (multTreeUsage child) of
                                    SameLenCons _ _ lenE -> case sameLenR lenE of
                                        Is de ->
                                            case (unshiftUsageCtxScale level MMany de, removeAtScaleCtx c MMany (unshiftUsageCtx level de)) of
                                                (Refl, Refl) -> Just (MultAppFix (substTy c (cohEvidence k0 e0) a) child')
                                Nothing -> Nothing
            MultAppAbsurd co apart bf len -> case e of
                EAbsurd _ witness ->
                    Just
                        ( MultAppAbsurd
                            (coSubst sig c g g' k0 e0 witness sub co)
                            (apartSubst @c @(cohEvidence k0 e0) apart)
                            (removeAtBF c (unshiftUsageCtxBF level bf))
                            (removeAtSubstLen c g' sl (unshiftUsageCtxLen level len))
                        )
            MultAppCast co child -> case e of
                ECast body witness -> case substErasedMultAppTree sig c g g' k0 e0 body esh sub child of
                    Just child' -> Just (MultAppCast (coSubst sig c g g' k0 e0 witness sub co) child')
                    Nothing -> Nothing
            MultAppCastR rco child -> case e of
                ECastR body witness -> case substErasedMultAppTree sig c g g' k0 e0 body esh sub child of
                    Just child' -> Just (MultAppCastR (rcoSubst sig c g g' k0 e0 witness sub rco) child')
                    Nothing -> Nothing
            MultAppSubMult sm child -> case e of
                ESubMult body witness -> case substErasedMultAppTree sig c g g' k0 e0 body esh sub child of
                    Just child' -> Just (MultAppSubMult (DepSubst.subMultSubst sig c g g' k0 e0 witness sub sm) child')
                    Nothing -> Nothing

-- | Substitute a zero-usage head through constructor 'MultSlots'.
substErasedMultSlots ::
    forall delta h.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (env :: List Arg) ->
    ErasedSubstHead k0 e0 h ->
    SubstAt sig c g g' k0 e0 h ->
    MultSlots sig g slots xs kos es env delta ->
    Maybe (MultSlots sig g' slots (substTys c (cohEvidence k0 e0) xs) (substRArgs c (cohEvidence k0 e0) kos) (substEs c (cohEvidence k0 e0) es) (substArgs c (cohEvidence k0 e0) env) (removeAt c (unshiftUsageCtx (subLevel (lenCtx g) c) delta)))
substErasedMultSlots sig c g g' k0 e0 slots xs kos es env esh sub sTree =
    let sl = substLen sub
        level = subLevel (lenCtx g) c
     in case sTree of
            MultSlotsNil _ -> case (unshiftUsageCtxZero level g, removeAtSubstZero c g g' sl) of
                (Refl, Refl) -> Just (MultSlotsNil (Is g'))
            MultSlotsEx rest -> case slots of
                SEx _ : slots' -> case xs of
                    x : xs' ->
                        case substErasedMultSlots sig c g g' k0 e0 slots' xs' kos es (ArgTy x : env) esh sub rest of
                            Just rest' -> Just (MultSlotsEx rest')
                            Nothing -> Nothing
            MultSlotsEq rest -> case slots of
                SEq _ _ (MkEqn _ _) : slots' -> case kos of
                    RANom ko : kos' ->
                        case substErasedMultSlots sig c g g' k0 e0 slots' xs kos' es (ArgCo ko : env) esh sub rest of
                            Just rest' -> Just (MultSlotsEq rest')
                            Nothing -> Nothing
            MultSlotsEqR rest -> case slots of
                SEqR (MkEqn _ _) : slots' -> case kos of
                    RARep _ : kos' ->
                        case substErasedMultSlots sig c g g' k0 e0 slots' xs kos' es env esh sub rest of
                            Just rest' -> Just (MultSlotsEqR rest')
                            Nothing -> Nothing
            MultSlotsSizeOrd rest -> case slots of
                SSizeOrd _ _ _ _ : slots' -> case kos of
                    RASizeOrd _ : kos' ->
                        case substErasedMultSlots sig c g g' k0 e0 slots' xs kos' es env esh sub rest of
                            Just rest' -> Just (MultSlotsSizeOrd rest')
                            Nothing -> Nothing
            MultSlotsPrim eTree rest -> case slots of
                SPrimField _ : slots' -> case es of
                    e : es' ->
                        case ( substErasedMultAppTree sig c g g' k0 e0 e esh sub eTree
                             , substErasedMultSlots sig c g g' k0 e0 slots' xs kos es' env esh sub rest
                             ) of
                            (Just e', Just rest') ->
                                case unshiftRemoveScaleAdd level c MMany (typedUsageLen (multTreeUsage eTree)) (typedSlotsUsageLen (multSlotsUsage rest)) of
                                    Refl -> Just (MultSlotsPrim e' rest')
                            _ -> Nothing
            MultSlotsField grade _ mp eTree rest -> case slots of
                SField fieldMp fieldTy : slots' -> case es of
                    e : es' -> case substLenEq sl of
                        Refl ->
                            let canon = erasedHitCanon esh (hitOf sub)
                             in case ( substParamsDUTy Zero c k0 e0 canon env fieldMp
                                     , substParamsDUTy Zero c k0 e0 canon env fieldTy
                                     , substReflect c k0 e0 e
                                     ) of
                                    (Refl, Refl, Refl) ->
                                        case substNonMultGrade @(cohEvidence k0 e0) (lenCtx g') c (substParamsD Zero env fieldMp) grade (substLenLe sl) mp of
                                            Just mp' ->
                                                case ( checkScopedMult (lenCtx g') (substParamsD Zero (substArgs c (cohEvidence k0 e0) env) fieldMp) mp'
                                                     , substErasedMultAppTree sig c g g' k0 e0 e esh sub eTree
                                                     , substErasedMultSlots sig c g g' k0 e0 slots' xs kos es' (ArgTy (reflect e) : env) esh sub rest
                                                     ) of
                                                    (Just scoped, Just e', Just rest') ->
                                                        case unshiftRemoveScaleAdd (subLevel (Succ (lenCtx g')) c) c grade (typedUsageLen (multTreeUsage eTree)) (typedSlotsUsageLen (multSlotsUsage rest)) of
                                                            Refl ->
                                                                Just
                                                                    ( MultSlotsField
                                                                        (unshiftMult (subLevel (Succ (lenCtx g')) c) grade)
                                                                        scoped
                                                                        mp'
                                                                        e'
                                                                        rest'
                                                                    )
                                                    _ -> Nothing
                                            Nothing -> Nothing

-- | Substitute a zero-usage head through literal case arms 'MultLitArms'.
substErasedMultLitArms ::
    forall q ks d h.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (p :: PrimTy) (r :: Ty) (arms :: List Expr) (def :: Expr) ->
    ErasedSubstHead k0 e0 h ->
    SubstAt sig c g g' k0 e0 h ->
    MultLitArms sig g p q ks arms def r d ->
    Maybe (MultLitArms sig g' p (unshiftMult (subLevel (lenCtx g) c) q) ks (substEs (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) arms) (substE (Succ c) (shiftRepl Zero (cohEvidence k0 e0)) def) (substTy c (cohEvidence k0 e0) r) (removeAt c (unshiftUsageCtx (subLevel (lenCtx g) c) d)))
substErasedMultLitArms sig c g g' k0 e0 p r arms def esh sub litTree =
    let level = subLevel (lenCtx g) c
     in case (shiftCohEvidence Zero k0 e0, shiftSubstTy Zero c LEZero (cohEvidence k0 e0) r) of
            (Refl, Refl) -> case litTree of
                MultLitDefault defTree headBound ->
                    case substErasedMultAppTree sig (Succ c) (ETerm (TPrim p) : g) (ETerm (TPrim p) : g') (shiftRArg Zero k0) (shiftE Zero e0) def (shiftESH k0 e0 esh) (under sig c g' sub) defTree of
                        Just def' -> Just (MultLitDefault def' (subUsageUnshift level headBound))
                        Nothing -> Nothing
                MultLitArm armTree headBound rest -> case arms of
                    arm : arms' ->
                        case ( substErasedMultAppTree sig (Succ c) (ETerm (TPrim p) : g) (ETerm (TPrim p) : g') (shiftRArg Zero k0) (shiftE Zero e0) arm (shiftESH k0 e0 esh) (under sig c g' sub) armTree
                             , substErasedMultLitArms sig c g g' k0 e0 p r arms' def esh sub rest
                             ) of
                            (Just arm', Just rest') -> case typedUsageLen (multTreeUsage armTree) of
                                SameLenCons _ _ lenA ->
                                    let lenR = typedLitAltsUsageLen (multLitArmsUsage rest)
                                     in case (sameLenR lenA, sameLenR lenR) of
                                            (Is da, Is dr) ->
                                                case (unshiftUsageCtxSup level da dr, removeAtSupCtx c (sameLenTrans (sameLenSym (unshiftUsageCtxLen level lenA)) (unshiftUsageCtxLen level lenR))) of
                                                    (Refl, Refl) -> Just (MultLitArm arm' (subUsageUnshift level headBound) rest')
                            _ -> Nothing

-- | Substitute a zero-usage head through ordinary case arms 'MultOrdArms'.
substErasedMultOrdArms ::
    forall d h.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (q :: Ty) (cs :: List Con) (ts :: List Ty) (hr :: Ty) (r :: Ty) (alts :: List Expr) ->
    ErasedSubstHead k0 e0 h ->
    SubstAt sig c g g' k0 e0 h ->
    MultOrdArms sig g q alts cs ts hr r d ->
    Maybe (MultOrdArms sig g' (substTy c (cohEvidence k0 e0) q) (substEs c (cohEvidence k0 e0) alts) cs (substTys c (cohEvidence k0 e0) ts) (substTy c (cohEvidence k0 e0) hr) (substTy c (cohEvidence k0 e0) r) (removeAt c (unshiftUsageCtx (subLevel (lenCtx g) c) d)))
substErasedMultOrdArms sig c g g' k0 e0 q cs ts hr r alts esh sub armsTree =
    let sl = substLen sub
        level = subLevel (lenCtx g) c
        canon = erasedHitCanon esh (hitOf sub)
     in case armsTree of
            MultOrdEmpty bf len ->
                Just (MultOrdEmpty (removeAtBF c (unshiftUsageCtxBF level bf)) (removeAtSubstLen c g' sl (unshiftUsageCtxLen level len)))
            MultOrdOne sm armTree -> case cs of
                MkCon slots : [] -> case alts of
                    alt : [] -> case slotMultsPis q slots (tyArgs (revTys ts)) sm of
                        Is pis ->
                            case ( substRevTys c (cohEvidence k0 e0) ts
                                 , substTyArgs c (cohEvidence k0 e0) (revTys ts)
                                 , substGAltTyH c k0 e0 canon slots pis (revTys ts) hr r
                                 ) of
                                (Refl, Refl, Refl) ->
                                    case substErasedMultAppTree sig c g g' k0 e0 alt esh sub armTree of
                                        Just arm' ->
                                            Just (MultOrdOne (substSlotMultsOk c k0 e0 canon q slots (tyArgs (revTys ts)) sm) arm')
                                        Nothing -> Nothing
            MultOrdCons sm armTree rest -> case cs of
                MkCon slots : cs' -> case alts of
                    alt : alts' -> case slotMultsPis q slots (tyArgs (revTys ts)) sm of
                        Is pis ->
                            case ( substRevTys c (cohEvidence k0 e0) ts
                                 , substTyArgs c (cohEvidence k0 e0) (revTys ts)
                                 , substGAltTyH c k0 e0 canon slots pis (revTys ts) hr r
                                 ) of
                                (Refl, Refl, Refl) ->
                                    case ( substErasedMultAppTree sig c g g' k0 e0 alt esh sub armTree
                                         , substErasedMultOrdArms sig c g g' k0 e0 q cs' ts hr r alts' esh sub rest
                                         ) of
                                        (Just arm', Just rest') ->
                                            let lenA = typedUsageLen (multTreeUsage armTree)
                                                lenR = typedAltsUsageLen (multOrdArmsUsage rest)
                                             in case (sameLenR lenA, sameLenR lenR) of
                                                    (Is da, Is dr) ->
                                                        case (unshiftUsageCtxSup level da dr, removeAtSupCtx c (sameLenTrans (sameLenSym (unshiftUsageCtxLen level lenA)) (unshiftUsageCtxLen level lenR))) of
                                                            (Refl, Refl) ->
                                                                Just (MultOrdCons (substSlotMultsOk c k0 e0 canon q slots (tyArgs (revTys ts)) sm) arm' rest')
                                        _ -> Nothing

-- | Substitute a zero-usage head through retained case arms 'MultRetainedArms'.
substErasedMultRetainedArms ::
    forall d j da h.
    foreach (sig :: Sig) (c :: Nat) (g :: List Entry) (g' :: List Entry) (k0 :: RArg) (e0 :: Expr) (q :: Ty) (cs :: List Con) (ts :: List Ty) (idx :: Ty) (r :: Ty) (alts :: List Expr) ->
    ErasedSubstHead k0 e0 h ->
    SubstAt sig c g g' k0 e0 h ->
    MultRetainedArms sig g q alts cs ts idx d j r da ->
    Maybe (MultRetainedArms sig g' (substTy c (cohEvidence k0 e0) q) (substEs c (cohEvidence k0 e0) alts) cs (substTys c (cohEvidence k0 e0) ts) (substTy c (cohEvidence k0 e0) idx) d j (substTy c (cohEvidence k0 e0) r) (removeAt c (unshiftUsageCtx (subLevel (lenCtx g) c) da)))
substErasedMultRetainedArms sig c g g' k0 e0 q cs ts idx r alts esh sub armsTree =
    let sl = substLen sub
        level = subLevel (lenCtx g) c
        canon = erasedHitCanon esh (hitOf sub)
     in case armsTree of
            MultRetainedEmpty bf len ->
                Just (MultRetainedEmpty (removeAtBF c (unshiftUsageCtxBF level bf)) (removeAtSubstLen c g' sl (unshiftUsageCtxLen level len)))
            MultRetainedOne fo fm armTree -> case cs of
                MkCon slots : [] -> case alts of
                    alt : [] -> case fieldsMultsVal slots fo of
                        Is2 mpis fs -> case fieldMultsPis q mpis (tyArgs (revTys ts)) fm of
                            Is pis ->
                                case ( substRevTys c (cohEvidence k0 e0) ts
                                     , substTyArgs c (cohEvidence k0 e0) (revTys ts)
                                     , substAltTy @d @j c k0 e0 canon pis fs (tyArgs (revTys ts)) idx ts r []
                                     ) of
                                    (Refl, Refl, Refl) ->
                                        case substErasedMultAppTree sig c g g' k0 e0 alt esh sub armTree of
                                            Just arm' ->
                                                Just (MultRetainedOne fo (substFieldMultsOk c k0 e0 canon q mpis (tyArgs (revTys ts)) fm) arm')
                                            Nothing -> Nothing
            MultRetainedCons fo fm armTree rest -> case cs of
                MkCon slots : cs' -> case alts of
                    alt : alts' -> case fieldsMultsVal slots fo of
                        Is2 mpis fs -> case fieldMultsPis q mpis (tyArgs (revTys ts)) fm of
                            Is pis ->
                                case ( substRevTys c (cohEvidence k0 e0) ts
                                     , substTyArgs c (cohEvidence k0 e0) (revTys ts)
                                     , substAltTy @d @j c k0 e0 canon pis fs (tyArgs (revTys ts)) idx ts r []
                                     ) of
                                    (Refl, Refl, Refl) ->
                                        case ( substErasedMultAppTree sig c g g' k0 e0 alt esh sub armTree
                                             , substErasedMultRetainedArms @d @(Succ j) sig c g g' k0 e0 q cs' ts idx r alts' esh sub rest
                                             ) of
                                            (Just arm', Just rest') ->
                                                let lenA = typedUsageLen (multTreeUsage armTree)
                                                    lenR = typedAltsRUsageLen (multRetainedArmsUsage rest)
                                                 in case (sameLenR lenA, sameLenR lenR) of
                                                        (Is da, Is dr) ->
                                                            case (unshiftUsageCtxSup level da dr, removeAtSupCtx c (sameLenTrans (sameLenSym (unshiftUsageCtxLen level lenA)) (unshiftUsageCtxLen level lenR))) of
                                                                (Refl, Refl) ->
                                                                    Just (MultRetainedCons fo (substFieldMultsOk c k0 e0 canon q mpis (tyArgs (revTys ts)) fm) arm' rest')
                                            _ -> Nothing
            MultRetainedOneGadt grs sm armTree -> case cs of
                MkCon slots : [] -> case alts of
                    alt : [] -> case slotMultsPis q slots (tyArgs (revTys ts)) sm of
                        Is pis ->
                            case ( substRevTys c (cohEvidence k0 e0) ts
                                 , substTyArgs c (cohEvidence k0 e0) (revTys ts)
                                 , substGAltRTy @d @j c k0 e0 canon slots pis (revTys ts) idx ts (slotOrder slots) r [] [] []
                                 ) of
                                (Refl, Refl, Refl) ->
                                    case substErasedMultAppTree sig c g g' k0 e0 alt esh sub armTree of
                                        Just arm' ->
                                            Just (MultRetainedOneGadt grs (substSlotMultsOk c k0 e0 canon q slots (tyArgs (revTys ts)) sm) arm')
                                        Nothing -> Nothing
            MultRetainedConsGadt grs sm armTree rest -> case cs of
                MkCon slots : cs' -> case alts of
                    alt : alts' -> case slotMultsPis q slots (tyArgs (revTys ts)) sm of
                        Is pis ->
                            case ( substRevTys c (cohEvidence k0 e0) ts
                                 , substTyArgs c (cohEvidence k0 e0) (revTys ts)
                                 , substGAltRTy @d @j c k0 e0 canon slots pis (revTys ts) idx ts (slotOrder slots) r [] [] []
                                 ) of
                                (Refl, Refl, Refl) ->
                                    case ( substErasedMultAppTree sig c g g' k0 e0 alt esh sub armTree
                                         , substErasedMultRetainedArms @d @(Succ j) sig c g g' k0 e0 q cs' ts idx r alts' esh sub rest
                                         ) of
                                        (Just arm', Just rest') ->
                                            let lenA = typedUsageLen (multTreeUsage armTree)
                                                lenR = typedAltsRUsageLen (multRetainedArmsUsage rest)
                                             in case (sameLenR lenA, sameLenR lenR) of
                                                    (Is da, Is dr) ->
                                                        case (unshiftUsageCtxSup level da dr, removeAtSupCtx c (sameLenTrans (sameLenSym (unshiftUsageCtxLen level lenA)) (unshiftUsageCtxLen level lenR))) of
                                                            (Refl, Refl) ->
                                                                Just (MultRetainedConsGadt grs (substSlotMultsOk c k0 e0 canon q slots (tyArgs (revTys ts)) sm) arm' rest')
                                        _ -> Nothing

-- | Top-level substitution at @c = Zero@ when no inner multiplicity level escapes into @d@.
substErasedMultAppTreeZero ::
    forall a u0 d h.
    foreach (sig :: Sig) (g :: List Entry) (k0 :: RArg) (e0 :: Expr) (e :: Expr) ->
    ErasedSubstHead k0 e0 h ->
    SubstAt sig Zero (h : g) g k0 e0 h ->
    MultAppTree sig (h : g) e a (u0 : d) ->
    Maybe (MultAppTree sig g (substE Zero (cohEvidence k0 e0) e) (substTy Zero (cohEvidence k0 e0) a) d)
substErasedMultAppTreeZero sig g k0 e0 e esh sub tree =
    case typedUsageLen (multTreeUsage tree) of
        SameLenCons h _ lenTail -> case sameLenR lenTail of
            Is d -> case checkUnshiftUsageCtxId (lenCtx g) d of
                Just Refl -> substErasedMultAppTree sig Zero (h : g) g k0 e0 e esh sub tree
                Nothing -> Nothing

-- ---------------------------------------------------------------------------
-- 3. Generalized erased beta and literal case preservation
-- ---------------------------------------------------------------------------

-- | Unbox a non-multiplicity type lambda for any 'MultAppTree' body.
preserveNeedTAppBetaTree ::
    forall mode b u0 d.
    foreach (sig :: Sig) (g :: List Entry) (k :: Kind) (t :: Ty) (body :: Expr) ->
    HasKind sig g t k ->
    HasType sig (EType k : g) body b ->
    MultAppTree sig (EType k : g) body b (u0 : d) ->
    Maybe (LiveNeedStep sig g (ETApp (ETLam mode k body) t) (substE Zero (typeRepl t) body) (instTy b t) d)
preserveNeedTAppBetaTree sig g k t body kind typing tree =
    let sub = SZ (Is (EType k)) (HitType (Is t) kind)
     in case kindedCanon t kind of
            Refl -> case substErasedMultAppTreeZero sig g (RANom (CoRefl unitBody)) (unreflect t) body ESHType sub tree of
                Just tree' ->
                    let targetUse = multTreeUsage tree'
                     in case (eraseSubst Zero (typeRepl t) body, irrelSubst Zero (eraseTerm (replE (typeRepl t))) body (AtIrrelType EHere) typing, sameLenR (typedUsageLen targetUse)) of
                            (Refl, Refl, Is bound) ->
                                Just
                                    ( LiveNeedStep
                                        (tySubst sig Zero (EType k : g) g (RANom (CoRefl unitBody)) (unreflect t) body sub typing)
                                        targetUse
                                        (subCtxRefl bound)
                                        NUnbox
                                    )
                Nothing -> Nothing

-- | Contract a nominal coercion beta for any 'MultAppTree' body.
preserveNeedCoAppBetaTree ::
    forall b u0 d.
    foreach (sig :: Sig) (g :: List Entry) (l :: Ty) (r :: Ty) (co :: Co) (body :: Expr) ->
    CoHas sig g co l r ->
    HasType sig (ECoer l r : g) body b ->
    MultAppTree sig (ECoer l r : g) body b (u0 : d) ->
    Maybe (LiveNeedStep sig g (ECoApp (ECoLam l r body) co) (substE Zero (coerRepl co) body) (instCo b co) d)
preserveNeedCoAppBetaTree sig g l r co body evidence typing tree =
    let sub = SZ (Is (ECoer l r)) (HitCoer (Is co) evidence)
     in case substErasedMultAppTreeZero sig g (RANom co) (ETy unitBody) body ESHCoer sub tree of
            Just tree' ->
                let targetUse = multTreeUsage tree'
                 in case (eraseSubst Zero (coerRepl co) body, sameLenR (typedUsageLen targetUse)) of
                        (Refl, Is bound) ->
                            Just
                                ( LiveNeedStep
                                    (tySubst sig Zero (ECoer l r : g) g (RANom co) (ETy unitBody) body sub typing)
                                    targetUse
                                    (subCtxRefl bound)
                                    NCoBeta
                                )
            Nothing -> Nothing

-- | Contract a representational coercion beta for any 'MultAppTree' body.
preserveNeedCoAppRBetaTree ::
    forall b u0 d.
    foreach (sig :: Sig) (g :: List Entry) (l :: Ty) (r :: Ty) (co :: RCo) (body :: Expr) ->
    RCoHas sig g co l r ->
    HasType sig (ECoerR l r : g) body b ->
    MultAppTree sig (ECoerR l r : g) body b (u0 : d) ->
    Maybe (LiveNeedStep sig g (ECoAppR (ECoLamR l r body) co) (substE Zero (repRepl co) body) (instRCo b co) d)
preserveNeedCoAppRBetaTree sig g l r co body evidence typing tree =
    let sub = SZ (Is (ECoerR l r)) (HitRep (Is co) evidence)
     in case substErasedMultAppTreeZero sig g (RARep co) (ETy unitBody) body ESHCoerR sub tree of
            Just tree' ->
                let targetUse = multTreeUsage tree'
                 in case (eraseSubst Zero (repRepl co) body, sameLenR (typedUsageLen targetUse)) of
                        (Refl, Is bound) ->
                            Just
                                ( LiveNeedStep
                                    (tySubst sig Zero (ECoerR l r : g) g (RARep co) (ETy unitBody) body sub typing)
                                    targetUse
                                    (subCtxRefl bound)
                                    NCoBeta
                                )
            Nothing -> Nothing

-- | Contract a size-order coercion beta for any 'MultAppTree' body.
preserveNeedSizeOrdAppBetaTree ::
    forall u0 d.
    foreach (sig :: Sig) (g :: List Entry) (p :: Ty) (r :: Ty) (ev :: SizeOrdEv) (body :: Expr) ->
    SizeOrdHas sig g ev p ->
    HasType sig (ESizeOrd p : g) body (shiftTy Zero r) ->
    MultAppTree sig (ESizeOrd p : g) body (shiftTy Zero r) (u0 : d) ->
    Maybe (LiveNeedStep sig g (ESizeOrdApp (ESizeOrdLam p body) ev) (substE Zero (sizeOrdRepl ev) body) r d)
preserveNeedSizeOrdAppBetaTree sig g p r ev body evidence typing tree =
    let sub = SZ (Is (ESizeOrd p)) (HitSizeOrd (Is ev) evidence)
     in case substShiftTy Zero (sizeOrdRepl ev) r of
            Refl -> case substErasedMultAppTreeZero sig g (RASizeOrd ev) (ETy unitBody) body ESHSizeOrd sub tree of
                Just tree' ->
                    let targetUse = multTreeUsage tree'
                     in case (eraseSubst Zero (sizeOrdRepl ev) body, sameLenR (typedUsageLen targetUse)) of
                            (Refl, Is bound) ->
                                Just
                                    ( LiveNeedStep
                                        (tySubst sig Zero (ESizeOrd p : g) g (RASizeOrd ev) (ETy unitBody) body sub typing)
                                        targetUse
                                        (subCtxRefl bound)
                                        NCoBeta
                                    )
                Nothing -> Nothing

-- | Selected literal branch together with its 'MultAppTree' and join bound.
type PickedMultLitArm :: Sig -> List Entry -> PrimTy -> Ty -> Expr -> UsageCtx -> Type
data PickedMultLitArm sig g p r target bound where
    PickedMultLitArm ::
        forall {sig} {g} {p} {r} {target} {bound} {u} {da}.
        foreach (arm :: Expr) ->
        arm :~: target ->
        HasType sig (ETerm (TPrim p) : g) arm (shiftTy Zero r) ->
        MultAppTree sig (ETerm (TPrim p) : g) arm (shiftTy Zero r) (u : da) ->
        SubCtx da bound ->
        PickedMultLitArm sig g p r target bound

-- | Select the keyed arm or default from 'MultLitArms' within the branch join.
pickMultLitArm ::
    forall sig g p q ks r bound.
    foreach (idx :: Maybe Nat) (arms :: List Expr) (def :: Expr) ->
    LitBranches sig (ETerm (TPrim p) : g) ks arms (shiftTy Zero r) ->
    HasType sig (ETerm (TPrim p) : g) def (shiftTy Zero r) ->
    MultLitArms sig g p q ks arms def r bound ->
    PickedMultLitArm sig g p r (branchAt idx arms def) bound
pickMultLitArm Nothing [] def LBNil defTy (MultLitDefault defTree _) =
    case typedUsageLen (multTreeUsage defTree) of
        SameLenCons _ _ lenD -> case sameLenR lenD of
            Is dd -> PickedMultLitArm def Refl defTy defTree (subCtxRefl dd)
pickMultLitArm Nothing (_ : arms) def (LBCons _ restTy) defTy (MultLitArm armTree _ restTree) =
    case pickMultLitArm Nothing arms def restTy defTy restTree of
        PickedMultLitArm chosen Refl chosenTy chosenTree subRest ->
            case typedUsageLen (multTreeUsage armTree) of
                SameLenCons _ _ lenA ->
                    let lenR = typedLitAltsUsageLen (multLitArmsUsage restTree)
                     in PickedMultLitArm chosen Refl chosenTy chosenTree (subCtxTrans subRest (subCtxSupR (sameLenTrans (sameLenSym lenA) lenR)))
pickMultLitArm (Just _) [] def LBNil defTy (MultLitDefault defTree _) =
    case typedUsageLen (multTreeUsage defTree) of
        SameLenCons _ _ lenD -> case sameLenR lenD of
            Is dd -> PickedMultLitArm def Refl defTy defTree (subCtxRefl dd)
pickMultLitArm (Just Zero) (arm : _) _ (LBCons armTy _) _ (MultLitArm armTree _ restTree) =
    case typedUsageLen (multTreeUsage armTree) of
        SameLenCons _ _ lenA ->
            let lenR = typedLitAltsUsageLen (multLitArmsUsage restTree)
             in PickedMultLitArm arm Refl armTy armTree (subCtxSupL (sameLenTrans (sameLenSym lenA) lenR))
pickMultLitArm (Just (Succ i)) (_ : arms) def (LBCons _ restTy) defTy (MultLitArm armTree _ restTree) =
    case pickMultLitArm (Just i) arms def restTy defTy restTree of
        PickedMultLitArm chosen Refl chosenTy chosenTree subRest ->
            case typedUsageLen (multTreeUsage armTree) of
                SameLenCons _ _ lenA ->
                    let lenR = typedLitAltsUsageLen (multLitArmsUsage restTree)
                     in PickedMultLitArm chosen Refl chosenTy chosenTree (subCtxTrans subRest (subCtxSupR (sameLenTrans (sameLenSym lenA) lenR)))

-- | Scaling a zero context leaves it zero.
scaleZeroCtxLocal :: forall a. foreach (q :: Mult) (g :: List a) -> scaleCtx q (zeroCtx g) :~: zeroCtx g
scaleZeroCtxLocal _ [] = Refl
scaleZeroCtxLocal MOne (_ : gs) = case scaleZeroCtxLocal MOne gs of Refl -> Refl
scaleZeroCtxLocal MMany (_ : gs) = case scaleZeroCtxLocal MMany gs of Refl -> Refl
scaleZeroCtxLocal (MVar v) (_ : gs) = case scaleZeroCtxLocal (MVar v) gs of Refl -> Refl
scaleZeroCtxLocal (MMul a b) (_ : gs) = case scaleZeroCtxLocal (MMul a b) gs of Refl -> Refl

-- | 'eraseTerm' commutes with 'branchAt'.
eraseBranchAt ::
    foreach (idx :: Maybe Nat) (arms :: List Expr) (def :: Expr) ->
    eraseTerm (branchAt idx arms def) :~: branchAt idx (eraseTerms arms) (eraseTerm def)
eraseBranchAt Nothing [] _ = Refl
eraseBranchAt Nothing (_ : _) _ = Refl
eraseBranchAt (Just _) [] _ = Refl
eraseBranchAt (Just Zero) (_ : _) _ = Refl
eraseBranchAt (Just (Succ i)) (_ : arms) def = eraseBranchAt (Just i) arms def

-- | Select and substitute a literal branch for arbitrary 'MultLitArms' trees.
preserveNeedCaseLitTree ::
    forall bound.
    foreach (sig :: Sig) (g :: List Entry) (q :: Mult) (l :: PrimLit) (r :: Ty) (ks :: List PrimLit) (arms :: List Expr) (def :: Expr) ->
    LitBranches sig (ETerm (TPrim (litType l)) : g) ks arms (shiftTy Zero r) ->
    HasType sig (ETerm (TPrim (litType l)) : g) def (shiftTy Zero r) ->
    MultLitArms sig g (litType l) q ks arms def r bound ->
    Maybe
        ( LiveNeedStep
            sig
            g
            (ECaseLit (ELit l) r ks arms def)
            (substE Zero (termRepl (ELit l)) (branchAt (findLit l ks) arms def))
            r
            (addCtx (scaleCtx q (zeroCtx g)) bound)
        )
preserveNeedCaseLitTree sig g q l r ks arms def branches defTy armsTree =
    case pickMultLitArm (findLit l ks) arms def branches defTy armsTree of
        PickedMultLitArm arm Refl armTy armTree armBound ->
            let sub :: SubstAt sig Zero (ETerm (TPrim (litType l)) : g) g (RANom (CoRefl unitBody)) (ELit l) (ETerm (TPrim (litType l)))
                sub = SZ (Is (ETerm (TPrim (litType l)))) (HitTerm (Is (ELit l)) TyLit)
             in case ( substShiftTy Zero (termRepl (ELit l)) r
                     , eraseSubst Zero (termRepl (ELit l)) arm
                     , eraseBranchAt (findLit l ks) arms def
                     , scaleZeroCtxLocal q g
                     , addCtxZeroL (typedLitAltsUsageLen (multLitArmsUsage armsTree))
                     ) of
                    (Refl, Refl, Refl, Refl, Refl) ->
                        case substErasedMultAppTreeZero sig g (RANom (CoRefl unitBody)) (ELit l) arm (ESHLit l Refl) sub armTree of
                            Just arm' ->
                                Just
                                    ( LiveNeedStep
                                        (tySubst sig Zero (ETerm (TPrim (litType l)) : g) g (RANom (CoRefl unitBody)) (ELit l) arm sub armTy)
                                        (multTreeUsage arm')
                                        armBound
                                        NCaseLit
                                    )
                            Nothing -> Nothing
